import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2465319 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408153) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 128653061865496) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969645944864) (lf 1062977070778040484)) (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 139653681234026) (lf 1417261) (lf 1417261)) (lf 12175328519692063703115) (lf 68726792429645)) (node (node (lf 86871620378758) (lf 3441009) (lf 86871620378758) (lf 86871620378758)) (lf 3557187619) (lf 696403) (lf 132507192107241)) (node (node (lf 6375596055) (lf 17046683653) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 12839492371139302883356) (lf 1720444884026638398))) (node (node (node (lf 73733) (lf 3326245) (lf 73733) (lf 73733)) (node (lf 92370185240710) (lf 102266661453876) (lf 92370185240710) (lf 92370185240710)) (lf 15235326147) (lf 136904835899561)) (node (node (lf 5570207763) (lf 3375445) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 630859) (lf 132507057823949)) (node (node (lf 7969822186296669536392) (lf 3473785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 14497259716) (lf 9445818464107209818288)) (node (node (lf 2214846489) (lf 14228185172) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 8523604047) (lf 1148553160883421374))) (node (node (node (lf 1630343) (lf 3244337) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 136351925076026) (lf 128104447402121) (lf 128104447402121)) (lf 125907840311491) (lf 13355929156955920744490)) (node (node (lf 46732801122323) (lf 3375457) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 5436465223) (lf 62129856929839)) (node (node (lf 120407194820755) (lf 3506559) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 16644776148) (lf 3080313)) (node (node (lf 87650737709102135901454371) (lf 10201735192) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 851282596235411612) (lf 6778806339) (lf 3326211))) (node (node (node (lf 1679493) (lf 3440955) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 647239) (lf 1071985919098699946)) (node (node (lf 117110136348821) (lf 3506535) (lf 117110136348821) (lf 117110136348821)) (lf 3288703017) (lf 16040714439) (lf 132507192090799)) (node (node (lf 10805813403) (lf 589829) (lf 10805813403) (lf 10805813403)) (lf 136351858458776) (lf 745557) (lf 1121531562716496056)) (node (node (lf 55528894275619) (lf 15704662122) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 59930162274341) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162395) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 175926021586976) (lf 7449894983)) (node (node (lf 139273) (lf 3408201) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 138555109113976) (lf 7315234859) (lf 7315234859)) (lf 120410282221763) (lf 110016824868412175078228012)) (node (node (lf 1261025489527685140) (lf 3539313) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 417811) (lf 745555) (lf 132507192074449)) (node (node (lf 10805829783) (lf 1187975) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 8523604059) (lf 141304358953183))) (node (node (node (lf 1122437) (lf 3457321) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 125356405981236) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 131957033566376)) (node (node (lf 5570256915) (lf 3490133) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 630853) (lf 139104127590605)) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (lf 11363464594523139899412) (lf 14295793812) (lf 811059)) (node (node (lf 270361) (lf 15301927012) (lf 270361) (lf 270361)) (lf 8389107757) (lf 139652943790286) (lf 141304224751857))) (node (node (node (lf 79791760533807327459983364) (lf 3424565) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 14630469704) (lf 128105521160329) (lf 128105521160329)) (lf 1026932878448541828) (lf 131407546245291)) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819243183) (lf 6375989323) (lf 69826572574799)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 1794139) (lf 141303956299993)) (node (node (lf 15235063971) (lf 12080783412) (lf 15235063971) (lf 15235063971)) (lf 1135011022027194524) (lf 811043) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 3375425) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 131956025983066) (lf 102815948431523) (lf 102815948431523)) (lf 40136939708425) (lf 62129722712141)) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 62127843434573) (lf 140203773485231)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 6107603021) (lf 208915598770236)) (node (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 13134568224772871192612) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 116559507521576) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 196819964149830)) (node (node (lf 1187977) (lf 3539273) (lf 1187977) (lf 1187977)) (lf 4094009381) (lf 129206509461699) (lf 132507057873101)) (node (node (lf 119307280507017) (lf 3473779) (lf 119307280507017) (lf 119307280507017)) (lf 12148170915) (lf 6107586579) (lf 132507057856689)) (node (node (lf 12819095707) (lf 11275395112) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 778271) (lf 140204310388959))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 138550545711156) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042021443) (lf 61030211084331)) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (lf 3288719403) (lf 13758980293) (lf 8855504637150434525356)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 5570617367) (lf 2023603)) (node (node (lf 1335331) (lf 16107233392) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 778321) (lf 141304157634800))) (node (node (node (lf 368669) (lf 3359031) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 16643981384) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 131407411962059)) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 7449862223) (lf 7449960495)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 170428463366166) (lf 6107586587) (lf 136905775325369)) (node (node (lf 12013887651) (lf 1187912) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 15369789635) (lf 3178761))) (node (node (node (lf 9961593105864873607174) (lf 3506497) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 1477220814650114056) (lf 59930565189677)) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 62127843418185) (lf 1974385)) (node (node (lf 2214846491) (lf 15704342533) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 8389353501) (lf 17181941948)) (node (node (lf 99517145063587) (lf 17046839422) (lf 99517145063587) (lf 99517145063587)) (lf 139650796044462) (lf 130307497681093) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 3154436131) (lf 131952670539816) (lf 3154436131) (lf 3154436131)) (lf 5570617411) (lf 196819963920422)) (node (node (lf 1204243) (lf 3293515) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 1053955576194228418) (lf 130307900350637)) (node (node (lf 119309428072601) (lf 3375481) (lf 119309428072601) (lf 119309428072601)) (lf 837768498751226002) (lf 46734814781461) (lf 132506789224625)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 8523604059) (lf 1153061708850118878))) (node (node (node (lf 581639) (lf 3326251) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 119859250413626) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 55531042086981) (lf 13355938164705535475786)) (node (node (lf 801725406134829203) (lf 3391835) (lf 801725406134829203) (lf 801725406134829203)) (lf 3154468903) (lf 15906480325) (lf 1957999)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 188021991850006) (lf 17047683319)) (node (node (lf 6644080675) (lf 16912539772) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 193520355377184) (lf 3219847))) (node (node (node (lf 1417361) (lf 3506487) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 125358553464916) (lf 58827831877675) (lf 58827831877675)) (lf 5302198343) (lf 1071986469458690250)) (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 16040730831) (lf 8523735087)) (node (node (lf 270365) (lf 12080021509) (lf 270365) (lf 270365)) (lf 136901614280857) (lf 14899962010) (lf 136904835801273)) (node (node (lf 29139809902627) (lf 14630920282) (lf 29139809902627) (lf 29139809902627)) (lf 1040447) (lf 1053967672365564066) (lf 3293449))) (node (node (node (lf 1302663) (lf 3391811) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 139653278580836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979623499) (lf 62129722662989)) (node (node (lf 188435) (lf 3285391) (lf 188435) (lf 188435)) (lf 1080961228892078224) (lf 132505178595533) (lf 1657386792662171696)) (node (node (lf 2080595991) (lf 16643981317) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 1024077) (lf 69826438225983)) (node (node (lf 125906229436579) (lf 10201137176) (lf 125906229436579) (lf 125906229436579)) (lf 4228358193) (lf 130307766132901) (lf 3227925))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 131951596797976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175926021685296) (lf 1044961022799544484)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 113813212455107) (lf 68726792429613)) (node (node (lf 86871553228934) (lf 3457393) (lf 86871553228934) (lf 86871553228934)) (lf 3557187603) (lf 6107603027) (lf 141303419363565)) (node (node (lf 6375858207) (lf 17046741118) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 1826911) (lf 1720444884026638398))) (node (node (node (lf 172037) (lf 3375401) (lf 172037) (lf 172037)) (node (lf 95668787273862) (lf 12080185396) (lf 95668787273862) (lf 95668787273862)) (lf 15235342531) (lf 136905372803241)) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 7315497035) (lf 132507057823917)) (node (node (lf 7969822190145161576584) (lf 3506553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141674136125476) (lf 118761551593620) (lf 9445818464106941382832)) (node (node (lf 270367) (lf 14630469639) (lf 270367) (lf 270367)) (lf 4094074925) (lf 8523603999) (lf 141304359002361))) (node (node (node (lf 1122313) (lf 3309873) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (lf 125908377182403) (lf 13355938164155175485482)) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 6376005711) (lf 8523751535)) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (lf 4228276263) (lf 14564360344) (lf 3080313)) (node (node (lf 11208532131) (lf 11274616849) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 6778806307) (lf 3350935))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 10994736881380318609451) (lf 139652204838996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356253318) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695672361) (lf 16040845519) (lf 140203907735759)) (node (node (lf 10537361557) (lf 1089608) (lf 10537361557) (lf 10537361557)) (lf 136351858360472) (lf 745549) (lf 1153058409375531192)) (node (node (lf 29140078370853) (lf 16107044881) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 1603340847750594628) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 98967321215016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 175925887369248) (lf 7449894951)) (node (node (lf 270353) (lf 3424585) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (lf 129206375243971) (lf 110016824881924623227781164)) (node (node (lf 1261021641035644936) (lf 3359091) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840803) (lf 680003) (lf 132507192074417)) (node (node (lf 12819112095) (lf 10200743943) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 6376087583) (lf 141304358953151))) (node (node (node (lf 1220741) (lf 3506473) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 128654940913716) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 136355080077480)) (node (node (lf 82814444134824463330082835) (lf 3539285) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906349229) (lf 7315497029) (lf 139104127590573)) (node (node (lf 32437539397651) (lf 3375485) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136010772) (lf 118761551593620) (lf 679987)) (node (node (lf 88521290514576) (lf 15704342535) (lf 88521290514576) (lf 88521290514576)) (lf 8389107741) (lf 122610177917086) (lf 141304291885304))) (node (node (node (lf 79791760605864921497911300) (lf 3473717) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 15301640264) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276495052932) (lf 130307900334283)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 7449731147) (lf 69826572574767)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 170428463464486) (lf 6376087635) (lf 141303956299961)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 7181459523) (lf 3514795))) (node (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 136354072559706) (lf 129204227498147) (lf 129204227498147)) (lf 44535120437257) (lf 62129722712109)) (node (node (lf 1677910035) (lf 3457387) (lf 1677910035) (lf 1677910035)) (lf 97318524526761) (lf 5436465225) (lf 1080995317913600174)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 8389353557) (lf 141304224653501)) (node (node (lf 88253503491431971867082756) (lf 16912449553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 1603340847750348836) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3359011) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 119858042454056) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 196819964149798)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (lf 7315234853) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 119309428007063) (lf 3506547) (lf 119309428007063) (lf 119309428007063)) (lf 12148170899) (lf 1744981) (lf 141303419347121)) (node (node (lf 14966579355) (lf 12080021511) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 8523604047) (lf 140204310388927))) (node (node (node (lf 73735) (lf 3244331) (lf 73735) (lf 73735)) (node (lf 1333091880732508196) (lf 139650057355316) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 46734412161093) (lf 59930565173291)) (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906480331) (lf 9298240007368015970476)) (node (node (lf 10404368998033204142098) (lf 3473789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 6375923735) (lf 1859763)) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 778273) (lf 3162371))) (node (node (node (lf 630813) (lf 3408183) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 16912449608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899528771) (lf 131407411962027)) (node (node (lf 117108257235091) (lf 3457381) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 100949364644900102929465414) (lf 69826438324303)) (node (node (lf 237595) (lf 10201636888) (lf 237595) (lf 237595)) (lf 1396149972701069334) (lf 12765570287405265141786) (lf 141303956185305)) (node (node (lf 15235113123) (lf 14227767313) (lf 15235113123) (lf 15235113123)) (lf 8523341883) (lf 15369789603) (lf 3211529))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154248) (lf 68726792478797)) (node (node (lf 204823) (lf 3342701) (lf 204823) (lf 204823)) (lf 797232803100295312) (lf 7583965261) (lf 62129856946225)) (node (node (lf 2214846487) (lf 15704563818) (lf 2214846487) (lf 2214846487)) (lf 105016045559987) (lf 696397) (lf 16980476092)) (node (node (lf 125905424130211) (lf 92369177608216) (lf 125905424130211) (lf 125905424130211)) (lf 139650796044446) (lf 130307497681061) (lf 3522835)))) (node (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 319523) (lf 136350717116456) (lf 319523) (lf 319523)) (lf 6644359235) (lf 1612349146315407398)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 1679437) (lf 139104127639757)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 5704818709) (lf 9445818464107210014928)) (node (node (lf 8191210140627843104918) (lf 589831) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 6376087583) (lf 1153061708850118846))) (node (node (node (lf 1122439) (lf 3391789) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 125356808634426) (lf 128104447402149) (lf 128104447402149)) (lf 97926090784102505085681668) (lf 13355938164705535475754)) (node (node (lf 1220629) (lf 3244381) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 1062963875027697860) (lf 7584211051)) (node (node (lf 120407060603027) (lf 3408255) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 188022797156374) (lf 2039929)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 1859683) (lf 3227907))) (node (node (node (lf 1679505) (lf 3522871) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 598087) (lf 1071986469458690218)) (node (node (lf 99516339658901) (lf 3408231) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 14966972619) (lf 110621361578709332567638062)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 122060489179290) (lf 1153058410315186392)) (node (node (lf 55528088969251) (lf 15301640209) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 1876069) (lf 3178765))) (node (node (node (lf 1433735) (lf 3424579) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979607107) (lf 62129722662957)) (node (node (lf 253975) (lf 3309935) (lf 253975) (lf 253975)) (lf 1466419) (lf 114912791199888) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 16644087928) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 1024029) (lf 210015244632158)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 4228358177) (lf 128108474179749) (lf 3277077))))) (node (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 136349643374616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 175926021685280) (lf 1062975421309026468)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 138554572243056) (lf 3020251173) (lf 3020251173)) (lf 120410416455883) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (lf 483379) (lf 5704933443) (lf 132507192107185)) (node (node (lf 86441664369572614550798358) (lf 1187847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 778331) (lf 1720444884026638398))) (node (node (node (lf 303109) (lf 3408169) (lf 303109) (lf 303109)) (node (lf 95668720124038) (lf 116560312827956) (lf 95668720124038) (lf 95668720124038)) (lf 15235375299) (lf 136355549880548)) (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 663629) (lf 139104396091597)) (node (node (lf 7969822190145161560200) (lf 3539321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136125460) (lf 14497259668) (lf 9445818463007429755056)) (node (node (lf 2214830105) (lf 14630838362) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 140202699612367) (lf 141304359002353))) (node (node (node (lf 40134926082057) (lf 3375413) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (lf 125908377247941) (lf 131407546245347)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 7449747535) (lf 7584211023)) (node (node (lf 120409073868947) (lf 1105925) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 136354006204568) (lf 3080313)) (node (node (lf 11476967587) (lf 11275477032) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 876643) (lf 3416479))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 125358956118106) (lf 102816082665643) (lf 102816082665643)) (lf 13826056326) (lf 62129722712165)) (node (node (lf 7822122132367603810436) (lf 3359083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7583703085) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 1024091) (lf 2072701)) (node (node (lf 55528357437477) (lf 16107315312) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 1603340847750594596) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 6644359207)) (node (node (lf 401425) (lf 3457353) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 139654889193596) (lf 4094042157) (lf 4094042157)) (lf 129207314784459) (lf 132507057873125)) (node (node (lf 1261025489527685128) (lf 3391859) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840787) (lf 679955) (lf 141303419347177)) (node (node (lf 14966595743) (lf 10201653272) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 778319) (lf 141304358887647))) (node (node (node (lf 1351813) (lf 3522857) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 131953475846196) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 136355549880488)) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 893005) (lf 9298240007368016167116)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447603) (lf 6376022087) (lf 203416228479026)) (node (node (lf 88521290481808) (lf 15704580202) (lf 88521290481808) (lf 88521290481808)) (lf 68723570810925) (lf 139652943790238) (lf 141304291885296))) (node (node (node (lf 684626317392527492) (lf 3506485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034123428) (lf 15704342600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 130307900334251)) (node (node (lf 83418980840616371454885892) (lf 3375461) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11745452199) (lf 6375989319) (lf 8523735147)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 170428463464470) (lf 6376087627) (lf 136905775456473)) (node (node (lf 12013854883) (lf 12483436602) (lf 12013854883) (lf 12013854883)) (lf 516155) (lf 7181459491) (lf 3547567))) (node (node (node (lf 647199) (lf 3440961) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 1477224663142154308) (lf 68726792478821)) (node (node (lf 1677910035) (lf 3178861) (lf 1677910035) (lf 1677910035)) (lf 132503030849709) (lf 7583965263) (lf 1144046262788145326)) (node (node (lf 846764701413228692) (lf 15301640197) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455803985946) (lf 6107602973) (lf 17181941996)) (node (node (lf 88255274378863047984037892) (lf 16912621692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 130307766132963) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3391779) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (lf 6644342851) (lf 1612349146315407398)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (lf 7315365933) (lf 129207314768067) (lf 139104127639781)) (node (node (lf 119307280490633) (lf 3539315) (lf 119307280490633) (lf 119307280490633)) (lf 12550824099) (lf 5704933445) (lf 141303419314385)) (node (node (lf 12819095703) (lf 12080701492) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 8523603999) (lf 140204310257855))) (node (node (node (lf 188423) (lf 3260715) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 12482838586) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 55530505183301) (lf 59930564976683)) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 188022797254726) (lf 16510632114)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 6376005665) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 17046683720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899528771) (lf 131407411765419)) (node (node (lf 99516339626131) (lf 3506533) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 14027448523) (lf 69826438324271)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 122610245001371) (lf 141303956185273)) (node (node (lf 8338730055520019054755) (lf 14228267092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 516143) (lf 15772442819) (lf 3227913))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142137864) (lf 68726792478765)) (node (node (lf 2080563219) (lf 3162479) (lf 2080563219) (lf 2080563219)) (lf 1080961229026328720) (lf 7583965257) (lf 62129722499121)) (node (node (lf 4228128799) (lf 16107044869) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 1024085) (lf 140754468831420)) (node (node (lf 99517413499043) (lf 98966247473176) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 125909316706469) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 385063) (lf 138549740404776) (lf 385063) (lf 385063)) (lf 97322144410151951708749891) (lf 136905372803301)) (node (node (lf 1812111379) (lf 3490127) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 5436448843) (lf 139104127639725)) (node (node (lf 7969714099905612644488) (lf 3424633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 1531270608053633044) (lf 9445818464107210014896)) (node (node (lf 1318945) (lf 1105992) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 69825364451407) (lf 1153061708849987774))) (node (node (node (lf 1237127) (lf 3178801) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 128655343566906) (lf 128104984289447) (lf 128104984289447)) (lf 97926681079912863791333380) (lf 109411845445267746617638954)) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 1695823) (lf 69826572574827)) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 1540282755110715414) (lf 3080313)) (node (node (lf 3422871587) (lf 17046757502) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 827491) (lf 3260675))) (node (node (node (lf 1286277) (lf 3359035) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 131955623329876) (lf 58827831861283) (lf 58827831861283)) (lf 5302181955) (lf 1071986469458493610)) (node (node (lf 117108525703317) (lf 3424615) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 16040714443) (lf 140203907735787)) (node (node (lf 237589) (lf 12482723845) (lf 237589) (lf 237589)) (lf 101716906541208) (lf 14698496154) (lf 1153058410315186360)) (node (node (lf 29140078338083) (lf 15302008932) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 59930162520101) (lf 3195149))) (node (node (node (lf 1695879) (lf 3490115) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 136355146301546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12175256455500821782594) (lf 68727060930637)) (node (node (lf 87421443301523) (lf 3375473) (lf 87421443301523) (lf 87421443301523)) (lf 434227) (lf 131955422773392) (lf 1657386792661942320)) (node (node (lf 6375596059) (lf 16912449541) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 8389304397) (lf 210015244632126)) (node (node (lf 125905692598437) (lf 119856968712216) (lf 125905692598437) (lf 125905692598437)) (lf 4228259873) (lf 130307497435301) (lf 3326229))))) (node (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 138548666662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441185969645944864) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 3375433) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 139654083887216) (lf 4094009387) (lf 4094009387)) (lf 129206509478091) (lf 110016824881924623630434348)) (node (node (lf 18143619768341) (lf 3506545) (lf 18143619768341) (lf 18143619768341)) (lf 417827) (lf 5704933395) (lf 141303419363561)) (node (node (lf 10805829787) (lf 1105937) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 6376087631) (lf 141304358953199))) (node (node (node (lf 565253) (lf 3424553) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 1017924579749298371) (lf 1117024664621449384)) (node (node (lf 5570224147) (lf 3473749) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 7315529805) (lf 139104396091565)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 118761551593620) (lf 811091)) (node (node (lf 270365) (lf 15301640199) (lf 270365) (lf 270365)) (lf 8389107765) (lf 140202699612319) (lf 141304358969585))) (node (node (node (lf 79790579942186610048679940) (lf 3391797) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521225897) (lf 14227767368) (lf 128105521225897) (lf 128105521225897)) (lf 954875284410613892) (lf 131407546245323)) (node (node (lf 46732801187861) (lf 3473761) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 5302214727) (lf 7584210991)) (node (node (lf 837756402579759250) (lf 1089543) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 16644776088) (lf 141303956300009)) (node (node (lf 12013838499) (lf 12080021521) (lf 12013838499) (lf 12013838499)) (lf 1135011022429847708) (lf 811075) (lf 3449251))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 128657491050586) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453701) (lf 68727060930667)) (node (node (lf 7822230220957683957892) (lf 3391851) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703081) (lf 1712209) (lf 140203773485263)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 745501) (lf 8389500989)) (node (node (lf 55528894308389) (lf 16643981329) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 1603336999258325028) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 11274879016) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 7449665575)) (node (node (lf 663569) (lf 3490121) (lf 663569) (lf 663569)) (lf 7315267629) (lf 120410416439491) (lf 139104396091627)) (node (node (lf 1261025489527668744) (lf 3424627) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550840499) (lf 6107586627) (lf 132507057856721)) (node (node (lf 10671579287) (lf 11274616839) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 1040479) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3162411) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 55530505150531) (lf 1925227)) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 14027432139) (lf 9298240007368016167084)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (lf 101716973740181) (lf 6376022039) (lf 2023651)) (node (node (lf 88521156264080) (lf 16107044871) (lf 88521156264080) (lf 88521156264080)) (lf 68723570810909) (lf 139652943691934) (lf 141304291852528))) (node (node (node (lf 756683911430455428) (lf 3522869) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 16107044936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026937276964839556) (lf 130307900137643)) (node (node (lf 86321931657363) (lf 3391845) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 7449731143) (lf 7449960527)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 170427658059798) (lf 6376087579) (lf 136905775456441)) (node (node (lf 15235080355) (lf 589841) (lf 15235080355) (lf 15235080355)) (lf 4228341807) (lf 15772459235) (lf 3383707))) (node (node (node (lf 647215) (lf 3473729) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 139652607492186) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 59930565189709)) (node (node (lf 2080579607) (lf 3195245) (lf 2080579607) (lf 2080579607)) (lf 132503030849705) (lf 5436448841) (lf 1144045712696787118)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 8389353549) (lf 140754468831420)) (node (node (lf 95119098552483) (lf 17046683665) (lf 95119098552483) (lf 95119098552483)) (lf 105015844126878) (lf 128108474425541) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3522851) (lf 1335443) (lf 1335443)) (node (lf 335911) (lf 128654135607336) (lf 335911) (lf 335911)) (lf 5033746499) (lf 196819158614054)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (lf 90673421238059478307651620) (lf 981897982156300482) (lf 130307900350669)) (node (node (lf 119309428007061) (lf 3252619) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 5704933397) (lf 141303419314353)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 6376087631) (lf 140203773386943))) (node (node (node (lf 319495) (lf 3309867) (lf 319495) (lf 319495)) (node (lf 1333091880732508168) (lf 116560715481146) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 55531042054213) (lf 61030076801067)) (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 188022797254678) (lf 17114800375)) (node (node (lf 3422855203) (lf 16912449543) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 663585) (lf 3195139))) (node (node (node (lf 1286289) (lf 3473719) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 5302198343) (lf 129207851638955)) (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 14966989007) (lf 8523735119)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 14899962058) (lf 141303956054201)) (node (node (lf 1351717) (lf 14630469649) (lf 1351717) (lf 1351717)) (lf 516127) (lf 15772442787) (lf 3260681))) (node (node (node (lf 1695889) (lf 3359043) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 1663051) (lf 68727060930661)) (node (node (lf 2080563219) (lf 3244399) (lf 2080563219) (lf 2080563219)) (lf 1080961229026295952) (lf 101553901283135817486237712) (lf 1657386792662171728)) (node (node (lf 6375612447) (lf 16107217008) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 696349) (lf 2089087)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 139650795946142) (lf 130307766132933) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 139649252048936) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 132506789388457)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 5167996997) (lf 139104396091621)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 2214846489) (lf 14227767303) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 69825364451359) (lf 1153061708313116862))) (node (node (node (lf 1368199) (lf 3211569) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (lf 117111747289283) (lf 13355938164705535279146)) (node (node (lf 46731190509587) (lf 3318163) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 5436465227) (lf 62129856929871)) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 136903762026649) (lf 3080313)) (node (node (lf 6644129827) (lf 10200743953) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 7181475939) (lf 3293443))) (node (node (node (lf 1417349) (lf 3391803) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 136353669906516) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 581699) (lf 1062978719843958954)) (node (node (lf 117110136316053) (lf 3457383) (lf 117110136316053) (lf 117110136316053)) (lf 7583703087) (lf 14966972615) (lf 132507192090831)) (node (node (lf 499741) (lf 12483338298) (lf 499741) (lf 499741)) (lf 136351858458792) (lf 122060489179290) (lf 1153058410315055288)) (node (node (lf 55528357404707) (lf 15704342545) (lf 55528357404707) (lf 55528357404707)) (lf 4228341791) (lf 55531981545509) (lf 3244301))) (node (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 138554169589866) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175328513094859710530) (lf 68727060930605)) (node (node (lf 83573018345606) (lf 3408241) (lf 83573018345606) (lf 83573018345606)) (lf 3959857203) (lf 131955422757008) (lf 1657386792527724592)) (node (node (lf 4228112407) (lf 16912523388) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 8389304349) (lf 210015244501054)) (node (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (lf 4094042145) (lf 1062977070778040516) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2465319 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c4548bd90ec62f8c4b68621184e25525ecc53f17b12fe636e8b0897030094011835b12aa0bf419388470f8a2094613423192f22b4c4ac80f312a2009401182310a7e25944b08b8d17f215d445487c512fa1f2c46187a90f4621344ba8981065613d4614858f07f616e2118cb8115a62564012802305fa0c9c422884710921f3c3e287c7126e20944358931185a26043d187a70e6e08c44be89750ec22554550862112d92e06569895901e62544012802306b6255417e8327108e1f14412886b046226041ec8217170108c601280210f4e25d4173823106921e8c6078402985b163c6154bf9804e00940118bf898570f643bf4c27804a00846134c238b1e2f5460fcb310a692fd648f88b0973b24e44564ad381e625441ac8bf5183e2b4c4c087370ebe14fc4b28961171a228c3e28b9c983f1d743b1873713020f646144bf597ea1d4c60f89810f4e25d4079895106b203a44a58945004a008400f8c2312aa0b9c11c88250f8a228c5c6896501be30aa611c62112da25845f18bc11739307e5fa83d90ea603cc4a8835901d2252c4a2801f17aa24dc3e788a1119a2e34611896512ea037c60f8c2b809e04825fac0f312a20d6456989810f461cdc4be87610a7e2fd2569c0f312a20f646148c2115a530a629f8ad392ca2e345698bd4984f085c11a4c25963e2332611c61d17f5308606f8524983f18844b68be30d86234c3be87c9127d307631187ac983707fc30f860098130efc1de8c089833171460bc45b0c2130562e7865a9827173c39a4c1181b2051405c4c0f874e25f25b5c02500460bf45b54c0d83fe187c2e7868d0c01302e1cc836a98131a940344c07804e00845f947f180e21f0c3f84b678f8a16f45b34c05873e0daa601c4f50b71300646c8939110d2ffe399865a97fb163c5cc4bfb97c625b25fcc84711460c9c5d6c72b0a392e764448825004e00940108bad046a11d44aa84f517392fde2db847497eb15d44b24bf389ea11d25f8c5830efd2fbe0d4810e97db05141c74beb8d4201a2416c7cd1059209e48f882697d32d3c4664be78dae1dea5f2cb6516392f8e013802516852efe3528bbe97c32a5c4244bdf8d862f762de861097b716f430b4bd9971a25925ebc5bd0d86184a5eac58f0efd2f4e5a788c097a300940118021021e0cac5e7cbc510012f36169808495a72b4c49b4bcb978a21aa5e4c9230e812f1e2c985b9098a1dea5e2c92f108d2f0e5b6877a975b009c0108bad08ea13d44ba4bc1925e233a5dfc6a700d12ef64918bbb919620125dccb2f0ef92ede58f88c08c371b3430d4bb590a22ece49c886897631f1c48e4809924e20225d7c91d123e21b25d6c623042e25525d5c86d17531f1c48e873e974f06641fb4ba587221dc25d1c30f0711202e494880a974319dc58d4b9f972a21125cec62312e92e6e2c78b9697331b0c3bd4b978e822d443bf4b958f9e24dc3bf4b93876e0e225c8c3370c092e3e49b87cf11fa1be25c6c02700462e2e280851c90531f244144b898926157a5c3c6ab00d12e1648d8b83925e24b25c0c02500460bf4193834b16ff2acc4224b7d8f8a236a5bdc5890efd2cde59b823496f32abc4284b7795e20c8a5bac7cf16e724dc3be484f8f9a213a5b8c7c516df246c3a04b6d96a21d025b5c743123624bc423832696d31f2c4544b67919e179a5b2c51d11a624144534b6391522d86465884c96bf24bc4514b5d86ae1d825adc5e716b32b744254b578dae1df25aac6c316a71d143be8b5192322d3e49c8936969b2c7c48c4b4b95e61d0a5a4c91d168f247c4804b4588b218425a1c5bd0bcd2d06446890512412cfe1b4885d8f9e217259ec2fb0e592cee17f8b39804a008c1934b3790522cd63e489210e85223e3e5888e9667118429a84d10c212cc64588b2f923e24f2596c5c50e592cae22d84708b2f14242cb8b2988c214d2578c74315e2211a593c80f106b23e441a4b2585fe0e7c1914b2385fa085c19386171643211458fc93911b12c7621b85e6963716f42f2410785fa24dc49e87cf0f8e21144348855064a1014083834c96330ac412f4b178c06180425c86a300d12c5630186010972111a589c2750cc12c462df86650c752c3e2df866d0c712c362df866d153e18e4585c92b11cb24e44724b098e6e1e9c3cc4b0789660a7c0344b0584de0e3a581c4b30ab92c0611988d915ff24e44114afd89661db257dc37b0ab12be6132838a95ef174c39a4af58dc61e943cc4af3919e2bc6497891a95df03ec07c8a9c95db0d2c3098aeb90ae2ba648288de95cf0c8c572c1d70c092b8e1c48ae18332156256fc1450ab12b763e488d295b703cc1a64ad9842e0d2a56bc3890e621e6a56ac7c5108e0c92569c7cf11412b4630285ff0c42080a555c7cf15552aee00481e915752b3e1dd8aa8959b0eec1dc80689597196c33082ab096601a2564c7e9158f0154562c7b90fb92b0e35d861295831ecc0044abf8baa125432f4abd80122aee02a87b3124e1f6a55cc743156f0d2c55ac919156724e44284ab1915a2abe3e78aad92321cf2555c8d90c212aa634e869b00d12a9e2498aa58b4a155a551c3e10ef92a8633b8a9f874e1da254ec21b043a2a6e00480710f6e24a43f44a998fd201c254bc7c712612a56396873f121624e448c4a938842107c32c4a9181be149a547c02b015e058c0a3807300d1) (ReplayFast.packedGroup 6 0x270429f89d513a2140421b851d1142330e3e7890b191931e64e289cd197a10060eb809301220cf41a082fb07220f341a6834b01d208a408d84010352270261dc7c313d215143e2885318f227241ab89c518762734658c3cd191f0c1456c4c3b8f8627a44f085450f8a214c63c89c906b227041ab89c50eb21d5c62288ff1002075c2ed8095061e03cc65a80bb067e0edc61d89e505ce21444e84c8b91462d1a63cc75903ae025404881e7138a0d6c12789c1041a0bf463a4b71886e2fca59ec2290df12a5e04a809104960954106862315862792451ca9711a1223627a86f690a313d437f47c396e2151230ac6cd0c2515164f0890d125a18544e287c313d2228c2a2836307221d0c48e87c710da24643e7885103ce27242df8c8b065a0e440eb8c8f076e1cac4e683cd0f970d2c11484028a8b1f0c4f48615138a1d0c49087c9111a24643e788510a8a079c4e4890d03ae27842df87cb1382037c19f89d105f60c3c59e89cd079a0d341a585310456201665884708f971f0c4f48615138a1d0c49187cb100a24643e788510a8a144c0f389c903b624340eb89e10b7e26144a58cc3067e0bec59e850b0a1a03cc1a78009196a08ac3d9810d0f6a055463c4cc7886a178a662c42d08a611c2661c7c313d233063a18cbf92461f2c4028cbd817632ee0798cb49973142c5604cb78b06155a65ac1a90211228e2a287c313d218544e281e71392075c64b89c10e86246449187cf0f96214440288a306720d0417d80bb01e60d3c115810a996703cc651c3cd0699228e1c881d70c2a27140f389c90a8a325c4e087c313d224b465188a2992f024c04880731312037c19e811b0626040a451cc8b13c115163e18615138a079c4e481db03ca243446788a313c2275464d89d503ae15142df8501167a26144a580870aea15dc4f680550fb61ed43d98c8f192e0ce421883b700122734186872c991f045c647833e996310a42944caf8cc61dca656c2170c2d32ae2ba89d49953274462889d4994f1474652c5770a0a141c55e4ab58e862ad41a64ca3876e27340d48ca18e8a24743e383cd10da10125b9c7cf0d9a0f645b94c9f86220c4c00e4c9b8b7e19bc21c85e28f87233c4f085bf0f86326a64ec85112721ffa64dc5e30cc619b433289ed193332444f24c978b7e140459e851d01760cf2622c097012a198c3328c449927116c29c4c8b93da2d1e33687688f8727442f084290c2a27140f389c903b60794496890d11ce075c4f085bf130a252c04b8095086e10d421689d50a7e27040228b4713ca322c3ab87590e461ae407981a9021a1ffc3e78851115a324c39583090c7214dc00484c90b0a1f0c3e04c93842e0d3a645c5db00ee01cc02d805900ae322c2848c9313b21ad43d487710a520edc19880d9028e15742ac84990b5e109464ac7370e69322e2ed89e10b7e016c02c8c8b167a1ad46478338992726144a580870a1a00243d987b50fb601542bd8c9113d9322e59e83390722322c648c7a90ed92d1e30a89c5086e275429f89c1008a178427a8b46991f0edc4e68c8d860a1cb25a3c1a9168d322e3b489ec99131e8c3b64b4781e60b9c08686ff168e200a643c5bf190b19942f14c83834a030c08447b792521eda640c1a715932b240384c7f81e614e263ec8390f8711f43e1889a98f70a44145840a98f31fd40664c7581e60d3a30ac9e10b7e18544f286650d7631d263bcc0108d931d64e88aab88b613d437b8aab11f91ee61eb80fb0c870bf41a6461583ae1ee430a44a38c8618ec251847c98df19b454f47b993c231bc3ab89e90e7a24643e7893718e627c43d289ed0f722742639c6cd184d1ee63ab89e90e7a24743e3886d12321f3c46c86f1044e24b446785bf130a252c043866d0ed2178c25483ab0752015460b87db0fba1b4436787b50f721f9c41f807105d231c60d183d7081131be2df80950122092c12a820d0ea627a44e8873d12321f3c46c8c6698db0d5c12a461593c21854331866d18d71db44f64c6981860c92630c0c51715185646789e10b7e18542f14aaf955e236230ac9e10b7e075c4e8843713aa18544f4874312321f3c46c88ad10a210b42ed8097012a016c02c8c170d721c8435a8c6118cf116c30b4c6587261012630c6cf18c2183c36689f10d9e1ae44c2894b010e1e7c2c18aef0a75318603a807307960fbc63089c918c70edc3b84c61930a252c04382fd15de0d3230ac097012a024429f862313821c8c127825508b61ae410683570c2a272446f82fd01e61f2442b834e98bf0bfc1c9832298bb198c58d4c5b8cca314262cc6ef0e41315e3ed8054989f160c2c48c4e98ab093c4e24c538e7a27a2628c4370bc5313e2ab89d8989b2d942f14ac18f6a2b02625c73d123231263e788ad188f116c29a4c458e4a2792621c0c5064931065b8892c987f2d642f24893924e224a1e2c41f096211321e1c3c500c60f0a61ec4b7096a17fa61dc05900b6025c35a8724966b258459a82309873160c6154c299852259261bc51d16e2228a61ac90511192cd65958b35111930ce33185fe98630f845ea4b2b804e00845954c2f856e1022614c741171a2d7c48d4c2787b21df2607c3590ebd2f661ac875c9703116c2c78ad38f9e22b429a4847969e24aa118c97904622b4c4ac80f312a200940118b8105fa0c9c423884b109a1f143e487cb104a)) (q (ReplayFast.packedGroup 6 0x195c1c74dbd80e6015c6ddc0b7028d36e635d86109b6f1cf46dacb4108d936ce1d383249b6316f433b8c509b5f1ae432d4dad929e262464f87349b571cf448ec91d123e36a649e8c269b4f0f2c2044da595d222ca6d1cb510ef5368618c87349b3f16246874d9d927a30aa6c6c6231b19366e04b80950d721c843478d998d9a2782597c72d0ef62cbc4874d97861e304a458c91f116214d26cac73d123a247c49e8bfc9b271af46a28cea9b230b9c37e4d8f927e1bf4481c9051205363663c86129b17116c6c4c4f508d9361e18987349b0b1a7c04b80950f52360e30e87249b0316245e14b618e8a248448288df11a522a64548b61064935fe1e58b549afb01c43f4892905ca1f7402a4d7b88b62f726bcc66519c135de361845b1aeb307c3bd4d7381e631641ec8d09069935c61a486189adf1ca41a54d6d869a2bbc1a547eb8fd601c26b5c6b915fe305a6b4c5090b0a312a6b3c45b1acb14d44598d63920a237c3084d618d3e334a6afc61f1389357617e8ab49193232c4644d5b8cca1792585cb0b0c7535660ff83629aaf19dc2f14d3f812602441ac853f1a7d355633186009aa71e4432c4d51973a23026a7c9e10dba1c8257fc6dd0b8a2782485c72d046a2bfc4854d4d80ee01cc2d74d4b8b7a32b26a4c7290c25351e49a884f0645351637b8d43926e350649c88fc9a7f037c0924d3d8d862f0a467c8cf163534ee35d85c50c2134e61e689cc9627175c5894d3785fa0c8a69ac3cb0f3533de2288cf69a6302ec6984d3386be037c1b14d318852149a697cd010e6934b60f38b1a9a570f643c14d298ca60e3a693c6ef0e3d349635c877a8f8f23743e38d23927a1dea690c6ed0cb1347e33185e29a3b085c396861316fb2df44864d1b842e34661ec8c2b1a2f0d2c68ac93d10ab247c42a4d13927a344648f88dc9a1f1d043e7c9190f9e24dc6154d0d87260daa685c059129e071c1014d09916a232c42c4d07822e044c05c4d05991a0d2c486892f10a5340e3e7890b0e59340600b80190bb133fe457892f121933f60f38b4299f718744f2821705ce08da67ccb9d123133d62808c5899e30bf41924cd7956214da666ccf5064920161db83ee8f8b025c04a86dd0d1e1c823e1c9e10b7e10043e287c30bca23343e788d9100a025c04a87a70e461ae43088ccb88b627423e1c6650f862792622c2e70df120164f889e10f8a10042df85db012e025403b80750b1e335c4f287c30bca23343e78937199a025c04a805b00b21ea43bd86b50d721c7a3e2c40113c216fc3e289f10b1e335c4f28c45199627423e2c9d1100a1d4c4f085bf080227b433685e5119a1f3c46c88cf0f8a23fc67848058ea610044f085bf100a17945f2c6630ed9201646687cf19f227445f285010a12275440289d899f31d4c02c85db00b61ac43b64c6b8aea31aa67bc6b90c2133d65ce884499d71af43bd4ccb8bca23343e788d91995335e2df866519d5201639b853f138227442a285db13c201cc02d805900ae253c3d388050d6a14a43b88449083e108400c855d0e6a0dec0a348058b7e025c04a87250e42188c35c89c5008a116c30888d90f9e221c4024c5981e614da622c9e1012e025403b80750cc61f0c3a98c5897cb116c3d3873713c216fc45688d90a6a18442c186b90f311f0e3368c450f5227b22a2c40113c216fc05d854513821f0c4ea89d10a0210dc5f24cd196962c723e1c7c313da16fc29f89e90e7a246448d87cf0f8a24dc46785e50cc619944f28cd918e627c23edc3910ee51f0e2df866d0aea275429f87c913d1151605d840119ae1f0c668854513d11ed61ab875c8a8b27842df840113da016c02c85db0d6a025c04a85e5119a233c46887cf0f8a1f1c46c89371002230c47f8931168e057c2bc89d119e21d4c3da89e50e3e1e9c35c85448f6b26144a5808709ea214437b82b7051a1afc02a87db0f6a1f9c0d48071021206042dc4cf193c233c44f28cf389ea1aec37b4cf180b601642ed86b513c216fc04b80950e421ae460b4cef80aa11f444987da99db140454a4ce38f461dc23e1c7c319c61dc2675c6bd199e1dea674c1a91805339e3a089190f9e24dc672c6cd0ef5338e3e185db00b6016467189e90f521ac43b94ce39696335c20089e119c316fc2f24cd78f862784331866d0ee627b2669c7a50edd1f0e4f083910f8627a466986630cda19944f689e519ae0edc4e68743123a1f1c4368cdd19bf33644f84cdd87a6336e0d4840499b31e943b64cd78f8627a41c880bb0802272466acaf10655334e3e189e9080233464f08c998b7e1f265a585e48f870e444f087c30f92198c3328c989877176439a4873928610143e6c7cd10e51f261c887c3080227842df87c91876333e49b87cf119a1792666c6ef0e451f2620089e10b7e1f242f288cd0f9e23644e8845b0c2e184435d89e50c4631e610b89c491a7085c30947c993a210044f085bf0bca233446987cf0f9223644258c790eba1cdc4f88ccb88b63326366861098f30e4405d83350656272261dc7a90f4627944f88a978d7a309a3e1c40113c216fc4f6866d168e24c43e388d10bc9151661389f0880327842df81d70a8a1f14400885310d6236c3e189e918762a5c4e281e713921004187833d067202ec1db89ed18f232ec4e04c798a7e32aa200c5bf03ae2a5c4e281e71392273420080bb18f2) (ReplayFast.packedGroup 6 0x7201dc03b003900c6018801c90cf251400e407d80fa007201ec03d0039015643380548013219c004483990ce20e2410c86710411ff643387fc80e322fc03847bf917e1efa43ec8bf11311f6645f87d88fc323e43f047c191f21f023dec8f90f791f5e47c87d68f77245c3dd481d922e20723fcc9170ff11f5648b87d490f724a4477487992522252418c9291061206e494881a8fef24a43fb482f924e20ba40ac91f1029204648f881090ef24bc705441d925e107214bc92f052d070649781c090eb24bc45c485f925e217a3f7c9390fdd1f9649c87e48fdb21d43f640ab90ea02aa431c87510c5201e43a880689a7232c26947f391961fca41dc8cb11691cb648a872c902f244c3964815921e1cb2409c9110e59134e44e84d2883b21e420e481190f610723f9c87d08391fbe43b841c852f20ec14b41c1902a07023f6c81703811f9640981c0830b20440c240ab8fe602aa038c7ef00e11f863f6807080ab1f9402a47df8fbe01523e0c7e100a900263e080088f7f1efc00447bd8f7a00223ddc7bb001137c62de8df095df00d45774a9d806e2a72697c0b71a5d3ac60128eb09d6f16f470e4e9b8b9e3a6a604c69f18113ab635d8c188c37171430d4b93861e2e4a174c08d05d1032e01180ca819b008c06641eb804a07aa0f6c02503d910f6013843c8877009c21d404980420122023c021008d13de04784f68097008402540c980460322734c29b1cd1385604a8eac8f8b025c70a44fd8f4a1f12231c09709f90106020846288cb0104232444b805e112a027c03b009d13fe04b84fe89f7025c27d40e38056038a072c02b01c90bce04a82f285ef025417b42f9812a0be20d6c093035906be04981ae809b00ec0264b1985062c62080c03d020103fe01e80fe844700fc1114103807a040a223c02f088d0bd604a82f4841700b410541ab812606aa110c03f0441089601f8224889b00bc2264449805e1122227c02f089d08260168208840b00b41024207805a081a101c02d0405039e01580e69be712c46f943c5805e0f1275ac6210ec13ace0f881fb04f13ac62de85c70b921ece00481ed0f66249c40c4eaf8e520c1c0f585e49d5b0a6417a4eab8b9e1a5c3004ea980ce0f22753c589172d3a962498556965b350c3be490d925e24345964ea38d1e1dba750c4930cb1136638e84d90e49241624984e491d72414475492d925a1d0274fc64f0ab93a761918849923e2122745c59914ad239e18b83888fd324bc47347dd8e6e1e6a369c57b0da601c43f489290fba3a2c33a867300a93a6e34b8659096217fa496c92d12353a660c983889d2f1a4434980689d2b2aa43b74e9384da0e1a3f3c7e700e13a4636186fc9d1f0a7c13c4e8d88b638fa745c769075e0eb42bc80549d130b0c160834a9d0f030c1d783249d0b057419247e380aa22fc3f14e838b32142429a4e818cce1da273fc42908d939f602182db04a939ee17e80f3069e342429d488b923e222c2394e3b9c761bda73cc6c314b939de2de8a588f6f1edc0044ac580aa2b1441f4bff97fe0e1a441c917110539d615a82b3069539ce1c883869ce30e44737c0bb064939b63958c58910324a44404e6b8cca296a073c0af02c6039a734c1c50411399e0e681cb070d399639985cf0ba6398e13c83869cc303cc4fd4e5f9662316272ec8470ed124b6497892d0ed1396e35c87a09cb3086c2e486129caf12cc3594e5584ea0e1a729c5831785394618783869c9f10a42f34e4d85b6392e106824a9c93050c0cd4e3f9c7e1842723c6210eb9391633b8e3c9a831bdc46ccd4111b1237e48286b911be1862721c5c514b539062848a569c7f1c9c29c4e3d8df238ee3b48e39970623fa71bc38f070e05945654e3580e21f9c3e84beb8cc61bfa357c6a317d51ab635680670d5d38ce03887e71079237648f88dd0c2538c618283e106d538be03280630d612ece3b883f38ab2155c155816515fa01a21f8c3f300fe0fc2456c1a918b210145d988ac9c5b116c39e8cf90a7538ae1f48e298b461dfa6a2cd451545389e30c8bb997722372712c2d104f1388e2c685b9098214d2710c06500ce0f0270fc4f50d76199c37b4e1d8e7e2d3430b4e1b867a0ce40b580e49c330e6451e4b15962a385e01786029c2b12dc27d4e13860a38461e6834a9c1f188c3da4e0d877e1dc2705c90d0e592bb610b85c515d938260f986009c0f289c2b08a249c0b085c6f086109c0706442ac4e018d3e1db25e6c03f179937fe37283eb0f3537f6015802f0a4d37ee15183c09bf315845244df583ce37d46964df7936a02126d0c0190036368267fc1650ab932366468cff18b12df622d872d16fa18423f3c9270fcd37d65ac83229be7107c24c4df18c2230942f14def805605ac5df4ded8e5a33fc29a4c0992de30245144deb88b616146b24de9805600bc2944de78f621e6247ac92711e9233e49788ce9bcb0bfc1914de39b4a14d26f0caeb0695374e3d18dd29bbf1cdc3d3875a926f24e449b8c2c9bbb198c6edc2e70dfd355e2de8d569bb3085c30c4dd791fa36426eac3ef0f41374e39b8798993f253c4c48c9e914b247c45248d1923e2342401c91f1005358e6b1893e9ba3079c5914dcf880a2ed41a64dcd8cae157a6e5c9311b93247c4454dc78d72309a6e2c5c50d9a234a6e1cb7906a1370649888550699216e43a885a9b7f))) (q (q (ReplayFast.packedGroup 6 0x26827e9c4f51b213f46282850715813f3e2b08a129f9b1b343be4f8f9f1e1dfa7e5c66310a13f2628887ba9f8f0f846474f2d8b123cb27e2c68700aa23ca7e1c93d1286212442a87cd07a60e4c2018de504523c9a6c9c66509ea364a7e0c1e71f753efe35d8c449f7b10a42904fbb97822f142f38d31064d3ee63a08919169e3ede3668aa29f6b172c7d9c50f10ed3ec610a821115353ebe1c983249f5b075c3034fab8c0617fc1548202987b30f427d4fa987363e9e0f183229f4b0b9c4c44fa395d224fc5514fa18a22143c0978a9a9f0b29ec27a8a4c9c0f224c62b4b9f973e3e147038f6b94c215845364ad395a62462703cf331c0e3e447948f6b05fe295c5338f9f8a022cba7b5c2ff1f223ca42848b2f1ed6285a7cec5011aed3e6e598877a9f0b2e7c7948f85146228747b58a8c9f33041c5ea4f978f9a250a7caca851aee294a7c2cf291f0a29bc51982ff0a123e4454085c51eea37b27c9ca811f231a543b64f859f0a282c1e98bd51f1f24f442a8c8e9f1b0b745644f8b8b8a359a7c4c61d0c013e1e17384029f0b3ca44c7c2ff0a26263c1e9839317aa3e0e49e893b1286212442f87cd1f030c941b58cdb080a053404e81710266032c3fc880c9efb0f841a6498f85fe144c2848f7d12aa263c1e9839317aa24f449d894310922fd440a885f0f9a14d41b4836b19b6106c0df812d02622b043fa80cb06492cbe2e286cd165d3dfe49d877a9efb142417f851307a60e4c5ea893d1276250c4248bf5102a217c3e68de5064a14d429b836b19b600940ec809b0072106c7bdc12d1ea53de63fa80ca9eef1a542ff4f7588b629527b9ca5505ce21427b8c73f14d53dbe22184269edb142454a4b9f9e522e7c50a8a2914f23dae17f8ee3127a250c42488550f9a0f4c1c987cb1bc93da62e28a709ecf1b3453843e387ca0f8c5644f4595e226825cfcf291e8a2e7c5374f5381961ef43fd48338f7620cc1304f458a123d145198a0b14623d4c1e98bd51ecb24f47b1c30510293d4e28487290b82170c2df8a2b07a62f5449e893b127e2fd442f89031ea614d27b0c13115793d4e4e3899312b21dc43b683910cc61a3c1b58369145a04bc0988c450f76133c15e87ea9e8b142417f8f531e893d7e3fc87de9ebb12b462b4f5b811e022c2dc4f5985fa21da7abc58514c927664ec80150022004c44e4f5585ce25fa7a9c5091e813d462de8d029e830bfc2de8f409e9f0bfc43b4b9f94262e7c5134f4d8e6e1e727a5c7bb10193d26338892e9e8f17245604f45943e3cdc49d8ee29e8721dc49d4f418e5a213c4d04f3f8ae6315a79ec7bb112d3cee2c28a269e73161452b4f378b7a21da79aca370ac228e2799ca631e6315845374b9f87a62e7c4d04f2f90162a62796c74112323cae5a78ee293430e4c4d04f298b1e16145374f27860a0d2a792c2670cb93c8e2b28a6a9e430f341cc84029e3f09d471b4f1d89e613b45644f1b947a3c661e6836a9e2f244c45f890f1e2b1d045c2cb85168d3c4e079853a9e2315945374f0f8d5e01a422286049e1b0b4416a81d49e1709d474b865a9e133a5c32c4f078106136c330898d04ed3c1626f84db084d3c0e03c807d0b553c065018e1f13f13bfe0cb81009dfb135c2314efb9406376c4f946158b8a185277cc56514cd3bbe7778ef7950219b453c4ef595022a1c779c6bb0c713bc60c981469ddf2a047728a789ddb15144ee4eeb8b7a3ba633685e29dcf243c45f8ee58b7e178a765cecb14f619b45394e17805a385a771c3e10efd3b8627a804508e5352e53c8d4b143d3b7e03f86ec9dbb138c3768edb80fe16ba76cc5d70b5b0c4439a45a98b5a02042d44ed780fa01e42d74ed58e0e1c3432c4ed38baa1cd2768c19702053b3e188873503920ce2766c33b06820c44102404f8122013a765c6670cee29c2764c1470ab92a3e2e78443092a14a432c898d0aba1a5c5474ec78016003418c4ec58aca2992761c0f313f93b062ea85d700393afe2b2889c9c17107c21f8e0a9363005c18989b09d7b0e7c33b89b51d772f843b44eb980ca051a757c02d00560d02734c8770c2e3856298834e9c1719644c686b6937b196c4dcc605130f07144c349b583ce2c924d8c0d9067a0cec1538204935b05cc3f349a9892a12344d2c4490a41268617f899d83ce0c8a4ccc3cd080526562e7844313231254213498d8cb20a7c33049898352102a4c3c29b040525fe18283cd042e0d2c4b5cbb50805252654985cf088a125c32c49458aca28e249cc217046e3164024492f83ca2c6a494c2fd1d5d00764bb801c922f259c48b491592fe2452489c97b122524464c18910921f25cc48748f992c623e2477c95b11dd232e4a988ca917f25bc45f48b992ae22e245ac95f116922764b5889c810b253c0424899929e226244ac94d112900ee014803a8063251c0184867803e219a493c02d1cd1247e1628e14809f00a4027404d80520132024c0890091011e044804680970224025404980660122023c033008d012e019804a810b25240424015802a0212009c013010900460088084803b26c400e49179342007248ac9b90039244e4da801c922326f400e490f935a007247cc99d003923be4ca801c9197263400e48bf9352007245cc991003922d64cc801c913b269400e48999312007244ac987003901ee03d801c80f301e400e403f807e) (ReplayFast.packedGroup 6 0x3df61828f7ca0f30f4c7955077a0ee28ca1b6c36906da0c340995077945e282c83ac30507c22ae610b8ab8a0e712bc27d4f2b8732336a5cfc9c90022005400988ee88df07943418b1a80db2e7c237806d1e2113de795892a80db11bc5cf806d0aca284a036c46f173e0f4c81884f70aca144c0365067958e419a818c565106b15d452b446fa06220d450f89ef1302152417f8b9f073e0f342bd846f108a213c559885d126a0dac1b48769051215e4838c7c1101e0d34837c179014604ca237ca6320da2a2c2bd82ff073e0c942378931125624d442a885d0f9a0dac66d809d01961fd4404834d02f204ca237c39f05fe0c9405d857b13de26ec4c087690af21494294853f0852282452a80bd008a4104285845308de3ea43f188371bca076417f836b06d240e4035817d209637b2836caf1073e0bfc1928fa90af627bc4c0857917521f7c43087f906d61d0452a9039013a248c0bc817101962eec022810ca0d7116c2395069857e0ad411b506795324196275845708e5418e0c1858d15314186275846c88df21846e48bf508de417e2d88534883731041cf857b0ed215e4578839f14c60bfc5d4886113de26ec4c08de51f520c940ec87df0fc602ec3fc88370a5210a43a08a551236248461a905f0196410402284710836106443b505f813a02841b788770576412a82dcaf1064920d68188549173e0f4c41a905aa0bb004c45c505b92aa270c17f839f0af6163c3bf893d127621245c1885f1bca0c941b58369050a06d404e85790fbe1f8c3e0881d106e203c0f68133168e01ac1305059909630d42364b3f8026244a41ac54905fe0e7c2bd806d126224ac424885d169e37947d4832506d60da43be877f03b2027415e8595106a04ca036c57b05fe0e7c3b48579167e163c3bf893d12762504401884910be232459c8de5064a0dac1b481d9013a3d6c56387df0fc601b244fc85f06d513de7fb892a80db40e444f87f9106e01ac036817902e2032c13086670b72043402284f6967f0bfc59f4f5f9ebe032a82bc8a30ed1415604d850d0a6d414e2e78604a0a30014065504f8d9a29f2826c4eb0b71412e319826097df008c0108beea093123427d50478a4a297a822c475139d410e4268bbb021541066f28fa9207f076455e503d8a1a028c29b503b8886148281cc2ff1f520c943e0809d206f203c0994e6f9cde149281ac84b206720a411950318aea2e7a59fcfa905122cfc4224fdf818e0ca27c7cae9102533fe2678534983f168460f8be6973f2e7c67f8a331462282c1e98fdf1f1d40be2df8a2a9fbf27244ad8fdea05b1b0c516502b8b8617043db501f8b1e401267fccff203e2a32814c5050a0e1eda813c5cf0c0140960e58276a0471eec0bc880d0265407e50e8fc387a63f0c5ea4ff7969e2f52797c825046533fe67f8b9f1e5e3fda7fcc39320113fde1e68a1f1fee2a2c4f7898105fe15241c98501203e3fcc7d48de5064a075c0608ff92046268453c50238b76408430086950b8a2a02810c61d1eaa2a1a7fcc39305fe2054430886d06d6400c7fc501f87260bfc4228bc515662174435834d06d6400c202840301f205341708ff89fef27bc4c082ff0a921d0448d8925178a217c3e68ff31f520e4c19280c11fee0f34801813306d540761b581270ab1406e15b82c10465406620a8876a02f0e44093836aa02b3f5454c5011976221823e5c919124a2acc3e687ca906b203c41a86cd04c1403e2148604a01b13bc236500b81821472797d00b1e5e0d94808900d0b061db4807866320270bfc1c98df4a01b402c809900d127a3b8a809cfc303ce0d9477185832022403c3b6501180ae01641e08770a01f403c1f94b2782662c9c130500f92de1a5434f89730d7a25da797cf2f154624f4806c84918bd3cbe551900b201a164c2ca83d3127a21247f981e70a92403c4a187cd07261014201808b05ce3cbc4d3869f135d403e49e88491fe624ec42f81e303b20bfc2a4876f07220c941b58369018204cc407883512861f3449e8d1108060b74114861504c140368058fc30ef5402e4e289571fbe3fea804c0c519b6401e5e583249fff175c135865a9ff70f4c3bf89430f9a24ec42f893d10920e4c1e98955138615246f290031ffe3fea802c5010a6d400e1c99001834610127ffc39b05fe0a141e983689ffb03cc4f94ffb927a21247f9893b10be0bfc1e9839306d60c9404e8ff982663fde40785730f813fd628088149fe70bfc1ce8ff1818e0c92797c9430f9a24ec42f893d10920bfc1e9839306d60da41928403013a04cc1588f2e9fdf0054008803e9fdb172443b4feb90622a627f4c5cf0d3218127f3c04508e93f9633c84f30ded3f8e0f38af11bc93e060f385ea99ff2e7c2a48cff151a163c7c08ee29f071b0c5424f8192861f3449d885f127a212417f83d307263e0267fc36519fe27c45d98a6299ff33fc4ea89671f063f7e2c183f38ee20fcc3b64f8385fe15241e983931f061dfa67fc3651fbe2ece3b8876d055637a45d98cff0d2a1aa4034816502d615742948fe189b637ca7efc7710eda0aac1b2805707813f767eb836a99ff1dc43b682ab1bd22ecc67f816b00d22bf42ae80af1de133fe1558de90a5212e42248069083e33fa7edc5c915353f662e28d029faf218c4a14fd58aee15cc5634fa985fe3ea228cc3270e4e14642f34b7f96fe)) (q (ReplayFast.packedGroup 6 0x28248b38bc5174a0c9256ac34d15aa214a8b9c60314f145c63a88a0922ce03cc546916b1eea1484531516f879a29128b6c73107120e3c14e83c8a2d70bf46d94f758a0221145ce8f750a7145a61c4829d071d459e05d80c50a4e298a8b2c0bb018a1494531516385fa0e9c6fa516187323d528afc6f716932d2439f515d857206ec12f515b97460e341678e8ea2b307fc30051578b7645567de85e2a2a731148a8cbc111fd06961d581a50815453e1a6913707ae1f9a8a6c8d11092452e2f291498e520c8a8a3c49f087543f687e85e2a28b07fc34c869706720cf40b580689577078455d5143875a45063418768967b170c1808876868719dc2de86c3167a1df41a1861111b634445c189010ed20fe437c43438d862cf43be877b0b7a45044808d1117ae14b41a18814a27f00e489f51418d862cf43bd86770b621bda59ec6c30b7a19dc49e893b127e23446888b8312062c6c2f18be317ae2cf43b490c7052206cc254815f0fc6207c54f81eaa27f2b1c89c513d91b21be289dcab31a060d341a585c701d603bc54e5139899a060c54c5137869a0afc1a744538a16114c29c5135817a44ce1818324a2632a04561c5c5158544be2fc85fb097544b60098015007916762ce8be6a253142489446338c660dba895c50b0f6d44a62cc8c46a24f16845f35045811e022482250ab885242aa892c90d16dd448e05680e2a2431ae45e1511f8176416a88ec0c520b5446e0da828504c135d636484571ae944660dc81ec99af140466b4b7596ea24aa6aac1d71aa9445e06087baa22b0af454c5043804600841188b3920862542889c807116d444633b86f6a21f098415786eca21b2024837510b8e7e2b4e2808ad2a213218c49a510785be100a882c2ab0781440e6888bf521e935e60f38d7896c72d8c28e510188b6291a87fcc8717d233aa87ecadd1025431e04790c6a1f71b2c3be4b878d522e1a219c43308d943e601c80350a7143de35e877ca1e31f9c7efc7d100910e7617f839d1fbd1f2e7cb877e88372684532406d883628cc03687cb0b1e0f4c1cc8a0b0efe24f44a188551b921f342ba8a25144641e44fa853f0a4210a487850f588b643ce30887270a6943c620284031e4e16dc1168474a003400454c50efa1d643b20d0c4f50af216e42bd81a0a1db15ec2bc8c56a1d70e84873c67f0ed12cf65eb8677167a2c6a872c42d0f6d437614987689b1f19d43b4406d883628cc505806d14621f2c3d48a2d07a60b9c51184f521ba363c3be50dd8f5228b43618a329bb31b0c3be893d1a223762857c1a90811423633d86f8a0ef17241088612a0db42bc32d5067883e40e6258844898d3156484885288f9741dc20dc06d131e1f2c50f841b15160e7c6348a7903ce26d4425884d109e2f1456e88c9126a21ac2bd876920ce40e450450678aea298c29f852108522d0a81cc9810af227bc3418ac7137606a479583cf07a22a642c6904d14a931a650f841b15160e7c634884b109e2f1461a893510d615ec3b4857514c6198c3b289f1130640e4504853f0a4a148406980dd0886111448880690ba607dc300861d0f5940e652a8579073e287c4f789bb130201147958989079e0f44170906698d331a47d4c57514c531a67d48a1f08362a2c1cf82ff13de26ec4c0906d0a7e28242c285910b1a3a1c2bc8c6920722a641e7908ca0db0e7c17f8e6e9f531d943d686f1143e106c545839f05fe0c9452a8fa90bb627bc4dd8981204214fc5048e87017a15e43f1904111e2142c22985351bda22bc2e58b830d0a1da2810c0bb0a49106e2ba8565083641b23e5c98f143e01b454687cb0f522a1c1c982e720424392825cac720c5408650f87a9150e0b9c1c990dd143e0e4c6f281d705fe0c9405d87a9150e412c53190e710d214047ec8a810d2a173c8108600a1d3116c23650e7943e26661738998a097412c50f50e594f243744d050e38faa1f7a870c501188d437e0d480caa1bb2f144358998a1b714d486ccfcf08d9412e17385290a4a14fc504898910da37248254fd985fe3f62255c4f309561bda807c1d7201d1f2e4c78a1f15160bfc1c9873f12362f1462f83cd0f95435e22990c8a15702ec294504b885242ac52a41bf837e412a86ad02b0bc9434e4248324a1a301a4258855ca19f13d450750cd888e1812865c6d708b2358c5f350c98a1614d2171c2e30cfe1be2863c08d0df943165fa853c9ff7023c78e4fcf973a221a4c7cfc3131e28442c78ffb1f9d263e2c7898ea187142443b50c18a0214d285fc56114d142f627a86fc98d331a47d48ac6a1770e4c7c341a183422b2285ccef10ab942de2c18558a12b42542ab50b58d1a17fa859c7f9019542c64c3865ea15f261c30050ada0de0daa855c4f51fcd42a64178260a14f29f42df8a74a14b0f4c851c39319b5428627a909f82b216e2278c4f10cd21bda84ec5d70e69426e1c88caea1331b3453f5097808a11c284ac1930ab9424e25285b8a123058c05780e2a11f058c294508d85fe0e4c66d836b2117217c4354e8585fe3a12844c6950ee53a161ce8e84a10f2ea44305085895a2b1a841c73f12322acc6474faf8e82031448d8bc51f5d420634a860498d30bfc1ce8c689ff30bfc7fc507f845a186283dc04708e53f1e12b865a80db01b45198a0b20f624f442a8fc6a0fb0e843b4828906d141ee0368c311465) (ReplayFast.packedGroup 6 0xd34202840302fa0af40a6828315322b1c405856920dd474e007800d00162d646878912a3a3003c006800b16b2244c8cfc1a9156b2eac202425ba39a003c006800b1d5e0e44187895f0e620bec4a68947005600a400f8061156a1e743cc86e50dc61b740428973093205bc0c581950322157c08d889d11961424079834d10a6216442f883b06d20dac29c825d04b604c47ba4ab5a39a0174015802900163b4455a919f12a5473e37286e301092ad6007800d00162d6448982fb01e62ad28e6c30f12be003c006800b0e6200ac01483cb07c2260c3cd879d0dca1b8c36e8583010a25cc2d3818d032e171444e811b0a12323446551cb9fa2472640c81eaa38f17042e18ac096c7079c5b151c585ce085c89e861296c710dc58e83270e4e2d8a8e1cbe50bc547061ad875ea37f085c11951bd9206214275dcebb064946ee28085bd2373116c40b883b18fd313621b85bd1899333628080c5199a31628dbc1e705ce45344368402a36b085c45c51b381060fba8d8c61701e23ec28d7c677003946b61a1801c96b337a44b3800b001a003c5ac91ab8aea24528d4c4391b9f10c455e4b599b9e260c007800d001646a45ac88eea35337a44b385010b1e0bec6b9895300ba00ac014800f001a002c1ac8c2b127a2fd480280e9023646942b0889c96b3373c4c18de912ce14042c782fb1ae6254c02e802b0052003c006800b0ac222748d291a9023604743ab876d0ee2198c1c88b58a3533b44081818f0ab146960d58187233a15628cdcf8b12e53b1e2e28d649c2f136c2ae4dcf8f461dc41c8876d0cc637a44b385010e620174007800d001646a46e7830f06e623bc3ce8ed1233a2d6446580f3035231648d288b696b30bec399802b0052003c006800b023a046c3ac835b1c2e258c45c896f03ce10dc1918b590bd5373e398805d001e00340058ec7065a466c6e788caa3531e8c3b88731001e003400585830b0a374c3ce889d06e60b5c8d3c55903220fba8d2c2fb001e0034005880710b604241a680c5079a468e4ad830f1169373e7638eaf12be0f341c882fb035203cc6e751a183161e728cdc7a3005600a4005919b1da2467e08d919d831a06aa8cdcdd30f3a0b5c1f781950316046a670c1e919c1466634c869700d1465e10b85c7069e03e43dd519586b2464e06f833aa323019403186b4a31f0e4419f518d8a72462e6d28616a313300423950f1842e03cc22d804518fe22cc45b8829100e216c11b810d07fa0d427e7c45b008a31fc7e784729eeb117c2308a9a91530ef41df8068819f1d2c17e8f750852033c4548a0906b6287c10b918914c61404878505fa0be11b28c4ca1f042e10a417e89f113064614537850921e343c453c8f91150245fe52a85c508b621dc566c8db0c2d22a60678f750e9603cc21482fd159a45fc5318501018a22a428e88a111562acc403834d07f604228bfca790b7a27c44c1918514de14248c4917f148946261e69187a2e20d328c2cbb322ff1dc45adc76d07720eec25c8068959b03cc21482fd13e2260c5ad8a631f2211145408a550b8a116c8be850914de2ecc5668770a2fb14e4755c877115d2d6e17e8ba51151033e7ba874f0ea21cbc5468b5b14f2033c33186011d56282421482fd063627c44c1835d074e07cc0fe88a914c611142218069122245ce06b85249d571cbc5ad8a790e9e033c331860103ae2a3417e831b0e620d6c50f8987042e0e9c191884515660d2c1e583cd148a0e3c1c382a722e5033e5ad8a79151a0bf43a787510e621cbc4f889ef1376260c4c0917d150e4614412885310d6236c47f917f06b6287c10b83a705ce0d3c1a5913112fe08cc37c8237081603a407c80fb07960f5452281d703b21ae43628043033a38dc3008eab1e3e2a6408e829f0f6e01a420680cf122145fe5468f7508521d448bf8a54a30b2e0c8c1ca9f1519460609e855ca2fb2d6c53c8a8d1eea10a417e831b0e9e1d443978a5508b645fc1ad8a1f042e460446d917d1f51460630c86170d721714540868d20d945fe1d3845b05fa27bc4dd8981141203cc4548a6322fa214c457834f226e0d3429c84531e26086c28687b720c545f61d38bc51cdd45ee53191758aea2a328b2c9310ed122a628080c5115214725adca8d1eea10a417e87510b7a43c41ad8a09074e4594192884b15ba178c5468f75085243c41ad8a0901e60bf41d3875116b645941928845109a2eec5ce81e903c227bc4dd898114aa116c63f8c830a1a45d28bcc58d1e2545d641d85bd0d021f7c62b87bb0a16117c29e87f30992453c8b8c87710a52d6e54683a70b7a10a417e8b5b0645459e174840aa1e316f42ed82fd13de26ec50f821703ce2d0c46688d7163e2acc4168d4b0c260d3c11a845b08c23a2407d80f321e13dd617e831b0e9e1d2c398872f1eea2a348b8835b143e085c8b383a70646212c422882915d22acc1a583cb079a29148ba8a790b7a37d433186770466184c54382db0d721c728bac6031f5607dc4c38387071e45ce0b283c89eeb1d3c3a5872f1eea287c8b39173148a45d43b8517781e628228bac21705fa0e441918845156638428b9c74b0eda3dd450f82fd13e2260c331917307220eec6fa8b8714f145ce3a587709eeb1d2c3a8835b1ee9459e0eb81e722e53dd617e8a0901e6459c8ba880110a60d342908a631eea04241fd8324a2eb)))) (q (q (q (ReplayFast.packedGroup 6 0x482e36c8784a4130e9c201520787aa08741a55205874607741914ff1874a3fc22d0c5a108ae14d2901c19d023931961e68c64a4030bf40a6800f001a002c0748103031e0d340ca83cd23ff0e2445a51fd8b061e620c4c189020547ee1e48388a3f3161462c51f58b1a41324b9c00f001a002c8fa8972a3ef09e4324876ca3eb03cc0d482fd129a007c0628501021220043ff8bc515662e74192834d226e401429c85730aee0e8c89f51f38b7a10dc8e151f1842e47be22d8e7aa3db2acc46051eb83021dfa873c3ad21cd0fa61f480ef0699403621a900ca3d31d0467c8538805f00bc016861f0c0d21963e08864a3cb16f46f644cb8996478e208847ca3c3216c1a74fed9fda3dd28eac0fb0a6d474e2d38556a347171c577509b9a06246268ec6bb0b8a3472801c3cb0b061e82714c3d120050f961f28e2882af10240ab840296b30b7c74486fc92bf057c123c15908090536007800d0016053400e91cd12be003c006800b23aa24943e68921120647840a6801d048e1bfc84d8402848f475449188c91bd2259c4a6801f23463f5448c8ab305f62e744a38e7516b216e40d18a99048e2ca25acc00f001a002c5ac891323aa37a44b3894d003e468c7ea82fb12322acc4af834d124a1f348f0814d003a251c0c085b3153210142688391195e457a8d1c95f001e003400591d5124a1f340a6801d05ca468c201495f801a002c007814d003a37a44b3895f239b13d447c495f87b2260c4af873107961e8435c800f001a002c8ea892311922484481814d003a1bf41fe91cd0b711b2636485930ef5257e4af89830b06474a4afd1e1001e0034005814d003a1ccc017802d23c6198c302896f0cca243c4af876ca3a30de413b495fa3ca0e44007800d00161ccc02e802b005201843c6919d0cb619641bc84db092e257c18c85a7079a0cb408191d10236254a8f2c77323c1478e007800d0016478c2bb8972a3c7003c006800b029a00748ea8921120624943e691e305ca1bfc8d185b70815468e007800d00160e541d191a2a3c7003c006800b23ca37a444e89670a02478a8f3c2df1d121be28f2c00f001a002c2b08972a3c7003c006800b16b2244c8ea8919173a160c0a6801d129a251c00f85a70b4a021415785370a6a03ec78e915f099e2a646f48fd512cd4786005800f001a44ea6bac5a11ae9477e1cc8768a3b30e7c49651cd8e620f2c2c187a10d72003c006800b16b2244c0a6801d0ac215d42d8889d122a457c3318773079a2bec45a4ea3958e060454c414d801e00340058b5912260bec0a689830e82246c48c8b5f156637a44b38ea312de0f641a691df239a4764283809b0a3a10dc47c51cd829a260c005800d001e0f645ac8913239a1d028efcea312de37a44b3800f001a002c5ac89130e82246417d85050b82340a8ecc14d1306002c006800f07b22d64489874112322acc5a782fb129a251c00f87b71c561df45ab8e8915313a8e005800d001e3a8c48a8733005e00b48ec51db83d20e8c19151cd92322acc17d821b069546d61608293159105360a6800b001a003c3d2913b9d462452861c2730cb53a8e007800d001615d44b9cde9122d05368ea891921861cc40a689830f360f2c17d8ab306960d345ce87990b0625344a3801f01f203ec1238535043a086c7ba4247805e00ac007800d001614048e6414d801e00340058733129a00bc00f802d23aa246c490891917061fa45748b4f029a25bc30186050c3e198c346869f117225cc48a86150b8a1b3431c876907521dec10a8cc90efa0eac250913e829b0534007800d0016475448c8ab3169e248461a891b17820bec4a68947005e00ac75183d9069a0d2c123830f12be30ac5518b5703023a2454c91cd15660d2c007800d001646d44a68947001e003400f800b06aa232c10d90292275091e861814d16b20d7c6f4824712ce258c21b85bd0bc6198c39084e708da183c8ed4ea3801e002c006814d23aa246455991df124a1f345a782fb005200b41ec8c730696243c10b8957049e0b6c2048403072247841aa88ef074e3a8c48a51e1801e003400581a91195477e17d820d23bb0f641a550c3801e00340058b5912261cfc86189830d7224728edcab3169e0bec1ec834d0a661e0a861c6b9001e00340058b5912261cc417d894d128e007c37286e30dba02144b985c502de1cfc48d892112322ba455986130c22430c3ce83cb1cb208741a680f91ee9430e007800d0016169c861889ca3b31a7c30251d79fa2340c2ef851ca3ab003c006800b16b205f20a6c02f0056002c007800d029a473629489169933079c64c417d8e7a244a0a6c00f001a002c0a688ef02fa0e441d3877112292dce39f8b73123146860f387c884b706640c9838a82fb0034005800f029a23bc5ac891305f605f488e88ca82fb0034005800f029a23bc0be825b13053abe8ce91a10355096e007800d00162d64489873105f6017401580290e8224644928ab3173a1f3412d811b01d240142c1879d07960d3212dc731033a10141e5919d0f3905f6007800d00162d6448982fb223a254c007800d00162d6448982fb005600a41ec87411232249455987cd069a1014074819d023505361878eaf12be0e448e6825b1306474c6f48967001e00340058b5912260bec4a68947003e1d0448d8919124a217c5a78ab30f9a38c41b4877d16ae) (ReplayFast.packedGroup 6 0x133c0ac8966845f003c006800b045e23e24bdc20f0f75259e3f38f5c92a70c242838876845f003c006800b12c6244c3a0891b178208bc4a98967086a25ce2de85e292a7003c006800b12c6244c4a9822f0fda1d0449287cd0806246c5e0828b1635259e3f6800f001a002c4b189130e8224943e68953080608bc4b38085801e0034005896312261d0448c8ab30fda01744ad8f27116a24b4042422f801e0034005896312261fb43a089250f9a254c202840312322acc4908c3512362f0402e894d128e007c1478159095a1f7c62b881d12e60d441a581730e520c2418387bb085a179c0f5822f05ba11d423884c10fcd25ce25687ed001e0034005896312261d0449287cd12a6100c1478967880a248461a8966810b021448a4967834e0acc0d18029129a251c00f8c57158e1f9c41f82e9045a41924a9c05d12b60534015802d231d061e04d8abc8053003c006800b12c6244c3f6805d12b600ac014802d0e8224644928ab30f9a061c1c88403080a0b6c173819d0352255c4a983550236092c074820d06a11fb6005800f001a0f3445a805d0fda256a37ac6f50815258e02e895b001e00340058967079a258a4b3c00f0016003402e895b029a00ac016833d06ae22e410b8359119603cc1a8885510da0cfc1c88cda92c722d43f6c0852275061e02e895b029a00ac016833e810b0534015802d00c30edc19f405d810a260c1ec805d00c237a44a187cd24490186042898310aa017e49e8c2c80bb02144c1858f07b225cc4a982fd129a251c0158029003e01843f6874112f614fc4b389630a020174429885910aa2f1441d886d127a257c80285a10ae648ac3c180e901f62b1c08d8a99033a30ba02ec2fd12e6254c03080851306017c1ec805d005600a41a680e9023606740d581871bd2250c3e691fe9bd3021461689828fdb02143f6898280c302144c1800f001a002c03089131bb31d043f6c9371231018604289830b1e0f644b9895305fa003c006800b0a7e0d6c4b389631172140456c88591076311a02fc7ed031625cc4a980290056065408e811b00fe017c0308de905e501863f6818b12e6254c014802b032a047408d816f010202144c183d90b1e0bf44a68947001e003400f800b12c6376429f835b0eae259c45c80610a021ae43c1893d109221545fa8fa71fe20d2c2d0857304262b223f6c08512e6254c02e802b0052002c0d5810307ee484c08e811b01060b246ec875700c3258c4b9895300c213ec3f689571bd30d6c6eccde90a811fb6042898307b20c6c007800d0016089c1af87590e46007422d8dd8810b25cc4a9831b005600a4007800d001639d445a87ed0e6e3abc042885710b2240c41d8dfd12ce47dc28083ed0206047408d835b0eae258c45c91cf23361e628e7c00f001a002c35c91cf1fa600726fec7ed12e6254c29f8dfca3ef480418d800b001e003473a88b50fda3abc4b98953005600a48fd811d23ee046a8fdd201010a216c49287ed0e6e002c007800d1cea22d418d8ed1031e487c3ce51f78e6e053402f805d0eae1f743ce91f7032647ea900c08510b220ec18d800b001e003473a88b50fda3abc39b897312a600ac0148103023a046c29f875712ce258c3ce85012337160c62340858636002c007800d1cea22d43f68eaf0e6e25cc4a9814d005600a4900811d02361d5c1ad88b9010a466c3ee879d07120e1c27181932421466e17e919a810b0c6c005800f001a39d445a87ed1d5e00ac4b989530052480408d811d06b622e44b1853f0eae0bf402f805d079202148cdc3cb15b102164b385010e6e1f743ce86b909c6160c8fb80850dd2466a8fbc14d00be003403f819323ee0e3a900c7ed0e6e002c18d805f00ba040c7688195240248643ce4eaf8e6e053402f805d0356062c0c3921b1d5d48964b9895305fa01740158029069a03a4912811ca40703a49014fa787463e9a3f6c00f001a002c489874112322acc17e920705fa003c006800b12261d0448d8bc51bd2259c48c8ab30f7224943e687ed069a0d2c07c922b043648b2917c3eb070d48b6280874112322e744a68947003e40542c68f750a6948ae1d183231fdb0a2c20147ed9bd20bf4007800d0016244c3a0891b12ce140448c8ab30f722e744a68947003e48b407c922b1fda14d2131c7ed0746098a915c741124a1f3448d8bc5129a251c915522d85fa1d0448d8bc5123224943e68b9d129a251c802922ba0c6253400f85b31faa0e8c63d8322a4530304055522787220e22912c19d0356062c0c391fea4430e940d38ab49ceb25cc4a982fd129a251c007800d00160f341c99221122e489429f891312c61d0455a891b1242246449281a703462f1461a8ab30f9a37941928f27069a100c04d82291cea032c3fa87fb0fce1f5c0239064a44b002c007800d244237f448b52239eaa0072910c31b00be01741b283c1001e003400592210e8225ec2ba8ce3122948861c9891b178a37941e6891915661ee417e89250f9a2e74280894d128e007c201828b1cea40542c68b28a43f053402f805d001e0034005838907921e8c0be51ff829a003c006800b080a31941c891fea43b2a641d18fd4a4370e2490cc7a30791438e8718046a42f20740f65215899a1842909c2d707ed48461688084a41f09cc1f5838ea41b0e9c1ec82fd127a250c42488550f9a0c8c1a582292411)) (q (ReplayFast.packedGroup 6 0x142c28691b0a1e72c7c5ce90f283730a4c18f805518ae21dc47985dd03721a142e58ac0a49705042ac4fc98a1e3f22924c30f2325491e3b8876d07762eda706ce0d1551491629485fd067d490e3408cc6a48316cc55a523f8efa2d5c04282b7153148f601380250bd548ee4a983070f7548e602a88f30d0948de2ee9148a46b036407081489c2f385c2ac52339382004c00a80111195479617e91e4a4630bf41a5522d82d6038a912c6bb1455487e5058a2d1eaa288290dcd1112022232908c0950122093c8ccc759049546160d48745124a1f348a2c7db080933062148cc10a51432620790c8a25b10a429480bb021e11a44e850b98cc61bcc3b983910815002e005918496b7002c5ad48a9801622a27f7c00b22592e1e0058b869e3f002c8cc4e9580163a52787c00b22890fce00583f29e17002c7f74f0980163c3a781c00b1e153a5e0058f1e80f7002c03d4e3780163c2203cc00b00f100f6005803c80fb002c03e403f801600fa357c00b0d5d386e0058e3699e7002c74b4bbf8016386a5dbc00b177d2c1e0058b06962f002c58b4ad180162b42034c00b00d12b2e0058aca9553002c5544acf80162b3a3c0c0c5035230240878fd50fa6012a389d2111e0622fc47c921b0ee21c4c489853f0f521e8c465801d1222116c27a81a90b1e2f7c5db85b88e27002c90d87710f023c0c9008529007e42e445f866300f600ec39e891b17822c6c0eb8cf300c603844778d2d1172093c38982f499e7002c39e8921120623e43c0866311322efc554801d19e6243a90dc00b0f023c0c900852911f2484444c921b02d60cc400e8aa901c6243c29f891324332abc75650b9a4223c0c3c092190a7e1d4c90090b90ee1486690c87711e061e0444c921b0c4942e6294816b2171486e3528def089214a290ccf030f021c3431252119e061e042909201897211228ffcb4b190d3c0e005878100fa1a7c34a86a9003a243c24c88f923fe3c0c2ab889d0a12161435d8f8aa3ff002c8ff891311f21e0434a890f0d3e007444c8b870d5600fc03d803b09ea480429484291b73171422d8c771b714806399851f01c205ac3b887570ea60bd41298faa9e07002c03e87810d2a1aa424c8899170e14940b1855d1e0547fe47c87810d3e007434a890f0cc61cf4490890319e547ee06e8546a3ef16fc54a51bd92362f044b950d1885225ca85cc33101c51e068de801d0eda42e444e90d10f46244436183d90b121e0449e850917ea311c47c50d1801601ec3b991d1217246f400e873300fa244c86885290e7a248457491e70cbe243c75688f8a3cf12c424b51d1853a47428e7c2a305e9434657891e6a173002c03c8773239e1db444c8ed70f46244c39e891b178a479c29490d1063222a41df84b12171434600583b906f60eec86851e787220bec05d8331064a23ba76bc00b1dad46f6005807900fa1db43b98cd90f52244c8de85af239f156457d91cd82ca051a8dec91107b23a9c44e417d927a2ec40be51bb853609da86ac2fd16ed0cbe347801d065e244c33190d5001646ec19789130d1e007434a88bf11322aa4331873f124a1f344918bbb12362f041df8031112a219c58d86c503ae0cfc05d80db01c2232c48b81a918f61b1c08480ef202946ee19789130d1e007434a88bf0cc60c3c45a91bb12220f845aa51bb80160c3c45a873105f601e403d8031112a219c1f783cd0e7e246c48c8bc115662e741a590d50d721e842c185bd0d8a183c2f18535082635b286ad1cd22bd0cbe005889915520efc671832e87d30cec19f835704090cbe005889915520efc347801d0cc601e403d891107ee0f6419783e90676058c5c988b511f21b0c766c4f51a890fa600e835906ae232c45c82e7215e23e48de886e865f002c44c8aa912220efc17d83e9065e0d6446587710eae149448b858f0a0235ca1f4c00b12220bec01f83d90d1e007434e807b05ea226455483bf0d2a22fc331803b006222544338e0d1d9a02ec06d83331196092c0d488b905ce42bc436886f10d22344401885512062d3c084810f23ce0fa41a58b5701d62a6411590d49d9b002c01e803f117e00ec76682530ea6149409088f9122e46ec46545a38b460f743c1519b887210c455d4e718ee639c429450819666117c24087f29ebb16f47578e751eba420289dc539099a14da73acb1b125e39d2840cfb1153208cc1478ac69ebb085480d861282ef05dc0844eaf83ca39d60ed8abc9bfb16645cc4de983c20c041934c2f81e604224b3c0c512cd2d963d2879a92cf10dc5b2896698130e8c0f4832a96c7116c4c1c5090b0a14d24bbc2e103ca08ca4b7c6dd0f35256e284895a92cf079c5b187291639258e16d840292b7166429b495785be3fea4a7c5bd0c2525361ee8ac8928f14242c285368fdb140443b42dd8a0214e2117c557037b138c32c414d8dce16943d0408582ea05dc3bf405d8f421c1c3ce402f91b21bf2016c6bb00570b9c1d38e3c80532e0c435400f857e003a00fc1bd03660c8a007c2b3080500362e79080801705344a7802b001e0034005802d00ba256c4b18913005225dc117896f067e0e4400f8957005e198c604892d1229007e007800b001a01744ad814d005600b419f83910fda258c489894d128e007c3a28921123224945748ab30f9a100c20282e105ba085c1a5872906a2185c3098173010a) (ReplayFast.packedGroup 6 0x4a7e04b80950bda1c8c35c864513d2160c94ec73d124224645748b9d21e94a366b186630c8a27a403a80590f1e1cf448d8b8325121da41c883991cca2732944c6451ac61d9402c805b0d6a49e42ba85d70baa275444c92818a4214a406985469ac727446b185830aea275429085290c8a27a439e8919173a246c5e280bb00ea01cc03b854701be2e7c623872b1b6537463228ba913d1358e210805b0892108403b85cf0ba617bc6f988991ba2279404c85cf13c2160c03980770b56358c9464dd1812e025438f878d0e49358e32289e90b762614043894b0d76199c39e891b12322e0c3f490f321de18ec22f825d1581191632289d098d715844ec464b8aca2762322cc6b13e2192c4f284f50c8a27742e789e10d76356c4f687a30eda198c624cc490ded356e70f8c4998922402635c64b13ca19144ee85cf13c21aec02d80770ba21264627877b127a31266888eac8c9719144ee85cf0c3a27842dd8097012a116c32587230f4e27c43668d63184d192e32289dd08b6173c30e864b0be2198c6c289ed0ba6174444c8c490b7601d403980770d721c0c6358b9f153e24c4688861098d71cbc5ec85430f870364294464b812e025403a80770e3e1c943d386ee8c8b31242dd807500e601dc02d85db0c8a27943e18deb13a202ec776845b0bae175444c80d9173e192c63586231ba22712325c07700ea01cc3e1805b1892176c6f58eed0bae175444c80d9173e02bc4e8845b0c964a242ae88cd13b22e744c14c6b812e025438f86b90dba184494989f08f8727544e8864513ca31243e1864513ca4a046248753012e02546358d5b0e4131ae32289e5250231243a9870118d54a5e2808d66a50319144f28c490b761f0c280845b25021ae436e8d650b1e27c2940c097012a1c7c6adc68f25012e2e3ab82528c8b176c624805b1716272493c864513aa14a477680d90bae175444c4645a5022e2c4e486f10bb61cbc03a807300b2016c6ad876d0ee21ac432283b7252e27c41f7879aa52f2e2c4e48d5b0ee20edc4e686c3154624f46888ccb17bd356e3d189f10d86163c5cc893d17ea344487a89d0971731242dd8b8b252e356a94dc7570ea609526adc9e10802356a94bcb8b0b762614043894b0bae175444c809913a2116c944929713da19dc9218ba10bc607a40f0842d25331eec2bd87dea52f1db43d189f1252b1b0c5ef92938b1e1f1a944c5d700b20c6c2ed8209189201d43318d2d251227125c5c9d100b6176c5c58deb13aa23544479291886e362a944c225242137ae93c8528971723544478b69119a2c7c18d85db189216ec02c8eed0bae08244e88b8b0a7e270422d84f50c2e11cc1068045242227125c5c9d10176275421b8b8a9893016c94489d50a42108462484489a4f2b744998aa0989331244f2928913aa148421085250b7601d4039807700b6173c2e989e1093222644e886bb015e15744ec85091bd5312694489d50a42312404b809500ea01dc3d3929113ba173c2f785f11a4d4a4602d928913aa148421085db08914a3e0148404a5133124947928913ba312494889d10b7615d494289ed0d861e8c4f85291a5122774624807500e601dc33b866513da27843d185d70baa27c444c86c319962f7c574893f154627343bd85830b122b7c4ec528998924a24947c9e50f524a02946c9cd251705142ae5289a5021cbc62492890ec21e8c4f8928d138a4a2c4e8528d8ba60254048807500e601dc1ab835b044a2e7c4e083d905fa093c80485f30fb54a2e27a85cf13c21aec2e985d1113202642dd8985010e252c17386fd120223f46888b4f1992184c675845508b216547d852898b9e278435d85bb0c4227444e2928785ce13d437e8901250734444694c498e5e1d6c62485ed0bde1db4290927f995627b2624c05900b649fc94189ed0eda1ac42ea8c49134a2752624c9dd24fe279494189ed0eda198c62489f10d8616ec4e8928589ea10dc37b91510bc54a0e62489f124fe27941a189dca4ff277402d89d124f214844ea843724fe4a062ba89ec9b1b2ee46c6527f989227c44e8876d1b36198c8dbc45b1be13126397875b0b76016c8db89e50c3a27744e892790a42275421b857513da1db433187010bc61e6428088cd0b0631226a7c097012a198c3368d4ea4f71b744f051b78e5e1d6c8db89ed24f617bc93ec521195549ee8db89ed00b615d44ea852124f31084224527395ba24cc54f51b78de21cbc3ad807500e6016402d87710eda17b435886450f3620143b8872f0ebe1db402c86f100b61d6c2f686b10c8a1e6c1e589dd0cc60e4403a807300ee2e7c8db82fd138a0d6c4e09275201249ca93bcbc1115d49d62109200a4e714844ea5271860a3e3a937c5091e862dea936c0b50e6949ae049809100e649a60928123015a040a6afcb9d169e261404b8095010e252c22d8c470a7643cc393850d0a161ae436186cd0dae1dfc30b89e513c205fc3468fb11abe1c7a933c55713b1499634b84410cb213842134c3f83ce30fc4d05263876e3942930c6650c7138563958e14a0732a4c81c525f948a371451e525da1160da292dc2750cbd494e19e833902d6494a92cc30f0672495e1d983b500d1495618885d3067a0ce4300860302d612e4929c2ab00d149461f582730dd2493e3d0924d8e5e196a87dc2b521f546c658f8b9d21e614d429d86d70e4e))) (q (q (ReplayFast.packedGroup 6 0x170c0d985e4a5df199437c52ed8b7e19943e452eb8db21df415f894ea2830e848a052e9a1a21482973c4290bc54b960eb88cf8e7a233c48d51bda37a1cf2971cbc10bc54b8617e8ada934b00644d252df8032038a96ecd130f054b6e2808d02a5a701140d482e709ea16e446288c7104e372448182391fce178442852d1851e0a54205504d851a0ba27c6c5932099366e1ee877e9b1b19b42df8b470bca24de1c881d706711b2e36589c5126e2cb26a6c67b18ad2cb61ec92d0926f24dc596893d17621cfc4f486c313ca1ea46cd4b2d80e601d403b92d713b224dc35c86cb138a0f643bb83f703721b0c366821713ca27846cd868f0f52196432d89e9092a1cfc96c8919156648c479389c91726273249bc6cb138a0f643bb8097012a27b449b8b2d0cee2794969871f0e421eac3a9875513a216f410b8d8d0dae1b6402f83d9130a024c04880871296215468891dd06a2185c183830901d2115409187bb138203bc3f54b2d93da1b2c4e283d900ea1ddc03983f722c6272459689e10b7e1b343be893b17061fa43b4863b07220e6412b8e5113992cb636589c507b235344f286c3165a31126a6c07300ea01dc4f6856513b21b2c4e29163139224dc1ec87770372025c04a92d30e3e1c8432c87ab092a1d1c6d6493793da1b2c4e283d90bb6261404380591296016c33186b70d6a24dc4f4873f123624644928b83169e1f343b48e2b18562d5c0af85790b660ea47c68408926f1b2c4e2866322c627241ec92d300e601d403b856513b21ddc1fb85db0372025c04a805b126e1c8c2ba89d51a9a327c224873518731d34290493780e601d403b86630aca27643bb8c3906224b6c3b4893712554b6e1c883991caa2732969c6b925a31df449e85bd250530e60dc8d4d193e30e4967c74b0e69353624a8d4d0aad30e644c89b119551b2e04b8095012201d436589e525a61ae461c89e90c461c8c38f87a90cc627b496883d9259e24c454f4c398d96279496986b90e7e24645a7891b17820f644c28087129616f436b86d90d9a27844e88c3913da490c7158c2b0fce49041d483ab18ad30e6039807500ee4b5c4ec81b90d1e196432d849525b230e42ac52d980e6015c96c801704ea051a96cc07500b222640a28276a5af162461552d3a5a636ac4f452d387b24b4c3be52d58d1e1db2969c6cb13ca188c1ec8095012201d449e92cf25a327241ab825504a607c411252cf90aa025404882fd24622b6c10689c106b6094a365c6cb1b2a27a2966c2df20291b2e96689d50b1e140436589c118b22e065fa805e8d974b344ea8501044e0f6408289d1086e2e0427a858f130a021c46088fd10d2221c4af85b90ae611d423681a3008e115c3e892bf0fce1b2c37e52cd93a213d496689c124d714fc1ad926aa59b163c1ec81a9172a23042dc52cb8b1e2b6c6848f12a593198c57252c781760c9406f89c8958b2b1417452c59a7e2702961c2c11531382e2218e0aa583483461552bf930a021c4a58d7d85be35f295ec67f05ca1be295dca9d0c2d4ae622d91b1110d4ade36583e70ef94ad61d4867f12594ace33f8769051a1be267fc4d119fd4ac60fc833ea55f0f6c36c877c986710a46194dbd8372156439a830f1b794ab605b8dbd25570c5444c44c38986134437b52a987b22b6a953c4950aad4a965b68ceaa54716f4628511d85ce102a196c32d0e694036376865a9d47171431d4bad876e32ba37ac6f50b7119161828ca28a8b44740628bac837306e44ee864513d215144ea85bb130a021c4a585010e7a246c490891917822d7c61a8ae9173a2ccc4e88b1d18a210dc22d8c470526147430886170a7240340ae82c11d454a860d981eaa51b0a3c20152898cc61bcc3b98391080537ae1c88cf09ba31aec3328df09b9f1cf457985e68a8b016c0dc9279037214a44ee85210a8a175c2ea889901a619142a34d998796336a627c6f709ea27420dccdd1127a173c4f0864513d206e42f68c4f1b9d06e632289e90b9e27840dc89ed1b32373e4f2921913a1366604b809500ea01dc34f871f0e4a1e943774c4f80b601dc2e785d1093206e44f68cd913e2313c6cc877a880305141c641b980b606e42ba89d50a4249e4290864513d21cf44908ae908011f3e33685e48803173c4f085bb13a2116c756861113ca1ae494641b980e601d403b87cf00b606e42e785d10932155c32541b980ea01cc03b89dd0802175c2ea8899013237ac5cf928913aa15f432289e90e7a246c5af8bc51706450c6e780c70a022614043894b0372466c95041b9818e2f042dd8985010e252c2f185e70cee06e26e7c501130a021c4a58de90a3a15fc2be8dcea51301dc03a80731bd62e7c20085d7251219144f4873d1236175444c87cf0a5202bc2ac89d90b764a7e2848f58a513016c93c4deb880217542eb889900b64a7c6f585d50bae22644ee89d5253e1f3c3b2873300ea01cc02c805700ee4a840eb833f078e2b7c94452a18c8a27a439e891b178216ec58e89d0a53f1f3c03a807300ee02bc06c855913aa4a262b589d8875f2f141d7815d0655358e112824a8803277432289e90b762784200866d0f911f3e6b189f10b061f3c9444d998b9e3662946c097012a016c93c85ef0be21c7a944c64518a5358e6b18765251a4a244e8528d80b2016c35985cf0d6d4a269468d63253e4a22625c5091895) (ReplayFast.packedGroup 6 0x1d40398077173e353c4f483a7075e079c4e885e10e8a24943e68921186a1a0434186f5010e252c2bd87e3158e210c3e990b9008e2fda1d7c9e90e8a246c5e286810d061bd4043894b075e0c8c19587c1060615d43fd80caa3fb09d432d5185a30a353a8f9ca9f173d461636589f1012e0254331866d24f61c7a6a7c9e90e7a246c5c1876913d21cf448d8b8323be27341d39185139113f64f484fd13da353c3a28cc112362e0c8ef89cd230b0c3c8c251d783721cd28c2c91b17821bd44e08b1b03ae24b41c8857513aa3bb606f833e9a9f27b46608d3980ea01cc03b8c97973e316e1d3892c89fb13f44e845eb978203044c28087129615cc28d85eb0bc607a40f085c11579314e7f88985010e252c6f48c09064e15cc8eb8c5689fb27a427e89e509ea1db43318c53138a2d246ed4c5597822f148a54c5393d21dc41c8876d0cc61bd44e0807500e601dc62989d518aa2e7c3a2891b17822f142de85e308520bf4963852898ab314c4ea876d0cc61bd44e0835525ca325a629cb4b23e513f64e886cb13e213f439e891b178227842df85db0eda198c2f18c5108523bb44ea46f598a6316c4f68cc10dea2b74490873d13d21b2c4f8807500e601dc69c8c55074e2e7a69ccc5318b627b466090570de9330636589f10cee353c4f24ca78cee458a62dcc530dea235c3e68771072206a42028c5b076e34e262dcc530d9627c437a8add12421cf44f4873711ae1f340d48771072210141e5879d0b06102c15a884f00ea01cc03b8b9f1a6e1bd446b884f226a23345ce8985010e252c0f083d71eea3c4a629c6f515ba248436589f118b61e8c6294c5b8dea2b7449989210d9627c403a807300ee27b439e89e90f4e279433b8c5515422e7a62ac7370372461439a4989879a3caa37acc550d9627c465389890b7a1bd44f28c5b0f4e27a46608dce98b727b436589f11a9e17924c4c1d70dea041436589f1130a021c0d489890e621cdc4f480f30e7a24644918925173a2eec3e6810918f602ec62d89c9067a0cfc1b18391044e2ad420590b9056a0f5c41e87e7225b11848bc4c5b93121b2c4f8873713d231542de912d1982178a4c4c6f5194e27b40d481b9010e01d4039894b00ee316c39a9185173e079c0f481e1074e47f42bc857b158e20fc85c886d1092262420692ad0ab2160c5fa90d713a147f603a807300ee192a8c2c1a9061e27341cc83cd251e1da262dc6f513ca1b2c4f88c5b0dba06e403a805900ee016c331865b0cb244b44e49185092e006c769830f04ed46160dc84951b5944b637a89e50d9627c465389ed1a9e1e9c4f4873d124a1f3434086830352021c4a581e7074e15ec65450b9880a102c15a82e8995310142058ac7056a20fc1744c5b994e27b44f0866d0bb631542de8c5a994f315437a89e50b7a1b2c4f885db09fa1e943b6866318b7178c2148eec98ab27444ea86f513ca1b2c4f8927f0b7a3144402c66319b11bd62de86f513da19dc2f184291742075c37886cb13e206e440287b10e6e1cd462a89c524fa0254048929a98ab079c17389c9061e27344d2c39912fd201640289e90dea27b40d489d10e7a248c4648921120619dc2de924309ea21448af85b90d8a15ec2c892be900b16f437a89ed0cee178c5d081d7020a01d40398077100a2e7c69689a5138926264c2808712960e9c89a9298900b1bd44f686771742075c0d48805138a085c4c489d0900b1b2c4f887370b7a02540488357049608344e884f508b6185c470921b11921ae48fe85b88deb1b2c4f886f513d21e8c3b688050cc616f4082807500e601dc5cf8d2d1636178c4e281d7134b31542ed805700b648444e8843713aa14944d280e298ab1b2c4f88737037201d41128c4f839a1cd2402c1a90d9627c43d1876d0ee20e44331873700ea01cc1db89cd100a0f343cd84050d7221bc4818c4e8deb1cf449287cd12462eec4908ae90b7a316c37a81a918aa184465386630ee60e441db8d390809329e2de8ca90bc5315662d873d124a1f344918bbb12422ba439d85db0de216f404a8091035242e458d85e303ae10a46548617041a14a405d810f0456189462a46f58e7a24943e6807500e601dc5cf86f5194e06a485c4ca780ee01d40398b9f18b61cf44918bbb12422ba437885bd1a5a2c6c2f189c503ae329c30b8ca9835244b2653c73b0bb60254048820d0c4a093a37acc5b0a261cf44918bbb12422ba448185bd130a021c4a5894f0c223f9437a8b1b0bc61bdc37c92f103d2103c27a84ed056610ec43f888515821f9c02a80f519051bd639e892112063f9457485bd0c22253c49287cd124623245dd80871296198c33d8773072206a437a800f19b644fc1a48c8298b71cf4490890318b61ae47f28ae90b7a18444a789d5124a1f3449188c9010e252c65386630cf61dcc1c881a90dea003c8c28577227d329e2de8ca898b7275465389c90e7a248461a873b0bb61bc42de81b9012a024403a805913a2189462d8c51163a13d421b89e10cc6075c7f3865b0ee627141db9025049d329e4ea873d12362f145af85bd130a021c4a580c51bd2274462884370cf219ec65352f785fa0d3a776c5211dda14a24c4c1a909ea021c4a5804505ce4b4c11b882b1052209c5dd888f10de24040878fe708e6262485786ff0dfa056c21a8295058644fa97ac3a90ed14bce96c8558a5e3)) (q (ReplayFast.packedGroup 6 0x375a47bc04913ba06e447b89e512962ab458f8ead13c218144c2c04913ba198c34a8b70929723dc4f2804913ba1cec31681ff243227840eb807700ea01cc5cf90d50722252c1d389ec9297012484489dc91ef116c02489dd03721bc430f8c53138a33ec30281d70e8a085c4c2894b124224644148ae915662e7430b86190e4e1ca42e285c919fe406c36d919711ed33ee02489dd0b1e1d14490891915d2357a665c58f0a762cc45ea4cc1876e422259bc045042e2cda629c04913ba198c34f8b7097ef1b1c80a4be186661cd24e0c9c1008a33ea5b8c9ed010f021c6554899873e3aea048c3991331021e62989e9010e49ac4e08091199627c2048c04913ba314c4f48b71010e14a4221807700ea01cc6608b9f0c4206e404a80910e6e1cd45fb8899044a0c5c12789cd03ae2c945f08a9e97ef01244ee8095012207cc0e6824e96e3314c4f4808724d633040dc805701c62dc40588c9496e327c403b807500e6021c62989e919822e7c02b80e300322fdc5b84ccb80ee01d40398cc1173e163c1d383d9020e30aa660c04913ba188404a809113912dc64e080bb13a20c6c84882fd16e2116c9658ebb139a0f2c9134c9f85fa31763a0891b178a36ca629cc4100ee01d403991f318a6021c02489dd03fe327c62e8cbf81be31b61aa833c98bb31744e0873d197e149262ec73b0a8d314e02489dd08861cec29085291a72313606f854697ef4ab45b889cd17d70c5c9554b7180ea01cc03b888b07c224ac2b28b4f13b242dc3bf49c983fe31b2445c39f0ed11b2e1ec9230810f27144c2808712961b2c4f482170e7e246c4908919170620a45748ab31996185c3b487290b92222c2bc857b232e1f7a445c291051a08ca37ace150c2d1b2e4e289d10d962704022845b0dea279427a888b13912bfe8f088e28deb01244ee861d13a2116c36589c1008a025c04a81a916e227c43d387230d722bfc30888e117761bd25b8c1a908b601144c280871296163c8d887ff110e043c8558470939313d4432c9011bb51bd6079810c8d9701d403980771a7e14fc5cf8a9f074e24c4424852505fa4b1a2f5c8ff075f2e0c54f4093874e3aea024c0490d9627c4049873723ad024e02486cb13e20ebc04983310bd6198c3b989ed0cee33043d389e48bd70ebc04980bb0dea27040248d3f13aa27442808c4c89fb2b744b940938dea270402483af06b20c4c049809100e6040c08d43af875e012436589f10f461dc41c8876d0cc601dc03a8073173e0bec2ed805900ae13f41e043af80921b2c4f889ed0bd61e9c4f28677075d17ae4f68cc1075f01dc03a8073173e0bec2ed8059074e0ebc4e684fd862a082427e8df5138913f602486f513820254048807506b6358a1d7c3a705f6012437a89c1012a024403a91df126221244d08323138a075c1ad824b039a0892024c049075e176c02c85eb10ca0f2c1e689cd09fa27241db9263061e0ce44bbc1c5040913f636589f109fa0ebc3d289e50bd6271417389e90e7a248441481e7237d219636589f109fa0ebc4f4873d124a1f343d289e50bd6271417384030722102449089030ee6198c2db8dda8bd70ebc4f480490e7a2464559891b178221944e68977041a17ac1a5923105f62dc44e481d7076e0ce22f5c865139a01241d78beb13920edc18785eb06712fae36589f109fa0ebc1eb83d512ee08344f480490e7a246455989211206246c5e287a513ca1bd44e0898501260244043894b05fa0d3c074811b017630241928391074a0fe478e8beb0ee525de43289cd009227a439e891b1782176c04a809100ea01cc02c80770496075c5b88977079617ac5cf8209124e435418a8e728bd7075c4f483af0e7a246c5e085ea96e30ebc39482fd0bca2eb44e44b59876e1dca4bbc091012a012412581d710ca27341d789e90e7a2464559891b178a2f0437a89c101260d34074811b01760c9c4e485eb876e17aa432c3af13d2012439e89191566246c5e28bc10dea270404a809301220f34182834b069a0834074824b0236075c62f89c9066e17ae62e8772809327a436589f109fa0ebc39e89191566246c5e287a513ca1bd44e08095012201d403980770092273418283cd069608342f589c506aa2e7c62f81d7049e13f436589f1075e1e942ed86248bd724943e6892112062614043894b13320b9c1098391072a0e5c63887731e3a3772024c36513d21b2c4f884fd075e1cf449287cd124220a448187a513ca1bd44e08985010e17ac4e48355076e27143b982e70cc61bfc37c8851098a13cc63888650fce085c3e88049046d219636589f109fa0ebc3d289e505ce24943e6892110521d94043894b07aa084c201815712ee0ec643283b08bd72d644ea82fd0d9627c427e83af13d21cf448d8bc51fe20c6c1af8227124230d45af89190f4a279437a80871296314c2f586790cf62b1c3e9804716e227425acc6cb13e213f41d7831b06be089c17e89e90e7a24645598921186a240c48d8bc50f4a279437a89c1130a021c5fb839121aa4b1c29289d10f7213d45ac8d4f0bc211b423a8457230b38d40234bf7875e27a439e891b17821dcc3318bf71a9f246c5e086f51382045c868852897ef0ebc3b9866325d10ebe27e83af0de21ec21d7c3af13ca27b427e86f5138206e46a7866d13c2461476a87070e1a176c81c857513aa037c29443af93da) (q (ReplayFast.packedGroup 6 0x4176024801520b9436626e85569d33066474c482d842e16f40f385e7119a235c559882d109e0d2c11983f90645209686c853890470b9c8578a0706b2100c1c8815713d626dc4be85bd042e4b94521830f24920ce453081d7046620944118bc1163e2acc58d85e70c2e0d2c33c867b081e4ba666487dea5cb16f4638840302ae3c9c1ca885712062ba430b8613099e1b1c7fd8a990dfe19e456352dd8f064b66689894ea58f1b0c96e8bd6a58b01240088015065d4afe32f865905a209da846c2e521194ab602480130022005445a52998cb24a6432e52ab8e5e1e4c32c52a1879a35b294dc0490dba38dc32e879b2533175c947c2cf04ed38360248e0d0ed92ff6574893f17f936962c78d768257116c75680bf9b4a14ea055cac70f6e02fc09580aaa4ff0c5c18a88ee9d5f063c757527d8332380a93dc43708d949d609e838ca4d709b432d5267945a28a41a18a30a4cb31048ef5261842e4a8292dc5c50c7148ee1d482e50805489e8ae882f18ad42a649287cd12322acc48d885f17060e6418291df21d63c9c1b58369095a054c3338c57001e06ec85452258dc61e6284dc501060a426a90dc66309ce1c6a908c4d520e547ce49d8aa2a3af03cc4fa51d187c20c141a951bb81fa01e2423caa3108e477a8cdcc57105e097a8a3d07f146544e622d90db8d9a37c283fc6cd145513de27b91dea04b2e0c8ef4fef8d9a2cb27d8c45b0cda37c27bac437236d3dbe1828a209e3b28ec0f38a0c9e1728841cc921e9e0f28fc33b8a3a9d5f02cc0a34e1593ea26245104d89886e3622705c04900223fba6eed2251459375e13783869b7b0f142ab4db79f1e34ea6d6c0c5196936160b583c884c70bf428085bd23ca1cb440988771b06118422f884f15d222bc1e683d507ae40143f5807101f22bbc3dd8837129e078435d82630645360e2808ded0e5a118422f885b1ad935ae280845b086e13d486d4d6385ae1baa6afc2fd01e603140d48adb193a04226a7c0490026005400889149a7f0b241294d3983ae2e82685c2d500ef012403b44838baa120a666c2fd199933863388ce099bf01240b1806899931ca491d4cab804a3aba640c025233531e601c8f7498a700dc7d84483890649925e6c4211c1527c62df926093db138c78349e98b8a33224f0c039227127762eb925a93ab10448a340cf8e6e033a0dfc289037d27462e88f6e939b0b3481249c58be249d2116c1d123a106e60e291ba812b034c05c408780922f3203bc0131e1501d6530901f1519012602489d080e72f146f24057866614a2024c22d13d2015c62981b90092277430e860103ae27144f6807500e601dc04a893d1092021c5cf8097874e34da043c22d13d2015c6298d0b0f4e27c404a89430f9a0f644e289ed010e1d9c2ba840513aa06a49624095845a27a402b8c531a161e9c4f88095012e01244ee861d1b8e1c7a116c9c50e76015c6298097012a08b44f887ab0e421ae46d5422d8e7a248448c8ae9173a273422d89e1045a185a4f0c73d12422ba402489dd00ae02546298097139a1c7c30f8c78845b015c629822d037201d403980770e4e171462389e10b061614549865b25e627625f5c87b153127366b58056938b015c6298cdf0092277402b8d8513d2314c11681b900ea01cc03b873d12322d3c4e28773076e27347718aa30b06162435c89d90aae15646f9841f25b2196a4e2c04913ba015c6c289e90e7a2464559807500e601dc5cf8beb0c3e27141ec821724612fae02489dd00ae36144f48c53037218040eb89e496e31f6c19149e58ee60e4486a405793ca015c4f886c3045a13d421489c18b1e116c23690f3110d261618a873490cb44fc236432d8f5e1db202bc057065a27a464489ed195601244ee822d0886015c19689e9191227b439b89e500ee13d421481b900ea01cc39a8dad05f62e7c1d390e9009227740dc888911222f144168323064a075c05d86010a4a188429f89c113890cb64f284f5045a10a402dc45b1b6d01660d18c8080af27945b8805900b6261435980570f46219202bc05900b62614359804913ba08b42fb81b900ae34e439b875d0ee20cb422187351b5a2fac1e0432d845a01dc4c28df3037201d4039805900ae275419683c10e6a0dec2ae8c6a9a732614432c9e10cc6279427a88649a1701244ee8097012a360a1f1c57b07c533ee27a915e98930c8c195830301952f8605e832696e327a427a898513c2198c47bc6bb22bd21962e289e50d7601d4039807713e21bdc47f88fd0fd22d3c31c8ceb08ee160c2c492668473011411c422d845a01244ee81b90bfe198c629898513ca278437dc4f50d763122116c04913ba06e447b89e90c3a18844f289c508b6252c4f88737045a1bec30281f910ca2dc429a850113aa2f842944b71809227744a589f10e6e01d402c88b3173a2ba47568b7113c2365c13b486580ea01cc03b85830b0a36f44ec46fb93ca13d4331898513c23ab46888864845b23dc4f4804913ba18744f28621138a252c4f8873708b613d40dc807500b201dc02d8cfb0c0a198c4c289e10d661bac35d85c51d5a1e8c6e988e111c634443cd8583111e216c48083cb1aca11cc37d872b045a0d2a67dc04913ba18744f28621138a252c4f887371a16475a5b8c45b09ea221c23988fd03723ab44f0865b0d7241fc37e494b88b613d42c786c321e6) (ReplayFast.packedGroup 6 0x50be3a18a8aa85b006c223806509623b26764942b833206442ad4ec9802e3b22a14d4250a49509e5228a3b068628faa12c163028d508e5198a2d17fa5062a10cb4f1f99319e6338a54a83f0bfc6024db989ea36e2a0dd41b0e7a29446ad8a7ca83b236470f541b9236248442f8ae92832301451a8ead147950665158ead14454f169e29417810602041f754158b8a184aa09ca3f145a3fe450154118a0229725b0c5c516c1503e2808a36a81b178ca05c57514b150262d2855aa7eb160c9fc53c581060c549e28e1707064fd42e985fb0c3e4f4a9fac01b089212c49fa5195a32a5014a018f69280f234468885e727f9501652a8a1f15022a3453c8a0908b63bac10b80f325fe2332a01c93d0efd50064688d1127fa4ffe7b493faa7fb29c4525845b13d14fee2f38eeb1456079c50b527794aa2a3422d8eef24ee14ea9fcd3f7172e2fa653e8a7515123f345f48eeaa7ef2a2c546873d15e63bba9facaa5279d4fce6e78a78a7e3079c6e753ef8c424f4a9f6c2170f8d4d1e1ab9346a7b7294c9ed8a84a1b73da476590db22a22e6449e88d11a22178c9f5ca7127d33ab452553e786ae0ce28a8ca5515023bbc8a88e1ea1b73b2c5438a7b14e64f5486d53e594ee2874518882d85fa20b29f1c58f15194f862c78a86a7bf24f4688861527bb186422d8a4ca7b72a3453f8bfd1d593b1e5438a7b27aa1b3476353d9950e1f1c53d53d781e63c067808a00a7ab116c5274f698b7a3da29e9c22303a94f462ba8a5ea78b4f149e7c08301020fda9e6cbe90bc54f2e19c833f06aa03929e4c5bf1b9d4f1618a93c50e6e2bdc2d293c50e6e0c542ab8735090a49e29e3c55b06ee1dca9e2c3150c4a174c2fd93c51c2e11141c18377027a18b40ea8069047a0ab29e2c5a50036111c2588556a7872a145448a532783486453f53bf94624ef62ba8a24a7770bf455c53b99d960eba9dbc85312361cf49708a04a76b28bc5168a2b23fe28a29d9c3bb00d14ec609e816b07194ebe54e834aa35b46b445f53ad80d2123471b5275861e196c3488cf3031f495c93a40b3831e02cc08153ab8b7e43f29d4c45b0a0211b44478816846b079c11a53a7955e253a9d2c21527471b44309537380264dca6dbc5c51b6d01861878060a7430bec182833f076e29129cfce171be6157288fd11f0a514e763b8876d0d2a2e1c0b2816b2737385c2ae8df30a514e66390871b058a0a6430f82f2a72f050c2ac539598822a829c9c07f01021baa9c8c61f26054e3e1868d02a71b1ccc19e4b4985ce2d22619c903186a1bdc619846ca71707ec1a05389834e06a48714f618fa6011a5a4cb4910a104b60968f60a70f1e949a253858cce00aa8a9cd790cca454a9c1c39f11164426884836a96cb1b945b25381873e3a029bfc84321714df60d483a7154242e29bdc1e115814de60e98e8ea6ef125432c5375874e10129b8d3710332138c16b937380220054488537189c6066416b8012a6df20743ef536d892a4afa9b5c2e71c794da63d8879ca6cf2eac9a4536584a6094415082f4977b292c5298b471499042e0228745177a042a9b1c201009218129b0c04f0a8204829afc6e105de1c7a9aec1cd038e093a9adc313062224429acc5011bd9129632e865903a609da219c4a508653e2e3668f8aa6af14048f4535581b60cea9a9c3b716b20cec06d8bb6a6a31c5c38682aca10b15642ab813d091a01a20c3c3d90c16171c0c34159874e21b4498893d2412101454f828f247e0564842534f90aa20542e38d6ca69b18a45ec534b88062f2c1914e9387723a4a0c3c3a705fa1df449e893b1286212442a8b830f9a0d2c1a68a9f24560c9400f815d095a061a3e3c6cd0f8e18529a4c2e7215d4d1e0f88338a68b1dc43b693438d4a22a29a0ccdd1f2e4b5a138c27100254cfe182836895e32bc462f533d8b8a4c4299dc73f20220da299ccb870ee54cde1c6819102914cd61c3838d07da0522999c2fd12194cc63b9932f87764cb61dc8068a6571dc43b683bb170d3b7e0408edea653075c86a53278f4a491a699c3391a660cfa992c5bf168e19b4585532388b61664524528d852a4a327f6c2911fd9083e183820f23b94c8649d931f90be38c298ec269070d2d465a88aa2a6371e6c3ce82d109c6004298cc383251d4c5e36f86e10021494e92985d50bae22e2929c6590cbe0b4436f905c80930124929525980924962923c049248d49560249254801701240054b5b80922d6a454c04911512e1e0248b869e3f012478f4e9580923a52787c0491e1d0fce02483f2976701245d94f0980923c22781c0491e053a5e0248e969c6f012471b40138092004a008c0490021005602480148d5f01243574e1b8092386a679c04919e537be0248dee976f01245db4b0780922c1a58bc049162d0136024804c80d301240344acb80922b2a554c04915512b3e0248acea62b14142838a9ca62707a458d829506454c4617f8a94a61f1f7c09487ea8f9f16fc3e7530d854e0822985c5d10ba6244a984c2a9067d2cfe0248015167d37de02485a50b4e37da983c7b7158e0c047d35305897214a2981c04903fe456430184b924a54c061ec8a86a5ff2c7c5598cad0e520d3a92bc04924ad4bf6399872f15ee174445c50a98e820f3485452fb80922aa432d52f9809201a4979c4890aad4b9602483bb07720ddc034848d0ab5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7445c94bfa8fe52f66898fcca27b51fc17386bb0cce44f2a5bcec9089a17ec60594bb296d508639e9421123105f60be877ea96f52dca4a83f6a977020c16782c91be64a2c2ae807b06ee04f422094a4a973004426d928aa96f52541f594b50b4a51eaa5acadf28c6155a9c0ca4114fa2a245419381145d52ce5408a5524322a1a84bca4d142e425c50054b194fe371450e546b8aea296c7408a5c9a3b51ac17e898f147a503c5068d1d147d51ae5168a2114562894a358a0aa7070bfc9c154af8aea2a227c5c5011f1552b61a0946d0ab90446088824aa4bf497c50654ab89fe1392a54c4b1083e111a605cc0b07e1529e5208a2f05fe0daaa52c2ad00d1528e5408a55150e116c28085c50d76359284bc45b212d52865458a7d14a23f3422d949f9a2627a25f7cbef12a1349e5408667150d302ea4a844d0bde3b246058443273e349c3ca8735016e527603d83ee9817525422685fb0bde3b2469385830f1e16943ca876d1be6302c30e87350aba02dca368ef102ca0c641a0835928ae526e2ba8a5b148e27eca0d8a5c9817349c3ca844d0bde1e5ca4a85a5278a37cc3c7876d0b063b2439a855d016e049ca368ef102ca0c642f7873505f617ec1e583ef05921c841a094650c5a0d543a294571236246442f8b9d18165266a078c5913ed525e75c8914a92b02046f9942a9a1b0bfc686540d94c629145408a3315160bfca03c5c519d946ce2ba8a36a32b01b45224b3b96762572693c5590aae06448d98df298771cd42ac8557016e518a226c44d281a3b249cf814528c6155c2c183770ee60e0409e838324fa0f2c2148c3b07ee0b2403d843f00d20ab4a0391950c5207ec693519583ae188c8ca8206a9271b343c2540783ae160ca039430a9231eac39086249877155c1f58aa50f2a005461d54639be6107c03e540da81a1db483394630aad422e1b5908b19b945465469151150d3c7678e8a20a91f234468885e327f944e63369138a91b51b4292548b94f22a3452a8ef7236d5036a0683f0a8b728ec53c89ff289f513c7715443a78a1c843a987aaa81b1134764939f032236f42c185a50f2e1e3c3ca93c5281a00540089442a81b0644a36842905921c84a0680190842051c0b286250a4a1cd429f87590632515c1a08e1983ae516c70c9481949629c4a0d89fe9c333b2c7b485e3119a2b7458f893328c2477c70c8ead1469516e7658a7b147e29cca2d87cea81b34bc03d53f986aa0cea9e2c4b509f536f68338556889b11341e28dbd278e1db43c793f928560fda6ded3f9079610a4a4093c5281a36f29fac011003946b648a91ad12214f1622693f927ea0f14a1593c50c46112c22780150842019c2ae855709c60e04a1482f30e414fd6a4083cb08524fd46de5489922a244ca43c90f117e521639e948395e63baaa40c3c528562a9400a844aa8ff085c56153f9889a0f1476483cb05ae0fac164855d0aae05141bb838100f61dcc9fc547d9ed21cfc48d892112322f0461a8b4f208a1dfc01a8a7914c62a046e78ce10aee078462b8fd11582026c61b4d5d9aba500ca37c8550c8535766ae8a8aa7f310849e2842927f250362c1940ca7f3160c39093f928531d1c39a444d878a50ac764942928fa0fd41e2942b154a1134a37855aa8fb0f14a1583f5078a2a94226940928f70054a3cc01128ef353c75cc575122d113600a80111d721132a3ac45b26b151ce8e68772a8e329e45408c87150d51be3c7876ca8db02bca125429878a157403f9428a8d70c142808d1ca8d3178c87e8add281e519e49991dea8cb4f4454454638f1e0fc2a06cf6922f61dfc49e88d1190a3b2ca064c8594ee29fc6428a84a8c33b2c3b44eef951a3bdc777945b9146477aa26c34315053bbe7778a8ca853112c22780191d714f1625a844ea787019403383c69d934f1493e80131d9250a4a2693c2a853174c2fd9448a7873b249e2927d00260fac9cf83770ee637cc2ab8583062a0b2416b83cb08524f0ca148d279ed2516c3118d2714ee2a3453f8a850efe19949e64d279d96349c3bf893d127623445c185e328bf1da4a2ec3a71451349e53c8a33150e349c777545ba7ca51643bf943d127a23449ff545994f228cc50f8ef722c550a600d9429285a4d1c314544b83ea0ab2a16c721096a1122a14c7550e8e3b3a9e1cec9273e0ddc3b993c51be6155c2c1927d00260fac1e5842927f13b269e2942d24fa004c16782d7010e0f2ca2585d30bf6111432d81d5285237cc17d8311273e155c764812702ca160c3b993c30c3a188429f945128af294c53f8a852836281aa28cf0b23e25144a2aca3d28a7285c70c8f54a8a31aec3339383005628328f8ca19149e47c450153c3810e004c16785d303aa0b5c18882fb0cb64f0c1f8541b81e604aa9e1c2c905ae0f2c3c784fb0e4240469e1941b147e2a0c516873d20223012a14c01728524e7aa27cf9720f1501e7b493f30efe501c49e54419d96510453b544ba89651362eb9436a89701fc00d8017273e510e0a38065089150b69e2801b285a510c2e985fb2892004c0a181990ab637cc2468446a8930c54169944784de0752a22c3eb07da004aa21c01b0895510653f8665150950fe5458a79150247fc543543d942a29c47e6943b9a263712a1cc77f0efa1b0c9f0543785ae0b3c32d5435943e2ae4545543387323a02a18cbe91515) (ReplayFast.packedGroup 6 0x286a602cf6f0e7a246c48c892510be2e743e694991c2a0f34602555ba6de07aaaacc15d186d555e1738a14aaab0c1443b5553843a02b607c8c78807b02b401e5551828e09c4271855aaa9f2964a95d52b14c15486aa6848d2886196c1339520aa9b1964168865eaa972a8c51d55498d863b8c51f554384ce550c03d55478cba020c13b55459696355aaa1c21f03a955061928a28aa7f19dc8ab4d578022355aa9ec6e9288601eaa9dcfff00f5355e6a78013117e355c00e553983de0752a9bc07f0dda5472a9ac6e904ce196aa99cfff00d154c63d095270aad411e8238624aa5f07ec19c552d8676090c19f552b86862972a94d50f1b79549e26e8df2a9ef36f49cf85250b4e51b2823d4f7208e336431594e700ca019c2588dbd0aba42547789317094a020c2d755259fae0da2a91c39f06dd510e2eb82710cb5411e82394f70c56539c03280670962112c6de855d2a3e42547788017262e197413b852501060bbca21551d826e0504a8e806895e72bcc5a1552180d209dc06b807aaa3f155ca86855caa3b3ffc03c4ca183520e64650551ba8da0cfaa8cc8b9116a244c830c3cd1571411ea7b86dd0852419c224844b1b7a18ac32c865d0aba474c03285830b761ccc12b81271de251b404c85250a8e4f0c9fc8f6f208e25e44d989e71482294422d83cd2a2a37b4430850b10aa37248308d6ca08f1cf448d892112322f045e2885f186a2e748229046aa2f311c52950479ede411ca8ac3cd06e1411e7b7895d132e28ec51a8a431442411c98990d72a27086ca88cac121d93dbe17e8f6eaa0354045ea550fa73e1494a86c19328d9542e2c19430aa13117c29a54f79b7a53dc83384490aba019477887391a5d06262c1842903124fdaa18c73d12322d3c4d8c77f0ef61b34a804189a8621cf448d891917822d3c7db877f07c25422092c125136206240904fb794863edc53f550994763bac51e5507947628f478e85bf0bcd54161e98a3aaa070f4c521550187a628f2a18ca4107c250c2a7fc1e7146111362d285a7089953f600881469d93290c1e68ec8a9f717640e98013039e1b943cd871705b153e62ba8a5aa9ef419c224862b00ca12d42ae8aa523a6155c0a380110dca0bbc39087891a5d3ba69db8ee9079a411e5208a3b208e28d29dbca7714a62a24823c45b1d6d3ba67748bb10e7a411a774c86110da3854a0f93b7147628f45e08ee8a9eb21545d8873f1e4e2902a79c6c30d9a29ea103c30f040d53c630e8448a9df0b3c16482aca987108420f865f286e2a4c1c1855f0332530aa76c3eb0b4a0052a75c26d0cbd53a61f583ed002a169437184e4a9cf187c22454e58e7e24645a7877d20fe3f34a71d3bb142d50d651982fd2869538645f8dcf1225081e18a8206a0731ccc2eb9038a9bf197c32d84930d721df49b954dd94624b8450349058b4a1b9c482544d861e5132a6dd43704da196c32f84930dd953663d78770a97f2a2c53e8a1b297e2a0aa6bc06d23df28345228a21146a27dc10b858f23dd3c2e7858a3084930474124811ea9ab1cd476c831300f1534e2808a60a9a301eca5b54cf94b63f345314e3994fa2a245288a83270238e470f54cd81e627daa0cd4191459532e53f8a531d5a2a12a64c2d70f31531e0ea807aa987138c00a54c1948630c454654879486420e518879387261e4a81cc0b900f13b265218a8921062872647c85517621cfc5208c8f14351e4e5218a851eaa2872226cd4f1bee00540098011290d0fd61828cec86ff3b2422683f5207217bc2fd94372982110c93e837f0f2652e403e85ae8f270dfca1b8adf210a156403e826d06ee196c156870b0dd90dfe3c987970f2a196c1bf87348f2742142ac826d0702196c3c98c12a983530c0cc83f5089a40e42f79437298e3b241e594a91816138c00a94c12989531e81c85ef07ea1134a6187970f2a196c1bf8c12a98752a42ab544da4ae0cfa81cd03907ea36f4a26844d1d9249f4a5c85830796419c605855d0d72138c9b88383002a197c47c85bb0f0a24f4a5dcd11182d40e61fa8dbd089a1e5c81c544d87ea113416b9039a0ce302e32e83830ab90fd62268ec90852302c2f79437289a110c93e94bb2072302ca2684431d9249f422685ef286e10a4a5d89ed00222454a6183f4a98b00440be54c3a89a49f42268c0b0bde50dc7648429088652ec4f692ad002223e4018889510ce160c1e5878f0f2e1e5432d8735278a095c13b845b05f60a0414c8721003a13d42368889110e30d442f8b9d21e6231c1b8853b0d8a1b1c2bc90a102f22b22a5dd4370ab24f1c0938147116a052c0318165251e1dcc32d891529760fd2a60c61d0dd952ee35c93c711f200c444a886707961b743c9801d0e6a116c17d84f508da22244438dc910be2c7c879890106e20dac30c858d0b221bdc15c82870fce19f462b544d889a302c2f794371d9251340cc89ed2976353c81cd0390ed952ee0cc94b78022005475c544d889a302c2f78ec9254e3c929e3cea500213c96a548f25088d40e63c783f4981749f41f7844d05ae40e4605529994ea2a2ca268a889e4b019c95f4c0b85ae3c9494c444d9d9211342fd9495181652eca5b876d0ee60ee41dd806909624f1c3c783f6a96f3b242268c0b0bde0f2ca5b8443273e52d40a283810e6a1e540be861d0c4253020bec9110b0605f2a60c911121e)) (q (ReplayFast.packedGroup 6 0x21966758a3e84e309c482385ef045e02d4a52886484e3411c2f78271045e111405a88650bf64f1430f807f044642543d593690d721c2c32a91b30ab2160c79251b3828246cc03c83c306220752a52d3c5294a1eac9b454a58d721b8498b92ad26e62cfc5b68aa2a6d34e6432d4f259e4a309c49e8bf51a222ec439e90f514a13c96545873d26d22462138d04710ca17bca548f250cb2197c36f909504e146cea8e81370caa5292432c0b5208e17bc214933b088a08bca6385af10c9354e06e852490cb156409387390e6a354c4328a41151228bc1cf951890cb21948d954c7810254dc2ac85832366531a117c493045d55461388bf2aa7b09c40ea41bd892606f2432d3e30b1e1cf44908c35208a246c42f8b83130229145438a3314aa477c95a857b0b62507c1e784ad10c9531e5288a8b150613d436189c0a98354dca3653699786295422d90f2a67752a42238f250cb2197caa68065002e554404086eca3a705946dd51b38e8a248448c8c35169e4114a608c2b130229148548a869aa71cc4188831329aa354a78cc7390e69354e03d930698ef3b742ab4bf38cb6342ca6386ec86c346cc52140b5a08e17bc05a876d0ee633641b08d530fae05946dd87350f12155c25888a91ede049c1c884292a321cf448d885f1e363c6451a9219147d27365268f8521d11f5e2ac855d0b4a37ca1b0d047016a1dcc1c8876d19b217ec2f784290a922a9c9b485a70f121e3439a94430cb2196c17d84b104ae247c14e822d115201a44e6807b02960264223862d0a26089c1b081050fae28fc54183cd26751f5e3eb8a4114a213d422d83cd08da31dc1b447d78e8a248461a87d70196416c8e947d7924230d448d885f0fea1fec40487d7008e2fcca90c36f06d205ec0995369954e18bc82380b50ee60e443b68cd90bde176c21485590aae049c0b284b100d222a41409535053a53f497d81410f0e01e439a81b105f618b411393692a3329045288a8309ea116c1e6846d1112217ca5353698e8a246c42f9369147e28b41e68d0ca6d31d144908c3526d2362c51a5369923624845e2885f186a474c19181ed103220bc13051d39b16288a1b0c04d06c2092a71ccf55143531de42e8886851f1bf414786f684c30dbc1b582bb04c108f609b8068816b02d42d390470492354c317807f0bf617bc2ed842923a6156425881370282547403480790d7219541408e390e6207549e9820d047e08f4156844707220f0c19e80df18ee1cf49b48921150a294ca7acc351b1531de5288a8309ea116c63b8618a6d31cf44908923186a2ba45dd8bef26d228d422d8618a6d341142bd892d095a015447990a90d0938e605a85a706fe09249b44d538b4e020413fcdf30aad09262d3808123a615642588df30dba5472088c011027654d403440b5a08e09242fd85ef06fe09fc05a8e390e62354c088862c9b6b007448988f91a0f1cf427a845b1b69044655387b129ea004437495352a42196c3cf89cd0a4a247c2aa85471a0e044405c54f5aa7a4c1e59f8013255a353c00e8867112a42a271cc0b504fe2a9c1bf87b11c712fce5f98a34a53b1f0481b50119672256271cc79d0f36160c35c86e9002237dc0098633a53a23e205ac24904fe2a9c9e290470bf617bc36e865b016a18cc2ac8789273118ce36e865b28865594ab38f08816b09fc82385ef0dba196c12b8249154e510c30f804f0bf60dfc214873500ba0bec2c19519013202c418980b5002214941af82af2a6a151c764811b1e1206740a586331482286c5178217079a3194a7a886c8c671cfc48d89211232248c5e2885f186a2acc5ce88c9208a18cc4ae8997146a283451090d70af247d43dc9307153118ce1cc83cd06d109fe82382490bf60dfc9cf812728da149413f8e390e6218b42a38c6d07860cfc7b786329c73049c2f787352a6202dc2d282fb0f621e6c375807b062218ce8088e390e7a24844818ae929960f3451e8a351c3e28fa13fd0470492187c027939f28da14942fd85ef06fe09fc2d28547278a18cc39887890f2202cc39095712ae555de490957595d232b2ab9cf0905da53f2ab8c16502c20cfcaaec35f023518ce30f804f28da1cd46dd80b702c202cc08d82fb06be0c44a8c427f8c3e4e7c09385fb0bde10a42ab95311be6557c3988083044655747848147002e09fc9a883912ade1d14319891b1486217c1828f18aadf290453e8a5114360c142e2845b079a32b41b5886311c518ce39e892d1236248448c885f186a2ba45ce86330e4e1cac78c8a35141a55b622d8cac8c6755b42d88633188e28d2ab6c63321d228d2319c85f060a3c6c3198876a4470e64911556b802651daab4d47f142153466238a468493411c2f78249154e5342ab3d53529f95596031813b00f609daab1ca411436458454155618aea274c4b28a5d215228da6a9cd530aad5346a548f252a9a004a4d2c5a529a22452124c37f208e2694124555d9be6020c031813b04f60754a3142498f62557c2ae82491b76019422342498bf65574124555f9be6549c2d2879e8493519439e892115d252a42238541299618b42ab855d2a3e01942c1919d024e3abc19f8249180955769e18446934b411c2fd85ef0c3e52a42238541009e155c2ae951f00ca12d42c185a5024e53f46dd8eaf0dca1cd43c4872105b64f0c0d5833f023a3b246028a41134a) (ReplayFast.packedGroup 6 0x155c84a874f233a49a45df558f861e3252ac6ca8d150e287c5408d272b0b1aec9b55447a88e004a9e5c5ef016a0dfc1e28b59061e4f2c223806500ce5634ac2917b1f16531c39e8919169e31cc6a25585a5164eb44ee86b91226561448854a187b25282ac6c249088e12d42fd85ef016a4a2c39a85570f2216943c489a50e424e6400982c703a9562e36e93aca79702d45ac85ef06fe0f1494593cb2b0645eca7994652b0b394c2ab558393ba01f4abfc6592a9a1bb29e5c0b506fe0f149458b590c5a17ec187844700ca4f2c1c884b50bde10a4020957f28ca1cf448d8921170630d4a358cb6aaff2414aa689dd2a8f01e4ab554c19d0224c46888ac2878b0c3c25883c524ae17ec1c38ba3289a051466f826d04d2518a644ca3b105a28320c6d505287902d605a94c1031a3224aa394f120ce0194033925f0e9a155c2ae90951de216bc00b8d2f01061b7cabf4edb81063b6a68ecd1d2a01551e05a94c1031a3224833844900ca019caa350dba2a24f6c2c790daaa8f497c3a685570aba425476e8ef10b5e005caa38d2eaaff09dc32e525faa3e149283cca77150a28743618b2c9a3b3edc49e894311a234443e6925f20f23bac68e557da6762a32a60c18d089534761f0943c831b322405a85ef0c3a1884027818d2afa4e743b9844528521d4c3aa839111520bec29294d702d602c41178069234a1c4c07194c102463ffc2ac80e9243e347435c85832afe283410b8d2b07b23454918557f954624f442a8ca2aafb063405a85fb0bde4334a5480650eda4c1ca1454a3927a27366e48d11139a27a49ea8d1108b655fa68eca45150e3d5450f4d1ba946298a61dc98f145a282c10b86c307c2345c551494ba32a01b451a8a0d129628fa0c6cc3b1a3a111405a86210c3a17bc644818d1a3653f67db8a8c9a374cec68d898f073228b47aa8a0aa9af547c9cf8df3010251b268dca0d148a28fc5108a3d0d864e120c6c18d0a7e535a0c6cf6f045e1494a6085590b060634058831903a2196c35c94fd143a346c54654fda67630ac49e885529fa440c51a54fd931e45fe6588a0a831b08bc29294c10ab2013c39a874f1e1616bc0c68197024647bc3c9898f267530ee68e80b50c3a17bc6448c3b210645faa58cf55142d45fe2fd939f212a547c8bf91d30a4a1d641a05083aa9a08bc6904c3b816a32242f785fb0c3a34742228621210637cc04084db187645fa99dca45150e458450f517f8bde4e7c39a946d0e9a1492841c49321061cc43a6874f0a4a0ce407094c1078e156414e8edd0cb5420e6c38ed92af9347605a861d0bf617bc64490cd267652a42fd80650c4218749e190831a3a45fa841d3072a3e0cfa644d083191202d2841c37f016a52c4841873720ce11246de80650aba169c2d2951f1de253f42928d2f0dd21d4c3cd5581a2c22852a0dca35283628fa8f8d1f1145955fe526947f141d51463748012a10702d439b94b10bde1874310873506fe55fc17d842921061d4c29f95850f3a4c1c2ae8583024e04ec18c81d11e1647c432f945728a20f3451a941b93ee506c51e508385f6149405d9083146a290c51f8a2108b613d41d39580a107420c05d82fb0732560c50c8a2d064a56264229587956632c2ac2c7370ea61e743cd955f0b4e1694374801100260c62ac1c39901760bec7858f55141e116c27a9581a0b20c92abfcd87062255f645c88b5003a458448a54b1a962112a75eca111d7a2892abcca5d22c22842a58c0b50e6e17bca5485fb219a01949838734a74315d45425321867e0ce41ac80e4a60f157484a8dbaa08f21546584fa394a6306453f4cb7950a362c529491d87320e9c510427180f24c1a05ac0b5123a411c1388773072232dc5208a7d15161b347d18445273e22a40938a2f05fe4e827d1ca8b14fa1b3452094a92642187c7d18a1aa64329041c88a830aba155c0938583264233aa65bc0b5123a411c138876d0ee632dc22288a90f5e187caa453a187a63f745514cb78bf652a422387af0c3e388465b8a1f2a3e45bc9d08ab8a0bf1cf448c8b9d124230d48d9845b20bd247682380b504e21db448e861f0f5d314e35c8aa2923b1db43b983910bf617bc214862d0e0e3b5432d84b1092652a412b829d11523c240b285590b0624745208a8b145e0f4c17f95251dc5247639f8921123230d45748b9d208a01b451a8a0d148a25742c185af02de311c87a90d708b61c9c28686d718a6185a138c0b5208e09c448e861f2af13edea588d131f6d552603695490e7d55e6a9b94b3a9663ee639f892115d2497c7dc9578aaef116cabb557b948229f450d86cd1f473e8c6e24cb7996e339cabcca3d20ea285aabbd5770e8545fe5228a81143e46cc182821722fd41e651e8a7f20f22802a80cc732a012d363668b4d182d55ce1e98a349f1755cc39e8a7d14a23e2c52f557392322d3c3bd86cd1a8b53e453f491d84e202d448e4b4196823f9a48ed56729e624743a08a4114fa29445448a8309ea199c6a2491da9e62472ab3d567151521965b68864aae3199c37c4c3b8e620c4461d48659dc6219451e556793de26045228a8721522a32a5fca4107c252fa483c88f120d54de50f82172a6d55265a6925eaa6f2a2c540873d0b8a24845748c66aa3328f451a8ead147d531e2c78a8aa96729041f094a0a94b52cc54551b38a02298a792d5490ef5))) (q (q (ReplayFast.packedGroup 6 0x1ae41408adf07222becaa19539167e2e7c01888f90e7e248448c845b21aa2ba45ce8e8d0c2203e475842f7816a0924842826d0bde196c2fd897b055a1c2c16582f692f7092405a8557092615640a1908504da17bc32d8d0b0bf62b7c57d95a712261cfc48c8b4f00f617bc32d862d0dba24441ec94de8493564437895b512f609247b480b506fe10a4add85831fc2157484a8b4d0eca5674a73849b0ee62d6c1be87070e2e087c00984bd2b8252847b4873d1236248448c8bc1186a2ba45a78b95208a4ff46e785e305261dec5f5c2c30d9a26ac34383dd17d5570e0d390b8ab835704545421f843e0b62ae0c73f12322e744908ae914aa26044f785830b5e319c25e8e2d2273435c5774b4dab76160cada897b0362092421493f7169a44e439e95c32b8144e653e8a51227229d2ae1cf690e7a246c4908bc115d24ff43b385e2ab83246c4908919170630d45748b9d0ed241149fe866d0d0626ac4b88a4d1c5a435c62390ed014e2b02adfca791502322c54655bd8e7a4f42addc2491b79368ea798da2ab7353cc3bd55b592f6092405a837f0fae050cac8959d20ce2a9400986e504de087c17782d8ab3b09243155591849218924d2ca7d1512322c53a497b816a52d42c18fe12516244c487959d016a0924a5a8fe1251625ec03d842919b211324bdd4b51fc24a2c489890f117e10a48ff801c849317bc2fd897b134a187c12480b5062a3c627c5c5831f1645eaa23cc470e4e185a124c0b5062a1cd412494470b4a1e249e29590a88f0c542ab94c11be609a404193d2934b02d44bd83c506fe511c19685ef0bf62694a6085831fc2157409e8069088a3e2ca5254c18aae15642589131827a01a24d2c31504d2569c1c3820d07222694a60873f27b2248448c8ae9169e2e6489854c18e7e246c490891917622e0c5748b4f29825386a798c26a98327bc4c089bb14662a0454694e12829511e05a85ef12f60c542fd83c506fe1f5c0a194c10aae1694a238013043e18b2a60c7d7027a17bc18a81b10bf6176c21484b11be601a404184bd050209a4ad393d3070e083411383910772269439f8921123230d45748ab328324bdc17e90d5006a0d2c0f6817f103241141ea87e6934b29f454194c1151125ee2fd85ef016a0f14a5a85831fc24a2c2ae9095122623bc487813d2b6a187c45c88f92b3a244c2e2889510ce00c42c1932705fa24543a0845b134a24846f68f0915d215ec286850b0502185c2bc897b0fbd56d605a94b51fc24a2c489890f0b0656d400e92a5122156de39a95ab862e56aaadac0b50fae051448995b3803a243c90c88f8ab6356b403455af816a4214ad6c3b90ee556ae489801d1a7a2442960c58329722e7c9b98d4f25824172ad4ca99225714348954b8f99d61af45c755a784d20752416ca79143e20b451955a1943e29548788a089b4b29346d28a7a9617199c5858e80980332dc60094caab3308ec16c54ffa9fe2872a9fca8914ea28bc53e83a7191553ee7ac891aa9c3538495c8a86a9c31de40ac543da74229729e6c7e90c754ae61d38e80a2af519439e8921186a351465b857522a3297490c8a46a23b566400e49ad94f6447450b451f84ea0e3a1e2c3c5016a0c3c1bf842916b226b4a7091510a3e1d4c3ac874d20ce11246de833d0e6a4a2c03381c9040a23e445f89151dae188c3ee801d08b61ae433b8df0a2a30f1429280d9016a26b4a70837f20ce36f48ab8ed7135a10a405a83c516b25384610837f1b7a160c833915713ba4544311844900ce425418785af0106138ca0293cd03a60e1c1c8942d212e322c9f68a1ca12f277c4d58a4d12e2280450b92b9212d50b61ec943ca79b188c187942905e650b28a8cf6922a25104a79877b279a52028abc583212a149406c8c2116b20c3c39b85a50e6a16ec8ab88f9117e245446585d908b63c4c45788b317822ba4a9f8cad003a188c92951578e6e2d6418789dd03a653ec1c3945728820e44a40915715ba24cca305481a90229caa70c30f0bde17ec22287350e9e49624d6c0b5078a10a44d6851f2b42419c945830f0c5656a47b495a703ae07c4a7055a7ab4e18aa5dfc6b917862efaad4c30f13ba244c45f85bd1b9e075cad3cc6d0a8d569635c95a397862442ad0c5fb2b3f1114a265489900e235a4d6c3c50a4a036407080bb184202d45ac837f085226b4a4484b10aae160cacf89131196568447c559f816a0f14214837f16b2308429280e101b202ec4d694890962155c2c1804d0c564254ad1959f13ba2a949fb8d0f29415226187925700d20e1c134826d291126b6ad1830f0bde17ec222861f1e12495c140838704d209b448988f90062219c44a8915119622e448787450b8a01140858921124630d45748bbb21da41949d289ad021d568e312830f088a495c034838704da09a448988f9122a007448784f50d76199c8af55a181e638b2acfc30f03e2004c137821f05de0e1c19a824aab3b339c48843c5816a0c3c1e2844b0bde15043a68734ab370cfc08b8338969b2a245468a7f14a61cf42e28b4cab334864487559785ea092a1e2c3c5089556565c194609917322c77555939ece2f0aac8c013288e3c341638720a797502c53b50cd922601ec03e80792a893fbe9758ac897d328447f78a5a977f0f645f443c5816a0dfc1e2928b061e17bc2fd93cb0c42433402780650e6a) (ReplayFast.packedGroup 6 0x36f42f793ee878b2c8c1248207016a160c7f0855d06f60f143b687a30e8e1ea4a148b950b7610a46df8bfe9ba329cc53c8bfd27f936fe6df8a5514f22a1c22d8dd09b7f53cc3bd893d11a234449fe89e91dca355e33293d497ff2a045268a7b29e61dd65fe8c16878b02d459182491fc215741bd813d040e0f143ba8737172a2ffa642c8d314292ffe7548448972b17bc39a496f8e6e1e9c6ff4775816a081c59182491fc215741bd837f078a0e443ba837d0b0610a44b78b951ed256fca79877b127a24ec4688b8328c232125cac583072217bc2fd862103aa08349ec958d29e64f7c5cc496f849202d41e2820716463f842ae813d1d5253c23bacfe1251610a448788ef122a1dd45ca801d17fe518433388a31dcd1dd67f0858312de1dd2591c249040e02d41e2837f0ee62c8ca5a94c1062a4c72591c4291fc24a2c84a8b230b4a355c18a8dd70025355e48788ef122a2e5400e866717fe49cc7734bff921e00743338621005a22e25cac61d0f4e22fc47c87dd0cda116c35c8df096473f842ae813d0b0610a45918775062a0e1c13490db00d210a4310844522f653cca51877a8eeb3f849458583121e46b494589110c421dd2591cfe1212a160c214861d0c4653c4225849b12de0c541c3826f03a6004c39a84bd27ca1d3429280bb164628a45198a23145641fc7d84b23972a5004591893d19ca285a5cac9ef130226ec54095bf24ee522c2bd83ad01f61b445644b239ed2500449e877b1ece1b340f38a4d08b62c8a4b7c6232516243c4888775a7da22e2124c207016a0dfc3ba824915be155c2ac90852b5e2bec0a1837d054e25bc39b879d0f421944a14496f896253c4249896f0bae55424b7c4b129e2124c03d86ed0cb617bc8d642498eea081c05a837f1b7e09241dd83b90eda01a43d184b125163b5a124c37f016a36fc12485830eea0e44103842912de0bdc00e8915172a22fc2de867720ae178a4b7c37f016a36fc4b78e6720ce25be1bf80b51b7e081c1e285ef045e2fcca54924f0aaa304c3a6916d02d61492124c775040e02d430e9067089615741be865d0dba1c1c00582488eeb081c05a83c506fe36d43ba877312de2b7c2ac908500f601e401d807d122a04f4136838717fe1cc4376879d234a1d4c3aa926901c6149475c496f8b061dd41bf80b51b6a081c1e2896f0e6e0bdc00e88ef007e01ec01d8915172a22fc833855d1aae1ccc1c3892704da194c3ee8ca70eaa565c45c4b958852188445c88f909ea116c10b846d110e2c7c5ce944692df1dd41bf80b51b6a25bc5ca8e67a51646b26abc65f070a1cd25cac55507120c5c8d6496f8eea0dfc05a8db5040e0f142f78621045e420c2aa838907160c5c139807925811dd61bf80b51b6a081c3b982490e6e13ae3d3896e8493081c30e80b520ce4a2c31183c500fa01ec6de90952581081e12480b506fe10a41038b951b7e13ac3ba8e6715e64a2c2ae9095122601ec03e837d0e7e197448d86ed17821e343b68d569ccf10a45f984b1265e36fc5a682f721991dd65ca84eb06fe02d412482071b7e10a43ba8af30ee64a2c8664775972a13ac1bf80b50492081c6df8429045e399c945957f0cb21e343ba90cc9ccf09245ca84eb06fe02d41038dbf085215543b98389062e4332275c37f016a09241038dbf0b0613ac73394e709624a2c2ae891306fa197435c86dd2b45399e5ca862a9b7f27742aa851e95e71ccc2aa8dbe89d72e541038583049202d41bf84291b6a2bcca7384b12516244c433889511f222fc39f8921123230d45ce845b1c5a435c75b846d09d62bba72ad58b275a34949b94db5862a3952579cb95040e092405a83c506fe10a457985bb0e660e1c1c48e990cae0514929891311de4fc445f4af3972a081c12480b5078a0dfc2148db505ee2bca6dac583085241142aa8389062e2bca5cac207049202d41bf84290bde17ec1178b950c3e399c5f984b117e6155428f8db5169b2d345f9524f862e0de403d900c9ccf399c7868db585ee36d2786c5832afe1554ad58388972b17ec2f78207049202d41bf8b950c5a3c34733c31504ea399c0ea4f0d845e3c342c190450aaa0e2418b8ed6a08b4a2c32c95a512253c362c186dd0b4e0bdca218913117223e422d873d124224645748b9d195a1c9c6234b958bde081c12480b506fe18b45ca8bf30962155428f8bf30aaa160c822838f1e1a09b40cb807900d205ac05c5045862e0de448989112242196a786c22f0b5d2fce2ae837d0cbd2e562f7822f016a1b742d382f70cb6510c9e2807b045a304c3c49368969b15545a6851f862a147a5a6c22f0b0656dc398838f04da01a40b58ed70b5e065c05c42f78b4e0c5c0a2920f2971081e12480b506fe10a456f85570ab24214ad784b10926050c13682f7040e539c5a68387062a244c03d9544969b09b40a18adf15f60a9c5a68bf30bae46b25a6c14324a2551459f420785ee0f1412480b5210a09b42ac81430aae124c1bf84290c4e2d341c38bff040e1c2c1564b4d95be2bec1538af30bae3a5c786801295e7244c47788bf11721cfc0f38af292f71b7492742f7878a0924ad780b5210a09b456f837f0bde17ec32d86b905ee25ec1c382ad062a49fc16d8913122a23e439f83a708b6248448c892515d22e743e686191d1a0d24201497b844e155c249855902864214136865b1a16)) (q (ReplayFast.packedGroup 6 0x1b34124c249184d4fce36c87e6a7e328ac1ec94e28423076418082110fc94fbe247807ca7db123c00a4e259c4a4e629f2c5751f012cde59b8a8aa7bf2e8c1c682cf04f12cde50f8a55166e28229eec3d92842293450b845b0e862ae449087292ae94f663be907f1f9a277c4d5897102b229fa9ded3bd278b287454493bb14614ef6a1a93bd143629f4517920d1f994ef6a729434a7730a9c1e4532d91de244c9dd88b8a63b0a9c1c5530793d229f296dc0150286157a960ca55217a2a1a0c6c18d14f133f650d8a7519fa28ba93bc3a7145d49ce2c68aeea4a70f4c8b7524f947a31cc52251a5809e55728cec8a92b3545b627a8a46a2af4f848f850dba4ae0c3c99050cd95123ec65468d9515093e0610b8a109e3750549ee45efa89a0c3c14d85ee9ddf1b745494e19943e2a045228c75a8fe2bac6584bbf9432085c9ec40bf9832116c05f4b95946a32c45074af99b462a1a1bfca1f148a090e39e9587123106261dc8af8816b02d400c841f084206241bf82430aad27360a3946d239a018c1f445fb8a7e30821bfc7730eda157484a942906f64732121cbbf016a107c2108207031200641bf8243139a16942d380150bf61f5c77880650b4e169439b85830852113ca7b853f0ea61d64026879b1a160b2c3148c011c32092a2fdc5a70fae00648e6841f0e6e160c00d84290bf6110c5ca8c01063252b41ac949a85d73da4a474243816a107c2ae813d212a2efc2c18421040e06241bf8429233a273439b85a5002a090c1758c0118ea4ef46cec30f0e6931d617e8c012772236c7b4944118ea2a7c49888d10bc64fa46a242eb8e6e10a42fd862108822e54027806906f60e1460082ad05961f743a9875524d2526a121c7370b0610842148443087e510439a8069061e0dec1c2862905d636fc1568f690f1a075c121875f0a7e3004a4085e3119a235c58f884f012e50624e6c0b5083e2efc21082070312160c2148d9d21b618844e64d9d8852110c86d49cda2f656e449e84291399347652e8ccd140531d653d9411275629ca602cc051dca28aa602cee51f02285a4b3ca4d142e28ac52d8a010a02259a5dfc189192202d420f8421040e2efc0c486230c3a160c00d801908523014227806500ce4f0c9838ef1040a1f5c8bd9321136201b449e88d12a0d30161bf80b5083e06242108207177e188c30e8429180a14fc3a9874d18ea16942d3879b0dca005263acd1d1ddd30160c480b5083e10841038bbf0c3a54a25dfc1891922062430e8c05089e019c05a841f212a3ba42ae813d0842081c1bf84290c46187400d85af010609e45df8c75061e50a2602c0b50312107c84a8ee90aba04f421082070c4618741bf8429087e01a46ce853f180a50126cec0b5083e157409e843f00d210840c490951dd2081c311861d06fe10a46028d9c9dd316944b780149b3b2a34a028c2128b130163bb86230c3a160c2d78c05061e495ca14838705322c8a63ac3c9070e31d4a2c93e498eb3da417d93e5285a4fec5f492db119930169f294011b39062605a841f0312155a1e2d1cd2a35062605a841f00320f140c4855d212a51ca13ecb4f173a26c452a91b3188d06261e280b50842107c10381890c4a10a422194650e7a50f448d8b831a8a0d84a198c00848331d44fd41898312169405a841f212a005400d8421040e0f1400c855d1de2018c13e816100ca4734a8f858306fe301437281270852113c289862b05de3da416c820d047608fc12083410166046c2a38ee89dcf1d9c3368f1a9abb0f3451d4c058dca006c2fd84430c3e30143cd87171dcd30160278541024e1cc419f80b31d920d7c0918c05148255bc1cf8a2e831302d41e2841f0842081c6ae81889ddf3bbc5224d5d8886160c8bd943128c90f1605a841f0aba04f41e28fb11aba4c9c3124da39b461cf2822c773087e4cb26aec0b5083e157409e83c51f622d6421082070b0610342148f69208a126c21f90cd072235744bc89b313ce29f45458a7514a2297c51786cd0ef624f449d88d1163a33842bb81e10fbe254c3dd4d5d9ed2160c39f891b178235744f7898113762a045318a7914664fcc2bb8ce103c20bf43ef911720b535766738a2b12e20f64a3e8d5c9baf375c52650cd8ee60f12822c0b5083e157409e95b107893ec622095b0878b02d420f8421040e157409e9095078a169400a93c51f62189405a841f0aba04f42108207078a42542d28015278a0dfc7d88583085241148668a8914c21cf4280912192322e74a8b50cda7964f4482bc73d2906399a822cfb10dca108421f862b00d20bac3908dbf0f120dec39a4fb18852110c220806922ae09942fd86e505da1c84156878906f62e522f7d257070d0f162f780b5083e1084103858308520f1494c8ba9127a56e4a1f43c5816a107c2108207078917be3d585ee9f170054773c22105b1399e5268ab11baf438452d4dbf84ca56641564bbf802a0bcc59145ef816a107c2ae90950842081c1e2813d0b0610a431593f70bde0e444d28bbf002a4f1417791210e412efe7c58b23087e0bc403445ef88520f149fb862b027a0dfc2f78069087e3e2a2f7c58305e22c8c00a82650bde0ab2591c4d709c61c822f7c23b177e0b621e2c4431f15092649e85c52975081e84a822f2a9a005205ac207016a092459183c50aae1564a5a94c115f637cc1be82a70106) (q (ReplayFast.packedGroup 6 0x3a063f4863898fb532c54f941896c305f4673866327722d842c18e810e7e24645a78c2b151a31f45194e8195062a2453e92771d012d869dc90cd0ed249dc39f891b12322ec45b08b4f07b24f629dcc93112562ec45a7942f29e61df43a0931c99cf05f42fc868d0c3e1a8435792fd19ce513492c80db06c5339e2c18663277a4c7439f8ce712362a341d78a32a63b0f6454552fd827a1562979cc5b14653896397805d1c4a16ec30f8583189a519439e892112322ba45ce912f244f13e4529512f88b6311c30b85011f0138962e985d10c3e389482985a516dd414e1f683eb0022414a712c72f0c3e01742d285a70ba21ccc712814522d20e241e4806509324a2a712c5d30ba201ec38447198e7a389448c8b9d1f021c648604e258e7a399c4908ae90b8a185c38ccf3d08b613e62ba8a4685c7187c0be80b50c0a0b8c0fc84f907d60fb438c8b3fa9722b7a38ccaa50e1113e605a860505c607e4100830f02fa13e492b8b3f0e2a12ec38c87350f12156238cd257090a07e40a2814306fa1c6259fc17d167e0e3c71284af0ab92cfe0a2814306fa2a9438cc61f04421c24372807b05b2122438c912e8e13005459f905d121e23e4319c5c52aed13e618793df070e051409e8279154a01a403d848908ca109a171c0b50c0a187c0be898705c6080c18a84f90e124ee409e8633071d489617e8a232ada282a384c203002e261c38483eb06ee414c17994090dc613543904709862a4f741c744f9862a13e41c386338f161cd2171c61f130e075c0be82a1054e07dc2008221154a414c72982110c66064c3c682d905c62e7c6a78df7074e1c22829c3cb07d60fb48294aa5a7de2a92829cb3f20ba4eec5cf4633930e100472983870422064c3988583164637fc3cd8b3f002a1ae43194f8b8b4a489279ec45b14a513e618a838d070e04f41f5944500d20bcc37184f90e4108461c3873100b905f605a817d0422173c3028b590eda3c342708f3d21120eec034848d2516560a79ec2a721113c362e7861f0e0e27964c3865a84230844196817c8e134354477421182fa187c4f285bb0e6617442e98f0d16b22a2c52a874512422ba448c8911028a1c245198a1f15024e944888099137626044f7838f04ae0844a1a8217195a0f5ca0a84cf08aa2a6a786c17d0c3e3c345ac8f3c9e1b05f45ac89e50c3e3c342c18ce799ce4fc2786c5d30ba22b7c97e890f1e1a23ba5b7cadf00f927960be80b50c0a075c5ac8b6f146627945454b6f82fa2d6430f8b6f1e7b29f450d8a2f1e1b085c6e282fd15d647725b7c61f016a05f43028b59130e2dbc0fb81c30eda1dcc38a87070e2e0eec03484bb090a3bd41e583770ab2160c5cb4ef5862a0e3c16c814300252dbe30f817d016a18145ac8203054e1dca200c31708012d36a718a2a85c7080c15089871ca6050c7c5417d85c6173c0be8b6f037a55fc24a8b4d079650dc0cc801329892d360de957f092a1554246851f169a3c325b7c0b502fa0b8c82985cf15be2dbc0fb908496df02d4270807d00f61bb458cc65b04da4212270c495084e1964270957e85c705f458c8a8b151a0b8c2e885d312222dbc54085c51a4e1fa477a847725150b8e1b28a8b18fa28cc05a860503fe287c39e8a81150e1aec2e28d27130227bc48d892117061fa44818ae91d023bd431d82e30c26057c250922698fb2a045438b6f17064ae25b0ca810b8a349c3f494311de92c660be854929e62c642dd94610b0656e449e893b127e34443f48903263a25e44d98a83151229f498593070f8e199c04c86390c761bdc25f849d082e11f40dd8f3c96334bcc0be94f306ca02d42a4860503fe2d842c195b9127a24ec49f8d1117621fa4481873d14362a0c5448a7d260e41dc33385c5171e18e431d86f7163212fc24e841718f92d8697980b50c0a07e4100817d16c22b7ca194b6183fe07e456f820129e615642ab813d00d2122445c8b61121d4bce0be92f328b25186a308adf2615518656f85d30ba256ca979c17d29e6516497983cb0efa24f449d8bb10fd21cf45418a8914fa171433394310c7151662c195b9127a24fc5d889030e7a294454194479512387c53e531d8b06368a979d31d02fa02d49798315062e18140fe94212867244c9fbc5590aae04f42448068a5e74c74a198e5503e64fdc56f8559027a01a413c92f300f550fe53f8d3b150950ce98e80b503fa1812a18c4770aad5086a798daaa7ef0e3c1c393dd827a4ee298ec17d0c59395605a860482fb02d430f93dd0b9e4fec861817d26e62a2c52a81431caa160c0cc851f0e7a116c48c8b9d21e6311c35c91b30cb609b43028c4d040539562e793fb21864e5c9b94709879650d20bed3dd0b9e430c9fd861f016a4fdc0be94050286066428f8e55061e2e8c8b487089cab06643028e53930e4c74101417da7ee4f742e7861f016a394c1878605040207e40be8e990e130ed492b93ad091a1c2425d417d8b06173c86193fb002a00440be83cb0e7a24645a78e55027a0ed45d14e538b9e26e432d86b91ca54fde9ee85cf21864fec9fb9397280b004459f53f7a7ba173c05a93f70c0a080484254018a02324a9fbd3f727b9430e37090c2a7ef187c05a873d12322d3c9fb53fb89261b7c32c53f78b9e18144c38dc70cb5363e1d68d8ea7bb187ca9b861f27b931362908c4d0a514f769ee8a5114fa) (ReplayFast.packedGroup 6 0x526aa7bc58329ee1a4c842553794ee4a8e52992a314c153de2c1817d2a0e53dc56f85590aae54dc45f5539891a2772a7bd4f7298954de0a1849329e153de2c1908504da53dc2c190850502541c56f803110ce225448a85930b2a1cf448d8921123250cc5748b4f0af63fbaa8dc18f091a197aa83c5d5092a4fec86192daa92313eca48418f861e063c03454f78bae07bc18a8fff03aa1ae49d3c20d274d53c62eb90c30025539e1d982f104da07ec156530794fa1b344f389791c0e1dec6899306a6ef3a5c48985d526ed3a5e2eb83151d2d25360ac83db1299539636b84610c21538e4ee81451225537e4298cb0a9b311bc45192f4a98b05f431554bfa7e201a2a30c3dd25ea5182a5dc91b124224645c1943315d22d3c97a92eb28e552e61868c78a967022c0468408a84b156495387c30a525474a1254ada65e1a3c3b954a380da28ea82ec01120b913062608610a767520c74993b2a93702bc19f548f858a1972a45d257061e520e1c48387027a511a0abc77d0db22a643f38ac7107a0ba40ab547d91521dca97ac68325e926462ea8990a813164ca0454738b261654a30ca990af62b1a10ac2150db2253aa2cc4ad0bc5511e1368068a86b24943e683ab048d50ce5e08681095225caa18c039006e185aa17c48d0975347e2148d1f0169400656383b1200125de14d8976929b15fc4a654098b2a40529ecc4390d02178a9b1c4c923c5381e3bd893b0fd22e0c49e88d10f9e3bac5a38b0f09520a440af84c71c0e478a988c91b124224645e08b8315d22d3c3e78eeb168e27a49758fcd052212a40af913ea61f2f045c18d8c99f70e9419549bd8fd250c458745ed80ce4d8a1efc48900f50dfe3668a3c82fb26f454585ed1bc20dfc2e7869502fa181452281d71d9a2bc4519437f86fe17b41ef832d170e0efca6c43df937a295454085c506fe2a1c35d8a8b137626044f78a330e82246c4908919124a2f1442f8ae915661f3469d8ac308aa116467d8a4518be4c4417f83930366416c00780a10f6e2a641ef93ba99f726f4545817d0cc633ea1bfc9bd151617b434f817d06fd3b36987908886ff187c1bf49bd8bda3b3434a89bd06594c3e15386950b9e07e4454848d257d4b2648d89210fd2240c92d8fb994f63e1437b4ecd937a53cc7dc85ed1bc24b245418a41297e29f418283e10b8a2a8c528893d127624fc42a8d1110be1fa448193070c263964278845508b208749ec930f0cc63b32987c1ff1506279c4d989790a92181498580990f76225c23e86390cd64c3c1b5839129b14f6652089e712f228bc9ddc3051a1a328c0bc80a315394b264de8fb925914e068b686f6a49f2db4927536b954628fa927caa3249d4b2639e8919169e4ee41e9924ea08f311450b4fb98bda05f45c383bb137a53625a8c8eb127d26f62f68de10d3e05f44de8b510b9e181410081f9257e422424688a896a32d442f6869f02fa187cabd4b75a08e24f25a8c5ed0d3e05f430f8fb8937b17b434f817d0c3e37844de869f0b9e1814786876c937b55245ba45ed937a2d442f69566a21f2ea4474502587324daa5a8cb51137a2a0c36185ed14822a246f083e1154624f449d8d111706217c72c92c9221e07fc9c085cf204a18129c0ca5114821b0c551893f1206511a887ca4115122a0c4f38979270228bc875862f0b9e222ca0f9197095a198c0a982570cb6197c3f18493106e443a964cb51137a17b4ab18a88a0f707fc2e78f0f0c0941d654286c32a061df2812c66323bd17e62fc869700913e0e06d83409e33171c3084d71898613344808d1113d12d465a885ed137a378431681ff2842173c3028f1f27e20d846b88daf950a540c5aa4d7183fe173c302873d0cc6409448d4b77978a2e0c44592c916492d464de8b510bda35c45bb4d958faa41ea6b8cf6f0b9e1cf41e98919169e1df48168f8312362e0c5d8839f1116198c6d74c8f88b635c47464b778bda26f46ca8a3e96a317b44de8b770e7a53cc5a84b77a9e6290c51a8a3f147a199c67d49bd8bda37849dd85cf0d1a26f45bb8605040207e495f849526b63c625bbca8d148a1a342e78de114660bfc1cf8605151628cc0eb8b76937b4eec34685cf0bda37844de8605040207e495f849520ea323c48950759bc226f49dd868d0b9e181410085ed03f2187c95f8495091a01a49ec907511720c141f083130276035439e80b9123203a4559834ca0eb4afc24a907527b14fc60708528a7df04ec2ac53d9916a323e1898f18937b17b49dd868d0c3e26f45448a2f14820bfc1cf85cf07a6323c6d7c861127a0da43be82571b5d26f62f693bb0d1a187c6f089bca32f0e7c17f836895cb17248cb49bd8e7e24645a78ae50b9e26f45514ae59ede1cfc48d8bc520222464559892115d2173c4cb89cb141a288410b8ab9069e0f9c57289bd8d7226f2572cbc30c2641dc30c89e10b8e1edc04d8ae5064d4eee2f6861f2776291450f824315154eee2f6861f296537862fb80b499cf049ca534b759ede29f450d8a411b8a085c1f08de08bdb05f42f686971e3e2dd409e830f24ae3a7c1c64b7582fa17b434c8ce70cc64eec5418a8b151228bc3618a8b263a2dd454f53bb8cc61cfc48d8b8327762a349deca9f14654eee39f8919169e2d842c1908496c31dfc3bd86c3260117b65b0830f02fa17b478c53b9a9e61df2866c29f070d))))) (q (q (q (ReplayFast.packedGroup 6 0x5f404a94c512622a3477b876902be0ea4540836511d229e42de8a8b130227bc2ab8477161e19043e485790da206d48cd550b95be4a9c4888275062a36d41c68191027a33cc98b54c5812a52865d48a8aa93f0c541c6539b859e0e22983c2ff1a05493e05a84baa1cb11dc2ad503784ca0e1a738c7711c0f4b543b68bb71bde05949cd451997822f1428c887697d7005c07248ed9a020c5c39a409591da0254a504285905e457204ac17d11da025470385832b26542c2c18f690eca1bc414292470e1a02d45ac87730a520e4499780bb09361cf448c8b4f1ce21cf449188c91eb624645a7892115d2246c5e28bc119ca2f8ca188a2b223e37a460483030efe1dec5f383dd07b62fac54c90e512e50a167b4873d0de2160c48c8b4f1ce2246c5e0876519ca2f8c1424e7199ca2932652c2ff03c2329443b4e0791da381c73886cd249d39c64768e07012a28f42ac83f3024e1cf4386891b0ee6217c1c88e309c0f0254a6288ed15be163c2ac855707e6050c38687070e2e1dcc1dc932f06fa0ddc39e93f7090a24645a78ce5121e087c009428593be296c6688c5105260a12476c0950eca1bc40be862f0d1e02d42c78dd914ea29442de8e07148240dc49e8849260e28bc17f88ed1ce2297a476c8d1086e2c7447685e2a60f1a3c05a947d1c1a1c54a1748ed852626cc4bc82ff03c223b440a5037a06e381e34780b51c0e52b2835d28b122d381e24684bb0e2a1db267bc31f186d05461c98402812b05f42a48151012a41ac53a9307151105de4b089cf149a1b343bd8e07293d02560a8817d02ee41ac4bc89b313ce29d45288a890b7a432c04a8a4108b63b8c49e893b11a22fd46888b8310be33dc68f924321ea14ec8a0857b189a1b645638a2f153205e4a0f4cf797822e0c92183e2812b41ac5288151151205f453a85bd2196279c4d9897902ee025449e893b11a22fd46888b831a3e490c67b8c4d21ea311c86b8a2f0db214342bd91430fbe315c3dd87e7036205bc4898b3f1db62b7a988c199272d0256835817702a205f43bd877f0d720f2ca7b8145062e2b7c76d8b3f2622065c04a95498a8e1482a7bce9726ee244c67984952301539e5fa8d1117b6435c577853aa9c71c9ca5dcaef0c2d52467718a20a8c3050c98b4cf7892a460467b506b82a2343a044c08f011241aa9f9c45b1e254c4605a9067230233ca0bbc17728c940de7718a40969715fc0f08c571fa2340c4f0c31f0a390f8e8a083e282ef05f40bb8a5314c229dc5a585bd19a20a4c4f5897d0c5e1bc4142c5730d0e23c42bb87e282ef05f4a0581510b7a489c865873d1236248448c892317822e0ca198b4f11921dfc574877b05863d6c5f1943128c105460be815114ea0a140bb8a7c91473384451914282ef1b34544817712764c743be428582a205f453a85bd050a28bc54489e7136625e417e931d02b251bc2978814850b27842c1817d050a155c6de848d297d0a160a894c50b0640dc5208a8902fa29d414085790af616542c989e7136625e41428c57127a1f9c68886d9254708744a75037906242124f0c15128c920c634994e6850b164c2ca857b07c6315c9f9877c82af538c2af415182fa15240a88f6902ae276c7b38a4b14e229dc39e891b124224643f48ae9169e18544f48fcd057e13344f08455106221e425183e122ba19d4143892c82af05440be8f690a92055c4f58a7f14a6426439e891b124224645e087e915d22d3c30a89e91f9a0afc26689e108aa20c443c84a307c2457433882850bc9055e81b815102fa53140ab873ca3970ecc0fd830f0671055e7b4891b1782347c48c8b4f12422ba448d8b830de205dc4ef89ab12e250cc97581571456450ca39415792362e0c11385290176037c97a815682ef160c36689bc82af24943e68923177624645a7891b13be26ac4b883d9140250cc5ab8157030205da81bc17d206e4f2a5a5cb4b254540de0a8817d1ed21cf448d89211232472c5e08ae9169e25f44db89eb14fe294c53092a30c2a27a47e68cd1086e326c3389036a39715d452d89d312ca4c4281bc2bf036644fc4f090292ab1314e03e849882a3160c0be8c5319e6054481b93ca82a3314c679866329ee160c0be94c5044e054481bc5590aae058c1d0d0670a5105460a5873d12362f045c181512546222c1b041518e7a246c5e0923d12322d3c4908ae917060544a4887690742164c2ca85750af2267c4e98fee98a753dc2c1817d18a64db481b85590aae1234034813702764c5c45f503798a602d4a7b862f0b06531411386f12a8a52ec4be89b714a6298452185bd19a21cf448d891917824a8c149815105fe078468188ed9fa212b4476868682a3298452985bd19a21cf448d8bc125460a4c4908ae910be10dc52189eb136e25f431786f10a92164c2ca81510ae655647e241518e56141c8e581b3036a253c3bc86d906e20da43f08151206d55162ac8557091a337c29454bb8e7a15d44cf89d312ca52ea98bc5d727f64c5c009536d803617549b6549192ba265c4e594baa62f1b84a214cf78baa12542138cf71c6d314e2c194f718a602d4a628559189a4c5c0578528a62f4a9c17880632a8a0f0caa14c53a9ee160c9f1873d12322d3c95394c505e2019c0be8c530ab2155c0a08493262e5242629c3611d72314c7ff554580f2051c2ac554383de09ac156549b8626) (ReplayFast.packedGroup 6 0x4c5ca4b40e7812a1c5405a86dd0f1e50bc95380e725364c5a073c0950f1e08ec315932d0f4a1c5c3c592a70e2a02d4a17873d1236489c49287cd178a2f041e183c7251e525ca1b82cf0ab216ec073813b1d5e01a40d582ad0a82075c122811d06c24edc53b8b1d14c14ede5928e14a65b025466c80950dba4cb439e8919173a4edc74b879b0f3e1cbc2d285a7218651ea9dbc6dd07d60fb498b93c729354cb636e93c72a5a3a5cadd813d276e09cc84285a50b4e0bdc996552d87d60fb43c793172a0e2cfca4b4dcd828a373420053c78dba3ffc1368abf0cb61974249871107d60fb4a3c499d85fa26729dbc65b0e660e3a996c01528ed4a3e953805d292e380c9e34c0b812a1b747ff826d157e196c32e84930e220f2c1f583ed00224cb2388c72f15e6017211dc0950dba08ec388870d19e61a4c34880e127e23a7c29289c520ce112431586610aba006c94781650f36571c2a34711aace08ea387c011002a4eda11dc0952b6e1b7411d870d0e7a24645ce891b17062f04348869319e61c3c38886630c561504ad992272a6e1da41c8952d00360c440f885d700822414605879b0f32169c043953c981707c4188833f0092547c0b1823f0c9e302aa96d5c12a5a1e6c3cc928f0b06169c71680e9024206b40b68555027619842ea949682430d54adf8120aa5b1cc4a9695c181aa5704a8f55c78e62036c9fc55bf848a0d02ad9c6dd061e04f4a45818f241e09d4a4dd49b0f2a4212a4dc3ed0f323e2c2c194ed00224ede48b90e111f1302e2ac85a70f2a0b640094243ab1656cc034423b812a56dc36e8c0b04860194031936d0476196c39e8919173a440498b85a7253754742ac5101a92e0354ab294970626156405c858301d24014880853a8477302c121806326da0254adb86dd0e66175c553862b292e035409d85590aba02e42d3865700220bbc839878f05b208ecadf81008487302c05a80950486562c034872f091a50bc38a929a84870254adb82430e7a24645ce8ab318161b747ff949b0b761cbc2ea862b154e525c0fd82f12b8e01742c185a70022099c16c820d29324edc2ba83050481571ea4b828107960f1c00882af29de0e44ae3919f13f5571e39e892317762fbc48c8b9d12422ba461a9227011250c4a008c1721c206042689014a9371b747ff95b72b8d0f1e2d38e028487302c04a95b70486526cac58069078e1ccc246951f27f1526eadb86dd1ffe07ecadf93fb0cb61964a9a829d293556fe1aa85d5271a0344a4b4243981656fc51b8243142156fe60595beab8f4fec32d86592a6a0a7414d949b892a525ca4d80112b8b169c2ac55b18f2a56c42ac55bf812a56dc2ba8ec898170254adb86dd061e56fc0328063027a522c0c7920f07da302c13a8b3f2b831254a4b55bf812a56ec418862aab7702d436e958b00d21cbc246942f18161c543cd55b78f4a3832adac3ed288a00540088916ab671cbc246929aa6331e3c98c855eab6354741c183eeab5f2ba448186c7129e0acc37c55ab8cf256ac62b5081a1022b02ad5cde9064e3f442f0851cab4b1ee43f355a381823202acec7710eda0edc45484b90966566ea8f852890e721cc7e655938b7a564aacbcacf0ee1564e58d8c810bc53dfe2808f7eab2314942909091273d5636136840083970b340e582249eff3d3c7bf5587828a01f2ac1caa90ee53a7e09e8e9f031d55de06d8aa8aa172634842505f863e179a703c953153905f613a81d4812b02540be8624994b175c0ea416982ce05a419d470b97822c740f48ca4812b025452a950b0e16160c545905f20a20e44703870d016a1cf448c8b9d2aee28cc88f957b8e56311aabbd50b20be4144703956f8e1a559e05a8c4c99f31d0c67c90e0aa370284065550b812a05f453c870b0b062954545873d12362a342de8bc11a3e24645ce892115d22f145c189bb130227bca858a33074e450c6338c4721ae007c2869510a0e71c84839865caa1731348bd54c58d9e2bbaa30c3a7223d512e62b938f9fa24e3c560519b8da2466aa12c6912a714e9e10281c9038a546a385c09502fa29e42de93a7284a29141c88a8b0e1628cc17f873f20b6246c05d8bc1178a347c9898529148a28cc39f891b178a317c4dd898113de298c2b98ca48e17025438593a7284a0e4454588a90d4a02d482f852901be282439e81a9124a1f348b78404a0bf02540be8a791516298c52a843720bd509638593a707760ee497c809515be2444997817d0ab2155c1f9837d06ee050c31584850e0e1c5c10f9372a74f1c2c828c7710e1a1dca5a5c26903ea4d42385c09502fa29e45458a8d298a24c43858391168e2a0482893c316960f0c3b48663254e155c05a935b284a14a43e186b90caa194419b8911274e0752828ca8d07222d1c54090850d26541c56f855928c22442385d4c5126221b44308095151a05f453c8a8b130227bca858a450732477c5a386631dee1a043418b4b0a261564093857b18ae1f7c563882f0ff220fc3858a331fc60bfc82d937d20a20982385c557091a156495380b5284a1c2c32a85290f86337ca258910969705f404a8a79151a53144988a4523be1a0c340839910c216f454589bb130227bc2a48a630afe315c3ef8809103a18ac52a8227086e334439e891b12322d7caae8b4b03d55576002830b036a5482aa8c36f07a204caa85c0952a16)) (q (ReplayFast.packedGroup 6 0x9c2548b83168e2f043e7829102be0e4433687e906ca26f42ab84770c82095c0da82bd04be084441b83cb29661f8a47ac0950f4a1c3405a80e71ed223d418d8c4d0e7a246c490891917822e0c5748b9d1a8a56ccaddd22729f256de7758b470f9e490c013843702be0a444e987df08b620749308616ab672e745258a5908b61404a00912b8c2e0d1c68148f5812a1e94385873f12322acc4908ae912362e0c1b280e71ed2155c23b88f5050a25b44ed89a7149629dc5148c170f722a7c2bd86d10d9e1f9c2bc867518ad0a1639f892115d2246c3f48b83178231bc5118a31138e25649218b470cda15ec22d83a90c82315c142861698df1cfc48c8ab312422ba448d8b8318de25f44db89eb14a635ec22d82fd0f723a24367861710ee2a6410d912a91eb18ac11387a51ed21bc43bb8a7114fe28ac4ef8971149a0e9c39e891b124224945e08b83186a2ba43e69243228615ec6bd845b18ae2b1c30b88f5107e0b0485c86db27124192ad8c6d10fcd54de65d89fea0a332ec5034abd8a16143454e40599ed229c453f8a2b13be26ac4b88a4d26ea490c918821d00b11c2e04a870b157a39c439e8923119224645ce8ab312422ba448d885f178a039c7b495370b063d6c6eb956720a25664ad490d71c5a3dbc808887719da14c451283cd251e185c36793baab53438452c5599948e288cab5c501260d414666c934320a1559e51a940f188d54f635c86e50026004400a88f91af622faa9bc70b07e62af2a96cc1714954a3e6bd8a469dcf0c141b54abd81ce3da4a9680e71ed22af453b873d12362f0468f89250f9a24845748a7f148627ac4db897d14a6116c60b86170d9e1b445de8c4d14612ef65e282ff072638a443b801f2b512af655e858301ce3da439e891b17822e0c5de8c4d016a347c33191df14752af6073873d12362e0c5e2885f0aae419c6268ee68e17039c7b480950f4a54b404a870b0b06039c3d2870d016a3da439e891b17064a3c53f8c4d148629dc4f589b712fa2f145e08a3105fe0e4c62f8ce110ee0c940f0850b0a1a05743dd8abd0cde1f7a947c0950e16160c07387a50e1a02d46268bbd8e7a246c4908919124624949558bc515d22e7446487cd0ece12b47ad8bbd251e25b44d38a3b145229c4714857b21ea19d456386cf0da22a62947c66d0d0628ac4d58971147a311c62f90ed21ae4a3a385c0e7012a1e947b4870b2a5b1cf448d8919170651ec661ca4314c2140466154f994c214045998a77193627ac4db897d14a654dca8b845b182e10dc33885910c2e0b04aac8ac88e1755bc385549b99622852385c0950f4a1c3405a80e71ed21cf448d8bc117062f1442f8ee728f625f44db89eb14ee290c5188a7f14c2326c3858a52a8f70d84a0591df0cda53e2773cee7278f290c51893b787260bfc88f4ee78ab2049c29480bb1dce4a6e8ef929a9dcf3dbc3b38ee72a814cb600a956a8477483c3988dfe81cf039c679932d027a025436e86930d1e198c11d9085154e15742d382f7092a4dec64bcc971a9d4dee1f58e9700f54cb699680e70d1e198c39e891b17062f041b091df2a6d4cb60738cf302961a3c331823b24a2160c55ec73d123624644918bc1178a2e744648f5b255625f44db8a771486294c51895170b7a1f244b982ff2626142c28681e1086a2af2955c91b1706477c48d8b8325372a7c51052518ab204dc4cecdbd12f726742ac40e781ce08ec04a86dd12f639c49288207249a160c2d382f7262e1cf447c889511de00c445f8867122a246c48c83a705fa16f45e08bc5173a0c8c82d93132486435c0f0815d20aa2af2926d0850f3209b49265251812a08ec4bd9251040e169c98b85a50b06090c36e862b09f61cf4390891b1232248c1778b83178a2e744648d4f1eb64a6a928c09512f6090c36e87990f3e1cbca1b92ab048a196a4bdc0e7016a08ec04a86dd0f4a1c544bd83c30c5649442c185a50b4e1e3c98b873d123624644918b83178a2e744648f5b040e50bc824929b1a9d412603d904900d2035c29450498e2e41241339598a53700449568b9f11f200c445f8867164a435c623914321da4a3e0f0850d158149464bd871501ce02d404a8ac58dba4a9c2ac942f15894126133935098171564562d51d133b51b4294497b812a1e9411d899d044e25ec2c185a7262e1cf448d89211232248c5c18bc515d22e744648f5b05ee081c47c88ef006222fc433891508b6311c1d382fd228616f486b86170a1a0c8c0d9951092f71e9436e86f1210a4944a8382811ffe09b432d865d12f616ec24983cb07da353c39e8b9f0022488448d8921123224945b583a711f2225445f8bc115d22acc3e68c17248648c420182c11589267611d80950e7e302c48d9085178a0bdc10385a7262e23bc45f88b9122a0e9c4ce4b35966a169427d424380ca019c1214b358dba1e643cf872f25564fec82440e7812a336404a86dd01ce4cb43158b350b4a169c98b8207292e0044177872120e613ec133806504852cd636e87990f3e1cbc955865b286e1234122c4952b61039e996823b012a1e9439e891b1232248c5c18bc5173a232491380e7048a160c2d38f5b262e435c7168035166a081ca4b8099078e0d84a0583990ed21a0c2ba8a25164a4dec87643c7a1c22982103c5d5092a081a122c6dd00ba1cbc9fd8659091a12542ac951d0222) (ReplayFast.packedGroup 6 0x187c32d86591e1a06e414d81c5092a562c03d956527e2035405c873d01d224645598b9d244e500451b83cd18dd2b1648c8ab312362d2c5628c6ea06f12140344c6f946e3e047934b4ba0ae285c3948ab8958b14044864717973e0e7c95646b580b2187c76480590c3e1ad439e891915660f2c1b0830527ca0d2a388c63118311ad602c8de1048b1564294819128d908fe2e7943702af196c0dc860480b30254122932700b2025412281571bee08ec1f5858315121c4418793d1047e02d425c86b524ae40da388ca8914ea29f43368a2f24ee2a7c4d2893117ea3444562423b8e221c34679813d04751c4613986e507d6430c388865c8e2b37dc37283eb05ee53da0abc059012a09145448a7502ae2b7c637870d0e0e02d49bb93d1047f016411f82fd189a28ba265cbc117061fa4265423f80b2313438a415780b202541228a8907d60fb4a0286e302ae3e2c397873127a202541f583ed280a108c38b82fd145e2b7c2ac8557154a04f41bb848500d207d419c8d33047e569a38bc09507d60fb4a028adf0ab2155c552813d06ee0e0c24280690e2a07d49e995a7047e0ce238aca8914ea29f43368a2f24ee26948558eba8847124ca85415780b22a249e8870d016a02543c5871500b209141f583ed280a2a2453a81570e2e0bec17e8a2f27e21cd421185d9169601a4242855696970ecc5a54423884a108ca74471787d60fb4a02870d02ae29f43368adf0ab2155c552813d06ee0e0c242806926a22d2c0f78a2f24ee37d450d41578926541c0ab424580b2025412287a51ce2297c5208a750b7a279c4d9897924a21c5c2c183cd060a360a38bc7a51ce2297c28092710e2d494602c8095048a1e947388a5f148229d42de89e7136625e41e5830524a2160c6c15251812a44c63d283f2a1371a3c66c4c6f8b7a1e7c38b86dd18de236a7e3c50d0b222a72790ccf327f531be6378a7c848b0164544824527a11c5e3cf86b9182e2942122c24500b22a2453a8a4107322d1c498892b10ba34445fa8c8b0e2e160c562c9e712f2294422d8c19085a2f6ca62853a8e2f29045448399079a0c1480e424580b22a245208a7513ce26cc4bc809514fa1b7438b82450b062b143cd872f079a0c146058853111222bc46d8cb114a2116c62390d717b614ec789850d04362bbc3db8f6120c9302e1cc8b8310be477c1b486631f8d2b1602c80951bee16942c186dd151229d44f389b312f20b241678ac510d622bc46d8a5120e6116c62390d70cc633cc2bc8bdb0a1a519c0a5821b15ba2b047908b1b0516315a562c059012a37dc16782c90b4a1b745448b8323be198c83942458dba1e7c3cc92510e5e33cc32d8659286e090c1224717812a016453e86dd14ea1c3460588db158a169c3c78df7262e1c5c31550498f8601ea38bc7170e1a294422d8bdb041a0b64133936d20912b1602c8a7d0e1a025405a87151589302e38680b50e2a1b745208bc5040e50bc60585a70f1e37dc98b89132092286c4d087c3145d412638a870d016a50bc62683c32091302e10380b50dba302a673c3cb19cd415e52d873d213628f2734c91915662484574891b042e0c147344c97860a21dc285850d15de2a742c88e2c98df26f435c879e8e17117c97442118112273a073c57514ed0166637873d1232248457480e71ed256cc073809518de1cf44908c3512322e741088ae912362e0c5e0805906361c2c7b493272b7531be02c80e71ed2325c82b85830e7a246c490891912462f045748b9d119231bc7ad9130a0af0164733cdbd1899325e02c80e71ed229c439e891b178231be68f8c4c850b004c00a88be80b3025463780590b061c2c073932720ad016604a870b264e0162108ca7114b629346eb845b0b6249ea02ccc6f0e7a24645ce892115d2246c5e08095050a039c7b4805929f231bc38580e71ed20844a054c6f812a0a14738870b01ce3da439e8923119231bc2c18f5b1cce570439e89231192160c7ad8919173a2484574891b178a2e0ca188c9712da292c51490d708b6311c1d38a9f0c2e143433a801f2a21325e39e89231192160c7ad85a70b4a246c3f48b83178215243368c9707d637fc39884ca9ccf544c39e4c6f812a0a14738873d01ce3da402c8e6714ee31bc5184e6792362e0c38580e71ed2084451483a7153e198c05a88f585fa447a108c9250f9a084448d40598e7a24943e6891915662484574891b17062f045388a7f145629346bd86b922861e7c1e595130b1a0162142c0e7012a1e9447a8583050a55bc73344cb9dd62d1c33687cf004e12a41c8815f05220e1c62b8257112618ec26586409ccf1cf448c8b9d12422ba448d8b8317823da473395a9297653e2ad4d5a9149552ee18d95b7244d415e39e8919173a246c5c18e67244e56a41e390570cda10dc54f8a24850b025447a878f0b4e16942c187a50e1a1c5c38387150e16039c39e8923119224645ce892115d23da47ad9513050a44c64b68a4b182e116c86b8e2d1b7f1b3ca5d4285924623247ad95c112362e0c05a8365050a11dc25d855d1b7e44c2ae0c919173a2acc4908ae912fa294c518951721ea116c3dc90d70a1a1b3c95d4dbf8c562d1c33683911b7e325aa89c92311923d6c48c8b9d12422ba448d8b831ed229c453f8a2b135625c4526845b2286435c62386170a1a544aadfc019093108465e080951dd6))) (q (q (ReplayFast.packedGroup 6 0x297c75cc4f50d7617144f389b312f2306422d85011a22359448085910b1a1bf414792cc98eb048402c8e391506440463a8a5109ea089c53e86bb148237844f389b312f20f3460c845b11b62384688885f111e232448084730dee1bf4278828f2712198c16f91f50b7216442ac87731532049c1c88fd5294e313452f4c758242286c02c8a831c72290463a8a7c9c7344046f081211482016454185cf1fd21a543028ecd145e0e4c75c8e389fd344046f08121012a51b437386e9280a4a9c2ac8557028204dc246891300d207dc7f4546d82422a2488085cf148202549538aa70ab2155c093848d2212198ca36551999c23f52925d2a72495218e17f872d1026218c4758d0d1de6049c87254f9818e568a410c82103d5239647288fc95ab03e40608ad4a8db54740889404a593477c7b18930a2130c141cc91df079a44227ecc2df0d8e3912090c059024218b2773d41114f63f645164ba998be28aa313ca170b8a2844ab58a0a8243016431391011bc204849c986b90ab2155c093946d08ee2ea40ff8ee70e66181433192c90e893b9e773874512422ba41e6951882430164090862c97232e443b951d39962286231bccb1142d123e5c387730c0a0a9c1e0427780ca1262090c0950aae11dc13b8559024e0164313910107e637845d481ff02421e8439787310c0a2e1c3b58163067d04866f08059024e2ea4626854103fe02cc1e5927d07de51b4773873305f60c4418991d30c0a01ec0908663081a1d14490891912462ba45598bbb2a322fbcaa2891915662484574891b10be0dc4964863729f233b4247554595b62802773c33f07221d1448d892110be2ba47739518aa2706a45004ba99d420f3439e8ba912423a844308ae91a1a5062a88c1512831542e51d92ed147d541e8cf8a02a9f3278c4d786cf166953de65d89f6891f123ca5d54f19c5e1dcaa5dc99f13a635b2247c4611a75051e0408019091e051c2af52ef945237749778a2ca4a342242ac82a722ff0594034462784ee0164a5d86270b9e1a546f0860503ae3b3439f89211052494448c8ab312362f1462f917ea4a328fc50682e724a153a65cf8c5f255952ee13b91011bc23ae634a85cf1d7218140ff9089078205942ac5459891a155aa00c09d164f100c20282b102e22c9a9fdc48d0cb14f962549458a78316f45145377947628dc2de8ceca6d3198cac952e9872628b2750ca3f146a486451e43c78dce3a8213bc3c700b24d4413b8059078e4da4375807f25d14da686c8276a6a31cf4490927195d249c2974d1011bc225ea950c01524f7004ca3c5251a37e2832482c29b157d0f1e8808de100b218b47a3822704ee0f1c6f080950dce1ba402c862d1e8e11944c885cf120a494430281f32497492c03c52519e3e191c09b855a9e8f551475cc1fd1fd109de02c8eb9150a294c9e0805904ee18b2215c5c70b921edc63c90630a6909de75c809500b244046f0822704ee118c2329251078f294c22d8a8509ea27ac4db897d14c21cf49ab8921123203ec07980f9186a2ba45ce8cb708e60f1c21580470b1a2a743e88f470c2d49462ac925112f549c6a1e92271d5a351275cc05924e255820abc5cf02ad0446a21811100f5241600984ff80223ae213bc5cf0106124c8fd86610cb209dc34b801b09fe01044825271812a01648808de10f6209143cf4ef38b8a3bca928c1371e3e2654a17951ca3f7124c4c651af9e3e08fa880c0590c49415e230845f16693c3668f82449c4b380c4ce4b6f88c22d2e22f8aee966b0c149504123a4d2062c0ca8122958b25b44ed8a73215228ea4dcc67723bd18ce95691df05c7004400991af117d0176a08955480b3025402c805d13721ad4544863305c64f42319c09500b218cc4dcc059012a1ad402c805d012a378454493d114a2116c520861f14362b1453e87198b8a08ea387c5c50e111c363d28e708e13116c11dccb115d632b202ec0590c3e025402e86b51372160c2d285a705c61cf448c8b9d0e321a3411d94f10e1d0b8e04a85a70b4a1ad430f8de1158a1c3438482e30d5e14848fd85288e13025430f872f0ba637fc384470d812a1ad46f0870d0f1e3894171470980221c224dcc0591372017258ccadf00f126e604a86339632336404a8b190c66187c6f082e30ba638944dc8adf07d60fb43844b19a5fa1aba4dcc5d10ba62dba319c5cf0dba1a3458c42678b9e4fea02ec059012a1ad404a805d00b2160c30f8de104ce18cc38c82438b9e1b743468243166a4da2319cac5137218ca562c5cf0dba1a34562865a84cf025402e80590b06187c6f0870d0e0e099c3198b4b0e3118ce53f8a1d0c66294a5a5c0591bc2187c4dcc73d189a246455992ab1ede1d9c88f8f0c84cf169c2d285cf0cb61964a218495158a1cf4a4b891900222e74133958b220226e2562cc4d1371017602c809500ba1ad634f8cd880bb016430f8de1012a1ad402e872f158a1e7c35c87010dba2d2c3cf86dd0d721cf44908ae912322acc5ca8c191a892d2e302873d12322acc5ca892115d2246c5e281d7189a3dbc29480bb064e30645154ac580b2187c5a5905724a21cf41b08305158949461e68360a0af025435a805d00b2378462680590e7a2464559891b178a3784397870d0c0a075c30f8f6f0a5202ec1938f0da2fe28825a5c0591bc2025435a805d0e5e1c3430287070e62) (ReplayFast.packedGroup 6 0x20cc4b689a713b628ec5258a2908b60bfc6ae92951e1a305c393931f259a1d4c2ac899d03223d3298fc93112564d3c2c690f2a59b28ec44586631f954a5639b86b925293c3627a8a3b13b6269c4b688db11c234445c1888f119224042bd90eb08da11cc37e84ab158e4e2416f899d23ea05bc54c48338246048455d86ed031a18a40a38677106628d427a92cd0d723c32966c737252b38943d048339ede19dc2de91df126224cc49588d110aa344440a89032b5e217491e94310a1614344198d7b0c22184c8638a2308c2392e1e693ba906724c44688ba10cee48f4495885d0e6e1ae435d87990f421d541e58e4b232e07840f488329e1b35046bd4e4b926223445d081d71266240c6888dc90cee16f451184f510a2116c23982db0c2e010c725412395761bb40a3818d14e6293c5168a3f079a0e7c17f85bd0a92048c35c8d7b11b6238c5c18bc510be21dc4de87cd0af6450c69b8d0d232e143475ec1e1164d048e5168121147e0f3417f85bd13c626bc4ba87370f321e843aa87531d7a214c435888925c23194501819d0246010c66290651ad93af65e08f0c8ddb06343768a8514ee294c5468dd188b64a52376c1471ede0634a138dd114e6292c53c815707c22ff43768727182d37467b785bd1ba219dc1a1898113de28cc52a888b08b624c45fa8d11102a305c633850b0a1a1b145778a9d0b2214ea6e8ca87145a4f841cf8ee30ab224ec5ffc127263d1e4e3c98a42957706346f8940b028e0634a1e83610b7a2ffc1cc86771ede25944e9899f144a291c5509109126251a48a68899013a053c2168435157536c600888be9aeb297475e8a369a97502c2ba871897ff19dc2de91df126224ac4688db12b311c666a58a368ddb276c4d3896d2a9624f46ba934e8b5b10dc87e43e39be20f8c7d444f9950a1b0c546415794e61b0c53c4147824213e40a38de102ae05de39b8176866728fc53d8a1927aa1c620abc1471bc213e40908c39031a051c27c8de127e204840ab86210dda2efca7e846f0f8614a42ab897b08ee01e42e887350666181499d8c2728aa198c49d87e91de511be2e985ac82af378478f815709c1051e27c8121028e1cdc6de81778a4209143a9879c828f13e40c681471ed215246e88bff27b64b34a79846f02ed4b365438a55177e11ba0a3cdbd024206349f881470f8646b461c8ed8828f26440a384649f9702d42904bbfa9e61aec54046eda7c22efa27cc121031a13e431092cd14862a143768621143a294c6f085cf05ce085c6588857120620a411981d71f9618129b5ca5b1ab6291a966c18d09f20484965c621259315d48d8402f89ea0b9c0178618a3c32bbc30c51b1aaf228da8c4c01327e9425e70c8a86a0f329ec50c943b26d53b1e8c486108ddb29fc2e2946c8bf32ffc3938da48bdb50449f08ec682af04842e78621009e3784398874f0e9a4a9c2f685f90c0a07e495f8493091a055c034807f00f605a406a813b24d2040405c44e18b9e1814270820103f24afc24981571b0e01ea0abc6ed02ad3eee6888bf50b1e43d27b1c43714a939d683c8a8c9c9b560451d44f9831a13e46f8ca7714c22fde2de8a8513d626dc4be8a53086e35ac65b858d0b2222244438bc1163e2c742f18d7b05262fda27cc18d024213e41b08df128150a1600882849be30d5c2de8d4b0a0250f433b92c89a97297452384f50cee116c8ef8931126623446e48d1112062e842398bdb10a2075c0218e4c89f30d840c684f92b0229ca27cc18d0b7a55e427c867723be24c42de85011ec513e650c805d29bd0f8ea0585752a5506360c6812117f2188c027861d07c6295452284f908b6465450f81251a960c1410b8a0911c603cc8f044f9824206345fc917b07c70484311861d07c6290c529845b14ee16f473a8a1c87c706340908bf90c46013c30e83e309f228ec2c7806d024a516a27cc6230c3a16f427c8a0d146a116c2c78df1185513e6027806d024a13e42c7944f13f113e61e9845b09f227cc18292ca824b037c1ac853f02493ede7dd88da89f3116c2de823a87c704841f183610b7a188c27c8fb70a023e3a7dbc3d31847116c6114e75986237c66898cac87c7048430e940a831b0484966862329fa4b34090861d1ed2188c0c683e315023bdc5228a5508b627bc4dd8981143e352c6f8830511b62ba421a842d10262f04286857b1ce911be60b89bd11b50f8e090861d0c464b347db818d1ed215240bb95a7147a163c865806d0bf6163c22d8a1713be26ac4b88a01212e46c421a88cd125611bc1f1857b17aa315c49e8bf51a2214ec10a80f10fcd569e2a481210c3a188c966818d1ed205dc366929282ef163c0bb5293a526305a7dbc121259a188c8bd8fb702421874966857514c228dc52d8a5914c6555433688469be319b47758df1119a1b3458f8d4aab1728dc11d8a10aadf0f8451b5565949a1b3452a55619ece29e2aaaca5b0d9a298a966c1210f4e1cdc7a687990e0202d412292cca20321546889100a8db290c529870914394b3609087a70e6e1e64311861d0d723da4966830506c14b3696685011f1e503a966c8130e5a2ba442d9101982e2e527c7ca470e122842055c3050b7a1404409872d21fa2ba421c84310c22184c72c8461043a2bbc0558a989c731aa43b64c759f1e32b2090c059024238e45418a7d18ea29446ad8a889fd3)) (q (ReplayFast.packedGroup 6 0x1714aeb4e5fa81e28fc4fb8a3d0b1e397c54b55d9996627eaaebc30522e232caac0d40f2b012ff651f82ff17f94a3e1e9928eabab26044dd89ef141228ccae48a86aba7199494255d18f524b52ae7c7a91c014a7603a87a907e535cea078a4513ee163c6b951d7944a27ec8c3d0a3176a4b826d4cda900e93fe68c382311cc2475c1c98ff9137e2b54983881510d22114430857312be48ac94e8d0cab9b20240994aeb95d618626e0cdc1147e2834ae5c3a7042e0b9c4b54dc19b82477a72bc5ff1cae109aae3ccb1143932e62868cb8a4ab07e492a43538c1a0d4a7ddc6c31f7546c68d88a00ab6f2b644f95581947a46c62c78b2ea16343c450e5033ab6e2fda6b7c2171ade234a387ca0113f21c3c4f950238c02330e0eb8d3697ef173c34685ff0c0252a48584b1586b61d8a03ad1b1148629842808075151a4f8ca818ee3127a21545fa853508be11844f589b712fa0c146b64abb8cc61bda03ac12117ee46c403a95c7150a294c22d8a610a02290c1828abb0b9e4a9c6618b15143a075c1738cb1042e40cc42b49c9879a06a40798cb310b221545dd886d021a4d242048043143a0b6c4e44cc38b9e560203ad1b114c214044db897d1486152451882ff19862a349f195031dc624f449d8bf5102a217c2bb80750b8e172468680a3204557261c982ff0a0206a47fc8c4307a20f3c422884d178a2e74464886b1c46102c54c82e51fa9330e5fb81212362298451895c7150a290c17f850114a6116c55d85cf14c214045218a3105fe294c22d8abb09ea0f341c992a7162a075c69b884b108a30cc5598cc30c1648c2ae3cb090f4e1b943718f4d1c06353a856ca63148e0e641e9858f2a02308c13e893b0e5624ac42f857b0af241f485653598b9e1a342ff8601295208040fc92bea36346c49ac55c18732298c51283d30b1e15ec2bc90ad17aa13dc144893b10be465a9acd359281e291451a95bb87b2308aadbc5cf0d1a56ce2ff8601295207f40f992beab4f376c1729388ab17086c59354fd90aa20542e28636a36315d45fb91b129f9521e0fc8b14a3630484a438bf90b9e46c4ac0c1ff254e2c52a7ed4fd17ed5536a54954baa9a06e432f552b827602e2a7eca25148e116c51b8121079a521c5fc8a5d22da4a9c2e794df85fe0e6458a81d7164a4d2c4258849186624c43798a9ea90f28dc9648a4708b61cdc9b58e4314ba562c3d3946986b61d72852c9fb07a642947cbcf9717a9516e0b6818b0359513e39a942f838e180280ec39920394b261e692c8a7771e9c7018f4ca59327ec795921b976a32ca0dfc855060a38c440a836920de06fc10e91d099670c1465943298bc20ca2872c5bd10a6215c42a887715d224f4285850d29ca2f6c7158a9c97ef486c53b8a6121ca2fda90dd0e524364eec1ab92c8a777502c2ba90e50e3246c298fc9350f9a262290dd0e5243635d62ba8a3714b2289452e8d7515420d6c49a83cd263e27ea90dd0e50aea352e52c8d4b1ae943969dd87a702422fe47b490e51486298453b8501060a204c574921b14a543969dd87a71e9a1cdc58481210eba0f2c35c8bf921ca0d5ca17543b860a45c4658542f9ed251ec498892b10aa344463785011a060c144698a0ca1cb4eec3d38f4d16121b9435c8bf91ed251ec7b783ef285e0644872542f926224cc40a88eb0a02509e52c8b0f14b5507640a8158a1a7434c0ac54138a024fd67718f4f12754eee9dd8a4314c229dc54693e30b7a14047b2cf651dc54eee1b093598ab2049c7ee50ad92ca274c62b880914c6163c771893b10be24f45fa83d3244e534422d872b215a14ea7eec57514c60f341828c2d07323f7290dc5010b7a204c56e84371af64ea42f186b924350396057816301c94d0e51b8a590b7a3e3a091d3e32a2d0486090812312962ecc3a985250ab214840b180b51552535a98fc7cd21452c865908d3696ff286451f8a73145a2dfc8e952cd945219945155295988a282a947d41314b9252e0918121129636a63d183f29297048c090928f09c3187431084e1129517b687988fd0df9138630e86211bc238e43a384e10bda38642fcd4f30bf217148808da889c31a542704e398ee238e4454528fa59a048c090931f0c463c367b78f0d17fb297453985bd268527062de86c317fa4a54947843709ea270294ad29514454a3e51a8f7f8b1e3dfa5fecbfd251d4d0e9f093d526b14c7e09081230c521ea4966931f29454cee507901314454c7e2de919500da503c51a92d508b6163c1bf8d64a59b048c09092cba5963c367868a4b14f2163c7ce8a589e1b16f47868a5514c645bc21b845b1b122224443889117822c7c3e685e325121842786c6c3259a3c3451a52cd8d8616f4551893d11a237245fa8d1104224a3c308861317c6163c5b79004a597063451f8a73149e16f40c68a5d00ba22bc9f090e0a52b163c6b55079a85e51f2786cbfd1af5241e54394f320f106363d4934482ef4d0c3b84147945a288ca0c941d1455048e0908123120e37840bb8147031a04840918621290e063409092cb024525ae4b59230957736dc53f49078242048c3108147031a252a419c90708e51bb65758ad88247051c0c6812314862a1453b8a53146213d41c986ed1af6236c4708d11178a223c4808d37196e178437b46ed82422aec94a86ec8247048455d86ed031a18a411381470246) (q (ReplayFast.packedGroup 6 0xc6c96a8f6f2b011bbe51d8a430e6e16942d392ad16ca0f2c6af89f723ae28d421b8c8884fb1a34a1b422b8daa2f946a58583063608ac76d806d0c46189c3d492532ba209f4434876d0ee20e4c5db81650aba136c37787c512c61c8a313d413151908ae36a8be51a961cdc2d285a70f4e08ac30e95cf0eba4d0c1ad946c84571b546a5873717ca0bfc2c18ff92026475c2c18d4b05fe2f9480982ff0726189c4d395a9149625b44ed8a150aee22bc45988b708b62f1461a8ae90f9a0c8c7d384330c2e38a462b800f045641943f346278f4e0c6c3b692d50c4e198c466933b086e3012809d47514a53fe62808ff88c4f0c6c3b692d50cc6404c3134ff98a920bfc18d930710d238a41e68ff8a6870bfc5038d4f072640243728d3497cb352c53095cf0b062f9453193431a263b8a9a1ca59148e5744aaa8d7a97cb573c39b87a914b235d48eb8a1117ca30fa8ebc7a90c4651a26bac31b079a475a6a5c76506c251ec2ba873726860c6caa68d4b0b9e291c22d873514ba291c8b6831b079a55e431094df0032006c18c4d4b9aea352aaa6d36b14b94d0e3b28361268651ee2ba82ff0b06152453189d312ca3b8c27b83d3095a15ec49e893b102a2e0c42f850d283e41f40938c570aba202426d813302de16ba9a1d47b0b4a169c2ba87a70e6e1b743cd83ef0592090c38e862326851c7638e87c50e4551eea3d85750eca0c6c2a495c0a8f71cdc3d3947b0aea18743ae92c906b63e3aa94c50b08be37b2a3dc2ff0eca51ec498892b10aa344440a850110ba0c6c4e9896514b62964285959908b635ec5ed86cf1c953e7697b860d0a71252e407906e87a30f4468646d580ea1b542e28a7d0b7a297c4a585751f39218e7ea88118cf607a458d46d580ea297c2ba807514820c6c528845b0a92297c28089b313ce25e44a58a890daa2a0c431862f1f3a10dc6c4888916be1474060815d10213e765448f0d14e91b562a4807514823d2c52f909b1f3906fe1f081be88571c9c21546d38daa1b4aa1cc77728714e260459388a073175481c5229860648a25dfc6f1177d4ebe1a680fb01f24eba5dec0371779548e33d95aaa00352cc800550f8042569a49ccc471271395e2e88e56a9772594a5d54edaa52148274fce9f00d1061e01b8186a47f023491f52258e5248929ffc5db27fd307e2308c1e925348f449453df861e4f7a9f7d50f0a414e260109388a6a70c3c9a952ff842e4bfa8adc30f22b50b8e00a82e28bdf019c2f753a58b8a4e92962c0132589226617f889899470bf465152298a0e48a29bdc6e926f50bde17b8adea6e30bfca915363833253b29a3c311268d3c0e2eb8f02a4a70d94929449f893e4d8a8f1c49f23c54b2e3cb9370a4ff0c3c93f51e7883e479a10ccac718ae2a6410c8ac0a53b12ac21e45b585160a4c63d85b50dfd2ad61e881a31569482e045808d081546d63038603170e17442e993ef121d409e34a902684331b1c10c861290230e4c2808811109621145e28add15d22e744359593166615cc714867b18ae1f9c7fac6c7001e184a408c39305fe14041928de503d20784ad185730726315c56388931582117c408886d1c521fcc47086170c22003c673c6c515311fce41d87f30a6a1634240481188be2fd4688881116661202431c07514be140451782ff14fa17149838845119a3fd44308a83072615247a583251fe6379406081d7236a339c33183cd10c5339e03a81210c0e1804397855919ce54c28daca8313ce26cc53a86652b25420606085010ae64c4c0f095a300aa315c44d9080a3630f6c9054f4b92f226cc52f8a2f1516531c28082ff07260f4c771893d12762fd440a885f203e171c2e494a70aee41bc81e8f4a9fc717142b993131666315c3f38fd78da20874a0a4f9d80ea1e9453e85c5145e0bfc2808877115e4c1c422886913ce26cc4bc86f11f3a380453a4f9d8ae60bfc1c9832501823fc46f28501134207a40f08fd518ae20fc56090b908be16cc29a4e5f9c0229626d4c50d0e82246c5e28c5f124a1f345e0839305fe3f8c98981e119721fd441e95c30195099e346826697fb027413045f98aea28c203ad29d00ea17e46d48e5f02423c349658bfd1383270452c858f1f3a292a5fecbfd14593c362e786950bfe55343004e5f9b5217e494e80750242298c4c089bb13de2a1c72f8e7d14f216f452a85770ae6116c6b584371b1216342c88889110e2f0458f8b1d0bc6319c8da8d7a9cfb173c34a8ecd0c01397e6d480750bf204848ca8e5f0b9e1a54ad94e5f9b524a7478680749c330f4c5518fd71a19346e4dd89ef15022a1c52a86bb0b8a116c75684f51a363b1c688858d0b22240496082e705be46122fcce7d024201d46d4929d1cbe46c470c83592bae07fc2fc55d78aae52a430186070e661aa40244e7d80ea36a496591b09c330d645408a870d76171496595d7120238640ff8a5508b613d49608e7d1d8d575e6888ead14a946c66d48f6f2362560403a8da9253a46c492994f3154624f47b795d71f761404a798aa312761fa442f85590aae049c23b836b07221dcc3318ef31b493eee7dd8a46abaf504453d93e1165d46c67b78a63148a26044dd89ef150246cc8b78a330b8a360c98388690b66319272fd29d1b5246c472f8a44a36336a494e92532bae50e449e88552bb214041828cb32361575e5048a812366) (ReplayFast.packedGroup 6 0x1ca42dd8f6914ee28546ae86dd1962302c4294db78b764f04515827d173d1b5611586d5144228dc4e5895d281e01d42c18d73147e36dc52286c307b21e0c49e8bf51a22407c29a846108be2bbc3094db79ae628fc03a85831b6e283471a8a3b06c21e8c71c4e3586c21e8c7068a3d0d7619948e24db78e6e0d5c6db8e470f460d826dbca3f146e28ec6b58a349ae706341b04939927a2fd480f471986ae01d476d84e103fe4954112824d239e0bd419c82a50e66456236ac22b0daa1c646b980748e331c6403a85830e6e16942d38e350f4624e47068e390a02258c80989cf12c229341828db710ee54a423088af11b640147c7caef158524e628089c7132628b45cf82af1272282c7a589f51ea6288c6b58a289e9731646848cb29c6b01d42d385a50e32160c2ba89eb136e353c5428501055e24e4a8b8a53116622dc5fa845b09ea30d442d88c51aca11cc2dc8cb30d8a011c0d18e3492730b9c658885710b221544148ae9107621b4599893918e238d238cc0750e3235ce2c183051ae51c6603a85830e6e16942d38719031a25644e38993173e098c1e58f6f1b051c663d387370bf2383c2ba946c8dab01d42c1822b144a1b545318ee3127a06fc0c68718837f298c03a85831dc624f40df87199f7629720dfc549037e296430e9359215a29820dfca610732298c03a85831dc624ec42f8b83127a25944e9854925ea1da42bd84ad0fc6315c41b88090732215453183d3133e25947ee8305037e41bc1b48cb90376474236ac0750b061b54530818d0f4629747068e3914b62964523916d08b61f1236ac0750b4e169431386d50e322964666d54d0dd2173c52e83cd2af20c1431081ff148e45b4605860308b6222473f4719a59255e41aa87188dab1cdc3d38e0f1f1d08ae1158ccd0b8a29f42de8a750b76290417f8a5f0a0226cc4f389790daa160c18d85491e960e4c2d285a71bee1ba415794af0d2a510ca9a936d2136244c5418099079a3d549748869108a48ac7588d36a5d32acc5ce87b9246214d410d8c78999b08ac52f8a410daa0bfc4d989e712f2160c666528f94f21a545405043966243820c3c18723b92c563118b149b4b36943ad4f9585d624f26b9c501102e21dc41d893b21c235ca6d2c0cf0ec535ce7718a549383310c4ff422b8daa27041154d1d8e4e3e545464ad59a124b824e0cad50b7a1c9c2c189c1148a28ec6b98d1d147d35ceae78360974b1a5481381b90cb5270656a831b1ae601b439385c50b7a2e944e086211e1a369454049c194f227045394ba58e4e2e9492987270aea2a34819cc2314a535ce56a85c50b7a1c9c6b995cf2ba23da26b9c31b174a01b431193cb206615d453f4ba5946e298c1e98c23148d2b562d385a50e6e17142de85bb0b062e946b990430f462b5451d8a3d26864ab256acad50f461cdc2e285bd0b764a3c1c992e91ea64d0ca588a7aa5d31e8c2de8a732026292a947c011002a004c45f8f91121d2b563d1873715aa4a3c2e285bd0b764ba49a18a01135625c44ef95c8a6871a5437494370f354ba64ff89a712da276cae4528f802200540099233112a00c443395c8a08735cc5d2858306c215d48214d73974a169c2d28d4b0f4e1cdc2e285bd1ae61b9413182c901ce35d630e871c9ae71e9c00880150026243c12188be9a971e9cae792d51ed12e962d385a50b7a1c9c2dd85831c8629645d28a6119131e8c7c84ba58c4e09f452e86e9063645b452394d108b622bc4598b83186a2a7c23686630852510ca9a8ad084fb1cdc13e82628c4f004400a8c8884c71e9c372879a84571b542c18d4b0456189ca078a3f174a098c5228d1d8d86272c4ae82fd07b234ac49e885517ea1ee41a5834d0a6a087410d80ac84c7290c51f85830e6e1e8c51b826314763d4cab38a35141a22cc22d957484c7272c4ae899704c52e966a58a43174a0bf46b94ba5946e160c4fb87a317492f96ac489a095ab0c6c9748d1c8c4f1b541158be51a96160c56a86271aea041428093f5150e295468d8d6b14f23dfe2708f0c9aeb0c6caea928f0d863dfa56ac6d504562f946a585830b4e2b546ba50658d76574a56ad06515a94cee34a823ea0cb0e4c280873720861e8c7a990652386116c6b286b90d761e6ca58869507de173ca1b51c39eaa283a832ca1927aa08ea821c3930a020bfca8b88af11662f1461a83250a3632da809d0e117ea23144598c351206116c6b584f513b615cc3b684730b72198ca8788509ff3004400a801311f1258e5398a4f086e43844b188ae95ab3fe43d18ad505fe0f3480989a712da276c6c150139ad625844e7899b04c52b561c982ff135e278c53983cd15aa15dc52790e1115e2f049b4876c9ff32a1453b8d6b14a535d636a822b17ca160c17f90431aea26fc4c58ccd879a360a5d2cba5199935d61c98ccc97cb160c52e8be514c63b8c7dd893c97cb352c53087370f4635d45f28f8f1ea70d6c7234be58b0635d408287a314b245b4523845b0f8a296c3b686631552052c5f24c898026245a5f2ca4708b6267c4b289d305fe0f345f294d11aca22bc45b86c51782216c2f1842d275d2f961c982ff0a1614345b2884b108a2ba4559885d21e6185c3628e4a96cb34dc19281e11ea51f1635d86650dee43cc47e46ef8d76296a115c6d51a9608ac5218a372b9e1bbc3e249639782470a3e2ca450f52))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ec2bc8d7c95432d2c1e38a61154200ac50843c794c2198c33383c695432d2c53083a71a4615ec55043c794b6173c7ee83c71efe42d43134d2385ca19fc71e4b4b8f464caa550c3a70af2089c4e989650bb61f8c40f8d11109234dc72c81ec8c7b289452e85a314c6017c52e85a32b9e29841d3861d109218f4aaa85cf0d1a408a31eca5d2b9e29842d18a63184e24ec5c185790af62a7c3f48d111092163c1d389d312ca176c1b285490c7a1a161498d368c7b1f8c02a883711e2226c34285c50f8e27a4a72915d08be128a2d1c73712de1e9c7c58f7f0c4e169c7a64107820e18f455089c7132625645128a29278228b45198501205a163c6b28b4b0aee168a5a5c45f08c225644e38bf51a22407c5778bd69543041c31e8aa1169629e42c781571a4614044ed896d1bd5319e48086fd05be50241fec93d120223141fe85b898c3068c2dc43fd8f060ff437e4bdf87b250e25a5c5bd1542140463092db0c7a2d2c4628bdf0b1e1b0c2bb8d6b1eb625842d14bdf8b7a140496d898113de29546b592910b1a1644444888717822c7c4318c67258635ea5a5c5bd0a0223446e48bf51a222f8c1088b332522295480f8bdf16962f5a6f8cbc110c536b66d6911320093186550863d020e318450c8a871be224f498094389be3079c2de89e312ea234442a8d110bce539421888e898c3041c31e8aa127c215dc2de89e312ea140411393d5149e14d421b8573115e22cc5e08b5f186a178c58e8c6108e20a4c8714deb90aa2fd44b1c53508c2258a550c1070c7a29645318a5d0d86163c2de89d312ca34ac49e88551a222f7ca72896388be23a617e83d9275d18f655081070e7601d43d1876d0cc6565c31e8a7114e61bec525463d95421cec03a87a30eda565c33181070c7a28946ee8f75144518f6550873b00ea1e8c3b695970cc6041c2a48df11ed20d946f588e91202258c8098961149a18f435d92c985be1be2809c7a32592404a31ec5770ae6140496d89cf149a1aec37c86f705ca13b42d8863ca5b700e401a80372319258e7b487a312c6293c964c5831eea1ae46e94deb9ed2234442487a30bc6146c6f587709be3297452d86bb1be224049c04df19a22296c612cead148d2a869df8107154237c231ecd650fc6015422f8837113611f431e825f22ba00143098c252b2549ee5538fdd1a9e483e1f690b4a3a336c485a82851fbb3f7418b8145241d42d60a1851f211936c61f5944507da00546d84aa1820e15d4550508d80fe169c58c907b892a4b6a550ca59154229727eec6e904e64dec2ea84950cc13f662de861117421184ad2887e9eff0facada4ba18b7a305c3088fe508be10ea550c3a70b7a267c4e9896515423f6449888d117423ba60f08ee88b4716f42808d6508c2240449e85732362168c3f3908d18ad3ba6688885505fa1ee440a850b0a1a31e43dd86110d8a1faa083c73b00ea041c6dbc7a9248d35ce24986df1da62c4c03e4107a77e35cc6db8fa90aea29642de83a7133e274c4b282fd185a0f6471a81070af624f4285850d10922d926dbcdb714ed3ae642a8bf50f7248c41a695530a6936de2de8db7151939563bf877b07961ae474b4e3585fa0f64a0e4d738e7601d439b896f0f4e3e2c6b985a71dd249ea6b9c7a712de3d341f68d731a9d36de530897d136e27ac9f183d905fa360a6b9c7a712de3d34a2283ed296d352e07d80ac99b3553c5314ccd81f603e454d46d58c424562055c623143901d603a8a4101562a2ca638a5f0a02307c771893d10aa2fd429a845f07a6279c4bc8305275d08ae0ff9255058d02ae03a822b145e02ac2dd85bd0b8a29d453e94650d2a3b3472a8e7c815701d41158a2f14be1b54544938701562a0c66681211bc2294477e8eb914fa1a5483c4ccd9cfa327653e8b699d722942163c25504a20b1c1124719835232cc64e8c2e815701d41158a2f14be1b54544938714ea2a0c38c85910b06140452089b313ce25e418288170e5a204c5b4885b11d632c46598a1b140a0d540558a7d199a02ec28e843714a13336666831306224a9c48940ab8d761994588825901551c6603a822b145e297c52086d515124e1c53a8a831366279c4bc8718999b0ceca2c88a88e3314041828817102654a46f6883b15ba2ba42308573200a15dc07d80f915de08644a7867b0d8e2c6c0ef8c7882ef05dc66c46d580ea4f420dfc5cf216901d636a872700ea160c11585c5037e288451e8d73147e1c645228d7714691c661b084e18f4638320dfc6d50b8a16f4394872700ea160c1158d4b199a36dc0df8e3509c239f454089b1127a1c64a7e4e3594f254146118a4a837f06fc92987290e4e15d44be89eb136e2a3471a90749b6f28942fc93c11efe28aa666cd4b00ea16942d38db7199a1e8c7068e391ed1333603a85a70b4a160c7ee8ccd0b8a1c9c2ba8d4f150a29fc7a58a0706b2545c5298465116622dc22d84f5186a216c2368cb10852287483d8991062642b6188807a999b189c6668a609fbb16f49e54db78e6e17142dd8a25278228ac5cf857514621e8c9a14d4b80ea160c6a58db7031a06fc394872724a615d44be89eb136e2a347718e35983e4d3c49e4db7944a17e4ae793c09a97171403a85830b4a169c6a58db704fb1e9c39b8e0f0b8a38d43d387370c3a2f6439385bb1fba09f47a58a009fbb3d2c9194e358b7a) (ReplayFast.packedGroup 6 0xc3c09187cb0c3a186c6218ae10ba6369c0a28d9522d21a8c10083b324fa53bc59f4da78ba61744a4b4d95861e2b7c0a28eff27be0cd405c4ae19abe2b8400d81f9162e01941da813d031e2e8c13783f701021264a154ae19abe2b846384d5f80c6080458b4c71a4ae01a409e93de9887186c08381230f96187439d8075086649546218ae10e5e150c3b04c43861e495c92c833b040203949ef4ae18d422b8230dc10702461f2c30e873b00ea0d6422392550d42310c5318a5b185a24f46888c710c0e07fc7c08a4708b6186a638c4b1088241aa621c73b00ea041c21991750e7601d408384330a020f64611922695c317fc25884412516525a3e5c1230e7601d408384330f952366a3f88d918891f2e9ed85752a99048e39d8075020e0c3c2e781230c3a310c34690c30c0207e43e5948b24ae530c1fb8e9916311f2e24684412516245c48888f90a0256ea091c1070e7601d418785cf0c7a10cc570948b0796111c0918a5d14c628444fd858f0f964d22619cbb506a1111e1ac844695c3173c34b848d210518f631083572605111e187925724b20cec10080db00d1048e280857509f244bc49e8bf5024510ce5a58cc1076e2d645c386a90d5604f40c78b9322b609bc57083f68483181405a86008227140417e87b91a060c943f585c70b92445a083c73b00ea041c08984330482111c2ba863c882b3f743d0879907da2e7c8fd8493082918f639b86b90c7a2a144b787a716123e2c2d38d4e8c7b26dc4f5897d14621ae428086c70d8a0bf431e885517ea1ee49a788150c1210ac07c85388c7b21b439b8a310c7a0bf44db89eb12fa15cc2bb8d5f18662874173821718e22a647ea8fa703c640d2619c8c5044e438c27a8c329abf160c2c885b30f4235f46d34c3388b643842dc88b30346228661a8d950fd518f60798d5f200636b2223c2410aea1cec03a8107022610cc35c84f9151a187484c8e9b18861a34549844688671ae4ae78b4b0c7a2a1ca7985cf0d2a10ca31ecb4b0d72176c35d86c3177e4a3c2e784338cb2196ca54826d04ea2b4220acb132632198208cd16904f1044e39d8075020e18f45a582410bf21cec03a81070c7a10cc20a890104824b0c17e857508b62d2c39b8501143a43c410b8fd3140e186454288e111c618746ef896f0f4e20ec42d8f8b0eba43841a58d4f022604642c183cb1c9118f608384330482105449e890111424b6c31e84f5184e1bf41738a1e91570e9c7d248a1882a24f48f0443388660904083873b00ea3b8445048a787aa0b7c20448a18866105449e8c27146518f6ae78a8727c24c043c14433820e18841208415127a2404462886d0e7601d496184330a86229c5a58ddf0c7a22844558b1f100e2fbc619463d969618845c6863d1865229e6139023035247d42bb8575151a15ccae78a87258213d4809443388b6188439d807524e61cdc5a58f530f4e10cc45088a7163e2e748798c351e32186471f858d011208c4577443388b614045c6857718662384471888f1076216c044843321f243843dc858d23464e82619c45b1e32305c30c8c3321c238fc2c6834929662bba619c5bb116615d46198a84a34713d48d152738aee309c22d862124e62384471888f1076216c21990e10f72163496095cf25b54b064f789bb13022a1c6be92c0a4e727bc4c0845b1e32305c30c92e921c249cc71f52e98b7622cc2ba8a8d2b9e2a1c619c4f518654b6e2ba912ea5871cec03a8107082a24f487191e1984e29528d1cd7d0df944be5469113a7c634aa871cb4b244d408e6138a088c7b23845dd863c914b1cdc4b787a71f1615d47dd8d4e882b090420a88a5146614045fa858f1f47311c5114f1988be3c62452c241114a2e346888bf51b923e8c22d90e1182e3a3404486190b1a468a7d1c241082a14044528b8d1a22372417e8e59042229542c783d91d713b865a585f892c7116c77044158e7601d40838b4b12c61bc41208fa313d625f46888bf51b9214045299517196e116c746858d082a47827d1c5750481105622f84150c2138d639b8a0312de1e9c7c58fbb24652fde39b902292c709040838e3504822fdc5fa8855114a14044b18106988718740df4bf78e7601d40838b4b188634441208575150a18745fb8fa2988709040838c431c6b28b4ae785f89887310c08390e30481061e17e81871c69438e5fa8855114a14044b1cb8d21c6573c4f18a8727c2258a871c8a5171a2fd442a85010aea27ac54693e312c5310e12081070e7601d439b8b4b1886408e516896f0f4e3e2c5cf8fbb8b4e0fb43ce4c438e6e310c7a987a72741310e401863d8aea18f2550c2fd188518f650380c520a10906083873b00ea18f412088c5120224f455086c50d86298c5a58fbb14c215e42bd899f13a62594523916d10a235f40d190138b2216e2550caa10c793eee5a583c69543309c5318b4b078e4e02120c73b00ea041c31e8a2510aa37245fa8d1115421cec03a86c314c62d2c1e38a610482284417383a7148e21444848fbb0f9a16cc2054fbb948e5344393912e84831cec03a86210d86298c35d8a5b1fba173c378824106b6291c8b6845b08e611b4021842926ca180c0e1822484831cdc35c89fb04820bf48018ada848327ec17e8f130c1e0902550c1070e7601d431e8aa11f76298a6f5c3a300aa35ae45e8580954318f45508a249a47)) (q (ReplayFast.packedGroup 6 0x39419f5023950e19dc53c4f21a4ce28ca770c9711356277c5644ed792da269c4ed8ac89d671b0c0ab4e9f9a2a30aa74cd5c7148526162e989849ceb4e6c1c64e498e4a1c6c16582f2965b292cab28b2d141d38fe2e885d3122d386e3368a2a9b9b1da46a2866d281536b618a909c9b3b08241634d95a3a628fa6b9d56f14b23e049634d49903207b268dca2119ba27d268bcb251aaa2a7a671c5bd1636179c331842920f1333e4648bd2845718841ab822a983f4e242dc4bf380ee4d925f4c4250ab92f4ea898f850b7122965398a7113fe292c0d484f511492cbe53d8a4d14024b4c50b4b29a97a27a258ccbbf22a52c0e3b984bb265d23669668a2c914b16e45e98ce48f971224997420b854e082a3c1c2cb04a51c2e15583c8889f12e4227461bab2e1db22d1c61b265d110634a9330831f11042ff41579a2e1df2083ca7902ae309a07ec1ff27cd039e6a4834a807f1cec03a803f01fa063c38580e714b2168c5f48a6281cf041c0c7818d0e7601d445280e68e1700fc083818f031a03f47b4873b00ea0c3c20080e712ca274c52c8a632aaa296c5308c270cda24f449d85790af623446888b830fd235ec3b492f5284e0e443ef93e71106075c4ea85e888031cdc3d38e0e81cf041c0c7818d01fa00fc2a48f6901ce15d420044ff88fa127c59444018a0225f454693e3136e29fc6169099183e2cbc49e893b17ea1fa42b985350c72117c23e8cc9112d039e07385750a0225f454693e313d626dc53f8c2d165e19c4337893d12762fd429a85770e150f1e50a8a772b0a29c20c7c401020e03f439d8075031e0f1c3e544018e7601d408380fd007e063c1e394410802039a219cadf27ee243a200d3a11a8a1aec7ba9226878f0edc671418f81fa00fc1e3818f007e03f47b4873b00ea041c1db934716b210043318a87143e2efc8e24401807e063c083873b00ea0edc9a380fd07c6005c7b4830f16b2198c717932103ae071493183cb199e4ee20c7c0fd007e063c1e3ccd9288215d46d3418f81fa00fc39d8075020e0c3c1db818f1a020f1c07e803f031e176439d8075020e0edc7b4830f06ae4f9c19d81d703f64f7c5ac93f701ca198c2c18edb020a3acc68d926329e60f2c3c18ff7127a23345fa85e52b51063e39d8075020e0edc07e830f031e0514200873527be456c14d876f0e960ce20c7c73b00ea041c1db80fd007e0c3c0c783c7878e04f4990820505522d621f1d42d14f10f1e18793df071a019c031897721b5063e39d8075076e0c3c9f381fb18e24f7c5ac84b90966050c2ab88d91dad03f639d8075020e0c3c0c7818d03ea03f439b8fdd0f4e2fe47698f8b0b4e51e20fac30f0bae09d421992750dbe004c0a1838d284a495a07ec107031e063439d8075061e03f439783c7037a3b6c0c7873b00ea041c187818d01fa1cbc1e38b3f037a0664579928a837b05146e68b190abd03f6083818f007e1cec03a830f086613fc1f18145167e06f407e8b0303ea49f45d14b03a4b2186e246928a89ff1cec03a8107031e10cc187835710620f8c59f84ff27ce4964348848d17e513fe0a2830f01fa13fc19b8e99210913fe0a280b91dfe2b7a07ec0d101fa02e21f1c73b00ea041c0c78433031a0f8ca4b44338dc209cc93a43e3892a041c0c7873b00ea425400a83f71e420194a4543c79da635cc03d9546831f1cec03a8107061e063c39b8fdd1da6138493d8aa7066a423427f43359fba004ca2290b4831f00fc39d8075020e063c2ea85d702460f8a0fac145061e495c19a848d01723bfc2af41bd92ee0814153840082470c3c1db81232b1a3a4c03d8432831f00fc39d8075020e0c3c0de8275031e07540fa822305a60b5470d41f58e7601d418793e707660ed45658edd2109063e39d8075020e00fc0de83c704ea075c0f881f5274e063c33184b316261ae476e855b0286484c6da83911cea1da4498892b11a22d3c6138b1b14f10f1e13a8017061e0edc9319347071a04f4554932129b64e9a0dec73b00ea041c18783c71b2a06f419c833f06b203941c68ba304e649f41fb41bda4ae0ecc246861b235a0514581855f037a55fa6cac73b00ea0c3c6ca820512ee0aa415394db070d365639d8075061e07ec30d91ad028a2c0c84281bd0b5e55fc74c8b19891a495a581cb030d6d186e24a861b0d6e12e4953909511b33c142d7461b892a420a1e3c30f076e38341e392cf067110ce03c83f6878f0c3c1e382050552536c74943c783f6048e5ac869b1d3d00fe39d8075020e10cc0918737007e168c4b787a71f1636742e885d30a8600441e345438b4e2c621e3c5d30ba246aa01fc1230e7601d408384330c3636b42e885d3078e00fc31087cb15c23654570938d01a22b7c2c1857528ad0f1e39d8075020e048c30d843303fe38fc52e8a5b078e284435d88d8807f174c2e8873b00ea041c2198737007e150c6cac3591b2a019c9458adf09b612622a1d38d0ec203442a1403f8ba6174401d803f15c20d5c1284e3f9b5a174c39d8075020e048c30d843303fe38fc570c5d30ba22b8271fc2010e7601d4187814515be4f7c2c18337017203a48029271116536b639d8075020e563c0914c4380ca310a6d3ca8514a61bec53f4c4380c61aca570c01d121e245489e88b88f9729749b58a608c371cdc6cb417d8b9e0c3c0fc817c82471cec03a81070866) (ReplayFast.packedGroup 6 0x18a46f08529047e02ec33180929c4b2ecc13180570e6e3b647128ecf8f3a1e6c0a685a70dd2353c008905d002a488c9564e25a82e015c39b8ed908ca38942e789951b0e395ea6a949c9c4b015c7128e358e6e3b642d3879707de0b3c6dd8dffa0ce333c32e4dbb93224122131c0570e6e39c47c586dd17f21e6c2d383cb04c610043118ddf0e3a14fc17792331a9e2e7c0d480f31aeb0bf421242638e6e015c36e879b07962fe42d38f8b1ce2013c131896f1a9e3fe482e845b042e27345cf83a7246225ac42b82db15d235d45ed8db0939b41741878735182616ec09282772465098e02b82430e6e1b743cd83cb1f1639c413182cf059241cc3318cf3199e4fc42908529017614fc59789cd0b7a51b24e6cb2f0b7a27348ef8d01941a28d413b89f6939b24c44e688d113e634b44fa4ccfa0ce271433040578e6e015c2d290d90f312fde29f91c08e1f0d5c8e542459ed21c3c5558a03048a29ea387ca4f238a283a122c6fb04ee286202bc73700ae091437587990f36160c2d380150022004c48783ef0e1e14fc8e08c0f00164792387c0150022004c00e923301e604ac47c424580ae1cdc3788e71048a14fc8e08c0f1bbe18743878fbb17ee23b400a80131a9e417414282fd074e243c3368df48e1f091429f8ddf0c3a53b2122ce710de2015c39b82451f7638d400a80110026353c7fc80f3121e219c44a81a908b6171413b905d08022fdc17e842507960f5c3ce85830a7639eca948ded17ea143446291f5153910961a68bb526e909de57f872b21e1091673880570e6e098c12284011ede09dc3ce85a72466353c95683cd04fb2b6c5da8f2a84ef0fbc3cb8e02848b015c1318e710e6e091430e875d06ba10943ce85830b4e4ab413e8276884b0fbc3cb93ba848b015c7b482770b4e3d34a4a824484ef48cc7fc92ad20ba0c1457f42638e6e2c243cd85a707dd015e39b80571bfe1b9413182c90e3a187413b853f29d909de02b8e710e6e37fc372826305921c74311861d1ed251b41e5807f04ee1cd42128663232236ec9b580bb0e1d2cbe4ff871914751c3e597870f13ed2cbe17d89cd23be283457f8a34939b24c449a88030f9a3caca7b44258e3a1c8405a84fb0a5212bca8f42779ce2187468085e904ee1484294951f0eb2109403d849927863b3a13bcd010a52547c071842504ed17a64e280b480af01fc39b85e90f321e6c1f5808700ae14fc29294d70a41015e16483eb07961cdc4e687350b062cbc5d9945700ae506c5f4cccf17d127362c183cb07d60b245978bb30b76160ca2b941b139a395a597cbb30e6e4dec2dd8d0128ae506c5978e57a6d2333e19986bb28a52cbe02686210456093c0a3839903ae2c944258bc5120621ac66d8f008bd31cdc59785e88017002c2904b2f8a7e1d6c8e0884d8c52378429045e9965e01fc35c82d71a160b2c168884d08ca013439b873505f62fb43ce858328ae333c02b830f062a051c03d8e570d5a52042f480b50a42109c3ac855504964c341c545e997da51047b4804d049e075c104806301c614a421485e911ae213c927c3a70645395e31084432162395a02bcbed009a1cdc89e94410d5a4e041ab87b5049602d402b513d8c4208ac9ae8318999f160c5f4830f062a4c6403d89d108861554294922d07152fa6a2b941b26d2333c1994b2f80fe1ae416b8d0b05960b444268bed23a61ab439b879d0e662cbc0268463139a0e1c1c7855517d21ed4927925697d30b2c16b913d245a02d429449cda3a60134a20873300fe4e041ab824b039201ec4e68be8a703160ca0d9457028e442444c812701764daa597c463165d2fb6ace8771001648b42944b2f8e6616ec2c1936928ae2b841c3838f0d5a4c64a40839124ae155425d842919162cba426c73717da21349bdc735016202dc9b5c7d70a51333e2e29452909b2ecc39b879d0b063404026936b0c42093c115941b28ae075c2fa85290176051c592884d178a280c4358988909b2c9444c884d0cce333a9b5c7370b762ecc3ce858326d3506ca2b833322030e64a2991011202387c8e15359a6b213d471d53598cce285c57f8a00971316945c44d419a82305a9a7caff08b61c9c63f5319a8ae47c47b4948128824c649a1ca170df6283a98cc8d3028e236c5e08d2c95ff116c10b80f315fe32b2974ca3f141a28f4521938514414b6e51b940f146a28ec51e843727554b4e0a195c493832704514416982d206aa967cafd25154b0e03f8079062e046608c838ea58328a497089fea51f28cc9708a089383296493889c0a4f709b4349865a9d53019475452758b7e1af4939c63916a21df2938c2fd14512bee39a908515f61a743b9526787da0faca228015050a00446a7905d003a16f433b91c4a3cb0fb41f583cb173e511400a80111a9e4174ae5801ca1b7116c8f250cda1b6281a359c30f24ae433435951fb9d4629ea8f0c48909753d0e17e8f42a3a717442e9807a97db0c5c5f651ad87b20bf4759c2171d6546ae525956d1429259e4b38a709cbb39743bf51758552082289ec07f01060b44685838f070e4f74127426595be09bc13293f700f544be51d8a45147e0d0c52151178c521d6a871d0b10bfe12cc03450db94060d0c4ff50b18c060aa42ff509d94a642c4503507ba0f2050c56f851f00f141e603f808120f53ad61ad8eb4a0d751041e38a72a06b))) (q (q (ReplayFast.packedGroup 6 0x48439b853f0ec20d6c02b87a70f4617ec78587931ede152417087830c5e148421483a71ede470c27a83cd08b611b4444889117062f1442f87cd21d603323c1d455257224c449988551206387c5ca42e1874e0ccc1e68a191b2a18bc4bf885310aa0b845e2885f10da03361918325074e4dd48cb941f034e06d4a0040878126048402b87a70f46021c5218a85140e0f340d48cb301e6235c42c885513922eec4368a77021a208c0218a1d019a1e5a18cc3cd255902c63938fce810f0134049812100ae1e9c39b80870ffa1e0c05887a1117a4e4c2e783190e6922f6049873700ae048402680870f0602c43d087a7009a436409088bd059102c670180b1117b1d5ca4685588f071ff402b87a70eb2024c09087a30e6e3c2c3c183a70b9e1cd445e86e90dce262418cc5590b9e04dc0a08f1f285e0c624c4d05d1eaa4ab245ec5cf0f4e1cdc3d083cb20da3dbc3318dc10ab2049c9c194cc8ffb015c3d38759009a1cdc115846f0f06173c6c387c5029a11944ca88b922c222d23e2c5cf1b0e11bca0b8465132a395a3c1c75928aa171435d91011a01021e02b87a70eb2013404981210e6e262c66780870f421ae43cb878300fe36f43e28a35109a28ea3e2cf6f0732477c498893510921f3470a8ebb164a02ec0eb85270eae4d9416381cf189d1e0e02b87a7012601343cb87370f421e0c3ab90d90e6e1e843e291df255a1ba4a98897a8f8b36cc05d8dbd0a4d1e5e39b87a102420d5c3c1807f27264d9476c82248f071e8409090d905932fcc6858782810f262c09080cd1c063dbca0b83cb07de021c164824f03ae1e5c8ef89f7144203cc0d48424819b04841ab8e030163505c1f780871a7d024e02b87a70f461cdc2d285a70f1a024c05885fb0a7e160c5188a850f263ad453b8a5309ea116c3e280cd14fd02c62fd853f01621ff42e787350a4a034c06e83191e3e510a3fec53f019b26a492f40b18bf63dbc29f8147074e02c40668eb528aa199c8108eba819b51040668a3d0df628d2066c30507320414289854928821ab4066814723be442475d8931013a053c42a80cb194644343fa40cd8a7e0d6454880b50ec102c629f83331d6a53b2049c0570f461e9c2c1809314862a145038a53035232cc27a91ed0b71024e02b87a70eb2160c61980570f4e1d6439b87a30b0616942d3878d17d2024c2e7804d0e6a0bec5478399019a198ca21865b04ae247c1e6836910ba21a44c489992466232c4f982cd016214943108b8a819b0e642e78263137e25444fc83cd09ea116c6058e3b10a6222445786c5275e432423640938a2615240498a43140e0f340d48cb311ae3d2c38c885906361434464909302ba160406687fd1179024e3ac809313171d64783867704c627fa049cdbb18660e6404991df137e25444c5923313fe27d449882af0b7a3ba48a64dbb9db211946dd8c33946a30cc4fb4dbb812648cc88481271b76419c2ae4ccf8eb239342de86771a02477c1cc89311266470c42a890309ea32cc77d4be98b06015c3d387a328ae015c3d387590f46160c5f48f6f2836051c9c08667079a2804a8980f308492fa66678be9009a08aa5f4d41b17d2515a667d44128ae506c8ef8933126a240c3e689891e011d665018a3f04c7486c4c44093a63e477a02bc7590e6e024c5fb826300ae3eec7ee8dad199e1e743cd814d0b061ae400892331ff200540d4801d09ea440c46285b8999f1cdc02b8dad1fba3eec0498bf704c60f2c6678799210a1ae4373870f24663fe45cf80f325c2215c42c8ae910763a32667c5830b4a4d8c00892331ff20074619c1a908b613d47898b2f9aa216e23acc73700ae1d647a687990dd2469a3cbcf6f126224d442487cd249e38523accbb30e6e024c5fb80570b0616942d387590f361ae437492ad1a9e48cc7fc8989220621b23acc73701262fdc2d381ad176630cc1e1804d00ae1e5c1f78759059e0b242e787350cb6198489e8f1f0aaa02c40b6475987962ecc619875911af290c503918714611d6602b87970b4e0fbc77f87370126505c04382cf059201347128263199e1d643318f07286e2afc32e873300f6155405c80bb165e19dc38c8a028eb301346198f6f0126015c39b87590eba092c0eb8209055254d405a85bb0a5202ec59785e511ae213c3e683271c291d660268c330126015c3ac824f03ae082415480672a6a2afc22485bb0a5202ec6d98b2f23be1794a4494f6999f26a432e8ccf0a4136ce7b78931126a21243e68db31c2938962eb94430e6a333c9ae81c723321482619cbb30126098c02b87371db20d5c3da8e47024216942d384651c6a1e6c35c86e91a9e004400a8ff9050a0b8c00e884d8b7a2aaa049c26300ae1cdc0498fbb1fba36b4426879d0f3605342c186b90022417400a801d05ce3fe42f6c45b09ea17b2426c84d00ae024c30d873704c630cc3cc86e723c930ce2d291e4909b1cdc02b80931b5a3f7430d8fbb04c60c3c39a8ed3182616ec9a6884d0f36053435c8d4f0022417417191c5003921367ee8fbb186621343cc4c338d721b9c933484d87961694919801120ba06a4079801d05ce085c619840881272ecc13180570e6e38941ae81210b4e024c2d2879b28a23b3a049c7371c4a0d74090826300ae1e5c049435d8eb61d7411fc53f06b9024e049853f109a1d6a049cbb31e161e4c7b7835d0eba) (ReplayFast.packedGroup 6 0x2e7c1d38f16837b0b8417b85430b7e06f22a1ca7d149a2d2450b42f794ea292c5a48a14837b144c0de8a1b12aa270c50b8a0b223e47fc1d284a91bd506f617381bd1202214452891a114450b865418a7314f628b464c8a18837b23445d885e50e7e079c5174147879a27da08ed2330e324ab2081c1a913fd02c63ac8a8481270f1c93440879f721bdc37c92952aae35e486740578b7e30fa017c5a50b4e0052016c0570f4600bc01680870e6e3f746d682f709be353a043c0570f4600b43d38a8514a613d422d89b713d625f439b94cb1b4e29fc47088e31a225104334866b0b8a1aec5dd88c910b624040498ec71fa628c49c48a1d0f7247d4066905102ba468a016c737005e021c4c280570f4e00b47ee8c1305ee137c11282fb062e0c3c7fc8415002a225443385e908b600741d384f501621884066936524661d5c0d480f30a42109421483d708da2094443850d15662e740a640b18e6e261417b8fdd09be1e9c6098317002a007427a845b061e17a420a810305f6173c82e82e705c2232c29f83c724d204743aa80bb1f560c942149058805b015c3d380870126051c39b82fd005a033435680b10cce19fc33e8a4d1402544c22d80f3037a10942c6859107aa3b846418bcf1d0d02c6058897113be2934500845b0a8502c617e83a70b8a1aec95c86fb1d762c2c4988961139e27e405e884910aa2fd440a80f306461ee489b850b036a31e405846ad85fa278c4d78975149e4f5453d8a03035203cc21283d507ae150c33986750d5a216441d857b20963c4a356c0f305fa4bdc10d86ad100222bc61780bd02991ab6486857b0bd732e462b414d81e605322a1c0f305fa06a421283d7074e2a7c75d8931017a21545fa814d88a602c2066c53f1d6902c60799179153a4bda016c0570f4e021c0498147074e013c0a680b10a7e00b4333867f12e226ac4ef8a1705ce085c4b583d507ae033478d86c50fce43b2066c2fd11b6238c5e2885b0f9a0c941a789ad0176480a016d34305ce00b452685eb10a102c62a18667149a3e140668a010162285a2a1d343005a29347c280cd016228020a6c2fd074e278c4d7897527aa29ec50c85c5195a236c5e2890d0af63e9c191850d0a1615e481f40938e6e00bc4c280570f4e1e8c18785fb0e6a01342e8822b0a862b840808c10810f00bc02b87a70f461cdc043853f01263f746d682f7078e05341ad9269082a137e2d286e70926108c2af85d52b0d053602b87a3005e1cdc04385fb0f4e024c6d685e909be14fc17e83a70e6e36b417b8fdd029a19dc3568df5141d05368e89557142a053410b83cb12d51ab622d80c3154e41722f4c2f71fba1e5c5cf85d50b4a1b9c21144df80ae14fc01787371b5a0bdc1e38fdd0bf61e9c9ea8a73145a030c50c835b24d210542d286e70926108c2af81451d811056008801500750f1e0d581670a490bde040908c818716f417e8cad03ce3eda049c53f288217ec0a3809305fa0e9c356853f01860d6c7e58760818751048358df52685024e1d38a7314f60bf46458d311d75021e01780570f4e1cdc026808701263f746d682250bd21e4c7ee80c313f2288c0d480f305fa10941e5814d216a3fe2061cfdd01862a9c8469232818706a407980c30cee47445149271078e0532061c0f3035213d47ee8415074e0bf45e884250af615e41e583d507ae2a9c17b90b523a200542de8031112a350406186c517822a644088ac6882b06a427a93c11452264c4ac89c71a82030c35c8bc10bc610a43cb85d5092a109c20a84df08c91e5e7ee854311de2e7c0a28b888f273f745018a2d035203cc17e84250796053485a8011002a00722f4c30f06ae1cd49b287530bd21482061c4f5118623fc8fa85b910a21644691409380ae1e8c3d394411ed21cdc0498147074e0bf43c982fd074e1e5c4b0899b139e27e45268a4b035203cc35d84251d7615e47228e3b07ae030c2768d7c8f2f0e9c27a87fd0f2e28023fec6bb1c751e5e0d482fd08b61bec55580f3037a1ae480184248f273da44f189af12ea280c5278a7314f6228c6458b471d7610d449880c3229a20543c1cc57048b078465c409380ae1e9c7b48087005e0c3c1ab8245012510ce98788da848b0d5c18787a30f4e5104026824513f2293452581a901e61aec987880111b623fc0848ac30df202ec10682db0a4a1d4c12942458f461e9ca2086fb14021c3c3d3873708b61bec55586b9037a160c21985590f420ddc9a341bd97a63544789409393c625d45018a4f27aa29cc53d80f3261e22bc46d85390a76114c8bc8fc717b5021e01780570f4e024c0de808704890f1e1e58424810f1cdc04383c713e628545078a0b035203cc2de867705fa109455583cb1cb50f1e17383c705c2288c6538a4a878f27d465389fe85c3085c02282371056223c4b140879fba16942d391d124663fe4043905c848b015c3d181bd0f4e024c39b81471ed2510412283a7078e1cd417d83a7019a37d435d9359141d06f6026802f0e6e0c3c39a82451fba36b4769854305c216940de807c85c31cdc4e68ff8848b015c3d387a3288216ec04980cd0d760912066ca01149a09dc50b40939406293c5398a19010f16f413b402f810e024c09087370a7e1d841ad80570f4e1e8c2fd8f0b0f260e9c0668a3f146a283422d82e7042e25ac1e587a10d7200ba066c0870126)) (q (ReplayFast.packedGroup 6 0x3444879848f9b7e14ea199c05b005a01644c583fb0665113639e84cb12350fee3c887890e621cbc02d85a5187a1c6c35086af027a123c9b5433380b61694016805913161e243c8871d0f2a1cc438685830a920ccc21483fb05de11324c5c05b0e1a160c4cc8fe1273e4a2c09e898b088611144c2889500d2243c47c886700622454140845b1c5a1d0407d891921e643b436795b09317016c01680590e1a160c2a48a8f061e1cd44c59279138a1b941f584b50e3e0bbc1fdc73d124230d41088919173a2ba448d8f6923560fec265826e951f04f4214805b005a016438685a70b4a160c3a0891b124224644918bc117062ba45ce88c92a7a3d6c1fd8a8f09f601a4224802f05da1c7c331897328bd2a3e214843f1d5206f445f8eeb121d266602d802d00b21c346268333130a14a429080bb0a8e037406986af0bfe1744359c915193e23ba247c5a5027a05ac2ae8e75005e12621fdcf6912fa294c53f8a7708b638b460b90d7298a2f6a199c02d189a016c02c870d0b4e16942c185490a52148405d854701ba045c08a80b7091e01a4140848f09f61d0449188c91eb62484574891b17062f047b4953d0bd6414c8d5826f27fe132c5a3866d0f9e4f9401382fb02be0feca1883328bd70bc412a82a90e3d123e3a0892311923d6c4908ae912362e0c5e08f6900ce126c75481bd1b3a414c8d593ff004e09bc2658b470cda1f3c17d815f07f650c41488333836617ac43b426f949a55b450b41bd862a004c1379445070d02de4be89eb14a629fc53b873d08b638b448c90f31d6e2e74367913880b706f401686b300b6123c21494d71bc24e7c29281270a8e02dc397873115c217c44b58333180251547508667221125ae1aa93028be33a843a0891b1242217c57494cb28320f34a0f42ada1e62ab205bc1bd0d66016c016848f1bc2110c9cf82ad29ae14942a3844515c2169c2d287b1016d0ab67788b0b1886174ca2740b7816e04ec008873500d216ec2fa85f1055a25aca7742ad80221e6c98d82cb055a25ae1c883c318da51b4199892d0cce5152247c02d00b62734570405b8d6606f401693ef0a8e123c214805b14a229f46dc8a8280b700b40de86b327de151c247939f088a110c214939d0f12016c237947d133204ec5c3405b805a06f435993ef0a8e123c2218429273a1e243c6878f0b4e169402d899900262bdc0e681d105b20b6c7508741079a24844928ae90f9a544202dc02d037a1acc9f78547091e4e7c2228429273a1e243c6878f0b4e169405b813b00221cd45c380690b761dcc14e82a305b20834547896b149a3e1402d4a8fa7aa38724b5caaf041a2b0a247cc4d0a52547c06e80d3091e2e1c2e885d30ee6388462946b3837a169c2d2802d12d62b845478de11fc2110c222939f251604f40348b0b062a07dc009826f288a174c30083870d661c2a585c90f003a23e46ad891495c329f45418a890cce23b2547c02d12d62736626874112422ba4a65941905fa51824b5c1bd1dfa00b49ce878f0f1226144b584291fc2110c9458999921e00746dc88f892d714a4290854701ba034c5c3879316061f2c03d8555023106f60de85a7005a2664214939f12d626b43c489c98eda1dc4ace89c39c5e44124b5cf6912d526b669791cd29e23bc24ccc1bd005a232e62688c30e7a3a844908ae9276e50620dec02d1ed206f43c488cb085226244b548cb989a14a405d8999117b1dc41c8858191861cf448d8921178a2ba46789418837b00b446588bd0e66262c0de84290842176413783870722160460089a511771cf4aca891a8b0300b446588bd0e66262c0de84210bb209bc1c38391039e49e424d84290b4a160c28985490eca498c5ad878d11863bd439e82db123224945ce87cd276a0bf4205905b017641540aa85250a8e041406587f9117616020dec8bd005a232c2a48c4d0a52148405d8547022e04540de8999a88223b439e892115d2532c64f9418837b06f4461498b8b4e169401780130bb1230e53e8a8314ea199447641bd8eca313439986250e7a246c4908bc515d2506417e8325064e0e440eb8773070e198c0e982c7037922f601688cb1ed2230c35c878d117a10a44c4944111da1cf448d89211782240c2f18fb914e64864525498996b61dc245ec02d1196313445e944111da1cf448d892117062ba463e48cb8b4e16949b183eb288a37dc008911d1ff1230e0168f690f36230c21488cb12d75104476873d123624845e08ae90bc64fac53948cb8f36230c9cf813d1fc24a2c214802d0e6a1f2c8228385005e10fc33186b1054a0b6410688cb11db294453e86fb1505232e7b4873d123624845e08ae90bc629cc5618a70918700b43d888bd8b4a119401687350a52148447685470f96037401784270aaa12240c48068810f0b84043873f14fa29d450d9153145d021e48d89211782240c04348258aae020c03f8df312f5208e332915e8ffb343452147cb862a1c4a3cbccb921d91e4e5c387730f962c0a3acc85114451ab660f84728a8713ec38f446b94fa29d43368a8887f7150c3a0891b124224645e08b83178a20a4559875507f61ab46028c5d144628ac505846b06962d1c1fc82368eab29dca2e954087f71cfc48d8bc507f61ab651894ff064d0fee49188c918ba16e448c8ab312362e0c515834b07f62d1a2a1ca89145e49dc75d42f79a9e) (ReplayFast.packedGroup 6 0x13542a3837707de54c2059c02d010e082c520826915122b8402c8a5100b6155c2ac81270af215ec170898b29ae12c46f995270a4a020426a8547016606ac75780690d5e1c7c17891a4816700b40438a5104d2082c520805b0ab2049c54485790af60b8457080591316535c29285470aae04ec0b0930b28c602cc88491a50cc63822170ca2f151229f44f389b312f229d4235938311460f3c56390630f29082e1b28087005a09a4570805914fa2a242e28a5113ce26cc02d85570ab22b7c23b813d0286082c4c58c4d14ea11ac51782ed153e50144518931126612f455288551a2223ac0d88c170c821b4412f87b91fd509a6043805b005a0fcc3d2855914a22a0c53e86bb09ea17144f389b311da116c756866b0cd23b1c4708d11111e2324480846d217a3f4c21482df2712313429485b923ea42442c881052309058e17881fb04a902265268d7b14e1021e044802d010e01640b1805b0ab2155c13494d720ce549c6f984b101021354292854705c20bdc1bbc72f0e62357c4b5806905e604ec38f85fd07890b86016808904d2016c2ab90671be612f4043870d00b2156409382e105ef505ca9842e18e5e3dbc3a0891b124224645c1885f15d22acc17082f71446288451595150e22477a17bcf6f178a40445c18d17139628d451e87b908b617144868abd0c2d0b865188a43079a421c3fe4269805a021c3868c4d00b20224291852901764f1c7b7874112362e0c5e2929b0ece1d52044c02d010e016402d85590aae04f4044820ba0ce52d4a6086af03df174c0fb86008113016c2ab81630ab2050c9f6813d15be00b404380590e1a3134044852921c602ec2e986b2811300b4043870d189a016c2ab81630ab2050c9f6813d15be0d9402c8477041602241e5838104d2121426a8aa500d206c414082e105e207bc391878b0a52148439a9091039e045412742e18e8224845748c3512361fa45c18bc11ed246ac9e2821127ca2f8c5a68b470cda2c3c320815f233509a600982f684171ae4371953d00260a146a788db137a243a044c02d0e1a016c2ab855902864fb409e8adf00b215243d0872f0e621d042948521123624848488c35022e0454044848509aa2a9403482690bd60e1c10593d281133da47fc8013050a353c04484cb121d021e0b1805b0aae00b404387b105c20ddcaaf949507dd0dde02d82e1010e00b42ac8127189a17c2170c087005a1ec40b1805b0aae156456f813d02864fb45858315002613742428de70f3e01a439783cb070627348338de103ee07549e9820d05c225ac3a089211232240c5748ab329964f5c1a842e18e82248448c8ae9156648c4a0c4087805a058c02d85590aae021c09082e10a46535ca938df30a4a02046ea854709621cbc39880b30666018c09d816104f6518c1bb81f923390dde7b791a503e607541068ea10e820f3455b4333970e01a43b982a70c010b8683388ca810f016c1f9802d02c615642ab8adf027a050c9f687cb06660f243c583770e6a1dcc2dd89c50cc62e1c62685290a4218942ec90910e7a073c08b811512424d94574808705c21aec13743c9a7da0e1c99784851ff2004c88e433386fa2c1c3b9416382c600b402c870d00b6155c0418df300fe1564626897b05db1b9404183eb027a09943d08731070e1c2c1e48ea905da150a0b1c02d02c6016c2ab80831be627320b1c08308c6016c2ab8df300fe156401685290a4225ec05d8163015e0fac132926301c6045c08a83330f262e1c8e9807b0c0a17fc0f9862c86670fac03f80831ed2189439e892115d20ccc35c82c90c22021c8d58d5704dd0cce3d087311ce6160205bc1a31af9016e199805b0e1a169c2d28583005a016405b9405151229041cc89a513164e7c2218445024e13ec5478663221126965288795189a10a44d240b780b600b402c83330e1a02dc29194d7273e110c22285a70b4a160c55680111ff2004c956845b121e219c44a873d0b8a246c490891915d243cc30b86cf192d2ab62d284fb0b062a3c33186af0bfa04ec03d8aad02ca0c4419f4aad855e26644774a8f8dca1c6c38f878905da01a409d91d3289e01ea477c97d13d6294c53f8a431462116c2e283fb8e82246c4908919124a2ba487987cd07f6185a291cc4d0a521484a8f854701ba034c87185d10ba6123e45a93b711dd02de199805b0e1a00b42d385a50b0602dc157802f0022004c9568d4f050a1cf44878399170902de2478429273e049c05b8523149629c451d845b07321cf448d89191706217c5ce90f323be311c318872b06dd148ea4289711356277c5268a3d0e7a116c4908919186a2acc5ce90f308da435c2628b34891f3134291848e93334aac39e4523989a3da42898f6f0e82246c49192ab178a21dc46490111eb612b43b387550176057405085230a8e041406587fb0f821a0c33a8a708eab1d541928e1a891f3da44be89eb14a629fc53b8a431462116c39e891b1232249475b90f30f9a0fee3678bbc8667016c38685a70b4a160c0168549066650141f5848f0b4e00b42d28333280a016c02c83fb130a262c7f08443251601ea4c5c5290a42151c06e80d30d5e4c2c2ff448f951229f45288a7508d61e54528845b0b8a279c4bc830f189a132c21488af11b646dc86b848e8f2b29d4235845b14fa171454489e712f228bc93b8a9f134a24c4495842d17ea)))) (q (q (q (ReplayFast.packedGroup 6 0x50dc808866305ee139c8ef8997147e288491085910b1a116c27a88511afa13f6254846c89cf1cf44908c350422246455989b7196e3b242c684291e8e35b42168a7685ef016c014807f1fba0484265848f05ee1356214897a899725ec6de844524a2409a262c5c72a51118e51f845b09ea0dda138c4291899090e12b9520810f1cf449188c912322e744908ae912362e0c4ae8997147e28842bc845b1c5a43cc62390d7214213d436287270a1a16e48738173043100a6016805b0b4a00a436e8059010e37dc38a8a410e1a2a242d3858308c6313421484cb040e4c5c48982710b9e090c3c48d8684e3419c224865d096a09c2231c05914a2116c5208465145e118c2148a41145e0e6452880590996081c26a884b10de24cc262846d11122f0427385cf1a2d139e214844919fa12d49af44d595ba30d423684e70e3e4d7c1628c1519f9132e331868d28ce13f453a446385fe294422d89e7136625e44c8898b14ea16f46f684630cc6132ca338add2485132e3318cf328ce052c56e85e503d21e0a262c4e70b6e150c38f40878b4a131421485a70b0617ac39e8921010e30d40088ff90026084426a40878be22464559891b1706016c2c185a7005a00a438684c50852021c29185eb0bb228d48ef8663262e23e418980d90a4a151c2658b948be300b42c1892311923d6c4908c3512362e0c02d85a700521c342628429010e148c2f586dd00b217642f88663262e01ec18980d90b06116c716846d01d2139c05c871f0aaa523a2f8d1df12ba0bb22f5c05b00521c342d284c5085217642328495040e26542ae8663024e1cf448d8bc112e629dc8848a3a8bb3169c2d285831fba0cd459f802f1ff2225426ac86705d9021e262842900b61694014802d00b21c3437884650b4e160c04384d50a46176495680111ff2004c5cf8717112a219c018845b1c5a1d0417f892d20b6026c48d8921123224945e28c35173a1f342bd8c5f08da435c2bc82930b6e410465445d98c5e152415785d912c2273c5118a350e820e4c17f891b12324aac55a857b178a217c5ce8c5f064a15e414990550fc61f0441b880f223604cc9b845d98dba1cf495586630e7a24943e68921186a116c23684e70e3e1d9c2db854385b6102a291c97d13d60bb452944d5840e2654331873d12364aac5e0897314ed021e2d385a50b063f740178086898b016c2d28029005a1c3423285a70b062644626808708ca264439e84c514a63fe4955866308c74c5c23144c580b2148c39e8921186a084448c8b9d12362f145c1846513224f1c9558663262e118c0088b9f050a53a42bd857910ce00c462391430f05118e940807a84e30b1438f40879fba0cd40088ff9173e353c17e889510ce00c422d8741074e246c4908919178a2ba45ce8323188e1c9c4968617052606cc3cb4029805a1694232858300b6021c4bc89e714a237dc5418fdd0dd2116c27a8a4105c211cc236842904e22a24ab18227189a0c141e68a8913ce25e451785790af600a456393890fa610940798046805343ac014923a85c3116c4438b1f173a43cc62390d70a761b14a7142718a5214844c8951f0a8e123406980dd00f62aa4a994087805a021c626842900b60b84231848f0b061cf44908c35042209c439787310f222f3426284cb0a8e497c29289a901c2378478f91588997037c9fc8c6d278607fc22444c58e7a24645598921186a365460382ec84e3016c2d285a7005a1ec476c84c5005e004413844c580b61ba45e6879b0f8a0b3c83392010cb9118e01685a70b4a016c7ee8335005e00447fc801d08b613d439e8921186a0dde73f8c4c810f118c170805b010e123c2c1837688c700b42319548891f25845278a53139e12168548a3488c7016c2d284651322169c01682e10f62021c39e959b091a118c242879b0e5e14a49e380d301ba4aac03486631ffe54d413844858e7a246c5c18465132214a49e380d301ba4aac8d780690cc654ec31944638dd24ab49db8b9e810f169c2d285831fba0cd401780111ff22e7c6a7889510ce00c400e845b1c5a1d0417e8c5d09ea248448c8923013605742bc8ae9173a43cc464853521ae1b142dc87270346021a170c05b05c20f269ce876d0ee22aa40b2816b07421572170cefd005a160c02d878d05c20f24626842908c6419ca8f925f0a8e1cf448d891917822acc2428a4b12e6338c33181d70cb21ccc6368b94890b1cf44908c3504222cac17644639bc239f21e4c05b05c2169c2d28583005a0f2424684630a8e148429289a90b9e42246f0816b0665118e02d802d0b0616942d3878d05c20f24246849508c610a483385cf21121a546f086010722075c17b90d51445118e29480d301ba2aa40348fff091d0f2692f85470a2604141e48a4f1336273c5118a351ff21cf41c982ff055e246455a905b173a057482a80cb0fea1f9c362846121e50f26a8f852906ef10a417bc73d124230d4108891b178a3dbc80882ed8e7a24645ce892115d230d422d8e2d21ae311c23690f3014e03ec39384c525750b863c4878d0f1e169c7ee8b3f1b5a00bc389873527662bcc34d865d0aba0df43b942699966280a105c45b01e631fc2298e8d0e4e1cac28686c50c2e2b6c059c3d71539021e95a821880b700b4043826915c2016410580b300b600b42ab8559189a2094a6b84b120ce37cca9385250102) (ReplayFast.packedGroup 6 0xd9448c8b9d0fd2140487c90c1200a15dc6408c5701ee20bc449901504be1afc0de4211933e29648ff86bb1fb102260148583011201d4750873d124224645748b9d2832375c1c982ff07be416c28b933c838345b452e41898ee2270c3b64089855e00a40c486b90f1a10541b285490ee24cac1c8932f11863da439e849b123624845e08bc50fd230d4574821128320224309952d0c220f7c00f8be319c215dc62b882f1126097c6ab81bd8c7e091477241898b0600a40c48789082a1dc43b683910776198c5c3858111da3da439e891b124224645e08c3515d22e7410894192862375cad490d507be53e42f141898052160c0c48145076506261f5879b038206242d283eb0f361ec477e80290b4e160c2a485bb0e66474c461873d1236248448c8bc10fd230d45748b9d042250646eb95a907be15dc0de932f0ed609ac58191e10aaa2c1403d426b8842112a0decbe319c2326c62b8893105e2ba4a1883650ee606f4331807b0bc617946289593081a0784527850709fe09aa0c4c7b106f615743eb873507d6062401482af0b060bec18a807b09124cbc03493310d62052c331860311da075c3a0891b124224644918bc515d22acc5ce88c9202250646eb8f5b06460c9c1d180bb02da0f143dc819d0a02424c71190f915910dee2d284650f6200a42aa813d0e6a0c541bd807b0ee6109c5c3844e838300a40e08415a6a22b820e0c1c10f124cac31241c183820c5457b862483833bf40148583038202d499884bb23c2155403d83b3862e39d41c883b314a229f47f48a8287671cf4490891915d22e74a0c8dd707be0ecc0749004876702e405d83b287bf309452e43b385fa416a0e0c3eb0f361dac0e0814511cd07061f5879b0ed601ec1d9840d0cc60fac01482af0b0604f42ae8389071611dc17d825711da1cf448d892112322f143f48c3515d22acc5ce9011042250646eb863f0f720f14280900519fe43e454c80f91faa1edc1d185cd03ba007c0e043c594ba1bec52343b3970e18921bbc66312e5087e1878265058a0bbc10f83df24ad0ca63368c5a847b08f42ac42f78cee46f2176cb8716b10b16132922e84d71aecad7825f0c7d099e9388d6d0d763c62122c4c723c507be2df8245260d0506a3e88a92611021e53f85bf14ed016e1138d32805b1aec56186f905164982014c05b005a1b7401483b30242021c2e7868d04ce30f432d86010e3e0b140dc408780b600a401686dd06ee0bda016c02d010e0ecc014812100b60bb413592a70aae15642468137028201a478f81ef122509ae016808714ea16f41768a51150613d41d98a410052016c2ab8dbd189a116c51782ff04d61ae43238aab1af619dc46d88e115122f1444785290ee611b405d8391065109ae02d808700524a9c01685590282244c2eb8557091a04dc034826b03221e7c97d87b085db016c553805b05ee00b40438a51150613d4232845b132a00a41d9812100b600b404394050dd23a6c2658a890b9e2904528855912f6044421482ed0cc611b45178dcb11150bde17b83b3810e016c0168fdd066b1054907940485db173c0888f1f0bfa04ec85683c4837f28d46bd8a3a810f00a402d802d010e1b7402c82ed06ee0cd42e7868d04ce06fc74d86010cb63bbc2ac811103710dde95385570ab2123409b8cf32a390cd604382ed05ef00a44ce42ed805a016402d80290dba421420a80670d2649ec27d871f0e5e1ccc15182a105e21e846999052810f021c01682f7066a1cf44908c3504220bb44b08485149d0bb6138873d124230d41088d0712ea4f5417685b108d90cd6016805b0052021c17b8121066a1cf44908c3504e232da19ace7d1ccd0bde04382f70052016c842830f00ce0ecca41958d07da105419a8015003a016c01490850766019c187948307da10547fc84f5005a1cf44908c3508b60dda20ac6e709262c4c26f42e3997221da043c029082a108c02d848f0d7218bc2a4873d123624845c18bc510be240c61a8211010e25845278a53144628d487792bd0726317c2bd82ff101220bc2ac955d024e0982043c029082a016c247873d124230d41088ae912362e0c171816f0d72048426a808723be198c95385570ab2123409b814100d201e40f78d7b1589021e39e8921120625744cb8a3f010e15e42c6857b234513560148415084600b402d848f0e7a24645ce892115d21ae4518897d14860bfc87a83cd09cd0b8e01482f7082a108c02d848f0dce04849568d4f173e155c3a091d90ca2246c1718b83178a345a247c415084600b43d882f70052469c3cf44238052048402d83f30ab24a9c2ab84cb091a04dc925814100d22aa42eb87732a3a07bc1c882a3054e1e1c83387350a52148417d81cd01c6045488f824f243d105602d82f7082a1ae43738335241e17a400a801105fa00c47fc873d1242246461a8ae915662e741088b6b21ea3c64647858d1ad91056016805b0052421423187b100c6379c926879f0e5e1c2c78f82a505520fb421181bd0c4a105403b824f20a5118e34e95ac85ef00b402d86e9005201fc7ee812105ee132c3d8848f0f321e7c39794370cc6135439e8921186a246c5c191df08c5135602d807f00523f7409084cb0e7a248461a84d5196d0bde016873d124230d4108890312362f145c1802900b63f7409086e900fe132c3d8848f0f321e7c7b7872f0796)) (q (ReplayFast.packedGroup 6 0x240c5748ab31fb10586156802914be0abc1fd80290f4a4e1c84d8160855b00a452f802f07d6113c52e8fdd14b61aec15683eb089e29744e9896514be1cf4490891915d22acc5ce8ac3048b117c230844b0489113e37287a50f3d10ae49287cd0ae6077e4af81de811316342c885010e82246c48c892516be217c5ce87cd171a43e44af94b30fc22a643f3880f026602241828f3f06cf0e54201828306cd077ea598d7d158e0e5420140898e8224943e68921120628fc51d857320562b1c2da867b0f9100be014803f0b4e16940448013005e00440149477011237dc01485a50b4e189c009802f0022225443380310b06077c00e874112322e7480290c108c2117c0148627270e2e7c3a0891915660bf49d780fb01f2246c5ce83d508561fb20efc02f0b4e169400880130052189c39e892115d22254433858312322e7480280f92182118422f80fb153a2b0c4878ab3006215dc59a92ad03be0a142e7869526561dcc997878d27f5077e07c846108be03ec54e873d12422ba42de857303be1b1c4a7443d8e7a24645ce90c108be14044908ae9166640140ef843c8847140448d891910ee2e742e490c11a964012044c0290b0602247ee807508461524317844f090b298451b8399079a1d041829435123624644928b8310be2acc5ce87cd20fa0da41b58f27037640f4593444f8e7a246c48c892315a62d7c55988c90072118422f8b8d1eb62cd41b044238112426c211844f0052160c15780891fba01d439e8919173a248c4648f5b089a2acc48d8b5f171a00e482b444f8052160c0448fdd221601d2226d40f12ba14d429b80f901f631e42e4830719d9108e0448fdd005201d4157858307f7297451b837b933e274c4b283cd060a1d1448c8ab3173a3c9c1a6821b01f203ec63c90f30a6a1b142858b34861b2d7c5c685010b8a0dea044c029007e0222177c399123624645c1885f173a15ec8ef86750ce6315c0f788770a6a0c3418582ee83df2024395850d19720974a9041618de225944cf8a5b1c8628dc512874105fe246c43b8e5f05fe0e4c3a0891b178a0c9462f89250f9a2f0448c89a119c207bc6d4883d02c10d7e4e98a5b1c8629842268a5885df117c5604161835242e2044c08902c24e1c17794af05de058404493870b061d042808919173a113a177c0290b060d7a0b0c029055e160c211807507f605842ba88ee82c3108c04480590dca16943d2871d05de38040b043fb92ca274c52d8e43146e291c512845b07f5108e044858300520d7c9938423295d113e2ba9516884700a404493270b060d7c67c922686bf297c4b289d314b6390c523845b0e82248448c8ae915662e748798617188e435c367844a8357297c52d8a591e2a29820b0c0290846113c2c18f6f06be05844b381ab14ea28a47d789fe835716fc2808ced191a28120b0c04f005215042d385a524d206ac0b0816700ca4d842ae95bf1da1113e5208a3d147628d478e85bf19a1108e52f8a3714b228947a28a108653297c52d8a59144a0ca45304089805200fc04485830052297c5418a7d0d76171494b8a508113022421185db063600a41578583089e296c39e89ab13be140448c8b9d0a6e4304623857708c21212227c4230bb6022418d8029055e160c2278a5d13c626bca08873d0b8a248448c8ae9173a2ccc29b90c1188e15dc242c45f087b1cf448c8b9d18b203ec07c8a990fee22040648c37095210f2227c5c5089e160c39e8919173a248c4648f5b0909123e22f86bb0a021cf448c8b9d21f2246c5af8b8d1242240c43b830d06162b0463c87f510fe03c4064929d186d121686085010a6e246c5af8b8d12422ba41bd444f8052160c35d82ad08c2117c39e89d312ca248448c8ae915662e74561824513a62594225c50d0e5602cc9d741df88be03ec07c821918f219ec0ef87c8884700a42c183b28843017451f437b96660dea20acb331f1d0f1639e892115d2240c48d8bc114b6297452c866525da321c35d8ac31742311437c92f1110a0b9441043b38e7a248c4648f5b12322e744908ae912362f047b495a91bae2f8c1ef85012182401459993d506f7117c7c740b789ea115c42880b70b7109ae22f84610a02453c10d87b910fe31e494e900a848b2bbc29b4211855e1cf448c824504223b9c51f42118e7a248c4648f5b12422ba4481891b178224647b48211144a28ac4c989591bba4b345108a2925de184c7f28f190aee0b94978944a84231cf449188c91eb624645ce892115d2246c5e28bc11ed2084452d8971135629c451e8ba90aee0e4c17f908120b5084639e892311923d6c48c8ab312422ba44818f69042209acab58a3a84d71cf448d8bc112324bb46438b9d0a0243e4802857701f23202122c73d124623247ad8919173a2acc4908ae912362f047b482af01ee29744d78975282229ec5168a730aee15cc5998ce12b4a315a07bc73d124623247ad8919173a2484574890312362f047b48245144a28ac4c989591bba4b3451492ef0c263f9478c90f30aee118480282e51afa4bc462b80f71581091639e892311923d6c48c8b9d12362f041228a5b12e226ac53885770a024304802881108c215cc22f8c571dc203dc59e8ac0848b1cf449188c91eb624645ce8ab312422ba44818211037a25b4860900516de2b0a0ded2ed03c21cf448d8bc10cca48f464d8ce1190e) (ReplayFast.packedGroup 6 0x44e4b289d314c228dc52d83990e820c1448d8919286a24b442f8ab30ce619d4838836a805b00a40169465005200b42a48113043e15d428082af13d625f44db8a43060a0f343a0891b1232249442f8ab3173a1f34708834d02c2257c10d80f918f2442c2c682ef8fce1f842b9880f18ae41bc1b342d18b1a171c2e487b701f24d5c30482c4843f25944e9899f14c228dc1e687410732490424285c505dd044e016802f1fba0fac08982d10dca01643d0872f043e020c2ac8557027a37cc871421f9fba00a46a28fdd1ed215d4280873d12322e744908ae9166650c448d8b5f171a2f041f5802f0dca2b7c15789eb14ee058454c951914623f542ab8f49043e2872168c02d00523f74089802f07d60abc3d8879f0d720b446a242d9858a0912168c73d12422ba448c8b9d0a02171459986112742140439e8919173a43e448d8b5f171a24845748903218e0b141868536822700b401783eb15be3f7401482af0a922984721805d23a602b437280590f421cc4088c74112322e74559892115d2246c5c189d312ca0444512811310ee0c1c184816118f247a413fc3470c2d05862c891d48227274c4b2850b0dea3e04225896b08c245e44fd4111874e2a7c6aa90d4815b296c4e9896514ba1cf433386bb123624845c187e912062ba4a358ef30df21bdc78c85790af60a3425f8cee80bb0d7c1878328805b00bc8988029005e02b40908075005a04440898a3f0e7a29ec2e2802900ba246a088c07f01061ba42e786951d3654d49b681110ab1044e0148161015a01d401685db005e0484157873d123624645e28ab302260b4413f81d7175207fc31b427f810600bc13f91b485a3140439e8919173a43e448d8b5f171a248457489030b8a1aec90c933d1a762ccc86382c50a6e15dc24741138052058428080750e7a24645ce90f912362d7c5c6892115d2240c15789cb147a171435d8b331e320b1420a8536805b058401480ad00ea140415785490e7a246c48c8b5f15662e745c690f9005a278c51f83051c2202241228534805b00a405680750e7a24943e68921120600b4047808d218e272c37f83cd251100b62a482af005205840568075005a18bc280873d12322e7487c891b16be2e345598923022616442c687f10fd6226c10880898b1a0f3459a8007011108465af8b8d0a0228ec2de857326ee254c0efc307199231e421887f282270abc014816100ea140439e8919173a43e448d8b5f171a2acc08941c3971a077c54c41138a6a415c226402d805202b403a873d12363da42108f690052058428080ad00ea1cf448c8b9d21f224845748c35055e1524599802d13be28f453885732522044c0e185911532246c5af8b8d079a10aa0e1c31b13be140448c8b9d21f2246c5af8b8d055e15dc21e41138a021cf44908ae91ed224645ce8b3321f2246c5af8b8d17820abc26a8210805b05842808029015a01d439e892115d23da448c8b9d0a922ccc87c891b16be2e3448182af0d76431c089831b0386164403887f1103e226c2518a3b2a16199401641c38e7a248448186bb218e2ba469d8ac312362d7c5c68919173a2acc12241138e7a248448186bb218e2ba42808f6912322e7459990f912362d7c5c682af042216443f88a991136128c51d8df1144102b60b080ad15063f7464e40ad85b200bc0e182d10d7205847ee873d12422ba4056811314f6306452741138a021cf448c8b9d21f2246c5af8b8d1242240c5e283eb24c63f7415790c705f216442c68a2b243a044a17cc73d1242240c8638ae90a0224645ce90f912362d7c5c682af0b8a2ccc162c591153216c41478fd484cb13c48d140ad82c2140439e8919173a246c5af8b8d12462324559892115d20b641f5802f03860b4493186b91fba0abc29b85351eb602b41229414815b28ac3dc8e590159070e99583eb01061e84397873115be0b141dd876b07720994a6092f90c0a01ec0e18ef503e60be216cc16107d63f742808029055e3da439e891b124224645e08b5f15d22e745c690f905b21ae4168926307662ccc22784d593be29ec5388a2b0b22218c54c444f9ed21cf44908ae912362f045af8b8d0a0224645ce90f90c263c6460b861116662f142c884d513c629cc51687eb1992113a26ac5910a021cf448c8b9d21f2248448190c700e22a643f5881f0e7a248448190c70a662ba478c850112322e7487c891b16be2e34559947f1cb2332425d826b145112ee39e89250f9a2484481891b17824bb443185b503d50b66280873d12322e7487c891b16be2e3449287cd12422ba44818bc517823f747b483eb055e00bc01487a10e622b7c1628391076e0eec1dc855904ca4be4093920b00f606c41d98b330b22044c16c8a73145a0bf4227c5771fc5044e559811314550b661578d3b158614cc63c820d24520b6416d92ee82c300bc8988029089e00bc09081610b1a297c25d84d5005228dc73e9027144a075c57844d58052297452f8a37133e274c4b28a5b0d76132e3a2892112322ba45598f191669128e35d873d123624843f48ae91a763c6429684a310ee0974a5c44bb8052297c2278a3702c216344e982af133e16443f587d512ca296439e8921123230d45598cb119662cd40238cc5148d113e0148a5f005e00a47ee8a5b07d6113c8a842ad94b6297435d8a5f133e274c52c873d078a19944908919237a))) (q (q (ReplayFast.packedGroup 6 0xbc0738111024202242e78ba48113152401480ad00b2426c01683ef0e7a24943e68921186a0abc0b783cb0c5e52cc04481de82230164073802d015a0fbca15847702de0f2c84d802912ca274c4cf8a37060a1d1448d8919156638441a6821d043603e41fd8c790b1a14bc2658aef0c161074214933b0221039e2a48029015a0164017909b0aae04843d0872f092a00b4073816f249606c40898ba50e7a0abc49089250f9a30d431781ef042302241e694b281131cf448c8b9d01ee246c5af8b8d1566248c0e18f27099608743078089218107be84d81df947e28ec9488a3483870f341ea8a990fd621e4108411388ee25944e98a37079a0c143a2891b12322acc793834d043a03e41fd8c790b1a14bca5d85c7083a10a47bb811194b210b452340e7a55a189c00880130a0200744338031112a1cf448d8919124a2d7c5598b9d0f9a03dc0b081c2815b0164016833500b22a9c07383ed005202b401692a081cf016455380ad005e2b7c02c907b005200b499640ad805e016408880ad0b9e2bea056c05901ce1b9c35c80ad005a1cf448d892112322ba45ce811307da077a089c02f005a077c83c81430a3e044c03c41df9e322d7c5c6850100220054009828501ee058444a85bd1c0e253a089d0850b465632073c02f00b2044407387a125ca4222088c7310c3642143c58e9281cf00bc9cb8059015a1cf448c87a1154e00bc9728501005a36c42de8d0305fa2e7c9628772815b00bc0168029272e2a9c313406f8fbe315c3dd836701f244da02ecac10f76315c4068259073604cc1b740598052016452f806f295d0166014806f0a920164056857500b902b651b83cd022501765308a4303be29fa02cc02900de02b4a1e80590aea1d0448c8b9d05ba246c5af8b8d12422ba4280802f13d629fc07b81611fae2a6402e89eb1faa15642ab8281027a40da02ec02d25a6353a02cc059005e01740148e430222296c530874112422ba47eb802f15be039c5524111805200b4969862681cf38fc18a811080bb00a43a08919173a246c3f48bc10a9201740d58f7f02be12f40148a5b14c2267c4e989650a9229640d5866d0b7e3b941d4857915be2a94563805518ae06c444d8cb923c6058458791150c8102b6014806f0de2152407380ad14c1039e157821f1a8901be014806f00ea039c9938a8281cf01bc0738a7c82a307fc1aa833881cf00a45b48a5e80df01bc0738a7b270e28ac17e802914b61ad47b48cec81cf01bc0a880e70b8a00a43a0891b08424e1c7b78cec83bf17141fa415180de039c3a0892115d23f5c99385010e8224645ce816112362d7c5c6892115d217144f1940706120c1c63c827f0a71039e014854912ca267c7218a5d270e28943a082fd123624644928bc510be2acc3e69327146e0f347938cb1260e0e4c910922b02a2087417481ef107901be014806f14b625c44d589df0a021d0448d8919124a2d7c5598b9d0f9a058407b80e7147a070e2658573038503de230835e81cf00a452d874112322acc4908ae903be396478c80f7043a0f5407340f78a0224645ce81611242240c48d89df135625c454c87eb0f6e332407b895283bf00a452d85010e8224645ce81611236248c4ef89ab12e21bc42a486c715321fac3fb8879055a37740ef8267079609ac307860b0a720d1c43b41df8a02277c4d589711ed229c443b89530ae6077a156c7411242240c17e8ced01ef0b44211406f805203dc03782af043f1cf449089030d76431c28085c512322e745748b331e322b0c48d8b5f171a087457782c5200901be4b289d3133e28dc35d84cb00de16341bd41bd85ca19ac37c40f781ee00a40de87451242248c5748bbb043e0abc0148c290e8a24845748919173a248c5dd821f0a022acc48185c516660ab2135c745123624943e6895f0a0224645ce816115662484481834b06a20c2466480f3019230dc2b990c9251235f42d886fe84cf2e4c09e82ec843f0edc1878ac31f0207fc10f41bd81ee0c6c3788029078a0abc014831b0de20f140de84bd0e7a246c5af8b8d12322e74559892115d2240c15641bd8e7a246c5af8b8d12322e74559892115d2240c28085491ed21d94016802f272e1aec69d8ac316660a14863824511a6396410e81bd20c6206c25d40f7805e1d044908ae912322acc07b8267173a0b7448d8b5f171a176c481802d04d612f4156c6bb218e34ec561821d05b109ae5c68501272e004c0088015173e225417e92190d76171469d8f1915862ccc10e826a84cf1bc401483de81ef00a43a0892115d20ab4014874112322e7416e854918522acc4908ae91206246c5af8bc10eca00b4017830d097a099c35d90c701ee49c451492191a763c6456183d504d72bbc13540f78e82248448186f10cca1be416f844f01ed099e3a089250f9a2464559892115d252cc13381bd8e8224943e694b31236257c5e0836525da326c1948fed00d616440de9000861b4e5c2808285173e058467086bb0aee0c32156c6f114b20ab435d92a285bb00e401a82dc86cf1f9c56080f922750d7e2c690c083870c141e685011d1233fc0e143298e8224943e692ed1fda246c5e08665247a326ca598919173a2484481850112be0c3456386c119fe2a62186c6651046255c37c42f9879a28f2157c039006a4d5a10fc061067202ec1aa8cbb13f500b6014803f0059) (ReplayFast.packedGroup 6 0x1cf448d8b83178a18cc5cf889510ce24b42b8856f0cc6315c95a8683015a0a1430f80e68c67225443382fd074e2a7c2b8856f06460a4c62b462d81263764a0246258b2e1424623845b1926166c2d34609842e1df40ab893d0e524a0a301cde30c3117a64ad85991f35024e0498ff888c7118c84240938026004400a8093003a17a42a093728bd3004c00880150126007427a835f005227645b188b312063afc48a87a31ba61db435c8aba8127024c7fc45a1a6e600a4635444781e62e0480f4093802a004c008803b0bd21894919853f088e024c45c44478bd21894919853f0022004c00a8609050a116c30e860326e60f6410b85a1047632b445a88e310b648c45cf8a91088a111a2d0c21708b600540098011112a219c01885bb0e4e1ca42e485c50b8e4774016885710b21a344148ae91076180430c85390b42075c80d8ccc84ef09dc39390f08c13182431292328c4f256c5fa893d25ad1896301851726e507be17e81ee8a2f163c28b46098bb6180c9b985e9002a004c008803b0a7e18243d48d4f185a1894049c35b012518960088013002a17a4301937300764174092920d173d18260088013002a17a429f85db0076116c58a905d024a030c5cf46038bd20054009801100521cdc3d389d90a12116c2f889150ee24d141c88b9f05fa180c45f85bd0c1248cc5fb905d195a079c590460998fe03cc45988b715d2216ca9e8d350699180e3d38e008be300a432545eb85fa3aaa2f4c015002600442f4803f113917a600a80130022158448b45d980ce39222e6c21705fa03cc9a78d0925ed0e6e1ec82fd0735172e397869924d516c628585cb10ed16ae2d8875e8157173449e8bf51a22294c9f1951708b61c9c2d58cad015517366168a8c8b6b00fc1e245b1983a1d822d5c727151a30b449e8d110a4614fc529845b195a28741ad87610e5e1494285872b1a22215442489eb12fa02ec06e80df146223a419386d703ae35ec58b8a768b4f03e457786190c2e1b1c7ed45a58e66495ca268cdf071a39d432693788b471cc407092448997132c42a893d17a916065048f4b1489150e4eb802913dd0fee1fd89628a831b0c949858f0e4e35da29ad14d22c909f6522830504f9148e2918a0684fb13545468a0904fa2912299cf111519148e54693e30a2f30ac49e885517ea13fe73692a889e327ec5318a372682295a0bbc0290f4e05dc1e244e7969e4b5a26fd1b30052128a26cc38d070e064490944d587b245ba265cf27299a0d4225fcef7151912ee5328a6d0cda299a251c5011c8112769298f26891f188c5ae442b85fa10aa242d1691b0a0e22238cc2b07b2113ea37893c889b28cc8b58a8c887b31945da8ca288570e4c8038c64884f23444b9442385fa2a3442483a71cdd108613f94a0883b19e46a6437786ee1db220acd1117ea215410543fb910e2e745b143ef8a7e45da1efc45508b22a6a1e2d0311ed50ee62b08a608767173443b439b874e434a1bdcd4315450d9e0cb835e86c31ccc213435f8b5600a42d740958052025219ac30317c10ca60eb954b0b76179a16ec2dd05df038429242dd866a0bbc2fd8a0901e606a41948a5500c6019416e8357143e011408687ff156632cc5228c13130a31c216ec32927e23784070833d0bfa0b7219ac32901c201947888a8d11521dc43ab833a865303849ad830d888614a2177c72f0e6218f4176c5fb05b10b7603185fb1412041452a82dd009a16ec1158277143d0b7652a845b0bfe45643008429088a110c50f81f900d24d6c48880e10bf628240d4804508e2221c4488b9d100e2d8c0868a6f01d254aa16cca5505a3282450f95a10e4e09da165c2c501060b2c61e871a858b136461e8724855f085c58088d2855b140c537427f807e3cca135c56114c5099e3958309060e14e40b08c7884b329145198393079a084210fc30f0676496407082a900d108469478a0910aa21b466d41ef87b24aa40efc85502b1070e28491f882e7290444c8a2e825324149b6411382ea05cc1a6411184be190203ac11102262a2401487af273a4cac03a41138b0600a457c81110052160c0898da31519044e2c180290f5e4e749958e3903861aec5e1940c8223160c0148549022225e44d989e714fa2a2c541931d14ea1aec33295b916524b745c79275127624fc10e82e5098e105c42f87e912062c4437b849d08fa226c41c87f100aa457409483971c6104462c1802915f20444089858300521cf448c8b4f2b72298c4dd821f1501044e01487af022656744c48529017622f20e1ca8110ca29f2090ca631ec629e2089c0290f5e2722088ca8d15124a9453f40e78b9e4562056c015231101664fb8aa1144100be33986750fbd00b600a80110026243a014c029007e00a40568075005200b405680590c5e152401740898d8e4a8a017c02f06c214043a0891b123224945af885f15662e743e68b8d05ba03dc0b08305079a3844a59895f069a0874177402f94c2121451b83cd07324902016c02f00b23a9402c802f015a00a40908f0d00b2426c0168029015a022415786b90c5e152439e891b16be2e34073850112322e740b089250f9a0842073c5010e7a24645ce81611566248457489231236272c51d80f71e32253c0e18a9d061235b2044c0290e7a248457486b912ca274c4cf8a3714b216f43088461099500b60568059005a)) (q (ReplayFast.packedGroup 6 0x18b668481c28c330c3c18992bf083e01e22f9c35926a917c62e7868d1f110dee1bd8fd28bdf0c5c03c45e98bea14a22d0ca55150e13d42d045a58b0631a22d0cdc9109229141cf82ff064a02ec2a2c529085243a2295c06922e601e219ac6df0dc200420fdc74112362f145af80c50cf60cd461b85450e5607ea19ac0c51bd2178419a832b02be46a2260c6c509821bda217c7b7085e2b1a293c30f0719108e49884218846108226cc35b009a093a266c3051a090ebe1d7893a895f196c33084b3092d111e4808fd2802b0b9c6ed86630029106e13f8a55150e13d41ad853f08361d8475a8a790a4216f422d842908da22244438bc1173a347c4c18a6e883714fc52a845b150e13d43978521085211b44438b1f173a3ab44c18a8114de002c292874701ba2aa41dad08309620ccc8334343949e294c1a18a4a868f0e341c3819107ed0cbe406880f0f7648143e0431990a622bca8493ae85df438451140d781ae01e2166d2a715be01e2164ca1f19622912142c275293d094e2e38fb2848b4d9403f82c8847318042ff8201088a01a210fca091cba281a107ca790b12299203ec6bd150501ee5328a6725da29a203cc07900fa01ec008420b895e196209bc1370ab908162b58a6283f7057ca9141c994d205a62b28a8482b707840028de90646056c7af4141806a00dc97b40fd8a122df2056c6f3081500c620d8a12805b1bbc52e401da82e1e6c271879c80330edc1878c63003a005c00c80ad005a036419d83e90eae019c2248526805b02b401883cb18c6048c3d487a3005a03f2091c01d0032005c63187a3007e2b7c94587c302463f82018c01d002e0c3c1db8b93015e17bc1f4401d98c61ea43d1802d061e0edc01880ad003a0cec0728ba3079600fc07ecf291e6603f452b8a5d1cc21b0c2f440fd888e27fc4fe8a03258e16f493786c3068e17a200ecc63015a00c401f8b590f521e8c18783b706ae1d2c00e932100ca018c2d28734803b0c3c1db82a912ee0814931838d09b2007400d81c90322019471783f70cc2020c24b40ad815a2d6434a83b7061e03f4018866318c61ea43d1802d01ca0e345d18257079605045438a81143e2efc75188e51f7d0506a79877d127624fc3f489031d46411c8fd40ad876e0c3c5ac8c63067601843a585f30e6900c65ac8c63076e00c45c386a901c2087c03087570bfa14aa018c03116b202b40a08c6316b21ea40b486b1097214820b4c2ef1551050663187a9123e00b418783b70eae1d4c19c821f009a07144bb869b04f20b3412940ad98c600c45ac87a3061e0edc931838d032202b419d821f246a12cc2ab8edb07ed039e5438a810df62952056c30f071a1d5c03bc5210a4a12e466f403196b2318c18783b700ce1aac10f87570e96148493c8734805b0edc3b8830f076e0d6419d80db249200fc068801d0672071414d87a3006201fc13c8aa9005a175403480810f52122c6904031861e052473a83f7174500b603e807b00f2024a00ec30f076e4cdc93140158472403c7f340139cd62962008c093280a007482e802d26e61d1448c8ab3169e24845748013002a004444a88670062085c1ec820f06a247743948309185601dc3be861703021b6454c87b708aa3fe203bcbe70dae133430c403b92322acc10b892115d2184c394834f069605fc2e3861920ee2e744148c8f01e603e463c8ac11fbe41a2016c093280a1d1448c8b9d1ff200a45b189d8803b024ca02874112322acc00e80ad2462086c10e8643173a18b49b980150026004401489d9112a219c3dc80f918f2260a00ec013002a00440168285173e07fc07389170126501444a8867063224543898cbf1ff248cc3a28921123200ec5748ab3173a187c105801c807724943e6802d050a2e7c0ff8013002a0044056803b00ee0944127835505b642bc919402d8c5a4dcc01489d9005a15946a7411d925221da016c093280a004c00a8011015a18b49b9802913b22254433873d12322acc5ce802d0b0a260c122923082370a9417a402d812650140098011002a1cf449287cd01ce245c389803b1c162e7c0168391023a48cc1aa80df02d2046a08ec0ad19b500b61978b9f023a024ca0280130022005400e862d26e61cf449287cd12322acc48d8bc101ce245c38985db015a00a4113889510ce1dcc33192c5005a3a3c71786b125da4cd424d81d7116a32fc91981a91fda3c9c20292f1072e556a08ec01300220054316937301ce245c389802900ce018c0fd83bd028251f40a48cbf01764b148ad811c865f18b49b980150026004407387a5268a2e7c17e8093280a1dc41c880ad005227644338031264e4b5445a802d0b7e1d0448d8925178a217c43b8fb50f9a0c94191836b0a22336c0f08f7a863318b42f8937281cf18b42d040ad879618b49b98029002a004c00880ad122a0ed418c8b9f002a004c00880e7065e2d621dac3d507ae18b49b980150026004417e8093280a00a44ec8509112a219c01887411236246443b8ab3173a171c2e4859715321edc07c8f9c815b0c6404994050e7a246c31693730052276428483cb07aa0f5c056802d2666039e00a801300222e7c93f81190292018c1da8e62815b024ca02862d26e61cf448c8b9d0052276400980150022225443380310b2e1f9c05683a9075615bc62b40ad8022004c00a8093280a18b49b9802913b2) (q (ReplayFast.packedGroup 6 0x13409394d70ee627145c385fd0e6a04ec1a08713284607341288123a12e47bca798e1881c7002c5d994d70a4a1d249cf803120ce42544d685568017002c014803107f9002e005803101c629cc0148a8727c256e4a79893d1a2235ec52740e381c614fc290852501ba1c5a071c123006228b40148a03150e4f8407984708017002c09180310052169429f8749083614a463490911db6385c2d7927d062e038c916871d00c60e2c4c28278862f005c18b471d81c648b4a78441b8b4a14fc20d803108524e7c09e871720ce155c2c190ff1149169620d80310a4210a49cf813d0e2e419c2ab85832b7224f468890ff27d1106e0918029146616942908525273e04f4848871714f2106c58c8a1e883700c420d45a5805214fc5048a55035200a427a81230df63ab4331866511c21dcc53c88c9265e16e422285a487fb29ec5408a4d1f0a53cc2c7910307f91c5e2228b8726610c5e0148145062e2b7c70b8edb0b5e1c3693e8118801700fc00587710a7e4cbc9678bec8c5b280431695448dd30fb400846098b72354462c44f1944e0d768d68a1285a70b4c111432f941628cc81683d90c110b268668a08855b1e8c1e2418d8dce1ba400841778ac22972092c56114cd030e7518a5a80af158451b404f88b6462c62340318186015c311804f2b9e06340bb8db7024a0b240bb80570c46573c027818d024a0d741568f5702ee015c31195cf009e0634092835d0b0636dc06182ad006235ec35c8dd3065e1664386403182ee015c31195cf009e06340928db7055a236c5e2803102ee015c31195cf009e0634092871c82ef05dc15680570c46573c52c8a4714ae28442de845b195a13c4470418d831a36dc02b87170b7a3dbc06186230e46283c8dc89f28e471c5c2de8f6f0186085c39189f901e645c41a747238e2e16f47b7872315fe27d2391c7170b7a3dbc06181e70e463d044fb4723842e0114485471780ae188cae78a29142a292c2e689fe82ef36dc391871702ee030cae7835d1ede160c5848bf90d723da45be41778e2e144c0bb47238186015c31195cf1496283c2de8db7287628d2266c3cd09991c762c2835c8e2f0ab46fc80c3055a1c5c00c856114de0b646114717ab9e015c31182ad0e1a0d7410787170b1228ca38bc0570c4610dcae787170b12287a38bc2fd042e08d48ee882c8e1b29945098a6f144e0bf410b870c81870ab406184a28e1b08d48ee470b9492140c52346e594ca140c52c452d9426140c50840c3855a015c311804f2b9e1b9429f81250a120d745328a13144e14b406146e580ae188c15686a58e561c9c2848a4914262bfc4fe45ad8a1229ba234cc47141d08d642b8ae91052214c5e085bd042e32b40f3823508d22d0a1aec2ad00ae188cae78db71ede0d745258a49172a14242de917086bb36dc15680570c46573c1ae8a3b14ca526c2a5c85909e320ec5b1435dab9e015c31182ad1b6e0d7422d85bd195a284c505850921b50d7646d8bc506ba1424018ca27006228e21aecae90b7a3dbc409432f946629e45228f41143d0b265258a23146a3d0450742ad8f5239c401f4059944e140c512405785921ea4156805919224d14923868f0cc6573c19784df06ba28cc53c8a81148a015c50f435d9ede573c3d4801d0dca1c5435c8f69102621dc96d8ae910a60f348d58b951eea31ba197c7a9268a0164648868f2b9e0b243bb924729463dbc1ae832f007e128a1aec7170b7e263c51e432f90ee24ec61642d987a628e2164c0590f524d141ae82ad80b232443d487711bde4d14923868f0cc6573c39b84d5055a39c429285290a7e0b642148f950e190ab67b78f690e6e135401f84a3102a1cb449e885b0e1a0b2202ccc910d1e1ea492380590e6e4d147b795cf0d4e1dc46f782ad1ed200fc25188171076205449e84d51e521c3479894d0855b149429487510a7e0134900801b1b3901663d48c910ee237bc9a292470d4a573c39185ad0f521dc4923871d09aa475c9a28f6f072200fc02c854b144e27f48048a5680b31ea4923934519222edc3b891d70e3a13542d6803f055a3dbc1c8814b0e761c2c1a682310e8e029c01a82ad1ede24f449d884910be016471884f10ac215cc0bc8505144e275c19781328e8f1dfc156470b89aa2154a0140b9817201e22d6cc910f521dc4923871d0d1e475c9a282270722198cae7870b1ed23dbc396884f13823dbc01f872d100e213c5f784f10b5a288c4fc89cf0f011c2e64887a9248e1c7426a868f23ae4d147b795cf1ce23ca47b48747102a1cb449e885b251e1c2caa2471d8f52475c9a2924719221dc46f783910d4a1a3cae787230e391d1e5108a3b147228d42c290da8e4714a490092791b411c763bb84df00523dbcae78f690e5a213c42d80592bb20f347b7872d10b615845138ec30c85016602c8a368e2f40bc51447158f3606643cc46e580220d7c3728b088e23291417f8a32855b0ab4531470d8e6e3ca43c286cd25ae299a385c3e129250b2e16282cb0c0113261738758893f132412f883710fa01c42cf849e8deb285c3368a148c330c4430c46ef86aa3e0a359cf3b0b1e00a451946ab92722a5a34cc01b0ba6521a328c93d287119360cc835e85e718843da42cb85960a84179464b86220c4c03c40d581aa01e231fc7a31e9a1e6c9c984e389c60d7a31bc3cb0fb918ce39787310c79) (ReplayFast.packedGroup 6 0x159452443138a6e311c07989f8816302c4188831300f23c7c2d080e1061902c62e78c9501610b766c38ed300f102c6058830f18261a5c058869524ae11bc78f85a3078902c62d085991e3e1a5434682dd0cc613543d682f30bf650e4058893d127e1b0c42a8903111a2e522d0c69508de0f122ccc73108de3c7c34b86950d1a198c2cc80490bfa4fc431984d52afa168479487311e4a397449e893b07222fd45c185f323be52622ccc63306b216622d0ce991a2a41d22ccc6950d1a55f426a80b1287224f442a8541172911be78f854b0b4211bc01f93f101c216642fe85250e621d4419e446f8cc61a342a586d10e26025423785a100521a54346854b1e3e198c39e891b17061da41c885a30d3216942c192a70e2f04ec2ac471380522a0c5458a410d862a8c49f8903111a2942237c6d10052168434a868d0a96173c2cc8d8708de01e495385832b7a169648c8b4f1e4a45ea2ccc5cf0b32361c2d246d180521a54346854b151a2a24a8185af951a13e45a945a180521a54346854b0b4216bc33189988b5f36bc54645a180521a54346854b0cc616845428a87147e28b4445892b169e4f8479245a18b4216ba301d50329b916be34a803f28c9168634a868d0a96198c01485af148a2a34519888b0b4224c22d7c0290c0616bc2f7463d951a180e9f184f914a634743ba45f787c24e0a2f7ca450a8228d22d7c6c3154624ec49f8b831206222c4468a228b4b11bc03c413b827601e22ccc4950886566a2a5c54b1e3e04f42ae8e17092a193c267864d071d152e97e8f1e899f0c542f743b58b1256e2133c72704bb14542f1423b8b0a16949f041858e8600ee490891900762ba45598b9d25fe32b407d87270e522b9467f8e890fd5033e067818482d316648218b7a819f278c4d789750a7e17ec51685af019e29a40148d53150e4c040b480b51bc229cc1f185bd1a3e2aa44688159150905a629f85fb145a033c534802926022a1c4f189af12ea05a454287ad03be1d8c10b835b143105a629f80cf14d2354c01485af0a4a002c55480d31d820ed2067c0cf0bf628b429f8a4f16c62fd449e92d7150e05a46d240cf8a7e099c5438737019e47040b4c7a302d1033e1338a870b5e17ec516853f149e286431485f7019e29ec2a582170a920bf452789e3135e25d491883d707aa116c2848585009e180c57286b90fd612f44a440cf8aca2a143d187370ebe171450c821705fa293c4f189af12ea033c995876f10a6215c42a8a3f0722217c574886d079a38a411d8d0d06d250547eb8455099e04c412e8a9a84cf17ec1ec8777145a0bf4284859916f6099c49d8a190c423cdc53940cf9432085c17e8d952462477498080cf0f464cac88b45af8a7e14822d2c02914d110ce862893c8847419c5e692010cb1106e17e85bd1f810d0601482ed8aca29a20efc1df2461073617e81cc85a334546184267950e4c045b08d1515b1094629f800b0a4a0374ac141cd83ce07320e7c53f0ebd07360ac83a71d39061652e803f217d0536442856700a902ce014803f14aa02cc397873105da002c0148a8d150218f453c80ab086635ea059c02914aa2a042e2803f00162a342fd804d016629e40c283e3091e0fbc0a68c17017e236c2c189bc830b00a452a803f0bf60b42059c029007e17ec0598a08829b00fc2fd804d0052282452a814d016708ac059414d8052295401f85fb141202ac059c277143d02ae014803f07c6188c055853f009a106c504814d06ae058c1ab81a900522a0436786d1001612fc54689bb130215242a195611ed203cc0598b4723be15e42bd839107522914563934727be0c3c54c8127261e16441eb8184829b00fc014800b0156559420d853f14122a344c085490a86116c8a381cf074e24c4128884910aa2fd41eb9135029902ae0058029044e55845df854901560d6c1ab8523228e0d042a18a81137612fc0e78a090da21b3c49a81a905fa0e9c3e681cd19b6102c0f483d71c660ba2055c00b005200fc1f180ab084617ec13383418d9a0ff2133c03f0bf600a4ab083e30c461d843988f690a92150c5408a0901662d1c1c885210a4a4e7c9a3952f01b20d0466f40b381e62a0436786d1130224c442a8bf504ce559440a8adb069e114c28680b2884700a4005803f07c602ac8a3841b0846073a20dc0292aca163cab08f690d9a1b5c22d89df12e2106c83f83d905fa54a487293ae88371b3401f85fb07fb145c50043e38052002c1a1d44101ce53841a1893d1a220f8c2a08a7287c753cc6bd4341887e01e2198c7ad17ed0c5e3d68762854b0f64519425194662a341d38210839f28cc25f8a9e839b2a7c1d38d468017002c01f40e39ee6287a005c0310052002c07185210a5214fca8f8477039a1dcc33181cf170e0384634858301ce53ccadc893b12821fa4464925b17a5073e01880e30a4214fc026800b17661d4c0e687730a52547c25986b105521d5c15282550cc611dc01484d507c6425c483927507f9073607185210a7e013400585292a3e2ecc3a487570ea600c4014876b0246181c0e687c328fa0cc4244873500f2073c128909707c6241c6e88b2c839b547c848871d1c42385cadf412382d60a9c19b83c081c7002c5d980310052535c9cf8525024e14fc3a987570e9201340718445039a22a40b2942307820a9c151825502450736014939f0886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae477c402da9e61f0c35c873706821e8c38a8dd306be1dd41e5800b282e00646ee87cb0d76299c17e862d0fae2b6450b8bf700591f5e1a086b90f861dd439b87a30e2a374c1af94170032377400583cb0f961aec53385090b06216441d8c4714991f2e34c87cb14d11f4e34c8a69145a1f2e56a81c2824b289c4fa81c31a122b6a016c34100161aec092802c8f8b1aec5264341a9e61f143e58341150d1f2e3e294f30d762a040148ef88f8b2a1435d8a7e8f872efc54347b58862179a06ac0d501711ec63d88e750ab2157426d80108f63050c571433d875a43748a4430d861a0cf22f4c0cb000a2ff20fad48b03ea1234348855d040e0512186c30d0c950efe2f48b8701c20efc29485fd08861e3a2f4c7b10bd22e440dfc5d3037d1ec629485e9888a51f22d1c30f16b22e1c35480e10b4651342f487348f53367c519479d941627d413b8a228f270a945a9432f8eee0cba3b0c16b07151bd614f838a8dd31b1c673466d9e96281a062c9fd018a295a2cdcf692ac2292c9498a78841f1b8c3748f4c815702ac3d441cf8a12166c07885368157073c3b284bf015611ac39e8919169e38ac3b281cf097e24645a792af1ed224845748761041e15ec33641cf8eca073a160c617058218420e7c0290aca12ea055cf690eca116c2b284bb005212fc3ce893d1a2232b437a851701561e4c6bd81ce8f3b1d940148c2d097d18de0a280b8841f1a043398a70839f1cec107835b039e502a107c6f5042e1d9423587c514e2083c5e2863706b60d64a2e879d24e20c94a16890d017612fc01485250dc918de3b2846b039e00fc37287b0841f1d94235863712761d9423587c514e23b2c0e7803f0f862c543d384bf041e339231bc8db10a63da4765835b06b232143ce86b92ac248c43d386368f631ea47b4845b159a3da43e587b1039e0d643da47cb8eca144c01f856b09751f1629f940a8f871d9423581cf007e1b947b486f5042e3d5c02787a88f6b49c443b41cf839e1cdcab08765097e0414613893d17ea1ea489487b50975073e7658765039e14643d38623285a12fa3dac765005212fc4ed896d134e1e4ca05853f0a4a308405d839b0f390ece18383b28cdb19b453886831dc119b633a866d1dad1ec652d866d14b11ea6526866d14951e7670d8a288f27280433689fe8f1b028486f476397ce1b5c90a47618dae2d12314c3d902b1167e2cf8d9a8bdf136c3264599885211d2265ced900f10fee29f92de816b165463040578ec202d42cc80b5141a0fec51f8a2100ae46b45224057805228e43d48737016a28347b783fb147e015c51a845b099628f42e286bb1c0a4ba41e5863e899700a451c8f910f390fee05a8a0d00ae18741fd8ddf0bde28d429f8a210b9a27da1fdc0b5141a0fec51084d5148a085c2fd84ca8bdf02d42ccca0d146a17ec13b89f687f700c452180b5141a085c522895d1396265c26a81de816b02d41ab8a2106b627dc1fd8a3f0a2e06a45228029147214242c2860909ea28d21fdc9f712ba272c4cb8031148607bc3c68a44816b28d41fd85990f4e291426a8517184627dc28480b51471166651f83fb00ae17bc01487370f4628e406685988bdf17bc51f43fb80ae188472387630e6e14fc3c98a44837f174403c405f9aa22d8a02bc05f005228e43d4805f0e6e0fec51a8057005228e4a66850908b614e44598ae9037e1ae43cc879b003a19321fdc05f005228e41fd80310f390fee506805f005228e439b8761147e28d431487a90eb614fc1fd89f68f531e8c3ce405f80be28d23c9c51713ed017e522858f147616f44ae89cb08b6432ca73805f14891d8601f8f348a3314fc3b04057816a28e41ad85190f261cdc3d181cf00ad146605a85188f3b15945214793948a02d451c80310f2624f45fa825196c628d205ac029007e1e5c29f80b51442290c522895d1396265c810839a816b14fc6a9800b04a21484292925f1552048c05a902720cd1e5e2fd803e8f2b1ca4306834e8f2716247924519928a290a268c1e10a322cf215bc4d1056d1bfe27a888d0dfe130c15bc2b70fcd1e3e325833e8f1b00a44a247859ed22a523c1d4331fdd1e0633d83a303d2452a28cc7270e561462217d02b0bca178c0f0842e8eeb1e8c3ee476b8b7a013a3afc4f515090866a1882188b4f03ec2d3444b8a16112a3acc77716591d563bb8b60898316f4260463f806218fa3a5c02921051d1e28b8f10829316fc83240d9827e4b0a03cc0d900f104e609c8078827f04fc03c40d381a601e2068c0d100f105160a28078815f02bc03c4099813201e200bc017029113e627c91128c1f183c1a847239a86223238ec695084a2a2423787138da229b428491210e891b462c28a6c884b1a5423781c907890c5e2678c128393132431086950d1a0724066853f06b61cdc18b41c9816211bc78f814b0d2a1a340e4859912d2275c5138a6d1346292476189fd05fa0e9c0d48415084a21b4462857907ae102c8fa8d7c8b3314242c2831317ea2314352859914a51a962c284f50b7215942d24699819e280a319ceb3142517ce1ec8a8c899311bc34a84c9078916960d48a068b43311c52444c98d1a1a5478f846f0162132429f8d528993198c26440ffa4da03fa264c6a5213a1324352909d0b32161450990f113f913268f886a5062622bc4598b8312062a7c2648a0a8b33) (ReplayFast.packedGroup 6 0x21dc054806b000a06d4aa8417b978a3a12054c3f310be465ca0f81b50aa201ae1f98b8311160a4c1cf84ad011600943f188370fbe20743e0880f10be0bfc0f68b4704c202a4099806b02f60dda208c5cf0481101e0eb8de487e70e7c0394377a236465a19ec9b312f22a6a121c0290282022c5e28b83073e1d9417f888b078a15944b4857b048600bc3fc8325121a0c2e05d85130142149406581050a8d090e01485650af60c2c7628765078a299c19e85cf12d22e0c1cf888b095a198c045885f178a0bfc592832516ee0a4c05084450886315c24b880904850cf6185802917060e7c762856514ce173c2bd896902823c8c3b283c50a26222c256808b10be2f1417f8877164a0c945bb833d05ee10a43f187df2472292441b87f90e7e13d45a085e8861700a40a0808b10be2f145c1839f05fe15945358969136a15ec4459143168e12b42ba8ac70fc61f7c41f88370ff20c942f4873f175e4df217bc29326de0bda0a0c14106160ddc014803f0a7e098c50443778aca0c2c3b283c50a7e0cce13189fc86172f141cf876505fe0c9405d85250b690b8e56c821715d505061e9885f17062a7c185814105fe4074a0f81271c2e15240a984ad20fa022c5e0835f02de16f45f1887718ae02a4ae641418eee3ca4771893d10aa0c2c5c1885f07a6507c0a98a9f095a465c17f907d01162f141cf8b39164a48dc0a08c57036a0b8a185cb83153e0bfc42f83d320fa12b4045941f02a62f1459c87e3164a465c40f81b51f8607b2045c08b0aca150a045c08d01160e7c1e98f97080d0bde2ee911884fb104c80c42458c4617ec0268162837305141c64181a96a3f842ae41218b9e091412040e3a12a0d7c2ab401594aa06e45468a8b150e048453c80e30cc6349c2e7827d146606042e7873d124230d4414890309ea07fc50f8015141245ec06f854484fb2a2c39e891b178a2a341d38cc30303090429940e3951606e439e891b17062a349de812114f22a2c0dc8a870e7a248448180e312362e0c546856514de02548ef8a45061e07fc0c0835518da25ac92a85d101a106060908a79151606e4543873d1242240c07181ff151a1594537809510a20b6c49188c912322acc4f7898113760134504824f035208343f6857b0af2130c6be818103060d42090ca8b03722a1c39e891b17062a342ed867705ee04842148a9f189a28ca0dcc7af151606e413e85db0e7a246c5e0830b02423834a38430b9516295454387af037209f439e892311922484481891b1782176cace8e0d14de2a04a38866525da10d407181d70616282465f82fb0b5a47da185ca8714aa214417289ef130226ec0d487ed0ace162c37f8c5684fb38e453c425f8b860c2c681425989da08b635f882283731ebc0dc8a33232a2a2c388822d14c6291439f891b178a317c12c8f9114f20e4c19280bb178214a4214837684b32a040dc87af146646545458711045a298c5228393150e096453c91ff0852447a12cc2270bb64e745378a81072626044dd8bbf0e824cf448d89210a22143c5e2890315d206f4a0a801f0f6508b61138a4507262a2c543898113761d0448d8921178a240c5748c5f064a03041168a7904b23e445408bbf267a06f47e88d4884b329e40d98ac31f2508b65228a8b0e8224943e68e2912362f147f98c5f17820e4c54389ef130226ec3c081e10ae63f5462b8ac1238e1d0449287cd12422ba47fa86e90c22117480a41b98f5e06e20e3c73305f62b9a0dcc36515162a1c4f7898113764cac53c861b0eda1dc4540866307224cbc1db85bf093612e451987c90e7e47fc0f481e11236248c5e287e9119206e4531911f0606071c2b381a714de0fcc2c18c0314a9071e2df87e30fbe20dc3dd841113e21904360825e837315dc28d9133190104de0b58137092a02e2094c5cf048200a409481b90f5a149409187728373173c120954b025212340148bb3038e14940dc8cdf0ab1071e02b81fd040208cc4c78f0a8253071c5d985cf0482552c094853f00ae123401481b9048a09f44c7879d040207e4116424583e607f4116c71700d106e62e782412a96124c0148edb037240320e3c5cf0a7e0134120954b091a124c01487ad0eae1d243a98ecd24a21cd419987731db60bec0e3822d00c6196c10186b9048a083412c84d502ad085610a86d907b62ee2210c4cf0e69106e5048f290b5a1d1c2c08019151908ce52a8a1f046609dc504423384fe14fc2fd8a33046600c454691950836176c2108931074e2d1c54087690cc614cc10385250a42034ca9c8448883709fc2fd82330062465429f8a790c3a106c3f984c90ba2174c26e47f39aa61aba264c6010bfe110c2228533273e354c0a281f700d1106e13f823314f217ec5198a1f00622a3452a85cf0d1a17c40eb8987042e116c3f98096846709fc2fd8a33143e14fc52a89ef13022a1c07384f505ce085c22d841b14f2173c26482330c0a09042148f2905c211b2223c443062d08ce50f82e703ae261c119865b104e1ae422348078a4a148406e87fd955241123f9c65b11be212a20dc21703ce106c79747ed98062a1a26ec0d30a49125e32d865f09ba125a015ca6d142619dc01540e78fda2a345408a870cce039a3f6ca81005a002c2e28a550b5a3ca46b340ed81e203b454d47d7949233a44fe462d808a06a427a8bbb111e043c8558fe68683)) (q (ReplayFast.packedGroup 6 0x38a0dcc7370116015c1f08f6f024e1cc4397808304f60754291820d2706451c0ab41638cc6023c05f8049007e002c39b808b0e6214a429080bb0a7e31a484885831db6157470b8011096612640cc801b0232015c26a88d7136224744a188990f9a346a024c03f02c601242ae939f096652fa024c03f0e5e01dc3a6875124aa01249f8852921c602bc0718f050aad012639884450bfa01220b1c03f0e5e09040fc81211bc24e7c221813b047104863978c390bfd02fe047803f0e621cbc2378411017e081c11780e3091a01a409080e103f209fc09d83670ab1048601f808f08de1cbc05f822f01c612341038411024201a439b82030152421409e864d0a3d02fe047846f08221cdc39881fd04020a6c0fb82a7157e06e4054c06d00ad023e1a180a9017e1b7c0718343015202fc19a87310caa058c047423d9a2635ea047c0a9017e419c1a186df011e019c27d8693007e015c29087370e621d243a687510e4a0bc415082a3067201b2047c343015202fc19a86b9078600fc39b808b0e62425424690670caa0e84034823d27e203749d8858300ae023c7718a2305d624f205fc0a9068600fc39780bf0532038c2ab86592b360ddc4f642998e5e02a41a18299275a00fc39b808b017e015c1f083c32422419c1d0852127e203743a4874d18d21c6c2c1866311ae0e6472e42998e621cbc349898d0cb6484414c872128521c7a05fc03f0e621cbc93d93ad027a15743d8816b074102a61e187370116163c0548a53213229fc79e80bf0f8e0d2459443c98a2e27e2175cd1117ea4fcc6bd89fe815302ac39b808b0b1e3da401f87310b360f24615893d12762d3c1758b83015210a43b483910a52148429f83f312390f2639b859b0792015c05587370116163c7b4803f0e6230ac1ec893d127639744688d1105d62e0c1c8826f08521ec429485210ea214fc6c6909087e742443d843c98e6e02ac045858f09ed0d0e1e1873706860f0c39b808b007e0f2429f83ef8a2e0b221e4c3c3007e1cdc39785210846419c63b43c3807e1cbc018800b07921d2429090670e96157434e807686ef006c90041218e6204840fe81f306ce155403480d701710d5e30e86af04710d1e03c94d70e6e1cc4397834728923942171ca1d1e7a0b8a0c2c05f006a116c0c24321860a290201cc66109b612ba01bc62d105500d61ab89a3006a15944db4035864226cc1ab89a30a1200dc01a803907860ddc4d585c523190f0e01889af06ae268c284803500721e8c4dd8f29086637f21bbc3571346142401b803500723e444d385bd23190c861908357805226ec5c080291376163c01a80390a750c864d18509156243e213fc13b017108ce63f89fe84230fb41c481352b0507d6534803114d5023e02b8aa3127a24ec42a81410c05023644d847e8067249c8ba865a8043017c01080331591017e02f85430a2e26fc0fa808d13d6159410889e713ae1e5c4e3853f204202344f583a724162f2c8b5408d8422279c02f808f0a8600c44f1808d1eb5017e4e7805f046507d610881f513cd09862948445088622a43c74245837e14a2108c211179223241ec8543046716147ad4211975652ca047c5850b1e150a046c8c7120602340478e9083eb274c01f856113ad05ee2c4877a81cf409c34a85ff2a9612c4a3e40b38ae215bc3f140a9919a24ac2f2876903ae0e449f3408b84fe02a4073808b046602cc53c86210392173c30085ff03e607f422184450a5502ce13f80a901ce022c11982270bb616f40598a5502f6148483385570aba497c76e813d16261ff40a2417b88b62a1c27a89bb13de29bc2d68f2902f62d8c6b281a3035222cc36386c5114102ce0548a87151a19dc2de827f0116148421485e311aa223c6c58a54815300c48bd8233011600c4546862301522a04059835b0b561cbc6108a33074e0bf478885210a4a10a4a6b80bb19163aec53c8663099102ce054823303ea0d5c059841a83eb022c0549591006214ca054c0310a6608cc0458525017602a4522925f091a12540fa8a09035210ac51980e100d20d5c12241f5806217ec6a980d3078633cc03482f12a8502a60458525046600c40548a0906b6354c2d58cf30e5e1cc4103822f2186034c049827502c7050c93e838e8153022c29280bb046600c454680a90e5e32ec4008bc522d628cc070870f03ea421496593ac815308cc0458105017600c4546848f1b5a28cc84882cd074e15742268495178a10844358d9915e5022e13f853f0152022c51940a984fe14fc50481a914aa02a4018816302f729bc7948b631aa21fb20b1c27f015200c40738e0d0ea61d2429f804d1db200c407380191cfa29e42de8a4504660d5c50482c70e3232cc0eb80bb10a614a45e08e4e815309fc29f8a0903522954119898113de2a342b28a6f01522a1c0738263082a2914462870f210a160c3f640a9951a08cc311827f0a7e01341ab81631412159453780b304c6291484281f51db62e9a045ca09130227bc1f78a5500d6230443488450ffe221c04581a9012e31945468a450062039c3f6858308c63ca2045c45b14120c6c4c089bb13de06a465d8c8318f647d4190821107aa0f5c54c8ac709de13f2035c45b01e62acc5ce92f718fe114c9f9912d1f8d001618d824300da05ec11383f3004a022c42f8b83073e0bfc2b2888b052612b43e082f7101e) (ReplayFast.packedGroup 6 0x1b0c06c893f21ee43ec15d86292ae10366361890315d21be4159861480fb00b403e40d18ba2174c06840958d42181a040c1e3075a435203ac9810d9a25c2024c07f0286012400d80d900ea0c3c386407581b2012400d814301021d9400590950ab20604244807504b64cbc353877281030364024801b028602040c0852081034e5c04a853f212a036402480811be614a412d806325bd025604a80d98092125484a4095805202540a190b701b204dc0558118826f17cc5cb8a8c823303645b68c2b25e50366545862d151211ac98e92771cb901260a185590092133c0cc819702324252024c4cf02864e5c0cc838f01b2074c09b80490e6904de26793970332050c1c780d903a61cd4014873880fb01f453e4095828602049888095099e1b7c1c7872f0ab242540cb81190932036425981c5048104660a1838922d2123428f813700d1025604a854b040d025622185d100361a8c988814300fe0464187809504b6156204ac0952161096e00d807f04f24254294825b09124cbc6c246a3828601fc02489850d46156484a81990da614a436f8489092a01a413c816b04b51b7e4c2831701b11b4e2218317273d1a8e02481430d46110c2678317292a45a2351c049130a050c98891690e660c3c85886211ca6181415586f48d271b1c9644655841a038c04c8275194919360a2855c8c8319d433981408c5b531c2c2802914d518a69e688fe8aa7154c1e18567037118960d381a32b9a0502301ce590bef0d1c5ee453d92322e744908ae90a6344ac29c413b827614c40248a6d0a121cdc04585f3206514c629e85650bee14c429f87370092022c4b48a2720420e6a2fbc5fb0a6114f609d8049078914c639b813b0a4614c439b813b0a4601242b289fc8a631cdc0248746827704ec182805700320bf439b80491e521cac0458031205a1dec49e8bf51f4504ee0188737009204ec1a9c08b1e521d5449e8bf5094653442b085a0827700c439b80491e52022c3aa813b127a2fd401888550032015c2fd82691a221cdc0248f2901161b0c87a83c8827700c439b808b07b21cdc0248f2901161d5449e853112861f345fa873700923ca4045873b0bee04ec11884708277205442a88490e6e0124794813b17ea21542e485c7047203e41a9853c8bef1cdc0248f291f4504ee9708513069a03e43fa922b048e032c1938ad9027514c63aa89430f9a250449e8855109217a4284850d0a1625a41ec8a690d96190c22986c3043614c4915824709da08e40a084a109a5091e1d282468bd3142451340b3844e02cc8f845dd963e2acc6b740b38d8602ca2e6c239028116b621b8b1d0bc60a4c26445a7840205020b4c1690d86085c71393231a5624f442a8d111add05a65098a0f02d228422cdca15235a28a22c0d09905c5155617e855513f227fc4f9845b0b7a31d22aac2fd01e615542de872d10ee216c457834f27e6085c5074555942a173452545518b7a49ba2a2c93d0e522372059c2170ef624f45fa8d110c261c9c189405f80be02ca035c05f00d50cf602f833c85ef017c17b454380be48e201ac03500be18a2076c03500be03b2299c03500be1ba20a6c05f029910be02f8035085d0ade02f8035056d14ae02f80350f05073602f80350399077e01a805f03bd00ee01a805f0075127e01a805f093d07ee01a805f03f5107602f841c82b7017c0ad431980be0c621efc03500be0f7a28dc05f006a189227ec05f006a169a277c03500be46a21cdc03500be0e6a0f7c05f006a07ba20ac05f0829017602f803500b9132602f955a8897017c225406f806a017c03740b780be00d405b402f80be00ba132c03500be0992170c05f05c1130e01a8cb8891f017c75c447f806a2d9210cc05f0431118e02f803518cd117602f8fc488a7017c4744187806a017c0c3444d806a017c6be4449806a4e3a21ac05f006a564a219c05f006a2cd2215c05f1c95108e01a805f1299106e02f803528e504b601a805f0259056602f803502b1104e02f90a88823017c01a8d8287e7017c98a43b180be0ec21e1c0351f910e8601a923e86ef00d402f8caa8693017c01a8f5c868f017c63c434380be44fa0d0c03500be0682178c03520510b2e01a8fd0858b017c7ea42a9806a017c80a42a3806a3fea150c03500be418a14fc0350f7d002601a8008853700d43de4299806a1eda13fc03500be3e8213dc0350f7508e601a8ac0845f00d402f8a98840700d402f87ea8403017c01a87e683fb00d402f87f083ef00d402f87e080e300d402f807083e7017c3e041d580be1f8a02ac05f00a906e602f87de82c7017c563414180be315a09dc0351d61048602f80350da5038e02f8a9c817f145c045408f8a2e27d2024c03f0e6e1cc4397808f017e002c02480e30cc61a8c155829f05524f6c0908339067e1d3c8588443068d0486016873701161cc4a118121071a015c55181411275048639b94230116049c09085f700ad048639b942301161cc41c383cb1fee24ac54f40e38092023c397824103ee0a8410081fd017e00fc39b808b024237849cf8443015e051429280571ede1d241628c3a809302fc047803f0e6e022c397804901c609040908de1273e1114221806919be04ec09e852503e6015c7b78749059630ea071c08f017e012401f800b0cc6058c9cf8445088617f403b80690a7e04ec09e81b91be6))) (q (q (ReplayFast.packedGroup 6 0x3b4513412b8976458a076c03714ca011c509896907b2073205fc0ed14ae02fc2fd89fc821b022c02384c481db022c39d82d903ea011c07680190da6015a076c08b0e760b640fa804709e101ae3bf91b107ba0802023c73b01da07d401b8a650b7a01ac52b822712d2292421b84f50aee15cc08687a301161b0c94286630cf610743b9846303720e4446888491b9234443ea8b1d1b1211d45eb81b308aa011c2d6913504710436076873b006e29940358a57086e07d42de84f50292299c706861b144e015c17f93a881db0f14035c06b13fa02443118a69149200dc53280ed1ba2022a076c06b13fa02443118a69006e29942de8a4902762fdc3d18a6d0cee2aac03589fd0122188c534803714ca04ec5fb87a314da19dc2bd8579149213d429f822712d21b1c36280ed08b604342c88201089a1f4442880471065043627a845b0b720b8423981a3008e1f5410140ed806e299433b85bd118a23448aa406b806e299409d8969020a04ac524806b1c1e29a427a845b0a2e022c08681690d7200b436386c51c1a29b43cc858303422f6c3eb81a9118a1a9c4688bf50a164bc4076853a8343236c4708d11178223244808b1b03420a2c428416994d200dc4268a64821b00dc53286630cee1db4536406b806e289c5328a4902d229a40d484f50b7a04144b48ec300d6233446088690ffe20449f291f50b72229c641810d0b2200820b4c03714ca29240828969006229b42bc857b1d8606a40358d75125623043ff83d507ae4bd48fa8021021904ae01b8a650256289c524896902d229b42bc857b0e8e100453481a9082a13d433b88c5120247d44289013089905a63d180be825700dc532812b14d2145c04587a314da15e42bd83a7035204144b48ec31aea0f541eb816910da240420582e5089a0a8c362911082d323444018bf5102204348968020825725a401887a714da07bc045409182760d6c28c4043a5b21df201bca490086289c04885fb009a08ac095816901161e9c5348043144e02442fd89fd142601141738217006e08da0e4c5cf027618840e485ff08861082048c12b02d20ab40454043812224c4424804313fa0bf4095816901161e8c536813b12d215e41e285750af603345098fa7049d024602189fd025605a404587a314da1e9c534813b12d20d04873857b0af20f142ba80cd0a7e284c81d824f10da024418b8056849f07cc3fd82fd074e212442a8bf522d634dc3dc80cb03b2001c050806e808704ac0b4808b0f4629b43d38a6912d204140d48ec31aea0f541eb804321ce15ec2bc82a302c60a841178a490b72115c4628bf522f1010e0b4808b03520bf409587a314da0e9c3d38a69126224d4401884910aa1f340868d37069e22ac205804303ae083450982db0c42093a0b4c35d06660b5c509816914da17ec22744c58d86284c1ec82170c6615143be4333866627f2227ca2712d2077e1ec821703bd0cce0b4877706650b5e16b835d94ae05a416cc57514d90b5e09d80cd009a05a453682d70456289a16bc9fd12d207ba0b4c16900320b645ea893d1a220b5c31081ff204e299c39d81f51d5a292216bc1690032015c39d81f5142629241bd873b0d8607d20b4ca270e7607d41ae873b03ea1b0c3bb8f290276145c69589fd127a03345fa84a30b4104ae09d873b0256022c1ec8169098a07d416b86c305e61df4761844f144d13160b489fd02560cce3a38a6c82d304ec7a98a130256022c1ec8969042e0b5c53681df144e2f642fd861d02d229a216bca130e7607d401886d3235a015c00c832e82570b5c0188a6d0256083c2628332841f04ec02b896f041e1e62262c2d7006218746ef84258a7e0f1216bc4c513fa06a4095813b0f323d3416b84250dd60f2c534802d003a3b0c2f78a1305e6289c6ba932b14d917be9a485dd10d113162128a670b8a04ec7a98a130d122922095c583025600c4536861d1bbe109453385c5027625a4524845b0bda284c2008f53144e27f476182fd00d639ec1d3917d098a24ac10d87690af6143411c86408bdb085c13b804f13fa14fc251412b884a299c2e28a69005a04ac5099287149104ae534842514ce04ec7a98ec302562922212cf9114da04ec2128bf90f323d3453486e705660fb402b839904c63d544fe8f53142510962128f9114da173c09d85830bde1ae436e8a691492116c27a85ed21e60b9c17288c1110e15e435645ef8f3617bc32c46d3860a0f8431946a7965e311a041ce6507d101fe041807f06bd14c63958b1f173a14c2351c0bb06551a8613189f88ab7160c2ad8f2889d7085c09d8ad923ba0f2c275808a8d13033c01692868c53224c0a046158d721b0c3ba808a8c13075447886888a971bb4a3f44c7827618fc3d180310566358c38a4265834e068c13241fd842e07f224cc3552715122603c852484f313d413c43ada37602e215dc443099d0ace09d835f002253247a64287945a0f343e542798a2e06a4045860900523d5a12dc0df06aa07fc1864095888a0252120c07110860ba20fed2d71a2a4772091c1230c09078e48088c51806046442841d3a92228ca0c0c0dd02d904660d1844c81b3289c9318a388007000c2e286c31ae21dec49e893b1a221fa430884c71de5000e5b68ceb221e03645aa818303fa226c11786c31de63a8c620876902be0a1c250854d02c6000c23e40d98b8a) (ReplayFast.packedGroup 6 0x1a3c692865a83a32e6453741c58072095c13a8a3914de00ac04e8a271c1a1ebc347877307220f4c0158a6b0e7e246c42f933e807300ac53581d1144e0c4439e891915660b4c51c8039038a32c4659844e8073074451382d3147200345328039005629ac39e8919156616f42eb801b12d23b643c384af097a0c14709844b1a050b4e13a926283a300e42eb809d14720c5474b87870e6900e630d8e0d066500362eb802b14d600e451c809d144e0c440fc800d14da0744169874114d2246460d8ab3066332c4509400d8d2a00320e8c02b14d629b416987410c0a24842148c351b16292201cc5d7003600ac5358db50a3e0e440b28f1f066211141ae86052652289a006c1f928fa11140064017807236d428f819302ca005a01cc03903a228e476c83b883a31e442d440398bae3a5c01c8455005629b45358a390e82074448d8659000a136c51391e71899115651c85a90f1238341dc41d18cc628e40158a6b24ca29b201cc5d7003600e40e88734889f27f465f8a12884b3b64513441587be1842077c19f01de0422200c1d7237d05fe0bf818320090ee604e8a2682f3417c61b4133879a0e4c17e891b12322f1442f8ab31fe2328c7098325003e0dac0608179026621dc406850504f50d7692b84450c0a0cdc294434f99be05ac070828506650d065ce90d708b643cc29d86c509f90cce513809d14710cc6a23849685e718a423e420b896e082a158c53d0e8509063408162845b0f94114c5bd0ec614aa0fbc3d7045d05c69788307069505560158a6b0b7a1f240eb83a7144e0e6451c83a9075616f40158a6b07221cf448d892112462f044818ae92b5e2eec2608835061e0cfc05d80df13fa06a4087810901de4f94010409d879a0e4c0158a6b008e24943e6840505fe246c5e2832502aa08a485d84032456317c42f896906d234340da8171013a0ac45938133101a203c40e81f303ee07b4274822c845329a41b280471472246c49287cd12322acc5e28393005629ac17f86f104520f34089920715721634915824108050b8e41e82e8845328e40158a6b07260f3418286f112d21d0448d8919124a2f145598b9d0f9a317c709922b080606cc114800f05d220f426185a085c306a44fe42d992322e744908ae91666117c24087ee85af29940148a7881931474aac80c885ab15d405f42078092081c2678145071e385c139801085771b0411741c78576071a169c6631e3e24b4070918e85a32d3c79240918c460242157c3ed07d60044371868f05a22bd426d82af0cb90b46347872f0cb60abe1ba876e822724943e6891915660f5c0898404855b1bcc2998175880605d420542a1a57a184c0dc81b3242d0a2e10b8dc281a303449c6409b85fa246c5e28325124a1f3448c8ab32456190c66d81b9013642ca13bc3d916da4904615424f81b6034458b4237a51a3fb4467423596623a0a111c59f0b3a0802110c27b112d083e04d834c823700cc32c811b04a907be110822305a60b5474b41c98dae07220e6c167035d07262cf91b1045d02fe0e481cd007e0ee405f41cd83de07320fac2d11ef907be0f781c90122188c09d833083df17ec50e821703922a340f78a7714621b2c11a8a5283df072429181c903ea2a3452983d9046e07bc50e8091041d08de0e48a53151a17ec107d4d3184507be51882fd044e072454683d903de0b8c2c086b90b9e1c744f285f083eb072430e81ef8c7a2a120e6c1c90a4504362de8877102643f447f88eb037a04320e4c0290056142436881cd0f4e04ec0f781f50392100453b95171e7a16f43ae88b71aca0d6c42d86b91a6a53720fac1ef005200ac284909d039a1e9c09d875b005210920f7ca53005200ac28486d1039a188c30e8a1d14ee085c3b541cd94a607343af80290056169428486d10d4d073601483c50a7e294c542802900562d8c4598c351f7a362a0e4c029078a00a401585090da2294c31080910276545c4578bf5118a07341798a3105fa19b452181c9121a29fa0e6c02900561e9c3528a84834300a41e2416986224ac2063c0c1018e1732094c46f025105362c78585011600a401541499fae0d1a095c1d51085043635d8ef31fca05344ea408387524b44496404780563dc201bc3cd147100ae05f802b14da1e8c3b88391021a29a40238a1305ce00ac5368037144e00644bf8056806f00dc532802b14da16f41c8810d14d2011c50981e705ce0bf4157934b07961852015c765078a011c509803714ca04345348ca7144e17ec0238a13006e29940868a69194e289c173802b0cee27f409586b901062144524408385ce19dc09d88ff12122e0c3e689b90ed242bc02b839107960c3c74b83871da60b7403c826d04e6020a095c2e7027640946228e3d00ae24241c8830f0f9a3b4c85783cb07120e1c6da80af04da0fa2015c10d14d200dc5328677008e284c533802d0056289c1739025188a38f402b890111fe0e4418788d110064c3c3e7835903ae27f465e833e805704340168a69006e29943b28047005504360238a13006e29940188a6d021a289c095804714260434513803714ca079c0188a6d05fa025c4228ab309d504360868057149200dc53285bd008e1c24509410d949200dc53285bd017e1e9c0238a1302760d94107858304ee17b460789fc81db164c2ca85790af6169a05fc08b0e7604340fa8a6d017e)) (q (ReplayFast.packedGroup 6 0x24943e68921186a246c5c1822712d226e42bd91df073215e43418163107e42e40d493890b6e27f406f85290b322922006c5bd005629ac00f8a270e7e248c5dd800d05f60c1c18283091472012c1a2807900c2075c5d687c880f302ec06f8cb513f9012e51383b7005629ac39f89250f9a248c5dd891b178225a45d687c90bc6075c7f680611a6602ec06f822713fa07ac0d4810f1032207c11c87d9085a012a006c02b14d629bc00f8a27270e29a44b4809d0cc61994533800d00f22d6451c40798cc61cfc48d8877124a1f3448c8ab310be2f041e68e130c8a029c03c85e704fa451433c867b034e189420e8371037608e203cc73f12322acc32280a701d2384c1e689250f9a248c464891b10be075c0d98079081a08e420e80a1034e229a03cc64b00f20cfc80b80b88143029c28584c301f614bc14c841d045e13b484f409d805629ac537801f144e4e1c534873f123621dc49287cd12322acc5e0851312d21f242f181d704fa027451c83cd0c8a3fb40b880a70472206443f81eb169212a421d409d805629ac39f89231776005c030402f8ee60e4488f401f805e29b40158a6b14de25a400f80ad013a29a439f86bb0cd6199433489211232240c5748ab31a760bf489284191fae51fc72c80c1014e0284321905b07ae0e941fc82a30df9030611c8819028207b41d290d4813b02749938a38815b0bf40158a6b013a28e44b4932714d21cfc89286bb11ee02b448d892109e613b400380a10fd2240c82d8ef3037a0e9417940ad8b8a1cfc35d88f71236248427984ed0fd22ba4779863b1a762b0c20b847d0376088200fc02f14da00ac535809d147229bc4b48a67003e02b4534873f1236248448c8925178a240c55987cd0d2603041e583eb07da091c4ec84bd05fa190c918922b0436031407a844b10ed03d62e3860b04721bdc2798140818b1cfc48c80a701ea340c151860b22bd03060158a6b005e29b4533801f0e7e246c5e08969018a03041d183a50fb61a5453285bd0bc6179418e887704fa14342de85e503c2178c11c84a90281030617e802b14d61cfc48d8bc120b606c40e28a57018210d48448a64838b00ac5359089223e434453241b18296560a062ca6f005629ac04e8a39005e29b453380ad14d2007c39f892112061a4c574891b178a2f044b48391265e126c06286b9031a311444686f70df205bc27682e5089a08bc40d888121aa0bf472c81ed1fe216f42f1827d087503160158a6b013a28e474b83bb265e2b3c1c8873f12362f0406285bb0b9e175453280990bc610a40d888f514ad06c62bb8434818b027451c8e9707222b2c32c827306f20df4243848b096200440158a6b05fa416c88f80bb075a0312056c6dd0f4a1a3c056401f805e007c52440ad99a60abc3cd932f07761cbc57e8e3680b71e5429c401f803e0e44331877314d9007e5338a6d14de016c256801e80b700ac5358741124a1f3449188c912422ba43318969048e069c1e5840b05b60ad402d8a69180602b40c1815d20b61ca418083030829016e36e87a50f361e7c390872f1646082c27d401f805629ac3a08919173a2484574891b178a299c536809d147229bc4b481b100b629a436e87a5055e007c3cf405b8e82246c5e2805b0d0a18220d8c02b14d61d0448d8bc512d21a1402a8d6a805f00ac5358969074e00bc5248741125a246c49089250af615e45c1890315d21f340d890e7272a13d40b182ad1b22435417b82a0836300ac535874112362f142bc857b074e24b44b48097052606e402a81410a86226c2de81e10bc206c200fc9690b06168486b845b0e4e1cac28686170646007c14985cc8363130c16c8a9502d30c0c13d402f808e246c5c189690af62a7c01787f9178a24642e2903100560bf48b5830b1a0504860908593045d048648d891917062d3c090877a80b710dc2de873d09ea33448de892103ce07a461a847503f60b147b0401b8986206200bc0bb01be32ec4fe400d802e016c00685d7003606c451c809d144e05a470641b188421e2c30d41698f163b6202dc02b14d61d04536891b1706005c00685d700b629940d88a3904ea51144c286e71626172c32d84b300d2198c1a78769153e0e440b48a2683632464559891b005629ac00b800d0796090c1828a2715720d3418881f9142632fc761405b92322acc48d8017001a0f2c2de805b1472090c5138311060a39a41a68a131d8607c465f405b805629ac49287cd12362e0c00b800d0796175c0d88969062a09d4a2286e70cb650d411b86630ed2233c54f85790722075c264805b144d00e60158b9b14d5005e015801b002e175c39c8420802f0fc4006c02b14d625a40068a65007229b439f891b124224645c18ae9169e005c5379127038a28e48a083e503a315ec29541c594de371c74b4017802e1cc40158a6b001a299401c8a6d0e7e2484574891b178216f400d8969038a3a5c35c818d0dba253c3088f1902de29a42308d390ca9071600b802b14d61cc40068a650e7e246455985bd147202747348a27142607c465f8155996627f200bc02b14d60034532803914da1cfc48d8b83002e07143d086dd14d219dc0aa8768838b0034532803914da29bc212802b14d61cfc48c8b4f224e2484574891b170625a48a180050af628e429585951ca900e601c8f29008e24645a781c5007229bc2eb81d114d2) (q (ReplayFast.packedGroup 6 0x1cd476981b10316065c0208525007a035c609852124f212d409c8657032209cc3ba85a9035e13940cd8092832f060474b813b1da606c409c838903161cd40e586570b76304c0c8800d04e601340cb803100321dd430d91cf124e022c2ad875704961d54197893d05fa142440a41978276060474b8ed30272065c0d980b8832f04ec0c08e97031606440068ed3036203a408081970f42189c04541c58a123aac29b41b38996121209cc13b03023a5c39a8ed3015e062c136813900d2304c1be83e9124e09cc09f80110396195c2dd8191001a06c42928529096a0534026804109ca16a43ee87a70eae0bd4125879d0a1217ac189419184e609b402490850022136c70b864d070a3b4a0c5c1811d2e04ec0c581911da602bc1c7419183160604399830f099e198420f85210a7e4b7c8488760831704ec29484471bfd060609d818107020e0c0c88ed3031602bc60981c51bfe14a2090c08b02423c820c5c13b1b59060609d8dad027607ec769837303d606cc00683cb0416083c794818b0276083c045877f127a21544248ed305f61034ac190890301062e0c583c70a7e06b20c0c14b02da060405d92c120220d340478563064a37a41938291037203e413d41fb83d60f2c09d84cf084207ec32b838d04160e44018820f265e022c25881b1287214a449e80bb011e212467841fb836607ec0fc820f8f46186a0fdc1fb0276108426793cf0416083c00881952072035c554958306ea1972107c2cf1cea2b3c32e420b836607e20fdc1b3038a0fb476f803103f302fc0f8c565001907ae0d9800d03cb00640e4c565017d07160c69212836700a49e7855900920d7a0d8c53f09b90616272801082ff08d45bd4175894653420aac023004a0caa0a8c52107f614a2090c2fd24dd042602b8a4081eb06fc04f40ed81162a2a075c47b08f2173206cc741004a1bc40f481e103ce24647a889250f9a24645a7891b178a140c1e1850f0a22210414c829b0ff60364522839321720c940d481a7019503662c481c90ef5028622e8687048e069c47883dd07b63e34038409f8a52098422285fd28f901e61008f78808f0e9c3a0892d0af615e448c8bb10cea2d3c0ac81631c560f6c09040398d1a173c32d865924224e6201bc5d723f900ae10080ed0af6424c0a0401f813e083a006c00d07b200e200bc3d307420ffc405816305060db2006c01f144e005c51c830f0019005e01b8a6d005629ac4b483990e8224b4256809c801b028400f8a27008e248c5dd8017003e289c0068a65014228e403c9257088a14a203cc02b14d625a419f81ff00f1028601b83c480f706fc2fa959e80f301e45094037801a299400f8a27005629ac4b48037147201ec1c888a909360282064c445048902863a0809d860a0f3448d8919124a217c55987cd0c8a0da41b5840508060a0c051862480f701ec17d809d005629ac3a089191566055204ec09d142607fc3779338813b00ac8308a6a80f700ac535874512322acc537807b13fa0544198407b9ac229a44b481a900f6284c0ff833f211202ec533804712422464491892515d22acc5dd87cd1c26191407788a701d6292410d83df1a7501ee0158a6b079a4d9a01bca6f003e289c0068a6518c61e94534802b076e0c3c5358741124220a401b89fd02a2284c1738401076e0c3c19f80db267100de0158a6b001a299400f8a27076e168c52b8741124a1f341878a6f18c61e9453483650eca25a408281a900f600dc146840907962e8c07280611ab20cea03dc1a9020a00ac5358741124a1f3418784051f4a0f2c5098ba303fe40d201bc5770ae60ec2006c037001a0f1201bc02b14d601ec4fe8743124a1f340d4801f144e1d9401b830f14720f342028395014100de0158a6b00f627f43a189250f9a06a400f8a27013a0e441db803708090276657800d14ae00ac535807b13fa1d0c49287cd12462eec48d8bc10352007c5138969013a075c63d833f0176042406285e3087210c428a8877036e02942bb83770991031639385df186d027601588cf14d501ee0158a6b001a295c00f8a2714de0274062873d0aea246c490892514da240c3e680c914720c3c1db807b06aa284c06c938714d103664b482e7188a376c7c3840b02ea0b0c1e581a701b20a8c12b81e5052d01ee0158a6b0bb60cec19c80db03ae1dc43d2958300f5032604e800d14ae00ac53580c50e7a24943e689191566246c42f8bc112d20c141e68645080a100c1b5836902e2069c0518283164e326c31240c58b7a003452b8501001a00ac5358a570e7a246c5af8105003e289c53789690ae621dc1828953060e28e406285770159031633186830cf629b453483b719a502b60dc84ef0ff20322053c1a302fe101204ec01f001a40c45368a27072200ac53585db14de1d0448d8bc10ee61dc433187a501420e54148809d2aee01ea050c02b14d629b400f83910ee6198c0068a570ae615dc3a0891b178224644b483b10282028412f85c304b902860158a6b0e82246448d8bc112d216f42f18431089102765138a39061e4fe44978a12801b00ac535800d142625a403cc1851491012e06f93f8801b007c513800d14da01e4023891b178225cc33b8683009501e60158270809725a42bd857902c620fc0258a39061e011c49287cd12362f042de822712e6179c3b381d7217232fc170404b808e) (ReplayFast.packedGroup 6 0xe641318ded043e142403ec0290019006e044806300120064004800b001a022c2c4801a8093215440a85bd2935002603e8049001200c470687a3011b004c02b808b009a08ac26a83c9287224f442a82690d860534175404980fa38343d180488113053400d407d8026015c05f806301160534004804d009208ac03e893b10be2e0c49e885507a61a8418292a90af215ec83e895102c62fd422d82eb0a761b5c36c80fb045d01f60098ee300ad01260a680090037022c00984d51d3e006a004c5fb001213840d0403d834e0462004c5fb007e0f1400485cf01621b5404585fb0026015c01880cf007a1b0c024403d8bf600f2004c01300ae022c31780b30f2e00342c48c2b127a24ec49f8bf51a2221d448180c30062033c2fd80d71eca143c28885030e161b944b281c10d86022472c90cb051e3f9413f8009011a01f206bc5611ced030e0458797001a162409d8359017e16ac2ba853f02e902ce05985fb0b6902ce009808b006217ec067803f001a3ca42b08d728093012452e407d8ac6154a024ca4706f62842019cee3000a24ea00dc01300ae0c1456c8ffd1ef90066009813b0c7e505c2634013803200c40094019803216d2009c019007e003400d85db0ac2004a00cc03300320124048807d08b602bc04583d916520ff203ec019009200c405f873b00fa006404883c880930064019801b0bb601240578759011502be0188063812602fa024c019006202fc049845b003600cc2de808b07b230b4594893d1a2209ba00cc01b0bb600cc1f1800d0392006400d85db00660f8c0068509015e018c01685130b7a2aac5268a2312c20122057c03302761cec34c82ed0a2e02fc07680190c7e0f2c3e940638036176c01983e3001a16f4a20801911b20bf4057823b00c61a62057c01b0bb600cca20801911b20bf41f1800d005a16f433280fd1499012617e810c8037012401880bf0e76006c03ec09301d9012639d801b01da00a40068049039200a400680330276006431f87a307964cac3e98a7124e214242a58a1517ee292c13c89fe80931cec00d80ed005200cc09d80490aea02fc00c863f079601f47b4896d1eae49c4208407d8aea2d2c05f40498e76006c0768a591696068200dc01b017e006401980310eee508c019800b001a14241ec8031287224f442a87771e521cec17e92310c86086c118848e80370f6406b893d1286212442a8bf51a221f34024807d015e02cc17e920d24622ce404b922b0436061c00d81ec816700cc05583d90276023c0668a0b244a2b62057c0d7127a2fd4024807d006602ac2fd804d04560534057407d8aea00fc2518e8b29a101261ec80d712762e0c49e8d110aea00cc54f804900fa00fc52b896514b6390c3b4926f1cb249cc2b883a9061203aa03ec03301ae24f468893fd01ae24ec5c18a9f009224f4688807d1a2221541ec813b1ade023c0668a0a80fb00cc2fd85170792306406140498aea1ddc019813b0e7601f4aaa956120fe02cc18785fb0aca00340248735130a04042e8863681af053461540c38bf62802059c0e1037e0d5a057cbf510aa0f6418984ff0e5656da009c03f001a004c0f28a2480270bf452c803314b6259401f800d1ed20d940168a5d0382004c37b890111fe234468888150fd23ed4408894f1cb21444061829f106e4572031c0f3038900f601f8561001900ce01e80330b6900f60188033007e186c3d18352806700cc09d8dad00c600f409f818d01160cd418b81b1015e00641f740af827636b401e81b100c602bc2108525009a0514019813f031a3ca42948429001a022c0c084cf0ca60e1c19a85bb062e1ae498680d70c361d5c3a98c27058e24f405991571b92362c50740d781160f64090403d80c604ec76985d5070a00f432f841f211e018c09d8ed3070a175401e865f083e0c3c0a8403d82763b4c01e8aa9027636b401981f90092138c1664093805207c201ec0330c8e198c031830f0d72460401e81350a7e063419a808b1e521dec49f890307b20f2444687d280c704ec6d680330302024c769830f00c619241c582ab159e035c21f844300d21adc104816b0dc21c0c38287010a4a08943ae84d9047d035e294852102d60fea031c13b030200cc0498ed301ae03fc294843f00c601a207fc13b030200cc04980d71da60c3c96f853f01fe09b4034843f0a4103fe2ea865f083e148206bc13b030236b406b816b040e1dcc0fc40d782760604019809301ae107c29440d78276060401980930baa36b432f8191001a3b4c1bc87730391024e2678d290841018e39984cf083e53aa01ec06300ed00ce0c5803d070a0de4267830f0e6604ec0c08e97032209cc13680d70cb22a4c568848b092200cc03480930a4214fc07f814d023616a40cd81670a51046e006804d15ae1e9c3ab875305ea09543ce85090aa9035e08d80d708c9046e0c5813b03023a5c0c881f9007a133c0c5864f13a209b41b0843f00d210a413980d70126198c1c2830f0e6604ec0c08e97032200c43ba861b0ab6022c2d4813901fe01340cd81670a4a1d5c3a9811b22ae166c3aa8427127904e629f880681af062c327803d070a04ec0c08e970322003406b80310eea1a6c2ad85a9011652ac22882350ea9035e0c5813b03023a5c0c881f8807b04ec0c08e971da61cd460981390712065c244852124f23aa409d81811d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x33211fc513019a022c06b808f047e02442e28c73127a2054a8d839a847f1ddc066825b01c600240908aec80f7187c03d423d835208ee090887284730e441d38773016508d61d183a500a908c62ba80a880f707fc60d807b0c0d08ae2b080a8803708ac05481290116033409f82fd060e0c240488013016619d433980b1003603b406b8151185a15ec49e81b917ea435c13d422b8aea0bf404880b30cc62d6409f405580aa23cc345422588ee05d210fce2b16ae08ba09dc0d7045e04ec0b181e1073905561f08155185504a6094821e844305d4a86800c843f03b4107c20b01610836678809084170334004823d18e508260d381a30b4d07ee1db830f1dd904a62ed81fb100a04a2103c56100f907ee06680c30cca022a0f1c4f5213e078c35f888c83cb158c0f241f98cd619a40d3826502c60aea0f8c73f12322e745b1807c80b31cfc48d88770a22094c49287cd12322acc5e0834b043608e402c8b1b0ace107202cc34b04363fb402c400f8b8a003c9d141eb8b8a1b3c5a241cb812201f46b48a22839313d437b86fd039611640e4858b095a07962b3844c839713d437e82df051e3644239846d09564e24601858b0b0e159c01041c989ea16e42b1803c838b46ec00841c19232171c5ce8b1f0a3500b6393802c80030c0400041bf8e5214c201dc45b0075000e3338002836715242d4400d8aba00320d8c559001905160a2800c827b04f40064143828600320d7c493001906ae24a800c83431234006402d8e5200b202ec2ff00b906761f7800a82b716bc05940018002056a026c04d0165065e91e842e83231d946e640c78e8202a2011c023018d009e01384ee831b0094264418b8e7a02ca073c5cf01cd061e399861883032dac06b41758aae00320b9c55f001905bea7980c3019a022c6728b511621059e06190bd016104367b7810901223b8c1c984711a3224ec4a1885f0f9a04341b482470806028c141958a82ab0e4ca9240098012413a0a8c0090c5905360048b36827f0024190413b80120cf209cc009214d04d60048172826300240d54129801211aa092c00927890486004931c823f002493b411b8012313208cc0092531043600494a68203002469940ff8012529207ec009065903ee004836281c7002450d40d7801225e2067c0090f5d03360048a7c8187002454140bf80121eaa059c009151102c60048a50815f00242a340a98012297a048c009145d023e0048a04811b002439c408b801229d2044c00928c900a684d8029001a006c2b280290e25013679e804c80df0d1c07183d506a100c622f80311e31018e004862a80930024024405990ee094c56c85110472472202bc73f12362f042de85e505fa07840f488770786158c0dc404d9562260a024c565151100fe2de82fd152900c616086da805b17042e1806e803b116c158401b801200a47918a8880330024a9f401588524b8a009c3b70b45002e00a80098026015c1e6801910aa3c9c39d800b01da00a4006850900123dbc00d860d1029006e0a688b080331cec00580ed0026012402b83930052003400d8009050e159405f87a30276007415987150d720f3443690a30a12100c16f88611a1a04c47148f6f003200b44ff89510b7a21dc46d8602805b1cec00580ed0026015c014800d0012159405f80190f4604ec00e82b30e2a1ae41e68509029a00b47b78bf701ae359443b81c508c208c418c400b8026015c1e6801b0ca20124005801300ae0e4c4248de503c20f3442a80091ede0c9400f8155029a00c4618893b12861f34123803f00b2144c23f850b0b823d3a01fc0490026015c00d83931862250c3e68c65033a212442a80091ede3df4074832501761ddc016835b023e14fc01f83528017002c00d801300ae29cc2c78c31127a292c361910280170124009805707260f3401680091ede1cec0a68c3103ea24f449d894304623464424885f000a1f341068369017e100c0dd82db009a0164005800d0a12123a02ccc31127a0f348528501091d0136310801300ae0d6c203824c80930024359801300ae0f34016813b009228a4026808b03a6023c49e80cd17ea0bbc512404d801200b40098f6f027600a409280cd1ea628943d182d480930024016873b009203b4014800d144615840268a248093002400d8a2d1ba2288a016c0490059002e00d80130252002a024c029001a072400980570052003400d8009050e01242898f6f02761e8c00c801d0ee20acc1c8816f0e2a487c35c83cd1eaa053450a89550a1222b42de805910ee133407c88db043608742fb4049805a018c00c804880c7018c01640199912006202cc5bd07260f34321843d10a6069c5e2887704a6144423f4049805200342b280bf00121e8c3b686630026015c7b7801b16fe012450593c100b250ea024c3931eaa25545088a150a5a16f487e804910ee133421888611202214c46d84c108550136004801b145a13d4359813b005200342f485650d4e02fc0d487a317ee27d2019c45b0a1237b2018c3d31f31006e01880bf003602bc045804d012200240098057029a00cc047404d815e00b600480130151006e01885b480130024018801b0b690026004802d003600fc00685611c86291c2518f391acd006e2fd801b0012013405f803100320232026c01300ae002400d804d045602ac350814d1ed2116c3b28305079a) (ReplayFast.packedGroup 6 0x232448c8b4f12422ba448d8bc127fa179c5e185e30526451c67280a081bb343c47a86b2819304f40b685290a42037405740b78192033c00581230ee21db43318aa9029601fc0b581650a52419c2ad80ff01ae02c4061810907a63b8c0bf893f1282240c4648563016d03fe07f800a8247005c0c440c9819e002c30d8123019e186c005874112322d3c1da80cf0c360a342c180c8824702c4061808b019a05446c941039e5a288207fc73f05a22462064cda301fd01fe0b5816500ef14a4833800c8097419c93c865e805b05ac0b2816d0a51005e03b804b005a4e1c3a2892115d224641db8017079a040a00bc04b072201dc45480c9002e00b49c38745124a1f342028403076e01fc34d8919173a01f424d83bd034e068c4c193d51f0e0b7c17281231dae115c525412380fa1d1448c8b9d0b0a142448d8bc101be046c2149067030e0ca46368468820701f42c2895d147e0d0451a407f8e8a246c5e0807f1aba07d417c8123190d01fe3a289250f9a101449188c91242240c5d8807d0936161403f807d0a120c143c2407f8346257451f8a3d147628d412c81f903c500f65b18a54805b012c45480770192126c1de83b70722135401e8e0d019e01fc3a0891b1232249442f8b4f15662e743e68b7b0806260453c8a45060a044c1b485090ace2a54141802c80ff1a6c0d08175001a01fc0c98335094900f602583b709aa01dc064803d1d4e29e45228a81060a14248fb403d809622a400b807701be032424d83b7072214a483381750b061d0448c8b4f1856260404e8a44802f012c1db8017270e01dc1c888a9019200f40fa81470e8a248c5dd8bef124a1f34464807d0352102c1eb83cd146a300c2c381e4807b126ca83874512462eec5f789250f9a24845748403080a06a401e8103052e27e20fac3cd147d005e02583b709aa0e4403b801703ea13547534017802e012c45483b709aa0e4403b81a102ea160c5cb81f4802f012c1db84d5072201dc00b919f0555005e03b804b076e22a424d83910e82248c5dd8bef124a1f3448c8b4f1236217c26a801703eb467c504401798561df42ca837f080610140d38016835b16f402cc305079a01620b6c00d1fc206c2096c24b176e1dca07cc28f001501961518b588097046c02590890ee6198c03b80650e8a246c5e08919173a01f4214897316c6292a032c04b0ee6383434780ce8097012c0328773270e0efc03e807701f2037c08d874512322e74559866309721ac42c2850905362e546ca8b4908d103e6331874512462eec09680bb2a6e03e4091c429023503e63a289231192246c5e08ee50b0a2f4a07ac46711ed012e18787730cc60efc03b874512422ba407a804b03f6075c7b487c9235503d63a289231776246c5e08663025a02eca9b8f6925ce046a032c07700ca1dc43b980cf0cc603d45db842920ce03e409184d50e8224645a789b116f609b2091cd9f049903e68de8a7880cb1dc403280ce81eb14a407082a0819322a41db86a9088a0324091852880ef03e407a8e0d019e01dc06f80c3016201f42948429053e2d8a03bc0f901ea3834067807700fa04241e6813f011e06a406180b109ea05b41c8840510d621c442f88c9047505b6ac180e1025b02bc2924077876e0c3c5ac82112b061a740d680e102da02bc03b40f981ea18bc9c3868f01da04845ac8773027e04241c88151186207d449e893b128603e442a8bf510be1f341a58e3106d2101420181bb034e0a0c0968b2681eb03d40768013019a4e1c06186fb016103d61df809f841e022a033c21701c5019634f947d013e03d43b9806500ce0cdc78442ab9d4e2822151c77105432edc067429fa9ea22ca14dc3bd09310a6625f9182852f16f43628b44814329343bb8971019e1bc405040cb8c0a075c66a401f803e032a14ac58b045d07de1ea81f6848f24943e6824701350a3e5bd8777019e2fc4146c76d0ee20aac0ba81b115fa45fa144c1af02e90a1e0548a591cee1f2213fc1a10cbd09f609e821d1e06051210ec1ab0baa1962021c3e70db208740214279800a47ca138c1a12afd09be5ff800c84db160c0ba42698cb249ec0d0806884cb0154051824284c71c8c3be4261827a06c212ec1a102e907468a181d0849b04f4006424b819e1dc2122c4850171090e0a281b0847f187c6e280e28037022c30f80a30c021ccc2e880b88027006c00980ed019a171411ec03300f908ee2dc854f06d500ce0a88033016108d619d833f03fe03ea0c7c01301da054e115807c8027004c054801b01fa0332094c1450ee617440c7932e81fb05447cf40a38ba6382202ac5d1088617fa009c129019a006c11e80fd001231cc4a187cd128224ec42f893d10aa023c059808b0eee035c33181210026042465880e304b6024470c92310c86091c1c99207251a38a4051821b08060da431a876d019e1bc402a82e90162129c41e83df0402164c26940138eee0484059808b01ae198c009932b0122033c123928d0de2015424d9330825b02c406b90d70ac604b207ec23d01661ddc33180fd0252006c11e8153012212b406b86f1046a08ea0a9c4ad01661ddc0458663002604241e9876d019e08fc0a9815f211508fe37880d7047e0a5402a423f87a6035c378805519ba0a2492e423d82521ddc00d80cd01ae19d433987670af606e43fc823d047d08ee0d487770476)) (q (ReplayFast.packedGroup 6 0x43648c8b9d000233d45314105859621dc18180270a3a0c7c9e440fd819e03f454040ff924a1f3448d8bc101fd040e1d881d526fd03fe3388c7b163503f60008a6314f216fc4c084df0b22039207cc5bf01cb246c43b892115d224640df89530766052206cc35526a5033e0678d0e814f0ec405340d398e629c2067c001016e36ac03a95610ef216542c987410db2249411787cd019708dc16240b7aaaa36aa039cc9b00e5026606780991f2202dc00080a90ac2032c05b80990c5e033c0058e0d01a604241e9810c81a70264067861a819702dc04580cb000202a40618099019e002c2c185890b261654706809101a6042412e8261265e02640678e9481a716f41e98aa305fe0e4c49e893b127e205446888491a22217c48185050a0e20445eb83691fca0ae409d40cb816e030c361800a816f033c04c8f91001636ac00586c30016000473c80990e7e246c5e08bfb124a1f3448c8b4f019e29cc05b8ee30c3628fa05bc6d90dae16543bc82370551027e0c089588133026400580cf013e000405480cd01fa4cac09f409f8132002c000808b019a171400980c302a231cc3e3816f171e43fc49d81bb05ca02a428086ab0aee21dc0528026813350840054065876e019203fc303004e27842f3407399c20502025c3f5148900fe65880e2806710248268404802f0edc187806106720d5400b402d82421df200bcbeb01ca456a000c02d002e000401986b5007e173c34a80b1018601f404881510a12311c45788b3178a30d411c8d8b085218140eb86a30a5100fe019802d019a004c05880010d6a1bec0614033802e00b40198001007e3e4406780ed02120f4c048839317aa24f4424806d0c3e101c8134033800200fc7c880cf0b9e1a5401680ed002e024401982fd03fa038c30f85ff088a110201fc02d01da02c4016800904920332016c04b002e00b40e5807f0e7e24645ce809f0e7e246c5e28b3b124a1f3448c8b9d10be01f41288393007e01cc04c905a813f072c03e82ff04a102662c285091306415443b85c9068d01fe00b802d0396012c03e80010a261ad44ba8a3f03ea01fa025c001002e00b40e580990002005c01681cb01a64c9c1b281f10cc625845278a4d0e821f142e288f71236248427987e912062ba40de804b158502662e786950ee60e4499784450a5202ec065404b8cc62e1c31d814b22ba00be4178140805b036405b800100961a7c37880170a2600b46cf898114aa29148ca87110726089c30f80a30e7a416c02a8099123624844928bc510be094c57487cd18be00fc0eb90271502243400781eb040601c43fc827b1086027c0ee9166805b036405b800100961a7c00b85db0ee60e44710873f1236248449280f9178a217c57487cd14aa29148ca871118be38a4113861f005e075c813802d02da2a040348127001e07ac140836f040606d490b40f9816e03643a0891b124224645e28ae9169e2acc5ce8b3b0b1e3b8c51a90f521ae1b5c22940dd860205a206cc0b70002012c34f80d38ee64cbc22282fd005d02de05b80170e8a24645a786b303a502de00b87a9002e00cc8a387931465012e000800b019e3e44995804b07a62db407c404b947a28fc35e8d811786160c146403f825e0f42000c03f0002012c00b808b0b7a072c08482ff047901ce1e79106808316f40e486c709ea010414b8072813f069c3c6407f87261d042b1824680e708242b385b902c60a5202ec2fd0395012e0009327002e072c03e803f01ae02c404580c302a2142427a8b6308b616f435388af1aca158c5e086c70d8a204410440418cf2331a01fc001008200fc0258a4a807f005c000803f0395012e625807c807f01f4284803e808300042c2807c807b145c04740338c36033c347877301924cba000c017016e000401e8033146603b43888a4514f21d041c9891b01b201ca019c03d0002005c01980910116042417f83d30aa100ce05b80330d1e00f4000801702061d0448d8919178a2d3c5ce817b16f655cca8287792af603645b8403d8002005c01e8033146603b44c08711148a2a0453c8741072616fc55a891b223e2a5482d8bc1178a217c2d884290a1a317c2f181e10cde057402e403d800202dc00b92d50d1e1dcc1c88e2100fe0f046fd829d054e012c29485210176088405781ab022a045c06985d715961c1c12a806d1e3a042466a8a208067027c000874112322d3ca804001816e005c000868f0ee60e4499783bb019200f405880ed0122022c02080bb0a5210a45b185bd006622bc18f8b668083005c10684e7108900f606481b30e8224645ce803d0e8224645a780c916f605ec1e586b91d2e03fc26780dd0a4a14a40579067096a37fc139837d008202e427281c481bb3a5c06980dc81ff1754245865881bb02bc0e6909125be448c290819b20ce12d46ff827300820612064c1a1001a028613e81430669000600080b101da082c0454001802e1d0448d891917822f145ce80a1146626045408a7914aa16fc67080010b0a158c4a385091eda435c0528b3d04f606e41d2815d19e100060508a81002e28cc3a0891b178229e452a8ce1130224645ce8bc50a2603240968391265e126c67880bb0a4a14a40579067020a05d4000858321ae057482a85cc8143367c064812d265e126c1c880b7248e005c3b280dd0852419c0ba85831ed21d0449287cd1246) (ReplayFast.packedGroup 6 0x140c5428811005900fe0008f210e7e246c490891917622f045748b4f17f6009c9ca8b8322860164543402780023ec2011c001011200040118a6114b228944b287410096246c48c8bb100522e0c5a78a63228615e42bd81631c5605641ed841b17ce08ba011c0012796000403387411236008c03e80290a0615940438f5880471d0448d8bc51706019c01180010e8224645a7897d151a4abc715803e8047450c03290110046009a032c74112361ca439580648047170c2e0857d0045019e00085f880cb2f045af8b8309a221dc8a1857f00fd018609e8cf3014101765d8803480b316f4a1987630845009e3a1891b09a21cf448d8b8322862f042bf93d902820b2c54a8303004e33dc6e7404b800229841d3813080370a240d88143002100060008058802f058c0ea81f7045e207c1a5821303d90006000804b0d6a006a000c01b00fa158400b801b03961d0402e8919173a2acc03e92070002416c08985670b0a165c0e1905500f100060258001003601f400b81cb0bb61d0448d892112062ba402e8bc52022018452d83912111018652e890d1f6a1aeca3f8511037a39642b180c080bb005c02e801a8097012c02cc01b00fa0004115402d8e82246c2b68bc1005a2cf454a8303004e05e2025c017003600040e5807d0ac21d0448d8e77253d00b6394874112362f142b491db167a1704011c023018a0c9a00bc01b00fa0004115801b00fa1584000801b002e00b439f8919173a2acc4b2807d1306165c22f8433198228da016c01b00fa158401640378b8a0392016c01700361ad4000807d12ca296c52e87411242248c4818c3511921aec0e48a46802f006c03e8001005a00dc00d801700fa00042b08029063601f44b28a5d035a28da01bc037040e006a01bc0010036005c39e8919173a1ddc26f8b590cc60edcac18001003601f42c28c5913f6036c03081d7050d005e00b93870035005e00d807d0002005c016c56114b1005e00d807d0ac2000400d807d063605dc39e892115d2259452d85bf25da075c00b8059146d005e5ac800114b638bc00b95688037006c000822b003600041358d9f0037006c01680990002012c01b8065012203b40848067131d01960008099003600b4025803700ca01b4033c61f1e1901967b784d501321bc4522874112322d3c5598ab9240e010e6158741124a1f3403340378b9e1a3c70680e71daa0684a3e402d806e022c00080a901da006c3178121005a024417e8043009604241c9877f02aa24f449d89431092217c3e685bd1a6e3fc49158e3112a63af2025c09900361a3c064801b295a0262021c037005a024417e81210116000405480ed01ae006c04c86f10b06164c2ca85bd009604245f2839300862184436893d06d2100c55182bd05060adc171404b8d1e02840d8402d806e0484076809900361a3c0168109009606843b9839100ca1dfc137893a80cb160c12e404b8d1e51f2021c855102a0fcc24e403f8b7a1d0448c8b4f12422ba448d8bc10ec601cc10182a901ba07a43da4037803618bc04c86f100021d9401b898114c629e43a08919124a2acc3e685bd007e13545228237093a32c410d804b026615cc021404b834e0e5c2024043831a1174467403f930218bc3788765005a28cc17e874112362f045e293130aee16f44a98435095a117201bc00100ca00dc26a803f1ede1d0448c8ab3169e246c04f8c271c562d5c021804b10ee0fcc1a540738b7a1d0448c8b4f1236449c2688a9505e208ba033c5930b2a01c442185b3006500de00d80990e8224645a783d90d1e1df43bf86b90b06087401b824280cb1cf448c8b4f1856026400d868f0b060974a3e404b8c162de47094043947625743a08919124a010c5a787cd0196087a01fc0c712322d3c6188a36805b1a3c5ac401b80960004054856100960264032869f0bb60484016893d1276212442a885f00ce042409f803f012201b41c98d0d19460c8c192812701d2075c05d801a807f012c06680ed000202a4016893d00ce04fc08480650132344411f89430f9a215449d81210d3e00fc378822703fe306c00485bb0e6621dc053824f18d9019e032809900960334076802d127a344411f8855109202b404886cb00ce1a7c05b402d809603b4004802c8097012c3a08919169e01cc96b8a8080e7012c0008b7304d5012e0258dd91501012e2e2807300ca02645b989810e82012c51980cf02662912067c74112322acc17e920712422ba448d8bc51302033c50f8ab91f4e234c1eb86cf0551033e34f861f016f028c0948773072234dc0b68fac80970264032869f009502b604c80650d3e2d62025cb59009501ce00080b714c5019603980010152158403980650002140405440a78e56035c04781a902ae481c019821b05e220fa032c07301da002409c8065012203b47a1802c80cb000403980ed031e033409c800901da00b449e893b102a1fa417d813f1d460edc12b838d027a0192039c73d123600040678a6314f22a044c08577014e28cc5e0807319c22d7c2df84d10209029e06780fd1502246c5e0800114c629e464d831b0aee2d7c48c85bf1302137c43b8cd7014a029c52280f904be068c07880ff0159029e0008a632216117c66b80a512322e7407b891b178229e464d831b0aee24943e6892115d220a44c080990eca0d940868a0901b2287c7a480a70691))) (q (q (ReplayFast.packedGroup 6 0x28ec4b6950500372d5439f891b1232249400d8b83169e1f348ef8fcd251a12b42a1401b87a650d200bc01b0e7e246c490891917822e0c5748b4f17f6005a00dc4d512ba006c39f94d90516246c4908919286a2ba45a791eb0451005e8a08016803703a44ae8a4514761bc403340198636001600c80010032072c03e8005003e029c03c82fd0036015a00fc093003300140058019000a030c2a080b080330014005803500321d0404f8bb1003e00b200cc005019e006201ac005054a2d54516402d800a4c040ac401f96aa34f40c1874112362e0c48c8b4f256e007a007c583001d007e873857b0d9208bc2bc816280373db40e0874280332d5403c40178af608b2002c005000200140e5802900fa1d042b2807d014214242e294fa801f1fa41128638800b006c002809901ae024400c80ec800b001406386f1001e176c002801b002e15d406780bc803700140448005018e1bc400780050bb6005c2ba86f1044e1d0448c8b4f255e033c02140178e8224943e68919169e246c5e28b83144a01fc4b28a9f0af6449c1d38047255e38ac2bc82010a861fd4041829303523122002c00f002e026406b809101da001400cc1df01c500160768099000a042400c80cd00260ebc6394019811a007a002c099000a0f4c49d8bd4802f003c3788019003601c451987430af615e4038891b17062a7c48c8ab312422ba45e28a1f074e26042ed8a5505fa025c040811303b2150c0f5801680370064036802d001e1cfc04d8919169e006c01a8c73014100d648c8b4f176230ac04f803512362e0c2bc8919169e248457485c50d9a3f3430882a5282a15ec6c782bf068500d601a8a2a803700e435c86e10ef6160c2c4801a805b010448e82768033003c04d8019146636ac35c803920fd00663a0891b178a2e0c007861f003201c400283a7153e29142b2866304ca028c02a81c7028a003426d835f06ce066406580b880330064011c0b701cd007e30f868d1826015426740198e82060402e4001800201f2007c00f0132024c00780a9001e026408f80ed0122022c0118513005a0d9400f8013019a002400c8a9f0a6a228c5869325126224ac0f08d11169e4bac24f8ce4803f026408f809101ae144c024893d1276250c424885517061f348a185790af607cc3fd8121041a336c00f40498de203b404c91271c5601248b18a9f0a6a24c449a81e91a221f349758201107a0ba40909208809303b404c80d70092160c2c4806b80c206c2024c6810d06449c035857b028100b60488099021200b436682788003000402440e9800244ba044c00101110136000804c8033000400c40e7800204da072c0010339037600082c881b700040ad40d980021692067c0010be5032e000848481930004a6940c7800245ea062c001287d021e00080868183000466c40bf8002351205ec001024902de00093e28167000484c40ad8002062a054c0010231029e000897c8143000453f409b800202fa04cc001016502160008a0680ff0004530407980022a12038c0011519015e0008a5280a7000453b404b80022872020c001148500b600085bd012202cc06b810905fe00141cf88db12761d8c97583e5040601c411787f9106e01040168769026a14d4498892b2236205442e9371029e546a016c57b0059010600080b3012204241cf80d70af600b43b481350a6a24c405e81e911a2065a016c6830481003e000800f14ee024c000800f14ee28a453c896d00ba1cfa008c73f1786246c2a68e80801f000400881cb00fa003c39f891b1242248c5e08903186a2ba44648bfb005a2a14408804114a500b60498010801f000400880290de216f40e5807d0e7e246c490892517822f1457487cd17f6159453f94fb19c21cac01683a5034e003c191840b03ce078402582e8805b000403e873f0b7a00a4a7d872b12362f0453f8ce112422ba448c80570cde06e41e181e10436396431887e480230004008873f12362f045fd8919169e24845748f21001616f43b18e2b09f22e0c0e840118002008c289873f12362f045c18bfb005a2a3451980050af615e414c8a450aca018400681b1035606bc267805300220d9c0cc851f0489014e000891b151a001452283a704e60e3c1e5809a805b000439f8919169e2484574891b17062f042de802d1462019471580518af608a2016c6f1005a01e439f8919169e248457492eb0b7a1d8c7158201107a08bc43d8203124a1f3448d8bc51782014402983a5034e42e40f38d2d16860c8c34380dd081e27a203cc73f12322d3c4908ae925d616f43b18e2b045e1fdc49287cd12362f145e0851300f20e8c0f493131812315418190df25a101e639f8919169e248457492eb0b7a1d8c715822f12362f049f28162805b1bc403c873f12362f1403381e7005901e639f891b170616f45e0806512322d3c4908ae9176208a41ee815880e71a4406440678e7e24645a7892115d24bac48d94330b7a2f045c18065124a1f34033808507ba50d4095803280cf16f43b192eb045201c41d588432b85019634187690522179202cc73f12322d3c11185710281012e1e18840807f0504075882f022100b60ae8cfa80470004011802d02a60462016c001004600b45128a5914c24e5452e402d800200b44b68a7714521cfc2b58bb1006a0b5a016c023007e01f40e5856b00021cfc48d8bc100fa) (ReplayFast.packedGroup 6 0x1c4003807f001a1d0c49188c912322d3c06c8bc71c5624943e6892115d2246c5e08053014e4bac100883d002a012c2bb857302824b444974015844e033c01940078006001c01380118e7e24645ce807d001a070c04240078006001c04380a100a6003400880d90e7a005407f892100962ba446986cf001a000c0428563014e005c1b2856702c602cc0fb919e802b000c00b800700220284006873f124a1f3411386f100a6029c1b280d90ac603fc2b380188023000c003807d003601c2003c0030e7e24645a7802900aa005c00e80148007024c001803b006200ec0168f690156000c006801700ea0d9428980110e8624b43e4891b124224642b7857107220ea40eb802517821fa45748b4f037202042f188830176007c50f8a091502076c9d283c3007e1e1400380a5021610ea01dc017005a3da40558003001a01d43a1891b12322d3c01d80fb008d00ee7b480ab14f229c47b3800f801e3392016c02d0e7a246c48c8923124a2f045a788c90f9a2fec00680dd001600ae0d48e2b01062f1c957802a80630134102402d805a031c016800300a100b600b80030aca005200fc59f0451005603a807300c2028c06a8977016d000e0498015044e007c0558f69005a1bc403d80030e7e22ec3e483ab0752246c48c857d01962f040db82671a0500b600f8f69015600541138741123624645e08b83169e2fec3b4803b0062057c133857d00ca1f240318a94803f007c00a802c803f005411386f1003e1d0448d8bc117f615ac018ca6300ce296200fc017002a012402180c6802b005403e801f044e00340278f690e82246c49089190ade15c45e08b8315d22e743b4803113fe29c40e7859707523f5c76b404f802a01f400f8227001a00a43a089211232240c5ce856f0ae2013c4ff8a73039e4ad434985971dad013e3a0891b178224645c185bd00fa00c62b8856f0bca019406581b70a12340a00ac01f0062005201dc0d314f100560068f69002a27fc28b8a78802b00340578014806300c400680e48063007c113801d0e82246c48c856f0ae22f045c18b4f17f61da496b83a914f206e42de8509103a0472001ca7314f2000c53840119ed229e45388f670021005639f891b002a148200fc00d006219f433f867713fe25b439e8921123224945748b4f15662e743e6803b00fa14240e78597046603cc3ca845f003e0c1c1848219068e0b7c0d2403b8cee1bc40834031815618bc006803b0eee01f40148a0312ea29cc34185bd0e7a142448d8921123221dc5748ab3173a165c0e7805f11f600c40798307061201bc0df403b8aca02ac113801d14e6408c4ba8066803b005c0068075017e01cc03080a300d20e2404b945a801b02b402e80a7001a00ec025400d803a0384006805d0e7e2484574804f00fe140c064801d00f2005c03a806b00da030405e8057013e02ec05080c501ea30da064c0c9015b017405640c980ba198c060804b014e00ee01d80568183007402e801700ea01ac03680e101a2181405e807f085202ec0648c36803b013c02e850900a616f400e805680f7298c0018a5a80c706dc065405d8aca013e006807d00161d0448c8b4f17bd00b62ba80c0801b003403e805d0a12161400b807500c600b402580290142171410b804f00ad006600c8102800b01ec00240e9846a0012073cc0d00090346068800481c3096c00240df861a001206ac5270009032e00c818c817f20c400240bd98da001205cd44d000902de0808004816700641d840a3a4ae001204fcf0f000902765d18004812f0384002409181be0012040c33f000901d6187800480db07fc002406b86aa0012031c00d005201f402e80a70142021c3a085091236248448c887707662ba45ce8309130605840a4405d812600360028dd91302295400b830f001a00b439f803b143d016e002830f0b9e07bc0be82dc80b3365c002402d800a0d540ff80d100590036006802280ab01c40678b7a809b15ac2b7896514222964a6c821500b100362b2804d001a0144063400d800a005c026830f000a018c06f809b02360234833873502ea003493c930503260d7c26b85d880a315d439e891b17822fec48c8b4f12422ba45088a591c565364028404d80aa01c402680cf1d4d01562b2804d809a01c400b80cf0e8224645a78c2b0efa160c03580b2809b089c02a8fa9009a0064055873d125a246c48c8bc115660eac1d4940b017e0f640b885bf0f9e4f940c6404d802e010c024c00500c20132021c0050e7a24645a7801700c20c3c02485271cea2e8c1e58ba707ee1df40b981950d72010a02ac00506aa005c18791930722495c03980ab1259010e32b81ab0c9e010c134404d84ea0a142eb92570d2209fa024c0050e7a246c5c180170722495c0398190808f001449689370f91010e06a8004808307cc4a5401f8e86246c48c887715662e7402d4017803e005c026807c805b4e44002401f8126005e00b801e803702cc6d54017805a005c4c08a4508262a1a00bc02d09aa005c2ed8b55147e25d400d4035800a1a342e7821d0c961cd2016c035005a3ea201ac005002e00b452284d5060a328455c8a0904b6287a016c4d50136005c2ed873f12322d3c3be86b900720dfc03a801a802f005c00fc04100e21cfc48c8b4f016e3b8a00bc017148a29e439f891b178216f49f283991302159404e4017802e)) (q (ReplayFast.packedGroup 4 0xf4001808b012201dc05880610415002e001800501da004c0048846800f000c0028007021203b42b283d30732022c058857902a22f5422d8c2309ee15ec49d8ccb0e561a0c020889e800f000c06b40058132000e002801100050016049800380461cfc48c8b4f000a000ca708003000a1cfc4908ae91206246c3f48b83002e0d944c08d2715022a1c3e1876915863a8c77992b302be4574250802e800700140058003000a1cfc48c8b4f0b121d52001c0050e7e24943e68923119224645a78003002e1d542c1800d002a35fc00340158b9e068434b827113ba05cc2418144801b003450189750055001e0518075013a0e1c09e9446800b1cfc49287cd12462eec48d8b5f000600340028513171a001c00a8a091502137c00c8036802b1cfc48c8b4f002a1cfc48c8ab3169e0f6495480f30efa183c0df401b811a016200cc00d002e01d40cf83d701de10141c880bb01d100560068c7314010016003873f12322d3c0028a6307b2533a002c73f12462eec001800d002e001407d80151412287c52a814d035201140eb810f0176037a00ac00d0e7e248c5dd8bef124a1f344648919169e2484574802b140237144f9400580da187c00280950d5e025c05c40078006005c073808d00b5000e001800700fe081c0018015019e036a00ac6f10006) (q (ReplayFast.packedGroup 3 0xc00480ed02421b0c1314001800200140498009000e000c07182e701da048436185dd11fa059a000c0030002198c2e7806d0c0a10a405880e1011e002c0018009000a06a427a867d0cfe03b409086c30efa24f44a089431b9223243e68475016a3e34453857b0041002e006807c8003001c00180010151002600380030185001e0028093000a159400180ed0012001c06680130b8a02c460b88db15d224fc0074007800e006c001800701da042400580e701c6004435c8b751545004600181090016001c04680348013000c07680070d72002404d8038800f001c006c5650009001e00380030111001e00180ed000e) (ReplayFast.packedGroup 0 0x140018231001200140018001019a356c05840018002001400180b10126))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465319 : (runProg 6 (evenMask 217) (s2465319,get4 s2465319 0) p2465319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465319 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z4027,Z889,Z889⟩,(R u32 (R Z1608 u28 28) 32),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4161,Z1057,Z1057⟩,(R Z1876 u5 5),Z2770⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3828,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 Z1225 57),(R u57 (R u43 Z2067 43) 57),Z2886⟩,⟨⟨(R u7 Z704 7),Z3937,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,(R u46 Z2354 46),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3496,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4049,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u65 Z1676 65),Z2688⟩,⟨⟨(R u1 Z377 1),Z3707,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1095 70),(R u46 (R u6 Z1914 6) 46),Z2791⟩,⟨⟨Z577,Z3862,Z577,Z577⟩,Z1286,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2909⟩,⟨⟨(R u48 Z746 48),Z3958,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1490,(R u43 Z2399 43),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3547,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z4087,Z987,Z987⟩,Z1725,(R Z2725 u61 61)⟩,⟨⟨Z431,Z3758,Z431,Z431⟩,(R u7 Z1129 7),(R u7 Z1965 7),Z2810⟩,⟨⟨Z619,Z3885,Z619,Z619⟩,(R Z1321 u122 122),(R (R (R Z2270 u100 100) u107 107) u112 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z814,Z3980,Z814,Z814⟩,(R Z1528 u96 96),(R u57 Z2496 57),Z3327⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3593,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4121,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 (R u43 Z1763 43) 51),(R Z2752 u125 125)⟩,⟨⟨Z466,Z3791,Z466,Z466⟩,(R u32 Z1174 32),(R u71 Z2003 71),Z2836⟩,⟨⟨(R u70 Z661 70),(R Z3915 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u91 91) u96 96),(R u48 (R u46 Z2330 46) 48),(R Z3102 u122 122)⟩,⟨⟨Z854,Z4006,Z854,Z854⟩,(R u27 Z1547 27),Z2560,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3441,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4031,Z896,Z896⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u51 Z2606 51)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3653,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),Z4165,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1883,Z2778⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3832,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 (R u43 Z2076 43) 57),Z2891⟩,⟨⟨(R u71 Z717 71),Z3942,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R u48 Z2385 48),Z3243⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3512,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4056,Z952,Z952⟩,Z1693,(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R u1 Z386 1),Z3713,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),(R u46 (R u6 Z1923 6) 46),Z2796⟩,⟨⟨Z583,Z3868,Z583,Z583⟩,(R Z1294 u58 58),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3966,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1496 32),(R (R Z2429 u107 107) u112 112),Z3301⟩⟩,⟨⟨⟨Z163,Z3566,Z163,Z163⟩,⟨Z997,(R Z4104 u100 100),Z997,Z997⟩,(R Z1742 u100 100),Z2730⟩,⟨⟨Z442,Z3762,Z442,Z442⟩,(R u71 Z1144 71),(R u7 Z1973 7),Z2814⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),Z2276,Z3084⟩,⟨⟨(R u65 Z828 65),Z3984,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1533 u96 96),(R u57 (R u51 Z2503 51) 57),Z3335⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3614,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4136,Z1035,Z1035⟩,Z1803,Z2756⟩,⟨⟨Z474,Z3805,Z474,Z474⟩,Z1186,Z2014,Z2847⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R u46 Z2334 46),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z863,Z4010,Z863,Z863⟩,(R u27 Z1553 27),(R Z2566 u58 58),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z902 51),Z4037,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1647 1),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3660,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1074 6),Z1890,Z2782⟩,⟨⟨Z562,Z3839,Z562,Z562⟩,(R u121 Z1251 121),(R u57 Z2083 57),Z2898⟩,⟨⟨(R u71 Z726 71),Z3946,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u48 (R u43 Z2389 43) 48),Z3254⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R Z972 u28 28),Z4061,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1701,Z2704⟩,⟨⟨(R u65 Z402 65),Z3719,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1113 7),(R u70 Z1938 70),Z2802⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,Z1301,(R u43 Z2185 43),(R u121 Z2938 121)⟩,⟨⟨Z792,Z3972,Z792,Z792⟩,Z1506,(R u48 (R u46 Z2437 46) 48),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3572,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,(R Z4110 u100 100),Z1001,Z1001⟩,Z1746,Z2738⟩,⟨⟨Z450,Z3778,Z450,Z450⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R u51 Z2819 51)⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u46 Z2283 46),Z3088⟩,⟨⟨(R u65 Z835 65),(R Z3992 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1537 32),(R u121 Z2522 121),Z3351⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3618,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,(R (R Z1823 u44 44) u52 52),Z2760⟩,⟨⟨(R u43 Z481 43),Z3816,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1202,Z2023,Z2859⟩,⟨⟨(R u7 Z688 7),Z3929,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),(R u46 Z2339 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z873,Z4014,Z873,Z873⟩,(R (R Z1582 u91 91) u96 96),Z2573,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z911 51),Z4044,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u1 Z1655 1),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z368,Z3668,Z368,Z368⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2786⟩,⟨⟨Z572,Z3858,Z572,Z572⟩,(R Z1263 u91 91),Z2126,Z2904⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1485 32),(R u43 Z2394 43),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3525,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z4081,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1710,(R Z2721 u61 61)⟩,⟨⟨(R Z417 u105 105),Z3735,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2806⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,(R Z1317 u122 122),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨(R u1 Z802 1),Z3976,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3578,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4116,Z1013,Z1013⟩,(R u51 Z1752 51),(R Z2747 u125 125)⟩,⟨⟨Z457,Z3784,Z457,Z457⟩,Z1158,(R u71 Z1994 71),(R u51 Z2824 51)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3907,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1417,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3098⟩,⟨⟨Z847,Z3998,Z847,Z847⟩,(R u32 (R u27 Z1541 27) 32),(R Z2537 u115 115),Z3357⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3623,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z4152,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1860,Z2765⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3823,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R Z1215 u96 96),Z2040,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3933,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R u48 (R u46 Z2343 46) 48),Z3231⟩,⟨⟨Z880,(R Z4020 u100 100),Z880,Z880⟩,(R u32 Z1589 32),Z2580,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z892,Z4028,Z892,Z892⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1879,Z2771⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3829,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u57 Z1226 57),(R u57 Z2070 57),Z2887⟩,⟨⟨(R u7 Z706 7),Z3938,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2382,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3508,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4051 u100 100),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u65 Z1682 65),Z2691⟩,⟨⟨(R u1 Z379 1),Z3708,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1097 70),(R u6 Z1915 6),Z2792⟩,⟨⟨Z578,Z3863,Z578,Z578⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2165 u105 105) u110 110),Z2910⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3961,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1492 32),(R u43 Z2401 43),Z3291⟩⟩,⟨⟨⟨Z141,Z3550,Z141,Z141⟩,⟨Z992,Z4088,Z992,Z992⟩,Z1727,(R Z2726 u61 61)⟩,⟨⟨Z433,Z3759,Z433,Z433⟩,(R u7 Z1130 7),(R u7 Z1967 7),(R u51 Z2811 51)⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,(R u27 Z1333 27),(R (R (R Z2271 u100 100) u107 107) u112 112),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z821 65),Z3981,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),(R u57 Z2497 57),Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1028 u5 5),Z4122,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R (R Z1796 u100 100) u107 107) u115 115),Z2753⟩,⟨⟨Z468,Z3792,Z468,Z468⟩,Z1176,(R u71 Z2004 71),Z2840⟩,⟨⟨(R u70 Z664 70),(R Z3916 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1426 u91 91) u96 96),(R u48 (R u46 Z2331 46) 48),(R Z3104 u122 122)⟩,⟨⟨Z856,Z4007,Z856,Z856⟩,Z1549,(R (R Z2562 u52 52) u58 58),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4032,Z897,Z897⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u51 Z2607 51)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3654,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4166,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1884,Z2779⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3833,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u57 (R u43 Z2078 43) 57),Z2892⟩,⟨⟨(R u71 Z720 71),Z3943,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R u48 Z2386 48),Z3244⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3514,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z4058,Z954,Z954⟩,Z1695,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z391,Z3715,Z391,Z391⟩,(R u70 Z1103 70),(R u6 Z1924 6),Z2797⟩,⟨⟨Z586,Z3873,Z586,Z586⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2169 u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3969,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1497 32),(R (R Z2430 u107 107) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨Z164,Z3568,Z164,Z164⟩,⟨Z998,(R Z4106 u100 100),Z998,Z998⟩,(R Z1743 u100 100),Z2732⟩,⟨⟨Z443,Z3763,Z443,Z443⟩,(R u71 Z1146 71),(R u7 Z1974 7),Z2815⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u46 Z2277 46),Z3085⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,(R u57 Z2505 57),Z3337⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3615,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4137,Z1037,Z1037⟩,Z1812,Z2757⟩,⟨⟨(R u27 Z477 27),Z3806,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1190,(R u48 Z2016 48),(R Z2855 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R u46 Z2335 46),Z3199⟩,⟨⟨Z866,Z4011,Z866,Z866⟩,Z1575,(R (R Z2567 u52 52) u58 58),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3477,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z903 27),Z4039,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1076 6),Z1892,Z2783⟩,⟨⟨Z563,Z3840,Z563,Z563⟩,(R u121 Z1252 121),Z2117,Z2900⟩,⟨⟨(R u71 Z727 71),Z3947,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),(R u48 Z2390 48),Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3521,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4062,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1704,Z2707⟩,⟨⟨(R u65 Z405 65),Z3721,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2803⟩,⟨⟨(R Z602 u5 5),Z3877,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u43 Z2188 43),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z795 1),Z3973,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,(R u48 (R u46 Z2439 46) 48),Z3317⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3574,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,(R Z4111 u100 100),Z1002,Z1002⟩,(R u43 Z1748 43),Z2739⟩,⟨⟨Z451,Z3780,Z451,Z451⟩,(R u71 Z1153 71),Z1979,Z2820⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3904,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R u27 Z1348 27) u59 59),(R Z2302 u61 61),Z3095⟩,⟨⟨(R u65 Z837 65),Z3993,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1538 32),(R u121 Z2523 121),Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3619,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z4149,Z1045,Z1045⟩,(R (R Z1824 u44 44) u52 52),Z2761⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3817,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R Z1210 u96 96),(R u48 Z2025 48),Z2863⟩,⟨⟨(R u7 Z691 7),Z3930,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1455,(R u48 (R u46 Z2340 46) 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z875,Z4015,Z875,Z875⟩,(R (R Z1583 u91 91) u96 96),Z2574,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4045,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u1 Z1656 1),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),Z1905,Z2787⟩,⟨⟨Z574,Z3859,Z574,Z574⟩,Z1269,(R u46 Z2135 46),Z2906⟩,⟨⟨Z735,(R Z3955 u100 100),Z735,Z735⟩,Z1486,(R u43 Z2395 43),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3528,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z4083,Z981,Z981⟩,Z1715,(R Z2722 u61 61)⟩,⟨⟨Z421,Z3745,Z421,Z421⟩,(R u7 Z1124 7),(R Z1952 u110 110),(R u51 Z2807 51)⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,(R Z1318 u122 122),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3052⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2488,Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3579,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,(R u51 (R u43 Z1754 43) 51),(R Z2748 u125 125)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,Z1163,(R u71 Z1999 71),Z2830⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R (R Z2326 u110 110) u125 125),(R Z3099 u122 122)⟩,⟨⟨Z849,Z4001,Z849,Z849⟩,(R u32 Z1543 32),Z2541,Z3372⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3625,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1869,Z2766⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3824,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1216,(R (R Z2059 u100 100) u112 112),(R Z2882 u52 52)⟩,⟨⟨(R u7 Z700 7),Z3934,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,(R u48 (R u46 Z2345 46) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,(R u32 Z1590 32),Z2583,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z4029,Z894,Z894⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2592 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4163,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1880,Z2776⟩,⟨⟨Z527,Z3830,Z527,Z527⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2072 57),Z2889⟩,⟨⟨Z709,Z3940,Z709,Z709⟩,Z1471,(R u48 (R u43 Z2383 43) 48),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3509,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4052,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1685 65),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨(R u1 Z382 1),Z3710,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1099 70),(R u46 (R u6 Z1920 6) 46),Z2793⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,(R (R Z1292 u28 28) u58 58),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2911⟩,⟨⟨(R u32 Z751 32),Z3962,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),Z2422,Z3292⟩⟩,⟨⟨⟨Z161,Z3563,Z161,Z161⟩,⟨Z993,Z4089,Z993,Z993⟩,Z1736,Z2727⟩,⟨⟨Z437,Z3760,Z437,Z437⟩,(R u71 Z1139 71),(R u7 Z1968 7),(R u51 Z2812 51)⟩,⟨⟨Z625,Z3896,Z625,Z625⟩,(R u27 Z1334 27),(R (R Z2272 u107 107) u112 112),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3982,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),(R u57 (R u51 Z2499 51) 57),Z3331⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4133,Z1032,Z1032⟩,(R (R (R Z1797 u100 100) u107 107) u115 115),Z2754⟩,⟨⟨Z469,Z3801,Z469,Z469⟩,(R u32 Z1178 32),Z2005,Z2841⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u48 (R u46 Z2332 46) 48),Z3158⟩,⟨⟨Z858,Z4008,Z858,Z858⟩,Z1550,(R (R Z2563 u52 52) u58 58),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4034,Z898,Z898⟩,Z1640,(R u51 Z2610 51)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3656,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4167,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1886,Z2780⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3835,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1235 57),(R u57 (R u43 Z2080 43) 57),Z2896⟩,⟨⟨(R u71 Z721 71),Z3944,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),(R u48 (R u43 Z2387 43) 48),Z3245⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3515,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4059,Z957,Z957⟩,Z1696,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R u65 Z396 65),Z3716,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R u46 (R u6 Z1925 6) 46),Z2800⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,Z1296,(R u43 Z2181 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3970,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1499,(R (R Z2431 u107 107) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3569,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z999,(R Z4108 u100 100),Z999,Z999⟩,Z1744,Z2733⟩,⟨⟨Z446,Z3775,Z446,Z446⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u51 Z2817 51)⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u46 Z2278 46),Z3086⟩,⟨⟨(R u65 Z832 65),Z3988,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u27 Z1535 27) 32),(R u57 Z2506 57),Z3339⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3616,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,(R (R Z1820 u44 44) u52 52),Z2758⟩,⟨⟨(R u43 Z478 43),Z3810,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1193,(R u48 Z2019 48),(R Z2857 u115 115)⟩,⟨⟨(R Z682 u110 110),Z3925,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1452 u61 61),(R u46 Z2336 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z868,Z4012,Z868,Z868⟩,Z1576,Z2568,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3479,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z905 51),Z4041,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1650 1),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1077 6),Z1895,Z2784⟩,⟨⟨Z568,Z3841,Z568,Z568⟩,(R u121 Z1260 121),(R u46 Z2122 46),Z2902⟩,⟨⟨(R u71 Z729 71),Z3948,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),(R u48 Z2392 48),Z3256⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3522,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4078 u100 100),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1705,Z2710⟩,⟨⟨(R u65 Z408 65),Z3722,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2804⟩,⟨⟨Z609,Z3879,Z609,Z609⟩,Z1307,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R u48 Z2444 48),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,(R Z4112 u100 100),Z1003,Z1003⟩,(R u51 Z1749 51),Z2742⟩,⟨⟨Z453,Z3782,Z453,Z453⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2821⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,Z2317,Z3096⟩,⟨⟨Z840,Z3994,Z840,Z840⟩,(R u32 (R u27 Z1539 27) 32),(R u121 Z2531 121),Z3353⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3620,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z4150,Z1048,Z1048⟩,(R (R Z1825 u44 44) u52 52),Z2762⟩,⟨⟨(R u27 Z486 27),Z3818,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1213 u96 96),(R u48 Z2028 48),Z2875⟩,⟨⟨(R u7 Z694 7),Z3931,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R u48 (R u46 Z2341 46) 48),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z876,Z4016,Z876,Z876⟩,(R Z1584 u96 96),Z2577,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4046,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1661,Z2684⟩,⟨⟨(R u1 Z373 1),Z3686,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2788⟩,⟨⟨Z575,Z3860,Z575,Z575⟩,Z1274,(R (R Z2141 u44 44) u58 58),Z2907⟩,⟨⟨Z739,(R Z3956 u100 100),Z739,Z739⟩,Z1487,Z2396,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3545,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z4085,Z984,Z984⟩,Z1716,Z2723⟩,⟨⟨Z424,Z3749,Z424,Z424⟩,(R u7 Z1126 7),Z1958,Z2808⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,(R Z1319 u122 122),(R (R u43 Z2196 43) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3978,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,(R u57 (R u51 Z2490 51) 57),Z3323⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3589,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4119,Z1022,Z1022⟩,(R u51 Z1758 51),(R Z2750 u125 125)⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u32 Z1168 32),(R u71 Z2000 71),Z2834⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3911,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3100 u122 122)⟩,⟨⟨Z850,Z4002,Z850,Z850⟩,(R u32 Z1544 32),Z2548,Z3373⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3629,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),Z4159,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1874 u5 5),Z2767⟩,⟨⟨Z501,Z3826,Z501,Z501⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2062 u100 100) u112 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3935,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u46 Z2346 46),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z884,Z4023,Z884,Z884⟩,(R u32 Z1595 32),Z2586,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z4030,Z895,Z895⟩,(R (R u32 Z1611 32) u64 64),(R Z2593 u122 122)⟩,⟨⟨Z315,Z3652,Z315,Z315⟩,⟨(R u6 Z1065 6),Z4164,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1881,Z2777⟩,⟨⟨Z528,Z3831,Z528,Z528⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2074 57),Z2890⟩,⟨⟨(R u71 Z714 71),Z3941,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u48 Z2384 48),Z3242⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3510,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4054,Z951,Z951⟩,(R Z1687 u105 105),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z383 1),Z3712,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),(R u6 Z1921 6),Z2794⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3965,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1494 32),Z2424,Z3295⟩⟩,⟨⟨⟨Z162,Z3564,Z162,Z162⟩,⟨Z995,(R Z4102 u100 100),Z995,Z995⟩,(R Z1741 u100 100),Z2729⟩,⟨⟨Z440,Z3761,Z440,Z440⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R u51 Z2813 51)⟩,⟨⟨(R Z627 u69 69),Z3897,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3083⟩,⟨⟨(R u65 Z826 65),Z3983,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1531 u96 96),(R u57 (R u51 Z2502 51) 57),Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4135,Z1034,Z1034⟩,Z1800,Z2755⟩,⟨⟨Z472,Z3803,Z472,Z472⟩,(R u32 Z1181 32),Z2011,Z2846⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,(R u48 (R u46 Z2333 46) 48),(R u46 Z3178 46)⟩,⟨⟨Z860,Z4009,Z860,Z860⟩,(R u27 Z1552 27),(R (R Z2565 u52 52) u58 58),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z900 27),(R Z4036 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1644 1),(R u51 Z2613 51)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3658,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1073 6),Z1889,Z2781⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3837,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1249 121),(R u57 Z2081 57),Z2897⟩,⟨⟨(R u71 Z723 71),Z3945,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),(R u48 (R u43 Z2388 43) 48),Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3517,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4060,Z963,Z963⟩,Z1699,Z2700⟩,⟨⟨(R u65 Z399 65),Z3718,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,(R u70 Z1935 70),Z2801⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,Z1298,(R u43 Z2183 43),(R u121 Z2936 121)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3971,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1500,(R (R Z2433 u107 107) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3570,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1000,(R Z4109 u100 100),Z1000,Z1000⟩,(R Z1745 u100 100),Z2736⟩,⟨⟨Z448,Z3776,Z448,Z448⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R u51 Z2818 51)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u46 Z2280 46),Z3087⟩,⟨⟨(R u65 Z834 65),(R Z3991 u100 100),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1536 32),(R u121 Z2519 121),Z3341⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3617,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4139,Z1041,Z1041⟩,(R Z1821 u44 44),Z2759⟩,⟨⟨(R u27 Z480 27),Z3811,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1196,(R u48 Z2022 48),(R Z2858 u115 115)⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,(R Z1453 u61 61),(R u46 Z2337 46),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z872,Z4013,Z872,Z872⟩,(R (R Z1581 u91 91) u96 96),Z2570,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4043,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u1 Z1653 1),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1079,(R Z1900 u69 69),Z2785⟩,⟨⟨Z569,Z3854,Z569,Z569⟩,(R u121 Z1261 121),(R u46 Z2124 46),Z2903⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),(R u43 Z2393 43),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z4079,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1707,Z2713⟩,⟨⟨(R u65 Z411 65),Z3724,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2805⟩,⟨⟨Z610,Z3880,Z610,Z610⟩,Z1312,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z800 1),Z3975,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,(R u48 (R u46 Z2450 46) 48),Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3577,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,(R u43 Z1751 43),Z2745⟩,⟨⟨Z454,Z3783,Z454,Z454⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u51 Z2823 51)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3097⟩,⟨⟨Z845,Z3997,Z845,Z845⟩,(R u32 (R u27 Z1540 27) 32),(R u121 Z2532 121),Z3355⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3621,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z4151,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1852,Z2764⟩,⟨⟨(R u43 Z487 43),Z3821,(R u43 Z487 43),(R u43 Z487 43)⟩,(R Z1214 u96 96),Z2034,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3932,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R u48 (R u46 Z2342 46) 48),Z3211⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,(R (R Z1585 u91 91) u96 96),Z2579,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z925,Z4047,Z925,Z925⟩,(R u65 Z1673 65),Z2686⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2790⟩,⟨⟨Z576,Z3861,Z576,Z576⟩,Z1277,Z2158,Z2908⟩,⟨⟨(R u32 Z745 32),Z3957,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,Z2398,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3546,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z4086,Z986,Z986⟩,Z1724,(R Z2724 u61 61)⟩,⟨⟨Z428,Z3756,Z428,Z428⟩,(R u7 Z1127 7),(R u7 Z1962 7),Z2809⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,(R Z1320 u122 122),Z2265,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3979,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,(R u57 Z2493 57),Z3325⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3591,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4120,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 (R u43 Z1760 43) 51),(R Z2751 u125 125)⟩,⟨⟨Z463,Z3789,Z463,Z463⟩,(R u32 Z1172 32),(R u71 Z2002 71),Z2835⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3912,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2328 u105 105) u125 125),(R Z3101 u122 122)⟩,⟨⟨Z852,Z4005,Z852,Z852⟩,(R u27 Z1546 27),Z2551,Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4160,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1875 u5 5),Z2768⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3827,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 Z1223 57),(R (R Z2063 u100 100) u112 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3936,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,(R u46 Z2348 46),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z886,Z4025,Z886,Z886⟩,(R u32 Z1601 32),(R Z2588 u122 122),Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465319 ok2465319)
