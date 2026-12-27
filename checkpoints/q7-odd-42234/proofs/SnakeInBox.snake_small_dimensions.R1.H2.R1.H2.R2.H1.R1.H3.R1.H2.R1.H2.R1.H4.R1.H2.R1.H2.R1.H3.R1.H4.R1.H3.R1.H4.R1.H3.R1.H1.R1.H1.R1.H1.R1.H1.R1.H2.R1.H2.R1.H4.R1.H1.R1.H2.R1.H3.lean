import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2464139 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 11611234469) (lf 186922681532436) (lf 3522835)) (node (node (lf 927837191354318982) (lf 136354743648356) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163456660) (lf 196819158614054) (lf 3408193)) (node (lf 4093911069) (lf 68723570810909) (lf 9298240007367613317292) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 12027628456416746422278) (lf 208915598770236) (lf 16107217008))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 16913244316) (lf 3244315)) (node (lf 1220629) (lf 3825541145) (lf 13355938164705535279146) (lf 3260747)) (node (lf 6375612447) (lf 8523341883) (lf 8523735119) (lf 3408249)) (node (lf 783718705347707014) (lf 129206509478091) (lf 1720444884026638398) (lf 12080701492))) (node (node (node (lf 237585) (lf 12482838586) (lf 237585) (lf 237585)) (lf 3288719401) (lf 193520355377184) (lf 3424553)) (node (lf 1237015) (lf 1531963) (lf 68726792478797) (lf 3211615)) (node (lf 2214846489) (lf 4228358177) (lf 1657386792662171696) (lf 3383707)) (node (lf 128105521160357) (lf 14832738501) (lf 141304157634800) (lf 16644104312))) (node (node (node (lf 1679533) (lf 17046683720) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 59930162274341) (lf 3375413)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 132507057873101) (lf 3359079)) (node (lf 3422904355) (lf 6644392003) (lf 2039929) (lf 11275378728)) (node (lf 102816082649251) (lf 16040714443) (lf 3178761) (lf 1187924)))) (node (node (node (node (lf 1335429) (lf 10201284632) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 1777815) (lf 3277077)) (node (node (lf 401425) (lf 136355146301546) (lf 401425) (lf 401425)) (lf 12752191654) (lf 132506789388457) (lf 3547567)) (node (lf 12684861595) (lf 139100906021045) (lf 62129856929871) (lf 3457393)) (node (lf 125906229436579) (lf 44535120437257) (lf 141304224653501) (lf 16912523388))) (node (node (node (lf 581639) (lf 138549740404776) (lf 581639) (lf 581639)) (lf 12819243183) (lf 6376087583) (lf 3522845)) (node (lf 46731190509587) (lf 11511308765289616048152) (lf 130857723322538) (lf 3211601)) (node (lf 6375596055) (lf 69823216705567) (lf 140203907735759) (lf 3506553)) (node (lf 26940786663433) (lf 5167996997) (lf 140754603065566) (lf 1105992))) (node (node (node (lf 368669) (lf 128655343566906) (lf 368669) (lf 368669)) (lf 7583703085) (lf 7181475939) (lf 3195179)) (node (lf 1253527) (lf 34638576115739) (lf 62129722662957) (lf 3408225)) (node (lf 270365) (lf 4094042145) (lf 132507192107241) (lf 3506559)) (node (lf 8560118009301034123400) (lf 5436465227) (lf 3219847) (lf 17046757502))) (node (node (node (lf 647185) (lf 16107044948) (lf 647185) (lf 647185)) (lf 33538661834773) (lf 13134568224772871192612) (lf 3506485)) (node (lf 50031738740763) (lf 4094124077) (lf 130307900350637) (lf 3506535)) (node (lf 11476967587) (lf 46734412128323) (lf 25233924152) (lf 12483338298)) (node (lf 837765199746654370) (lf 5436465229) (lf 3178765) (lf 15302008932)))) (node (node (node (node (lf 73733) (lf 136349643374616) (lf 73733) (lf 73733)) (lf 1433647) (lf 16711884953) (lf 3277079)) (node (node (lf 1450129) (lf 138554572243056) (lf 1450129) (lf 1450129)) (lf 12752044182) (lf 136355080077480) (lf 3342663)) (node (lf 14832378013) (lf 139100905971869) (lf 7584210991) (lf 3359091)) (node (lf 8412490009117514285188) (lf 1477224663142137864) (lf 140754468700348) (lf 1187847))) (node (node (node (lf 1630343) (lf 12080283700) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 69825364451359) (lf 3227941)) (node (lf 46732801155093) (lf 12416524441) (lf 1941613) (lf 3424597)) (node (lf 12819095707) (lf 17114325179) (lf 1080995317913600174) (lf 3375485)) (node (lf 10920724715757726105608) (lf 7315497029) (lf 141304359002361) (lf 1106010))) (node (node (node (lf 1286289) (lf 139650460008506) (lf 1286289) (lf 1286289)) (lf 797232803100295312) (lf 811075) (lf 3391789)) (node (lf 84626873552489231146975240) (lf 11584834534455804051482) (lf 68726792429613) (lf 3514795)) (node (lf 88521156264080) (lf 1441185969646010400) (lf 9445818464107210014928) (lf 1089543)) (node (lf 58827831877675) (lf 6375989323) (lf 3326211) (lf 11275477032))) (node (node (node (lf 1433745) (lf 15301640282) (lf 1433745) (lf 1433745)) (lf 11363446580124630417428) (lf 129757943210148) (lf 3391803)) (node (lf 10404369013426501156891) (lf 33539064504349) (lf 132507057823949) (lf 3441003)) (node (lf 29139809902627) (lf 55530505183301) (lf 141303956054201) (lf 1089620)) (node (lf 7315234859) (lf 5436448841) (lf 3293453) (lf 16107315312)))) (node (node (node (node (lf 1122437) (lf 102265856147496) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 1558297154224209946) (lf 3490073)) (node (node (lf 3422724115) (lf 139654889193596) (lf 3422724115) (lf 3422724115)) (lf 8120639541) (lf 61030076801099) (lf 3490121)) (node (lf 8117414157133615939732) (lf 1135011022429847708) (lf 7449960527) (lf 3506547)) (node (lf 10846892702916925472774) (lf 58829979639883) (lf 210015244632158) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 131953475846196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715651750) (lf 139652943691934) (lf 3309863)) (node (lf 99516339658901) (lf 136901614280873) (lf 62129722712109) (lf 3359067)) (node (lf 14966841503) (lf 17114325151) (lf 62129856946225) (lf 3473789)) (node (lf 128104447402149) (lf 15906480331) (lf 1157564759124410608) (lf 15704580202))) (node (node (node (lf 1417349) (lf 15704342600) (lf 1417349) (lf 1417349)) (lf 3557187603) (lf 1876069) (lf 3211569)) (node (lf 10330428900450345582600) (lf 105016045559979) (lf 110016824868412175078228012) (lf 3424613)) (node (lf 3422855203) (lf 4765294659) (lf 9445818464106941382832) (lf 1187973)) (node (lf 10994520702001000833058) (lf 14027448523) (lf 3482023) (lf 12483436602))) (node (node (node (lf 1695879) (lf 16912449626) (lf 1695879) (lf 1695879)) (lf 103366442524836) (lf 6644359207) (lf 3277119)) (node (lf 12483543195) (lf 4094074909) (lf 139104127590605) (lf 3178861)) (node (lf 29140078370853) (lf 97926681079912863791333380) (lf 140754200232120) (lf 15301910628)) (node (lf 4094009381) (lf 101553901283135817486237712) (lf 3244303) (lf 16912621692))))) (node (node (node (node (node (lf 548883) (lf 102264782405656) (lf 548883) (lf 548883)) (lf 12684992683) (lf 186922681532436) (lf 3178773)) (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 12819308711) (lf 196819963920422) (lf 3440961)) (node (lf 4093878293) (lf 95509714816837451367415836) (lf 1957999) (lf 3375473)) (node (lf 88255274378863047984037892) (lf 13826056326) (lf 25502392380) (lf 16643981317))) (node (node (node (lf 73735) (lf 128654135607336) (lf 73735) (lf 73735)) (lf 7449468967) (lf 1826911) (lf 3277083)) (node (lf 15944596496403) (lf 8120639529) (lf 13355929156955920744490) (lf 3342667)) (node (lf 2080595991) (lf 8523341871) (lf 8523735087) (lf 3424633)) (node (lf 1384489) (lf 13826097355) (lf 141304358887647) (lf 12482723847))) (node (node (node (lf 368657) (lf 12482936890) (lf 368657) (lf 368657)) (lf 7583703087) (lf 193520355377184) (lf 3457321)) (node (lf 1252017190694215686) (lf 34638710399027) (lf 68726792478765) (lf 3318163)) (node (lf 270367) (lf 4228325409) (lf 13577312605488510795824) (lf 3408255)) (node (lf 128104447385737) (lf 15906480325) (lf 3162371) (lf 16912449543))) (node (node (node (lf 918828892453732484) (lf 737364) (lf 918828892453732484) (lf 918828892453732484)) (lf 31339638579237) (lf 1603340847750594628) (lf 3391797)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 132507057873069) (lf 3408231)) (node (lf 6644129827) (lf 1613893) (lf 3080313) (lf 12080021509)) (node (lf 129204361715875) (lf 16040714439) (lf 3211529) (lf 737297)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 14967054487) (lf 3326229)) (node (node (lf 663569) (lf 138554169589866) (lf 663569) (lf 663569)) (lf 12752191638) (lf 136904835899561) (lf 3178821)) (node (lf 14832345243) (lf 139100906021037) (lf 62129856929839) (lf 3482023)) (node (lf 125906229469349) (lf 1477224663142154308) (lf 141304224522429) (lf 17046683653))) (node (node (node (lf 1122439) (lf 139649252048936) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 8523604047) (lf 3359011)) (node (lf 46732801122323) (lf 12416622761) (lf 1071986469458493610) (lf 3342673)) (node (lf 6375858207) (lf 11732696719070832476190) (lf 140203907735727) (lf 3539321)) (node (lf 26940786647049) (lf 7315497035) (lf 140754603065534) (lf 688135))) (node (node (node (lf 630813) (lf 131953878499386) (lf 630813) (lf 630813)) (lf 7583703081) (lf 6778806339) (lf 3244331)) (node (lf 1302679) (lf 34638576050203) (lf 68727060930637) (lf 3440993)) (node (lf 270361) (lf 3825606689) (lf 141303419363565) (lf 3539327)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 3227907) (lf 10200743953))) (node (node (node (lf 647199) (lf 16643981396) (lf 647199) (lf 647199)) (lf 29140480991253) (lf 1603340847750348836) (lf 3522869)) (node (lf 50031738707987) (lf 4094124061) (lf 139104127639757) (lf 3539303)) (node (lf 11476983971) (lf 55530505150531) (lf 25233924152) (lf 589829)) (node (lf 1053937981860438178) (lf 62127843434573) (lf 3195149) (lf 15704342545)))) (node (node (node (node (lf 172037) (lf 138548666662936) (lf 172037) (lf 172037)) (lf 3288719403) (lf 52232909840411) (lf 3408153)) (node (node (lf 1712273) (lf 139654083887216) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 136355549880488) (lf 3408201)) (node (lf 12684861589) (lf 851282596235411612) (lf 69826572574799) (lf 3391859)) (node (lf 1368103) (lf 1663051) (lf 139104060407996) (lf 1105937))) (node (node (node (lf 1122313) (lf 12080332852) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 12913288357382577569822) (lf 3162407)) (node (lf 46732801187861) (lf 16711622825) (lf 62129722712165) (lf 3473749)) (node (lf 14966579355) (lf 140200551866543) (lf 1144046262788145326) (lf 3391869)) (node (lf 10920724719606218145800) (lf 12249124497688531386436) (lf 141304359002353) (lf 15301640199))) (node (node (node (lf 1417361) (lf 688200) (lf 1417361) (lf 1417361)) (lf 1080961229026328720) (lf 811043) (lf 3457325)) (node (lf 10330428900450345598996) (lf 11584834534455803985946) (lf 110016824881924623630630956) (lf 3539297)) (node (lf 1335331) (lf 1441185969645944864) (lf 9445818464107210014896) (lf 1106053)) (node (lf 58827026554915) (lf 7449731147) (lf 3350935) (lf 12080021521))) (node (node (node (lf 1695889) (lf 15704342618) (lf 1695889) (lf 1695889)) (lf 11363464594523139899412) (lf 127558718357668) (lf 3440955)) (node (lf 10404369013426501148690) (lf 68723570860085) (lf 132507057823917) (lf 3457387)) (node (lf 55528088969251) (lf 55531042054213) (lf 136904835801273) (lf 737285)) (node (lf 3288703013) (lf 62127843418185) (lf 3326221) (lf 16643981329)))) (node (node (node (node (lf 1220741) (lf 11274879016) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 190221619118106) (lf 3522841)) (node (lf 3422740499) (lf 31339638497305) (lf 61030076801067) (lf 3162443)) (node (lf 1302559) (lf 1564735) (lf 7449960495) (lf 3539315)) (node (lf 11342766243) (lf 58829979607107) (lf 210015244632126) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 136351522422836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 6376005665) (lf 3326247)) (node (lf 85772108734596) (lf 136901614280857) (lf 68726792478821) (lf 3391835)) (node (lf 8191210140627843104918) (lf 1144019321196232862) (lf 62129856716849) (lf 3506557)) (node (lf 128105521160359) (lf 14027432133) (lf 141304291885304) (lf 16107044871))) (node (node (node (lf 1679493) (lf 16107044936) (lf 1679493) (lf 1679493)) (lf 3959840803) (lf 59930162520133) (lf 3309873)) (node (lf 119307280490633) (lf 103916399583387) (lf 110016824881924623227781164) (lf 3457381)) (node (lf 6644080675) (lf 5033730115) (lf 9445818463007429755056) (lf 10200743941)) (node (lf 10994736874783114616866) (lf 14966989007) (lf 3514795) (lf 589841))) (node (node (node (lf 1433759) (lf 17046683738) (lf 1433759) (lf 1433759)) (lf 103366442524820) (lf 7449665575) (lf 3309887)) (node (lf 1286173) (lf 8389107765) (lf 139104127590573) (lf 3195245)) (node (lf 55528357437477) (lf 13691822212) (lf 136904768684216) (lf 15704342533)) (node (lf 7315234853) (lf 114912791199888) (lf 3260687) (lf 17046683665))))) (node (node (node (node (node (lf 548899) (lf 10201137176) (lf 548899) (lf 548899)) (lf 15906218155) (lf 186922681532436) (lf 3195157)) (node (node (lf 139273) (lf 139653278580836) (lf 139273) (lf 139273)) (lf 12416508055) (lf 1612349146315407398) (lf 3473729)) (node (lf 10478020867438799962132) (lf 103916399665325) (lf 7584211051) (lf 3408241)) (node (lf 99517145063587) (lf 44535120453701) (lf 208915598770236) (lf 16644087928))) (node (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (lf 7449600047) (lf 6376087631) (lf 3440925)) (node (lf 29138736029715) (lf 8120639513) (lf 13355938164155175485482) (lf 3440973)) (node (lf 4228112411) (lf 8523341855) (lf 140203907735787) (lf 3449251)) (node (lf 26940786663461) (lf 1679437) (lf 141304358887615) (lf 12483354682))) (node (node (node (lf 630801) (lf 12482986042) (lf 630801) (lf 630801)) (lf 3288703017) (lf 23622975520) (lf 3506473)) (node (lf 1252017190627065862) (lf 34638710399019) (lf 68727060930661) (lf 3342687)) (node (lf 2214830105) (lf 4228259873) (lf 1657386792661942320) (lf 3441023)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 3187075) (lf 16912539772))) (node (node (node (lf 253969) (lf 15301640276) (lf 253969) (lf 253969)) (lf 31339638579221) (lf 1603340847750594596) (lf 3424565)) (node (lf 1269787) (lf 1548349) (lf 139104127639781) (lf 3424615)) (node (lf 87650737709102135901454371) (lf 46734143692867) (lf 25233924152) (lf 12080685108)) (node (lf 129205167055019) (lf 16040845519) (lf 3227913) (lf 1187930)))) (node (node (node (node (lf 10872733828) (lf 128653061865496) (lf 10872733828) (lf 10872733828)) (lf 15906218149) (lf 1826967) (lf 3211543)) (node (node (lf 1187977) (lf 139653681234026) (lf 1187977) (lf 1187977)) (lf 12349390998) (lf 136905372803241) (lf 3342661)) (node (lf 10805813397) (lf 139100906021021) (lf 8523751535) (lf 3506545)) (node (lf 125906229502117) (lf 1477220814650114056) (lf 140754468831452) (lf 17046741118))) (node (node (node (lf 1237127) (lf 102266661453876) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 8523603999) (lf 3178789)) (node (lf 29139004497941) (lf 12416622745) (lf 129758144315562) (lf 3375445)) (node (lf 12819112095) (lf 12819325103) (lf 140203773485263) (lf 3187075)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 140754602934462) (lf 1106004))) (node (node (node (lf 630829) (lf 136351925076026) (lf 630829) (lf 630829)) (lf 91882494582086001678942224) (lf 6778806307) (lf 3260715)) (node (lf 1253401) (lf 32439015923739) (lf 68727060930605) (lf 3473761)) (node (lf 88521290514576) (lf 11806195463340117327904) (lf 141303419363561) (lf 57349)) (node (lf 1400875) (lf 7449747535) (lf 3260675) (lf 10201735192))) (node (node (node (lf 9961593105864873607174) (lf 16912449620) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363464596172608782372) (lf 130307766132901) (lf 3326265)) (node (lf 10404224882845128286226) (lf 8389107771) (lf 139104127639725) (lf 3359083)) (node (lf 93469629776035) (lf 55531042021443) (lf 141303956185305) (lf 1089608)) (node (lf 3288703019) (lf 5436465225) (lf 3244301) (lf 15704662122)))) (node (node (node (node (lf 303109) (lf 139648178307096) (lf 303109) (lf 303109)) (lf 3288719399) (lf 190221820584010) (lf 3424537)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 3825639465) (lf 1925227) (lf 3424585)) (node (lf 14832345237) (lf 1135011022429913260) (lf 69826572574767) (lf 3424627)) (node (lf 2751782947) (lf 58829979623499) (lf 2089087) (lf 1187975))) (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 17114587343) (lf 3211559)) (node (lf 83417800140907063963435012) (lf 16711622809) (lf 68727060930667) (lf 3490133)) (node (lf 12819095703) (lf 140200551866527) (lf 1974385) (lf 3416479)) (node (lf 10920724719606218129416) (lf 13758980293) (lf 141304358969585) (lf 15301927012))) (node (node (node (lf 1679505) (lf 737352) (lf 1679505) (lf 1679505)) (lf 3959857203) (lf 7181459523) (lf 3522861)) (node (lf 10330428896601853558792) (lf 11584825526706189451290) (lf 110016382146554406048989228) (lf 3375461)) (node (lf 2617548835) (lf 1441185969377509408) (lf 8892402629997261095088) (lf 1187845)) (node (lf 58827831894059) (lf 6375989319) (lf 3416479) (lf 12080783412))) (node (node (node (lf 1302663) (lf 16107044954) (lf 1302663) (lf 1302663)) (lf 11363464596172608667668) (lf 129757741613220) (lf 3178813)) (node (lf 10604478619) (lf 68723570860061) (lf 139104396091597) (lf 3506539)) (node (lf 29140078338083) (lf 55531042086981) (lf 140754200363224) (lf 1089626)) (node (lf 4094042157) (lf 7583965261) (lf 3162383) (lf 16644186232)))) (node (node (node (node (lf 1351813) (lf 11274977320) (lf 1351813) (lf 1351813)) (lf 4228243499) (lf 16913244364) (lf 3162395)) (node (lf 3422773267) (lf 66524279119913) (lf 13355938164705535475786) (lf 3195211)) (node (lf 2214846491) (lf 4228341807) (lf 69826438324303) (lf 3252619)) (node (lf 11745435815) (lf 12175256455500821782594) (lf 210015244501054) (lf 11275395112))) (node (node (node (lf 684626317392527492) (lf 138550545711156) (lf 684626317392527492) (lf 684626317392527492)) (lf 26941189365801) (lf 23623090256) (lf 3375401)) (node (lf 98966248267908) (lf 136901614182553) (lf 59930565189709) (lf 3440987)) (node (lf 1318945) (lf 4228358201) (lf 62129722499121) (lf 3539325)) (node (lf 128104447402121) (lf 14832771277) (lf 141304291885296) (lf 16107233392))) (node (node (node (lf 1417373) (lf 16643981384) (lf 1417373) (lf 1417373)) (lf 3959840787) (lf 59930162520101) (lf 3162419)) (node (lf 6789122479188201341064) (lf 104466222637226) (lf 132507057873125) (lf 3506533)) (node (lf 2886000675) (lf 6644342851) (lf 811059) (lf 10201636888)) (node (lf 10994736881380318609451) (lf 16040730831) (lf 3547567) (lf 1187912))) (node (node (node (lf 1695903) (lf 128658162139236) (lf 1695903) (lf 1695903)) (lf 101167217803412) (lf 196819964149830) (lf 3350935)) (node (lf 1946378261) (lf 8389107757) (lf 8855504637150434525356) (lf 3309933)) (node (lf 55528894308389) (lf 4899528771) (lf 2072701) (lf 15704563818)) (node (lf 7315365933) (lf 22817710148) (lf 3293455) (lf 17046839422))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201235480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 1827033) (lf 3227925)) (node (node (lf 270353) (lf 131957099724906) (lf 270353) (lf 270353)) (lf 12819161239) (lf 136905372803301) (lf 3522881)) (node (lf 10537361557) (lf 103916399665309) (lf 69826572574827) (lf 3441009)) (node (lf 125905424130211) (lf 40136939708425) (lf 141304224653533) (lf 16912449541))) (node (node (node (lf 319495) (lf 136350717116456) (lf 319495) (lf 319495)) (lf 11879702695) (lf 8523604059) (lf 3490077)) (node (lf 46730922074131) (lf 66524279021593) (lf 130857723322570) (lf 3178833)) (node (lf 6375596059) (lf 69823216705583) (lf 132507192090831) (lf 3473785)) (node (lf 31339370061863) (lf 5436448843) (lf 141304358756543) (lf 589831))) (node (node (node (lf 368645) (lf 125356808634426) (lf 368645) (lf 368645)) (lf 62125695672361) (lf 827491) (lf 3522857)) (node (lf 10671562903) (lf 33539064487963) (lf 62129722662989) (lf 3375457)) (node (lf 2214830105) (lf 4094107681) (lf 1657386792527724592) (lf 3473791)) (node (lf 8560118005452542083208) (lf 1695823) (lf 3195139) (lf 17046683655))) (node (node (node (lf 385041) (lf 15704342612) (lf 385041) (lf 385041)) (lf 33538661834789) (lf 1603336999258325028) (lf 3473717)) (node (lf 50031738724379) (lf 4094124085) (lf 130307900350669) (lf 3457383)) (node (lf 11208532131) (lf 55530236715075) (lf 25233924152) (lf 12482723845)) (node (lf 129205167022243) (lf 1712209) (lf 3326217) (lf 15301640209)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 122060287819926) (lf 3227927)) (node (node (lf 1319057) (lf 136355548954736) (lf 1319057) (lf 1319057)) (lf 104465954029718) (lf 131957033566376) (lf 3162439)) (node (lf 12684894365) (lf 139100905971885) (lf 7584211023) (lf 3539313)) (node (lf 6641602578041397330052) (lf 1477224663142154248) (lf 140754468831420) (lf 139271))) (node (node (node (lf 1368199) (lf 12080185396) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 69825364451407) (lf 3195173)) (node (lf 46731190542357) (lf 16711622837) (lf 130857655943338) (lf 3391829)) (node (lf 10671579287) (lf 12819325087) (lf 140203773485231) (lf 3219847)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 140203706269886) (lf 737287))) (node (node (node (lf 9887797121271134814212) (lf 138550948364346) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849705) (lf 876643) (lf 3309867)) (node (lf 31338296188949) (lf 11584834534455804051498) (lf 68726792429645) (lf 3490145)) (node (lf 88521290481808) (lf 1441185969646010416) (lf 141303419347177) (lf 1105925)) (node (lf 58827026571307) (lf 5302214727) (lf 3293443) (lf 11274616849))) (node (node (node (lf 1302673) (lf 17046683732) (lf 1302673) (lf 1302673)) (lf 11363464596172608782356) (lf 129757943210180) (lf 3359035)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 139104396091621) (lf 3391851)) (node (lf 1351717) (lf 46734412161093) (lf 141303956185273) (lf 688133)) (node (lf 3020251173) (lf 7583965263) (lf 3260685) (lf 16107044881)))) (node (node (node (node (lf 565253) (lf 98967321215016) (lf 565253) (lf 565253)) (lf 4228259887) (lf 190221820583962) (lf 3473689)) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (lf 3825639449) (lf 59930565173323) (lf 3457353)) (node (lf 14832607389) (lf 1135011022429913244) (lf 8523735147) (lf 3473779)) (node (lf 3154452519) (lf 58829174300739) (lf 69826438225983) (lf 10200743943))) (node (node (node (lf 79790579942186610048679940) (lf 128654940913716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 17114587295) (lf 3227943)) (node (lf 83418980732527781374738436) (lf 101716973658265) (lf 62129722712141) (lf 3539285)) (node (lf 14966579351) (lf 17114325167) (lf 62129856946257) (lf 3441021)) (node (lf 92919941079177) (lf 14832738507) (lf 141304224751857) (lf 15704342535))) (node (node (node (lf 1286277) (lf 15301640264) (lf 1286277) (lf 1286277)) (lf 3557187619) (lf 7181459491) (lf 3178801)) (node (lf 10330428900450345598984) (lf 11584834533905444192282) (lf 110016824881924623630434348) (lf 3391845)) (node (lf 2885984291) (lf 1441184869865881632) (lf 9445818464107209818288) (lf 1089553)) (node (lf 58827831861283) (lf 7449862223) (lf 3449251) (lf 12482723857))) (node (node (node (lf 1433735) (lf 16643981402) (lf 1433735) (lf 1433735)) (lf 103915996881045) (lf 1062977070777794724) (lf 3277117)) (node (lf 12483526811) (lf 4094074925) (lf 139104396091565) (lf 3539307)) (node (lf 55528894275619) (lf 97926090784102505085681668) (lf 140754200363192) (lf 15301640197)) (node (lf 7315267629) (lf 7583965257) (lf 3211535) (lf 16912449553)))) (node (node (node (node (lf 1613957) (lf 11275026472) (lf 1613957) (lf 1613957)) (lf 7449468971) (lf 14832730268) (lf 3195163)) (node (lf 10109040946669330530323) (lf 66524279119897) (lf 13355938164705535475754) (lf 3244363)) (node (lf 4228128799) (lf 4228341791) (lf 69826438324271) (lf 3375481)) (node (lf 11745419427) (lf 12175328513094859710530) (lf 1720444884026638398) (lf 12080021511))) (node (node (node (lf 756683911430455428) (lf 139650057355316) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288719405) (lf 23623090208) (lf 3408169)) (node (lf 98966516703364) (lf 1116994424494424216) (lf 59930565189677) (lf 3490139)) (node (lf 2214846489) (lf 4228358193) (lf 1657386792662171728) (lf 3359103)) (node (lf 101716705222821) (lf 15906513101) (lf 141304291852528) (lf 16643981319))) (node (node (node (lf 1679517) (lf 16912449608) (lf 1679517) (lf 1679517)) (lf 11289668610479358230546) (lf 55531981545509) (lf 3227955)) (node (lf 7969822186296669536392) (lf 104466222637210) (lf 139104396091627) (lf 3539301)) (node (lf 3422871587) (lf 5033746499) (lf 24831082546) (lf 11274616837)) (node (lf 129204227498147) (lf 14966972619) (lf 3383707) (lf 688145))) (node (node (node (lf 1695919) (lf 131956697071716) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 196819964149798) (lf 3375425)) (node (lf 2214830101) (lf 8389107741) (lf 9298240007368015970476) (lf 3342701)) (node (lf 55528894341157) (lf 5302198343) (lf 25502392428) (lf 16107044869)) (node (lf 90673421238059478307651620) (lf 22817710100) (lf 3326223) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2464139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1754536c6c914d7052c21f4a698ad21fd2533c06f00a203d2532c0510eb202fa531c3310625298604980910a4a137c2ab4a5f8496150252ec3730fb9296e283859894b30acc1464a579396239a52ac2b90aed294e2b588cf08c9177e38f85df0e7e294628b8598949f11242324a4d864224c2525c5b30b1d29261908a4782960d42522c5b30b19290615285688d0f1d2c1a885dd8bba1a1a509c51708f9270639b85d70db21192460c7ed1426175430986e313821fd4460844902de29043e8817d0faa291405084110fba1f340a5803505420362522c16f04f923064e087f51182290e15787d4918305f415987d08e23157c20088c10e212906048808d038a072c0c9848d116e1fc251fc2af04f128f61fb853e94770fdc2a349c19382284a51cc51708fd28de0a580d2946b02842024a3381920372518c0a104f928be22484bd06ea118a0d5c1ab01b1284e3578a0f142528b625d858094570abc13e4a298f221d5404180a7015e22ca513c5b70b1928962c687f894471124259846294430c6c14845c78e5e171a50fc149117322e40364a1d83f207cc1ab4a1b894a127c1d5839c94330ae40e54a1784aa1f641988291081616b250ac0ad04dd284e1fe87e09423118c507c7dd06e61f82506c14b01ad282e0c9847e94130a6412a82e704d9281e0b784b111c928161b983fc8bd317a40274a0385f60a6449d4a0185ca27fe4ef858293fb24e42b3489f913e1c8a4fdc5630fe927e64fa87dc93ef02c41ff49f586e6118a45ac29f0acd17162e288b493e712ec2bf49f18ac602c44f7c72912460ffa4f6c9e10fe927ae058826e93d3112425d89e786e6279623189e3913e1b624f0c57f13bf270439949dd86e6118c4edc91f07f91a6e0e881d7082e105407380eb07360e5445943bf922e119218bc72d0d350c5618b805d06290eee1df83bb08dd276646a83a293af0f041bd49d58536274e01a80d893a31cc44e7c5df0e22157a4e6c2990acd272e467856293931754364843e938f066c14649c58802270e35789c18baa26fe3908562937b257c2b146978e161a5a4ddc4b108dd26e63bd84bb0eed26de48d8720936b0aec2bc49b383260a324d8c57f135f243439849ad882215ea489c2e5122526ae29288da93531cdc2bf49a785f6160a4b6c96d0b31269612581b4934723ac36a49a1891a16f24cdc18b091211c22ffc18b0912137423845db93361e0c15280130022176c4ca43cd87960f322e9c06d0ba617fa4cec3f70885262e4c58776933703044ce899a92e325c4202499f8d5e1cd4364499d8e9e003c14b82a10ec61d7c477819b0019266e00b80130022052c06c86130baa1abc202876e93330abc2bd49978baa1abc202499582960362278c4f100c5191e2ee86468c831c9432049938a4216624c8c89d0b05263e30c8274931b2484473498b802e00544804989832606c227bc4f509ed227644e8664930f227435849858a1a260e223847c9303111c240497f888e143423f497d86620b7a4bdc59b115b22b439f4979921a1b1a4bbc6630c2524ae2d5892b0b5925d6119808092e710141fb89718d6211144b7c5d70d9525b6460873e92d7109c21f4969855e15e230cc6630d01176e30c85db0e52159a1e6c3cd0b31198e39a8662924f249c2cc49678e6a1b5a27bc4f700c5259639489638da218624b0c5170909257e2eb87228c3b1cb430e495d8e461c94341495b8d06175c391856492b301b407785f70c3f1cbc30f4957898a23924a7c94f0cc125562ef873f12a714342cc49518ace243c2ce494f8bbe1cfc2ce494d86120b7a4a5c73f0bbe1c0c2a049498ace251e22789458e4e232c23f4943855e0a2a4a0c2ed0b05190e2ec8642927f19843a08710927b13ec031493b8ad2160c49cc721126f1cd439949358baa1ccc2c14933802e004c2004931884e1672497c8f9036124b62ee866a925710dc295808092531c842b34927921e159a492c2ab0519248e2ed86b49243100448fc6db0e161aca48ec6b50da219a248dc7350d5d246615c857a922f230c33349158a42166a489c4ef0b1d2446286856b0b36243e38f890d8e821cfa483c447120d242e23e890991d61c7a483c017002a119c4678568920b1c8c392870692070dfc23e4901888e119a31bc71d0c6d19be2ef866e91ff177c47ec71f0ad123ee00a801304e123e632185d90e4e15a234cc5db0d3123de272858e91eb1c943a248f3889e157a478c569119b233433148ef855e0a32326c6230e021932476c25505e609b2475c7410dc123a61e0806291cf0dcc23348e5888e119246ac3b711a9238e10981d891c311cc23883c309e6018a46fc47308e20f0c1bd48dd889212cc24f46ed8e821bb246dc5b50b51236622484a491af1b843a0863c91ab0ee42c648d3866a0ccc04048d18a5216cc2d448cf8dae233639a872091971c2c37348c981420ffa463c335086e16ba462c4631187176436d48c18bbe1ab245fc47508de122c0c748b1800e05fc45848bd861a22a245dc4a9095e083c1dc8062917317dc2e4c04f0b9217aa45bc50508fd22d62e180069167001c458c04f0b861cb42f448ab915617d2457c5b10b5522b62ef871f0ac522ae39686a6915313b42758062914f1314452c2fb0b01228e003806d0b8e1cbc2fb48a18bee01b244fc57f113b175c39b489b8abe159438887410e3d) (q (ReplayFast.packedGroup 6 0x2ea05fc01b017d09460488250829f023c0a74151811e054201ec02b0079238e0f688e286f7007c1bd42538122094a0a6c08f0299068601781a0832300740c8418f803a063a58bc48b0af5170e223845108a6001c0c185c30e5a18b2479c14b052e0d42389c7350e2623ca2acc3e507b615621eec55307ba156a379c70b0de524e649c85668ccb1c9433246ef8e6a1bba58ac4e7094e0ed423744e382660b7a270c4e109c6018a589c8a90b1d17d62fa806c962308140f543018602160a587c42d0b3917c602786c30be12c3625a85809617110c384c7090e161b32584c50d10d12c1e22388648b8f171c0034b0583ca0b72581c4b310cd2c060b582dc95ff140c2d74afd845a0b8a57dc42714a122ae1fc88ab00d92be60f382dc95ef12d44334af592ca035a551c48b0aed1b8655186e095e715042c08aef926e1c1256cc2e305ba042445d44f389ca12a2278c4f309e11a3e396868e944f2a9423f44fd80be017427e49dd8e6e1b2c56c8582934708c40f5497780be0184189497587ee141425a853e927f15944848480925709f413c81130175237e176884891a7237c00f84728d6b111c4ee44698d6a11a4016802f11de1e8236dc48d14a911a64d184690b6a24ac19b86da918b1c4c2af471986e6215236dc46913460ce404046b584c216d436d86b500161d4c3da848709de15dc2c68a4b022e275c49f830b083e290c1de818f037e156a35ac9a308d216d449587190db6268c23488d3118a24fc2088a4b09de21f442388651016113c12a80b10d6a0ffa460c02f12e91c664d185b509be149452585ab12ee0b644ec84aa8db7111c4d185b508d21b6c2588a4b127e2bc45138aef0f521eb41b983fd0d6b1ad42af86d10e311b6e4d185b508d21b6c4608af18a560ccc2d548c1944e230457746db8b6a1b6c575c48d056615da4d1c43511a1230622388c08db716d449f8a4b096211a457489a311a2289c36d4ae98a562b9619b85aa934710dc21a8447144e0204460c7a911821eb2462c5b5127e292c27784df08d215d424685490b5216ac21a8437066e02043d4879d0f721ed43d6817d089e298236dc447118a268c0be84650db61c2c35982e71583210c5028840927f24fc08b8ac100c2107a560c93f022e09841894a7d82fa29861b9891e9487121c23b493f8b6a11a44bb85290a56289c52284ef0a9215dc2ba8293082224fa513c25515e124fe2b0857d15ca14941728aeb101621f4058844f0abe24fc1374a0f84120c4a4bbc2e508d216d42d485ab086a10dc50785770aea10441598293066e2ba404082550f521e743d68799006a052c05880d912ee09ba507c5b508d216ac2d48435086e0b94243848d066e2ba404082550f521ed43ce8447052a29f43d649a3918a0a5457648c5888e206c40e88c186e623142af44698b6a01440298ad71582298452285910fd20b944d187d908d216a4189840712d111a625887ed089216d42a485770aea0a4c50788c108d21b6c385866715c2290a4d1c5b515ae16441728a4509622b043f48a610fda112418487d5144e15242bb85750526104450788c10fc21f343ee84690162268c36f892d04dd289e2da8a17866216aa4d1c2550aba140c294852b15e22b5c5138ac1142e12c43f4819306e6268c23f4af195d22bbc016802f15bd2bbe04088d315dd2ba63d28ae895df10dc2d64aeb8b6629142a48577052612c422382e515d60dcc53e84630db61c2c333826f01620acc3ff4aeb85ca2014058866b84de19ac34486b707fd2b965728aea95db05f448b8a8695d714ac29487ad15d30204573c437067216b22fac72d0be923164628716922f245c13649a39346118a572c5b30b6a2252571c5c10b511b5e39a86d695c30954136491f87fa247c2334adf86620a4256ec5b10b512b6e12585468d631c9435846d98e4a1b6230ac7250c291b9e37387468d2b1c9434a4ad9820210fa56bc05100aa107a47fc8ff0dc12b56384814b0e161b34222468595921a12569c0930122140c2ab84df0a2e1fb2568c4470a1a23d62af859911ea1c524a9c42712a52b3e26289e093fb27f44a04acd84961512565c7470a8a2b263858708958f0fdc1c549b78ac626dc1fe4ac580e601540b48ac3874612b2560c4ef012602442db84870ab51b9621386e48bef0c842cd45eb80da17dc39782490bd6013a55fc4b3149d17e62fc806c9217242c2b146e78e161b9c23e4abd89de292a55dc3f71573052c2224ab7868615aa55ac979087d2ace28b86e48d9f1b443674ab1896a15fa49cc9390b092abe4fe89a6955b0bcc2c147338e4217562ea8733134d2aae3f685250aad2aa62ea87330afd2a9e172893a954b23ac398473f8e7e2a8e3a08702954326bc2c14a9f8afe26bc2cc4a9d913e159254dc50d0dc92a6621f8a978b062a5649b86c89527023c04680c915230ad407046d78dae2392547c505089e11f2546c7231505176638485d90d9a10f2545c4b10b1d2a2618d85410a0616aa543c17d11c926d620889b48dcb22b42cc45d78dca175c3a28598950b2a0c4aac9550d8d1c8e391856295070fdc21e4a818e8a29fe39286e494fb05f4136891711cd29ee05889ef93de15a253cc0510eb2032405d49c985ce0b42357c9c90d5d29de152814b0ace25be21f872392de1c8a53ac31b0b3929ce172858294e3092c0d94a6f8d5e) (ReplayFast.packedGroup 6 0x2242177c25505de1ea4213886310ee2d2c4388b8310122e1614d80b113ee1adc4968b66970710442ba848710ea2e0628685f696f70c9c2cd85030a3e2d344394b4b884e09545a58b7910112d2e0be829b016209c4334892315171c6420242ef8e8619543a2825505822a2c3c187bf0fe621dc2138629082e105407380eb01d20e4c4a78881047a22245a684e50b1e16342568117040608c420f81e9078205a423a423d86c21d0c32a874b0d36115c1ca8399092e171c2e285e911420bbc0bc823d03fd2a2e3a38ac90e8a2a2c2138863169621c45bd848710ea21542868b7f87ee2b325bdc6b10aea10444fb880896971d14332873495171d243678a8b129e21c45bf887316f62d2a5bfc25511e92dee243887516872a0c42a4a8b95162d0c5bd4b7d9506214a5bdc74b0bba1d0c32a86530e8a199412a832105ce0a541688ae1059e0d3c47d80eb02e205e4125824103b6192c20a862906c2172c3d987b70f76121c5a54b639506203a5a1c74b0bba1d1453f866506420b9c14a8b6295171d143588a8b05260a6c2bc8411100e28144024a8b82fa1d143328ae105ca111c3a286d91516119251cc2551052207440f842716f6209c45685990a0628e44108b4d168528e62138a3896f7207c213832105ce16743a585dd11e61ffc5bcc41116552dde28b859a8ea7052c3a9495186420a8c4a84b7588ce22841d885c896e7135c02786fe96e30fdc283853e96df1cbc15a881496db141452f4b6b88aa19725b4c197032a228a5b3c2e704dd2d960a4843e96c70d3c57081a50f592d861f8843c96bf11cc237820d031d0eee1dd83fa96bb092c1a74b5b81920a2a5acc2ef16af05e41364b5584961cba5a9c3f710a92d46367843c969f20dc2818b4d89ca129c2c6858f11aa2d225a5c4e50b1a163c23783c11693045c20f4b47890e11c25a2c24b052a0d3a5a1c82311eb113c28b88f49683145c3724b3f915a1ea259ec65d137d2cee227887c8f831f0459cc29d0ac9233639a88cd13992cde07588b2966b0fdc1c74b338116021c22147e58fca002c3524b318ee61ebc3f1881f10ee05f414e8567163e1c82597c9cf0e3e2732596c447139d2cae15a85788abf0954223855e95b32b643a14b298ca21bb434d849e964f0ad42bb4b25897e1c72591c4b10b19157e2af892d0e692c86003869095b3095456c4b1f84aa246c331865d04e22b84225844d016602ac17785c50bd22c761ba83fc96370e7c2e5869e96331f242b24ad9888e1972549c6b10d79253e190894f0e6928e63cd875f0f9e167419483270ac6231639087291236195432e86cf07fe105c20a844b089a10f404b83c911451f2615187c58532205a3e0c71f0f7b24343d4473585ce1cd23dcc1e715b11ed61fa83ef11711ec6407897510091eb62278a388f530c842ce47a5911a12ec44247a18a0a12723cec44908c51dd63ba8887097621fa3ccc07b0a651e5600e801b04f91e4e2a6854f094d1e26046802a8eeb12d4262887c8eb31c540b582888e5b05a43964753856a20023a7c17d11d91d0613e827b0416064239ac255052a05f4136472f82960a841ab472d8402063a392c3a3094d1c760bd88e4801b1e04006471b8ee21c6a38bc7890e2d1c563c287148e171e3438547018efa1c0237dc76d0df51b463b286d08d871d7436146bf8ef21afa35dc7610d751ae63b486b88d4b1dd435240818eb20202350c7590d411a763ab869c80431d44010467d801e19f2015c019005500f600c803c8073021401c4037810a00da01dc085007500e60118038806f008c01b403b804600ea040c7530101002e0058080801b1ef4006471b8f5a003238bc7c500191c563e0800c8e171f2400647018f72003237dc7a900191b463d0800c8d871e6400646bf8f6a003235dc79d00191ae63d2800c8d4b1ec400646a18f2a003234ec793001901de03b800c80eb01d4006403180620032017c02f00190086010800c8cfb1d3c006407980f20032016c02d0019013e33e804e800f19f4003466d8cfa19b231dc67d0c75179e33e85e68c1719f4305406d8d8601b22e7c6c30b9d17be38085ee8ba31c042e845cd8e021732344c7010d41189638e86248b971c742e546318e3a18c2307c71d0c1d181e38e86068bcb1c742f246718e5e1bea32fc72f0d39192639786488c5f1cbc31746058e5e181212fc72d04bd18ce39686328c531c94314465d8e6a23122fec7350bf9195639a86ba8ca71cd433841658e820592328c7410d7107fe34481fe820b1a24082409f8d12027a30dc6890c3517ee36885fa8c571b4435f46018e1618022afc71b0abd18a638a855e8c4f1c5c2af43b38d4a0eca12fc65d04bd189632f825e83ff19540ff46018ca607fa2fec65103fd05963158164820b18a408245fb8c4e04122f9c6250209027e300809e80db17f403645ef8bf601b2027c5f3009d17b62f6804e8ba317bc02740078ba2001a2e7c5cf000d17362e680068b97172c00345c3802a170a49fc447127d25862278960849b022412640b7802602da0c0c0150301060e00a8182818b009406240c3804a030a0ccc02703310e06014838086f3005c1bc4377802e0dda01cc011007100de008803687f3022c1fc403b802200ea05ac0130169275e2088a928707007c4eb403f80620e0a015c02b007d0fee04983fa817b006c05e40bb8036))) (q (ReplayFast.packedGroup 6 0x28240b784ef172508f622a85ca82c708f40b18b828fc70fdc40d4163847a0bcc12a832117ae2fcc55687310cde2434168859d122a166c09387af0fc6058a5f9cbd710c5058e12a87310cde0b3c10f806d0bde193c311816297e30dec23a4bef853627aa373c52106fe1b9c4c94b1b848e13342a0494f899614fa3dac0890a891d7e04587b4847b08f4414875f084e207a1b0c29706c11d7e17383210f361d7c3e782550b3a1d143a186530caa0b3c0e6881f0c52105434d8393104612b42728447104108f611e815b163621b42de894f17db109c43c494f852a0c841b08813129e220c2438beb856a26b25f2c19312fd2c6e12a85b717ca0c84173829504960d3c34186810cfe1994329890d04de2b845a582d10b3a166c48a80fd02e2049c21385150a0e1ebc3f18b1b11412f9612a88750f761dfc3f78be5084e0c841738743129e194c32a887f059e1a6c20a81cd110e0e4c27284ac97d3032420880e0952303242088a9097cf0fdc2a24b4585ce2d125f2ca4d10e908f60ad823d0afa16ea5b3c4dd08dd08f65b388ad104e0a5411e4be388ea0b5e39684ac847b056c5b388ad10d61fcc3df8783112a209c3a186550e8a199412a8b7505ae21dc32e8415082e0e4c07580e9047a253c444888109ca12b4253872d08e215342df4be185ce23ca1f9c3f3096e14fa5efc0e7082d2f7628b888a97b7067c1444b358052008c59a87a68933095413782d1059e02ac093849896cf1ea416bc4270f5e1f8c40f886310ee0c8416b4a1589ca164a16bc29d16721c8433182d6916b0a7c45a80b10e42198c5b3461989ca11d2178c25505e228521b0c2550c310c062b387271196120a17ac32117b1056e180815b058e20fa169c2cf05a6097407742c78fa61d8c419842717b61d143a18749126e1954367857f0b06105c20a81fd07560bd4163804f0c521a8c1b08497073e0f2421e4bdb949a20ca5dbcbb70e852f661768a46979b0dbc1c84bcb8faa002c3684bc78e422ede49b89408603056c180882b176e21ba180c15b17060a540ad83011707207c1908bd68603056c1908bd7178e159443b8bd517ae1f8c3d783010e9e21c45c18809179a2f2a5c1cbd7155a1cc44868b8297af109c5e5478f873e1a8c027878f000d2f56496873d15592f4e30f80ee8ce7199433948f191e209ba5e8c00b0d752f2e5e5859c979f025c05b4b4d80161c52180c25505e60c0439b87310cca19bc5a64bcd885610b412a82f3155a1cdc39886650cde243413782d1059e166c052849897972f143a14bc98aca2f1e3908bc5926e2ab25e1c51711112f061f684428bb7004c00885db01a92efe06480de977b0e443ed4bbb95c22d2c5dcc17111652ede14a8aad0e6e257c332825505e6159c137889701622de440a449b86de21820b1c2550e6e1cc433286290cde0b4416781630936076c024817901de02ac1394bb581560ffa5d9c8cb0c4d2e3e2158b8e976302bc06c4baf8a1a20e25d6c14b10012eae1b9838c9753113422585c6974f248c5024ba58bea17e42e58b950bd12e8e0b581e885af0b5c5044ba1816602ac2f485ed0b8a17940ca8039036118661738618973f22b42ce4b9d888e239a5cdc085011206d25ccc5670e42246c5cc42d78ace1c7c486859d085610b42cd87210cc62dd4329891b02e2005412a8b9705ae0ff41ae865c85af17342e586230bf203bc10f82d6973317d42fc85e9172a172c5cbc0ab13dd2e561b483fc97270ff45c8c36308e92e3e1e6843c971b275c3e64aed84aa0b9c5764b8b86e611aa326c0ef0c9a076a5c4c37308092e1e0c987ac970b0ad424385768c3302c4479861904dd2dee173814306a12dd612a82f1169f02cc1374b4d84de03f41684b1f893e0eac2524b1b8c3e19240ed82d5012e03ba4acc0350721231626383f50a7d1d4e0be8447150e148c5ba460182fa11aa24cc21f12b1056e0ad883f1062205c3b1879f0fa620f4419860110761d4c41a85631066109c390871f0caa243420b84150b3a166416485030cba2d3424c88368ea7109c2b187210e3e195448684170b3a03a419382c9118918064188833084e180441a8b1f0e921b3c21f8b1b0ea615da58fc833084e29445a785989637121c4178a831071180621387d30f3e1d8c58d87a904ba096c3a287430e8e1d2435886550d9e0ff420b8415087a0db41ba8373059a039c16383c90b8a1a9c2f483f902f6132412386009637109c3cf87630f521d143a187490d6218a432a86cf07fa112c2268449082e105421e837501d60f2458d47c18a3e166a177c44f139d056e12a815b0f161f1c3fd882b113221bc43d82ef112e0a742b387210e4e1ca448d86630caa197456486cf07fe0ff45ac80b301560d743e08425085228e44428b1f14112cc61d68444963f0d8c3fd87c70f1605bc0b884750b8a172c25884e509de17a42fc888d11260eb4285853e947305f458f47c186ba105421e83a9079217a418b85c508ae0e7a177c86f105609545bc8b851029056e12a8a3905de0a743e08427085a10ac43187730f5e1f8c43c8b3110e2159c390871f1236198c4868b7b0bf219741fe83ff06ba02ac2e5815b14112d6614e8b4b84aa2d62598c56116611f063e08a3885df0bbc4368879112a109c3d484270e8a1d2c35885dd13ee204c208894f110615d42bc848705260c84173834f0496) (q (ReplayFast.packedGroup 6 0x15dc1598c8b066e0ce41288081186a156446d405b80b60c6c647405b85e21e1429a801f003a016c23a4c938a0a323612582fb15e528ae00d801d1455016e6488c8d00b2016c27f8c9305120a442b7840d0b59324e004805b034201fc11a822d074612ba648c01f003a11ca647c0090e2e308429a82f10f0a016402b801b003a0cc418c876904fe1b44452873d0bba2d143b08c8d8566122c6184c538b02312e49b8680986f064c14842f185e2158400f801d191a30dc258849308ed30de00482f10d76312c2b2872715921c8449b8c8d001a092c62985410a0a1c0451c8c3698a7002417886bb191a00341258c4b00360074172827f0da20bec2b287170e4e28e45648c52991b002417886bb1896007c00d801d08ea12c427787170aca1c8449b8581114a0b9413f8764991700242d585ad186a14ac09b8c8983420a42643c2890522321606482be9907166c3c64c4b85260a746254c81937a1c1a629c77d0a0a1502178c00918a61b4414c82f098a7006c00e8635855609f2178c009003600742b387210e4e1c7c37788cb05e20b9413f86d105f60bdc17c82e70e2e28e43be844f18a60034282863508fd314e2778c528c6b00243be844f0d722434641863502be273a31ac1a3190218d40cc4c8380b20024108822103d6166c601878c99031d5c00786490b92086c58f42f1803e007417884b108e90e9e1108215069d0bc62b3872711962b2439086ef0cc600240d187570032003c00e8c81001a24e438b8a390efa14142278c130a82127424f847f0476090c124815d032606640e28637074e0ac4155864b0bda1b0c36882f1043532060048c5309de24e438b4c7f888e118a63ec7651837006c00e8c1a98f7052c53b8c79888a0f2c1fc4c7786ca22ca523c2e5148d31d600d801d18e70c2413f4b5785ee2d5a638c2f704da31be0f9834e813f02ac04f4c6d85ca0b7a635c5250b8131a60f282e297e72fcc01b4c6787aa11f2632c5d50d01318e0f2833305c5318629185a0977305e45dc4b4f85f22d3a62fc2fb01623172591c44706e62c8c2314c5d84de199462dc737134d3166058891c98af14742fa468b8d16178401c80b106ed315604b80ec98a7007c00e848908ed3146213859d082e0c6c07282de8cef174433b4c4f899e15fa626ca7305bd0bce05882f2928b25142b24c4b8f2a1d92624c3f70df5311e21185ae96f70c7c5bd4b0f86522c3a622c35502020d3a621c7290d9e1c9c5648545068a1112620c5130856166261fc2ed0b0130f61fb84449843007c00e8c20987705fc17b826c88b724dc2bf891b0cba116c1fe4c398a5210d42d44c378b021c5a61ac52b0a520202619c44b089a1712618c059003200740e381cb044e094a48ec17d06e624741384c2f88220af42bc4c2d849606b2615c2fb049614345794bbf803600645df4c29852e1b0a613c73b0d9e2ae2612c73b0d9e29aa611c37506da22ca610c4b1098a11d43bc4c1f89a20bf42c24c1d82fe293a274c4e909ce018a60dc2e504fd3066187831100c523a62c7858d061e0c444744c178e6e160260ac2df04060b8a609c53f120b24142b2421b843605740ec4c11831611c2607c2fb052a05f46034c0d94be302e4b3870498130bfc0a28356980f1b643328c0588ca15741364c0386620b72600c18b09d2139c13c827d0226018a458c17711612fee22682570cb90cfe26284470a1a300c2cd8bfb08fa1b8c53f89370e0e160419f854097f713146008bfa97ff0abc1444bfd80522ffa5fdc50d180616641ea8bfd0052166c5fd812b088e13143da85d30d2227941ea83590701300e26289b097fb2ff42628c0195521c125ffc5c917f12ff62868447098a14fc1c289e497f714342628221042e25fc370854085e70bcc3354bf987aa2fde09588a0916f113c45b4bf5801600b25f7c42f13252ef6045808517792fa6217859892531c4c4944b8197021ce25ddc243069d27ae14b89ea976f083c1894abf82fa2afa48ec91d08012e06564853e8f6b022c3da493d8a2a166a27cc4f912792dbe1b98a2295972e6c0be87e69473139400e801f08e92546283859a858f24345c0415b85ce2d72015c02b107e0b1c0ad474f86422edc2ce4667899615fa1aec6cb13ba2d842f4415b805620fc40b815b107a0d742db88390642092c41783f70cce2b2c2cd46678b6e20e4286883e89370a840a5835486bb00ac41f881710762544213883282c7114c0ca847e80672ebc2cc402b82c620ac015829500650bbe5ea874e80672f5401940e382962752019c86f155a1cdc179882b0d62095413780ab16ea1fec3e3878b07fa18a41ae849b177500ae0b1882b02b6226451c85b711260b9c14a824b006620ac2db889304960a5417380e310560a541738ae102de095413780a10b6e224c4378bef102a00ac33f82ef111a1394238856f0f12032420880de805720ac1258411005500ce442817d0e6a199c33186430d0206d4397835716de00cc40a813d17d12fce2f285ec81c7198c340872f06ae2dbc40a813d0f122fa2015c82b0ffa1cbc1ab8b6f102a04f401580e2970717743694b398bba1cba177c25505dd28e60b1882b0ff61f1c3c58897053a21bc59c8721170628e44424bd7887a04842224b8382c62e0c44c4b9387ea0ec429f4b9182de2e425c1c1631056225c59c87210cc6246c0ad85bf10de) (ReplayFast.packedGroup 6 0x1fc446d848d00a601542458501080e2b72470c05300a2298a46dc4b1088e140c23f8a7f0e0e28f2004c00911d122fe0048c18917b00245fa44f9801213e2274c00909d122ee0048b129163002460047b980121ee203bc00900ed01d60048074805b00240164079801201e2017c009005d00c6004803089e3002427844e180121382454c009125513de00484f68f2b0024470478d801222fa031c00900c51de600488ba8ee300244544769801222f23b2c44916791d861da83a28ebb08241294757884e2e7a3a8c20103d11c761b989b68e2b042c07a46d187962fda35dc42711e91a2e004868b0e2a1a8445483110da215ac39585dd09be0034004802f005a2494148828d0d760c6c156824b09361b0a368c293054a09ec05c86c28d170024017802d11dd178e13d827f057206422acc37506da22c20bdc009005e00b412a8adf0d71015e322828a803f02c4007401b97aa23b200cc5b30b55003e1b989210ec10026004801b00ae0aac36882b30e2a0ac43618771003e1de400c81a30ac61c8448d872912c6198c058817b0ab22d3c4cb801f0ef21d5c007837506e617242f1803b13291566058801f0ef21d5c007840106ea0dcc1b685590bc217a401d814501b105ee17b817f04e905ce122817b0359016661b847e80af015c3b4805905ce31f202cc0090d761a9402b876902e6007c3bc844700361a2c3b282af055a016438a86c303ee158c59c872a80b3002435d86a500ae016400d82af0e2a26dc3b840598ed205cc00f8779088e006c00c800908c21a2c3b282af00b21c540ca85630e4e190c3ae86fa8d17007c3bc873504aa273c330405980b21da20b9c01f0ef2111c00d801900122bb43b282af0e2a158c390896711ca1c7423181731836016600f87790012006c15787150ac61cac38f82ad0d86111c38d801f0ef21d5c3a8800f06ea0db44e7825d0b9617b40738145015e041202bc0090d4a015c18d833100b21e341e3879500121b4400d868b056a1b0c3b880b111b61d0c49848db92360ffa345c0090da21aec00c87150ac61c8439389671236198c321868b0ee11e5600d801f0ef21d5c3a88009001e0abc63a87150e2e158c390871f126e24342ce859b0862148c2fa89e109a2133c2f4878585fe160a02bc0570f2a03d4004801b0032247436888db0cd2198c49187210ad61e1415a86c313ee1dc248ec00900360abc63a87150e2e158c39089371899236e00486bb0036006400f877904c205f446d82b50d861dc40588c6d04e9236e0048c8715fa06823cac00900f6032c644476d81960a423b0c17d123a1574473475d927e0e1c0d8436786ce112c23345598ea2003c12c82570b89020611d834e80b30cbc1968080803b03044d9401b803600742ac80190012016438a856b0e4e1a5c32187210cc6246c4b3801f0ef21dc43a8800f0d161db41b9844708c6239c0fd8177132e02ac05880b30eba0ebc5ca83910b8a178401b475d8eae1d4400785c90bd2178c2e2803706fa0e32345c01f0ef21d5c3a8800f02fa1d74543890106ea0db43b0825904ae17142e5868b04ea0bdc17c85ec8d17007c3bc836d06ea05f43ab8751001e02c43458ba103ee06d23b0c01f0ef205f43ab8751001e09c45ab80b117411d7600f8a050ef101663b080590eb91d863b0878d00121e543688771003202c40a588db051603040698613123627da46dc31b06620d843b4476180121e54368877111b615dc02c86c30df6002400f8779029602c41b9895d13aa1d84246897300192576058861312362e2246dc00911b61c5c2db800d0f2a1b443b88019003e1de402c86c30162052c4ae86cb0c2a29fc06980c117ca0a324aec00900b21b0c0a588db0e2e16dc00680091892111246dc0090f2a1b443b889a70e6e1ac402c89f70d851e0621f877d952a269a370c44708fd0a1e19288b882b716cc2d64019852600243ca86d118521b843c2801902b501662088bbe8033002414987950da2015c00d8019052a1d84143805882b70a4c5ad405980b2006400e81c5038e12340ad4287850e0374096814c8dc30a4c00d801d0532156613e87648243047c090859c85e3092c2b2895d069d056e114825280b716bc2a685ac803f007c00e82f10f0a016c0ad878109de290a0adc00900b628e43be801f003a14d4282855908ee12c43708c3102b51b8600e801f0ab211dc258805b14721df400482f10f0a1414159815b8d76092c0ad85408ab30024178878509161db435d805b14721df428283f7049615140adc00905e21e1451586d1052a156418d805b14721df428287030e1e24342ee815b0d720cc46414645846606822acc53500b628e43be82f10f0a007c00e85050ab211dc25886450dc20acc61846e18326002428286bb0342092c11a85410e0e29fc3d688af0f191916004828905220a4c15a82b301821b0c35d824b0a821c1c30a8009141a00d437d455980b628e43be800905e21e1424586bb001228ac368829504961db4282855905120a4415a80c10d8600d43b880b101aa185c5648be68ab3092c0c985590a0a16c43c683f70f5a1b842a24559801228ac368829516f21b0c3b880350162052c0d989d512c6191202dc00905e21e1451586d10e2e016c3c68559001a3244610848b18561aea2acc2f10f0a007c00e848708e5016e178878500b2016c3c085b5090e)))) (q (q (ReplayFast.packedGroup 6 0x1f34047808d146629942a487f50ac61c8448d809304fa02843f08a5d0801024e049853d0f9a1524047808d04ee28ca049c0930fea15242b1872112ce2b5c2c98a0704f127b60b481908fb30c242c945498fea158c39086630a921f6429e87cd00e201bc03982ad05622f2c39a87d08a930a4c3fa81ab0ffa152404985630e4e190c2d987f10a7a1f34038806f00e60ab4158833117961f440be824b035a064c33bc0c905210a0633b83028127152404985350b81024e3fa809305461f4414089be81271fd460b87f10ff215ac39082810a9227b425d87ed01261fd42b58721194624dc2a6854f09521164029858312820b943ec81e7032209fa651c91b18f702841ff87e0850324dc48d89670a7a1f3460b87f9056e1f74223858305ca1f84473837302de10140508280982f1fe4038806f00e62f2c3fa829905f624ec3fa4aed83ce12a2049c9ed03561ff40498091096212ec57685548a931fd42a487f915562782607c2fb181e305a2a4c5490fb92c8e48d83fc9397066c14445498fea1f844e58ad7164514f663d85490ff22aac4f1853c955706ac3fe84c515561fc22a4c1ab0ffa2b5c63d853d11861c9c36f85dd0ac61fd42c6859105ca328c0a58351063616ac6548ca50fe21524656c2af0aed32a663d81ab0ffa14f446187270ac61fd436f8ad70b1a164465182e5125a01c40378073179632b40be8ca90fa132b613a80b10fc132a663d81ab19521ff263dc53d11861c9c0d587fd18f616c44fd4c7b8a7a230c39c872703561ff43fc85630fea16d43f889f9898a15fa354c35106ae085c126453d95ae1f743f0853d0fe206ac3fe86a9088e27d42588a448d531f8429e87f1088e06ac3fe87f90d5216d455589f88d531f8429e80830eaa1fd42b187210e52246c49b86cf13c2134426787850b921aa45028c7a9423111c3f089e70fb914f6223853d0ff213145084cab88b2123c2bb453d83561ff456b853d0fea16c42c68ca5096206ac3fe807100de01cc5e58a8711ca1f44654c16f0566329e048808d0aee15e446d81c4994b06ac3fe8ad70b62163429a81ab0ffa116415789690aee102447788db091d328e2d882930aee15e414b82a10faa1f4446d8ca1881223ba29ec2a50ac61cac2ee87290d9e2b5c65084b10b260b940a583570a7a1112650c4471421327e0b388a89937195420a49e586e62792598c44d02aa1192569c42b132525ae291859b04421b8236bc5630dae1c82330c66104d91c96550859a83571f843ee81ab12d62b4c3fc85170fda111c281807300aa279c258872494af15c41454461806a0a840a5824b07ee110c36586cd0c821a5456481b512b2118451d44d786ea26da0d5c7f50ac61ca4367872112ce111c52b87cd0296135c2318b310fea158c39585dd14ae1f34152814b0e42259c26b88e5143a1ca44b1896b0a461484286879101061d5464d842d0b2e01b42fa835506a2196c2f4824d020606aa64dc7f50ac61cac2ee8a570f9a0a940a5872112ce135c4728a1d0e3e24344b585230a421e440418755193e326c2f44c9f8fea158c39486cf16c9327638f890d192d135e3fa85630e521b3c52b87cd02960a9439585dd0e3e24344b5850d0fe2148c29085170a0616543c880930122020c2588c4d0aae16ec2be8c9909ae1be464dcc970be932660fb81fd06ad31361d7844494af03243fa85630e521b3c390896712d6148c290844701061d543ee87e114ae27d464c81fb0b2e31345b28b610b9132661b985630e42246c20283730ac61c7c486872112ce1e44047808d010601c4037875500e6028406e82ad05622f2c3e8817d0156233c1b3844d0b3a24542e5842d0bf12f062158bc0992f10b464ac3250b3925ae4b587f50ac61c7c4868c9492d732543a486cf12d53256038806f00e632524b5cb8d029625aa64ac7e5084e16624b5c07100de01cc4b587e4992312ec2248a2d08ca0b940b78278991f059c0c84c8b899217a2569c50d0fe216dc5694c8989be16324e9c9d30499321e1b783fc99071e4404187550bd7090c2f54c7d854615a222dc45b06f131d60b582e298db13342c081f50a8131363c8808306460c944504c49831209fa61bc323186b148c2cd49a5806a0a844d249bb86c626ea618c0b11857269c4c383fe985305bc0d84c2185fa0d3a60dc3cb07ae14fa60cc51511412a261258a89069d302e12583569803113c24f4bf78a1a25ea5fac141087d2f960fb834e83770a440dd828a919f158c467846697ab04fc1a84bbf978e158a4e1c9c307fd2e8626287f096a31aa41fc49e5898a27925a7cb510e912ce66258350956b052c55a4b1392ea1c1449b8ab095fb0fdc1b9853f1816118a555c093012212c425d8aaa95db14943f643bf82fa0efc39a4a6386120b7251cc4b30939015e02b828c9457079c256499784fa09e40898996941b09e4183c305060e018a4d9c27d04f211c423981130786265e1078062927b085c49e49958c561d224b9c3c5022e018a455c4270ac61c8438f87290dca26dc32a890d0d9e0dd41b984170b3a2e3c21e8125044a22aa4aec5910b1a0c3427b492b8ee20c442c8410196c210f421f83ed020222e2490c59b122a048410c88a088d7005c00a846a923b013c37f84d491db15944678a228d130e7c34486228d871f3400586c291d3141441b48db8326122c3f487dd091a) (q (ReplayFast.packedGroup 6 0x12cc60644e382660b8c271820303d530660ce8290851f0674147476d86721db25d8c3e5027208dc0054145828a2ec260bc6310bd92bce1258af2982302540624bf985d61d7a4adc95b16ad2f661768bd9126a1a02129c1c9038e081c1294be585561ff25e8c8a9017601740c84bb3854e00d44b2c56b12ca03525d1c2a7006a24ba5d0c33705112e3619885ae8a3f147c62b4b8b95e216ac29488bc96e30acc2bd4b69854a20322ebc5170bae1eb25abc24b093513d62c8858d09ea22fa0f1c1e300152d362278a6895af066c2494ac785c204c407a430b861a0c2c0314ac58b22163418684f895570e5445c479980fa1e624b9c1fd17c907e60fc8c6e80a301444b9499780a2265a506c05114192576028895c936701444d9400980a2002245fc051117d13e602884f889d3014427448bb80a222ea458c05111611ee602887b88017014400544f180a213c2270c05109c113de02884f68f2b01443ca403d80a200f2031c05100c51de602887788ee301443b8476980a21da2544c2e105ba04c438a4a7982fe23940fe826c94d309545974a6785c6299608480f494bb0ac45ad4a3980a22d3251bc051086e10d45a644738b561f9414843c380a2062c60884730786265a183c051060d28ce0288771095128a60288bd089c704e42714a2586fe0fb41c741e9895a129c11881e8943f014400586b892570144495858c91571b9428688aa8c6706040cc86330c59286619c83371795284e124834e9423106c20a812718a9281e10582dc93f7145c41b49db9096131442349d786e62b1a45ec051117923a647488389353111c4f248e197662a3a460c14b0d5e27da3fec19d05111fe60588297146d1fd615982e302d606823f6c3370fd91fc621a852d0b511fb629785aa8fd3014400587168fcb08d4046c05101191f860288437001600bc3eec02d05211f5614d8c58884312fc60e441d883a017c2104559802a15623e8c02716d10bce12a82f28f9b112451c4791852e317a3c6c29516ad1d462278a128da3022c36846a180522fe227fc22d174502460b48750811f0144460408d801600ba028c0510fb901ce30d86b680e30624454401d8c2a190406b801d036101562138b3e80a3014402a837a80a7050c50f4051811e1fa4028846f01221fc402987f507ee02343f684b10a0a01be640853e80a7023c3f4805108de02443f8805300aa023427f87ed096211cc03880730a621e343c887fd16e21a84383818900dd1e462d88add080e15d23c6c08f0fd2061c3504755806a0a840da40e38d962a0a046c08f0fd212c4272808c81070cc41444051811e1fa402887f1090e12243fa87d10122020c149829d054e1f543e680c9032a11d40b38056810701443f8808301c61f520cac0c9055a0a32071c08f0fd202444fd8474810701443f88091011e1fa4243848904c21f843fa85690e56177438f872112361f4404787e90f22020c029875508ea063c0a98167158a1fb45da89f107fe0ff422787cd01660dbc1b289cf0192172c13482910bda0c6c122834e8123023c3f484b109de0232028c08f0fd2014c1fb80510fea122c3e880910d061c1c071824b15b6151425885030a0a1e3423a87ed02d212a2071c7d1011e1fa403889a9055e275c45481890342015c1448a79063609ec1728b5c812301443fa808f0fd2122c4d480510fea023c3f4848b00de1a5432086150fc21f441fb8b8d055e275c01a895906de0d94454816f031206d40d88057048e06540608a2901a901be30a87e10fa201cc038806f17962e3405880e280a326f4028408d811a1fe2028c56107ee14d456b8091096201443fe85bf0b1a1fe426584cd13b5014604884b115ae023c3f4805300a21f942c984750d42299c0c481690626238417147e587ee024438386cb0ac214d43fc85c109962a0c038806f00e6108c2d485030a8a1f942128429088a052464149db80e201bc03989db13bb109c3f249db8e8a3104365879101061d544ee84430b3217240908c1881231c1c1fb808d0a7e1fe404787e90a0614143f684e5095211d40b486a0811b276c2bf873712be29a42bf873d0bba1cec36787370d62276c048808f0fd202344fdc1890d41023604687d10fc21e44041875513f60b9463d827d05761f340a5872f07fe0ff4222843f06a2090412280af075a172436849fb80a2279e13c827f057602ea4edc0910afe1cdc4af89fb011a26a63e882a117190246038806f00e62f2c04889a9052e2e324d4c07300e201bc5e582990fe9024604882778d6226a2048c07300e201bc5e587e113ee2a745c687f4811b023c3f4848b0122023413b48db856e09f22a4c2ab04f109de0c58a18835707e40fa81ac811f06ac3fe808f04ee16c43fc8549142114f622389e684ef111c13b87dd0ff215244f387e084ef023c0d587fd08d201cc038806f0fe209dc5e581ab0ffa2b5c2c882e50a9214f43e8817d11b60a4c60386830e0e2a2246dc7f104ee14f4655808e8a7b06ac3fe808f15ae16342c8853d0f9a0af42bc857711b623841444277811e152429e87cd05761f843ee837304ee09f40b789db171509de047853d0f9a06ac3fe87dd07ee1f841b98ad7057616342c88549014209dc2008ca70d661f445648ada8a932b5c2588549155628922a4c08f03561ff42d885b517421fe2049c6b3118631fa047c5490a7a) (ReplayFast.packedGroup 6 0x14146d146fb80161bea6e0c50510cd36fe2db8aea9b7b0b9c12a89eb0e6a1ffa6ddc5b515d535265da8d489b731bcc31342738bd217b42e28631015609bc1398295030536de18f89c89af702cc1ff4d65899205fc4724bf3810e2fca271c13909c5027e12c809e966714d46bd449987ae1262080cb330201331614e8d64924302244904bf380222fca271c07b09c51f8621a87e098f70184662468b889e31ea107c00b0d1501461078050955b09544e88aac9b6b021c04483569b6713942384db19396066c19b82529b5f050c21f4dad8a220e9c23f4dab8a1e2282630c32318c128664688a1902b5076e04b81da9b5325e42fb4d9389ca11bc6c984709b4f2cec32e4da596ae205a3eac7d51109368e2598afc9b4308246cfc55b07ba0fea17ac94118960bd26ceca731b15366e0c58548936706244d94d9998e2170a6cbc6470e1d36560c488d29b27330411cc239012212b200fc29b003d36464738a311711363e13583fe9b1b041c05d4d8b919209ea6c4c98713ed361e1e283bd0ab5361641a84b3106d320e64188688fab20fc430882b0faa20526c1c847106a2214432880b1b030c841b04d7f86e60fdc058814b12e133be420882f19de0d844024af7841a09e2579caf715e535f6448850d113135ee6688505111935e6005800c97032e042bf4af395e62072518c16f146126361b9827b04f202840b7898c9aef059c0174d7590ce145c4374d4d816635326b9c6ed0e0535961258d649ae3207440b87f90ffd35be27c859308ea082c1894d6d829620326b5c18b0c6935a643488390ff2203a6b3c3370b5d359669f8bad06a9358e5e58a09143d19361a78351042604743264d61888e20d261fcc3f0ac91e8622787a09abf13a46ad4d558b5a08dc6aa4d5d8ef2080c18c49db8afe160c17689da96f7149426e8d5a96b30a8c5048b5916f62dd40b88b989ab732a4254809108e92e2e29585aa88e70cc45c584729ab3002c35f4d578a062e326aac3390fd1354e38e885e987f1c8449b8c3f0e4224dc452882c9aa30cc402d4caf995e1c6a6a7c8cb1592144437082150a812f5e288853717ae22826a6c0ab0ab12c8659083808d0f1a1c5bb4d49888e35226a5c7690b213526472855908c5351e416829f100505b61358466821f079c0b6410d821a043c13d4c5798ae17126a2c37310c1350e2c1889899d3000412d815719d108be11782de9a8309544e74d3f85ce0a641a74d3d8116021c2224d3b806e0e42694c9410d710a1e191828693c7133c4f18d289a73021c04483549a6f00ac4234d35917e164a699c6a707f131fe39486cf0e42259c0a58c4d088a0eb463f4d31885610b445087850b9134be49b8c4e9a5b00a401384809a570c8c2cd4c21848a30824f6c20113d90a1e3c282869a530dd426784629a4f05242224c9192ce24dc64847538a421d4a692c2a3054a1ffa691c3090a91348621d83569a3f297c4114d1d8de61d1a4dec9bd0de12bce1768af29163062c4588474983711b42738996854f306c1ea870714fe1d4214ec29d054e200268dc8df0b05035614d80d4936326c42cd4d1991162a3c4484a07940e063a68bca03107d345616f82e1045e07aa689c86117ce224a688c2fb107526be4d788969a1f0fdc4294d07934e20da662ccc50402341a4efc58305da21423cec9df19e9180653b8812849f093c3ce8836849f1e743008822833b093c0ce4d0d906205f440e4d0b8c6e0662684c83710ce1fe44064d07860e0b721edc3db07ca155a682c5b515e1340e6688598928f251c2b1494b94b6141c4a541c18382020a11ec23d0bf13406377849e9817221c605882299ff079c1714cfd92d622e267dc50515e533e6286848299ef24dc67a49af909a25044d785f699eb160c679c2ed05f620b2678c5830afe237c25a8941109533be190884099db12d42a04ceb853220fa674c2d5059e04940774ce7852202340cf802e99cb15140fb853e85a3201c5aa881c83b70b54168821d03b523ee47d876299c717042d5419f833e0a42670cca31115305e60b818099bf092c4104cdd90ca33744364239894e08c4256419d833a08e266ec33f10d1336e1458289005a067c45e4cd38b3a166428b8cd299b3232c3d64cd78642213a66acb870511334e190884893e733242c189f311bd33462868517110d324e25a8c92999f214c5418868999b045408b827e92b70a944ad4ccb855a09f2664c941108d331e2de8968998b0c1c13f4cc3846e129a540ca8116ed33061da837a997f1434425475b93fa21422edc5db0eb532f644684b51125272612a89c8997720e44178b13106d32e60158850916b095445a4cb7856e09ea65ac05f00c20c62659c2fb106932c600e874499571dd46558882995f0ccc19a800a9957222c2598890995308dc11784a8994f0ce419b800a994b2144423833f109503864868b7681bf037c070810d017d328e227847e9907212c41c8361101d320615c82789677111c59d48ff8892233a09ac135025e0b8a0a0c8ff0dc104a60a0843f0252035a63dc19718df146c23f470b80161c2a470c44f11c1317e03d807d0a61316624483c298af09744e74c55830e234a482c2a3049624124ddcac90d2e14fc4dd838a97e705240a58bf2988319ec1954905920a28ea59bc0e7166d2d761518b5c983b10dc21a808c981b12d46464abf957e))) (q (q (ReplayFast.packedGroup 6 0xa8c21c8d79148e292a21cc0211452003451c88bd00160234148805706360ab44ad86c280632b7c018417b89ca2f8a018c00d14720084514800b0e36158c018871705461cac2ee88bd011a26dc1b1817b0522015c18d82ad0d862d5c0a58d7906a216cc489417b8016003451c85630e4200c438b86631796358c0bd816f0cba113c23a84e50e01023e3f4803195be003451c85630e4224dc0058d288043002c38d80310e16003451c808f0346002c01088bd011a2b7c35c8e2d124a0a640bd82e70ace1c8439586630cba17746b1826f18e202ac2e1408f863622f404682908063003451c856300621c7c486808f0b2e1a92047c71f121a22f40468a210b3900c64ee8599001a22b451c400f898e3192006c00b005e00c420886c300161c6c45e808d11de2f2c058800f001a1bec1fb869d0cfa0acc514814b049600d44ea86170c2a2b2434b86830d9628ec5bf838f0e5e2d5c2218c4d03fa089417c8bfc8063002c38d8031117a023420784390fc22b7c477808f06361ae45e583610d8510e60058031117a10e4207418f8cba05ec5e5400f80161c6c52282b3117a02344778bcb1cbe1b0c058829700161c6c51488bd011a23bc5e586fb001e3564243818e9cbf0ad4522c00b005d26862778a448d4b002c49886a48af715e44d0857a9cbb394c1fe4e5b905e201472485b11862217a4c3c987134d3926430882f100a2154619c42711812a4627e8e46825b02bc1ff410d85762a445ad812d0219182643189a910f113561e08ccd083d125e1cc85190939116e49b891b0b0615fc1fe81fd02060ec42f485d1009e182434686ff092e116c05a82691c9230cc32e445b8006026422d449792360ff41d8865506e60d9426a8e49016a026404b865d092e106a724c91b07fa0ec45da8e490b89396600180970836105c1e8c3d1073d395e12583f7006a052c22286cb0d9a190434a8ac914e20e3c23d8be697db2fb444c4a31829600d421f86cb0c2a007451880d88f4b1e9444c4e5590e221e425d88729ca7217c1b9888280e701cc06c4919891a2462645c4c7191539466a2886f1c9f1ac41fe4c178192037a0c6c18d00c5301e0be84c5180d07ce1be837f114506964728541166207cc0d28c169c9b35dc13c4e4b918220d2619cc3308aa1352724cbfb04ae135422b865c8e7f1cfc2fb49098ac624244c04e47878a107a2adc88f116e22221ddc241063a126a115c3dd00fe08ac1dd855087bb0f741dd855a98cb1acc48d86970d920e445f9cbf30889168e17d824b18ca0d3a09dc5a30b4a04ea0f4c4e908ea06340c481e9076e018a6a2c86f1a8a2212717ce2f10d52bce57988689c5b22f40468e2c9c8b193c0ec4e438982130c2f64ce999d2060a380c00b0e0139062828c129c7f0bb44164af395e621b24f3cccd13cd38f643688691c562e0271dc5290b81353648d86631a9a0ff271cc83117c2201a635c5af18d616b271bc18b08ed080610081ea9c6b0bdc1a742b783160adc13c4e17849212e42a040c7818e385a5b7cb6f109138ce0a588049c632fcc1c84e2f90ba0dcc4404b6f90822dbc42343f387e63742716cbcb124a28a2715cd0f10d12ede2c88bb70b19067e19b819e95971f4c56587ce9acf14bc6b34c0d981a21fa714c98311052a9655289809c4f140c6214c19866e3062098cc5f026138960c484749c471bbc6004e21875a10f270fc88b0892220a70ec9770b25386e282887e8e6b1cd44134131826216ba70cc81310be2aec4484e17855a0a2a70ac5c11bf9384e19b828e976f13f45db4e11916e21f2037c4b300dd383e444888109762252706c14906a1337e0a5880a877f11241df4c0d99be202c397882096bf0a543ff418f91a62d7c0c7806106f52f4642588191092213c606882c8e832f443a0410d821a0532705c2d110d12a865508598982b30541714e0990fe203c412801f10b527064e0886899f721bc430883f1056205400f88849383141c433458599562cec2c289c119f5381e15987fc9c07380c4094e059802221a701c80f067e202a700c12106a137fe15e8b1699f732ac67d887e9bfb0cc42d64dfb8ef61edc3f588b89bf31ddc3d987e71171023e06482b5011e2d6a5cecb9d110537de2468dea845f08bc1704df58ab6154411582509be721b4409883d110620a400f885e9be312ec41b4d078afe269c68384bb106937be05880d8935b0aec4d6462d8c5a060a6f6c82d149220026f5c2bd135936966d288008fab2144437883f04aa1f526f4c2b31545379e18d8b768ffb0cb43fe4a8195021d426c2cd85107125e6221897914a1271e06489c6811f023c146402f805a00bc146498d888e2632640c18b190137962da86da9897312c3974de39ada302a67dc821110633ec43e4de1829620526efc4871bbb16d46564ddb8312043a6ecc48b05720f0a506c307141a09ec0c680b900c52c566e78b1506f52b7e04688bd15bd375e2118b8c982b30540f54dd5934e22626e9c2b3162d37461fb85eb0a8900e62f085e9007205e40da4dcf890e2d9a6e6c3350b59167e3a287070d96110c2cf83450a89349e69385c89b972b6c29f8505104537262828dc7848615023fac28b0fea0a426e2c59d0b320c6c28187b89a9b35341364cdd99ba21ba6e1c91b1b3b24dc6ce4a95952a2a0a612cc2512810a3e158828e97170cdc2da8b8a9b47) (ReplayFast.packedGroup 6 0x16ac09c85a880a311a41de84df07ba2fe42db84f7021601442588b2719f632bc16f82e1063607345638d15084e1b6a68ac8550d6a218a36dcd150db6219a68ac6b51c912b1e03c8ac710c932be69b802b10821ad44214c7790a2095441f4c69902e20643ff8d8110392fe62db8cac8db7145c2d08d1d1801162e15c827a877b16dc2c6858f022e0ef46d08062877b16dc08b8061077a37d42c586db06250f762db848709de0f742bb858d0b1e045c104806307820ef452181bf1be90f7627784870b6e16346c38d9e840f0f7410384708d730c2463982e1020e1ae25f8c823097620825f1c4530cba057c2404115822a201a5a7c31d063e0ba45fc46f589ca135430c462b8c561bd227ec5911c8e163a188c31109f92b9e5a787a8932b1fc43f684eb95ce002a105c4eb04151ed6320869515921ed2236c995082d0026236831109f2002423a4bcb884e2a125a4c31109f12ad62458a5484a32ad43d4422b8b1a2d242c742078456081c128455584a21552236c58f0b2213e42368ccc972302e42c9c2ad04f5135626a859283d3170c272892b11ee002408b81e892f3109c4bc418d831a09e25a3c4dd168d082e27288f70b1a045c031820b17e11cfe39f8b7e89d713ac2c688d5078205ea5bec1e708de0f8457bc76114552a8e2e3836b0b910f8625483e10959255625484af07720e8a4a5c2af04f209ec4f68d8d05c123761968c688f6b092c56d84b10871192e223836d06ea005c53f897f0a1a26143148d2d0b32057c3a187470caa1bbc5648417082a1ed404e83cf0b96192c34f839f0966252c46e869b11c506966b284c903491ef65028a850d5a1ef4425420f95ee083a33ec6b11409182636586c90d623672019c5950066109c4198875001a0ae42de8aa310aa182403c40338b2a00cc00682b90b7a30bc551867d0d3b216c42f833f10ad19f6542880f14de2baa2cfc8750c1221c2019c83913ce1b1c48680328b171074006867d0b6e16c42c5859f107220cc41f84270d3a279a2cfc955083a19f42d885b7001a167c5c88b7d179623044074bcb883a003433e85b70b0e25542cf85b117222df45e58adf07fa122c1b1846e9797246c3648a831cb52e46449881513ee246c3648abb1cb52df621388751012109c42a8b2195761b2c35889f68b3f255420e867d0b6216dc0d182bd08222c5c07180790b3e109c43a8855147314341fb8373088e2bf426484c718ca0ff22cfc89310c2351450283f7088e247c35a817f001d038e2cf889310c23944071459f947221d442a88710a1a0fdc1b98e4f0b3d28e651c8d031607371403a4a398e8a1ac451c8aeb90b6281443f4a398e86195420a87490d9e1d1453f8a830f4e1dac42b8447130a2fec31483cf06be0964590495590c6107433e85b110de109c2db886912aa109c5be49e7950620ba344c3c90d1119f620e8dbf056610746178a3913ce00345518ac70cfa20bc460880495bf2b1c33e8e48958f392c405467d958e19f441c4ac786e61abc33e880e8d5f02c40a586af08092a7e4b3891b1a9113f627e858e951320cc4608808948f0cd4199800a948b10dc0054a3993ce38ac1598579087a1b1c4868a3906360cc42ce886e9473102414549e7883a003421189e70f5620c43ef876f10c61094213842910de16a42d68caf185e11a43f885030636214c403886910ce2aec36686d3159217741f982f911e5279e2118dfd13cd28a641c8801157620ba4f3c41d001a279c41f8c2f102a27dc48d86c910c220546df8a219576224a4f3c41d001a109c419885515d62de46f48875101235fc03c49dd884e2a7a4d7c2af1366062c02b8409133124964d9802d805a015a489c4110ae601c42048056917b0ffc1fe8c87015e029c63b47e983ce0b823f0c523064e166a3c0c9af1129141e40a85071019064610681908a03083428047558afe226238dc42710c101e6442842710e101de283888e80eb01d403c807700151c5e63e88188e17052c3c04701855a2d6a080cc6102011bee32887308d870ce400545e39b8221a20e1c14f023104561b988048177267c1ff400d822a16dc0e183090bc61f6436182af04f602ec6c684fd05c2079c00646c38d86178c3ec84e50612320425881150b6e16c40e18d8d05c20b7c0e6831b0df6224c446882b166630046b98b6c8df733442cd87430e8e1bbc5648c011a3e3812361c3090d7f0abc13d45e386122a244f3816900190456184858f0b220f142e18a89040a018c4f3811502d2178a006c07900ee01d400641c386120aec0e182788d730c2435c41c3935a04340e187888d732b1c53146a5921a1944628469d8d921b1c32a890d18a119f65418617933e28122e1c3090b1e164447b84f909f6042c66681891a2910e63aa8b9112b106f64d6810d032a06f43c4420f861e163a0c7c85709662162047cb0310c90236260857e80170234005831b117a0a42010ce2107f9002e0068a39004228a4151800b0e1615ac38f890d0d4900c62ae825704b2172c3e885f90a4611fa005c00d147200c42b4800b0e4100c60108a29001a0a8c51c400b811e002c01886bf088e063c4b3800d1472002c01886bf004228a463e8727159210e4258820f11ca1c040b78b6d1af216cc27a8ccd09ed10e60108a29001a28e463e872b0bba002c01088bd00ae0ab4361808d05220c6c0068a391452)) (q (ReplayFast.packedGroup 6 0x8c460182e3061a03d208cc85916fe208a05ec00902321e2405e411980ea0af44e340bd88220ad460b403f852a229c17d8c070e6d002605e803f00ea054c0048839100220cc418882f107e0e1c1fb81191576072436586cd0f6a205a004c0bd007e01d4233840f00122b1c20e829b100e38ac1de814b08861b1c48682b314ea272a14dc11906e6202405884010d6e186c3fc80c103362962004c03f017a119c14d81c900110a6e14d83e310dd0a6e21c829b084e0f745f6429b853623044d38a95101d10e61de886d0efa333a20ec46719f62b1c20e8807077a20742308868883b0464404801f103d04662138ade801300fc10581190012234a08cc03f017a119c0b78119081f21bc40a8b21112504660a7811910ea203c61988688233103c40389c102322072207c3f7081e02c440487ff0a0e109c2ec8b7e881f0ffc35686b7121a1944496827505ca0b9c1b3880918a2200a08ccb7f1b2e269205ec03f017a01d40a98031070e0464403886f077a1c2c436411982a600c41c383e30232204c5f688c087c720546c48dd48233054c01883870232109c1eecc3110110466018846702a60e1c5448119022a27dc5da83fd1af624cc4d3848718aa234c3cb83650e621cec0a7816f0b961944367801b0c42105c21f814301d90466018841d0d5a246c35886510d921cdc20a8417087e33d445285830726039409e84b105ca28ac08c82e11a0e05a42438794870f1f4c3cf8763100220cc418882f107e20f42138a6b0d961b243588937117a0bf42c1411593ee0ff408a880a850b0b8c53282dc846f01d40f18bb119fe299457c422b9c0620520a7c14f16be20020a7c2970542205a01fc075017a00fc0a7831b046e00c46538331132a10d411585a90962140c14281c919060f74383870f0d62177409183871b490f7652f87e31b950e1e5f08b450ffd0a165488bb6846f01d405e803f029e08dc61c8ca6846f01d405e803f029e0c6c6538331132a10d4641840f0b52140c1c386d90d62199411b83e3050a269c25a8de90e7238f45648b6f06c21ec21c3c6cb0e6e33d470c414f8b6216d41ee85b50b6210742d2831b0d620e1c1988339062a03e40a78119081e0f8c67a873d0bba10e471c884288730ffc1fe80b106c604546af880a881f28a441e8e3f152d0f8e40989f710d90e1e2da85b107c60c6c19886b1046e16d464185050cca16c401e8285056636c42b6838687c732ec41e43878d6208dc64185050cca0a146e98cab070e38f41b08122850b2f441738af304aa27ac402828510250f7636587371452269c70c4387900e202c402853d10250a6e409883d118221b2142c80f162620320f1c07503c6255201fc03f086e10d42068ce6807f16b42d785b10b6a140c01f829105121db406082930ade0acc142829b05af14b4297800a850b2244409883d10da37cc42f80b1070d00fe2d685b50b6216bc03a819b007e14b41f182850516030414d8891102620f4414885f052e395a14dccbb134e1cdc30a8d091ad2324c6b842858ae20a14207403f807e1f940658a57081d08de14d8866801300c4105807500120b5c2588467046e0f7459983f715aa14fa16bc07505ae002603881890ade002216bc20b039200c4233823705ae10e2233ce4910a510e601883dd90ea21a44498c3310710b5e0a58b3307ee0b5c40f882b12f2208a16bc3f704962dfc38386410d2a10e211bc80f10122f2c40a420b839200c427282d7041616c403a83dd1982186439683e109520e8c299805f076e01ec11b80f519fe35ba1eec07509ca05ec515837b070625dc50a42d785ae07a42b7807100e90b5e0e484e508de36cc6c98cc1001a0b5a1c3c14b07ee2aec4b886cb0d9a18544dd838701b10dc655d885484a702846b541c9839208a60cd80748393122c6f58031056600f40e4825304522f6c03a4367933e2aea14dc80d13ee20da091c843100627dc416405187322aaa018c29b00a212342db846916f200c400682af10de22a4429881d1086201c1de816f064200d4150814b19621672018c29b0062214a056c61501ad00c62db8b7908d20a6c028848d07ba1dbc3ef87ab10ca218c40e886f100e20c42238d0d077a02b401a82a102961b9c21f86cb0d921b6430a8a7f0caa0d9c06b8417024600c2115c58f12ee08aa017cca7005d0a6e234829b10aa21841b888050e36052c724843f001a1b1c420890d14990dc62db8b7885370a6c028848d07ba16dc1b882af12d222a43a0816719410dc62db89b505370f742db8b79158e16dc5bc8051091a0a6c40f8833003e202214dc3dd00a212342db8b7919f60dcc14d88170ffe109c357429b87ba014424685b716f233ec14d8801084e29bc502429b86e605f44808ba70db902b63ef876f02fa0a6c01a85350afa109c0a5843f0d961b1c36c86150cca2434543846701b21e345288371015a2dca1dfc4df09510ef62138862849f2194421881d0abe20c2028c5b70aee36fc02884f512ba093c15a83dd08d21f52127c5b70aee0a4c2ba8dbf077a01442c882e509ea257426f84b107ba165436d8411195e360c634824f1062219c1df8842849f0dcc12786df125a17746f688f31b7a200a657ccef10a51b6e2db805109ea257459386da97f3206412a88168db713dc2138321105a210c460880289ef0c8442240518b6e15dc15980508273) (ReplayFast.packedGroup 6 0x206a3bac107025d1c3e2888daa827304e4572800a85e7205c40e82f30ffd13d6417885305e62012274c1cd05c10e1e29483870b59088e111877c89030bfc49d42238afa39542748e0f167626e43ba85350ac61c843938729126e232c36785831a5a34f417f822308b61ec2111c57d09d2383c2b187290d9e1c9c465872112362cec3e88ab914ee0fb421487b5044613d43d842238902088c23e470b864a3802373cb390b0513a6452857d1caa26e43ba84110f621b9c0a58c310e1e0abc304843f1a7a108c21384250f4a16d46f28cad17e21c2c6a884e913e5229605e857d1caa1dd41578969123216d45f8870b0f121e94086842714621b9a2eac5d50dc51f8e21a8a448fab130c5288b7717fa1d423e8c4cf098221f23dec62314211ed625d887d09a237ea25dc4c3097637e23d8c867097621923bec8590976215a385c70b0efa20a415182951c1e1d6441e477d97e21c2c15182951c1e1c3c3acc78902191c2e3858bf105421b9a387cdf110691c2e41482a110251b9e40684bb10151b7e39b873112be24342b3859d084e21da097c12f01e9014e21e843f075e014a29bc50f0a6e349c5eb467d93261484633418182b20602334c521120510c62188c94824719f442588410cd2048c36f80df8822037a091c84310062aec05f86cb10321ac4091825384a60ffa36dc16f134919f642288430062213c33484870dce32b42da8851084e1b6c356891b0d62243436487370b3a19f421f46e7908600c44278669090e20b461580b117d6200a33ec3410b0502b605687368cd3210c422866910a219f440184270296230421f882d0d961b1c358890d0db616da33ec4110cd219f44278ca51bee037a33ec4110cfa037a334c847108219a442586e71006210c1b3c37306ce0ff2373c4110cd21b7c06f4669908e21144218031109e16d442083730d6a0ff425884bb0d5a212432889ab0a4a108c2d584150726330c33446df8dbe19f42d88c2e8dbf213c37387370dbd1b9e35886e71582211a373c48b1bd51b7e67a857f13b6062c258848b08e119f60e48851108a00c436f8745108e210433e8842870b2b244658545070a2a3a36fc4270b6d0f5e1eb82190be913261b984c904922c8c3828a3a8db70ff41b1884106e6211c2438dcf109226b4401814b087e1b1c4868a511bba2142035c417082a3964076806b073d19a621a8437143d18b605789ee811b1e1404685e9050e147c2cd45a39a5e33f22c2c4c905ee05fc60245158a2a34aa250c42d17e9116e48d845b07fd118e5d4846508c605dc551423d8942128c2858509047913d61c283fc80e701cc1ff44e9806a1cdc39d86b10c2a190436783ff07fa04a405080a706ca09f43e88c2889330fdc448441d8026107224bcb750931069602681a486c315f42c24339852a168a098c13302610c562248da2853f113c24b429d9086178c579401d854200720a6c2a1185902fe1508e56814b01d4052828d0516067c0cd8d770662329c60e80bf115239344d98789021a0a7c56b88d1196902fe03a80a5051a05ac1458ca7053a0c5419c8331033e307418d819b017a02fc0a683610f1203721b0c36109d221ac41d884d0cd22042274c14f0ace113c390871f0e56273c48d85dd17f2048c6628d411906200450c8bd910790d86433880d06c2212218ac4e907c10a76052828b051a01d46538d7700be0a7413c80bd053f234c1bd8ad708ea153c61c429d814a0a3403a819f183a0a2c65383311aee044c13e831511a202f456b88d2814b01d406580a50662020c0b58a671601029636d8075019201c422c80a51a8e200c4168a7b1085029606580c9081a030403a80a50b5e0a244e58cdb0a0614b40c9829d128e20da14ec29f05390f1e3898886853f0a7c12a892913e2219a14ec8010ffe203412a829d1251029603a81530636329c0528801053209543cb88070ace2f2439087290e562e5c40986630cba258c2ee88d1141235a46628d98814b0f1c05288b50f3e1d8c3e98833054a052c2b38bd90e521cac4f78a77107a258c36785dd015e10a44688d69088a1b7c1aa40a590620a6405288d109e90296173825505321eac3b788690aca29a447887210e56114405286630bba17145708b5d18e218b236dc075019201c405e80cb102221ac41d86db0cd2213236dc3310eb20a12334c29701620b9c12a826f0cd2248c4fb457589ca11a444a886d09ba224425885630e4e1ca456486cf0aea1b6c4db853f0a0635f457184231c4115d627284dd08d222542b1871f121a1c9c56484e901f612c42ba846909ba13942e089948aeb224443c87f70f861e1c44c8d7d08c22fbc2ba85408dbf1b6c2f5436f86de26da36dc3ad136d1abe2af88148b6f16643d48cbe8aeb0c942f5457381c6203a2afc80508ce2d8a234c469017914c60a588128a0f1cdc3208a7089eb21b44218bd9100d11a627382af183626bc4cb4467884e2022230c8991afa25ea21cc7c9187d0ad62138d0281c7104443a886910b60ad4449842701be374c43f87bd01c600ca15ac2b50b622caa15ac8691122216c06f8dd310fe2bac22383730d62247c39b816f0b06269c1728a3f1071037e06482b50f12043406f441d882e105407e835b1165103e4c8826c861f0524221420f861e15cc2b6820e86c30d8441b4387866a002a14dc3311bfa16ac1f28c5f0a62))))) (q (q (q (ReplayFast.packedGroup 6 0x13ee2b187271592062c4158b7f1132133426585630e521b3c3fd878b0f8e14da226c8970ac61c8449b8dd4870b225c0c885630e4224dc3aa4205912e06444498acf113106462df8897112606441028861070a116443783c59a8a26da1c2c8510ff61e2c3e3888503d2223443d8b3310de113c2b189b712162a3459e87270852096c12e8385048607ca1e0c363136e21ba1d4c4291b5d0dae1c083cf07aa105216fc44d041b096c4e7406f87de142403742058322225c41f8ceb0b7e31dc437885105ce225c2b387210cc62824137816f01560814442820d169a2232106c4e50c320e0c2c6420590a2225c2b387210cc62dd450487fb0f8e156459141918b7e0814446886f112e083444988850ac61c8448d83ff06d60b7c38f819101322cb21b5c86f01f602cc45d8309107d0b7e1498ceb054a0c2413d8815017213f20c8c88510de26dc43d859f05821fec3c587c70aca1c8439589671236198c32a85dd163a27bc05082df05ca163c27e810b0fd206442c28bfb0add064617282c10afa1fec3c5883f050231cc4a681f503220c6c1aa8cb71bc10b7e43789ef0142159439585dd0e42259c4db87fb0f161f1c16f883f061231cc2c784fd02de12c40858465129a113418d8a1318450b7e331891b12ce16146a6825718460ff2106c205111a16fc160889711261fec3c587c7158a139447b81e910f621bc172830b107e33ac2b383a511aa0f044db8b9713de1c8439384a70c3202cc33186551592140c0b78d1304da092412b856e840b16fc160889711261fec3c587c7040a22142e1887b10de20fc6758567172e27bc390871f0166246c32a83fd041a09a417b8b6b139e115c2b785cd07521ef2106c86f0b8633ac2b3872112360ff439585dd0e4e2b2432a883f13de02cc5cb887b05821fec3c587c7041a0c2c1d282df0ade115c12b8b3c85bf12545998e16841b1bbc43d8ac50ff61e2c3e3858f09fa12c427d810b092a0b7c11782e1063607ac0e6834f06a2054c12182490286014411e4205892a224c22c836b107e0c24188858f0b220f14031820d040a1ae21b5c44909661fec3c587c7053215944768a530e421c9c394872b0dde2b242ee836b0532159438f8449139d0dae0bb817f089212cc160825904d6099c2fd860d17260dac1d4850b0b9e391425145fb889212cc160814906a20d5c2fd831b0486039409282e30656073433d823d093e0f4c036460d889217c42f6864f0b960d6c3e684a30a1607622cfcd4b0b1915be2e885ed0c46172c1ad8a1088cf13043ea440d80f20e3419f8bec871b109c43a417395de2db20a2c0df10de218440a882b0ff61e2c3e38145006222640b988851a8a103404a417390560a840a5886f10c200d4243840d0c26102c06c80c1016220fc1578d9500ad051640a8861017e224a04ac2a1029600d4309863f0d021a4c364814508160364094838d12b210fc04a80c507aa0fc430686110b9217bc0b9822118411036018889910de246c49b89f7107e160c3d283fe8817052c15080d6871321e440f84c519190cbe16e832f065a002a19cc2af19210c5e15c8b1682331c343678aba82032aec40540b792361ac436487370afe386200ec01d0a062ccc05b846706e102de00e83170bc602dc08c8100816f007405b8317067226b44744119935210446ff8118862f0074282880d062e2aec42c4317803a141436489371a36007428285110d961b2449b88730afe133426586550d621fac3bd850f0582178c3c283ff07fa37ec2f484290c3a0c5c20a835b00d5007666880b70a0615cc449840d1122007441c89a70e6e1ac44fb8868803b02dc4cc82af0ae63344449814b0a061034448886910b6102c67887370e761ac436783fd07fe2bac2228389014209f46b5816f003a2092205cb8d0662102c4a1440d8b6232b4457831b0b62038c50b8c82816f334405b4101881a216a05bc503020202dc233c5b115ba2b943f141199c3621f205bc371016e1034233848b0f12141441180bf101a0464086883688cf02dc59d840d06e2141443e89e50bc510362828858816f0dc4443885b016e21fc4f48868816f140c1b88cd11126103423380b7055e20e2233ccd1014a224a206c331171a16ac2b7840d05150dc64488505111504065998892819f033c23381010d960dc2233c0cf0e761b3c1b84101819e21d442a881f07ee104440480350d2a0e441b186410afa167c2bf84b10db611d2067c4110e36033c40a8467101e201c54186cb0d921ac449b83ff0b06028417286bf0179033e208871b0f6a224c4128869084e00d408086b10c820ffc3be80a1055e1afc13e82e502de160c398873b121a1b3c2ce843f0636033c4c48bfe82031b2c39b87450b0615fc0fe81008f6b104438d8bcb0f6a1b2c51047b5905621bc358864113ee0ffc41f80a1055e1b6c13e471b8e36214c4028a6b0d961b24358893713ee0ffc2c1882f0f4b02843d241018942109c54187bb0efe04021b8c4110d5e0dc443a47b1944221823d2c2e50d7d1e46072841a83b710c42fa851f17d102de2b9812304aa1e444344001816e00040ed45138a2610bc49343e9884a0fa421e477d8ae627dc41c433985f604643be8b0c823314d44118339052a0bec2c1873d0bba302c08f873915920524411824b10b2046451d850f0a22132c2668dfa8efb1ce45648c9312ea) (q (ReplayFast.packedGroup 6 0x1f8a011cd2d004a1ecc37486990f4e008c0148bab0f5500963758647005e01940138023004a1e7c55a879b015a06c40b789b5055e22a2056c065005e2ad41498577122615e2012c6e912c61eac0178065004600945bc8de90f2e1e6c05880d4805f08ec3cb87bf046e02b43e381b305260a64151879f0f3603243808c19066200bc3f187a311a22efc3e141b38f7e02b43e380650aca1c9c4658d2d089e06ca11dc7bf054a008c012814b15ea159a11bc0ad0f8e1eec2b1806500521c9c4658a8f036726543db40ad815a1e9c0328027004600a42b187270d2e232c1c78b3512c2260424183e70f761edc3d9850309ba12242a840ad815a1e6a0d5c2b1138d02b61518065004e008c01485690e4e190c34b88cb036613cc4b08981090608ec3dd87b70f66140c26e85570f4e0f9c1c7406583561f0c05687bf004e008c180847b0f3601942d987bb11f229c2032c0ad0f7e11ec3cd84bb0f3e06ac3e182370f660c04013802300521f1c03287a306121594393892f119605bc4b086f50f6d019605685bf0f8e08dc3d984bb0f3e06ac3e1802905820c8454087b71b2601d42a6818900c911ee25d879f046e1ecc23d87971ad6028405683010f7e008c012896488f70aac23d43018f7e0a4c15282a30f2e11ec3cd4237815a1efc0138029121106ae05687bf004e00a4484857d015a1ecc0d58293014a16ea0d5c0ad0f7e009c01481ab0aca1c9c49d88cb05da34b424187a3089e140c5c688c70f6e10d411b41ab808212ec3cf87b30f5602b43df857d004e008c3a680290f8e16e418085650e421c9c48d89370c86232c3c289610f6e13744cd879b0b0615fc0d881ab05ca24740b7827f076228d225dc4bb0f8e02b43df82990aca1c8439389370d2e269c3e185b3166a1eea279c027005233e2180c0ad0f7e009c014850d060112ee3d58595015a00a401387bf053224fc3d985bb04c200942b387270e52232c4b189610ff21edc3cb848500561e8c241850300ea079c2794485856211ee4e38074815b009c01480ad0f6611ec3e384850f7625fc37486990f56275c3d34485890a02b43d980310f86009c01485d51301121623d87c7015a1ecc01380290f3e12ec3dd84850a2e1edc4c080310f861f1c37188cb126e1d1c28389410f45141e03a85071b89121622380270052121446587470b32141e21387ae897711ec3e380ad0f66009c19f850d12fe1f0c465800d0e8e17dc3d1447b815a1ecc01380290b6216d43e187bb154a27e2220c77903ce3572056c027004602b43cd84410f3e11ec3e385b10b6a1f0c3dd82950a0e269a23dc441015a12ec3cf879b004e00a414a847b0f76121c2bd89610f6e11a45b38b470e5a12a425685270ec115ee3cf85d50f8511ee01380230052143423d44bb88821e7c056879b004e008c01480310f76143414a847b8906235c5384441815a1e6c22087c70b6a1eec23d8797017e1e9a23dc0ad0eb111063d7842708f6121c22087ba88f70abc4d9807488832a143d340ad891637ac3cb81c90f86008c012814b1bb21e7c4d3829701590f8e19a8af900e906be0f38074811701f4197406990ea00c443b404593f2215a021c0410022008c45c404180d21fcc02087cf0fbe1f6c0218d3d0fce1b2c36481c90d6224dc3fb83ff0b06269c05082e50b161f4a021c37300860114020808b18ca2812044c07502ce11c2043c4b31825021646a830a808301043f982a30aca1ca43678d3c80d31c8c69e40658afa15d430c86f5094e0ed445f4041834601043fb80310fde1f6c05f80df0f95010602087ef0112022c69e86cd1592151403486950c8201043f78089010a022c69e86c90d9a24dc56489f90a8e1f9c25887db177a0e3c1b1847b00ca11d2034c0690fa601043f78089010e022c34186cb0e0e1514281850d0ff6110421185af06362d5c0de87ca80d3316c0d180df0c2a1f6c04387cb0fbe02c44ea406582de06ba020c089010e01043e9806505421f2c03485830e7a17741a980d186361c02034c2a10f960a4c0d182e5147e11340b3819480cb01043e981a300ca36d469c82e505da0c6c3eb8a3f17fe059c0d0807f045a0cba032c04100ca1a0a033c2af1249019632086150fa602240428087173606cc0b78193055e23bc13e80c1014203440ca87ca8083068c130829505f636d43418641159601043f582fb052a36d43418641168e05bc5cd404185f60a546da86830d2a1904032806700d20104022857b096212ec5cd816f07c6290a2bdc2fb052a314c6da43e386c62ef215ec89917ba38a20a2cc79087d003e15e88930b3e05140d1886f07c637fc44288611a8a0fdc50286b50992003a1f1c81507c6167c5b8814487c70af40a2848b1ca21b2c3d842bd8b3e0514018848d10de0af41f18999107d0af601881450b3e0af42bd459f90de05142cf883f0b9e0ae436586b10bf6182444c45fb828a07246a283fd10dd167e20881450b3e1b2c3648e51126e07246ea45cf90c2104440a883f10de051451080310b9e0b946a187370d6228144648d6b1109173e0a2883f0572263464088848b3f2054430886f07c600c4510459183e626022c6c869098a219227ec7bf0f06228a27dca11080511360ca864516b50f061528814870b09a41ff420587de109421e419190c2064444b8893040a22141c284b1089a20fc27d83c108e9) (ReplayFast.packedGroup 6 0xbbe6258580858f025443a800910e213140e4881f10e60074163883314be0ce438242c7812a007443a800910e215f40e48388812b072440f800910e200c443c809510660b1c0e4881f012a20cc0048871006221e403485b50a4a16ac177833102450bbe14a82ee812b0024438803110f2072440f877310aa0c1409183151012218c1b98941126e025218ac0690b6a26d2182c06905eb16d41608473070d041e08488dc81eb09ec13c89ed05c2022c08380f4858f3954607406990c601a443c82c71012003c0e4881f18620a840a582f510660c1409140cf819e331a182c2af0392207c40482a1001222a44a582e5060a1b9c64786b8858f072406f4069801e0c540de800d0246158403488090392207c1908b57058e19fa18ac83310aa072440f800910e2007c06f8808853716746308325046d0726431831510ea123414d887903922024004887110aa0c5c4d68832862f0dcc4d38e4f0e6d0c5614d8879001221c4262853d10a90a6e0d1856100d2215414d85b1001e002451c887085370724617880883930724419829b10f20034091856100d2215418a800f0a1a36a455d4315839220cc42a831708460a6c43c800d0ac201a42d8800910e20c5419d8872862f0c5c365829b10f215845a18068862f00244388447039220cc15c86d90d62364442a429b90aa0724419800910e21dcc14d88751bca003c223853d13c6134418b86cb0d921b1c53f8937121a19f42fc8287192e166c2918236862f14f4268844713c6052c1b98a6b17820ff435686b1121a1cdc2dd828718690a6e00489a910e10726058800910e2158442a8b8912361b244c38879157601a2004c855053620cc00481c9001e16d443a80db103e072c05f880881b7062c18b81c7007a036c46d43dd8a06311a14dc1c9001e00242d88879039616a440441cb8822374c06f41c9839221d42438beb039507260e48595001214d42de42278e5a281a0e5c809001207242ca85bd10c621e46188833090e019c14d8dd91065071e0c5848b0572071c0e582270eba28fa14dc48b1bd6218c0e483dd10f1072605e800d0246158403481c9103e215439f85610a1a01a2004cb79101237a4004887910aa158403480bf103d00266f4829b0b5a2de40678969001116b62438b27195a202441985a99862218a14dc29b0b5a00c443c868510120e1c17688630b061cdc35889f71bbe20ca1c3c1231a0a0e1c2d44685970a16b64ca801d10ea0a6c2d6831b16f2202442a8de9103e1a145ab429b884626544398de9103e1c0c09183310b560f9423988750536317c43c87e519262ffc4194473866216ac1f28b8b08e604dc09987f48e071c0c01884871bbe21e45938833178a29b440447039bd2207c4ca8875003a2de442a880907ee2dfc0a58b0a867726ac3f685a9067616b237ec50b00a11bd6685823a8817052c150840b18220362375c1d503a20142374c04f0d190cee19d852d0bf51b6e171822d18291a6634c839e86771e6419d44d983621bf426c46d18e1228f2361c58b0e051ae618d828887e705240a183f28aab01fc29485548d0b1a145bf46a1830a18d234dc16704f917661fb85d914791a6632f83008bf70cdc3614239847211d223eca6b10150bc60a185c8854f0bc4410421d9066298c42241a7834e0856227850d054e16643a2874314fe1bbc23e83cf0f41069e4568a5b137a08545fb812b047618dc2868c010afe1cdc39c8a7f12be2b243d685650a8205740d38198842b113c28682150e8e254449e821d0bf633b210ac50d1592232c2a082150f5901de00e80768cf7243c4e64647844615fa03bc0771111191644a8a2d110119060648e13146d184e2888dc6805b0ab4016460d8986130401745fb9a021c122fccc1f0f0a00ba2fac5c91c69120e24186228be30be4706459187ce00ba020c237005d008e01180410b2113f602084fc8bdf010448e456f804601042b740958082008c04a44678082119a29bc041004614da029c0230082014a0edc0230082076a2f6c02300821c3a11ec041004608f2028c04100460142231c0410046118a1ebc04100460f5a2d1c0410046168a20ec0230082107222dc0230082116a046c023008202320d2c041034917ae0118b4e8bd3010464545d58046010454f45d38082008c5dc41f3804601040f945d18046010461145cf8082390a1f9c02300820fca139c023008209ca2e6c023008237422e5c04116e500e602080388b93008c02085ea8b8f008c62b45c5804601045ac42878046010414345bb8082008c69845b98046010459b451f8046010428f428180820a022cfc041004622aa2c5c02300822ca22bdc0231241156601180410ab115de01186d08aa70104350435d80820d722a8c04117f9125e0208023092d149e02080230ea5141e0118041173113ce0118041174912ee011875e800f008c00344838046173223dc0230b8d11a601185ca87cf008c2e2430180460104450423b804601042fc42378082008c2fa4207804601042e941bf804601042f7406d8046010403641b3808217420d8c0410be1013e020804e81ab01042f6406580821722017c0410bd100a601180410d35009e441886d1ca6247a012c2231539008e0178065004e00a4011844f088e1edc3d98469004a120c28180ad0f8e14343dd8487168e154c2bb81bf040d02b62d585a91952))) (q (q (ReplayFast.packedGroup 6 0x27240a4814b179d049e17382550d061a04332865304de0b3c4e4821f024e025c07e819a86fb21d4160838908460df21c4c38910e90e3600489cd10ed0e260048877053215943908bc502b621e21c3c09717a50df600488770532159442287210e3e2f1448688790f5221ec1b3c5b315d20d963f1815b82b623442fd436184860d021aec0090aca21da1a6c86d140621aa1a0c06d18810b1e09482c684eb12ec221401b934e227417d801b04ea105c20a8aa101fa0f4c09f433387b6234216cc3350666002c29484df11a20f7c25582d90b1d0cfe30f8262865330e4578800b0fc637320dac5390bda047e1a7811f06ad005638088308023004400a81b4864f062c179ca010a9109de29787e284cf01b432d41f981721e520b8c3950829053e4b981f90dad051e0a48a98827f269c39886510b3a0c9417d80270c3e105c1318c5d04b203b209cc43117de08da08ac4690d3d038e1cf8a10816f181c11d40818ca2105a022ca6b0ae500ce0198009027202dc0408dbb0b6a0bd44b480450245020609c80e3027e051c04089870229051e01983150b061cdc35883ff01421a8403a413f816e04e4071848f133204fa05bc13901c600cc2be80b70b6a15c40a3813f115205bc18a8361070e101c6b3413f8102045409f8e090d6e13142ee8cb31819051e01980b70ae216d409c803d0ada36c403a4045829e011205bc033016e2e2c61c84ea816f038c019899504462cec09c857d003a04fc05b8aeb07fe191c65d80a10e6e1ce4157827d0db22b240b78a3d08ca215a09fc277022904e624280de821b0a4c05240e3817a00cc15780a481b70acc052404585e613d46798cf50e6e1cec39e86b10c2a1b3c2ee804512660ff464383a9084a0d940e4880100362ed46bd85d2808b01145d68a98808b09544d382fb118230ac39b8731081e1ffc40280ab0d6219440bc8171190e10741fe4033806614d40078009008a0abc1308427027e167463084311b861b2421f8b8f068208ec2c186070e6e1cc439d86b10ca21b3c1ff841714d62d9404b80b4808b003c00484270e9e00cc02284270e9e048c29a876301b61d0c3a486cf0271036e2ce85990636140c4fd87b900e901e62908026808b269c17d8731154224343288c610862105420b83d30602187c1318c2a8067003c2be807904c20abc004842701c600cc09180db0d3a0114569859d0c120c9c1948a85087e2d8411b877f0ae621fc0a3802f09a214f2071c57d019d01e603c8731121a1cdc358800f0012254c3be407980f215f407185bd16f1038e2c1857f03fa0024007810d01c6216a03cc00f0afa099c2bf858303fa01e4004842701c6216c41788050a1a25b44fb40e3801e00242138a850efe15cc3be86ad12361ac448686c906ba2b4c63084a1046d01e600780e308220cfc6ff885700f22a12133c00f0e761b3c13380e3082237fc34e840d1505099e39d86cf0e6e1ac400780090efa1abc21389f713cd098e04b80fd01d901163a287430e921ac449b86cf15d62a0c022419b81de058e30f8300827f1d143a187490d621b3c4998139887e052c22d410d884e14345428599100a206c3a287430e8e1ac453f89370caa2b241fe83ff02c6199c58d80a70839020641c8801105e20c41b3883480cf1d0c32a87450d620ffc07e8416804f10c46308300803f02f40138789021a007a013c13910be019c44183891bee007e436813900ce394c42f888311321e1c409803d004e20f46f9801f0162100435686b30d6e23ac46185dd071a2e74223825704b205bc0bf826704c602040c9897f130211fc1be852308f607cc32c813f064a09341a6408185660a240e2831b0101043e0cd810e804f0abc45480671106111c0b78026879b0acc45443b9940a21b21c4c89110da185c1c4438d90da019c44184470e21094e1e682371a65019e1c6848717d6204c1c6848702722fb4129886d1182019c41e4253871a04e46fb881310da2fb453588c10d9620f43588252871b217c448813911322fb4542438997da2a0a1c3c389147e09f41c381130662020c4a181a1025e33fa1c4c9ed02ce2ffc2d284af09520ee4280416782ce06821c3ca3f04fa044c65a8d5d0632265c296820315850cee19887b882730cec2da81390a5214ac3f18d5482730cec2da8c3902710cee1c3833b10da38644cf8e5c870f224442f878710da0e1c0e588831cba1ad4264891b098e1b2429b438790be224443684990396217c4418e5d1ca61ad426486b3098e2b245bf8c6486770cec414881310be02fc448433b891637ac409886d1bb220f44fb891b0d9236ec70c43399a42151218bc109025d0c5617282ed0d7e048c198897d0eea250a182c31b059d0bbe05580b30b210b1e11b860c839300d41dd81c908150aee286838c8393183c11d409585fa326449c40698012158c43b4009857621e41638873012a21d400488710392207c034801d157e20cc2d8848f19590b1e03482bb10f216c44ca42bb812a21d40e4881f0496002443884c50ee615fc39c873b0e7a2b2436785dd14be2b6c1fa82c705762022163c2a114d60bbc604849b05fa019411285768577025443a800910e213142bf87370db2072440f803f1066255c0b78a3f012a21d40048871098a15fc39b86d90392207c01f8833057615f44ab816f0e722b2452f8503058e09f405c844100e9) (ReplayFast.packedGroup 6 0x12c43c408d8296002443b82a500321dcc2b3893b0dbe1ca439582fd0d9e17741aa821900d316ec626857e8097052c0048877054a09842be85670e521cac4b186cf0bba0d541a8821907ae07d432b86750d4e0c0c0258103088a14ec4e983f880c3002443b80f510f20ab4000884500d228341d2845900c2207c15180190ee62a742b38c9d0e421c7c394872b0e0224dc48686cf0bba0c6c3c28b8f1842167404685bb0a2a17ba07ac2ad000221140348061061a0624226406980c20ab4000884500d20c2407a406981fe21c2030c061031621c403480ff823a21e2034c061031621c41568001108a0c2413d80a110c601a4390891b151501861568001108a018439b895f0336348c43c406184f2000442282e50612160c43c4001801221dc00082a3054a207c24288088003002443b8001106603fc43c801906420b043b988630ace1c8438f87290e56327448d8653121a1b3c2ee85f70f52140c08d814d10120ab40ca83170292063402f8061074a13fc0f6834f05d200bc28f8a3310e507b6190857b0692187c03281ed05a5063615688bf1722063218bc35106aa111417282e905d60f5c13d802f01420eb4202414d86421dcc0a58a4906aa111417482eb07ae00bc1f888548237002443b80190ace1c7c48687a90bee1cac2ee8c9d0e42218c190877310e2046c0a58a4906aa0ba417583d7005e0dd4591411b8032002443b85670e3e24343d483210bee000441980ff10f2202424282ad032a140c5bb82bb089a21cc0b583be8033053443c819b0e4224dc4a080191066046c438814d10f221ec0cd8721126e002443b884506620c5c404858314ee0b942118c0312fa2e346358d8d18f631244d1431790f60064419814d10f2066c390893714e609ba0a6c0191066046c438814d108a21ec1ae880906ce21d418b881f06fb062c15588a886bb21ec00c8833023621c41a3c2ad01490c5e0048877054a15ac39585dd0e521b3c3938ac90296002443b877312b62d5418d85eb08860f74566414d803220cc08d887110f6002443b83090b8616cc43a833112fa09bc6c688090ac635ac6248c730e4e207c0b78643029a064c3ee430d861209fc05c84f909aa11d2179c45f138909be1568331172225f4097828a8237002443b88630236158a08ec00910ee218c08e856702371c8448d871907f903fe5e3819a803309bc43c800910ee0a6443d8019089e046c17988750aca141425b87210e4e1bbc4658a8f116e064c4948001108a1dcc12b825906620a4407f81cd094a0f3c1af811507390bce000817d1089046e00488770002211414c877305e6096408d817d10e90bce0048877053224a20bec5b30651046e22785650a0a3904390872707ea0fbc37788cb0f42127c54788b706be0e740ae8114803321ec439801902fa00041098844803321ec004887700022114137887910e60b6443a8019053215943938ac90c261cac2ee877306160e94179850305ae14fc2a0811b07de17241a085f085e70004422830d06161da443d8001108a1de425381e50742231c005401984de006442a417d800221141f182d6803312c443c800910ee0004422829910f6159c393872915921b3c00c82e514960cc443a83f7087a1114211834915fe2f9a00cc00910ee0a642b3872b0bba1ca436787270d2e190c564887310f221ec00c82f3009a0fc41d88c4d157210f41c8838b02860f5421986c10d8a19c42f38207006e0e9c120834f035a08940be8acd09a5006600488770532159c39585dd0e521b3c2f881490636006461e88748033149400c42f3801221dc43988790002211443d877310c60bcc43a82d98a4a16cc16c85aa85e70a642b3872b0bba1c9c56483f70e3a13644b9824919ca047c288850f068109d612c846884df1ccc0cd422190e6113c43d842b10e6145c2cd8b1f094a1d44651822106be0e7432f8552843f0fd44a741e780ea079c1f0421398062e340f287e282db05b44e241ef855a25346c68c72836b0cbc18b82e283370d7408ec00910ee0474151881e8307280413c411d823a060c438818b00120bcc43b4183801221dc43187730ac61c84394891b126e1b3c60f89e1098a133c2c182ff068e0ff402783730d560512090c4470cfa168a08ec00910ee0a6441940ff85ba0b8c186812e81df08c411a88dd05ba0c5c1484087862e0b72000c121010e0e3439486cf00020d145a9844480030b9c09082c1010e13dc43d831b071a1cac2ee800910ee0a641ab8001084610ec71385ae80030e3439080ef010e0c7418f800910ee198c504829904aa0b9c137872b0bba1c9c564865302421dcc1ab80ff0296047440f878d0976151456d82550f1a0a64173826f0a0a06d428786050c921714000411d86ae03fc22c8773034604740fd81ef0a820b541c385ec823b12ec2a28547036a187c3178ce881df021c18e831f001221dc14c825505ce0e34390866304de282439486cf0e4e2b24090877310e205fc07780ff068a12ec2a3845d0cb903be3b98b6504e9021e173800910ee0a641c6872b0bba0d4412a87210cc609bc07f8121168a0d3c6388a090ca61dcc16789c902ae047404b82130c9a03bc31086230c6206cc0df818307d61424043412185ce0954160800910ee0a641be887b09ee19ec2fb87a9122a049c1a8834f02420f5c301838d0e42198c329826f092e)) (q (ReplayFast.packedGroup 6 0x4ba05ec331008b02f40f08044817b04d4142407d92fa36346244045801a1f8c5c68dfd019638ec0054033866200cc0228b8d00fa0a140f087e280fb0cc403e82910db601f40228b8d01ca108c006833105160a4c44a856b0e42195420b800080fb01145c680c9001a108c3008894808b00cc1988285001a00cc118800b0a520f9470a403f801a1702019c33100fa01ec0198137036a2e346aa80cf18be152c2a6847080670cc41488033171a138c0998c7480670034198828b05260a440c988951116140c4a440318372070200fc00d19c500760f2832d0339006e0068783109a222407580e7011900663ce883c801f0644006c0bd037a02fc00780db003a00344298e2b10ce201c432886900362ae2006c019017e003c06d8001006210a421282b9007e2cec00e800d024600cc00f85b1062229542bc820f00c60e941e6816f008a216c530887e808b01140a68a6110161ddc55d86cb0d9a1ac456483ff015e1732022c045100a1dac42c885708ca1b5436e86ed124604b408d404595fa28f408c880a806302fc007801d01b6006415c803f006216c452a80df0af20c441078063074a000459d800d024604740a68165008a267c575416587ee2a0c36586c90d9a1ac432a8ac91266281420b841517be151443e80e9073217220a6c18f10b5047608e88050ed62164535858b0d8d047635a85d910fd037e429886710ca21a425985d88063007c655803315521b24667400f8032003409180311bca007c0078033077a1d3a06dc019007a071a00cc0df0032007c0068033017e0a7200cc0bf0062007400c811d001d02fe0068123000206f405f8031003e00cc40380db05da052c6f28a99084e003a05fc00d037a02fc01f89950b62007c01989db100e21a46878c26817f06f46ec820b017d00fe000800f084e0034091814d0b6e1d143a486b10d9e00fc575414d90d2343c573413b82760b5a094c14905e104760008427001a048c2cc87490d9e09442af411b893e1bac24e4019855e16c400c857881bf00c400f80db80660034091881d10a6250439b873b0e7a185434a86cf0bba037c40382a1006a289409481c8819f05a410040bf803e00cc05f403f887a10fc1fb8e32803712cc3684015905e2dfc40b400d801a007c00a800f0236036c019881d00020ef40678831052a269c398873d121a19442ee801b007e05bc6868869168e2192067c0db055e033c208801988120062067c00d002a036c06782af023626644b480df090e153c2a68aed0e81033e067801e802b003400f803301b60cc417a8869023a1cf42ee803f1062005418a8e0a807f00cc40e803f05f621940e582d0823b00cc4d38583062a20c208dc0db001a007c019881d0236047417a8868823b00cc43384b502e62ac208dc0db001a003c00f803300020ef4007803310ce00cc06f8807029610fc363890d15f502fe40e886910a602fc40340db801a007c019811b01b621943b7800105820bd400783bd023a05346278583183e0bfc03280790e921b3c21f814b1bee201a0a6c7310e762434367859d087e0c6c0a5813f802a201a08ec2fb134e2a8454c87310a420524486813f0686167208dc01f0066036c4328869098a15fc39b8a7f19ba007c01980db10ca111c15980830326381c23f85030fc62e3206dc5610236036c04a411b803e00cc1de85951bd2007c019811b091616f45508503162a35d208dc03305ca0bec6408830801b003405e40ff82860c941a840ef8246213204ac00f112d02361cd83950b2101e603c859880c30a6461d405785ca0c2c1ab83a5029200ba025c37f00470fcc2224019851a327c02b400980ca2d42000c00910ee012c4198001140621e2000c00910ee012c4198299000200641c687210e3e259c331890d192e2b4c61b83010c920184223808d092a0254011825702ee059453c81dc804700640258833071a1c7c04a8773121a325c61b8061088e1c9c46589cf04b2008c42a4095811a1254004887700c200640258833071a1c7c48687290d9e1c8433189670afa1dcc04a859d153603bc223829904ae05dc5988a7916ca233c1d885ca812b01840258833071a1c845fd8019001221dc030804b10660e3438f890d192e30dc569823b0c6e0c0439585dd0e4e232c390866312ce0a643b9809501de17c42cd8527033103be0c9804b10660e3438f890d0012006461b8ad3192e0c6c37a82910512068c6424095888e0a6453c814f02fe09642cb88cf08f60d644c1408d80c200640258833071a1c7c4868c97186e2b4c18086490e4e232c39086ef12ce00042ca887314a210843d6821b044101860048019009620cc1c6871f121a325c61b8ad3047618dc180865f0e4e232c39086ef000221142ca887100c2166c18d808d10e6113c04a80ef0f5a06640ae8005143503be0d182bf19a902560648b8705210236272807503ce1ee45be8a2b13b203bc2a6853280c300644388061000221142818517057621cc2778069835e12a2030c04b10660e3438f890d0002211400c8a51160621ca025c00910ee018440482a511fa0184404814b001221dc15280190ee624340258323011a21e42b387210e521cac49b86cf0bba0254034843e811b2434025831b000221144a68261043a0c24030808d03de03d60b48074811b363413d404b8032325c0308809000216742cd8915011a) (ReplayFast.packedGroup 6 0x256c411405f932a018c29682d70b4a1db406380cb05160aac0b381a103de05ac25683a300be054407b813a80c71f8c2d78b8d0bf60f8403a84a70122077c1d08063199a34d205ec01d06ce088c0a3836701790606214804282ab048c08e84b30171023e0478868815b048c25a811c80671bbc32a855d09460b3420d4019905e0674056801d1072006441a80eb0066159439585dd0e521b3c3938697159235843b180010252140c2878511030e108c21485af0bda08dc18d862f029e055412585390302294a0aacc4502a9061e1fb899d041e0c3c0a18186833b006407580330aca1c846b0865c830f08dc0aac5e9147502b60758019006602b4012883c815b0064019836701d620d46b0883911d236142b2814114a61c84393815512ce2b246a7803914be18ca019c19d01d500660568033003105f622783a718dd045e22785191205006600c85b309de2af44d08977022e283c0f083fb0aae14ac1b24019803203aa019c0ad003a05f4019412987ee2b342a28243030e0dfc107842904761794222812902962e4c69d418787ee3394566838f04260e2a056c0eb107206ac417856b0e521b3c393869715920fdc05681a304160e3c1c5818719ca084e5c98bf2830f03ac41c81ab0ad61c8449b87271196082c5478187106d082e41780eb107206ac2b587290d9e1c9c5648721126e0dfc10988e9030f082c0c3421387ee03ac3b1854510620dbc0948444841f0fdc2218b610251061e056850311d2083c23a818700e902b641780eb107206ac2b5872715920fdc40b80ad002a241428188e90962083e66084a6841712c42bf8574815b205c41c8adb159a12c428188e9095202b43968619007d080e4e885828403065411987008073012401c41a78376378a0d2c4b5034d011e009856e8073011c0d24011802200e20fac461023107ae235846283c316cc19941dd853216120e5c01305dd071e00b85d08383158c08c41bd85560f0a0ddcb69024506e64838130836b1f1409941ab853206720cfc931000106763e482a5090a20020cdc83d053204620c8c0c905620a320c7c11d17ce04220c6c0c9051d00360068bc2831300341a64177801a13f20b9c00d0f0105a6006855a82cb00346354147801a383a09bc00d1a2104d600682be826700344134131801a1e0a097c00d0b7d048e0068888823b00344474119801a2252084c00d10b9041e006886a81d7003441d40df801a204206dc00d092502e60068880810f003444a801d012a021c044c4270001021e00e80950e9e03bc581800d10d602043c184950a6a1d0c3a489370d9e15fc2c1843d05fa0ebc2f78b2308b238ba040c2ff028d017666f8444803b007402e8089010e020405c40bf8296051205cc0b9017a0aac4df89371282370c42140bd9106354c43640b98f3a213c441883d04aa111c597401d811214945c6801d0fc501760068087112a0204440805d109a250439b86b110ba2814435405d8a4a375c006852500ba0ca40438895171a00043f180bd03ca318c17284ab01ca160c1c986fb0831022602e8525011202e40f284a88173003405c85250102021c2d78423017e1c0406d8895109a309440840db94ee349440989fd100502fe00680bf107620f441687c913f902fe00680bf19ea1cdc332895f1632220439a884c817f003444a884f1106233441440b9866e022604487e30a4a16bc2fd805d0a4a01d41f084a703be0f642aa4089801a02042484083801a209c40882a1017d017604484e10962021c040808300ba03ec05c807503562c6421c824f0e42220c2ea883c81730ab405c81950d3601d2041c00d09c203ec0438081000214d404180db0f0e2254441853110260a9452087210e521cac48d86cf0bba053c1dc8a77088a31fc212800881b7003400080810962022404184e101f614d42bf87370e761cf4358895f0d9e17742b187831102213440882ed02960d4c435843f088a14f41d48b1d084a051400486a7047e08da041c5250636020c2d740bf801a22544268bd910210226292808909c102f63f185a7160902265c68213020e1f8a043c4df149616cc644808705b2149408b8313040628ca043c4df0b6614942c7892b117e0edc25340818a4a0204041c437086a078a040c52509ba129c2d78cc116f60cd40f381e280bb0034292885d132a16cc44a805d0b5e2e34426886b05da160c39b86b107fa0d8c5bd8e2e80bb00344ca85b3112a16543c184230fc6169c32082110e02209c41d8d110b062a6414a89350e6e05240a186810d9219945b0843d07da08dc0df802f0cf22d2c1958c2080b7003453f895f0aca156a022c04500b6067c03a405b808a01fc0198331036a08b41188083171a0a4c21180c900b60094300405b801a00cc022807f066206d41188b8d0192108c44a8e0f10222aa453640458662016c0228c1500ba021a02dc331052208a4006833105160a4c14881930066068459d816b16020a1417182e502662e34281805b1112289c322405b96762512019c331017a0a440198b01180608b40d080bd06620a440198b01180608b458880cf037611c2019c331017a0a44019816b045a0b6c60a403380660cc41718131050900ce19882e3021202f414884f100661f8c02d8088806700cc05e80e505ca0cc41488235171a108c000858301021cc205ec0bd00e9017660a81eb00ba)))) (q (q (ReplayFast.packedGroup 6 0x122408480af820e04cc2be8001008a03bc4a087370e761cf435886150d9e17741fe83a906c6389401680df03922ae41e58a6a8117048c22782fb040501ce1bd83831c39016e091801b089e18a43a28afb0001010e1d28163163d006e04580df00b604cc150801b029601ec091810700e603ac01580b1015e010c1d783b112e102be0fd81fd131e3262021c0951862096402180fe80e7006c04a855d00f602e40918073015a04740978119097212dc06b40738a6a022c08380df00b604cc150801b012a052c03d8123026201cc3438b7703fa1d143a187490e961ac449b86cf0bba31341aa8241010604b407a40838b7629aa039c01b012a0034130808b020e016c09980df024604c418d832101de020c08c8073006a0422041c94d01ca02f40004073864a0c8c19082a1029601cc05780990c1a097c11b815f0856175a02dc01b012a022c06f807b0172048c09884b100b602b426184c10912041c61880eb031611dc1b183fd0d5a246c358890d0d921cdc5c7828716ed016e00d808b00b603ac08380df012a0224460405b820e01ec08c801b012a02e40c5800d1a4603bc2fb8d6b0e8a028435883fe80b30c2413d82791b1a038200dc0590002006c21284290116037c03d8123020e02ec02d857d008a020c077825d04b6250418e82c902ee1cc41cd86510835016e09982a10296048c098811906ce047425c84b700b6065c11b81bf01ee184405783ff0d6e186c069809b0189016e099811d054204c40b4805b0dc61a0c48d8b5716aa0ffc1618103050102ee05c8261026a029202cc01b0846022c06f855d00f6041c05d825513ee03bc35686b706622e34475861b0a061fe40608058817702e41be80ea8037000404580df029601ec05c8107017629ac05080b10d921b4c07586550bba35ac20b8415026603941508c9900360114198894c8117041c03d80f30232051c04a80b9024605ac0a681f703f607c40c3808b07fa0d8c1ff80a109622ddc3a585dd12e60a4c13280eb1c4a09f40c5802c830f02542ae812306360c8c1928b5b14ba0324380829302660a44075819304ae096400681870c7a06b20c3c90d11d61bb45698961094a0d7c0bb416b8aba048c1d283ab07620ff4356890d0dda00345bb85f7094a0c6c0778163839a0c2c16e414d82320254066855d0172058c07f80eb029a14d409780d78b86035c077414d8262136c07a86f90dfe19c40a4814d0cda1d143a4874b0d621b3c2ee83ff16ca040c216842b06a20d4c1808241055103fe04a813104aa095c12c80ff0a6a2ddc07a87450d6235ea07fc095023a25443a287430d62195407f800082c7025418d80c90522064c00084270bad03ce0a38095024604c426180f304ae09644d387370e621cec358890d0d9e35ec64b8b77171e0c8c27940f3812a048c07582ad0e0203cc6f3414780f602e40a38163068e03aa0b1c57d0aba2ab40a8c04501dd051e000807b0172048c08c834701d6095412b825901de0cc4064836716b60a4408e8293032612e425b816900b61b8c35e891b01ff35ec1ff804707f903de25c84b7005d03d602786ff09b503ce3a287430d6224dc6e183ff0b0609a407540bd884e11b42cc407b82a203dc0838123017a025422c8147097e12f4224813101e601ec12b8b770e8a1d0c3a586b114fe1bbc2ee83ff04d2099405981cb01fe0d3c1a881b1005e147c32788e3094a0e5c1af80cb074e258203dc4b1024612f425f8459028e02f408380f702a203cc077809501d61f6403d8c730142022c1ff407b81de03ac184807b0e2a0386170822f019d022e07086ac80f701ec067808a81e703bc04a81230636058c07980eb06120ab453180f504f103ce098825704b20c94191816b019608dc0df802f0c4635ec05982f912361ac42f986c901e6109c5b2416b8a3a10ac2cc87450e861ac43778d7b036200bc32783e703b20e5c46c4163863603bc22c80df02aa03ac12c8043864a0c8c4608043084e10ac0b180f2808702c414b814b064a0c8c46089f700e610ac35b804305f204120aac30914c625346c6827b04fe0aac4f64151817a025407b8123097e1124314874516ee0254091800d11ea10ac21684490cba1b8c31486f10d760c8c180864902a207640ae87ac82a30c0432f844911b2286c1af8750829b325c28f859a81ef048c05e84bf097a03da0a0c1d702ed02ee05d8a6a81ef0254091844901af04c400084270f52023c3a140cb8292050c02040bd88b2051c1b38154803703bc12d801a811f1954047839b0829023e32a865d082e096c2dc4063817a0064000808f04220cdc1008be501ee01fc59d8155029a140c11a823117420a4453182930182018c443877f101e21fc4258825029615a40a084bf0e421ca439586ef12c6177406b81a906aa0d5c18f82c505d60144252406382aa018c3bb880b108e20842b5895b0e4e1cac56485dd159a17ac5aa4063819612cc03185650ef6208c42487270e56092c56485dd06ae17ac2a2414d80fe0cdc5f285af084608040aa8d250ad61ca4367847d019610fa03fc07b00fe14bc0f1408f817a006404780f7995600fc4ca408f8962017c07b81550ac61c84394891b0d9e023a080c0af0011023e047814d140a040457540f782aa06540c9808f029a158c39087271236232c5028e1115d5032e6b684b30296203a031c4b3101a) (q (ReplayFast.packedGroup 6 0xff41b1808908de1864244872d197205ec0ae83e10a9a02141974089835603f42b3406792360ff41b68bfb0906022202ac04b0356159c38f890d000201dc00484df092a109c2cc850300d2008402a404b8012019c0f48001009602542138077011603bc6c98a4d0f261d0c1c98c9a80cf012c05c80010096041c04a842704c2002424a808b01de293457387450e861d2403386b10caa1b3c1ff83fd163a105c20a8a6b06da025c1e4839f016a182c351408b8002012c0838095084e0c2435286ad0d8e0ffc53580a10b26037a025c00900ee022c437804b01ea17fc1e2404b811621bc03b800909be159c390891b07fa0d8c0258e2500e9012e000808b10de159c390891b07fa1ca436786550e3e27bc3c582610012125403b8885163a0db405b885105be012c20a8417087a0f241cf80970229012e2b3872112360ff41b68b1d0e3a1ca436783a90e56177438f89ef0f1614d421280f1088e2cf402580990c061a9c05f80b4816f022c43785670e42246c4428b1d0e5617744f780a10f160c2413d82ad102a052c09680c28043109c390871f0e52327448d8655121a1b3c01083fd082a31845f7835b0d31022e0008009092a022c04ec427167e109c03c87450e861d2435886550d9e00841ff83fd082a105c1d4843d06b61a24131408b8ac61c7c4868261084e24c418d8a77027d016e0a782370372135c017402782920bac1a840098012048c03b805b020e02540988001084e009c075800d15f6022c47a87430e920374016c6cf0751009e04a8427024600342278afb011602f43a180ef01ca1bbc18484e9093d00260008077001213bc013809d10de22342b188510a6a1c84393871f0e521cac48d86551196258c36785dd07fe0ff41d480a106c6113c3898d4118ee097412d8e251ad620ac345802d14ee10545ef80b5073202da016c82b07521e2c212802d0476081c40a84690d56052c0e48b95028902762b1802701ee000202ac0551085009e0048027013a159c0d581b101e90276013800110de22343c582c100ee002427787210e4e1ca4395891b0e26232c36785dd07fe0ff41d480a106c6027441f838504ae03740d5842513ee20546bd80d302fa0d02069c351069e04f406940dd8caa1054044839b02d61882069c78b084a034c41582450482141a069c0c90912064415880dd08ed0276390891b07fe028439486cf07521cac2ee87271196223432a878b058206c41848d8b18e620ac07082ad01ca20543458417083604b40288425048a0d0424d40278582000403b800909de009c5a080790e8a1ac44af83fd0ace31f41b181ab01a6208a03cc427126201e4218861f01121b243908ab7087d022648d8088804f00046ba86e48013009c0838001012a02e403b805b0a6a109c0918131001a2bec47a86b5017a1d143a1874900ce027435886ef0d9e2c741fe829f18020ea421e836d001205840e78176804f158c01380fd90de2214390891b140a2182078c149020605141ab83510d4e085c11b40d792ce108448d844917f6197412c81c7080209ac47f409f8e5617743908967013d030e130857d0582065c18d80c2813f12fc50e88e4811319541ff8263082d009e2b1809f01121c7c48685990e42195448d84310f52035c432887d0a3a009c1ff40d7813e02242ef859f10cd027e2b180890e3e243404f8a5110f9030e0a7828106a1027e38f890d01122cec06b8cd30bbe31843bd87290d9e2d943d4872711961cac390859d192e19f40ce81bf047606ac41b86230c2204045fd80f10186141c04f817f08d20db446740d79566219a03bc00f01ae04740008427150a042201cc1b7020e04740988077092a003c05c81bd0002166456887450e861d1c05e809d0db21ac453f864b0caa2b244bf898508061054462803902be06a407e835f0f1d06f6044800e836f035c08e850d001d06861fa8c4281af003c00080d716121b9206bc5630e3e1ca448686cf171e035a0aec4e50952129c3968cc10c31035e2b187210caa000464b8a4d084e270c013c417067e009a03bc00f036e047400d812300ee035c3a287430e8e29fc3778ac918021e8452f8a3d042a22dc3098a8f02ba0d7c0d040d781ae00020dbc5630e3e243400782b50001022e091844f003604c404541b18612366a0d4c42f079e10520ccc15f033106861c081990c761a420cec31b032f1c040aa41878062036a0b5c25704e9046e098801b0246141408d40e981d236da0b4c31d1775058e0f58300829b073418241478196111209ac43f087a08141fa80ca825f0e6c1cc81768203052c4b740ff876a0c2a06ec1b701b903de38f890d00ff109c669405f80fe017a07ac2a3105503ce213892681170c842d0808b0e86074471140d795f60252069c4891c6d03164e181188183079429784a881770a5c06f40af808a213a047c1190336249a045c3210b421d0c32a8171011d012e10685c68037048c02d811d0036012c084402387ee1b2438282050045012e1fb850502621c4c47086c90e0a012a03dc415082e0e6c1bc80fd0dd1016e02d809500f60d9c08c407b896201ec00d805b012a022c0758535017202ec07581230982130c2be805b012a0004083807b017204c4258804501de250439b873b0d621b3c06080af018a037c0a58a6b07fe11142128100818b0ab44d9802c818303ac0de80b88177) (ReplayFast.packedGroup 6 0x1864237816f141209b417288f7142a00c411c880301920edc20f810b022204ec6ad84a90e5a06340484031866200c457c8226800f002401680190532159c390891b0002012c1fe89ef01561ca436783a90cc635ec00588fb0e4e2b240198459078e0814003865c809700b400480190532159c3908663001600cc02584e500aa09b40b7861900e6015e019861909ca0024198807515f203fc5154055801200b400c82e505ce017c421404b8e26219a005c02d0012006414c85670e56177439486cf0e4e232c34b8ac90e42246c00085950aba095412b800b1af627bc4fb8933075209a41fe836300aa012c00480331096221c407833109ca1864060846f0062059c33b404b840a36b40254055801200b400c80010532159c390872715921a5c46587290d9e002c4f782690752246c4998d7b04ae096412a855d0e5617742ca80dd084a015402582430a160ce202ac42310962e34281885b121605f40f9400b801200b400c82550aba00cc434884300aa219c27280c1001501563b780010a0a0152005c07503ce0cec005850314161db2025c5070682284a019c00906ce00cc05c84470012041c0168019023a01bc02b86930d9204241fb804b0889015e0198009005a006402b80b9088e041c48d83ff04ca197202bc009000200b400c803301720474083859500c21a0436486e30e0a0ea41028067029217c417c805706ae09541b04067823a000410283a900de04c403385c900d201942f6818e80df131c1ba8093163901a66b2817f05ee245a033c001040a04c42ca825501de019c5c684230fc610f410883f5068217d409a40678262140c37088c5032617243b6854105ae006a030c009005a006401980b9023a041c09889671236198c6b28d7b163a2ed41fe80d50baa15641b6816b003609b417282e701de017e0d78c0280af02cc17c866a80970dcc53e83f7099238c2019c009000200b40d585670e42246c02589330e521b3c38f801900660ea402b801d02b621f459d84231a82037438940578ace1c9c56480010e42246c4998d7b0e521b3c1d48b9707fa21fc10280070e5617744658056800f1144229847b000e17b43468b930b9a0de202bc91b13ee202c2ca865d14d20e144238dad06620d0452e82a68067012c01681ab0012006400085670e42246c6bd87290d9e198c4f783a9172e0ff42ac8a0900ae017c030803280bf246c1fe836d163a35ec499865502d6019c310869f084a038a02bc91b1af6035a025c00906ce2c1c01681ab0ace1cac2ee87290d9e1c9c4658009003200042ca8869009605242f882f9087e08146d6842914d20d02025c009005a00640d585670e421ca4367886910ca00044b3876f0cc60774583865d14d209641d4872117f61ca436787271592259c02584c707d2184c0b1404b8e4e232c3908655005e019430e83e70bda03b44c1835f083500ce2b38721123635ec4b3803317f62cf412c81c702d900ce2ae85670e42198c48d8b1d00c22fec22581cb05e609c2016c00900be015c016800900be01640998367023a000408381310036048c025844f0a0a2db407787070e0a00cc35886ef084a10a41ff849f093a046c0eb81d5073602a40bb405f801200b408382610172018c35a810880bb1ac42f94033889e14143618b6c805b0024016803300af139402f40338ac600b4390891b00ae0ffc1fe80a106c600cc03a40598556029202bc7290d9e1c9c34b8ac900120d9c000876f10d2178c02ac12910a5012e0048309066209bc601807d00b207bc067822d0fb900ce6248b491c4900b61308009000200b400e805700661ddc43f8865108e158c39087270e521cac48d8ac90d9e17741ff83a901422654031805f0c2616243b8827b01f62e44155805d181a0ba425d403380ae002401680330ac61c8448d83ff0142265402f85890b0e13b43b8827b04fe2e441558c8f0eda03e40e1403380ae0024016801d04c2000443488430ac61c9c394872b1592258c36785dd040a2654031805f0dae184c2c4877102de03ec5c8854904fe201c7058d250142052c53b8c7f05d2060406c402d8012015c1b382610002018c016877710fe21f442385630e421c9c3948ac90d9e369c102825d0066096c1cd8054805b098403180690ac61c8439589670bba012c4e180a100de05bc016406f999618d413f82e5034d012e13080690ac6000439084490cba246c49987290d9e1c9c56486ef12ce1c7c130806300960b7c12e83a900660e6c1cc847b0602075428d849e8097212c527806f1386012c0ac80990c4901a6031886710d2210c2b1872715923724390896714461ca4367871f00de1dbc000876505be09740198395073611ec00383010d1a10a40a1899d06ed015e0048309066209bc0aa405588d2012e6e483a9047500b659d8464801301dc0048001009601540838095084e00b405c8069084e293402b80ee80d3137c3a287430d6219541fe841506c60e4c237848902f5015e26f85990a0601a2016c09501d604c429a8085005a03bc56c8a4c805b109c16080570e861d24016806680af0b04213843118c2167403386810d922e3c21f843d05360d14129804d163a1ab4352834300ad019e48d8bb500cd02162138a050d5a1acc48d890d11861b246308b8f087e2d84065844702fe239a02ac04b035601dc00484df0ace1c8448d805510de))) (q (q (ReplayFast.packedGroup 6 0x176c38f890d0e4e2b24390891b001e004403480ab00be022c0308067192e145456980af1bde35ec11b81a10bc2173401d4011835600342b387210e3e243439489630bb61b3c3938ac9126e00dc41c8baf100231b410f85150105001e01680cd03560034007801500ee01a402f808b00c2012c2b38911000e1c8439381a106460c94215891b1592190c18082371af62dfc0084015835600342b28727159200dc41c8baf002900de0d58aae805b06ac006800f0aca1c8438f8937121a297418d859b0116269c5d740118022091c032402b87a201aa014c513006e0102006c02b001a007400c81ab005204dc0168123089e080a006c02b00f203ac05d8079005602540378293010e006c00689b106362d6a03cc1ab005700ac00e80790246113c0378137003200b410140798056007402280190ace1c8467b80730092113c12a889a806b00d4060404792762a74390871f05fa0bfc48d8655121a30dc5f78431008e0c041d883ab0c3e13ea015c02b006701bc04a8087003600344ee80008057023c019807f0056159c38f890d00f100ce019806f01d6025408380871862006c00680df13620c6c52e40338066023e68b805c806714d4019807f0ace1c7c48682c100f301e4000407f816e20c2019c1a30186159c390871f126e2434047807f0065030e0d184950ace1c8449b808f01860084019ccf50065030e0308bc510850306163857e811f33d4034408d8fe2285c52382770119001e003808e817f001c0624087800e021a022c0070089007e003801e817b001c1dc40b7800e062205ac007057902ce00383708163001c11540af800e07d2055c0070a6102a600381728133001c34e4097800e3462049c00719c102460038e1e811b001c0b2408b800e35f2044c00719b9021600381c080fb001c66b407b800e32d203bc0070f0d01ce003888a80df001c08c4069800e20f201fc007007d019e003881280c3001c436405f800e224202ec0071131015e003885e80ab001c18c404d800e220a025c00710510126003884e808f159438f890d027212040174043800e1c7c6a080ae806f132c54e4033800e1e1c4278cd704aa0b9c33d85f70f5224540938d3f0e160d4410c83d70cae0934024804d18e219cc0f640318862147c69581da805b001c12a81508053001c0cd40238ac6116c390400b8402059c0ca4009908e210c4fa8840800f002c003811d0afa0024016803308b2008c272802900621a0434986c90e0a00dc083863f003203bc086824905ce0954335834f01620c6c06f8249019229741488133032605e40d640378002006408380ef00960b9c12a8495023a04c401b84d907ea0ec41d58c4d087a0ff409e814b08461ab406f8995019219bc328841b01ca04ec254814d0b5d00de08380ef0096010c08e8131006e011c25d84450696151a01bc20500860b9c12a81310cd605a405884bb046e051c56d85e1006e2f34084404b85ce05246bd80b301ce0172023c613023900c6004802d0032001c011802901de0b9c01981071236198c1fe83630c3205bc0868ae0805300cc272802908de33045158074805300240c38056804700240008007020e047401680190036048c01880ef008600a401181d104920b9c12a81311236194c37785fd176a0b3c0ba831d025e08f2021c3a901d219bc3634029801200b400c8007006203bc091801b020e04740148023800204c42828023021100a612a80010262246c3778d7b176a00a418e80510f4100c60048001000e048c00d8107023a00cc01680190b2a0b0402a80310d021b241d48205008e010c124834f068208940e7804b0246006c2278db9093d012e2ae849f0de21bdc3588d8f03fd011e1988019052a0a5c0da8a5d01bd010e0218009000200b400c8007020e0474160803300621c1436483a9040a015402f80610246006c098845700ce273c0ab866080870024000802d0032001c083811d058200cc01887050d920ea4102845900aa017c0308331024604c40238003176a1ab435b86ed125a113c282804304e5011e091804708aa012a030c55d04b2095c025405f8002048c00d81491af602cc5b286ad0d6e1bb408284130f41012e091801b0262012a018c459020e0154091800112360ffc01882490e26099402f811f17060ea202fc2570582048c000813101ba1094000891b07fe2ed437782c10246006c098855d04d603742fe8423039e2e340bb850307361272018c00112360ffc1fe8d7b0dde195402a83310582048c00d81310062054c02f842902860ea40b884170d9a1b4c03d80e5024a2b242ee83f715b630541a8813305261ff202fc457000201840e681d305c601443c840558002048c00d813105ca0be417b897d180603940e680550d920ea402f80010246006c098844f00cf189c3798061893e1bf4251405f84b2095c134808d07fe2a4c20d40558582000432a86ef0062105c22b84231aae127a014c2e71236194c32a80e9059e07440eb81d500521094279404b811a011c02583f506d22e5435883b2809701940d983010c46142c076849d0c56106a023c123003604c4234817701aa090c28583f50a8500c648d83ff07fa2ed432a8031172a011a018c91b0caa2ed41ff8469011a18845084007800e002e1b38008800f00b400480190532159c3908663123600cc005804b13ee0ff41b1800709ca) (ReplayFast.packedGroup 6 0x106c16584a2801f000c12e825b059205dc1cd841a801b000c019400b800602e40018005020e021c084801b0a7900260018130800b01bc001c0090006003c0224003800a017400680610016019c520871f121a30dc39388cb0e420024160801500e6113c3d6875116ee19f4192806d040e08ec31c86910e26057c00c81990006029c04d8bb30701003e00a800c800b00140058d25005a0032002c0050aca1c9c5648721126e003400a800f197a005c0098580801f003400a8cd1001e06943bf8010801f159439089370f0a003400a871f121a1c9c56488870ef631b40078000802b002c004800709ce01d401e804300920a0c57c401385ca018a008c01f0ac9001600a85650e4224dc00680110026002c40a8785111a1e2c39388cb0caa246c00482c100020ffc54e804b0e26029c30685cf006e0064347882b000a05645f1815f17460daa009c5350002159438f890d0e4224dc48d800d08b2160c2bf893303fa1e141fe83b1002617ba00ac0150aca21bc3b78867003f120438f890d0e4e232c61b8467113d0056006801189ba0024003c07503ce2bdc003400d802200240228011001a0022008c01100ba0184005806714821c7c486801500e6007c026872112ce28bc39388cb054a01dc05a8a5116ee0084592862d0aa10086008800b00ce290438f890d002a024439388cb00ba19f4039801f14a22ddc095806d0c721eb415281991251007e19187c0802b004402e80610016019c520849500420002009c031005d004600a8009008a007c00080110016125469285650e4224dc2bf80130b19007e00a80650011005e415889316da223200ac027092a00440058d250aca1c84393871f12ce232c486898b00022a7449d81fd002621bc011886480270024160856313fe26dc39082ff05fa005c48d89370caa0ffc2bf83b1009e06cc351862314220d6c0154011804e00240128074801b0074006400b8016002400a801100ba004c030803500be2d6c18d801f0076244200fc055014202fa009c00b00c2002c004801500220174026871d01310046022833100a60b5c00f400f88620042005c00b001e280402d400f802a00fc0048001001e0234013400f802a03340078089084e270c2b18b9f010201044ff8c9d13c2004c191833d099a00a200ac009002a019600e8044800f389400340639b36001a02dc2b7000d015e6ca800680ab35ac0034053818e001a025cdc3000d01266ed8006808701c4003403d860e001a00cc0190c4900de1558006806b0ab40034015807a005401b8034807b005401b800b800e0ab4005403780b6001a01ac03b006e0002011c43105fe048200ac007002a017400080d10ead00560008535019a008c00a886e804b001c0c2810e802b158c390896713161c7c4868727119624dc4328853160e307c6278669192e25ac2d185bb01010026012801505260294004402d864e001a004c0090ac61c8448d893713b600b2004c025003a158c390891b001200b2011c9b7002e008a013c22313c1009600a8025004e00ea012c007002a0a4c01a83c1004a062c6b58d9b00f6044c02a8209007a0dec0e285631162064c3938cd90375009600a8035004a0a9405840358ac61c7c4868025001e00541498b5b0636067a016c0350099009600a8025005a00ee151804a805b0094013c007002a3494149800b8016060a012c025002a0a942428066804b000400a829300a6158c39087270e3e1ca44b3893711962434367898b0afe277c66484d1099e2fbc4b5802c8013088c4b389370b02237c17688470892002200ac025004e00ec01f805f0ad61ca436787270d2e2b2403b8001002a015a01dc025004e159c3908937007633c2020c77f004621a2012c025004e0074039804900020104025804300ce021439387290e56232c4b186cf0bba015c08b83a90391010e01380470085010601380590032001c01280650156019c0d18027003a01cc0248535000201342b387210e4e1cac04f89670dde232c2ee80630556239414f816f04f20b94020817d04ce1aa2032c0070086016e0c5848903f2236a021c025009a1594390891b006b02f402b402580860094013801d00b227f42b2872912c6176c367872711961c8449b88491006210440c858305fe00d202cc059000d010e2b28721126e033429a80011282010a029cc59000d011e1a38006806b045c345803480871d9c0118842804b009c00e8024804f000401b875b13fa001c0138043154e366a021c0010ece210c023871680830c7c5ea403780c2017404e851701e5009e01b804900ba013403085630e3e1cac48685dd0fc22c3c569807d004e016a01bc5650e42259c49b898b19921d6c2238721126e15fc26784d10e521b3c38f890d0e4e232c4b5867d005b15fc2dd80528033098400340118a2a00a2006c03f0119001e00c800d023a01bc003803f132a004200cc007005a003400c89cd006e00ee01f8994806f1c9c4658007003200340598097012611e4021402d800e280c00c4015932a02cc0944007801a003c003811d0a1a01bc09b80eb020e30c406f89a70e4a1ce418d8ac914ba063c1258132802304245898122800f001c0d5800d001e159c39087270e3e1ca4395891b159224344b185dd0bb6005400880690156017c0458061192e14545668a5f1af6326425d4015835600342b3872912c6)) (q (ReplayFast.packedGroup 2 0x1c054400b800200140048003021200e401f8b13132a048a004c00100060472000c003000a003400e801b0002048c2bf87390de60a7c39e85dd0e761b3c39886510cde002c227804500b2011c077813301be0bb415083bb0e5e052c1d486e7048a0024001800f00220e6c02880e7020a0b5405181408023) (ReplayFast.packedGroup 1 0x10006002c02c807501b6015a001c0050012000c04a850d0212002c1fb8b810002001400180ad0962))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464139 : (runProg 6 (evenMask 217) (s2464139,get4 s2464139 0) p2464139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  intro h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h107 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2464139 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1089 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3410⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4150,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1321 u122 122),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3615⟩,⟨(R u6 Z647 6),Z1500,Z2805,Z3823⟩,⟨Z866,(R Z1768 u43 43),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3932⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u7 Z1127 7),(R (R (R Z2378 u106 106) u109 109) u112 112),Z3445⟩,⟨Z421,(R u32 Z1392 32),(R Z2724 u61 61),Z3666⟩,⟨(R u7 Z695 7),(R u32 Z1538 32),(R u51 Z2823 51),Z3859⟩,⟨(R Z947 u115 115),Z1881,(R (R Z3237 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4078 u100 100),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1168 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3510⟩,⟨Z474,Z1428,Z2761,Z3752⟩,⟨(R u48 Z746 48),(R u32 Z1590 32),(R (R Z2881 u52 52) u64 64),Z3881⟩,⟨Z992,(R u70 Z1949 70),(R (R Z3316 u96 96) u112 112),Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4112 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2560,Z3563⟩,⟨Z578,(R (R Z1479 u89 89) u125 125),Z2782,Z3784⟩,⟨(R u1 Z809 1),(R u1 Z1659 1),Z3052,Z3906⟩,⟨Z1041,(R u71 Z2000 71),Z3351,(R Z3994 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1097 70),(R u107 (R u105 Z2200 105) 107),Z3417⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4159,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2686,Z3620⟩,⟨(R u70 Z667 70),Z1514,Z2809,Z3829⟩,⟨Z880,Z1812,Z3199,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R u48 Z2386 48),Z3458⟩,⟨Z428,(R Z1399 u27 27),(R (R Z2748 u113 113) u125 125),Z3690⟩,⟨(R u7 Z704 7),Z1550,Z2840,Z3863⟩,⟨Z957,(R u6 Z1912 6),(R (R Z3258 u123 123) u125 125),(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4085,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1178 32),(R u57 Z2493 57),Z3519⟩,⟨(R u107 (R u91 Z510 91) 107),Z1440,Z2766,Z3759⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1601 32),Z2886,Z3885⟩,⟨Z1002,(R u7 Z1962 7),Z3320,Z3978⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4119 u106 106),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1275,(R Z2566 u58 58),Z3569⟩,⟨Z596,(R u32 Z1483 32),Z2786,Z3791⟩,⟨(R u65 Z824 65),Z1698,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3912⟩,⟨(R Z1051 u69 69),(R u48 Z2013 48),Z3372,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4029,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u107 Z2259 107),Z3427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4163,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2697 u100 100) u115 115),Z3651⟩,⟨(R u70 Z674 70),Z1526,(R u51 Z2813 51),Z3833⟩,⟨Z894,(R (R Z1825 u44 44) u52 52),(R (R Z3207 u122 122) u125 125),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4052 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),Z2398,Z3491⟩,⟨Z437,(R u91 Z1409 91),Z2753,Z3710⟩,⟨(R u71 Z726 71),(R u91 Z1573 91),(R Z2855 u115 115),Z3873⟩,⟨(R Z975 u52 52),(R u6 Z1924 6),Z3291,(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4089,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1210 u96 96),(R u57 (R u51 Z2502 51) 57),Z3528⟩,⟨Z548,(R Z1451 u61 61),Z2771,Z3763⟩,⟨(R (R Z791 u96 96) u112 112),(R (R u32 Z1610 32) u64 64),Z2906,Z3897⟩,⟨Z1013,(R u7 Z1973 7),Z3327,Z3982⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4133 u109 109),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1293 u58 58),(R (R Z2589 u113 113) u122 122),Z3591⟩,⟨(R Z604 u5 5),Z1487,Z2791,Z3805⟩,⟨Z847,Z1705,Z3097,(R Z3918 u106 106)⟩,⟨(R u6 Z1067 6),(R u48 Z2022 48),Z3378,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4034,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),(R (R Z2300 u46 46) u61 61),Z3437⟩,⟨⟨(R u1 Z376 1),Z4167,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1388 32),Z2712,Z3658⟩,⟨Z682,(R Z1531 u96 96),(R u51 Z2818 51),Z3840⟩,⟨(R Z919 u27 27),Z1866,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3944⟩⟩,⟨⟨⟨Z163,Z4059,Z163,Z163⟩,Z1158,(R (R Z2432 u109 109) u112 112),Z3505⟩,⟨Z459,Z1416,Z2757,Z3733⟩,⟨(R u71 Z732 71),(R u91 Z1579 91),Z2863,Z3877⟩,⟨Z981,(R u70 Z1941 70),(R Z3312 u96 96),Z3970⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4108 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1226 57),Z2541,Z3546⟩,⟨(R Z553 u44 44),Z1456,Z2778,Z3778⟩,⟨(R u1 Z800 1),(R u1 Z1644 1),Z2910,Z3902⟩,⟨(R Z1025 u5 5),(R u71 Z1988 71),Z3335,Z3988⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4138 u109 109),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1317 u89 89) u122 122),(R u51 Z2610 51),Z3610⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R u32 Z1493 32),Z2796,Z3810⟩,⟨Z856,Z1716,(R (R Z3101 u122 122) u123 123),Z3926⟩,⟨(R u6 Z1074 6),Z2034,Z3385,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4018,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3412⟩,⟨⟨Z315,Z4151,Z315,Z315⟩,(R u91 Z1353 91),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3616⟩,⟨(R u6 Z650 6),Z1506,Z2806,Z3826⟩,⟨Z868,(R (R (R Z1795 u97 97) u100 100) u115 115),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),Z2382,Z3446⟩,⟨Z422,(R u32 Z1393 32),(R Z2725 u61 61),Z3670⟩,⟨(R u7 Z697 7),(R u32 Z1543 32),(R u51 Z2824 51),Z3860⟩,⟨Z951,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3245,Z3951⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4079 u106 106),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1172 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3512⟩,⟨(R (R Z499 u27 27) u43 43),Z1429,Z2762,Z3756⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 Z1593 32),(R Z2883 u64 64),Z3882⟩,⟨Z993,(R u70 Z1950 70),Z3317,Z3975⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z4114 u106 106) u109 109),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1271,(R (R Z2562 u52 52) u58 58),Z3564⟩,⟨Z579,(R (R Z1480 u89 89) u125 125),Z2783,Z3786⟩,⟨(R u1 Z811 1),Z1693,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3907⟩,⟨Z1043,(R u71 Z2003 71),Z3352,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1100 70),(R u107 Z2203 107),Z3420⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4160,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2688,Z3632⟩,⟨(R u70 Z668 70),Z1516,Z2810,Z3830⟩,⟨Z886,(R (R Z1820 u44 44) u52 52),Z3200,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4047,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1146 71),(R u48 Z2390 48),Z3477⟩,⟨Z431,(R u91 Z1403 91),(R Z2750 u125 125),Z3696⟩,⟨(R u7 Z706 7),(R Z1560 u27 27),Z2841,Z3864⟩,⟨Z963,(R u6 Z1915 6),(R (R Z3259 u123 123) u125 125),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4086,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1181 32),(R u57 Z2496 57),Z3521⟩,⟨(R u107 (R u91 Z519 91) 107),Z1442,Z2767,Z3760⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1604 32),Z2887,Z3886⟩,⟨Z1003,(R u7 Z1967 7),Z3321,Z3979⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4120 u106 106),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1277,(R (R Z2567 u52 52) u58 58),Z3570⟩,⟨Z599,(R u32 Z1484 32),Z2787,Z3792⟩,⟨(R u65 Z830 65),Z1699,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3915 u100 100)⟩,⟨(R Z1053 u69 69),Z2014,Z3373,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4030,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),Z2291,Z3433⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4164,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,(R (R Z2698 u100 100) u115 115),Z3653⟩,⟨(R u70 Z676 70),(R Z1528 u96 96),Z2814,Z3835⟩,⟨Z898,Z1852,(R (R Z3209 u122 122) u125 125),Z3941⟩⟩,⟨⟨⟨Z141,(R Z4054 u109 109),Z141,Z141⟩,(R u71 Z1153 71),(R Z2408 u43 43),Z3498⟩,⟨Z440,(R u91 Z1410 91),Z2754,Z3712⟩,⟨(R u71 Z727 71),Z1575,(R Z2857 u115 115),Z3874⟩,⟨(R Z976 u52 52),(R Z1926 u46 46),Z3292,Z3965⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z4102 u100 100) u106 106),(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1213 u96 96),(R u57 (R u51 Z2503 51) 57),Z3531⟩,⟨(R Z550 u44 44),(R Z1452 u61 61),Z2775,Z3764⟩,⟨Z792,(R (R u32 Z1611 32) u64 64),Z2907,Z3898⟩,⟨Z1017,(R u7 Z1974 7),Z3328,Z3983⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4135 u109 109),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1294 u58 58),(R (R Z2591 u113 113) u122 122),Z3593⟩,⟨(R Z606 u5 5),Z1488,Z2792,Z3806⟩,⟨Z849,Z1707,Z3098,(R Z3921 u109 109)⟩,⟨(R u6 Z1069 6),Z2023,Z3380,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4036 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1122 7),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3439⟩,⟨(R u1 Z382 1),Z1389,Z2713,Z3661⟩,⟨Z686,Z1534,(R u51 Z2819 51),Z3841⟩,⟨(R u91 Z926 91),Z1869,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3945⟩⟩,⟨⟨⟨Z164,Z4060,Z164,Z164⟩,Z1163,(R u48 Z2444 48),Z3506⟩,⟨(R (R Z469 u73 73) u106 106),Z1417,Z2758,Z3735⟩,⟨Z735,(R Z1584 u96 96),Z2869,Z3878⟩,⟨Z986,(R u70 Z1944 70),(R (R Z3313 u96 96) u112 112),Z3971⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4109 u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1234 57),Z2547,Z3550⟩,⟨Z568,Z1462,Z2779,Z3780⟩,⟨(R u1 Z802 1),(R u1 Z1647 1),Z2911,Z3903⟩,⟨(R Z1027 u5 5),(R u71 Z1993 71),Z3337,(R Z3991 u100 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4139 u109 109),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1318 u89 89) u122 122),(R u51 Z2613 51),Z3611⟩,⟨Z633,(R u32 Z1494 32),Z2797,Z3811⟩,⟨Z858,(R (R (R Z1741 u97 97) u100 100) u106 106),(R (R Z3102 u122 122) u123 123),Z3929⟩,⟨(R u6 Z1076 6),(R (R Z2059 u100 100) u112 112),Z3386,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4020 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3413⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4152,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1356 91),(R (R u51 Z2620 51) u59 59),Z3617⟩,⟨(R Z656 u46 46),Z1512,(R u51 Z2807 51),Z3827⟩,⟨Z873,Z1800,(R (R (R Z3184 u46 46) u58 58) u64 64),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),(R u48 Z2384 48),Z3454⟩,⟨Z424,(R u32 Z1394 32),(R Z2726 u61 61),Z3674⟩,⟨(R u7 Z700 7),(R u32 Z1544 32),Z2834,Z3861⟩,⟨Z952,Z1905,Z3246,Z3952⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4081 u109 109),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1174 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3514⟩,⟨(R (R Z500 u27 27) u43 43),Z1430,Z2764,Z3757⟩,⟨(R u32 Z751 32),(R u32 Z1595 32),(R (R Z2884 u52 52) u64 64),Z3883⟩,⟨Z998,(R u70 Z1951 70),Z3318,Z3976⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4116 u106 106),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1272,(R (R Z2563 u52 52) u58 58),Z3566⟩,⟨Z580,Z1481,Z2784,Z3787⟩,⟨Z814,Z1695,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3908⟩,⟨Z1045,(R u71 Z2004 71),Z3353,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4027,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1102 70),(R u107 (R u105 Z2209 105) 107),Z3424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4161,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2691,Z3641⟩,⟨(R u70 Z670 70),Z1517,(R u51 Z2811 51),Z3831⟩,⟨Z889,(R (R Z1823 u44 44) u52 52),(R (R Z3205 u122 122) u125 125),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1148 71),(R u48 Z2392 48),Z3488⟩,⟨Z433,(R u91 Z1404 91),(R (R Z2751 u113 113) u125 125),Z3707⟩,⟨(R u71 Z720 71),(R u91 Z1571 91),Z2846,Z3866⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),(R (R Z3260 u123 123) u125 125),(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4087,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1186,(R u57 Z2497 57),Z3522⟩,⟨Z527,Z1445,Z2768,Z3761⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1608 32),Z2890,Z3895⟩,⟨Z1004,(R u7 Z1968 7),Z3323,Z3980⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4121 u106 106),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1291 u58 58),Z2580,Z3587⟩,⟨(R Z601 u5 5),(R u32 Z1485 32),Z2788,Z3801⟩,⟨(R (R Z840 u89 89) u113 113),Z1701,Z3095,(R Z3916 u100 100)⟩,⟨(R u6 Z1060 6),(R u48 Z2016 48),Z3375,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4031,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3434⟩,⟨⟨(R u1 Z370 1),Z4165,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1386 32),Z2700,Z3654⟩,⟨(R u70 Z677 70),(R Z1529 u96 96),Z2815,Z3837⟩,⟨(R u51 Z902 51),Z1860,Z3211,Z3942⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R u71 Z1155 71),(R u107 Z2425 107),Z3500⟩,⟨Z442,(R u91 Z1411 91),Z2755,Z3713⟩,⟨(R u71 Z729 71),Z1576,Z2859,Z3875⟩,⟨(R Z977 u52 52),(R u70 Z1938 70),Z3295,Z3966⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4104 u100 100) u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1223 57),(R u57 Z2505 57),Z3534⟩,⟨(R Z551 u44 44),(R Z1453 u61 61),Z2776,Z3775⟩,⟨(R u1 Z795 1),(R (R u32 Z1612 32) u64 64),Z2908,Z3900⟩,⟨Z1019,(R u7 Z1976 7),Z3331,Z3984⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4136 u109 109),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1295 u58 58),(R (R Z2592 u113 113) u122 122),Z3598⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1491,Z2793,Z3808⟩,⟨Z850,Z1710,(R (R Z3099 u122 122) u123 123),(R Z3922 u109 109)⟩,⟨(R u6 Z1071 6),(R u48 Z2025 48),Z3382,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4037 u106 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1124 7),(R (R (R Z2376 u106 106) u109 109) u112 112),Z3441⟩,⟨(R u1 Z385 1),Z1390,(R Z2721 u61 61),Z3663⟩,⟨(R u7 Z688 7),(R u32 Z1536 32),Z2820,Z3854⟩,⟨(R u91 Z929 91),(R Z1874 u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3946⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4061,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1164,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3508⟩,⟨(R (R Z471 u73 73) u106 106),Z1421,Z2759,Z3737⟩,⟨Z739,(R u32 Z1588 32),Z2875,Z3879⟩,⟨Z987,(R u70 Z1946 70),(R (R Z3314 u96 96) u112 112),Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4110 u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1235 57),Z2548,Z3553⟩,⟨Z574,(R (R Z1476 u89 89) u125 125),Z2780,Z3782⟩,⟨(R u1 Z804 1),(R u1 Z1650 1),(R u57 Z2927 57),Z3904⟩,⟨(R Z1028 u5 5),(R u71 Z1994 71),Z3339,(R Z3992 u100 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4148,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3613⟩,⟨(R u6 Z638 6),(R u32 Z1496 32),Z2802,Z3816⟩,⟨Z860,(R u51 Z1749 51),Z3158,Z3930⟩,⟨(R u6 Z1077 6),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3388,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4021 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R u107 (R u105 Z2197 105) 107),Z3415⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4158,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1365 91),Z2684,Z3619⟩,⟨(R u70 Z664 70),Z1513,Z2808,Z3828⟩,⟨Z875,Z1803,Z3198,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),(R u48 Z2385 48),Z3456⟩,⟨Z425,Z1395,(R (R Z2747 u113 113) u125 125),Z3689⟩,⟨(R u7 Z701 7),Z1549,Z2835,Z3862⟩,⟨Z956,(R u6 Z1909 6),Z3247,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4083,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1176,(R u57 (R u51 Z2490 51) 57),Z3515⟩,⟨(R u91 Z506 91),Z1434,Z2765,Z3758⟩,⟨(R u48 Z752 48),(R u32 Z1599 32),(R (R Z2885 u52 52) u64 64),Z3884⟩,⟨Z1001,Z1958,Z3319,Z3977⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4118 u106 106),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1274,(R (R Z2565 u52 52) u58 58),Z3568⟩,⟨Z590,(R u32 Z1482 32),Z2785,Z3789⟩,⟨(R u65 Z821 65),Z1696,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3911⟩,⟨Z1048,Z2011,Z3359,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,(R u70 Z1103 70),(R (R u107 Z2221 107) u123 123),Z3425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4162,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2696 u100 100) u115 115),Z3642⟩,⟨(R u70 Z673 70),Z1525,(R u51 Z2812 51),Z3832⟩,⟨Z892,(R (R Z1824 u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4051 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1150 71),Z2396,Z3489⟩,⟨Z434,(R u91 Z1405 91),(R (R Z2752 u113 113) u125 125),Z3708⟩,⟨(R u71 Z723 71),(R u91 Z1572 91),Z2847,Z3868⟩,⟨(R Z974 u52 52),(R u6 Z1921 6),(R (R Z3263 u123 123) u125 125),(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1196,(R u57 (R u51 Z2499 51) 57),Z3524⟩,⟨Z539,(R Z1450 u61 61),Z2770,Z3762⟩,⟨(R (R Z790 u96 96) u112 112),(R (R u32 Z1609 32) u64 64),Z2896,Z3896⟩,⟨Z1008,(R u7 Z1971 7),Z3325,Z3981⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4122 u106 106),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1292 u58 58),(R (R Z2588 u113 113) u122 122),Z3589⟩,⟨(R Z602 u5 5),Z1486,Z2790,Z3803⟩,⟨Z845,Z1704,Z3096,(R Z3917 u106 106)⟩,⟨(R u6 Z1063 6),(R u48 Z2019 48),Z3376,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4032,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3436⟩,⟨⟨(R u1 Z373 1),Z4166,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1387 32),Z2706,Z3656⟩,⟨(R u70 Z679 70),(R Z1530 u96 96),(R u51 Z2817 51),Z3839⟩,⟨(R u51 Z905 51),Z1864,Z3231,Z3943⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,(R u71 Z1156 71),(R u107 Z2427 107),Z3501⟩,⟨Z443,Z1415,Z2756,Z3715⟩,⟨(R u71 Z730 71),(R u91 Z1578 91),Z2862,Z3876⟩,⟨Z980,(R u70 Z1940 70),Z3301,Z3969⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4106 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1225 57),(R u57 Z2506 57),Z3545⟩,⟨(R Z552 u44 44),(R Z1454 u61 61),Z2777,Z3776⟩,⟨(R u1 Z798 1),(R (R u32 Z1613 32) u64 64),Z2909,Z3901⟩,⟨Z1022,(R u7 Z1978 7),Z3333,Z3987⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4137 u109 109),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1312,(R Z2593 u122 122),Z3602⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R u32 Z1492 32),Z2794,Z3809⟩,⟨Z854,Z1715,(R (R Z3100 u122 122) u123 123),Z3925⟩,⟨(R u6 Z1073 6),(R u48 Z2028 48),Z3384,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4039 u109 109),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1126 7),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3443⟩,⟨(R Z391 u41 41),Z1391,(R Z2722 u61 61),Z3665⟩,⟨(R u7 Z694 7),(R u32 Z1537 32),Z2821,Z3858⟩,⟨(R u91 Z935 91),(R Z1875 u5 5),(R (R Z3236 u59 59) u64 64),Z3947⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4062,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1165 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3509⟩,⟨(R (R Z472 u73 73) u106 106),(R Z1427 u96 96),Z2760,Z3739⟩,⟨(R u32 Z745 32),(R u32 Z1589 32),(R (R Z2880 u52 52) u64 64),Z3880⟩,⟨Z988,(R u70 Z1947 70),(R (R Z3315 u96 96) u112 112),Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4111 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1237 u27 27),Z2551,Z3557⟩,⟨Z577,(R (R Z1477 u89 89) u125 125),Z2781,Z3783⟩,⟨(R u1 Z806 1),(R u1 Z1653 1),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3905⟩,⟨Z1037,(R u71 Z1999 71),Z3341,(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4149,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3614⟩,⟨(R u6 Z644 6),(R u32 Z1497 32),Z2803,Z3817⟩,⟨Z863,(R u51 Z1752 51),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3931⟩,⟨Z1079,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3390,Z4015⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464139 ok2464139)
