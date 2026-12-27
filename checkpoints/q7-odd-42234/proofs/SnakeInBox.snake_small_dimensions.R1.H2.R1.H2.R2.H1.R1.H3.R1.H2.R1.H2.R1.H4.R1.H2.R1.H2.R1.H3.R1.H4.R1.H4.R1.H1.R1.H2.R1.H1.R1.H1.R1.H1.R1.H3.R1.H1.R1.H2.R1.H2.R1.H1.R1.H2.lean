import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3260687) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 17046683665) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 139652607492186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 110514274869385) (lf 13134568224772871192612)) (node (node (lf 87421443301523) (lf 3457383) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 16040730831) (lf 59930565189677)) (node (node (lf 2214846491) (lf 15033475168) (lf 2214846491) (lf 2214846491)) (lf 846779546229620890) (lf 118761350283414) (lf 25233924200))) (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 109962437656616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505183301) (lf 53332689952801)) (node (node (lf 1450129) (lf 3424585) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 119309428007063) (lf 3473779) (lf 119309428007063) (lf 119309428007063)) (lf 1387137825643986964) (lf 15101206735) (lf 61030076833871)) (node (node (lf 12819095707) (lf 11274616839) (lf 12819095707) (lf 12819095707)) (lf 499741) (lf 136903762026697) (lf 2089087))) (node (node (node (lf 1630343) (lf 3375401) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 128654940913716) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8412670170696942895236) (lf 9445746397716005126304)) (node (node (lf 12013756563) (lf 3227987) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 1679437) (lf 57731273269289)) (node (node (lf 87421711769747) (lf 3473789) (lf 87421711769747) (lf 87421711769747)) (lf 170428463464470) (lf 14295916691) (lf 17114718383)) (node (node (lf 123705863938201) (lf 15435874311) (lf 123705863938201) (lf 123705863938201)) (lf 1040447) (lf 122610379350219) (lf 17249067257))) (node (node (node (lf 1679505) (lf 3473717) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 126457259802696) (lf 101716705222823) (lf 101716705222823)) (lf 15503777987) (lf 15369789603)) (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 15906611405) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 119311307415701) (lf 15906513073)) (node (node (lf 12013838499) (lf 13422362641) (lf 12013838499) (lf 12013838499)) (lf 4228358193) (lf 1008927827197329612) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 102264782405656) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 15101321375)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 711652314142883974) (lf 3391851) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959840803) (lf 14966972615) (lf 7315693613)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 14564368585) (lf 25233924200))) (node (node (node (lf 1122437) (lf 3391773) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (lf 97926681079912863791333380) (lf 1585320401457250336)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447589) (lf 15101206729) (lf 69826438291535)) (node (node (lf 14966841503) (lf 12482723847) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 123709622395033) (lf 210015244501054))) (node (node (node (lf 79791760605864921497911300) (lf 3522857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (lf 56629748359235) (lf 6913040483)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 7315529805) (lf 66527500509225)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 14698569923) (lf 140203773485263)) (node (node (lf 1008894837687255184) (lf 16643981319) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341791) (lf 999920078253867210) (lf 141304291852512))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (node (lf 101716168319113) (lf 119860995244116) (lf 101716168319113) (lf 101716168319113)) (lf 44535120453701) (lf 15772442819)) (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 5436465223) (lf 130307900137643)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 972894631594852500) (lf 1153052362329948336)) (node (node (lf 15235080355) (lf 14630469649) (lf 15235080355) (lf 15235080355)) (lf 1441185969645944864) (lf 1008927826794610844) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 123155503644696) (lf 125906229436579) (lf 125906229436579)) (lf 8338874188302428700867) (lf 17114587355)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 136354743648356) (lf 837765199746654370) (lf 837765199746654370)) (lf 972888033719779464) (lf 1062975421309026468)) (node (node (lf 1261025489527685140) (lf 3162479) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12148170899) (lf 1712209) (lf 15906726061)) (node (node (lf 6375596055) (lf 16644087928) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 16711950553) (lf 140754200232120))) (node (node (node (lf 1105927) (lf 3326241) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 139649252048936) (lf 6912532515) (lf 6912532515)) (lf 125907840311491) (lf 141302345490649)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 120410416439491) (lf 127008761233574)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 5704933443) (lf 16040943847)) (node (node (lf 53328528793625) (lf 14227767303) (lf 53328528793625) (lf 53328528793625)) (lf 103915929829532) (lf 1794139) (lf 141304358887647))) (node (node (node (lf 7379454313395251101828) (lf 3309867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 126456320278586) (lf 57727649128485) (lf 57727649128485)) (lf 12027736546106338197510) (lf 7181492323)) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 13758980293) (lf 61030211084363)) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 101716906541208) (lf 186922681647172) (lf 9372022478413690945710)) (node (node (lf 3422855203) (lf 10200743953) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 999919527894007962) (lf 3219847))) (node (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (node (lf 828755251310133384) (lf 128657088397396) (lf 828755251310133384) (lf 828755251310133384)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702701) (lf 6375989323) (lf 129207851638955)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 14564352199) (lf 811059)) (node (node (lf 1351717) (lf 15301640209) (lf 1351717) (lf 1351717)) (lf 175926021586976) (lf 53332690034719) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 136349643374616) (lf 125906229502117) (lf 125906229502117)) (lf 46734412128323) (lf 17114587343)) (node (node (lf 401425) (lf 3227975) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 139653412798566) (lf 3020251173) (lf 3020251173)) (lf 50032947060803) (lf 61029808365607)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 12396576851988690042896) (lf 15906676909)) (node (node (lf 10805829783) (lf 1105937) (lf 10805829783) (lf 10805829783)) (lf 4094074925) (lf 16711884953) (lf 25502253116))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 119858847760436) (lf 127004935774371) (lf 127004935774371)) (lf 125908377215173) (lf 141302345474209)) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 12470404363979179180050) (lf 17114718439)) (node (node (lf 6509830169) (lf 15033171975) (lf 6509830169) (lf 6509830169)) (lf 4228341791) (lf 1558297154224275530) (lf 140754603065534))) (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (node (lf 10920940892388331929608) (lf 116561655005256) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 83418980840616371454885892) (lf 3162463) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040468655) (lf 14832771277) (lf 61030076801067)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 186922681532436) (lf 17248936113)) (node (node (lf 6644129827) (lf 12080021521) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 121510733455565) (lf 3326211))) (node (node (node (lf 385055) (lf 3522875) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (lf 12101532530700077023240) (lf 59930162274341)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 7010609527555859234970) (lf 14967005335) (lf 1859763)) (node (node (lf 29140078370853) (lf 15704342545) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 69825364451359) (lf 3326221))))) (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 17046839422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 1695889) (lf 3473729) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 125359358771296) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013063) (lf 13134568226422339960868)) (node (node (lf 10268893331) (lf 3539303) (lf 10268893331) (lf 10268893331)) (lf 483379) (lf 13893198023) (lf 7315742797)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 122060287819926) (lf 25233924200))) (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 193520556818512)) (node (node (lf 1712273) (lf 3457353) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 119307817394325) (lf 3506547) (lf 119307817394325) (lf 119307817394325)) (lf 11363464594523139899412) (lf 123709085556937) (lf 61030076833839)) (node (node (lf 14966579355) (lf 11275395112) (lf 14966579355) (lf 14966579355)) (lf 4094074925) (lf 119311307448473) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3408169) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 136351522422836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8412670172895966150788) (lf 9445746397715736690848)) (node (node (lf 7748434236364146507923) (lf 3342675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 5167996997) (lf 66527500738633)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 170427658059798) (lf 1794259) (lf 140203773485287)) (node (node (lf 725166411895472272) (lf 15436144742) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341871) (lf 122610379350171) (lf 141304358969569))) (node (node (node (lf 1286277) (lf 3506485) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 128656283091016) (lf 101716168335497) (lf 101716168335497)) (lf 15503843527) (lf 15772475619)) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 121510330671253) (lf 140753462198480)) (node (node (lf 15235063971) (lf 13422960712) (lf 15235063971) (lf 15235063971)) (lf 4228358177) (lf 1008927827197329564) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 109961363914776) (lf 125905424130211) (lf 125905424130211)) (lf 15235342531) (lf 140202833862863)) (node (node (lf 1433759) (lf 3424579) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 139653010145376) (lf 129204361715875) (lf 129204361715875)) (lf 972891882211819716) (lf 129757741859012)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 16040714439) (lf 13429720636300764741676)) (node (node (lf 4228112411) (lf 15704342533) (lf 4228112411) (lf 4228112411)) (lf 4094124061) (lf 16711885013) (lf 141303956054201))) (node (node (node (lf 1220741) (lf 3359007) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 193520556703776)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 120410282221763) (lf 130857387704518)) (node (node (lf 7969822186296669536392) (lf 3424633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 8265082710607389065360) (lf 69826438291503)) (node (node (lf 8191210140627843104918) (lf 12483354682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916332548268) (lf 136904298930329) (lf 1720444884026638398))) (node (node (node (lf 110512261243017) (lf 3162411) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 119859250413626) (lf 26940786663433) (lf 26940786663433)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 46732801122323) (lf 3473749) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 7315497029) (lf 13282196222757367775272)) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 14698569875) (lf 140203773485231)) (node (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 999920078253867162) (lf 3162371))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 123159530176596) (lf 101716705222793) (lf 101716705222793)) (lf 40136939708425) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (lf 3288719401) (lf 6376005711) (lf 131407411962059)) (node (node (lf 10537361557) (lf 12080021509) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 990909030104334484) (lf 140753461969072)) (node (node (lf 12013887651) (lf 14630920282) (lf 12013887651) (lf 12013887651)) (lf 175926021685296) (lf 1826911) (lf 3211529)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 125354526933016) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 14967070879)) (node (node (lf 1187857) (lf 3342661) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 139653278580836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 972891882211819656) (lf 129757741613220)) (node (node (lf 1261021641035644936) (lf 3244399) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824099) (lf 53331750412365) (lf 130307900350669)) (node (node (lf 6375858207) (lf 17046683653) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 15101272217) (lf 16711876792))) (node (node (node (lf 73735) (lf 3457315) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 102266661453876) (lf 6912598055) (lf 6912598055)) (lf 125908377182403) (lf 141302345490641)) (node (node (lf 3422773267) (lf 3490125) (lf 3422773267) (lf 3422773267)) (lf 12685025453) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 32437673631771) (lf 3539321) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571348) (lf 5704933395) (lf 17114718443)) (node (node (lf 6509830175) (lf 14228185172) (lf 6509830175) (lf 6509830175)) (lf 1564735) (lf 52232909905995) (lf 141304358887615))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 128655343566906) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13490512067) (lf 6913024067)) (node (node (lf 46732801187861) (lf 3391835) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 14832738507) (lf 61030211084331)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 136351858458792) (lf 186922681647124) (lf 17248936173)) (node (node (lf 2886000675) (lf 10201735192) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 828759099802173576) (lf 136353669906516) (lf 828759099802173576) (lf 828759099802173576)) (lf 57729796874249) (lf 55531981545509)) (node (node (lf 7822230218758660702340) (lf 3424613) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702697) (lf 7449731147) (lf 1071986469458690250)) (node (node (lf 12684894365) (lf 13422362629) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 14967054535) (lf 679987)) (node (node (lf 29139809902627) (lf 15302008932) (lf 29139809902627) (lf 29139809902627)) (lf 175925887369248) (lf 69825498701903) (lf 3244301)))) (node (node (node (node (lf 1597603) (lf 3473689) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 139648178307096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505150531) (lf 17114587295)) (node (node (lf 663569) (lf 3342663) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 136355146301546) (lf 4094009387) (lf 4094009387)) (lf 58829979623499) (lf 61029808136231)) (node (node (lf 119307280507029) (lf 3359091) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834773) (lf 12396644407632502292496) (lf 1067481769849749676)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 4094074909) (lf 123709622493385) (lf 3113020))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 123157382692916) (lf 127005338443943) (lf 127005338443943)) (lf 125908377247941) (lf 9445746397716005191888)) (node (node (lf 14161191059) (lf 3260753) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 1745107) (lf 16040911055)) (node (node (lf 87046200935750735069642768) (lf 15033491552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341883) (lf 1558297154224275482) (lf 140754602934462))) (node (node (node (lf 9887797121271134814212) (lf 3375413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920940892388331913224) (lf 119860189937736) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15503794375) (lf 15504023779)) (node (node (lf 86321931657363) (lf 3244383) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 1106053) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 117112149942421) (lf 16040730801)) (node (node (lf 87650737709102135901454371) (lf 12080783412) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139650796044462) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 126458467762266) (lf 58827831894059) (lf 58827831894059)) (lf 12101532530700077006856) (lf 13134568226422340206660)) (node (node (lf 1677910035) (lf 3359079) (lf 1677910035) (lf 1677910035)) (lf 434227) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 14832607389) (lf 14630469637) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 14966907031) (lf 1728691)) (node (node (lf 55528357437477) (lf 15704662122) (lf 55528357437477) (lf 55528357437477)) (lf 5570601027) (lf 12913153249393756454942) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608580) (lf 92369177608216) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14161584323) (lf 15101321423)) (node (node (lf 1302663) (lf 3506497) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614601) (lf 130307497681093)) (node (node (lf 10671562903) (lf 3228009) (lf 10671562903) (lf 10671562903)) (lf 417827) (lf 14966972619) (lf 7315742765)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 122059885166742) (lf 3080313))) (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 119858042454056) (lf 2751782947) (lf 2751782947)) (lf 55531042086981) (lf 193520556818464)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136010772) (lf 14027432137) (lf 69826438324303)) (node (node (lf 12819095703) (lf 12080021511) (lf 12819095703) (lf 12819095703)) (lf 4094074909) (lf 136903762026649) (lf 210015244632158))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 139650057355316) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412670172896167501956) (lf 9445746396616225063072)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 7315497035) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 170428463366166) (lf 1728707) (lf 131407411994831)) (node (node (lf 1008894837821505680) (lf 15704342535) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341855) (lf 121510733373595) (lf 17249067233))) (node (node (node (lf 1417349) (lf 3522869) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 136352864600136) (lf 101716705222821) (lf 101716705222821)) (lf 8486430125394151096454) (lf 15504007363)) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 1695823) (lf 131407546245291)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 990910679573217476) (lf 140753462198448)) (node (node (lf 11476983971) (lf 14227767313) (lf 11476983971) (lf 11476983971)) (lf 4228259873) (lf 1008927827197264028) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 14161633475) (lf 140202833862815)) (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 126459138850916) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 129757741858980)) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 16040845519) (lf 15906726117)) (node (node (lf 6375596059) (lf 15704563818) (lf 6375596059) (lf 6375596059)) (lf 499771) (lf 14564368537) (lf 17181909208))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 128654135607336) (lf 6912548903) (lf 6912548903)) (lf 125907571876035) (lf 123710025212113)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 129206375243971) (lf 130857387704486)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 1728595) (lf 13503516619794991923246)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 103916332548252) (lf 136903761928345) (lf 1720444884026638398))) (node (node (node (lf 6198790635083801870468) (lf 3195179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 123157785346106) (lf 57727649128487) (lf 57727649128487)) (lf 56630151012419) (lf 6778806339)) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 12249124497688531386436) (lf 1925227)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 1744981) (lf 140203773452495)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 999920078253801626) (lf 3187075))) (node (node (node (lf 1679533) (lf 3473719) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 125358553464916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 8634112179769926238370)) (node (node (lf 117110136348821) (lf 3539297) (lf 117110136348821) (lf 117110136348821)) (lf 3288703017) (lf 7449747535) (lf 131407411962027)) (node (node (lf 12684861595) (lf 12080685108) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 990910679573102740) (lf 140753327751344)) (node (node (lf 15235113123) (lf 15033171985) (lf 15235113123) (lf 15235113123)) (lf 175926021685280) (lf 53332690034767) (lf 3227913)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 126454038577176) (lf 125905692598437) (lf 125905692598437)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 139273) (lf 3162439) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 128658296356966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 972891882211803272) (lf 1892455)) (node (node (lf 1261025489527685128) (lf 3285391) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824083) (lf 53331750412361) (lf 130307900350637)) (node (node (lf 86441664369572614550798358) (lf 17046741118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124077) (lf 16711885001) (lf 140754200232120))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 109963242962996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 123709890961569)) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 6107586627) (lf 16040943823)) (node (node (lf 2214830105) (lf 14630469639) (lf 2214830105) (lf 2214830105)) (lf 516155) (lf 52232909905947) (lf 141304358756543))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 10920940892388331929636) (lf 136351925076026) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127007083520195) (lf 6913024035)) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 15906480331) (lf 59930565173323)) (node (node (lf 837756402579759250) (lf 57349) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458776) (lf 1531270608053633044) (lf 16040960177)) (node (node (lf 3422871587) (lf 11274616849) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 123709890977997) (lf 3260675))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 828759099802157192) (lf 139652204838996) (lf 828759099802157192) (lf 828759099802157192)) (lf 12101424440460528091144) (lf 59930430971973)) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 14832378013) (lf 13422862408) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 14967054487) (lf 203416228479026)) (node (node (lf 55528088969251) (lf 15435874321) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 69825498701855) (lf 3260685)))) (node (node (node (node (lf 873787397950718084) (lf 3490073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 9371954918371161129118)) (node (node (lf 1187977) (lf 3375433) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 58829174300739) (lf 13208364209916567371846)) (node (node (lf 101715094462601) (lf 3391859) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136125476) (lf 14027448525) (lf 1957999)) (node (node (lf 14966595743) (lf 10200743943) (lf 14966595743) (lf 14966595743)) (lf 499765) (lf 136904298930389) (lf 25502253116))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 125356405981236) (lf 127005338427555) (lf 127005338427555)) (lf 7822338331541218279556) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 1053962173398221003) (lf 66527500755017)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149972701069334) (lf 14698586323) (lf 16040911023)) (node (node (lf 123705863954589) (lf 15301640199) (lf 123705863954589) (lf 123705863954589)) (lf 516143) (lf 1558297154224209946) (lf 1153061708313116862))) (node (node (node (lf 1286289) (lf 3391797) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (lf 13893165251) (lf 15772459235)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 139269) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 121510599237829) (lf 17248919761)) (node (node (lf 11208532131) (lf 12482723857) (lf 11208532131) (lf 11208532131)) (lf 139650796044446) (lf 123709890928845) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 3375425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 128657491050586) (lf 58827831861283) (lf 58827831861283)) (lf 114912455614661) (lf 13134568226422340206628)) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 14027448519) (lf 1941613)) (node (node (lf 8117414157133615939732) (lf 14630821978) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 122060287918278) (lf 15168323762)) (node (node (lf 55528894308389) (lf 16643981329) (lf 55528894308389) (lf 55528894308389)) (lf 6644392003) (lf 15101321435) (lf 3211535))))) (node (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 98966247473176) (lf 95119098552483) (lf 95119098552483)) (lf 15235326147) (lf 17114603743)) (node (node (lf 1433735) (lf 3522881) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013061) (lf 125909316706469)) (node (node (lf 10671546515) (lf 3359083) (lf 10671546515) (lf 10671546515)) (lf 417811) (lf 16040714443) (lf 7315693645)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 4094124085) (lf 15101272277) (lf 25233924200))) (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 123156577386536) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3539273) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 120410416455883) (lf 131407143526599)) (node (node (lf 7969714099905612644488) (lf 3375481) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 15101206733) (lf 69826438324271)) (node (node (lf 14966579351) (lf 12080701492) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 136904298930377) (lf 210015244632126))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 1859683)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 5436448837) (lf 57731139051561)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 1728659) (lf 131407411994799)) (node (node (lf 1008894837821472912) (lf 15704580202) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341807) (lf 122610245001371) (lf 17249018081))) (node (node (node (lf 1679493) (lf 3359031) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (lf 1646665) (lf 15504007331)) (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 5436465227) (lf 130307900334251)) (node (node (lf 10478020867438799962132) (lf 10201636888) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584834533905444192282) (lf 990910679573217428) (lf 130857723101360)) (node (node (lf 12013854883) (lf 14228267092) (lf 12013854883) (lf 12013854883)) (lf 4094042145) (lf 995415378645057692) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 119856968712216) (lf 125905692565667) (lf 125905692565667)) (lf 15235375299) (lf 14967070927)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 128658162139236) (lf 129205167022243) (lf 129205167022243)) (lf 936859236700815496) (lf 125909249589412)) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (lf 12148170915) (lf 8781650092566125297862) (lf 15906726093)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 15101272265) (lf 17181909176))) (node (node (node (lf 1613957) (lf 3277089) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 136350717116456) (lf 56628003266595) (lf 56628003266595)) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 6107603027) (lf 13503584176538449985582)) (node (node (lf 2214846489) (lf 13422878792) (lf 2214846489) (lf 2214846489)) (lf 103916332482716) (lf 9150593986187708924056) (lf 1720444884026638398))) (node (node (node (lf 7379382255801213173892) (lf 3260715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (lf 12027628456416746422278) (lf 6778806307)) (node (node (lf 46731190542357) (lf 3539285) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 14027432139) (lf 61030211084387)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 46734814781461) (lf 140203773452463)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 990912328639266970) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3506487) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 792726454291169416) (lf 126458065109076) (lf 792726454291169416) (lf 792726454291169416)) (lf 57729796874309) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3375461) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215841098488869093392) (lf 5302214727) (lf 131407411765419)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 14967054547) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 15033573472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969645944864) (lf 69825498701915) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 128653061865496) (lf 125906229469349) (lf 125906229469349)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 270353) (lf 3211591) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 61029942616103)) (node (node (lf 1261025489527668744) (lf 3309935) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 837768498751226002) (lf 53331750395977) (lf 15906676941)) (node (node (lf 10805829787) (lf 1187847) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 14564270233) (lf 3113068))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 116560312827956) (lf 96218610196643) (lf 96218610196643)) (lf 125907840344261) (lf 141302345474257)) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 6107586579) (lf 16040943791)) (node (node (lf 6509830173) (lf 14630838362) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 50033349713947) (lf 140754603065566))) (node (node (node (lf 630801) (lf 3244337) (lf 630801) (lf 630801)) (node (lf 10920940888539839889416) (lf 139650460008506) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 13893181639) (lf 7181459523)) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 14027432133) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 1531270608053633044) (lf 17248936145)) (node (node (lf 6644097059) (lf 11275477032) (lf 6644097059) (lf 6644097059)) (lf 140200551866527) (lf 123709890977949) (lf 3293443))) (node (node (node (lf 385031) (lf 3440955) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (lf 12101532526851584983048) (lf 59930430971941)) (node (node (lf 7822230220957885309060) (lf 3506533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 797232803100295312) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 14564253847) (lf 1859795)) (node (node (lf 55528894275619) (lf 15436226662) (lf 55528894275619) (lf 55528894275619)) (lf 4765294659) (lf 69825364451407) (lf 3293453)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412161093) (lf 1843297)) (node (node (lf 1319057) (lf 3408201) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 13208364209916567371814)) (node (node (lf 119307280507017) (lf 3424627) (lf 119307280507017) (lf 119307280507017)) (lf 1387141674136125460) (lf 14027448521) (lf 69826438324327)) (node (node (lf 10671579287) (lf 10201653272) (lf 10671579287) (lf 10671579287)) (lf 499757) (lf 123709622493337) (lf 25502253116))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 126455917625396) (lf 783718705347707014) (lf 783718705347707014)) (lf 8412634141899923931268) (lf 9445746397716005191840)) (node (node (lf 12013723795) (lf 3195219) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 1053962173398212802) (lf 66527500754985)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 170428463464486) (lf 14295916739) (lf 17114718415)) (node (node (lf 123705863954585) (lf 15301927012) (lf 123705863954585) (lf 123705863954585)) (lf 516127) (lf 1558295504352788506) (lf 140203706269886))) (node (node (node (lf 1417361) (lf 3424565) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 125357748158536) (lf 101716168335525) (lf 101716168335525)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 15906480325) (lf 13355929156955920744490)) (node (node (lf 4093878299) (lf 1187845) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 121510599237781) (lf 17248919729)) (node (node (lf 11476967587) (lf 12483436602) (lf 11476967587) (lf 11476967587)) (lf 139650795946142) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 136354072559706) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502125765) (lf 13134550210374361710628)) (node (node (lf 10256524826167014998022) (lf 3424615) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187619) (lf 14966989007) (lf 7315742821)) (node (node (lf 1302559) (lf 15033171973) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 122060287918230) (lf 2039929)) (node (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 97322144410151951708749891) (lf 123710025195727) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316653386c71525315e016802f12ea1b043638989130a315632d868e98a7011408b4c518b1629d2627cc4d14c21b1c5154c4d8d721aec51044838afe120c2c249078f3a24e43f3890712361b6c2d98774989716a43214c498eee15a25cdc58d1735311e2f58c18988b10b43474c438a52124a620c76d05b21d8a61fc9290f0108de11b8270987b253461dcbbf0f01228e48c88a298731cec3554c378dfa1a2a61ac7390d5930ce4c586ff13051f8e46687830fc624c2618c3850f3530be1e087a6985b0d343c84c2b869a1e3a614c797184f2d7c49c4c258e662c02611c93d108530864b5802500460bec1908c1f90be1f7c60ec93f18370e743cd4c1987821ea260bc025004208b43608256982b0d34609c5990f2530464c38b4f1305303e10b868c980b14f43be4bd18cba1df25c1c2fb17052e5610b8b8b8cba2cee386868c92ab13ac5e848d98d22158c19b481d81f22cec4c780fd1039231e49a88d8903b009c01180210f0a24a449887dd0fc6231c40e8117037225fc4aa8993172230124aac02100461e1449887e3103a045c0dc897f12521f7446389270fce251c43383c117162e543b98977166a25524aec027004615624aac95d12aa0f043d387a9067e13e42fd82cf100b23843edc07d0fb62012606c39306c1302e3bc86f4979b150c5e64c098372045a601c8c7127a239259dcc031675301e3b98554980716444bf858b180625da59dcb3b0f192ece2008464967703e4013802300422cec4c987c312fe06e408b881710321f743ef88c711ce2ecc58b8c058ab225da5d9c5eb0c492cee1e08b3a96cb1ca43d24b3b96762d944bb8bb31807009c01180210372045c40b87dd118e1562600c5eb0f512d9607c802300422c5c2f587a9128e1f9c40a8b65022d2ffe0a9838297fb1c5c03748498fca21225fdc70d0ecd2116496884497f32fcc3cd4bf796e22c725a7c027004a2d3a5fac4390d152fce556885e97e32ab44644bef8c921a725f6c6490d412fae478884297d318645f3c74d0f6d2f9622d86aa97c720743f189310f092f8631287a516be238a5efc2e101212f76464862b17b71f7c4734bd98bee1c943d74bd790ba21fa5eac5f317a718a45e8c4ed0f49217649e885c979f1af43c34bcd8bfa15fa478c93d11e12f2e5608840979323ac40e4bc788721a3a5e2c71f0d492f0e21a85649783219c4a4887c977f1f7c4954821926a20825dec38507d92eee0d483de97731ea427c87a6976f0c341be4bb580fa04f43fe8823926e208a5b0c78516c21ea25d9c7c712fd2ec621d806e908f0e343cd47e18fc2211a5d7c60f096a17425d6c42f0ac92eae39c87b897531e6c5d3c929174b24f449d4ba38fba24ec3cd4ba196be216a5cfc58b0f252cd6013802316692e762c887c30f192d963e38b64973714ec2c04b998b2a1e325cbc5ef0f512e5629d81b912fe1ea42c38b938bd615fa5c8c53b0b0e181c2bf4b8f9662095a5a5cb4b108d2e3630985849717009c011892712521f9c3ee8947118e15544bb853b0b0e15fc2f586070f52264a5c4c33f168b2d144334b878a76161c2bf4b7f8a7a2dfa5c2c9470f4d2e0e1908b7910b92e0625b85d096ff174c2e54b7d8ffa1cac03e48658fca21925bdc8c716f31f745bbc9290f092dd63f188cc96e7111c2c04b718aaa23d647a891911952dbe4668b6d91d6218a5b5c93d118d2da61a5879296cf2b844304b65837225fa5b1c4e10bc92d864938b5f9292251a5aec69d16b72c7c4934b598cfe2d5e57d878696ab1de41984b538c2216125a8c44b0d392d3e324867e969b228c5a5c919125d2d263d38b47928e2d163f38b43924e1e12439c7e710e52d0622d8b3296632cc44234b3f88721252452c7e311492cf62d0878c96771f044c94b3988b61ac244cc92511312cde3288774966b14bc2aa4b338a7616242c04b318fc224bc3c34b2f8fce249c3c34af98f0e2be442e4b2d8a5e25da595c59116531f1c3c64b2788b6165435887770b012c96413884f922a213a591c2fd07260c72590c2fb045a0c84350885b163f252447d4b1d884619fa58dc6490cf92c662978774962f14ec2c5857e962b0bec4a3894d0fce1f7c42d887d10d60c7c1f6810d0681223e4548935111d2c4e347868d09be1c640374b118d1e1a3426f843c9607142c5814b0f8e9e142c0484b0d851e1bea585c7310df52c2632586ff0db52c1e32586ff15761b6c582c9391292241a581c2e501212c063e087b695ff199c00e4afd8e7e1eda57dc8f115f324f44944af79422034451d4af5867e1a7c579c86d15e324644804aef846208cc559cab300112bb6062855295d70f5c30d87be95d303141904ae782f60df2572c37d0352172a571c1530b952b863f088f495bf108c2a84add845a0cfa56dc6630ef92b663ee88c70aa52b1600481ff15892b5e189831500392b5637a86fb057613540374ad38b2e1602568c7330de92b3e3fe87d180b61f443f847cb8f960022566c669096e1be2565c6690cd60072564c0d3158f0024562c05b0f9624d43f74ac3867e249c560c94910cd2afe25a86150b912af61e587a695770e743cc4ab988b615f255bc42314b92ad62588410956701f43e789370ff92ac63fe807c955f1e5c556c7df127d2aae48d8949124d2aa620384030de52a9e22386a0954b08e43584aa381d615a2550c2170d1d) (q (ReplayFast.packedGroup 6 0x27c02e80610bca190c6498d7300ba01842f285e70fce36441bc4d939aae1e0a1bcc7e706f1362635e8d8886f30de44fb89ff0a76266c041857d1b262cfc2324d938816100422989e30d7a1e0c494893d127630de61b879686f327fc29d857d0afe116c23089e31932276c07c865b13fe14ec05180a10102017c4b1899b1b26275c3648783125224ac49e892d1276253442387970f36277c37e8385061a2f443b3868d0e3a08443d3801d05260ecc05e83789b27028404e82170d1a09bc37e82230f2e24fc4358cba9b23028c04f8d8f8f8e190a6c6c71d0f4d362e1868bd09b132cfc4f14d878f8e27fa6c2ccef0f11360e10b89da967f028c04e8b3e9b030c443be4d7f8a7615f26b9c05d00c235cc2c385e69543196c5504b6d919a2db418f4d7d8d8635ee21187e38fc615426bcc64b0cf91ffe3ff807c955f2abc3c04d7796ba1e026bacba70f0135ce02e80610bc935c638e87689adf06e43128bdb0f1135b669089d29ad72d141a04d698c56357e47588e88fbb018402e87dd0f8a179246cc53b15711f763e287dc8fbf357c4fb47dd9aba0ecc3f3899b00c201744b189ef0bd214f446c877d05f22b5c186837313b617441ce84030f3624ec49f87dd0fbe21fc494885f07da0c7c0dc80c513a615a42d28d4691b335743d987e7160227fc3c2877900ba01842f4899b12c624a43ee893b1ad227ec3cb879b0dfe0e144f988d90cc2197c1c08153003935a649487dd12761de429e87e71336258c56581530ba21bc461883809acb00640a98ce89abb1f046ae87e700c201744ff87c50bd235946b3c7330f7d359646c837b061a32644ed48d993f6020402f829303da07ac0ef878512521f7449d879718361bf437f89db11b227ca582cb050db9358e1998337042e0d5a6b0c4330d15357e32d89f29abb1f041c28c9713fd352e04f809d069a16946a54d5b8a5a1df2611cc231275356637e868c9aaf24a46aac7dd1276306a6a9c6fd155d351637e8cf29a631ce439989f70ca227ea3f3c7e71a62280c2f580a3014235126a8c58b0f1933563248cd49a9f0e746a44d4d80fe266c08c80b50211251e3cd81fd10cb2514432831c8fcf34c42f5808300fe18bc30e85c31406020403f83df1832251c3f389390f360e141ce838d13b62edc4ef4d4b81d604ba6a4cc270f35351e3c289fe9a8b1db43b586fd1a871c746a0c7971a7f309c3d24d03814602743618d029a7b06e469dc39d1a7318943cd8d37974a23925b9c0f916e534d617d831c99f7111c67d4d3381ca0cda698c05d00c2181c30885e49a5f0d4c07583569a5b07f458d4d2b8dda0e0a694cb470f49349e051809d1a4b116c2ca84929a4716543c94d218372189268fc0d1064134763248d1b845a1a7a68cc7e712360bec3ba4d17929a21ae496886a9a2b2534689c92d11fd34460fe831d16ce2c72687c9511a1b2dd42a84d0b991e1e1a684c6630de5341e00b80190cd92bfe4cd89630cca2bfa682c1b90f0a18945edcbdb1255340e24a89e29a031b243c34cff85f60c7a63ec42318fa2c7267ec71d0ecd33ee38e869c99f31b0c5ab8b1c99ef0d2c3c74cf5928e1f9c471862499e72abc3c24cc38fba330a555c77515561e1a640c0a3013a1b1c6404cf18f0a33be4938ced8fce251c60c4ce989761742672c3bb172d331e5ab867c9957254c443c3ed0fcb1f944434b798e3e1a721f4c1f119561f7440b886910fe2de44ff8cc719ca275c0fe89db07d20c34674833499d72fc43ce43e983e233944eb81fd13b6277c1f48ce9818a16442ca859913de278c4e981b918a50fa60f8809f013a0cd419c82f9070a0ed41a0833f01f2092409283e913a606e4673c59113dd331e5bc8cc713fd3396050809d04e92ab655688f296f32de46554ce38d6e1e02670c71f0d3d337e12483ea8843108433d4cdd876a0d0266dc3b507d93366209856a99af1bfc3cc4cd5845a1a82669cca913f533462988533158d2e161e08b84999f0c3c188801c999b0454433c86712922052665c64b19931bfc33d4cc78f1619bc62d4cc5932e257c04980c9019e2b1a661c93b0f2d33061c28798997f0cfc4358cbd8fbe25343d34cbb87820d123e7c9370f9d32e6051809d08b6123a65bc1b7159f2b3c03e4cb581460284030805f0e7232ce38d876699630a8c14e83f2995f0bec1a04cab995627ea656c71f185d32ae49d8ca98dfe1e5a597c34b04e923ee59788fa994f06e43144ca5870e0fb2651c1b902293286137871d04461a7a64fc7ef00b5327605180a10ed91f362f585ef0f99326e3a8876699330e7464bcc8d0f352abe557892a992b03442a94c938f8a280a3e6c5c913d51f2e3e687ca991f323c4984c5b8142316a648c0d11286323e5ba8552991b24fc645c7df12561e12644c0d1063d321e2118c858cf6320e55788f29903123c4f14c7f884619ec63ec8f50aa12ebe2a18bae98f701f4396880311be245a09cc27904fa16ec2dc81350272128424d8ac698f32d9c33e48a9926a22a21d6c40309a2110a1d5c3ad00d20eaa63bc53d0b9531d63cd8c7392721f9c4a38abc98e302fc0844c6f89b6135c3454c6d847a1ac2635c73d047a1ab261cc463187131a6270871a98cf137421e4c658036118435586b10e7a08fa631c5950b222972630c4dd0885317e39e876a98bb1ce44fb4c5b80be0184051871b0ed9) (ReplayFast.packedGroup 6 0xe42284429804e10a2213c027084d39063338aa4808f0084023451b8136146a28cc09b0a310126010804881ab008c06a44db8146136a5d9c0411765319e0178c6698c300bc630446580821192220c02f0881014601d80508a57028c29540ef805603ba079c02b01e503c601580f081eb00ac07a42f781420bda0e1c09f0385071e04f81c6809b00ec02641c9813e0722027c03b009d2c0e0208b02821300f40844243807e090a11fc03f047d10f6017843c81ef00ac07b4221805a08820e2c09f0389090601f8240848b00fc1224443805e110a21fc02f087d11160178444843f00b410f421d805a087210dc02d043538460158e109b8b13446e243ad805e0eb271fc1b907d938f60bd85e91c7701b41d84e39896a172259bc4630d69247649e891d166d38de3b285010ed924ae496892b19c538d620086b0921724644854e2b9c561e12719cc8d19ad38c6025812e92130c7442fc92d10bd1ff649e89088fe3387c392807d0ffa24dc3f887970e0a1c0c02d4e2f886e1a4a716c7130de613443454e2b927624a2714c1a306f9389e387871100dd1fee3fd807c9c4b12a43794e23855e0a4a710c6070f75387e1d2879a9c3b0b44167833e9c370f4c70cc5f50f511fde02d88df0fed385e07c83429c2b192453647cf8f9e0022605cc0b06f5384e146837a912322dc49b88909c2302dc0b580f49c1f012c0924e0d85260dea49dc93d12761e62705c5ad0f25382638e87be9c0f08c432a869e9c0b1c7c3d24e038bde3652700c28f06f537fe22985809bfb07c418e4dfb8bd615f26fcc4530af937de30887be9beb150c3be4df3896610426f8c4370d152b561c1837b02da2b525fec71917f9225649a889491ff24b447f869e9bdf0c0c1e5836087bb06940d48b1687b70f7404583da9b6324fc4738db10f3532f665e88fe9bdb0b7c1494deb8bde3412134c26909292d6e35b878316b61a826f4c335066205dc0784de7871a294a588cb111bcb00bc34744db89b614aa63fc64918fd378e18183b5067d378648e87749bbf11a43114ddd845a2bd63288af497bf082c3464b19807e2f7a466c52f0aa2233458c88eb1245376e3a083d50f71376617987410ed5375e015802f0ad137562978ade9ba707f463e4dd186320d426e7c53b0b16159a6e6c423163219ec57089209a5b07f46e38d2c9b9706942c2440d8b96173420684ba9b9319243258a9497d72fac12b47fb926a1fea6e3cb670639371620184ba922324d44884dc385fa0c726e0c55111ea19fa6dfc7c10f1936f637e8796999f258c4cd8cce9b6f1cc43554bfb814602843988bfa967f168459f48c9925a23226d2c1b911d3189447488eb12a23062479c92d11e536863cb8c7192722e164a48b8495af15443b98340903324b440c4acb9b4a253a480cacb120227fc02e80610b1616442f44acb86f2150c3f3857f01f231c44ed8acb15ae277c6aec3b51b712b5e1bc87e70a8615fc07c857d12c6266c56b84090ba20dcc6ae8a031b1f0f046dc4acb86f224044ff87e70a8615fc6c78c710afa028c050808100fe017c02e89631336020c0308da102061df46db8aff1596102c0aa8465167e1c6c64d890113fe1f743c64db79b6e1df26d0c5430afe028404e808100fe017c4b1899b0106018408485430afe005c3be8da70cba198c10f824504de0d443c94c7186f2363c2e989ef120227fc3f385430afe020403f899b010601846a589d3021231c405e8dbd14061df46d385d10dd636826dec5430afe02f404180611b7e0ecc1e58dbd13bd36fe2a1857f017a03e43d0808100fe020c03083df037236f44ef838d06060fb45e083409b7b35941c1877d1b771bc42e84d8f8fce24044ff80a3013e01740308d8f0bd136e617d8dad183536de565840b19d1228649688a091b3162446c4db58ed236ce38e8c2e9203240450180a301420f043c28929125624f4496893b129a1e5c3d386fd19f936c60b186249b5f194438f8d1a9b5b24fc435834090e322244384b5d96ba338a6d5c71d1b530f045a44b5d8c922d726d2caf10d39368e07c85849203368c1bc85430fce028c04f807f1336020c03087c50c861edc2c785930e3a1ce4698873313c627dc35e8781125e2464480869d088e36a42c24da386f2150c3f3807f00ba266c04180610bd2368c3c0892f123224046d2871d0e7234c439989f70d3a111c6bf85850b1a36a60848da7803202f46744da58fce017403085e91b461e04494893d12761edc42387dd13bd368e6d28da313ed369635b86bd13e6278c2c48d889b471f9c040807f0e7236863df87b70fba0f626cfc6f1070535763f38d5d0f75367603f805d018303040aa4d9b8032118408485849b33258c4cd8ccf0ef9365e0dc862a86f3017403083790bcd30f661e87a89b2b30f43d24d7393ee1c7c4fd47ef9a2a1e921bcc7e7014635cc04f805d00c2179432187c713fe1fbc0518d7306f227cc04e86c30d6e278c4fb845b0925364605180a10dfa1bfc3b3873113f51fbe29d87e7014635cc04f805d00c2179432187ef1b0d324e11c86ac8fdf1f9c6b9805d00c217941bc89f30146027c32189eb132e024c4af8783125224ac49e892d0f8a24ec4a68a0318361e5c3cd884713b61c2438386ff0742277c02d89fb061a1fbc49a83c10ff61e9c3d484f90bf201f43958adb13ed0de66b987e70146))) (q (ReplayFast.packedGroup 6 0x3c0a780c5f5183624fc5df8f010f0a28ba784c2fd07220c7c065813c9e0f14cc06585529e03306c49f88c912ba250c6af893916be2efc42f82fd07261e146e18391071e0c7c4e489fd03e6032c7804f058c923442781c9d1133a3c0620c8ed18be63b4277fc0cf022d3bf65f28a349df7108c77887e29df3193c32687ce9def196c32e8a851deb1c7c5434ef3992a3bc629885330f9d3bbe32d8eed9cfe118458844198ff61ffc3e98419193d3bae0f282909dd3150c773c5991dcb21a44a583410f522e4e07c8b929d930e1c7644ee3904a209c3e984190fb13b862cb845b0b013b7e04a809904b53b7621186c71db715443b78b1c9db30b1416782549daf1e144948b6b0ff61ffc64f84190fa63b5629980cb191d106629884190aa13b4e73680af06c139b61a08e1d1cda03fa768c9550c453b3e21185589d9b165424a4ecb8a62195c4194ec981a238fc5ebcbd7063d3b1e33582850de93b161c381b307d90e4617e83911d87034c18f4ec1802a004401f4ebf863e05741b04ebd8cb62cea75dc04508f53ae632d868c9d6f07f43628af91b853ad60fe868282b7254c3f2894b10ea253442f82fd07760e1c0ad4eb382ba3ac61658bb49d0f02a47434eaf8a0a3712672ca3b19ca28e2647cc8f0f093ab639387a6871f0bf41c7454f86421dbc2a7867e9d5716643c64ea996ce0c82753c5310a661f2a752c6c716393a8e07f83409d4317ac74fc0f9162d3a7629b87d29d370fdc22849f593ea27045674e998d92297a74bc71f15793a561c3831e9d2706dc3124e918a2e188a747c68f0d160ae410d4e8d98de14aa1c7c38f1d1707e418e4e898a6e14d409b8ab2827321dc46a813906bd06061dd8e6482b70c7c1b08e3f07da056c05481811d0f04f406b8e8590122092741c3cb06813a06328871f1166252c3d24e7f8cb61aaa73ec65b0d1539ee1e783cd159d39e606b87d5101539de4a68303106539d648b872c9ce7026c04b86289177209c45d851893d727ac00a801100262342738c78514fd39be3e988249cdb20443ff4e6b9166252a734c4250aa1399e3c2892716be34b2732c303067d398e14186f69cc315a420085809cbf186430d80149cbb0ed41c683ea95ab0a3c56a4e5b9242237c719891a9cb32a4c3628a309caf2ff4037843b0d21395611e86b49ca70a3c71386f49ca3389c3794e4f811e1414726c6fb12ae0a42725c6c51add3926020803d0b0133863288ce09bcb3794723ca9d0dfe2a4a722c1a302a9379654e8de1152533266e48cc89bc3192c33d4d9b805a3792696c3cb0f5133565498a3119aa2a624e7c66b13970c3c3be49c78a7e19a43be49c38cca1aaa4dfc33306720c3c10e4051813a01424ddc01b03d612e437d49b7936617942b249b38ad205e42b249af862215043be49ab85521bd24d3c02d00560ce24d1c041007e1ad249ec1df1279267e32e86f50d1a07ac49e499b83fa2c8a4ccc33506660adc10e498d83fa0c724bec3b507d5258e25b841092b716843c949578de60abc37d494983720fca49ec2ab043524de0fd8b1a926b1aec696492d8cca3192492c5451b3500764bc801c9247260449149219322248248fc995123d246e4c6891a923325d448c491592da2452482c967120923ae4c488ea91bf261446f48d792d2235a469c97111a523464be88d08123258c04848c392c6230a460c961118100ee014803a80632564018487b803e21ea028c02900a10136014804c809f00a40274047812a011a024c0950091011e0198046809300cc024409192b6024200ac0150121004e009809080230044048401d93660072491c9bb003924864e5801c923f273c00e491b938e007248cc9af003924564d3801c920b267c00e48eb9386007246fc9bf0039235e4d1801c91a726ac00e48d1936e0072461c99b003923064cc801c810f021c00e4085810a0072020c041003900fe01f801c807700ec00e40318062007243dc95700390226044801c807b00f400e405b90f6016a004c87b001120c643d883080fb237c03e47d791be1f5a457c8df115d1fd648a87f48fb324543ec47d5922a1f5245dc9151175200649288008fa724943e948bf924a241241cc9251071204649288109013249440447ed924a1fb229cc9370a7122ae49b88aa909b24dc4264837926e20da425c935109520f649a883c901b24d44064833925a20ca1ffc92d07fd22ce49e8de082cf24f40b3488d927a234a43ac93d10e920ae4a4882a832b25240ca48899292234243cc88910f1207e444881e899b23ac26647f991d61fe2445c8eb11ad076e48c81da8eeb248c3ba4833923e1dd2415c91b0ee920a649087748a7322fc29c4803918614e2400c8c10a71133645984cc87ff222c1ff47f9911a0ffa0edc83303b50656415819482cf20a40b3407d900601f23fac80100f9016e3fc805a8fe71fcc02d47d98fea016a004c7d900111f5e3eb80088fab1f5400447d38fa60022586c66b161934463638d1098ff1ae463f4c65802a3192577c03715dd390e3c28a889b4f152c6d34d9b802a366a6b2c54b1ac92d6e3248b5a9c5b19747164bc58ca22f12635c66718d531b63338c6c961f010458740ff806a03fa585c66316150bbe04c82ee8377025c0dd40d78046035a06cc02301b108060128200840b00941024203804a080a11ac0370469113e01c844e88a3) (q (ReplayFast.packedGroup 6 0x1f947b28d3b036625f449c8889127e232417583e508323c0c273852f0b71093e7b88c99153e1534628824e84a334dc315424f8a762c8c0f8839305fa0c7c0628c4914ce28c454585691836104c49f894511421f944be8251049e11ec3108cda9ee328c464c8a9f164607c41c982fd063e03146248a67071e0e4c5188a01139a264c5458c1b1eca250c4a285170a2a357c3f28e930c4a25f47b6c7d103660bac5584c498b4210e4624868e9ecf14b42cc857f01f233727a2c7ed0fe53cee0dc80d6876f0edc5674f158a5e1542785c53b0b121592784c0a701fd2ba60f88ae89ab316342b3405985fa000402c89b913da289c1c983bb1e1229ac6a787a917721e9c6ac8ee9183624fc49c894510be21cc3f2839106c20fb40c68f4503753c261dd839305fa3c242f5853b0b1635fc2238c1b127e251442f88a10fca266c18f8b2307d62a0c0628251049e15a4209843908ee2972784c3bb1e293ba61c982fd02b7307c644405985fa0e4c02c89d51342056c5118c1b127e24e442f887316be0eec0ec836106be1ea45dc87a7031a0b2c55888231e11056e00083bb03b2056c3d485eb162e3a1e07c8db882b715340ad46d9974a21a202cc39300020bf436c83bb03b23a1c60d893f12722514435887316be1f941b087a917721e9c0c68f3b00b202644be4e8783b23ba4534405985fa24e4439835f05960d8449f885f1ece01f43fa8ab110a2209c02c85331de204f40f98f0a97e72fcc18f46d987260bf42a68f6d0bde17d41dd8f710db2306c49f893910be21cc18f8e8706c13dc660d8f6f928a1f947994acb8e52112c5658b649edb15341dd81d902b61ea27b5c4390ad13da65d28ee49ecf008c01283229ecb306c69b86229ec71c2464f4f61825604b40b881c49ebf011475d8479082a11427aec59515713d6e44488e29eb3373c7a08c769e8f3d1c2e440018f9200027abc70d0d153d5640480d69ea724f437c4f519536192c5484f4f87763d361c38e3e9e9719ac3be4f49808a11da7a3c1a30b9d3d163fa882e9e87125c3794f4182d602dc0774e9b808a11e474d847a9d630bf418f836106be032c0c68eb09e7700d401b83469d930eec672c2fd1d912f6e13b86f4933f2f6c3c24001800229144cf8f3919c9267e79c8001148a3cec51d899f140e3cfe42389450fca3cc279ec709126d3a0e1818e829e630eec799499f879634b455e899f174a3cc279dc0011e3e290a4cfc79b0f2e0e541cb899e9e733c044a54f37899e14aa79acf31140e3cce1c68e3e9e63150c2cc8f2586063b92721c9db002200540098914933f28ec2a185f30bea1bf44ec89a512d61c747218ab10fa21c1c3818a3d148219744cf877c9c871c743958727147e29043318e429e3f1e14788c9291e032e944234e438de61d8c61c8be51e3d00060008c1b1e0229d449f8bbf0f0a354454f40018002390c5138a2507760762721cf250776390c7888d5114d53c4617e839318363c4449f4f2f8cb62fd2792c001077607646ab878514fe07644f489b50db23aac5078f251e293cb629d85689e4f05d409741d98bde3c52000c1d900022a2c2d883b5183e3c9a795c7d9104e0d040c480af02793c9e36c82fd07260c7c60d893f1272251443588730fca0d8471f80a901ae201c4108341031204f26e1c04502292ed632486bb0cfd00062d88001144e0eec4f689b905fa0e4c60d893f1272217c4398b5f063e0d843d387a9177205740548d59031a2ed2000c1d90b620eec0008dc29d7f004c46b4dc39e2a1b644d089d505fa0e4c2fa85f3183624fc49c885f10e62d7c18f836106be1e9c0548eb0909f004c49040019e4e1b646a88000900321a443a83608db30bf41c98ebe800316c417e8393183624fc49c885f177e21cc5af8dc3071e0c7c1b0835f0f4e1ea40f980a9059617d409e8825104e202442780d705021b64419880100023c943c289fc9e531e144e44f279e463ba617e83931dd23afe70f893f1272217c4398ebe9dd33c544d889e50b620bf460d8f25174a3ba45064f258be617d417e8393183624fc49c885f10e62d7c18f836106be1e9c0638eb09e4732645394f218e3e2a5a314c5150c5120760118021103a044a78fc4af0a553c7621c86929e3710e42b24f1983e62b1a78bc4330ac93c4e413813c83b30764780cc1b127e2efc42f82fd07261e1418f8a9f01a23aac50d4eb79066104c323868e83b30eec7808eb703b23c4c78acd4f0f513c4e17e8393031a0d8443b8f1190be0c7c0688eab1421076651381d91ab23c3e6a787a69ab30bf41c987270e560b2c5438a8506be198c43b887910be25146e1899b0f3207c46ac8a8283b327b44dc85b11e1d016617e893f1272217c419887306c20d7c0ec86d9050201640fc813d01960c8a787cf0f1a9e2ee2787c3930fea209c60d8f0385fa24fc49c885f10e63c241b04eb7944e390e17e839315123adc5418e431252249c5d2887516be1e641af87a70dfa1b4c13b871d1dee1bd45434f0185fa0e4c60d893910e62d7c1af87a70f520b2c7818f009e1b1b641404f03983624e45af87a90be617d43d3839305fa21cc1af82cb06c2250c6af893f10be23245d285b112ba3c1c78189d513421fd45588827027a034c1918553039e3bc2785c0d306453c0e4648f070f5217d43d382cb10be0bf46e18391071e0c7c0f980d11dd2) (ReplayFast.packedGroup 6 0xa42b78579024d35ae323883292eb16346eb483789ea1a72126c96113020fb40d983eb2016259c17d831912b200ac014800f001a007c00580f9024e04942cc85970b1a0d4c490897512f2091c3c28ed51252249c07f885d1582203c18e833f106e0a740e6824d1df6080a048c96100c60714805896706320194007800d00160ec40488d6b1ae316646b84d6b92c2402c4b382fb005600a4007800d00163fdc09380f91d0e35ac4904e87873a402c4b3800f001a002c1a788d71836337e17d893f128a217c43587e5063a337c19e496180ca018c18c83b112c22654303900b12ce40fc743809180ce0194007800d00160ecc1da88d306f602443df503f8b2600ac01481bf020a049a743d00b12ce3a1c1ce8593005600a409381ad07da40f66aa887e92c30e7480589670b260bec4b08959005600a41e09033068203e409381ad07da220443e885f16be0c7c3d38bb907a6029c736503b851a1bea81cc2e507bd40de14683d5070540d62d5878ca0670e745d18868a0630e741e082fb129a254c817c85f10d61f9418e833f049240b61ce83eaa0570e7418e4f1983f23c62761c39b1d8525a63e287b6849b0ba41118029005a093413789689fc70f0417d8fe2994b0ed4652409185be02443a48292a05310743e950278f522ee4402500b8016003c0068d7105f6003c006800b201640961ce815aa017402c00e50238e660a4a810c3c11dc9407e1ce82fb02b5407660f831e90cf044c43383429ef707f43638f7aa0372fcc3cc50198e7a0b6c35650178e4a1fea1e9c3d3068240560c887a8a0271c1c3cb5011815204ea807c3d301fa0d02806c53d0ad5402e2c58dd78a76375a251c3f909453e9e2978fa6a01316142c484649f4f03447d3500798620cda800c82b124d3b16007800d001614bc8004e19876617ac3df43b987723b121e7c3cf1c3140161f8816307d53ffe3bd8ffea007165c2bf50018c2223427ffc5930afd3fe61e88fe39c3a1e9a7edc28d0de9019e0338fdb1251311e623857e9fab0f0419f4b85970a249a7decba50f2e366e5b588b30ce21542033c00f001a002c0338785124135c664c892095f32be418e4c8b8e761ab262bc6c503fa331a4d3c1a903460dfa4c4c3ed130b322c44049718e823f8a033cfbd12da0c3403389a700ca018c1d7489d9d4e20d410040679ff216544ba8fd512f21de46cd89850846003c006800b1f7a25b41a588d7069a2414022859118ae1e2c1868971076a01940338d71131230e42958fff088e11dc44e8b5f20021dac35682d505ed400638e8739157a26527ffc7791ffb1aac7fdc6b10e7a08fa6b8c649045a3994434886d11e21f844518af10cf6096423d869f0dfa0ba42888d709ff31e347de896d061a25c41da82f90ef61f044ca8ee51fb72e947ed4ff780c600ac0148fe49feb193432787ca9ef7108c58e83210ede3dea5b6cb6d0ab13fce1a787909fe308b412a4dc79b8e3ad27f7c1fd0d762c827decfbd10be24fc7ed4fed8c9a193c5634fbd8ef2366c4c28fd512f20be4007800d00163ef406889670b321e4c1a788d7073a26327dec2f91f793fae43a85cb026237ba7f4c5a70f193f9e1a689669fcb04bc09581990389300e60186249fc71cfc0484fe19286357c6904fdf85a22b3a7eec425083a2b1a7edc00f001a002c42388d3061a306c48a4fd9905624e27ebc5050b9d3f563bd858b1bad3f4e0cd87ba9fa306740e24fcf8e120e7c3cf4fcd8b0e3dca6bcc1ff1af11c5638a871300dd3f2e07583329f930e1419b4fc78a5e325249dc39d12753f1649f87989a1b34344314fc3916621a27e0c3b514ad3efe17d8fbd873a0c7a7ddc37d055a0e0a163c2c703a609fa711cbb707020b747114fb9873a07f47d94fb78efa02e418980409b5b0f0417d8dad15753ed61a08f9d077e1fea7d9c8f310be19f43b8831c9f6306740e144278986109a7d7c9ef002600444914ac583ee2b126dbc6631b6d3eb61d187090f313eae32782ff11653ea601c87d11f413e9e1c98b6f863e2dbc2a94fa5833e04227d1c6650cce246a7d0c4f51f3f064c5584f9d86820b341a14f9b873a217c4798325063a0334063877105fe19f433f87070e12105c5634bb18ace15a40bd8bb09f33012c2484e4d8ef239327cbc6c50f053e5621a8f0a9f27004c00a803c9f2317dc5b24f8f8e621ab27c6c5810a122eca7c5c43b0d153e262fb87a49f0f14bc2dd4f85816a03ba14cc1cf05320a027c1c939111216e27c0c87912893dfe5ba87749efb14f42e98566900b20142fd4f7b96de15527bcc6090c0a3b02570cae110513dde0fe825698a703446294f75813e028c48086409ee33dc404f80a30fce19127b9c53b0acd3dc604f80a30c853d9e02d88bc9ecb196c5f248dd8fea2ac446e85fb0a5e1f4479ac41f0aa12ae60688554849f163c55c4001849e291451d800107763ce42f78a39108e25145d287e51e693ce61dd8f390f513c0e1cb879a9dc70b1416782589d6f1c143cc4d3b83720fc232ac655044e1a7a69bc56519b7100c268843e92fb3d042b5424f80b2093a310cd370c4d093e518824f15260e3e60f899a849f307c64c8a9f1516093c53a8c1b127e21ac17e83931912286c59181f1071e17ac7b388c905fa3adc2a8438f932628c459181f3183624fc464839114020e3c4e6839305fa0c7c0658ee3128a)))) (q (q (ReplayFast.packedGroup 6 0x198c3338cb30d521a9c64089d71ef21e2c1394cb38146028402f806119652bfe3bb89011a86279c2b2878d0146028404080830f822bfc4f9865b0cba1a1464d4aff8f1a1f1c4f787c114061ddc4808d4313ce159c6fd8aff1b2242726fdc0610eee24046a189e70aca101c337878d0f8e27bc3e08a030ace028c050808100be020c6fd909d118619ac38d8c9aa13b020403f808301be03944e98e4303720e7455d83c1212f0b041f64dfb8eee028c050807f01061bf437f876713f61bac33588c3016e02d42e7861d0afd350e3c689010eee191c051809d010601842a68dfb13e642643e087c7092a280c4f789e3212e350c4fb86b9190e1bfc4fd866b0cd2230c2328581020636944e9509b837233d26a1c9f30146028402f80610cc627ec38d86ff1a861d9a84cc4070885425e3bb80a3013e020403f808300c217ac31e89ef0afa15fc2f787cd081627ac25d85cb0cd602f446147cd8eee1f326fdc65d13f6196c4fb865f0f1a1ddc05180a1013a020404187c114061d443b3871f0dfa1a1424a879708ca24e45af8dfb0f4942560a985cea1271ccc4fd5091880e10fa828c40720a13de602f8cf7043e3de2847c5911ee13dd63038f749e2f14fc78b508d88261a2a61bc413186d422e16687a6a11303ac2b35087847209ba842c4090de531e636381fd18f2266a841c30d06f5420652b8daf14a541fe0bc8c67003203c283ec28f0df141d619a833102ee41d283dc30d066241e61d383a900dd41de1878661066a0cc4346868f02ee137c83ac2bb00dd41ce1a5834d009941c64458950a0db14ec836506f8cc21a42836c58b0ac941ae270817b00dd3a7629a8e9ca0d30c347e5506788b62d045f286b31386040c333803ea0cb22342dc8f870f5213cc0c580a902ba0b443fa87ff1562209c3e98ef902760c2445950638a52166c31d506184761ab2210c7070841058e74886230c4a14540b18acea0bf23645a081a7021141763d38bb912e20b14558505b8622198c18789a3061a393420486aa8d07009c0128682a0b300b418287d2a0af016c487870aa0ab039407681569faf14f47eb8c76920b274c009801500222412820c2fb067d03ce05d80f29ef3028404e826e8017002c7bc4f9380163e4a38ac00b0e292ec60058bb09f6f002c7db4ec180163b0272bc00b1cad394e0058e5295ab002c56a40878016021a728c00b1ca102160058084807b002c01e40898016022201fc00b007d39260058e488083002c02049a38016268a5fec00b17f9389e0058e269bd3002c6f44b1380162c4a037c00b00dd3bce06881b92082045c77987eb0091414e0bd816f06fd414626f843ea09f168c093504d89a212e2825c2ab052141260b7815695f30bec57c4f9f89d63e7a823c6630d694116199833706960872562c425083a2b12357c00b007e010435b88eb0cc61cc4357504384563b6434f41fb83f607d4563504183ee0bfc1904c1f983e2c8a81fc6630e8e3f6a811c7430f71402e0228ebb005611da76ac93f15752dc6363842316e23b52800c6130afd3fde23285849fcf0bb40fd82549e93108c7a44d71808a35c27bdc38705fa24d2796c3a10f353bee7e48e2a9dab07f47bd877116393b1638f87a69d171444743c2e90ecd39be20b864d0cfd375e0dc811092ab255428d4d71889211da6b5c2a104b52ef6812877319292ea61e28ace932b1f043c749918b92143437949818e9218543df4971830a061c3d4496d991a2aea4b3c79905832e9443f4065859a0192033c1d5039a0c72032c2c107d500b61838533116500ae274851a803f18ac2758518801f1054563400b803e25b4033802b005a3f24005400d8dfa38aa005c00f001a002c0328c9712410196032899507822602032c96700ce00ac016801f12da0cd43c58065001e0034005898107660ed446987b91bb61eec4b887330526068c1c14981801e002c006801f12da019c015802d066a0d344828337070a259c2c88981037225e61fe83ec92cf007c4b68067005600b44b38995078225e44c08335066e0e143cd893f128a2efc3f2878507da26440dc8fe692f3007c4b68067005600b419b838512f21e6a4b3c01f12da019c015802d12ce401c4c08979927e2efc3c28b291321259e005800f001a007c4b68067005600b44bc893f128625145df8d5f0fca1e144c88335066e0d341c2890503720fb431283b312cd25e600f896d00ce00ac016900692eb10742a849678bd625863e087ba92b30e142bccba90f0d0ff65d1887e873314bc2a941d787323a2a031c399063a00be14e83ea80531ce43df401fa016259c007800d001635c4805896712c200bc082808b00c600ac014800f001a002c09381ad1fa2066c0cb801f132a1efc81e8ca511a6019c032800d20460e0a00fd00b12ce2584017810512ea25e44c0800b001e003403180290056049c7e8857f0a86234429681ad02fe0bec4ac801f078217bc60c894d1296254c42f886b106622343f28ec306820cfc0eb85b91f0e32941fe80af1cde04ea126c7e5177902462c68f2c805f00bc4ca83c112c2018c0e2839d0f3636e44a287e5049900be805896712c2018c0e280910af2002c007800d05f6019c3be8647005e16642c6892112f21e147629000805f019c805896712c2018c0e280910af21df4017802b0ad225e40488ec505f635ac60e45798056) (q (ReplayFast.packedGroup 6 0x35ce1e18cc58e561e9a0c5c18b13fe1f1c8474c37929a252c4648ba5186e1542640cbf10731062e4e9818b13e6265c049808100fe257c0418c810bd6181c2fe8a0313d614bc3c28c8f1252249c5b58b5f0aa21e9420e90649903361448080a3013e020403f80830c7a163c4f186c308461e24494892f124e2dac5d288a316be1f1450187970e0e1c2464c8cc519f2320478a89ea9903027c48080a30c7a163c4f1842316d61c1c38486ff13f6150c2e585c9096e3b3c5d2861f0126257c067805b0fee22f441d89551d7608040e588c302a63202662c76f0c9a193c66285548317274c48089970146027c049808100fe257c0418d730b1e18f42f586070bfa280c4f5852f0f0a323c4948927019e2dac5d2888d16be15443cd87971f0e16e43d287a90986062a6b9c9e313a601fc04080831a8a35cc6c889eb0a86240464c89db1b3b0fa42e5877d061a36726c8c52f07d21e144948b6b211a15426b9c9970126020403f895f010617ac30385fd1ae6280a6c2c901132e028c04f8093010201fc4af80831ee219047ba858f0bd617f450189e31ae727ac2978785191e24a449380cf16d62e944468b5f0aa21e6c3cb8f870b721e943d4841f03170a9c0c584f31fbd350e1c28c969a170e140064d03871a1e6267dc77b0a8e03c419b4cd3873e0faa65cc4b70b9132ce1818cdc993706c43124c3b881611925abc2a107d51f361d98e3e87d324041f446a99e221e02353c15307010fa61f487cd0d5227fc3bb80611876279c2b28cb313e6424435386b713ee350c7bc46a78d5227fc5ab877707d230ec4f385650f9a32cc4f9840708261a9c323867b0dfe27ec3358c9a99671ddc2b284070106196c78d84651afd30ee35383e90f9a1ddc61d865f0cc2326e46180b50afd30ee1f4854d0d4e031435489ff00c227cc84c8d031a161aa44ff86a70f9a0fa4030854d213227cc6818c3b127e1ddc040807f010614bc3cb89eb0dfe172c4fd8c9b1c21328637f867c8d4f1aa44ff8b770f9a0fa43bb857d081615fc65989d30ace279c040807f01062dac5d28ca1118602f42e589eb0a5e1a9c3cb8551192a27cc37f867513b6326c4fd4cb38f9a027c1f487770d5227fc04e812702061e144948ba50afa102c4618ca18cc219ac66989f28fbf202406a43e980fe020404187770f9a01841f4865d0cbe12ec2e489eb0d5227fc32d866111861de465089d30f0a1a9c49489e7174a162423285850f3602d41c2856b0d0e0cdc60d8e428d4f14bc35489ff0cb627dc3bc8647014602843c28c8f125224bc06280d116d62e9457889db0aa21e6c3cb84cb070a0a9c37e8337042e1d9c4eb871d0d7e195434e83f719890fa63e686a913fe020403f808313e60fa4331866b0cd227dc4618ce312522dac42e87df1c861a9c4f38ca113a603441cc89eb1966277c17e8e9499431ddc2cb81031fed1a9e041808100fe1f7c721805f07d219ac10f86a70cd2230c3e687770ad602d433486630eee4022353c9f30d5227fc1f4866313ee338c4978af1125223c435386470146028404e84130cf619fc37e81fd13ae32843b347df93e61aa44ff83e90cc627dc671892916d619a433588c30d4e1ddc03087df193615ac2c49090993719a433588c313e6198c4fb806113ce426435489ff19c624a45b587df174a1de464d81f1200d32ce3bb8ae299371aa44ff8ce3125e2bc449488f10c8e028c050809d198e2c7437e89e3091e33ec3b347df8f9a1ddc040807f0106031405b80e50b96279c1cc89ea87d31a9c4f986a913fe191c4fd83e90dfe331a353c9f30d5227fc05180a1013a018436186b713c627dc3318cb31a86316c3b386a7091e42642cd87c88f9b1aa44ff864700c21f343ef8c9b13e635cc33189fb07d21bfc66386c313c6162484c8cb89ae71aa44ff87cd14061f7c64d89f30bd6028c05089f719c624a44938ba516be1e9438e8dbd0ed218c43e44c9b8d5227fc50185eb0146028404080830cb619746b989f70ea21e944a68bbf0f021af44f18d910ecd1f7e35489ff1936278c6c286bd0d861f7a6b9c65b0cba35ca64dcdfb0f9a028c0508081010642744f9865b1b22326a84ecdfb13f61aa44ff805f00c219bc37f871b155e3de635489ff0146028404e86b70ece124c35389f69ecf16e436887a49bf71aa44ff86630cba27dc4f986b71b0b1f3450186a913fe339e2f58d848f9b1f346a189f719ce278c6c886a913fe27cc35b8dc38dfa2aba6c8c0a3013a1a1424785730929350e02f80610cc6196c38d4ce78d5227fc35e878112522e946de87cc9967198c32d8cb49903211c4ef4be19ece146257fc8b70a311f3605180a10ece1ec43b646a995fe320457f8ce70d5227cc32d865d0f9a1bf432f808308ce119457f87770b1616644f389d30f2e24fc49c8943119220645af8d5f17c2280c3e081b9177a18944ed85eb19ee16144eb80f91b852f8603080830d5227cc32e865f097627ec32d89f712021c7c65947cd8146028404080830ece1db43e087508d532bfc2c58aff13ce32043548aff0c8e028c05085910b3227bc4e98d430f9a1d9c37e8c868f9b240438e87330dd6280c3e681b917c1350e354864713f61bfc6434cb38f9a1e92354c66f15fe018465985a113c6424435c86a913ed32ce3378aff00c2426435489f70d7232062ca89e28d5319bc57f80a1013a) (ReplayFast.packedGroup 6 0x20403f8e4311923b5204ec083010201fc7218ed50106020403f8e4300be0c5c4f383e9013a356c64a409d90be2cfc4ff8083010201fc721809f013a274c2cc82fb073a0c7c062812701f236b46df8a02967f020c040807f2171017e02f8e9e81eb0e4c80d405f85f20c5c4f3808100fe020c07a8017003202e418a80bf0622277c72183930f3a24fc42f805f1912274a02fc86513e60fa404f809d00be0494093834f0b5a086c58840f581ea425c60a89d281eb03d44e9831713ce020c040807f1c860be481240f58106020403f8e43157624fc42f831700ba03d46c18083010201fc72189d705f2279c0c580610bd2027c04e8b3f073a2aec0eb8ec3063a0c7c0f980cb19be16640934cdf9286357c0c589ef132e024c4af80f90242337c1de83bf076a277c18988c307ea1f3c3e58ab1193e144c311877b031627bc040807f010617ac2f6857d13d610242e44d838106020403f8b2f1c860be418b89e7073a2aec49f885f1b060d3c81289d29b070be4050809d1bfa09d259fc59920110c5e18b89ff1202373c18b89ff167e42f459783e900ba03bc2a090be9a9b0f0458a8c18965f21944f980a1013a2cba5c1c5f316c90c5e6468083010201fc18b90b28fcf03ac3eec34906690c5e43289f30fba0c5c4fb8d89155d1f763ee8ccf10ca27cc59f82170fce158477d47e790ca27cc59f821707d21a3a3eec86513e610cc59f83e90d1e25b46c14317967e21944f983e91a9a421c6cc8019086614fc55090c517061f9c3be83170e721f743db4b8393fe020c040807f10ca27cc5508e4307d21a3c0f8856b018a2e0a862c90120d9366659f9087118614ec1f48901218a36644ff50c59b9e42fe05c877c9b3314ec3c28929174a0fa455d8d9913b5421e43289f30142027410590869a9b14ec50190bf167e4314863893f19da2efc6a68d46a18f020c040807f216533b66768938a18b21944f98ccf08662a82597c217165d430e1c98798a1830e3471550bf87d21df285ec5a521770d3c3c950b992da390a59fcb3f1d3d353648085eb1b9e162c3c98d4d162d37461e09040853f0a8c14f82549b3b2e946814d2983ce08fa59fc58b167d316e0ee823e967f1e4c62d8dbf1406062c4f789d710ca27cc59f89e313a60114480808100fe020c0dc8dd113b632d440a8b5f1b5230644f585eb0a76367265ac901022e03146e74c5b9202020403f80831a9616947218abb073a24fc42f8f7305f634a2432c8651406316c65a4c878c92321a85bc1df043942d60628338a1672aec7215093851e1bd265accb510ca280c05180a10dfa1bfc8498766996b27fc55789ff10ca280c33786b70d8627dc4f18cb52163116c6db50af81d60cda5a9c54316a53ee61ce8fb91f8942b600b80f4a1570ed479950a98a76429e186877ca12f062c4f781b9061a277c1c683b5212e1e62852c3ed07e60b0c17750a3974a32a262dc7c110ca280c33780a301421dac3998c5aa143151c2a288c2a13f0bec1a1509d844630d284cc72b211f1e9c1668d2697970d0c5e58256a11b006407750839a921e9a832c5a50f253f7e15082a707e53de6264862a9eeb0a7c17746298be618a2693c6490d3d2ba637f864b19ae19f41c281f1066123fe1e086490d7608b465e869e90cb2ba44eb83c10146028469388650dfe23fc4fd48659a4e2ba44eb83c101021e8403f83df10ca276c7ba89fb0c963de43d3894b174a1ff43cc86dd070a0e3413b908313bd3de605180a119f93dd657489d71a4e0f0405180a111ff23fc3b34d278cde017c0308d270e353a7e67989fe9c8b0bac3fd4d2795d2275c37e886513b60f0447f807f01021e841ef80a30142349c3b5486583fa0bec1ce88651575349e480807f0102020c0c589ef0dfa3dc44f58d27061e39143cc893916be30642f585431b3939161c2838d1c02277a47fc71d0e621e9c4fb894d0c921aec11688fe9a4f3dd43a98d2712020fa402e8019096e172437d85cf1c8a35b61bb877c9a4f0fa46cc4ae98cde062c4f783e90146028404e808100fe017c04180611a4e1c746b689ff0ece1bf438d8ae913b60d2c1398e9f048a416c7b889eb0efa3dd62a5854911853dc66148da895d30f045748ed49d3f028404e827503ba09ca6b6cd270e3a1dfc3d08d6c9b5317bc60c4d87881211926b6c18b014602843e4876a9a4f349c6d489fe9a4f0f043d383c101420274040894d12a2357c6b68ae913b60d2c13a82730412349c1224ae990d6217c48080a1013a0bec8208f710446279c1378ae91b9d35b643583c1031627bc040807f010617ac2f789eb1ada390c17d8f7106823a7c4f34d6d8a8624046ce4d278cde062c4f78d271b0e279c7b889db16d216646b64f7190d6217c050809d05f64104111826f04e607c41a78d1f13a5361e480806120da14ec2c58dcf087e10042c08d4d0f2534a6062831f01d6276a1bcc5eb1a51062e7b88d8706f2028c04f818b0c7a17ac7bc8cf11405062e0c5858713cd3dc60c589e70b0e3dc21bcc18b13ce174c1bc418b8316164c7ba8a030146027c480863d0bd630647ef8b4713fd3f7e7ef818aa013027c04e805d025e04b405a80f49fbf16ac3e38f709eeb1f147ba4f798146027c48086070c793a562dc8797092e1bf43794e119f7a10a26fdc5490ef92b8e2a58ae29b23265c04983c3078a2ac26c2c211066d))) (q (ReplayFast.packedGroup 6 0x2a32835c6b70d8a28aa02ec05d20d541ce02e9072a0f7017483d507780ba41da005c05d00151c5602e8714976301745d84e5780ba395a729c05d1ca52b5602e8ad49ca30174728401380ba004a008c05d0021005602e80149cbf017472f4bfd80ba2ff2713c05d1c4d2c3e02e8b0e96270174589404d80ba0132027c05d009d2c0e02e8b0280df0174037504983424122561c6bf045a2b0c3c1510d8d6e07fc58d82a70639442e02e807f0022005400980410d65442632486b70cf5441e02e85db0bb201ba882c77b0a7e150419a82090079440e075817302ea3f2c3bd856682671fcc09987fe9943192c650421f856e087a880c7c51c4143fe15c8336909f017400a884ea1fb1bfc64350fb8eee137c270856aa0eb017410b8c0f0d1e137c83a50f9963e2b0486290f78ee20d0a87ac22d150943ce330865b048143c602e86071c421edc1eb8b030afa160c2a38108a1df1f1c5cc507980ba41e2876c2b721d705ec1d750e98582340a873c6231d262f82872c57d0b0a165c0844ebf80ba005475f50e38a0e43862a185d116a6172486fc16f1b69437686d857f0a76151c07850db816a042286cc3d506f60b7c3df4e29835238a25f5cbeb1769435e3bc86b113860b8c11f50d58ace15ac2cd843ea1a701742ee85df00dd434668a8d26a19f17642e750cd8df21bcc16f8290a19701740098011002a234a864c6f30dee19ac16e8290a18f017421c8f1b0d161a3c4d984e1057201ba862c22d0d821a8285fc503081212e285cc01b09660a4a859c31506262452850c74f0f7d36d60cf8db4a12f18fc3ae863ca10f052c1c0507d8d6e28fa82cc4570af9414638f8a40a09720f441a5047965e22ca808c5bf0b7206348085009820e02127d3c1a501853e9602e826b00993e8e27d8f36868f0f2c1818346820304040424fa1800228ca7cfcced0f2d3e4e15482f6816702cc09d4f8b84ee1b72613cabd184e340a79ec23904e13bee2c8857c9a7f34fc6544eef9a06309c6964eeb8e3e23fa76acb5f11121ea43d285b905a213cc63d4ec18606395274fc3031465398626984ba9cab3f643cb4e4f949e07f450f4e35834a0f626fec5d10b9205bc0aa4dd780d217a26dac0bd02a9333e02e87bb199e1eda6d6ca07215628ca6ccc05d00223e4a6c8ca3f177a2852564c53103ee2b226c3c3ad0ba217240b784dd0bd1300e0dc8c03192935e60688dd69a9705dc1d84d318c321d243db44438922124c26b844299f70b5c1394ccf834a2c0a664d025140932d60258272993b0b8c03fc05d00fd321e35c8c8680b30c6402c4c5d8a7633ea5fdc6cd19912de63808d788bc701740b5806e8bc3178403585e2965f1dc482c41fb804a07ea562c025158901663d0805896330bf47d34a039eca3bba4ddc779137527fe29f8e6093eb261c4fa49fb8e2e3e2a49bc6bb126d27de2868e4e93e719445bc49ef8d763cf24f3c73d20c1278e04d8f9e93bf00e47d049db8cce39524ebc66b20f9274e3a19046884f0fe4213499785b63baa4afc5031b0d1a1634290509203077c8254865817a3e92202c6631f450fa602e801300220054475408380ba004400a80131345020602e8b1880ff004c7604061903e233a02ec083010201fc0308e4310ca27cc1f4805d073a1bf434681f103172fe469a40bb88261a4a051c3b30f4d018643289f300c2278c1f4805d0dfa1a2c346842d0422333c05d40a18e723d9204ec017042237a2030c09d07d221944f9868d03e2020403f80831202253442f80611c86024e1ce8d3480c3062c4f3840513fe2cbc4eb809d1202253468988c91296024c05080a30ece1c744cb84130aa201843b78d1b13ed062e20289ff165e275c480894d1032062c4f78d4b13a606e40228cb481272404049894a920310144ff809d193a1f0450180a1014636cc3b34093880a27fc5d28c1b13b62cbc4eb86c113ee018602e886513e62fec4fd87050e0610144ff809d193a1f04501818b13de2e9460d80a101461d9c38e809312be1e6c1d087d11202274c0dc8061102a20645af88e70f4e18a46c84901880a27fc5d28c1b13b6211c4ef830d0f360e145b589970826352c1a689e70666230e062855880c3024c4af805d10ca27cc5fd89fb0e0a1c0c3ec880b080a27fc4ed8b2f13ae02741f4868d0422265c233808100c2011408b8115014e03642a6823f1c6a10f2202c09d0316028c050877f080a31746cc4405813a028c05087671b5a0fa40308467132e10143c089290efa0be4480809d10ca27cc040807f01061ce46988733176637144598db50f621a342c285c903c202fc4f588c30a5e10cc4f34db5813a32726d6c18b0f02249c5af877f013a028c0508a030f9236d26ccc7c90ed9317604e80a301421af462e8766880b101429d843c9b130c4c3be4cb7836632da6c1c53b0ef9351e2f7862299bf15c43c64b3f808a096a4cbc86513e60fa404e868a92931dc47ea4317802e03ba04ec6fd00b9017e2cb849480bb1e5c49f8bbf1a8e21944f9809d062e017c3cb893f1192250c6af89450fca017410883e9017742843be409f8b3236fa02ecb2f13ae279c0c589ef07d2265c049895f00ba0e143be852d013e0cd41a689d3037225242a985510c5618941f682eb05da033c26387d11f3d027e2968aed13cd01761f4805d06620cdc1a680f101761df204ec09d0106) (q (ReplayFast.packedGroup 6 0x4822942c3b5149d483e90787a4a50728dc0fe8a22a50341e41bd49918a923d1c4c89233002949fe3e08ddaa4fb07b43be437786ee1be26b6cd6d0df1367e39987b88b8f1de42e38d9e9c030c4c700526f862649ba93dca2b0e3e28b293cc6671b1149de54d8a8f148228b40fe8af8a4eb142428686b4a4e708f40094b85970a1e02938ccad14c149be1478382a3770f048dd526d8876477a935cbfb155a335a144c289002549a6399918ea4cf25346899080a43314f490c8566a4cb346c50e52638a7a48647eb8dc5011a46d2930ca8d1456266c51f525f866e0cc41a680f0a4bb211c92dc93f10d6495292cc92924af2e949294c7398e6211a92ac22d1bc5494e3cd838d183628ca928c38d073a28ca927c3c11c7d3a5e5428e97149949365298a871e62285a925c3bb148d49262cf9088a48f17349248154a41f1ea4923920ea493152c2e452478e3e484a922c57f1d7714242324b4d969a3aea921c0c5066d490605e803c971b150c5c64991896a264291fd13906ad09b6027835504d948f61b2836105920a02141c01102920a0c037523b86a6049291cce7313d9451e8a3820093b7020c4ed89a2a46f02d401e523586ae2662919c6f305be1be2918cd2d14a10a4637b808f052148be10381eea45b071482742838e960a0c37a522b829e0212914c5fd1afd489e2838dc4a44b0ab419b522387260d92910c581016a392290fc66b05161bd290ec145029e487403752198b9248642e7521d9d8e021290dc1b9071a0ed44c44e9f85f63a7a90cc1a32369485e5498a9d1bca2ab46544c7994aa2a4454d8a65145e290c32586ff18f12f362c38bcca42b0eec527521387762942908ccdb087e13742e4520f8776294a906c01102a9482e6f38578a413479c3cd8ca91bcd481e6d68a3aa40b48143d9850ea40b0f5430a8014a407306c51e5201850e1be28f2c1a923c947fe3be91fd862a0c4c72451fb90ca160a8f4c7790cd647a28d5c61123562c0c3db51ab8c2246aa8efc30d23bd47e60d28d9893ef006c8f089f7035200527c0c38d1f02306a8fbcc1b148547862a491e0a3eb1df44e783110109478600c84b723c147ce0008a56a3e3175c03751ef861e0c4472451ed94e229d47628a6ea3d705e40bd83369f033e041af51e9818602128f3c847149d478e26e84450a7a336c8f1843ea3cb02340d08dc50ba1478e00c91e18ba205bc0d08154a3bf41e419b51dda06230628edc92f0f0938e62a58e39002147661728e632191475e0088505212b152c84a504b80ce412a8eacdcf0b1602d42c04d33862234ca8e9c6d306bd47462c2857d0b322192840ca512102287a4b2c4d1080610f240ec81d12c939ae3288e6b1d892e865d08c88a0a3414451f51cf86920cca8e6c6150b9215242a58088a36b02dc8da51cb8a92152c04351c9952629d45338a991c8e321a8e3c06b00da0eba8e2c8f30cf5470e1ce8a3c926b2a4c5228a311532391c17d839d1269470610682bca37f0c4c1708289851207ba8dec3d507ae004a8ddca29151a2a3c7628d151b5d46e67cb8a30a36f0b9416e86f4a36b05ac0aa51b3811e02341ec51b18d6a079c3be51af8ca21a7a8d6ca710ca229ba87ad0f5144d46ae2a1857ca35330745204f219e422a6a8d3ca8f0e3e2a328d2c08f234702341ef51a1845a1fba8cfc34b06614676333877c9b93372454786511519466e1988337069203c28ccc2fb1585465e243919589ae10f28c9c53b1e35464627086f2a31f01bc2578e50a31b0c3437a870f1c4e421e83c908691f71adc47d8d269973152465c518b878e0f2455851898eee196c2c0857f0a1230ea0d8c1b10c4a064408a518784561c8c34f515180264542564cb1d1e0e156456485509faf14f47eb8dc50b9d46168968336a3071cd439b8d98a303082479e4c4b8a52312a8bfc30b105545f63a187bea2f71df41878311008145e63bc8334a2ef196c8bac20b162145ce29d858d211145c61098338a2df15f42bf8463020a36628b6c0eb012145ae0818584a2d3196c356516788b61aca8b2d1570d55458e46c8b410c3618646cc51618cb6431a861c3932186457e7c08360a2bb1d043df50598b1241628adc569136603ba8acc1f1183d18c6318862f0ac9455e2308040a2ab3274358515388c21ad28a8c011002a247a8a7c02f05da096a77fc1b51dfd45362a38545123d452e39d873d1b3145263b58763056a0bda8a3c8390fe5451625b90cca2871184231801100810ff61c683fd1e6500ae23b802b08f545060268492a27f01bc21d8564a27b199c332803ca27701145c751398b3e434c2b3513784220cd289ac74d0e9e3662899ce5f0a8a1612898c737225f0bcc3b3512d86220c3c48f50178e4e405a895cdcf20da05dc26f806ea24f449c2e551298a7a31dc893c5c9029612bc037504b873a01941f5831d00c6092411a904b04053c3e1e086991e1d44963bb86fb12ae265a7d8c58b1afd19163228fb10c75448e2d08dbe86c70d9c1b1830906160e5c1ca8ac6a243082c34747ef8e3e1fbc670511f97b60d7a88ec2110d210a2e1458012a2371d3c3dc5119870a2e8a88bc49b159d44566de86f49a5f0cc46978336960b192c66b86ff16092f1e1058bc698f71e9c5dc8c7a96af0a9c5ab402f854600ba889c305044a3f52888c7350e6e0042887c777049d41ae8358a290d7e) (ReplayFast.packedGroup 6 0x1ac2709246a74b495454b4af3a4aa2bcc86253a387ae0214998c54b26614e8638c8bfd02964b7a906c65d2591065e0cb816924194e7e26985d0a73b292494f8e64a737390c1c990caa7331ccc3869398a01b31dc80681a123694e6632e91b70dea240434852ed896a4d8c9768abe92af12d44ab53639c4e4b220e7c6490f3624fc4799303127221cc4648423163a321c2a885590e121dcc298836106be05740e7936297b70e345d288751a060d7c37e8bdaa72f0c0c45952c18026005446f45c38b864b0293bcdd72571480e93b878912522e948519202a4ef29041ce9276a72b1a8419d882aa72708c419f534fa726428c9a753939aaa28f297fc929174a4a7497f9202a7230234047873f07b21ef2674d20d002a33a29c7c187008a0bba9c6c3d515aa021a9c5c53d0b9646d42b5498d873a26324c8c669096e2642591cb23240d4e263be8dbb8eee054c6dd86a6931b0bec4c65387802a00449a05385924e2b041a253838c4a4df29c0c6110f6d258e2a48962a6ff040c01e537d908e29329bdc7330c021eda655ccab1d893b0e3b98ec2958b192458d8ac50cf54de60a98088a6ef168c2b253758ee6154a9b9c5a90692039c0e08e3092af255c89451ef851e07ba6fccdf923dd4dc64238a08a6df02b406b536d8ed23cdc37b536b8a6603529b0c60f0c264d829b4caf119a94d9e6aa8a44a6cb168c8445363993e45fe753917f0f954cfe387933ea637327c3e887fb116e06cc98d479f8dfa1e7a9b0d34d22a2247c14686a6a6bf0c4c1c04b678cfe2d9c69a535d85ba0df29adc2fd10554d66481887106894d5e434833ea6ab3d048064faf802a3eba9a9ce270e6e398a2a7c8f110ba153c4594d079a0e0c543be5215a42a3b129a8ca4d05fa28ea99ac9ed10094b1e04d80970c5548f60fb923ca11f10843b78f349e27306c51b4b7996f22ab47d64d2787261e6a1b1c4230c924cb464387091a4e39ec49f893911e62324689887306c5349e2118649129a252c47988c91a2621d41b1489d8e3a31d21b1cb1d0aa2227429881cd039e349c3d184f906c606347894ac9884619242f985f5265a321c8478709127e23cc4648ac8a11f19247d68e1f193e1fec39592c711fa252c84752c7884623c45b58ac899a315642a880d319a13c0e38893349cf717cc2fa8f031cf6327c96387a6a69f2e9494e4f138ee614cc44e81cd039e349c3d1872b06ce0d7c3fa815f1e254d3633592c9269a004a85ac1f12169451600d866922894d3639b921ea697081c14282bca69319a425b8956a68f211c5285345908e29229a1c847148d4d0642388d2a67f12bc4eb533d895e4b4e0bc806e9f4f0c549698fa700214cee33484b725923f6c956533980de41e40bc8338a66f052c2e85087861a421c0375335874e0bd4143821305794c9e54b9327145d189e45b8626a667150c0a9831525a62ebc1c18613051a004256ac66b06262b52998c31525a52ea61e18ba8a65f348450c4627956214640d98626a65b1c1c6419302a65721a492a532993de2ab47e75327a4ba2952894d1072251470614291c0a5af19a425b92d6a63f0c3483c931ea64b3c7c52853238e1e12bc29284350bb2138a990c09701320fc275fc0111d7d39ee7818e7aa63f0df41bd814b26214c764988d5f125223c40dc8f790c56131c8844ed99db21e9c16182cd04a94c6e28c862a92c719a44b153198136025c31589eca62f17cc2fa8ab11e5a1f4298ac22b0e56349a989c22d04b14c46143806ea61f24a45d28f2ca61b2e94809530b807200dc350530987861e9a669c2ed19a54c1e2658796a60b0aac85b4ba99e5a2ea2981c4250e0e19ea980c4f109454bfe851892895d323c45d28ae8a5fb0e6c1f652fb832e05a40e142c7858e1b8297cc5d320c54bde07c8114a5eb294438f8a52a5e7039480652f1957a28ca977c90b129d2a8e2e8816f0e29200e2d1853d154500260048802a5db05bc2e852eb81f23a0a28dc7db117a146a0c3c191030d4ba61c982fd06bd061e0c381148a3711dc23c84c70a354b9e0da8acea5cb14f42e99248a5c7130403752e187822a7a96fd10718ed213e1eb83d50022213a95fd2df1835475e25d9094a39b475c571484f87660f541eb884ea3334afc8e6484f87d2213c8cc8ebea5bf08b449f886b20814b7630a8afca333466472152db845a36bc17d8af31fa91a9e18a86a6a5b330a43d352b9861a054c95c8ae2a5af114c20852d5a46e15a2969c15315c63eec1be85d1220e47c40bd84d30bd14b46008884e9fb71cdc7ed52cfa36e384a8f8c5d523e14b3671e837ea597257c2c24ff7802a36647fb52c9896a1cd43794eb787463ada963c72b0ff54b1610c91dea58717648ef52c19f76441a95fc4b10111375e0368dd6a57b289c6d78a86a5774ac42c252b98ba2134c83c92b7976e0e0416e8292a56b0adc1d852b3922a23ac490919911ad4ac632f866100794abe60d8a44a55b152400a81510ba14aae1ce8a42a5530eec7e0523b80a248ea953d1eb0bd14a9654f8c7314a94a8e60d8a3ea543059464f529f845a288a94ecc1b14814a068ef830d05564a0294dc73315514a6632886a0a52f010401e8582a52b1e6c1c68a56855b0ab437c5293948e288492a8a60a5233ce45264d759aea494a947d28712954a3678f8a56a517183c3098014a5131e044949287974a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c978ce4f278a494c49f8939128a23245af87e5249a1c7c9788c73177a28229e2ca4514ae3ba450d539d82b61e4c2cc8d23149229bc5358a0d071a06e44ca8a751ea60eec6558a70a0ef084483b52158ca220aa7a9d2151ea516ae2d58ff2a6b3085c1a59351a0ee4b2e13a827105e609127a9c65d0e1a1a2c34689651ea54a4e38c868aa19b1974386868b0d1a259410c82112199485632e870d0d161a344b28215041643323eec2170fb945161088b10a1fb259491989010df143ae73d8846a1870d343c950b7869a382a7f5d1b30f7d3dbe0be819b038d3d3e1a78e0a82b72cac0ad4e7b928a1f948554e4f94a229bc51f8ee9142900261fd800882b7056c6c8c7c10f764b745808741052236fa43cc3031f864952148c5430b2a3fdc0d081a5259617420adc2911b22150c564887914d629341c68e4f14764d44000815b069e2842727ca8b0696289c92a8feb10d12b262a18a9924264d1c5a78ba50b320d3474f8ee490f3150c6c882911cf621e4929893f11922b2452291f3177a0d3c50d4ac9a4a624fc4358543159215fc07c8e4f1d933a0c519487990f229d273dc543069a4f542e5859510ca15fa73bc833183936461488d90981b4a9c5224ac9a4a624fc46485950b3225747648ac9134a27645198a3507762bb243cca4912ee27944d88a6d146e0bf41dd85cb02623034861887510f21c1c384894b128a39ec6964df9983619247ec4d918f2616549ea4b259cee34b2591c0b702d603c2148c5b1053a0a444dc89ed149a2a2c948937d071a0eec63984f912721cac439830316370d840c68804853b4d1c49f88c914de0a749eb8d91075f166485d429d853a1e4c1a68b4e853b16645a742918a860a442bf857d0f2603e4223829d14ae293c1d78e4f14650ebe1a58a1f0d760f04116935917d90a7614887930a8615fc07c85b1053a00049498e4f069e291490f8b22853b0a443c985430afe03e42be8dd7164a43ac1a59073137e37e42298c61092a1d743ab84d90bd205e48f5904503e242dc0f186f5241224fc49c88f310d62d7c9d7829d242a0d8e35d8ca0853b3a0c51842919bae2c94875878b0b2a166414e8a49149e291c87e8c8714a61bf41488ac914650a468a28543139e234c18883330efa48dc9658290853b16642ca85b1053a3b245648f4f000228d4522896b134a276412386b906c63ce214ec595053a0ebc4c989cd14022a4c7e08a6715db0e340e743af8b320eec1d791e71ede284a1d7cb251bae43ac3c5859507760a742a1838d108e31cc49f89390e3e2324439895d05420d8409883af139e17444af84b70b0a48dc01e831120890ebe9dd89c513f2073e35c81ce85430be43b98aed06650a762cc8595164a1e2c4f289b114da29d49e28a0d14b20e344238f39077631cc1d781b90d7224fc4a284f90bea1cac12388f30fca1fec1f7885305de0a8414e8b1aa54f409450d4e4f8b624a4c9539253073a24fc464885f177a28241a78e9f1c9e0c72953d29300020d3c764864916463f046dc529394924f6c1a78f4e95932b245248a0924a62fc45de4ac99e9e0bf4929893f11922574812899d1416274435c8a1b15923ce2592c78d0b322c945a7ca5115322a149098a151ede4d1a592c78f17321e342cc85431bae16c45928a4914ae293c5238a0921fa321c52986fd228a2d3c1a5925b9d3e40945194b4f949e375c50f835111fe273c38e821d11a61d8c18884d9254d2c9659289b915164a44508937d18e60c0c27c893f0e5621ac8079334964b2d3c1a58ec90c923d3c5918fc1143633945224b2387763a7c929838d127e24e44a2885f10662d7c43987e50a663b141e787a706be0d846d68b230e560a641c88b249e9f29d45068a3724a60b047a74b4fa73a2d3c4c989cd14022a4c7e08a67071a31340e74b4f969e496c5144b4f87761924626838d108e24fc4a288f310d6344c3f28b4f25264c2c99081cea73b29d41da8a0d273a2f0479853e18c92108c7bf53df95062a2c5138eeb150d4f7627084d90ed94f6e0008a48a7b31b0451453b18032152c9d885d0a7af00045284ec9949e28f45498a6d15063b245094f7f9efe1542004c1f70011485690a8a92a7ab150c2e585c912be47429e9c2e104890a46335854321be161461d850b0521272e33089caa7a30214044808719d14f3e29e85d30b3a159204ec30f01394f362118a66a7970ac41598336a583004496053bf9782495285acd1706892fde419893f24a52d562118b5505f220ac47788c5163a42d42aa4b5588460ccc19880c503e22fda4b1c1dd007d0ebe2a189cf12c6257c2e885c902de375c71383af043a2d5486649bf8a864efc2bf49638a86273c6c3858523a2258c86f85cb246e12bc6eb85e902f626fa92dd25b23cd4f266548aad1bc1485690a8a8ea78f0e1c68853c5949229c45368a75276e1bfc61353c3834a4f0600c8108a77f15f44af90dea77b414452253bb94c61c7c53353b9a34e2a4a9dbca710e3e29d29dac93f2411437e2e490df0ba1457e181838d1a060ed48af53b384321a429d8c50709754ebe54a925514594eb654381b9142d4eae0468019096205542e84b25964a04f290fca3d0c9228fa871c50b21c5369e05e8da70ba2134c2e54aa39972375c25b8cb915464512141d21f0506021a9d4c19b034a04b29d3c3f70d3946462579190a48f) (q (ReplayFast.packedGroup 6 0x4a7437f8a3c92e726b44b98a3514be3bcc60e4273875e09cc53a8c0d289f2da49ac8595009d30366068a4484e70ebc2a182730b2a2da48fe944da87a17ac60c9443289725446af894b174a512aa24ca0d146e0e7458a543d8a8615f42bf943308ae50f28fec5951eae2f4421691fc84e70ebc027935904e6511e5378a15203e28fa139c3af009e4d64a218273288e252c4a88953174a357c3f294490bd62e94a259442a89350c43c59449078218ac1f8851105d236f43b654318a8650c2a23cd6d288d50c62be857f12be50c26b6c5430cba3d5c38689651fb635b42e885cf2516319a139c3af009e4d64139944394d6284480f8a3a84e7510c1d7804f26b2511c4a5895112a62e946af87e504e64f542f5944a84e709cc38f929c84e738f4027944907820fc4174827304ea088c0ee8cbf048a0be416d82e106f5512e31294498372306c5035447878247b43d38ec5277a407c50b544597fa1a2aa21c78f075e013c2a1865d1eae1c345e889651fb60c4c37982450eb209caa20c3c106812b265648a46a4ef150c93b93d4a87f0a4c1bf543d90ca39862e88e610b95303617d8c0ca8774bdc2c254398922101c221543781a2219a9ebc3c127ad50d610a868ca867150c2be857f081250c643285d0a85f150c2be895f0b91111626f8444a85b17242e8942b829617a28cfc217233d221e1e08e1b18322ac498b87d1128a06dc1d08886a05323244198551060e0c1481443ef87821e9c5dc8e1b18321cac98b8ab100fa25143e888590fca06dc1d083eea8531f0467b54278dfe3e7aa10c3070fa54cfe1978380a31b0c34335828f2842463439a801302a20e0499f9078a84b0bdc3b352c982a61ddc6dd941d0ba147360a983df002247341be805d2591508e1c28d48a8431cdc146918ca83f4c1410e82b70d4d46468c8806ea83b12bc83c53a38c2e4e8a05dc6fd017537c638b8df0a8371974186821123dd506603482191625505e83c806f02964adaa0ac7171c5d504e7dd82929e1f0bec7879362a823185ca07c3d70f75503617d8c88a8174a7c6e8425184a22aeaa04c1b925ed3bce464881910be3bcaa03c3d7280d4aee95d831502a640daa03c15124de022c30b93a3280b12dc95652bb8e960a3495d8669280712dc37d5401896a1cd46fd8b0d01114ffe17d83c126c6386c1a087a7177202c473653fd8f521e941d9871d15a937ee3348dfaa6c7306c49f82fb10654cde25a933726c54fee04581510b9617442698e3d1bae17a41c081791f4e4fe425d801b05254fe625b828f01094d4610b93509eaf19747ab42a196d62e944598c3105413c3e7878fd498831f1c2948c40a7ef322450953f58ed6136e26d8764a7e72fc43cb4e798022005473c53f18f821d043dc53ef802200540098918a7d30d3c3c74e798026007218fcd35063e07dc73c53e78cba1c348db53e3870e0bf4644899b14094e362d68dbea7030c649295361993e1f2c065831ea6a724e4423522d81a6154a739c0231ce51fc639387f0a40b12c490251e9809648b289dc6c9227544ae33491e8a1cf14bc2df502380ba44aa5f4c7432702198c8118be90f6e186c04086b501060b7437d91b709aa42fa758c4f91d6139ce73990e682c739cc0b153358c224d827d3c1531f4d48161eb9204a0bb026482e4f8185fa3e025f5c6bb17d54c564dc9334a56f0c3495b51b18cce46c287cc22d21f14c0635b90989ae31b046b84e23861a388a976c61525d94bc635d9314a50301b494052638ac6498a4fbc66913ed47a63bb91e885130c4c1445177803645da8c3c651230d435e00d90d6a1c3184487040f585fa03d266ec2fb19b94b5e0349352a5771d2c9c652a98a924b5a933c777257547562a091d4a4470bf491152298b0e48a28f0d1e1197144ae15d912aa49b14ec82c50cf8a7a433a729c66b1ca5492e1ac92a88987130c9805137861e44da85cc08f2171128e26184a2a0ff158c83f49fb8cb627ea859c30d21654136201904c80bb0aec02e520d812e02641f950fd83661892866c3c30e561eb27a9c723046646ba1f7c2ef07dd3cce386920c9d2f326451b4d5d81a2323a672d2590f092b269258a5d146a33945054aa38d1643f4346429d8eda38dc2954291863e4d6c42d415b9656056c74b82910f162a8c3e085430afe03e46ae907306960d34564829c9547150c55193c495932b2452b8a53143e0f0411690b51d892b269268e4e8523056c6ae8e9720e61e342ca90cd0522499c1a5834d15924fa4727ca8b14363f0451893bf1e6535769f38e9702b63d4c727878b0f823572727c15b27ce3d4c3c6859905224e7472792f1149229ac9f18a0c85231edc3dd92dd0e820a429f3c5430b2a15f4229815b0f1a1f046ae93c58a8615fc32e870d0efa1a3405f81e1252d357674b85430afe03e46ae834f23e6363c7d04d5da5e229246ae8a36a73b4f1453a4e9782b6348c9ce8995219a1e4c2cc804f27ce29345458a871d2e25344358a8526b24fb692a8a26a7cf056c3c985991a46013c9ce8995219a4f9c933ca4714a6295c5289359143e0f0436092671d894f9e3c98599132a2d3c0ad87930b32348c9ce90cd27ce4fa6027924da6b24fa49d78bc124994fae3608d1aa7d31c7c63953e78f2616644ca93e5a1d6286a9f1ca71071a4f6e1dd93d7837232aa9cec15b0f261664691939d132a) (ReplayFast.packedGroup 6 0x3c40ad85eb04e60ca460a8b4f17d633267278a5697d72d3c60c894d10d625446af894b174a2bb449ac93526e12bb69f68a4c926b06e49c1432984e603c40ad86130c1e17ac2a18b69075e0d2c2ca804f26a224d460c8329251d24d652b8fc1153229d44c989cd1402299c5768a92865330644a987e5065229ac50690ab14910ca602793511832252c5d289cf259607c49a38329150619249ff4329983225446af894b174a4f5a139c0f102b617ac13983af23e600047d091dd143d09ce9ce81d79832495c4a540f183ae165407885430f2609cc1869073069a1df4194943908ae114c491943d1a0e19b42f586130026078c49a838520f21494766841328022a645188a9d15261aec9354935861a497c0a589149247150c186877d0db201040a992c90c2615ec00880c306562452194c34d061a16542a1865d1396197ca1e8e490c1e184c0a98011122a41e4194941484e7075c2ca879301e20d441398923126a2fac2f58f4b18312fae2ca87930a86361c2bf857d023a115c2298ecd0a4a12eca1649238b2a150c205860f0c26248c4b98e490cbe10b474749738cc23622491c543062a054c08180110186036c5fe89151c7a4ad484a8dc50d2524569ae8380881715fc2be810308a64ac46c48e4884e7075c2ca879301e20d442a191fd0db209342f5860f0c2609cc724831502a6040c3be85810186191c22380c51b762a645188a451fde2a4a139c669096e4a2c39b903a849b150c6c3857f25524dfa0ebc0f10a86075c186877d122a09341398a99151628c45338a1b23921b040dc80450cbe25cc11685eb0c4a239c4728819108a2e9408b82570f3603140f88385230909ce126891501e2075c2a1830d0efa248c20585eb183225344a88d131abe2fac139440b8a86341c186877d27aa50c46eb840b0cda078c0f68de9210e1e2c27084d9189b1db43b182d905ed102e207840b23a109ce1398a5e9247197c33089730bd630644a689511a26357c4918beb97d62a1451386c125792fae782862503724eb46268a1492e7198432f92770082499a491c919199217ac93b424d922a03c40eb8543061a1df43238d6d0db237ec4b985eb0c1e184c1268a9914ea299c48f8a931f364542126c92314d6283473c801d03720f0460c828d12a6093435349239992248c54283c1142a426c3d449239bbe26e44f68a1121ea289c5418923183201143608423014a25345f588f311922064450908f1dfe35c40fd4ddf9e0a3064116894d12a223244358d131abe3f5486287731bbe15427cdcc8722220a3437e86a7283a1bda782cda51409332652e8da51415245660a81d684e729849dd88ff1441075e0788273146229141ce8a9914ce1b0450089cd132629d411682fb1e0a2a4c6b68a9d0ca21e6c80e893f0196034c464885f10d6344c69a81d72082461c68d81f3077e1c8420c427381e209cc48a8f9b01e20f046648a3f143a28d49de8a41045a1b043d38d1519c1332680f8a15141628146648a169f3729bc5388a2314b228dc664c6c125b524560788273122a17ac60c894d1296344c5d2929d183628fc50e8a35189b1b046d7491581e209cc2cc854327aa15f42bf8dd7088e257c07c81030ba2052c03784e109ba2454a289389127228fc50e90f914692456958868a84e703c46b68273122a29bc4bb89e5136229b45068a59146e4a0c6268f9b183924566b68543230617ac9ea8e3d28a6332451f8a35122a321c37e933a99930bec80f839d199228547828a0a84e735b42a186d901e209cc2f591831446477451b5183878230647cf894d1296254c4798d13174a1f9460d8f2d2642269451f8a1d147a487c51a8c4d0e0e00b48628b1d089207ea139c5990a864f542be857f1bae257c0818105230600f42e886690296463a078c0f104e629d42ca8b6907dd09ce13980f10b2a2da41d7944c9bff1bfc520427381e216545b48543075e1b6413985eb0c1e184c2ba8dbba6660c540a9801107660b741c094230f5115d672481091bfd09cea19929715c638f42a1857f28664a5c0839333062a36ec8e682dd0d4d03c6139854301e22a6453a91c91526299c64386fd267e0c345b4834b139e0ebc4b98dfb0aea013c48f93352596054c19780c2a67f03c453a83ef875e3032078c2730a860fbc1868b6906960ebc3be933f1a0e37a41098209282e19b4035840f081603c4199838523a217aca00cced0f3547462a191d10ba14cfe0278543061a1df44e78dfb259607c44b985eb0c1e184c2ba94432802007499f8e78a8870c34475933f07d1500632393fea67f054c061828d267d4ffe60c894d129625444798ba51abe4f5c5418a5d0d722c729ebc7970c46189437e8511037244c44824973861a37ec2a189cf0efa4b24a008087010a3fda1f7c27312e60ebc1f7538985f60e749a7c3c117463b921f7d44728860fbc5388a0d146e0e749eb43efa886091c1f78f4ba69e252a4b9c3af288e0ebca21897312ee27944d88a6d141a296451b864907821ae4a248c1d17721e9c7cd88f30e5607fc210888692e70ebca21824712e617aca258c1892e7510c2a193d51c7a0fbc4a58ba50f2e1bf499d8c1b122b1b64859938912291b661898f4a87df514c32486d912e61ae4643932d0e12407c4ec89a512d60fba36cca0713a2267460d86d927fd514e509901f147951463cb8ef39836))) (q (ReplayFast.packedGroup 6 0x28bc111821305ea09ba1dbc1b914aa0e344fe89c9131e290c8fb82fd1286251480e8d5f0fca03343158f4d0772145428b83b695f702f44df858d0a7a17242e5895f25fd002699d91e3017a2a5c54d8a650c2215342d88afb220e17649bc8a9127b21ae40048ca9061a24fc6c188f3212232848b681f12862157c8ef4009952e19444e4898f14864aac60d893f11e6217c17d8d89063a39545fd80ad00114bfe4328584a3c718449e291e325fe4ec2a02c44708da50ea9e2d3b1061a360c8f185d920f2441c30880bd26764de4848916d2862157c8ef833304260d5a9d8cce523c61764883861124064de629e93a112e64bb40ad865f08664a4a7f8c3e11fe14bfe64692fea6bb0bd41098274a5ff176488385db0a7a48243cd94190432198432f83851a664f42976c15313464ec42e884fb0ece0aa415986a6a4074bfc3c251e38c222bee05e853d0b92172c4af8afa9cb71984107868c99c71adc35e8a5e98f3313c9014bcd8026396a57dd42f0b0a163443249578e820f543df455d85e24fb2157cce315f64422136c34920e902f630880bd22fa09b48f08957055e4e642ae93c492af02f45f486630a7a4bb43e2861122fa09b48f087432422255c2ed91070bb2389c29586f516ff0aa43b34957a01a45f2157d17d0cc614f455f85cb0342276a136c7430cc618445ff895715d6442a05ec6110a7a02f432d87391bee30e49bc89da817b184429e873926f2184415787391bee2dfc8f185d9220e02f499d853d26ba442c040852b179a0b5c33291a10ece398405b82b905760244699826d18f14d76308935c979b37dc04085db0c2214f435a84611cc203046c14b7f855e1ce46fb86110a7a172466d900c855f1ce4308853d17fe2bac88584630b0a15f42c6892510ca042496f8017055d2c3e0a78e60817b184429e8bcd16fe48a405e819f08c6118458780411b6a46f46fb4c7998f250069438b76a6f302349bc53ff8cca199c0424ab58cca2ad400a53fb8cb610cc4b993fb0ef90abe04481530ba213ec28186b3047e0bd43b382bb055d4fee18a91caa7db14ac3b353d995361bfc54853d78d861b1451053d5847645a272dce43073a396a9ddc3b514114ede22a848a9b6b437c25d8e6100d636d29d5c23b0d654e8e0db83eca73f0c348ef83a705560e029c1c1b914254de63df81a11cc2174420489c2a6bb1d347f5533f8e722c0299dc7c11aa14cd60dc8a08a6670e746c44bf3873a2aec17d8bf28c2b14f430a8749096a255c2e8866926f14cc6008801500754b760e2817102ea159a96dc65d218d4b361da90caa59315749494cfba3660f640408cfaa57b037c2b450c38b4a430a815ce9f127e251442f87e52056481a342ccdb0dee336c34286faa5631d049f8926185ae4fd2830d26114a11d1e3a39060a55b2c44747821b00da10f294ed0950812444294bc549096e37f2947c7470df5475e2e885c902de4eaa30bc45f23ae1f04a08440d82a20f5c30b808b011a4e8c8d18549061a172c2068dd7287d475e22f8fef0f8249fc96e90a18e72442a5ffc3d52141117e7f7845f239a1994333866317fe05440d4926697ff4a3c7f791cd0cc6199c33287790eee117c2f5929702a649dc047873d122a475c94e86b301022ffa94ec57b0ae6030c1958792a3af38ec71e91d6823b196c3bb845b0b2a50e42c08793023a013294bc65b0cce1994202891f284e237a947c5fd08bd4a2e97786e0a4ef0f7c8d14bff85b62ffa933c08b010a0c548d1525f98d6004a8fed3050701473622f8fef23a247346358613002547766a487a4a39b3fbc22f861323a2276c8e691cb002240645ff51cda3a200648e651d18a12143435551cda2ae44428d1d4130705359616c82d50d59117e595845e894f0a1c38886f488bf3fbc22f87770cce198c6b2815315c6268c2e88dd7011e129c8e84d658eee46824d1c1531aca2b8a22fcfef1346117c63591a31fde117c18989a313b6150c8e6440d9c7a103471dc06b1c75117e7f78c9d23ba1cec84a86ab0ba2117c9bc51dd93463fbc4ed81a502a247342e88315010a10245c651d18bd20a4c0bd86a69acb4e7c6b251cda14e4fea64ec5490a96472a4edd11101022c0c35649a39fde4cc42a191a1187249e49988fef1346472c2a489db193a102495685d10e7a052c35685e905aa138426c8766a39700fc02086b093b717242e581512222102402049a3a66235b44ed87311c4e020c4d1814b23962e0264ecdd71fde1ac4355803f0e7a32742a4829302a2429c9664ab588be2ad28e4c0150026056a8d0c6650cce056a8c1c2fb1479276e9988d6d207e0054009804122aa276a86bc45521ad44463588c9d0d55425628385030d553c162e8815306e63c143be503ba77629822d5c7c70b5540d6281848a9fdf2cac07842af855e1a9a7d0c6510db93e6e4798de09e9724543538313010d3c1632f866101112ffe18a8bfe989f313c7828a5e85cf09dc1734f05a7b22a3273cd0332815393e386865d1fb537ee1a8878e9bd31f1c81a4ddf8cba0a1c38a86f89b774a4c34584d500dd36464b883ec9b130bec80e4d6d97d60544998926f01092fae045808d28092d3e10c833681e303c43088d909233034419148eba76e29ba46bc91f1232235c48d88eb0d824682194c98b138a27e45674273930626f44f88ace82b7010401e858481e3) (q (ReplayFast.packedGroup 6 0x45a4a004bcd81164a5c0434afb876a29324b4c45321c9244e35b884f9e3e293a401cb13042a01ba1c4c3890fa11d1e00c86650d6a15242048dfc8c2b196c88845c58cc61d1a2afc7d31225101e6718a6107731b0c54642e794ca4f6421193c915350b065398a711c6629b214bcc9914790a0e17482e68183101c22040098012030430087c525f1030657d910701821ccc2ed8e271d8e4d243088009264614f41418297010a487418880e5018606943df429785820024060873326762bec88385db1c4e0a5c4b483b925a10b06141800901821ccc57d91070bb6389c14b8ec7269225a4991940720de200c99880410ac6157c248428395f6441c06087330bb6389c763934912d2184499d8009050617140428ce50f7e0ecc0cd8e350582168c06f91e28b8b030499d80090c2225a457d82830e66441c2ed8e27052e3b1c1dbc3b725a10a5e28f84b5052d0a0e88387330bb6389c763933b0c2a0a0ca03828722161de403f93310dee1efc2e2884f07020bd495a826e95f714f406086110e6636244b48e39157e004c65c8d9900822d4a4b4c61100120304399853d011625a42ed91071c4e4d24178934d0ece16242be857f08fa4b524b4c0c12576022c29e86110b9646d400485890acd083e045808f22fa198c4ed4197a5ba049a0aac75f05a61bd2060c6111f3218440aa8afb0bb6441c2ec8009041e10ac2b188030a7a030491387410e7e174486f8197209e120487041c5a0d61e0a060c61102aa2bec2ed91070bb20024107842b0ac6200c7f5861102aa2bec2ed91070bb20024107842b0ac6200c29e80c123ca1efa060c53d085636d473085630bb2441c2ed81c5018233a482790ff05e212243b3480380124cec186907923be4e7c4b48333042608340a981c506ae00ec01e904e841f00240aa8803041d2bee29e80090c22172457d8f0b0011055600481550872184499d853d179a498c5f98739244e1d0439f85d121be065c7bd820f0096413a5f9c20f02aa2fcc2ed8bcd24c600242158611267614f43df91e50a7a46cc6da8dba979b00240aa842b0872184499d853d1b4e489c3a0873f0ba2268c0a88bcc9b4f00240aa933b0c222fcc2ed85632252369c6dd8f989b4f002429e8df707aa41646cc4bf38c2200240aa853d0b922bee82c8dc482ab055410742c19512290c52a8a1923ee0b047a6420f8c223e620aad2290bb2441c2ed81550c22002429e820f17fa396c949900d0cbe4f42107c0090b46083a15bce2d0ba1083e99d81550a7a15a4062940117e5055630881552676002429e93a115f63cbc3498bf5220e17641558215056e083c3bc865f25da0dec1d992b282ab18447cc8611001214f42d18da702aa05441eb91290ba21eec71687570915369e4d181531b4e17420aac61100124cec0aa853d206944a61eb87bea06b416400a8bcc9b4f147c81a4155a6761844004853d011e022c91485db12ae055400c8da71cc204c48da8dbb23d22ff434981f12056494a7ccc0090b1250f26ddc1c50b4644a20aac957245217642ed808b011e184429e8dfd0976103c6dd933b00121d0404792290bb2022c308853d12ae37f425d85db02aa38b44e18f7b1f3204245a94f998b463e627bdd1d71ef5255e308895697e7290c9ec8bf2a453184457d80089ef74f645218a5515222a5c7bd8a2ea44b0fa439c86b2a3d3500452a93d922bd478e094904f00960d4a8ebd06b251144a68f48353025143fe02e90fea0df1854a038010a01b168c95e4e4d811a12d46fe4e2d8a0610247304d7580d612ac042815495f714f49bb8afa93370844837496987ae05447dd488f8cb61df2213c427111e128a495c30d0b8515762638622817b19943338086801302f400487330c2225a205ec0090e6635d405e865d0e1a3ccc74686f50d1a1d9c1698900817b4cec05e80090c221ccc6ba8a550a7a2a442ae808d1b1239342ed91070bb2290c8fb8e270a5624fc3b3885f05ea266c517455da67602f400486110e6635d452a8e2d0bb6441c2ec8e270aba12d449586f7148609dc4c083b31f0115762ae92d09c5b002430891e31aeb02f4004933b25761854650d40725a102f63088009017a1ccc4b44283894e44a205ec61100121ccc6508d751c9a02f432e870d1e663d5ca0c8e2d0d1a1bd494d92df05062402726c53d011a36242ed91070bb2389c763852b0ece0aa415982b1159a34cc04240bd9aea328400487330c22478c2ed91071c4e02f4495cec70a7a023c25a91d701121bdc72680e51202489205ecca1017a48a4806893f258224ac1f44d89997217242e584af028a389c90e4d7580121ccc6508d750cba1c347998e8d0d1a1bd43b3890105e624f26bacca11b12338c6ba522999420024308873323c6176c8838e271d8e4e1c806c0090e66184480687bea3c714f465c92112715403629e91e105ae484480685db0bb2389c9f64d89817a298451f8a8d0d86364a650c0bd267600243088733225218540368711094e14ac3b3877905660ac417a87bf1a5e213a5bfc65d252518563a484b5161a185257dc53d26aa172a4dfcce30d7a1afc32e870d181e28821dcc013076f1e144948ba5270d0a5e5bf86f68013184405e853d0012174c2e4895f2451002699d91e31512299430880bd001226fc52a858d009e286457d9107052e0edc18183b52156220443593a5067e) (ReplayFast.packedGroup 6 0x361a48fc0ed00d2299c63c8a1b1942341c6ba8337233e084451880451b6a434c0b78a8b0372361c4d984330d0e1a2448f80c301f2045440a881911ce189431585eb0a2215f4083844721f22a648a591431aca1d9a6c3c53f1b0d36d62b685670866361e2a0891e9aeb03b40bd8dce9a0f15346284ca18a9a1dec896843318a226ca63cd0bd00a204be076834d0b4a440c0974c3585ee0b4c16b837a890f2e24345808f05b2121c3b14b898d1638dc3b68487890e3a325a9c52f15012c0e0fe8dc116e2032c0698fec95db15fc08289a2957f27dc3c94ab588be4e724fbcb69069e291417d92a714e926ee1ce901c935707ac3bc89bb0dea135437d4981873a0f0460d8c1d205e25120c2c009149503d652a80f51485060e0c28183068112c653a93cd1525047e1268a72801312c408f800892431c444d5876480134dec004461184321a32300c91d26ad12c630880090c02047c9c8811f0962002430085431c4237144d1491b842a2c4a308c11f0962002430094110a86388430887b692271c0c38287f28d4f00540088013123518464d18b030a0e46ac5a985d10b26219228ec2110d1912c60048601023e07a671082e50f6d003616b838d001a1d920e7c74f0f6d047e3e280088053196c8bd40098c2200a4004933f1fdd020e0088e611bfa00446ba84ba805318440f481cf0052047c25892d101062d4c0d289128963150c004808d13021d2425a8baf157e39340a48dd70bd2491c8644083839e00a4968808303d22a2408f8a550a8618443998d891ace27dc4238465128a272c3f2840da1562862041c1e900520024539811f14aa150c0e786110b6245f43a1866308c6116c1d9808302fe0694423838d1b1215fc181893f1272375c2d788c910d621cc934810b06c20d7c0ac82770dea1c3412686ad0ab2088c0549041027a0b9e74280d483d3047c3088aed039e00a49688a89023e29540f48b53020a43ac50c41e98052047c52a83030c22150c423838d076a24e4439836102620ada08fc029039e07a408f8f331941047e0f4811f081907a601481cf05ce32843a484b5175e2604586814b02a60dd40f4892085cf00a4548800914e6150c0e7861127b2103404682e709622a5c6438a6512ae439400b86a6896318440e78009081a02342a18d8715690b9e54884b108ae2a5c53286b905cd12c62a1846308c24b441b5c1511cc1046e38c8766805318440148aed0052046c799811b0052047e08f85430c223c144b984b10d4d046e014811b0e9212d45d78981161a052c0a98375011207a67138acc823f1cfc6fb411b80521cfc308854306d615f45a98029011a2e2468381090236048408f90e51bee1edc28e83130efa078c0f48271066a31e228ec0090112466425892050ba21474a15436b801200a42a181cf0c22142c281845d09fa37dc2e485d11bae052c0a9837306d61a9c2f484e10ece0bdc3be81e32336480a5c4c0090a8618446c38029011a073c55ac4630e9a2ad48d886a7839e1844004808915c6375c14992b91c7a1a9a576d0e3236637da489c7331bed00a601489130cba18440e785431346501c6b391e1034a2d4c8bd8ce4922700a439980090a8618440e789a30052359c0d085cb0ba212bc2f48159280e478457681a516a611944e58785264a119c2238c35149e2e2435b8912986b18442a181cf134600a46b381a5001206842e585d1095e17a40bc912b076636ea5c4c931179220744948ba526e2357c52689a913ba293c49a931d16b63f3c27c82cf26352bb60148611039e150c4d1940722fa198c1d991e123ea2bb25aec23918692bb684e8b88939704148014913949e2d74528414f95da2a12014c611039e150c4d18dc51bee1eec3ab8753081a002401490e1171a15f491381051b6a16bc3c2840f091e24a40268ba52412303c92940298c22073c2a189a31b8a1eec6fb8029081a1d4c38e8447122638cc2298e61029e01043c289cb24b138ce22389131c5b30ec5d9868a92274c946e489131aed00a62a18611039e268c0148dc58a8606940d082b716a5268e00891c8881b150c0e786110012268c8e48151081a006c7304dbb8f0a0c0c5ed892897133a7c5c44da783ca08fa674ca6b146e3d3450649998cce26625f9ce8b0c552f362888766956f29c46548a6c85570aac1494969842e0d24198481386924d423a3c3b514a5093653284231521083e5358ab71505073e3088009039e3fbc3a78b00839f204c0048a73151218448ae83d514aa211c4a287e5127221cc49f886b071a0b943db83b30a8627f44e4898f01160c0c1b090ab026228642e5874723c2083c9f38c61152e4e945488a2f039e29942cb804b049a12543ae934c8e8f150c2e883d514aa0b84172808b011e3984716874716a615f49d2811f024233ec5174957803225a2409c78512522e944ab8813108e24c46af8929174a18443a58df71b7a293416b85430116023c9a691d90ece2f3479b8511090618ac081933490271e144ab8bf30e8200246fb82d70b620ecc67482bf264a3c444988d5f124e2b0449487fd174a29344b789a913ba294c79687970ca200b437e87030e0a1d9c3ec87f7193e144440988510c56188c0d981b90ff603fc39084f1058e0d12674c97713ca2924538838d0f0a0c0c4948927261e38ac43a8ac10e061c14795836097e7255c3a08df705c2)))) (q (q (ReplayFast.packedGroup 6 0x17bc79f8a4a91db1eac1a587a10b1622923d5cb2b1e561e4c4ca8b9f0f562fc458d8eb3182a1654027904f11da17bc50790e3149523b65408a1b14ae14bc0dc88ed108d3ace7958b2b0f2626545cf87ab17e22c6c60a909d1d66391c50d8a571cf739ec68150e584f60d7a1c4c38b07113ace7958b9f17e24274904893916be24fc464899516561e4c3d58b1b182a16548278eb31412291c52781b91d9e03148728c2ea13b150c84e50e58e3a1e8c4bc838506661de4187831122c93ace5f88f2b16561e4c4ca8b9f0f562c6c2f985f5182a165482785b1108e0eec1c6893f1272250c4648b5f10e6357c96390e3133a284c50584230aa2156455e87730a660d84759835ea1c73cac5cf8847128a1f944ca8bf116561e4c3d590ab16372a2c9be8a4d127e24e41c688c916be21cc87185b111920eec4f689b90b2a40bc3b98abd17720d7c1658b1aa1c729ac53b859521bf14bc8174bf18f562e7c4ca879316563cac18686170b2a438c86f8bf114d5437e86f8797127e23cc46490e50bde31442588f14a1cb29a452d8a7914fa3b3c211864b018a1a040f88334a1bf391c2f78fec8f573cac5cf879316561eac5358c15141a06e431288e5174a211c55b90e314911eae3c9899516561eac545859525222fc65958f2b15062e7c3c9861721c629dc543852f19522fc481747ab9e561e4c4ca8b9f0f5630542ca8a1b096206e431288e711ca23245d28551108e14bc52b861715011eae59590df16d62324472893f0c4a188c3cb84c90f56305449a47ab9e562cac3c98b9f119224fc3cd82a716d6239491c88c511122d7c30b8c1521c63fb49d6852f0b72127c65486d1137a260c5d487aaa1c736dc3318571214d43866db8731217e1bca86fcf2b0f262e7c60a859521be156460c80c512962e943cd838506660c3418783112412455c6db50dfa1be0c3430b90e30846284c8708a78a1c7282c52d90e183720e6431280c511ca446419950dfa1be108c5058fe12685437e5098fe123cd02f633393ff017a0224885509d9b6e11846c050959da620527a1c6651e8540d6187919c9e8710047fe402b917a00aa769cb5f1b51229660a804d1e5640d476988a514ea286c54081b90a5e23b4423879714ae1bf472386630e62429c37a828f229923b653a893f128623246af85510c5612c42888d24914b3cac60a88a5141a284c50785ef1b5214bc7b8894b0dfa1bfc4468f43142d229660a8f2b037201344528cf514d122961e081b91c8a36a460c8bb90f4e26d44bd8a7913d22894452862b11ca23b45d287e50f2e3f3c1f88707058a221a452c5eb13d225ec4da81b90a22349452d80450d8e108c28b88a5128622147e7931720df0bac1f848a596ea2f24452855108ee14b4a024e45929a252c4a8895311922e946af87e512ba3cb43cb86250c564b1c1f884c91fbe17bc2f985f5193e26d47228a24a0b306e467ac5ef19ea36a2769d0351e56305449685430c2e36049da886b11923f048278ed32412293c4b78a571352277450f8a09222641626c0cdb70cc6273c6c08040a0b306e449c894516be1f9470d8bb91a760fb466982eb0742221c20c85331cd13b4e9f2886b1f820e344238f3f18ea24e41818e83133a27445af88731e7206445dc8ed2a09f283453a8f3f149140d65958f2b182a2a2c5088a83206a16c430b8a4d18e70c0c8068f3918e624fc27c886b201e387498a503596560f047958a8314d629dc297900d127e24e44648b5f0f4e1c74817811d17c940be535820f0aa140369be879719521bf454386630e6240fc3568da70de93d0e2dc86630e623d0a801c16f23f93fee1c0837b034240e27e0c3c11f813fb653c86ff14f93cae7f68e7f1e56196c00d82111d721d4c6a88b9916213fb67f6865b1e560844347801b0f1a11fc6a88b109fdb3cac1088eb90cb62c4c18791eb0ea6280c0768dce9e573dec230865b1cfe3cac7cc4feba49639927dfcd6518bd3e6632d8ffb1cfd3e3604782f68c2b39fc39d86149ef7196c8e585471b01018603081169e5733dc3a98c0e9e0b181c31d4e859d162ecc04690da97af0bec1c38bd69a973eec6a5837c93ff41e421a916c81df075c2f58b1701f2494c742893e816b162c29d80b50ace15a426e843f003210044ff8109034e15f205ac58b0a763c142f58fb1162e02d48ad80ef080201ac21f4f059e0a218c6af885b16be30645458d2114353c160628ec71f7e281c6d28a3a9d8f3efc522487d90fa2d7c440886b18323a84a204e8590d63b1a652ce8521b52f5e5eb8ca49d8f3a7ca204ebb922a0f7a745c58b0a763e3458b4e85811a069c5d98fb09cc314ec2b4915b016a006458b8ebb0b0126365498bbf131a38f454f498d8f262a4c42f834f131a28c2726c461087d347e5498d1f153e2efc71e4d1f9526232468f81fd146229d455f8599143603447674d1f91922a4c53a84670962393442f88f3163a316451885510ee62afc2cc8d1f143539363b785509c7b1b0c3c14e3997fa396c0374e33843201ba710c85f281a29d26fec44908962aca6fbcff50cae1c2a6e2cfab05fe1c2c6ddc659116512ee84a84ba9b6b0fac1f682eb25cd1eb6494894b0f5a1e1454f4d758ef21dec2084cc78c92331a650c6190af908de00d820920ee08dc0098457088531e60558165158d247e076891f0b4210e462489b30422) (q (ReplayFast.packedGroup 6 0x1ea42f58bb912522e945b588d11f5e004c00a80110082230443d80311b32169c2c1815b27de161c2a1801d13d61e5c3cd85f9054e237255cc8ed124e2d7c00980150022010403f8d8d0d6523b6041878525a1234604192d111a21e1246bc2a904dd234600a8013002233bc2f585ef11a2150c4d148a581062d2496845a78026005400880410076163c6214083802a004c0088f7d01064fbc00980150022010401d85a71b3201fc59385951fde160c6df861c8107004400980151efa020a44ec5a50f19020e00980150022007446b88df0846119c020807f01061f1c3e08faf22a21ebc4688fef08be1acc47688d3273622723d7c52f1a1e36a2041c8a5010633dc7214083914a020c4f580150026004446b88df003a108c3d783e90c9214bc17d8f7e8f5f14bc00980150022010403f86b119ee191c721878f05f60d3c4158905118a2ae2041c013002a004400e804100fe00247f7845f22a21acc6db86b111a64b3467b871d0eee0c0c721878f01060e1c1a785eb120a2e843d748a5802a004c00888d711be00740208ebf1a1a23440048fef08be22947fe88d31c863a7c32393c69a1b0054009801111ae237c75f86c7003a108c233852f16563ebc61a871d0aa223145af8b1f1b5245448508d1d07d1235e0098015002200742338041007618541f48fef13d614bc6868e4326b23edc7ab86a711ae2cac3288ebf0d82119c00a80130022230443d8031186a1c7468d88fd16d62e9401688b30aa23cb43cb8305082a1f4c48948d7802a004c00887c70f823ebc8a885ef11ad3ede00980150022007402086151fde27ac6868e4300764d642978413087a135c26f855100da23146268b5f0f8e1f047d78da922a13ece21e868a9a1b004c00a8011003a010430a8fef13d614bc1f4839d26c6191c3288b110d4e07c47ab8d35082634327bec58b1ef9169e2d38c429efb14ec72446af802a004c00886ae9e4b2294766c34b0f552e4e60c8b9319653ace29d8f5725b63a2a708c56909ba373a6fbc58f08b6160a11bc59700960d240828103046e010261ad3f5186a452201ec1050206497c01e4dc58d561ddc8b591a089b73efc6b2873d09b515ee2bd81a722212b265338a350a9a187c5058ac908be296c29785ef1805369606785529b0325344358d13068a2dcc3524d3ba1d23972699c04d092934967708be5020a452a0e1c63b0c8605d40e1450b8a16124a676cd2320e63b32665c49f0e421b6a156c05d02f619a426e8403055a01ba487c53f086615ac02e8690863727a40048a00800b2e945b5852f0f361e5c2a882a702ca132c64f87d900b6202c449890f19da001406a831b199637dc4594005800a02ac7084ced96d614bc2a884cb111a108c20a870b1996035405580a911661b548734ccb96d615442658f071b8a1f2a631c0050152439c7c38be989e2129255bc53b1b9e15a421d85e494073ecc7e2425f9cfe11847b2865b1406077412f92ac880b16747be40bd8f560d2c5958f2b017a10145418a8b144e40343e08dbf127e23cc2ca8c6317d235443638a87041e332a202cab70bd64cfc2024c358a5601b417b4405880a2adc2f580bd0f560d2c79588a5152628c429d81b9125a162c46c8d7f162e299c62c844701f2011408a881710362e944518847195211dc52b8a9d0826198c7db8568956f02f43d5834b1e56101455b88a5152614ec0dc862511ca2e944238ca914ae31cc54e4ab7880a3cac00487c11fc22adc53c8be9195229f255bcf2b0f5610147f087390f820d2c3cb86fd0eca1d8c288862311ca223461a852f17d2354455b4c358f360e142dc85bb092e04c46849209061a0e041548c34880b02f43d5834d1e56286c509840500121f0449f8a0f173235444648a0b1baa2832202c7ab069a02f450d8dbf1e56284c6548a17184a15cc6db40bd8f560d2c3d088a5017a101458dc5eb11b124ae03485e4880b1eac1a587a1114a02f42d0878d20e60d34595853b1a4a236422d8b4120be147c3ab86b3034e4754040861d125633b46c040bd8f560d2c3d088a5069a2cac79588ed017a10144bf89b913da2a0c5138a1114ba29dc1e0900d008a1b1c49f8939128a2e94479884510d62d7c3f2914f18322ee42f5853b0bf22c5c2c580f91dca0d143b8822908422ac46da83a10fa1101679587ab06961e8445288ed017a0d345958b1b080a199c8544b1b8a822c6c639c663214d2c6e6398d33141e2c6c50b4d3398e634cc52d8a251fda06e402287971f3e24fc2f5881925ee2c5a699c5ef1b52252c4a88ba51abe32a49d6862498e7284c82c8a78880b3cac3d5834b0f42229447680bd080a472c29f8f2b0f560d2c3d088a511da02f485384058cca101446888df16371bfc7b840bd861a14f4853919d0cca02f44a58ba50f360e1458d84051952237a58dd41f1a6502f629e90a7061a46741e086650a7a1ea43d385eb0e3a484405e80e5283e4b0c97948ed8f560d2c3d088a5069a2cac7958fc111da16c429e8b1b1b0224e44a1894518e62d7c6af87e51412291c4ee89a912de287c0dc8d3b19a618ac31487a7058a145c4434d819e561e5c90486fd1b6e198c39890851b0131ce3d08fc1174a0c0c2c58ee496372a0c5268c73142123b63d087ab1f820d2c452834d165623b429d8b1b26fa29345d28f2496372c6c5078a0917e317bc79c4b1b9b4a) (ReplayFast.packedGroup 6 0x1d8c0058a8b0cc61bcc27d8fa30022050c3c2892912661f9431b803f06fa0ea49b3403f8cc61cc437986f5062a4fe401f4637876606940cd83eb07e20e740dc8a4514360d240738e0e8c67002c3e44107899e1bca005c731153e190400581070e1e149c3b34107953e1904476800b0cc6279c11c8d45020d05160a285ce820f1cc433187670c6e18cc2908011007e32746c4403f8cc64382005c75f05e60bd4398866313a601bc0058e250021002e39886630d5a0bd4398866313a6463c540806f05e60ba4111823913d61bcc52b84ad007e053418a803f0f0a24a45b5914d0016041c2bf80c30b0e03141cc8a7493a701ac59389d311d92c9e1748a5713d62ae611188ec93a7098412e907b0ec3326452246418e622a7c4e982f30c8200442908d450ec5190639886630d5a274c17982f504c2097454f82e904461cc44f58a570f0a24a45d28ab90dfa1c3c71387610c822aec5224641837a0ea482d93391c52190255ccba50e62198c3798763099e41ec95749eb9cba2f047f549d38e622a7c3b2876b0dfa14a43868a9314ce1b0c55749a38e7a1cec008490d943a08b45ad490595624c343e848ed8cc63e3a46fc6190c36116c9d5801091bb166c78d48d3844632fa468c92716be24a44468f6691831ce45f248a58f8a181c3de487b8b52012c62147e9844645a2385c52f1ca91abe26e86a782f6179211bc453046d157e444893884db0d24025821704da41dc9a88c55062210b48e5451b8ede2e9444687970daa16e200ec61b0c32007227ac77b0866456a1f4c035006e427a168c7a505a21ea21e4c319070e0c741e493e325050f269fb8a6c878f46cc3dc850d0f7507a626f856482b715fc2ca8c3a80ff108c5054041811e12e200ac5650ace137c2f140138c0e07a2008c07f02b6454400980150022010400e9224876f1c0c3cb403b8aba1542018c0450a35007604192d100763afc35f816322a21e244938ac116be24bc578892916d6004c00a80110082230443d80311b3208b41e09113068a3f543b88773060e30640c487a70d4217ac0c8872b1562160c3e7844907ee4fbc2c4855100390e561168180853f03f41a2418996ca1ca427a86a282c7366400489eb01064b4401d8ebf0d7e005400980110f0e24a40b1852f003a2e447d7804116661a542968ff70bd62e6c682890482c7020c96891db002a004c008808325a2058c46f8649116623c43d0803b1d7e21ec01887e115e206241b18bb50c921afc1168d1b060e0c148218bed09ee0fdc2af872e83130054009801101064b440b188df0c9200244f588b305f6390c17c88f100763afc4f78ba516d61afc460887b006207c40fa8189003a30c4697418987324c0c2a8841d0cf231e43ce416381064b4401d8ebf0d7e004c00a80110f0224a45d29341002600540088163003a00244f5808325a200ec75f86bf0f0224a45d2879b16d60e640b28797054e21ec460852f0fc6132c3fb890d193e20843f9888d0cde00c41ac901107f22cbc48e870a82c7058c0c481630076020c00a8395070a0a7c1ce81f11c8642cc697429f874200ec75f822d01064b443c2892f0fc21afc14f89311abe2bc44948ba5002a004c00888c110f600c412a825705d60f841f38ac30f8a1dc47d78d1b0d421e5c31584f71ef211b498d439580763afc04192d104e31afc2bc4163802a004400988d301064b443c289311abe249c5608929174a1a5401d8ebf008221ec0188d99045a39941e483c70a762e445998ff71f5e4fbc2f5879b072a058a0c4c1890cba002400a870d0e661bcc25c84cf0ec5062601d8ebf01064b4400486bf03120e1401d8083002a004c008839d1c8622948598d2f04324adc82a9049066645cc1ab4189810615e4968403b81064b443c28d5701064b443c289330fca0edc9608e43042e004c00a801103120074468815b22a200ec6cc807f04e209bc1a482e9120a0fc40dc8b911f5d0ede04192d10f0a24a45d2879711a2020c968878502b6454400489eb261e00440098015193224cc3f28927158224bc5788929048e0104460887b006201fc3838b570dfe1fcc64f86a713a61abc1f483b7060a4e4a1dbc649122220e444682011d3a2d6445983070f960fdc1fc86a10d3a16e411984f90e5d0626009818901060eda0c4c08325a223740ad9151001227ac2978247002a004c008887b00620d6447682fb060e0c146478785018a24a44988b6b174a22345e48551134616ec2dc88df02ba0fe42118b2f0faa1f2c412880b0fd204ec06a8049035e062408a48ed802a23b404192d102b6454400489eb0a5e004c0088c8f0f0a03144948ba51346237c2978fbc934700548598e43042e401a476c08319324b4246ec15b22a200244f5852f01064b4400a80130022230443d80310f0a24a45b58ba5111a0e642a88f2d108e1e5c3cd82a70996327c3f98821115240441fc84f1165e129436a88b291a3056c8a8800913d6020c968801500260044460887b00620ecc3c2892916d62e9444688d1003a14bc3cd8f2d19324d043cb8551070a0e7c72184cb176e327c1de83bf02621fec7c384f121cd234604192d102b645440098015002201046cc8b910a762e6c7d789a3120a17ac68248a5802a004c0088e432166468c0ab8069075238322d3c5bf098a1e5a0adc3c111da4c3c4528ab907d21cac476892716be))) (q (ReplayFast.packedGroup 6 0x27cc2f584471f61098e22f858b04c53d664d186b28a970f04522426384c63d6439e873b0a953d6622f8f5908be098c29e88ae84c7117c3c9853d20564384131854b161d098e22c86b304c63bfe28f84928a973bfc2a58010a1c340ac11d9166a057117c7accb69217a002405a85fd0ba63d62202c405279e174c800cf411fad117e1d7845e9ebb150c2cc810520012c3e4578be488bf3fbc2a18b0f08be3d748b386131345117e004845f21c23f0481582e9165648244a287e5205a481a815c04f161e002422f90e104de07c4595902b24112c3e004845f21c23f0474f8223241224fc435833e956b002455a454b8c26152c00c808d161d43867668feea01b1de4188c30f06213bfe332866701092f9e23089c2839f1eec5f381cf1c830f5c0084e25870224541494dcd85c2090a564c0f3075e03cc6f48ac89a7b181c3db4ad985f62602564c0f30ae3166451d8a2705f61e343e08981151515be2a38e410ae21e4a079cb2b0ade14ec07985470396150c2a2877b0a5a1ddc56c8ac9142229ac53b8c81983603446404ac983962b645648a0d14ea18dc69e4ac983962b645648c919436324460d4ac983962b6456485ef19bf407c5074ac99592072c56c8e2519be01fc7e38f070aa248b44ae8c1b1622267420a8939128607c43e988891abe307c41285bb0c4a06cc09d4cdf8bc223145b588c91112239449f85b90b7618949298abb0f36125c09881ad0dfa0e144eb817d070251440ef8b1295b327644d2896b140e28e451d8a37146a29142f7900d11ce23944648ba5001e0e7c3cd407f992a154403f8a12902f3bfc56c881692c3283c5058dcd142515be29685470a8614ec66f89610f822bf48de878d0ade30948708a1514f629bc51f8b1914a12bf630c8afca2070e7c0074961a20618644b050e19d3e494c49f893911924854870510392c2186c9f880108517151c1458f66a1f31d243a5801099bf1f0466f83510f2215bc99f4cdf8a8e337c72050e1a1c229c2564cac914b115d62a2801b00321654229857d0b02069c2ba50e98cc245d2873c3af289d438e2f78e04a1c3285c53e8fc714812ce611c8b38a1bb17b42dc50b3949629245048fc714650c4618891571ff942a624f9116a1432a3c51e8a4f14262a0c549838727b542769f08a34a1370ed459b46378c6e29a2842ca790a5e29b23d7c4230f5d41c651c852f146d417e332929c8187030c042505594ae0bf45224b5396a629d2827c34b06654126132848697130b8c16a8764890f2e24243868ca01b348451d48af8b2a116c7ae850d1665130e278827f10a222bc03e85f90985401e51686ff14513fde219869080ff01fc5064d159a2a346a793c0e71e4d3f8623080289f8b006c33091449f8741c42dc4fbf886201ba7dbc22d0fc22bc412c8d1b05d21c749fa86191601121e24382b105ed3ebe18783110109038607080849e9731bc626460d88fa4652305c60b0c19361e2a390a68c1b18340084c519e9624540f58315862a0212594c59d16512cee2d092da89eb2a4c27a83191f5e14f46c3870d0e8b0a3c32e868b0e8a41344eb44f586322a4c2a690bd16761b645e88315010a314427a4b3b8cba361c1058b3a9f5f197436c8bd11d1e0c5421980849f4f045408b80a701b1258e00d801712c61a3239bc7350e6e00427c7c547111d106e3e7841b0fa139261868380966f0c0c7e18e64927724ec4a5492385f61c2a3a2c7770dea141c37c46e38e8a2cda0adc30d0dc6056c331877d0a76151c686828f16463e3c19946e3861a023c146891506f60b944328e49066e0ccc7b386d90efa248c10e86e30cd2162c0368e630c2e12e27b3c7770a8a150c26ac6f50df6135425c4923811e0c3436c877d0b0208743718669124601b425c8e629c930c3448a80b7164614ec2c589c70db239220adc30d02b60cc4199930506f60e040d08f670021056e1868f8f260a0a3c19b85470efa19a40429237016e0df47d380110352056c0434fa7811a0f7c30c8d310f1615fa7c7c37b0702390c0d08865002218643a48d310f1615fc2c187771efb140c37d4f67816e05ac59181570b16183c86e45478a8e15140424f338f6e1ee46ed81a900210cae83c832b0ace13742b44ebf81d205ec2b34e4f88c647447d84e4387020dec0d083de9c53426c6d44e25947229dc6018a0e9c1f0f5c1ea80109c1b186c0084dcb88d615626ccc5ef1a8136262ed8fee81c7038c0424cb9a1860e9c18688650efa17441c086f1056d2b8e65c8ae30109347654c8a3124aa295a687cc810f2d2e06219868e801f14bc1cc85511e6a033c064800e8a9315245c04d0d851e4d7a675c65d1e661c3472784a70de61bd4008918f27f2152c57181791f4d0f3639583cd0f4d32767c1879691af150429f80850eee2f1a103c20711ae48ba621c45517b710ac2454bc18cca11845d0c57d0c0a2cce2c0857b0af92cbe869913e964f1a343458219087601ba4f5c0ed0bbe159a4e9c011047e49d23afc65b0c811b8e15c821c8c834744888403f8cc6135485f803e8c6f17bc535463399d60e62083c54b0a920212044c5850afe116c2d740878352372a042c0850112021c008403f8dc61aaa005c00b0dfa33cc54f400b8c661cc433187630eca0ba401f8107001500fe52b8fc1060639745ed887e80171cc4319876505ea01bc54f82f305d2) (q (ReplayFast.packedGroup 6 0x20de5b28729106d2e9e3c08ba71c3d3f9e17d83d29f6f1ca45a84f5b8bf20f143d44ccd8e56422c47d4c0383e22fe2212c425199a3d6c7958a331b7e300c52b8a0921762b6450f4f5b884a3d6c05e8a329eb7300c5048a4f199a251c85d8a1e999b16645048c039806292421280bd24b5300e6668a09180628cc9288b29149a4e044a287e51c7e162c6df8fc09d67235c8634ea1818a2fe4624c1f11891333685e8a1f180628cc2d28ad91b7e295a601c0bd08492fde4e78084926b077410d48918a862c3a414c45b0a8617f42be455d95ba1dc468d4425884a24d47f78a4b149225bc4ee89a923921574085938d14ae30643e1c0051295157649a8fef1496292421291c90a5e28243e18a4d1806157451947c3a1de109649a8a491fde292c297842514a21f0c5198e9f24a22fdc6668bf88f871f0c52b8b2b149a291c49a8a491fde292c528852f084a25bc4ee89a90f8250a46158a1f14121b040228ea1112217ac6128a530ca23edc4a088290f360c148814ea18f8236fc46593f31f6e1bf432384868f872cac526893514923fbc52585ef1b521f0c4a64ccd8ca207c45c58a52926b4cec7508a1f1eb628cc7e08a57084a29441168ccd0b42256c21c90731eae12445298447126a2f12666cea1143e3d6c5198d510f8e29347e08a5714a208b42128a4721861b0450480450372162c49a90811d6603e466683449eb729447508a1f045a3f048194ea18b1636fc0778a5698c7197c042442598c64cec2124e739d1615a2631ca4f14ae109452880ef143e1aec63140ef8b162da40774c63884a2944527822d18c617ac7d88b17088e03e45f6890310e23f041a24c6394a208b4212858b0a76295c5278c6301f216042238bed15e2253c60c4c6394a208b452b8fc116fb42d460c493592062bc4438894f11770d147508c188f872324448442594a23fbc52587c314ae293c524852f0c9225bc4ee89a9084a1e5c7968fcf0e0e1fcc3e89029129a3e4460c8c2f0bf22df23e1c995117624d452687c31fd124d645d8fef149629245278a5118c60d2c49a8a1e98c73fbc525842524a524d652786bb0c3e14bc324896f13ba26a41a68a09045a2b1c473893f239224d2563c8c9108a40a473485531fce033c3f948bb949e3fbc5258a490f82291c211852f14a231fc2a886fd0dfe23145298889184a1ccc2f587b90b72125c8ec90ca8a9f07dc2a78faa830b17cc2f6818514ad15762a680bd1fde157452548918a5e154420980bd14a215745238423149e3d5c5298651182a28240dc862511ce23944718d13174a22345af87970b7238143688a5728524fac50f455d8c3e14bc2338a4d12de277405e8a510aba23145b588c91112239449f8db10b72188c3cd8797098a139c1538be08abb14bc526855108ce22ec5638939128622246af85b90c4615741fc84e70852224428c4ac7949e14bc526855108260e64233896f13ba26a43cd8797054e059437e84cb00b61a2c44986610cbe10a485b80a5000e24d47ad8ac6917714bc526855107321534233896f13ba39a420e842519523cb47e78c9f104222a403d888d11ca252c49a8e73271a3e4452b407b8a5e16ec2dc8c63027601ec2524425949214bc49f8939128623244448d5f073215442118425148e47242dd85b9015205748778a4d21fa188c09d84e7117547268e490ef149947262f78a570f822e62865c6190c36432a8dac609020a37da8d5c0cf191d468679683b7193e2ea480b87a6959f4c349808acea33b17d44b88624a33717d464d400596d600141cc454f8ede1dcc2a751998c161eea8cac83f04693be677c867d0cf607dc20d518f8cca199c91b51758b12431a872c3030fa61f3c3ff918b21c945ae2c78ba08283050406151678b3e159c78b80dea2cb111c2f58d7ea1d311a42a84eb181ca1df2030c0610aa52b1e0118ac687230e447584cb99972185a40bc0cf102d31e60118c789e87006c7a14e5f8a8a397a665c01b21d12afe3288cca85b3002455f415585b205524abc54512ad44fe0a692669a13151c91041ef861e07ba5e0c53d227d15062a28bc082af1d0c68440e58a7e055a042c0e50109051e0a3808482830504042414d829a021206dc0db0109037e06f808481bb0374042415382a6021205cc0b9010902fe05f808482af150404240b7816e0212052c0a50109006600c8156802f005c0ab4109802e0422145c5830b02186c30c828aa2bb14bc20f87e2a2b703a42ef84390ad9455e18a8bd09677235c59d417382e605a46865151818a0e6272fce5f0af9007600e940f0105453607485a5024d07be10881eea297292450683fd14d526be4d789c7010905260a48084969f41dc07083328ac7158c5a79106862b0c4c18a5145885a4eda89fc0e90bb6159a7bbc22d0d763dda89ec85721493db6324822d0f3624fc4a288f31a261f944f78d1b17da0fb41f584f7036e3db2819d033208127fe18689ff1f952b1e2dd85b902ba0fe45634eb591ea3ad24a3c39d05f6251a896cee1161e040e081913c97f32fe418e512b983a0e744844e4fa39a393c8ff8461166544a600d84611f31234e22d8be50d621c7446951198352276a2f1c53d220e15942b38fd7086a178a7f2c0eb1fc9167677a8a84880b117c2ce87c70f2a117c1a7834b08093bd677a8a8aa22f162c1d78e6121c3162c5b4502b9c0a) (ReplayFast.packedGroup 6 0x2c86430807f08ce313c80384051fda043c6e48c330dfe26f44f891bb1c8e0074212928524aa0e341818af310d6459409c401d8f8249fc57e801c90c311ac8819007008a043c2028fed00fe3724619908514c614bc40b8861151e26f44f887051226327c3d784151642411c47e4b21880a3fb4531810f186614bc2359103210a401c022881710c227c403f8dc9137a2a3c38291d711aa119c62790c51a36461c22586d123aa16e40c685be8f5f1ebc7bf48618dfe1c2421193e1138a27e464f87af8aa20c1418388cb0f96228c6b8446b880a3fb403f85ab0b3211ac6ff8c2d21861f043e38a631c8e1ebc8e5446b821e01fc2d586b90b32119c6e48b670826108c33c8a63012614ec88b856910c2401c06287e1164211ac7bb4b67873a043c03f85ab0d7237245b381fd075e401a322c06b0a4e137432244059656472c0048e47021e2dcc5c18c33210a0f042028ec50f4e22044e289f90e562d5c4434b73929a101603f8fef0012119c5b9840501692dce0048e470782344c435810f00fe3fbc2c585431b92401c11690c516e60d1205ad0e1075e02d25cec6191c1927ce3828e051d8a3ea44f94b7580fe3724087930b186642148ea91c9230e2a3a3e1d0d320c5043e5ba807f80fe1ce4723871d07821e9c4a58ba51de6043c05e93d880ff043c9ec807f1c8e1f0c3e391cb19123fb46d4894b174a306c5ce4c89821e4f646448d470b161e4c1318da3817a0d426a3c10f27b232243e187c7239601fc72383c1217a4194803834d1bfe000481884251b521ea47f685eb0a762f9c7d8927902a60ada644c10f27b21f0c3e391cb00fe391c7928dbb28a23fb45eaced312711f0e03f86fd0ec614445ea8c89021e4f6444e8a63185637fc3e1878c9913391c08793d9173a440c8e5810f27b20c646448fed04c637ea644c10f27b2351c47388c91f8e35445314bd5821e2cac9ec4b9d817a37fa03fc10f27b21bf43e08763173a472c0e7842500fe37fc61590eb2205073e3e081cf09fe3cca5cec10f173a4f62087c4e72396043c723873917e62f54943887e97ab2f548e54bf38f8a376c30587b697ab1f1437e87650ec60ba42908e5d1e664282087c10f12ab4c3c3c2483d8742420a087cb47021d20b617783f0821f0f048428bb9021e01c403991d4821f0f043c2810f12661f945ab447ba21e2f92087d08509ce30cc3e888b712aa20b464f88c7104230642f583c117721e9c8e58785125224bc4938933111a228c56087e5107a01e403b8ff90e4e0b3c162877306060c1c1828a8f068a0fc43e5813b01f206ec08785fb1bee16fc52f83f90d8611ea41ec78512661f944938ac1125e228c60c85eb07822ee427391cb0d2a30cc84291d50bf225c40c883d31fda0fc41a28307060a150c41e824f14bd20f601b8c9f0fa220f43e588b7046a2554364824b08f20fdc23d44e7a10a1e144938b5f158250045ea84e71c8e0f046448e1b18324c3c3d38bb91fda17ac8ea8543057e0b3c008834508c6368a273c78528022f544d189330fca24c46af86fd09ce17ac3df83b320c206e45f983f0a0c3139c3c28929174a1e6ca008bd513460e1464c8dff061a17ac86c910b08c6371488144e7a80200247f68c991bfe0c343c28929174a1e6c1d0838517aa268c4988d5f124e2d7c44686230c4a34140d983e32206139c008906108c63712273d085057e24548ea813109ce16f25eacbd5220604140468785124e2d7c6d88e47191230647f685eb0a862e34230836a97ab05fc3c289330fca24c46af892716be421485581b9214236c472383c117aa4c3c1f887a7058a47526d8c73915d532262f7892712622efc5af8d5f1b623b4464451e993462f9c0a986671872497a644d0851c3632226bdc52f1af5428652986ff149d42163838703151d41862f580110c321ea47234e378c0a18240084c8985a24752431c9a301021aca1dccce30771117e309860f00210f263b28e370ea101fe30f845f200e0bf41c98bf903fa1e6c49f885f07920c6403f886287930bf418c835920c216ac850933b07912dd654686ff1529218e22f83190c3e000222fc35916ea391c4318fed01de117a5bac0091fda218e1ac83af22062c64531858b1b7e03bc72342d5a0d615e203fc7c10dfa01fc39c87630eca1aac35682d509fa1ce44608c3480ff401c6ff82fd072601fc3e0800080ff191c3c68d51173216645318a5f220632246888863210a2dd403f50859b7642128f0c82b118a0e628ebc8c910660c1400747c3a666326406893d90b32440a2d5c77f021627c44c189bd0b32475c2d5834f1fe6472c83287c114c63fbc7238fed0f8636a28ebd00727b22a348eb822d069a47846ff91e3271a391a8f1c3c1206547869ec859923ae0d3c62791bb1b7e391a8edc6071afd475e60993d89b7700247f78f250c2e117c00084248c830c146dd4103954a16042be810502061902552c777154a151a01ec46108c600f28e5d1cb150547568e68a8f0e120ca28e6c7050dfe09ca8e5c6ff150d472637f870913f22b3c54a4a6394e21bfc5364a5f94c61bfc52f4dff9bfe28f2881ca170dfe284a5c4d1691712316a865c93f12722efc5af87850f5229fc2f78a88833f432c0cf8016a19749040cf8018a18f161c231857ca1170bd43b650818e322fd265bc6230c4a132465b4fe9815a3cea5b2c4dd087d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101452f804327b201fc37e80770b2a043c3e3852918821e543b687631f4a142c3a8410f80864f6403b8e4700fe15347f78fed20b2472a03bc04327b21f042028b9914bd010e202810f00fe37246199085058e391c0048fed12aa010c803906b038a24a44978ba5111a1f84578930b0c8a01dc531852f0f36211c3f18c8f11660a9c64f805b10422444449901107f231e421481d10caa1bfc82184f30e5d01de2028a5f00ee0cec8e5859b058e391c3e2810b00fe010c0e28929174a43c4904407792aa191403f8dc9021e010c83581c5125e2bc49858929058e391c0048fed1866440c002807714c51916842807100e601d48ea407780fe010c0e28929174a01dc77942d585aa0fca03bc0eb058e391c03b91cb0f8a101452f852900fe010c0e2892f15e21f844948ba520d6401c0878dc90dfa15e49048385061a0cdc0f88d1b045a1c7412a82d585d21da203bc07f008607144948ba5058e391c004840514be187c60d82d5241214ec6ff8385061a01dc8b9916d122a13740b785e480ef2e7492689cb0021010e1638e4700123fb402191cb12aa101452f8c33210a32646ff833b22060d24322884b0be217b43c291d5125201cc03b8ba5000a48244ff8a628c8b0b1c7238043239632646ff833b22060d24322840514be012c9d48cfb07aa004428f84570925212e1638e4700123fb402191cb193237fc19d91030692101452f878512522e94446879b24120e144ff8bb714c604c47c346458086472c19d864522050cee1638e4700123fb468285f106751916202859714bd0cee1638e4700123fb44aa8405186642140dc8d050f0a17b4498893323aa357c3f280730c563f7c5f04043880a297c2c782c71c8e101452f87c50a52376430586fd0ec61cfc008908b0f86298c0048fed0a5e1c74087807f1b92190c0d681bd037e01bc88186450f0a12542458929125e24c4021844711662bc45e4811506761a92416c3491fc90b1e2028a5f105a472c294878512661f944938b5f125e2bc4494810f00fe372437e82c7200e41ac4aa883716ea0f144b887a707e21c74743482d821e1e144938b5f1ae624a45d290851706386c55542c7821e1e144938b5f1ae624bc57889290ffa01fc6e48c33210a20b435b8a8f13e2469c3828ec51c0a2af41e28955193e47547d4884b09e20b1c5e2482d848e043c3c2892716be24bc578807f1b9220dc1e0810f0f0a249c5af8d7312661f94619908526424c3c5ab87d123aa21543a3c971105914561d0857888d7114c5ed44058a2a391c235846700fe10149ec83b90f0224a44938bbf16d62d7c57983c50f4e30743d493b91bfe17e42fa8fed23961d1c88192e515be298a3a3c51500fe391c4938b5f15e60f143d393b90e12043c762930f0e8d2bce087840527b21454723892716be35cc233807f077237244978af11f6e24a45d2908515573cb48ea45158a2a472c3e2846700fe10149ec83b9021e372484286070f1224bc57887b700262bf438e8011261e1a7434f817f089608cc8ea451580123fb4235846700fe10149ec83b9021e37246198aab0f02326417c8929125e24c46ff8ba515e2357c3cd930b258e0e8428a9103000a298c8b9916d1b06200626e90908a2b10149ec846700fe0ee43c089311abe2f244978af112522dac235810f1b9242140dc8d971ade14542f585f123aa27e4a0290e90a76298a235c46700fe10149ec83b9021e3724842852d08d61e04494892f12622e945788bc91abe200472380091fda14bc53185870b1a472c8818d971ade17b40dc879b0bd617c41d0940523aa27e635082cf0d3921861e28d90900310149ec846700fe0ee43c389330fca249c5608b5f125e2bc43b9810f1b9242141e08fb7195a0f4c7fc930f16ae0ca23a3c10f08ce01fc20293d9077237243c4892f15e23edc98589330fca24c45e4892716be24a4619908513f22a3c3e88acf199a21541e281af0f524e3c1f8446b8ee6119c03f840527b20ee40878dc918661e1c494892f124e15e45788b5f15820e84985846b1fda00247238cad106e0f4c8e48a8e88d710149ec846700fe0ee42bc839d1bfe1e1c4948ba524120c343b9852f14c611ac1ce8dff070a10149ec846700fe0ee43c3892f0fc2043c7e580eb06920cdc80381f11fe22b0a235c07f1b92043c20293d908ce0ee43c3892f15e24c2c4948ba5241215e41d082a71262357c4938ac116be30cc842910308d6391c3a391cb0f8a43c23a3c7730a5a06e431292c70bd617b464f857f01f23ed2235c5370a6a1dcc6568fd5106e403c4fc8aee880b119c2028fed08d61d1c6ff80f3073a0bec400852f14c6162c3c6934f0f82391a400cdff05f601fc6e48e768e8f10147f6807f1b921d1c2c5859114c621848e5852f069650a41508e47129636a23a3c4051fda043c5b4900710c214ec3a3877315e60e849a78e47003a109492a83b5026a20023a3c46b021e401c116910300fe372459b8b21074206d43a3801d1c8e0f044bc4af390c211ac8819007008a01fc2338c4f080a3fb40878dc90ee614d429b8b671c8e007421283b515e60ff422391db23952d9e0879007045a01fc84291bb1faa1bfc43689c513f21f840fd8256966f043c803822d08d6440c2028fed00fe37248428b21151e1c243a3801d1c8e23fc1e0872b0e520ca42fc80fd16f91d1e2128747166d) (q (ReplayFast.packedGroup 6 0x3a2a4aad1690b42458421c80e503ba3152487c085066523a63bc86670cca02144cc425f84be1ab2457c53b0b16373c400856891371ddc2a386ab0d5a118c939484b8262030a414c6650cce0212097c34d0b4a04bc7f247e9871646341d98c0115c51f6e2c885451df6160430493c08f5b3b3407843118cc60c446fa47898e621bd23afc0e101851b8e37189150b96173c28280108dc7054457244ed8d7e247461f44e79eb61fec80b8f8889333d046a54339847a08645d88569066610cc7d7423d866a08f419c4479980a185a1c5c53d263e4634257870f0bb2173c4c8815287133a3c347868b03ba1d4c356423d8ef2243c7d741e78cc2318a092c45b024a196c3588ffd044607940f381970712093c46c858501f2219408481a5118200041c58df504790e2e434909e8713065c32d86b11ffa079c0f28c6d1eca22bc38e85eb173a47443af845f22322ccc30481a30b12000411e89290f5a1e14970423d96d60e0c85941979dc2165c082875f0af9049632d80fb024a3b842cb845b1eca04142be850d22a904960cb8125148a152c07d8a1d146a08f4680892716be2b041c4838b180216121c5ca45146a2874680892716be152c32d84630f4e1dfc38e87c909b630d21c4ca4501f21e9c1a283538e3a1fa211ec65b0b262e8450e8a350d92339c2c9812d807a15fa092c0fb025a04942c9860722de15fc2be874f08c24dfc11e9168825b196c2cb845b19422cca092ca1d032e28d468089330fca249c560892916d601443bf835301f6196c63286c9001225ac4d2812d0b1a28dc83885530fc610540928a33033b0c543be4125818a042c1da8cb31bc603e40538225024a1f2c0d6880707da0e2c06a412da3fe28cc65980f9025a15fc09581711fa1065e07d865b148644b48948051033a065c082937f226a1ab473f823d08c6020a0cbcde90b321e343c9865b0afe186c5ce87b10d5a223c12f823d0172065a0cecde90b32196c5228c39166600f42bf85eb183225344a5886b033a3d7472789a3084a1ab41118fea833b042c4ec896b134a28e430e819d024e0e240028a36871327ec8a68e3901bd08a65a38da8821b1edc3dc83d5173903ee50e88e9148608a451f86bf045a281c4ec896b134a1e1c494892f124e24cc5788b5f15821f9492a8a3301f628e40048a450a96212c0c48d7320a24c3c66983450e3a306407e85eb120a33ac51e40fb924e2d7c52180fb0bd613b460c8a4481f7290c4978af1124e2b041c480fd01f603e449987e512522dac35f822d13b225ac4d28479261e0cfc3b883050d42346c22384f7021a28dc29d8584821b334c1cc8419021a41ba23cc3b30a961efc38e91af1ace29021c4c6bf045a0d141a183b30a961dc42768e091a3508a64748a43140e28744ec896b134a0e2423c87851252249c4998b6b174a22345af87e509ce29142a59113108e30646d48f5b17724c3c66985eb14761b8c07c8341068a1dcc18382290fea2ac441387d10f9e04ec24c85be8dc727644b589a51bee28d40078b87146d139e4748a430f0a24a45d29253140e23a45218389143a11e43c284ed12661f944948ba516d61b8c07c84e68dc72ffc5038a1d13b225ac4d287db14821d0c331917d15d60ecc008892519a61b8c18a823f1b061e223edcbff143a27644b589a50e721efc57583b30022334c23187db0b0a08fc3bb853b0f13072c5f28a37001e28d2273ca4309da2ffc4988bc912522e943c48a4109ce0d1411187db1b6200423edc74d08c61ad432d8ca914791e265ff87430cc645f457583b300220d1411186e289db17ac3038d051475139e1d984e708b628d402281150372440451d44e787661ce452187bf0c0e28ec73f84e70f2d131e305810e88f323a45a28a42871323a45218a1d14720024522884b0e3a152c50388290fb6198c6fa8efd05f21c744ec896b134a01143648789125e249c49987e111462b043f28fd51c3a403c8a782230d6a111c230847908ee0c5427684c714662ac41c48db48fb71c745218a390012291434a8a1d13b225ac4d28a410e4e1c944aa8a35008a1b243c4892f124e24c449987e111462d7c5e487e50f52453c0c390170fb6201444d81b91d36045c1f68517254125560048be508b6163c3bc86670d66000411f8a3301160b6c17091e9070520a651c854311d2290c50e8009148a212c38e854b009a281c4aa8a3510523d945f2845b0ef2198c33386650afa160435994390002178c804860f10ca02047dd8a3292ab28e42a18009148a27644d280450d921e24493893116be2f244aa8a410e4e1c943d485eb030e15fca04880492ab2b045af8009148a1a544ec89a50d9a198c6fa82f91c3a403c63d48e986a226544748a3906a21e4c595858b0002185c21248e986a22654522854b140e16c43c98b2b0b1628ec51b81b91c8a36a2449c351173d212e3d087518a962d2218bd08d062e3422322d0db278210fc2b445ab82ee0dfa285c7410c1513ce17291f88853283c0688a68880b446c8cc433b870a390a163c73f021f39043dd4043808601de9ec807f00ee440c2d5840514be043c6ff89471e9e401a087c04327b201dc8818405216e297a03bc04327b2101452f807714c6448c723810f0f8e472c08581b9058e17bc7f685eb0b4250f2163c40514be010c9ec91cb224623a4723410f808635449ec40778216) (ReplayFast.packedGroup 6 0x2403081db1fde3c9416c85991569076e00485d31516176c29e806103b616844ad834f0696286c52281b9073a0e5c2b18fc112f1158e1ce831507c20ecc4bc43e1a20e170c7dd8865162d0e5e215908d0ad10916861804f26b9076e00485d300c2076c05a420582a60e020edc5ad00120f8433081db00c236247f78bfd220e17642e990bd042a0bd43498439009e09bc122808f05c614ac08d41db80122a7c3c28927158224bc5788929174a00242d68a9907c2197454e8a9f0ef2191c3378993139a16c418d87970f361c1438183850ac647c48838a8b14ea2bcc3718a5706060e5c4598913193e1f44298883922fe09f411881db067e08148c586bf0e42346a2b1cba500120f843cd83851b7a1de40368069123217a495782190ac61a4a48ccba516d600242e98a751232086434983371187104c461491980124aba1f0c0090b5a2a6448d8a9f12322914a0c910714ea1e14494892f16d62e943f08dbd181e1a343458a3103e2104c35f822d04aa15e42a8877307c22b0a48dc00900c2246c7f7491980120c642d6839d12323fbc3b08a9e95f31afc5184919801216b454c91070bb6420448d8b1314ce018451881f1153e1b0457c45ad801216b454f8b210ec116b600480610cb63cac522839d05f62cdc48d8a7505b230345fc85ad123207c4588875318aa10044e14b3780123cac030865b0f1a4fa46068a752592441a590c009153e196ca0c91070f0a24a45d28dbd0d1a1a2c6078211125a3ff422d8c669237441c2ed891a95e700245794b03842a2ff43494919801229d434681f1148a185c212905507264abc49f885f12320ebc50d46e38012187c5818a45174a1e5c37e8e470dc6198428e46e38c2e00243e481071642197c0a986e31bae4ada590cc0f2832313463794169607002430b8af399322a7a572c77b1b0a151a56fcfaf0ef9042646c8b41034e0422246c0e50b1245b4785856913660134042806f08a61232563c5f121f92a9e3ec87f3104e1f4c1fc9010828b041c0bd8177028a12dc06149ff8ba605443018c7693e7037c2b44999803619ac283491f8e0627ca3d7d2f10e560f0c65e45238a4610dc24a4141a0120502030c0610f5e266452289ff0b4210e44ad891f20e62ff424a86930a4a38ca4ffc999148a018485b8b2b00c21ebc4cc8a451e563fbc5a98a8114ea2a642338a8b009a286c664859513fe154c2a880c508263d5c67684910a4a114c83c91df043208440378147256d27fe0dc8a0113262dac46488e5127e18943158f2d0f361e5c2f6839f1ef22f824ccc3190f5e01841ce8999183624fc7108a1b05f627fc2968b53024a3fba4ccc2fb13311ebe3d78a451526251c51849918a762c3a3d7c0bd0f5d263686b8fae8f5f2a640308b2b216e33243d7806115262a64518822d216e01342ca86bb0f262634195c53b0656056a4c6c5951526192402192171986104c47e8aa709211ebe0308a9315321924518822d216e286c35d8a011326273453a8fef16a6426c2128ac7127e32a43cd8a9d070a056a246c4d909190c46219915683e703ac19c406180c207cc53a90c3165647cc188806103e629d48618a450a76166453387af0cb644a48ff47af873a1664549898d127e24b466b8a9d0ca7198c8ff431180c207cc53a90c314622a641168a4505f64ccc60d80c5127e0244435899083e701845338a311402264c4e6854d0f5e185c5a98311153207cc60a8a4483e74ccc60d839d05f62fe4069893f03e607e4464885f10663cd432993608623153403083110cb644a460a8b11148a07c41ce818a8f5f01842a68311084a211c49f886b1a3a196c8948c1516224564522431194623164549854d14ce01841888a991fde19245408b531ba6375452288c9069a185649f879b070a2d52188ca3118b2153425892171526299c5008993139a0c445408b531baa2324792893f148a404c7d68b0286230c445228c1b1a3e24fa030c615165628c450d8a8b037229d453380451402264c4e68c0d1e4a2a647f78b531992205c030830d01921ebc7e2854717a22a743288adf082a107c5728ba5123a1e6c182839f18f12b9647288fd1b2e11a48624adf8ca21b0402285511efe23144678b6b060a2c7c40f88e5218a3d4c0d88dfc8f5f29d45338a011326273454984b1190e19243d746158a76162c56f8af30c2a15a44d98e6103ce511230acaf30c2a2b947428dce95e72b7c2c587931e560d42572cadf087610cc30a853b0b162cac83f879306a23cac48f8a9908ca3a2c55b806f1992142465c461595be14ec2c585811f62069c86d85690876373c08493c1017e2cac30a879315320d44664891f20f2158c55b4adf8a76162c56f8ae51f6216040d390db1c212b9656f8a3118b22a4c50d853b0b16299c0228b2b1516111c5728569018a06e44a38117148a206c05e936895cb111c5458a671436104c26e84771b9e229c062881f18112b7e56f86458a76162c7d88581034e191256fc447146231644498a93165602f454c8cd5199223f483c8ba502b632a454e4aab8086330a3d7c7af0e0e3d8a531c0df0acd141e37a86f90a0e12e2170c37b1ff6390c17086ac94bf01b42708c4c93ff16b46df89ff216e29124ffcdbf0f1a0e744ff8c03171527fe1ce8a9d0f362fe449f81f11066191c328868d15321d4c7b24999873a3a8499949919c2e))) (q (ReplayFast.packedGroup 6 0x26f43e6892f124e2bc45608cb3068626a43b886a1214e1af40f389ad110316247b547cd868e3ca239ac347071727245a283e8868f1f343e089cd0e6a26f401b8039134a1f1c4dc838b0e3e27141a38bed0d721aec4d689a10fd316545b44347939a00dc01a890315e221c44a787e9068e26a23f4c7e90a8e150c9fe85ef13691fa618686950db21df433487e91b5226d23f4cfef0fd2054c04285d9273e441a1c5c6490d2a00dc01c86a511fa2bc44a78abd0f4e1e9421283b30bde26d47f790a30716271239ac8851102220c3d0803700722cac000842511422f144e2870d1eae2e2c49e865d0dea1be439a8403209a150c8ab48a1934a240c43883e891032204442c7c11399220644087c71371220634a8885136a150c7f790c3133a00dc01a803907820d14436886b15e222045e28f31138a362c2124885806600d460a899d212a328a441c6950f9a439c4d247cd8f8227343d6c0351b1d1e56651899c8f13014c3cb879b0b7216ec15384c502be415a280c6610cbe27ca245c65b08b62f94358848b18aa077428085471665184618294208b8f317c16b8baa8a27041c0a480c2898f0a3c143814d028612b403744758116390a110cabd0ac6252a04bc68f08022c42024cb9d22dd008602980211e8a0122029c05313aa025c4fe8475012e27f45cf84c713da088404b89fd00a627544f28fef13d24b1c47388e511922e941cc88470f36306c06289dd070a2764186904e898f131c04b87c713f9131e04b878f13f9088602989d5012e27f41108ecd13b111d61a5822113b10ca62a3819788b6065a18dc5890872235c4d942b98eee258c2a340978f0a025c15c89ec812f261404b40998f8a2fcc6ed873f098d025e04c809707e239741d983c113ba28043e28ddb2331094e46b8f1a8137079c2b54095842e0cc43bc8c451f5d01d62b18b7680e7051c037407197c6045202ac05500af1f9c10480e480ab03ac3f382132271014e038807300aa01d40298057013627d412989fd0d7e2cc4038807300aa01d40298057013627d404c809504a627f435f9312857324c46af92c684a701c4039805500ea014c02b809b13ea094c9069321071a27741e0801d1401094e038807300aa01d40298057013627d444088851abe094c36089e121de4c62129c84500e201cc02a807500a6015c04d89f5013202549894221873a40f4906409b80ea01cc038805700a60154110832901360be412989d9073a171c906831b110207c4484427388561592129c09b048e403204dc09b04a627f415c81f100aa015c038807300ea014c308827284a7088402a805700e201cc03a805301360ca48e680bd0b8e276204dc51313fa2cac28989fd057207c479589d90f121e5479589d913c2196c04c8095012e094c11186ad0d62111c04d93190b16166447389e513a22064629409b9e56276432d809501361e343a9868b073a104c9068881114211d23cacd551085144e3c489e10d920ae40f885128f13116c12382b90cb61ac4355873d18b5195659e89550ea63cba30ac0f9018518463628edf0fc224bc7cb42b984420ae44ec805500ea015c039805300e20ca418d85c7873a259c906431b80ea01cc038805700a61bf475c91cc85730ae405e89fc8573015402b807100e601d402985c704e60c6c7cb8929126224cc5b58bc90fca031404a8097022e274499080eb13ca0e6415c45c78636031404a80970cb61e144988bc91626045c07389d086371e1449987e51f92483215cc3c10635088611089fd057227c43868eb903e2144c36490b113c1144e28987828573026411089fd012a1b147cb892f0fc22ae412c4221817a088415c8ebd13e10ae64ec88ed04460ae41ce87e11106483215cc1fd0132025412942218cc6091c49e85c704420ae43c445e98e1a17a22e3c247127a3d5c34485e88a272d2c76f44f58dea1d9449082d305ed133632e861087df19541138bed09ee113a00fc01f0c490b661438380848b1e6c3cb83a10e0e1fda0edc06f21a62f0a030c1db0f8e076c12285910f2a0182122cb2903b70fbc03081db14ea0b645a987cd19222da452241db80c20fbc85d806107de2da41f78245148a13340ed853d0aca40042b344cd80c2286c17d83ef073a2a2c0dc8245153a091c4c989cd14022a043d686150f3625e45fc80cd128625141de83bf0fca14ec1f98cb10ad20bbc854841310a621543fd87d10a261c0c266424580c22a2c1238993139a091454087cd1436171c30a81b9148a031c1ce8c1b12f224e44a28fc1077a0bec3f28bf907e632c417784f510a6215c0fb8ff51d3a34623e6c06107de42ea3d6c0c50c2b171c9998a448b8f4384030424580c20fbc54581db0a7a159c06285c714ae486425784b70c2a286c0dc8bd7148a03b4037834b12b6091230ad0c31782037c1d58e2700de0bd49a545c787de01842e390bb1435171e0ed83ef0a7a159c03083ef021603140ed8a8b16d21b645228f4115c60e742e78ec7096e21740ce887f0f9a171a1f7cd070b2a18541f780608c2b16645228a6700c2013c3d68061148a0d2c53a8a8116a63c9454c93511526375435c8649119218521f7ca7506320fba559cb4d1a0127de9208584923727244c78ab292331974568479593ee1e52371d1d1223117a633187888b5b4a6c21f4563974a349a216d0110aad0e5e216868a83b7) (q (ReplayFast.packedGroup 6 0xe0c93e913e9573335c548414582a20df47dd84af24de05140374ab582a2022c29e8973156a441c96f8f4703522ae42b58ac5095612dc037829302ee269a562c97322ae44fa55cc53d0866455c7eb4ab582a214f455a8433062a455c8f28fba956b054455a8fbb0ef24a4a55ac53d035202349498b7f0cbe0daa558c29b10552a9e80480c2954b1c14381880083df004404082dd03dd28069bf857e93fb3f3c796880093eb0e6c9d149f19c2a29ba2aecb1f158215724f6cc1d10d63c3a4f4c7cb1001253e002894a8c2323f45788ba5129e3cb47ad848b8ff62002122c48b151900ce019861080a7014c122491b80a6246a4f2c05320ad278e0198053154d247e029891e93c300cc029902693bf00cc0298cb689cf00cc02984e693bb00cc02990e493b3014c01990a893ab014c0198ef893a3014c0198ace939b014c0198f6c800b00cc0298004939300cc02991a0898700cc02984c28837014c019841a938b014c0198f18938300cc0298dfc920b00cc0298904801f00cc029800e937b00cc0298c78937300cc0298fdc806300cc0298030936b014c8a3491380a6244a4d8c03300a64d8218fc033063d221e0198053110d26b60199028935300cc8bf49a580a600cc56246278066014c313480580a600cc40249a18066014c5d4499d80a600cc98b499980a600cc668498580a600cc63d496780a600cc8c549558066014c80b413380a600cc09949218066014c76a490980663a72481c03320b907ee019805303f5235e01989e2919f014c4ef48a780a63ea2442c0331de1220e0198ea68723014c019839090e300cc0298ed6883300cc029841890df00cc0298e6c8faf00cc3eb47d580661f523e7c0330f9d04e602980330271219e01980531d111f4e01987d28f9700cc3e5481f8066014c55847ff8066014c3ff47fb80a600cc3fd47f58066014c3fa407d8066014c03e47d980a61f623fbc0530fed016e029805a8fe7014c3f947d180a61f42400c053193d1fc602980330fe11f360298aee8f5b0ecc1c290828f2b2ff45934735845a32fa351ca3d23062604514448b947e251c51543e9a7ae3a64514407f80fe33ca1c5c9d709a626621b3d0d31f990a6e1818a54833f48c454c4129953e295454b8a910c922c92089c6fb0a0a135205dc6650cce4022057c19f0b01028606e937f025101c62cb8d2508b624b42c0866726fd00de029803310ea0c0c55e8d2d07963a0c7fc83d309f239b403e80b1015e21444598def06ce0a6c78640359f5e2d3a019c0330226272405083e9134a0e2c4dc8037006a0d0c038899d01d60d141e089cd05f202ec4e0853b0e7245cc048888f1b06419c400438b82261f32050c87112660282019c0a10066273401b8035124e2b0465d40a182263ca201cc9630d6100ce4d88113139202ec4e08037006600d400489b50a5e00e44d0838b134a02844d686c91a022e3c494892703e22dac5d28ac10aa2154c1a184130846031417c89bd0cb61a4419b86fd1981028605d89c1091602844de448b9362044c4e48039134200244da852f006e00cc7cb86c512522e3c5b585510cf22aba1c5c3e90072268408989c9136221c44998d01135a21a45b58009136a14bc05d89c11f8e3e5c2a8899d137a104c2cb848a807300e44d28113071511de22d8aa5049d00e605d89c10072116c55284771372181c12744778176270401c81131392097c038899c84bf116c2cb8102807326c400489b50a5e02ec4e08113139200cc01c89ad04be154446588a308ee1b0c4de865b042e1ce4776425f817627042098423154226f2089c033006a00e408989bd04be2e644d686a3133a1cd44d086c70f2a26c42118477114e207c6518b2b13711e5612f8d508e6b1a8c4ce825f006e00cc01a8cf7134a354444189b08d47097c5cc89ad022626f401b8033006a166461589a505f63fcc4d086c703fa2f2a12fc0bb138200d43e080bd139a363c4d241138e6a26d444289a5022627341f4886f10d62f244a686a30f1a1f1c6d489b88227221408980bb1382196c3e087391aa2097a39ac0bb13823cac00489cd0f5a2692351c033006a16442cc87951371044e05d89c10d462e7c08989b50c2e26a4609899d1362034417e8037006600d44334113982626745cf89b1006600d439a88cf103e22144d280d10225221605d8f2b13811cd605d89c11f8e1a8e79589a481771cd405d86a31aa226c401b8033006a2e643c689ad0b321b044ce89a119ee2694441c2fb286d1a8e39a80bb006e00e444286470ca219244e289bd0e1a220c351871d17162cac3b2878f20921e32450c7b90f6e46dc5ce4885a616220e48188710e6a00dc01a8343068a0c0c21283c1003a273239ac883133a272401b803916b626f43c2892715821a5401b80350e6a1af435f909f135a26844d288138096204a441c9c900e21f344dc4071806600d40dc80708f9b27243e689cd22020ecc01a89c9006e221239ac037006a1cd23e6c037006a22821a3c68f0d261de4330865f17fa038419b40bb868e272401b803916b626f43e689b1068e272401b8035110602ec4e688a1878222165a2834491070d1c4e48037006a1e0c39ac92f124e2bc456090f7261502ee00489b50a5e0d1c4e48735134a1afc4d082170f0a24a45b58ba50aa202ec3cb47cd868e272439a89a5006e00d401c853b16b6) (ReplayFast.packedGroup 6 0x238629d915323fd151632f8545214d236e32f84030d1522be1878d84913b144427148998196034c4f444cd8e2213323c7c78f113a0d42443c7fb154920c62b188688b6b340c8af893f0b6a20ca3ebc7d7232920b654f8a671532286c518822d2275117622e8df28f8f10e45fa85018eee140232ac7770acd1166292849482d3049c0b480c2871f012c1a48f2710590cae3fb88588497116477f422f845e2a040798a7f0f0a24cc3f283c519a625ec4948ba51e5a2efc60e892716be1ea40c8897106561f6440588010f0a24cc3f283f112622f244938ac122260d141a0888304960c1c647811501a90cae0798a7f0f0a249c5608929174a2dac3cb84cb15ad08be0798a7f0f0a24a45d28f2d0c3e2a0449987e5124e2d7c49788a312f608bc2f585fb100a238446d82eb1ae60f0c418889914f6334c3d383f100b61c740dd847b0f2e296c26486c91ebd08be0798a7f0f0a33bc540412f873e3f7c71540f3865608bc51280f314f2195451c812f1fda3ee2097c22f144a195451c80f314f204bc3e08733184a0e3c2128ddb16ce3cca32ac0bd14f604bc3e08b2b14ee08bc5128c2b141e18a400e84248c534efc855432b845e28940798a790d7629ec5bf80f3045e04bc5128a790d8e296c9c68a0f2246407c534416b861a0ccc19893051c9211d4591816b002e006406e412f825e2cac53b412f8c3e08bc1958425000215bc534861f045e18a4507834d025d18a6030832b1e7e1092195c32b147203cc53c822f128e2892195c0610ade29a407980bd14f6195453e822f0c5216844ad834d065518a603080bd14f619543148a7c8cab08bc51280f31dd629e2314c30d01e615bc53489c70a7606744e78085115d15be030854d01e629e41178a2512f60f0456c8a391e4a29ec32486bb26521ebc47f932d0e3e1ca44e68a7d110e0e141c683a1129a252c21287f3119221ac016815b10122b7488989b9021603546034561a0da2dcc6e7422f845e29a46a88561147208bc53487c10f8e018453b839d183625143f290bd249e283a2b0c22f21c229a2163c3a10fa108be1178a0f058e4fa2214c25f14b50b1e3e08061058e29ec7668a39045e283c1a785990ade4e22163c22f141e03cc53c897b0c920b1c52d8c870d721c243838429182a28e2214c423183624fc47988c9163a07dc4cc42c7845e3d3c507422fa03e28e411787e914b508be80f8a3901e629e44bd8cf728523b343e3806114f629dc3248c870d724cb4384822f11ce23944718d13174a2d7c41b89fd1342386c3d3872b0ff508be64387090d72192499681b90846466c6908629058e15642a880c9019e14c440087cb0ff60f0c395822f06a743443d342c7918a23245af893f133a268466240f3858e03cc3e0806081e710a451283c101e63cac51c903120660d4c3d340f381e610a45128a7b182a2e02079c2c70f8e03ca193c7d111ad03ce2b083271e5619540798a38864f15842148a2514f60c9c5c0ca390b230f0495f432794f60f0429d858b173e16443bc8faf064e2e022c8c429144a08b42c8886b1a260d1407c8bd10b0229f42238bc48b2325345d445618f42283c53b81b914d2407c51c8f2514f615841088590970f461c48f4591a03e28e42148f3f084a0c340dc83c11c8a3b142a38b8e8ac310a45c583c114fa391476244298f4210a42b08ccb0b2228e41a58217075e013c79292ca8b230ebc2b08cdf14d1158621490bd009e03cc51c856126b103ce1e0831905f603cc2c58f69183510a67a787e914720bec999912b018a312421442c78f1e0b1c0308eab171a28e41a5878d170e29ec50783c1173235442c88a691f8a29dc79f854703721094722830d17533b145c7cbd114f92e369998d5108512e1e6a88a691d56283c80f8b7f817a28e20fcc1f910010b1e5958a7716fe027c50781b9058e0e341da8978858f109493f82c70f6d2dfe5958b99173a18649584b7d8f962a925bacd7506291cee0df8101024d15ee5f288d916821cec2bd4b73994a3a2a5b3c4ff229107ce2d2834d03e504be7058051025d22ae45584a4934f269c30e4b5581ca15aa5a9c61924990ac611682b0969f14ec6ac4b4d811e1cfca12492b80da24aa5a5c2170d252d161a49170966f02142b341f381d607cc89b80e4966304040614b21811e1df46948c8a8ef703ac1a485a300964d94882812a80af1dec02b48ab9156207a588c0eb0692085c11e4af3989a0a747c6852a8aef15dc061498b8876262a550ca5d0d822a12158cda91a2e3f52134c43909c213641348f1c823701a408d82b116250e2632d83888ac3085c5b4834b1542158411e4aef81da079c9d9806e95a31ddc88e80e4959f168c2b64ab58cbe198406e498b8e2e1a4a375c993130e1c7c4c542bba0f224520a2c53d011605440a2801b05761bac18691a303521744207877c8dd7022c0a882bb056e1baa4ffcc1900c10ade29e845f056e3ec2375c2bb156a0544045853d08be0adc0048b8d01f2170c52192e11b710aee0a2853d17d612dc3348f47220e0a1c90082bb134d170e64682b28243048408c856886d741ac55742b380861e5a0a2c151028a31dc4ff831525be00242e187c906d60a1c23a82b300ba14f42e8877d0dd61d922e1c151028a4b7c18a83dd1f7505161b583150a7a06a40d385c3028a3d1a1b5c53d062a02341b581a902a2)))) (q (q (ReplayFast.packedGroup 6 0x4430e857f21b621942b385690d5e2452102c575062a2cec36c849927a646941ee80110e6e0bcc1468205043e408c1378767090a12246848568840b081448a89a7248215fa24cc53b0932159c2b483e109ba17940b78ae68a3723f44a5902a890f4ccc4f680c50a5a159a1aecf5b1f221fea1a6c03311710b8e0538340829f1c340a742598eee16042bf860518750906211820f8d8e3782015cb2b0055075e17d902082d709041218dcd05c62b520a7c65d1b0e0a3ca0d86f505c6090a018c0270046155a015c0310f822e64015409fa7e63752015c031013e50a43e0816b001200ac1a58c2b084a053c61287331a622e743dc83b327ce0b5c16e8c4f26da1bf40eb83fd1429075e181854d07fa1e320a7c031069610940b5800901e614bc0a78dc900863b020a7c031069610943e0809f185605ac015814f21d628520a7c031013e50a43e08c2b0696109400480f30a5e00ac0a7864710f209620a7c09f00621f04615834b084a50a40b5800901e614bc0158303029e07c434784130aa23dfc462865103ad053e297820f04b2053c3148a0a84b343ac502420f8606210c420891d03af2b049d7414f8d8208b412b8c17008a0014995409f82d600c400480f30a5e15340eb809f147e1f046df834b1732166474f814f1482247443f9206813f027c0eb80311b7e166460e82fb00620024079852f1192217c4198fc7012619440f88b8b142d027e0b5803105f6409404f8a1483af075c0b58031001203cc297825905f6083a1a5c7c1021f376c57e8b9d021d09663e0800901e6191c6e48c250e6617ac5ce810d11421ee416e92510dfa1bec3ce84971f05083e018800901e6078e2978e7683af05ac018800901e614bc51f8a3d0f8200745cc8e9f213905ae2b9803082bf211c212414f8cba1c3455140318a9a00ac018856f0c2e10947f780611e4a00040eb925324a20eec49f8939128a420c1d7885f10e61f941c88dac8063053c4a88d5f129a23244a5852f006200ac2a88061174a1e5c2f7852f111a16e4262879b054e16ec0af86fd0cde009c20988010f121a4c34588210a36078c32f8833014a0d7409d8c9b0009053e0b5802a823b02a40ae813a806300c401580610a9a083c2b78617029e10947e08945174a1f9412c811d060642ac2a18ee71425096630b8fc1084a018418190ab0a863b9c505411d80560184018820f0ade053c4a18d5f127221cc49f88c90a9a185c7e08425023a108c7688c2f079e15442ac87730a660e341b0835f02ba0b2c09e8823103d083e08e816b9b52018208ec94b174a053c08e80f2829f15343cd8fef0c2e3c94928411d80c2252c5d282b30d9a1e6c3cb82a7111a14bc2f785b90b7613140af814f1e720474212414f9306279208ec54d00c2252c5d285ef0b621e6c1c289511abe25344648dd5073a348451a8a0b075e03c61a6816a806300ac01880610a9a3fbc07985ef183202564a6894b12a223246af8b350c4a06e400240318062025432d8b9908b63d947cc86b10ea6258a04ac031005601842a6811d08b622445f28db701e61c740218d98806300ac2a680950c2e03cc078803100c102560788095005601842a684250ac6252c4ff85ef029e15ba078c0950a9a03c40a7cfef04c6198c44840f181e63d3c01580610fd217bc7148a06812b00ac030854d029e03c40798f4f0bde36a44a58951174a357c3cd8d21070a281c1a58094829f00ac030854d01e203cc018cbd5183500ae0158d230b2a36fc030897f0a9a0f040188a3b1e4a41cc1a58fef150a289c87a80f3029e1dc4107877704b22a0c77b8d810f4d09662a6866f0d761ebc47f932928724cb439484470c222fb2107c14f060610940158d23006228ec1a58a270b2a36fc2a68f25150a3054030820f15064f7c0ad88ff214e0ea438e8e530a8d083e0a78303084a153401585951b7e00c451d8f2500c20f0410786fd0e1a167496c420f8d1a08446c3414f8a9a00ac2ca8dbf006228ec7928fef01e614bc691834b21ea289c5428061078232fc56e8ef510d22e94459937d0f2e191c324830d0dfa1df454187451b0d00c601585951b7e01841e0854d06324ccc17d903315ee3d3c87a811d11a500ae2a6802b1476053c0188a10829f00ac51d820f0f8215cc2cc8a851fe600742128831029d083e030859900562b249c48a3a806300c430b8c8101e500c651d8a111dd21092015c02b1e5600ac2a68fef150a03cc29780310f8250a46df8a27003a10940a78879071a21a43238ba50f3e121a018c02b00c22a1460a804f0a9a28447f780f30a5e19bc52e897f26b243d45138aa1008a205c107884310d2227c47e894b04b23f5488981891eb60bac18389c10061083e1e0852f16d62e944468f35073215443cb879b108e032415389e313ca0c14735402b863215344178fef150a03cc01580611506297435c8649265a14bc2a6820f12fe40bc63f8dc127c22314464870903a22d7c49f8f911eb63cb44fe89b50f5e1fea015ca5d150614bc35c854d041e25fc3e09429144e30ac508902f008a31fc46588170e0e1c24451805b005520be2b9854d1e491e365068a130c9225820e4c171039106ee0dd87f5105d186e02d88bc81e3150c078865b161d0b6e16d8da68ae71f0439c878d139a2c0457e861b0ae6218a4e6c7c11755266600483d5051a414c37b84d30bc9) (q (ReplayFast.packedGroup 6 0x29fc35b8783124e2d7c0068a77170624bc5788929174a25ec7d685631c3e292c4e885f527f905ce0f58a7b0cd603cc53f817314962b9c51c830f042223543c28927181e2b0492a8a2482e705cc3998ad482e719ac00d81a314960a3c700926f02da1c54283838b00da05cc1d841a3950203cc53f8b7701e629fc0f58a7b0cd6158c51c81a30f06249c560870d181e0e5451241a383d629ec0798a7f16ce1adc4df8a25134e29e200bc22f1c0249bc0d1816d002d08be525853b139e08ba0f5c7470e8619ac0f587bd0f862c3489286ac8f871d1c3a1866b0036140c26a81e50d591ef63a387430cd61aaa0f5c7430cd62b6c8d881eb1efa26aa3a3c6950cd61b3400d8a810a7606745258303079603cc53f800d14ee399c3c285f5124e2d7c56085fb9ff2261219dc1af01fa0442117cae71471070e0218d0280f314a42c781c2801b03cc53f800d0f0a24a45d2892716be24cc3f2833b07823cb43cd839f177230643d0861f12f608bc55188010fa2231c42a85fb00f21d1a19dca8101e629fc19d87848f1b03cc64c8a7e801b03cc53f800d0f090cee7888b60801b24a45d2800d065f211c525400d801a02645404173a0f210ec3488211065e2d520b1c9c10d4101060228fa6801b03cc53f800d14b629a45648929177e2e9460e8a390f2e1bf402086c30d7a0cec53c8eb914f50106534804121a6058c5648929174a0f04987892f124e2d7c5df8c1d14721e9c38e830d02e61e5c37e839f070a2bc43c68b8d1f9a434c076806f1ca6149c04284ad1552138a3c6c6fd01e625ec337876901da079c0378c0f098227ec5128b3b13c91da619b8333115e085c072923e867703cc53f86c316ce29e410b8a24808303cc53f87a1001a296c534816302e60e141ce8a39061a0cec53c86c3171a01041438ffa86770c34034806d17fa086469791df03ce303a0b9c0f3192e29fa0b1c0f314fe003452d8a690c3e292c573838d108e28e42bc89390d862d9c3c68a7916222892020c71100da0a1c25386f70ef2198c32e866909720ee4047833b0af100365348b8114f6058c54083c1159224a44938933177e2e945af87e5183a32b43d38a3914fa1c7400685dd21a61e6c4238711070a292c1868287094e390c37b86690081003600685290b36131c31e81ad07da0e3452581731ca5058e00685290b361f1483187c30c861da43a0873f1fa6058a3b4c00d0f8a190c0d687bd0766066c4bc81c3071a0e745258a39061a03ac9e590ff0ed109ce072827312c52e360798a7f17131e0c5558928970329a400688d8898f03941398886801b003454085eb01e633c453f43798d7e1e1a006c0f314fe182c00683790f0a131c5b0c0991495131e49987e5124e2b044948875076a0a0e181838d1bc639741af8223050500361bc84c716c21ed40798a7f07aa00345254b7f8dfa43025b0c0f314fe2a042f583b316c12dce0798c3d14fd131e0d4860b07bd0de61bc84c68a170e7481982fb20950de60798a7f0e3a0de2283d3110a0d131e2858a808327064c166880480e70a3414384c7002212a485c807296cf03cc53f86c90d7e1b1452d8a7b13fa29e259dcdaf14f52cde38387d08f1b292c5608b5f0f1a0c0c7fc4b2d81ca2eb44434b0f84120cbc07285668ef7192441b89d0871f168c1c7877a84db085c3c4826c95fb0efc40f4af78cba3aca573c3591592292c2b1892895af25ec152880101e629fc33c878512522dac4418550959303cc7384aa381e629fc64680f314fe2b5c0798a7f108e292c186878512522dac5518a8115921e5c1db8a790dfa132c53e85510cba303c2968773144a223c53d83c115852a8e0798a7f0f0a24a45b587a115ce0c3429687970e0e1c0c5c78aa295cf4c1c2a84ac98e0e2b2256bcc99147115560798a7f0f0a24a45d2901301e629fc3c28927158224a45d283a1054619bc4bd8801101a15543b985331106073419f83431faa0ecc1df8a81220203fc53b82b31a0a17ac6b3455581e629fc4bd82a307421fcc3c2892712522dac1ce8a39071a292c186838503e219cc2aa9243147119ce20e8673006620aa564c0f319e629fa551ca7900122a4a550c31323dd27fe32c87ce93fb196c4eec53b22e927364d19168934f19845e3498384163cf24bfc7310ecd258e07285650ace10d4071806e910f039459b41b18362221a4b0cfaf135d235637e87151c5603b47e448d3809a256c2d0843909220d4429d845322f6079c7b548cb974a223474a47c78b461f1a09bc98f14860e4c3ce893f127220cc43985350a6e0d84974813704fa277209cc8330271227e6ea8a6491233ae439c8b8890c70a9c26589e48b4f235449f85a690632cb4484482f84660ef419f481792661f944938ac1077e060c1f647e9924e2d7c1e08bb91ae61e7c56187b98ffe0c1c40880fe8f3f1afc11693850f051e365078a4b07960c0c80789e08f132ad48bc474b8e962e7210dc21b1e391d4e17d8f9c8e8b10e42cd852904a6125410a804c84a710e42cd852921a6094c69946af81ce2ad45894629a31a2b8a308c49b0b7116ee4988d5f124e2d7c8ce4037924e2b045af89290302089401b402f8d6e2d5c0178cc68ae716248c9456f836e34e224cc06116560e7401584990a76122224cc061093217ac2bf80f91b1d12666a789fe89133fbc50686371a99121610a8f1c843f) (ReplayFast.packedGroup 6 0xbec6579395016221ba171c3c1002d00be35b8649221a00bc0ff83010f462d643e783f717dd095600b8ac9124e2d7c617800d14ee005c12a80a114722b244938b5f1c3607ac53d8d7317061ffc40887fb10a620d449987e5158224a442e87a305f637446578add00c608c4177820307e20c840dc8f0884ab2b244938b5f1832005a0f5c017078207aa0fcc3c31c36189476883e50ff607e412a41eb81e6005c0068a77014228e4564892716be1ea42f58bb912661f944fa8e1b1262357c560892910ba2dac4bd82fb1fc632bc03187fb01f220040f58a0f03720b8c53480890a5a3252171c00d14ee236452d85170c5507ae00b80f314fe028451c8ac9124e2b046e8822312661f94494885d001a29dc17d8063195e2d7c7f187a70e3a2ee44fa8e1b07ce292c4bd810b10de000c0588871116629a4323858d11c102860798a7f01422d0a097c12f02e705cc31240a1802e2d7c1e080170142283c3d487a7001a29dc0dc80f314fe005c4bd8785192e432c4988933073e357c3f283f1058a05ce4ce8f790f2d03560b98807015603540b293a2815702ac1714173901a1fec78482cf068902860798a7f002e0f0418c800d14ee25ec0b98a690f0a33cc8658aa30b76249c98780a10f362d7c1cf8bb9092105ce0798a7f001a29dc00b83c102160f9c525830d12f605cc075917322da137483c91df0e9207c45128b6703d62dcc2bc8929125e249c2fa839f174a1f845af87e91db229ec4ce83b718e629f2248c9c913c90286050879a87cf03cc78f8a7e802f0f9c248801714f21e3451c80f314fe003453b921b141e2c445128b670d510f9e3c68a39092205cc52583e7214d12461f380f314fe1e3451c801714f225ec534878512522dac5d28f2d108e1e6c3cb8a4b070a0e7c1868491018a22bc1998337042e0d5c0858d5b0aa2132c3f9880901aa1514052449181e629fc6ad8c8e87cf03cc53f801714f21e3451c897b0c8e1de432d865d0cc2197c53d8a7d014a2b24494892f124e2dac5d287e115e22b041f38a691e5a211c3cd879714960e144898aa50fda202424880c5156a2c8c9ba8c8f176e220c1d99392892303cc53f8a3906660cdc0f88217144a0d5c35f822d02161a8412b80d51b96011a1f3c65b14f62b244978af112522e9432f86610ef2191c07981e707ce1e6c1c28d628853079c343926c87cf2c445128b67045a1a84223832fa6fe2e6a00bc01714d203cc53f800d14ee0cbc507878512661f944988d5f12522e945b588f1037225ec796812f0f361e5c383805b117a007c2aa84230d863b6a197c3e7065e03cc7158a7e87cf03cc53f83e70d861adc3628a5b14f6097c51243e78e0e03cc53f801714d21e0449483e70ede1dc46cd43e7802e29a419780f314fe1e044948ba507ce3cb429885330ee6249c560810b01e629fc4bd88170e121fcc40887d301fe0d0c1188225039a29ec5128cf908510f9e00b80f314fe003453b8a690f0224cc3f289311abe24a4197897b116600b41828491077a1c241f381b71d261f8c315841d0f9e235a248c3ed16ae06dc1f3c9b90fc50cbe3c680170141096e5b588f10aa215643b7853301aa202c3ec82a3054e1a02050c10b01e629fc534897b0f0a0e7c1d0892916d62e943cb87070fe62024050855126d61562050ca39021603cc53f800d14ee1e144948ba50f2e096c5128349073e25ec1d0870700b622f440089311abe104c211841d14b6007c02581ad065e072c2cb80a108a61242197cba50f2e1c1c4418fbd137a323a12dc39f12f60e84383805b117a1fcc3f680f314fe003453b87851262357c49787e112522dac47886c5008207d456b40419dba007c02383e704b5005e0798a7f0cde1e3451c800d02e6005c1978a251f2e24a44788ba5008203ac3a38385071a292c1868743066e29ec0f8821d176a24ac66c474781e629fc1978a250d8a15e2020c0f314fe0cbc51286c5141e15e40798a7f001a29dc1978a251f2e24a45d2878d0a9a25ec1c683a114961d0c53d8f9712661f940dc812f1262357c5e48e4b263a18ac3f9805b09d6202445e80410a310cbe2a680f314fe1e3451c800d14ee25ec1978a7b0d6e19240f58929125e24c45d28af11792357c3a38a4b061a32a43cb879b1f9e1c1c1c283a10fe6200402d8809122222f43a48a0f037235bc7d3862b003e13ac23689f90e5e2fba3a4c0eb239d1d1e78881ea865f03cc53f878d0e8e38f44948ba5065e1d0e0b9878d147219bc3a1474782e628e40798a7f0cde003453b8a5b071e283c3c2892912662e943f290ab14961d0e63982b2802f2a040798a7f002e2d9c35b8a2514f61c563338b5c802f19bc00b8b8c82e705cc072455b8cbe3fda1cac3010fa50e2e4ab937e861f19ac33486f10a0a140c4fb8e48845f1c0c55741eb81e61e1c53f41a3821a1ed45ce828d1332414c5b1417381e629fc3c28929174a005c3bb82b30f2e1e6c60d86fd070a28e445782110ab61a4200bc0f314fe1e14494866b002e292c2b18a39061e360a00bc929174a05cc00b866b051e46f43a4911482e7005c1d981eb14f619ac0068a7701e629fc4bd8a8102e60a3c5648929125e249c5d28af116be1e9c9fe8bb90e3a17d472986f502b21bf4386879914f21adc4e882a3198d05ce1ed8017802e359c0b98a7903d629ec54081a3147214ec4e741a381e6))) (q (ReplayFast.packedGroup 6 0xc1418383a1111a09542dc4119829e37a408c414f821a166485d80b50efe42dc0158a6f144628dc17d8981028b007417141198b3242ec089c02b021a02d4537929f1446296405a802b14de1b0400a8a710c2e007403086370fdd0436086801b0cbe10cc08981f3217a3a3a089c58b021a14ec21985691366197c3ca908c821b14ec4b9810d062a162c29d8015022648dc2b3811900d205ec71241198a76044c91b856100de04642c58b2b156d0466089937f0a7648dc440804f0b16159c2b48561021a0c5405a80150f260f8415b8eb1273e4f4c16b868704de0d42089c10d062a162c29d80b5002a2c5c2c080c30a12021407180df08ca2cf44ad84390c62044c2f188d30e321212089cf1b1256179413481e9043504362c5853b016a043405b9241110239ca086c53b12e502d605a86fd0226196c0868e7d08660c546c14113816a005402140b5816a043408980bd0f1e0e2421983150a76223a089c10d0232000c5cf80b5125a02d405e8351021a1e3c3c58145002a044c29e9279029e00444d1831502a631444f984791c76419c848414f811e2c843bc866502a649da08cc119017a02d4449810c823302f43cb893916be046405a810d0b4a36fc03086a31b5228ec4a38a2682332ca408640b5821a42f400a8d51022602d44c8810913fa23645a085750ef202ec131918f2482170493b8dcf122a18bc35340b5821a2ca4086858b0a7602d432d89fb1c9e4fec4db410d80560434089c739267e1f0493f8f33039e45244ca876b0a120984359410d8c2e000c0308b2b14d636a44a58ba51e4a3c4a00acb2b002903c6331828d207e00fc947401586960052057c41b103d005601580150c2e018431b8c1912962e9460d8a370f360e144a88d5f14d602f405780f1075e348450640f1802a185c078815a815f0c348cf814e81071de41f34015821a020c29d86d9002a02bc08981470241044e29d858b136601a40358669085610cc20184010c8a48cc2c0857d178203a489c8e5f020a143430e40af802a14ec36c810d010602bc037856102260464090c3151a56067208cc53b002a02bc0378561021a1c744e38669085e12b41868b7508ba1a2c919908d088e114c2308011020a2c5c2f5874b00c21e941d7894d189e344c3518bef0489044e05b89c70cd212b41bb40af802a14ec36c858b01060a1c05785651b9e08143bc831508064802057c0830a76162c00a80af050e01b40898fbb0ef20c549008acd055a10242f285810afa1f6c090862f0f21044e041853b0b160054057828700da1b641b68119022502be143837b06fe1de418a9201159a102405740158a76162c08680830dca408c1bf8e2700d2414c00a410d81062b54072810d050e0a3410f8779061a0c542c582dd0dfa07a403789b3085610cc20085810afa397c32281a700c2104c1d7879713a6091449f86a3189e19248e241e989c207a216ec6f3155212b44d9806e843f020c56a810d050e03944e38eb117a2087c1be82dd0b16221c2b282731c76424216ec08315aa0434143821f06fa05ec03780e5138e17045fb8d4a843f04340418ad501ca271c1438147016e1584037410d81062b5408681190ef2500c18a4119938e054c1c1410d81062b540868119040b271c05b838282330464086808315aa03943bc830d062a1bec20185650b4a42347a085aa8233043404190530342389c56a8c0b0dea41e43bc8669016e352a086c119021a068627084d30ded0436041811920a6043208cc08315aa03942b3856b0b420c44342410d80de129c0418ad501ca1974086811396521792086c6550ad61684342408381060dd41b989c7021a03940a980b7028e06842aa8e270dee044c25c904d09a615aa089d1a50a0a2c02086c08306ea1b6429e8373138e19ac0d0855509aa044c61291a48107020c29d86d881070b7410280e5021a271c33483710b160f742aa86fb08061024259906d136615a47d88581062e020c30e862f02321e42041c3d707aa020a086c21f0f82087c376810c843f4694072831505ba081459485390b160f7410f4539862a039406f8539018624ac0d283b11d751bb6072819d062a0ecc38e86ed0aaa0e041eb8385210601822e0c0e50ac3162c70842dd8a760c344e386d9214e362c5fb80c3034a0b742aa8561050e0da482245619c921bdc87d90788aab43e481c42dd8de2392483c84d309a215aa102c009028a0f7c10282dd1c9241e425790ce840b14f436c814500120f7c81c85550b9e12dc0ce85390cc62ca429e80090ac2162c1024555801214f436c85d3220e4d240ce8c510cc6017473185c10b162c5c2be937f12be0816102835112b50ec60bd83b08a7303942d28a628a3719ac550449180862a0c5438a85144e1aec661851a87cf19a4373814707010c862128a5485c7018454f42558942126c4f441eba59e390a079c2f5057902c63e88afe81431f7c3f9402f8e1a19745fa80178de63e8c3b1400d8cd6424a001c017014228e456489271582374400b8ac9124e2d7c60c80f314fe07ac53d82550d6e003453b8017014228e4564892716be386c6b98b83103e24a40178003000e3eac2a78538805f003453b801701e629fc0f58a7b04aa1adc32480a114722b244938b5f1c3635cc5c1881f0ff624cc3f28ac1125e2bc4494885d11e225ec01782e313ea1e9c400869b263a) (q (ReplayFast.packedGroup 6 0x192435c93e118fa0c144da4249802a0c340048a89000624fc4a188c91abe055c1c281d914e637546908a651432091622b85970af9076600a8a890e924cba0abc015128a1f9449f88c9061a25e41f581b905d228641a48cb514ca375453987e7017a41a42c68b0e815f00240018b9d039e0a3481b83850dee04c43cd84970abe16f2030c03f0e6600240018061015e1efc2f58157051a302c37a86f7070a1de424b9037026216f444589430f35055e39980af0f7e17ac03080830352069c15f80f120d61aa40e2836b12de29345278a51143e24c4384822d1abe2d6c47d84f713bd03c600a9326815f0184047803f0e6600241ea91b705ae476433484b9099e1d9a030c733173a1efc03080af0022069401f800901e242fc03684cf284903c639987bf1c1e020c01f86f30dee43243bb8c3b0552120c3b340af807e1ccc28184fd0dee1d9c1548b4c80c300543998b9d0f7e0ecc01f81a700c2003470785470b0a03e405787790cd248dc9bf92351b7203ea057c03f0e661bcc25380ae80c31ccc5ce87bf007e06a40d383d91c6a46cc04391331ece1ddc2a39305050a1bcc17b80611e6e1d9a057c4fb169901865ce87bf076600241ec8e352366021c14584b90b2e01ac8e38c5d00c1020e399800901062bac0784083807e055c39986630dea0024476899700da42fc6db403f80121c4404180af007e23b44cb8b0a815f00540418e2702b21bf40d481a70e66002400180af19e62a245488a55152e1e5c1c68649127e24e44a2885f10d621cc3f2829b274a2ac41da8a2f0a5e086c1af8a7322da0e3c13b8684815f020c37e81a90e66005405783b315f61efc2f593bb1986341443f90ab14a902be6798015151202bc52a40f18cc603c2041cd45002a069c54887330352389c3878a8900121bf43cb893f10be25143f2808303b2192454b864715d603c6078821f98720042041c1590012000c296821f04360c344e780830ef9086e00a85350a6e14bc3b9898f2556086a10fc0150a6a14dc2978773131e0e1483c821b9486251c049831f03ee07fc0dc89092279076600a80090006069c37e87971272222449f88c915221c3c71387331caa0be4087875d05f6290c83c81cf0f7e383c0ec828f0dce1ba44d7850f14e6115c44f41d9870204c42df8497161a020c37d41cf973a1ed470941a98e661f1469e41a7834e1f1432e87330e1a1bcc00487630a4241340d493e700220f5c9cc41a9834e1f146cf41a78cba1ccc38686f3034e228410d81d91f46073c399870d034e197437981a900122e743df821f209a4e6210fc7330f7e1c340d3865d0de646cc0d4caeb001a0a340088547173a06a210dc70d0e66197437981a70012086c3df93e7043e0f5c006837506d20dc400881c70a8e360c2598503095216142f0850721b605f210fc73304361efc9f3870d0cba069c480868c84371c34399865d0de6002430c904d1ead08166b7937c83e70e740f4c9791c3234e20ecc00903b2133c27d88db097107662cb876705a60aa417b804b0926125422b904c839f05543b341a98966140c9bf8584834f1c3448c417b802a2a6c54892ab24d5057e6e481c512521ff436e8a2d151e315c520415b808638aa039c6f500e61bca06dc0db0185046633493492321044e08381a9034a174499e80c2821b041c22f8baf266e19a40a940ef8aa2154c06789b8817b45b426e87490fce41e4876406180c249643c28015151202be1fe8a1880c328cc64c832080571e14171401580c2265401580af002a10940868a370ac6307c434887f0232378c72e834f0492288a030c015084a02bc5958001165601840158015084a02bc08980bd146e158c1dd887f03b233a400185430b32075a05ec061002a03ba057c0af017a2cac00a8425285243840308fef005618dc79c414f8012000a057c0bd015d05167808ee4823300ac5958015084a0ed48a54113823202bc08c81450226042c6d14145828a0464057414582322cac00a84250f5626540004119965600540158a6b0b1636fc077806082272cac508802b14d6044c861857082272cac508802b217a29aa057cb2b002a10940158113150a29bc515858b1b7e0184181887d130242ac0574113822604362c58dbf0219044e0158015084a4974511410d80c2005421283030a76162c1e58ee5174a00540af40b583be0aaa057ca15218628fa00ec0330fe5005605a8015003a0d2c0308043015e4ee46d040af821a162c00a801d00860d2c0308113016a051412280af189e2cac60a84911ee2000ca1e85eb1f3d02be08980150696018405a811924f6051454a87250e4e0f0400e86eb021a162c29d80431b92330c434887f12963b948898cd318320c1c2f58b1701f20d14641867d0cf609241f8900512e202ba0a2c113002a0d2c03080b5023249ec086801d008608b41e08cc310d2252c45d4119802a0074021834b1b420182089c113016a007408680150086162c5b4834b277a01842a592d8822704342c580b5217a0d2c24c410d965600ac30b800314d6007400a834b00c2010c7b8401d9656043400e8112821b046408680b50efe439c0158a6f146e2cac1ce84890289007608c810d016a16540a790e7005629bc51b801d0931053e0868617000602d400a90ef005625dc5388a6f144629ac00e806111d6366431b90e305621c148ee894b0ee6) (ReplayFast.packedGroup 6 0x4b820e3c015255506b600a8d2e835300541ab41a7802a28ba0d1c0151511068600a898e830b005454d417d802a0d520abc0150f9104f600a8a64823300545394113802a290a088c0151431043600a8a9681b300545484095802a2a2400482e30f9202542f585ef0006150c06c871d0e6e4a946b68151076617442e59083095e1bbc6eb90872555036600a80090f922a24539809505c617bc00185430bea17cc2f5898f01b224fc49c89451192217c43588730fca043452a92a507760e340888119026217442e58113095e375c0e5806f02b204f440f82cb05360d7a09ec823110a04f405485528233005452a829b06c1044e00a82e314aa0eec2a18baf0ba215242e584af1f5e375c03780e10a26402400883db0505044600a8a55071a002417183bb151217bc1c88a42821b150c089811915c604440868dd70762152418a837c823319ac0068e53051e0c4c253814b07020174893410d95c604446eb83b10a920c5408641138a860c34314918d1bae04442e884af263e41e40864111829604640a9410d975e24542a481130021036600a8a8900120b8c2f780030bd6263c60d88470f36290c190839f061a18a48c68ceb1bae2a44809899d057e04340088d6d02a22fac089409580120b8c60c801514e600241718f39064200fc4c786cd129a252c4a8809511e623244228ba51abe000c60d87970f363484312862314861bf41cf8a19035a1444264918d0fa2279412d87eb116e19bc33c84130cea047c02092a90b2e017c517876d01ba09ac71840c19c360b443fd40b3800a2dda057c5b90b7e06340594083894a16fa030c46d13f100fe1d0856e803b039404281848013020c01f81a9034e1ccc030801d022200342a38157061a002406c817d0342271c5fb8a1514c22a143c281b9077215e449883851abe0ccc19b862b04ca2f32004c1570e6600fc088800d0a8e043c05780090cd24a6c22e40af861a383c3df85eb015d002600a8733007e0444006854703521864004851f09fa15f42c2937f0b5d002639981a9007e04440ab80610012178430c800d0a8e069c0608ca10afe115c28192370882138c0d140c18c3200240d485e100c204440ab8f030e6600fc0068547034e0674060806f01c2068e83c830d23be0ccc1328766818312a4271850f08fe03020d0c11102ae0c34399803f001a151c57581a9034e271c5fb817d030a06842b5843f19b61a1426b828d173a00440e787be834304440d38733007e00342a38157061a271c5fb81a902fa061400e8ce3010603643c1892911e230444d7864700c23c0c57580090f421b340d189990f7e00441d984e5038e134c26c81a1039f143c1ba8576838f1e0c4988d5f124e2b044978af112522e9447880a5061a41e403791df066605640a381f104ca030c3b380f90a220d141188233038e19fc3cd8797073e1c1c02987f3122e1f4c39793a6838f2a0c9c1862a830b221c5b2856882fb2bac006858916a6131c4cc801082af1ccc088810f003a01841238083034e2ddc5d292a3174a1e5c3cd8ba511e2002400187a10d9a0e141ce91c307420e7c4b5921f0e0e1adc02987f3122e055c17c83050066073c4da87bf0cfe39bc707841d146a2d4c51b41578d6e1e0c4938ac1125e2bc4459882f121208c47038b5b09ee1cba088c01d19ca069c0d4808300c20074123884f0f0a24a4493893311e22e9456087e5268e1adc608879702221c245268afb00a60e34181885907d620bc1774111834e020c00e80090006213c3c2892911e22e949a386b7182224c46af87970f361c24383884707421f4445b8111149214bc6be80050372007a088c1a9034e020c00e80090006213c3c2892911e22e949a386b718221e5c383879b07421c243ec880b0fa222dc42386491262357c5e4892f15e20c642a680d9141208140dc8fa7030a17c400f862b08da27e440f40d980c200fc0d481a722e60e3c8b684dd0b59007600a8061048e020c0d481a70012000c5448a91003a4aac5d1887f002a4aac3cd893f10be290c54b8649131e0bec69a883303ee07fc10d8909036e44f200ec015001206a40d38a911512018404187330006007452a8847071a24fc49c8945119221cc3f280d914ca3754539829b076a42ac1af8a1904ee1a148b640d9802a2a2452a8847128a1f9406c838f0819036600a8a55108e24e454b864914e614bc558401d802a018401f81a90e6600240068aeb1e06151c06c85eb0f7e383c00e8a6508ae493428f8957048a16142f0850f038e48dc92084a900de41e40be401d802a1ccc06c85eb010600fc00687bf27a60ecc18c800903522a5c0d38a911512263c0308247000604441d0839f003a29cc2978c870e0e098a00ec0150012000c0d381a900c22a245488733007e00342a380d90bd61efc1d9808327a604441cf83a1070a2a5c35c8e0f061a19244c789af138e2fdc3a48337061e0ccc50c81f104ca1bdc3b383750a22030c6cb80f911ce23cc43584211cde00741a0411182ae1e6a06cc0150e66069c0d4803f0012043c18680af010600343df93d31c1e0ecc2a38319152e2a44544898f00c2091c00182490f361e5c7e7838507421c1c3f9880904d215344d789c717ee1d240ec830f014a286447386f701b206e440c83750c2a0442134c015131e1fcc2728649151229cc29782630162188c4d688e684c7))))) (q (q (q (ReplayFast.packedGroup 6 0x44c0e38d3912f240742fa85f307860334245400f830a04fc088800f05c613ec0d382eb09ee0f0418c854d034606e40d087030e0a25e41d087f31002016c40484d7117a25344a888191abe3e9c022801e87173ae44fd838a85d704fc088811905d6407c08942eb8972036409f811909f6003c0d1811103721dcc37e850704320bac32d868b0826055c62685510a222f72175c13f022213ec0d3800f05c6068c0dc8185034204342848cab1d8a0a9c4a5895112a62e946af87e51ef20fc4175899d1a41142600781ce8a0f12e406c800f03461dcc0c286fd1d72043408c82e303421bf434984130e0a1c0c28344fb801e0b8c09f81110ee612e406c81a3030a068437e87050e0613ec08c901f02260c3c10b810d0d26104c283c551118a2dac4648b5f11ca24fc76889a11d8913ee25c80d90dfa098c27b8429842e303c2148692891b054c061400f85f6044c25c80d9001e085c18383050606098c0a78773030a068437e8c0f0d26104c21481190a0e1542007c4b905f6044c1318307060a0c0c09f814f02220be406c81850dfa069c0d484fb06260434116800f1b0612340f3813d047a0ccc02286c103e20e1412b8c230f35003e0d187030e0a04440dc87730ee2068408c850705420e6400788e5019e186c00f449986660cc459180b4891b14ec2c484391e16266c4d9848d00da12a209fc13f02320be425c80d904c60bec0488112890710ec8ef838b84322bca048c0eb1b0610a404843298a8e15fc4e5838a8073196c194845b007110660a9838282cf0fbc447413f89060b8c3b984b9034606140d086fd0e0a1c0c24c835902ce0bfc1808c1b127e24e44a188c916be357c9168e1b027e3b441e1841882cf055c17182f901b206140898509021a00540e781672106069c1c2896882cf0b8c0e78305045a059c7624509861e196c75c94191872084462683291d1912660ab82e301b2092438e80151eca196c3b18c391d19120e13184b903460bec089814f021606840c2800511fa23942a684990ee61dc417c80d90dfa0d6418283070a0e0e642a880c508261f744cd854526fe151c06181470efa043c0d384fb0626043424187b50b0a0f5422390c50279120e4cd85470a8a4dfc0a7928100de14242f586190c46120c44e45098f7e16141ea873f1875141e38288c51192222449f8f2d154a095441080ae89f743cc15c90a689ef0bec089439b8ab602120b3c773129a252c4648d13174a154c2a88bc50f360fdc4de413f863206843d38e1b17721ea426b84e10e4e12f42f7880110461364069839b027e059c43f44e18f4e1c9c27040b59c92245405a44e19c362ee440f44db834617bc2978e8089b3044c0d087a71772135c39384bd25fa200226bce1b12aa1e9a26ac54d0346044404480f91af1115e062884a8813115c204801082671f4c09944cf99fe044a264c66723fd12fe69081a2897b06dc0d9848a897319bc03b434b8e9a39fc27e830f28322d3210fc21f14761f141a587391a79087e004811306961ce425c85eb0f0a24a45d2925705662bac5ff865b043d12e6089899f06961ce40a78009022625ac31281b90f0a24a45d2800524ae0acc51b865b1b062f9c18a44b58f0624a45d284ac869712d425c42958d7a15e210ac6510e422d42079c2f51cb61d9414a821501e50a5616f829484a7094c1a58bfd0f8d094e3a282530e323c7225ccce5022512d651f80091482044c4b5814f06b212d43818705013228ec3c28929124e24c45d28ac11abe1e6c1d08aa512261f4441084b70ee624244178231067e0efc1f1881f0bda189225bc88d0c8224741838255015d12d66798112896714bc46544af8a5e3f643cd408181022732148c2fd052108ee11d8f58895b002415941c18382109431e42dd8cd20b72003c6bb000d02be3b980ae80e7003403943518c0a0d42255c0691bbd12a62d885e4894b16c42f340198b62006224cc5b10bc112462d884bc891316c425c44838b6212fa001c5cf000511fe2e4800288f3172c001446da456000a0a9c153000505260a4800288d71764001445f8bb6000a0a5c14b000505460a8800288bb12ac00144578c26000a220c603000510fe2ff8002885f17f400144258bae000a20dc5d5000510362e98002881712d400144098c1e000a201c4b700050ff62578002820f041c00143ef8a86000a1f3c53d00050f8601189e285bb14fc16e4007800e0fba1eecb1f27290f562cb840a87731a0c4ea408f811e136a038c25f00e10ebe486811281b7151c06d41db8b36076a1c8c52f0c210e26011889886ef1b24559437589b2297a012c02513890dce01389b886e300944da436d80da4e7a1b4d1b905c50d5e334845c83df19840f743558b1211aa1a8c53b218d0d3e32d88e88697168c8ad431f8cc2448218bc53b110109b61a4826c86271ce48b443118cce2ce2005c00900150c3e32d8c0e85af396417142d388021832165c5cd00050b062e88002856f4dfc56940dba6fe036a155c6630d550a6e1188882802b00547904137802a04da146c0150ed10a2e00a8f22850b005455c4283802a2ac2135c015246909a600a882c84c7005414d4089802a022212dc015123504a600a8128849b00547a84249802a4a92005c015001503d600a80f4823f005408f4245802a093210dc0150581081600a93a483b3005491d41cf802a) (q (ReplayFast.packedGroup 6 0xb8c0128119034204fa099c6fd00b2026c0a78077061a073c0c282e3004a04640d0813304320af475c8277027f043400a86511cd63b148418305060e25344a583a111921ff455285570dc222a43e5849d094504ce15482f11c8502960698b6e8137026c171802502320614021852f00b20d640d086fd039e029400a86d11cfa104c0998aa502733cb41d0893f12f223240b0855682671c9c4aa84e70bf23f0a052c1cf05c61c1429781a10dfa029484187a7021a0e844a6894b1cfa2a94464886b111a190420988210aae02ac12a9010814b0b8c38281a1039e420c3d383a112962a9441084b68137016404c800e812702a42ab40598136044c19083b5004a04640c280770cde158c43f894b014a053c297856310d21c143378387076a0684820822306260434102865104624d6c148885b01a6016404940a585c63074762885f0a15026e03b8321076a098c0128119001e06140d086fd01363ae408680a50ca2069c607848b0d261ddc3bc865f08260e34079814f0f8a0f1c2978139050620cc2f588c510ee1eec3db855706c213cc22b40f3871a0b8c00a8c748137085c0d382110432098c19080250232003c0c286fd014a196c73e809b1f5e0e3444781071ffa0b4c62687c5095e1b3c12440a5876a0434102865110f221ac297894d029e3b14171409b8dfa04fa012c00f0dfa01dc07980250cb63ae41c59419042202141b3402581e601dc00786fd004a0be4131809b0432084486985871e2e221a04dc429035a41e41d383a90bba10ec72b8ad1013500960c2810d01e61bf400780770e061c14012813d034207a4190838d0406303c58882170716122c0f3804f039a0294099822304de0bd41b34133876a19446f1886910da21d4578836106be1b4c13d86a5089611240994203876a04340d382050d8208b44348af510ea474a0f4c10d027a10a40d386c1045a0264086818505c6073c00a8af4839b0ed4118827d06be21dc4358de281e7061437e800f00ee1c0c382866f0342044c0e382fb039a0b8c0a787c501320c841d583b50ac621a40f4809303e23ae408682051bc6069c11880f30406262c037883b02b21fda0f4c3210342216c439836106be04d436b827d1226242414141e3882639f20e6c2fb0e0a19bc0d086fd0782478c999912b183a07c40e6886b1d7204346558add02c2016610188391225009603b8253001f009417184b903c6003c02c86fd03d107ce8b684331f5e14ec2c6916d2112137425491eb02de084406d41e98a7603640f487c70b1a07cc078838b09164dfc922832e83e7163429d897303e60c549bf91891b0507a60d1811121d60c840f481f38a8a156c08981c7180507a608890eb064214ec4b9810f03720c5416f81f3022602141a5838503d10d2e1998337042e06a216fc7410e7e1ecc562801083c7003c01282e300b2078c0898185004a0b8c0a78059001e12e406c870503460464297810d0ca2068437e8775116612bc445886907422a9416f82170d260b962098f7e85bf046429781a1034e08b4300882f077e1fec4ec90dc83c7053c08c8185021a19440f140598972036432d802505c61bf416f8eb906261ce43458e7f05ca13f402c42e582361d9c12e893485bf12e406c802505c61bf411fc30f0cb63ae418987390d16084411f8e7f069635943b3805988fa3a32012c4b901b21bf416f802502260b9402c82111d710b9625c82df004a044c37e80d905ca3ebc09fc65b1e861a2a02cc4b905be3e3c06c402585be12e406c865b030a003c09f82e500b20c84012852d125a06720fcc2c108f2134c25d4197862a004492f90190831009606c865b034600942f7892d07de0672012c1190346136c46288e3108207e44a6894b1d9620cc44686590daa03640d3865b0232068c64a85b902220fbc0cb892d027a135c91685511e0e154c3118471004a0e242378d6a83f3136c42088e3118a03640d3865b023206843d287a90e3a1b3c7b28be70d5a04f426b8223245a3dfc311846f03f1136e5af882b0d9e1e9202cc2e500b1135e06c86fd09823eca1e4cb1902210bce11191e285cb1bf425c82df001e036418781130cb61a340f8912a85bf04fc3d0800f097203640d1818503421bf400a84d709b613ec0ab87050e060b9415f82f30eda0b7c288838523ba1e6c2f98943097a35a2172c7a1002a14240ab83c905ea0a4c17283850a0d142624580d885cb1e841728507839e420a172c1c7061a390a16fc76d07921d9417282df06fe0dec0a5877918de200a27dc0150f42092226dc185021a136c08c44d7802a043400781a70f42073c39a448b8cc22f7a1c5c65f1ac10c8e32d943485d70f0c3fd413f830a1c0c38284b901b2153400781a10dfa04fc088838b0226071c60d893f1272217c5af8ad9034e0bac086865b13f63ae4401868b03e2082c0ac8433064602947aa87f285d70bac762438b8f8e04f43d08157030a2c441c581a7021a005436081cf1bb904fe3d08157030a1c0c38284b901b2153400781a303421bf40dc813f06320e2c086801509160e141d0824900b622f427d84d70852069a27dc30d030a04f400f843917ea3c74471899b0cbe02d45af90e302a5135e38287030fe6202402286c11f4e206c40a8af116be2e1a245c7a102ae0e2c08681a303720bac655438b93fa0c3c1c542eb8f42073a09fc1b90342) (ReplayFast.packedGroup 6 0xe8c6e345a188a2168215ac7c50e7200242d485290b8e1dac3b1860b056a31a431d45a18b423a5a2d2c7310b8a0e1c19745a1993229144b5818102161e144948927000a2b042c9842f07de165425c80f91d91166600289288b2b10bc1f7857e8b17010c4b64543a36a01c44d1889a830306040a7821f001202642a181190222003c19080d1072618ca2a1c451030113a63618a5888a3326410f418183020dde08c8113203e04420c0cc990301019e20180668303187c51e8a45146e1e14494892f124e23c45b58ba511462b0415986630e6242c451a86c3211e0ddc1c38be711da151c111819d030228ca1bbca3508461b0c5038695143a150c1bb900b09d222d444a84510a621f8a127c42f049d15de3f98e6f0fa5086e1ce821a8aeb343c51b449f8e4a127c5ec92ef0db513b65298a1f09da29422b8c5350a6e1f3c4338255083a16f22b7c84504ad107e20f85588acf10cc4be456187de1024205455f8a7620a43be455588060b02205c40b08f20544008454990ca0b022a2c3ef08fe11e44af91fa8a87281c50e8f491469126635e8a58830717c40c18624887f01c43bb88c0856f19a422382b6883b17b421f411d861a06a424c40838a5e2dac2a8841d0aa62cd427e888d11660c0c2908825115a0474041403b8bde14bc4948927126216ec5b5888d16be24846af803b0aa216e41688f9107f222aa29fc73122d1149e2f985f50a4d14863b98975006513866d48a6a89ab214c1f844bf950a2d1c65642458a5e0b8c2f781a1039e1ea4592894d1296254446489ad111a357c2a988251f0e2b1c08e4063822604643b9852d05c603640d181a1039e13543d4894d12a2254c47988c910be357c3f2852100c612fc0888071027a09147488681100207dc44144d5839e046429987730a5a036417181a30bd617cc2fa84d5021601c412284e103ee1a044778b5f158221bc28d44e18a6614c40d0888504b6203c27080ff129a21ac3a944d582321354044881501f22b04657453d9172007a29cc64b0c5602c43808cb10cf9001e2998531125e2bc449488f1100207ec44a8883163a001a293c07d097a21641f845219d8648b21abc3570021146e0e787a68a272d7c560850f185e2ee47ad8d7328820cfc3ff82310d361a6434b883107b9143e5af8ac11eb617ea286c7851f8224a44938b5f23da30bc297939725e9142683e8a3c8883054422084788a0f17dc27785b88a0b0fbc217857c87e30fc47ba83ec849f0fbc12744ff88b64eac71b847689fb14bc73444fb87de11fa279c0330ffd04ce0838132872b21a438e8875223d0bfe17f839489c7152c3d341b783ee24243ea8857101642940db8fe889b701943eb44d7a16228fa264c07d1ce912ee54186c314b912e62be857f08c213249bf4473a2861612238c47308e2378225bc3fd0006104620881510e6d12ae2b58cdb0005117629d85870c0e1172251ccdb21221be20bbc42f07ce34dc23f416d87ce05dc0b6847d0ad512760e8837089231adc549447d80063abc23c446f905215ea1ebc3d7003102360338491011a1414492445781d6115a232cb2d00dd118e4e38bf7066d11762bf8ccf0af9115e21a8ace81af02ac06b444b93be10fe2f8881e877b0ef457e443791b2458c3a788de863f162429d8f1b08720c5c57b831b063e003c4ee8bfd0cbe3c74242923700de15fc29284590bd6099c9ee87670e3a1ec46a082e28817102c23f44318ef219ac334890e88330ff437c441182960f44729815287a3100c33486f286a70f44395823306a50b4e1f782d2878f404c5568420870f199c64942df88c60b7a1b7ce070d3e1a7411989c08553164c006903f0a8e0aa21b0c5930551082e10582390a350cbe2c98e370a8e07a450042f9a466275c0088107088211fa101c40b0956275c10142f18c42387a16fc4ff1b890b4e72982cb0cd22802165c6f3094e0ff403742a99c6e2bb2096c12d02050a6e3a793d480bf012c02f42918cb630e2144c06f029611e2101c025020e07be205843f08fd03a659780e906cd07a62c9854083cb0ff423f41df8296000a09fc40d07ce2372099c15308f1026e1698e7c80ef01b403484a480cf006c33284610a8e104202cc4651766156c2b482192119009620d842500dd003e007809b029e061417180250232044c17d81a10e0a1c0c0e38c1d23c64ccc42f8ecb00ce034c4d8400f8136053c0e7818505c601640128119001e068437e830d00ee04fc20d842520f201bc10c8eb9066e043400a80c5210604cc1d08773154a0a6c65f413f8dfa003c02c809b00ee053c18681cf030a0b8c0128119034204fc296842f111e11e423f810d1d8a252c5d28f2d154a220c0e588db02a504fe37e800f00b2026c03b830d03ca04fc0628337115e08640ef80b483cb1bf40078059013601dc0a781cf05c600941c2907903ca07a473e8015210507a621b84d1086207a47e2815283d30c340a7838300060b2c3bb8107177608448df41e5a0f2149c0a782e304ee0dbc0f484d100060b2c3bb8107088210fc10881e5051107a60c28e7d09c6043400a84970ca24a2c762413f8dfa003c02c809b00ee0c340a78133027e0dec23a8381234a07bc0efc14b02a601bc22e85270862138a09fc1330dfa016404d8077061a09dc09f8eb91cfa077c05a81cd829605867df8152827f026c0a781cf030a))) (q (ReplayFast.packedGroup 6 0xa5c172879901ea280c49f8939053220cc439922302ba4dba172c39305fa1c241698e1f127240745fc887302ba48f214bc11306420e4c0d0829705a61e6407a8a03127e031c0ff88f307710b4e3848b36852f0e4c17e80cd2039057e1f3840d08fd029614b823b014a057c152cc99147d057e0af80a50d6e1e0c49488f1174a304495786b70f06249c5af892f15e224a45d288f10c920b4c51d822b1c360a92169c6b71b250b463838aae854711ac38784b682bf057c10f80090b15057e0af80a505461adc3c1892911e22e9460892af048e0afe35b8783124e2d7c4978af1213224a4986864911e22e9411589330fca0abc4b883c5261e0cac1f842af8d6e0a9628a877a85472ddc0528d55147d08ae3848799054619f20e0c71d1611057e0af80a51aae07120afc15f014a41ac010896b148a487c51f8a1d0f0624a4497892711e24c345788b5f13de4c042c381c1044e10340bb42278f06249c5af835d0a2a20020e0ca450f0624bc578892716be20dc9808a1d125223c44f78ac112d603ec60c930f038217e4482415f814a057c0218dc9038a315c49490a31459057e02180a520d6291451f8a41143a41443c188fb1b2a057c49489270456089c4788ba50ffa2d7c88489370f322c243d3835b0985029611d80a4848b181c46c423b991a12b211acac116be2e4a069c58701a506061e18eac82cb0f0428541558dfa010c081c66301ff1cc427a40638cc61cc437a852900c61d9c0aa8f92817715ec46c845b168202ec11d8408814b1e146ab80a481a715043988db70b8a0e1c8a18e37201215fa068c59b0a52310c18880d309fd032e7ad89552612139a052ca45147a02942a580cb0d8628d407f8cf2819728f44b587831252249c9878ba516be3f3c60c87a717720342052c0cb048e28f401080a50d8628d40818c29148a2c6c60c4103947a1b0c51a80ffa162010a052c54b148a25ac34a8783014a24a44938ba516be2b047e78c190f4e014c29d85870bd620fc2bf80f9068a0d0416781d50469034e5a090091345032e51e8a1d1f2e249c5af8929174a1b14522896b0196152c7e78c190f4e2ee498780d18bd62abc38e802107ce2b045af86950dfa010c37f87070cc62004488872d057e3fe474f82cb08be102a065ca3d143a3e5c4938b5f12522e9447886c5148a25ac34a80210a9603ec7e780a51eb614ec1a88bb9261e150c1b08a35057e26143fd864b08422002052c783124e2d7c51d8e1b1262357c4948ba50bde380c5cb8ca90af20b4426483e317a5018e294876280430084052811302320254007824d00c6248c0a74063814a00840898c1b12722d7c04a82e300c6005428d4063814a00840898119183624fc4648095049a061400780cb023e018c2a840cb8232306c49f88c9177a044404a824d01b2068c038824507dd029674b82970042029464c821f12d628ec5228a350f0a33cc36184231afa24a449389310b761c2438385790ee62dac5af8ac11abe156476881650fa23fe440f40a580421e144948ba51836087c4b58a3b147a291467987850b76010c3848929125e249c4988ba515e22d7c6af879b1da20e844e884d68043008406c81030232044c052813d023e0bec08686b90c9206849f080cb01a207dc06981ff0549034e1d28b6c81a33aa458e40cb83424f8429885330d72321c06880d30e121c1c3e88389101e153c1188869213e0cfc0c780fe814b008406c81030232044c0c0800905f6003c0a7852f0a52043432480a5055e034406581110d7616a40d3804b05ca1252157c2fb029e14bc8f040cb829e14bc086864901962b844d24181855e008408180d90232060408686490232044c169852f05c6187c60d893f1272073c4358b5f07a620bc4f042d3822620ac49c885b038e1e6433b831c855f008427b4181821a036427b8180854b14cc44183731002156447a93028303044c0c08649265a044c10d81a1038e37e429985310fe61f4c0fb8bf884370e94069901c83031c241d181ff140502961d280a480430084536810314de27c451b818114ea002410d41818d6e25dc3c08929125e249c5d28af116be2b047d68837174e3f9c4e8402188a20082067c14b1c4e104201bc3ef085e163c294863d25f611e2010cc990206187c4b58a3d148a487c2848a3f004228d4211878103020abc494892f124e1bf438388f1174a2bc45af8ac12602033c0858593000a10bc01b82470a963cb44f0849d07a500de085892f15e228741d79265006e111c38e8a330b0600341e8937e819f28fc51a8509243e1e044978af11f6e249c5608b5f12522dac51e8423055e33e4152896b140e35f43b9900f13a2033c7674021947a29140818509147e25ac3c183531252249c5d2930d16be2b04010818103821e6c3cb82a71e5a0d7440041c18b1e14a4522861f085e07042a58e270f4e278438e83d305a63a7a010c1030a12487c3c1892f15e228fc4938b5f106e24c45e48a3d12524c345d2846712d6281c07d824718323f3c7968021030e274225cc5990f0112765ac9109054a12720c0c5091711040e2d08119022606042a1811f05f6164c25c81a70206169401e824d119a165225cc543027a164c08980d90b5614b43b7852f1a2210bc1c984b9064116ae36385ab03fa2dc42d7864f0c9a16b22d7cae11d4916b61c487071d6a39a22d5c1fd0e12) (q (ReplayFast.packedGroup 6 0x10bc12789e70022054422082c1084a00944b28b0283af0fbc206858727f615920cec3ef0b262e84090c03d0b2901d60ce81c7021a0b8c08980750002187c0108121030a003c00a86511576330c4a0887f1296242c43087a70f4a1b6c1e181d6833b1d8464c80750002008409090510ea1048638680cf0cba10bc1f7847905821094012840305960a1c18a871d03d61eb41c1407582420b8c522807514ad048609080010c3e0674089810d023206ec19041d789e220120ddc563129621fc1c982fd04363ba41dd8abd10c20fb45dc872b037506769288c99147e0004519861f1d3e1e141dd8927102e2d7c1e689e082cb29441bc8a1e82430004010816505c6071c0ce8121001e00546388798833b0084089832105fa158c895894b03e22af45c5801482cb0004010825302ca2a645228a67073a0a520b2c001004233943c2892716be10341f38c1912e617ac8b384790ace04ca092c6bf0d7a2882090c40d07ce110432e870d0e6e0f440ce40ab881a161c2178544800302ac171811300021a54010866f183624fc4a2885f0fca0592055c0ab0ec208a43b080010f0a0484010892716be055c32d8c3907de04940478c3519321c7427141218ec2055c00087850042196c4988d5f124e2d7c4948ba51872279c008817f18421e5c3cd8ed10dfa0a9c64c89c90442290203ecaa50f2d0006000807d01eb0b8c04a80c1801e00540e792d880fb1d8403e80ab993228ea03ec00100fa1e144988d5f124e2d7c4948ba516d600843378cf312ba16ec3cd8ed1054e355c51f8f2d1ae627243fd89e5100e132c7bc85510ab206e49b5407d851628da000c0210002044c171810d00fa16440d3407d83460b8c03e832102ae0b8c18f80ab001e005455d893916be146a055c70d1eae0e2c21d81d680fb158c4a580c0800302ac0008a99148a01f45184001815600045428a3b144e01f66ab8378800302ac00081f700421e1429d8157124e2d7c090807d124e2d7c4948ba5177e306461091a924e207f407a8a3e83fb24a45d283b7124e2d7c4978af10ca21c7c76286bd0d3a152c8d78e1f1d6e0b34453407d8a7610e42c4831700fa26cc7c28c46824300bc38e87a50f4e17ac2f783b3019e155409041f7a4a229441388a1e8363117c037417b83621e5a07ace1f152a3adc1db80f5100102ae0ab802102f6326451a8a45147628fc5e78929124e2e945af9253015632b47ab8a40815705ec21d843303ae14ec0fb86fd17fa3dc405541f782f610ec21981d70a760a7417a806f045202aa0ebc3150a76197438680171006122c39b814701c62a9a0bdc4390b1215cc18d8bfd090a3c74037845904ce4f72055c14b08be11f2052c45f08d601ba03ec53b0b1a14044d9944480430294055807d004202641904021814a02ac089807d0042158c4348cdd01f22e42056c7c508b902ae05580a500fa044c01082e305f605ec60e800f049a20cc55d852d174a161c0eb40ab814a043405582e30226036417d81cf23c644ac34b867712761e9a055c0a5038e0b8c08980d9034202b434a81cf128e0bec8f19333183a44ac479886b03ee02ac0bd800f030a093433d90a326c621fc1fd84da836f1d5c31e418b8cd21222056c0a5021a036408981c700fa008417181a1039e251c17d835323c64ccc4f6912b046202b40ff818b0a6a24243e5885705de40b443f8ba50f32387c38388008317161c206848680fb02940d1807d029e044c06c81a100421534004800f049a0bec1598e55128a14dc29a87e5038e406c5fc81fd03fe06da03ec0a50226353c01080a501b20b8c0ab807d03160b8c0d18e1b02ae071c089827f157624fc4a2885f10d61f9460c85f3039e133c28d82fb015638fc437427f8dfa003c110d0b101ad062e0e381a3022606842a6810d0d76062c4a6894b12a6217c5d287e51f5a404c70f879904421f6433b885510160c7419290a506023cea0c5c1a31c3604345c186bb0d7219240e381130a9a03040c58abb127e23cc1428185002a438c7628b07160a0f0c213881f0d0221340ff81f704fd0a1608981a301820c8429d81a7183217ac2f782a3019e11e4160845f0806389c03783151f760bd41d98d8d0ec9062e33b818a80fb055c05281c705c6068c089807d050a252c14b4285974a0a140bd8184852f02940d1815700fa0b8c08980d9004205ec0078185049a2aec5bc89450fca30642f588d9027a0f1c0e784d882f70bcc47640d78e62198c00b40c19c360bf42b18abd077634b4434887f09f23d344dd80ab10dd01f605281c705c6044c06c80210a9a043403e83590182003c0c2801502f62aec5018b79160e2c1449f893903ee344c5af909909863812060c1c7022606842a680c1129a252c4a9885f10d62e943f28fad2026387c3ec880b039e133c71f80d6818314ec1718b831c3603047dc8abb140624fc4a281ff1a261f9484c87fb10a60bbc0e7902c81830b8c0d087090e0e03042f585ef0546033c23c82c108be100c60d806f062a24fc4a28fbb1a261f941d99099128e149a060c7070e121bf470d8b83219a1e9406084bd103e1c74400822105e2251428887e505a908867d690131c3e1f4203ec113064201f438f822082bb255498487fa81eb386c3f887a50f4e17cc175407d8c92044c0d0832105fa158c1c988fd129620dc84c83cf0ffe01f440f880910a2) (ReplayFast.packedGroup 6 0xb1440240c788d63e5205fca5112de295c15f8a4e814f0c6400040878836197438983fd04060be2010c3ef085e0094010828880f72fa403d4077850e009203ac44103de0042024c53b081a2374055402187de0792000c02100ea196c00087390012021c0078185043e0bec0a788c11872012403b8099114a044c4ed81a5172101de088813d038e06840d180771576406c0dc86590cae251406680c717f209443e587e50a2e32c44004049804201d432d8c3900021ce473f803d00922e4445280bf13b50126085802100ea00041898223010e071c004800f030a087c17d81a1029e2aec80d893f10d6012482083430232063c0538f090e163b2c4ff880e80eb0004010814f043e021c00482fb001e0614086865100ea01dc04c80df022501de08881c70342068c3cb84af203606e44a18945023203140668bf912f2357c3f2831707e632c409e82c31b2e189428b832680eb000404381c70012003c0c2821f05f6053c03b809900e901de0008009010e06140868651038e003c10f82fb029e0084257901b0232031429d858d169e15a421d8433095201a475f816f00ee01d2071c7c50e72101437187b680f314a403c81f90336440206fc0ad0001012601080010e7239fc01e8be70cb6230429d858d0092022c14d8c6b25ba037c0ec40b98b120c5c21c857302f2125429284a8814719442578271144502365fe8e2f00dd021e228800080ef0c544b98e2480eb1e7449c88731282242c19081a1021a194455f8283026e14dc29a89670f9e09f41b285b70dbd017e022817a8003008402f800100ee02e405f807501f6021c010800100be01dc05c80bf00ea326407d40758042000402f8077017202fc03a8376810f044480f811880eb0084000805f00ea01dc05c80bf0c12038c027811b02fa260c32d87851252249c5d2885d16be021c37e870d17fa1c5c0de80f70e3a1d5405182750d12023207bc1430f0a249c560854717ce1ab418a90090186088c0d580c5076641042ba4087809e05f44c18547024e1c7439880a308c2021c2c28865064637b4618837e8147151c18a9009029a030c06280f702e23b1c05181aa824f196c5f386ad070e0c540a682b92012030c07b806b087a39f208dc0210002017c03a8077017202fc08d8113822607dc190411ba73a196c3c2892716be2b046d986ad04463f0474f833e81c714a42c7845b08ee450205fc6090116196c2a18593037e0414197858322ee025c02881dd024e45a48568179036e18fa05cc0210522196c4d180112222497c7b28be713ce3594010865b01721c5c21e8e8e8173008404dc09b0ecd01de32d853b0b0e150403b86090afe066480480b903c21df205cc65b1d72075c84b40778522497c7c7829124be268c2c385410a76196c05c80bf06ce3f342bf862d0235017e03a80010042017c08982e3038e01dc32e810d01c6054408c40e38b0e164424381a70bba177c4014077821a06840c2800f002a194455d89411272242c5af8fa1157e1b6c7ad8e051d8a0b2425087ff05fe241a02fc0750002008402f8077153229141ce81fd0a52094c53a852f0af2357435f8a1b046228c203bc07500ee038c64c896b147e28d451b86bd0f0a45742bc8927073e2d7c10d40e380ee06ec00080210a76161c0ff8a3f146a152c35e8783124e2d7c76287a714821c7432e870d001a129c07141ff8002161c01080770782307417d933310d644ac1a080c503e203e47b9918903ad01de15280010042094c294805f037601d40ff825500ee03ea12aca370a5e25ac3378231140e1e148d58929124e2dac5d28b5f0aa21e6c3cb8cad10c508861cf89e483ff0004010825300be06ec03a839d04aa01dc73c852f0af235740ff40778b1e094c2948609011606fc0828fff0c7a160c03b83b1044211d4240893d1eae1a3c330829284ab094c29482311b2605441ce8a0d23c60f0434b8b150f4d08c62c78609037e0414025863d00ee088629192d3024d017e02f876083fb0a54533405f837601d402f8c9912d628fc51a86bd0f0624a44938ba516be35cc0fe8a370f3645741cf822683fb1e0c4938b5f000200840fe93bd09c507f62c3853b0e1a1cdc0fe800d01c70d9c59782dd01c5086e6b9822683fb197439b84a680bf06ec1ac8075000200841298c9912d628fc51b852f00be287435f83790af22abc4948927073e0e845b5888d16be35cc7c88f5b044e207c26584c5104610b202fc075000200841298c99146e14bc51f896b03fa4ef4520805f140e46ac3c28929124e2e945af87971ae60d74552405f8ca201d4000802104a628dc297896b0a5221ec02f854b088e104c6568e6b210620f496c894d060e0c141cf89130fa609541ff41ff8d7e28120fec58f0a5219743868b8b0e6e44c437987670022140c133849283f318242c786428377000430f802119ca044c171810d06420bf42b1839310fe252c1d581bb07762af408c89bb22560fac00a80c503e20ba43868367057a09dc7c041f7879204620ebc5df1625067652886bd148d054629789ec80eb0004010807501020544171819d0222000408983210ac621a40eb85871dd204620ebd2eb0b290676010800100ea065e32d819c82a3008403a800119ca020632d842f07de30e40eb892d0102054422081f9084a1cc438682ca8103196c040819683af075c32d8c3907de)))) (q (q (ReplayFast.packedGroup 6 0x1e409d87310cc60fbc0bd844500ce2b7a0bdc00102f6004a0bec15702aa1e5a09dc13b0025048e1ed80010e62198c1f782ab17ce279c1c391431f5e1024804846d0afe06ac0618479024618d40e4417b8cc60f4456f417986060f2c7fc83d3130904ee00083ef0e62198c4e78be712c1028e22d83110a8e45aa03ccd450002004c09d898d00f2018c0bc81a90f0a24a405190771f1d028e5d280431a06028a0bcc0130a8601e20bac0010cb650620b8c78512522dac5d28551268905260a4847c8277351409d413f800214a42d4826d0692012c9ae849509be1c6a09dc00100260c3c09d9400817f000429485a90692012c43d91810496115405f80dd0e7504ee03c8529002625fc17a87310cc61bd44cb88ec815714a44fe81270ece1c740554127800203ac294859b18863ebc9e590d305ee31ac09340bf934644bc00840ab955e4b6416b40a38002294c50f8a4f0d8a2ba203cc001002601e40048cf30dfa08fc021409383520d3a03cc01308b642c4a00865b1eca1ac438e82230f0a249c5af8ac1185e3fac52b405d8002196c6f8941900de116c358807101ce0ae46858ae480b3000421c80eb0b463dac2b680e515a201744574017860639941a080fd0f99004e00080170126028c02c8079024a06743e28607272204fc7e28b7f002501e600b80ab00f2028e02c80a31e3e0672051c017001202ac02c8093029e054405f80a3264902fe0a8878512522dac5d293710f2e1bf405f40ab80b2024c00b8009029e1e144948ba5268e1e5c37e80ab108e0672055c00104da1f1c051c6bf143e28b41c683030145016600080ab0126005c09d87c50c0e01e40b8853b0b0e35fc4f5939117fa0164597417182e2005c055813b00f200243548787125222345d28b6b002e053c5048a47143e2924796852f0aa645743cd8aaf09da154406482a707c207540e8913a82e3000400b80ab027601e430387c5012600240a793910f0e24a409f8fc500261bf46ce817114a1004e00085470c0e303c716865f0f761614009900907b105c63c38929111a2e945b58a53148e292479686510a5e154c8ae879b005a2abc3208551054e0f8209fc0010a76161c6bf89eb17fa38b209dc0ab0126005c0048783125224c45d28bc9268e04ec40e8017029e1e0c4948ba5268e1aa43c189311abe24bc5788929174a294c5268a470f2e3d4c11787050f360854163844a82771e0c4988bc912522e945b58009029e05443cb881d0dfa044c05f88470f0624a45d28797125e2bc45298a4d143e3cb4682822f0e0a461c3e8841c817f00040a78b4b082602fc78a921b14d502fe78a8a48815704ec09f810b002e053c05586a9017d059683a8000827f0004049801704da04ec12985a90a521f140a786071e0a312c1ba8175094904ee0498001002e053c3c18929174a042c0f98847017d044e25c8a0c80bf08548c3805e817f25bc05f40798c0e1f1403c40bf89722922055c0010b3e1f14303916d1afe4e445d94093802e00240218b8901261adc8608a508127430452740178002005c05f80931532295c1c68fc106062b0c5188b95153a19442578a751622286c8758a8b04a607f2049d3251f82005c055809302263c443c1817126a5044e1c686cd06061e6c28989388127000405f80170156024c5ca8a530ca21432055cf1f017e02ac97a8b8502a20672055c00112de3f0400b80bf0cba1c345ca8bf502ca287c0928a47124e2b0c3cf855d16be1dc43b98305060e0f743958f5b1381024e00b896f1492059450f852f1252249c5df86bf0af22abc5b58b5f073e0e847c88f5b1ae6089c3fa85a70996209c049813a802f000405f80ab002e2a644c98a5714ea3f041818ac314622e5454e87850ca20c0c1c68929124e4c3c5d28875123a2b04681835f0a62399455281d31351005e09f80170c3e044c5a1413f82f605e409f817b817e36ac000870d0cba0f447d7877d0a3a041a0bccb4302e32d7c5608c2f0d2e378c97a413f802e187c3c1892f124e2bc45af920f241619446708ec5106e064a00bd28d01564c941f780170d7e04fc78f8a1e827f055c05f87851252249c5d28b5f0f2e30bc37e8170802f02fc0ab93251f821e0c4948927174a2d7c3cb8c2f1d8a1bf438e813f0af2379c32e801682e3000438e8b95181e2d2c97a87630cbe465c11a413f817e055c9928783124e2d7c617871d12522e943cb86fd1f823b1409f85791bce057e32e84f4827f000499280bf172a204c3c18929174a1e5c4988bc9124e2d7c4978af1103a1aa45298d731e5a247a055c001017e0f9c0af813f081a4924055415f800202fc0af8a9914ae2a2c7e0830324362b0c50d8b111461057e05f8fc102be054400093250d7a26fc81d8b4882bf3f040ab80bf0f06249c5af87a70e3a00bc35492f482a300044ee81e7062d04960928a610d9228aa09bc001099a01ba063c00108720c5c0638dc315dd046e00083e7081a057c20183fd17ee435205fc0bf1532295c08d8a92817f213c05f898714a2484c1c68785131238ac4938933261e0b4c5af87e512060faa093c0010b36131a05fc0bf02371adc35440bf9f8229444b786b7017e1e0c994879f125224bc493930f15e22d7c80a877a822729441e5830316be2b040cf8ff917720f4c40240fb884a389a07bc00104260824869846481bf124454c40cd89f2) (q (ReplayFast.packedGroup 6 0xf047ea87b90689011e2bc82a702163d6c1d082d30ef61fac1e08a2b130a011c77187a680c70004015807f007e16a40758199000203ac015803f0a5216a4008830d024e310c0d990d30bba43fc8ef80630ece1db41068043134618e431780ab029a04041d981aa8367000407585a9061a115c32a907923be4c1417041998002004418681c512522e947b990d30bbe177415983a7050e0dec72184750702469496b8019091101fe000803f00221e144948aab019e000c20d802500ef41e41438e48808315e41598385019e0104001c001061a000a034c6fd00c6010a001c0cf0336000a020c0771c9100fe015810b02ae01a41f4804100fe2abc0bc86fd008600fc53a407f800200ac034815700220c3464b8385215e4c141bd8e431ff646949304041805601a41f481990f0224a4497893111e22dac5d287e11abe010406b81b300fd01060858a93008228c20ccc001002200ac03483e901d61e044948ba522e6000422f846b056601bc067836c80d300ac085801103322a4c16b8a3106d224a4497893111e22dac5d287e11abe010403480a080832a2c168899314ea1e5c7e785791e5a0b4c40087eb116e010433c81f511061f8a0ccc1570056071c0e48199021641ac0e28929124e23c45af8c11097213820e8c3a10ef5072605d8011038a24a45d28069800203ac5a7916d086a0acc83c84a923be01a40b78d0d0439071e0ab802b01ae06660aa8cf281af41ac2e180bf8022066c0ce40a1800203ac1f385a326ca15a422f846b085601bc8ef820d02a60db2015c0010142042c008830d0056015405f80d713262a4c5338a750d8612e206bc00100220c3402a810b01ae067c096c52f0f0a323c49480230009035e0008011061a01543c0892716be035c1e08c190f4e17ac38e8593025902fe0008011061a00ac02a80a1021602fc0cc8993037f12e453a40bf800214a42d4804b092a104c05f8011061a01540bd8b7b1e2906660008011061a015405f80d782161e04494892f124e23c45d28af116be30440028a6d14de3d6c7e782ae80570004050834902160044186802b01ae2a4c53386c30af205e41c28fcb14e9035e01580a10332035c25d819f007633ca06bc02b014206640ab810b155e2e240bc86fd007f035c01f419980020d24008830d1a863f2a015c0010142042c1c78199132629d42cc802a833306640de825f037506f61148a8283771adc1148a848333042c0cc81798a5e05e2050c0a1002201d42e1419f89d229b203ac001061a3c0c067819b004a000e083800300ea0ff415d415b885e13ea050c10b033e056c0db84b11526299c01586c31252485c2bc800b074202820dbc5c30367055c008819b033a101c3c28d5301ad066e00080cf033506760008781124e2d7c00880cf061a041c4ac8e49122a2edc1d98bbb07be1e9c16081a50e3a06720adc0010692004418680571f960e1483c82a302b500fe2038781125223c4608892716be24bc5788ba514da296453589f114de3f3c8098fb71c3642644e8899d007d067e00080110216119c1c7819f13262a4c53a8a8b005624a4493893116d62e945608d5f0f2e3cb47e7879b05661c1c16987f3070a033c40788b70a422edc00f8fbd076606cc2998ea2833f055c2e1819780020044067819b00020044067830d020e065c7248915176e2eec1ef82c1034a1bbc0cec6f108061ba40b882ca83370a3c686866b20f21c3c20c419980020e3c123897714da0afc12f8a6e832f0004008838520f2149400880cf0e1e0ff43b182c10e3a17ac8ee4193884623c41168649176a2d6c016844903f5063e0008107061a2f9c01e80dd0919061e1cd800082f729bc35b8a6c82f31f8c01384b8827f14ec2c38b2e825b04b41c38546817f00049b980bf1c4e04fa070c00117ce0e1c7d780dd01c2471c8e740e182f21dac3b182f501c21c6a0bcc2df0a5505c63af8000807b041401e937f1346270a050c0a711e230445d28b6b15322a4c2588a750c9208ac0168559260602820a0c2c108fe05bc728413b808a061c77189e0821300042cd852918863ebc23780d10a86042413540bb8a7601c2049c00107ce15ec03880bb012500ee29785ef0f0a234401d408399e6004e00086fd061e08fc3e2889080231e144948ba50f2e0004009801101061bf41878e7d082605c4296900d111d034e0ab8f4b15e5020e67980010026004437e8eb9071608447bd407980020fbc21781671fc2065c7d7858508061522033ca590d92288a032ca310d92299a029c1750bd2265c29f4011a802019c03c801107d21e0c4948ba500a6211c5238a491af6293a008c0530026002403386630d9a002c4f38fc1187200440bf87851252249c5d28b5f158205e45dc852f0f2e05c48f386710105014e009800900ce1b3403c86950a763f0406983e90f0624a44938933174a21d45af8ac10fca04ec2c381411326295c5498a311a060e34384805306063994428835f00ca08941404141985e30645dc8f5b0bd613242bf82cf01f20d1209dc0090f0624a45d28fc10d9a4a543c1892716be2e5c09d40d3800214ec00487310cc6034c61c88ed070e2f9c0ab93f51f5e0214130825d066903860008e270e62198c4f38c39070e2f9c82d80110a8e03840a0417980261a5453a8179149104ee3c1892716be2b04009869502f22932033c0010026) (ReplayFast.packedGroup 6 0x20ead00d00010216042800081bb037400041d39f5e00020e8c9eb0001029e0538fa6839b2c9c00041c99f8a00020e3ce49000106fe1878000836708dc00041ad814e0dc2014c029000106ae87f800083330db40004193854200020c8d41b000105e69b9800082d32ba400041659e0600020b1d2b700010586924800082bf477c000414d835a00020a5d1850001051e8b68000813b02740004143a0f20002093d07b0001041e5db800081db03b400040eb81d60002080c331000103a6053820081cf0cdc00040db8666000206ac3350001030e186800081670e9c00040ab8752000204dc32d0001021e10c800080ef084400040658426000202cc21700010146104800080830d24000403d8002000c0a7801100560c3404880090076042c55787830af224bc49882a715e2357c0bc8977144629ac8d68a71074208bc3e88a6f230e346c390844a8073010c1b5402b8476000e0008011061a00ac01d810b007200f44c980650082000c25c806914e9000e0008041007a00e4015801100c6014454c81751f8a000a028c00100820044186802b007600e401e80650f06249c560892f15e2299c5188993045a164c2178051153a461c10a9299088e11242c180f9068a0d0c1df84f280a3000404380cf00ee0082020c00100220c34015803b007200f4032878312522e94020865b02ea36f40694041800200e401e8011061a00ac01d80650f0624a44c9810b008200140f98a748083000401e8993153200e45338011061a00ac01d80650f0628c41168a8b1262357c4938ac1125e2bc44948ba500b23cb45578579070a0a9c01f8a9d045e461c10a891325321f444ef881f0892233c0c88033067900fe00083ef02ae0c3432e80cf1fb613d40f584090dde0b0201ec00100720044186802b0076014401f8125007a0102001c059004a041c73e8003039a11f2020c00100560044186803b007200fc092865b02ea02aa01fc00100720044186802b0076014401f8041007b02cc7e280010cb60c3401d8c390b2624b41978547007a2ccc06e873d1aca05a45fe809a8167000432d9419061a03ac4fd9079051902ae6a280d2807f000401f803900220c34015803b008201a43c1892715822d7c4978af1015625dc5118a5914de0f047ad8d73045a444c56e8771060e058a055c10b02f101a6000859301d645b429d80e908764b12020c001007e00ac3c1892716be07cc0858040807f000401c8011061a00ac01d803f0cb6506402c8eb91cfa034c1088063004a041c4b2800308fa077c0b0405980021c345fe83a90296039c4578e22808f00040cd81071b1500fe000801100720c34015803b0f0624a44938933174a2d7c56087e5007e187c03183c117721e9c38e804711d649ec375903b1e5a334c02c8a9522260edc4e487f310020f4c4418033082a1f8a02cc7a90f4e2ee4395880503221e7a023c65d094e008201fc001014e0044186802b00761e0c49987e5124e2b045af8929174a2dac01c866f0216055c01f83c117721e9c38e804711d6167493d86eb20763cb46798e1b19a627244f280d5083d011e386815e807f0004008830d007603ac8b691730906117c5fe403b80020d2410b878902c900e6000802b021600441368059007216a4294803b00d200fc5188a7515321afc0bc403f8002004401580390b5214a4034803b00b209b4337803f008d01a6000826d0cb605d48a28df120f201bc07388af028e01a439892b680d3000432d8df120f205d403492b6807f042c02e83c1007e1e12054c00104da0c3432e84cd02d601a46f8839728361cdc037814301b501a6000870d0cba3f6c2669424807f029c297801106b224a44938bbf16d62e944468b5f00621e5c3cd8f2d1eb60a9c01f405d94461afc5374047800200ac1368783124e2b045af803b00720164337810b0a86011c51180ab14dd011e0538783124e2d7c494888d174a2dac5df810b00220d6429780310f2e1e6c1538f5b1e5a0f0401fcbb9139227942d384cb098a155c80880a905cd00ee01c8011005610bc1f783d4807300ac0088059021600fc01c8993016629d201cc001008e00ac13680590072288c35f805d14dd00e60238011005600fc679800104da1bf401d8039144e1afc542404780560164008803f02161e0c4938b5f008305e4270403f8002055c136830d007e1c3432e819b019e0e5c27a810701ba2cc439b403f80020c3401f87770cbe198455a815326fe030a01fc0011be2506483c806f0296039c45792b6805700ac0858011007e011c1f48783125223c45b58ba500d201044c98a931462299c2588a751bca3cb425c908f0006064c2128a991c4e198c39882ca80830004034802b008e0fa43c1892716be24bc5788929174a00fc00880410af22abc15983850dfa0a9c08086630e6201cc5db91a505510406085812711e23044080412782f229b2080c10b02f201fe5378f5b03a1010600083e90f0624a45d28041002101a6000802b008e0fa43c18929174a00fc00880eb0b3e01a4000830d21a60acc1d390ff27960a1c8e08e4303d6007420792d680d300042cf80eb1ee5018e000840d07ce4922023c03f0056042c03f8063008e264c16b81be808f119c023806919e5011e085906b038a24a4497892706d623c43f08af116be2b040218c110d9a011c5148a8d015708b47ad8d731f22))) (q (q (ReplayFast.packedGroup 6 0x17e008800301863e3c01c820b03520272019c79b0f2e218c78a403180661e0c49987e512622f244978af112521ff45d280070006017c01889931532286c54e86511e5a3d4c016806b00fe1c846bb8e0709de11345be86da80ff1fec5528aae80d7000c00880c3035e0efc19d807f07d900c63c189330fca24c46af8bc9124e2d7c4948ba5000e000c00880c3006201ac40e809b03020f0405c818119e606e438281728137000c40e806b0022030c54a83c11ae6026c05cc9e110c20cec03fc385018a085a035c003142a32b450b40318f06249c5af8929174a2dac003866f0a5e1e6c3cb8031054e3cb478a84cb00d6279202fc929174a2dac0018011018608340b581910a8e00fc024c79b070a454410b403f8e1a19747ed820d019e008401f856108120b042698142806700cc3c189311abe2f244938b5f125e2bc44948ba5000e000c00880a700e6012402681a900da02fc05c807f103a017a05fc53b0b0e074409f406d80da021c093407f8022001c039807e814f29d41e091ec80931e0c4988bc9000e000c0088049018e01cc0d4807f143628c45458a6704d206e402281f1022e03140ee407f80061e0c4988bc9103a24cc3f28d5f124e2d7c4948ba5014e01fc50a83c114562a540dc8cd3030205ca03fc0030f0624c45e4881d12661f946af892716be24bc5788929174a026c03f40a7897e2a1a04dcd73037204ba03fca171b5e2812039c059043e262c5fe80ed02bd017e54c8a1b14622a745458a670a2a017a019c0070cba1c34106878312661f944988bc9124e2b045af892f15e2000c00880c3103a01fc5378a75141a288c6b981a9253e0f0404e8fd503121e9c9878cd30f3e151c38e80f901fa01cc3ff881f00661f441fa84c102e204da03fc0070cba1c341068783124e2d7c001801117ea06a40b581910106026c4ac807e810714ec2c381d10106076204dc1571b6600ba041c187010e04fa03fc26903e2156c0c3814a80f714bc8d54021804202cc06180cf05b20082003c4b5000d01ae065880080870fbc217815b0882417c4d183870265009e29d85870a82074400e80f70472199c1c38c6b040e09bc71b90d30eb21d6c31d40079712001c00186cd00861e04494892f124e24c45d287e111462d7c5e4807b103a01fc03580270226187c53a8a6d14463f3c8588a590a2a1e5c383804505a61fcc45b88092016029c33c8b3f07ca240a03fc07b000e1e044948ba50022198c39884a7004205f203dc003000e010c3c089311792249c4948ba511e21b3434a82470016207403d802714da0f047e7930f0a1e42c43b88305060e296421081ad0aed01ee00380bf0015010e00880c30072001a01ec53b018600f400081fb0cca054c04140398cc614ec0fd8212800f001c02180090071001e0038b8880eb00dc0bb400780ea1b3402181c5125224bc49388f115e22d7c608800706d615e4153802714ea01fc536406b8006009c0358112800f00440678007004202cc14381c6800f010c00181c5125223c460889311abe2e9403a807b14ea28c45498a9914362a2c99486491c9606e498e8f2d000e18ac6be84eb016101ee02180d680eb010c00181a90022030c1b585790dfa0e1410c92cf1c864c140a640618a76030c15180cf028624540e38561050e06c202dc209040601bc14384a28087170c0048042804f14bc00883590f0215e43f1892907420e7c0138b6b174a22341cc87970996016c3ec88b1104e40441fc807a80872e243668043048e01843c3892911e22dac5d28c1100ea14bc3cd8797054e00141cc8f151e5a032426589e501de0c147de407594ea29b415f8a6e80d729ac6f58a7480c3004402182470006030c067807503361e044948927126623c45b58ba515821f94608819d14ea2a4c54c8a1b15163f3c32493031e5a15e40dc87f30fee0e14290885906fa20bc1d983f080872abc02180090f0624a44788c11124e2d7c021801102ca037437e806115320f046d487a7150a1c742c390d3001a0b7410040618022010c29d87831262357c5e4892f15e205942a682470006030c0808a9314361c243838649025a01ac2bc838507420b4c3f9880900c2026c5454061916e06e46b780a7003e18ac030841c825b1c1c0018a1b0dfa0044061814300de056407682d301ce036c1b388b704ca055c545829d0372119c00f41018a7624cc3f2892716be010c36682bf078236a49878b57150627942c381d125c5026e2c3836701ee040400880c30136086a06ec04307ce004400180c300ea059415180cf028601bc1be80ed08be3dba034c06903e5029633987fe812314ec10882b28107066405283e7095500f606183e70ef900ee4eb80dc805707fc0af40038022000c04c80030056020c008802b0006030c048803b029e042c01e812d00b900062af8000823b047400040b5816a000210fc429000108765a5800081230244000421b88c6000210cc4310001085e1a58000842b45cc00041f383e6000200ec01d0001084e4d78000817b02f4000421198e60002106cb950001082659680008407131c0004201910e00020ffc6af000107f6588800083f740d400041f9968a00020fbc26b000107be457800083cf0e3c0004035806a000202ac055000107961a3800083c31334000405780ae00020efc1e70001077611e800083b30ce400041d7a14e) (ReplayFast.packedGroup 6 0x1c24383894d135a1fca024c007008e14bc3ff881f05a601743cb40478742015a016c52f18323e7c4a6894b0e1223244198ba5005a0c1479683731e2900ee2c3853b21a607442b28e2700de13444eb805a801b000c023800b8006001408881a303720b8c67a8003002e073c00580610129002e001803705c500160018007002e043406c864905c6002c2c98005034e1aec99487af0076046499680490a5e073c11688ff0e3a0054394800d023e017c2fc881f02721f4202fc00305c630644a6894b10d612cc1a280f904b10036003852f0c924cb400685f90ffe207c3e88f2d00bb26b449f400d98323e7c4a6894b0dfa344c259800d0d421ddc15b40498006002c023c01705c6073c023403b8006069c06180d905c6043403180eb0a76085489c85dd016606ac0af88ff260a1c7400a8c0b03d61bdc8d2818a800b001c001800b0216005c061810d05c6091c02a8119039e011c02485f90bee017401d8005030a252c762405d8006046406c8649027a047c35c83530ffe207c41c8c85000e1c241698f2d074224fc25788f3060a03a458e403b8082030c02a85930a5221ec0258179092a06cc2298e27075a00ec0954049800e000c08c810b129e3062023c003021a00840c2800f18523b12005c003002e030c06c82e30346011c2f7800b012a03ac10a8147003213740a184a92006057a023c003002e0364171810d008e069c02e80950091017600181a7021a0184024c01511fd011e001801701860b8c0e78019012a00de007801525b1006605e8214802f000c0788003008e0c84011810d01b2005c088805d0032187c17183bb071a012401b813d0d720d4c12489790e5206bc4024037800614a401b802504921c4417a8cfc80bb000c08c82e306420e3432484af0a5e1e6c185830904923ce449f87290e5617e4464897504b5011e00180170232006430f8321071a043406c864905c6164c13184af07de10bc023813d0d720d4c0248249108e1ca449c880510e606346f7404980063ce419040478a5221ec0258495080200ce1d68c6108fd005e0018007008e0c8401180190066044417183bb071a043406c86490b0e14ec0e88e2704c6012409e86b906a6005c2da85f90bee207c1698057836a25e200bc003000e043406c86b905c60c841dd8649183204a4565894d0a6e14d443580168093000c29481db05ea1d9c38e8248808f000c190802300320b8c79c85eb023500e6206858700e900ce075805700aa167c0b0913903a615a415681f88033000c1908023012a006400180f08047000c079401980060b8c0d180190006044479f83208033000c19082e303462fc400181e707ce0c841718215028e02f466d82491e721de438e85eb0281004668a87a48017000c1718185002a34fa003c1a10007008c003800300660044061878512522dac5d28049003202e401940078072002c03380068047008c01980190cb637c400881430072002c001811c807300cc005801900060044061809a8067170c005800707d2008e85880188017002c00c8d45037d002e11d85c300720064011800700161e144948b6b2162067c0198deb00be437a01cc5c3003200440058021036e055c0cb4033800e000c50986c31415008e2e180190022030c01c40198022008c0018019001201ac6a1811c8033008c0a780330a5e006400880030186029a019c0110046002400c807300060164061809d011a1e14073892916462e940838e0f0e7e147c3cb86fd09161d9c17a8e24804701ac00c866f000e022c092805d008e14bc03d807d0f0a323c64b8929124e008c1d08b6b174a2d7c019407d80fa001a03dc003002219740f0870d1be20e5c01ac14300de06a401a4047811601ac00c80470022001c02e81250032030c3c2892916d62e943cd8797070a1bf4036807b0006004406180c51646156405a841303c9011e0238010814f1e146478929018a2e946188216813b001c24c8a6e811b004405980ab0119022e0358019041a016400880c30f0a24a44938b6b174a2d7c053879b070a039c46181e480fb2be454c407b83de039c0a9808702c501b632f839680d70064003801100e60544092403181da077c5fe81cc803308ec003801902f61e144948ba500620acc02fc0030f0a24c45e4881d12522e945b5800700221b3401080051e2a1e6c3cb807b099619d411040318f0a24a45d282b30062001c2038157032e06ec0de403181be001a00cc23b0b86001c203906b0022059429d86d90b1214ec00880c304e600640a1806f02de26cc48a810708560f7c0d281708033162429d84350a4a15a41aa8084800f00c400c800700262aba00cc003002200c402f8019029e001c0618787125224bc498893316d62e945788bc90fca20744ac8217018a2c8c1cc810714de28345388e0f1ea6145403584e50ff601f200cc05f0022001c03989590022001c0188003035201b40a780c3042e05340768077003202d41eb80b68033053c061837b06fa0a4c05b808b0031017e0048031813a031c02f80030f0624c45e48007006220744938b5f12522e945b5866f0a2a00cc53a8aaf1e2a1bf40f14033819200cc53840c9819601f204ec007013a00c2063c031000e02e600880c302cd02760018011018601cc04dc9fb02ea06a40a1806f01da036a02fc00700be00c203fc65b041a1c34010815701fd)) (q (ReplayFast.packedGroup 6 0x340028739001600041228587172222949e1801c8003000c00580e5001a00240078185000a044406c81a321d606e43cb8321127e250c06188f31032357c6d8800103ee10dc09e8d970c4a11c42f5811517fe03e4239400d8006005c0e5801b039e002c00c8015001a030c17180d9000a14ec2c381090022194c09e81a703520614007824d0d8e127c0b4894b1dca146c60c8f5b0ee60c1c39385eb04b615f42508417088e37843fc88f6802f039400a800b000a161c084801d08c2005c3048d7e803300540058038802f11849e08580802b000c00682e3000a068c0ab827f1ee2024c01e400d80060b8c190800d04c60eec29d858702890046002800b01a2161c2a0804f03a6009a006c00303460c8400590eb0221002e0058005001a0ad42cf86070a7608540a3857d0bba3932006c00300160024007818501b200143cb893f11e600340d380bb028e04f4209820e801b002c00287390e2a079c2c68be70039002e001800d0016069c06c80050a7602ec0a38091042204f4209893f030a003c3638f9a801b000c006859f05c60c8413183bb0a760512006c00300160b8c00281a302ae00342f78f9f0dfa040c007400d801a0014050803c801b000c0d182e306422fc4001800b05c60c840ab800507ce055468189390b1a08d2005c005001601540f481d28017002c06180188017000c0f38321071a352400182e302ae00146d980e0800b000c002800b0f8a043400481850ca2003c0a7810f06420e3400681190f3214bc1418938801b0014056800b8006001c002814f0346043400481850ca2003c00a81190f2e14bc49f8941128625144648d131216357c3f28abf00161c2c1828307002e069c008800d022204740dc8da5070a050c31583f309820bb40584011800e194436090c51ea62b1c4e0400d800600140a78009030a003c0d1801500160464006810d027a00442cb85eb0652198403b8df10055005e0018005029e00240c2800f034600540058797127e232408c800d00b23c541cc8413018a087438b815e802b000c002800d029e068c004800f021a14ec0f981111cf60c84061807303ae069c0d481df045a035406d831703e20e1409e879d0d8201142b7893e801b000c0038017000a0024007810d01b2068c0068119190e053c29781850f2e25044858abf127e344c4798939002217c400a81a70d760d8c7a980a517f5005e0018007000a0024007810d01b2068c0068119190e053c29787971286357c49f88c9030a194408881b91cd226b429e401580060014004800f021a03640d1800d0232321c09e814f030a00442f5800b021e165c020804b0652006c028844304ea06cc3ac8aeb1ec1004600386510e160c1c182852f0f2e25044858abf1286357c49c8889127e344c64e839109421f3c44b8627089e1c8c11986a4801b000c002814f0012061400781a30016030c08687971282242c55f893f1a2623cc06c8011034e1aec1b1822d1ea62fec0f881f52532104c0a683f7028e0e14088800d037214dc4bc83bf04b500460018007000a053c0048185001e068c00580c3021a1e5c4a0890b157e250c6af893f1a2621ac47980d90032044400687730a6e14d4008813d0d72365c0c18bfb0f9a11a494c4011800600140a78009030a003c0d1800b018600643cb893f10d604340068773105e14d429b81111282242c06c8b531c1e00442f585b303821efa008c00700062d4c70781b90186360c007814f021a06143cb894112162afc4a18d5f1272329c28883550cda072c0f687cf04b60e0c1de80fd02620652006c003034604440dc814f001604343cb894112162afc4a18d5f127e344c47980d90ca220cc1828307001a04f435c86251ea62fec2f8841704b5003600181110a76030c0a787971282242c233858916a6383c00685eb0afe1efc432871d1f160e0a006c0070f2e250c6af8c9d194e126c250834d0a31002e0018007021a1e5c4a0890b157e24e444488730ca20c841318283071a0ed48af835f026a09e413e827b0ae1001600182e30182000c0038015001a004408c852f00160014171810d0cba1c341068fdb034e090c0e78191045a005c09e86c100461bcc38e8737197e1e9c0bf8771060e2534689836e8047000c08681a7027a1b04116865d0232257c4b2869103e2008c08881a9008a095c421884103262b044a440238a8e38dc2c98583020a0d5c9bf4017800a002c386820d0cba00542948df100da07840548034802b000c07a801180060014171800d0022003c00a8d990346002c03980c3017e02cc043814c8023000c086800b000a01cc0d3865d0e1a2fd409e86c1001a0b8c034816b0352064404181a3002e17bc158871d0ee2004200bc157005d0036001800505c60fbc005803f0181002e00183210046000c171832107760e34002810d0cba1c3410681a704c608141168395197d00160018007021a036432482e3000a0444006802d034e1aec99487af00160464297932d002e0f0411680470fa2200440f835d01fa42d200bcf910e5225344a58d13111a141c34e400b80060364171810d005a069c0058005002e030c2c3853b03a223fc38e80151ca600ec0fb80850cd2129a016c003001a002c0028017021a0b8c01681cf006e059401d402d8006001c08880d90c920b8c08c852f039e00b42fc85f7008e012439592d90f4e) (ReplayFast.packedGroup 5 0x280070cb60024071800305c60014003865b0002046400581c90a8e073c006852f186e1e9c38e8e7f17ce00a2006c0030012187c0028007010201e4190800f0031002e0048005000e196c29485430b1e116c05191408013001400480070e72000432d88c117ce07240e98f8e8013000c0008095001e1e5c49c8b5f05c60024002800702ae000432d800b011e0a4474691691cfe1dac61a825d012d002e0018005000e000404a800f0f2e24e45af82e30cb62f94004c71d0a35001e00180010232002c2978011000e002404c8014800f000c0e782e30022000408c800b000a001c7cf879725b217ac49f871d08f6232400640078006001c00281cf05c6000408c800b01b21a5437e800f0dfe1c2438386630e6242c4009811f0bee17e478a88c511922d7c5608889127e1e9c4238f2d0992200441086f3092e02bc70e40138006046460c84b31295004600380030016000408c8095001e1e5c49f88c90732031406c84fd128a1f944a18d5f11e6068c7b882e3002204f40c2852f000a1a5421f88c102221de433381b91b4a34840fb801f0bda091c45c8539117e1b2a008c003013e0462006c11f1e29002e0018001000a004c08880110c3e053c17180d90232093c09e81cf002e069c363800b030a003c12088ef11ee23e45af8bc91092146c09d8c18801700141f78663001a118400540178006004c0a781cf00220014127804f0222187c1718017030a003c00c83210086009415992d900ca0bd449f89390e4e09bc4358b5f13c2088c14f40198006053c171915f1a763bbc613818d0199005e0a780050042048a00ac24d0642098c7ec81c280270044002859302421412008c00301b2000400281a3012a061400782b3127e250c47988191abe0fbc00881110372348431585eb011203e4009813d08e20452009c00303460014000814f012a0acc49c8b5f1286357c1f78011022206e4315851105c634842f985eb233625143f2818508b6004c026892d0066123a009c00305c6091c0e7851b02ba1c9c26a40118006000404a814f02320acc49c8b5f127e23cc007818502ae0b8c06c800507de01c409e851b04821c740d38387031e0382006c0050e62198c1f7842f0b0a1ad443282db08f203ec37a400b83a61df2000c001000a05d405f80050002002c29d81d5111d002e00180050002002c00981a303fa01cc0888e7b0641002e00181a3000200140ba89fd0cb60b8c0058da91296330c37e81bf01a5002e002800113f605d4037803107ce117c2b58433001605240b681ee80170014000807f00a5000600280010036199c0e98d828003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h107 h116 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3386,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z4013,Z866,Z866⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨(R u71 Z302 71),Z3616,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4139,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1829,(R Z2566 u58 58)⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,(R u57 Z1226 57),(R u71 Z1994 71),Z2760⟩,⟨⟨(R u7 Z688 7),Z3924,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1479 u125 125),(R (R u107 Z2220 107) u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z4036,Z897,Z897⟩,Z1705,Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3654,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1869,(R Z2618 u59 59)⟩,⟨⟨Z563,Z3839,Z563,Z563⟩,(R (R Z1293 u28 28) u58 58),(R u120 Z2045 120),Z2818⟩,⟨⟨(R u71 Z726 71),Z3945,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 (R u32 Z1497 32) 62),Z2263,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3508,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z4058,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1743,Z2485⟩,⟨⟨(R u65 Z411 65),Z3701,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1116 7),Z1905,Z2657⟩,⟨⟨Z607,Z3877,Z607,Z607⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2100 121),(R u120 Z2841 120)⟩,⟨⟨Z778,Z3967,Z778,Z778⟩,(R u32 (R u27 Z1541 27) 32),Z2304,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3568,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z4107,Z982,Z982⟩,(R u107 Z1786 107),(R u121 Z2523 121)⟩,⟨⟨Z453,Z3757,Z453,Z453⟩,(R u71 Z1153 71),(R u70 Z1951 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),Z2158,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z826 65),Z3991,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1589 32),(R Z2376 u126 126),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z4018,Z873,Z873⟩,(R u65 Z1679 65),(R u107 Z2415 107)⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,Z1838,Z2586⟩,⟨⟨(R Z521 u91 91),Z3803,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1234 57),(R u71 Z2002 71),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1483 32),(R u107 Z2251 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3452,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z4041,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1716,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),Z1881,Z2633⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,Z1306,(R u120 Z2054 120),Z2823⟩,⟨⟨(R u71 Z732 71),Z3951,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2267,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3515,Z164,Z164⟩,⟨Z952,Z4079,Z952,Z952⟩,Z1749,(R u57 Z2490 57)⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,(R u7 Z1124 7),(R u6 Z1921 6),Z2667⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,Z1415,(R u121 Z2107 121),Z2846⟩,⟨⟨(R Z791 u96 96),Z3973,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u27 Z1546 27),(R Z2323 u125 125),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z991,Z4114,Z991,Z991⟩,Z1800,(R u121 Z2531 121)⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,Z1163,(R u7 Z1965 7),Z2736⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R Z2167 u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z834 65),Z3997,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R Z1608 u28 28) 32),(R Z2381 u126 126),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z4024,Z880,Z880⟩,Z1687,(R u107 Z2420 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4150,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1849 u116 116),(R Z2592 u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3818,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1252 121),Z2011,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z704 7),Z3934,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R u107 Z2255 107),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z88,Z3475,Z88,Z88⟩,⟨(R u27 Z913 27),Z4047,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1725,Z2467⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1095 70),Z1889,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z580,Z3863,Z580,Z580⟩,(R Z1317 u122 122),(R u57 Z2072 57),(R u120 Z2833 120)⟩,⟨⟨Z746,Z3957,Z746,Z746⟩,(R (R Z1533 u96 96) u126 126),Z2276,Z3245⟩⟩,⟨⟨⟨Z190,Z3524,Z190,Z190⟩,⟨Z964,Z4084,Z964,Z964⟩,(R Z1772 u43 43),(R u57 Z2499 57)⟩,⟨⟨Z437,Z3733,Z437,Z437⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2703⟩,⟨⟨Z622,Z3885,Z622,Z622⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2858⟩,⟨⟨(R u1 Z800 1),Z3979,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1552 27),(R Z2328 u125 125),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3579,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1001 u116 116),Z4118,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1812,Z2547⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,(R u120 Z1193 120),(R u7 Z1973 7),Z2745⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,(R u107 Z2198 107),(R u57 Z2927 57)⟩,⟨⟨Z845,Z4001,Z845,Z845⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2386,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4029,Z889,Z889⟩,Z1698,(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3645,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4157,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1857,Z2607⟩,⟨⟨Z556,Z3830,Z556,Z556⟩,Z1269,(R Z2034 u56 56),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z717 71),Z3941,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1492 32),(R u107 Z2259 107),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4054,Z928,Z928⟩,Z1733,Z2477⟩,⟨⟨(R u65 Z402 65),Z3691,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2650⟩,⟨⟨Z599,Z3873,Z599,Z599⟩,(R Z1321 u122 122),(R Z2086 u43 43),(R u120 Z2837 120)⟩,⟨⟨(R u32 Z758 32),Z3963,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1537 32),(R (R Z2297 u46 46) u61 61),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u28 28),Z4102,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨Z446,Z3750,Z446,Z446⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2713⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,Z1428,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2894 120)⟩,⟨⟨(R u1 Z811 1),Z3983,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1581 u91 91) u96 96),Z2360,Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3596,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z4133,Z1013,Z1013⟩,(R Z1824 u44 44),Z2560⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,Z1216,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1475,(R u107 Z2209 107),(R u121 Z2943 121)⟩,⟨⟨Z856,Z4005,Z856,Z856⟩,(R u1 Z1647 1),Z2398,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4014,Z868,Z868⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R u71 Z303 71),Z3617,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4140,Z1034,Z1034⟩,Z1830,(R Z2567 u58 58)⟩,⟨⟨(R u107 Z504 107),Z3792,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1997 71),(R u62 Z2761 62)⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1480 u125 125),(R (R u107 Z2221 107) u123 123),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4037,Z898,Z898⟩,Z1707,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3656,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨Z566,Z3840,Z566,Z566⟩,(R Z1294 u58 58),Z2048,Z2819⟩,⟨⟨(R u71 Z727 71),Z3946,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 Z1499 62),Z2264,Z3231⟩⟩,⟨⟨⟨Z141,Z3509,Z141,Z141⟩,⟨(R Z949 u91 91),Z4060,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1744,Z2486⟩,⟨⟨Z417,Z3706,Z417,Z417⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2661⟩,⟨⟨Z609,Z3878,Z609,Z609⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 (R u107 Z2102 107) 121),Z2843⟩,⟨⟨(R Z786 u96 96),Z3968,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1543 32),Z2306,Z3296⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3569,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z4108,Z985,Z985⟩,(R u107 Z1789 107),(R u121 Z2525 121)⟩,⟨⟨Z454,Z3758,Z454,Z454⟩,(R u71 Z1155 71),Z1952,Z2729⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),Z2161,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u65 Z828 65),Z3992,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1590 32),(R Z2378 u126 126),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z4020,Z875,Z875⟩,(R u65 Z1682 65),Z2416⟩,⟨⟨(R u71 Z311 71),Z3625,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4146,Z1043,Z1043⟩,(R Z1846 u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,(R u57 Z1235 57),(R u71 Z2003 71),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3929,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1484 32),(R u107 Z2252 107),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3460,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4042,Z905,Z905⟩,Z1721,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),Z1883,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z577,Z3860,Z577,Z577⟩,Z1307,Z2059,Z2824⟩,⟨⟨Z735,Z3952,Z735,Z735⟩,(R (R Z1529 u96 96) u126 126),Z2268,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z187,Z3517,Z187,Z187⟩,⟨Z957,Z4081,Z957,Z957⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨Z431,Z3712,Z431,Z431⟩,(R u7 Z1126 7),(R u6 Z1924 6),(R Z2672 u56 56)⟩,⟨⟨Z616,Z3882,Z616,Z616⟩,Z1416,(R u121 Z2109 121),Z2847⟩,⟨⟨Z792,Z3974,Z792,Z792⟩,(R u27 Z1547 27),(R Z2325 u125 125),Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4115,Z994,Z994⟩,Z1803,(R u121 Z2532 121)⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,(R u32 Z1168 32),(R u7 Z1967 7),Z2738⟩,⟨⟨(R u70 Z664 70),Z3907,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2168 u122 122),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u65 Z835 65),Z3998,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2382,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z4025,Z882,Z882⟩,Z1693,(R u107 Z2421 107)⟩,⟨⟨Z315,Z3641,Z315,Z315⟩,⟨(R Z1053 u69 69),Z4152,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1850 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3821,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1260 121),Z2013,Z2785⟩,⟨⟨(R u7 Z706 7),Z3937,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 Z1488 62),(R u107 Z2256 107),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3483,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z4049,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1727,Z2469⟩,⟨⟨(R u1 Z385 1),Z3677,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1097 70),Z1890,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z583,Z3864,Z583,Z583⟩,(R Z1318 u122 122),(R u57 Z2074 57),(R u120 Z2834 120)⟩,⟨⟨(R u32 Z749 32),Z3958,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1534,Z2287,Z3246⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u28 28),Z4085,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u107 Z1774 107),(R u57 Z2502 57)⟩,⟨⟨Z440,Z3735,Z440,Z440⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2704⟩,⟨⟨Z625,Z3886,Z625,Z625⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z804 1),Z3980,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1553 27),Z2356,Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1002 u116 116),Z4120,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1818,Z2551⟩,⟨⟨Z471,Z3778,Z471,Z471⟩,(R u120 Z1196 120),(R u7 Z1974 7),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3915,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,(R u107 Z2201 107),(R u57 Z2928 57)⟩,⟨⟨Z847,Z4002,Z847,Z847⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2390,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3436,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z4031,Z892,Z892⟩,Z1699,(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3651,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z4159,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1860,Z2613⟩,⟨⟨Z557,Z3833,Z557,Z557⟩,Z1275,(R Z2035 u56 56),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1493 32),Z2260,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z4055,Z931,Z931⟩,Z1736,Z2482⟩,⟨⟨(R u65 Z403 65),Z3692,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2651⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),(R u121 (R u107 Z2093 107) 121),(R u120 Z2838 120)⟩,⟨⟨Z761,Z3964,Z761,Z761⟩,(R u32 Z1538 32),(R (R Z2299 u46 46) u61 61),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3563,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u28 28),Z4104,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u107 Z1780 107),(R u121 Z2516 121)⟩,⟨⟨Z448,Z3753,Z448,Z448⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3898,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2152,(R u120 Z2895 120)⟩,⟨⟨Z814,Z3984,Z814,Z814⟩,(R (R Z1582 u91 91) u96 96),Z2362,Z3328⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z4134,Z1019,Z1019⟩,(R Z1825 u44 44),(R Z2562 u58 58)⟩,⟨⟨(R u27 Z477 27),Z3784,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3921,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),(R u107 Z2214 107),(R u121 Z2944 121)⟩,⟨⟨Z858,Z4006,Z858,Z858⟩,(R u1 Z1649 1),(R Z2404 u43 43),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,Z4015,Z871,Z871⟩,(R u65 Z1675 65),(R u107 Z2413 107)⟩,⟨⟨(R u71 Z308 71),Z3618,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4141,Z1037,Z1037⟩,Z1832,Z2573⟩,⟨⟨(R u107 Z507 107),Z3795,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1999 71),(R u62 Z2762 62)⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R (R u107 Z2222 107) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3445,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z4039,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1710,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z368,Z3658,Z368,Z368⟩,(R u6 Z1076 6),(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,(R (R Z1295 u28 28) u58 58),(R u120 Z2049 120),Z2820⟩,⟨⟨(R u71 Z729 71),Z3947,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1500 62),Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R Z950 u91 91),Z4062,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1745,Z2487⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,(R u7 Z1120 7),(R u6 Z1915 6),Z2662⟩,⟨⟨Z610,Z3879,Z610,Z610⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 (R u107 Z2104 107) 121),Z2844⟩,⟨⟨(R Z789 u96 96),Z3969,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1544 32),Z2311,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3570,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z4110,Z988,Z988⟩,Z1795,(R u121 Z2528 121)⟩,⟨⟨Z457,Z3759,Z457,Z457⟩,(R u71 Z1156 71),Z1958,Z2730⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R Z2164 u122 122),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u65 Z830 65),Z3993,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1595 32),(R Z2379 u126 126),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z4021,Z876,Z876⟩,(R u65 Z1684 65),Z2418⟩,⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4147,Z1045,Z1045⟩,Z1847,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,(R u121 Z1249 121),(R u71 Z2004 71),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z701 7),Z3930,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 (R u32 Z1485 32) 62),(R u107 Z2253 107),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3470,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z4043,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1722,Z2463⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),Z1884,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z578,Z3861,Z578,Z578⟩,Z1309,Z2064,(R Z2829 u56 56)⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,(R (R Z1530 u96 96) u126 126),Z2269,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3519,Z188,Z188⟩,⟨Z958,Z4082,Z958,Z958⟩,Z1758,(R u57 Z2496 57)⟩,⟨⟨Z433,Z3713,Z433,Z433⟩,(R u7 Z1127 7),(R Z1926 u46 46),Z2700⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,Z1417,Z2117,Z2849⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,(R Z2326 u125 125),Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3577,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4116,Z998,Z998⟩,Z1806,Z2537⟩,⟨⟨Z466,Z3764,Z466,Z466⟩,(R u32 Z1174 32),(R u7 Z1968 7),Z2739⟩,⟨⟨(R u70 Z667 70),Z3908,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,(R Z2169 u122 122),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u65 Z837 65),Z3999,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2384,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z4026,Z884,Z884⟩,Z1695,Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3642,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z4153,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1851 u116 116),Z2594⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3823,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1261 121),Z2016,Z2786⟩,⟨⟨Z709,Z3938,Z709,Z709⟩,(R u62 Z1490 62),(R u107 Z2257 107),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z4051,Z921,Z921⟩,Z1730,Z2474⟩,⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),Z1892,(R Z2646 u123 123)⟩,⟨⟨Z590,Z3866,Z590,Z590⟩,(R Z1319 u122 122),(R u57 Z2081 57),(R u120 Z2835 120)⟩,⟨⟨(R u32 Z751 32),Z3961,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 (R u27 Z1535 27) 32),Z2289,Z3247⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u28 28),Z4087,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1775,(R u57 Z2503 57)⟩,⟨⟨Z442,Z3737,Z442,Z442⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2706⟩,⟨⟨(R Z627 u69 69),Z3895,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2141 u44 44) u58 58),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z806 1),Z3981,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,Z2357,Z3323⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1003 u116 116),Z4122,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1821 u44 44),Z2553⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,(R u120 Z1202 120),(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3916,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R u107 Z2203 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z849,Z4003,Z849,Z849⟩,Z1640,Z2392,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4032,Z894,Z894⟩,Z1701,Z2432⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3652,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1864,(R Z2615 u59 59)⟩,⟨⟨Z561,Z3835,Z561,Z561⟩,(R (R Z1291 u28 28) u58 58),(R u120 Z2040 120),Z2806⟩,⟨⟨(R u71 Z721 71),Z3943,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 (R u32 Z1494 32) 62),Z2261,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4056,Z937,Z937⟩,Z1741,Z2483⟩,⟨⟨(R u65 Z405 65),Z3696,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1105,(R Z1902 u69 69),Z2655⟩,⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1343 27) u28 28),(R u121 Z2096 121),(R u120 Z2839 120)⟩,⟨⟨Z769,Z3965,Z769,Z769⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2300 u46 46) u61 61),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3564,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z4105,Z978,Z978⟩,(R u107 Z1783 107),(R u121 Z2519 121)⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3899,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,Z2154,(R u120 Z2899 120)⟩,⟨⟨(R u65 Z821 65),Z3987,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1583 u91 91) u96 96),Z2366,Z3331⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3614,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z4135,Z1022,Z1022⟩,Z1826,(R Z2563 u58 58)⟩,⟨⟨(R u27 Z480 27),Z3786,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1223 57),(R u71 Z1991 71),Z2753⟩,⟨⟨Z682,Z3922,Z682,Z682⟩,(R Z1477 u125 125),(R (R u107 Z2217 107) u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z860,Z4009,Z860,Z860⟩,(R u1 Z1659 1),(R u107 Z2409 107),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z4016,Z872,Z872⟩,(R u65 Z1676 65),(R u107 Z2414 107)⟩,⟨⟨(R u71 Z309 71),Z3619,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,Z1836,Z2577⟩,⟨⟨(R u107 Z513 107),Z3801,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2000 71),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1482 32),(R u107 Z2250 107),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3446,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z4040,Z902,Z902⟩,Z1715,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3660,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1880,Z2632⟩,⟨⟨Z575,Z3858,Z575,Z575⟩,Z1297,(R u120 Z2051 120),Z2821⟩,⟨⟨(R u71 Z730 71),Z3948,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2266,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨Z951,Z4078,Z951,Z951⟩,Z1746,Z2488⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,(R u7 Z1122 7),(R u6 Z1918 6),Z2663⟩,⟨⟨Z612,Z3880,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),(R u121 (R u107 Z2106 107) 121),Z2845⟩,⟨⟨(R Z790 u96 96),Z3970,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u27 Z1545 27),Z2317,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3572,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z4112,Z989,Z989⟩,Z1799,(R u121 Z2529 121)⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,Z1158,(R u7 Z1962 7),Z2733⟩,⟨⟨(R Z656 u46 46),Z3904,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1454 u61 61),(R Z2166 u122 122),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z832 65),Z3994,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1601 32),(R Z2380 u126 126),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z4023,Z878,Z878⟩,(R u65 Z1685 65),(R u107 Z2419 107)⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4148,Z1048,Z1048⟩,(R Z1848 u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z532,Z3817,Z532,Z532⟩,(R u121 Z1251 121),Z2005,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z703 7),Z3933,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,(R u107 Z2254 107),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3472,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4045,Z911,Z911⟩,Z1724,Z2464⟩,⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),Z1886,(R Z2643 u116 116)⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,Z1312,(R u57 Z2070 57),(R Z2830 u56 56)⟩,⟨⟨(R u32 Z745 32),Z3956,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1531 u96 96) u126 126),Z2275,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z189,Z3522,Z189,Z189⟩,⟨Z963,Z4083,Z963,Z963⟩,(R Z1768 u43 43),(R u57 Z2497 57)⟩,⟨⟨Z434,Z3715,Z434,Z434⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2701⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,Z1421,Z2126,Z2850⟩,⟨⟨(R u1 Z798 1),Z3978,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,(R Z2327 u125 125),Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3578,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1000 u116 116),Z4117,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1811,Z2541⟩,⟨⟨Z468,Z3775,Z468,Z468⟩,(R Z1186 u56 56),(R u7 Z1971 7),Z2742⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R u107 Z2197 107),(R u57 Z2926 57)⟩,⟨⟨Z840,Z4000,Z840,Z840⟩,(R (R u32 Z1611 32) u64 64),Z2385,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z4027,Z886,Z886⟩,Z1696,Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3644,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4155,Z1057,Z1057⟩,Z1852,Z2601⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3824,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1263 u91 91),Z2022,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z714 71),Z3940,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 Z1491 62),(R u107 Z2258 107),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3489,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z4052,Z925,Z925⟩,Z1731,Z2475⟩,⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1895,Z2649⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,(R Z1320 u122 122),(R u57 Z2083 57),(R u120 Z2836 120)⟩,⟨⟨(R u32 Z755 32),Z3962,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1536 32),Z2294,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3547,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u28 28),Z4089,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u107 Z1777 107),(R u57 Z2505 57)⟩,⟨⟨Z443,Z3739,Z443,Z443⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2707⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2142 u46 46) u58 58),(R u120 Z2893 120)⟩,⟨⟨(R u1 Z808 1),Z3982,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1576,Z2359,Z3325⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3593,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z4132,Z1004,Z1004⟩,(R Z1823 u44 44),Z2554⟩,⟨⟨Z473,Z3782,Z473,Z473⟩,(R Z1210 u96 96),(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,(R u107 Z2205 107),(R u121 Z2942 121)⟩,⟨⟨Z854,Z4004,Z854,Z854⟩,(R u1 Z1644 1),Z2396,Z3378⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z896,Z4034,Z896,Z896⟩,Z1704,Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3653,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z4166,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,(R Z2616 u59 59)⟩,⟨⟨Z562,Z3837,Z562,Z562⟩,(R (R Z1292 u28 28) u58 58),(R u120 Z2043 120),Z2817⟩,⟨⟨(R u71 Z723 71),Z3944,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 (R u32 Z1496 32) 62),Z2262,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z4057,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1742,Z2484⟩,⟨⟨(R u65 Z408 65),Z3699,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1110,(R Z1904 u69 69),Z2656⟩,⟨⟨(R Z606 u5 5),Z3876,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2098 121),(R u120 Z2840 120)⟩,⟨⟨Z772,Z3966,Z772,Z772⟩,(R u32 (R u27 Z1540 27) 32),(R (R Z2301 u46 46) u61 61),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3566,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z4106,Z979,Z979⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,(R u71 Z1152 71),(R u70 Z1950 70),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3900,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),Z2156,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z824 65),Z3988,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1585 u91 91) u96 96),Z2368,Z3333⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3615,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4137,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1827,(R Z2565 u58 58)⟩,⟨⟨(R Z496 u43 43),Z3787,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1225 57),(R u71 Z1993 71),(R u62 Z2758 62)⟩,⟨⟨Z686,Z3923,Z686,Z686⟩,(R Z1478 u125 125),(R (R u107 Z2219 107) u123 123),Z3052⟩,⟨⟨Z863,Z4010,Z863,Z863⟩,Z1661,Z2410,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
