import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1835104) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 117108525703317) (lf 3178801) (lf 117108525703317) (lf 117108525703317)) (lf 1369121227842879528) (lf 13758980291) (lf 131407143526567)) (node (node (lf 4093911069) (lf 3375457) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 123709085573321) (lf 62129856929895)) (node (node (lf 11476983971) (lf 138548666662936) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 136904298930389) (lf 1851570))) (node (node (node (lf 13423149193) (lf 3227913) (lf 13423149193) (lf 13423149193)) (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027664488512367419458) (lf 1585320401457348640)) (node (node (lf 118208171548823) (lf 3506491) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 7315497029) (lf 132506789159081)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 12470386349580669698066) (lf 132507192090831)) (node (node (lf 98967322140834) (lf 116560312827956) (lf 98967322140834) (lf 98967322140834)) (lf 17114325179) (lf 14967087259) (lf 2072701))) (node (node (node (lf 13825851550) (lf 3277077) (lf 13825851550) (lf 13825851550)) (lf 12684992683) (lf 1035945575865442498) (lf 9445746397716005191840)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782356) (lf 6376005711) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 118761551593620) (lf 8855513644349823500462)) (node (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 17248526521) (lf 12839366271999003951132) (lf 210015244632126))) (node (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 128107668906181) (lf 1053968771877191842)) (node (node (lf 87421711769747) (lf 3375445) (lf 87421711769747) (lf 87421711769747)) (lf 12819161239) (lf 16040714439) (lf 68727060930637)) (node (node (lf 123705863938201) (lf 3408255) (lf 123705863938201) (lf 123705863938201)) (lf 12685107373) (lf 122060287959238) (lf 132507057856721)) (node (node (lf 10920724719606218145800) (lf 123159530176596) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644359235) (lf 139103053717661) (lf 141304358904033)))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 136354475212896) (lf 58827831894059) (lf 58827831894059)) (lf 112163609419970) (lf 17114587351)) (node (node (lf 954848893111279762) (lf 3375413) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702701) (lf 129206509461699) (lf 1071984270166999206)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (lf 12416524441) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 15235113123) (lf 116559507521576) (lf 15235113123) (lf 15235113123)) (lf 1432213954964602910) (lf 136903762026649) (lf 25233924152))) (node (node (node (lf 147339658756124) (lf 3260685) (lf 147339658756124) (lf 147339658756124)) (node (lf 3020251173) (lf 138554169589866) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 123710025179297)) (node (node (lf 14429642899) (lf 3211583) (lf 14429642899) (lf 14429642899)) (lf 1482931) (lf 14832738507) (lf 1080992019110232232)) (node (node (lf 6375612447) (lf 3408241) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 1531274456545771588) (lf 132507192058031)) (node (node (lf 56627600613411) (lf 126455917625396) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 14899970202) (lf 208915598639164))) (node (node (node (lf 3422724115) (lf 3277079) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 1477224663142154308) (lf 1859683)) (node (node (lf 119307280507029) (lf 3408201) (lf 119307280507029) (lf 119307280507029)) (lf 99517816152213) (lf 6375989319) (lf 129207851638955)) (node (node (lf 14966841503) (lf 3539321) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 52232641470535) (lf 1974385)) (node (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (lf 17248493729) (lf 16980386013) (lf 141304358887615))) (node (node (node (lf 46732801122323) (lf 3309861) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 7969930299079227113608) (lf 1612349146651181126)) (node (node (lf 10537361555) (lf 3359063) (lf 10537361555) (lf 10537361555)) (lf 104465954029718) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 122060220711062) (lf 132506789224625)) (node (node (lf 128104984289447) (lf 131955623329876) (lf 128104984289447) (lf 128104984289447)) (lf 15235326147) (lf 69825498701911) (lf 141304224751841)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1917034) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3506485) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 1679437) (lf 136905372803303)) (node (node (lf 12684861595) (lf 3309923) (lf 12684861595) (lf 12684861595)) (lf 12416622745) (lf 1080978823360118984) (lf 69826438324327)) (node (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (lf 17114325179) (lf 136903761928345) (lf 141303956185273))) (node (node (node (lf 13691617436) (lf 3211535) (lf 13691617436) (lf 13691617436)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 118211393151171) (lf 141302345474265)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (lf 1532083) (lf 15906513101) (lf 61030211084331)) (node (node (lf 4228112407) (lf 3359091) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 1531274456545656852) (lf 131407411994831)) (node (node (lf 1324114368627269666) (lf 138550545711156) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 17248542909) (lf 1810525) (lf 139104127525053))) (node (node (node (lf 5570224147) (lf 3490073) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 119310502125765) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 53328528777241) (lf 3391869) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 12617996332616565440534) (lf 1657386792662171696)) (node (node (lf 31339370061863) (lf 1638472) (lf 31339370061863) (lf 31339370061863)) (lf 1153025970829394080) (lf 14832803997) (lf 140754602934462))) (node (node (node (lf 46732801187861) (lf 3424553) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 12550660251) (lf 3490135) (lf 12550660251) (lf 12550660251)) (lf 66524279119913) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 2886000675) (lf 116558433779736) (lf 2886000675) (lf 2886000675)) (lf 12685058221) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (lf 1017924579749298371) (lf 69825364418639) (lf 17249050849)))) (node (node (node (node (lf 145140367032329) (lf 3514795) (lf 145140367032329) (lf 145140367032329)) (node (lf 129204361715875) (lf 2080894) (lf 129204361715875) (lf 129204361715875)) (lf 56630151028807) (lf 53332690051153)) (node (node (lf 87421443301523) (lf 3309881) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026328744) (lf 5436448837) (lf 136904835915945)) (node (node (lf 14832378013) (lf 3457383) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 5704933443) (lf 69826438291535)) (node (node (lf 99517413499043) (lf 138549740404776) (lf 99517413499043) (lf 99517413499043)) (lf 17114325167) (lf 9150562459341049888920) (lf 140754200232120))) (node (node (node (lf 148439304618014) (lf 3326223) (lf 148439304618014) (lf 148439304618014)) (lf 7315365933) (lf 963883583378350274) (lf 123709622460577)) (node (node (lf 18143619751945) (lf 3195205) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 8707854109071898132676) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 3506547) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 121510330671253) (lf 140203773452495)) (node (node (lf 11745435815) (lf 117660227125306) (lf 11745435815) (lf 11745435815)) (lf 17248542897) (lf 68725987057741) (lf 139104060407996))) (node (node (node (lf 12013707411) (lf 3277083) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 128107668906183) (lf 15504007363)) (node (node (lf 7969822190145161576584) (lf 3457359) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416606359) (lf 13893198023) (lf 62129722712141)) (node (node (lf 10805829785) (lf 3506557) (lf 10805829785) (lf 10805829785)) (lf 68723570810925) (lf 122610110881991) (lf 141303419363561)) (node (node (lf 31338833158153) (lf 136352864600136) (lf 31338833158153) (lf 31338833158153)) (lf 4765294659) (lf 123709890928797) (lf 17249067261))) (node (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 1486246156383649867) (lf 131407277777095)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (lf 1405189058262794264) (lf 12396716465226540220488) (lf 1080994218401956012)) (node (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (lf 16980091037) (lf 136903762043081) (lf 811059)) (node (node (lf 8560081976655523119240) (lf 131955757547606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412128323) (lf 15101321423) (lf 17248952545))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 32438613270563) (lf 126458870415456) (lf 32438613270563) (lf 32438613270563)) (lf 117111478853827) (lf 140202833862863)) (node (node (lf 117110136316053) (lf 3211569) (lf 117110136316053) (lf 117110136316053)) (lf 1369155862660497452) (lf 129206375243971) (lf 127008828350631)) (node (node (lf 6241394717) (lf 3408225) (lf 6241394717) (lf 6241394717)) (lf 1515689) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 12013854883) (lf 139648178307096) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 123709622493337) (lf 2039929))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 1053944578930204834) (lf 139653412798566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12027736546106405347394) (lf 1585320401457250336)) (node (node (lf 14429659287) (lf 3522875) (lf 14429659287) (lf 14429659287)) (lf 3959840803) (lf 7315628109) (lf 136904835670185)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 1744981) (lf 132507192090799)) (node (node (lf 98967590576290) (lf 117659824472116) (lf 98967590576290) (lf 98967590576290)) (lf 140200551866543) (lf 14832722075) (lf 68726792364093))) (node (node (node (lf 1204243) (lf 3162391) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 7449747535) (lf 130307900137643)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 120960574849172) (lf 9372026984762365821102)) (node (node (lf 15503515811) (lf 131953878499386) (lf 15503515811) (lf 15503515811)) (lf 12685025441) (lf 12839492374438441746460) (lf 210015244501054))) (node (node (node (lf 29138736029715) (lf 3293473) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 128106595131529) (lf 1892455)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (lf 104465954128038) (lf 16040845519) (lf 68727060930605)) (node (node (lf 15100813469) (lf 3441023) (lf 15100813469) (lf 15100813469)) (lf 12685107357) (lf 122060287959190) (lf 141303419347121)) (node (node (lf 10920724719606218129416) (lf 1736788) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97322144410151951708749891) (lf 9298167940976408625308) (lf 17249067249)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 10994736874783114616866) (lf 138553498501216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 116561655931074) (lf 14967038111)) (node (node (lf 954862087519248530) (lf 3391797) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879702697) (lf 15772278987) (lf 1044962122311188646)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 132506252353741) (lf 62129856897071)) (node (node (lf 8338730055520019054755) (lf 117659019165736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564859) (lf 136904298930377) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 139653681234026) (lf 4094009387) (lf 4094009387)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 14429708439) (lf 3244351) (lf 14429708439) (lf 14429708439)) (lf 12550840499) (lf 15906480331) (lf 1117020816129196200)) (node (node (lf 2080595991) (lf 3441009) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 1531274456545771540) (lf 140203907735759)) (node (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 12819341497) (lf 122060556288154) (lf 1711436585126035516))) (node (node (node (lf 5570207763) (lf 3408153) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 1477220814650114056) (lf 7181492323)) (node (node (lf 119307817394327) (lf 3424585) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447573) (lf 7449731143) (lf 1071986469458690250)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 47834326425623) (lf 62129856946257)) (node (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 855787295642878112) (lf 15101304989) (lf 140203773386943))) (node (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 8560226109437932765320) (lf 1612349146651181094)) (node (node (lf 12550643867) (lf 3408215) (lf 12550643867) (lf 12550643867)) (lf 104465551376534) (lf 62127843434569) (lf 132507057873069)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 101716168335497) (lf 136353669906516) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 53332690001951) (lf 17249050873)))) (node (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 1966192) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 47830836387863) (lf 3522869) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 5167996997) (lf 132506789404873)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (lf 16711622837) (lf 1080987069898670284) (lf 61030076833839)) (node (node (lf 1315075283132653602) (lf 128654135607336) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1564847) (lf 9150593986187843240136) (lf 136904835801273))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 13745439023113) (lf 3547567) (lf 13745439023113) (lf 13745439023113)) (lf 1466531) (lf 14832738501) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3391859) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 121510599237829) (lf 131407411994799)) (node (node (lf 96218610196643) (lf 139650057355316) (lf 96218610196643) (lf 96218610196643)) (lf 12819308721) (lf 53332555767885) (lf 140754468831452))) (node (node (node (lf 5570256915) (lf 3162395) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 128106595147973) (lf 7181459491)) (node (node (lf 119307817394313) (lf 3195211) (lf 119307817394313) (lf 119307817394313)) (lf 828761849185206420) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 1297054836638056472) (lf 3416479) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570860085) (lf 1540282755446358038) (lf 13577312605488510795824)) (node (node (lf 26940786663433) (lf 126457259802696) (lf 26940786663433) (lf 26940786663433)) (lf 1153025970560958624) (lf 16980353229) (lf 1153061708313116862))) (node (node (node (lf 10182981046451145187346) (lf 3457321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226791) (lf 1663051) (lf 131407277777123)) (node (node (lf 12550627475) (lf 3178845) (lf 12550627475) (lf 12550627475)) (lf 66524279119897) (lf 62128917192781) (lf 139104396091565)) (node (node (lf 3422871587) (lf 117657945423896) (lf 3422871587) (lf 3422871587)) (lf 12685058205) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 128105521225897) (lf 1753174) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 69825364418591) (lf 141303956250849)))) (node (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (lf 56630687899719) (lf 53332690051105)) (node (node (lf 10268893331) (lf 3359035) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 6241787981) (lf 128108608430249)) (node (node (lf 12684861589) (lf 3506535) (lf 12684861589) (lf 12684861589)) (lf 12416524441) (lf 5704933395) (lf 69826438291503)) (node (node (lf 99517413531813) (lf 139649252048936) (lf 99517413531813) (lf 99517413531813)) (lf 17114325151) (lf 9150593986187843141784) (lf 136904768684216))) (node (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 1035941177416278210) (lf 141302345441441)) (node (node (lf 10330428900450345598996) (lf 3227973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 1695823) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 120960776315076) (lf 140203773452463)) (node (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 17248542881) (lf 68725987057693) (lf 2089087))) (node (node (node (lf 10403111059) (lf 3440925) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 119310502125705) (lf 15504007331)) (node (node (lf 7969822190145161560200) (lf 3211601) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819308695) (lf 14966972619) (lf 62129722712109)) (node (node (lf 123705863954585) (lf 3539325) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 122610110881943) (lf 132507192074449)) (node (node (lf 89462576903014139050622984) (lf 138551887888456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 139103322218701) (lf 141304358969585))) (node (node (node (lf 117108525670547) (lf 3260715) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 1946378261) (lf 3277151) (lf 1946378261) (lf 1946378261)) (lf 1515701) (lf 12396716473473078771788) (lf 1135037413930401964)) (node (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 119311441666201) (lf 679987)) (node (node (lf 8560118005452542083208) (lf 136353804124246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412161093) (lf 17114603743) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 548899) (lf 3227907) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 3309873) (lf 117110136348821) (lf 117110136348821)) (lf 1369155862660481064) (lf 15772262603) (lf 131407143297191)) (node (node (lf 4093878293) (lf 3440993) (lf 4093878293) (lf 4093878293)) (lf 1515673) (lf 132506252353743) (lf 62129856929839)) (node (node (lf 15235080355) (lf 102265856147496) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 136903762026697) (lf 3080313))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 1053944579064422562) (lf 131957099724906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 1585320401323032608)) (node (node (lf 10671546515) (lf 3277117) (lf 10671546515) (lf 10671546515)) (lf 3959840787) (lf 14027432139) (lf 1117024664621465800)) (node (node (lf 2214846487) (lf 3285391) (lf 2214846487) (lf 2214846487)) (lf 34638710399027) (lf 51132995624981) (lf 140203907735783)) (node (node (lf 98967590600869) (lf 123157382692916) (lf 98967590600869) (lf 98967590600869)) (lf 140200551866527) (lf 14966939803) (lf 208915598770268))) (node (node (node (lf 1543675923) (lf 3211543) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 84122774184073) (lf 3342663) (lf 84122774184073) (lf 84122774184073)) (lf 11363464594523139899412) (lf 5302214727) (lf 131407411962059)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 990910679573102740) (lf 9372026984762097385646)) (node (node (lf 15503581351) (lf 136351925076026) (lf 15503581351) (lf 15503581351)) (lf 17248526513) (lf 15101305045) (lf 1720444884026638398))) (node (node (node (lf 46730922074131) (lf 3195173) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 128107668971721) (lf 61029808365639)) (node (node (lf 10671595675) (lf 3424597) (lf 10671595675) (lf 10671595675)) (lf 104465954128022) (lf 8781650092566125297862) (lf 13429734148749316948012)) (node (node (lf 15100813465) (lf 3473791) (lf 15100813465) (lf 15100813465)) (lf 16980091067) (lf 118761685827734) (lf 141303419314385)) (node (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 1826911) (lf 17249067233)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 139653010145376) (lf 102816082665643) (lf 102816082665643)) (lf 116561924366530) (lf 17114587343)) (node (node (lf 954862087519273109) (lf 3424565) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849705) (lf 15772246211) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 3195235) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 123709622395033) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 136355548954736) (lf 7315234859) (lf 7315234859)) (lf 127007486189767) (lf 141302345490593)) (node (node (lf 963857191877664914) (lf 3277119) (lf 963857191877664914) (lf 963857191877664914)) (lf 12148170915) (lf 14027432133) (lf 1117024664621220008)) (node (node (lf 4228112411) (lf 3457393) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 56628003266595) (lf 131953475846196) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 14765605018) (lf 141304224653533))) (node (node (node (lf 1812127763) (lf 3424537) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 1477224663142154248) (lf 6913024067)) (node (node (lf 119307280507017) (lf 3457353) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 52232641372183) (lf 62129856946225)) (node (node (lf 31338833174565) (lf 117661166649416) (lf 31338833174565) (lf 31338833174565)) (lf 1153025970829459632) (lf 14832804045) (lf 140754603065566))) (node (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 8560262138234951729288) (lf 13208364209366475784230)) (node (node (lf 102815008776339) (lf 3424599) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 119311441764553) (lf 9445818464107210014896)) (node (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 69825498701903) (lf 141304224686305)))) (node (node (node (node (lf 145138219417609) (lf 3449251) (lf 145138219417609) (lf 145138219417609)) (node (lf 129205167038635) (lf 2031736) (lf 129205167038635) (lf 129205167038635)) (lf 56629748359235) (lf 9371954918370892693662)) (node (node (lf 1252017190694215698) (lf 3178809) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16174686381) (lf 6241755211) (lf 132506789404841)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 1080987069898653896) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (lf 1564831) (lf 8265118743802991411352) (lf 140754200363224))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 141302345474257)) (node (node (lf 18143619768329) (lf 3490115) (lf 18143619768329) (lf 18143619768329)) (lf 1466515) (lf 15906480325) (lf 59930564976683)) (node (node (lf 6375858207) (lf 3424627) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 121510599237781) (lf 140203773485263)) (node (node (lf 11342766243) (lf 109963645616186) (lf 11342766243) (lf 11342766243)) (lf 17248542905) (lf 68725987057749) (lf 140754468831420))) (node (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 119311039013063) (lf 13060772241828601151522)) (node (node (lf 6789122479188201341064) (lf 3293515) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14966989007) (lf 1941613)) (node (node (lf 1297089471455674396) (lf 3441021) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 68723570860077) (lf 1540278906820018198) (lf 1657386792661942320)) (node (node (lf 31339370061861) (lf 128656283091016) (lf 31339370061861) (lf 31339370061861)) (lf 1153024871049330848) (lf 16980353181) (lf 140203706269886))) (node (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 58829040083011) (lf 128108608643271)) (node (node (lf 837756402579759250) (lf 3195229) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 62128917192777) (lf 1135039063399416012)) (node (node (lf 6644097059) (lf 123155503644696) (lf 6644097059) (lf 6644097059)) (lf 16980091061) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 6789194545579406164104) (lf 126458199326806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 42336097181763) (lf 12913153249393488019486) (lf 17249018097)))) (node (node (node (node (lf 11275534473) (lf 3383707) (lf 11275534473) (lf 11275534473)) (node (lf 129205167022243) (lf 131956831289446) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 118207768879251) (lf 3391803) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 7315529805) (lf 136905372803273)) (node (node (lf 14832345237) (lf 3391851) (lf 14832345237) (lf 14832345237)) (lf 16711622825) (lf 5839151171) (lf 132507192090855)) (node (node (lf 810742502202319010) (lf 102266661453876) (lf 810742502202319010) (lf 810742502202319010)) (lf 12819325103) (lf 9150593986187708924056) (lf 1153058409375531192))) (node (node (node (lf 1695903) (lf 3195157) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 1035945575462789314) (lf 9445746397716005191888)) (node (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661720085) (lf 5436465227) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 990910679573102740) (lf 9372026984762366017742)) (node (node (lf 15503532199) (lf 1523770) (lf 15503532199) (lf 15503532199)) (lf 12685090993) (lf 68725718556749) (lf 69826438225983))) (node (node (node (lf 12013756563) (lf 3178785) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 128106595147913) (lf 15772442819)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (lf 12416508055) (lf 16040714443) (lf 68726792478797)) (node (node (lf 15100813471) (lf 3359103) (lf 15100813471) (lf 15100813471)) (lf 11658617006051033448476) (lf 119311441649815) (lf 132507192074417)) (node (node (lf 10920724719606218145828) (lf 139651399532616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644342851) (lf 139103322218653) (lf 141304358969569))) (node (node (node (lf 117110136283283) (lf 3309867) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 13893214411) (lf 128108608413863)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 114912858317001) (lf 1135039063399170220)) (node (node (lf 12013838499) (lf 131951596797976) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 136903762043033) (lf 203416228479026)) (node (node (lf 8560118009301034123400) (lf 138552827412566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1459208065542299714) (lf 15101321375) (lf 3162371))))) (node (node (node (node (node (lf 141841429446674) (lf 3252619) (lf 141841429446674) (lf 141841429446674)) (node (lf 32438747488291) (lf 131956428636256) (lf 32438747488291) (lf 32438747488291)) (lf 117111747322053) (lf 14967038159)) (node (node (lf 810733705035423890) (lf 3195187) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 13893198019) (lf 1071984270166999238)) (node (node (lf 6241361941) (lf 3473761) (lf 6241361941) (lf 6241361941)) (lf 2039993) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 12013887651) (lf 109962437656616) (lf 12013887651) (lf 12013887651)) (lf 1432179320012783646) (lf 119311307448473) (lf 25233924152))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 141302345490649)) (node (node (lf 118208171532435) (lf 3162431) (lf 118208171532435) (lf 118208171532435)) (lf 11289668610479358230546) (lf 13758980293) (lf 1117024664621465768)) (node (node (lf 4228128799) (lf 3375473) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 51132995510293) (lf 132507192058063)) (node (node (lf 1368103) (lf 1474612) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 14899970250) (lf 208915598770236))) (node (node (node (lf 1812111379) (lf 3227927) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 44535120453641) (lf 9445746396616225063072)) (node (node (lf 101715094462613) (lf 3375433) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 6375989323) (lf 131407411765419)) (node (node (lf 14966579351) (lf 3506553) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 1035923583082487970) (lf 138550948364346) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 17248493745) (lf 15101305037) (lf 141304358887647))) (node (node (node (lf 29139004465171) (lf 3227941) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 8560262142083443769540) (lf 61029808365607)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 101167016493206) (lf 1712209) (lf 139104396091627)) (node (node (lf 1008894837821505688) (lf 3506559) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399665325) (lf 999917878962077846) (lf 141303419314353)) (node (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 53332690001999) (lf 141304224751857)))) (node (node (node (node (lf 13020446866) (lf 3326211) (lf 13020446866) (lf 13020446866)) (node (lf 129204361732267) (lf 1884262) (lf 129204361732267) (lf 129204361732267)) (lf 116561924391109) (lf 17114587295)) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (lf 16174686383) (lf 1053955576194228418) (lf 1071983720075411622)) (node (node (lf 10537361557) (lf 3228003) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 1008921229322191048) (lf 69826572574767)) (node (node (lf 29139809902627) (lf 1376296) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 136904298930329) (lf 141303956185305))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 138554572243056) (lf 3288703013) (lf 3288703013)) (lf 127008023060679) (lf 123709890961617)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 14832771277) (lf 1925227)) (node (node (lf 6375596059) (lf 3482023) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 1324083581899038754) (lf 136351522422836) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 12819341473) (lf 14899822746) (lf 141304224522429))) (node (node (node (lf 3422740499) (lf 3473689) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 1477224663142137864) (lf 6913024035)) (node (node (lf 119307817394325) (lf 3490121) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163571364) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 1540282755446358086) (lf 1657386792662171728)) (node (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970829459616) (lf 16980353237) (lf 140754603065534))) (node (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 8560262142083443769480) (lf 1612345298024710182)) (node (node (lf 10671579283) (lf 3473751) (lf 10671579283) (lf 10671579283)) (lf 31339638497305) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 6644080675) (lf 109961363914776) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 128104984289445) (lf 139652204838996) (lf 128104984289445) (lf 128104984289445)) (lf 15235375299) (lf 69825498701855) (lf 17249050865)))) (node (node (node (node (lf 145140366901257) (lf 3482023) (lf 145140366901257) (lf 145140366901257)) (node (lf 102816082649251) (lf 2064508) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 1843297)) (node (node (lf 1252047977422446610) (lf 3277113) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 16174686377) (lf 7315497035) (lf 136904835915977)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 5839167571) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (lf 2089151) (lf 9150593986187843240088) (lf 140754200363192))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 123709890896033)) (node (node (lf 31337759301641) (lf 3178821) (lf 31337759301641) (lf 31337759301641)) (lf 12550824099) (lf 15906611405) (lf 61030076801067)) (node (node (lf 10805829787) (lf 3473779) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 119311307415701) (lf 140203773485231)) (node (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 12819243169) (lf 53332555767837) (lf 140754468700348))) (node (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 114912455614601) (lf 15772475619)) (node (node (lf 7969822186296669536392) (lf 3342667) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 16040730831) (lf 68727060930667)) (node (node (lf 10805829789) (lf 3473789) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 1540282755446259734) (lf 1657386792527724592)) (node (node (lf 26940786647049) (lf 131954818023496) (lf 26940786647049) (lf 26940786647049)) (lf 1597507) (lf 123709890928845) (lf 141304359002361))) (node (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1486230763086635074) (lf 128108608643239)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 1405154423310975000) (lf 12396644407632502292552) (lf 1135039063399415980)) (node (node (lf 6644129827) (lf 1245208) (lf 6644129827) (lf 6644129827)) (lf 16980091053) (lf 123709622509721) (lf 811091)) (node (node (lf 8560118009301034123428) (lf 128657222615126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 15101321431) (lf 17249018081)))) (node (node (node (node (lf 13423018121) (lf 3178761) (lf 13423018121) (lf 13423018121)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 10671562903) (lf 3440955) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 6241755205) (lf 136905372803241)) (node (node (lf 14832607389) (lf 3441003) (lf 14832607389) (lf 14832607389)) (lf 16711622809) (lf 5839151123) (lf 140203907735787)) (node (node (lf 94569275629730) (lf 109963242962996) (lf 94569275629730) (lf 94569275629730)) (lf 12819325087) (lf 14967087307) (lf 1153058409375531192))) (node (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 1035945575865450695) (lf 8302034753247350751392)) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782372) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 120960776315028) (lf 9372026984762366017710)) (node (node (lf 11745419427) (lf 126456320278586) (lf 11745419427) (lf 11745419427)) (lf 12685090977) (lf 68725718556701) (lf 210015244632158))) (node (node (node (lf 801725406134829203) (lf 3211553) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243495) (lf 128107132035269) (lf 15772442787)) (node (node (lf 1270031589472165906) (lf 3195219) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12819259559) (lf 14966972615) (lf 68726792478765)) (node (node (lf 10805813401) (lf 3383707) (lf 10805813401) (lf 10805813401)) (lf 12685107381) (lf 122609976533143) (lf 141303419347177)) (node (node (lf 10920724715757726105608) (lf 117661971955796) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570617411) (lf 139103053717709) (lf 17249067257))) (node (node (node (lf 99516339658901) (lf 3522861) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 129206509478091) (lf 131407143526599)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 132505178595533) (lf 1957999)) (node (node (lf 15235063971) (lf 136349643374616) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 123709622493385) (lf 1859763)) (node (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1459212463857246274) (lf 123710025162959) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3625f2cbe50f15240632b86ca91d3028c06c481d883613d42a788e9103a240430f4c318012002c3304b4f91d6254c4994941969e2502617c34d0f51206640c88e7184130b65c1893c9857145c2944c2982fe1e02613c7030f7d309637f87be98470c5c3cb4c218a2e14aa468c14f0c45208e014847711a2208a521c5170efa290c3c54c1f83861a3a60ec1c30d15306e2e487b69833123c2d74c178012002c60ac6610f01304e388866898231c0c607c5e90f7d29de1808a76981b13d43a74c0b89ea1d5a604c7110cd5301e17d83d4980b14743fe4c038b6a1e92600c2a905a92ffe36a87b897fb146428d8a6894ef0aa41674801929a2002435ca770071201e01c8833100e21ac0d74bfb8d7e1aec24b847697f301ac1604b2380de2c8a531ca6312252fde1cb87ce97eb069c3354bf3904600a25f8cbe30f51291e523894097df145c5f6c06f0a551ffe17987888ffb1ffc3fe4beb8836153a5f4ca4711c92f9e3c2806f17cb251c57a852a97c72cd44aa4be180de0b025efc7a51027204c4a848d1929623425eec3e7094e10325edc17905ba0b4a5ecc7ef162b2f6457c86f116292f663db87b50bc22cfa5ebc30317ab06f40fe4af986f22be25e9c72903821a225e8c30305c52f3e0558040979b28042ba89f297972f2c4e7857513992f2e2bc858b13e12f26259840c978f2f0c37986f114f600c45e2c3790f6d2f0e3d987b506ee29ea5e0c2ef177f004c0604a7b8baa29ea5dec3970fa12eee18d816501b12ee62c68644976f0dd4168488b885a1a1a437c86f11152ed62b8856497671c943b54bb18bfe18f25d7c77504d61daa5d6c1b505cd238e29688e31027204c5d5c93f0f092ea63e18ba792c62e9659b8784919b24bc4664ba388661a3c37f8ba195c21e125cfc19b173b0aa41694b9b95d624fa5ccc30d0f312e5e18c8798972b0c643cb4b938cae1a1a5c8caeb0a612e3e0d382e6971b1e945c5cadd129d2e262be879a95371c7c54d486f92a621ba5c3c5e916b62b0e561854e970b250c4764b8392be23a2456c039070e20d449288ac9703192c5bfc41b0cd12df62e787b8969313045a44b01861e2c025bdc28b07952de6155835f059d20e618782970795204601c88111071202e41a880b11f617d25bbc38116b52dd61a9832a96e713d43114b719226257c4634b6f911a0cac40a889e96db0f9421d4b6b8d061e025b4c3070f352d9e079834a96cb0dd43db4b638e321efa438c94310e12cfe3788b3e96c30e5c5824a45948a22325afca4511c92c961c58b2496bb06f43444b5b8bd21f0a5acc4e10ee52d5e39c87cc96ab10bc3434b53837a2bda425cb4510952d461398040969f205448248e191c225725a6c5ed1697188c5a4c4c30f7d2d1e1898798968b254c4454b43959e1efa5a0c5f70ac52cfe3798030967b251c428c90b10a12cee34e87949673101c29d4b37902a2502429c94b10a52cd640a89410f0d2cce3e184cd0f812cc6155834490ab253442a4b2f88f60fc2596c54f09961efa595c70d0f7d2ca61ba82fb079d2c9e14b83d2964b0ac41724b238a2e14b2439c2a906020b9240bc81710e52c863be888912be24c258fc607091616ba58ec36515112c6e202853a96331a6458bc31d0f2d2c562ef87b2962724fc588c95312a12c3e3fb8794961b15bc3cd4b0b8ade1e62584c3130f2d2c1e1c88a54960b0aa417d82e4958f2b1c0ef4b038c1615a2580c29707a9224e2e285a89037206c4494aff8a5a2bf6471881315f724fc3c44af986ee00c257bc2a905fa0b9a57ac81911cd2bce3f5879895e30b0c4738aef92162242576c8c915d7254c4714ae995ba231a573c3170f352b963838ae38f1a2b863e08adf927a2b764af895c95b725044a1892a95b318242b44ad7919a24bc4a24acf959e257256ac93b10d52b4e183879695a30ca444dc81d11352b1e5638872959f207449e878a959b1f643d94acb860e1e62564c42f1571200e01c88031061233e40c88ce958f205c4a2878c958b107c2a784cd0cd1200e401885501bd2b0e476894312c52b061898abf8fea1e5a55ec42f0d152aee41988c39276230a55cc56d0ac92ade3c58a8b9516222a55ac2a906020b9a559c6910fe61e5243dc92510f52ac614e8353057d2abe4448aad92be244a555c37100612a562548a94955315bc2b14aa787b6124c23b83fd11a2252c45b4aa589c22a72551c73b09c20102550c21d0da52a7e0db86990d152a7613b804095371f6c3e64a9987421f5254bc4ab0b592a5625587b295270cdc2d44a918fb21f42547c20d068d2a3632d87809517254c49f4919925e2462525ca4b000d2a261588344950f0e9430987d4950b0d140a485a8950703cc2d44a81871e0d1253fc41b139d29f632b878091c320744704a7b8ba600c253cc6cd0da6093c255803094ef20c453ac02914e7200c4124a718e0219aa3fec7fd000d29be32e848d0da129b632e8a6b8cbe003a534c00700521ff44a5882294cf0ac41a14a6591d2298e40e8a61927a1e1252fc66f140529761d0834294b71bbc376803094b3122c52bc60d0b4d2956155835f0689294e3bf8a3c94a310bc2b04a4f884a293624383f0949700e4400894d106129264188038948f1e94522c81512a9290e498895f127929061f483e70d9528fe0518564947b06f43454a3b832e0b4a51cc0830a81) (ReplayFast.packedGroup 6 0x345c3664d5b9a2e1b2a6acc53f0a86100c2cd4d57807e136c6aac6d311be087a6a9c6930d0d354626f84db07e1353e26f84409813192c6044d4d8e021ae26a5c14301e9352632d8659001d252e4a58a129a8f138c3a28d45807618526a1c65f055a1e026a0c7590ebe1b2a69fc65d0f0134f60a380ac963b101c234495f880611a24a9c6590d0d253616882d7055a067a4a5c6d71421250e07a85ac9277150408e853a92231734488493981520b9249bc3e7080a24ba487c009055e243a49acc5f134d24ce344868f08b21ab2498c02d01e924be36588df0df906760bd819c924b150429f84b31223167c2e888df0061243e03e890d85a60b44125819e9217049441748fd891a12142cf84090a7523d62c286970f3523c624683f091bf1b2c12186d2833b08fc0ce41878d9a1b2c3c0848d030e236615a800e91630e2c58e4029916200a2003c8b1000d00e647e8038901b23f440648d591fa2352431c8fd10c520a64928828901f24944074809924a202241ac93b1069201649d880490cf24ec43348479276211a41fc93b107d208649d88208cab253432a4521929a1482153c94d054d234e4a688f4916b25344694877929a21da432c94d10c920f64a6883c914f252c4534875929621d2421c94b108521fe4a1887e9167254c499489d92a6227242dc95f10b508ee459823a914722cc45143e392160f8a443c90b11e1133e49784ce8efb24e43be487f926a1df242dc9310ef920de49b877c8cab243432a4835921e1952416c9110ca9148646f8520899f236426743e3916a0f8a153c887054d08ee43f823a8217216c0854039906e00e2414c835007100a64168028904f209c014480f905200a2003c80f000d20364068006901320240034805900a001a550c65f1541305e02e8c16978f1fbc5e34bdb85662f6a69dc701170133ee1908cfa998b0acc6624cf1864233c2656c30519592f4e32d8bd2953f196c54f4cf7847e33da67ec7eb19f9326e2538c9a9a730ac46634d378036036269ac48b0b4d34ce24586d09a630d9460d4d2f886e1a3a696c6430c7a05942cc4d2b89c613543b94d298eda135c3ba4d27974e2d6a692c48b0cae1cc43654d2389161392490c92f124125464a887889a43006c06d4d1f959e303a686c93d15ba309a361c6c30b5922364a1888c923b254c48e4831821a0f3a412cd0f0e2a00e4418894d104a343436f86dd005125464a8893e9a3b050c1a24d1b8a16190a68cc0630175345e37486eb0061345652d87b49a2708541a1482f905e00e2688c44d089e0f641ff4d0f8b760d6c3d44d0d8f4e1e941ad83590b7200a2685c5ef0f853426035835b0581341e08382c09017202c01c482b805223f44154d058dae1e9a31cc6390ee9317627a8c5d181d340e09e83d29a032c444754ccf999e1d3a67fcb8b18c52006400800694e70a040148a73110522ee49d88ba9173253445c4cfd86ca1ed2476c94311da154a67dc6a30b221e7267cc057021e022a67bc17b034533d600d80d499e7060c0c0834299e3006c2c880d899df1b544a8c95312a21e9a676c5910f3533ae11f834299d31cbc3ea4ce78e221efa672c21d0685338e2f2856099c318243ea4cdf826e04340b34cdd8d3e1e5a493c34d0f4d244e3a789271225336e1e983cd022e059a66cc6a31879335e351879a99ab10c42b04cd3828e0102668c7f90a1a1dca667c7a7199b2c444944a79811e0ba237bc34b0686044453c46f58dea00bc37b4ccb8502332601c882f110122fe4a588be998f06f41714cc583860baa661c02d00561be2660c5cf0f6e32fe2d485a7049e044454a8030997b106c3c28c2d0aad322e4aa89050b76322c3d44c1d8cb6307265dc779190e1f0265cc43909a613843b74cb78bc2177c01845db8bb617740184cb58bce188c25f854e99670f041d882e2996313d438086d70e9d32be16982cf02360222656c395013e0b92655c4b10a1d32a634f8c22926724cc3be4ca78e5a0e8c3e74ca58af22cea651c56f0a7d32860a28568993f0ea43e84c9d822216b2417c94b105d326e1f3848e969f1df45a7854e990b1c946424c998072025441a89251091325e14e82be992b0aa4168481980de20644ac4c9385620baa472c94311c92fa65f4852898df1d3c63789288a9b1534226484d92862132643cc8712c932463ef8798991f1fd45a348cb9286232a646c56d14a1322e0808620991301f41684c87923219a2642c7e30f99320e3978c81872e1f5263fc6c9069531f615a80f498f70aa43c04c798dfe1b3263bc31b079531be4a98c6e98eb153c3348c73923223ba56fcadf0f7d31c61d882ce98df25443d2492d925e24b2636c41b09ea11225cdc785173614a2577c2af0f01239e4738aef058131ae383841b18d32b0c3df4833906600e2633c41b0aa931963ec8bbc9213242c4844c638dae1e9260cc00b01e63062630c2b10f011eae58987aa98bf0d4c3d44c5d8e9e25764ae892792be249a62dc7450d95316604180da98af2e2c3d44c5597161efa629ca470f0d31461a98bf0989f1c1c6214c4d9622240a625c2b30f013126380864b0cd1311e36a87b4988b01f416a4c43974e1efa620cba7184d245e38387be902b245c40a89630f7d2aee55d8038987f30e44a08784987b15e43cd4c3b80de0b0a61cc4f50c3d30de4b18c359286245a619c0a3060a)) (q (ReplayFast.packedGroup 6 0x214c43a865101be082c19744c387060e141c087a1064616d462f8955129e256461a8add121238ac17682f105de25fc71686210f7e187c0a684c3079e0f4c417824710ba0dfc07b81529c5b0e042f285e90f7a27ec05182e505d215a415982b5001e069c20884350ce2287a715c5b518be2564484894f15ba255444688e507060e1414e8353192e37ac6d782c1031e01a41fc8dfb8bda37ea1fcc82f07f229220e5c1cb134d37662e787b31bb21eda714cd670c3d389e32b868e9c4b26b438389a896ab1a4c5aa4e239c2e2e6a032c82f1492374c0328e1717c90196036806507f32fcc1fc88009c4310bc2b44e1f845a0cba70ec5e91bd9072e0e58a009c37127c29641cb8396285a70ccdd317da385e28c851b100138560268096922f17a448b4e138302087a6bdc3851af538162be8db89bbb1e2449f8b451b5e37ac4a38909127a2b740c78e071c0a0e141c187bd1ae1072e6ee81cb1431382628b89fe91b30acc46c41cb8396263a6dec0a31c11072e6de81cb1bc538466fe85691c1f181c0204e098af610bc2b24dfd886e01026dec1cb053a263c7048a150f1224fc4a2893d128e2d1440b8add121237ac6d782c300de076c1c283831ae217b44178a49103e21744408bf31ba6054c31284ef09e6005c6de4d719bfa054c6b841db853a1e2449f8b45058601bc0348daf1bd6251c484893d15ba251440b889d0f821f0c2f785ed04b2380c4178a49103e21744408bf310aa374c0a980df0c4a0cc427784f302e2005c14181da9c1b15ec6dc425984b209840ee4e0b84ba21aa704c29d031e064450a8789127e24f44a38aeb168a2b744848deb1c0a381c3de8385070635c46fe815300de380c5a48b630e2a187c2d98dcb105620b6459852d07ba20b2701c789127e2bac7014e078f1224f456e87c30bda17bc3e0893f168a37ac44e8aeb031e0a74703889d15d606440c7829d0b66374c6e5882b149222cc38b871b04ba20b41ee8329057a14b2703ce011c0e146429483dd1165381e404880510b220cc06f825d066138163c4893f168a37ac49e8add15d61efc3e085ef0bda0e0c701c82f106629245f98dd307f22014700c51b00d22f921fcc51907f214a26ffc4ef089137f642e885f105e374c6fdcb490c3d366e6f8820a8397072c4c78d9b05de37ec2f48d849bf70bbc5e187bf12ca24b436a8acb178e25dc50985910e9e37e627a89d08397366c0e54df581ba16a26f9c6570d99366e5e18bc5178e296c6c0ca130e0628420e5c98f039617942f78d811b36258c4b2888d125a37ac6d78c97069a1edc3da85d51be536060e585e51b02366e3e08381060e2f0c65f87b1079a092453d4d81931e06440e585ef12c62594446892d1bd62f0c6f98bc58baa2f120e5c98f053a1efc4b1888d1b5e37d40e58c9705860d3403787b70b6236046c2c9771b8a27ca0e5c3850f7e00cc4b1888d1b5e37ac14e89671212258444e818f1786072c3db834d05820cac1948069024618842d9852517e6366c43f41cb853a1efc4b18967121225944968c350b6217546c086d513e62f1c52d8a13142230e43a889d1039615e46048d85141d37d64c787bf1bea0ddc1bc8963111a37ac4b2892d1be629ec3d94df5931e1efc4b1888d1bd61edc3da85d51be937de2c88d849beb25944968df38daa2cfc509827d8ea21d3c13e8d669be31464328887e9bdf197c10986cc9bdb145c2a94deb853a0d4403882c09bbb377450b4de9827a0f4207dc2c101f60caa290c52111651afe00981e0892f1aec24b86be9bcf215443b820b065e011c06f4de58026113a6eecddd13c5378e1788a149bc3309c5094ddf966a28526eec5cf0f6e1ecc1918dd9997e0de457c8a95096a16b46ec8542900709744014cbf8f6e32fc3d94d839afa174c2ea8d829bb7136c64d4cc19bae0caa64ec5cf0f6e1ecc1278cc1193a046c0188a950b5a376602b8d4a993b093c2e7853f0a86161425a840900620f9c64e4dd7914625a26eaca030e0e281a6e9c5b70b6629d26e8c2f11b5f0a746d74dcf89de113a6e6c3dd07f9372e0c7819117f9213e466884e95e30bbc0378af117d9372628c851b0ff9371e2d98db29b8b15f45cc4dc38ade2b2a6e0c4f50e061d3a6dfc56f0f2936f614181e29b7715c46dcc0a30ac536de0a986249b6b06ac0d48a4a9b6713bc30f4db181460b926d7c34f03220afa6d6c1e303c205ac0d84dab944a13d44ea4d818a2e258c4b388e5170a360443f4da99212187a6d3c9e7184e27a26d2cc6b13b5368e20d8c749b430c7c3cf4d9f92c21efa6cec4e10871366e43a87fd0ca2082a6ccc27d0ea9365e1c2838310d536563bf82e49b270bc43c34d9193f20c1c4fa8d8f8d221e5a6c6c29b1b17023c1724d8985da0b026c3c5891731361634b879495770e0c3df84cb1576108a2f0cd7d0bc2177c6c1ca5b15f21ed26c0c9090a9e22dc30f400787fa001c45e48b787c212fc295852900d2111424c88b69aff0a744594d7d8f661edc45fc37914b522de1fe88b7117e1ff432784229af70e0c64c4d798566071a6bbc1531aeb203c4304d7390ba054a6b8c621169a16cc4354d6f841e1b3a309c6110c2601026b6c4d509be11ba6b5c21d0ded35a65048a2d12fe188430f8151029e359e27984ed10d53596042837305a1358e17a801303c5358609e81669abf07043474d5d843a) (q (ReplayFast.packedGroup 6 0xbb417882ef1bbe1f0c4b18961111a2e1444e832b06522c4414e835318be343c3d385b10b7208b47228acb1bc7378c4104e4592fe209c407883f10b239146d989fa9c8b36ec04a8e418c1638563038df5872601026efc5e91bbe073e0e7897e90af03ec42b403581f600d265accb501f70a741a980fa90af0a741a9803512aa253c446889b15ba0b0419587c3008e17bc06f8857107e36440394035853a0d4c62f87a70b722b4465a87c312c625844b3884d111a22744848c9705820cac1948a7517e6203c0c780471c86236c43a8841006600d4095812300e6082c36b8623017e004c27c4de397e6203c4138853108236ce724807301be0b14095818f0aae154c1ef880481f7343c4aa894f111a226c07d4a459a1e29146844d918bda17bc14e8353196a25544a7888d11362b74160832b06521f040318802996b17b42f7829d06a6317c3d385b915a229d44158a49124632d43e0896312c2223444e8e43065532d638b870f0dc92b4614e8ad0802f005c4c74b4b92b2242431049498b7236ca422c9950d22264230ec84510be29240a98948812b15c430e40518aae153c02880948d6b17942f48dbb1315133e1c1838506a61ad43c4893f127a251c5888b45113a2b744288c5f1a1e1e9c64b85b9046e346453a882b0f7e292449184ce8d6b0d4c3c4893f127a251c5888b4515ba242462f8d0f0f4e325c2dc82371695005e26181cb002e1ad44f182ef159616244bb4bb5808a147c2a94b4b94ea06c452449498c4632d425f851f012a155a438c2950ee91ad60e584c31bc6005a336c1910589187605182e5176a0acc15a853b07ca003a22ac6cd04da01020e7c5e50bd236ec4fd40179292115400b8353053a223416080631a12325c0c78daf10e20e0c1c281cf12ae253c4ac892111362b7448484750f7e18747218bf3065e21d472a882e8c3b1efc1c18385053a0d4c2dc8dfb0c42187c01c8a490172359c43688851ca2379a23ac383070a0a741a985ed0f7a20cc524880514ea379c23a86dd0ca21ae20e7c353053a223416080631a1201846d78c9707060e1462f87a70b72390c5f9882b1c9a20bc49185ed039e0cbc45189690f7e133e4128e44839f223468485b917e620bc2f68875101e21242d8818f186a21346e1820b10fe209436b86b50a3a0f7c3df809712ca133c30e80bf039e19b44f18ca31b21005e4468353053a0b045a589591212005c2dd80ff0c4217942f48e591bbf2b2c410c56f0b1225ca00bcb4b12b224244a78add113622346d78383070a005c0d8c5ed1bf62d242dc8d770c45005e1a9888d192e063c14e82c11b5e21c4414803910662924420886110da22144108a751bce01cc0a985b90096189443f8d6709de192c141801703612d2e1a9888d192e063c14e82c11b5e0e0c1c28c5f1a1e1e9c2dc8e4317e629d4407887510be21040a98073009620bc43f85ed1b860cbc45088a3121225a45a54dc38d66082a22ac89f120a25544b18ddf111e2224448881710a237d462f85b906a61e9c6878d190f7e2e0c1a987a70daa317c2dc8d0f07060e14412866716922d8c265870d0c4611543ce81910466370c6c88557016a078a3cec82b12461b9222ac9e7060e1152333c383070a20a452488590ccd115637f84bb16c61c344f289e90cae1a44343876b0d961e7425284550a1d34661c18385053a17b42f4861b1052292442c884914ea08b419780df1c2a34626facddf111e205c444895518be16e42d883530f4e343c4b1889f07060e147208df51c6a1efc333cc5f0b720d4c3d38d0f07060e1414e8a75104a06441168233065e037c02980010006216c33386549cb325c470289de9bbf255472749499292377c4aa4e578146035a72ac7150415394e1828e2c9ca31c4414181b1836207824a4cddf1292393a6fac383070a0a741a985e50bda292453a822d1bea0cba727c963113e317c2dc8d0f07060e1414e8353192e36bc721818f14ea20ac1978a4910fa17b410588250f7d391e1c183851c8d393664b8daf1c97063c5344e498a3e01342a94e478f1224fc5a28daf14ea29242f68e348ccf199c0ee4e458e1a1b92721c29d1b5e0b04407804710b2037a4a4c81b12921e2450a4e3592c6241442f8e3514912ade55b8dd09c83258c482885910a620a442e85ed1c6b2d240a98622898728640e584c31c6a280271fc82b10fa082a35bc29d12aa253c446887f11360cac19481770d6e082c011819101be01a41624e3d853a0d4c71d8b3312c625844468b11113a37ac6d78c5f065616f471b885317e538ee14e8353105220bc42c8e3b18be1e9c2de85bf17e62b466d7822d15a2222271dc29d12aa253c446889b1c6e0caa71ac29d06a616d462f894f11362b7419583290f821f0c12e8e349c7301c41624e358bda17bc71a898e9c6f0a746f582c100d2037a71ac5b518be255444688e5053a0d4c5248855116e037c719c0711c570b14295818f1c2d22de28d80690a55130e0e584c3116e280241bc919106d361634e879c965b17c45964ac38be22b0c5b148b7931e38ac17785b518be253c4ac890912aa2e14472829d1b0a17a428b861f0a9e22dc42d44c3898626344cb85b51026317a261c383070a130c5048e3185e21e1c717c2f1053a0d4c49f893d16222d1444e8c5f0f4e374464b8deb0582128c0c780690a4a2fcc413880510b6) (ReplayFast.packedGroup 6 0x278c2db85b3142a01bc17787c307060e143df829d0ffe2adc49f8aeb168a0b0c0c7810b10562d8c38a8dcb10592abe3e18383070a1efc14e8aaf13da27ac17887ef13d21c343c38829127e251c4308b451212374468c8d0786a2341a68cc1531ace188a557c5b7155e285267cc9090a9e188c1f084f515752abe3e18383070a2adc55741db8b620a742f285ef0bda076c4cb89890b4e16a406e8cf91ad225ac17987ff00de24fc5a2889d05820d3c6e98e631a321f026b4c5e9131617946b44d1986620cac115825d15e3374c52441db83b62bc44f14b6f8f7a398c3a784a314e92bc617785ed0bde17942d8829d15e228cc2d480dd1a321f043f78a2d0e1e29246e9834f16de36ba68ccaf10b6616dc17786190bda1ef47318dd30fde0d3c6d78a2d111e2224448827f125a226c4288d190ea5076e2f485e50b62076c4b88d7113bd35a605185631ad215a20edc5e90bca16c40ed897f13f635c605185a70b52158c2b48cf91ad315ec1f584d9004210ec051830501aa0eec6f941db8bda2adc6e98e6303b52bc62f685ef02160e0c6d34015853a005c00a8d710f860e141c18af11332265c4c482f30ffe01bc3f7893f128e26545a289091bd60b0430f834f1acd2bc63e18383070a0bbc57889ed13d61ffc55b87ef127e251c4f48b4512122fe47144af185de1f0c1c183850f7e0a747038a330fde28b43868e6310aa35a41a781911b5e2bc4444851b1c2e226c101832f0046037a6b4c2ef00de02bc6b4890511ca223470c8e2d831e0b0a703c7ff0216251c4848dfa9ae3263c6b889e297f30a741a88bf89ae335c46d38a149bbb000c32a4da780de0bbc14e87ff127e2d1470382c29ae317bc2f68383142a042e03782ef053a1ffc55b893f15d62d14161818f00c9005600b810b1332265c4c4896b002a1f0c3df8381070a0e0c37f83050fde2654613870d0e0e264c417899110ba195c6f98ddd131623945c28517116e35ec2a9401592d617942f785ed0bd2262c05185630ad215ec20889871ae21f0400a87ef1329005627a870f0f0a20bc4a2881f119a00542264d718bd2262c2f280a30ad210441c087bd060a37cc17487851322069c4a289190ce1042e00b810b0f861efc1c283830dfe35c44f689eb05e21fbc4f48da70e1a1c1c3c3882f13ca2cdc42e86571bb935c63df86ff0f860e0c1c283811ae228cc4bf83050fde28b4613870d0e0e289c4178a1f10ba195c6ee88e5170a22dc6bd8df31bda27ea6f9c0a305ca0ba466282b5038a003c70884351605377614e889f120a18840a980f706a203e452d832f04021b326b8c7c307060e1455b8e67155f364c4a389091ae1042e4f1801702161f042f485e5053a377444688cb166e364c519897f13f6028c2b185690af610444ec8aaf06a201c46f582c503b238b42264aaf9bba2cdc6c985e913f625fc2f280a30ac615ec4ec8569082228cc47288b7119617b42f7829d155e240c3f7889d145a1c3c27a8a49089221541fd80df14ea0d3c1954ddd8dfe17a42f2829d113e37741a88e6706520cac519897f13f6080406e80a30b5216bc2b185690f5a174c1f584d90af610ec6f9848e9bbb37740ed897e9bbb2414557c5e9155e076c4fd4aaf8bda17bc2f280a30ac615ec0ed8a3313b21fbc516870f09ea20bc73541db85e237740ed410b9ca6042c5574e53986a2cdc6c98e5312fd042e2f48e6712fe042c4fd4e6785e21e245458dea821701c41a883810bca028c2b1857b00420c14051856901ee0b9415982b5011603540a6810b01ba16bc1f5800e955f24142f48e67004e2abc4fd82f11c8d2abe2f28ab712fe028c2b183050af62aba55bc2f1156d2abe48283830bda17bc417885d02a6189455782f114662764716c4f50fde28b2557c0271c8e36bc5578e2c9ccf0e0c2f485ed0bde399c4fe87ef105e39b44fc4db79ace36da736cd671cd721746db4e67870617b42f785e51cc620bc53a885d02a618946b384ef1cce39a64c087ef12f9399e05185630af6276c5e389d69ccb0d543d3822d065136663878d989cc70e141c18a489cc32d24265844c802f005c4d34e5f81de003a72ec7c307060e143d487a50c3e37ec1aa849d10d5395634e8ad29ae702c431048f79bf61884437c82f01fe35ca42bc97713e627446de8a0e82572e2c3e1404d8256013406f4017802e2862425c131024e02fa422c12d1c85005e00b8a0089870a741a98c5f0f4e128c26188030206041c684884b0181200e2e0880f11ed130e0c88daf046621bc0f141cb8946170447c8ab70051005e261829d03960d4c00b88571312200c1768e550f86258c4b08967170a2cdc588889d1212317c68787a706560ca42dc822d101e21643c2899715a61e642b785851316261c72480df0256048c2ab8623083613d44224e5b8b121e6272ac2ed0bd2262c72a8b0b132d395617986b58d6a25aa401c29d06a603ec40187c312c625844468b11113a325c62f8329045205b42dc8e51904e391643381929c1700cc105480381f60a741a985ef0bda382c4aa894f111a226c56e82c106560ca43e080471005382e2f4898b0bda17bc2f280fb053a0d4c62f87a70b6216e430c8ddf0f12265c2b78ca31b7e14ec2b0806107e6104422982c1130e223c46684489bbf0a7449f893d168a227456e8c9706521f0411b8e0a90af0a741a989e310ae)))) (q (q (ReplayFast.packedGroup 6 0x53c4354bff97fe1d426e5cd4b0b5919b614e834f0cd9369e00b80150fd6285a567c3e508a61022267cca30a4216a20ebc1d70b4d005650a8a01002a03ee178898e802b2b3c00a84cf0f862ccc2f7878701f60d4c49f8b1118be1e9c2dc8dde98a316d46284d75872637f26b8c5691ad310d40074d59856a1e02683c6210c3e04940a984f31ae92e4e6c98a3292ff196c00747ef89ea30e40818622802b005436ccba71429005600a8a0089df13c436c874e839f0acc085c65f0f01019e0098bc1017e018c04b4015802a005c19180670f861efc1c086ff021628cc3f78a2d184e1c1c5138a1f039e25fc18284ee91f7100c00744ef8cae13ba0e7c3230f7e005c3f78a2d0e0e287c6138a270dfe02bc47d8657039d2abe15a82b3124b123400748fb8fde195c2e78781056a0acc007848d0da6237c2d6821f0a42071449989248217285c085898e89df073c32b85cf1be61e0415a82b3001e355c246861503af050c2d641cf8b9e169c2d48781091a0174159800e82170054033801703ae073c178810a839f005c00a8067039e075c277484382a620a443044ef8f860bc41c183851b2624fc49e8947166e2d145c1890906a2391c277882910c2054c311849b0c4113be3df84bb09962d340a9885d10860144277860b155d075e0eb88fa96df004c7304aaf8dfe2d8c38a87ef144a287432b8781056a0acc00784350082262e0e2868e83af0bc43ff893f128e2424428893d17062514466892d156e1efc37f87c3184e1c3438385cf168a2fe41c18385053a398c6b38a750c3e127c2518de50eae262c4e8856d0a7e018450782c31592075c04780bc93172d145fc8e630b9e0a744f98aaf00c2262c29f4aaf968a0b0c0c781d7017a265e04888010a3a22cc1f0854e9317398c53a84910b9e02bc2a18d591315073e0338015039e005a416c1bf05c5073e17887bf0dfe0a7419185cf0b4e16a40e780af0ffe24fc5a2882d0a42150c1f384a711f6309c383898b881211442308987941e2e4c50848fb8fde284a290c10f00ae021a277c7ef13f1073e17881cf02171e1c49f8947168a24246e887bf0e1a1f0c1c183850215073e17887c307060e143df829d064639a43c48ab7127e25144a38b37168a2334484882d0b0e2abc1a88e471c6a073c277885d0c3e20bc24f84cb08910d463e18383070a0a741a8899111ee0b020e7ca7502a613bc311410b821620a44c888611a31019e00a80170bca17a40338997146627ec2e785a70b52073c3e087ef145a1c0c3838a27143e12142468c8d15f21ee452d8409021e150a0e7c5e50b9e16a406e85e913f617b42f783830f7a398c0e782ef0fde28b4290829d069e09fc6d7888f111224b444d8e1f0ea1148617785cf0a42223c448892d10a2341c035815101762f0404789d90ada158a290c2ef015e173c2d4829d06462fe44168a751ace15b424889d915f2004c3dc86d504fa24ac46588fa80cf285c03382f30f1224fc5a28bf9128a24b444e85e90bda17bc2f28015053a005c19185211316173c41685a90ada03744c38b6f0f820cc4195822b04ba0d3452480390f7229d444286d50fde13bc140875713292dbe2f685ef07061ef401c88850fde265427a874f0eaa08cc140452180ce0bcc3c4893f128a233400a8017156e2dbc3e082f3168a2fe444e85e5053a0c8c2e7882d0b520374198832b069a1ee412e85e50b9e169c2d485e90bda17bc2908a490fde21dc4fc870313ee082c2468a5b02d225ae074800e8a4309742f485ed0bde148c2b6896b0e06292443b820b000200140bb852092d72abc2f685ef0bca29244b58a7496df2adc1798789127e2d144a288cd125a005c1798bf90bca0a74191882d0b9e1ef42f485ed16de398c3f78a7513f212442798af917fe1d3a5b7c56d16de173c3de85ed0bde398c683c27d14ea1b542488cf995f21ee25b7c5e50b9e16a42f68aaf12d6365a557c7ef13ad25ae057801309de23ee226844f08220fcc2b485430152043c043482d8b9e14ec29f85a90b4e0184087805701ea0f9c25382c1007a0d3424786b594b61ee2033c5e90bca00544b58067002e1ad41788d93127e2d144c88945125a227455b85e50b6216a406e86190bd217b42f78523053a23ec3e0833104ba292441e88770fde20b4381820b0002063c03982c291f717945b788fa93230a746834067802e17a42f2806712d726046dd89fc80cf17942e785a90b4e03742f485e500ce262c6dd896a80cf0bc46c9893f168a251c484891d113a2adc2f485ed0bde179414e80670f820cac198835104ba20a44308db711f71fbc41640678bd217b42f785e507061ef4731882910c221dc239829d0fde20b46db8351192e0b04197818f00c2019c10585431002129c32886b915f22ffa416ce691b7627e200ac0151401108e7318b6f093629d20edc383070a2bac7318d7b07f220cc4148a75000a230c47d85f50a2e155445985290c9e0fec211410b8f860e0c1c287bf0e1a20a4430829d1a3223dc1a882c0802b0a7400b801503b61f0c3df83850706042c4cc8997131216dc3f789950e1a292442a8dd313220bcc3ff8a8b105926463df870713221f0c1c183850e1a20a4430838112d6054c1828df31316145c3c287bf0e0e1f0c1c2893f127a251c4598b8319f120b61a7829d0f12325c71b893f04522274197410b955e) (ReplayFast.packedGroup 6 0x152e356868682eb2d14178829d00262fe4703815509e202fc033844d132e152c0c788b302ea077a45bce1f1079108e3aa834d04f60f2a0edc5f1168a2bac14e8deb084622dc0ed4e1f8fe2285a705c41b1bff19a43bb854e9be736dc6f18bf30b721b843d24de38b76377e1ab87a89b9f0104007882d856620b26e6c4f51872252431185bb1bbd0ffe1ff8dc39176209a6dbc3551b671b8c3d34d7392c6259c4728b85121230846b98dec989b31343d24da7905e20cc4408ad51b4e36b26d4c2370f4d369e141823306aa1e9a6c8c5691a3302a40074cef872a37d265ac64f035219aa643c53b17c30f9c5a5c4a7081120f641e89a6948b16a4481c5210a8523de5a58c5e914316c429f487b8c3e04a4312487789e612843a7483f8826018a41ec015143120862b6853a9003381c52447538b9e14fa23ac12f08e91ade0978e3a87eb05dc6e143518b7a16fc2678d96836320ac43e8353053a1d4a01ac3531112206c56e895b0f7e317c3d3870d0b7a16fc3718d96802b280400a898e802f22141408754802b369c00a8017006a06c43fa835307ea17bc2f683510b6a317c28dc94f15ba1f0423ac29d129e226c194825d0656255444680391052292443e88590d6e146c70b80df031e38e21a8c35107ea17a42f28e5887eb1f0c4b08b1118be16d44f1435186a21f0c177829d148a36421a8c2ef053a29141a9896312c22234588889d03b22ac46d78c5f0f4e0cac19489e9031e16e436b82039056390c43e8e0a83b30bbc5f041b18fea06c42f285e903b20d4472c85e50bd20fd414e835318be2554446894f113623942f68383070a398c41988551c5601a403880df065e11d41018e17100a21fc1ee852888eb317c1c280710bda0e0c414886112b224246db43f59c3e25f21a8c5b51cb1076614e82ef148a0d4c1fa829d05de29143de85ed0b7216d430c847513d106c6400830706a220844ac8909129e2b743df8955170a22341c183850362008c33688f7070216d44f489710e1a1c1c73189e5107a37cc0398bb513bd06c641089591212253c56e87bf053a0d4c4aa888d1196239441f89e30362009403882c503b2063c43b887b1bf6398a43dc8e51172385c43f8dcd0a5d21de730852b1c2e398a0d8c383070a06c4422c8430c4120fe2dd883e86a320844ac8909129e2b744aa888d1b5e0d4c14e888d05820d443df8383070a23dc41fc5b90b6a365c38689e890430e0c1c2835318be343c3d385b90b6a27a43718d97101e1c3443087bf12ce242468c480187060e141a9829d05de29144008955129e223444d8add15620b046d787bf031e01bc4f48c270e1a379c7314801853a0bbc522838306a6317c3d385b90b6a27a436b86e31b2e20ac386887d0f7e258c4b0888d113a1d4e55888451205199e38c8419190e2d8a031c51d0a9d00d600a8da7002e00d403185e90bca25dc6dd89f2899f09fc371875083ab1b843a740638bde1fd41a9829d05de29140ea84cf196a25544a7888d11360b045588daf06560ca4031818f01be216443d8add0f821c3c381820a899f0bbc14e8a4506a6133c1facc5f12aa255c4a7888d1242226c1608ab11b5e0fd2267c7bd053a0bbc52285ed0b72186423ace631b2e381c13f86e3111e24b43a943f580c6063c23a41d5853a0bbc52280af0bd217b42f289f91b2215bc2b08aa91cc6104418380a90f36133c2d885cd0ba2317c043803112aa150411388cb07e6114c53a8dff13ad073620d8556830f317c07ccc4d0c3d00d600a80170fea369c1fa80f912c625844b28967111a2e1461a8b11113a24b44848a13060e0d4c3d386e30dae317c2dc85b11a1e148c14e8187006a0cac1948de30a7e018416281cd03aa063c33387070ce219ac3aa864d09da13d441388c3100a392421046678b6214fc03082c5031e148c30e8755104e203c41f88591b66200230ec70f1c7d061e1a987a70dc6317c2dc8d0f0702199c1c1838514ea187207cc3070f860e043df87f51426309c38681871042199c4aa894f12b2223444d890907060e141a98e6310ee22842dd862100460a7407f80f9058a240e197818f0415228642186210b6216e429f80610cda29d2400c4f510ad199e62f85b112ee02544f94187860e1fd450987c3184e1efc386870710022e1437f8383070a061c2c4878f12f625e4414865710921a1c2088050830f199c1c1838506a620bc42e879b0d5227445088e290cae240c677818690031efc38687c307060e141a9890512aa343c3d3874b1086188a333c8f5141d0fd600a80170fea148c6d38353053a0bbc52283f512c625844468b11113a2ac41608daf18be00d43d3818f00c2018c2d885b9070a0e0c6518e4317e60cbc43a8dc3041622cc36b89f90a3a39321fac0151b4e005c3fa87bf07ea1c3461388a10f850fd63df87c3053a0bbc1a983071ca6275c0098667111a232c55882c11cc2063c0318e631002381c1fa8dce9143393c44682ef1562063c6d78353053a0b041c18385148a398c6b38e071bce16e46d488a09c9f0e0c1c2829d05de29141a9895518be1e9c41785b90dc62fca333c89f12aa393c4478889102e233473086669ca723d45098707141d391e28b854e9c6f13d4383874e9c6b164434b830d0f3538a627a86230fde054a70fce0513f1386627a875494a315e45284e0785de2fe46d78a749bbf)) (q (ReplayFast.packedGroup 6 0x25844468b851622227462f87a71b6e0ca419586e10dae03f4407885904060bbc4b88b6f12e500d601a82ef12e225cc476896e806b0a741a9803512aa253c4468add13c6076432a8972806b0d4c3d386d70dc236dc62f861d006a25c44e588271b2e004c45d870d09d61efc5748d1089970d4c14e897d13d227e44eb82ef03b2145c57d8013111e222442d895512c6205c5c187c30f7e153c1c283830cca132c6d341b18c2e200a01ac35318be1e9c6db86d70c3a1b841c184f1006a1c340d88dd70f7d18761c18385053a264407e888f1112205c44d8add065e1efc386874d0c3a082c01c887c8c3b063c0b881dc8a37019c30e883c840f146c28b8353053a317c3d38db70b7e16f436b880f104e29d442c8a49119e258c4b08b8510fe2274194832b040e037c02680030aaa106c41a4cc180e2365a5c9c353053a38f47218cc1119d1ade1a9829d11362b7419588cf16661ada55bce63053a38cc6cb417790aa0a7401284990a5e01a46f380df02ee0cba30ecab7142a0d4c14e82f10f0e24fc49e8b11168a227456e8c5f0f4e36dc15f88cf13221b8436b818f17260ca430e87c0972726440d84ab786a60a7430b8a2d05e2364c55b893f127a2c445a2889d15ba317c3d38991094620ac49186e517261ac619486b10f812e4e49f8b1118be0d4c3d38b4505e226441c283831c5e072a5b7c04d1bd923b628b865512c625845c28b110a9e105c3364655806a145c3df8c270e0e1c3432a866d00d225546bd88ec91a70e0c1c28e309147028c5a0420381fa0d4c558818f0405213e213800e8cdb317c6db84f08cab398c1a9829d0cda0b140c784f118be2554472887f0a5e0f7432a44f18b7e16f46cb44ef9146256a033c067131d08160b2864080cf019c41e820509de28bc2788aba8b87171429f44f18c2e163c2c085750b1626044f689fd13b62bec03785f30be2258c4678a4910522184278889115ea21445f78bc102060552278c06f05de37ac703815509e20fec5e0884f1bc913be30b8a1315762f3455d858b0b02163c3fb85f30be2185c5b787031726223c4448891125a2b7457a8851119e25dc4f189d1149201bc5f784ef11a62f0408185c297272e4c4b1897713c62bec4e84b938e06233c4bb89e313a229247038afb125613ba5b7c17514212bee009851700de0bbc14e88e5109a223443f852d017a0b0c5fc8daf07f60f740488e4a92d330d445bcb851c150816033883d1426285c14e81db116e2bec4b1896512d222344968abb0b1e16042ba8a110e0608144e8897713c613bc1778bf9104e27cc6f88b850a2e37b443f80910ca6201257dcc2714212aee3fb8aca916f1fdc0ba48578f7e309c3838a1a83b71fdc2c58aca80cf019c4c741759afa177442b40bb8c0217fc02040678176008445b883d00ce05d40ed8a3282eb20f455d8174932f0c9c3e0498780de2f02467c38310031c3c3e0454b82ca0c141e74175907a05d450a4413919e22420bac02105e21e1c49f8945127a2d144668add0f861efc61386ff0e0e1c342a581750d5a17846e882f113c637ac4e889871b2e104427883fb089105d61788787127a2b743df870d0f860e0c1c28c27127e251c4288b83128a233440b861713aa27dc2098a49105e20cc4bd885d108e05d22a5c2f10f0e24f456e8c27132e1ab41788787127a2b743df87070dfe309c5c189e30a2e153c208898680cf28bc55d8a2d05e2275c3c3894710a224f456e8b83128a233449f8b4500420a7430b87c30f7e0e141c1854b13f2104c4be8bf916de20bc419885d108e0554033441382ca104a2a5c7bf0dfe275c19188010a9e22cc208841b0c92152c50e40bb916e02ec50b883d157717941f048579afa34541bb85da87c3172465f41e38e061f020efc1e303be0954141423b8c9622ca05dc8b71426285c05d83e1142908161a7819104fe081436d823a87c3110c14e82f10f0e24fc49e8b8315ba1efc6138707132e278c42b87c3070a145c459854f07c22aea05dc83d142a0bbc14e86170f0e24fc49e8947168a2b744288bf90f861efc613838507061c1c386899715f6278c7318833105e01bc423885d058605540c780bb1c2e025c6ee88b295f70bbc5a28bf91b5e2bac4f1806f17de145c70d8d96932f178450848e985e22bea400c5171bb227a2211c5771b71076e5c989db127e251449e8947168a24b44668b8315ba21444748801130205940ed89fd082715dc61941db930205942f282f1168a36bc44e8aeb145e276c14e85f30be2076c3e08ae50e061c3c51488291492216421189ed0a2e37ac4598a7509e20fec224852d082601a432a80df02ee0cc2211c5830b8a169c31f848b090a14420edc98102ca17945a2829d0c2e0e043de81db13da0c142c185c501b618fc03084e708460b02400c2f11b5e185c0098bf90a9a27f470f89970f821c3c40089ed00de2f04094882910c20552400c0130bca15ac2b085630822023c22680bf09e204a44004e1f96921324226454d97f2004c6d785f30be2265c3e0870f105229244308e0702aa13c42a680be932f1ef46cb84f10e9e12846f248e99726251c428893d15ba2e0c4a288cd102e24fc4ed8a2f1466008430b87c30f7e309c1c283830dfe1c1c386882914922124430817513020594182899713fa15dc474499794420e0c1c28829109228a432b80510822) (q (ReplayFast.packedGroup 6 0x3c1607983489e0702a42b44f018efe0c0c1724a478b6a291a77fc53b1dfb150c77dc0770b352fa636b8be89df324644b28c0e9b47145c6d14ef78b6a318a77ac3e908193bce07985ac9de332c42da89291622318a777c3e908113af61f48ebc9c5b0a7c7164eed95ba2caa775c0830a7d3ba6237897108e121b643681ae9dcf0e2c772810f14a93b9617d82d09dc70a5c3b64ee18d3e2c5a5a5ca4116953b7e1738e7105c93b7600580889db708743684ed985a60b3c08d8ed886d30d9c1b480309db3093c0184ed784360d0c13b86cc9003095c4004ae78d322b9a6ffc7a50f521b841ab8bf2955b2ab45c18dfe9dab182c07785a89da715bc29d4ed1896e047c01845dd8e4e17fc27245db9da217742ed8b3f06da1ed2768c7b70f660dbc59f4ecf8a1a15fc31e4ecd83761a220abc7f51d9a0f3c0ab80309d9b1fd414a83cc9d970d4c1ac8387114e2fca080c9490c3e1884274810110d53b263ec8ec78e763302762c50d0ff2191a23cc4f30b6611e2761c11b010d018e1ec80629d83047c08983469d7f298c69d4ebd896a102275dc587010d3ae608880f49d6f08fc10f4eb586ea04643db4eb3822a0f42758c11902cd1ac626086b09d5f0b4416a8317033d11e62f4861e87c72b1420e847907c53ab6286869308d505d63f881749d570c0c1c58d389d530e5c753c30305d13a9634f879e89e31fdc2784ea38cae1ccc6eb4ea18e5e1f3a735c0131bca39ac2254e9f827e02b274ec69516b93a6e2c587949d33182c2b14e978be22d8a74ac2750f9d3a4e13383d29d230f3c1e587670ff53a3e1ca80ac9d1b1c443e04e8b89ce09ec3b74b8f811e2e3a744c5050ed53a1e2da8c2a9d0b1f7c3cb466d8d3219b2741c64d0c9e2012740c5a71cff138c3654e7d8e6a18343ea4e7b824e04a43e14e798faa1d643e84e77860a028c5924e75814615dc5a04e7385d60c140564e7184e6071a737c2a1116539b63f18bf69cd712fc27d4e6987460d0a733c5b518bd39862b885409cb3086c1a54e53899219a2727c21b0da5392e10d83a3069539263f087cc9c871a643cd48e780de239c5f74d858fea361271fc715105d38f65a484f69b670d646d94e3b8f1230b66168554914b173c2a144778b7a1e921d5c2d307560b521edc3db08ed0d7640788a506b938e630785a68033006405e4e3386ca0d0a718c85b14c138be1af83429c5709ac14c4d0b870a342a0bbc2f302ed306e3f88c1a9c53126424d8c2a820b04240828c209c3f1c342f687be825f17c40974e1b851609e2703c5fb0fa137c61a9895097632ec42d44de783720e4c1744ddd90261e9a6ebc21b0d9936be38e8b549b5b05240a183469b4f0a5c0ff4d9b8fee2d1a57ac3210f31224618586a8911f106c009806f0a2e223c4448891119a2e0c57a8851089a2fac2958bc109ce17942d8814d1afb190c3c7863e9af71a5c6aac7eb0f2d207628b881c9a2b19ec1744d11872231363ef87d09873313461c4cc1874e1f3a634c85b129d2f2e398861c9763136c2d64b9381060b4237dc02d00561bea5b7c55516bf31cc3374afb8d3a11c2574c41d083e292a56dc37b06fa00c2568c36d06de32dc01884b50f652ade25a8030951703ac2d64a718a1a11ba4b8c3e50881256e1a28241069523f63a78adb0f0d23b609b863e91a7126c40142bf8ef20afa44dc5c30b8a14842d488fd0b59217618082e2909b15bc2b0483594ea1ada40dc31116f11d3630887390fa91ade26486b1826a2922336c1bd061607ea32acd651555194e3258a708c3b1dfc6aa4351880e20820e5c351107a28544698d93127e2c4462f83530f4e2d1417889910c2e072a2a6c11f06fd152e38e86888a5f14145d8451b8aca137c5b644f18b022b2a261c2831b59081e2e4820686a30d4410144758a16191a209c54b12ed0d465e38a1684bb01540434229852a1dc2103c7ed0f6d080e01a898e82ef01bc3ff8a8b058105be0b68229041504be386841718d1019e0b78192806b019c41e86170a3600d409781771576163c2c085750b160a741a9820305de25c44b9896f04ba17cc1034203853a0d4c101825d06a2253c44d8add065611d43e0435186a60a7462f86b70b7a16fc44481d912e617cc5c94177825e00d41a9829d0c2e1ef455d858f0b0215d42c5841305de25c412e866d1cc625544ab894f11ca2234496889b15ba0d4426781771c561b846604413853a0d4c101825d0826206c4ad866c88270e0c1c28353053a37ac55882c11b5e063c03484f10cda2d7c1fc425d8be213242608bcb12e6004c0ec84130899080e4b889df1396004c261895512ae253c426888d119624b456e854c82ef1ef43a78b49070a0e0c40888ff10660a741a9888d0f7a0d4473188e50bea145c43f8203093205dc2978df10ca601a4402420386a60d442678ab682ef009c0bb412f806a080c55d858f0b0225f44f482ef06a60a7430e8955129e223444d8add15620b046d7832906561f04599818f00d204bc12e88330072201443e8d9a8c3b0d4c62f87a70b7a16fc568882b12461b9414e84eb111a37c416080691c9913ae44f89630d61132e3fb8d86840700d41a9829d0c2e0e141c18abb0b1e16042ba858b12fa27a44fc89d703b201bc2f88afb112220bc4aa885110ba317c5e085bf02a900d61a9829d1576163c2c085750b16132c01a87c312c6) (ReplayFast.packedGroup 6 0x1fe423a5065895a12cc32348378c9620da831c28b20c30e4c1e9505f852e1a540fe46f394f60ddc2ea85c911620e2c07883cd07a20c140b3437b86f61bcc3da505d9762326c2d6505b976216b464d8542894b100423584a507e140560188aab20293ea60cb8fa8a0b312cc5554bb98a1a2ee2815c5711dd539860cd82d69ae3020c73047c997ba11aa309c14305620d2c68e8241044107e6304861303f22ef2309cf030c260e9c1d48dfc8c273c0c15a87d50d0a3f220fcc1f90faa184c6628d7083f30e9c1d487c9205637f4007865903f20b8434744ef86a63d5c277832aa0af028c18282e89f8315b47e05055803e07d2829c1b905d541461d48040a09f150449d8086a09b150c064853aa0971a6c2148a5283f3010421881f8a093027c17446138156184a6bac3951ae9411e6a48780a08b10d434750438606404a820c38b068940fe6b083d0a07b06f41818695206d40ee56490398152352281bcf831e2540d62718149153940ce3998731008140c639387290081219e4338826a05f12347ea502d85520bf4663502b8386196c02087391a5d40a60e290279bfa15a223dc47b09ca12b41f8502585520bf47c74caf995e0224015819e967b0bd4009878d167a02f2563c2f500262b1a811c689038a222a810c2450531134e2698438a03f160c7ec853ea03b07141d382e28c271ce439d804083f3184c2b4417d830605f40fc501b8a2e2d3a80cc4b70fd640641e883cd02320c7c0188243068e172466f5019896e092401881131d820d1413282b705321b9c11050178d9e1b2c0c4821e9c7f1c5c71f4c2d8a2e30b43c2501580fe0b42809c1bd05cd40463b3875f04a12aae1b98aaaa01f069c7b24ab799463b4c08d8ab6972f16a42d380eb090a00c25cacb95172e1644354500d8fea3292805c36d1a254026351858506630c2c3cd432d874e3f12152c331065a0a8c152835706aa29a240ac711102a3022803c7eb0bc140160cb82ce8de31edc3d986f115b536763448d9d0d15086610c8040a0071d94320500186c60d840184fff86de3ff61b680308bb71fb42ed4ffb84220d0a7fcc7210e460102536ca6d0d961b44138872100813fde11c835c9feb12844134ff38d261c9c216868c9fe317442e680309fd30bfc7f44fef8496068a7f6c24d05a93fae306860f00813fa632a8b929fcf093c12682d69fcb01fc188894c9fc71e144a38909127a2b7449f8b110bd2145c2da8c0f1a1e18845f38dfb0f8639ec13188429f070b9c3458f830d113f8626e8fdf8b5e2b642d38fdd82263e5a68ec1491a3913a620c84e908993f6e29f85430afe10227ecc5d70bb200c27ebc5cd0b593f5636886cb04e2087a7e9c6cb0d9e197c137821e9fa304741684fcf8fd6360a48bc91912ca245a752c31d0fea3a92639cc730aad1226006848904413f3607285a89f971a643444abd8d362af27e4c0a905d53f1e00580ac9f8b1cec3ea4f97827e3e5a2eec4370a0a17727dec1491f793f0e07583489f8310ac2b04fbf8e2226aa7dec1410b513eee0b286449f731cac3e64fb78d421dd27dac39b1f670e640204fb18292190a7d7c14500bd3eb631581631a2e1dc27d5c1b917a13ea60db81fa9f4f029c077805e9f4b07143444e1b82f2386c0d24fa3838a3e8618382e29f3f123421c4f9d8952123a7cdc5af0b4e044c07a4f998056178a7cbc05b01e93e563e88f830f993e4e7c885af0b4e044c25785e29f231344252851298932f742d785a7022612cc2f14837906e31227c7c1b905c53e361a58181038d184630887350f993e2e13b87409f1311b423784ad08193e1e7788a109f0b1b54365894a9f0705145524f81803607fa7bfc27500813df6055856283970aec0e54035839200d2101c7bb0405005615d801492730ad449c473f821e00c239ec73d007e1cfa765c35b1d95072e0e481ca806b1eec01a42038576080a00ac7bb002924de1f489369aaf138c6ab4c138c96304a6afc65b1abd3b6e32f8eda9ef71cbc7134de78606379a7bcc2b114b90fd611683f49c2709b47094f2989b23ca275bc17b1d6d3dde23684d308e1222e44580409d3f016c74f4f758b6a2fc27b9c9ed146e38744fe4f7186ca1eda7b7c06105a13db615b8780820339ec080491389ea1c044898d3a9ed70b243c04f6985620e841714f6782f23b7a7b2c2a901460bfc1734f638012021a7b0c7010e9d3c3e1548caf1e1e002476f4f5f801603d27aec5b518a51ac653a86b09eb717b45b14f5981060c541694f5786a61e9a7aac30f059d3d4e190879a9ea30ae43c04f4f8fea36827a6c7df1b0d3d2e1f5861c9e9305ec0cf4f47843a1b327a2c1b505c53d0e0048179195d3d061548a7c9e7f0e5c5e84f3d86ca1ee279dc4ed0e1a23f279cc31105522e4a79bc00b010d3cd63f58aca98af315c3e04f3385522172798c179033d3cbe4b18b851bd93cb637387b89e5707fc0fe817903453ca61f5843a9e4f1b9c3d94f258b063162791c00901e9154e3e181310aa53c8637f83810f813c7e2df87a89e3b16f41fd85289af30b946bc82e89e37145c5cd4f1980de0b1a78bc0930be6154a78ac6e30f4e08c43a84f138606331a596cb8315ba2cb2266c08905a9130626084cd0e9d3c4624685a6984b2b746124f0f85a601546574f0d87da10ea785c3ed08813c263d983b10f713c1e17581ed05c9))))) (q (q (q (ReplayFast.packedGroup 6 0x100c35188d905a2430a89fceef0f020b7c347908aa27b390464a513b95560b4236cc6d9192b0e5c19e89310a721714259913d22761a8c86183131556325289ec33d09662b3c4988533072e158429c85c5070244ec89e90e7137a1a6c41e8aab2206325289ec9312276100c1cb833d0b8a14e435090c309662aac46c8ee4a2770cf4896c4b317c244b42045139837a1a3a89bc7f5045144d62b38f970b5d44ce60b80f4a2632854848cbab1287435c4a14b4b986244aa498c33d09662f745e4840f0016118449890910b5e3cd436ccb4b0db1445e4f18f1b142943c63c289eb185627ea848c33d0966103c5e48bdd0b620e0488b913121e21a7434b8a1721ae4242898c33d225f2f745e4912d801644ae49885aea24327b44fe8f1b146542463d2894f15ba424450c5117801624c42d78b4b8c1a3ed24a1cb110f4a285a498c113028203d247dc36905a90cf64988fbd169644ac8969117067a250c47d8be1206a4482896c39d169544ae5a5833d128644a678891279506003a892c4e30081448e34e86970e894486367833f0b59447e4b087c0a17334d40204b4b8726250c19e90b91f7a447488f800b00822ec427190ed216e2d2a88fc943067a42e47de88fb17c216b407a802d00563bbc7ea511b845200c25a5cb4b2236102288ec5a70b522f8487690b6a1732f7485c91190082169c6ab84e31dea446e0178fd2a23309dc6b78fd2a22f010426d8ef2a22b2a0c26885a6a1b327145138a33145a43644d75111945627745188a231d7e27fa887caab188b0abc622465585520bec32a82cea13742c428b909aa2171ea42da89e71a0a27a2784c9c9146e26cc7848f56a20f158c885856089df27145138a2d135e0a7436b84eea1fb42bc17d84a7173a43b42d550d3938a28d410189aea13f26e410189a2a1371b5c4fb4f0994561b5c51843b3907a272219ec3b312864174079833d0f020fa400746d98bca427a268c3e7001d0ece7848931128643f41d98fbd0726134486984d10bca0e0436c846121ae28643e1907592ca24b44e88a111402370450944d1a20e44447de909b1936134483a510787263ef41c09107221e439c183911508c22864865909d12c5445684d853f07ce2f8400786a3056a015476f50e7942a439c50c510fa21a11842b786a4a20f26f42d383e717c2003c34d9103121e20f2881c2fb2185426e88385aa9f7f3efc4d443b387663ef41c9909b21a717e4020509b92620ecc3fc8ecf221d385617d890c8db33ef488143b3a1fa24c47de838121a6179488a84610a6e385430a84e309aa0ecc36c869f0d221fd43b88295075a253484d51158bca1b64889c7f515954446230910f97c2169a886c5630ac20104885c0a90862003a884c45322012ae622984031a322ae2883d0ed0a7d440e881853ea20b417487685c2a20743b482e510187ca10e287fc05b015943f682e814121fa18347d9450f88be12b428750fd9262434e82e814121da169c25383e721a543ee0d08250a1f316b487bc0f3001d24c61c58943072624c287ac2a9176d427e1c086d892632f7485c838121ea427c49890ed0082169c2fc90f1060e1a8c86182a9121943d65ee8a57008143ce20d901aa1e3179436c50ef9d721ee236cca190db21f0a876c057217d2fa64f58a3313f6145c5f450eb94321f0c4b08b11142e252c85250e992961e9a873cba7219524c6205840f001624c2872c45f095a103a851c45307ca102a4a1c94321463ef486650e383320942870c69d0ee212b42044943a1463ef44a18040a1bf156421c50dd82c600c286dc5810c29436636b8f56a1af252c50b50d58f4e26f41a989a69287250c32f90c8928700ec4a1800d0012417407a90bf005a434e85b8408a1a3085c0c550cf87460e9402049439286428c5ee90cf02924332867c5ab01e243361ce8040a1971f0c3e090810e0e420a864c27704de1b324a1c00d081a2f740168942a18f1fe43b84943928642e60a481410b55250e0048942a1470e2c85190b908c200f40048bb1217e14fa862c0151379430e41e89bca1830acc8578085033200c285fc10f01e942f64d489a3134a26cc4d68917216942ee26e8770a17300f41c5800d0012102401680f51761426e41e909b139142de230853e96eb0a745ba50b59352268c4d58d3b133d42ce06b80d9022a022a858c9e90a2e27e2857caab215b0bec16750ab9372145c4db50a988c2114c2b050a7946e28a440a8a20a14b1e94837d06f13c5428e1c5803d17ba0024006840d214300b44a1509f97ba16b284dd09b213b30d484c509b92c61f0a84cca1113e6283c4e8841b1825425e3c28a1487670ed41d98770a12b0c445c950938ff218f2848c7c1211f28443888a0ea0ef28d451b89ef20ee2832846c2cf05aa0bfc044508b9426286442b8963186a28444f98a0f1a762742844c317059d421e51b89fd0bd2282a842d07113e5420e50185e913e9420651889f90bd2281a83fca31143a2054512507d943a106c4eb507b9422205450750799422192c5074be9945a289c4f58be9141141de2da8b9aa0eb18f41dd863e98bb1c0c62e5073836a062a838c5e9140141be2da8a00a0db0b3c16a831501113db632d8f6c97d316d45f4436f86de00c2835c5c50ff23b3a834c031090a356a7e1c3691f85419e016802f06fd3eee3fc8fba8e2706ac389866a88eb) (ReplayFast.packedGroup 6 0x3a8430787c708aa3dea8e1c6571a4a1584305804120661b34347820f1c25470632b8d25179210345ee802f0da2075c10c8fd4a37f43fc02051bd93823d5c4d550d5a1ae1e1449f8b1121aa285a87fc1b905c60bac18490fea2e31cec0dd868ea2b31f548cd85a6a20b0fcc5ee85a70bf63c068d991609c2b017416d8f0122b244148b8905d2312050c23084090d4a00b470a51bb83360b3a8dcc5f70ac146de7ab89a4a36b0b440f882d4a20b10342058bdd005a1a6c88285a6a36741bc50b4f0180ba0b6c35684611e0245648c4d17120ba462429f519b89ba326a8cbc24105a938567cb8e14a2b316c489850dda2e2417429f860f21d93c063538bc9081a2f7401685a70b5a075c6a5805b1c2b31f43b3405d80ba0b6c8cb8f0109662f2429c8ff122e6456414a90c3155638543ac82fb079938568618def001e0abc70a4f01a32e017478081d7090a2f745f0915908c243743ae86c72362430c8cd853ea3630574762519b810a01f4555803121c6003a86ec05d1e02075c5f08461090a45645ee9197234a16a429f85fd2186021403e919a9e03017416d90dd22b21a84016802f094e45f42d68d4b00b600247808fd4a3530d4c19750dd80ba3fe402e890108be114c23091972352101c88e853f233e122c8d591af0c2a1fe4762822921b946be2b291ad80aa003a8d5c65f04321b328d4c40d17ba00b401785a70b5a1b2c3678d4b00b6197c10f8565007e0a3c8638614a34f197c10986d0a34b0394077919ba33600c28d1c03100f6003a8d0c5650f0202a4535519f8b4e46242d6490197c21aac38e8900a33b16a439f8057233737bc0075199a1da0b528cbc05d232b1c7c736519397ba010436785ad04da3e5c175519185c6003c0df804080bb2f1c02e4753a0ba1d4c8c4c14321d944162d68dcf982e352a59ac41d0a9d1d9e3c0867705d501763b382db231201746e7846108be28548b985fd220a45cc2fe85f91432326c20685ad005a17947cb80410ff20a3c3b886ff1efe1efc174896305da2cd26e7d18900ba45cc16d8409005a373a7f4c729051e431a6e7c5f9193617f46e786ab0b5a3e5c7dfcde70081373e2d68f9718fa0104577c1c505d501768c4876705b6017423084530d261a842f28aef080e28647df8dcf11b23fa48614fbf9f7e271417d883c9f7f43147df4dcf9b9e2364861890f001e34f4174817905a614e40428d4b20b9373e303860b1272373a7dfc2ed0f0e24f456e87bf05f63efa577cbc9081a2f742d6802d1a963e5c0a180090aca185401f81c722060ba202ec5e517c210242058a19005a3f5c6a58f9700ba2bbc34a918c95df1aac175867715de430a8c7c8e30a2e27ca8c6ca1523171e1449e8add211e1efa8c4c76722fa1a848c487f922e6461a8c4d17d1892101c46c90c315560bec8b8853905a1461e230845f0c794616860918380fa003a8c0c5a722e22f728bfc56b168145f65f0840922f712cc2d351799f2e3c1a8bbc5cf179145d61478770a2e717145e451718b4e44748b6c03d19351d9e16d916d1cf2183c306916f0cc2062402081850e5a1f3c3b38278a2df23643c0516d8d261c945f0840908161f3c3ea802d005e3f5c3b3860f0c1a03d463e80090082088c13c86770f0145ae8b587070e06286a8b5ca1d0e2228928b4c31305a10cce8a88332a2cf17e427251659c1e21328a8c2ab22a1458e34e8408a2c3445c4f951238746448a8afc2150da145761f48c60a2b7139402051598d4210228abc78122ab0ae48a9c2b7001d0b6e1c582daa2a30adc0d0514f8efe197c64a514d8c1a1cd469150c98c12158247dc2ab11f50cee86482150d9a1b44245874486670cec1998250a1a724c48698f1b213e27fa8a5c59f0d96138c3a24b9b98562e6a8a4c9c518be26ba8a3c2cf05ae0abc04451258f02350c892512b801612348955145933626cc0ec8982a287172c018513f8f0a434a89ec9ed0a2e27f2897c2ad224b0abc007511998be26b463189aaa21f27b478d89fca1b3047408f82d4a16b0bf45ce50af98c62702666ca27146628244ec8a1f145a43646668cb09c4f42d44d64d579452276c4fe8a211a7628ba5cdd0d3107a26dc8558b9a98570aa48574afd8316003a498c9b713de080c4d046d995fa30aa19ec2ff17390b6e19e86d91c4e05242cf911905b6449452042db8db20cf4713859f223205246ab8ff121ce14e42e285a1126212cc2048463225e185400784e311b21b3c02f8eb7047a0b6c170910f03ea430a897c149224718340204d5789662f2477a800d1aae0102713c9310db20cf42598acf225a1184231845f225e17142e885390b9e3fc42018397227e44f471386a30d2e450c13b912321ce122c46c83071ce216bc7cb82e6a287348c6fa4e278ff60e0471386ff04ee0104692848b0d4e16bc14883031f2e035c66f83d5049609040fa86d1034e192484b8945127a246456e866b0f82288a873c2130082197c6994e278702348c5a88e2721cd44fe7f8913f0e461c841ca8040a2830aa470a513d839e44f289fcd231bde37d489ec1450282003c15a805e992b017c00749318db20cf449881490b3e181c88c804092630cf42598acf126211842b049318966103c5f085d10a6644d236cc33d09662b3c49885c50a7214cc7f88397192a17940a486d9227a185426a84e3226e0c1c56583b1227e)) (q (ReplayFast.packedGroup 6 0x47aa6a2c03f1a89467683f805d1b9e19cc8ce8be1081200b401784b32401422e50c9085211548068ed856f0b4e16b40eb8d471a96185400491d7182d47ae10f86cea3b7467c29f519da0fe19cc02e86a32186373c203805d0d460c4c555890f233a14e47f882d7235f0664007519d88c2373c29f91fd1b9e101c230853f010a00c403e845320fe19cc8ce91db1a8646ba8edc00f1a8e37ba87ec203134d428e0e282e2a0ff01742788dcf8ce6017420586a31b9e430c02e840b08c22aea6e7c05d08161a5c34e8461081a00b48518bdd179219cc90085a70b5a476c6e7485786262f7443982a910ba47640d38f3121fa47ac16785e51a8e0d343658a1720fe43a44a78add10ae2862900c05d081611846cd51fda33e417464d803d21d9316e8b78e8118b519ce02e82db240647f434b8be10812102c01684b323ea467c3c0853f0ce64802901c05d0fae32745e487b2a3fb0b6c02e91fd2406481e2309205860e3242901cbe1081245f401684b31fae183c306919f1a96010429f8c170e6e48063c787cea3ff0aa41808b9d0f0205fc48651fd85b60174703840d081600b401784610d3a1a8c3ef8b470fa21f3c833860f1c560f341e8831f02cd2bb64da89c7137626fc4db89c315da26e28fdc14313c947e623189fca3ef28bc2da8a068287050c51051f58b5a075c63e4e078fba381a8f9c411182547c61828d61177947be51089fd145e282c63689daa3db027c020486d8072193c43651eb855236c478740c785c6031c17551e98b063baa8f3ca2913ee281474389e69bcb137c21d4ad78f0a2b5c6f251e58bee169a8f1c6d70ea147864e18203135926ae4e082031355477e02d800ea0ef382483b51d9828e47628eec13f0ad144468888a34a3b304fc2d54e099c1227ba3adc5fd0b52469409b87590eb6190a0f9ce9103e60f428e9c0810a7d3a062458e80a3a3083c8e5c28904a1086610c8afc9cff122c73f51c7937617a44dc4f5585523d521bfc24706fd04460888c7ca38b122c8e1c5f90b4d2bf63668f7f15f947067bf82e8a32716a42d6860d19354606194812d01bd08ce3aa82330e9d45de197832b04b6082a8a7c0e500612bb627a841b1d0e2bb422451339372118c62f4f078f0a106c556893c906304444184eb38f8e0f4270aca050ca6280a55cc11b1d6523b603788e288c727c42da89de80f70f341e8831b19bd017603d917700ba00f40eb8c9b08ab121467c405d80f6118c0ba846300f645dc02e82db08aa1a94230845311da101c67c48eda2ee10345ee802d0b4e16b463e91db0c1a010439b919288ab118c03d917700ba0b6c69291c1238e1ab488e846108a6470c22a861488c701ec8bb84630fe21eca231c07b22ee460402e84630d4a11843a9840d17ba00b489985ac88c701ec8bb805d05b6118c3dc918920ba04442308c7d1e261ab2231c46300f645dc205869b0f720dd4861446380f645dc56641438b6a280a03dc14322e601ec2fe917d0b52118422f88ec80f7017470a8143157245cc16d8f070bca17e42fb914f0d4a1a9c020846108c647143bf865f001e472c203853f233e01ec36286c900620a1c8ec51cb97ba43fc2d651c5808245cc8b78bdd008245bc2428a150a7e471437f827504d647743c382ed03ea472c0188195001e015417451cb822a046c1e551c5a2de12148d586cd041e468a8b7c6cb04e21b428a7ce1502863c1c2fc805d22e647048e386ad08c2101c02086570e6646ac366820f234614fa783c14322e6169c88e8bdc957345cc2fd917d0b4e16a4230845f17ba18fc09b911c8287385402e82db238a471c352846108a645bc8e991db080e2ae401e803b028e04f40a187452396003c8a791d10efe3c1a8e8c7fb0d9a090411e83d0a29f00ec018821f00f6453c36651cb8cbe37bc3668e131d4d2ae602e8e15238a471c352846108a645bc8e991db1572351c30a803f09161b2c367877f0cbe3adc10f8241239614e48cf51cb942a474429f82d50b62472a55cc05d1c2a47148e386a522de474c55c51dd927a2b748d3c7bf14312ae68e3846108a6476c203846323ba14fc7f8859f234e2ae28eec607008247848ef802b23ba0a1c10786cd04ea468402c8565235e021c063819503e9477603e819b0082003c156820f23ba003a8efc03100f6477a8f0c65f235d477e00782b32341476e5e4840d17ba00b401785ad03ae3e5c6a580090aca351c30a91d78d9e00fc10f51d380ba38548e291c70d4a0b6c230916f08a6117c8a690c923a6183c8eb8ff10b3e01046b7c7371add475e02e8e15238a471c352846108a6117c8a690c922de183c16d91d3080e14fc8eb91db006147760d9818aa3b70b6c0208737050e083c8ecc1b904f1475e03d80410e6e47568d5800ea3a7183c5e4840d17ba00b42d68c7d237d45be02e8e15238a471c8b786a51892101c2298461233a16c429c8ff10ac2473c50a91cb23a328bc4fe8a21141628dc38385e91885473e0cd90b4a39b06540c5519d8b4e122c29f911d233a00ec3a2516f80ba38548e291c70d4a117c22982db22dd472e3c2893f162224d44de51c99386317c4d6516fa29a1f5439b916f0cbe1b142d78e5f0081471e34d8d250cae47045f0840922fa1b2c7eb8733028601028e2ce1500ba0b6c35686a708a6471422ac45519d1471635390c30cae449222ac6571a4a) (q (ReplayFast.packedGroup 6 0x18340208609001a002c2d68d4b0056088c0868eb903da441420186ac83db07b41458eb29a1b30042fd860d0a1e021c1f381d722ea0102600c08707ce16b40ce83e902f6467c0eb82db2206002c6a5810d00563ae42f2800d20aa067c50c8c011a19415682a87fb03e541562fc804105164152881c2db010e06741f381d70b5a002c75c8d4b021a3a4689f8e9121c21a8488150e19d22438434a9102a27f1fe42fc83d1222b0a3c02050e18d56436e14b905586060f2a686d13f23c234344d541ed85160f2c0f682789ffb1cec4c54ffb8f7210147fe4e81a2e21ab2651d01122a20d0a57ec9e923ee3c6c4fc4a93841a472a229c51717d50866106920904a106768ae808683131354271877082f7075c740916f0081021e02e817b05b606240438a830b4e4454549917d17ba118429f8c61243a3b0a043c1890432067402e82db1bb63bcc2d68337010e1ecc3c8878108a6003a3b3c9f31426286484c89171401031e48b8b7e810f01740c482191bb616b419b81d71de606740bd82db242a2a34043860d00821e040bf81850ece031c903840a818f2bf4230853f018e3b0a57ec6a91e9a0a2c18e90548ecf1f6c653408780ba062410c8ddb0b5a0cdc1a69215151a179404383bd943245ac3df8961162243a450b408784320b6c02e817b033a062490a8ddb0b5a0cdc07581d71de61a7420587f5010e138c87083bd18c2114e0c282e2810f1fd46c380870a7e328c86d41898432017416d8189222a484c15b8ffa8313485415b83430312318210cc05d08a61d9c54185a70b522e5c54980f10496122c007865f04311d9e16d805d241a43e416d805d241a31fc535878088a7017416d8453172e0854533445385b601746728afd21f106760ce805d05b6114c906876705b601740ce8453241a43e40ce82db00ba114c57e920d9db6169426647678ece43e463fc77f0b4a31fa3b3c767094e1d9c2d282b1069608541b18030a2b31dfc1754ce5856e339257ec5a514d60d12536c707168529ae15c800e90373bcc0eb8a6c8ecf16b419c86d0899b0adc2664453833a017416d8a830b4e16a45cb848b042a114c8a9834288a708540788a831526092c5358afc833b067479e805c833b01743b38ddb03ae45649068453242e0adc16d819d0d42206c1a182170082181c90fca19243e285240dd159033a1a84229805d0ece376c2d681d70bca483490b82db06720a5c50c8a152442181c02081b3103609e2910ca19243f1e144a289192131206e37f8c42833b114c0bd805d0ece376c2d680eb03ae45649069217056e0b6c1f986ab08c248841a18cf3033a08440c4881b243e00c2910cddb0b5a0ce450c80eb03ae0adc1f983610062101c2f280090f0206149108f010c0e010414782790dfe28545a182ed232148862fc8475077e46423b3c05d242e0adc16d8767242548760c280c6a2b3017416d817b241a485c22991591bb616b407586a503ae3cf42f282b707e6285c90e90e9069a0d0c10882170062010490fc4070c0e17e4780521d929e486e56e8a19243345ac3df5159856e169c2d48bdd01d645628dfc1b523994566352846100121e0429f8185018e021a229d21700ba0b6c8c980f108a645643508be114ae0104396821703660a3413c515988a64834355845f22b23fac8bac72d0fc645d28acc2db22b1114e02e919301e2485c15b920d05b61a9c352846108a643248ac860d237d485e02e9115242b376c87c52138b4e16a425380eb00614846078834a92031a4c34a8900a41b483402e920f8cae3182906c05d20ba03cc7b6800ea4170adc32d881b038201028f7c36d0f712dc68f78b711aad48260f38278a4031fe469651f7a3ee27a26e7c91d0d7533ae018876786c23fea266c21d069505ee02e82db055605ec26684b30a723fc41b48ceb11f513360bd805d055613343b384610a6e1e4c5f082d30f023bcc0bf800e8ecf01740bd82ab0a7e01f43b38a8d001d1d9e0bd853f00fa017426682ab05b648045f0917d0ece181c6e74767899a01740bd8eeb05b614fc9008be100fa1d9a900c0850556101c1b4803106861e0410882150cc146762c08d9a8ecf467443944cd80ba05ec3b384610a6e2f8477984cd2401480e155835f212948063559201032e003a900d0b50d551d9e02e817b0a7e01f43b38d4918c11d9e02e817b05b63bac29f808500fa1d9c90084a71fae337c20386ab24120d7c41c5201855648023b3c17b0a7e01f4775805d05560b6c90592030d262f848f2919d0ecd480e16d805d02f6482c29f807d24062f84356917d03ae17e400782ab0cb6065c0db881aa41714fc03e8eeb2416480c5f086ab003e45f40eb85f9001e0aac0cb8041042e06cc1468343059607d2901c53f00fa02141559202a41701f4042920985561a94901c40724030da4018834323b30844007417b979205ea8c7c2d501a20b3a868c5b513cd1336868800e82f71034016805d05b62f74779800f05560d7c1a18ef302f61332868c2ab151941fe50a918f13c5373e439830123b2464240dd0d100811336155835f103613323a2c6cb22de1d1202ec05d1b9e41fc34b8be1081212cc8ed879317c200b425991f505b60b947cb8fd69b833704508519da3b202b283fd07f00ba373c339919d0d3a458c5f0802d005e12cc8ed856f0b4e16b40eb8d4b0c2a002460b803f0e42) (ReplayFast.packedGroup 6 0x103c2308acf0b620fcc535913522c129ae04384b303da3bd46304a4193c213d44e5475d8fca2ef20f6c22305b629ac62681ec8a1f3bbc63041ed94d6088c04384b3159e21342e2850f0ba207b402e800b07ce0fa420185af01ea00f43a2908a83db29ac111808709662b3c42685c50a1e3fc416d81ed0e7a422c0ce845f080603cc2d180f1001e139415b821100820d0c0df824704f107b67f881ed042a29ba287ca6b0446021c259916300161a747778be10b8a3fc42e885af0eba318407a803d0076143c3a391368ebb29ac34e8be1044616bc04384b31dde458c7f882db148229bc8b787210eba0904020813721d529ae0438ff1044612cc16d8a6b0d4a100c02e819d01e6003c15b8211151340041a14a6b85b629ac1118e7894d7021c2e785b105b629ac352840300ba07b489841b3836647320f6cff103da1dfc32f90f712b507b68af85a303d929ae0438533044612cc5358acf0ac11346106915a833b16bc0ce895b05721342535c0870b8a3fc411182db14d60f9c1f484030b5e1aac90f829514de3504120807a94d7021c7f884b305b6017480082b1068a0d0c07991d88343400410a8ce50342253614a900104a119ce34b840e85b31a7420742238446021c2d084b305b619cc2fb86090c0e182c16c8a6b0d4601045448de10bc600ac08e811f21860c044a64a8995122a3c53d4a898bc6047c5444a6b85b2021c4d5c4b3081d0b6604385a105b63fc416c840315d90b6604385cf1fe2174429982230ce618242fb8a6b0b42167c25985b105b62b3c77791cb0aca1e048b789ab0d3241dc16c879117020a245cd8aab218531ce4e88dc114012e6e1e580a31ac12e06800834685b30b643cc49ab9432179474846738446378433948579702106c639467393560b6c1118e0714d6021c25986730bc600ac08c811f10ae103a339c9ab0c1a44243078223010e12cc33986971dde3ff4020467394d626ac0438ff10a66088c16d85a1173619cc20186a9061632424d5c223135637863f58bc2935729ac11180870bca12cc16d908d1a8a26ac2068ef5081e178c00686a30d2e00ac8a582211d8237824d5d08d010e29ac11185391fe24374201909f0d3239fc8ae91ff135539fe84680871fe2437411183e905b629bc73f8241047a185409e90eb87a21e441e5509fa11a021c7f890dd080629ac6a3909f2115437604385a105b62bb284fc0870b3e2904367821500b942365358223010e167c2f284b30b6245cc2e283e92332103c8b7869714323a4690c894312c12bb60f6805c94d7088c16d8a6b0fb643ba535c087044612cc34e840f0b8a14e434f8eef18c247fc861422395da088c3048a6b18ba3a441f483e5142a42342f28785127a2b7450c87bf0dfe262a846c5e5212e486c49e507784e209b43474223810e088c83ac5b120ab0fcc8b04a8f86da2a3a748cbc71d21400e154908c9d232bb404385b11d2244c257ecbe9221e2bf43c2893f15d62c4463191e69d23021c25982232006178c08f81190b420b6c82a86090c162a2474850558446400c1f98f00a007088c04385b107e617dc8b0422395da021c2d885cf044644c27d1d1711fd5088e57680870b9e3e8c53585c50ba212cc16d82230c1a3fac28791748447100c111869521862aac8708f391ac13e8e16d80871d6716847f88b9b8562256a576ca6b07d20034043859f09660fcc5208a6f1cfe45bc37f919918ba01043078aed1d663f5475b802b0482178c7d18745081e1a6c25985b107e62e6a7d1cd410f693ace30785e50b62085453d90770f7e258c4728b3721e12bb653580870b3e0fa48b78e7f0082183c09e919914de0b6c7f885cf048208f45768e2b8ff60f42576ca6b010e167c1f4916f1cfe01045378ff1047a090409e82db1a820f42535c08705b60174259840d0b423fc40f6c19d14d6256a0cec2b704220d2a043c08700160f9c1f481ed033a169a3c9c87313550ef62c08c0083db1ee42d681d70f020cdc75c419da0aa021c1f383e902f607b400582db033a0ef48c9860f1a963ae4015810d0f26215e35187df07a238ac3e74793a326352c01686090c1e183420790dd0b121e3c3c988319a7a47043e743bd833a415404383e707d205ec0f683e5001a002c16d83bd007e00ec4188aed0c2a3acc23086a30d2e159405190c305520c1c42b802b01122432759c40f005a47d48a88fa30d512bb641883e7001643942d687f71a96400c08687930c8d0ef62f283f3233220c462e8de10d461a6483c83bd15da43ac1928eb29bc300340058de10d2e071c79990c29bc30fcc50b90d7081e28644d5802d005e0aa40cf908d20ea0d343d3895511ca37848f34c5d8c0e182c020483187ce002c41849aba1ae0ecc41e909f135647844da8c5d1375472e3059164906316b48c48d4b0f1e1e4c41851998bf246362fe8040a2a30c2c7c74a93801a06843548401152543468688a04a27f0aac1af8313220b0d0c13283cc952740045498030a2070a3c1e85055810e0f9c0ce81ed00160b6c82a50ef8c1a183c3e7872d0081415634e87f520aa103c6e5c02d1b9541568ed87930b5a400e4188d4a9d6727444f189f321e6283a0f6c08707ce07b42d34d0d9d724662600d0030c7d07b604383e7001606740f685ad03ae43ba111ca190bca46320f6c19d010e0fa41f382db02f6300468683e703ae)))) (q (q (ReplayFast.packedGroup 6 0x285c4f189a705e21e1449f8aeb162200943bb864d0c9e06440138a0120de300c70087a90a5220141ac8ff4804f1e143bc86490bca009c0e582c798c226f20c8c35b1e3d009e3e081330dfe26f43fc82b107161bdc10a8c6702c641a2012c9e30f0a251448c893f16222bac1788443004a28048378d0f0bd217b42f78e010f520d64013871b10660fe44618004804f251448c893f15d632d433581ab07f100963c2893d1706251448c893f168a2c444a382f10bca1abc30b8db50f822ccc37f871b20d627cc2f98517148620cc408829f0542235c0128805004e0d640c883e3058e1ea2012c5f316222bac5dc80250b7a0fe2835c7f90a1a15cc86e863d0dd62bb26dac7bd026a19ac33481ab1b6a132420e880a854f0a9c5084f75805229d446e8a4909f23d2673d86228eb315fc3ac42a3847e3d22027cded1486145c098804f0a9e00e457488af05460e1a339cc030b6a322c72e8672977317cc5248a75035316fc08287a8800b00140d484210cdd0a9e1538a0e94c715cc286909287bf13242a483df08410a9e5e3898f0e22438483c86ab054e298c17a89770552425483a8aab096a07b2531c787168625142f2891921a641ac84242a78e220aec22182a705ea25dc5318c09201e1e1449e8add0f7e179484287f9064b05945dc42a793c6285c38890790f0e2d0c49f8945127a2bac48c8add18261c4c65a8e8d09921adc09a88b91c2e20cc45988c320fe0a9c57483251eea202a83fc9e3142e000c02484210a8e308483f8e6f8b7a0ff26dac2f10f0e251448c8cb50cd219ac49e8add127e2d0c3e084c9026a1adc6da8e171cdd43ae28685730c79439629d85430b0e1482870d0e11421434e5a190d30cd14386507907921c1434e20885e521a54386388898f134e0bc43c38b43128a24f448c8add18261c4c74684c9026a072c45650dd8ff214342b985f704522bb431e50d38ada1582163c527058d43262b5853a909f02a44274e279eae389a3b4c7f905f6142c3b48505155633bc1e6509f99de0b92846c07d0a8536ae5128a051b561d3a48fcba5123d422e2df85bd17e541de588891d092e341283ac5871471415604d800e9257193433444c1898213244958c3518252e863838ba0a08315a473fc4590ac504ce49f8b11166e0d4c7ab86d50265240e7828ff1120531e60428e7e913f03a42d4444b902223742254133913e258c19487c1040231e2094c133025125b620d894512322b845bf867107060e1443644fb86a60a74194449985e20bd44b64129825202fa225c44b089a126427d50158b8a47a224bc35506ae0c9c24b8d969ffb45ac3e0424386c2090c1a14fdf925a32c25efc5b117bd3ee68008f9985624102782cff10b513bd63068fb89d8313fc3b84ebb85723c12754c2b106913a4624683f10d9613843a24b8d971a1f0273fcff10a8538ae21383f09baf16a42d380eb090200c26e0c0f31506256c1a285af1fe22bb408f84a90bc534567f88ca38a863aec29d4c6795da1192533c38b14cd293e527800e88cb190c2328640989b0c4480a4bdd8a2e319a5cdcaed172d2bf63918dd695db171c8a14a939e5215a2535c48b0e421b2a3c9c38d22051d662e2853a8ce73fdc3d441018f861efc13185b11fe21ea431082270201143e29d85430106166a16dc71b105d0b664ad8ff0848320bc44082828447121c020419d805e3e62043cb31069209bc110405d810e12cc0f6805d0d2e088c33985d117c20b6c2d7819d1f2e09043e887d50f223452120c1ed00ba1a5c04384b30ce617445f082230b5e06747cb8409001603d409b8acf109a17142e78ff105b60b645378241047a43aa16cc6910d321a5c3c9419d83da017404384b30d2e143a02ec223010e12cc2d883f300ba173c16c405d85b607b4111819d19d21f548cd867b0e7219e43e88e791f8a021c2d883e700ba3f7c02085af027e1d642018ea90d59240655582508eb30fcc3f28afc89a303c402043e7808203c42d7419d810e06742e78223096616c41f982d9959e103c230856122c106760f68223010e12cc2d882db159e067402e800b07ce16bc0898f9701ea00c409b8b0305b229bc4808241047a13442e28e2a89a30fcc207869b160a434a16cc4b3159e0f9c2d781131f2e002c07a8b03026e16c482a85c5080644c434a90c3155643820cec08704460b6c16c8ff109a2168c0ce44d185b207b411180871fe216c42d780f309a21d641f4897e8eb3457c89844d183da021c25986930a1d0b6604384b3159e07b411185b107e62f7477a840f08c21a4c2b08c492242172c018915f142a086686b8bde83db0b646f081ed010e12cc2078461159e16c41f982192192458210cc1ed17ba021c259822305b2175410c8acf081e118489a9074843307b45ee80870966088c16c85af14f6439477a8acf05b60db48af80f109a21a9c39e84e500820a1c10c44d183da2f7404384b304460b642d780f114f60db420790e5159e0b6c35087b50eb2134465142d983da088c16d8a6b05b2381c62442d985b207b404384b3081e29ac351840d001a002c23090e517ba088c16d8c490b5e172c7cb80f5007604dc0e386450f220ba216cc1ed010e12cc2078a6b0d460b6420690e51dea2f74567822305b631242d785cb01e200c48af873d09ca01043fb913f152529ae04384b303da088c62485cb17ba) (ReplayFast.packedGroup 6 0x2ff2373c6eb0dcd0b6e2f685ef1bc636d45f982db0f811ade04482d681d3001435081c901d241e4507908f13a228443c2893f128a24f448e891915ba30246098e8d04be132435b8415026a20cc45a8ad517f605c40d7436d86ce07c60cd8f548267375c00740e98bca001435080e90daa1d7c3b086eb1a2e07c450b89e302661e145238a0083e33fc478285a7021e05865f0854282672bb4086c643021a16a2074c6f70bca1d6c61781331fe203a478241338dee26f450b80050d422744507875b00ba17940e489e30f0a24fc49e8b1103e2269c14e835318be05dc2d8906f12ee0db40188161180215dc4f985f10a2e216c32481330f7a25b20f8c6f70eb630bc2f281f10b5203a62d38485006203940748e6f001d07c60028785127e2c4450b8c2f113e41bc18787a9069a2bf415781f095fb30bc007819705ae047457e489f80ba0db457680311d52227c0074ea99f9a39be32f8a6b1487290c02041f19cde1214018811d03e24362737c2af0b5e015c8da41f183e20b42617c00d0cba40ba57ec2ad032e41b2521c723235524063fc8b008eb7017437b86af0bca00143a48227142e26f43ad8a010bda1e1449f893d16222b746f189011486269c62f8f570b721e72521c9bd005e089c57e85b10b721b946da8a4295fb066c7374901937a285c837890112691d6e4de82270d5e1d243ad89e30f0a24fc5888afd134e317c7ab81910b7a1e7257ec29315fa16c461787f90c6e2c0273fc9bb18be2692737cc2f1ea91d6e01785c511263c443ad90ed1fb524060ce8f11000a0a4c017819b1cde16a407790b9041e2402737c00f0cbe084c15691be9bbf0654109825095fb066c0178aab15fa474485c463782ba18dc7fc90c69b830c6c0b283d4972f197424688de95fb1fe40ae8b008def179437b86eb0f0a24fc5888a1714c31b543d285b1172d253608b86428def17940028a61142e1bdc7118785127e2c444a685b1150616a42d38ddf001d1bde50b80050bca298402e8785127e2c4437b906f0f520d344a68b9715fa087410d800f1b8203cc2f184850b5d2bf657e8ebb0bc6003c715c4851db52536017821512991bde49f8b11142e0db45cd8a61042a25342d88a830b52471400780f10ded25363d4834d129a3aec0ca800e9bbf03c424586f69b83047407585af0916003c6b5c2b91b823ebc0204afd81d6047c7544a618cba12345358afd07cd290e37f87c091a30aac7e180308fdb0adc83946f78cbe2bf4020436d8a160db2373c367052608540cd8250800b001450a45a381e2256c782436381e60ae46e08b1f0696182c10d80408667197c15b8d6a854f0ae46e041a1805229d446e8a4909f22342012cd43001d001635582a7000a263c01286d50dce1bac68b8a171bbe269c1788787127e2c447ab83631379009635582a7000a1fb40d085cf004a013c2d190c28343263c00282a70d56290c37b89a7107a0bc44de8787127a2b74530898f0dee269c1788787127a2b741538005148620f44de86ab0fda179419986ff0f820e040d08e239fe22e5a37bc2a7000a290c5008a1700ba283c35587ed0f0a24fc49e8947166e2c4456e89091c46322c5b187c307021bdc4de8e5d0b6216e42a18db50caa4304113819e9c471fb455590850ada20842a08ff100fa0a5470b800f0426438a70bc65d091a38aa1b1c0eb06c63e626efcff118f2021485b436fa0020e2c1b74a618f7e1f0c37f83810fda400412c8ce50efe0ae449286ca948701743ac86aa8fdb1ba42428509080e19962e684b886df0ac412c4333a00217943328333172e0a5410a8def21f50cce8008ff106de068414a83328dcb16a4788908d0a86469485f46658bca0da4155836f15061b945cb436f9fe208541b786ce800b283c5e380048b473ffc796436f8b460d2211cc25920160dba027cadb0f71001600282a70d56110c3a489e3142e013c500906f0f0a24fc49e8947166e322c5888add1212300c3d487bf16c6187c11c871b093a3dd2027ca610a1a248c56e8b830f7e2d8c3e18a430dfe1c6c3f685f713e6145c02786650a9d290e17687f90a1a248c3df87c30dfe0e0452187ed02c617f42fc911507a536d66f18d9698cf16fc6ef4bb981d63ee2521cd1722351bde1b482ab04b30d141a180eb0ded077612c87c104ae097c0ee49238dd201741b648f185f60aa4215842719de24e48c848b98cba23c23f6c50d0ff21fb437582288fdb00c40b18c668def085401846e5842a37bc1fcca6f001d0db63748485004f171c25c40058bca0a9c3558a0f131e00140129085004e26f441e82a90f02350c32e800f015239fc78140278dce009c10a836d14de3aec007865f056e33945358afd069201960a08040804f29ec5cb40258b921fb479340058f0a24f456e8a17004a00143248c7a800b251448c893f1622278c35784430e92009c500906f210a17a42f685ef18061ea411c80650e3600e44198a491246230c37280050942388a032c945123224fc5758cb50cd606ac807897705ea0192013c44313c6185c01387c10e362ccc286893f0bca0fe41f1822715da1fe4633918702c6345c018848509710fe63e086ff0bca41ac4f943e396222bac4f18bb90b7a445c024c4a10f49009e4a28919127e2bac3de8135196a19ac33481ab09921adc40588b91c2e2ba420e88b30092308473788e2804b)) (q (ReplayFast.packedGroup 6 0x42141a7882102ee278a361c977134e0bcc2d885cf0ba629ec4f18af9044e1bbc0378a610a6226f443b8e1f0f8237ac6cb46b78d6e1efc1ba87b914b60c3c2f28f110d8616a40cb896a8a93001435386a503d228542328a0f14261c1c00d8549174e296c0af87bf210a15ec6194549800a1a9c35281e9142628542328a010a922e9c5078a130e0e1efc2f284550b4d152618d801b015e16c42e785d314f6278c57c82270dde0a446ef878500ba24fc49e894715d62e0c48488d113e615ec70b800f013a212406c4465941e284c38381c90c2e05d483c8a1108ca25dc5c889a705e61e1c5a1893f128a24f448c8add1826194c74684c9026a097c2a44b9186ea306a2a4cb910a92202a46ac3db11aa221268dc485233d310e28b88da967f148482e4a61842a29bc53040b381662e42530c2911bbe003c4b6c2151d75249653d87ad05220f3246dcd7f1b3d23462f48e1d1842188407f8d06909336e40ac896c88cb0c6c2e487f102ca11942fc85fd20c601023f6c5870a75092e125824703e91b0e1ba82cf05ae0ab41ba87b90dda296c37786c300f224948cf46c381d61b0c46846b7861e0dd42e78a7b0baa066c8a346b18ba6212453d453d855236e47b28db10c0e182c5a841e983d2286224dc8df1c450f8e32f821d0fd907ce7f38ff083d3001450a81e91426283c38381f3210a310a0f9c1e91402001450a86a50d4e07cc4d38785142e284c5078707039224fc4a2893d162224b456e8db31a1e1efc70f87c10bca17bc1c080171002478c18180e9142242a470b40178072359c00b41f3942a1e140028a13141e1c1c0f486a50d4e24fc49e8b1115ba1efc3e085e5070238340f9856d17f907ce5098707142e1efc50087fb13c641bc60187a90dc61b841a682db03e626f466f8b308673313c51041ed9ae207b4201912e83db35c442d9059212907a60028a151426283c3838c43000a1a9c3528a150d6227cc50b8a0f14261c1c30b84430bca07a44d3833912ee0bcc3c3893f128a24f4588892d15ba0f8c2e2857f0b52148429e81ed0daa1e9424d87a687c70bcc3c3893f162236cc49e8add128a24b457585f113c60f8c0c88bef100216f43aa8a7511b638f219cca170e0e2e9c4f987850f820e0418d858d0036059406d80d900aa179419c85c5167e02040188291079616a4800813f21d90ce64d3893f162236cc4a2892d0be2179404583e30b96200431f84e70ea907a600286a70d4a285435889f3141e284c38381e9067215fc59f87590b86430420191828673283c5098707142a285c4f98785127a2b743e08381127e2c442f885e5067226f44678db707c50ce6154830f06be3b9c53082a70d6d07a6187901502ca163400d89e301b603643c2851700c2023c4a2893d11c630b44968add07e610443e0846906720e0428381e915560f2a358c5730bee283c50987070d62269c73a897705e61e1c49e8add0f820e045fec561084e0402358cba7061e15cc2fb8a0f14261c1c3e083810ac224e4213804d001d126e08487510e9e1f04118880109361ac25fdc39321fd0ce62c6833897231f04459825f02e6201a19cc30f02ca006c06d846900fe139c2838755006209ec19c4b3f880e1d6257ec21d0315045e08a811705a129860cd819715da291e6eb9126929b171c283863c918b012c0394005800a286242dc5871dd521560188849833630aa41cc211033240423b0c761129a2cfa414c1491bd11d9613783448e470a7442d46e586c240045768d1a8ce70a3c3918fac889708341a143df801202221b1c7ff00de2e4449f4339861e066c0fa42c398623d42002cbc70009040618180e9809a24e400740b7939a17a44e740b3902223141ef4005942a0014074918a800b001450a409582a2365a026c2b31e89001633980e9000a1a843a48a0f13a2285c0598a010f0a24fc49e8947166e2c445a2889d15ba2e0c4848c8b0f7e1f0c5b1894902021bfc1c080b7137a398c6cb885506aa1e9c36a8237045a017404a89f30a1e2fac65e89a70ef601348d44095860626f404a86e512ee269c1798ab0816f285c07480050d4227443a48673016628043c2893d15ba1f0c1c087bf0dfe24fc588894712120404523833906660d8c3b2800e81672744507861714c227cc20d8cbd0f0a023c49f8945127a2d14466891915ba2e0c55687c316c62fac41f871b070204c422587770ef6147c41488330cde201442481a702d6014405980b705d20b0c17e89a68dcb40ac2a18085233e345c24286e51556358441c4a618b8a47945f08a6086731a8414b83390a76166c18d90010796033c2a147658cba12347888e4f18b90ce637484851fae12e436783390eca01ea530c5c52191291e0f68be11516345a4b6cde71c1d22d680082588ce7285407480050d4219cc50788b513a2285c4f189bd134e0d4c14e878502ee24fc49e897716222e0c62f845320de248e73a89f2916b1a844e88a1713c61e1449f893d16222b745c187bf0f861bfc1c0833308a627cc1b1800f0cba123446f86cb0da6086c62e8a608ce7285c074800505761a844e889e30f0a24fc49e8947166e2c4456e89090f860e0445a8a011b8e19ca45ac8b51245227e149889e92470a5c18787f915560f3245ac50b1245227e18783710ff20f32074c0e914291d6e60487c1034e0e0437bc2a905c514a6298852900e2) (q (ReplayFast.packedGroup 6 0x28045e68d9a8eb71d6c0974a9d81ea08ec5a586a30ddb2a6c3c787d117be1f34376861115392d2e07a823b0d5220de2bc90410ac21f7c7ca47dda35a24323adc0f51a861a8c15487810cba003c78180a91e5210ec55a85af007a079c87690b4825f08ec07a86a90af2158482080ab11e101e650b875b047603d403c90790fba26f450989e3142227cc50c8e790a2e1fdc5a586a313a2426420d8915025e20dc83b8cba96971aa42c58b468fbb03d470387dd0f9a3e2c26e82a90f022d2c2d34c018f9a1cdc39a905080f330043ad82a91a861e0432e800f196a30ac363819b00f200c265ac4850b8e169a600c0f50eb608ec354888f8b16366a3adca1701ea1d6c50c881d8fbe2ef23adc23b01ea1d2c35182db07791d2e4e88a1313c628048379085103a27ca1deca131422280483789f319fe304211dca0f142e03d411d875b077a1d2a3adc0f50d3a08ec3ad8b410d3e27444f189bd131e27cc65a89a7053a0d4c4478c0112ed223e44781d89733163c5cc4c01860e1a7434f802102ca163c06c80db1802026c2e5808a9aff05e40074b8788362e1a65ac69f05b52a6e72f85628eb703d411d874b95361a7c4de883d01ea0b6e1898d43055247fc3c08edf0cba46b211dc0f50fea283c16d823b0e9603d434f869d0eb530de5548d7f10991d6e50c8a11137a20f45a3856f210a426461b8ce685b7283c50b80f504761d2c34f89e3143228444de898f140241bc73c883d060e0aa43ad8c030f520d3416880610dba300c36f8de317e60b6c4b188e5186a14ac65a8dc885b70b6c673475b92aa253c61a8add0eb536364f189d1123741e450c89f31cf242146d1423b8e9603d434e8b4104760ef44f9891b141d0ef62e288930b020ef46e3853e923727441839079083639e45bf89151236221c4f18517116636342aa4ee796de15540d388eb05c60a6c459423b847633ba5a0c5751682397e2b08d7f9e52235211dc0f5047627cc2ba8b410ac2136446a423b941e1d2c72f80f509e21a7c34e8547060e41e450c89d113c628444de90990836145c48a891b047635fc443829b134e1554615808f1ece2ad273cd08f14311c464f3871113dd397e2e3847d0b4d1d2e07a87db0e95311e2e78cbe97bf1f345ef87d087f3393c1fc4bdf9c723e2a46ac5a71fba16ba07ac0f514290f767888e5f0b51082626e848e832b173c2a440f598661a9c73c8195000a03d43ec83dd197e1f646ec81c90b6229ec8b083770d62089c37f89bd188e1e144a2892d127e247449e907914222f7c35c86bb0ea21d3c24984bd041223541404bdfa1621c8c4d640f5986639e40ca80051dce16a45ef8c171d7203d4780ccc30f713b9e0ca80051dce1eb43e64ee7832a00143ec8bc29d770e9c3ea4ea9807a002c24380f50b5d39e60ca80051b071f646c14e6f89c213741f8800e9c9f00f401d87409c7b26fc4e189b513723afc4e04e3989c23f82707c23f14dd35363258d4c974b446485791c89177122c46f43dd87ba1f42360c48b125d06560ca8bbd00090f7613b86ed154a3f840204195800a1f9450b8c3307ba065486b8ba512aa42921eeca1718661a947078195000a1b0439b8785128a246449f86ff0d4e283c45d8041137a38e48378b1108860f743d44e398b5204fc82048bb8b621bfc221893f128a2c4448c87a91c7226f41eec35706aa1e945098f010dc2209c45d83fd07ba0f643344e398b6224fc58887a9069a1cdc82090a91c2e0104053813f001e16bc24285e3023a26f462f89a7155f0c3c0cb82d68d8f0c3c89d46c19c1e1b040024195942e30cc0ca8e0f155e1d0401d86c6955f00145578bdf87361f52557cc33032a1b1e86b8bdf0d6d06560ca8a168d833ed43ea4195800a30cc3538e0f1f6a0652128c291079506563ea873700822abc78885a91c7203bc07284850d821b1c0078031032a0a4412883c100992abe3ea873700823fc414885b10f0a24fc58887a9069a0c0c1e58139026e0b9455785ae9997332c3ab4e0f98661a9c0028397007a1f5426e85af14ae044c63e91789c1b27b44fe8bef13611f4e39683990fa537ae49d85430102166a6f4c3a5054e003a6efc5a90c8604dc0204dc7826e43b26dac4a90b5d367e2d48543028243b26b3c35f240640fa24dc48b093520e61b3883894d7345c5354c798e5a1f3a619ca6100092a4e3f18bbc94c31f8c5de860d0c1e0104468c72d1cd9212642489d085b3168416c487ba1a228a2424ca0f13c6114c4f9474b9dea1f3473c872d20a11bb63048145028216bc8208a928d870e8c199800e8d6f44742a4c5a921da150a0bdc65d091a05ea232c02b18f10fe61cd860f0fa5027604e800e800b001450c436b8e161d2c43d8a4883d308544b683f88167173c3db87b306d62b6c25a84ab002f467c2a1400583d2001435284430d4e07245098a0f142a1c1c2328a01002e41e45088785127e251449e891915ba304c3298ce71d1a387c2f7825f0165005e00286a70d4a07a450a84651402283c5098707039215244bb8785127e251449e8b45125a2b7435b89a705e61b0c36a86ed14b61d4479d80f7177226f44678d0b002e08be1a7822f192d1b0e00286a703d2284c50a8a0f0e0e1a942328a010a921e1449f8aeb168a2514496893d15ba1adc4d386c312ee0bcc0e4805d1e7a26f414e88cf1a162fe45a18e1f002e) (ReplayFast.packedGroup 6 0x145c55f4da18fea36826d1c60d0c1e010463cc3990fb71f6c63c4cf18b22006c3518d6d0c2a051c09e8cf0962f0c2c58b85950f312c5e3518b169b433b8441e4a7f853a145c55f8a7f169d147628e841d169d366e04a8a149b2316340ad864091b701c42db852a904b1c1c46d47178e2e209267ecdb71bfd33de3dd90ca8bab17242ea47b199ee068a07ac00901e91d4e2e787528c27052430946738f6233f21b9c3730ce52ade59a8ab69afb0ad47e44d73a31214ea319c7f90c6535ae0798d6a8bab1fac2ea4cf799ee386a6aec5f11dd9072e3dd81ca9587107c56140f5856a03d267fc5cf21c91b963fc86e499db0e3488240878556021a3a9c75316950f261e491f08c2700ec30947b18f624062339c02b1fc900d615d80348c5b18b43394cbf8a7247f265dc52321351c4e3258712996b0714708453d85fe14f2361c7370d8531a614e91a8988715ac8dc4c37a2563c4260fc14922452ade1278ab6980b196c60f4c018606418a5fec2f11c592fee1dd8eb497bf07146fe4b958cbe35723e9c7e30fa52d2e2e7853a89270bec87a448989be437a1edc03f09110cde24983da82230cdc0884b35849e3b420d6ca7517e629240d687fc957f0a742da8c6918bd249618d8f808e172fcc70187fd0bd62cd20d6c70b035a19aa45bc04722ed025604a87eb116d245e25586f8909f15e42b1884f0ac122de03c8ad2906f13d463748198a3e30123dad1fb12f21e3e40c8c5e8ecf163c190879e812b025403c86388ddb1fdc74d46398fee2b4a31ac7f70b1e3682319c29703fa07fc0bc8fef03460f541268638812b20743178095140118be189831d218502565078095142d189651b89fd210e310a04ac62f0c6601e431a8a190c5e278c2da89bd218638143768a130e0e24d44aa8957129e25644e88977134e23944968add121213d403787c10a6237ec312823307f60252376c5790ac615845fe80ab085637d231aca190e9633b43ad89e28c6718cc3768a168c6718bc03c879b0af22d2c31a82a90c6518d66a180790f3615e4317819d171630bc00782af0f0218d425485e315563f42376c62f1432278c376875b8b6a21744f98977210a35cc60746ed8c5e28643a5807919d918be1838079157d043e02b810f01110f862be8f5280f31bb403c42078ba629ec56d824d0f6903d60548ede80f303d403c83e101ea18bc3518079040e381454d878f197e175653d85d50ba60c2c6f08af9052224941ea839502cd081e07a862f0d46081c3a48079141e3f3c3b3462f840e18bc3ad4761907a26fa3adc7490de326f44d386b184062862103c0f5040e1a7c509420781ea081c34e8a12840f01e407a86a90fce1ac410385c90ec21eca358d0c30c5f03d4317807888bf1fac3588b6487c31fa41f0437b86f637843f58313178a0dd45b28a7b172a09347f3845f059d18be15483011bc21fac5b284b71db2093453d437b8fce0dec53d86f088bf0164044407980f2283a16fcd8b1dcd01e611d875b0c5e03d416f8079106e1a8c22f90c2906f03d416f8c370eb703d403c82df0eb61a8c22f881d2185117e2e2875908be35f444981370d6d1d6e37682df047603d43ad8a1313a228644f9908510ba28046078917116e258a3adc5c5173e1adc5f081d685bf0b7c376c81d01e918be07a88370dda03d216fcbdf01ea18bc351823b05be1d6c54ec57515751d6e50b89bd21ae28648b58a11142627443ad89f285bf2f7c07a862f0d462a7465a840f05bd2f7e11d80f50c5e1a8c5a58c4905be2a725a5d1b317bd2a7678880f50d4608ec46c863316961fdc65a85a9238a14446ef803b17f518ce78885a70f023ca432f8d908c5f08ec35480f503b62a7216fc62f0b62300411d80f519761a8c18585cb15da1fdc1488b991596007c319906307aa0f4c125839505be06d402087811d52198265dc1db0d51300603c823b01ea2f7c35190c297bf435c50b87a512ae284c4e88a011fbe28425a0ca2f0e0e28da42eca130e0e286231ac65f11aa15a478684e123ad18be07a863506161a8c2d8807917be2bb45a085cb0fee0a443cc8b990c5e18cc00f808d20c60f4c1ea885d07020e54127824b087a010487381a705be0b84691800f0f02017c37f864901ba19ac48a8aeb113a30044de8b75134d3006706898097bf03d418586a3047606745a58b8b185e03a41ca83930082122c46a8fd309c215a25c5c4b70df92d2e50b874b143118d607a830704761aa407a8a9d0b16171c3cc863516961dfc32e865f1dbe003c04d88d5003a122c23480a908812d2e3c082b3056a003c895848d11aa24bc17482751af12a7603c90c290bb22e4754843e80f30aa407a830100f208ec5a58a9d0f022e2c37a8c3100ba11945ef8661030a05fc55a885d173a0ea404180ac97bf0aa43c08ea907de3ed446a887297170aa46a182db1a7e1a8c8be8b8b0f1e460c2a04b8b98021f425a5c2a906022d2c37a805d1716161480490750a76150448785cd21823b7c5e680ad11e221325e6c2a900760e540e3885c97172d2c37a805d173e2e2c3544b9f8b8a160429d4b8b8ece3b4c32ac5cd1fe2066c32a4b4b85520c046a182db1a7e1a8c8be800f132f423403e8b9f1fe11d6e3258d3b122a2464588891d12ca34144cb86ba825f2e2c6014079942e01e407a85470476284c4f1812f0d4627443ad8a111de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c1a5834d19be0f4c3fa87951402278c2bc884f08d2179427390a7221616d407c46738fd619cc7b845d5867e0c1c59280ab071624e41588db110fe1ed40268041001e121c21885af0b4e03ac2ea85e3095e12cc25b84e511721cf43fa82970d3e1dd22dbc0a3061a16dc6d848f7851a23860dc81fc8ecb1d941a44887a0de1ea2085c2b7021521fe18587b518b914f6237846d095a144a22ec57901460c345c4853d08ba159229ec53d01460c3407a90b290af16bc7ce85a88f2b1e544f1481588da0fa47c447b585620e747c746f381462eb22dbcb5105cd0cfe4f9833f0fea1e0c09787b5141e1bcc3c1812f07160c1c37881a7102a27844f385b713dd205619f86f3104a205448d89ce904b1fd472a48158f0604bc158838b060e0b9404786f1034e0cfc37990790fea2b4c28b869d16de106c4ea89dd0bd22092379c33f0f0604bc158838b116a1ba4715830705ca1fd45698acb1a7e1a74007809b0b290fe650c885d181d0cfe3c1812f067e0fe419f86f321ae28044f18a170b6a1e944a78add10ae2862379c783025e1fac6f08f7114f6092437945b78bd2205219fc783025e3f3c43f87df067e0dcc2db487f9f9e278c50b8783025e2804191838b05620c1c59288b5011e124450c85b50bd238744758b85162224144b18c8b18061ea43108c0f16b63fdc73d82631d95215e2f49218909316d42f487c311c230823dacc790f690fe63ef839107f21f443e7860d1efe0c1c7b448259e5e339a3dacef50b6f16dc02047959426283c5008a171f0e27423c7c0750132017a3bec3bf00811de637e8b8b152d1d862468c5b1d2245bc8a58c488eb7183c6f4474b86d200c407580868e23256c11046f185620b8a324cbef1646024432446c3883a24aa324c5b3000d16de30783a50fa105462db81510c4118ce6188d58877f0e941df445fa19e0efc229c04106e70dcc15c80f31c950efe07884cd0076183c6f4837b891a0f9a1b9c73704361b0c32e848d0da50cfe3068e7d09161cd452b85af033a2e2c19f86ce866706745c5431f8f861efc1c086ff06650b7e18987f715760aa467782e30c523a4c020412f942a283c16f837b10fe285c16f89a7063e04bc16f837b134e0c7c32480950fea0aa47708ad3159641e434e859506e632b4535861486f7283c4d3837b063e0efc04a85e5025e282c51b8b410f7e258c5c28c351ee6023c5fa8ab4825f278c1bd80950bca280450c874b08a633c416d921921ae04ba229c9e314021d6c50c43bf8fea0c7c5698ee10d3a0b6c6c6431f812a1834307831e86f7117c1bd431f8fbe0e5c7998e9500810b7e50a80d39b36034c16f89bd0bf617e42fe85e5141e21fc3bc89e314320c7c2298777077e27ca229c2bb0116007c15d8a1713e627444bb835308a623ac5a281d90c66263a18fc7f70576162c18f86b18de2080a1dfca1318d6274216fca0f1b36034c2fc85fd0bca0efc4db8041215626e40ed89b50836406c14d830707260b7a1dfcd9b01a617ec2fc85fd0bca0a7435885c90fd21ecc3db824f1f9e2f1c5e28af9122e12c48fa8711077e27cc28b877d110e114c4e843bf8b16191c1df87988e23277c020871113ce2aec2c589cb10ae0c1c1c98d8a8de31a8c3ca46b1853a366c06985e513c61ac44fe85170efa221c22981db13b50c7e045869d063d1ac62fe85f90bf617944f187f70de21ed43b0878f19f61ac23b0c7610d461e3e3c789f28f6b1fdc31a8761063a1e7c314858b003e010414583d316a207f23c7c29d0a2e2d3c20d907d104a27723b0c353053a0aec1018e0916424512378c2bb13c60a7404589f30a2e1df444384530de21a744e846f1863e145c3be888710910c7e2c5850d1d4a0074774408b8fee18d40b2831f0b1e368c34f802101b6036404d804101160a3c1c98ab88c671a7c222c31d0c663a920a1c7f30d3a14345d740d39b36034c43f878f13ea279450189bf0eee179415d814314421bc43b087b5030e317c678895513a623945c28e87088a153a3c7c87f137a1bc447b85e50f1e27fc4fc89fd0e0e3154899478f8de20aec41e89e30bca1e3c6788a7894ff1ddc51b8da5145d23de15d8a7f0d3a23da53fcbc70bca29e247bc8f7107929e650b906f10920d4c68087a891ef1fd418e82971a5618540a48d028f1f285c837878f12ed1bc6306860f0de121fe7e790788de31f7c02083990f9e1cdc83c46258ee632ac3b640d3941e366c4f989bd13c6145c0698da10bca0aec14e862511ee3f3c43f88b312c623ac22985e5107a486467889dc8c4b0aec31287eb162e1bc247bc5e5057620f46788a7e8c4b145c3128abf140e2094506462596821892069c9bd1b42183430789e30fbe179415d8a79063e2fdc02083990f9e3dfc13583d3079a05340af88f71bc2355457c837719222cd4255859101a647d435481f51852068a47bc9f113fa47e447b4bf78a2e010418f8c910b221f7c1cc87cf0dfe31d420d89d094f31f7c307860d0bca29e47e78bc51ac2371c3a08bf69b8f37847e787df07321f3c13583d115f22cd42558d898b5a305c75c4a79853a1f7c53c89f113fa47e4020897306a60e640378c5f11ee1f3c4aa814d04d622346c483d294f30a743ef85171f6a1f3c7bf88b311d637b41838a789b4336844de4a7f853a29fc87989da9b470c7c2c88d849b430aec6d18da0957f) (ReplayFast.packedGroup 6 0x332e86b893f128a3554588892d0f4a28bc50589fd13b628a42f584f50e0a332a625c489022216a469c8d310fca312a69cc4890b4e2f8441881110a1e34e466786ff1abf367c3ea4ccfa1ae35543c289d9141228b451989c5135e13d41a98cce9aab25144968a1313a230345004c4b989601943e84d398912311e3ec8c469a6300ec35b448989123fac681c7e31d8d122641885fb0bca31d4244860d1a06196421c8feb0e762d3a681c4890c1e18340888c19088a2fd41f28016994f46dc4dd4489906217ec2f2848918eb16c42e787e9a1ae1fa44ec8a09145a30e451947e98f0a24fc58887a5145e282c61f89da89131834307848900811d4e25587b8891318343078b990bf6044441884890cb231e46b98efd001d122608884891062183435686f522e2017421c83eb002d13be2778a3289131cec088875313160dee24483e507d6467c452411186f604442d143e780fa08fa144c6590fd20102088c1111fd61f8c65341118222168a0e0c36105120f2a088c60d022220c435681c1221231e47d141c18c1e183402088310c1e18345cc85fb074607041f3800f01e631d477d853a87cf196463041c19fe217342d0820d170104460888be107ce183430781c115ea4404392844512a63bbc00780f31fad0f9e5b7917d17c22d9c1f341c1822218343078ddb0382440422286591a0643e2088c1110b452d9e32c8b668b472dbc54c83a105621ce42d1804098ef056463b4a97a1ae20de4ec8a09145a20dc51941119a620e44306860f038220c42fd860f0a8614ec2cd80d1019e01dc7f5800f0cb22fd43c08a970b5a04441e54d3187223fc42e685a1170208347f54d2b8e722a62688c8d5091e215c0168f9686f729f408583730572327c0078feb06f53066306860f1831340e2e685cf1dde1bd402e84449a0306ec346423f855623ec1b3823f069133ee3ea814110ae16bc678c3eb12a52bbe1d38aee951b0acc5464225844a43ea66eccdd1f3519de33b82e699bb088c3b0800e92e325c429e4cdb8a76150448880770cba003a657d17d0a663c42655c3e522f9327e30687350916126c2d7865d21ed324629d8be123b50a1e107828704f107ce2c48eeb01060c640f98589063228e402e879a98f33af402e43479d860d1a63ad1930a85312e3068b5690631f7c418860d177920c6418877f18621f7c02083990f9e3dfc7d048319896356461888310c1a003c2438d111f3520c67a68c310fbe20741cb83070c1220c262ac397060e35e2618c7df0c1e327a399c7331d99306621c844497ef06f4185903697eb03e41f584448f2f1a640de830b1f96003c3458aa507d60ba43cb88d497df32bc48647978f2e189c3cd4bd38e661b4a5d7c5af0b4e044c7544bad838a19643444b99801a010421c873b1abd070632d82b70082433c39d81c097131cec007842912a52dbe1d18fc496cf1ce42198686969f07143464b218116318432b865b0cb21dfc1c583072146003c0798710962f00ec00782b90e212bd65e98040957f08f41104abb8b4a12045c04ab989be138c3434a9d8c2a35a422247118e220d2a54bc26b04ce1a2253cc26d04e21a2252bc0f110ad29366c08a1893eb003c246892e939b03cc5418db5183125b62228b51154a1a22495c2770e85246e348887f8fea2b4a3f4c43314991e5618e81bb051607da3b3c9cd139e275c60889d48ec3137426c8c048d831fac7b8462f8d161a1c13a874283831a240e08181242201022edc30b1a7111163458f7f0d0d03e626e84d90d0d025634484e10d15022e07c808b0bf602541d08e06871f0c2c3da408b81f22a7404541db9ff2345c367408b81f2076c045433b84ca0d0a16fc64b0d75034e15c8b66811703e43c180d301f20b7c3f9808b05560d7c18982d107160d7c52a83cf02ca043a045c38b05be03e42ed838f007e00ec045830706762c9415380ac871f0b7c07c87f3071e0ac41838b99164a0b8c74f8f8c871f1fcc34f84450ece007a199c24d034504ce5418217041a04ca16fc0f90f060ccc069c0d3012a17e42fe82df134d0cce07c83330bf217f419dc7f715760e2c183862907a61bc41338040866703e4199833b21ae286450b838f0b621e9484e8954871f03e43fb838f0d522b4a1c7c0f9071e0c745928e9f0b510e3e3fb86350b1e2bd4354433b81f20ccc3b08a170b62171c576900112da1e541c7838d00820cec32f862e86770e0419d86c10daa1bfc5c68a188f2b2bb44b68ce50c5d1d8607c87f715063c44007838b060e2b4c02686a88c5f003c32e848d1e22171c207892f117239bc21f445d867e03c415384cd001d0cfe01d803d06f50cce3f48d3081f30cfc07a86091a22025207ac33f01f20254305860706661d842bc900d0f2a010437a862f19b21e6c02e845d01ea0e4c00e882d001e109c2348f910a2612bc8504795867e1d842bc8f348ec31e5419f87f51b8a03e404a860b0c0e0c1c3b0479586660cfc07c809510fe1e5248bc7b706ee245c6c4487f8fd6182c3038acb15a6156c7df86a8909f01bc16243339f9e0cfc07c80950c16181c18383330fea37143b0c0410e7b0a3c1c98cda866701041c98939105a003c69f865d091a1d8419991f50ce700b401586fc8bab0c743fa8cdc81f30e2c2ea867305620c1c19f8db1003a1bc40d3893918c2061400781c71a7e0fa41f6826704da)) (q (ReplayFast.packedGroup 6 0xfcc49b843f13e227e44a48de309ea36dc6f986230892113c53a8875029a105420c801114923734093812312e60a940418311041603540b49054887f32f40478b6083a726ec4dc89c3083613d461f84490b620fcc28741ad8c1e183402089d10bca18242fd870503821adc13c82530e5a1e1449f8b1107321cdc0d6843f03a618962d88934887f1e144a288cd0e5a06b44a38909127e227458883f3126e10fc4f889f9134625246f184f51b6e188c2248a7508322924093812316e910fe3c28945127a2e0c48c841b197a2fac04787770cde069c46c82ea83a7179430485fb1062044438281c10d6e1e1413c82530e5a06b449f8b110e6e183421f860f1172074c4d186251ead074e0e081110c12183421f88b90bca17ec41887050d6e1e144a288cd04f2094c39681ad128e242449e8b83123224b449f8b110e6e183c20d8beb0eee19bc0e986258daa46ac31241d3994e3d5c3d389491bc626b41aa84f5181611340e98a72835b1e144a38909127a2e0c4a28919127e2c444dd89b9138626744a4841b197a2ab45f5883f0fde13d438487770a3e188c6d9812503591cb63c28947121224f45c189451232233450589db13fa28bc705841b197a1fbc27a8709089a02d63118125016a210a382c111141d1ade307860d08a5189677f800e844b0bfc17241c1844a1d740e042058b0608120e0c225022220c40e089d9144e282450f86251466298451684f50e021b5c6588929123a353423985a70b6231ba312c225188d07061128111038216c42e78a9321ae1e1449f8945162224b43d28a211416276c5148a2f0b4b13d47b042938526066c0ff41c18382089454941c1844a169c2d28111044a169c2d481c10c4a19862a48e4f1abd18961c88a8301d603c4111800f056e010423e8cea8b4b466c64041c1844a169c01f803b19360e640e08ce10fa23dfc13885490b470ac46598f78838308942d3803f193600ec2a482250fa6169c01f8c9b1062143c0888c470f0a251448c8d57127e2c442d489cd073200ec2a1853b0a42034406781c11bae003c10b834d21d1126e04182d6891304444188c33091108961128111106230cc2fd860f0c1a1226020837f8e5a1f8c147862486f70a4c0ff824d0edd085e15b8041042e433c1a14341879e0dfc1e942258bf617944188c75044a17ec3078609022220c41bd905d0682305c75c8f011a950dee1128831022218242fd850f06f6435c66687851c7a24fc4a28b111232389c6ab437b844a09e63ec8dd8844b20c42fd85e518ea20c40888c1f0c1217ec112877f1fd609e41f983e90cc2085c1a1834d06f62dc450a8785073724fc58890e886f7089413c8ebd159909e6112877f1062307c2fd86090a8614ec2cd904d01a20b92112c8310222307c30485fb04f21bfc3e3822506f6435c1cd8785128a24b44f98dab141e284c75f89d086f72b443db4225983e089213cc831022218242fd82790683435c1cd8785128a24644f98a0f1426274469d8a1084f3089482e80eb1bb63bcc41881110c1217ec3c091531ff60d047f584050daa1be41248279034e0dec1cdc9d913f6289c5048a2d1226287a1bdc785128a24645078a130ca62842112cfeb106217ec30481110c1a10fc11287810586454a112c3f10b4a12045c0820d1bd600c2088c2250222182467487050e5e195c3048b6f09362a1c0204225822208943928ce1075204442d182250e4a33847d98609007e10dc7818cdc844b0dec2e7883102221adc86b82250b6212221bdc2250b46044430485a70b522f842a48ed5027e35245818563086a003c2b88209005e1e041568902844b168c08886b706f61824670839b0ebe2d9c8be8d9f032a16c41128ff08ebf18241cd832d0081168e08886090b451ade304917f1126310c09f8437086a2a8c68890cf19c10dee418837b0b62173c86b8489022219e63048c8089131bfc41b437b822218242d385a917c20dec244867923ba1ada244c6091abd0dee30485a916de03c4695804082231224088837b19d21c1661b917d19d2367c277c72f19d2195c7f888bb065a41421bdc4890e5e195c306860f1fd60dec2778bad183113be397865709de123421c8f7b16a209b4750875f0d9913be32b8bd31a8209bc750437b8c1a183c5cc84890cae1cbc4888feb022220c4277843906f6002c2468dcb13e913be740844486f710e41f2837b16951226244811109de17142d38be11b3e1f943e844ef8e0a12240888831189616c42e784ef17c232ac8be912d11aa254c37f8725152e2c143f444ef9896173c2d884ef0dfe1c9448747e9a1ae1e1449f8945162224b45d287e8921f20c43e6d0d7106d13be62585cf1fe216c4382848902221f343f18224873700f467d42258faa0e043e688310dea0cb41cd83b1076a0ee4144804109de08947cd800f0cb603e2112c009121e0892277c4ef01f21dfc8dd8ccf142913be2d78f9b01ba265c2778ccf942e332e4098ba4989720c424481110b4e2f842878c471b3e1f5437f8725199d20de6658785106d1c162448c851062312c2d885cf0b8a435c38286ff152e1e14665c93f128a2c4449687a50fd328bc5058c0d13b51c1641884891896173c2e2832d0b621fa486b8ff1044e1ab40e487d50736010425d8ccb0f0a27644fd8a27141228b45198a970bd61c143d2882f12ae220449682811815) (q (ReplayFast.packedGroup 6 0x423401240b381a6019603280b31062183403285cd0a26182402780111fd61cdc488877f0cae3c2c0c181c08167013c00885871fd61cdc488865f19b501960328609009e0044059813710b611948468543233e12342428f9104f200c4307860d009e004441881c10082003c107865f055a06ca0c1c1b91e7d05fe016802b125e1bf424691d4826f3fac02787370c1202cc0328543233e09e47c8848d002214ec2c3883100b6183c30681c1026e016402a83a720a504de29d85870a8614846518137001d02ce7f58065016504de0158779235502ce027872f0cae0044418853b0a8629f48cf8059091a003c12c818312650196307860d08a6013a02dc123009f004402785c50bf615fc2d3805b193614043f2863c80b7013c3ac8010809f20c450a8011035a016c059817f00ca101c027813721ae169c2398785127e24745088a131a9a283a032c2a900ca1e02027ccbf0b9e16a42d3916d009d06b60bf80b300b63204154878100ca06b43198e4f0b9a3e6c1f7820880cb320419687390cb21a0442b8d1100ca0baa0d6c0b300b619820bfc831142a05fc05990d482ff016c623413389b20fac42b40d381a60042079c31b1a6d034e3f68a44816702cc02d801101a6100c20381331fe214e411f88fb01e646ba099c011080e100c10085a681a702cc0998ff10b9a05fc06980f307cd05fe155836704222972069c0b3055604cc7f88367035a034c418805b02fe004483a8041149e003c1f68a9909ae07c40e041ad8746112a099c05b01660aac2d385a901e206b401783670266088c100c209153104ce0998e68835b16a407885a70a861cfc23e8a4706be085a0bfc2ab16de1e0432d865902fe2a643ad8739008105fe2e7908d001d02ce41880b31429034e1d280f112b502d610086bc816706b402d85a901d6169c54180111946466c54c405b9062016c50a404f809e330c37c8c7d0549016e307860d0082004402d87c70166183c306873b016a034c20184071bb605fc09b85ac82ff305c00782ad0f0205fc6868369042d034e02d80110f8e02cc3c2893f01a616c44a140d3816a1824418801100b61f1c39d860f08ca41d40b3826b0f96150c6b3919f1f2209e40e0830f07a502d602d80110f8e1f2c05a80b31d66435205ac05b04e200443e380b30f9602d406990d4816b016c00887c70166183c30680b50806101c00790d52002085a05ac05b00221f1c05980b521a90b0e48e8b1121ae1ae48de8a16816b016c13880110f9614ec2a185870a420d1a059c5cf01661ecc3db80b5049e1be215cc3a7204a450202dc05b035b173c09bc5b12121016e09b81ad211a417402d8b60854b013c56d8fec835b004409b885b0c1206b213cc3eb1a9d096634d81bb1712196c344420d938e1c8c4d8420b88520fc209bc13704f243520e0c6a7003a11aa09bc60f0c1a0104307860d074604dc15581c106d2085c1a1820d0e950706304801110b6101c84681ad9a7a2d8209bc137035a0b0c008860d0c1e400410b800f08062ee465141ad826e0044203802f005a0b0c68a41378746183c30680110f9e06b40e0848f200204da0e0c02f0f62482c00782b901e6034c3b2826d196506b620184290cb21a3c1f8826d1575065634d81f6826f3bcc10b800e816b101c2558cff0b5900464188a150022070405a81370e3e392209bc1c1016a17140088f1111260654077800f1a86004405a81c10b8a29642d384850a22224c0ca81370c7e160c788917d1489065600880b50b8a06b40ca81c0835b02d40e085c514b2114a088cdef007e122c5d7800f0d9e187403e8eb7232d02d60e080b50e3e00443ea83a9016a044424480b4832b3c448be854882231f8c77a40b5832a02d40d68259041607040088111153601043088a59163e39f42e8853518fa0ec41da82d084b302d40d6819506fe0104105c0110382320415481cf1a7e449400786c501de16ba0d6c0b5032a07040088e2306ce00bc1558259074a010406ec73509162a8464f40b5841602d406e8785127e2c4450b81c10222004454d8571137a32bc3128a4481bb082c05a8011032a1eec1bf82a5008204843828785127e2c4444e8a17035a275c4e7899f136a37cc62f88a70b6216a406e8b7518d2096c1c441ad8dfe148c4de8a0114261e1449f8b111bc6251448c88cd125a13d43a786e113e6106c36181ad08910dfe00881c1022229642458baf0b9a10f428a914c854b004464040b5802207042e780b5039e0f72105c19500220704711820b07220d8422e8ce5193e0102105c5cf0dde47ba0e9c82f1be5065600881c101ab1cdc64040b58b9e0654788917c802317ec3068111106200447f580b5145a30cc1bf40b5906200444ec85fb141213d40888a1f03823fac1b989c50c1227ec20d8253024628cc2f2852303a6112405a83f3135e143c2d88ff10b3e035461c41d39192231c4668b1117062ab44838df30aae1c244858622816b0a7409384f5030e16ec2dc841b089211340d68955129e25645c28aad1212155c38480b4835b36dc1ff41278c9a1472008c1c1232a0042091c7d90bc10046307860d008200444e840d58daa35ba008c5e50c1217ec418870504a607041b982790e5a1cdc0d68785128a233449f8b1103a6004428785b11fe2167c3d2820f0daa1b3a008c72d0f0a25144668947121224fc44e8b110d5e) (ReplayFast.packedGroup 6 0x3764f0812713d90356154809f044902ce36d827f0ea1013e32d81b7012900960088025009e022a012c03b007e010c00880b3004a28244fd89eb01aa28cc1cc8a611f8a1f443ea8a2d143e1cdc7bf8271144e3bdc36b89571242353423985a31afa3e6a06ac04307322a42012c04301aa010c3e98043007e037400880b3022204cc01d832d1f263aec37f8f8b1efe415c6be8f9b08e6326c012804520f2435c3c28d55127e070481282c2804b00fc6888025001d04ce3e980ee81bb010c3e980dd07460dcc059803b007e010c00880ef19c21f447bf82710b4502ce12980430022151c088804f0266287c097837307461f4c5198a2713d628242a38a2d01662fa477b86d70bce17ac4ab88111242235c19b8d4c8267010c3e981830086004408880d50f0a24fc58890d7214a28a40998a0a8307010c3e98011009e04444f689e100860354093417f940628745108ef7143504ce5098785127e2c4477b8a16824f279c4f289e90f0a1b5c380893f128a2c4448e892d1232318c8858d4d0ea21d3c36185b90b7608c425e88228223010c63240dd80860e8c54840d39f221f22027c043065901161f58f9a80873fac02780430022022c0228ea10fae1f6c32b873706e6183c3068609038a262c34486970f2210e46ac901d091a2e5c0bf916f171647d2058c6570d321cca022c0110116195c39b860f0c1a1824139826f12da3dec36986971f3d010e30489f3009e04dc1b986090022011409782530bca02c402180a70f09010e2f2804f002218246c1804506e604bc09b80b10a2e1cdc7368253145e28844e38785127e24f43968b451706110c7238ded0822023c0128b611bce010c4d88999053a0bc46e888b30f0a24fc575851711b624f45c18e47083a107c6f689471212193c324870b0b66341a058c7371cda360c1b98a03141626ec5038785127e24f45888b451706391c6f68411083a023c0128b611bce010c6538e7f134a263437087a30b7e0bc472640a78b6a24fc49e8947166e2bac5c18909191630847238ded0c3e188425f8132808b00440278d830c121cdc1b982530bca340c32b80a7141227ec4f58a2d146616d44c5841101a625544ac88e5170a242461081110c3e18840228125016213b464c40d39e824522053c60913e6029c02786570e6e17944c5841114ca391a053c04f0cae340c0088d830732182439b83730bca27844ef89e913da26dc3c2893f127a2c445a28b831be607144c584110a9e155c40c808f01ba379c17489a113120bb40c78ab08087145c3c2893d1706010c5da800f11c60fcc45c404f8022013c04587df1d8d013e1cc86090bca00440c180a7143e04bc0278a610167289c51989eb13f628245168ef7162202ca053c60913e623440c180110732094c2f281370316029c5038a2523ee28bc50e864b0a2e1e1449f8945127a251c59b8aeb12322e0c4848c8b18422b146f681330c41029e0538a05143621ec3c2893f127a251c5758b83121230846f68e470c4202c420f812510dd029e3c2893f128a24f45888919170637b405380d30c96280c77b8a2081a7023c588851716c2083477b8126814f023c588851701a63bdc0538a20831717940c181370f0a24f45c18ded011e013c3ec83990c1e18346608f7f04d60ba45e18bc50792245c59a83d0809f1f641cc8365009e1eda077c9f713f2204c0774183942a1e1409b8ec91a0624fc58890d7142e300c50041378022278a099c1250162210a093c9a50e4626ea088c5170aa103be8fc8c6313f903761548aee816723ac48a80b2814f029c32940d3811e280c70a864b1166069c14d82ea816737b4329808f014f069c64940658d36340202fca4113d1013e53d85a1151d00460278a930021016e281876e80b304cc2d7405784da0d0a027c60f0c1a01044688010804b0e9c0df82b305d5004601285fb0022224c2bf804f00ae170a027c04f004a17ec2e28f11016500960278011004a101c02c812700b60194157807d024606cc03c80d3026e044401e80ef01ba16a43c7805f0a66029c4b8818b0039044602090b90e6a04447f84137809e049c06a40d381a61bf2093c0590c1a183c032800900fa0ae402040d3849e0934622405980b2019402780d3042e3202069c05901a5016e0088407009e13bc67486570e5e29647de8b5112da2b3c3474059809e1834032860f00820dcc30485e500860094418805b00b228543c2893f16222d1450789bd056a060c5098a01134e285c4f9898f1bc60a741788f5706a61b840938e4c80b3183430780410e6e004432b8a7d1222016429f845108c21a1a06ed14f1e0902ce108804e80cb0044012804f08060842012c04f002220c403280b31fe217342e784ef040241d4012800b055e01f42a0856d01ba04dc0c581ad0e6a04420d6c513088207020c5c07d239d04de59a8fec81bb0dcc06e8d6a804b08040278011026e385c01241378022080483a804f00ca02cc27785cd1fe220c409b8079035a144c0f584670a6a062a0f5cf0b18f5062e45c846b0382003c0cd865f055a084c16981eb031504de2e7804f06e604da10bc735008203bc2d786c51ab1080605982011062173c2d8820e8423073c007420fa12e24fc58889bd126a285a100c04f0166173c0d9c0dd08bd06b601e848b1f3504de02780dd0ef9034e06a804e816701940278f110166)))) (q (q (ReplayFast.packedGroup 6 0xeba1e4c6430c8214342cc43c38fe22be41e743bf963e122c30385a702261cc432b8d2511be29ac52d8b8a876b10b46a943b3a18a0eca1d7c6570a950ea611e8298874f0fa4006802f096a3f521d2c2ff1b61098e3df82630f850e8e348869904050e8618d8b26873312d429d4389870236c21bfcb630e3213243384373960a20f21b4c57f14e10d9e47984a317e6170411b8f18868f37ec4224337852e1a84668432d860607f209bc585026d0b4e2c5869d14e10b0e4f785b5146d0ae62af814708890ab615483131e662c140e18258854f1a641548b5320722fda152c77b05e60b0214dc7ab0f090a4e0bd90f885171c1c13f85e90eee31aa13fcef916fd09e62c085c284e3004450c426f8d222b02136c65918f50966486805517dd08fe80985a90b5a156c26d8098847327c428b89e0844b18042ba8562844746ec01842178ade146c5544201807a051c5b6884c83d71504827805500162aa46f28564837f06f455e41378fea2cea07ac6570d322fda067c0f9091d02660a3820e80eb02645a9822501ea161c04c81eb06ea033c230845900ea07c4018407586ea0c6c03a8bb7155e0abc00781bf09521d4a03ac07506ea04da0dfc77f07e104de80181e715ed033e0f58375044a03d42c380990636006c0678291051600c40df8075026e003c10082a9231e07941ca82e8837f0dd404c831b00362edc67a8aaf055e056412c40cf83d6124c1128925033600c418d801b03fa07ac1ba80f500ea033c6bf81bf042e08020f5c31b03d6018411182af04720b42111c0f50b22001404c831b03d6018467a8159044a06b400d8223032e08fc0fe828b04b3003c100c4010402010211fc099063607ac0308cf502b208940d6801b001e100411f8b5104031094100423f81322c1211cc1eb00c2026418d8cf5075e2c12111c099063633d416b83c3124907ae07a857b0b0e16342c881eb082200444f18a1513e628043c28517127e24f45758b830a56391c2da9086842f079411141eb81ea08e40678075044a15ec2c3858d0b22026418d801b000a085c0fe892502f22d8416681eb0ff6301a11cc099063633d458282a9075e0b42112c099063601fc0af8cf484470e5463b4217800a09ec14b801113c628544f98a010f0a145c507893f128a238c575892d07e614ac23591f70b6a139c5a0875483d70c6c00d82930062006c284846b0802003a0e0c1bb008103d604c80f3042e088c0e0801b0636026406b808303d62eec00880f5000a0894148803109fa11f48bd8470844b088c04c801b17760c6c06b8083002203d4002807503d607f44928179001e066c2128815094a00c2111c1eb00361a6c216846f09fa00c40cd82911249070600d82231ada1a6c0e04223813203cc10bc1591f7d084e03a800e841f004430a41eb863601fc061c15f1a41026604c80c303831a8c002c011000906ce4f18a15185a27ca09bc197055a0dd483640c3813e07ac18d801b018606cc0e08041084a026c09b41c18636006c10940c383d60c6c00d807500fe030c10791ad038211b4212804104270a2c470420f801a04da0e0d1ad08022aac0188291038102660f5831b00361a6c0dd8099008210b40d9846f0106135c40a8b5c81331a6c18d801b1f5207ac04c814502b2003c690842900fe11bc23684ad1556094401841bb83760a2c0fe420d885a080627e846a83f31e1451941eb802215ec2c3858d0b22023c4f989e3140228543c2893d1706387450c41c183fa0b841e541bf807e00ec14581fd16a20f2a0d9c31b00363484237846d02be12b40d6caab1cc200c209bc00f0223065c0da81fa81df135c271864481bb1dfc89c40d59c1e30ba02cc0110c0e15643174011802217ec3ae40438dba1b7c41340258dc211da008c0591862035402c8011011600940218b57008103563ef8059942a037402180d500b238e433c40dd8022044402c80d5004a010c07783a115321d3439584dd09c2135c2d385af15b2158407580a30bc616742598a990dfe0ac44f181c1026e069c79f405981aa0094021804100b203741df80ab16c2083c0e785b11e223b54007412f87e614c2093c19d171630ba06ecd8300b303540218025008201643e88ce101ba1f8c3a040dd83f2035202cc1450282016456c40d58086004406a80dd024e320c097412781aa049c1cb8e7c82ff36dc8458cfc824f044406e80d5002200940218127072e1f5437f89f30f0a24fc58889451232283c4f1893d17062bac36189bd1402285c2da8e871bc6317c3d487a506aa128401488bd134e0ff4582808f17b9049e8288ce881bb0354012804301ba03be1d08e7d08ba010206ec0d5004a010c1d082b11cfa402c11c804114f6121407885aa81ab28540088111004a010c06a8397177a1f543f186ff0e82137407780dd024e145c0bf418b85f60aa47b7417fa0f204dc3c281a7127e22cc14d88d505d5049e06a8043177a1f8c1cb87d51c9e04441538127034e1bfc00880dd026f41e43c2893f128a2c4448c866b02fd049e15883971ce63da206ac111004a010c5de8c810e72049c0c58137140216d402081ad190a320439c86ff072e004417d82a9205a03541718597003a19ec342853d0f9906b62da8c851995049e09380408317044450b4127872e0ac407881270e22070c659418381be0cba099c65b1219049e07883a50689) (ReplayFast.packedGroup 6 0x104398888a840f081c5b24119896e0f3c1e68119049200c21dfc01121010cf63bf82e7030a3b7a144c2692041029e49e80a715ba098a04dc09f01360a22198c3811a4d0c86041833c862f02042e8853e856b1bfc2d88c5684f30c342be8db9147e10dc13c8149056a1dfc2db4279927209e215ac57d147e10dc6dc81490b6e2a9415982b5084909e66b4855f198909ae0a4896c808b022c022808d077e02c402041bb811a1aa20d1cff10a7614fc82e84070e7d033e046869f001616043f9879f00160c8418b80ce811b023400580cb0dea09ac351805d0022032c5cf8a0121ae06ec13c89f31da616c43d2895512ae253c61a892d15ba068c5158a31144616944ee41a3a1ae45ac4e88dab181a287467381a3182509e686b827884d70c2c065800b21ae0234008826b140208fc4f9879b0b0a09e613c89d1055f284c1458a0e84f328ac2888a3084d7002c2c0879a847f15bc19841bb8196285a0d1c5e508222132046c00b0d3202342998585003e068c6118317037508263bf8c891a9106ee5ea83b92059068e0058055811a14cc2c2801f0ade1a6402a417da0621a32027c6990616013a067c279173e171459f408d8b120c8472140458afa028474c400b8016022c1bd808b001638d400585d501161a6431a80450efe352404d9042808b022c34c8011164206f422f817d019e025454e8699037a033c34580451b39002e2ea800a81131a641858cd9151a007c027c66d009e2f5202ac30b037a19b45ea845f009f09140d1400b809e022c34c831d011209ac11f8209001607fc3ca801f0082182c528400b863a002c004805501161a6459080cb034600bc015819d091e02348fa8cd9003e06ec7d3804084d71fdc58c423f81120c74027800900aa022c34c80cb037a0ad482181f71c863a7c0d1819d047d0826027808b0c0e10dc7814089863a022c04483b904121dfc6634209809e022c067c699056a2fda044cb190115013e045804f019e0034044808b1a921a640088b210f2e05f65ae803d00761d0a067c00d1a921a646b48a3c8113013c0458d490d3228f421480598b2a14ca027c08b1a921a64008800f009e06dc54f86890e8624ac01d8089085e0162044c01101161a6402781b70d121d0c135801f02fa2fda02cc0ad198901560458699002209bc573831700aa352420e808915720164317859508b610a47d4800e81130154044843d0b5d0226045826f0d32004406782af005a0224104443d80aa022c1378699021e08241578011011601540878209001a10746a48ae704de1a640658c49041610f42ca4209a25e0824007441d862e022c5738699184609bc313858b0c62007c7d4800f0b4e0abe0088481019d0156157800909de022c20e8eaf00aa2d4a20ec08b0d32107461144ef862e00bc0cd84ef055e2aac84444ef805600bc04481ac8197032c28d85d30b9229ec6f087eb15f2092418383d5079a04ec75840cb8a36174c53d84ef011614e41868de10fd62bcc57c89ab04920f541e680cb02b214f43c083931ab20acc144c289001d14f63bf85148a7313bc71a808a8a670c2c721451d837a1a3228dc4c909de022c5908de10fd6330c3db8af9152a16b48fa8f970f021456183867715a5082618b8a3a819f0824678897f019d144e21a8952841313743a18209007635245fa451193ba244c51144ef89de1fac64e44ef8b9e1b02276c70f0465135e17282e31a7a00240e344d38082027c1ca8d788993132434887e7162a022a264c7e715a50296052800e897f09d4133876c897b05943fc83d489630aa47b280a3195a32d2252c03b0e79122615482e5165204e408b433b8ede0f143b542998f0a25045b9423d85620f2c14c823d06850a66158833b053111de28285f90c8511ae147906082e7193c45981730cdd04be097846a88db268c2f480111365119603f82ff05a10cce30183328873184c10743e189c6083a1bdc69907c10cce3028040851b10e42698b58832b137c66940a9837a1a546639013028a3e0c8188d490cb61a34054809b032a134c00f837b034607ea0cac1bd0d2a1a347f98041051a23dc0ca845706661dba230c3092091117e006865b1b3911763988d2e88b30c0c5924453873a3962228ca532025074e2f781d2822f045c0b3444f8e360e0c3e0410d8ff20432225c4290806119a224c0850bb214fa220c9830e0625ea126c24d033d10fe55c8444883b0ec4816441988323d5432b8f6a88330c3c20c8673035a12ac7f38b8b0839079e34381e70d1d107618782d1055647d220cc30f0832107463d443d9ad21a1c737862e884b35a434783ff16a1107e0f783d4883b1dfc32c865b04262eda20cc41905522d4c054904688332d4c816849300aa3a3a1ffc14919410fbe32b804117ea2f2a03ec30f05520fac25a84ab096212dc846807d06ea0b3c5c98197001e196410583f10a76007c2198d6907de06ec02083ff0a1e10563f58b0887ff1fc40ae8fb1079d0fbe187837517261a6460d859a80fb0aa41f584b5096e4234187807d036e065c1f783e98d2a0a5c0fb407d80fa0aa41f584b509560c3c007865904160fa404182cd003e0fbc34a8da687df29f437a426d99de40b203ec2a9061e0b44167807d032e09b400743eb861e3594555822287d30c3c16886c7166a12d42a143e781ca16b21eec1650b1a03ca1e8c1bd0d2a)) (q (ReplayFast.packedGroup 6 0x162c3f985a10771051609789f30f42019402d894b0d261b540a28411085a10a4134801d1d3e091c50a83b30286162c28687f30b4206541dccafb179218f21d9c09910ad091e047878d1c7624f45c185570022179450c824720e109a604f8af520a9091e4a5850d0d26145c4f1857f0b8a18fc09c8af5235a170a0a2c12f13e61e84032805b12961a4c36a8c1d04d2027c09c8145028e029400e865912a61a2c37f872505ba2864123907115be1e2450a88f509d5091e34982d30a1a0da475687f908020f3c1e487750c06091c800854c84d3252c3498c1d00ca1b548188d530d1a254c3bf8549038a0b7417091df0266010438889a70bf61fe473683b2825f252c349842f183a04bc05583ba825f1e8436a894b04d20194349842f1b7a00744bb805b159215a42b289e30bca15cc2bc8a01142a16d43c4893f128e2bac4848b050c3e269c273806f025d09a6349842f07fe40c43468b510bf6140c1dc876e80cb1b544a58303037a3fcc0768693198e404c0a28041206209a447b806508ae1dba09fc7a1088604fc3c4805b037a1824306c39508c118263d0805b05da18344a5413f93e6252c49f893d16222b743e087bf0702179484285f10c1204fc3fc815d131e0e8418181bd0c1b007c82f4609856203c44ad8aed0b5104fe50886dd0dbe1e0c4de8d9706ae072c3d489a70b620bec177813f0b5114d63b68d290e8d13e627c82bb0c2e004441e44f98baa252a275c011011609bc590800b2185125e50886dd0dbe1e2459b8a0119162fcc4a38909127a2b744a586d50962010c24b8a1909ce1f8c5d944c38bd209c2258ca110dba1b7c4a58749191600a45f988dd092e13e45a48270892f2844311814f0022286471f8c0e872f1fe48188e89072d111e4c787a100b627cc28b8a110dba1b7c1a9829d03b2239c0088889111a16fc50c8a75165a398c27543e9886a35d446c8b6b05d50eee81885131a310e5e8188041051e1db20c4c435086e02ac57a8d1882af065c1f44043a0e228043c4893d128e2cdc56e8909191625240ab8dfb0085055e8388789094624f456e87bf0b76010c38a8a1080871e2449e8add04c61f0c4a389091706251440b894b0e9203246858e7b0262188c2ab8cbd088e284450789bd0dbe010c53a8eab15aa220c261898e8193284436f886a81371fe428291670bf208a423e809a804f1fe40138229013700c4576810c80b7435c36a82ed02ae14d41548189195a40c402d8b0521460b8c02081c320aa10cc4a9805d0135016e0c481570a6a12c436a90d70a6a06240ab8a17019228541548cad206233bc02d83ad0bf60e5c50c838105da1e1449e8add0f8617941dd816521090eb655583ad1d810eee1548b93180e182414a850515da34b202dca1701920e5c50c8535031233bc1c090d702ae0aa4656903105da1b543fc83b107760ee45c984970c121a4c02d460993c627cc010859301b601844248a00892f055c29a84b1031314d406482a902ae0bb486b86d5092e0e947b28e7102f231c47b283a51ce205e413f80a3055206241d682ce831334a40c4845b0d55125e0088a1713e6032450a90790a6a0aec0ab8a190f0a24fc4a2893d15d6247448c8add0c1a278c21e86090f46041478d84a11422283c73c8ff7092e3a32304cb1121ae1ea444385b102ca1822306ca170192285450c82ed02ae14d41548b93069a1e1449f8945162224643d485b110b64262304d0990c0b163476245538be6154a064c53502ae0bb486b826f2226181406491fe8c0b0aa419e87808a6b263c17690d7134e0bc450a87f51b1e055c86b898f134e0bc450a87f505da396c04542ef8552427a13fccef074908ee13f89f282af25dc4c782ef134e0bd450a82ed21ae1b541d5823b005e0dc40ab860c8477263c4bb82f5142a435c17787f515a60bb46c789a70daa0eac7999113055218243028f31094a0d7c11d8f0e87570e4c1ca80410fea363c88982a90c1a183c53b83ab18563c3c1d684ff0a6a14dc85d84b88c1f0aa4614819e8c1b1fd413782a9005e0dc414a8c2b180e066408b8edf09e2096211dc56f09ae08ea304c4f11e663cc47874605931e25dc17a8a151e663cc453b46038ff22aac1e783cd02c60a5401845fb8d26140c3b545eb8ad610dc2b04333a2ea0cca2f3cb630e32394a2eccf8305c516de73d81548b4b1e1458981908b4705943fc83a08acf1a5c5b4404f8d322fdc2b3863505660aa400f804e8b43160455942118cae08422cfc581161d166618082a903860b8c55a8595828a00222becd43230515d61088f11091a2ae40eb820e8acf03b407a455f8be22caa2adcd19042d15662c48f4e8aa3059418283d28a9f173c67c445594b61152036c5bf00da2f92024c789127e2c442de80490db1152e2f78e7b0c41152632c865b2359031e0638a3687df00341f7453d91b2468229cc01118b50a6e2da829a8a6744bc3ee41bb8376001228dc2b30de514460568b1688cb0aa423244538562114a1d2c2a9074903b682588d881cf3f3c065400f81ce003a070c0e1001d02b6076800e80ef01dc0074009801202b2277c27901130a9c044445f9302266459e89da88b710ac2bd856685130f5414483ce8423356410841d38f0a313c49f893d0bda2c4456e88cf03a5031e3838a0b210e27f44ed8a7f018d10f628b8b2c884b05942c6863e883b) (q (ReplayFast.packedGroup 6 0x252c00282970daa12fc19640c18046283a05fc94b052e1fe43c180230daa026e00287748087252c14b87f90086019618183d28087252c14b8a1900861e1c1c0894b14321fe43c180230daa24f456e87c10dfe001477140438702009c4bb894b0ff21b5417682f307aa269c1a68cef0a0a0eb415a8642804f009c2f2894b0ff21e0c01186d5002200142fe85f91432010414787850eda309449e402782ca252c3fc878300461b541928011000a009c14a85350eda09dc2a84027802228640118785128a246457686410aee4262011c94b0daa1e84032844301b202fc4f98011143204fc02d814f142a1e1c0218023127a04842f98add17060e5c3e18553070204c428b855713c610442e2805d013601044c5813d0a92150a011c0270f421b544a580650886036405f813f00b6263c4f98011143204a43c38043127e24f44a38b4515ba2e0c4288023134e030407f80c906b6056c5f885e5132222b43e140ff8f06105c2f88b3300a2072c1c38847115503063c3894710a224f456e8945119a04a4009806b0192105c5a4844c80d70d6c0358bf102062f02011c6d51296019422180d9017e04fc4c787a10022286402d8787128e21444a288cd102e24f44f98043004e04a43a482fb01fe0324011810512ee03040c682411ac5041617d82a90daa252c032844301b202fc09f87a10022286402d8787127e2bac4f980430ff232b40b2839708d61da402085f902ca252c3fc8fbb0c86160c2d889e3020a2fc2013c7a10daa252c032844301b202fc09f805b131e27cc0088a1904a6053c50a81450f0e010c4a2893d128e205c56e885104c607742f2818d02b6269c15482fb018225dc6568041072e026c28284d900ba009a060c01305520b3c5ce834d00c22fc408180c082b7252c3fc835b0b4a2fc44f185b10206041c1028bc112ed053e48d894a828b00dc4f9812912961e1c0218945127a1fe440b8add04c617940ee823717e6284471f87c10702365c12b825f137a0784009897708260594372413f8d2a3a7414b81410cb232e2094c6dd142103fe56e8417087a2d2422689e3002640544bb40bf84e204fc21a88d9028a02fc05582eb037a263c33e868308220364032894b02b6236405582eb034e0b94176894b0daa28543c38945102e233407f8cad12ed03fe00981e11d16113205fc129028a04fc21a88d9086e1044032894b17be010417582e304a6023c0c480a305da1a4434a8977142a263c0098787167a251449e8947119a2b74428844d017e212c24e8b4901fd04a60a2813f086a236421b841100ca252c0a78bdf00820bac1718253011e062405182ed0d221a544bb8a15131e004c3c38b3d128a24f44a388cd15ba21442268b330f8602fc24e812901ff03fc064415b84de08944d38a0109f20b1a0a7c13f01560fa20a2cd75027d050e6028d1905c2196434741418d2a147209fc0d9180a01944a587a1027e023c05580a31a3225dc32c85131d3a1a3c4c58691131e016c0d382dd05c2010450a801309761e2c4a2893d128e205c56e885103c202f405f827b029a03fc1e983cb0ff21f8c1a68a0114322fc40a784a30c36098c064413f8ad2390406c856918ba04f60e291591315036609f80d913e610d446c813c827f252c81880d913e602ac581413d92961c9450c813d142a40c406c89f301561bfc34282e705d60bb4123413d929640c406c89f3015609bc4d38225140213e40ca40d981b2252c09f826f134e1ca48188a0109f226f4158839f01e23db438840d9929604fc13789a70a8e40c403287f30b422c642218021027a027c2c7830d02b6036209fc94b0e4a28642a390310e4e1bfc032813f142904f64f18977088e04be59089bc80cb252c36a89d10d26019409789f3028a04f401e87270bf60ed4281876f02820e5c3d08a1500b628043c4893d15ba09c45ad8381078e36520a0c94b027a1c9c4e886d50fea17ea09ec9d1028a01944a58693027a19642148953088a1c940a0826f028620f40cac9bd05620e7c18382e482870b4c0a1801c82831e844a584290d26254c3928a190dfe1964222812f13e6019402d8a15028225dc68f8a010f42252c2148693025e27cc032805b0a1a1634233844b07e6278c36c85b1236105063d0894b08521a4c4a987251432285409789f30dfe0514032805b015e1e3400e893f127a2bac56e8c0f0f8228041c08ead06d20fcc4f18b23160a269a09ec94b13a21a4c09e814120622d3c020414180ca065400e8977025e27cc3d0805b12961a4c0a089a704d20ecc50a83b91d5a0da41f989e30a2e01bc57f43b9825e1e84032805b12961a4c50089f30986125a1d9c94b05a626f427c8a0084d3252c3498c1d073e14420a0c2fb11b2051417281490282215a09ec9d1027a065618288d9028a427a0a1c7f31bed04f64e8812f13e61e84032805b12ee04f45008143142a1e3449e8947166e2b744848011143241c42584143825e28044a5826f134e13e44de8f6d21ee10e442b413d80ca007446c894b0daa14340ca8269142a050c2c587f30b42010457d813d20ca1032134c5e5129614340a287a100ca016c34986d504d21dac3f0878d143224f456e87c307020bac0e2918c832b252c2868065003a236434986d5032a285413487f90ed509a60a287a100ca016c4a586ff0e4a1a1450c82eb048f0e0457141958a1a) (ReplayFast.packedGroup 6 0x26440d8413d825a04f458883530f5236cc682889d02dd04b60e68a1480a72c440e6817b00221d244f5817f10ea214c0c88a3506a61ea47ab889d168a0a7401a8053058a1494034812d1166060c195417b962200443a48db306a634143d4889d027a0c944f7803502df014c07e8c6902de05b4722887880a72c447ab83530f52128c6d98d05113a0a74407882b00ce2164434887d1166064c0b7805302f50c9609e8b111eae0d4c3d484a31b66341444e8b45053a06440bf882b10a621d4434816f025a0b041788193000205ee0b69180825b2c440c883530f523d5c44e829d0a4a01a445980df025a0c9209ecb1106a600443d087490f5216c47ab84a30daa36cc682889d168a0a7415d8323192e0b1417682f105e6041c4c7880f1056209c42c884110fa04f4292806911660c941c081831e1205ec46c8cc71d06288a0c1c383070a0fd40c1432589f62dd419283f482df0d4c14e832b18d2096c0b7426b8a4a200a033c23710ce019a0e6c011039a28620eccab904d507360e684f103b107365008b1106a61ea42d88f5709461b5468781cd0e9207645a2829d004e1abc3fa879d046e0b14030854300ba2b4a0e6ca01065a2c441a987a9064616c47ab86d503b2283c50990e902f6005480481cd13a23b4c14589f2865b2c441a987a90b623d5c36a90e902f608420eccb1103b2278c7338a0083b3278c0458b45060e0aec0ec86910d3243f20ecc7f706a60a7431a879f12ee162c42781d9003e0634336898e864b00cc06f404f8cae013a186c7f10bc10b761548f651ce236c2169c4031e6e1502163cd3f23050ab6751804084fb03c4540427786ea067615490ac82a30e348b784851169047e08f811b07ce123464a40d3a14647b41724009911e002434b808a80130c4c61e879b0b22034c15480091e6609dc43940d3862630f47a084150626022c71a82a9161200740a885e50b320ab48a0825919de0ec40878ab5085a0b3c79880d3033a16aa0a8ca1921ae36048d3896312ca259c5c2892d12120ef44cc8a2f13da28a44fe913d1416260478b8151016609f215fc38105590ad62bc856684ef3d0c12c400986260e5413b8fc7001109de154831305ce3b7c7a181790b0a29dc1d88b468013002429942698526457c7f842618fee20f212bc39f2199024e04980911495092e3f5831306ea0f341ea813b17f6059a123d18305a109063bf865b0cb2460c099423b86263a12112c3071619078632c865b230505161548489028a0e5408b41dd802229320d5c1ab0b9a0dba0e6c211039e00445f0840922fa156c0178d471a8a47aa0d5c2b11a7e06aa0e2cb41144106ae63081cf225243dc22985ad176201047de8c7e832b33bc8518040831306243b285a90b5a136c020418981e22a120adc3591b520afa0a7ccef008209440dc824a828b0dd414482ce827b01cc00088b6825f0aa48b44129967a2e3c5634105907a04ba07fc0311fb218f4256853a81b31eec41e40d7a1fa26f2060c6591a31026606484f110fe444c09b85d50d2215bc04c80bfa0f2283c73c89d1143208ec50040998d221fd418384a518aa207473684e30131026e1c586f080ef18047be406b8cde098433440278182008c83c894b004e28543fa806b00ee026c4d380bf13a2035c2b785810b1227cc500841b09f226f41838ee1071612946bc86f1011e069c5af855681af009c50a9113129502fe0138a15104a252a04dc077004e28544a58313013627442c28d848137252c0138a150fea026c47789191612252c0138a1500ee032406080bf13e6106c189802320f21b5434f866f034e0eac79940c98fea361a04dc94b004e285403b86d5013625dc2ac858900ba28e204dc0af013502fe2b78c8e8137009c50a831300ee01ac4a587f501821b547708b4707560aa4172856f011e07344f94077804e2854011808a80d7009c50a80230116009c50a806b09e22802035c027142a004450c894b0fea008c36a85e913e637146528dbf0ade017464781ea80cb01dc06b40278f0a004450c802714020304094893f128a24f4588891915ba3d6c50886df19ce30247468c130bde097c41a8de31159009e4a586d5004e019428683330daa252c01187f900ca14343d0804300b61e1c49e8add004e17943c18a1901fe1efa032c94b13a200440358297004e17944e88785127a004456e8a190f860e043df86ff00d6252c3fc86d5218e18ac03240278022009a021c7f9052e02fa013c94b0ff21e0c01186d5008601ac4e8850d004e0a5404d40279296010c03589d10a1a008c3d0805b0f0e251448c90791432030449e8add0bce263c01389770ff21e0c36a80d90192041407f8b42820b1e0c36a81350f8203fe37f80050ed50326060812901921c4c50840d9929603644f180f7006201b428b89f30ae6253206ccfd91d9d01ae01187a100b61e1c4a2891920f22864060893d15ba179c40b898f004e25dc4a587f90c2e1e0c09486d50886004c355806b04f60a541478d6303c206ac06c876b0dfe2d0c3e08b7f026a202a06cc2370a161414018804101ee0484435406b804e25dc3c389451232008c83c8a19018224f456e85e7128e21444a587f902521b543ba876d0a6a142c37f825304ee2d0c3e08135019201ac4d382fb0c0502fe2868fb68087010c0ae894b004e1fe405f850d0a0a007c02080230f06))))) (q (q (q (ReplayFast.packedGroup 6 0x2b62bc8567011501c60568344809f3b7460a400b9642022c0058211037a1a641e880f50cae013c058807107de051c0ec8ea683d713dc01488dc82cf161466b405781360e2c1b0818500ae071a02ec08d047e073c0f5855b00ba08042028acf156e19cc0b381d722c907ae2b78ed30caa07aa093c2a907d5031e0638a2e824705e40e340df961622446df40d98022421450c408581b226f2038c1271e2101a6034807114d1014e7e391ac800b00140298a5b010a124a040c3110935014e002837516f9001600283650b9e1ad407580531515001606f8081003e401c1868bd90b9e00143dc86d5142a1e144a2892d062e08bc09189ac862f26d44e189bb1c6e26fa117c785127e24f456e8945125a2d14509822f05e625d44b78e3712f108be01a8a01119e342c70f882f110208bc3a887570e0e13d44e9422f845e05ea002c5e10f5e22fc57c83c106f2401c5ec8005090a3f5c18b85391f2e0cf218bc377078a0f047954123934a267c7128c0c81bf048c50c408182460c348038bd90596284c18b8a35141a277451189ff0f0a25144668c6d07e622942e7808114b6037c68d854e862f0b2c50789d10696401c18b8a1486970c3484243178e0e3c1c4f942cb8bc215c416583170b9e3cf218bc571062d030e04080c2862f173c18b845523b50d26646842f0c1610fa1a3c303063703b40de903681870c6c061434186124154173433f908e20ca0fdc42d0a0611ba032c01b0612019402081b903f600c42038471095e14ea0fec09f01e5019600d8309067e00c47bb840303f606d482a806483f707ec12281fc867f101c27e847086670c24690432f8e1a2922180cd9912ba233a15cc2ab1c5d00ee01f803b041d047608e837d05a1092e5aa8c8d15921a4c39382b883df17942d5414589920c0413b87eb049607bc0a2432982f20ace1598328865b236468c8ede842f460c5e68fc68403080410b4315862a3982195d1830a7d0b6632b87310da50b2e3d691d314b5082e32c820a83a3161c2a241af8cbe1b420b8c1710c961c1c26087bf12c6258461a891d0cd213146a64171974e309c48f82cb174204d44198ad514921c1c6a682df05b225544ab8c35166e24b460487870ea205c40e881ae85b31e9c3d281090456125453a42cb8c961c1c165896503c6200412d832b23c50b2e383892d12321d4412a8c0883af00fc1818cef16f505260cb810681a30424401400d801a034419f848d0cba075c7f8821522be093c6d6400d81a20034078803b05620e7c388411f804e1e92068c0f101a23c148aa839f12b5034606891550292051c16c811f03ad03468aa803d14ae052416c81d7091e00b4078834b0a22060468e80f120ba150c0a3814901a20b2c17440d181e2417429d8543028e05247b180d105d1047e078834512b61214266811f00610cae6e78928864b241419240238046314a194c2e70b2a0b8a132c26507510c961318c8b068d06262c39095225e020c0c442f982ca1812178c8290c8906fe2ff85ea818310bc34d8303037e114460e80c0858b32b4818902285830c2428d4293855206f481682fd16a63e0c2a482d0850311b44d240e3843a085405680e3090600c213ec381205909ae2eb847484d3003c01842378e4e09b2116cf4b11b107a60418f590336407a0e5c7f51b1d06c6201853a8313100c2a041838cae40cc347417b90020a020b7c04711d105b61548ee482a3195c6d7413d862212f2096c0471755041e1878b7881bf041c32e865f21ee04b406f8fd71fe240040f4412d8cba197c87b877f0d9212148008348820f041c0a8812d090a122c800827d008104b676d8268820f455415b848d04d103f6148803081ef00c47ec8b3881bf3b6c1494067803e2f52029c189091a4552023c0111432014c06f812d008e227458883531eae1ea411b84a301ee019c27d816d030607243ce86b3008e2c447ab83530f52128c11b8bf300220a7415d88b3107a37240d84067808e2c447ab83530f52128c11b812d01be03dc4078897108207340578b45053a072c03382f9058222cc29288c481ef07340298a2d113a2d141a987a1053a0aec19180f70b7603f44c88a0906560bb43fc816507020d0206fc12d113a2c441a9829d0f5204f406f85bb01fa05bc195898f07020a5c0838a0081bf2c447ab83530f52128c0238237113a0a74407885902f600540e48183000205b406f83288307011c5888f57046e0d4c3d484a31ca105ee0238b111eae0d4c3d484a3046e2fcc09e812d113a0a7430b87f902ca05bc03388b3131e0e841c084fb02da3724401412d96223d5c01386af025a25dc5888f5706a61ea42518047046e014c5a2829d05e634243ce416f808e2c447ab823706a61ea42518053168a0a7417882c113221e741358b111eae073444e829d1166072c35984fa820f1fe42a8404b814a0102023cb45053a0d4c1628b110f52041c64b81cd008e1494025817b02de01ca0bdcb1106a61ea47ab84a30022227414e883b1082214c407822d1cca286406fc32f070a037a0b7c2f31429011e14e88b316223d5c01386af168a0d4c16287a9020e128c09e8c9700a600440e6889d142a28643ce82f1045a39944c783d1065e283c023864f0c9a2024406885910fa060a09eca1300a7014c2918b1106a600443d48f57094636cc5a282bb025a04f40e482f1107a) (ReplayFast.packedGroup 6 0x3406c8079161901660058015233a0c4c00485470836004450c805907020aa4172808f0aaa2e144b180d900aa002c00a919d14320024635805f140d02160058015233a051420a405f80aa0fe202cc0090a8e01540058015233a016450380d918d501665c3800880ab002c13787f51952005416d8098802b04dc058400b801a016405880550016004400a87f701162c64498405981ce004450c801500aa022c0048443001a26f450b800b134227a402f89e1008e258402c80d90746309c0c389e70b62195c2ba405980aa0024221808b010a0dec02c4085802a015450b800b00220034498401581161a4431c8011143201542648a170016268404581cb001a00544de40558116015400684f1010a09c2045c011015a022c2ea800d137a04ac06f85c5107904ae04580ad0baa004400689bd0b0220f206fc08b0012110c0068c90815b02b40d58167001a0044045812b00f2317407380090886037c0bc805d0146379a0d5c08b0012110c26585811135059e06c81670022286400482af13e5059e00880e7142e286400689bd1baa26940d587be815b02b4500808b0012110c0dd859e815b039c50b801114320024221800d137a185c0568167243242f40d5c1cd12c1059e0048443037604ae112808a815b185c045800d0bca036403c8224801304ac00489cb001602c2004c0110256022c34b80ad04de00241548b09052606f465940ad860e35ec50b800b0d2e1bb44f080ad13be286400689bd134220f402381bd01da25845bb8bd0826f002c4f1412b825627440088a1913e60ad409b8167055240240f6801d0b0a2d1c67783b11f8210ac26a9169163a257c8c24167a0123ccc43981a7015623c442685e505b641ea09bd009026e16144d38a1902ce05e600682611379059e00686b11379005618e8014825704ac0b384f1139d059e2c283070f321fdc500412b8a8e185c4e88585060e00344de816711ea4814565883d05521e6c0f98079025600ec26b82b302f20ec453b41a385920b1a06ac77f01a904ae154890d042e3b7a065c65d1fa902fe20f828880af12dc1cc4045896e12a4367400d964206ac183804505622c843c0800d0b0a23d402b81a2801b01141588b210f0202fc2b78b0d161631e4769854112763fc400683ed0cea3c3426f832d0376381441c8f62801b2c840069165109a0e7475940bf96420ac43c080bf0b022e7c63c879a817f032c50b80d905622c843c080111432003405f865b0cb243dc1178381073a01045d885b10256047a117c2b121461c4205fc011017d01161c5838f06160ac45908781001a176c02682e50e2243dc1f6808d22ca011474f41a58cbe069411743bb863e4862085c2b11a7e042c68c4335866a32520d8ccb703610ee615482e71e863b7a1d9c65f1e8d0dbe57482a106dd0bae1588c6114fa196c32c85111a3240a4175422385522b6c2328222875b10ac02043ab854220121d4c93f127a2c4456e87170f7d0e861318553165a22b21c1c657037a11746778f131d4e2364055903320890dfe33586710c9a10821bec25f11590a6e1ac86e305350dae384836a83ab13cc0ea42d586be0aac16a82d1061e067a1bcc6df06aa254208bc2a905f60e9458283cb0156045a1bbc2fb0ded076649e8add128a2464383855f08362dfc4368670836306c40ec432b83620caa1b7c51f11650da618282b101a50d4e1c081e286971c4c32585e71d1a339c09a88ac84d3154c71f8a490f7e096e3e0825b0679038e10d821501c6010423f83db04d10cf635d86bd0ca21254263882281fb1fc457c83c3079a058c07e4329852e0c3c1e643259016069c1bf43198af610ac51f413985f60aa467783cb022e04e41774317973a0ca415f430d8106407c1b88314857f2c6c195426b82ca160c1358c59155624040c4802082ff233c417817e856f0d14061ccdf21b501962c380c300ca07f60ac81fc854f097c3384279852e12f211fc80910c108f63c4893d165a0124435422f856e2bf2100ca790441076629d853f080e468a0e0c9471212033c6fd88ac82772cdc067832482670a5c1e68b011dc604ec8184095920a25544b18c8b0c3e1e943d48e5d093a3fda001c003012904be250879c820b0bd435f40d782ca0bfc1af838b079e1fe411e40cf928e242449e8add0a95033617d850b0a0a33bc30140c9852e370204fc3cb0ec60f3a022c0c90115002e291809f0016195c045400b808a002c0668319013e1dfc291808b019e035632d8659042604ca066c09f0efe002c022852303b2195c32d80cf06261fdc12c8514813f31ec005c00b008a148c04586910c71002e0088a190a46027c29187a1001501160088044812b370c1fe4089828615a2022c0450a461e840458b2104de26f4005883c808b148c0458523140216d450c804501b2022404a809f9642035a04aca190616390c0de869901aa2f44174877f01da025402c809f019a070206aceab137a1a640de838119de025449a8657129e077456e87c4811307640228a010a4616d4044896312c2239458887a50f521b541a6812f14ee01842958cbb164203541084089808a076415480d914321efc53e8d80808b148c0458279008a0a9c7a0802703ba280450c85b50a460afc5c640458a46041429180890a460112044c08901150166277805883b3148c04540f586ae365a058c0e7142d)) (q (ReplayFast.packedGroup 6 0x2bc0b3831b13e627443c289410249003e50082cb210a27cc6278a0f0662003a00cc0a3003202846f383ac803315ec51f400f9e2606f416288d908c240cc11680dd050e0f9465b904c800302f40078a0112ee269c4f187ff00de0bcc49f8945127a2bac5a2892d102e2b7400089bd005629345088c2703c6387c2f788ad1002097c071898f06261d540598bfd020a18647008bed0a52146400340018ffe251c428893d15ba24fc5a28aeb05e601bc01a88cf1a162fe414e8e1f149220bc41981771876219440f8847069e064c4358dd3050a0004298809707f60062071c30306ca0e2c4588cdf01d60f2c128803104f6174c5ff402b86ca0e2c45882b119ca402c719821b01c603c407590f70082296c018865d0d96138c1d3400f817a25dc4d387ff127a2b740078a11184e179484285cf02c220842d38fc11935003e05e802b107a26f44588521001d00ae4bb80bd134e1ffc49e8add02ea0014507802b0e0e42143df417586063aac0ba402b874a15b40e78cef036210ac01582d30a7905d605e8174874b0c0c2b680e9009a0e94169422d8cae08b20bac383063602140ba400f856222c41c5836519ca402c65b920f0d6a150c0028403001d0ef627a817a8757317411f42dd891a16ba11fcd3509a216a20bac5cf192103f624c898e817b28645c88175174e284c4d385c90fe2293450887c1184e0e042f28f7107560c0c07e87b309560b72009c013044a02f40aa8091047d0eae10189bc874f174c183428d8cb20a321cfc573085e46e20f5ce2903d50c6e32b869b063509be137839e86fb145c3e0855306f90e7e0f58754873b0a7c1d5422d845a0372175c48d041508b60e7822d0f010476630865b05d502762b08563086a047404e42eb98c20bac32c839d073e34648134161874e16a42d3857102c10ed632e84830d950ece242881a86730ce40788ff88763467c2d386270a7d0e9e64385a6874b00ac0d841618a42058216cc76105b10e8e24391c287332f848cf438f857e00c21bdc4850b590dce15f91830a6e157459741d1880e0742159c1b505650da60e182b28417100c1054347877e078c4fb41f78b8e2bb455582950dd618dc1ea41f583ea07dc350801e868344bc8029182848f1dfc32f865d048d0cfe1af8d251d46095c02080f116610ce60758159172a43da184c7f90b8e0c248334159891a197436540a182b20282197c4850e890c762458256862716cc43b8530801b3a8c32b83b30d96122c246848504ae0104800800c86171c3c197430988ee095a079cc5d0ac10286050857b01e508ce1c08ae082f717bc2f687bd0eaa08cc4008cc902f50c1e24285a68603387c68588cf1085049623c85e90f0a13d43f78299128a24f44968b831aba37b40928d7709da210a17fc93d15ba309c177c5e5191a4212174c25706890b762e485a685b7428c5e782e4859317942d342c7a1da16a2162c1bd1d4d09d614782750ee10ad607885fd0b510abe23985a681370e2c1a1809b19da0f346798abe83f3174c0fc411d8cb6455a027c2fd05521ee47aa82d1023a065c0cd8cb7009d0a2e32d865905520bfc82a901301a90a2617989bd008e2602142cb8315ba145c2f48c21165a154c1318af084e7196c0e185d884df1d4424e875484d73d9413983a484c302ec21142558b8a169a0bdc17b050904ce34a8132814f17a405341718dae05c210cc7a1043104ce187813281eb0d5407a423b8d260b120a7c303029d08be18284d28117117c04540a991b202a207bc57f01ed089617a8bbe844723641a0421d85fe0b7210bc657083907ee1c98faa83f30bfc11141f399de0da20f6c31104d5077634981fa839b1a6c1a341cb85f60bba0ddc7270bf5044617e811082332cd408c41b38e4e0ed20d6c4a7074d06ae18781ac82cf0c240b340e3843a038a0c3c5df06a10516818814482cf028c0b341798b62169a0b3c1bd20260ba43bf88d9086a411481a856880a31e1420d893d17062ab402887190e360cfa0a2c69502822d741f6877f015104de5178339011504ae17182fb060620f2004c0090791039e00481b281bf002428740d980124802058c009222102b60048592813300242cb408d80121fea045c00914650216004859a80f300242ce407180121a9202fc0091429017600486ac80b3002435540559bce0e4c1b940158076405a006d15500e1002e0fc800980160aa400687810012015400a800b06260234120400d80163d04004ca0f00aa0024221866300b20724354800b002a46741898b0d01b208ec3318a1900b2072402a800d12c60b6c90c400d801200340058015233a0c4c58680d900b20724331805512d20b6c0ee400d801600548ce8415142e0c4c58680d90476286402c800900be004c02a800d137a27e44f8870709ea1efc180896312ca259c465892d121213a42678dcc80b3002c00a805900b9017e00a800b00bb07cc4bb4059802200240058015233a01744c68055132a13d402c8777015e198c50c805f0e0e1efc333896312ca259c61a892d121219ac04287550466285c12a8dcc80bb02bc03c808513e6002c00a8055233a198c02e4079801600540088a1900aa46740048a010516284a02cc0590cc6015400580150626002422189f3161a1aa400580150cc60164057808513e601548ce805d8012110c02e405f8bca002c00a919d0626) (q (ReplayFast.packedGroup 6 0x145c21e81eb1b3202ca049c00105da03ec1798eab039a03b40de831b0cb6196478982230702260c144897d0882447a03fc30300fd000e001805e8123030c7cc406d98c20e2c32e80e8800f0c0c036400393c600040018007142e269c17989770f0a24fc138804700de39dc4de407f8142007c0de860d0289001e0008003142e41bc5008007134d01be00089f314023f8c50b406d839a1964054400798a21e244de893f16221ea408f80070f4901a638e800c80c71fe40b2846b04c1000e02f800313c501262f98ba9026232f2003c6d5069a0ce47cc4003802201b44d38a190006001c0248e7512ed01260008a1713a21e1449f8047137a251448c8b450b4a283c30b87490bee018c0348be7009216c483c85a900d703ac68b833880d3000403782f3142e1dec1528c3b06b22fcc6e4816902d63024508879d18a616c489440638b7a0fec1b1404985e61e1449f8b4515d6169478e8be711da38c41fb829f05420e743fe882706b20d9c4a8400793a21e144a28919141e27cc84c86af0002285c28b8ac30f0a24fc4a28919083605cc0038977008e26f43fc81650092168c0648309200101260008a170a2e2b0c3c2893f128a246420d8173000e25dc0b287f9127a2e0c56e855300922bac78e8047137a2d1458885a50e9203ec0ad879d0166314c4a88253060a02f41a6807e809301ac03140078f0a24fc57585171e3a24f45c18bdd0836251448c8b451622169417988ed01220fdc3fe809317e6056c0354003943201b44d3800313e603840008a170f0a24fc5888aeb0b4a1d244bb82f300de001c2d88aed18a6047c29882270d5e04ba003c5f714c5000e0008443142e283c28b87850b4a24fc5758b11168a001c326864f000625dc06e804902b600a403488bd07fa14b2001c785127e2d1458885a50a2e0bcc476804902b6000a003c0010a2e285c3c2893d17062b742a98945123224fc0238a0f1586001c031871b06fa19aa031c5171c620a8414f8785127e0dbc64c8c2c800f000428b8a171c620a8414f8785127a2e0c56e8553127e011c4de8945123216945078ac305e62f9c47680490b62001c1eb83d900c61b0c035866f0bca423c43581a7100e449c11381c9034903862c688a281bb0bb407d827905f22cd402140db8ae6143487586470c5a02ea036c06d00bd02f62d8847680db004403689e281671e2449e8b8315ba154c11e406d816a269c059806d0f1624fc023920f1379027638e86571aa610a4108406d934e02cc03680bd0aee02d40138df1137a17dc04e40bd816a009c4d38a11143227cc28b80490f12254449f893d06b20d6c588891d15ba2e0c21e8a7517e609a408f40b3816603ea05ac001142d01b6008805f00da269c05a83d101fa1e2c49f920f000226f40238a16816b000450b8977004e0bcc6f889bd0bee0472036c06d00bd02ce3fc82970606013c0a2406d8c2e01b41e880b31432269c4f18013800203f450b8785128e214449e8b8315ba24fc5a28aeb0b4a263c4bb89f313a201bc59185170aa62ff41fb801281671c7432b87f90d2614340d98d53075e3e943b58cef0852070c10b8d1701c202940ae85fd029501b6000861700da007c0508a1701fa269c50c802313c6009c3c2894710a224f45c180fd12a20d6c1ac85bd14ea263c4bb89f313a2217c03785171e2e055411240a1852e1a545eb406d934e28644f1809701fa284400080970886028450b898f12ee27cc0248d930a2e25440368df1127e24f41a68359137a2bac48e8b83165a2fcc158838b06862c8c78b8aa71c7e02d2050c50d0d261fe436a81bb1fd21dd402082950bfa05745768008812f1a4c3fc8297037a07341818337009e19fc0be407f84ae01040ae83ce80cf17b438a8b4280032f1c000805e809f05741ca83d2806b0c0c0b38066805703ac5c0400180220002001c003000d003e188815f00fe036a000c0011431001667782da8003284c05e800105520bec002800f14221e1449e8add184e078c1c49084801f001400082fb04ee0aa41ba80bd001e25dc508898f05ea1e3449e8add184e078c8428381022e0b8c1339020801f00140008277092602f40cb800f141e03745078a1105520dd40f88277032e07ec110802b0926028462e80ab040e013c87687ad0b51003e8168b5304da06f41c08549174646b2002c00104ee0dd405e80b312ee003c4c78097000a0bd4507908514d9003e05e800101660bec13b8493032e003c5078707006a0372059c27709260aa41ba846514b61ad405982a3020606640d784a91899040e1518a6f0425038e13581231ec9014e02980d399de034a059c37508ca07e435a400585f60aa400283b91a860962002c277092600140c390c10345025e17d82a900a633bc09c90a32041014e32b82a31a660b64126403585521e0432e8785046603a2015c38b1c65003e8168b5307060e540294001817a0004007802b1422025c4de883d006a283c05980dda10a313a059c0a31bce02863c2894518ba24648f98568812f39dc8428c40806b02bc0b38785127a2b7401a87c316b60d1a01ac785127a2b744a2892d03920e0478980ed0ece13d40bd8299187e040c180402b817a2802007c001060a02f450089a7005626f441e8035001e025c50787850e0e313c4a2893d0bca42144968add01461f042b1817b0af637e204bc9e31402) (ReplayFast.packedGroup 6 0x12608b80c301ce012406e40518f0a24fc0238051017226fa028c0b91372471c4da804980920142032c6a100c9024e049814500bd0406213842b19de04020a2c9a7000605140a5c12505e625da0a2c125014636ec73b8c5d1bce015407d899c826f2c4448e87a50d7216c415741318bee47142d38f29091a15a40558a431a3104be2f2812e81230e2c73b8090825f01ac2d7848d09164554174402b936e00ac05389b8825b365c74640cf85620ad40dc81b500821c441d190f68127000c06787f9000615ac2e285f7073e024a092c00d00bd00060008136818f0004063405b8002016a090c0010389022e000808a823b000489e411b80020b0a08bc001210d041600091f68017000400541038002435a07ec0010df503b60008936811b000404640eb80022602073c001144103860008a3681bb00044ed40c3800227f205ec0010bc5019e00086f4806700044cc402b8002271a006c011134e003401580030002283c5098a1910ba019c5008a170f0e24f456e87bf0bca05c45088ae5070224fc02389bd0b8a095411f848d090a086c019406780022b9450b8787127a2b743df8135127e2c446d98945123224b47ad8d1f1a1e075443588271002097c46180bc80570044033800d134e000c06780010b8a1fe450b8a190f0e24fc4a28047123226f40618e79213200ac5a140c380d6030c18e85ac819f17143fc856b188617dc320863d040a3b3c0b1850516da10ec79b8544818701fc035900117020d1410a9155006212342e885ac80cf28040008a17001a1e1c4d3893f008e26f400180b90002285c50c8e791422009c5a185ef00cd02e60358fb900ff173437483b280e701ac7cc406f8bca16ba034c93d15ba07042d8837b1f7100ce8aa8a888057179476740138afe1a4c286801300de3f6412782490ee640c40ae82f0801b004450c800d016a269c3c3893f008e3aac4de400d816a00343a489a70006080c3c3893f128a24f44a38b11125a2b744848db3006601cc4c78a01137a343c70f807f13a213d46cc802b0f4a16e4034886a80571b54370802a80ff28043c3893d15ba24fc58882eb22aa0bbc13187c3063e0e0487b8345069a2fc43d385b90daa00ae4358121005501ce0008033001a1e1c4a2892d0e92000c86b8a1105fe31ca034c4f50bde3d22019c001016a000c0068749134e148c30b85c50066195c034848d0746169c2d685fd2066010436586d30ce6086c7af40698002195c30b8787127e2c446d98749040626f415a9155206600ac36a8c530f4e0344248892f0dfa122c12b8242806700043c3893f162236cc3a480030a46435c874811f06b6234c52688fc801b003450c402b9a4a0ab2012c5d10755003600689a7004a001c015402580020094006402b8f0e24fc0238eab138500960038a2e801b000c4d38a13131e003441e89bd0002285c50980251402148c3c38c53127e251449e89470b6216e42dd8b11102e2b7442887a706b220ac442806900fe27440158a1100ce00cc0398283057a358c06740678002285c3c3893f16221e9c1ac893d15ba247462985bb0b72019c1d4871704b621aa039ce7b044a033a034c80f108220ac4428bf30f0e251c484893d15ba251440b893f168a28044f9908504c60a0c03488190a3e063c5fe807303be02e45a68d63034101a65c18add0aa62cb4435400d8002263c50b85230c2e17143fc801313a21e1c0b7893f137a2c440068c530f4e0d341ac835b01a2234c24f8ad712ee059410284770f264632006c6d5001a009a015c06907561ba468b838d043600aa049c5610ac618f41028641086a142c0b1840904ba1512006c00d1d4640cc2fe823e80ff0544125856d1592047c2a488a080df1fe434980130a1a21c47ec4007800e01fa012c6d500d2009a009c6930afe0be48d8801d2062077488a8cd08007017c4f180010006024c0098a1720de28044d38a13141e1e1414d85a5127e2c440238025137a004413880c300de0bcc067ce7712ed030e0008a13128e242450b893f16221e9453a836b118224f456e8945123224b450c83f9019e2b9470f886b04be200405ece1906fd024e4f180010026285c4d380370002285c8378a010f1231444de8001142e24fc588920f023d00de07d8eab003704b44de401393c6004400086170006269c009801b142e27445098a19141e1e1442e8c4f0b4a24fc4a2893d1622011c48c8add1b6600943e08029105604d447f88af070e1f0409a803704be19c420d85f4803700040018013134e185c221801b0f0e24fc4a2893d142e284c50c8a0f162224b456e8047032236cc012885d15ca29d43df813511520e1c01b880104dd006e4d380fb05e625dc2c68165003207f41ee801b066627cc04780610a2e039c471841107e611a428085070082053c018811b03ad004e00089a7142e1e1449f8047137a004c75580fa8027000430b80031432285c04989a713a216945098785127a2b7449f8b111b66009453a885f0b6e011c4de894710a2004c7558e77131e261c4bb40138002285c00185a514261e1449f8b111b66009453a8047137a24f45c18add128a24b44f985170aa602cc185880123c61d447558a110daa34940f980128127269c0018093143200045098a170886185c3c4893f1622011c0c88db3137a3aac4c780a9073e27ca054c789128a24b449f8aeb127a)))) (q (q (ReplayFast.packedGroup 6 0x2aac68b86d500220aa417d8a190f4a16c4168804f022a027a04bc00305f60aa40828d2501a5019e00480539e82000a003c011000d003600182fb0552014c16740078006001c04b80091e82019a003c009012e051c0068789127e2c4449e8add017e2bac2218027023e43a41a680fb137a0d540038617142628641aa81090f1224f456e893f123a02a43818c2703c60c9c19e40a993ce27dc054899281f71a6c0a740bf873e0056837811e801b000c0a38009004e003404b82fb017e0da407d9141021a314c8c1834d0b62082c0ce8015090e04e207dc003055209b41f5847d080e13f433240bf80060aa417d8d65023240ec64680fb069202346b08aab017e30aa0a3c009001a041600182fb0552349467781cb06ee428c16d8e9f03860104052814705b90036001800906220aa406981510006002418882a901a60c6404b814b004e1e1c0868c53127e24f42d88aeb162226f456e8355001a001e50c810508c643444678c11000d054669280088297000c18882a901a610b4656807503120c841a683711e62060c08640998d2640c41cb8cd101fa0a3c14a8031008212d410640138006004c03e8042812f026400487f9012e004c04e802712a20d34001869305520bec139814504b20b3c0e5824d03750266004814b0f1224fc5888003013a05140a680990d260aa417d8273004e1e9c1a6814f003a077412c81ca829f0a4c001414d80061a4c15482fb04e6051406082591c42181c0e5414b8012000c349814b069a2aac4a885090daa009c38e833a8297000c0a2869305520bec1398293041206740d98139833e091409c414580060aa4145823a827740ec12540098022002209ac5b1023d04c600182fd056504361cd878681ff000c0418bdb2281037601e85f91e4616aa016c0030ff20bec01681630b96180c23b8cee816738fc3e0402998f6000a004c00901690056001857f06550026001802905f6283c50c89bd13e600544f18789014e145c49f893d14022b0c5888add18ce113c03280b302fe089c1aa837914262bb43d38a11019a1b54096828f0012180c0188cef0bf20432004c7f915da121480b84b91ff206b420585fd02ba3644004401580060bec1548d65005227cc4de8a19141e00542e2878d127e24f45888add089e3a5c032881111f203fc09880dd142504c600185c502e2313c50885e504aa123424291851fb503fe1c0804f0261037600186170a460bec06e860318a61e9c24883570b810056049802913e626f450c8a0f1402421468f87890dfe1c6438d908f10ba24f459b8d1715ba322c04a80650b6216e443582270062121400a85a6800f27c44f08239000d037600180270b8a471417d812d0c060a3c24280410bfa0952027c38119de1f0c2f28d34805302d400180ff0c2e03742a38a0f143226f44f18787128a24f448c8add089e00a4509885d15ca1efc1c08385064a0dda014c003141e013c4c78787128e21444a288cd127e2c4417d86170e92018c3fc80cd12ee036c62987a70b6216f42df85f700ee0d54321802913a2053446e82250a4e39aa027c0030f0e24f456e844f128a246430b82a90a8e013c5098ae5189e0e041c2832517a1013e00182a903f61e1c49e8add127e2c4417d87f9052e013c096804118a61e9c25d85b10b7a03d48e281319d1a2842096c003019a1fe417d804f0daa009c7fc877080ef000c2b9807711e246e206dc003004e0bec3fc812d03ee036a096c0030ff20bec36a802703ee04c207fc0ff016904ae00182fb05520564196865f0d961b34245818119de04aa07fca19000603744de8787127e24f456e8b1115d6283c50089e320de113c7ae8de31a163d6c5f88a49069a0d5453a84a1031614c202bc7f9000615ac224807700ae33bc1c985ff0a5e443407f85d7033230aa02bc003019a0bec2b5844906ee180c017805701fe09d405d41258006066c0cb8fd9071d037606e81198ad6171429f85f700ee0b1a07dc5cd06a1037605a80dd0f0e03ce49f893d15ba251448c80ef81da03ba071c00301c60c82076cb1101da009c83c811f0f4e283c50c8a0114220d5c1aa85e70b7204b2076c003055203b2077c003055226fc4e4898506962704076c1cf1a7e460c8a040dd8f0e24fc49e8add128a2464064c9bd0173000c58882a907d607ec24885cd18ba0c1c01390790f4e283c50c8a1106ae0d542f3812c816f000c2b682a903f6040407940938576000a023c3611a2500de2fb8b9a8007000c02f401b82320e045c64003816a000c4d3400d8bf214042124003801a00dc0014007835202ca001c0b5141e269c138800d003603ec00382ed02e2011c0018a110b8a1ed4034c2b5238a0102003c007142501962f983850f85011e4d3814b0022001c50c80b5008e26944d489ad00ca0a046274065800e26b473b81d31339011e0038a19015e000c5008785127e24f456e80b5008e26f473b89f319ee17a460792190776098c09d86ff00d216c407890f70cba123407683f10b4e137c1074051927a2b7467b8945123224b43df9083026a0efc05b83bd13e2076420d82a6800f017c0928051000e03ec4d340518022017c4d38051024a0bcc07d89770ff20a5c2d180c902ca33bc28280030b0603bc3238b35218d014602f89a7024a03ec179809300060144032897680a328643c2894512320bcc02480512131) (q (ReplayFast.packedGroup 6 0x3d4443404380060aa434a81bd207a0a5c13682370282053c7f98cb30519006e00c801b0046001c0218033022e05140308ba88087006c01f800300360aa41768d6501a632b40418f39064245041a682a30f0a1d8449f8b1103b6016c3d3401b800606f41368ff30035008e00c8007006a008c4e4806f01460152002c00305520012011c019000e008c1768043009601e402783811aea338c5d4404f80060aa416d8377160a02cc0e18d188097001c00c80230299010e00182a91b6232b47b280a307022ea42f29028806b1a5406082970069008e00182ed0276006c011403380660bd4075401b800601f40334019816a001c00d82ed003200fc016c003019a1fe40b2846b2332190c2e38aed15560a5409e401b8032012c50c8003000e0bb414b812d019a1fe402c801b0f0a24fc58887a50f4e16c41a680d900ee0ca200dc7f9066e010c37f802d0b62006a016c003066e1bfc02187f9005a12ac0278329238633ba027c34d0f4e253c56e82c90f7d00b6016804e80ef17e4677405980060a5c09682a90c2e148c1f58785092224fc58887a50f4e03441aa89bc8097012c00c80071cea0164037c99b05ea260a02cc00301b601dc02c85f7005a03343fc800705da1e1449f893d16222b743d287a70b620d34321806f051e0a541db804100620ddc23e80dd038d01be3b98f210799012e0258a18809f2154001404b8032000c15481fb00820a5c09687f90f0a24fc49e8b1115ba1e943d385b1069a471419483811cf21f0200cca190096001c00c803f92ee0bd44c7403b81e61e1200cca01009600643c2893f128a246449e8add01de2cdc00382ed005603a401d848500061ba401782a9195a3fe41da9017007e013a01dc03b091a122c027c00319de08bc0e5882d20a900ee0018aab00de467c02785a705ae0ddc01d81228097280450c8019000e0bb405080c901be1e14074804b005e1ba42428003055207ec0658721202d012e071848d0916012a065c2b30196012e00182a903f60acc02581ca81d324f456e893f1622009c0408c031eb62792071c93d15ba2cdc071806f812616c405e811300de0252071c003009e16b474f8b0481bf00ac3c240c980060aa41f585cd0192021406f8399062d032600182a907d6173414b84070a86038c16681f5036a03248c140e380060aa41f585cd080e150c1a080c98902467a050c0930392001c05782f7112a22643c28863127e24f44a38b1115ba2424050802b1a16378c0a98b4d105e113c50740a1800601d41548f3906420fac1a681970b9a1e9c06f8027080a013c82a8b04811316bc2d381131ab5006600c89bd000e0bb404480a1015502ce3038cd48143000c1548785127e251449e8b1112322b7407680a10976181c0408721091604ac69a85af0226345a055c98d05ea25d2050c1cb19de010441682588113000c00c89bd01c609ac7b280a304fe087418c8c5d034e06140c084bb0ad21e142088f2909c224fc4a2893d1622246456e86d30111022e001857107d63bac2598d708033000c00389bd00321e1449e8add128a246449f8b11055207ec020829705da3174064804500f215842b1843101d23464170819703e9011600182a903f6317402084bb1eca028c16081a70ad2104421884e1042632544b581ab005e384c0228089a0f2020452f4045808a0c1a020c003179e072a00cc0030032040435082a903f602dc62e85690156010425d85030112022c26e80a1129e05e408f40a194022b7440980808117000c04482970ede139407e84ab090e06ac1ef91ac8103009c6f1811f0f4e046c86885b906aa342c04040898e42348a003c00701690186001838105523c4c17d8377160a070c04780ff121a0184045408197e6365c059405580aa317405040678d2a0a5c01a812880271fe40094023848200a2004c0890231001e008802300ce02040038787127e2c4449e8add14320054086802718a616c41a68009024e0174509800305520bec13980f900060bec154816d059e0964030818d160a0d4c08240f980060bec15480d501a603e48e141278006360413e87c081cb0964050c00305f60aa41738b050ad20e545ef40818a46008c0338007021a26f41aa8027069a314c040861701a2124405081270005020600180810046001c3c3893d15ba019c086834d001228644f98a0116b60e041548f13014102060338023000e04341a680a10046019c0138c530b6204341a6800900060c3c10482a9208609b40ce816d07d6065c1b940238102001c07280670012008c2d8906f0233000c15482fb019a03642fe85f90329039600480670102008c2d8906f0113000c2fb87f905520bec066864302ba40c404482db0c0611f42ee40899aea0222040c081000e019c0138951069a02860018f39022902065f18003061e04640338027000e002408f87a70b620d340508209010607b484a80810a8644bc5f0905d07ca47d42d381e701ca0f82094c003046e04fa08ccbe30006019c0138007023e1e9c2d8834d2056028408ac00305520bec0ce816d031a01844e8898f025225da082c003055227544bd812913250286003801f0142002207dc00300fa0aa413681fb07d61cc4017847f0d9e3adc10f8321026102fe00182fb0552359438e87f903da03341b48fe90452450410f80312306120c36740a9821e06aa04fc0030dd2) (ReplayFast.packedGroup 6 0x2e006806c8007000c0028019001a008c01f8015000e0e2c7cc8e9f1d4e07941e683cb19be18ec09240038022002c0018a13141e28640b88a10801700940029079001600343da8c5d0f0a24fc1388a11211e04da012c0250009000e0018004801700440164003803200340058c610216197400182e500a20cd2016c0270daa00140168019002a00340228037006a013c00185cd00aa0cbc76b823f080a3542016c005003201fc01b4025803200b403f806b200200c43b280248007091c00140558682000a028c57d0005013e16a8002809704cc001404986ee000a022c1490005010e0f0800280830ae4001403f820e000a01ec19d000500ee1048002807301f4001403787d6000a01ac36d000500ce049835c805f227c001402d8dce000a015c0870005008e6b2800280430bec001401b85ae000a00cc2ab000500561af8002801b0bf4001400b8006065c1f140078006001400580d7000a001c0058011011a000c188835f07160f341328a66801702d400880030126001c002920313c60c8c3c2893f128a2c44496800b1432047c87485bf0b7a0d746c08f151425002e0018075000e0014901800d0f0a24f45c189e3001601c44e8801513e6283c5ee808f08b10056001831106be15dc2fb803703360a4418a81ff018a158a006c003000e00149018785127e2c4400a800b0006001490180070f0a39dc000400b80060d7c20c833e800f000c00292030646001c008800d01c239dc06b811d0186045c0058ba9127a2b745c183a0801b000c002800724060d7c06b8785127e2c447cc806b0029001e05a8003000a0d7c901831104f200343c28007127d005e001800506be01ca003cb11000e0052009c93f16220052006c003052e0d7c58383910fc601ea003c003000a0d7c0358a5514320e040978ba8800b00440098007007e003400b8005137a248c00c89e2801b004c003803f016a000c003801b002e0014009878505520bb400080d301aa24fc588801509161cc47c28ddd069a0032000ca19140227cc4f185e9014e000200dc003000a006c3c2893d15ba004c02e8a19000e0bb41548db107021f0437f802101aa35d434340218006001450c800705da0aa46d883810f822174507401b8006286400382ed055236c4051827f0702116c2f28ba8802f004c003803f0026001c17680170042006c00181651e49006e00180050026001c176801700ba020c00d8023018e00ac073402380060014009800705da005c02e8083004600ae00182a904e64502011c0130075006e0018013000e0bb400b8021010615c472b40178006020c0c48aab0b9a0742009ca190006008c00b80050036004c3c2893d15ba40b41c0826d1752179400f81268047000c049801704da12ec00981c9000e02bc73a82f7112a00144de8a190f0a24f456e8a13119e20bc03289f28037000c00b902d072a09b415490430026001400382ed037e006c07d82b31f8e040c8d682d1069a377405a401b861a000a00bc013000a001c4de80170036278c01189f3003302d43c2893f127a286456e8b11087a019400c402380060aa40fd80bb008202d44f18a1909761e1449f893d15ba2c4400f82191ffa43a42de80f4803f000c8e2848b0b96171c05485ae8037000c00282a907d6004c2eb800705da359401780f700e226f400b801f02220afc2b58023003602c2011c003000a0aa41f580130bae001c1768d65005e03dc03889bd002e007c08882bf0f0a251448c856b2132006e00182a907d6175c2428255076246643148c00802f000c04982a9039202bc73a81e905ee27cc4f18785113224fc49e8b11143202d456e843d00ca00e40bf844f1439004e001801314320aa4816904307021e145d4893d15ba1f0437f90851aea050a009c0930006004c00b8005003e0aa450c81c9137a2804038878502222cdc00d89f300a202142f48121012a029c2d889e3057e0faa00dc003003e01c40888785127e24f456e894512320aa40fd804118ba006c03c9106803702e405a40178126000c1548005143228043c2893d166e2b7400d89f30bd248640008095014e16c44f183eb080e121400b401b8006001450c8a010f0a24fc4de893d15ba2c4415481fb008212ec05b89e3016a342c00cc17f1425004e001801300ea02bc50c8a0101420122009c0030552001450c800705da36c41c0808b0f0a24fc4a2893d1622246456e87c1024201144de400f8e4e13fc3b74009800606dc0ab40058026006400382ed001e0014021801b06d2007401980230f0a24fc49e8b1115ba002402781348047000c04e8099007a0e540e58603014a10042148eac8037001c176802d001d004e0018019000e0bb4007800500860aa400981ed1aca1e1449f8b110036345c05f401b8066016c4938114800b000c154806300ae00d40028727086e17fc60280e4801f286405a801b0032008c021800705da003c1b480ab0f0a24fc49e802b16222b740258b330102013e04f80968097000c154838104b22c12007c01b0032008c00382ed028a1e1449f8b1100962ea400185e50086051401080ad001e0aa40698727195a0a2c02787611e4607bc0448134809f000c00782a9195a034c14591410006179410990ed0866121c23d80bd03dd012e00182a9000e0bb4069828b07020ddc58281c320aa10cc58884bb090e0fc42078491137a))) (q (ReplayFast.packedGroup 3 0x40138ddd0f0a24fc588811f0212001400a83230d2a00344f180090b7a00cc113802b01e243dc818865912a60804344843316a20102005c0010006001400a800700321a5401b82970072003c02582570ff20ada000c0010007001400a8a67054600f2000c0110006278c0008027000a0c8c3c28ddd127e2c4448e811f0b7e16f40164001800a008c0038003001600643c28017000201a48cc8aed003e095c023400b800a002c0068015003200941c58219013601242d880cf011900960128004805b00cc1158a0f1432284484782de804b003400a838b14ce02443da804d005e0882005c00b0009008e1c6821b0081) (q (ReplayFast.packedGroup 2 0xa8c00d400180023aac0024003800600040078005001a002c630803b0b9a4002007c0530001002e0148a8d0086196487b905a8013001c00580170012007400080271bba1e1449f8b11023e04242d88945102e0014191800f056a278c2de8033046208d404c8977131e358c4e8400f8016005c00987848013) (ReplayFast.packedGroup 1 0xbe02d40018785127e2c44007800921d20d340008007000a3e645338021021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u109 := (R (R (R Z4133 u45 45) u50 50) u114 114)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1004,(R (R Z4140 u50 50) u114 114),Z1004,Z1004⟩,Z1720,Z2415⟩,⟨⟨Z460,Z3545,Z460,Z460⟩,(R (R Z1184 u8 8) u32 32),(R u109 Z1883 109),Z2633⟩,⟨⟨(R u6 Z647 6),Z3758,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1405 91),Z2042,Z2807⟩,⟨⟨(R u65 Z830 65),Z4030,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2261,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3353,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),Z4156,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1768 u3 3),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z507,Z3595,Z507,Z507⟩,(R u57 Z1226 57),(R u6 Z1924 6),Z2692⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,Z1421,(R Z2086 u45 45),Z2835⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4052,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R u91 Z1573 91),(R u109 Z2306 109),Z3158⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3417,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1091 70),(R Z1798 u67 67),Z2484⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1292 u58 58),(R u7 Z1967 7),Z2729⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,(R (R Z2167 u105 105) u122 122),Z2855⟩,⟨⟨Z937,Z4085,Z937,Z937⟩,(R u96 Z1626 96),(R Z2351 u45 45),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3472,Z421,Z421⟩,(R u7 Z1129 7),Z1839,(R Z2537 u114 114)⟩,⟨⟨Z607,Z3707,Z607,Z607⟩,(R u91 Z1365 91),(R u71 Z2003 71),Z2767⟩,⟨⟨Z778,Z3882,Z778,Z778⟩,(R u96 Z1509 96),(R (R Z2217 u105 105) u123 123),Z2897⟩,⟨⟨(R Z976 u52 52),Z4115,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1656 1),Z2374,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4144,Z1019,Z1019⟩,(R (R Z1742 u66 66) u114 114),(R u109 Z2420 109)⟩,⟨⟨(R Z469 u66 66),Z3563,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1191 96),Z1890,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1409 91),Z2049,Z2812⟩,⟨⟨(R u65 Z837 65),Z4037,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1559 u27 27) u32 32),Z2265,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3376,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1063 6),Z4160,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,Z2468⟩,⟨⟨(R u91 Z516 91),Z3608,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1940 70),(R Z2696 u114 114)⟩,⟨⟨(R u7 Z695 7),Z3827,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),(R (R Z2138 u44 44) u58 58),Z2839⟩,⟨⟨Z902,Z4057,Z902,Z902⟩,(R u91 Z1579 91),(R (R u109 (R Z2325 u105 105) 109) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3427,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1099 70),(R (R Z1820 u44 44) u52 52),Z2488⟩,⟨⟨Z557,Z3653,Z557,Z557⟩,Z1303,(R u7 Z1976 7),Z2745⟩,⟨⟨(R u71 Z732 71),Z3864,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),Z2181,Z2859⟩,⟨⟨Z951,Z4089,Z951,Z951⟩,(R u96 Z1632 96),(R u109 Z2358 109),Z3246⟩⟩,⟨⟨⟨Z431,Z3495,Z431,Z431⟩,(R u71 Z1144 71),Z1847,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u109 Z613 109),Z3716,(R u109 Z613 109),(R u109 Z613 109)⟩,(R (R u91 Z1373 91) u123 123),Z2016,Z2782⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,Z1513,(R (R Z2222 u105 105) u123 123),Z2904⟩,⟨⟨Z984,Z4119,Z984,Z984⟩,(R u65 Z1676 65),Z2388,Z3302⟩⟩⟩,⟨⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨Z1035,(R (R Z4148 u50 50) u114 114),Z1035,Z1035⟩,Z1746,Z2425⟩,⟨⟨Z478,Z3569,Z478,Z478⟩,(R u96 Z1200 96),Z1905,Z2678⟩,⟨⟨(R u70 Z667 70),Z3773,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1413 96),(R Z2060 u72 72),Z2817⟩,⟨⟨Z856,Z4042,Z856,Z856⟩,(R u96 Z1564 96),Z2269,Z3096⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3384,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1783,Z2473⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1947 70),Z2704⟩,⟨⟨(R u7 Z703 7),Z3833,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R (R Z2143 u44 44) u58 58),Z2844⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4061,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u96 Z1617 96),Z2329,Z3204⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3437,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1827,(R u57 Z2505 57)⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,(R Z1318 u122 122),(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,Z1487,(R Z2192 u44 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z956,(R (R Z4106 u50 50) u114 114),Z956,Z956⟩,(R u96 Z1637 96),(R u109 Z2362 109),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z440,Z3510,Z440,Z440⟩,(R u71 Z1152 71),Z1851,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u109 Z622 109),Z3722,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1390,Z2023,Z2793⟩,⟨⟨(R u1 Z804 1),Z4021,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1518 96),Z2253,Z2909⟩,⟨⟨Z992,Z4124,Z992,Z992⟩,(R Z1687 u105 105),Z2399,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3337,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1043,(R (R Z4152 u50 50) u114 114),Z1043,Z1043⟩,Z1752,Z2437⟩,⟨⟨Z501,Z3586,Z501,Z501⟩,(R Z1212 u72 72),(R u6 Z1918 6),Z2682⟩,⟨⟨(R u70 Z674 70),Z3789,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R u57 Z2072 57),Z2823⟩,⟨⟨Z876,Z4046,Z876,Z876⟩,(R u96 Z1569 96),Z2273,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3390,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1077 6),(R Z1794 u67 67),Z2479⟩,⟨⟨Z538,Z3633,Z538,Z538⟩,(R u121 Z1261 121),Z1952,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3840,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,Z2161,Z2849⟩,⟨⟨(R u91 Z929 91),Z4080,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1622 96),Z2343,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3446,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),Z1833,(R u121 Z2528 121)⟩,⟨⟨Z578,Z3684,Z578,Z578⟩,(R u91 Z1351 91),(R u71 Z1997 71),Z2756⟩,⟨⟨(R u96 Z771 96),Z3878,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1499,Z2201,Z2890⟩,⟨⟨Z965,Z4110,Z965,Z965⟩,(R u1 Z1644 1),Z2368,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z453,Z3521,Z453,Z453⟩,Z1158,(R (R Z1876 u5 5) u45 45),Z2626⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1400 u27 27) u32 32),(R Z2034 u8 8),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z821 65),Z4026,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1523 96),Z2257,(R u57 Z2927 57)⟩,⟨⟨Z1000,Z4128,Z1000,Z1000⟩,Z1698,(R u109 Z2410 109),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,Z4141,Z1009,Z1009⟩,Z1721,Z2416⟩,⟨⟨Z463,Z3546,Z463,Z463⟩,(R (R Z1187 u8 8) u32 32),Z1884,Z2636⟩,⟨⟨(R u6 Z648 6),Z3759,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 (R u91 Z1406 91) 96),Z2043,Z2808⟩,⟨⟨(R u65 Z832 65),Z4031,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,Z2262,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1055 u69 69),Z4157,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1769 u3 3),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u91 Z510 91),Z3596,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1234 57),(R u6 Z1925 6),Z2693⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2117,Z2836⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4053,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1575,(R u109 Z2311 109),Z3178⟩⟩,⟨⟨⟨Z368,Z3422,Z368,Z368⟩,(R u70 Z1093 70),Z1799,Z2485⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,(R Z1293 u58 58),(R u7 Z1968 7),Z2736⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),(R (R Z2168 u105 105) u122 122),Z2856⟩,⟨⟨(R u91 Z939 91),Z4086,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1627 96),(R Z2353 u45 45),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3473,Z424,Z424⟩,(R u7 Z1130 7),Z1841,Z2594⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z2004 71),Z2768⟩,⟨⟨(R u96 Z781 96),Z3883,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1510 96),(R (R Z2219 u105 105) u123 123),Z2900⟩,⟨⟨(R Z977 u52 52),(R (R Z4116 u50 50) u114 114),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1661,Z2381,(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1027 u5 5),Z4145,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1743 u66 66) u114 114),(R u109 Z2421 109)⟩,⟨⟨(R Z472 u66 66),Z3564,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u96 Z1194 96),(R u109 Z1892 109),(R Z2644 u123 123)⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,(R u91 Z1410 91),Z2051,Z2813⟩,⟨⟨Z840,Z4038,Z840,Z840⟩,(R u96 (R u91 Z1561 91) 96),Z2266,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4161,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1777,Z2470⟩,⟨⟨(R u91 Z519 91),Z3609,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1249 121),(R u70 Z1941 70),(R Z2697 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3828,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R (R Z2140 u44 44) u58 58),Z2840⟩,⟨⟨Z905,Z4058,Z905,Z905⟩,(R u96 Z1614 96),(R (R u109 Z2326 109) u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3433,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),(R (R Z1823 u44 44) u52 52),(R u57 Z2499 57)⟩,⟨⟨Z560,Z3654,Z560,Z560⟩,Z1307,(R u7 Z1977 7),(R Z2747 u125 125)⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,(R Z1480 u125 125),Z2185,Z2862⟩,⟨⟨Z952,Z4102,Z952,Z952⟩,(R u96 Z1634 96),(R u109 Z2359 109),Z3257⟩⟩,⟨⟨⟨Z433,Z3501,Z433,Z433⟩,(R u71 Z1146 71),Z1848,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u109 Z616 109),Z3718,(R u109 Z616 109),(R u109 Z616 109)⟩,(R (R u91 Z1374 91) u123 123),Z2017,Z2783⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2250,Z2906⟩,⟨⟨Z985,Z4120,Z985,Z985⟩,(R u65 Z1679 65),Z2389,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3331,Z161,Z161⟩,⟨Z1037,(R (R Z4149 u50 50) u114 114),Z1037,Z1037⟩,Z1748,Z2427⟩,⟨⟨Z481,Z3570,Z481,Z481⟩,Z1202,(R u6 Z1912 6),Z2679⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1414 96),(R Z2061 u72 72),Z2819⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4043,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R u96 (R u91 Z1565 91) 96),Z2270,Z3098⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4165,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2474⟩,⟨⟨Z529,Z3620,Z529,Z529⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1949 70),Z2707⟩,⟨⟨(R u7 Z704 7),Z3835,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,Z2154,Z2845⟩,⟨⟨Z925,Z4062,Z925,Z925⟩,(R u96 Z1618 96),Z2340,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3441,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1828,(R u57 Z2506 57)⟩,⟨⟨Z571,Z3663,Z571,Z571⟩,(R Z1319 u122 122),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3875,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1488,(R (R Z2193 u44 44) u59 59),(R Z2883 u64 64)⟩,⟨⟨Z957,Z4107,Z957,Z957⟩,(R u96 Z1638 96),(R u109 Z2363 109),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3512,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1153 71),Z1852,Z2621⟩,⟨⟨(R u109 Z625 109),Z3742,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1391,Z2025,Z2794⟩,⟨⟨(R u1 Z806 1),Z4022,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1519 96),Z2254,Z2910⟩,⟨⟨Z995,(R (R Z4125 u50 50) u114 114),Z995,Z995⟩,Z1693,Z2401,Z3307⟩⟩⟩,⟨⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨Z1045,Z4153,Z1045,Z1045⟩,Z1754,Z2439⟩,⟨⟨(R u91 Z503 91),Z3589,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1216,(R u6 Z1920 6),Z2683⟩,⟨⟨(R u70 Z676 70),Z3791,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1418 96),(R u57 Z2074 57),Z2824⟩,⟨⟨Z882,Z4047,Z882,Z882⟩,(R u96 Z1570 96),Z2274,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1079,(R Z1795 u67 67),Z2480⟩,⟨⟨(R Z550 u44 44),Z3635,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,Z1958,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R (R Z2164 u105 105) u122 122),Z2850⟩,⟨⟨Z931,Z4082,Z931,Z931⟩,(R u96 Z1623 96),Z2345,Z3211⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3454,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1124 7),Z1834,(R u121 Z2529 121)⟩,⟨⟨Z579,Z3690,Z579,Z579⟩,(R u91 Z1354 91),(R u71 Z1999 71),Z2757⟩,⟨⟨Z772,Z3879,Z772,Z772⟩,Z1500,Z2203,Z2891⟩,⟨⟨Z972,Z4111,Z972,Z972⟩,(R u1 Z1647 1),Z2369,Z3295⟩⟩,⟨⟨⟨Z454,Z3522,Z454,Z454⟩,Z1163,Z1879,Z2627⟩,⟨⟨(R u6 Z638 6),Z3754,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 (R u91 Z1402 91) 96),(R Z2035 u8 8),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2258,(R u57 Z2928 57)⟩,⟨⟨Z1001,Z4129,Z1001,Z1001⟩,Z1704,(R u109 Z2411 109),Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1013,Z4142,Z1013,Z1013⟩,Z1724,Z2418⟩,⟨⟨Z466,Z3550,Z466,Z466⟩,(R (R Z1189 u8 8) u32 32),(R u109 Z1886 109),Z2639⟩,⟨⟨(R u6 Z650 6),Z3760,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u91 Z1407 91) 96),Z2045,Z2810⟩,⟨⟨(R u65 Z834 65),Z4034,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,Z2263,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1056 u69 69),Z4158,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3602,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R Z2694 u114 114)⟩,⟨⟨(R u7 Z691 7),Z3823,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1429,Z2124,Z2837⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4055,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1576,(R u109 Z2317 109),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3424,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1800,Z2486⟩,⟨⟨Z555,Z3651,Z555,Z555⟩,(R Z1294 u58 58),(R u7 Z1971 7),Z2738⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),(R Z2169 u122 122),Z2857⟩,⟨⟨(R u91 Z942 91),Z4087,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1628 96),(R u109 Z2356 109),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z425,Z3489,Z425,Z425⟩,(R u71 Z1139 71),Z1842,Z2606⟩,⟨⟨(R u109 Z610 109),Z3710,(R u109 Z610 109),(R u109 Z610 109)⟩,(R (R u91 Z1371 91) u123 123),Z2005,(R Z2776 u50 50)⟩,⟨⟨(R u96 Z784 96),Z3884,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1511 96),(R (R Z2220 u105 105) u123 123),Z2902⟩,⟨⟨Z978,Z4117,Z978,Z978⟩,(R u65 Z1670 65),Z2382,(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4146,Z1032,Z1032⟩,(R (R Z1744 u66 66) u114 114),(R u109 Z2422 109)⟩,⟨⟨(R Z473 u66 66),Z3566,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1196,(R u109 Z1895 109),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3767,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1411 91),Z2054,Z2814⟩,⟨⟨Z845,Z4040,Z845,Z845⟩,(R u96 Z1562 96),Z2267,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4162,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1778,Z2471⟩,⟨⟨(R Z522 u67 67),Z3610,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1251 121),(R u70 Z1944 70),(R Z2699 u114 114)⟩,⟨⟨(R u7 Z700 7),Z3829,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),(R (R Z2141 u44 44) u58 58),Z2841⟩,⟨⟨Z911,Z4059,Z911,Z911⟩,(R u96 Z1615 96),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3198⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3434,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),(R (R Z1824 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨Z562,Z3656,Z562,Z562⟩,Z1312,(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1481,Z2188,Z2863⟩,⟨⟨Z953,Z4103,Z953,Z953⟩,(R u96 Z1635 96),(R u109 Z2360 109),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z434,Z3505,Z434,Z434⟩,(R u71 Z1148 71),Z1849,(R Z2617 u52 52)⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,Z1375,Z2019,Z2787⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2251,Z2907⟩,⟨⟨Z986,Z4121,Z986,Z986⟩,(R u65 Z1682 65),Z2390,Z3304⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3333,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1039,(R (R Z4150 u50 50) u114 114),Z1039,Z1039⟩,Z1749,Z2433⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3581,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u96 Z1204 96),(R u6 Z1914 6),Z2680⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R Z2063 u72 72),Z2820⟩,⟨⟨Z872,Z4044,Z872,Z872⟩,(R u96 (R u91 Z1566 91) 96),Z2271,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,Z2475⟩,⟨⟨Z532,Z3629,Z532,Z532⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1950 70),Z2710⟩,⟨⟨(R u7 Z706 7),Z3837,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2156,Z2846⟩,⟨⟨(R u91 Z926 91),Z4078,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1620 96),Z2341,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3443,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1830,(R Z2511 u50 50)⟩,⟨⟨Z574,Z3668,Z574,Z574⟩,(R Z1320 u122 122),(R u71 Z1993 71),Z2753⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3876,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z962,Z4108,Z962,Z962⟩,(R u96 Z1639 96),(R u109 Z2365 109),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z450,Z3517,Z450,Z450⟩,(R u71 Z1155 71),Z1858,Z2623⟩,⟨⟨(R Z627 u69 69),Z3743,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2028,(R Z2800 u114 114)⟩,⟨⟨(R u1 Z808 1),Z4024,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1520 96),Z2255,Z2911⟩,⟨⟨Z998,Z4126,Z998,Z998⟩,Z1694,(R Z2404 u45 45),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3341,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1048,Z4154,Z1048,Z1048⟩,Z1760,Z2450⟩,⟨⟨Z504,Z3591,Z504,Z504⟩,(R u57 Z1223 57),(R u6 Z1921 6),Z2690⟩,⟨⟨(R u70 Z677 70),Z3803,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1419 96),(R u57 Z2078 57),Z2833⟩,⟨⟨(R Z892 u66 66),Z4049,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u91 Z1571 91),Z2275,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3413,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R Z1796 u67 67),Z2482⟩,⟨⟨(R Z551 u44 44),Z3641,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1286,(R u7 Z1962 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,(R Z2165 u105 105),Z2853⟩,⟨⟨(R u91 Z933 91),(R (R Z4083 u50 50) u114 114),(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1624 96),Z2346,Z3231⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3469,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),Z1835,(R u121 Z2531 121)⟩,⟨⟨Z580,Z3696,Z580,Z580⟩,(R u91 Z1356 91),(R u71 Z2000 71),Z2761⟩,⟨⟨(R u96 Z775 96),Z3880,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1502 u32 32),Z2205,Z2892⟩,⟨⟨(R Z973 u52 52),Z4112,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1650 1),Z2371,Z3296⟩⟩,⟨⟨⟨Z457,Z3524,Z457,Z457⟩,Z1170,(R u109 Z1880 109),Z2630⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1403 91),Z2038,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z826 65),Z4028,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,Z2259,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z1002,Z4130,Z1002,Z1002⟩,(R (R Z1716 u2 2) u50 50),(R u109 Z2412 109),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3322,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1015,Z4143,Z1015,Z1015⟩,Z1730,(R u109 Z2419 109)⟩,⟨⟨(R Z468 u66 66),Z3555,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,(R u109 Z1889 109),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3761,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u91 Z1408 91) 96),Z2048,Z2811⟩,⟨⟨(R u65 Z835 65),Z4036,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1555 u27 27) u32 32),Z2264,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1057,Z4159,Z1057,Z1057⟩,Z1774,Z2467⟩,⟨⟨Z513,Z3606,Z513,Z513⟩,(R Z1237 u27 27),(R u70 Z1938 70),(R Z2695 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3826,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2135,Z2838⟩,⟨⟨Z898,(R (R Z4056 u50 50) u114 114),Z898,Z898⟩,(R u91 Z1578 91),(R (R u109 (R Z2323 u105 105) 109) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3425,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1806,Z2487⟩,⟨⟨Z556,Z3652,Z556,Z556⟩,(R Z1295 u58 58),(R u7 Z1973 7),Z2742⟩,⟨⟨(R u71 Z730 71),Z3863,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),Z2170,Z2858⟩,⟨⟨(R Z947 u67 67),Z4088,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u96 Z1631 96),(R u109 Z2357 109),Z3245⟩⟩,⟨⟨⟨Z427,Z3491,Z427,Z427⟩,(R u71 Z1142 71),Z1846,Z2607⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,(R (R u91 Z1372 91) u123 123),Z2011,Z2781⟩,⟨⟨(R Z787 u72 72),Z3885,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1512,(R Z2221 u123 123),Z2903⟩,⟨⟨Z981,Z4118,Z981,Z981⟩,(R u65 Z1673 65),Z2387,Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3327,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1034,(R (R Z4147 u50 50) u114 114),Z1034,Z1034⟩,(R (R Z1745 u66 66) u114 114),(R u109 Z2424 109)⟩,⟨⟨Z474,Z3568,Z474,Z474⟩,(R u96 Z1198 96),(R Z1901 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3769,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1412 96),(R Z2059 u72 72),Z2815⟩,⟨⟨Z847,(R (R Z4041 u50 50) u114 114),Z847,Z847⟩,(R u96 Z1563 96),Z2268,Z3095⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4163,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1780,Z2472⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,(R u121 Z1252 121),(R u70 Z1946 70),Z2700⟩,⟨⟨(R u7 Z701 7),Z3830,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R Z2142 u58 58),Z2843⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4060,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u96 Z1616 96),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3200⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3436,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),(R (R Z1825 u44 44) u52 52),(R u57 Z2503 57)⟩,⟨⟨Z566,Z3658,Z566,Z566⟩,(R Z1317 u122 122),Z1979,(R Z2750 u125 125)⟩,⟨⟨Z746,Z3873,Z746,Z746⟩,Z1486,(R (R Z2191 u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z954,Z4105,Z954,Z954⟩,(R u96 Z1636 96),(R u109 Z2361 109),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z437,Z3509,Z437,Z437⟩,(R u71 Z1150 71),Z1850,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u109 Z619 109),Z3721,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1389,Z2022,Z2788⟩,⟨⟨(R u1 Z802 1),Z4020,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,Z2252,Z2908⟩,⟨⟨Z990,Z4122,Z990,Z990⟩,(R u65 Z1685 65),Z2392,(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3335,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1041,(R (R Z4151 u50 50) u114 114),Z1041,Z1041⟩,Z1751,Z2435⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3585,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u96 Z1207 96),(R u6 Z1915 6),Z2681⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,(R u57 Z2067 57),Z2821⟩,⟨⟨Z873,Z4045,Z873,Z873⟩,(R u96 (R u91 Z1567 91) 96),Z2272,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1076 6),Z4167,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,Z2476⟩,⟨⟨Z535,Z3632,Z535,Z535⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2713⟩,⟨⟨(R u71 Z714 71),Z3839,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,Z2158,Z2847⟩,⟨⟨Z928,Z4079,Z928,Z928⟩,(R u96 Z1621 96),Z2342,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3445,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1832,(R u121 Z2525 121)⟩,⟨⟨Z577,Z3670,Z577,Z577⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2755⟩,⟨⟨(R u96 Z768 96),Z3877,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1491,(R (R Z2195 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z963,Z4109,Z963,Z963⟩,Z1640,Z2366,Z3291⟩⟩,⟨⟨⟨Z451,Z3519,Z451,Z451⟩,(R u71 Z1156 71),(R (R Z1874 u5 5) u45 45),Z2624⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,(R (R Z1396 u27 27) u32 32),(R Z2033 u8 8),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z811 1),(R (R Z4025 u50 50) u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1522 96),Z2256,(R u57 Z2926 57)⟩,⟨⟨Z999,Z4127,Z999,Z999⟩,Z1695,(R u109 Z2409 109),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3351,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u91 Z506 91),Z3593,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1225 57),(R u6 Z1923 6),Z2691⟩,⟨⟨(R u70 Z679 70),Z3805,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1420 96),(R u57 Z2080 57),Z2834⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4051,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u91 Z1572 91),(R u109 Z2304 109),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R Z1797 u67 67),Z2483⟩,⟨⟨(R Z552 u44 44),Z3642,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1291 u58 58),(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R (R Z2166 u105 105) u122 122),Z2854⟩,⟨⟨(R u91 Z935 91),Z4084,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1625 96),Z2348,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3470,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1127 7),Z1837,(R u121 Z2532 121)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3699,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u91 Z1359 91),(R u71 Z2002 71),Z2762⟩,⟨⟨(R u96 Z777 96),Z3881,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1508 96),Z2214,Z2896⟩,⟨⟨(R Z975 u52 52),Z4113,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1655 1),Z2372,(R u96 Z3297 96)⟩⟩,⟨⟨⟨Z459,Z3534,Z459,Z459⟩,Z1176,Z1881,Z2632⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1404 91),Z2040,Z2806⟩,⟨⟨(R u65 Z828 65),Z4029,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,Z2260,(R u121 Z2943 121)⟩,⟨⟨Z1003,Z4131,Z1003,Z1003⟩,(R (R Z1718 u2 2) u50 50),Z2413,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
