import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727732019261) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 12685107381) (lf 136354006106264)) (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 14630469649) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 117108525703317) (lf 3211577) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 15705112648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 16712016073)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 62127843418185) (lf 140203773452463))) (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 17046683653) (lf 11611218085) (lf 11611218085)) (lf 9298010295745849426076) (lf 122610245066907)) (node (node (lf 1433735) (lf 3227927) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (lf 13490495683) (lf 1585318752055590944)) (node (node (lf 711652314142883974) (lf 3227973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 16107044950) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 130857655943338)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 5839151171) (lf 132507192107217))) (node (node (node (lf 319495) (lf 141304359002361) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 14227767303) (lf 127005338443943) (lf 127005338443943)) (lf 12819325103) (lf 6241820749)) (node (node (lf 1543675923) (lf 3244321) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 129757942939812)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579221) (lf 16644915320) (lf 31339638579221) (lf 31339638579221)) (lf 15906513101) (lf 16175177933)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 67624059232299) (lf 12544200348022960848916) (lf 1007667))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (node (lf 10920724719606218145828) (lf 17046683655) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248493729) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 138550545711156) (lf 3154468903) (lf 3154468903)) (lf 12101424440460528091144) (lf 127558852591782)) (node (node (lf 50031738740763) (lf 3440987) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 100949364644900102929465414) (lf 13503584176538181550126)) (node (node (lf 10625473221738958618640) (lf 1089543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 990910679573102740) (lf 141303956054201)))) (node (node (node (node (lf 286727) (lf 1711436586065559612) (lf 286727) (lf 286727)) (node (lf 801734203301724323) (lf 14630469637) (lf 801734203301724323) (lf 801734203301724323)) (lf 103916399665325) (lf 104575551798932480008470554)) (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 1916945) (lf 1400875) (lf 1400875)) (lf 14161600707) (lf 69825364418591)) (node (node (lf 7822122132367603810436) (lf 3391803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215841098488869093392) (lf 139651399532616) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 6241361947) (lf 3506535) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 114912858317001) (lf 9372026984762365821102))) (node (node (node (lf 1089541) (lf 1720444884832075838) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 1432179320012783646) (lf 999920078253867162)) (node (node (lf 1695919) (lf 3408153) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 119856968712216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 193520221159456)) (node (node (lf 31337759301653) (lf 3227975) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 1639371844329504812)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 14698586323) (lf 141303419347121))) (node (node (node (lf 1368199) (lf 17249067257) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 14630469639) (lf 15503515811) (lf 15503515811)) (lf 140200551866527) (lf 8389369885)) (node (node (lf 3422740499) (lf 3178789) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 56631493189671)) (node (node (lf 119307280507017) (lf 3391829) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661720085) (lf 138554572243056) (lf 33538661720085) (lf 33538661720085)) (lf 8707854109071898132676) (lf 16980484301)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 94902964506261946789871642) (lf 119311307530389) (lf 1666398938913718322))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 11274616849) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970829394080) (lf 1826911)) (node (node (lf 46731190542357) (lf 3260715) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 12482953274) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 16712016103)) (node (node (lf 87421711769747) (lf 3195229) (lf 87421711769747) (lf 87421711769747)) (lf 12819308723) (lf 16040730831) (lf 132507192090799)) (node (node (lf 725166411895472272) (lf 1089553) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 140754200232120)))) (node (node (node (node (lf 548899) (lf 141304224653501) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 1916933) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139100906021021) (lf 104576584825607806998102042)) (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (node (lf 1342104577880981547) (lf 16643981329) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 42336097181763) (lf 122610177917086)) (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 15705210964) (lf 11879702697) (lf 11879702697)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 4093878293) (lf 3162479) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 1080978823360118928) (lf 62129856946257))) (node (node (node (lf 565253) (lf 141304358887647) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 11274616839) (lf 56628003266595) (lf 56628003266595)) (lf 12819325103) (lf 1810525)) (node (node (lf 270353) (lf 3522841) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 136349643374616) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 15906709701)) (node (node (lf 18143619751945) (lf 3424585) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 138553095848026) (lf 12148170899) (lf 12148170899)) (lf 7315497029) (lf 132507057873101)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 16711622825) (lf 14698569875) (lf 9445818464107210014928))) (node (node (node (lf 79790579942186610048679940) (lf 17249050865) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 1916935) (lf 31338833174565) (lf 31338833174565)) (lf 17248542909) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 927851487757353094) (lf 1612345298024710182)) (node (node (lf 6789122479188201341064) (lf 3539285) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 139654889193596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 69826572574823)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 121510599237829) (lf 3080313))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 12482723857) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 6376087583)) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 120407060603027) (lf 3408225) (lf 120407060603027) (lf 120407060603027)) (lf 12819259543) (lf 14966972615) (lf 140203907735759)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 12617996332616565440534) (lf 8523849851)))) (node (node (node (node (lf 1597573) (lf 140754468831420) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 16643981317) (lf 99517413499043) (lf 99517413499043)) (lf 16980091053) (lf 121510733439179)) (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 17046683665) (lf 129204227498147) (lf 129204227498147)) (lf 11953832472922519257092) (lf 6376104017)) (node (node (lf 10256777031044682629126) (lf 3350935) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686381) (lf 139652204838996) (lf 16174686381) (lf 16174686381)) (lf 129207314800843) (lf 130857723322570)) (node (node (lf 10537361557) (lf 3375473) (lf 10537361557) (lf 10537361557)) (lf 1515673) (lf 6107603027) (lf 13577312605488510795824))) (node (node (node (lf 1613957) (lf 140754603065534) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 12482723847) (lf 96218610196643) (lf 96218610196643)) (lf 1564831) (lf 6241869853)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 15839592644)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 15906726061)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (lf 34638710399027) (lf 51132995624981) (lf 9445818464106941382832))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 16643981319) (lf 26940786647049) (lf 26940786647049)) (lf 12685090993) (lf 139103053766813)) (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 131407277777063)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 7449731147) (lf 69826572574767)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 990910679573217476) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3211529) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 14227767313) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 8523604047)) (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 116561655005256) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (lf 104465954128022) (lf 1712209) (lf 131407411994799)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 136903761928345) (lf 8523833403))))) (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 12685107373) (lf 1794139)) (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 14630920282) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3227961) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 131954818023496) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 16712016041)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 7583965261) (lf 9372026984762366017742))) (node (node (node (lf 1597587) (lf 69827243532351) (lf 1597587) (lf 1597587)) (node (lf 12148088997) (lf 17046741118) (lf 12148088997) (lf 12148088997)) (lf 1564735) (lf 122610245001371)) (node (node (lf 1695879) (lf 3277079) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 109961363914776) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 193520355475488)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 16643981398) (lf 3557187619) (lf 3557187619)) (lf 5436448843) (lf 1941613)) (node (node (lf 14832378013) (lf 3506545) (lf 14832378013) (lf 14832378013)) (lf 12416622761) (lf 5839151123) (lf 132507192107185))) (node (node (node (lf 581639) (lf 141304359002353) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 14228185172) (lf 15503532199) (lf 15503532199)) (lf 12819325087) (lf 8389369941)) (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 1892455)) (node (node (lf 119307280507029) (lf 3359055) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834773) (lf 16913350780) (lf 33538661834773) (lf 33538661834773)) (lf 14832738501) (lf 16175177901)) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 67624059232283) (lf 1531274456545656852) (lf 811091))) (node (node (node (lf 237573) (lf 3260675) (lf 237573) (lf 237573)) (node (lf 10920688686960707141640) (lf 17046757502) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 855787295642878112) (lf 1135028616763703452)) (node (node (lf 46730922074131) (lf 3162411) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 139650057355316) (lf 4228243499) (lf 4228243499)) (lf 1477220814650114056) (lf 1071984270166769830)) (node (node (lf 50031738707987) (lf 3490139) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14027448523) (lf 132507192090855)) (node (node (lf 10805829789) (lf 1106053) (lf 10805829789) (lf 10805829789)) (lf 102816351084699) (lf 52232641470535) (lf 136904835801273)))) (node (node (node (node (lf 548871) (lf 14020088513050138345532) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 104576584825608357357961242)) (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 32438613270563) (lf 1917073) (lf 32438613270563) (lf 32438613270563)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 14227783764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (lf 1405154423310975000) (lf 132505178595529) (lf 9372026984762097385646))) (node (node (node (lf 73733) (lf 1720444884831944766) (lf 73733) (lf 73733)) (node (lf 25841275035683) (lf 1187975) (lf 25841275035683) (lf 25841275035683)) (lf 11732696719070832476190) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3424537) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 126454038577176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13758963909) (lf 6913024067)) (node (node (lf 18143619768329) (lf 3342663) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 15705260122) (lf 1482931) (lf 1482931)) (lf 6241787981) (lf 1639378441399271468)) (node (node (lf 8117414157133615939732) (lf 3506547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 14295916739) (lf 132507057660081))) (node (node (node (lf 1630343) (lf 17249067249) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 14630838362) (lf 15503581351) (lf 15503581351)) (lf 17114325167) (lf 68725718556749)) (node (node (lf 5570224147) (lf 3227941) (lf 5570224147) (lf 5570224147)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 61029808136231)) (node (node (lf 119307817394325) (lf 3424597) (lf 119307817394325) (lf 119307817394325)) (node (lf 93089501971846011145191444) (lf 139654083887216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1695823) (lf 16980484269)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 121510330785989) (lf 1728691))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 11275477032) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970560958624) (lf 6376087639)) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 119859250413626) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 15638257865)) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (lf 12416606375) (lf 13893198023) (lf 140203907735783)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 1540282755446358038) (lf 136904768684216)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 1917061) (lf 95119098552483) (lf 95119098552483)) (lf 12685058221) (lf 122610379350227)) (node (node (lf 647199) (lf 3326223) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 16644186232) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 139652943790238)) (node (node (lf 47830836387863) (lf 3162431) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 1080978823225868432) (lf 62129856946225))) (node (node (node (lf 1122437) (lf 141304358756543) (lf 1122437) (lf 1122437)) (node (lf 10846892702916925472774) (lf 11275395112) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819325087) (lf 6241869909)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 15906709669)) (node (node (lf 31338296188949) (lf 3457353) (lf 31338296188949) (lf 31338296188949)) (node (lf 1532083) (lf 139652607492186) (lf 1532083) (lf 1532083)) (lf 7315628109) (lf 132507057873069)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 16711622809) (lf 981901281160872082) (lf 9445818464107210014896))) (node (node (node (lf 79791760533807327459983364) (lf 17249018097) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 1917063) (lf 31339370061863) (lf 31339370061863)) (lf 17248542905) (lf 139103053766869)) (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 1035937878814244998) (lf 1612349146650951718)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464594523139899412) (lf 7449747535) (lf 62129856897103)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 121510599237781) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 12483436602) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 6376054863)) (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 132506789404841)) (node (node (lf 120409073885339) (lf 3440993) (lf 120409073885339) (lf 120409073885339)) (lf 12013854871) (lf 16040714439) (lf 140203907735727)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 136903762026697) (lf 8389615707)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 16644087928) (lf 11611185315) (lf 11611185315)) (lf 16980091037) (lf 121510733439131)) (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 17046839422) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918561476612) (lf 6376103969)) (node (node (lf 10268893331) (lf 3547567) (lf 10268893331) (lf 10268893331)) (node (lf 16174686377) (lf 14630469718) (lf 16174686377) (lf 16174686377)) (lf 129207314768067) (lf 130857723322538)) (node (node (lf 12684861595) (lf 3408241) (lf 12684861595) (lf 12684861595)) (lf 2039993) (lf 5704933443) (lf 1657386792661942320))) (node (node (node (lf 1105927) (lf 140754602934462) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 12483354682) (lf 11342766243) (lf 11342766243)) (lf 2089151) (lf 68725718605909)) (node (node (lf 1450129) (lf 3522847) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 15839592612)) (node (node (lf 10330428900450345598984) (lf 3195211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (lf 15906480331) (lf 139104127639757)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 1531274456545771588) (lf 9445818463007429755056))) (node (node (node (lf 7379454313395251101828) (lf 3195139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 16644104312) (lf 31338833158153) (lf 31338833158153)) (lf 17248526521) (lf 139103053717709)) (node (node (lf 14161240211) (lf 3424553) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 15704948788) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 6375989319) (lf 69826438291535)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 990910679573217428) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3227913) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 14228267092) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 8523603999)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 13422477384) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 16712081641)) (node (node (lf 120409073868947) (lf 3195235) (lf 120409073868947) (lf 120409073868947)) (lf 101167016493206) (lf 5436465225) (lf 140203773485263)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 136354006204616) (lf 8255135803))))) (node (node (node (node (node (lf 548869) (lf 1711436586065690716) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 704517) (lf 12013854883) (lf 12013854883)) (lf 12685107357) (lf 51133398278171)) (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161584323) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3277113) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 136352864600136) (lf 62125695688745) (lf 62125695688745)) (lf 1486230763086635074) (lf 15638012073)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 7583965257) (lf 9372026984762366017710))) (node (node (node (lf 1597603) (lf 69826438225983) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 139271) (lf 12148121765) (lf 12148121765)) (lf 69823216705583) (lf 120410684874907)) (node (node (lf 1433759) (lf 3326231) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 116558433779736) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758931139) (lf 1585318752055590944)) (node (node (lf 18143619768341) (lf 3162439) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187603) (lf 16912449622) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 68727060930637)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 12416622745) (lf 6107586627) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 17249067261) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 704519) (lf 11745419427) (lf 11745419427)) (lf 17114325179) (lf 6241820701)) (node (node (lf 5570207763) (lf 3293473) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 15704850472) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 61029808365639)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538930286613) (lf 17047568510) (lf 33538930286613) (lf 33538930286613)) (lf 15906480325) (lf 139104396091597)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 121510599237843) (lf 811059))) (node (node (node (lf 368645) (lf 3285391) (lf 368645) (lf 368645)) (node (lf 10920724715757726105608) (lf 10200743953) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829459632) (lf 1135028616763637916)) (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (lf 1477224663142154248) (lf 130857387475110)) (node (node (lf 10404224882845128286226) (lf 3539291) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 14027448519) (lf 140203907735787)) (node (node (lf 10805829785) (lf 139269) (lf 10805829785) (lf 10805829785)) (lf 855787295844221098) (lf 52232641372183) (lf 140754200363224)))) (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 104576584825608357357895706)) (node (node (lf 385031) (lf 3244303) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 16107044881) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 945866985711370435) (lf 140202699612319)) (node (node (lf 7822230220957885309060) (lf 3506491) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914660876304) (lf 119860995244116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 1405189058262794264) (lf 132505178579145) (lf 9372022478413690945710))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 1432213954964602910) (lf 990912328639266970)) (node (node (lf 1187857) (lf 3473689) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 15704719384) (lf 1417261) (lf 1417261)) (lf 14295834821) (lf 6913024035)) (node (node (lf 31338296188951) (lf 3375433) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 131956025983066) (lf 12550840499) (lf 12550840499)) (lf 7315529805) (lf 16175177963)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 14295916691) (lf 141303419314385))) (node (node (node (lf 1122313) (lf 141304224751857) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325151) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3309861) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 139649252048936) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 1612349146651181126)) (node (node (lf 101715094446217) (lf 3473749) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782372) (lf 138555109113976) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465227) (lf 9298240007368015970476)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 121510330785941) (lf 1720498))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 12080021521) (lf 101716168335525) (lf 101716168335525)) (lf 1153024871049330848) (lf 6376087631)) (node (node (lf 46732801187861) (lf 3178801) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 15638257833)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 12416508055) (lf 14966972619) (lf 132507192058063)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 1540278906820018198) (lf 1153058409375531192)))) (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 16107044869) (lf 99517145063587) (lf 99517145063587)) (lf 12685058205) (lf 122610379350219)) (node (node (lf 647215) (lf 3178773) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 16912449553) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 1144036915530023070)) (node (node (lf 47830836371475) (lf 3277119) (lf 47830836371475) (lf 47830836371475)) (node (lf 16174686383) (lf 136353669906516) (lf 16174686383) (lf 16174686383)) (lf 120410416439491) (lf 130307900137643)) (node (node (lf 6241624093) (lf 3309935) (lf 6241624093) (lf 6241624093)) (lf 16711622837) (lf 1728595) (lf 1657386792662171728))) (node (node (node (lf 1220741) (lf 140203773386943) (lf 1220741) (lf 1220741)) (node (lf 10847144904496058220550) (lf 12080021511) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 17114325179) (lf 6241869901)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 139648178307096) (lf 3288703013) (lf 3288703013)) (lf 43435608825923) (lf 15637979301)) (node (node (lf 10330320810210796666888) (lf 3490121) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466531) (lf 15705358438) (lf 1466531) (lf 1466531)) (lf 14027432139) (lf 16980484331)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 1744981) (lf 8892402629997261095088))) (node (node (node (lf 110512261243017) (lf 1157564759124410608) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 16107044871) (lf 26940786663433) (lf 26940786663433)) (lf 17248542897) (lf 121510733455517)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12080300084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177416278150) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608667668) (lf 5302214727) (lf 62129856897071)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 119311307415701) (lf 25233924152))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 13422362641) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 8523604055)) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 128107668971721) (lf 136904835915977)) (node (node (lf 102815008776339) (lf 3473761) (lf 102815008776339) (lf 102815008776339)) (lf 855785096216887446) (lf 16040845519) (lf 140203773485287)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 119311307448473) (lf 8389615675)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 16912449541) (lf 12148056227) (lf 12148056227)) (lf 139100905971885) (lf 121510733373595)) (node (node (lf 1695889) (lf 3162391) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 92369177608216) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 6241787937)) (node (node (lf 10671562903) (lf 3178821) (lf 10671562903) (lf 10671562903)) (node (lf 8855234388183685070992) (lf 15435874390) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 3441009) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 5704933395) (lf 1657386792527724592))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 13422362631) (lf 127004935774371) (lf 127004935774371)) (lf 17114325167) (lf 68725718605901)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 15570862244)) (node (node (lf 10330428900450345582600) (lf 3244363) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 139104127639725)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 1531274456545771540) (lf 1007715))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 31339370061833) (lf 16912449543) (lf 31339370061833) (lf 31339370061833)) (lf 17248526513) (lf 139103053717661)) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 131953475846196) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154308) (lf 130857454854342)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 7449731143) (lf 69826438291503)) (node (node (lf 2214846489) (lf 57349) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 972894631594852500) (lf 141303956185305))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 704529) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 52232909938767)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 119860189937736) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 16175145161)) (node (node (lf 837756402579759250) (lf 3228003) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954029718) (lf 7583965263) (lf 140203773485231)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 119311240331416) (lf 2072701))))) (node (node (node (node (node (lf 155655) (lf 1711436586065690684) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1089622) (lf 12013887651) (lf 12013887651)) (lf 16980091067) (lf 104576584825608357357961290)) (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 3359035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 138551887888456) (lf 62125695672361) (lf 62125695672361)) (lf 1486237360156401730) (lf 136905372803273)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 101553901283135817486237712) (lf 8855513644349823500462))) (node (node (node (lf 873787397950718084) (lf 1720444884832075870) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 1187847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 999920078253867210)) (node (node (lf 1695903) (lf 3375385) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 10201251864) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295802051) (lf 193520355377184)) (node (node (lf 13745439023113) (lf 3211591) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 17046683734) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 68727060930605)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 6107586579) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 141304358969585) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 1106006) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 8389369933)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 131952670539816) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 119307817394327) (lf 3375445) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638464533) (lf 136355548954736) (lf 31339638464533) (lf 31339638464533)) (lf 15906611405) (lf 139104396091565)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 32439015923739) (lf 119311307530437) (lf 679987))) (node (node (node (lf 630789) (lf 3326211) (lf 630789) (lf 630789)) (node (lf 10920724719606218145800) (lf 10201735192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970829459616) (lf 1135028616360984732)) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 1477224663142137864) (lf 16175145191)) (node (node (lf 10404368998033204142098) (lf 3178845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14966989007) (lf 132507192090831)) (node (node (lf 10805813401) (lf 1187845) (lf 10805813401) (lf 10805813401)) (lf 855787295844221082) (lf 1540282755446358086) (lf 140754200363192)))) (node (node (node (node (lf 548883) (lf 141304224653533) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 104576584816600607743361050)) (node (node (lf 647175) (lf 3260687) (lf 647175) (lf 647175)) (node (lf 1342097980676988962) (lf 16107315312) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 139652943790286)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 126458065109076) (lf 11879702701) (lf 11879702701)) (lf 120410282221763) (lf 9150666052579047833768)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 1515701) (lf 941365585509941392) (lf 1974385))) (node (node (node (lf 303109) (lf 14093884496544365527102) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 10201653272) (lf 56628003282983) (lf 56628003282983)) (lf 1564859) (lf 999919527894007962)) (node (node (lf 139273) (lf 3490073) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 131951596797976) (lf 3020251173) (lf 3020251173)) (lf 14295867589) (lf 1594330349826490402)) (node (node (lf 31337759301641) (lf 3408201) (lf 31337759301641) (lf 31337759301641)) (node (lf 12148170915) (lf 136354072559706) (lf 12148170915) (lf 12148170915)) (lf 6241755205) (lf 139104396091627)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 14698569923) (lf 141303419314353))) (node (node (node (lf 40134926082057) (lf 17249050873) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 12819341497) (lf 105181121517887267174711324)) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 1612349146651181094)) (node (node (lf 119309428007061) (lf 3490133) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782356) (lf 139654620758136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 1957999)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550600218) (lf 117112149942421) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 12080783412) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 8523604059)) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 15704997946) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 136905372803303)) (node (node (lf 102814874558611) (lf 3375457) (lf 102814874558611) (lf 102814874558611)) (lf 12819259559) (lf 16040714443) (lf 132507192058031)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 1540282755446259734) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 140754468831452) (lf 1335429) (lf 1335429)) (node (lf 11342749859) (lf 16107217008) (lf 11342749859) (lf 11342749859)) (lf 16980091061) (lf 122610379350171)) (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 16912621692) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 139652943691934)) (node (node (lf 10256524826167014998022) (lf 3309887) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879686313) (lf 138552693194836) (lf 11879686313) (lf 11879686313)) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 10805813403) (lf 3342703) (lf 10805813403) (lf 10805813403)) (lf 1515689) (lf 5839167571) (lf 1657386792662171696))) (node (node (node (lf 1351813) (lf 140754603065566) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 12080701492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1564847) (lf 8389369947)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 98967321215016) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 15906414757)) (node (node (lf 10330428900450345598996) (lf 3539273) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 131956831289446) (lf 1466515) (lf 1466515)) (lf 13758980293) (lf 15906726093)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 51132995625029) (lf 9445818464107209818288))) (node (node (node (lf 6198790635083801870468) (lf 3162371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 16107233392) (lf 31339370061861) (lf 31339370061861)) (lf 17248542881) (lf 139103053766861)) (node (node (lf 14161207443) (lf 3375401) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 1035941177349128326) (lf 131407277777095)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 6375989323) (lf 69826572574799)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 121510330671253) (lf 25233924152))) (node (node (node (lf 1286277) (lf 3178761) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 13422960712) (lf 128104447402121) (lf 128104447402121)) (lf 6644342851) (lf 6376054815)) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 139650460008506) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 3490145) (lf 120407194820755) (lf 120407194820755)) (lf 104465954128038) (lf 8781650092566125297862) (lf 131407411994831)) (node (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 136903762026649) (lf 8523833435)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 122610245066955)) (node (node (lf 1302663) (lf 3211543) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 98966247473176) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 193520355475536)) (node (node (lf 10671546515) (lf 3195205) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 1917014) (lf 1466419) (lf 1466419)) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 10805813397) (lf 3457393) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 6107619411) (lf 141303419363565))) (node (node (node (lf 188423) (lf 140203706269886) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 13422878792) (lf 11745435815) (lf 11745435815)) (lf 17114325151) (lf 68725718605853)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 11274993704) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 15839297700)) (node (node (lf 88520954929301) (lf 3260747) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 16108044400) (lf 33538930286643) (lf 33538930286643)) (lf 14832771277) (lf 16980517101)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 33539064422427) (lf 1531270608053633044) (lf 1007699))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 16912539772) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248493745) (lf 1135028616763703500)) (node (node (lf 1220629) (lf 3506473) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (lf 12101424440460528091144) (lf 130857454854310)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 7449862223) (lf 13503521126143398363182)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 105015911276699) (lf 990909030104334484) (lf 141303956185273))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 1187926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 3178809) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 16175145129)) (node (node (lf 981871590655615122) (lf 3309923) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465551376534) (lf 5436448841) (lf 140203773452495)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 11658617006051033448476) (lf 136354006204568) (lf 68727732019293))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1609681b7021e001411a8a0486eb2fa41a6423593e208a40ed815d0246279c4ef802f005a08d450c839f17c60dec1be89f5063e1f2c1998865084627e41e2835511ea21ac4978861141a0dd43fc87fb14422844504844b1736234628d862e90c32194018802b0dee2d6c25984cb09c627f21e2c9e700520fbc1fa8a1d109e1fa43f38819103611b43868547062e020c32e85fc86eb018c4f2802f005a000c00089dd06aa23cc43a890712a60f2c170823311a2234c42e8861116a22340b38bf3012d08d64f88229005e00b41ba82350f8231321bac9f10452018c001800113ba108c173823311a2217445a8165078a0eec5f589f506560e441ba423593e208a40318003000227746258c4f046a234442e8c3b116a27d41908164989f312c3e387d7135e21d44e7898112a61f145fc831f00c6279400089dd18760dfc4fa832113f2059422288b514422174414888b0eba025a626cc3b189123f643988fc989730fc61d89f4988f311c4a44c49987a27d2623c86b188b26c43ea4c438832020a620cc250fa930fe017802d187b1f5c4d889c511ea0d4261dc32b07220dea61cc871129d30de42787e8928721244278942986b0d44619c94f186325e447d4c2f925e30b64e2894898570eac3f54c298fb6309e4148c25935e308e4e889ce98431b345ed89ae983f26cc4da899c91d323a40b34c1d8c6e202260dc933182326844db4c0d90b2238c147494394421fc450e486593be00a4364c337066a009a283c9ad11a50d2e427828d87361f9a002c28d045204b40db810f00c62794017802d005600044ee800514322f8c4fa834b04d2235c46c887510d6273c47a86c913f205941998507116a0dfc2a5885d084611144458a21012e0ba441487c106a11b265f18c1713e90f0e1908350869708a403189e50002277416d834b0786025c445885d116a05943fd8166869708a460882db17c627d403189e5000227741e180971116217445a81650642303c1a5867d8796158643a89068787152c1e145078666141c1bf43c393ce277c1cd837d087210dc0554005825a00bc0158c0d140a04b40db806313ca000c00089dd05b60f0c0b288b510ba222c46887db012e08dc4d788750009141e4f389df0886110405543c385b608a409681b7021e279c4ef806313ca00044ee85070f821fe41e187fb14422fac0b389f5116a0cac42e837f1116113422580970a9602aa283c2db140a04b40db810f00c62794001800113ba141c04b888b111a217443088b511a61f6c0b38237135e21d44a989a5139e167c114866b0bce1b2c3648827144210ec1bf831f0f91141e0db867d000a21d4033c9af0fad001616d81b700ce019403189e5000a00044a1895317e6059c45988b910b22194476893f06161d4c28385608cfb0b6c03180030002277411b88cf11a2216442e88ed116a1f6c0b389af1366167c33e887510da254c4ae89cf133a179c2a7855d0aaa209c3038a210c6201944f2830b0c6e1e5450e87231833211440b4c1786423056017802d06a1304e1cd87e89823108c1cd837c981f0c0c0ed83ef07ea28741cd884f08d930361348c0b98022372604c4ad0a01301e2718c0311bd301637487e4980721c449a4c0190de26dc3eb4bff8e6a20625fec5f30fc92fee21d8a2097f3130c2f3855f0d992fc64ab89b513a92fbe1d38be590a61f9a1e3c88d077f26b4494428d836e0b8414683bf078e08a4096810f00ca018c4f28003000227745f28167140a2fc41a5887512a62fcc04b8bef11152fde4fe8bf5897e138a5f9c59f0cfa130c2f3434b805e00b447989af069627d45f187d714312fc617080650006277411b88d117df2174472828e97db16642df4beb805e00b41a58be98fae2eee5dd88f497cf105c2364be585c2019400188e991722194474828e97c70cac1ca837a97c3211420b8818851b019403180030002059414688b917bf264c4744bdd86420fd41a64bdb93a226025ecc54301052f5e25785d506ca10545eac41301052f0e29c8bc297a71af435d85450e86020a5e8c6bd0d7615142584bc78ae62f1a5e7c7810ae602aa5e6c2a30e412f2e11e86f70dc12f263b18720978f0bfc0554bc58a360a8c0134bc38a76205a5e0c7cb07b218a25dfc5bb177b12cc247848c977727144d84bb99342261a5dbcb8d0c5d2ed606f85bc97670d345d8c20b0d7d2ebe2d687cc975b0f9c0eb8628975705ec3144ba988660f9a5d3c44507cd2e965c989529747111441f4ba186660f9a5cfc713106220625cec3dd0f992e6e346868b01552e6642e80e510b6004a5cbc86b129216f25cac0e50b792e4e43a894697231afc35c8703044d2e3e43a89530bcd2e362d885af004d2e2e32b808297130ce419d8026970f1c6c39082d30a76020a5c2c44507c92e0e19983e497031df43bd80aa96ff222c5bec06f10ff217443f485790ae004a5bdc51b0e3d2de60768b77802601bc42b89bd10f92dd64de885696e71cf439d808296e31464345862696df0cb420083e696db13245b5c51509192da6009809710b626fc4454b679116025a5b2c80516c721b44e34b618f921f4c4d289d1135d2d7e241871896bb08fc05580b70172299c1ce815896b7090c3704b59843a0cc41ab8027094e17722b0c4c30ce615f42b04b5784461af25aac17d002a020a5a9c03501a206640be80990105) (ReplayFast.packedGroup 6 0x27d41cd8c7d13f20c84017802d00560d4447988f511f621d44358871120e2364497894f191a335411489f106fa09a42118c0f079922a6502810f0002322c609839b0fce00ac091802f18962f8c1958423087610dc1148a21180e27c413288df10e224d45fb8a0d0dea235c4fe43c3805e00b445488ad10d621bc47a88dd126631d41e14cf18b3e19ac30548d7806200ac46b88df10ea21c44e78935105617942714c8b99e61f84427884918fa287451089f90cea33c44fa8c4b17c6108c1148063139e21d446b88f3191533ce4278849073628745108c7d0cea27e467889f519df33bc3f54cf1805e0c841fa8bdd11e623dc43a886d120e273c4e383d1104e201c144874f0e461c6c5084cef909228841cd802f0056312c5f1832b08461144114882b06be273c1388875078a27c263fcc7f13e933b61c087e899d7108c6354ce993ce00c401680290b8618c43218a1d1036205c20d84190e92020a673c9fd19cb16142734cbf881a207264dc7410105238620b881a90e721cc4704bb78e5a1ed246dc75b104d00164da88da8003043c0ae8b9b000a043c502800114322edc2118cbf1935338e25686b8976f057464d8389070e27c44fa89e713be312c61d8437087610e411d8a21176e02aa670c7450f752ede4ef80290fa226bc43a89cf105619a433f8a11141214645db4c9d8e8a32725b1c43b18950006002815d021e00042118c6b13ea0e6c63e837913f20c7c3e5886516c60eec3f38cb918ff0e0c6704b63805e00b44278a1d07ea31fc1a948a796c623da000ca05000a043c453838100022884424843b18d63372670c70313e1337e3218cb318ed334e5b1894a8003043c0028a05114e0e040918cd319b221d44e7800119bb27d466dc38313e2301e38187e6800306dc087832b17c631ac6528229086e1f9c38189f119b6283437a89fd036e00c4017802b105600042f28c0704c5336e4f88229005e00ac5fb893510e2237c000826299b30e04091892d19b227d41c189f119ab33543f34cd9925a0cac5f18c6b194a10dc3f38cd517ee335e3748a0c97ef277c018802b00521b0c126802103fa0d7c1b18415021217cc5fb4cd5806200ac630870d17ee2832669c8a70702213c4298a1d142a19d441589cf10ea25bc35386a30b0a190c4fe8a0119a317cc667c7010fd5333663b8a00914f00ac016813d115a21bc46e8933114e21d44e78ccd18ea27d465c88a910d623d4017839b18fa27e41de835098fb10bc63e4ca784861b7a63ac031005e00ac5f1839504521f9c653826518ea27f25d3c333174d33364248ccb9442018e33a882a8003018c4f2800113ba20ac41486870cfe0b7c45a4cc99052331e4e78cc590ea330e4d787d099831dfc41b4cbf87020e1c1bc832b13e9326e016802b19350f0e1e189f4997b209c65dcc2312dd32e6017802d005604f41aa8ca3115132de17d80aa996b21b44b94cb3929e202443889ca97272e4c4e74cb18dde1f92657c87113721f52656c67919571a9c654c553104d329e017802b0e1a31e2652c3a70fd1328e4e288f4994331044134c9f8b0a285264ec7470105326e3ea813d193326e464bc979115d309e3e98751184d32563e98c9390da26ca459c9bd11653246415855f1051323e19683e6916b025c0b3888b077326fc45a4005836e0574087812d000a28141dc8b9b973610ec2178c8594421fe44fc4b9b93ce277c6428a1d0fe61fd43f88a0913f2288419983ed190e20ec1bf82f5173532164f389df18ce27e43fc87fb144228445048845107220ec3be8b9a8773076c1dc8423087610dc2178a2113f219d46128a190736321450e882b139e21d446b88f3125a251c6458c8d806200bc0158c770fd228042f9826513fa27c427184bf18c22832645c39b085e27e4228802f00562f744fa832b06be088c63c4c85805e00b464589f506420d4464288f299170e6c42787e713ce105c1958be306be11b413882c90df60c72612c675184921762d584a70a1212321dcc15d005e00b41dc8a19073631ac1bc837d13ea0c7c3e58333066a21944fc885d143a0fd41a88c7f91ee21b44e388090c6218dc5048a110a3618b242ec9e713be213c233846b0fce10641778273063a1bbc12643b9805e00b401587d5136226dc435886f11ea23741dc8c4b13ea0d541f7846708d20e5c1818c7e87730ee40ae885d13f2321e199837908b60f9a42ecc8714390ee60ae83b9190627d461f831f064227e420383e68773018c4f2802f005a00044ee884510a21f545108a15135e26c433a887510d6273c47a882b104e0bac3ab80971116312c42e89f5116a0d441aa83b902c930963ea8c25105532262f3855d104d321e0178c4b13ea2fa45ee4c8590ea273c4154c83882e0e3c2334c81863611aa63fc25f13e131f6199837898f70d7435f4c7984ca27c263bc031005a31ba63ac4e313e212fc1218a0c98e7088c38286ba98e312bc0414c6f8b2e16fa636c5bf140131ae195839506f131a643788dc98cf101c5d044a389461762632c74b0105318e32185c298c31bdc62fc3b10fcd3176334882698b7196c40b4c598fae315e4048c559362314e4e289c297db00c40168bec98a30e9c3f34c4f886a2dba626c66f1055312e195838f06f130465fd837c981727c45f5c02f0056234e605826490c3304446e43c591ae099211ac22306bd)) (q (ReplayFast.packedGroup 6 0x1af2483c423087628843fc806290cb33ec5028cff000227b402a810f005205640ab819f10ca28040858c7701a603444a38875139e043c1bc8b9b120d250e0878cde90cb1c140878cff000227b402a815701ee219424f894309f921964ef802910c9250e1e18a05128633fc00089ed00aa043c0ac81db19ea1f444d9886d12e61a9c2bc8c0899bf305c66f4865804e219467c4d0188460de267fc001073a27b267dc3c3000227b45028cfb19fb17d467b4cfb8786281400089ed075201540878157020633da67ac66913ce277c0f28675144220dc5e3883a92870f0c4a18a0119ea281267cc23b06f533de5008cf598ee30f64a4886b16bb26c43e8494392860e041e1800113da043c61e894307020f0c00089ed021e28145ae85f513fa21bc5068c7d048627e41be84230876288433a87f919e7331c4154cef99261f42665c0310056332a676c9a112652d761e18a0512860e0408789e713be31f44fc8b5d13fa21bc506824306fa0dec2118437087610e44328a2101561fe426786e50e9e3322437c86f17e92d764a18381000227b408789df00aa05640f2845706f20df43e5886516ba127c26484f90ac61232675c32b06c5332e271886f926621bc4db87d0987b27c41c289f50656312c081845106c1250e1e1802f005a250c4fa8ccb0f8230f2665cceb0786250c4fa810f005e00b450287d5135e26c443a886b139e23d41a88c17063e27e41bc8423088a332a675c001073227b2674c7230d71339e33586a2993f12b42f04943993e250c1e1800113da28143ea89b1136e21ac4378949126631dc50085f513fa2fd45068c0b8786043c195837b0452090c6054bf5806200ac5fa4ce58faa31dc666cc2d1361327e4a183c3000227b4087832b06f228143ea89b110d6252463b8a010206115c0aa494d859e020a4a1c001072627b21e1c00113da28641e1838112861f9c64f87e887870f0c50c800113da250c4a64c6d8ea232a24a6c94d193e2fae1d087e8929b1f043df8031005e00b45f589f506a223ec43887e5129e25325f5c3ad0fcd250e50c8943078525362fb8c6c878728641e1894d000227b45f58c9f19d93296114837a993f00c401585f70bf228044fe8a05193e31da5f5c3810fcd25361e18a1917d60e040878031005e00b4015894d109e214c50e8a1518fa27e419083f506a623d4435892f194925361c0800113da213c4248853143a288450a8a050cea25343f54c85984627025f5c9f507860e0450c800113da043c4f389df00522fac3ee8c6b0e021c0c22b805b02b12fae5f58a04878728641e1800113da28141d0803100561f9c3f485f9190a27f464fc94910d624bc64f84e6990b17dc66643c39432281464283c313ea00044f6810f109e21244298a1d1442285433a894d006200bc01587eb0e0227f42c284e718fa24bc4fc886b11ea2f7246cc9c511b1337e63e89f8994b1c046734c9f8df6327a642c001074227b2640c67500c631e65f885e6987726d44ab43c3940a30ec652800113da043c2fb8a01078633a25d2cba50bcd31264e889529877281400089ed075a043c427884910a628745108a150cea25346774bfb9726209a4a6c5f70bf228044fe8c770c8616144a58cb50d3d0f0e4a6886f07852fae00089ed075a00c40158beb144221044238a1d142a1fac2fb85f9140227f463b86430b0a2524435892f12e2137c2f2869e97d700044f683ad021e33ac3f585f7140231dc5c98062881b076c0ac4001821e279c0148123000228645f5838107120e1c4f889f506562d8c5108bfb17361fe43f887f713f228745048a11081a05cc0bd836116e632140844bfb98962fec61d8c4b0486108c6404beb940a000450c810f17d61f546248c79144131263e0802f005a1fe43f887f713f228745048a11189210343ea89b110d6252463b8a0119bb194c66dc7351039336604b8429122b223c4c9891499ab08a43694beb940a000450c810f17d628843ea8c798876312c4fa802f005a00ac4d889b710d621bc47a88dd06a20c7c1bc837f072e08a463c4beb805e00b43ea89b110d623d466a8beb13e933563ea89af10ea273c46f8c4a995312fc3664c8d8b521f32645c32d0f993216329881c97d7305c1a889f9063e31f4217839706fe27c41148bea990328343e889af10ea273c4148751142a284411186ff18ff1cb435d4c75913a26f445e4c638aa232a2608c3a31901303e188846297ef00c40158ce4926b00c40168c6291270cb4200835e90d3025c43488928003043c5028001128624d44fa8bf70702336a5fbc93513ea250c3e0802f005a0d4447a88fb10d621c446c892f129e0e6c63e8c8d13f208a43fc8c10926b31ac1ca8c7d087632121e1c8dd126631d2000ca05021e00041c0812d078633740878a05000204b41e18cd910ea273c63589078876288446fc42300c522a61fa83cc87870e04017802d078622a44fa884f1092214c63e8a1d144228544fc867506420fd466f8353140223d42f9886b13fa25c446bc5850d4d22a61e18c6b0846213c4248853143a288450a867500c6273c43a896f0d4e1a8c2c2864313fa17cc50043c387021fac63f83810fd6277c018802b18d62f8c195842305f61c0c424885308a2288450a835f00c607f44e7824d10ea1bd44968ce6800300ac016810f140a0004645839b18fa27e41e1813d1152) (ReplayFast.packedGroup 6 0x256c4e289d112f2257c4b789d90c161a8c34f8063104e060c0d78c6305d637be04b888f1326230c0f04ded9bce2a6c3fb866f021e299c53f859f0bd6254c4ad89d112f226bc4ec8deb152602ec05c80630846213c4364deb817602e40318de9084629bc20b838f08c537a61c387d49bcf21ac6f04de592e61aa26f1ccb50fb5352e1c48d4b14d5378642288649bbf25e44bb4d61888a35826a1c02302f6350a6eec4f914ed372e3b2883e9ac3372c19983e71bba35843e64ddd8c361f326eccc55101937463e5851b16f60f8c3174dcb90d628ac03a807113d6204c6e587cb17120f64332862f0a362a2a6e5c81300ea01c43338c8d0cc936f605c80b7075a17dc6de4dc78966043c2f74d098b2a1f325dfc7bf0bd521ae6e4886b11eb2a4c43ac849017602e421d886d873611aa435cdcb152e37243188099145621ac43a87d1136621b44e38b630242035405d80b908760e3c5b7846314e60fbc6b7487590d637445478bbf0cd218c405c80b702060e940ad85f51b8d21ae6e486311b961f444d8886b138634244d9886d12e623d44d7887512a629fc334809d01321a443518617152e29bc6ed8a731bb20e645338ba707de20243df87c10bd604941a74ddb8fea0fd44044dd988762a5c05d80b900e601c42358dd908c534263e889b110d6270c4d7887512a6372c54b8a7f1b9219a431880bb0172027404c807300e20e0468488330d22118c30b8dd987de10844048c870f7e043c2f54dd780ea01c43324dd19b92212c6e88dc89bab111441c4dd3989225ba6e8c43b1b9a20e26e7c86b138620126e6c7651515372e5df809d0132194c3484b7580262dd445e4dc9813a026434b4dc79b2a29da6e2c751104d370e3ca8dc1939e27444cc4dbf8f161c626dec10302b536ee64288089b7320146dbcc85104d36d65b287d29b6732544e34db18ea236be66388269b5b1a8c4048dab98a625c26d4c3a102b1369e19a87cc9b4b1d3c41c4da381fa0d926d0c48f09f134d605d80b9105a209c21187f91a692e86413882d0ff2108c5d08a729b3f02f405d884d0dde1ee26cec74f104d366e04d8073004a1c843e683330549366619a82a49b2f1ba43c543c7878e025a6cacd8f1b2732d43e84d9181d60d426c7c5850d3d36364da89849b170e640ac4d8981d6361e68587d69b031cbc5454d7780ea01c43334bbf813a026434b807500e22efc3334d6583161a8a5dfc099013a1a4430a8a7b14fe35943348d771b020cd454986690c6228ac4f58337004e2efc3ea8d858702360e4228d08977f165c4d789b110ea21ac4a98949177e179a6c0ca7b073621043f38a7f0b2e29fc31886e90e021bec5438a77151e35fe25f8d7d8b0a179c4a9887512de1a7a6bdc07313d608041134d79865629ba6bbcd650f9935d64aa89c5134d356e6ad8a8a9ae70cac3e64d7182b2299a6b7c7f5101132d665a89b29adb0fbc404487190e2253c6a64ba5974a35326b5c95310ea25bc3514d698742299a6b3c3890fad359603a80710c2619826b1cc49135d358604c807101b605fa6afc0991456035c0904d5d8bd632be657895a9ab702f405d87650e5e1eda6acc10f18d5355e3a787b49aab165c2dd4d53817602dc1cf8cf89aa30fbc40e4d4f87561f9a6a6c5970b79352e05d80b7070233e26a4c2490dc9351e12486e09a8b01d403885d30cc1350e28f862e9a83210c40c4d3f9086205a69ec675104d202e2cb86430b7a334c4054d3b872a0cac1af4d398b0a1e5269bc5850f3934d6234840714e534ce3a786ce9a6318c42ef4d2f8b42215a696c10319d534ae24785de9a531c8c40e4d278b3616745bb4d25865e0cc4013485b937e216a5bfcb7f012d348e1d582869a1302ec05c8d089a43039c1a74c6f81d631ba68fc2290d9d347643e806e9a3702ec05c83811a3310bc2314b6596ca26ca68bc43508d134562fc8a7f14ce344e2cb8d1181d616f242cc48f09f5215e42c88569a1f12fc2f34d0d8fa203ac685c9b9187216f2684c43b08d5341e075834e9a0b13ec53b4d03812e1d7c448896d132933fe4de893886db07f41b6836299fb16a43144c5b90a233f4621874518b533f640d88190cba327267dc39719f3090c1424c438836310a67ac5410a7a1ae2672c76f048e1b7a66fc39706ed332e5e1851c9817150c2584bf793ca1d243a58bf6980327943a3874517ef241c0418b8b8836206a4f2c8171032106448349438706013c09e49338cde2cba483c6591715219621d883a8007043c1e1886513e2000c1c289f5070231f44fc8c4b140a24cc4d78875139e241a499c7d10785237620b8360919f133436e40038786000c4fa800113da1f544d8886b073223d44a1400387863004502886513e2302c4fe806513ca00bc015800313ba2374499826504d22fd45fb82db061623b442c88cf046d302e00089ed140a0e9460548d991b223d2605c3c3000227b44ef802919ca280425685f5020617743e585ad0b560d8c10e802690df1bc436f4865821e302c1c083c318fa27e443289fd140a21bc3e88ccb141a26bc25985e5048621d41be89cf08761b94510874f0ff2209a605c00113da0e741e18c0b13ea21944fe8a05021e00bc01687d510de26c4506886b048623d41bd831f06a1302e00089ed075221944fe83c3140a302c4378a0c90cb0f0c00089ed140a33f44324b9b8942))) (q (q (ReplayFast.packedGroup 6 0x194c53d8d9915162a3c2cb809b13d6027403a8a9b0f1619d468a8813101e1f745d089d5139e2e244da89d1091e2d7c258894b12ae25bc2e185f90bd61a8c0928a66974325245438d99151e1d442e28a7f0cea2e8430e87189a2b25245438d99151e2a6c3a885c50fc229fc33a86310ca629ec5f38d351a2a29ba70cc7f914e534564ea89cf136a27444a5896f1a2a393453b4da9908220da6ccce030fc31f846bbca8f0df602f405d8d251a7b214c3dd4b598fe234f24c0c7f110091f864a48a8710d61f843a88e5f1b311f8653f89491aee1f842e285a9150e27ac5158e4b14ee16146d4898113a2266449687951c321c8c5ac86b89b5325245438a7f1c9629dc25f8631152e35dc2e287e10b5227ac51586cd0f7a36a44e289c3100a38d472d872316b31c0c3e686bf16b235ea6d4c9551b51392e7298d769c5320143f889829b5302e405b86cd0f8638a453b85851caa17b4533810f1b51377605e80b7096612fc6ee4e359c52386453b8931136a25cc6c78675130721d454d47e1952e35dc53f8949150e21ac05d80b90c6217442fb85f314ce29dc2c284bf1c6a1efc3e187e11b321b344c189c51386202472c83ef0fc611b23f0c0bb016e1f843ee8e59138e26d4498898509ca1b4402782291c9538d64a48a871aee17cc53b8a7f097e17142c285f714ce174454b85a910d618c472a89c5138638d472b87dd1cb61b343a88e5f90922a6a72ec32b06c1396e3de8e5999d2201272bc4bf1b32395c3664e359302261c4e889a112de24b44ac8e349caf1ef440287230d7e1ae438187cd065635ea72ac92f12aa25c471ac4e50bda04ac354487181d621c44e54d998e9e1d4441b8a9a9a4b1cb45454d058e02140427f84a109ad2e36199837e971302f405b89d5139e26d44e8895712de179c6c784b31a0925de4f58a2b1a49252654586e9176e171453f809b00e627ac515863112ee2a5c329873514f61ae435d8597091e16ec4a3894913a227144a989cf12e22e343a787751536393433a8a770bce209c25084b30ff21b8453981fd171239225c6c6df171a36624bbca8b0dd22edc54785c514fe21ac04d807300e227ac51580750c621ff433385a90f9a394c53b897715361dd471a86dc976f02f405d8763176d25de3f886751b1e25c44bb89c512f2270c4ec8805104e1c8c3a78d989ca717cc7144e51936a252a727c7f11b9d39365478a9b0cea363a5c6c1fd1719392e1428a6a9c932e343e648ab936a22aa71ace351c921b2271fce3f13ad3926243862e9c8f21243f44e458f8e16f2721c9b5126139060c686a29b331f3438c871b0a36366271fcbb90d9938f641f836f0dbd38ee3ba8e39887620fa71bc7cd0d9327ac51586c89c6b026403883331c670cdc0be4dfd94e6375e19987cc92531d3c38d488d93d628ac69287cc911703541f345c590d618c45418dd70b8a2a4c4458a8f111a378454d488d8cde223454387511bf922363618a7f0b3e19bc6ca87f7144e02b46fe87d10eb21d5c4d889b3135e27144da89d112be25cc4ea89530d4620ac0d98097111a26b449485e70c0e11e42634e318bce1b345dc89589ab702f405b8a2b013a13fc280849f09ad222e44588511bad222e2e28a931bae2a0c4458d5b1535222e3fb866f111636ba436c0bb0172108c43645c59c621714609488b817a02ec4454e31909e375a717c15314cd38b621183769c571ba436f4e298e023022713c59f0cd632bc2f34e2584021afa711c66f1b2938861118a6e981302f405b8c089c3f12cc2f34e1d8f36386e4d0899e9c33123c2568a771c2f12fc2c284dc889f210440c87e9089e20ea70ac09b013a203c39a8c050f0d384e0ad8a669c23123c707c7d1199a16ea706c59f0cd635fa705cdd30bcd382619887cc9c0f027403a802503fe147438f4e058dfa338a701c73f017a02ec4268e018df61eea6ffc66f1bfb1fdc6d74dfb844630c637686bc929f253c618834e9bf3123c2dd4df78e6a2a2a6fac751097e37ce63c88269be3367436e4be7817602e41d38be68b67008401285b29bdb1bb435c4de3911a025a5b2cb650fa1373625f85ec984330843e84d9f98aa1f426a2c5250a0924e637386b890fb043c0a847d980de21f4332c9bd127214122e2ca8310d602e405b807100ea18c433086651a8a37b42e281510bea17dc1c08a7f14ee2a4c33587d915361f5c4d989b512e6363c6e68a8e8fb317dc5498a7f02461f646f84d9b9bc6363a3ecc7f70c62167c3358c4100c606f441382eb144e02b43ec89b1135e27144e8895f12a6181c30585e70aaa031c6c0c097111e264c451811691171d3c6c045c58b8a18c44458a930be629dc53f859f0cd621d454d87f71b36367c42680bd01762a1c25f85e712b625e44ec8df31b0336043db4df39b3a2a6a6cfcd9f0ec62a2a6cdca9b0fee19ac2cf809b00e627ac5158a8f0b0a1a7c4b88977138a25e44af89d90c0e209c281874f1516366c3e687211b332e246cc4de78e7e3502445c88b1bce2a6a6e6c8431b9a20da445c631111537ae37f8a6a9117299c53f8deb136a25cc4ea888a9bd726cc3e8488b8fee018c337882705d6167c51380ad0d461a7c0ee8c63012e222c4df893b1bd626c44d789c513a2257c4a986070bce148c23c85049bdb043c6f38a9b1bda37c63fb866f144e02b4318812314fe167c2f5895512a6) (ReplayFast.packedGroup 6 0x231c0fd41c39176070a04bc891012d220e447809680df221c0374881910201ba433c88300dd004e433801290c7218c009485f90be004a5ebc03917ad10ae3a8842a9a8716c46a14c0190a230021b6c33506d9321e2228c869d2f0ed474b4e718dd639c277cc70318bd39de19a8e769d1b0ed47464e5f8732397a5e7c04b179d0c2e059830a861b02cc18641e181620782077c02d01dd03c601680f0861302cc1844211805e084208cc03f0231045e01f8116846701041194237808208da262c0430989131e02184c6893300c424c449b8062126a029c02b00a5014601580508b0f02d42c34ef78fe220a277ac84f1d313bce1d3889297cf213c5f34e57817a395a5dbc6e7176d302e01c8c0a9aa71bdc6a944d78096135a268c04b09a1134e02584d289ab012c26a405b808a016a2c9c0bd0b25163e05e858e8b2302f42c84107806a041a084c0350211042e01a810a863b02ec18e4057808a015a02cc04500b107a605c81e8978f012c5e34121808e0482258c0390961043601a810c849b01241264227806e089a4a9c0b912a52e8629b8ba09de31c0c3f54eef866639e2776c7370d753bae02a81589dd314643134ee78a321c7a772c72f10313b8e28c87189dc315d42b387b89dbf1ecc2b487ba9dbb14643bb87188b1710bc2c54edb8a3215da65dccbb0d4d270e4e187d49db301540ad4ed784420a1a76ac7130d753b4e6208b5891ef26d447b4ed18cfe2c32767c2210d753b360cb84669d9726543af4ec989421232763c7370e3214dc35c49c3938626c2762c1d107cd3b0e2cf8b0a826f038409b4ec18e621ccc0414ebf96e6206275ec29b07c9222644480969d770b1c1534eb9897e22ba75bc4e509ce11c424d4eb58c923ace1fe88089d6319ec4154eaf81ce0ff41a74ead83260d3a755c1ff07c92216037896d11093aa633f8ea78b3e179a752ccef13393a8e39186be9b8718dc58649a18b0a370c5ac499f933e26844ba4ea1839611aa74fcc5312a924c64da893109c93a763f8880690b7216c00948ef861221fe037887f11dd24864d689209d370734317491f937e247a74cc40710313a5e38685f90fd93a5625985ee9d2701540a84e91880e2152102c20504060f92747c4b30db93a3602a85f902b139ee3f986371009270e4e289c3100d39263ba883e978b2efc3e849158e461b02215c7530eaa025c48a842a92af0a8c1f2488b8676222a4a9c1c5032e07a2457c8af0d99162e5858333072e31f42c58b1514f6290c1bb823f12a62c641218b0f0452043c4ab8c0697031c243f3498587de201a4abc39710a639ec58989d50ea219d44da8957130a17ac3e186ce930f09cc23549539092254a2c5c58b1615254e41c883b0aea0754055458b8b162c641cb833306ee090c587822918fa043c4a98af9097e39bc3e88669136e20fc4d0874f130e1b4a4a9c58b16320e5c1998377047608fc63e810f148629ec50187d1136226bc4e289d11386254c5c081cd03aa047c5d38c67107e009c1f7840508062c5c5e280830e46127438286b89703290c53d80ab1c9220fc5c08b109c9319a434585eb1367167c586458b872e0ccc1bb8243161e08a463e810f0fa226dc4d789a113a2261c4a9858b15f212fc36888af8f8617b22c5ca0314f6290c199839718fa0ddc11f823b1c921d3c1218b0f0ea22c4c588831b1d1a2b4c3e7810f0e16162c55285ff070e26e44bc88af135e27444a989b3136a25cc4d889c5138619d42f585ef0f7e12cc74781db02761a9c026857909fd3a3e53d8a0308d6118c42883ef080a100c58b880701061c8c2c687b48b171c2c199839718fa0ddc11f823b0236015472f8027015613242c584a109f53a362008b6f08c60f940e68197053602ac74680830e621c62724c39706660ddc1218b0f047639225dfc9af13a2254c4d989b513aa2efc4134e85894213f211ac3970666100411a4e498666290c5018e850cfe39245864e8d8a1a145c0418027080a05bc1f34e8b8f2e201c744cc5313353a1e25586b89d0b1f444db89b3135e26844da89d1130e27544a988270f7a1efc36785eb1d0708a4087837c9d030fb41f2819b170d39fe20084629cfb1c8c3ce4c9b8e86326a5e2ca4314f6280c403880d0fe61fd43188b0d15ce2c445e2817917012f16314862b0f9616c45e283ec924b26f44924e7b90a6213c4248b13162e2c643f88b5900c61d442118b0f1cf3090c1bb4e7784920dfa73ac5a90ca6206c67e8e738c4e0b4c0cd8bc3010539c626686e09cdf12fc735ce6b0fa139b63ea8e6b9ac617ba720c9c712e6192472088089cd31f041ba4e678cba196c0414e658ce61a9c2a785e69cc7116c22883769cc30d8c1af81a50211397e21c811d06f12f465e88e5b80721af272bc5410b1d395618f87cc934f269c3e44e4d89b61a7a725c2170d7532de0248cb69c6b11145c64e158ee6111c41c4e0b8e12317a6ccc44b107135d601a80390bb934d637d86c09a2b113441d4d0594b602aa662c6290c56122c28f4889937a22225d0c4830a3d2e2659785f315f9273e3e48d750bcd264601a80390bbd252e4de8990929333144a947e186420d32227c94b1b3229fc2e287e10ca629ec2cb8949150e02f405b8a2b013a18c46828a77097e113c54d8e4d0cea382a227c94b1b321f844358da91c2a113a4a5c8750c6229fc4a487e10b8a)) (q (ReplayFast.packedGroup 6 0x3f0637486dc9f6316d47aa8f791f622cc45708b4d164a2b2c5a8859f06420e143ea89b1135e328c4ae895f18463e727d8cfb11f823e6a7d1c01310ae24ac44a84c71b1e18e431a8fa3041e34727e0cfbf1f5a3d547e68fc113aa324c7e24fd1820217827e5c5ab094e12327e0cf791f9625746518fc11f7216d47cec385182e20ac2128427104e1f0c3ea89af137231246ef85e70bd63e54021847d0d8a15747ce8de3041a223a7e6c3211ef23f345648ac10b3e3f3e4af8b5c9f9b0c847bc8fcb12be167c7dc4fcb93623f127e4c3050f353efe5038fbe9f8f109c2128b7e9f8b3f047e1c3850fa93ee65058a831f713f0650d8a931f262d027dfca7f1f262c7a7dec1250d453eee590839b1f6e2c727dccf93165521fe43f830a9f6f1bbc3f34fb58a4614127d9c10f06f13ec653789f71f262b6a7d7c16316ed3eb64f98a6b1f262b127d5c381069d3ea642d889f022d3e9e2fb8bea9f4b22644404f9d837a3e540218425104e157444188891136230c7d1860b0d46057c7ce4fa3864218e431a8d1d07e20d4c3f080c1070603ba7d0c30303b611aa7cfc58509c93e761dd81e107061f827cdca2315363e4c5a24ecb8086109441383c7012e363c7654f998be63e5e37a87e4878f010c21288270aba0f1c2634f95816a02c43534f939eee197432d8f9196e63e3e62188189f1b2a0c00f801b003a25e27c5c3850642165c31987d5136226bc4dc8c2d12be31247c4cddf0bce3e1e7ba869e98eb17ac63a860a9f0b12647c1c01312451996332891c9eeb11f42a785bd0b76039426d85291ee93e062fc8bea9eff0c844af4f7d8362031c0c181649ef70e843f34f798ff21fec5994f77902e206c20d8b729eeb126448e892510ae1ab42634f73884a3d727b8c5e70bd6155426d869f12de308c4158f6f884a36027b6c33504993dae5e1848d0a8a150c40b4c758362057c0b181e118ea045a7b4c1e11ecf219c461493f83c2141449f88c29ecb18c440b493d8a0a217c49e4f6395ae19ac56a4f61961a19ac5854f5f917a07827aec5990c661a7c3518c631106230c0f081830316182c2de8e5112c13d6e2cf85ea9eb31a8c656864116fd3d5e3fc87f715d53d567aa866f0cea2c6a7aacb270cd62cca7a9c2950e393d4631b8b2e9e9f159c2b884fe9e9b0a8c7404f4b943229645488b4715621a8c34f81df03ba3d262c1857d16fd3d1e0828f45882a0d827a1c1d102fd3d061c4804f04d13cfe31b8b329e7b072c0f44f3b9936020c79cc4af0d7d3cde17c82fd04113cd612386e49e670a8c760871a9e633b0438c4f2f8bb6177c24f86009e5b02a42b68f2b8e4228ac1524f298de21b72793c7f515dd3c962b8856d09193c8e04f80a30d213c863f98b2a9e3f18dc5954f1d83a205f272dc0371cb53c6e00c8a4b16a53c6655a8acd16123c5e2c2804f09c93c562ba878b1e27029434b4f11806e00d41b14693865e1f32347c693014e1a3a787c0a3013e1a5a786c7a50f4e1c62785c7f50fe22bda784c5ab0f993c1e0ea812080b702dc02d4f058bb226442538e3701052d4e2d484a70a36177c38c8a2b0c5a1cdc5a94efd8c6e2c6a4efcefb13be3bf44024f038072129c5314f018bba069c2ec4eff86622eba525c86b0ca2292a77ec80707ea18dc56b4efb8fe61fd45754c678c6e25e2531c04700920df252fc037006a0d9a52dc04b00921b9252bc7cd0bb6176418f80d301be129c1a783351349294e38d8a4f8d7e28a60ff8a289497185432a8a2b0105291e6c68c3b097e179c2f787c3021e1b44114837c948706c444449df93be2bac3f98804947f17cc51dc6f50fd528de19a8337134d28ce2d484a7145f146c2464a2b8e320b1c3904a298586089a4f1cb5f095e147438c49df8c6e2baa4e8c6a5133f267c3ce4027942e009a4dfca07137d26f650189bc936b287c4da49ad943626b24d5ca23135526a650989a8934f27fc4d349a593ee26924c9c9ef132525fe507897e92fb27cc4be497b93f625ea4bcca0b12f127162178c66815727ac055496d93d625b24b4c9e912d1011601980448077278401d49198052246202dc03300b5015e019805680b300cc02c4053815e014a028c0af00a1014e01e805280a300f402840ab93c602aa00fc01f0155007600e80aa8037006c055402794ae009a4dfca47004d26f65218026936b297c01349ad94b6009a4d5ca63004d26a65298026934f28fc01349a5946e009a4c9ca2f004d25fe527802692fb28cc013497b9476009a4bcca4b004d25b6515802692d328a401340a18142009a04fc09f004d012e0258026809301240134045808a009a01dc03b004d24664ef80268147028c0134047808e009a037c91900dd004e48c8012914b2464452409792da025a462c96d1189220e4c9888290cf264c43348639326218a49fc993127d223e4d6888e90bf26b442f4903935a240a465c9ad119522864d688a0913326b444c487b935a21ea357c9bf0d5d258e4df8968927726fc49d48e5937e239244bc9bf112d244e4de891291c726f4471489d937a227245dc9b51175257e4e289a692bb27144af4909938a2422448c9d1112107ee4e881fa923727444ae41c39236070a487c91b121d22c648d88b092b725e44b148c792f2256a3e4c9ab0f9122ee4d487c8912326943e446af92f61aba447c97d0d5d221e4bf86ae83f7) (ReplayFast.packedGroup 6 0x414a82ac82713aa23dc1908c15103618c422790509f2f17e47cb505393aa23dc1908c1520a32fdc4f08d7d140d413e3cb8795060a3d22826c6fb0fcd412e14c871aa093165c2f5490392060e3281dc597117540864f98a6b1f222b127cdc32107e603b41a74c6d98da1fe45a88f9b163131b61e18c6d204240ec5a85047803e006c024503ba05240ea820c34f030a0f3281dd03b16993fae35e86b903fa3faa81dcb1715960e143ea89af184620ac2128427104e26c4651900f1372377c4db8ced1c3624243018a9514ba0c8481f903b069a0d3c1069041168641145b388db0eae2cec81e8b48a08b0ee4472828f07a2410e0618166a08320ac2128427152a29740c9818503160f44352828f18c623945b3503b9056109421383ef07e640ea81fc74f0b522a5c50f820b06a2037c5a18a290e421c6c28987390d6e020c32a85dea07720ac21188272076236c3ab8b3b16922d0c81ec72d206140ee50e8a9514ba180c5b3888916fa22f45a190370d7e1c8c39690171692076c2c1846906061e7281bd037162d40e639c86bea06f123c2569017160e078481ac57f2067013c27350318dce1aea810d02d204140be0f086a4a05b194c40b85a9132240ae6fb8bf69e3b2fa43f04e758836310c5e185450c5a3c742ef4c6d878639d45a88c6d205319d45924c6d98da409e413828d0df64096374902396921d4459d4c6d93aa36345928fd90f860a3437d87010dd22d245838c6d1675405e50e8a950d461a9c295896b80de25ac3274e75a02e2a6c73a8b18a02f405c81048b585ca22d2739c81b102e39cc3145021940629ec5888f919eee195c32c8f90a02f0c8480b8e758ca6206c40b82d30b52264473a87350e92020c0cd81a50c5a177c80fc56d1741405e329881b07de29fc6e48cfd10da0574031901707993c760688f1ca03b0a34380901b8df62b446c78adca0331d8c36e5017921e276a80acbff1689404e39a8b44a02319143208b7ca01f0e147c5c3211f15403631a8b7ca01715fc273498b88ee1262458c1391162262a693c20d041e349a619cc330b852546319859906420e0c0758d11128e254448d88fd0c160eec1a74c35870603ac61a8d10a01318c46c750078dd21af2802c59b0b3a215a801c6411fe5400637d8aae9fff363c5574b7596ea07827fecb131b1e2be22d3c5a710bd3fee5428a4d16fd3fe60f086a89fef08bc1168b689feb18d47f9c57f0d3d3fc60ed84689fdf123c7f6c6bd0d723fae16882269fb733d42c74f8b87e2083c1a64f8984d2099c0f682369ee71a7c31a8eb6924b249448e4ccb8e6a332c73388169ee32cfc2c28b0099971d2c40c82cf058a1afc38d871f094e15bc66547d99176181c30586ab0a4615340af87d899631ba437d8fad0b0a2cda1e1cf791eaa32c41e18b1716622b8452e8a95143a2c945658b510b2e18cc1908d7d1056109c2128f71169a0e143ea89b1137230b46ef85bd01d63d727b8cf71051935f62cb89d513b2394461d8f8911750f0e7aa8f791afa0f0c5a78a2114c22b345938b1916663e2c57143c39afa3d547bc83c316162c8c55f8a7d148a2c6c56a85990c660e143ea89b1135e26e4616895d1846377c2de860b105603ac0b08f7287873de47aa8d7d07852e3e5c789ae9f0f377c34f43c387862b7c56b8dff15b61d3c7ed43c387862cbc3e889af1846209c3a78fdb16550f0e190859f078620ac4138427084a1d3c7ed8b1114a22a247f58b408787167c4ea89d91ca230ec64988bb1bbe179c2f587d100860f0c58a86331f0d3fae3e88633137234346ef8f5c9fb71cd47b2c719102e20645e18fda9afb3d546be8b271632165c7b28fe3168935f67aa8f791afa2c2c58d86331fd23f8c58f4fe98df61ba43808b21163a2bec7f3c7511fcb32f46c74d7d9eaa3de46be828c9fc71cd440b88190d72150c7edc1a90cc13efe3f383a10bf935f637d87011fb62b4c56b8fbf15ba2b442cb86331af93f866e98d8e9fb71c0437486fb1ee22c3457e8b2d1652165c6fa4fb197e2209a7b8c59f06421c0437d87cf1ee23ec42f385eb07863f6a7d8c955118e30b44ec88270ea23ec45898fdf81d63f7631985bc9fb7167c02184bf15f22c0c3198751104e27544ec8e511176377c7c34fb1918e31244ec896f1056209c7ca8427084a1d445898a551eb93dc62cf86e90df62c3c7d68b37150a29343198d8f12e625c47288c3b12ba16f42dd860b0c0e03ac07281611ee132c67aa8f791f6232c45988b2516a2167c7ecc28d0df61ba43808b4916763f566fa8b0699633d546588b271666167c54d8a231eca2d1439a86bb102e20641678e669ecb1bec374870116962cf458484bf0bce31244b78b451b1e1cd47b24fbf8dd21c0456c84bf15a13ee637d86ba9f5b1ba43808afe99633d547df8f791f7232c47d64fcd93a6209a7e2c57309a132c62cf8fd51f9a1cfc37d86b91f8a32c42e888169f8b1bec39f86b9095a129c2478fc509a63f6425f85e712b2231c67689d909ba209c2bc874f0f613f562cf87cf1faa27544eb89d91876386c6ef85e70bd63e5402184b307863f642c284bb097e363c3538fc50c7218d40d88fc10e9e1e6c182830716fd3f667eb85f31ca612b438087ef09fa0ecc02b4fd7960227fc53b8f929fab209c3a88fc51fa71ba41464fcd967e2a3c50b8f929f8b283c5438f931669)))) (q (q (q (ReplayFast.packedGroup 6 0x31b42a9c6a3104e1a7c0ed855308ce11ac44482cb117a10840c081e098db19d4591486d8c86376c4e58ddf1382308c4e38c9311ee3944212842706420fd43f08f9b1f1630541a7820d01ca1f5452c8a91022b04541e1c67910d904564448c6d16cd03a61e1811501d139d63298817103616a473a8e729fb33d2434f4f5995ba1d4456c48ad903620643a5890681d322b457040e391122d9c80880e320ce361a071c0e901c631b668e849510b522b653789f71f222b6a0fbc675209104561e18c6d022a2b2c5a881f715663d645a680eb07061fe450e8a9514ba0c84456834f11e623ec2b08c2318723f64106820f204e19ec33c906d16ce10941e582e5105141b68088d1120cf166c2ce885a9fb303ac19083831eb22d34456834f11f6325c4798c2311f231a43fc8fd920c7018c5925059818e04627ecc7f908460e6c1c1828d1fb22c1c02789431f4209a27ecc6f50e0e2c9459d8b490cea371270ec9430d3a139a456c0eb0ff20fbc456839b051a1c0437d86e9160e2d2459d85850ea220a44ea89d71156386c4a18fd90f3522b6211839b051a119423387010df61ba418181db160e2d2459d89430b0a1d4470e88ac9fb3076c181846c9eb303ac1c187f9143a2a5452e83210c060edc6f489b1135e26e46518c231bbe3e6c7c5834f06a20fbc106886320b2108c21384250e9e20948298f5911b61d5c0ed8b3b16862d242348319062a1cb4373871b0dbe3dbe10182a484bf109c7b741f7959607dc1c2825e83ef180c56581f704bf2d3459285970cea1fe47ec41f78faa26c46518123143a2a5452e905b0fc2287454a87d51362328c7c587f914ba048c82d81f3084a109c4d78c231372377c7cd8c0d0cf22d9c80888891a3a21dc8298399084626dc6348c2d06420fbc4f2895f08ca07dc181825f0b76125c029505b8faa26c46518f8b1f3626e46ef89af18461fe4106886320b2109c2128825181927962cb8b24822b31b41e181150ff22792708c6311c21045608a89e4a0a3165c59349e59536288c82d89e516e62d12810c335066e26aa08ad02120a204541c29062a0570c845be885b07e240aa832c69909b9414608a83210c06408483390630faa26c44db89af1372328c6348c231bbe30547cd8f8b06a203ac828906503e6109c2128c0d0cf222245b38877117a23b468e901103c21aa42bf858300a60c2c1344c0d981a07847ac41f386421f544d88ca306a203ac0728f8b1f3630544dc8ddf135e308c4db8c69121220a4415867b0cf20ba4829888916ce21dc45e88ed1a3a0ee480881e102ce1aa41e9857f0b0607cc029830b04bd41ae05780b304d108de11b826085d30b7c1748260a0d30b945bf50678642180c017820d041e418c3ea89b1135e26e46168ca31846377c7cd905120ca41644318825084e10947ac8c0d03c203ac8298c6311b61a7c3208d27110a221e4af85bf08ee221a829c7d5136230b4829506593c2289c5fb48638faa26bc611882b0cf219ec41489b119463e6c4848c2d041a00bc1908863121230b4107820d005e0c8432090111a4e22145b3895f0eba0b94443847707960d242df505193d202b45fb4863a0a2218c2cd85bb20c311dc4af486390c6217c45c8de302ce4182831ca1b15262fda830c2e507a541663ea89b119463e6c4d78c23185a209c414867b0cf21094829c8891bc62d9c68e9011092a217c828c59d01ca361a24ac59b092a16ea815c0c70799380e24786be981b22f445f8889202221b6631869e822b21b408a844f2056205a08ac321204204548158819102e1064828434792e2363a08ad05b20b2045433a8a7f140e2dcc58f4115870641643918381104e27544eb89d911ee30ec70d8ddf181a206c1f7811506a6037c1a380b70172299c4f7c151021e412453f4347851a414c2cb85e717ee27bc37484bf141d04561c1802f041a083c12b83470f2e04547018a8e822b30ec72890531f2a35342cb85e70c8a190480888bb0bd616fc021847d1a3a01bc45f88571246045424c81e109b61a9a606c82713aa30ec7288631089e414c2cb8c771819417e37a828c93df27bc7c089fea0b3206440b84190c62113c48380150052005c00c89e1137e19d46be882690db21b48158819102e10642279051920e0a3437486fb142e1d44507502ba0ae40aa606c5e7008635f2436cc0d0cea414482c886ca0bb206440b905d083200dc483505993aa23dc3f083ef103620642279058a0a3303433a905110db20a44369052a0bb206440b8419120e415601c86bea0a34084107802f181a19d433d89d513ae23dc70d8f9b20a2415453f8bf6a0b719645c550558e4627844f4873f209e285a828c819102e10642278a07120d30368108321104e275447b8c151f1641440458c0d0fc20fbc82a881a981b109c4138091011602144ea88f71f163e6c1908c1513b2377c4e98909041a416c40d83ef079a0f2c0d786a30c82303468e505b8642209c4ea88f7182a4156318844f1afa414e5038bf6a0a3209c4ea88f706423054829886d20aa1f841f7905110354156413820b20aa41665fb90578e6a284a828c63120a141564ea88f7182a206440b84190c62241c01c89e10d8235f47f450538c06209c4ea89d3121223dc7cd832120aa0fbc1a783cd01ca059c45c9053089e37dc40b505397ee275447b8f9b064230544f488670c82) (ReplayFast.packedGroup 6 0x19e414783d1121a243c6ef89db19553eee301890b12e6271c4ea8ddb137623e447988fb18d2312464b909f1f76010c01f803d02761a6c85dc5ef14893eee0158ddb0c8e0fd44038eb50c0604dc7dd402b805a00ac00081389f77209c62483f5100e376c3238eb50c061b1c63188db0aba1d5c3539059041e0ae47dd85ef217304ac1345059910a263439447ed96220e6c3f646c7884a109c4418b6711721b1a3f6c74f0a96236c3ab8b0f16261bbc36e87b10e321fb429a84ed0b1d04de2128427064219e433a869b11062d9c65c88b911462df415983d102ce416409b509fa13e429e5208fa71459427e30189bb11f231a447989c71bb6191c31883f5100e3ad44ea890b084a109c84590a71f42209c84f86c71f4e27b2363cddb0c8e0fd44038eb5084e0c845be820f05660ae41e88167019a003400788910d5e1b1c130509f8c06280484f8b0aa14f1094213832107ea19a433c867516ce2c2c50290a69377271c1908c15213512d64dd89c7192612d43ea8a90896b26ec4e388f71396377c4e08c230ac2324c61d8e43096942de25686c0a16b1094213832107ea19e485844b587ea0c841a787d5096a19240c58c6d0d4512d63ea83f50fc20834190834f1f16180c85a86310c8e12d285aca59084a109c19083f521670f0c858d04516cd26ee6ed8eb50c62191c85489bb11ee390c61d8c93096942be58a90ad8b52176a25ad0a9064230547c5886711360fd41a780df16fa109421387d5162a29642d48b670cf2177c24784ad160a15ec85580e1009e428c25a84dea15703bc06280c10bd62c8a854c32107ea2a4453c85a9015e02d43ea89b1136e328c676834f01be177c24784ad187f139c53a49bb864230fc4dd802d0056000460a88fb192e04e24ddc90b1bb6191c1fa8eb5084a109c30183211376002452c87d51362328c7c59085a11e42124ddc603213623f44dd89d512160fd440387231bb6191c3188eb5076e1f5458a8a1b0b5242a4413874f168242ac1568b530f9a1c6c19a833701420a92855c9d5104e10942139094a1531094213832107ea19a433c8b67214f2df415983d102ba33f284dc90b1bb6191c75a8425084e0c841fa87e11f16423c1069085910a42141e84c3f987e426a84cc425084e426261fc3210cea39b48538c3f143139b6021803f1cda2962853cddb0c8e0fd44038eb50c06427a852c4ad0bb1428e3f08f8b214308345bb509f8cea242c21284270642422c7d08b7d1f160acc47983d11892059c84ec5a3018e17aa84dcddb0c8e3ad421284271646281452290998faa26c46518f8b16fa2d9c33c8fa0a12f129c2ec509596fa2214849cb67131a42463ab8728a11f0c847c5834f10ce030c45c81669f4327544b988bf1f422d9a846cbe9201d422e4ea8973117222cc44188bd0cf23e8663181e10d4d245e301832101d20fd41db8f0b1f4228845308a99159a190c6ed89c71382272c7288c3b0ac2377c8438383164e165c6aa8d4d172a22ec23b80ed085a0f341e581f910be22dc0b38677035e1a8a216c42d038223160d986a2885b35340768b950b2e0c8421682e307a2059c45b88b3114222f408b81e10bda3dd4354442d885a245c46280972113078473250878c86376c4e38c9311ee394454c8a6114420c841fa83b71e161f543f08f9b1f160d3c5a7820b041a039459385971aaa22ec24784770d7a215c3808d1d20f7125c5844fa181d20edc7858fa120f54216475828ea1070c844e389c111ee22ec2b083cd079607e41478069041e059c0728352a1030c841fa8883111222e48408ddb100e192c3268d1d0cfb3e2c159867d11e5420619089c7138223dc2b0907d079941ee3218ddb1382308c41586790cf620a41fa83210ac20f2c17283cd138e23dc7288603126a2e5483d8a691462220c5b388b902ce03b41a985bd03de419a83dce51105619e433d882905ca018c47b832120f541fe0768352a0f72e543018a4514fa220c5b388b920f5232633c867b0c86376c4e388f71ca2180c19083f5204e29a4518888916ce23241dc8b9502ce01a4076835303de0842813c603204d41f61908f9b069e03940b350278c86376c4e388f71ca20c841fa8935204e0e1452c8a9116ce0ee45ca907b82ce03b483cc3530b7a41de1069066972b16745ca50278c86376c4e38e51126a272c6ef89c11846324c47b832107ea1f543f08f9b1f160d3c52c8a91041a039408a4fa1876e03a47858fa1204d41d63f487010bf932263438c889fd315742f34c798d0e31e446d4fa1884a109c1fa86431bb6271c4e489c11396394447b8c3b1c36308c6ef8fa11fd228c453487cf0786222447f838d01d6353455f4fe9873627c4190834f01d63fa454e4fa1a0ea0e0c1c086431bb6272c6ef89c91c36271c7288423126a41dc14687010df61ba45518aaf155616143a88fa0a0ef27044e58ddf1392386c4e38c3b1ca20c847f4cfe90cea165c2f5869f0bce224401f8f749fd3108c609828d0bf23fa457d86fb104a2c842c28fa18f363e8435450758c86376c4e58ddf1382308c4e38c3b11ee3944212842706420fd460a87e11f363e2c1a7820d01ca41d433a85970bd63e5401f8114a0eb291453e8114a04f409c56490738c8641c66cf8ddaa0df0a3c1e85027884a109c21187fd076e190c6ed89c11396308c6ef886d07020e141c18a591522)) (q (ReplayFast.packedGroup 6 0x274c47b8909182a1f841e683cb1a3a083484788e321bf024414750dd8cea28143f6872921971f5452c4fa58c060c841fa8a0114f229048008fa507062c2c33a806313aa274c47b8c3b18a624246ed8eb5100e0f3432390cb21b3347443388811166226c86bd09d01de059c1a981b7041a17bc2f5847b10bd410675a89c7138223dc2b090409f4b290453c8a010c060c841fa8fa521a622d441589d513a622ac47b8c531212376c1e6839b0c8e423c3f381b7035e04ec380804f15f1434e75a88a71d5d22d633c867b06420fd439489c7138223dc2b08c23069e0f341e5882901c222d2394c6790cf60c841fa8ddb100e191c33e8b7d110a2d9c4c68729105227544e988f71212423c1e647298eb21ca233ec3210cf93e9653c8a0106420fd4585867500c627544e988f71876314c7c5834f1bb63ad486786471f4a03ba800ca791402180c58a83850faa1fb619083f5136226bc6298ca31212308c6ed8eb5079a20ac323867b211d049e48b8603076e03a47858427084a1fb455e900115920e6c14687e91f4e17cc54e8abf157619d409390d30c923ad40ef90d59396377c35150d3946229a48698097132a2d9c33a89f106420fd486c89c7139227044e588f71876386c6118ddf104e3fcc5be90d721ba0d4c15a8d3721a9437609481330bde1a9c25f85850ebd3fce3238ff2a1a719d425d857b21a6209c4ea8e431876139409785ee824f19d45188a6906420fd40938883012e2d9c45c88eb21ba3abc47b8e40a1bb0c841fa90d9138e270447b85610fc20d3c070816707a2436e0f782af051d43664f88a6907ea376c403864721ae2df2093c675097615ec869882713aa23dc7218c3b069e139409385eea1af1c9c86ac6fb158d434e3ab875b21a32b1c3778ac2a003180c09b8381070e10942138e659b3e2af46558a3113e229a419083f51bb63ad4403864721a2209c4ea89d911ee30ec6ef8abf113e225c5be82bd2001227e44f88bf16ce078473250d18e463ad454e8cab146227cc4f88a6b14d21d3c5628abf21822df41568727158e1c6438d85131452020c35d81e702021b9c37e8ac300b62aec43ec87d1cdd430644f8fa116ce30ec849c55d019717bc2f380cb022d32ae33a8abe826f28c44f88a69084a109c1fa8cab0faa26c44d789b918a6328c4848c23192e376c75a88070fc2191c15e813716fa22148498826995728c44f88a691955425619a833714c532ae1fa87d5136226bc4dc8c531946308c6ef8ddb1d6a201c3f08647057a43323f6c917076e03a47858cab21821fb41c18381197b429c212842708460c841fa87fd076e304c3f385f70be642f453289ed154619d465e89c71382272c47b8c3b1846377c2a986470c924334861820f112e40061a990cf01dd32f633a89ed14ca109421383f51bb63ad4403864720022df484a8cbd2185400639390008fdb32ac1c18381161619d453c8a01214e1094213842306420fd43fe83b70fda271c4e089cb11ee30ec6118ddf104e154c3238649219a083c1a990cf01de225444e8889022e15742f750cf8182168c2f550cd96fa42c45b347ed8cea29e450090a7084a109c1fa8ddb1d6a201c323872321962df444f88bf1f422d9c0f08c3b0fda27646ef8e658d4e39942a785a3022e17ba3f6c7ed104d432e3938b1321931bec14650c78dbe1c6c177831904920a92860c0e9076e3c2c48b8cab070a2c541c18ab118da2a4452c8a1907021094213842306420fd43fe908b11ee390c61d90b31382272c6118ddf0aa618c43238649218142ce1db8f0b07020e141c18b15211630ec72188f718da1094213832107ea376c75a86310c8e431c4b8896f1212308c8598826a18f0e0c1c28ab11522296450c8b15218343042fa8b05218642ae44b8b7d215643161078352a18722fc5b381e10af61a9a860c385162a16a45488a59143242bc85280df0bb22c141a9848f041e096c5be84e70af62d9a859c3b71e160fd440387231bb618c458a8ab106421d3c5a090b30bea1c6c38c805b051228a428c83d10d7e05742ea8cfd0d2e07540f28150a1672c542d48a93143642bc5a9810101ee176438d89ad095e0a64041508b956231b42d48a9114b22a4c50c8425084e108c301832107ea0edc48589c713aa39047d08ddb100e209c84586310c8e1c8c3a78b7d16820acc1e8815d02ce2d4c67e862d017e1c6c2b689ad04060a7c1be811d003932ae65584b49f7728f4741c39b19a132ae2118cab016202bc0598a7907363e9c5328a7d0cea3e544b988ab000a04ec74182669957108c3018fbb115600146559091007e00f4020813b0736076c235830304cd42461fa832111ee0d3c75787e1041a3e2c60a8425084e42444e089cb0ac2308c6ef9085084a109c19083f50c8e42ca848c3f5064223dc7578f8b0fc2305421284271bb6201c323908f1a3a2214444898d0cf243041e8890f13b6424441350c191ee305475786471a3a238c84fc20d051d32ae47b83f506420d3c3018cab1396377c853909f0c92062c3518675161642fe60990bd8bee2a9a84fccab1396377c4e08c230ac223dc7c58321182a1094213909f216319e41e18c630c8e3da4353509f87ea23dc3f0820d06420d3c7c590b099570fd447b87e1041a0c841a78f8b182a10942138ddb1d6a191c8478d1d16fa219c47188bf1136078407780071112) (ReplayFast.packedGroup 6 0xc842cc88bb0c0e182c2ac847f02be24fe2dd86a30d3e14a449f4b8994922a047aa8552922f190c6e14523884a109c1908b15165e3d4452c8a910b3219bc6ed89c71382272c45d891b1846377c303860b104e156423f815f10d2220c4a088c30a0a078429186a4822b049c19080e907ea0edc785811514d227c45188ac10c6e19bc87f8ddb084e10944e389c1139623dc61d8c931236308c6ef87e1069e209c3ea8ac9122e2af47d38a9d0d462afc0928f5a922f166407288bb0c0e07c448b4115824e0edc0748f0b022a43fc5c489c1184642460318b1a971343fc33e4115822a0edc213842522021f3c84888f911fa33b44e689df1bb63ad42998637141229245408fa707362aa43f48b891636013c1348b7d21e9424608a9101084a109c19083f5182a1f847c5834f041a424431b866f1bb6271c4e089cb1876246c6118ddf214e434c070866f1f2a1a8c8818125008642ea853cddb1396377c4e08c230b6a429c7afcf9507861a8c444818b1ebd42465248a8113763e9c8488aa8a2031094213842306420fd43fe83b7192a18dc6ed89c71382272c47b8c931236308c6ef8c150fc23e2c1a7820d0faa29645489101220b434c07091038cde0f0c34f8b6716fa216c29185a50c0d44065488a590cde2ac4840c3990aa532565978db3150228245f48c952135045619083f5022a43fc5048a4915022c343218ddb1382158461183cb105220ac64882e50cf6420287fc6370cde43de6ed8c85105524ce3218ddb138e27046498c230faa24cc4154115a086045458686370cde376c4e08c23104e0a3437486fb21d32c3c3a88b12822b0c841fa86431bb6271c4e089cb11ee246c6118ddf182a1f847cd8f8b069e083407281150cde166441386071176156423f90e9002714144a0806f144a004a874c5230d3d045607286431bb6272c6ef89c11846271c7288425084e29245408114a08721b45868b151c3b18dc87e49178ab211fc5b44127922e049c5668b191c3a40d61c2838321d22d3a70ec917024e2c642d48acd15322884301832101d20fd41db8f0b21ee410487d8b4f206a23e447988fb11fa33b42b08c97139a0f341e58ddb100e0acc32388671172031c7d38ab51c3a17cc584804f027604e40ee9042818f06dc0638166a06b2c6487d8b4f076e3c2c8208a9914420c841fa87e11f160d3c10690df138e27047218561079a0f2c87f903521b943fe58c90e99f4e2ad286fc3f506420d3c06f83b71e16410454c8a611442376c31886470bb6177c59385f70be6123c55a8b0901c2013c85185a1096e43a47c5888511d61f841068321079a0f2c86f908ea1f72fa487d90fd9b66376a87dc3f506420d3c06f8f8b16320edc7859041153228843188647192a177c440890b095a22641e687d51612423c06189b9036e06bc0778c97009e04ea87bc917024e2c642d48acd0c060c8407483f5076e3c2c8688b4f21ee271c4e088f71c8615843f0834f1f4e2ad481a90d3064223dc56687e1041a3e2c54c8a2121ce22141e888eb20d140d606f820b163240d459385f31612013c2bf900721f3123c273500789ca12fc8038b3ca06b177424784ad206a2c2287bcb19159a16a48688b4f0c060fd41db8f0b1bb63ad440386470e4643ac47c88fb18d233b464b90f7055a1c9c5a586fb0d76089c10087cca1ef2c6454c8a6114422df47d38ab51c3a2c9c2f98b09009e43c487a82e705ba099a87acb6721e715ec25d84e4a1e306f40d9813aa1df15ec25d84dea1db07043398b669c3b18c42ed85d9214a037c2478b09009e3872875c6311532298451083210fc23e2c1a7820d110a037c47585db0bbe2c9c2fb85f3091e2ad458480e1009e428c2d084b720d2439c1e890e99216390c61d84df0d32179a873c1b9211d43466d983b71e16376c75a86310c8e2fa41fa8b19064232544858a9914c228841db8f0b0fc23e2c1a7820d1102221406f889911d6177c24784ad0faa2c244d889b719da434407790a3009e138c23e847b12bd434606183d120d30b8c14748d983120f32134c20f1f160ae446c826891d32fa41a74127922e180c19080e907ea0edc785812711d22af453489f120d20e04655882b13aa274c4ec8c3b1926314c4848ddf1bb63ad440383cd0796191c159886711721f44564828d0fd217cc55f8abb213a059c0db81af0bde1a9c25f858521a1439600e897ca0d327c4534832107ea4104655882b13aa274c47b8c5312121f841a78ddb079a0f2c15781ef0186191c442886711d622e486f81669f4b0c844d889af1946242461187e1079620a415e906891d30c841fa83b71e163e944748385070642fc41589d513a6276447b8c3b1212377c1e683cb18a6180c19083f5076e3c2c6ed8eb5100e191c15990d7214e304c86cc5f7217a3e544f690d8a1af180c50c8a591522220443388991172435c59150e386a6030c07750e1803a26b285fc675217e31b2474c60306420fd482088e90cfb410419083f51bb6201c323867d0e5220ac4ea89d313b223dc4848ddf182a1f841e683cb041a3e5486ec88521b91ca633a8a0514fa19d48208a450e51410619083f52081437684788eb21bd42a6301832107ea42a4474c9c7138223dc2b08c230fc23e2c1a783cd079620a4415820d01860b9433d88e8a153180c19083f51bb6201c31886470cfa42a486e882b13aa))) (q (q (ReplayFast.packedGroup 6 0x2c2a690c32107e6348280dc38301d6416c80d8603070603ac82d886318d9420614487350e35218e07583830cf219ec3fc83211bd2038c4d8808d1946218c1a8505b816a02c405786a9027a22ac4b9501b8cf619e421280e318d9379612a86d281c703ac1c183211bd215344d889b9185a328c64b8c1706a20834071803f007a04e2032c7f901d201945658a6914d627cc5188abd195620ac4138427084a1d3c4288ac70eae2b1444488bd1bca2afc7288c3b0b2e2e5412f85ea927f26dc5dc86d280cb1fe407480651056209c21384250e9e24fc58b8a7b140629e45208b15070a21445898b110eae1f4c4448c93117a379249fd01b152224fc7ca501b8ff2209c3a7882b084a109c4ed8b4d14362a4c52c8851168e1d5c5a08889117a37947288c3b172a097c7fcd04916453796190890b12e61a8c0f0818107e6060c5b983d105121c6a4edc7f91056109421383850a9a12547e189b11372328c6ef8c17181a1a8c34f8a5d03c2214445f8a550b062df2032c675161603a403289db016a02c45488bc98d5224fe65a8fc280cb019449f80b5016237924edc6750c062c8c2a9ca05148a07ce1c287f920b607ca032c93f0aa6019249fcc931f8631b22a9c675164612561c287d517763e6a032c9730cea1fe424a806500da2c8c5228385213115361c2908c892b109433a86790cf62c945028a45022b214444481151641070e7a48ff8822b3d2445e8ff881e32acc4288aae81d30edc0748f0b022a2b8c24a8ad301e22b5c31b81c3127e27646ef901a83872adc56f8cc715be2b5c33786370ffa0edc4158427084a070c4e389cb1926377c6b3882b084629b451a9081153d070e56b866f105610942138adf0c6e29b451a89f5076e277c40482bf07f2070c1c487d3196a40720e1cadf14da28d44fa854c81e3045407483b71e162b8c24a8ad3156e2f242a989d513a6275c4ec89db1156390c61d8c531c36377c80d86470c922e24078413587ee201c15983ca81e32b4c5368a3513ea3e9c54f839b0fce1fa42f98ad515a2013c87990f516fa220444c90f7220e2d9c08981dd038604d484e80f0a20f1bec56e858522031d647e450f7884e10945b350f587ee201c39390f4a0372e24146839b0fd217cc80d50f58df62b72863c6a30d3e07842968f668aa7045407483b71e162b8c2a98bc8a17f318c2ae84e48aa72e242a94bc9822a2f2485dc9d5192632f63e88ade9793045456f80e9076e3c2c571849515a629b451a89f5156e32f41c487d5136226dc4d789b91926314c6348c491bbe2e2441588271c82109c212874f203a18c43238bc916ce2df41fb88070e461c9c15c82bd15b62b747a0871b15a228a437e86ba97932b8c78588270e9e20ac21187fd0a9632b446d855d0eae076c56c8adb15ba2f241f788070e461c6c1628421033633f434b80a503aa39dc1524bc994de27dc23483150632421c56a85ef021e39dc152871b17923b0428d816d013e03ec0d5501d905610942138809100a1a7c1e183f70a5a2dfa65ecadf1b3e32f27adc5f5214932f654f8adf092a2b4c5368a3514de27d44fb8cbd0c8e19245c4882b104e109c212874f07322b548608b7d055a0fdc40387230e4e2b6c56e871b14521afc35d8f3b095a1b9c0f3810100b62b4443ec87d15b132f656f8a6d146a27d4404880507ee0fe45c4882b084e10942a6cd930a9924fe56b866f0aa73d6c4134495892a2b7c2a9893f13b1154e24a8adf0aa6272c49fcddf0c8632f22a9c49515be24fc2a94495892a2adc1c4901d198e154a853c5350b1d40766cf8425084e190c5368a3513ea202440283f707f233bc4b989d50a993d6e14686fb0dd23d6224acab7092a2b7c7ad8b89105627646ef86432039421e537801b003e00744d25035836207827adc643127e272c6ef8cbda03a2e2633a8ad4927f0e6c21284270846190c5368a3513ea0edc404880507de0fdc1fc872308ce11940ed893f16fa2d9c33c86a312de308c41388db0e9e1d5c56c8adb15ba1bbc863493f8e4a432456e44958c861f544d889b7135e26e46168c531772308c6ef8809100a0f0c1f783f707f212542a9c06315a915361e18889219a22f42968ff8892b1c8c3218a6d146a27d41db8423084e10945b38b7d092a1c94296853115ba2b6c34f86a90b7620940ed87c30b3a419c23481eb06320c54152871b0ec62b64093cff70d9d04560748127022a2b342a68b19206a3cfc6ed89cb1bbe271c64987d5169e3d5414687010df62c246c78b4a8a9b3cfc6ed89cb1bbe270448d89c71ca22ccc19083b71e16421c2cc838311763d5423fc6070c16057c0b0847f0d3e153449f4115824e0edc0748f0b0ffa04545c48a6914622b0431b866f21fe376c2118427084a271c4e089cb1ca230ec6118ddf197a2af42a98ac91f4e2a743518abf025a3d6a2a9cac10cde28c45348381070e154a65ec66f0702166468885529713045409380e9070a0e0c5c48cbc9b87314c6ed4cbd876e3c2c87f8b2f214e3d5448b90f6971304541c18381024e0edc0748f0b1712370c2da8cbca14f3e9c5544dc3822a0e041c2838301d2049c5c490bf084a109c21183b71e161ff47a88a591522376c4e089cb1846377c2a94b89884a109c21183b71e161ff448b8ddb138e27044e5891b1846377c5c4866f104e370c53c8a410aa5370e3378e51084e) (ReplayFast.packedGroup 6 0x664068810681e30e1407881f30fa903c61c2901b01e21f4c4d889b91946377c60b900f10c71fe4413875710561094213886281e30e143fc882b084a109c4138321076e1abc0788e6d0faa15344d889b71372324c6518ced1bbe305c4ed85f51792351484c8fa1186a15fc45e869f111214bc2ae84dc9a8b1fe44158425084e0c841f989511ebe0d3a61acb7d03c215fc353486390c6220c4a888c32215045603286690cde04545a68b2f14362a4c2d486530c4e2d04289823692cf310c40e4115a05219d408a8abe82331e543cd82b90611045608a83870faa26c44dc8c97136e31a403287f90a9a04644148f55070e242433487f90642194c67e815d07a60f341f7881d12ce02c4057813d069241aa4b3c2e50cd2194c2d4862719fa264433a86790cf6291453f8b6711ca2c7c147851b16e607ac0b889be8aa7214452a41198a9a0e1c3ea89b1194634844db8e1b0cea19ec33785b501d204647aa83871a42305c61a4119870e1f544dc8c97016201840578553027a04ec32780e112ce227408c4c358ca616a44c888250cea19e45228a7f21ee21445be8b210a42160c6218d290f293036021803d1f3e28f25e4c8511605276e2d48653132217642ed8cfd0c4e037c0cc80d102fa120c29b834f014e02641f7851f16e6207208ac67500ca2c9408a80e91eaa19d46558a7d0cea29141c28fc31362328c4a88c17136e386c484854d0cd218c467e815d0d3219d433c867b0b6a1fe419089db10520f4c1728b67112e2394147800d041a03bc1a849dba0da1aba4a8c3211d5904560748f550cea2c942a986690ca633f40ae81148aa702d40588bc914d1045633a8abf0cea29141c28fc31362328c60b89b91bbe24242a686750cf219ec3fc83210aa620a41e683d307e60b9408a46af90a22c822a9c6750cf219ec3fc842521ee220c46188e50642214459081c307e61f84157d09f07a1023e00686ae80cb1fe419080e900ca038c4158827084e10940478acb14d228c45608ac9157a16643198851158e1d5c87b893b1a1a154a047c7f9105610942138827055e0e0c0478b17140229e45208b15161a37a4428854d136226e45898ca31bbe1d5c69090f716fa3d2431a869e811f1fe44158951186a2cbc3228641011d0abe3fc882b104e0abc58b8a0114f2290458a8b0d070a214458987570fa643dc4d889b91946377c80789db0c7240324edca4114f22804431c7f91056109421388270eae220c461832122163d7c1f9834e855f1fe441582af0c6619143208a0914922a0459783851f86324c84c42af8ff220ac2128427104e0c841578b4d165e29645488851168e1d5c87b893b0aa716647ae897312e2394445d895d0b76181c23b8d44855f3f0c4ed81f39372377c7ca40e38cde19ec33c8a0914922a045608b31161a2cbc431854d1f8612540f989b9084a43dc6ef88832022230c42881e1165a3d2435440658ff20c84074860300ca154c4158827084e10940718acb14d227c45188ac9157a19144288ac70eae2d9c1dc9011181a0e1c6f48bbb055d30363fc882714d220ac212842714621d5c44188c303c22afc2cb87d1110f1fe441387511056109c4d889af1372257c62490f4855f0fc419087d50fc241f44d882af12120f42071c7f91056109421388270c6230341c180e3162e29ec5018a0114f2290458a8de90a9a21444d88b131622328c3ab8d2116ce2df429082379886336a071c3830ff220ac2128427104e180c19086450c82023c5a68a1914b22a444288b470eae1d445a08b671bc60ee4808850707e2083c1838f8b11f223cc634856101c60f440b3800d046d038e3a79080811f03ac1c187f91056109421383211bd215344d889b9185a328c6ef8c1706a23e5410680e3110a023c46d8d27110d30363fc882b084a109c4138321181a2c5c5008a7914822c541c2885116261d5c3e98883136226e44618ca31bbe403c8858ead87e63ab2885c1e11e921a9a606c7f9104e1d3c4158425084e180c1908645181a2d3450c8a59152221445a3875716822d9c44183b92022230c1f8820f03c22c8c2cb910906a603940b3825f0bd62554484908107a144263fc88270ea220ac21388f311f6312444890f59bbe179c353847d0b0a0f1a606c7f91056109421383850a9a3f0c4d889b91946377c60b8f95181a406e7368a448aa719d455f86750aa6406c585506d904a43dc3ca853316f9406e1c1869b01d6406c0578a91027a32647e1501b8cea180c4318b228aa719d45858675164629f433a86790c060e142a68fc31362328c60b90110aa6291487b48638cf219ec071842510c507ce1c28fc31362328c60b81f280cb180c3fc832101d2019480d882b084e10948368acb14d227c45188ac9157a0e1c6f480eb10a226c44dc8ac71946377c7cd834f0d3e0fc47a4506d8ff220ac2128427070630d458b8a0114f2290458a8de90a9a21444d889b91626328c6ef8d211fb130d61c187f9105610942138827064203ac82d90f5169a286452c8851168e1d5c87b83b920da0fc41078f8b186a23cc2ce90670ac20a2c1e8806902cd41b652c8a19070603ac82d81231e9625cc72888f720da441e1068350a1eb0e0c075905b0ff237a407189b91bbe0f0a80dc32120362b2c5648abd070e37a407589b1185a328c2e18351091e082c562908d8e6a1afa80dc6752036)) (q (ReplayFast.packedGroup 6 0x324c08a8acb1f862d3208ac0e900ca331c5648851168e045455886530b5227646ef89d71c3627546c683b7164608dc59c875112d63d6c5828585097e1e6c12986d292d72ac45488a59143216a430185b51eb62c142c284bf13aa23dc7c589d91bbe275c70d8c3b110e359435381b10bdd08de5488a191592180c2da8b47046e3d7458285851b1e1e6c3ca83070a663cbc4b54f5d8b52194c4b24f2f8b0a363c0c786a692cb17d44b24d65a09e431c4b3c53312d5221e4ec8ddf13aa23dc19083f312a235941a742378b52194c4c8874f110e2d0208ac0e900ca331c4ec8ddf13ae386c4ea88f713a621445a38ac90b52194c4c886031212045459c8751046d045656485a90ca626443018909076e045411bcb4707063e2c6908123152229645498a190b6a1fe41908f2f12cd045654985a90ca6264411b811492cf259c8278723103a0fbc62183cd0a42423a08ac11516813cbe5a381231522286404881dd1e961a9c2c1896a846f16a432989910e9e08dc5a0496795222a4c50c85b5084a3d2c4b585211886243e40e85538e6a2d02295c9d519263f0a08ac6530b52189c2a985130e22259a078c15f0c15019603285b50ff203a41db8115104e1d3c0788ac9169a286450d8a9314b22a444288b470ea22d0459c852b110e2cbc591859f121e18424edc249135925963e685d9066e0cd424f89ac8c231fe44158427084a209c3ab8883118607842cf90f71276225c19089db221201b41f8820f06a603bc0078163219e14144aa895d0c21243e19081810c720fcc0af8b730c161c6c4b28289121e0f424edc59f084e109444188c321ee1fe48858b7d12e625c431a8c3b12ba182c2f5816304bd221e2d486530aa61f3419b83351eba296a295c3b70ff2209c0748851168e1d4459c8b4114362b243a7852b0aa62cbc1c18b4715220c84591859f13b6221c10783071f1623e4479910918d2312485c85ea93b70c840ef91091a41221e591859f02461fe44158a591522209c5a3875721ee1d4450c8425084e3d245be86351e9625cc4b88e43187622ec4ae85e70c0e11f41e385252065154e2d486530f9a189c19b83350a36296a295c68f046f16a43e68337066a3c6c52d40f1822a01942da80f114ba2a5450e8acb046e2c942a98385152a29743fc882b084a109c41387d50a9a26c44d789b9194631246ef8d45202e078445e889d2126222211bc0f1159603a442a811500ca16d411b852b1662276c592452b95960e146f489b1194634842da89b91bbe153430189b719da1fe450e8a9514ba20ac2128427104e0c842958a97143e1d3c5a185a90f9a0cdc19a8a5b0a36189c32a8f30846f08dc34746af809e138a11bc0f102461fe408a8827046e0192295cb3b11b643dc4418b4316fa230c3969037207e1afa11bc74f168616a450f8a4b0f9a0cdc19a89b50a363cbc0f9862c81e31fe408a88270e9e20ac212842700ca0c8407483b701e229a45188851158e1d5c562888311861abc11b852b157e2b043e8859f0ff220ac21389b1110e25740f081830c72182a7aecf2d0a361a5c765c1d10c591abe07487f910a22b1c5628827146227c4534874f0b6a0c841db8de9136226bc62482370a562b04765859512be2afc50586ae9d9728c44f88a690f9a0cdc19a897d08de1abc55f486386e61b92357c9b91bbe26bc62489b719da1fe441588270eae43dc48f8751084e167c44385e70bd63b2c1e3812b0d3a3dca295c5a90ca6189c67e87cd0a36036419a897c846f1a3c2d486530f9a0cdc19a8b5312f903c6032811501d203c411b88630a5515fe7a4902e8a5703a4032811501e208dc2954553870a1fe44158425084e3f0c4d889b91926328c6ef8d45213218d435183c31bdd14ae3fc882b0aa60e1421284271f8626c44d789b91926328c6248ddf182e35147ca90990afe220c46181e10d4e14ac351457f904e157465681e1117a227406586ae846f08dc2a9857f0d1d3ab602790be9cdb40cc297869e9b93092c372457f8ca637a44dc8ddf135e31244d88ca3070a1fe4415882706421abc2bf855d195a17bc0928dc89793336c59f457f8ca616a46f489b91bbe3e541c289b11946348460b89b719da153409190f716fa39b45e486010afe176424790329cdb194c2d483851bd226c46518321095a177c06f8dc9869e0fbc66d8851167d08de1c28de91362328c60b89b91bbe325c4d78c49136e33b470d854d0ff2209c41587570d1e406c7ca8ca31a42109421390f71e922df434f85330f3a3e546518d2121ee2df429085a90ca626443fc83211b92310c7568e6d01be08da736cca306a2083412c8e6d02713ab666d8b1e9cdb044442d85a112be282e23e85e6846f3e5487b8b7d0a4216a432989911d5a177a078c3850ff2045403285b5064203a4078823710c61abc50587d50b3e26c44af8ca312ba3e72431c38520361f4c4d889b91946377c60b900f1f2a218a11bc0e9046e282c2da89db0d5d2a0e12283769417214459649db9bd226c44ae8ca30ff20c842cf8f9d12bd08de1c28de91362328c6908c171372377c2a687f9104e20ac3ab901b1f2a10942138f4921ee1a7c5be86310c6a14845058a83046e2caa078c38506420edc2d4865319fa03c46f489b1194639b44ed4ead891e3e5421284271e9240cc2568a77046e2c02736c12303e6177c256860083e7) (ReplayFast.packedGroup 6 0x109421385b51a423d24291904f12ce1a7a3f6ccd1160d148e54a8a5d084a109c7a487570ea243dc59d8b7d147e39b4583447f8be64292071c7f9076e038c33a884f1649038e2d488270e9e038c328844f0caa194c50f808316861f345158337066a146c4da40e3904e1d3c2d4884f16861f3419b833516a626d2032cecb0c4d00163fc800500ca2b24071838308fe2c543f68b2f0a4643fa3f6c6431bb6272c6ef89c1184615844e388f71ca20fd43fc83210fda20ac41483cd0796324433d82e5204d1fb65488a5914321fe41908427084a31b47af83c306a616f483b90f688ff0194564800501c60e0c1fa8c6d08fe3d446ed89c71382272c47b856118461fb2436c72d0d7111fe0328ac9000a038c1c18c6d0b6a0fd43fc832108fe27544e988f71876314c4848ddb1d6a191c436813521ae0f32436c065000a2b24071847f13a6314c2da90b288ff0194564800501c60e0c63683f508fe376c4e389c1139623dc2b087ed9bbe1fe44158425084e2a4452c83211ebe0f0c351835321ee2224106820f11ca22f40f0818320dd11fe03280051592038c1c183811646192432387f918da20ac2128427104e16d45488a5914320fd4190908b218223dc61d90aa81c72b241fa87f90642038c23f8b151266190c6ed89c10ac2308c1e683cb10521fb441540e39522296450c8ac907ea1fe419080e3165e3d4433790ff1bb6109c21289c71382272c47b891b1846377c5ee834f1f1608348828f5e826f216c87b4065800a01941c2813720e62af23f6c2e5119104de0328385000a04dc560863720e104de663838519560e1c1c087f91056109421385b51cc90196620800500ca04dc70e8ac0826f28c44f88a690ff2180c09b882b192219ec3ea87f920820fd44d88c531bb6201c3238fa480cb001425a87f900ca11fc87f9001161912d632190fc88ff1fe4821886d0969019600287f900ca19bc0718c950faa282454087ec81c716d43fc84b5208216d43fc84b5215101962da87f9105612d470e8c94800b01940748005198e2b245a680e307020e0c4288c6d168e2c5444389d91bbe274c4ae89d51ca21fe41908965165e1664319847f12bd259659c8a591526286c50c89d518762c8c2cb85e7097e2d045828d7d0e6a18c466d8c430956144c487c6bf14521c7a443cb1513b2377c4e9895d0ff2221c59785990c66181c6c78503160a2d0439a871f0dd6227651486ba910f1b0c3018b23162a275472888870c8a03b46a6488795622c545488a5914322b244ec8ddf13a624244ea8c3b11ee0c8459185970bce41244af847d021e154c44383b9018e22741f8820f07a20d4c1458b98913b40444b5455389b2161402d85fb081a1a9a071c00501d201946638b15169a274c4ae89d51ca21fe42a980e3165e166431986070a062d0439a871f145237e435f455381d201940028cc7169a31b45648b150c0621445a3855316722c8c19087f913aa23dc7cd889d1f162a4452c8a1913b2377c4e989091876165c2f39049098625ac5a086310c82404466d8d1d21ee0fbc45980c7079922765488a59143227646ef89d511ee3944075834f06a20fbc3ec85b71a2218c448745b79a4e16dc2c1869e8aa72b2458a8851168e275447b8f9b0642154c58a8ac913aa23dc7cd8f8b152228644ec8ddf187622745828d8f0b0a404435388bf03c206c47fc489d8d861fe44ea88f71f363e2c5488a5914320c8426c8b2313aa30ec4e985970bce35f44af901108fa221e45f89271aca131a2a9ca9114b228644ea88f71ca203ac1a8820b0fb2123c2a986be8fb3170c2df86411a4d094e2d88115866e1f32002c0050cea045459142378b0a40ca08ac0050cea08dc55f400580ca275c70d89d511ee0c84074811504a62b245a68a1b15262cbc0028ab1110e2ce44288b470fb21d4415683f1041e0c1c73383530f36037c2c28b050bea327a3ecca9114b228645a689d71c36274c4ae89090ff22d1c3a8889d12be03c43ec8b410d5a1aac31886351a3a221466d8857131a1cac1f78163209e109c1e6489d8b3e2c8a3ecc9d91bbe274c4ae89d50ff2257c078860b0fb21ab4355816302c22dd4352488781d221440028ac9168e2c8c4438b2e81e318e407848878ff2274c190859f12be1b0c5588a9114b22a4c50d8a1913b2377c48489d5187617ac2f3810f08fa221c1c089db1eba259458285851fea3cbc25d86a70362078445e88bf113a222408b8425001a40aa7aec9d91bbe274c4ae863101e23d2a4edc7cb0b5a16ac4ed837a9e9718c473382ad12d5221e4ea8c3b0b3e179c2f589d91bbe23dc7c5888712d618d45be88bf124e35942638585206a1a9a6b2c9d91bbe275461d8093211125ae351869f036207842c18f66800b2cbc56480e910a2001459c83210ff2275447b83831a423e2c5a38751168e2a4452c8a1913ae386c4ea8c3b13a62c8c2cf85eb12be044408986ad0d5625ac42b83051a3a160c3cd400595922cbc2da87f90d86001204ac5b513b2377c4ea8e43009e16147fa888112423ada002cb4713aa23dc1c18f8b1a422a4452c8a1913b2377c61d800513a60c84591859f0bd6257c2f38111022611f44b58095060a3e8c106822b04c125ae5a3838302462a4452c8a1913b2377c4ea88f71e963d2431a86a71a3a0494883885684a7331c03242378a56019208ac06513aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc01e8a2d14aa1d445268951147a29142c284e50bde312449648a38ff20e6c4158425084e209c2d4885314761d5c3a888a3217a2ef44e389c1139623dc2b08ddf14fa109421383f50ff243dc4728c9f0c921a8c0c1c0690642062c0c182af06a5327e6f786a3192b18c432385db140a037c2bf8b7c977b42f43f583f51bb63ad440386470e4e28143748ffa91471fe41cd8853147620ac41387570ea22ef461d874f084a109c61a85f70fba2994555888311461b7425980ca986b1fac61a86e9150930d621284270846220c45180cb09661fac2d48d750dd22cd451990950f992ef63fc88270eae20ac212842707ea25cc4e38eb5100e1e44523cf951bde1a9a51dcb210ff22abc2fb87eb105610942138423026e2c0c12f8aaf151a28542d487f912e6271c72090c31fe6376c5be8631055a176c2ec8101095e3c1209bc5f7199d023e301806d07ea1fe4190838321a6023c4ea89d313b223dc62989091bbe2f7460a8f8b1bb619f41068647084e10947ca9084811f180c00280e910a601b409b8a45000a01b407488530c0604dc3fc8827011e1d5c1c1882b0d8e22ac47b802b14fa2432248c6e90fd5023e3fc882710560c841c183f5142a2a341cd8cd11606013c04788f71c862f741a790bf041a038487b885b12c6124480541378736334409b8043007e295450fc5ef137725646768c0c826f0e0c3fc882b104e33443a781370eae1d4436388ab11ee390c015890d016a02bc542893314e924361c18bdd041a3e2c1fa8321069e109421387f921a643dc7a48963208a191c7c3890c8d8f109421387f906420e0c86983f512e6271c7ca8ddb100e22244dd86470e4e23ec68e8c97005504de1c187f9064220ac4138cd10e9e108c1fa8a15151a2c0c02786c7143e23dc7218c3b148e2f741a78b37041608340708fc10d7a12cc24785e721de168409b4a1f951a285404746c7951a28543fc882b0846209c047825f948e1ba459b408f8ff2242c4e3909b11f223cc6348ced217e1b1a036c00501d201b44278aca80db0014074806d109e2c5c4298b49011e40a44ec8ddf13ae386c4ea8c3b143a2a5452e825f1566287c5cc8b070b0a363c801879b0d4e1914182830716fa28ec8614b9987662dd62fc8cce943f2a5452e874f0eae1d643a88b3b143e2c1c2c28d8f0d4e19146f78a3b836241245924a1f8dea1b7459289db8966259e2cb85e684bf275c70d89d511ee394450e8a9514ba0c841c180eb1a420d4410587d9091e1afc35e87230e021ba45838b3b012b16143a88794811f40a44298b49143a2a5452e87f9064220ac4138423084e10941cd874f0eae1d445b388831676230c4b38b07012a2c942cb840d12e630ec45d90490bce097c23e808e92cf2a5c50f86f50dba1b7c26584cd0492092c4da8965a08e0cdc08f837892a317e451d464f8bf21bd4308c3a10fd510362c286a71e5e0782134c5850f3502562c2804f07061fe4413875721ee025447b8e4312c6125c81940958b0a25cc4ce8d8f20220c1c134879c80db01b43278b310cde001407488531692025455985f7076618444ea89d91876377c4a8805b160e1614592859f0bd61a9c087840c92a30014036864f01d22cc404a8ab307663342308c00500da193c0748b31012a2acc1d98853169219bc50e8a9514ba16d43fc88270ea22cec5928a3f0b3e2c1c30880f11e5e246c4b7409590a62d243378a1d152a0e0c4a889d511ee34847c58e83012a2c1a4a8c853169219bc50e8a9514ba16d43fc882b104e0e6c21384250e9e1d5c3a8886921ee2cec4918a3f160e013c2c2895112c623e46768eb692c70e0c6908f8b16f925460278ff512e6390c499c4e511b312cc7e048c983ba2dfa443c5010d7213f42a080e38aca1642036c00501d201b4327888713aa274c4eb89d911ee390c70d8ddf10a6038c55983b31692242450e8a950c0616d43fc8321205224cc4648cd1160e16146c7879512ce0fcc46c49338bee40943f540e38b52180c1c18d211f1624cc5a48a1d152a16d41cd89510be62c940718b0692a31fac4a8863119a22c1c8148d8e92a317642478701046e2c1a499cb490e9e1d445a18b3b0b521f345a48a1f07360cdc19a8a3f14b62c1c28d804f0b0a40cc5de84e4910f1fe483147ed866a26d2327c005109e03a2291cd290f2d038e33a85851b1e259c3ca406d800a03a42118427084a038c4ea89d713b223dc70d8ddf0a460e041c1884f10a62d2403690290fda0e04190864f07e60d4c0c989508fdb0e0412b87ec8c9f0e044648383156617dc50e8a9514ba0c84327888691930c1c3f6c7ed0f35221e1c18ab30bee287454a8a5d07023d243cd86a50606095c0ed846307de0d4c66880df00b6056a327c5a90c0616d431888c90bb6037c2bf406d943a2a5452e86030b6a20943ab8751110e43dc59d806900da258c51f864f1b1e2c1a2bfc32107e24312291c0e9000a038c4ec8ddf13ae386c4e9890913aa390c47b884f10a60e6c5a49029152a29747c58321182a109421384230c0616d43fc8523110e24cc2bf83f3069e25460c586a50fdb16143f6457f9f160c8460a8f490afe1e6c35288bf0606076c23183ef069e1f84106904492673e2c1908c1512a223264b3904e910f2a5452e8425084e1d5c3a890f711122cec45e8a3f160e3cbc61a4523952a29747c58321182a) (ReplayFast.packedGroup 6 0x437209bc3831a0d01a642980690cea04dc2bf8b0b14fa2914337867516420c841fa8ddb138e23dc44f89c10ac2394433c8425084e1fe487b8de30772239407280ed02ce0f440e1828b20ce217c45d84770b75070e1908ddb07ea109c0768679084a220c46189c711ee227c4e58ddf0385239644f90788aff190c585413787ea0c841c1825f026e290432180eb1bb60abe453834e84bf29e432180eb20b504de3fc83210706434c33783f504be376c4e389c111ee15845ee834f1f1604da12fc7f906420e0c86988250cf2191c32186991402097c5894069855e0e6c4b187f911ca270461188271396377c50588e51396377c20687f91382308c41389c7187623dc2128427121a01a42bf8f5f0c862c4c3ab90f7112e03bc8678b0a921b23944e58ddf081a1fe44e08c23104e0c841fa89c711ee227c7218e51121a289451d806b01da0d4c12d820d177a262c1e190f69317394448f90671176262c2e04bbd8ff242fc2de906721ed28ee3fc832107ea23dc44f8425084e42c46f786a2944b2c4c5528d8f16ea2be2486c6491219258e47289cb1bbe10343fc89c11846209c4e388f71f16258c505ca41145a295432187511b1e29344a88a3c881b29e4321840c92c70fd419088f7069e227c6a287f9104e10942138f5f121b191c3218fc70eae2c4a472c425084e0fd43fc8ddb1d6a201c3238643140229e45208b130e4e3f1c43387571186209c4ec8ddf22150abe212842707ea1fe4190838321a60abc4e389c1139623dc2b0891b1846377c44f8bdd069e3e2c413820d01d6038453c8a4116261d5c87b8fc7208a18f488142af8ff20c841c190d3084a0fd46ed88070c8e190c31b8a0114f2290458987271f8e22143ab88eb104e27544e988f712122f7487382ae917f16a47aa47298eb612f471f88da84af12b42ee41838b42179a005c00500da03a40058f5510a616a43948183011e19d433c867b0cde0fd43fc8321073629f452282571bb6271c4e088f70ac2308c1e683cb10521d6404b888311d622e445f816700d20614147820d06a522fe00680c30afe0a3a12bc675217a291453e86790cf60fd43fc83210c62191c32486990bb6037c45f882913aa275c47b8e1b069e0d4c12b879a917f0fd43fc83210eb21d445b387eb117e201c4e389c1139623dc6118ddf113e15fc86648bf8e4e335c5be41838cea42f42d48423104a0e6c5908a450306376c4e48e1b117e1c8c2d48b1f0f9a0cdc19a89bf1e06293c5bd48bf8cea42f43ca8585199e2bea455c3070e4e1e5a44fc02d005e0d4a0c1c675140a1a64324864714fa209433c90f71f8e060c64a47298cf619bc42983f50ff20c841c190d3011e227c39489c7138223dc2b0834f17ba3e2c1e683cb01c208340b388b917be308c4148759051d227e1c187f90642434c1fa889f1bb6271c4e489c111ee390c70d8561182a0d3c5ee8f8b041a22ac021803d1f3e3eea455c825084a19ec33787f9193e42d4451c0b30f35227e41287f906420e0c86986750cf20fd4323869b0d3232e453e8a4504bf43dc7e3896303070c1c39388f91c361e6209bc20d2169023e33a8b20801701b41fa80050ff20c8407483b70016023c09b839b030627544e989d91876314c4848ddf1bb63ad44ef86470c6e1c9c5048a8115523474459825f079a031c2fb863719a21fac57e86e916523bf425f85ee84bf191c31b8a8114122df445f8a49084e1094885418380da002c0c18043007e292431b8a451bb6167c4e38251987617c20c1c1370ff2209c3ab882b084a109c002806d001603a4047839b07ea09444e389c1139623dc2b08ddf04be103487b88e50d46060c6f7440d816a02c4352425f84a2272c6ef8425084e18dc5408cd111062bf4461840c84a31fe41db8ddb1d6a277c32386370e4e28245408fc6826f03a4002806d0016023c42987f9155e2cb42fb83b30c6e43fc6ed8423138e1fac590813704be2c0a047c85307ea1fe4190838321a6023c12889d513a623dc61d8c53069e30546ed80e10c8e18dc5248a811dfa428c2d08a0b117509463fc882b104e1d5c1288a491f7618dc33ecd8f1b56376a128c425084e1fe4190838321a6094445588f700563e2c64f867d0c6e1b1e6ed8dab0d3d19f6540890c84a3271c36386371bb5023e3fc83210706434c1fa8a55142a2a34596863721fe376c2138425138e27044e588f71236308c6ef834f17ba3e2c070820d2205002e00280e910a616d403683f50ff216a404788a313aa274c4eb89d911ee390c61d8d8d18a6242470d8ddf1bb63ad440386310c8e28ec393839b04a2010c4ee8a25001600f451688810bee42944908a3d0936161427042518ff20fd440387270e46376c32386311d6a16a430185b50642227c33e83cd079643642ed80df06a600bc1288257041a2ef43a886d30d9e1e6c35580b50afa161444083bf10be42742624bbd8b5218c42ed80df06a6083401787eb177a32c43cd4bbd85121d3c3ac828f11d6221438d8a88913f1fe41fa88070e4e16a46ed86310c8e3ad41908427084a227c85e8a050bb6327c06f834f06a6095c3cd87570ea22ef244fc425084e16a41fa8321113e176c06f834f06a600bc12b8c9f0f361d5c3a88c34993f02d47a4489f8bee3e5444f89ed16f928ee50a8a8d155e17dc2ed80df0afe4162451c8530ff2209c1cd88a30086)) (q (ReplayFast.packedGroup 6 0x298451083210c86376c36389c7139227044e58e511876386c2b08ddf0d5206d47aa8b270c06165c3398d4d117603b42168def05ca3f2212dc85316960e041c18ab50bee1fac3748b3d16ea2c242c283f5064215346ed86c7138e22fc72188a7164e037c25f835304b613922a6c6311e7e16a42ec84a7046f40843e6413b959a12545a783f5076e3c2c2a688f911e623ec47e8ced0ac2325c6ef89cd1bb63ad440386310c862c6479f85a908fe2c243918a9b144604ec55a85f70fb2176407b8101091e129c25789ab0106086c35d86fb0dd22d2c59e858509ba12fc593413b87ea0c8459386310c862c6479f85a908fe2c24566804f024608dc429869b169604ec2f28f18846f3cfc3218b190b521c8c3238631076e3c2c54c8a2110a62d2c3938867110a230c4758237156a17dc3ec85d9214a03dc2538b09135616140f586a703c202440d9828f079508de40887dd046e1ae2408c2370bb115365668495169e153458c86431bb6271c1fa8acd17ba082c1db8f0b20a23944190834f01ca3e6c54c8a61144216ec45d848f08ee1af4851870120f515364088acd092a2d3c5ee820b0a9a016c45f8495169e2f7410583f506420d3c06f854d1612214c5a58585114e17dc5938ab50cd6013c45a8ddb138e390c11b9006916b0c8475783f5069e037c1db8f0b0c62191c2ef8237125e314c87590de914f1f642ee8ddb138e272c7218ddf046e1aa455a81db0766056a408c8111599227e86a8dda902312545a78853169612545a78bdd04160fd4190834f01be153458485851532298451086c70c623cfc32386490fb216a42fb8b270bbe2ad411b80e1125a428c62484b68fb318c48568f3e8a9b1c0425686bc892b0e1487e8385096a2c6479f86370b52434487d41f9800a03a45a8884f03f1103625f84dc87931a7c0da86a883f300145a880e910a200145a8840d03f22b345a78fc3135e26dc6768e1b136224246518c2d163212542a68a9b153229845108a23064203a45a583c90c62203c3ec87bf1ef216ec5a28907091e40e4514871b0e9e16dc442898d0e56413c33b8b268fb32d2c54c8a21168a414444885bb08ee123c35f8a290e361d3c2db8881110a24844c684990e5634e22dbc5830a621e5223ec20b1c050f265668b4b0cd212542a68b5115362a645308a2114460c8423e8f79168a1cd466d83ef1886148428988850e3e1c64315898d05121d3c0ae872b07920704827447d959a12548098b45070a2a6c54c8a611442288c1908cdb07de310c1a6834f0a42082c0728d2721461afc448847d091e12ac2dd9065161107e600280e910a207e22a9c5990b7507e65a58acd169e2c647e189af136230b465189b91bbe07e455a8c49092a15341c28a9b153228845118321164e4124087896b0c622d1439a8cdb07de310c22d834d0aa6082c58484ab0d7d07e624a838515322984510832101d604dc1a883ef0fb221445a585b703f23432206c00516a203a4428840c896f12dc0c1440d800a2d444088005169e2b342068f54902300145a78b5110220014566838516961f4c4d889b91bbe26bc624840d1ef22ccc44f8a231536257454c8a21164e167c0788f4b0bd5227e0028acd081a0e143e989b11946403c4dc8ddf12ba26bc0028b331ef22b345938c4916962a645308a210642167c07888910bd6179c23e896b0c6a2d1466d83ef069e433c851440d870a1f4c4d88ca31536288c190840d0ca616a41f78c43069e12bc06f85de902300145a78acd070a2d2c3e989b719da26c46518b51064203a411b889f07de20445d9489f800a2b345a58b4f070a1f4c4d88ca3201e2d4444f8a21153226e46ef89b119463484190806d0c621a7c2be858300de250459387fb135e31244d8895d0b3e179c448860708fa141244fcb51081a2cca11bc48f095a08dc584440d8ca601b21dcc5a90ca6176a0fcc63100db336c5a2406983f20a3a005c7250f29001600280e900da002c0348abd0c86376c4e389c1139630ec6118ddf0ff2214c5638cab104e363c3a7875115762b0c37a8abf0387276c36e4069801601b403487f921fe070c0318abe83872b042d489f114d20fd419089d513a623dc62989091bb63ad440383cd079604d431886470e460574144888110ce2b1446588b90e3633f4316856f0386059c00680c304220d4a0e1c1ad0d2d01a6005800501d2214c0368cab158e0e6c1fa87f900d2376c4e089cb1846377c4138d8f0ea22aec51f8ac280d32b1c2128427084628c44f88a690ff20edc31886470c9218dc560806913a6275c6298e1b100e1c9c7e38c9f110a1d5c47883090f3501a62d489f3104e1d3c56287cd066e0cd45a98a62801701b400280e9001601a43fc90ff07ea070c1dc867b0cf219d420686431bb627046118829148a29f4172c321138215841e582e5079a271c47b889f012e220c5b388eb1172420c2ce906702ce083483f440d83860ee433a8b0a87730fd43fc8321105627544e989d911ee314c4848ddf113e376c75a8807079a0f2c09a840d0c8e190c48b87230512220444c8b1116f61c7c289825f0416438a12fc6bb0d7e1c0425841c38ff243fc1fa8321038620ac12f8643026e0a2e4538dda84bf0e0c12f87f90642434c87f8a01148222d20e1c38304be0c8486983f513aa274c47b8c531212227c5ee8f8b1bb60f341e5820d0c8e) (ReplayFast.packedGroup 6 0xd326a2c2230e721cdc1af8363034a020a694c39506ed34861d288929a0f090c1cf828299af3ad43e08eae999f0384192834e997b214c8644c718bb617740d48c7097ab3d1c5ea4cb98d661ad42a44cad803a007c0234cab8d06236a64ac7630dbd31964e38dda987f123c2ec4c35895e24e260ac0b5015e30fa5efc73f102d2ef62cc860a9777033c0834bb386321eda5c7c0eb1bd22eec1a74b898eae12ec6f94b539b3e201a541c1f10421295e2cb8d5c94771aac45d4a2585960c72505c53320b127ce31e863f1f8d276e4e0891b0c0d27363e98597171d26362cb8abc9317121c2b584d092cb209c3a88b3492c7123c06f85be914702d4451491f8ff21094486c759105123f63a48c6491f31cd401b905491e700dc01c90570d7d2396021803f0bd923661f78466919326c47e1452b8a56209a09dc42d161d03a6074805310a604ea45ac4bf04bb1b343e185e6827704ec5718b8904b921fe40888631a3a191c392880490c719241fc88088abb0cd4541425d84b604ec56e805315c61fe455b855d09b2161402d887f105627544e989d713b223dc7218c531c36377c40888630f361e544fa8a6d0e4a22d454f85851e5e363c44086310c8618dc401892115a62b5c75b85f70b52097452b48638ff22b7441589d318a620444ec8ddf13aa30ec2ae874f0eb21d443ab886315b122762c28d8f1fe61a9c32488c890c716145368a3513ea2b547978d8f1fe61a9c68e86430c6e076c4448ad315ae07740d885a9153e17bc3e683b30bee12cc431815890ff04ec5718ab704b6014c56e855d0b0a1fe45368a3513ea21fc41389d513a6275c4ec8e4318a6386c6ef88110f2a1c9444e8ad4916b161402790331b1e139423886490c86229e24d89211101227621284271e5e3f1c5be90f3009e430a43fc13b15c62adc12d805315ba157456a87570b0a29b451a89f510fe27244e58e1b1bbe3cbc7f98fc70e4e0c1c3ce487f884a109c51a8a6d0eae378c45088890ea22b643a787f913ea204443e8e43187621fc46c80ca90ff1d4456c874f0b0a013c499487d92e639047f98d1c90230fdc3ecc727100d1576568855d0ff220ac4ea89d91bbe0e6c6688b7515a62a7c32186a315aa1b2e61d8e51209204946a6455d8ff229b451a89f50846109c212839b0aba209c4e989d713b2314c70d8ddf11561b2c3218cd115a51b2e40483f91fb1157653789f70e9e1d4456c86f50dbe1b74124824b099613344b280488a9b27544ec83c79ca230ec6ef8d4d1f7a4122029c25b0ffa04ec57180e910aa2e2402987f9217620aa029cb8900a50c2e15e880680a71094213878f15be1fe45368a3514de27d44fb8ab700a6136402d87d1136226bc4dc8c9318a6308c6ef8e41203a209c7f986430e9e2b4c1858a9f219a0e6415683f7100e2b543918adb0e3628a435d8f3b0dce04040f3887c86171fe44fa8a6d0fa226e46ef8a35192639044d78c231362314c80e86431fe6209c62489b719da013c75690f70a9a2b5448f84bf0bce138c2d0849a80a71fe455b8cbd135e308c4138ad115be1fe45368a3513ea014c1c48a9f0fa226c44dc8c9318a6377c720901d0c62190c31b8ad315ae17d42d490a480a72b4421284270f1e2b7c5368a350fa626dc4d78c6918920f1c2ae875b1112378c43b88ed1142014c365826704ca0ad418546cb8d96032c56a455d953e2b443c78a6d146a2b642a686f10e9e29bc4fb854b0dbe3ca4124824b0996296c82383371cbd0f1e3e989b91bbe26c46298c930ff229b451a89f51c824074323864315a60f1c3ad8fc707ee201c3918e04878f1fe44fa8a6d0fa626e46ef8a35192639044d88c53203a191c4d78c49136e31a43a784250f1e2b64378854d195a15741e386df15aa08a42f7812b04ca0ad443f454d884a109c6814495932e1d7a1e3c74f195a157436f8ad5045217bc095826684b704ec0748ae1109e04ec5708ae301d2096c1e38adf15a62adc5368a3513ea214456e8b890b0a1f444dc8ddf135e308c4db8c691c361fe48018d8f1056209c32284950eae3f1c1838f41057a1e721e3c13b15be2b8412d8ad3156e2b8c074854d0712214456e87d1135e31246118b890ff229b451a882b104e109c21287510eae378c4508ad52092032c08b800f078d153609d8adf15a22b8c0748ae110a22b745c4854c8d371ab411686ce8a9b1f544d78c230ff2209c3a7875115b62b64216c7350dd60b9644e871a84b704ec56f8ab715c603a4172838910a22b7412d8ad10b0a1a6c09d87d11372377c4d78c23146a2b8c2a6849484b72b7c663825a85cb04ec56f8ae301d20b942168ad110a22b7434dcb891b29179631481f30bbd0b9609d8adf15c628d455b80e905ca10b456887d5135e26e46118ddf0a9a214456e85850929153609d8b8915c512563fc882b104e1a9c21384250eae063c523442d95be310412d42e58c6216d457187f914da28d43ea89b7135e26e46768c23192e096c568804f10a22b742c284e5206611c4247852f0936247c17285df01be04f434d882b104e3ab487b42e595c61fe45368a35117e2b5441590f321ed096e3fc8ad50cea209c4288add0ea22b6c56c873503f31bac671413b81d200140fc8acd092a2d3c09d885316960e0c55a838116ea016c58482e5163217dc12d88fd139a15346ed42e58b0a0fd41db8f0b1532))) (q (q (ReplayFast.packedGroup 6 0x23e44da8273144620fc3348fe51f0e363a139c991007200dc35f87230032005c00a803312fa27dc13989c280ef264401c80370d7e1c8c00c8017002a00cc4be89f706d61f3403b883f144609cc3e989b118a6284c47c8807136926460148a0f006e00e435e8019002e005437386bf00661f3c1b58079006a0fbc1b289a5135223e44da83f512f610bc3e683e507ce0a84389831d132201dc41f885480ef01dc00a86211e8526461f7807708d211940e28911873207a2014c0291f92285a055c84b201900a600c8017002a00cc4be89f7186226943e989b717720dac80087bd04e6288c21d80ab0d9a1b3c114837706fe0e6400c8015002e264c087803312fa08bc4fb87d3136e2ee434d89b9192e386c4f489e1007200a401b86bf0e461e5c12a8139140e04840708c36815709cc511843b0032005c00a803312fa27dc61889a50fa626c4629836b0e9e20fc41c89a9108a26d44888fe50fe625ec4c8897905421a2c05550018032005c00a803312fa27dc3e989b118a640044d488f920fe26d261bc1ad1d5930c61b58035006e0e3c1b149f786d60e041c289f684e7006400b80150fe241ea019c0390032005c00a8037186225fc61b80270fa226c44db8c531c362ee472d870513fe281c25f89a911f21afc4da8723072e00cc01b827304fa08a436887bd20ff3f944024c37872e30da139c36b060609cc3cb8cdf0ea241f621d8a22a0f723cc4da4c31807200dc61850798dce1af283bc63b0fe62022839c5990c7616f2838c88120df232c108506d85ea1c6a832c2a1088e0fb2107c20f2141418e34384bb0bcd416e6b18d0ea0af19a441b50558dee1faa822c8511031410e06181648fb30fec3ec50419ac617b27f2c019002e00547f28c66a07f194c81bc5a90bbd40d633787f71056182c211902b82ba0f9a813c64b10093f9600c8017002a190c7f285a91379231633b88c493230f9438d83ef0e462032488c019002e005425a8ddb137a18c463385a913210ffe433891107fd21fe3fa887ea04b10d4788c40707c927de78889f6a03710041f2501785e60c72809c669107d403621d88389f4b19a46f04eb18ff2109c7584b8f870e2e3a1b5c8f306d53d9e0ca81911a9933563ab8679104d2e261eb82a486d7006400b8015136a0dac7b34a5f8d0e2e221b5ca5f19aa271c649836a99ab1fd48008cd5100d297e3fa900107023e944d88c53100e0fbc1fa8a5ea01719ac6c7500787ea270a801c23f086e0df2800c039006e3a8a52fca5f13ed33561fa8cd49ff30a8438d4fe58032005c00a86310c8626444de4fc9807200dc7e486be86d7006400b801506d61f544d64fd99d462012055c68d015530de37f8c369f931cb45094fbb86e2054261bc033006e30da7d2c019002e00541b587d113593e8e0eb81d107d13a2e6248d758cd2412261bc31b050d253e4a785c294071fc43a88e8a93d7190c6ed436b8032005c00a8a03136a35d461b8015002e006450189b506d627aa5aac84f0fcd27ee2cb8d7e86d735d41b58a23140e005400b8019140626d45aa89fb0c62194c2f9897913fe1fdc2cf8fa31f4a25fc6878955187625744b989d50c0e140c00c8017002a363c4138a170e9e26a439787189f4b1fdc3748b550032005c00a87e70dba21343a78fe5004d3e8e00c801709a202a42b5857306663cac5094d75802a005c00c8a03136a1f2c4f58fa51ae93e8627e80e30a01335619589f693d7006403d803720ae097a1b5c333140e27ec00a80170032280c4da89eb10821f2c03b807b1f4220e42ba8cd50f0202ac34681d50cc235d42f984d106d61f9c36c837c86d70dac3f186e099ab005400b8019140626d44208fa110721d3c50389fb13d62d543e5807700f625fc7d1868d03aa25e4330859f1aea17cc4ff8d0f12b22ee425f8fa519aa0df27d2c7e31cb53e8e5038019002a005c4fd8a03136a27ac4208fa1107215d4055877d14253e8650389fb002a005c00c8a03136a27ac0eb8fa1089602aa7d0c835002e3cb45094f9f8dbe1b9437a84d093d721046d4883b05fe27ac3bf844d015527ae7cf8da916aa18c43e580770032005c03d801512fe27ac4bc86610b3e35d42f989ff1a1e30ec4b98d8f142e1d945094f9f908220ec6d482ff089202ac3bd8a1296ab1f2c00c8017002a19a433a866b144625e44208da910760bfc4f5844907be3e7c05549eb9b52210441d82ff0f9627ac03c807700f611340558b551f3f15bc3174f9d8e9e212441b4f879b5620327b9c435109220ea501ca0713f618c403b807b0ffa1f2c3338d750be6006400a80170bee280c4c94f67866625ea501ca0313fd3d7e6c7897312e230ec62985e70f7e20127a5c6d102263fda501c0390032005c00a80370d7a1afc37487030df61f74391897f12fa009c25f804f0b0a13946768e4312ea26746c787950cd219d43a78837144527ee3e580390032005c00a80371322280c7a589b50c860cac19989a513f632f435e87010e06009c4ff858501d21b1c424843b0cd220ea7aec89113813d2e4279057102d3ca62b6862c9e331ce439b80829e0b040c1b04f0387de0d92765c4890aca135a756c4c109862da2736c41d083e020a5ecc819102e107420f8bd8929b206440b86bb03522532732c5991fbd38fe0b9862c9c3b0f9c16283ec9bf31e5460f87d29be7088c35d4d658f8a) (ReplayFast.packedGroup 6 0x12cc3e88bbf0e9e1b72888ca8f176e2a2a804ce1314ee049c54386e7151e40248888a7b221a176433a8595221d44462cb9110a0134024888c675221f25242f5510d8c62442e33a8d94a01319d40938a870fa226e46ef8c970b2e29ec25385950d621b9c54786ed1c2629dc5df874f15161c6c88590090bb5442e53580df2216299c1c4804f0271442e410810301ee03a44b682a314e535c61c083891ae1384e0938a87017a02e405b86eb181213fc2808a7b0966123c2cb910b12aa231c61689b90b7e1f5406f83811a96384a885c5970cea179a6eec38102b2352c5334127944e02f405b80ad13ce19d43e889b1136e26bc6168bb9184631246f58a77221629ec2cb90490bce12cc26084c31bba13fc24787050dfa16fc5358a8f219e1d44413882d0f7a06f40934deb9892308c51380bd017602b44f384bf1a1e17bc12e87bf0f86168c2d0874f0ea21d6c41586d1151e2a2c0de872d1fee37ac3da510b8d86356c37e84ad151e37743a8825ca213189c7c651058206176a140c23d0501235604b823391aa08ca73fc0bb017239fa881c737094a1c642b9848ca1fb10bc87d819916dd43ee1c78360802f0dec00b8378a1eb008c08450ef85461c7a86fc36306be069486f50eb865a0d7c873c4090816020a871c32f06c60d7c35d86bd034a151486fc2d30105265e4348996a1bb0a841f282ff0e35243616e890ca1b32014404872507f234727a5cbdb189209742f385ef0eb61f0c2d085a31e9509765ed8c4904b9435e20281730355256e4ad89d88b4f151c0d480828b4b16942d350d3832e05fa868c40f1031432612086de9227214c489846703c6020a489c85306321192214c3f507f610a44898d1ca18f3fcc34f86a30af606345bf50c5908a36663c08d98a187212463050c190a20c6c3dd50bf8dbe1b74265824900953ca62d48f2919f942ee06b8f06a173299c00e801f0036264a859c5830c824222618c7cb18613b2e2808ecb09f942c62798c0a830711c40c14bd98eea1b7200ac01517b12f5600a8bd49cdb00547364cad802a32b247ec01511f93c6600a8f189d7f005475f4f93802a3e4a6a2c0151a89253600a894c98e300546384e73802a39ca456c01511593e4600a8f90a08f00548234e75802a39d279dc0151e753dde00a8f76999700546654f33802a3cca7a6c0151e99028600a80a09e1f00547874f31802a3cc2525c0151495027e00a809e808f00540234a63802a298a051c0150145012600a8048809700540254a5b802a296a733c0151ccd326e00a8c9a9d0300547404ec1802a3b02730c0151cc1327600a8c9c98b7005462d4bf7802a2fda621c0151885300600a8c00920f00544834bd3802a2f4a5c8c0151721020e00a8082970f00545c34b73802a2dca845c1a9033a0fa2791d08b1e45428608086009f1f1fdc33f88269e9317d40834f23937e00547c789ad2162009c85987d11372377c4d78c491846028c32d85910ca625e44b68e67055a18c4023804b008a00ec4b489190cd63c8c4ff8d8f0d461a7c4d381db0362428485c899303be3d241998de112f6247c4d550b98bea054a7c7d0b312da196c00a884f1f1d42ce40b90b3103942d629b851c97130b145c450b3802a114422d8a62a16300544b68c5aa15b066c0be50ab8e9e1b92854c2ab05a942860d386610bae174c27c509f85860a92849c0152125426e20b81a3103542660cf8468a12b068c0f450938e9e1d4452d897ea11f0054024804706560e3c1bd508b8e6a26a2844c6750d3d0ba611782e90d9d42161cb842f1ddd420e21d9081872e0df23f7cccd0b7d1c2638487ee85170a2c5ee507f8ef23fe283ec775107141ee4218838a0db07340905001839a05fa7f2c6f3194d3f2625f8f878b3e19ac2f34f43845e336272dc82101d135be34388da9a0f0bf441c4d01987607da652c24d05fa41b261bc46708c61ebc42a4a178b3e285a618c37706f610e40904c07903221140744a238af213ea50dc10f1949285e33f85ea94271efc3ff8e0e941f043c6804a078fee19fc41549ff8b3e19ac2f549f78c8635524f4c8490fcd278637b8d0691e7190c6b7436b8b2e17b2139c6ab0d5a217a03dc62700f315d438c40398ef61a2c41f4037836606d44154035907e1e9441d402986fe00661cc8120802b23cc00a401785f6093200ac017002a00640148a1b006a0dac03c803900f600dc1398fc91cb61c0c37480e912f60e6c2178377049a02a417e82f50d7e1d343e6872107da189428e42738052286c1398a17108e4322139c43b0052286c3c78039006e09cc35f499185fa093201ac36b006a00dc1ca836284e7396c374807706d601e403d80150e9a1f34139837706fe0e843ef8f07107509ce00c801700f6093405482fd05ea20fc4f0872080ef0e7c019c849180d00a600c8017002a00a447989b504e641f2014c991007200dc0148a0f0d7e1c8c35e86eb13fe006400b80150dce009c019897d00ee1d3c4fb87db136e386c69c499186d61f3203bc039006e00a450786bf0d7a1bac37380790032005c03d801500ee264447982a5136a1d341398721144620fc79689e18c3e14724c8c019015223e612584d10dc901de03b8039006e00a450786bf0d7a1b9c1b5807900f60f9c47c84070e9923e64c88039006e00a450786bf0e461af437589ff0032005c00a86e7004e)) (q (ReplayFast.packedGroup 6 0x376c4068a9b14e60fbc6b0850683871714093809d09aa28cc545412792621bb409391a90046129c2d58dfb0baa070c5e585dc83871bb403881c3020d46a6498812704861bb404e91a789a21b82140c6ed017602dc10b8280a34b324c6f44d238446348a8d1c3f5100d30ae1d1835e9797070c30045d5813a113c2ea85df094e25b42688bca8bab01c461585f70baa37ec0834c2b8dda01c42488c2b076a041a88cc5f71a970ed43f5412792621bb404d8099013a394c09384ad22322a4c2fa86bd1bf6132c533820b042e421c6a5896d1bd216b44d88ca317ba29cc8d0c33b0f9924c6535893123422a4a15dc2bb056e09828cfc09b013202742d4919f0fe63e328d0d111233e44443e6809b01320274199832b14e6421c1c29006a33f45dc5b251118136026404e87f30fea3e348b28a72926329ac4988a87222212cc37486dd0e9e21d454d919f1aed44465358931150e44445358931150e1ba47298a772342299c027809d0b0a1394721899d0f2a1d3c7e084d1004a129c2d58d731fd924c653f8e5314ee4684533804f097e32f454785851262415e2c28973133a34dc3ca8305060e1d3c51380ad13ce1d443a98a9b113a212482b519f9ca6467c53b51a18bee468454786fb0c2146862fb8e5314ee46741d98a9b0fd61ba45438751233f268453f519d90923e9a8cdc43b06ed46662fa85daa32f0a8c38d4b5387de2d4a115c0bb017201cc038822b08d9465611d8376a3271f446b189fe9bfb1fd46fe51778136026404e86430c6e45dc53d519189ae13e28c7c84511c1345e53f85970966026c04c809d14fe135c2f38489090e345a892d12514f5265e4cb8760a31b10ec66f486f8ed621ba8c5c4071039346605d80b9072e34628c4c5a91ae539fe1c78e7ea30f0e941958f04a30b213c6095183873628fa8c0c643130145fe33a85970c86179c74f8980a2fb14cc29686a8a2f719bc41351798136026404e87f70f9a45de2d48f8ca2eb0cac694517393aa30ec82451718b5229ea8b7c5b10b5e25b28b6c0bb016e0a1c0fe8284a2d71cbc40b51698eb21e6a5d8c7231761459e2e384a71c6d45962d48dd6a2c7167c33f8d0ea2c318fc31e8b7ca2bf0a948aec78b0e35456e41581bd0bd539fe2178e7ea2b3193440451578c96125c2dd5155998e3bda7b6c3791eda0df28a9c5971c1d454635c86bf04f61c3a8a7c607100a140c3918718a29b1ba43f3514b8b5e1f328a4c70114ed451e08986890bd53fa61cb8e788abf157c7f44c899892308c6444bab8b622eaa8a2c21d06c9450e4ea89d31ca2314c72c85baa283123c674513f99a641ca894c8270e9e2a2c38d851b225144f61058264a2772a2c313851b111944e63f888268aa315442af8794a26f336c54551358a36189a899c75916cd44c61528720a25f1bb45ad512d890a1f32895ce770f15122e245851d0b6225b2894c2a312d9449e1b180cf1cc107760ee86a2a24b18cc7c6512390a22382890c0f502a1447e40b8451103944761bf827506f1446e32985c4a23302f405b84ad09f5445e6aa8a7aa22b05ec1f5511382360542884cb591535441e2cf9009a0b61f427c4c0f70c01386605e80bb1b172a2c3b2884b0f6d35c62cc8e0e9a2f19a4335910898132ee44eb8b58911f213c40b458182f618b2283c0bb0172345a115c46b086a10820e1c0bb016e090c1ce8284824f1bac60440e7824e2a1c7098a772012043c0e186ed14d635c43ed89b9118e039c33a84b681cf070c804810f024e2a1c3768a6b1ae21f6c64989d5135e26dc6768c690dce2a3c7098a77144e02e405b80ad013602644f3809d111e037c060815314ce044c02786751bee362c2838e1910be421c11580e701d622247c48a7b060e44342f08d1d091e16048194d8b824e2a1c0e19009021e1bb45358d710fb626bc33a8d8a911f070c804810f024e2a1c3768a6b1ae21f6c4d78675038640240878127150e1bb45358d710fb626c46518a27017202dc04d809900e2279c04e8c231516362c70c908720c6217c44780bf0b4603240888891069e299c3fb87f107de054c7c68a9719ba042a70cc10f1896108c2178e19105508ae182822b04cd418e19191069b1740240878127150e070c3768a6b1b1635c605c80b71ae1362e7098a77024e2a1c0e186e7151e37dc61186ed14d6402451380ad0fb626dc6348d8b0226013c6f18759060a20b417382669b17043c05c80b71b16299a6fbcc491846418c3ab8df18f7e209a6eec10f18950ee641584231895070e7098127150e40240878ddd0faa26bc6118c4907722a5c3f88df10cea209c3a78df7038629ea6fbcdf7212f16ac84b4df7813a134436e4df187722a5c3f88e1314ee049c5439009021e37743ea89af184626c462980bd017618c440287230cea209c3a787b5221a2a3a6a8c48f0d710ee66fb8e13024e2a1c804810f1bba1f544d78c23136e31a44d88ca3185a026c04c809d0d721aec247820b2226421c7178a7b094e13441dc80df0bae35441aa43b98136026404e83b91f1a1fdc33f8df09c5f02e405b85970b7e037c0758e2ea2271aec10586b9091e043c6ee8a77017202dc03a8df3043a29ac8898a7b0962165c2df848101be054c533804f04ca08a43705113894e25b42d680fd0bb60ee42e24ddd817202dc6ee4e59891e3962804d009024e2a1c33a89490bde) (ReplayFast.packedGroup 6 0x31246768bb912e613942458d8f009e0a94533832d0f9a36f48b791249ad3026c04c809d0cd219ac7c6916f227526660338a9314fe37f43818a6b0dd22a1c25f8a27015a01cc4f386b31af628a411381fd1a1226645ed8c490bce17b454586730cee043c38d874f0d9a1b4c3558ff7022235a41bd49998dd22a1c25f86fb151e1c0c535809d013602646bd8d090d6601cc11380211452161405c80b700e224b4272804f14ce122c4c488c70bce17b4335810f1f1a1f342d4810b02a21f8c0a9448b897e161449684e513322a2c38d874f1bca1e6a033ca7f09b2026c04c8073013a1f3c03386ed0dce29ac5478dfd0d662a2c2458a9b0cea039c2fd8601221a38a48438d7b044e3f0c0028021135e29cc61190ef1c0e45e48944e29843a040c2ef85ad0b5625b2245c09b00e6027403a87750e361c6451481ff054a0cb424587cc9c43349c545406780ce37f654586bf1a4f1c8c39a8d2680cf019c3e784d90e1e2a1c53f822304e209ec3e889b7135e2ee46fe8e21153619d46f54e21817602e403980711b0a24c621d8d77126137f653f8a8700ce027404d80990f9e13643878223210e1f444d88ca304f609c41058d79153635dc5398bdd1b062a5a6bbc333088a0dda033cd250dfe29fc54384bf0136026404e8d771af22a6c03390870fae26c46298ca30d7e082c6bd8a291bfa2a5c4218d3f10d621926fecbdd14e62e143e683ef22ee373e734880880cf29fc54384bf0dfe34946bb809b0132027435f821d1bfa3e343358dcf00cd37f68b78d729b9f312468785951ae535e633a87db136e26bc5dc8dea9aef29ac53f809b07020e14537832b1cfe1afc539821d049a0ddc1bd84230876043c54d86750ff235862f78bf100c5356e3e185bc9aa70cac73091270042005a693c107152d30ce4ea87f119aa25cc51380ad13ce3904353882716fa00dc8994bcb804605f22afc09b00e61cd438d8cdb0d7e07fc20382a486e307f435e422b908a101c28341378c8636cc4c04107820e29ec321809b0132027409b822b152633bc4e388051cf620343fa8f8d07de2a2c5398371179508ae1158d76878f450c5ac422b8456157c53b422b94fe08ac1d3810714f6190c5ba870114ce1f9c4248a9b130219d44e383c71395157e0838a7b14fe190c2c2855f12e626746c790890f2a19a47ce8a9a8abf161411585d514d629fc1d3810714f6165c09b8643144e02b44f38e51187616f48ab80df06c20fbc40689c91396386c6ef8d370f2a363c354830705be157c33b818b16fd0dce37d8bee84570dcc6198381020e29ec32187fd1a4e260454d88490455349e619810714f6271c61d838110ea2a6c69380e914e629fc63e8d2b821e07da693c875153632f454789c11846354c54387511a472d6453f4c33813a026c04c90871526367c0838a7b0c86376c4068a7307de346a4c1c0bb016e1bb467d437386e62a4c4c18e51138e30ca4c1c3731526027404d8099210e04dc0838a7b0c861ff44c189c713022a6c42487cd045616541d98d1114cd30ce0838a7b0c8638a25e5c9811535260e1b98a93013a026c04c9087020e29ec3218c3b14fe344c6a68a6701be29fc53d80b9016e0e840a8810f03ee260a5d7c20b0d790dce04e809b0132421c1b98a730d931fd48034373820e29ec3218db5026e041c53d86430136026404e87f10fe61f5454d8a8b1f1a26c4629880d07de0dc621a83e5054645bc3e641378d92027404d8099026e2a4c195908706e2299c08387fd00e601c41db87f50842401c05d80b9016e01c41c0833708c6042c7dd43719af2041c53d8643070e03ac3ea8d8713621efc6e74137866e0cac1b98a6b020e29ec321809b013202748438d7b06e2299c0758bcb1a461af42478c3306e629ac1b88a67020e29ec04e809b0132421c18f8baf026d348e37d87010dd22a3c53b9057150d2f2e1c180eb063e190c51380ad13ce394447b8d110b862f2c7578d27091e125c8a486bc86e3041c3fe8071021602ec05c80b700e60ecc0a88371066624c6210846286e7041c53d864300e202ec05c80b70136026404e87030baa421c085893107620a1c142820b100a271c47b837317970c7c0758353175f0fd4364437394ce0dcc0a849318fea1b261998a72824f129c2ef4107824e2a4c227810712621b242ef91670bb51b2638185ab0b5a25b41d8916c820f049c5498931020e17163819118820f027404d80991262049c54985d5210e01c408380230d9217122eac703017602dc69145c580e20cf45d78106824f026404d809d024e299c2ea90871bd226c46298e7b1f1a16a46fe812714ce027404d80990baa421c6f489b118a624c440391a307de346453941c38cf2236a093c931075e070c4988127042e25b407b80b9016e444a093c1c3126202ec05b812701ee25b41ce823b04f9049e498839d013a026c04c85d5210e049c5438931017602e405b815b050e17d437f8a7f14ee467c3e88a8f097e26c44db858518a633b426e85c51a55223608183a906c517560e1919f1119070e2d584a70f9e24c40e185d90bbe175411181030d7a1c1430045d5894e16ac0e185df0bb229fc011812701360264038809d020e17d426a8fcb0fa2140c4d8895d151628cc7c687f30c6e167c33586068387129c093893103861c1435e8d5b0bea299c71085c5234a271a2e2c6311302)))) (q (q (q (ReplayFast.packedGroup 6 0x157c53d810b089e05440878a7f03ee0cd454d843b1b06118c54b837707de190c11488090f7a34cc809455f80ce29dc05e80b7013a12b42fa9190889f0d5c05c80b700e216d408589ee86af113c549855f11e629ac1c48a67070229fc2ea8357043a34b44b18a7b13c6165c4b6c10f221d0d5e4bb855f11e60cac1c0806714ee026c4b684a106ae1bac1268be723362a6a5f3c9e3021e113c549806714ee1bf454786eb150e29fc2ea87511789278e0338a770dd62a1c37e8a8f089e2a4c73f8a7314fe17545b18a9b0ff236c24bbc44f1526157c4798a6b0712299c1c080b9016e046c89049638abe0cac1c0807300ea0d7c35d84171a4a349c3a648f38abe0e040338a77017602dc1118705050d17562278a930136026404e86750cd62a6c7c687d11362314c47991711ae5113e0338a77089e1c0453f8be7152e041c4f18723128e1aec624821d1ad2019c53b8e5314f6157c1c08a7f0b2e1c043f38be7109239fc54b904915363c2c321810f22860ee22afc06714ee157c7298be70e020e9c53d8a9714fe278c2cb8947184631244b185e70baa12cc36e87e70e9e212488445d580ce29dc2af8a7f17ce2a5c38089e3128e31247298a7b12c6412408781070e461aec10e85d5013609345f1496380ce29dc2af870117ce2a5c08387230d76087453f844f1ad1157e4b18a930fb626c44d78c230abe314c4bb8a7b11e702ec05c8e7f071e10ec5398d8308c62a5c1f788f292ef258c549806714ee1f6c4d78c230abe1bac382809b095a25dc54b81070e461afc10e824d17b30cac1c7919a92ef446c8c7455f9526019c53b86eb150e1bf4547809b013a2a6c3c5875112ee2f6453f8b5915162a5c88d855e97b32a1c5478a9b0ea22a4c05d80b914fe19d40738b59105a17fc54b8423074a105c231497780ce29dc54d84f31c2629fa4b1ca9300ce29dc53f8c331536039c1ab84ad094229ec5ec85ff12ee165c4b683a50faa0874666896298672a4c0338a77017a02ec05c80b700e601d461985010d723494693874d231e105c88d88450bfe0e942364c3394fe26648c78a97188e278a4ccc06714ee12b4247807100ea26643334bd9952629ec53f80b9016e039c3ea85ff135e0e9407a8c491a5605425dbc0df06c1278e083872300ce29dc35c89e3095a29ea4b1c6bd12c60d8a4f1c1070c861c8c6a88d548917008410e8e6087bb19d425f84dd04ba24b216ec3390f99096e25e8b6680cf388412d80bd0176019c37d8d3c80cf2a2c1ee82dd013601cc04e848b0f16019c38d820712da0cec152406780ce0b741ee807509b212c404e809b09161e2c04e89e28917019c03a84d907ba12c412d86e90d76122c2d68e3689171ba4245896c87bb0b7412d8067017602e404d8073013a00942418e21176e2f644298a8b16be1c7c3c582a517121ba419683dd0d76089c1d8846297b344b40334bb7804a0b7412d8067013601cc04e8bb715162d7c3c586e90fce1aec1d38c61044d2ede05e80bb1c0129be2e387cc85bb21d412dc067091e0274549825b14de0b745db8a97020e1c8c5ec84a712ee30cc547858515161f444db8ced09ba29fc25f8a870eea278e3e685a913c530ce5db8a97020e1c8c70c82dc97b32a4c5db8a9700ce123c53d86431c1e165c53f4bb785ba2f64549478d882e411216eca8b15362a4c16e8a8f176e2a1c3e889af136e2ee43c68deb14fd1ffe33786370d3d0b76549825b14de16143e889b91926377c14082dd152e041c392872718661e3633a8a7e85bb105c89b42818c62422453f425b95260cf43ff8a9717b2388412d8a8f05021f4212dca97017a02ec04d809d10a21edc3dd86ff0dce096c3c68a73080e2ffa140ca9717b22a6c710806709b2026c039807515160b743a787510e362d7c54384b1223620742038a73054a0a0412d42dd80ce123c4db8ced0b0a139c4dc8ddf135e308c70d8a9717b22a6c51380ad0f3629fc33a8df7177e20b43538f2f02560b740de8dee97b3019c2478d851332388460c49998c6229fc88d87d514f626c46168d548fff2a4c05e80bb020e1c8c4cc87ff1b162a3a3ffc1070e46019c26c809d00ea2a2c3ff874f0e322d7c258851d0b5238da3ffc58500ce123c0838a8b0fa226dc67684dd09ce2ee470d89b11946324c3938725015a279c6bc8d95100619243ff864310fa22144338b7d0f362334478889b10f22f641848385206609641a68355064a03ba6bcc10715161c9c392858500ce123c3e889b1136e314c6518e1b19da2ee43cd8d791d6a284c8888a7a9af31614033848f09ba156c2738a27015a279c4428d1d16fa233443c8bd9111219dc53f4bd989660c1416d8a6b00a20e1c6bc8a870dda2f626bcca2713ce12e436787c50d5a084442b80e181c20d424ccca93020e289c05689e715361fc43e889b1136e26bc6498c531c36308c75a8999151e1614392872719aa30cc68e867b1112348e486916893332a4c54d87d1135e308c691899915262a6c5358385020e1c8c05e80bb0f6a1b9c5438d7914fd348e54d87d1135e308c0838723017a02ec37f87b513331d3c691448b813a00940fe91a680cf019c1abce210d71019e53f80671526113c37d87030dd22a3c5358a87097e266471086bf043a35a424585e70b2a165c53d85df06ae1f32245c44f1ad212fc2c2809b013201cc04e89591876) (ReplayFast.packedGroup 6 0x151486f4eaf9882281a756c05321cd3a4616982d106cd3a263e889b91bbe26bc61189b118a619d42cb864316b21fc475a86a31a1a0f0c415803705d621aa27bc0530dea13ec27b85f900ad39fe0298b730e3539a6029801f21c9289e029837b0dc2289c36f4e539d121e5271bc19d152538be22383e505f220fa714c1d71d89388625e857b09c9386670985b10b5e26d43f889aa9c27384c5a887f31665384e3f887f71661381e5a487f11695380659787f7169d37f638f871905f20a926f8c053003a006c00f897a9bdf105c5ff4deb80a61d947984de585ee0a926e7caf10ff62cb26dec053109e3e426dcc053095a429435c86bd1e02151c168808293132ee44eb8989118e1d4433a8df11a1d368633a8df48e130ec442987089b1715ac243851c9b0b009428b82a69b07085c79b4d7b814a02a42688d79804604826b4c781107d2a4e0e68a929abf1b9c36f4d3d8c762602699c6eb0dbd278e38589e29a5b15f43ca4d278eaa1e5a0ddc60f0c0e06ec8214d258ee220da68dc43f087a421a68cc3b51db1345e2b190a69a131c5c3174cd78fe236e265bc0e9159d32b636586a2905f257c4e9882e99570b3c1f24c359846246c41588270c0e0bac2ac8d0298671df456d4be78cd61a7a5c4c5971eba201254dc62f0c4e06740be4a9780fa199a549c0d502f92a3e029801b19592a2e2b185350b212a1e0ce85430ccd29fe11f837694f707544cc4a77889629ce3be883894d71df45a14a6780a6007400f801b1369289e0e98bc693df123c27e49e780aa0a1a4f1c0550509266617e809b80a6026a4c1c049008e0dfa4bbc917100925ae3e18f7492c70cf44794785849e396a002c33d00091e0e02981990105198e3c180a90f09197e32f807f0cc524c63f890cc91eb3e544b5442987fa10a2479c24f01d1233e0218eac826b1fd409a488b8fea43fa002c821000921d60208ff68a131424881486b816237ba431ca0d1ff521663fa886290231d0461a45d58fea2042078c7fb01e1157e2ba8f2c8a0f1fd48d144f38fee32aa227c7750dc90d5e1cb900285cb0ccc5c24069856601a2140c2f51edd08ae1038b88821707fc84f410789fa159428040e780a6007400d801f12fd02f646780b68177035483640b780a6006c00f801d14b502b65648243167102760298cb68137007482340678c861f6c4d88c2d18a6019a04ccb1716a207dc5924073844e1afa033c8090f7e16ea029c05315260e6c0334071880e206a033c07100a62a4c0338a7706ae21d40748b7514e60ccc63e8d5f0f9901c60338a7700a62a4c7298a7b0e0229fc2cb8071153632f41468983151e213c5438a970ea2190c3f883c680e323d4029c06714ee014c535870500e229ec71080ac80e3019c53b805314d61c1405d80b700e22a5c0738a8f00e60e046c28285153608a41218a870fa21d444db89af14fe2ee461186750d9e01d63de882680e7014c5358071152e026404d809d00e618c40338a770e0a039c5478357210e02ec05b8983072e2a1c6c18287050a1f6c54d820b045226c44db875119462ee43678a8b1aca0fbc66d407380ce29dc3828071152e039c547809d013602641ab9087144e02ec05b89e713060e5c5438d83050e0a143ed8a9b041608a44d889b713721d446168ca31772377c36786d315161f0c6b28f751a4e0fbc140881c80e3190c3e889b118a601c404e809b01320d5c8438ddb14e6019c53b8705017602dc1cb8d19050e0fbc1058dce80e3190c04e809b01320d5c84387d11362314c6ed8a73135e3124616807500e216d43fe866700ce29dc38280bd017602dc1c08d1b050a0fbc12188090f7e345c42c85ba80a701cc0298a97020e1c8c0568a7b0c860d5c12786bb0d7235ec247810b136230b468485ba8217027404d809906ae3f0c84340ad80ce338c53b405380e6039c54780ad14e6027404d809906ae421c1c2824f00a6388435c89991831014e1ab87cf00a5039e05e80bb1a4a21443dd40ad8456101c039809d013602641ab9087070a1f4c4d88c2d015a2a2c0338a771a4e336c35c81f90c6229fc2479116815b1e3c039824f06ae026c04e878b1516349c1724073813a026c127806714ee1bf4375807315361e2c53f806714ee0d5c0738a8b09e6349c529407380e6019c53b86fd151e027404d809906ae421c1c286eb0fa626c46518c53049e02b44f3843b0732299c2278a97020e1c9c66b810b0e4a2a2c53988810666141c22d83e5054609341bf888b0241141e0338a77013a026c04c8357210e0e143758a870fa626dc5dc89b11946289c4f3850710720fbc3a78ccf0d36217c35586cd098229fa227c43b00ce29dc37586fd013602746f0884510d6205c41c8d270f0d042e04e809b01320d5c843832100ce29dc1fa8ddb096a0d3c318917714f6037c05cc4ad0bbd01ce0338a770dd6093c1ab80bb0172026c0398071021609342278d831261113e0338a770dfa0d5c12787cf00a629cc21780bb0172118c748846a8217019c53b809d013602641ab9087070a1bac3e989af189226dc5dc89b118a60084012810b089e29ec256812115160cd469386bf03fa0dea227c06714ee027404d809906ae421c1c286eb0fa626c461685b5013a026c04c8357210e1f3c0338a77017a02dc53f84d70bfe04846d08e2e821700940108a8706ae02ec05c80b700e2)) (q (ReplayFast.packedGroup 6 0x4741be51bd803e26a28d8d1ab236146ee4cc86e0975f123c5d751b9809e3ada8dbc42f07cd46d65138fe8a367140c30351b183ae15d417f91af8036007c4d551ad84920cac3728575235639dc0ea8a8f043a3cda8d5c57503ae0bfc00e51a988720274195838f086e2a3c1bd51a78ef21ddc54751a5919622028d1c51b1bf9467e19583911cf1466e00f801b003a26fa8c8c41503d145e63bd883ea2ef314c73d4c998712013c3ed8c99027145c61c4804f11a545be36f824b017945b6164831ca2d318042ed51678efe1e045475161844a400c35f514986620cbc4d5513b8f9618b431381d10d2d44de2cb89ce85df0bbc18e472f8a8e213c397846908ca068c1d98083058e254c1f4472f8a8e0b34041819d21160f9c1768339063a1cbc15351338762119423383170346020a896c39918f941062cb90410fa144ae70a88390ee22a3a892c815224944a607f8360a24b0d8407f8c9ca24318ec30747af8f5e1e9c16a511b882a104c04151198b3218cc6c35113a22618a288bc5a919fa444e31381732223144c041510f8e4228ac140510d8b5e16c44bf4ebd881e3af2884c70d0be6429e1cf87ea9f8b0e4419590029e3b30c411d804896ef206440b865b1cd90f3e1219083023a2d6c5e78ca68653112c6b4432787a60f3c193832907f20fdc5bb4c91842e1af24f9c84f1f25222e62989128e8b206c40b87451cd91a1636f8fc50dc118f63918d3886db087435f42bb8c7a2c841b682bb15d216b42d589bf0f961a140fe823b157e258c56a838f06be3d1c2098f3a8d0b1f444d78c2306da2c9c2d48b1b05762ba43fd87cb214e0ddc66f838f157e258c56a463d86da2c9c31e8b2505762ba42d48b1b14fa2914502868311161f4a341c7fb136226bc6298c23123e1a144f987570d06209a4f9c4270baa1fec4f9888921b11a164d78c23123e26c462985d50ff620ac648868511122d9c8b090d891170db4593863d164a16a458d82bb15d21f2c1c08f1d06ee108c884888b15a944263e585ad186216ac4df810321d708741b14f1d87020db459382bb15d216b42d589bf0f9607f411d8abf000a0e2478e8ad486db16b42d589bf0f9643ac4e38c930fa60e0421d837706f208ec55f838507122b54553810306d9440e3b8801ca1ff1df458f50eb8c7a2c942d48b1b057616b42d589bf15d21f2c31b89131bb60fbc56a838f043a0d7a873c05709f14396225801ca1c70a7c00e50a78846313279cc691107d3c761b18103154d18f615d8ae90b5a16ac4df863d043a2b5410b8abf070a082c10d8e671e7220741f78f1c8c7b18f479c90a6a1c3080c82e82a8a14f20742e586bea0bb02a479b86e50dbe1bac26850578f0220e231ec41b183a0aec57485ad0b5626fc3e588fd0c7a1afc35d82c5095a172c10490570dfe34fc07450578f9e411e124823b0e1d307660e841d083e18f260ec7cb06ca30742e688fd10390aee82389af18460aec853502583fa0dfa800c44100390aee2d685ab137e1f2c15d844520ad30763e5810506c90aee1f782bb2002411c4d88c530b5a16ac2d48b1b204a104459287f3183940964df8c9b21c140062d685ab137e16a43e5807f01023cec0fe81ff088a0dfc80083ec8577411c4d88c530b5a16ac4df85a916361f2c15d9025164a1fcc82e8723100e0fbc87190e50e6e2c7a872c74d05460b92871c07d052e0f941f5844902fd41763e585a90b5a16ac4df82bb20ba1afc25790e1963e0a8c38d90ef0ef61472836c4050806020a82bd05707c941760fe81ff086a0f941f6840520da05fa812c2bb0f96417481250df8dd602f2866c81d2087104420780829e731cd458f42bb85762c7a31ec08311fa3ce215dcb270b522c6c3fb8b21208e26bc61189b718d226c462990430b5a16ac4df8a7d148a28143e582a3219a108c4148c9110561d3c3a887590d0a2f3438d8b1d11121c8c78c87350e6e06045928d8b100e2604372863d045208f468e82bb157d43364df82a307ca0fb4740819b02fe029c05281cd2255429e59385a916361fdc2d685ab137e1f2c7aa8c4d104e108c3a78f4d163d427e1f6906d839a0dfa82ec5ad0b5626fc82bc2a3163d411e3ea9043870216b42d589bf0f96410c56a8385157e08ec8225043870216b42d589bf0f96410c822c42f06ed410e1c081fd1125340e4148c911a05404e14b83e4a00f1d9c3b4801a9227180c77d8c1c80a7014c48945a780a6169a801c05321bd3fee02990ea9fef014c871401580a600525eac05317a939b60298e6c91fb014c47e4f1980a63c6275fc0531d7d3e4e0298f929a8b014c6a2494d80a62532638c05318e139ce0298e72915b014c4564f9180a63e427e1c05320b939d60298e749e77014c79d4f7780a63dda665c05319953cce0298f329e9b014c7a64f3180a63cc200ec0530039006e029801a803f014c00f4e6780a6399a64dc05319353a060298e809d83014c7604c9d80a6327262dc05318b52fde0298bf69887014c6214c0180a63002483c053120d2f5e0298bd6979f014c5e74bd380a62f4a02bc05300ad01660298058978f014c5e3408380a6020a5c3c053170d2dce0298b729f770afc1ff4b618b2e2d827cec0530136006c00f801d00961b8a7bac0530caa19440414f6f80a6007c8704d0580a61a2c3468d049e5b20e44cc837e9d8b014c1118df30d7a) (ReplayFast.packedGroup 6 0x39c14482a5097e0c7c15682c10f6e009c2c284dd125e24b46768909189209744ba83d30bde1d4c3aa8ff31e5e06dc5bf42b18b5248f42118cfd0c4e3ba40ae817d0a3225ec0c0807d0336379440e871b136a1d3c3fa82b113562f5484388a91212274c77b42e18df6365a158c7f50e9e3ba44d38049009600ec4b489190c4e1464211844f0eca26fc07380270f9a12fc18f858509ba24bc4968e4312122f6c12e899d07a60f3436986730cee1e5417082b111121c9468e5283828648f417d848f2506075c2af801f24fe12ac38092872456299a943c1d72503006c7b7801f250226f2941c143247a0bec247913524fe12ac38092851dd248ac9414ee98b623ba400d5285839e027c2d88628a50726f44da89ad250326fc2cb9200a4ff49e425880811bf9447e4d5866924fd050e17d911f028549fe4158cc7135949f600d856d0ac5447e19992690f991606199914a8ac716c42c04143a23e1ad421d8143095e158c93dcbd52461158e0a1843b0ac612bc92386b508462f542df86ed245d497659a8751167d47f688d8da38662368a2b1c43b0dfe050c25792470d6a108c2b1866917aa47f492f4bd586560e3c5ea835e8ac70bec21b82ab028612bc2d486b50c4e47a45d0856f0ac6496c0b8808317660c6422882d4a44720245f5c6431621050e21b843b0d6a0bec91186e90e060934918839b17c60cac1af8d5319d611440a18beaa44710ec923842324464972931c789016d497693186b505f649743e585af0b6249d44bd89ad137a26d40248047134a0fd4190837b171e0e644c9525d85f6497293cc537090612c293bcb5116762d345a48ae115660e1c6135275a4520e3c29b8ceb246a18aa939caf3169e001456f5271a2360d9208ac11502f949be08a80a0a4db2ba40028ad4a4d700ac4f652698b5e499e2d889a8a4cb26d44de92011359498e0538ba12475498691b8adaa4bf03a457b4c17982e27e292ec7cd0c52189c06c925b9742120c05145bf8b7e2d028fdd1fb1051496627592578902134292ac0d50241494e278853d0b1d237619588dca4a31a2c313924f8b5e16c40515221a48e4882926c01b1351492e856881ca44319a42119220a4932d143fc8aeea46b034491a52479e4e2d0a91fc5af0b6202822dfcb45198e490217dc5bf05f648e400e82f7013a1ad491f523983ae073c67e42fb8b7e009491c86b5248a0bec00e817903ae18ac5d08513054612c438d86eb0dfa1e2a17dc33905f60a741045245888e112400e521fa412487a91cc5bf0d6a48e45d0923d08720072921cf0b0ff22bd2920c82b1052023c3a89214a47b0bfc17b871aa47348e491e81d7003a027417b923f866a082291ec62b02da007404e82f704121f2c313521fa43e2d4291cd2392477075c0e7862aa473008400e809d02fa0bdc31687cb0411439622690e4a46f00145774219866a48a40828219010548d60cc817c8b7f16fc919c5a91b4d48c6381922ea45b03a457a48a9864222a22dfc0250846123c35a85bf0a16146412f843b24591fbe3f787d0a44b2c4c2cb8b20a4072c4c56e8c6f155d16fe35a842f014e0094010848f08760cd4912920304be0e6c03f817d0c5619a42ba8719111e1c0438186fb0b7e0d7c917c0e915dd16fe5a18f0b084647bc87580df167e483441589d51ca22c442df92198b2e2c7a906d20d164d480e21780a908761ad4211848f2432480c2ba8719055212ac916d2072457310c40e5229a236489e1c7835ea42f2ba42cb8ae685530cd401284b1208e0aa2901d225066a1ad405480a7004a0084247862b0c4e05f42ca807f00fa06640cd819709620d9427584f10e0a15dc18e874f103a215490d846d242e0e041cc9203169a2bd45a487f9184d480e78592031052309c4ea8b1516462b7c5588e5118dd489619a86b50152009476e86eb049212c4154c20901020aa290cc0a7085e10ec01280210846123c37e86e7180212c403f808102fa18ac31686690aea1654798921b243e20ac4ea8c3b192648645808d0f163d488e3349221a3fa2d1290fc7f1168548761d28f04a4372d3c5a89201163148663e88b38a42f2cec5268b39161e2b647448b1ca05340a45a852158cea2c72047c08f1695484e3698b01242312fc58f520f897e2c02906cb0916322cf432189faa4172cdc25f8b02a40b481459352098fe22d12903cb43163e2d043e889b1135e30b461192050fe2018a902c9f71631480e5898b472403190c70751ff8cea2c7a8fec82b23f7275464987d1168147e611d8208a3ef104404151f58a7a12c28f9c72310093cc604185131e6147c60e981cd07d947be03f8081084144d62d79134a3db088c1d18366a35f00748d74911920e106432c89c5085e05e4232891108d147ae20e8747103147a62d48f29174218b28f3d14906c947962ef80df11d1478e6aa85bb0b322c6a894c083223644a28f0c7cd065e0cc402551df8dda085c5e851dd9c3633b43ca914109b93ebe0c5886a931f1bb436f415f82be3eba395c06f131e1caa8edc3371e470cd479151d98dd636e28ebc253013d47560e8833307da38a416282a6a3a70cd404f51d1916605928e7c15d174d306660c881b083623f28e6c39906f941ee3b9907aa397112c226801ea39308fc1be51c78bbe050c2ec4b5b8df2132c5ad51c5873a47028e1c44d023e0dfa8e0c44d237f))) (q (q (ReplayFast.packedGroup 6 0x27dc56950e18d1a029405386b51742189c3e585a90b6220fc04f87870dd61b6425882090102438292cc68d028600d2900c01b02e24b740415155a56645542d4920116e212b40a187cd26164c344189259259a4b6c3879311866e4c3e1cb8a62a61b16a45b8883f1c9226643be870f151e4202985d07d107620e4334874f0efa006c682801d2336039c4d393098fa212fc12e89aea56748043b2814325653b360cd8ecca40345542d491e90f9a036419a89a8a2ab050c24791550b2a16c4983803924021df4966923ea4033dbc00e8a67240226f2983c48f260b2d043e889b1185a4c0e5a18b1f13ee2c42980c7cb25ff09141bf52fd961e2c2c6878af8a5f31f2c79b923ea133069484c5155a2aa2dc496c870525f21f3297dc0eb0fdd4be66b98335066e26944da89bd12f626b44be838509694b6693c927f25ce00728aac143091e1f3496c868b174218b406c83350d1645544da52f797424b54345883ca5eb043c88e52f3816e3cd452d52f18a2648aa977c0cf008d4bb620b922ea5d74b2431552e982fa438c2ba862aa5cf1c6417c871ea2bf00748af4f538efa3d4a972cb25162e2b846378ab2a5c71d4433a8daea5c302943c552df95e2376c56e52dd8efa0a5438d51d3866e474a96dce491dba41f43468831089e1c6c17a80b6a5b320fc96a8626a5af087c1af52d58ade2e82969caf716a22b8c78592d187ea0f42967c38106f94b36871871aa5970a6438f52c582da05dc9628082a59307340bb837f0406027a963c627257618b2962d04b013d253e58a8643129d4b0e3b280aaa5832c9459d8d0f160d4afe3e5837f06ee0e4c85d52bd86f20ddc0238245151d4aee0e89234a57313042f34d9d9846367295bc24b06fd4ad6549911ca567212c41c52b1862a1eda957c3a706c14ab619c89a8a55718bc0ce8666a5532c4458f915316814a9e14d871ea51315dc00f4edb8d161dec76d4ee9865a3ba20a1c42f02853b9e91e829b188f1c6c38f85190f152f56483840f11590ac68a989bc8287050c2a186b5056248f421d8c4717aa097c2eb8f750b521c0c91e92891ae61f3477390211b2e0cdc4bd8005210d311e01281b70abe075c00f4bd588761ad40a18543091e311c2d48bd4a54b35cc94b52a1a4da2c9a903c6150e3215d43c550b18ba242c2623c43b05621ad40a18c470bae194c7ba923d1ae6481c9448ee7072e0c5c3e6833706de4886022827ca40f108c0748af515e62ae457b8acf1e160e143eb89af1846018c5744c5781d237c2623c6b50a86123c5eacc0b0e0a18c49404a3795e6376c56f483398ae1f420dbc5af036d16fe62389bc86d31f343498331013d06de011851b036d0ac60a185bf0c260ac44198368906b213c5fb48338e0635cc917436985620da425380250b7e075c0a186b50a86123c41989070d2e02a41558bf71886115416a4833a492008c31892a10c620cac5ce8bd485630da415885be86d3050c35a92070bae0da44199231072a33aa419c3690286481c32992210b7d0da60a192071eea174425685bf0c2618c4419868b0f9a494c41a87e906d21f3241ac83510662ecc0eb86690896439419b8a371ede36540135281a4524a5a4f2c9e5162d455605092808b7f050c2df80230b5e4552950cb411b3e4a4c942927a929f2bcc56f83f5129d0bee7288c9305f54a166ed8ada929f2c545798ac915622b7c07583830642253a5eacb4117aa04241c9835f1b3e35b493dcb1722a62c925eacceb06ca0e043e9928513612e760d381a906c916fe0a18543240e2e745ea85bf0d6a49ea2dfc65308464a8492385bea5470e4467552a18dda46249174bd5973a050c90386b50dfe48bc2a18bd4973b050c90385a917394a7e5a0929d8fa226c46298b4325372b6c6ed8aeea533446c8f64b9d88962e72903c6b50286150c318848f1816097c382843b240e241c5fb8c4308aa114c16a929706be0bdc19782aaa52f49cc94ac0e925272b9c90b8e0ea4530cac91452078846123c903529195ce2c640028ad2a51f21145fb4c47988e3552946c39319d52e765ce928b9b2e1f32773c2991dce0072944cda703a6073c04f833701b94a1e88d90faa50b314c1f7880916854a0e12186e4a473007c8d8c01d2499455624181b69b2f0cd419b80a2973b2e745d0801b036d2e7605381cf174218ba17dc7d1162a355459141b7836e18ba170cb17164a454c5a642b18d16472a0dbc19d039e05f20a1c42305f6050c0db923d05c20ac425385a9247245546cb927d014626d44d587f107a61bec374878b173945562d48d97106a2e765ce871a9b2f16a467e83df0f990b8666d840f08220f5404185370e3d0ac60a1923d036e0bec2118d970562075c93e82e10e0212844d589b50fe2447a170c2b103ae050c91e8d9705f6108c93c87190aea46c400f8a670fe20b841e942b19b2e050c91e86b5036e0bec211913517560ac494280a3135626d4289927904be1bac37e8f6f01ce009c3a891549dd33ab41b24d97888a06da158c62b07c21c7a0dbd283095e48ac94184a705f612b491c8143247a123c35a84af0562157c00d8df1084626d43fa81b713562f5484383d30e0600121e9c01b223d06de9419239028648f417d848f0d6a129c25684af0562157c6f887f50036269c025803b12d2246404e86690b52108c4198835089e1c6c4df87cd24a6) (ReplayFast.packedGroup 6 0x2b9457a8aed15ce2bc46178ae8a21716fc5874f278afe2c9274dc643169116fe3218b3a881b0d941af83ad0211054e3e5862d00ca38ca086c6b5021a054c3298c0b0e0a10343298631091e4a5c2a19228881b4a3c0a9c10d0a861ad420686eb0dda302c2eb815322aa054c20686e7021a1bac60585d70dda150c31886b50b7e03a492f8ae515e24c846ca45bfa3fa446c93891e7065e26fc4d3910b004d054e206810d0dd6302c0a18f271682050c08690b1081a1bac6058f270dce16a42eb86ed0a8618c435a85bf0fa226c44db89b918a633b46ef929b00b6123c5658b49160e363c2c2866920661aa441f8d691566076c3bf92d514ce3a6c0a94f279c921dd452545bf8b5247f48f0869325b626a2206c5bf021a150c35a848f081a1bf437f8c0b0bae3c9c8aacaf301d247f4938832f13593c9e3188f271ee9431e78588089e4f0ab43e889b1136e26bc4dc8c5319da308c6ef8c15245203a492f89f914722b9457a8aed15d2490c4048b5900c619d43ae88c5218d10362df810d0a86123c2068b39169e2d1c3a88f27160a161458283dd16453c9e35a8705245249ca76ec39708c916fe0a1810d0b7e12b42d48631091e3b745918f27006a1f34682833526153c9e59c8b05097e2d345a3858509ba24bc6298d73146d3b760a1810d0b7e12b47ba86550c6210343e889b1136e314c5dc91550eca3b747938b429dbb0c6442584691dba11928aac84b176620f42b3925285571dcc3b28771003a0aaa76ec3991e7a2192206c10d0b7e12b42eb8543091e1c3c31892990fa226c44db8c5319da2ee476e92df081a45545748ddb15a945568aa83f524b110365ce8809101a1e443fa8ae515da10345744f2787de0b145ce88090e9e1c6c7934edd96762c945a48e17160d2e7640487bd0fea2b945768ca915d116fe2a186310d6a123c33385bf169a2c545918d551ca2271c51b8b9d065e258e19889ac8b7f06a40d3863125261f4493d89b1185a314c6ed92b3173a0d9c1978331070216fc4df494f823a2a3a086c94f021a207476e89630dda4bb24b1cedd1682253c76e810d103a050c94a896324f212c403f8c0124922d1492e870f0fa226bc61188270cd2189c31587cb25693b76908810d103a258c0a18edd0b52476e8ed87cca423253c086881d12c6484437f92e9252b12bc6214233812e1ab41195211903a258c600870e9e5321d436849638956310a086c94f021a1bfc4b186b5242212bc794414186ee05041bf521192c64c1a8d6c09b151e0df28b4cc1b206504364b1931f021a1bb42478b4122771f444db8ced2421438e1c38aaca0bb2bc40028adc821b050c35a894f12c6043498f91ad0b521c3c871905d1b4e028c977811b22d141765d0869724c644ec315824b20ba4a2e06a8046a1c716a4871928b24c546b6387848f252a0cac1c78c4b24ea33ac34b8571235a4bba871ce770496028419b837e821b258c4a78143014e2e8408686ff21c6029c5d0848f20a2312c94acb4101d24a54937caf50c862b9a90dc2a9243504364b180a71742253c0a1810d21c716a4032505183aa4142636cc6d169d41460e6862aa00f0fbc91142a9a0a22c62086c0a71742029435a810d0e0a0aa404f85b100c904368e980a50d6a401c25882a900fe027c72f85b102ee047c06e8c4b0219401e35a84ab1e5348a49174963a1c616a403d84af129e3ca437f86b5259248a407489631be24b3493749638ed2401c6f88e6912c6421a964d0e324ff16a496e493f969e2cf45848b270fa212fc49f50e39e521bf40a1927924fe1c6438f82030ece438c10392c926460dfa03dc51900f54c4614a915f861e0b52794d311129e050c98f93250e1e4ba41cb84af10aa30dc2328311062e020c76681e31e52457a992d31f129e050c3768edd0b5235cc98d4edd9dba49e493f92d90e3e0cd473b92c92647075431540798a3201e2990c67515d130ae1958c2aa63f253c35a848f095a1c142559229252248b43219296a63b0b2c21052e9a4f212c493f87190e3e4b9c03f802125d2029c3c55311929e050c98886eb0dda4c7488d832b071e14dc1bb86d90e314c768f784b10b524c6e98d87cca623253c0a1931f0e1e4c748f784b10b524c443e6531f87de123c25687050956446c94880e924e648b455c8acf070a019a988c33526214c7688d8413065614dc38f8dfd0406337a98dd02126330cd419b897b000a269298bc62901ba19a408788270bd62c9a00cc7cb257a0064870531593320df2908cb3516023dc490884dca62718a4316868b17414c2e19b80a0a6030f44975c3cb0372059a92ccae51c2e2bb28aacad11c2e2b624a7d28f129d43863e5837f01364c0402442b98f360ae43ca494f82864554346925921c2392498585950f9616a44a7883ea0d30f4483483cca4071ef4654494f8e9e1ad40a1848f25d61c1425592291cbe480c4a78b4ca4071f444d78c49136e2ee470d89b11946314c61692291cbe4b949599315261a08a4020920313ee0dfc4518b0f021e4c4c45753158fa226bc62489b71772386c4d88ca318a630b4959930d2406239445189f726261b4c587531393ee2b9c1fa885914022b9c5878aa5157a376c28384c10712333c29990a2a5d7050c93c92eb0e3d30be2c284bf13ee30bc26e52d18fea4b42986cae90afe376a985d15525bb474c3e652b395aa)) (q (ReplayFast.packedGroup 6 0x43615886e905f60b840a1883b108a050c15882e105f6392441f92d50efe35a41ec848f0f5a4b6408647ad8dd6150c6a18581181616a485645818b5e007c0bc862e89d72c241348b4a85f70b841ec814309d616a47ba84a7021a160430e92db05360bea2c0c3d909d60ac4253810d0b523dd437382e10c5e4a9c0bd89830f9913ae15886ed0dd60f642a18631091e12c42d7858125490ac62758fc309d64a3c158810d00460f642758659090616bc170862f02fa029405389070942009435a85431802310c3878f23062e42a2275c2b1021a120c2d791a105c24bb41ec42b18d6a468417083d90a86050c15884eb0e02097c41d92790b5e210495544eb85624a3c27544f18b0a2be2275c2b123420b841ec85430286123c275866702e606a484583e7107e1f2c68444eb8c624aa2158c6b523420f642a182b10b02097a207d25d16891036756832d08190ac620786b523420b841ec85430c62050c15889070cb2457c3d684eb09e212841eb8663115a12842478d430f5d1eb693c84b10b264a9c2d784810cc618bc2bb8179003d0ac68d082e107b2150c3188143091e1eb404181730352422c1f387cb06720cec317925b0a361464150809f056122b62bb86190c3a4b6a3d7c2b102f2492c04f42b19ede0074158919a8f5b46841ec8543152d103e35a91a105c20f642a186fd24f212c42d784810c5e06740bc8083260a103c45687ad0f4a4a243d75305a3421bf493c83d90a860b8425885af25db2a1c317520fa41e1b4a974cb25160e32a459d4b5f8eca2d7a1ebd2a70536187428c924b1c3a0f5c1f4528985264a2296dc62f2496387419d925aa3430f642d48143094e043496d91a105f73dd438f861d05f54b6e2538f750b520a6c8d0d1a121594ad6162871e87bb41b41f442e185c23f0c1ee52ad96022cd44fd8b10985f2b9457389fb15d90f761ec854305c24ad41ee868d0d164ab430a8613091e1ad438087cd04be007c9738333185d3f0e4278fc2a56b4ab417083d90c2a184c2a181430dd21c0478a888f0e324ad42588dd725d94ad61ec86170286129c7ba810d2496387419d8f0ea55b1bec17052818d161a3482b801e85c30f641ee82e10c62123c954521b96ca2d0a1eec4a707b93c3630b8f7505f70ccc70e42e187ba00941ec86150a8618c42478b5f16f601e4973874f003e1a3495682e11bfa042c03e82c50cce0bec791848f0dda4a0217dcf0d10310b8634686690c620a6c483921b05c21fc441382fb13a94ab61ee83d90c2a4b9c03c801f0d1a072c5bd81431eea194c16282c1255a215423452ad87ba0f6430a92e700f2007c5bd8f7505820b140e581431e1a11a2925c339052e0fb2856d2ad0f990f761ec810d0666184c3e643d987ba008c2d784832496207431680650f9a0f64856524ba5b60f74241915d24964ad497452f7909211a480b8838a5d316bc24784a1094e30be6b986e9185e2d0c56d83f525d2491c91152ed804a1c0c374824d22ea48c2974c9c71ca24c0a8afd06d22be020a96dc6fb24970f7424185af00464ad496d862d00ca492a96fcb41198e4ac296dc3dd0906457496d52cfa59e2c0296dc48f25b3129c982515f8526457a959ccef13aa4aca967cb11166a2c7c964c5971a1d4ad62c083dca2e7159c2ba87b6a2bb16bc032807b25ce007a8aacb35168a2c0458f8b3f24ba44e64c48ca89e63455479891af0e9e44e24abc33912ad0696964862324a601ec33483d707da0a6c1508083034a457495a927ca2bb26b44bf8027135626d494b875122e50f5e19d83d701424572849c6691e46188c1f3833b135a009c4d589b5252e424a964c62d07b61c7a929c33924a54ad60ea80dc847308e418052b3968a4ac692e8826a5331dcc42592b0a52f011c02492cea52705e41f6527b881e2072849d09322e549962b885750dc9433614b820887bb04341ee8dd693070ce48f043dd8b5243342d887cb021a050c380927907ba43bc4c143dda19a1ba438086fb091e499440b884116022cd458f8b451ee249741ee5265a19a1ba438086fb0286499c932921f0b2a2d1458f8b3524eb2c046d08b3ea4cb1bec35a87cb109220ec41c868b1e6e1e1a931c27b1aed478605080a3013e498a74dce9b1625433693a85b10b52165424792650b5249d48669279021a123c8f05275a3160432866c5a9021a12ac866810d028612ac2d88595091e499424791e10f9618941f383ed058a101404150138106100c8095259852e020a929c2a307d948461968401243947868779304a2e71fc465051558eca3cc2816d0ef01463c8e38c92e70f153c4e8288120911f02a4789415384960dda086c10d02a6223c2d48653205a1f343ee85db01a63c8a447c153021a1c04605888e9827029c91a4153821a304c38181530b52455498d4dbfa5ce01ec6df5155a312054e08687010dd21bec35a8c130286097c60592e900fe1c046058703245e1c0493c81530dd21bec35a83a706c64b1c2d88109248e31ac72f810f24ea19a45a28b3f16222c7c8b98964982704343748c12a1630e6c7234c13821a45542d481430f9a2124609884921621f8c8f081531d9a18b2658cad919621b1a8f3c335066e009a8f0c7dd0fc620ec41c92f70d1a1a2c3be91aca2ab04340a186b50df61c0412f8c0b24f201fc0a987cd109220ec41c868d0d164be496c8786985f) (ReplayFast.packedGroup 6 0x26dc5dc84bf1d723bdc65086d3037e3d0a773c0e915d938661c28389153d294e3a78a529ad32d1461b8b410dfa1bfc59a92471ad10ac635882b0986f04fc61b8b858e6e2e1478c4d25a4ba20a261bcb41027e30dc199842f058e1d342a3853b243e1c8c6928669256534962b1842f0666487c315862702f216bc00c924f197e08141f787d11362314c4038b42997f0dfc1bb83991e250b1e20182c707c930de09f874119362e160b98b83a0da22b619991b687af3dd467e41a58c862be20a1c1a5027e043435f8143043a0f5c2238449115a49f45d548ad915a46f21ebc10d0d7e050c10e822508020cb496c83e48287043435f86ff027e050c4258227145211140fe833907da05e45c1801d0d160f5a5c1c773062a0c02456c8ad24a110463458d24834b04fc42581a487bf2c1c25f8b2487b30f7c28a862e87af1dc441e41a5821a1afc0d28225043a100419683d8834b1bfc09f8a290286089c19c81a50352020c21a853f07da4a6430b8179220620f20d2c3391709050e37f8a29027e0b3c172413f821a04fc0a186bf034a2e0c61b8c8f07ae241c66d84110106144c2b1902c87af0b3c77383d719b530de37f87a517ab28a438d4b8397aa205a30fc4432001050e09f810d0d7e050c1108b82828704fc08686bf0c3e1c3c0a1821b1707241c8c541438d7e06945148227059e0f4c4d48a29044e0b3c1e985af16da050c2198431003d187e600813e87a70cec88a41a5997e08944834143844e0b3c5148b82827f04340a1813f186e187c1e98c8f135616c49448079034a48f40eb91ae991f16bc934461f8c3e01e40d2923d03ae3dba61bc33921de0a8c8fd85130a321c6c10d80830f1605cc91e92528c3f187c2d785b11359187e934928913590f4e09f8143021a0f4c19686bf043a1f342d785b1221a40b401387d10a2618943a889af1d5a308c64784231c3220a21e9c13f028630dc03c8f230a360694211923d03ae007453387f107a5069603c8f230a36188c30f86150a26494c0d29092986f04fc0a1810d0fa226dc61b8bb90f7a381c3f88b3b0ea21b3c11492ab0b5e16c470c902d0546146431292daa55749a4944902d136a144c28c833905464aac1044c37827e050c08689af18461afc61b85af0b6240b428c862525aa0a8c96dd2530e3648f43c552d58b5e16c481685190f960284023897f004e1e2c3a8871b105228a4211911c986f04340a1813f0d7e26bc6119269251240b461b85130a320a8c955c21b0e36444c041878b247a422a944c33b02f6447c5d5862f1dce48f4289851901064a2400d4c37821a49a405180a1205a25fc013878b0a261d4438d8829053628a42119113010609ec0d481a3186d49a628d848d0e3215cc79151fba1de0a8c10485190e360bf43c5413f827e2d1254bc5af0b6226aa09fc143243e4aac54b810d0d7e050c5a0925d243e47ec09f42fb9eea177a09fc21d24d20874196911f044a04fc314862702e60bea09fcf75027d47ee2118cc8952f050c92e921f25aa2a5c21191faa5ab487c955c66925bd2a5e1998a969e6316bc314862702e6143c0414a9796823cc490f92ab152e085c96c83ed07ca05ec0b983ef01064c3c2d792d516854b66153923f0f994b5628786270c6220ca955cf31021a4aa611086bea23f05ec5d58e1d07ce18bc7ba81a90a72199a866cadb070a2b12798c42f152e04340a1870f1e62089c19c802114520f941f6819b223e2d041f790cca23f16a47ba85df1e921762866d21f16861f444d88c5324453cc651482cf1e5310bc5c14b6d96da028a54bc10d0d7d14ae20182052199050e08686ff1e5214ac8af8ff9235e4aa48af8ff9235e05e42219253028514ae7948ff922be1bfc0868a970a563dbc0bc81d703aa494c1268f31191e447c35f4f3183ae050e35f8a290286089a295ca971e523fe437f810d0a560cb435f8225043a093479881d703aa38a488fc35906f93cc63348ff922be299c00f801b0fe2447c21187d1135e308c79881730816323a952c3a5225114ae7fc915f149e2dec38d871f0e9e188c29581d706660fb2295c669003a299c00d90870fe214ac4be4a979e523fe48af86ff021a2a5c7b792a525530cb435f821d25514a260e99288a54b457c7fc8f6f0d7e05e45148b7b254a089c2219252a54b0b3c10d83eb067626b27b7c01b1edd2a5e79486fd021a2a5c35f821d065a4a94954c7cd0b5e16c404f52a59ff20cb48af80e7003e006c8cd89a70fa226bc62487cd0b2a19d46875289834e03728d0c5971b992a5e7948ff922be1bf437f810d0fa21afc514871b0e3e1d3c92d842323422a5c0bc87cb07d9496e4d78c23136e2ee44148ef70f7a4ba254bc513145246840bc8629152e47368458666a34328a400e8227059e2e0a7fcc7691ff132ae6558226a2bf14643b38718a15b10bc8e650a987f62022794cb450dfa1bfc7944fc38bb2177c08186009e532d0490f8b351ad31f444d78c49184626dc5dc8a8914222c0458f8ac500c619d425f8d6f1cde343c25b81bd0f86168c7944d099c3a3dd254bccfd07d20b3c7ba413f88020cb4217838f21fa2dbc1f2889306c230dc0bd8225043a042409f82a705ea0df20fdc20d064608b40fd48ad8a2a028a3d7c515003d1eb60408a9687b335cc30d8c8f07d60bdc15342fb8106143c4d442e19a9a2c7a0a1c2cf07d1)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x25142c3464b87ce0f940b985e38536020a1fec3fd22b111ee2ad85e308f613121bac3850c961f4a09fd1a906f103561ba80d5056222bc39a813f0d7e193449f925e915f0dd45a2488381fa40da326c8af12090dd606a82b10c9a220c39a86bf06ea24fc579890b01d10dd615880d511061cd435f864d06ea24fe10b82211bfa241c97843758562035444187350d7e0dd4326890b14521c7c289922b0c62241c32982ad0fa2417494889b1135e26e40748c2d1892377c4fc8acf242e2ba42de8d0d0cea07dc07688f49217105c482c225120e336a457c2cf0e6a087473685131bf9220e5a080d511060cac1c7841706be1acc11289071039220e1ba864d249203544418cc70e0a497469292b1084619a445787230fa226dc70d8b3f1ee21e52457cbf7056222bc40e841b120a09c435f4905a1022a4c31487cb1cc522be954890691074984326c0d5027e23f40b989c486eb300406ac2b101aa19341ba832b0722294c5a2437581aa19343828b51186e2bdc3fa837516962d3c59e8a6114422a641588ae3168a0c843e889b1136e26bc6298909177217542838ddb0e461c948a88c8f2042220c3a787550ea61c6c14492d31dee06e40c48b7e910731245848b3d164e24fc50d8eb88c9b03545a88c3706ea2d3c5a2925f0c9a1d3c1c78b2706562b3415888d5191e1afc180871b0e32089410e810b1bca144c052923f13260df40419255156a043c97782fb1ace0d8458c89af035231246ba86288c9b2bdc3fa838f06560ac446a8c8f0d7e089410e8dfd1356144c2d8808305f603e40b882a906c21f440d489af1846312498b464b92fa26c215ac64d0c96347206ac2b114162ec406a832b02530e4452940d581aa2ec43828b0516720dd45a38751186e490c1cb8b23097e04a44ea89d318763634629890919521b4c35682291216108c1be810f1d7104a606a8bb10e0a2c1459c82b106ea2d3461b8af3168e1d445058adf164612fc1278a9114b228649218829123e35bc21390f71106025c48288f11ad20fd419087511d3a280c4e3830911ee30ec6c682b517ba0d4c4578129071935a639187270e4a1afc5be8217044206048888dfc988f18bc0ce8f18976330dc06a8af3000a2b7c1c780d506ea30dc579800515be0cac50582b111aa323c35f8225043a37f44d68513010603e47a24a0b81aa2d02485caf3169a2d1c5488a1916822b7c51b85d50a0e22a477b85330e460624144871b0e3e221428c88eb0f160b5c14740d581aa0cac61b92430562242c1c88a5314161f42529c2231a8a1afa505c9b118a6088c61583ef05622d0c75188069217035461b837512161f424c9cc8f0d7e0c0410e837d12ff046c023490ba486242c19582b112fe1d3c4c98c8f0d7e1c6c38c8225043a042c2898083014203e494349938d661cdc914497f935e308c414842306560e3c46a832b06020dda485c9af184647fc95848d58d661cdc801466381fe0d9a119c6ab0d99035661b837501aa1c1491680e90e0a08ca180cca51e2609146234233a0ba2bb43a88ab9159e0e143e989af18462d6493640d58fa230dc1ba80d50e1e235412792430602108c11986630f9616bc2d8911d008e411c66f4233935e308c52e8a9516762c1c5a48b250ea235bc1194301935e308c414830106423d62331c2b1186e0dd406a870f11aa26bc6248c231362328c62992430846198c4138f59072e0c841fa85071bb625f43918631070e323c35f820b042e09c41a98a6306fa037c08d810f0bbe2a9c8248aa48cc7108c4d88c53049e19a4412897f1216141c6ed897d0e4618c41c086bf0c4e18a410b82210a26198c531490b94da28d456c8ad112162b524becca318a625f246ac24f24862b943e88af115da1d445388a39136e26bc5dc8c231052209c0e08ae9097e32a434386d30d5a0b9c46a497fa26a49a431891f292171a1c119466382e2020a180c9af184620a47ac90231362314c64983f50a0e1c8c48540d5986e0dd4921866324c22bbc4bf83810fa21c1492e82b1136226bc92d8c531212308c2118adb16864ac419083f51bb6141c33486310e4603542d786bf042e499a06ac2b10c4e18a40ae83d105121afc10b827104f2420418081cd01aa46b428a8a6292ff1f4c4d88ca318a60ac456d8b4312fb141c5d88bdc86eb30dc15886fd1ad21cb44be8b3d169e2c241ba86bf044a08746fe85130a36020c8a489ab05f616c40b880f9163203740878b27097e41021bacb5115ee1bfc39682b115c60c841fa86bf169e2b34571838504160dd24becd690e5a30dc1588a0b0d7e089410e8dfd0a3625f480089ac92fb0ac45058d690e5a1afc1128c37043a37f4289808305f6146c37e86ff065625fc4c98abb157e25f45298abc93270874112872d1bfa144c28d832b1e860e041c490012252264a7a1c2250e5a08743e98f4324b61d3c38d810b247e35ca7a1c72d1bfa146c8af84231e8640062d88d729e87027c050838f2359294e2d8817101f212fc7a180dc92ff4434704897e85f716a408282fa941730dc37f8a5324e524a60c98a0a9217242c4ea83cb10520a244944a53986e35a439686fd0dfe0ac492180e914a508ce25f89b71772496c65486d3084a109c1194f43821e4102789c20319493bde1fa83210795294e51c8a7115ea2b945768ab9159e2ba452983850fa626bc6118d6f1892) (ReplayFast.packedGroup 6 0xc844e389c91ca2363481d8e1b1aaa2e546a6869b0d5622ac2db8b78a53318c47ba903904160b3c164822515be0a2c1c0838308c60794558500181aa0454850877b0efa3dbc3a78631169a0ac40a18b4716721c148008b05162a2c8c26a8a2f06d216142cb8af30fea2a4452c8a1915be28dc19089c71392394445d8e1b1a9a455c5ca86ad0d560ae45bc527f935a020c10d90388c33241c30c873d25952e263218b88a07740ec59152218e96086c35f4c7b98f62072900c2232545045608a928f01a9439e57392170b793f66225883e9f23029c011851502fa18ba771ccdb0c520b3c0cd80829aeb21147c84cbf8a261c624d2c0a7014a1e1a12dc77b1dc5045612d90a10562050c08a8787134a2d0c3e889b118a6491c6ba8cbf247d35d63e889b118a64c1c6b9929a934b42840a1825b022a1e1c05289a4822b096c85080a7134a1f444d88b4318a615bc0539247056204549278cbfa60e201439186bf043a4a6a08ac62f0c4e067408a49a5a48e0ac496d87d11362314c6ba8b4286eb17fc873425ba142269412d870506ea03543bd877d14ce0ac40a184f8934b0dd412d8705214203543be877b0562050c3e889b118a6269427cc44d1fb21f2c2d785b11cbe135c04f85ff00ae13e454585910e6e14fc35f81fd197d3f663e691d3188f44d43d68c46934b2a3c00f8b6313490dd685080d50efa1dec15885a91d720dd496e8a6686eb035415890a104b61c143bd877d06ea49fc75cc5a9188e1ce481c8e6985862dea1bad2db1be2006c7ba8e6920720dd41129086973b4c3456a425b81aa0ac40a1870f0fa226bc62489b7177242843be877b0e9e1354517825b164a2cec5338b071d7211348e992f484b70ac406a877b0efa050c387900109aa28bc3e889b7177226c4629874f04b63f648a886bf042e027c2d881770c5218c45ce51518e463c64388880502da18c43154b9d81aa10fc15881430e1e35a45ce880507de1c8c8a886bf042e09e46fe84630a26078c0414fd9803a006c4d28f1304463f6212dc7f504b606b46f84c478a3644d46238f4ca00316a48008d69844240e212dc7bd0fea27e451c8aed15e229c457287d10b0a26dc70d8bb90f361e5436686cf05b635a412d50ed8d561ab442d88cf21da179a850ce3901a93b6e96692010141269600e801b1e26269270ac837107e10fc21e845508a64c7c04e801d00361acc91045938152146469f87210e320a9439b802509a7164c2698eda9aeb18c46ba8f749bd719547ba8f1920720b0c38d4d75900a1c8c35f8225253534fe28c8a2a97670e8c10a8366949f0e5c8e98376907b10f498247a7862e118a208cb17164a344c570414381aa050c2088e1501aa4acc208c6fd02860354208868d0d16212c5d98b4085571dcc21e883c82871bf406a82ab1a7e19a4345868d02861f444d78c49259e1bf439687a71aea4aaa0a1c0d50dfa1bfc15885a9149e050c3a18c9b1eea350678090a1206d34fe96982aa97ef112404f87b78b622fda155c6fd01aa1044334868b0d1a0aac39f88431a7e350448386570596163c3e887b7136e26bc5dc8c4926590aae06a84110dfa1a3434586690dfe0ac499282ab0fa226bc62492cf17671d943968deb25aa1c6c9668bb325320a92155ca4f1686293c92385a90d1a1a2c33487d1136226e46298ddf265e3f0c17d93271eea194464d83190826163c16a82ab0f6d4cbe2d4843b265e18c481b85d90c02053c0a5810108d6119c18c8420a65f2024402869f26521c8c2bc9298a65b1d3c3b9919b0036039c00e801f116a269a527c5a90eca1cb438d8a4b1f86293a208c0d5082200d2993c2251eea3f0a208c0d5264a0ac4993844d08961042995c5390c5d10462089238a653421c1fa8df0a64f1d94396931e9def1fd477b532590960352991ccfd206e073c91a531fa47a4c6e38d810b0d7d38566828b410f4f3fe43d38e149a130cec68451f78a3247da98bc77301554c2e4258864a2072a148818a749a13185c684530797d62d0a982c44d14cd4bb61d7846aa5d3367c28352df888e35bc05052db8b5218a491a85dea5b311146e552d5a5aa1a2c2c74deb80fe37aa96ac765106d457628d915ca5a70354959c44500690bee03e82faa557006c00f919b01ce26f496489a6945f16bc5174deb8a2637aa954c8f520910f263aa879107922d9a1e9c29b07a62dec4d55289a58e40da943c513258d49f62cb8fcc8ad32a2c2c885690e3149b63e38d90a4d32b3c1c38aa087a70a6c1e94fcd8ff23f347bfc7f91efd499e2fa85d8a4b716a48cc525596e62072928c56f0f1547ee2c884f8a3ef28ac5d851f387de30aa8dec3ef115946de2d785b11e39468e1518208a32b1c943238980a2b3067c0d08360a20b17d4882511f86720faa88bc2f707cd445606f8d4ca22319d457d510d866a4652881c0b5015e29f4849c4bf09c9411e836864aa0471f444d88c5323014086402850724dd40067ba83d70c4e144c3c190369e8b457c7a2801c9e9b00948d14f458ed24b32109c21305320b524d2c97b1bb626927a1c51321dd3c4e32189bc9aeb3fe400e4911920e0c644884d6f86723d3261bd0ef12ae144c8364bf78676447a5d8cf75222d282e836842f14152a4e05a80b10d51282e199864a9327006c73449458c963af48fb493f9cda2072482c6c50bcd22be6c98f948b0f)) (q (ReplayFast.packedGroup 6 0x11473946878d0e37da63cc4c318f10dd61c783748a570ce42954815814a4752397c8150e5d1e1619e878484631ab41184a4f8872293a5b6d24f16d9448601291de989b1fdc6264fe38fe644825f3c63317cd332e6658fe2a3f71df496f440f8d86103a0fdc6ad03f543f619092d0836f06dc89a48a98fea22a2831c38520c5426e19590fc88af115c84d42ab90960aaa46ec38f11b943ae19790ea9b0b02a46c250d39042490a0e2c1c521a542d624190b48b4f0b4c2d351b796fa34745b3823110ad3d7619086430fea3d746ed49e7875e279a8b0c5971a221a7c354867703c1457e68e905310ae19dc95c510b8b6e126287bc7350d7508c63aa82310d9d424e3a98b66a0cf1cb48af49bf818641a20f6c1ed1b7a26fa7fbc7350d723e6e95986ba9dbf1cd432686ba9b4316bc5e84a238966288a4dfc9bf109e07b24dfc9bf022a31443f3839f245d34be3dd8edf0b1d26fe6f081ec877f088c615845d050d08de29d86b883db04540f683a711fe27a41df823716762d4481491512486209c4ea8c3b0132043c146832b1a5e31aa11bc11503da0e9c47f82371ae6094c2d789be846f04540f683bf0cfa0e9c4f48237152e2e641e3c3c706561d3c92e8d731d8e16bc89484b122c12a5e1d38c46878f165c7858643078d08de08a81ed074e27a447f8a97046d19f61d389e91e1619f458c4d2f802e114468cc223185519f65878b130ea22c2c33a882713aa19f457c8c819732311e7308d7297f7168c69748ff843a3fda3f6c5d50c8619d449a8859255119f63a88c8088f7088c76286bd094245221dfc11517de07b21b7c5430d7107b608a8cbd07360a3442481ed15ea2cec50e8a5d162e2c945708b49245a2d4481491510642165c9218df5104e2c1c5a18d7d173218c412991b70f9a44d43f641ed822a0a34424839b0fd632f43e78f0b06de2c745858f2715d22c8453e8a4515aa4c34593832107ea1d444e389c113961e1472888f71b1a308c6ef92411d62209c48f83c321ee22246f188ff077e07b40918b99071a2bec7cd858510d61aa20f6ca45140a2c2c2fe8aa709b203ac68883530f8611ec83381ed0da90dbe08a828d10923c2c65e836f173219f456c8ad315c62b7456885971b4119f608a828d109232f41b78b9924fe048c623867d24de47ec578467d97f6442c59b92150cfa2bfa5fdcbfb1e16045468c8253175e1d4475c8631226a2f4410b8f129d73165c1e34baf87ea0c8450a8a551d362c0c6ed8baf138d34662cb8f0b24e9311e7858af7064221da5fdcf0b15ce2c3c58c8b131a322be433a85951be90dbe08a828d109232f41b78ad315c62a7c7ac86430cea3ae21b7c115051a21247858cbd06de2bb4573926f242e2bdc5788aa10cea34443a88bfa86df04541468849073632f407491b71a32424c62387cd04a60cd4531836f008a115414252d3a21621c45555093955a2fac438c8711bb521de59e8877168934661fa8f0b161e2c6458986750ea2209c4e98c532446376c62387cd04a60cd4789487781d2093c1548a2114c22c645718b4b0c86376c4e38e511c8622ec9028d131a9a2e5435586ad091e2ad406f88570d7221dc78c805103ce34645848585212534662fc8d18a59f1c8c3ca4baf9ca206fc5d78d549f531cb435c86bb24f2089410e8dfc837f12fc2cb88f7187622ec1a992c90bda1aac35680e5037e3ea295ec21d17a14ace93c92aba5ce4a8e085871ea4fb0eb45ba523196a22c94814927c9d7315345ac4e61865616c42d78c310b263982084c0d103320422729c31f0f8e2ed41b0498d8a8e14fc3dd4115931a20d408a4e099b7a48ba4c6ce53022a26345768b3d0e06382471bc00515b138264c68e09166935662118d58931b04545bc898c846f2d146238236931b045438182b11c6e26342d4923124be3ae498c87cc931b263471b81150e021c0c93f529988ce11b421b831ca4ff497c0749155254249bc8fdc675185d455682e8b4aa2a32d243a88b50a143029c970503b88222aca800c2251d221afa771c3a71c8d39ce02580a323f534a619580a5087209346944e379c6e394e5bc81149c6f382408a8701131a38569238b4522aa2c7c3e192749c1304544c6830089170cbc2454c8f8d7e323c112821d1bfa146470a923f1c12028270ac78b263532066c68c3b161619d445a43018e060ac41ca832b1ae623542d885af0d7e0c0410e804717c53026729880496f32124432498d8df604522c9c1fd009115a625f8c8089f3263455f4375865646a495e4369981232a2104c5a90ca639ca08ac11504122d0212dc6271c6e18ba104c2b1022a050c06a82090e6a096c35f864d06d21c3c5148b7b0e361c7c3be85131ede135c22691d30f9a16a42d88569135a0dd40fe811d06fd0da639a86bf1ad2085c4838f4d135a37f42d885131dc508261588143022a03541b485a904121c3c850877b0efa13e47b74209822a0da42d785b1135a2c8c3e58af3169a1fd41588b3901aa1c1410b8b050d7e12fc2c9874f0ef61df43898f6f0412454411489c71b1a1b4a2c9c2b106d216bc382814301aa164c70a4369822a0ac406a8369226a2dc431486270a2642843be8f6f02ee05b493f4369822a0ac40a180d5214240045798b4d0ef61df47b7843f15924a6458a874f0c622d1c623836916462bcc3fa8b391522296450c8adf146e) (ReplayFast.packedGroup 6 0x75c6354053874e014a33ec1bf078e30cc41a81ed0cd232f433e8a968fdb089495240538e5a419c37d86b90d2e3ea425581d72236014a1e3c301106a1f0c3de81ed0cd22b645678ad515a635b45708add0c862b6c4fd8ad10e02450c1e38ae31eb22d621e3c68b0d1a212468d8a73210d0c060f687ed161e2c7456c8835167620f459e8cbd078e0c0459a483d8d161a34424883c8fdb07b433487ed106a32f44478a9795d22bc49378cad185d223e41a8c33197a07b4334867d16a245443fc882713aa30ec6c68099021e347c5f1467d865607b478a8835111e0e9c33487f50cfa2a5c5938b211e4e1d4441389d318a64604863872307de2c7c61c835e952f19f441a83a703da19a46408cad18020f1e65683a7078e2a5a656d27d152d32066408cac8cfb20d4658867c995b48345a54c3383da1a2c3468849074e10ec8ba8d0723591fb60f68669159e2b5456985971ada2b746198ae30ff21d446fa882715a227544e989d918a6377c3f68dbd109e317c91747ed987639445698ae10fda190c6564c3383da1a2c34688491a36421c61988389adb3824345868d25aa421a658c70118030c0470a4a0f865e02824e7cc2d18a6257c6b68e52923b36ac6c747c98446449a0dfc7c915e62ce45918b1523aa283c5a089cf111e03540df8735180201e4791920725e106fe5a08a5914322d3448e872d037d273e2cb8af3143219a419e928f169a190c51b86c7139e271a507c7c91f9921de1ce91c88f9347543e4883510ee2c745878aed0f8619a419e85bf1676283c77392d30d8e376c74689c715fe394461d89f709b6179a507cb3b161e16fc58e8669067a21249698cb11ef521de3e287bd0cd2283c41a887714722ba44fc8ae715ee49bc6be88270ea236de65e8af090ef283c72b87bd0cd221dc5938b21164a1d446db930c90ef1ef43e18a0f1cae0cf40748ea10d5a1aac3e286691dc2048c746870310ee2ebe3e187bd16a23f545a44877867a21dc3218eb90ea22eba770c33d01d21c0c7708a1d14ba2d445a49151156637d441389d51afa394461d864125ca07dc24c81111f053b8619e88770c8621c475c8751155d3a863348b1916261d4441389d318a643fa72bc33d1c131bec074885307620c6c770869703ae3a8261cc10b0e35283e334868b0d1a212465e8fab187220d45074c3995de29dc6f84a0f90924bd4507843d10721df45a18b3f260e27ec4388b011f022ab2507c01b003e00745338f13004e27ec43892d11f0242e24e7ce51187625ac2f347e98f72395c3d947c9a3aa19a43f48a4d161e283458e8aed0b2e0c844e78b3d0ff23dfc45d87c912e2274c4e38c3923be283c2df901d1675283e6de8b34939f2c74346868b161e2bb42cb8f5d1676210441ec0e714ee2cd23f4d1d50cd20cf465e883d0fd22ba45938b210ff21d4441389d318a62e7441a8b248fd320f465e866925fe1fa44e783b3141e2bc49378b75185d273e57b8aa1139e283e6de8aee939f165c93790d3141d1fa697f8597107a32f4334833d06421fa489b8dbd249222ec4af89d512aa4b2433480e925623a3458447e9867a273c42787e91c1144de334833d01d23a3489b49cf939e454491852ff907a32f43348ae716262c643fc8751104e274c62992ff21ff4c1487f8696a60b1fe458b83f50a0e488c3918078a1ff2c643348b130ea22b9c3fc882713a6314c0eb81d521fe4bfe6de8b10a1ff2c6457387f9067a2c5c94883f5218e141c1cf922306f218c4391915d23a520f6346868b107a37c4424843d10721df45774a6b99a6201241ec68b0d1a4bfc424866914d620f47d5d19b087a43fa41ec8350b2e0ecc42489cf107a391c41c85f90e9e38c425f8b0694d71a343458669106a0c844248a6b164a3c9c8cd8aa707ea10f40758ddb113e20e44e381db05e623dc7d5846a94d721244e78a67107a29ac41c52ff90924bd695c843d10724b863be8b10941f34444a38c23189222441cd806320920c7c50751378642273c5a89137160d4b7e6898ab4a567214c95952dd873610ec8d652d5887a4b5295cc01b003e4ae296ac8470ee620e2746c5f900aa1c347a7869703aa072c74652d18036007c00e89a6a1ff43fc41c52b9803a26f23f4c39f18be17f43f44c5f8e1a317a89bc4bf0ff244da705c8471c154ace70580e8a4ff15042c85275803a0cd487292fe939f165c7ae45a18b4213044e75243862e08844f352418956020a8eac1ed162a2bcc59c8b23022a0cf49208b41248624743fe928f0e6a43dc8ea80e90d7212ac1108907245524765a38b410d5a1aac3de8a5914322d341fa8643101206fc4e389cb1e3239446ef818113ee2e5442b88bd123a458429485850931490e6008b410e5a296450c8b4d037f190c1fa86ad0d561ef41908597101221c44e389cb1ca2377c4fb91df172a123c42b86c1117a247410591610a5206fc24c524183da3f3658a8fcd15e533862c68ce0a3bf03b432285bc9f9b2c8c2cb8b391eba2d348ef928f169e31b43a88fcca3bf2c8c2cb8f5d169a30045a351d59fee2d32876c7c321d943662ea90d8a387208492049838676260a40ac1d710291cbe3978ef49fc716647f1440f8f1e103a84dc3372385102e205909aa03b3e5480e4c358fee30d2827c8a3209d0c9e3fa8326a1b31fd486c4e738b524c9a4b5c04312d50efe1c783be9bef))) (q (q (ReplayFast.packedGroup 6 0x3e02787c243073e46d2755c62f0c4e06747c84dbb813a36ec3468f729b7702743c18849086a3dcc82b928120fa1a2c8d84da1804a007426887811e69350e22789a892a30eb44a84ce58efe133c36e4cc584961b8a04ec7830e5e02725b5cce5003918863f88dbb104d0a762b885750db908de59092250bcd02765b582370f06375c3e585af0c42331404e80a503ae0fb492982030f123e7a04ec01d053a0fb404e82ff0dea134479a4cc59bae16c42d78f0f046d2fde5fb83ec98c30bd417c86de96d708dc3c192651bae0924927483d96324b7c593473385361ccc38d43d982f631845d54237846e1e0c5b582490dd23bca11bc23716d6493c41e87cd07b2028a630d32b1a852dae11b878308660274374878294b716bc2d88048813b3e0404e8bc70dbd1eb617f8788846f08dc3c1872f8dde1036429828c8093012402586e0846f1e0c20687b7046e1eb43974983899a13da405c4cf16d51eb605487ad0dd23bcc4058d6d0d761ae40fe8543054e4732405c7771ade3f042678a5a8e5f08dc3c1840d0f5a1edc3978d6d0dd21aec35c8fcd0902150c4c1804b20da3aaa397c2370f0610343748fd50e6e3c64823817321161f2c38a862e881b1cbc123c84f18c108de3c18bab046e3fe47fd91e11ff62eac3c186e91de63c4c2c982051b421af4255906c846f1e0c83285af17563eac8f0902d243e1f2c3748cc5081a08dc7e68247173205cc259878925f20be410d83e501060fbc25586b90e4641d458c8b2715c62d4455a80eb101543866888ad4a0eb43845884faba0ca40b45d5878305623eac2d787831f53012c3748fa8a0cb1e0c313906520ea260c3e650e1963e45fc5a15075890e1ba47e6506597561e0c89a91130806255c024804b0dd21b82816c84f00e13fee05480a70b5e1ebc3134ff997561ddc89a8d6f01453f563db82b120fe007c00e804b1f513f3637086dd05fa1e227d5cd6f0ef200727d4d1bb25e5091e36f824704064a4c7ce4a8b951613ea7c1c39f1ddd3e0637089990db91036374840d043a478278bc4cb094228ba662c4d1198a2f42789c56f0ad61b726d0cbab0c4e16bc2c98da09de71b7c2b986e0998b164c37042378c56331429b82369dc30bb41f24b6d96da12840514c858fe220ac6428e9c9dbf00947f64eb98e5a3fe2750cbab053a0a4c79880a09d1b446c20985130e6e37f272bc29b1e321c7a71ac55d247d387616886b90a76020a70ac5af249e011c87042d18d7a0b4435c42b1856205e43db9253013d0ac605280a70561382611283649b7f111441d4c37862a10dc61b4dbd942229445448b7e9adb151c3a64b818762214c5c0472f909e1cbc0384d59862608fc1424591a22e0faa29ec59b0b8601bc491849889ff13fc27e853d0b2129fe199844114fd346e32c890711fa3b3a647c2cf21b930de2358465034207a23c1c7830f9e30dc00c42af855e202261bcc37163d3206899872e8f0732f468d83a70f9e0064196840106c23bcc11282350f062124771843525ee052c64747839a360e9c3e78019065a10041b08ef3044a087441a8783162220d43e780191a363bcc10e8225074e0cb420083610f062d0c90f80df0c8635344a38c23168a19d4958478381be10041968c810c96020c3c18423086610c40d38d1f14ce46bc95c87f10c8619d44158b931a99347e28c924f0c59346e65e8d1b162220d468d8d1f10921f3c00c8435107619a45a18643167e4ab46a5c7010519347e68d8b11106a346c90f8b450b2e497433a882713aa274c7288c3b18a631dc4728b430c86488c56d8d4d068635f268dc7cf186e0062640cd1b0e6e144c640924f1e45346e39b8f42986f10bc199839b2296094c63e8377008e081461b84051e312e96222910c8c9b165c5d245818c9a1604600464d83da0074922864c9a0f1d047434d0180fe3402206c6bb0d7a15142068d0180fa1d32658c32d043a468a656c07d044a2f4a4d5c5631355323e83a87e699031cdc28992e71e4636fc90385090c5e05ec8164c6f8e060eac7624c39865a3ab47fd8361044a03fc0414c338d7e043435d4c2f86463e12600c09b151e38d25fbce1d054d2a5e1cf8ef094e70ccc1bb488f9a2631bc088888e8467130411949cf897e3c5a4b1c48f09c5241637d886c911f19047c2483d8b62375a322c6450cfb077c35141ed83da0cec0bd90648c9b05e49298581814a1a341588bf6878f17e43868d4a8563146c2c041ed8efa0a848fd851b0e4106fe6808972813320ac41384230e9e35ba029c7f50ff22d4200cc1bf00a62c545918b3915e62b7c2cb8019169e035463687f901322d040f68b4d0c860c048a18955120a209a04cc05300322d3c5918af3037e2b7c63680d501321fe458a859716722d34321838f11fe273c4aa89d303ee4b24413882b021e2c143a8842316820df45a3872d0562329200cc053037e2b7c5a0843b06560e3c6b98253007216bc00c8e5f1cc10c063218c2d18a639644fb42b184461c1435e88ff1d8a12844b141ed8e6a193476f82b10d7d026676f8b4080a706fc0f6866906021ef441a83c700a62c3c58e8b3b107a2cf404c8c2d18a627dc8c0848f0e461ae437d8c8f166902664aa89d303ee35644154053837e0f1c1d38301106a1ef40f68669186619f45928b511686014c8a88baf104e1c044ea88ff1876157c04c8697021e) (ReplayFast.packedGroup 6 0x129c5428a05148a2c847f988590b0a175443f86a709ba139c5be88e303b612e425e804d16ce22740d981af154e0c9c08183a5051e05440f5897e950b39bc0878b6292d32ba457884bf0b0a365426e8631091e3f0a12ac4bb0fa226e46ef89af189226dc5dc89b118a61a343458669036e2eac47c82551faa37c400d92d1003a466c8438a671fe621643fa8969123200ec0138e6f1a1e12dc45a87d90b0a1f0c2d18753150a1a9a12ac1b70efa0b5c25d8bab11f21a34345866901b2180c3e889b1136e314c4848ced2206252c12a89fd16062b44572887f10b20fd41908ddb0a0e1fd445986310e46457496689a7017e1c6c3d7c2892601095633484bb036e2eac47c82d701b210f43be82551bd61eba12ac7d1136e33b4881894b178226e46ef89b11212314c24784a704aa28145228b2115aa3fcc42c85850baa1a9c26e8b7d097a2d9c0d981af115109563e889b719da440c5e089b91bbe26bc6248bb91c3626c46298bf5097e39bc12e8d0f09ba043c3e186d1045209541bf879123cd1ebe334851501b212ec0db8bab0fa226dc676910311f20b5c4a58bc11362314c3be868b09aa1a345178d5715aa1ebc2834d57836e036434584d5145e19a428a84bb17561f444db8ced220623e416b894b178226e46ef89af18922ee470d89b118a61df43468bf5097e343c3e186d104aa1ebe39192cd0f5d09563fa8507100e3fcc42c8add07ee161469b84e504aa23ba5e0c7d11372377c4d78c49136e2ee44d88c5313f228e45748af1159e3fcc25f8e6f04ba343c25b8f2f0b0a1d4c3df87c30b461a9c3ec8a85836246da4a5c7d11372377c4d78c49136e2ee46768a5d160e2c945a488b5097e39bc79785850ea613943b0c6a7036204ac43544bb8a2a0364346868b0cd206dc2d485b5104228345428aff163a2cdc0738d950b0a0b5c0f6877d0c621f4447c8aed136226dc4d789b919262cec3fa8c531212386c6768c491bbe390432385d510fe12dc353894b17823f0c24784dd0976218c3b081b3036206bc3ca85eb10061f1c1e64bc1941a2a14440892116761fd456c852b0642141c391849b09ba1c6c25d828910c606cc1e54bab8d1a1a2c5b2c1ed18011ebe05085a91f1240da285c39306f106de28a81b7168108e618b8ed6836f1ebc11c86530a16491c06c81b7022a3dd43188b4316ca1c8c4d4c2250d7521de2bc8d568f5f08e4329850b0c4718c494e450b81b206dc11c8f750ca2142c32984350f6e100c71c833305ca2e0c7178787052e18742b98fcb0145142e21a884b10750f660bc8c00847308e40db930a861f086c35d423981b221dc06c81b70b52189c3148239061e4b6c4d28da0861f10d45d5817302f21ebc4d48339003a142c8094239836e16a431380a91742029496d85a9036e189c0548ba10a2a3f0c21e82ab0c5203641ec81731d4240dc2ec8e1d03e61c3c0a7814b06220c3c2318f31178226a46c18238836f06dc06c851502861a3434586230fd31dcc42583150fd134263a79308836f145406c868b09aa19a40db86311eea194432986151f962d046848bfd168216a46a08693223608946d189a89a83367c94d4d09836e185c7ba868b1a1249149254d0981b21a2c26a81b70c2a3f2c3468d08836f145406c8b41036e21de247913a8ac70ea4762452b95b20fd459d41b7836e16a481b92c70d1614ac012851f0f9a14ec712452ba06e14542d485d90c0203dc08091c7036e4b1c06c90ff1c3a1c3c2258876836f1a2c0db901f094e12bc8f4856302e6020c4d4821b248a14aa0dbd0370a2a16a42ec860101ee0b7487f85a905ba145406c868b09aa111c81b85a90bb2180407b81b7014123e64228e748c473f548d841b78b521234311850f07ba0a4c6a0808281b3036447c820901b2459447c8e49036e1dd42d48b712646134408686dc91f303642d487cd0eea4594345868d149623e478d84d125e60434069903684131dd47248f751a7e0ca405bc43f016d03662d480d920ca1f34104876b1c79082610485a90f9a419406c91651a02189c31786551eea38cc16884a723a534067898ba10d72340470e5065a2ca14542d487cd20ca18c4329832b253d419608685a901b2459428a932325b640dc2ec883f0db218040a791c0821b1ac40864da1a64620fa104c0d9108a082206cc0d90d161a346d0908b1ce7212c6cc48f98d161a346d090c9094e419206cc5150d161a346d0866922ca036431886531ce6493428a866901b218c432991650d161e0447c8e73894e2d049238bfd0fa226c4629880525361c8c73986be97fb2d246ca8b0681b31a2c3468da121161e04345868d22ca16a43e68bfd09a203649794bfd8b52129c81b8dc9090e4b1a06cc0d301b22ff2893c0fd1dd1445e405801e9a1349342238d09014143fe7ea89a8861f100c18784629f133e242ec50c98d1a1a2c28a82d10d7a41947c08e73044e3f545e78241131d422e7ea924ca0eb2d046ca8b00a0cb1a2c3468f349dd30cb4774840905860faa82bc8471f6d3fee22592b69ff302ec1bf4fd58d161a3400f4fcd8d161dec8fb4fab8e721aea7b9c0f70bb92ff62d49313206d2a6e3808bfc8a2b48cc1298d150b523eac34580a30a2a3dcc54d4faba33a34544248b7908760e6c41c8f0726293e7e21d839b1ed90a36424828c9a2b21243468d149f231de48644f3589a2)) (q (ReplayFast.packedGroup 6 0xf040fd4237943a104447a422d8fa226c4616859723be26bc62489670982130c82489b91bbe1ab4447915f0c8223d20a1c6430b2e26c44d789b9192630b46248ddf1c8235344b3904911ca1a7c351854f09e1031e21081ed009a083400c8d7505ae19a43018a0114f229045858b0f162e2b9c3fa814316261f444d889b7135e324c629890917723124720887f116608b42618889018e17ac2ca8bfb046e35cc569423783d601340f68ae7162e1df42838ddb0e4618c48ae89bd0e360cdc144828f03f62af2063c10f018e06f45b188a915a508b65208a010bce17bc3e18bfb021e1b441ab822d1579050e026842103da2b9c6ba8b170fea083400c843d0efa19a4425831502861ecc3dc87230af214bc3e8420d809a10846ba843d0efa07b416b86691ce6083452c8a9116462c545a38b4d0c86092c6e484b3046e271c4e58e511876377c6a6844b0d3e1a8c06081b1024a15f46c04237946e0cac95f87cc841b39cc02684211aea1df4334820d16423c9c6ca823715f5083610684210efa19a46e484b31292259a106c4211ce601346ba843d0efa07b43348a0114f229045858b13162e2b9c3e889b1135e314c6518c4910fe092c6e484b30bce17bc5fd810f048a0d5c1be8ad3157a0e041068bdc817f165c3e889af189202fc86780a10fde123c517458183623602210c04d084214563c188491b3110865a08515163d0686232846b20da446c16981a1084114be4d889b918a6377c40386a707de3fc228ac515009a0b5c33483d9251e14ae5288b35260e1f444d889af137230b46248ddf1a9a41244b386a3024a130c0d88fae8a2b2c7c5a083d90a2a1f443c08669135e31244b384b30dd6331228ad0c51ce601343348b3f260e41d2278c1b1024a21aa225c5970bd10f660268b10848b0cac7fd4237849634ca104cb031c9a08da0bec4f11625013602692c302fa4c2c026417d8d1a1a2c91c93170099034e2258245066a0dfa067c39d00aa3562026c04d095a033c069817d04123dd41ec811505a10f6606780d302fa0f643298fcd0b010f6612a80ce82fb034c06785a916e244d4314851505f6220c0be83d925b61a4c04f417d814a07b40be451581a6102402640d3819e14bc06986151eea19546f58f1920721df495140d38a5e033c2d480d305f640dc96385130b42020a147c23f2319034e297852b0d1a1a2c02685150b5217642fa80d31a0a299c6f8908721724ca4190828e8b1f1c1464840d3819e14bc2d49037258e146c3e680d30b1d179659d8ad90d922bb2297c68d0d162d94067452b835e033e8c4804d095a033a28fc6eb05a1033e28a8b4122ca14ac02680cf0811073e4d281ce89770ebc77544098b52499c25e40cf8a2a2d0402684ad019e18c47ba86530976102492382250d7e1c8c90d44098c2e19447ba804d065a3ba489384090b22174c28f44bb8976033c295c6530c45147e346868b1faa00746fb44bb819e111478640cf8b5235cc02684ad0b5242942fa928f019e2b6c5a18aef155a0c841fa828f870e47920dbcb4915ba0fd457840d98a562bb2067c5a9009a12b481b90a50bea07cc31681b70d1a1a2c22380d90676033c6438f2c81b312b481b85a9214a17d40f980d9170506de346868b009a3f5400d80d90a3d05de29785290d3d036603f84a90b5217647a49036809b145414784bb01b2013408a81b70b52179405281770caa3dd478c830f05a21aec2538221135a093484d4177a26a189c314851302da05dc0418f19061e26b22f2c1b70b5217945b8877b1a7e3dd22f2c515051e01340db82551edd163e6d380a0851f01340db80d90a2a0a3c3b281430bca1d842c7872d20ce21b46568ec70d761c6c5af83d71db6042a2c7c5a9014e1fa432a8f750ca23b04825858f0f6a0b0416582c916f6368c04f47e9a26a189c314851302da3b049624761836e0a3c3b280d90a2a050c2f2872d20ce3f6c35d871b0f6a042c1898a28839f073c41f45e5836e013496c45a1844a40e2269c6311f8512f62d485e4851f03640db804d051e12ec26984bd0b4213542d48da71466475a2d0c74f022a039c968801b003a007c8cd8027097e1f442c291dd136d134e02681b701b216a45b885191d56194426944bd809a38e225dc28f009a06dc5d88327086a0ac47e68c00864f194c39e927a852b222443f428f809a06dc12ac77d1c71013634580d90a2a01346828255168e050c3f442558a2a0134582858501b22ce40db8d0503da2bcc59184bf05ae06bc5a68a9114b2286433485a90b6a0a5426e8255091e2b7c7e186311eea18541478f5e852b24bc4968ced18a6312412e897510fe17bc3a98a430d4d09563fa832104aa161436386490c8e12fc26e84e5052a271c4e089cb187609746ef85ef0ea61d8214ac5d5114d095635585a0809b06dc961804c835f21147c9404d8d1a1a2c12a804d151e2d8a026c4bb0fa209544d88c530cd206dc16b81ed11f2252c0268ae50fea06bc3188f750c2a2014147c7231ea506be0db81ed0efa1454346868b0b523f0c25381af259a269c19880fd0bb61804746921c835f151478c86b7020a47f45079270809b19a428a84bb05ae06dc0f688f912961df412a87d1136e33b44d88c5301b216a44b487f5009a3f0c3188f750c2a201414a87230e3901364a587d1136e33b488189b91bbe26c44848c53091e) (ReplayFast.packedGroup 6 0x6a435f8d838a86120c95a80829aeb16ac25385df0b4e1afa4d5d15d1355355e0148b2d25862caa6a1ca8100522a622abcc53185a1fcc2cc9077100a16ec15f81910a624162007c7f3001e030c7f18bbd0aae14126a0cb65139d0da63f8875106d219d468ac7c31be934161f78620998b2d443378b30992319bc5954c479b161c625fccf3f16a12fd677e8b2494b716bc52d82490d092fbe2b68a0e847b16bc2d88049047a1a124d9c67500c62fc44b342a9855200a43f4c9b30fd22c2a5e8c63b162126ce3f489b2979f1bbc5f74bc79c262d448a88826978319bc6c74bb78fee2caa5d5d2d701052e7631b891d1cf52dfe2fb85ad1ee52dc67e48b3296cb24b46248fc896bf08940414a8583fa1a1233ec6390cf9290e48b8b310c662c5a519c6f70fcd27be25989ee94471bdc7874a0f83aa1a424d6c8691256165c82485e71b02003c26349a7a48649024b4cca7225e10e45e3494b810623f474349458f96123248ac845087e119a07ac0f5211d1ede58b8b25166218cc673449d893a007c26487b691f31c14474c32b1d89229e25585008ac71c1419585628d231a4401486969107151c33047ef83ce3b6206ac02901a91d863f487610b791fa62cc859716350c46120831105091ee626687b78b1213ea3c3c7d116991e0659689ff16410f3e37c83ce8cef18cc33586768ee7190c8634761922e18cc598468d9cf2090c51340e1870e0c94070468b8dd61ae233bc9b1135e26e46168c491bbe35547c3869f091e288a339c3a706563d1a311cdd30bd516865938f5513f5164e2cc8b328a5f105c42788188a570ed482a447b8e1a0eac23d451580522baa285c0290e42081c7958de50152029479c44c39cd23d32243c0291689112e0b3906887b31bb46f941ed84422f4a05fc725204d02de10e8c32809b07949764029809a02fc0f680290f060f643ba8fc1016e01343c184cd009a1e0c3748ce51de62f44129859287b300a468a83d8888f121c26843d987b200a4026878303da02fc660923887b3212401441158e861ed201cc6e70db900a605f804d00520f6401c8e3b003100e60148115087600e208ac04d251e0f6401481ed017e02dc21d8dcb107e1d3c08a8b2523361f444d88c530a2a2e7208ac44b022a14ac22386430a1637c43e889b1185a439c06f84c31542344c5678d73071e3982261c399023a07940aa8f6d1d2617ea223c59715ea299c5a487d1136226dc6168ca31772111c28a84c2888f1ab434d86cf0d9a2b2c11484b3088e293a261c59715c2477c1908e1b035a297450e8a950a5e18c4320913523a6397c55992e5070e03ac5c78d91091e130c1f8820b122a413a297cae1177208cc70d8a5d143a454c5ca85b71f0a161425f91dc8a572cec576850b96ba1fd4180444b940229e45858b1715ce4ae45878b130fa226c44db8c53194624245dc885910fe08cc225851515a5112e45981ad0fea2904500860306420fd46ed8631226a474c72f8aa5070e333c5ee885702ce07bc1e842b58baa0ad486c40b79c921dd405b4447a26a384451743d9805207b405f83d9088a00e41588c0087b300a40f680bf088a0ccc01c8ebd128a3004483851302f218aa014cb41251e2c7c01487d1009a491c58889b1185a314c5a1930724464a6c6a683ef071e0cac5db402987b202fc432884b087620fc4d2928f0f6e00a459a87d1017e1edc0f6883f0f0e08a43a7804d136226dc6298bb91686483c3678b6d0f7a401c1024029866610ec0148d7687b307b405f88651c721dfc223844b07b248e4285843b009a14561c782ab188d142e3218d40888f300421d833302f2111c5fb82491cc513c60b383d0898723a41a883f120e1112e9478b42888f05e422483e688430b0c153441184460ea41af4237898608da155c32b05550f06897824306d647145e7436b8486263a155c11d0a150916021803f06d6291211bc67312cd08b6021803f20822912106c49716fd07b60268515017e095458f804d041a08b400c81ed168108b605f82ab017e095402680bf251e08b411b82d71fb21d3c5a18b3f248e1f444d889b7185a314c70d930315de21640a185b70baa0f02116c0bf088e08b43b9883e845b0134947820d03da08b416b87d1136230b46298b35260e2d0c59f82450f7a201440481430e4a1c9c7b383c18cee19cc6de424583da01343e889b1185a2a242cb89af1892239463b89b71772386c05f82d717f23f643a7823319520914295432997a6088404142458cee21a45b389232216454c34c82b9202108de9708fd8845b01340f68b10841b0ca405fc04d0d161a3405f8fd50136006c00e804b041a350c3c1420d8d1a1a2c05f801d1faa006c02692b91a0a4a3c5338c011be20dd421d9087252e12d205fc421017e01343c1877d049638aa092c03f1b01031e37b8f90817f10840f6804d087a35d41068019017e2c943e889b118a62e741c78e351ae502fe21080c703da0134106801905ae19a405f87d10c86165c4d889af1372050c6168c491bbe1fd46a68967209223947ca86a315da433c26181b1024a360205fc669084201346ba820d03da006406385970efa02ac16b8b49152a2cec50e8a5d15ea1f444d889af1372252c6168ca31892377c26c8967209212cc26184c1021e034c5b18357017e2b84565832123be0e14807822d12be08dc32090a322be)))) (q (q (q (ReplayFast.packedGroup 6 0x19ac55b8fd91fc625cc7f88acb200e03a455c84070389401e4228de11cbe3fee7b98838838b2b043358ac7138a0b040ed81c50d46235c06d80d10c6218cc55d919915793fc64e389730c6e1fcc35188091bb6076c1f782c115713f8e61d8fb313fd3f866cf8e9c85830ccc2318ee105820f92770c3331dc20c72165c46b08ce3f64165901705de3f8441c8acc9fc33f640028a7315713f6621d842f159a001455c4f6381561dac3b88a0f1ed907d6356895f03ea1b426ccc32f1b31220e40d888310311cee56a8f630cea00a4571425f8e76097a7dfc4b31f7d27ee33589fa92b7256c3054fd5804a4af27e6c4a501053efe3a78fc09f7316cc3494fb183ae1a426a7c7031a9d0cc61978331013d3ebe07f839306c13ea607c809e9f1b1d2c4d444e989d247d27c4c10f00913e0641d88391eff26947b9c5750d213dbe4278ef89ecf2d7c1af4d99865a0cc46fe8483013d27863968fb8833f067c94c425f8e6a2ffc40b81a901060b3c6cc825e8e771cec40b898f9786150c487433b8676027a275c39d237d12f664a8b44825f272470d8c93156a37a45a78b091696161402c85a9067a27841c0812f0dee33e41218303131e1d3c275412f9876390c55a8b3d097e139426e812f091e17bc33484bc93c3324c55a8de9169e390c47b8af707ea0c845ee834f0416037c2ef848f09ba12fc4f08b3c9ebf2d445998bf91cf636ac8054db98be636e276fd0b50ade1c6a6a5c2dd0f9a3fb419d84a7013d1da677986e10d0a495c76f47678ece1da400d4d47909e352c5848d47080e2bdc20b88351ef22ccc33586330b3216d44278ef9180a2cf47e48955185a25742dd8607168a123c281890e9a8f213c80a4c058dd23efc60247898042351c85f85730f113d4e0e481c706fd3d3e3b487671e9b10e400d4f498e3615bc38f4f3f8e361c8429d851c9e7b0e5c63e46118bee18422d0c7830b4218cc5994f399fc23f22798c84f18bd3c9e4a385bc9e3b1d447c74b9f973e3e8a640d06d109e320266bc66f19ad0b1e1f382c7033a020a07dc0fb013d0a5633d82949e37487c9584bc7978e2cea787c11b06f13bf661d8e510fd21d8497e4eeb96322c340be87fe9dd30e5447f82231a520cac09080169dcb44fc69e4edb894e1af276cc6bd0d7615148014ed7a2b207a2468c5af11a13b16151911e9d571d74212882893b7276c73d443d887e10f400d4ea18b5a16ac04f858f895a163a74bc6bb0d72089425780829d1b469c38c907f0a1a006a743c29d1f0139fe0548777226138ce29d8d8b1c6535161d1832b1a8939d64028b509ce719bc5844cd39df6201a2e0ccd30b81379621983e485ef379417b8e698866006a730c27908d9393636f8ef30f1138f62d885af013d38ee7ab88269c6b213c6284bab8656028c2a285471c6a0e8c5d58025042a223478e87cc9c6b03f42d685de97570cac05185450a76027c2d5848d099e02868d4919e813f027c05040a387463d1c88d8baa8143028c050801a9c671c4436e4e2f8c02178229ac5350e313896836843308d1325612186f3192931962da87fd1bb248147288c649bd72c5431d8b2e9b9b1dbc3b6801a9a2b2d343108b4e995f119c2358ecd263932a6160831c98cf3dd48824c5785021c82604cf752511300641382eb10552e3637b8004951f1c146714a678b0a18dc604494d8e6a205c35c8543129926f65328a6915223a5c53a49b5889a006a4c9c5450bb125ee416882b0fee1d44596409d8ca602724bccdc5163924667a784fe911f308c48d90348cc71a1424486e0813721041d3852f082e463c04d84170a5e0e9c1bac8fd0d66198a04dc09b08ce20ec0d18f3c813710fc21e909508da0b3418e401d82ee16ea00dc01f003600740258993111e46bc547809b06ea421c48c878512f524662178b8c921f1cd4487488f80763dbc00e801f0036223c4de87d1136230b40148f8d151e007c00e809b0036423c70e90870732399485c488f911e299c600803b1ede1f444d88c5300523e34547891316c64ca2447c1af24710c9e6578dcc809700ec7b787d1135e308c02591af003e007400d930f085e108c4bd87f91bd5039e1e1886b0d45012e547809b2105012650b867f1f6101162cf87f70cfe37d201dd2dd18ce4b4400e801b003e315c01391af008a039c3a8801b003a007c63392d1008a00ec07340458dea012201dd19b235e19d463392d10d221b0c193882713aa01146c6803a808b466c62b801d003e006c02580450b2e26f42f9870109fd0c9e00f801d00361fc43fb87f9136a25e491c897b0f0616a43298327222500ee8cd82330cea319c00e801b003e2a3c04d882713aa274c7288c3b0bd600ec5f190871efe257c4bd831f085e0dfa01dd2d12336315c00e801f0036012c022891900762a3c04d86ad0e0213fc2fc85f3217226f44478be3210d319e8cd801d0036007c62b80271c4a039c63391af0cea1d444c48ca90f7a3452633c01d0036007c62b80271c4a039c2c28691233600a47c6866b1f92256461d8e1b12e61a7c3188c67136a21046d488170e9e4b3a712c01d003e006c7d44e1d88760df2708c6ef2031315e5c08a8f01360e6c1be843b18fa2f8c62b4df780fa0a6c73f4df190a23b926f5c0632335376658c864316a1374e37b832b1e1d368e02b85009b4337643e84d838b4e06a46c14d998b4e) (ReplayFast.packedGroup 6 0x1c8c7ba8bb7025e21545a68b4f15e62ce49398adf0ea2141c4e08c23104e20a40b8c669084633f41cb8197195d04be014812f15da2cec59e8ad901b248540028c8508460ec48868253013d04be2d4847f005205c492f8af716a22c9c5718507025e271a0b8c5a908fe00a40298baf02e238225d7c75120522eba723cb5120522cec8a88baf964a2c1c5d791389c132bdc572836915d105c63a885a908fe05c44e989d718a6386c2838d3915a105c62d488270cd233f40b88def9b4e027a349c5a91dfe1a4c04f4dc9a5d22b726c0c171013d302647f8fa906c1014e0298f0b15e92ede2d4851b094e30225bbd25323562f3249ec33b0f99187e28c861e922b175c7048f7486770ce419d40bd80361ddc05e47818a8e119c23281a3059a020a2aec66b0aba023a2c0d18f0a8e2062178c2f122d9050e4d78143184630021dcc2bf1ed10826081918f074a2ddc7488e6682372c0c0c28b4702462a3452a811b166e482c104411b873206145a381230fa2046c4d78b4b189200a421d8b2d0f023e1c08784b31c3a31f45b18e7706f2092c5788add0f960cdc5318581169221146f08fe31ed63a1c62181e51229046e33a8399030a2d1c3e889af18460ee4087811a877331f4578905d0ff20ee208dc185168e1f444d78c49184619d41cc8bc50bd617bc3c0874f0f7e165425986dd1b9220ac6a4810d0846046c63e8c4b20b9046e08e811b176d22f60878b470fa22f144d7874f18923a5494145a3884615ee6638062832b06340ca86a2892f0b1c24b8b4900522cb4091908508762bc48cf858115b9125e0d78b3e858f2c0c9058185168e2cdc0918a8d14aa08263e889af18923f2459680291696023c68785ef0f7e1f0c2d187290fa226bc61191c3180206f46c041858246082459b8b9916060b1c3c18b2d164212fc7c389551fb2213c0c2870319962cfa0c2c1851bde1ac20c2cb3716262c0c3c18b2d0c6612fc7c38955185a355424b8493187625cc4ac8bb912ba19ac326859914aa28545de81f5030a030c42b88bd127a024c2bd902e9bdf01c412fcdef04bd24f64ae8599177a181c0fa80c31279381e08086550bb52dfe2d5865b1cce1cf496582991e921472358cb490fe6381c2aec02916590b1e2fb86b116fe0b1c56e81030f1617742d5821d004d0b1e19e86b116fe17dc1d087eb233a2d2c381905d066610bc59f855d1e320b1c7e846b18bee0e8472385f707421fac35a878b15ba1c0c5a580050d622bc23c5c10325191ac610485f707421fac358870306661e2c2ae8b3e84a309444ea4cd78c6e335a2aec33307420824784855c8f17008408d80168abb027c1518f490e361e2c30f855c841308247f0c3b3202108267f0808f041230b44b889471ca23fc45a58b21024629545899225202a213c5a45015989207dc61187f11c82190c0318c0119121a8c0de886aa0270eb4808420987660824808c5f709211d7e04880930ebd08267f8884f16922c8458989f71fe2213c74d8b131fc2023c7038b4916422e64374830112aa25c41044ff1874245327f1c43b10721b643bf91c123593f86424843b20fa2cfa7efc43508cd3f665898b2d169218dc5468a15185a155c3b04f6399f211548cf452b8bee14aa787c46d08ca072484a4bb7a22e027a04ec39f20a901c60388029243e492404e902c80e3164c7838071176d3c1e7908b4280e321040388ef5086a151c6404e1580e2399c3a590d0976f2edc5a2420d860a08348194dab8eb20ae269ac7cb1445341e6d5907694cf1fcc5334cb58ef61df400d4c839ca231d65888aad1656399456d4c3795562ca47ef8ad896f30de41bb8f07004209325b6c01b023a10e47b6498d96f202ac7cf8771141d21360ea912a8fcb2bf42cc8af88f772c9c2cf8b32823f399455340dd81ba027a023c11f008d164e57787fb165513be2c98b1888b3213437d873f09de1f9c22c881889df1cfc37d884d0f761f9440b8819131a06a4697808309de0b3c69a4ab79092375254ec9b5107524460528c3689f31bf468342cb86560de464181c71dad071655b8387070207141658ac109f22ae40748abf087616045658de120f63d8a2c0c59f0cd61fec31b889f1bb6271c4e08c3b123631d227ccab7070e2a7455f82cb158244b4087919285972adc1c38a9d070200a40748ab9066610bc787802901d22ae421781c5059613e445681730b022db456245819d822b1227cc2cb00522b3455b80e915720e1c1f7906d080e2b2c27c85811fc11a5e3da845d0f6116062c085131589160639185a90052189c31680650d2e15d41ed871d158913e63f88abf0cea29a45188abd09f2190c40489c71382272c7288c3b184632246ef8b95209230042c086a285972adc01480e9157207141658acb157e2b3451889110ca23a2455e4911805203a455c842f0666411c56242c78a8e169c16342cb90a224420e2cab7070e2a741c08fd9038a00a40748ab906660b2c5658407138a05cc0bd8ac51d7a241c5b98b6d92ae457494b480b8fa232d446b42cb87022adc1c38a9d038a00a45668fd901d22ae41998abf0cea2b1c3f88db11586054c72f912d06ee006c08d8249252e385440582cb0c86129c55e42cb9b2a2db455d41c595822adc7ec8abf0cd607141998ab901d20b2c5658cef1fe10b2e7ec88451bc220e42ba869103ca0b2a0e2cac1157e)) (q (ReplayFast.packedGroup 6 0x40ec5c98bc68b633d544e390d51ca21b2c87042f1998a2f1a129c09522121c0c0b887350e5a1c8c1468e1304a60b6616c8b4b166e2cb45818b2122c63a7c73d42d99eaa0a5431b8e7b1382272c6118ddf0d3e161457f8dc516110a565968b3316522bf41b48b1a832f2b5c0028aea812b1cb439a87371e320bc404a850b01f21ce416c8197245a03a47738e0920b9025639a82f101f21ce478c87370e5a02549168197873610bc5c1906d032e3b8423140958a161cd40b882f11c2603e43968723012a2b5c7ac8ad31a7a2704611917a812b142c17881710e5a1c8c04a8b99052a1a642d88aaf0bca2cb234ccb290bca2aaa2d8c1710e6a00142d885950b32375c57545b18ea216c22f2c0eb1dc916c63808e131eaa290c8a18826852b02545cc82f101f21cdc948839b170602ec63e40958a1605c43968723012a2c4c5878b0d15f21d4453340958e5a142c39a817105e23c643918094848b061455740959c26290c40289c71392394470d824501d641cc04a8b2c848b384c52188051396377c1228294812b0254594429595460a547ff42459486384c0c082448ac3037c8394245830a272c6ef89c11846271c61d91c31eaa091441382eb12f243541e188c510d5142e17880f915c6142c58487350e5a2d2c0b887231ebe2c9a285c17116661cd470987231d062d4458c863b173229ac41e4095812a2bf2226cb3b16622c944fd8b06868f212453b883710761dec21f803a85e30bc417dc70105190bc685882f10e721cdc39a872d0bfa0e844248a7708760c740d042f1a16217dc17d87cb0b5a16ac04f8347051a1f743f182f1106e20e4618812124ea15b4222910e868f1df43bd90e5051a1f743f18b7910750bee85882d901f21ce46eb87cd1b4e0cdc04f84a71fda1f7417d877b0e2213547e542fb8a1620e428b91ca85e302942268839107e1f7c5bc42d997321c042f984ad00ae3b2c6dc40f9865603e214ac66f155103e639c8f190e6e0e5446a900322364a941b080f91dd1094e5a48b51164a2cec5988045160d06de23682f108cd05c600c87371ae616c42d7809f043a48a2063cdb1167502b60148019170a1ce478c87350c6237642d48bb705f604148a486b717ae176a00ccb850e7200642d4804b976e009e1298dee80331cd45c28027009600645a68af315be2c54558864310e22c8a00cc0290e6a2e14056922d0e461cd40148b850096006437480ad00a605c49378ae7159e2a8440280eb138e394468885c30b2a031a0b8c029015a03a2063cda71fdd02f63218d10815b0064025809d0bfa006439c8b850dd202f4063803b1e2e090c527404b804e00645c2804b015a0366327802924e502b6025802700522e14939804b00321cd43968b850dd202b205ec5190eee315c77940ad830a00a492f922d2542014c33a80e9252249bc5728301068d012e013801900521cd43968b8500a61ce4391804b015a2d445a68b17078e448406380bd01b200ea05ec5191cfd02b639a86ed049e048c014872d170a014c78c81810e4640844e389cb1ca223dc6ef80ad16962d3c57b8dd916320f1c59392051612123c2c286bd22c2082c460890317b902b63918735170a00a4029872d2042272c6ef89c11846048c78c8181015a2c545738b1314820f1c585817d15f23ac448f86750d0e291a056c7230e6a2e1401480530e5a40844e58ddf138215844e48e1b0dda093c09186c31e3206040b88b4714b22bcc0db8b051e2e02b47c88a4f017906de32185851b1e1aa433d867910d61d64212879905b23bda0b8c6430e461cd45c2802900a61cb481089cb1bbe271c72886ed024606141e3823d126a1f3418f817115f645fc844896b171105c64e58ddf1382308c5c28f19030216146c790890d5219ec33c8a4515d2247c435404b80522b745718ae115be2b4c1e391810c861cec48e8ad0804f00a439a8723004e2b8c570902315a5009e01487350e5a1f3c42a8019170a014c78c802716a22bd458b922d06421bb48978ca71f2215cc02580d9156625a40f1839711b22e3a06cd12f0966090c59289b3084613aa013c0290e6a1c8c5c280531b3e408200cc0290e6a1cb45c287391e321cdc3918019004e03645a481b71d36368206cc05303021c8c06c81710bca2b8c5708295159d17963e889b9192e26bc61189b71c3626c4629805320422d4452e8af5162e454448f8eb10f2a2acc190838700562e3c1f88c9e82e32aac56c83870bc903663918171161e2cec2df80d91b4105c639181710d322bdc6ec8ae307ea368234cc1710f9e215402987231406108c34c8381075e04dc9484a038ea2332234cc72303ce0684233830307de280a0b8c7cf10aa014c3918b5122a248b43e889b7135e386c611879710520c0c1d784230341009e3e7802910aa014c7ba80270d322d4459d81710202496c5d741718f9e00a49168b3b16a2014c6d8817124ed1a660148c8515ee2bb45678751195e2a849348de91bf232844d886991c9d32be014810124b63822642c02925d22b8c56c8295946a27d4536812f8fa236c44d889af0cf2314c611891f0529009e5a48dc915e100663968b850e7200645a387830b522edc6d38253004d006639a8b850e723c640978019005216a47ba81011c0e496c2fb8b05169a2d3c59c8369164504be0978b85003104be01487350e5a2e1402987391e32) (ReplayFast.packedGroup 6 0x177c6dcc4af127d2fa632e8e6711fa08945f483651b6f0cc46d0c4a70d7d2fa673382250cba23f42eb86be86ab2fa41aa4d978cd63ef44ff4d6b8c6e42a2039c0810e9201ca6b0c0e91b76024a69ecb2d048a399456e4d278c7e2202688c7552125263655480eb1619244672d80928ddf1bbc429839b12222632340c59f0d02044c2f545578c76155a664c64918b1055e07a897f02ad065607b8156819319ac31b89b1135e26e46298c491bbe202415f895d0b3e17ac0ca86a31526257c30581b1019234741de91d0995f18fc7594c8587de40aa50bc4231bba285a640c0e90125319e2478f2498af1a248ad4c3190a63eda21bc4371e9904fe195813e9823212c3b58dd4980b1004196840b071e10bc63e837714ce0fa417a82030842224a533ca67039a0082533d28b039a008a513ca2706ed173637680d48a2b345c3da40938b9a213c049905f0a29173628a80930dea17341468af68b9b293c57a809317322a8428a86f50b9a2b9c5338a7114722ba490b83010cea450c4aa897100c630048a383c319b1024e28a86e9180a2bd4608872f15e230c457b8ae50b9a2b9c33780929863145460ec6e9051930465778aeb14b7296c013c171004e130c35d4c058a2a1ba42e68ff715dd2ff62b68fb092f30c044b8472f8e5e14522e7c853180917364bc8a670a2a2bd465e8af10b9a0ec48618a3f15ee2b94574858521120dac4b7874f18462d622e6ccbd15e2145437485cf154217345338ab900ae2f94572804f0b0a0a3457b8ae90ed2422412489731fda390c87c4be58dd217cc25684fd0a0213345e345cf9fc214522e6c5cd17ca173c6b94be5872a17341958361095e446a2e6c3950a2a2f942fb8fa7020617842e685dc97cb1454537ca6f17c705dc6b94a6f872a0cac1248a6e8b9b0cac2e687df1cc60d82537c37717c6074e0e9812094cf299c57a884f0c623ddc5774a6794ce2b9c31b8aeb0b5218c457780271b4e44d428d855f14dd2d6e01391350a360a74537c0650d2129ae0fe822694cf16d43198a6724dd288e0bf8a228a9b44d419887cc8a2b1454573878315d618cc1cd851515ce2d6c5508db714d61c043c18aeb15da27a457b8ae91eaa153478e40938c66363c4b989711ca2314c4ae809293f718cc4fd4a6b9b6e14545768b5b14d617f4858451595da29bc55c839b197a33445788b5b154214545724bd78e02338a5e3d27f19c514565748a6b1a821452537c703152e29bc07e84a70d7203e45774a6f95de094c53786b8976f18dc5c94baf8e9e40325c9c66b1ad63f225bfc5f3216125e6427897896f327fc5bac10f1ed92d6e1d98b5b0df62f925adcaed15e22d6c573878315d618cc5cc8ae913f62b925adcaf107662bb48ce8cd114d52a2e9558c3294d72bdc5728ae91c122bd40228a67906a2baa531cae51f922ba2460c5a922ba11322c9c8c10b25293e57a805300523bea501cf5721a6194c2d488212492280c81f92c70a2605c4523c6532455280e329924902e24a5440e416586620d92049c9f90b3218cc2de87f3101206442dd88050a6229c415f8d1d19fe22cc30384730b321fcc3058607001e0594049850493930c6c425843b16c626ac60881c7232126ae21d8edc92f33e4c5774903983a08740bb48d98492011a467c67b006e1a8a0eec67b03b9231637689691fd1155e616855720e52306014924891233c6474b4837808e05a406e44db89b616ea3f1c84110711f7e12487dd82ee1f323cac58516911d863f8901c825f1fc40974699975e2d4230cc5b50ec117964108f1a8b6319d46b045ad805226aa1e9c02907a5113607e87cc8137116404d43378c8636820e7c1d1039d0c7e3fc8eaa830306045bf42f186563eba16ccc8120590b5e2d48c6684ef374419d41d98eea1c620c0c6191c7905fe5ad80fc82ef16ac0bf40fd866a05da04fc0fd013d05be0b7809e82d305a404f417582ea027a079c0f3013d03de07b809e82f705ec04f40db81b6027a0bfc5ad013d0346068809e82ef0cdc04f40d781ae027a011c02302fd0086010817e8243008409041558cd205da093cea51a71012639a8171089a1cb407c8b25169a01245598b310b3e2d2459d8a95143a3c640c087230f0e26c44db89af185a328c70d8c2318920bc47c389ff258212cc087811302222d8c21d825515c20e1c7328b17024e2b2c0aa837f049a07ac46783051a4d055652e8a1d063e0ccc57a87fb1f162244362904e824f12b421d83971d421c14841910d06f21af419b8a6304de2a2c24640498e6a03e45a6872d164a05c45988b3b16923c640c081e707320b5c08081271c262d448a88049175e043c2fa8154824f04040f3843b04aa09dc8bc801b023a397c0ec87cb23a60674093427784aa10ec1cc82770ef615c42b68fcb0e42365c3e683770b5a080c04f427787321a445078b6d2382397c0a8826f04ee3b6c8e9425581520294348825485af0e642268123164a2cec5988a5d162e1f4452189b1135e26e45fe8c2d184631246ef876105e22fcc4ff87b701be10ec08781b110d63a4c16b8f6c81f31c8c396873502e203e404a825305b11136598866b16490b661d880331c26290c2d8824505b22c5c2268b7515650b6612282d9100a2dd44e08aab15522a9c55a8c231e3916c67aa8e1314861fa409185e5100a270461185b116262c646e28b0e8bcb))) (q (q (ReplayFast.packedGroup 6 0xcac6948c05002e35e408792ef0bd6359459244f78f2622f427684f68a171e4c45e84ed0f0613de380832b074e3b64112850b0d1613dc2a0874c8f2735842768b990f260362327c66f165913b604a8d610c9e025638083a711fe13b404a86bb0d72089425584a11b32446c703808289db1c0419583a71db20894248850b0d1613dc276927f0eee3f02285c701074e23fc25584a12236142c041464f8e022364327839b190231f447d80bb0e6e2e0a46cc701012a23ea05bc171016e236249bced1161523ee35d86b9145212ac2508dce917b036445e88fb17321c0449b879380e21e4c64189d51922209a49bd0f70e6a28a435c8edf0e3d24164ec8ddf13aa30ec7288d5518ee42cc0c18b95185e35f247dcd61117b1c0471a472fa1ee1cd495586b9216a12ac25080a90216373a285cfa917d103663978701168a0364427894c81b31cbc3808cbd168a142c35d820b0d7212842558983159a2d446ec88bd15c628a406c8ab507060a2c0498dbb1b9d03665a289830e021ae425084ab01b2373a45ec72f0e02142c35c84a10d760cc410e88bd11b338f43e648bd8e5e32f44c18b190e02142c35c84a109561aec1128083043a3ea45a889511bb2123c27785bb1ca2271c45e450b8e5e32f45a289830e46142c39a817116a237642778e1312ee271c4e58b271eaa394461d8ddf240a123c6e4472f959a35fc3978ae3074e2ad458488d90dd212445a286730bf923665938b3d197a2d2c6a08b3310e746243c146738ce62242397cd7f156a1cbc1548b19164e2c246a38b51017a251c6248b710b9e1682397cb450e5e27cc5a8472f959a35fc55a8383067a2c240278b270e5e1c8c46c892d126e312443988fb167a3f2492f9165166523ee37487690d7608a489e48d99afe2ad45848b27159a23ec5a58585139e236481948fb959a2c246bf8ab5009e2414593472f8ffa2b345848d7f156a013c593872f180623ec482ce1112c6241247dcb4b0b0a3d7c4e7903302e2236646c8b3c8e5f1ff419e8b271612268c47d872f16963d7c69c81710e9e2f54619472f959a35fc55a8383067a1cb44f08905041628a425384af17ba1cbc8b28dce9c2312cc25f8e111679296e2d692a71ee9168658c8b2716122d2c5a28d4716a237644a88a5b0b422c626bfcb091afe2c6465e8b4b0b422c645938b0916962d146a38b511bb2254452dc6e9060225c46c78f551b76296a4a8c9511e152dc659e878316e116862d08b3c9c9f3fac3b44d7f8c221ba46bf4e2b9bae497a6bfcfa710a62d2c2fb918516122c9c59e8e2b0b2a16a445f8bf91afd38ae2fb83a11bae497c704c10318e1381e7d492ae9bf3037c5f44def9bb62b8a45ec8bd10112e1e5c38ec49b9f1c6c38f856f0a39311e62386dc8883110c220801a92a336ec70940d98bf21f3c3c18dbb12a2027406c49839732260a646cd3916950eae1d58ef0930733441d880571919044e089811116d1115e42783a7082e119423681c908ae07a246cc48f1a6913de1cd84f71306132c21b80fd02a60ddc1bc88d9003537261cd869f0af213dc4c184b3099610dc2f480fd1f6531d669985f323b212b41b8817697cb0e6c6e4879313d22d12499c3a713d11e4e59f8dc90f2624cc3088b109267372458f89330fd60e843c949338b6a1e4c6e78b431b9201c42fc8b01260e16144bc90888f27373c5a1893315b61e4c4b989711ca2390c6298be518ea141c74e809307de0e6c6eecc7d017622b263ad25d0e9e1c8c3c88d351f8207e424784b309ba2c025f2cb43260e31d46dd929a8f27373c5a18aad0f262c449838dd1163d1e4e4998aad1bba015c56d8ac50706373c5a18a89142229443ab875924ba1d3c0388fc117ca12cc7158b011ee208a402784e5125e24dc62988731d6a1f64133889d0f2619ec40286471b7937764108dcf168649746e483b1147e2c7c02c8f71211218c42c88f1e92672ab492e8dc91bba016462883a712663d8c5624ddd9b920e9c3f58dcf168617cc58f8b11260e37444b989711ca2314c98191412301374633a90890d461e4436589c7230124ce5568dcf16862a245088a510eae1d64580804f126633b4721899d1ba225d48ff889c9ba30c1c3938d3692673dc4580925d0e9e24ca6e7cdc90695026e4208d4f0135326673385a7059a3c3a165c32b0596326421c8ed69b931ba46e4491d8c6e2604337891c9b93497459f840f00523722207c40f167937263808b3f166a1c0c5808b2b1b922c444fd8b1e9b93103c5628b01233a2ab46a08b1e9b8b0e3c19585a906c24b1c28d85130432027a6dcd15116753596049807110120fbc95792849a6b1ba435c4bad81be22f61f78be88b471d8c38d4591873e34d4121831116b6393224bc4970b2218a4316856d0035125e0bc8bac86170fec1858d6482372c840c28b470732125c59680291696046c1638243210a280c2d144978236180c0c28b471606167c8048b37210a373c1cc8243092e2d2c2d1c5a3117a0df26bac7cb0bb1326620b81b706bd31c6481822518e217741b084a70661240e1b1890306cd26fe077800d137d323625687010be6140427e8565178d31ee6468dba97d30cac95749b58dca0dfc3bf89b4920735d4198416582ca1076733841d17d105964818c7b11fa041420f85df0d6e129c0b24c7b9b8a36e463d4a1b9932286c8b84dc59206) (ReplayFast.packedGroup 6 0xeaa16fc02905ee2d44318810d169e0c3c3ea89b118a620241f783431eea0b7c92f832b08050b7e1a1802905ee0b7c056430f85ee00a45a78b51021a18c46d9830e868700a417b814b0dd21b9c05642f78052241c1a192211c7a0bdc0a58d730dda38aa0a5c02901aa052c06c4403844a245436041ed9eea19540f6430f80520c3a1e9cb8101b10eae5a88b4f0faa361c4d887bf185a314c72c85c2861f1c8c0b8921f10090b7e7ba865505a21d0c2018bd3094e0c3c161817b06760faa0a5c70301a9043608680290295043601482df15c60d943188c330442241c7ba8b5106de2d3c2e6810d0d710dbe0148c330442085c5c88dbb091e1e4c4e38e5124090d9606c8acd070a2d3a16fc38100520eac20782250446241c06c80ad05be0d941e985a706dd103e2078366875700a423b8b4f01b20eac2e9878307b235145a24477834e00a43e78477044a241c04185470a8602b416f86b888ef00a40a58c32881f169c61943d3a2360d961c08e5c821b04343e7838100520e14566836516323dd432a822117a602b21b2c7cf0b6a150c247802916a202b4333831b0352068c231842f18ca2bda1a1c10d05ef241c3a5830f005230cc68d8f8d059e497c1e98b4485bf1b9c06a427b8686391210dc1791751083671482b083c31bcc06a41b78afa19b434f40e1882e03261959226815b2d3c5a580ad01c206dc677872319c62dc40fc8b3d1c262fe45998b51169e28845938f550f7639043e889610c1625cc3938725135e312406486ab0d5a42744a741b781c22d440568b4b0e4e1c943918b4f153228845308b191bb233bc4b9899d138e06dc3e889b1136e30b45dc81e10dd62dc459e8b3309de23ec83986710b7606444408b7d1242344410641e18e461ae42479204836f2d2c5a780ad163237645ae8c2d16a2038439387250e462a64510869f0d461e440ed87d1136e386c5dc81e115c606dc55a864511022484902820d89b2123c885868b08ee11c43668b3c836f314c61680ad16a2038439188550ac60e94902848f0d721afc5b881b707de23ea0f0cb1914422a6426c81e103161f444d789b91892377c9548b2683c337a407583871362361c61681310a79063621892e70a26411a0c5cb5d026330b462983fd0f7e477a070cb4f16122d2c3e889b719da161442a80ad16a22d14106848f09ce13744dc8ddf177226c44ae8ca3185a1c9c392872315322884530818b100620046ca86a90cd2156c0da818d1a3a22044338cff1112232c46181e1009e04c456685c31632129c25788bf04362ccc13d86bb0dda2cf411884b90422169442b850501c2183c0b183fe84f7314c1118dd70f25086e1eb8c3283172d2c42a80ad16a22d14106848f169e1f444d88c530e4623ec619818b16323764509880883172d440568b4516962d3c58487d11362314c47d8855041a04344db8ced0b0a123c27389b91bbe31a46518c2d0e4e1c943918a991442129c25782df156a09ec10d887915c62df43248eb51b2a062c35442df8416013c5668df30442085c5718083070e2f746c08b8315ed09ee55a8051049e086c505925e84370e941988891082a3c12106cb510e4e1c94391820d0c622fe44608dd8841b2d3c58487d11372377c4db8ced18d226c46298c2d0b0a2d4454c8a211b2a1aa40ed81b5031620241f7818d1102219c49088c303c209ec58c8a991442298435c86bf0416086c566804f1e8213942ad820c84f728842da8eb70d721afc0278acd043709ec730418b8cd22d443df8f0b1c2609dc0c58b19176230cc167821b07a5062e0da8a99144229842de80df0316219c46181e101d604c457184e5080247b41b2855b159a082c1068f40815b2d3c5a880ad1666367c73d40ad815a052c2078b4f16962a6453082df161216146ca87d1029e1ae44db89b901aa173470d8ddf0d862b3464685510d520c140da899685bf2dc435c414b82e22d12056c40f17f2052c5848b710d722fe40568b44829f1f4460f879c82973764207863117f216a42ec903716a2191c324864310aa2d3c5a58a99144216143e889b1136e314c70d8ced1a6e323416f874f05ee0204406921f100e0fbc15b88ef1102093c4908eb7009e2ad40a7814b253120360568cbe85ef2d2c5a78b510c6216a42ec87d1136e386c69b8585206e191c3248643101a02b48ae82f6901b0c0c5a787d1136e33b44d88c5316a22a64510864b243e17344038acd07de0adc44089211d6e013c55a814f029611b2325c6b905a21d32207c855169e2d2c247864b17f2376408684a7095e12b458485850fa226dc70d8ced191a1374259874f05ee1b7420742f796a21f444db8e1b1a6e0c0c4dc8ddf1362314c2d48631015a30cc38d807b03fe0b0c17b80832132360467e866911ae076c86b81ab00a62612325c48f16a22d3c67789c7100a1efc3258e0f1631192e5a88b4b169e33bc4e38805241239ec5998171101a0fbc785899d094e12bc256833b0c962c2486e84331b2a323400d86690e9e47da5b8c6eb01a927860b88c3292c7219c44088b910be11cc0dd494f8d3e15f4009860691f7384c5fc880916a123660a9894f06f122f60c6819102791e4e6f78af68a1700946e743d7842e08840418d8107ad13de7098dbb00a501c606c8701117a13b40388b990f260e9c47f850b0fd213dc5218f55256227544e98c3b18a6)) (q (ReplayFast.packedGroup 6 0xe32025c08f18a6141c3918033168238141908909026a0bdc5a7842519460fd41a987f505660f44061815d0372012c06f87e107020b7c091838300b22b2414386ff192a062410b86b91ab22ce4253895f0d5a1aac07e830b01ba152c023801a8097328c19083f506a6314c3fa88090326141c3f0806900660b7c48483b70b2a16e40628273055a0acc09a83d1037218140b388b7113203bc1c38b41162a012c5974273832614cc0169058811f01a41fa8ca30fc200cc5a38387155e0c841a98c530fea0bdc3fe88090c620edc19e915501be0e044848e9b0312176c2fa808f023506263e58177042e0a248fc406980660b7c4848ca318a61fd41fa83210a0e20243ec853300d216d40c486030c7e09cc3f08353005a219c442889b11d626fc1c38f5084e706244848c5307ea0bdc3fa87d91012141c29982df0c7e00bc44288eb05c618144668321067a257c4798a8283130bdc19e88f3061e09cc62987f507ea20243ec890903110c3e1db833d18a600cc17b85070e461fd41fa88090c6201a42da85330fb20b7c4848ca3064228645979273151e173435d830f041642bc1a9819310ce221444d88eb137e048c300406998a60b7c019853d14320bdc58a82b511c622cc3fa83fd169e13bc1fa88090a0e242465183210f0a15441a985b901ca0eac4af8069079914f62778c5305ee1fd43ec83f510122424139853d16321e140c4c551031243f417181ef20de239a2a8c02f18a6141c3fa83f5101214cc3ec82df12120c84278c867110a103c45c88cd11d6257c10882e3019a13c229ec273005e314c28387f507ea202429987d905be2424651832107fa0ad444288b311c6233417183ab069e0e14108800d09e307bc97543ab98a61fd41fe83f51012141c48483210b7203944af816703720eaa139cc530fea0fd417b88090c62141c29987230fb20b7c4848ca306420cf43f0835307020e141c3802d032607144338885110222e444d88eb137e16e4072895f0756108c0348a61168a2ccc8ae80fd1cf209cc59e4069884a109c03484f087573bdc45483ab00d113be62987f507ea00cc17b88090a0e14cc3ec82df1212328c190860320ee18fc6f58b191402290443388851102226c475878507821f841a98387137d0f0662987f507ea202431f85070a660b7c484832109de0f02243d0db1ded0b8e3fa83f506420f3487e82e321b50f06207895e8617296450c8b68850f1bfc18d8397050d0bde62987f500520bdc75a848700660fd44048f510ffa290c2838723067a2cac185853d070a0e1c0e28aa9151e0f0421d886515fa2ca441c8bf50cd2342229eca0918a61fd41fa88090a0e14cc39182df1212328c1908bdd069e25f415e80c5095e129c68e8dcf11661eba185c02918a61fd41fa880905ee3ad4504848700663d443fe8a430b6a141c299872305be2424651832112be14f45ee834f12fa0c2c207848f095a2214440905915fa23ac44c87d30b0a45a44df453d80521ff4521833d070a0e1c0e28aa9151e0f044328afd16522fd4334900889df18142d281ef21f9121e1fa83b718a6244c3fe802918a61fd41fa8809148616d40198f510a0e14cc39182df067a282475a8487070a0e1c0e2884b165a1c9c5be88810fa221e449089b7151e01446768afd0973161475b448798a61fd40148eb514121ff41fa8809148616d428385330e460b7c4848ca306422f741a782bd110a220468e88eb113222cc59589bf199e25f425784a70f5e373a207c2bd234a2a0a019c36f081e00cc0148487168a00a43c180d90e0603e423b86b8890f00cc014836f081e370c06c87030ffa37642f985f700b200a406c810d17021642019c36f18a60fd43fe88fb0fea0fd40194477894e171c226403398a60e6c4248033229a10ec42488091e3e0d1c53b844390723e7c3bd8a0e881f0dbc54b90b101b10a2614482031c5a0f2a1b7ccbd06dd0eae048816686df0eac1fa83b718a6244c3fa88090c62141c391836f194620844c183f506420a542d4830f0807177c253844c87570fd441083b718a6244c3fa88090c620dbc19e86e91306184402c83ab165a164482e43ab86de0fd46518c531042141c39186e90d76082c3f0838109220c841a9802d13061fd44048649076e244c31885330b6a0b7c48487d910fe219c471889b137e0e0c1d58f1f0b222b121d5c6e91a6a129c34285c70486009c560436f98a627ac1a1882118a61fd41fa85070e461e0c19e83b71a6a1ba435d922325564a4451192788687314c3fe8a431bb50b7e16f8a7918a61fd41fa83b71226141c4048a810e4618c44608a88861f037c1a9820b18650bde31b8dc285bf314c4f542b180522922106c47520c107b624c8925098d0436318802905ee2d441a1810d01b22a5c5a281711be61ae42e8836e821b0ac417b8029169e0d0c0868631015a0c3c0f6802916a21f544d88c53041a1e4c863822323e508366298c2d00522c645a8833305be20241f7820c85bf1efc6a885ba85630bdc0148b4f16a2043431880ad0faa26c461682df0f7e3c2c90483331d72419c8d7844302f20ac492986690c2618547868a0f16322c9c9028d87139a123c06f84b3091a037216fc029021a0bdc5a88b4f0faa26c462980ad068618c440483ef05be2c641d58333041b121c75c9067235e110c10643aba4be0cac1c7836101be) (ReplayFast.packedGroup 6 0x2a340c9897312ea390c70d879d0e46025469a848f1829064e54c8f950cea29f201dc03b01b207840c986bb03de0b1478c86df080a0a020f0c1e10327064c546803b021a2a5406c80b3016a080435d874f0e4605c4540879922ee266a100c03b01b21aec0b88e330e41078606c81ef03c21b7a0f7c03b01b23b520f0c0d918c200ec10181e1053622b40f787770e262664360817502d63f320f7c6dd03de3c640b7816b099e006a0f7c6c10e32120429b817b1b1507861018fab0549064e01d903c831b1cb42d1403b849e28a453680d9032600ec4368a8c807729b41278a290326082c0868a9501b202cc05a818d15223fb469a8feb04021c8c36f8ef30e9e1dd43bc800900761e644cd8c5300663a7453883ef1bc9064e10586b7021a2a542d1818d1522093c0f08029001a2dec38f81930b5213b493c4193927a064a0f0c71b0e3e1ddc85a4193800a29c2086c0d921ee1cd44a6820b0d72123c4278a91021a29b40c6c3850fa62184835410d882e242c66d8a810c6210746b88a7881b303643738a8d0dd22a4405980af021a29b41c287d7136e386c6348267045242ac451410d8dd21bac53a86e7031a1ba45488389021a29920c6ca8d152202cc05780b50fae26dc70d8c6919da41ac273820b091e39f435f410d81b20e0419588d51cbe04d436c82490496043400d836306c20894200911b03130a94286871c826b1b948d3837a821b1b64124824b01ea006c28b871881b31bac53a86e915221b9c25986db021a04d453681890966322c06c84890712035c8568a64821b1b5c25986eb14ea1b9c374813514da0624195810c83132a441978188826b12cc5488385026906260c48a6d070a03620c4c0af016a08742728ced136e1f5c1c0838921d62354532810318663ee209aca8d152202cc05780b50fae26dc70d8c6919da1e7483584e10e4611f2086c7cd091213442b58a2b1cfd036605780b50fae306c27240cd921a0c22032cb2d1d522c82006c00d15ee03340328171021a45740068009169e1ff40c68e3d026a087c9558513223603640418fa91b0218a40d5866903b637646c986a2826b1ff400480ad021a05c40c68e3d00f601948ae831b0312104c09a82d4831305c4032818d074604348ae800d1bfa144c88d80d903120d9a0c6c065074605c4086915d0ffa002410a816d03c20c6c13f82030e3e144c88d80d903122eca0b6c009015901963fe800900ca02b209ac331071e46a4625836706ee080c9774065959a003457b8009169e01940b38ae280cb01940b8810d22ba1a4c0c487630e32144c88d915d066243ea032cacd021a05c40068af700122d3c0b38ae3031a05b42d481350a2601920b6c18d02e204348ae8009169e003457b8acd02ce2b8c19880d50312064c03285130a32020c88d816d235e3d143b383151b020d843d98461035501960328f451bf9064e71e8f4502da144c91d9051189505b6041911b02da078c0d5418980122d3c3e889b1185a1ff406f8188831b00245a7800d15ee2b340b38ae301aa05c44d4418996322c9c6ec8d4c82cf001c4644135a2363712077c32b21f5033600480cd169d036619880a2819b2b8c062c00716b90036199800d0e4603140048b4f019a0a842188b5307c9033600687fd001203348238731015903360668e3d001a1c8c06287fd00122d3c21991af0a32036439083d507c2125c3188d9f1ce9036600487fd1e9e02b2066c00d00121ff415180cd179a03643b380ac81b310cc94940cd8e2214647348d6e801b1ff4004800d015903163fe8e1324123c2c00480ad02e2003608690671d72457400691af0676144c21990468187030c0c680c50a261464836821b003503168778a5a81870cec19c851b14b5003687785ac8013003400490a701b1003638180d88013030c006800907a62d1406c8b4b07621bdc5aa85f316122c9c0628d350d76129c1358684818b1c8c0b88f5e8187003400480d907621bdc2f985f700b233e2006c0d9170203641d8800d15c6023e38188e8801b00245a289f316a22cf42f98b091696161459384bf01b21c0c12986b9091e171c26e8dd7125e001c57b400981b200347988b51001211ec571402f8a360cea004c009001b32f42d040098ffa17cc2fc8b1912a237641548b27156a21c441e8af7128e39446dd891b138e2ccc7aa860b11f605748de400780660bdc0038b4f0012328c1fa832106ca0d3c0258acd201e00bc03482df18a61fd4283892910110026004824f009600bc16f890918a61fd41fa8321076e244c2838809057a14cc278400998a62162003cc530fea0fd4404864918a6141c3fa83f5101214cc02582bd005e0b7c484832110ce221445c88eb000a093c207895f000e023c004800d03de0f2c1e8842702cd00260258c530a0e0af43fa83f5101214cc16f802f110a23ac43388b912120c8483480cd02ce02440dc8486800f1fd41db800701160024489844a811f012c6298507057a1fd41fa88090a6600bc16f83c11a4d012e651832107ea0d4c016806905be314c3fa8507101214cc0c9905907ea314c3fa88090c86328c19083f506a61fd44848c530a0e0acc1e880c3026a06e440481930fc20edc025838701de2254459891302cd012e651832107ea0d4c3fa890918a6141c15983d1018620240c987e105ee00cc5a78b15009603bc44b89010f0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d452682bd03f20c3c52a885110221b9c6218d2f103e0c64733430f80ea293411682bd03f20c2e1448a3c816b167c04580b514b10c26247907885c7022c52c8041007a234a10dc9af1892086a16fc075149a0b1637982431fca25a42758dcc8563397c6e6916e845b2904045822d14b10a26045828914b1092e125808b81160236624821b1489022e4a38075149a023451e86f5011600a44998849149228d47cc8a411cca3e5c516408b80ea29340468a3d0dea29840458a35074e314451f82c51481022e03a8a4d011a28f437a82b1069600ec5208947148a165c8ef8a610cea25bc4e0808b13ba010c52e84f70c8627dc8bf80bd21122024351852907710b1652286750086259c61d89d512de214c4278a5514ba190c8bf8b590f224222158c075149a02348c18a3c843700fc02185ef13fe19d4158408d948a086c530808d09b200fc0218675143d086e04684d9148a00fc02180291492167c33589bb0bd102365228075149a00fc0218a5508b229740468a610052415c524859f0cd617a44aa83a7182228d40198a38811b291452a845914ba00fc02186750fe217bc2d88955187625cc7f9803b18a6116452e8075149a023404589dd179e28d4019809308520ccc4048c7b04350af639a8a5085630ac453042b392e21a7a03ac07514890a2626c87d118363032128c22318561bfc111841517a504e606f81391459092e3e88a58843718dc5244193a16e0884733407580ea29242cf86c3008200fc021819314b2086c52e866b0be225544ac895d17721b4c3a78a5101f21fcc38c86372365086e0c98a590496086c528424b88b2295403a8a490b3e00fc021884114c23d541288f1c8437086c4a64193832601d601f80430052298403a8a590cea39aa03ac02914c2086c33a824b12b230ec5dc89d500ea103452a40758082010c3a880750da9092e0148a610cea00fc02185ee8437086c52c804100861bec3808a55181a24b45ed8c490da21f0c472421b8d861f3c06a81939492167c4a488e4816b1f5c6b188e4816318cc58540899c7a360406e40879df61fec59840858f7a1fcc3668b2880c30a8c14d817502d61444041405f86fe0de41ce8ca480bb2504282403b84962a440c9805d15021e0c53e803b14d2086c7ca89731c864424881405d85660a2454a8a7d010a021c02f808900ba01840c9886304962a4401d8a69016202d430187f3043618dc352897312e22e4c7288c5314ea442453c88091cca18641f78df914d90ace53e824b1522064c53282b30f062a0415e8a990cfe29e41448a950c760214043805f011201740308863007629a405880b517ce2e4c4b98a751ca230ec38685f900aa27dc4f78966857b29941598a7905122a541258a9103261e0c540863b00760214043805f01120174030886314fa02c45c9884913790ace1448a9514fa0214043805f01120174030819310c6092c548803b14d202c415983c7176e29d2159cd4304962a442fb803b14d20ed41448a9514fa0214043805f01120174030819310c61c24546836919a229d2144c03b14d2092c7b78a9083270a2401d8a6905662a543f88a7d032629b415e8423233d064e1258a91007629a453e828905662a543f8882103260af44b8842306de3e0c53842b3807629a41258a910dee0acc5aa42bd816202d410d8cbb00c50ace01d8a6904960e7c54842899532092c548803b218629a213fcc43103109ae18d826a84e71c14111835f17360cc2135c3af13c5098e0b78082849729f410d88ae843f001c622421b8cd619d46a14215872223e2100c22301c107860bf88c481b3223410a8176815f03f424f8d74807729f401d8a91015e02c405a86751b261a9a059c333208902be54c81e1151a02bc54a884300762a44059838101b20e141c48a6d14ca238420b9125103102ce0578a9503c22a3454c8c5b14f2350c319803b152202c405a87d71372377c7d286a0815f00ec54887d103c22a3454c803b152202cc05789b7135e31a4624820114da086c1c48a6516c6212c5ec8865021e08a453e866904c64124105878b14f1086e1008a6d136e31a454c80b3015e099c1148bd8840326dc63481e1151a2a6401d8a91016602bc1c2816704ce29c4114844506660dfc425884d1b7d078601d8a9103c22a546a186371b262a4a0f0ca9900762a4405980b5108a078453683850fa626dc70d8baf0f35078642280b3016a463c20b863110322a4c391899e8077078454a803b106a2a0201dc20114ea0214043805f01120174030803b10c629f45b291028403078454a8201153221040148d4308b22a3405980b1016a086c3a78be51b5219a410f8a790c6627443918f64843f078454a82011532086c22c81af17c9086e0f08a9504022a646a18459151a228c4d18ddf04362dfc53c421b816202d431986a88403078454a8459049e20844c1807083df19bc95841e1807632f453e81e1151a07bc54089830f0507be05980b1016a1fcc31b866b13a21a9439189710e022f5c1808a7883c329f465e8a8d010a021c02f808900ba018401d8863016229d41b48bb71a850436075894280770224043808500c2017402f803b1b7903661c2832b14d902563758f9918ea1e7c0fc403b821a2a5412780d90076025454887d11372377c7ca8a930cd218c431b8643150229e42d4854c812b02cc05a8933179e) (ReplayFast.packedGroup 6 0x114e00b8853109e21244c18b31052a4214168c017109e214c424898316620b4414a80090ed2065c7f585c71a950b4600b884900122a5c3f583a708a6116c0cb8b2b1a96255c0bb40e385a21ae428080e319ea1d32071c6b90a0213f439b80e28bd335bc0bb45dd945232aa2ebc83917fa1c6200bcef9002e175c2ee8b2b088729dc21d84428bbb005c1a38b2a802f005c65e8b2c802f175c59480091df22b043e78a090f1e177457e80171f4e2aa458d8f55097e273c1b1892c8bbb2a6c03845d78f9e175a00bc0170bae2ca200bcafd165e3be42f485dd074e122c361832b1a52005c6bc80d7089917a600483b30fce1fa458d86fb1eaa2cb44c48df50ea2480a2eecad715fa2cbc77c8ac100122aa44c68383009e2c6c25f8cbd07362cb43a885dd016631f4114810f11621b4a2eec1970011175e7e98b2e8b9b116421d8f8085b340b477a8547085e0b6222fcf9308bd172e4a2833a8b8b0cb480d45b98152029434844699682211440d88191d7e1cf40d1843b08ce11a453b83970639107e0d3841f06c116c66218cda8b5b2a1435d4129825212bc05145a585021c7436c899088af25744aa42cb8cd218ac7aa427988b20e54070884f08ae09e416545a383fa028224dc4730a4a199424d45a180de248a050c3350141141e04f8d291af10eb62fb83ad0a9911fe2838504829b12b4668847f0e023b2c2f08ea10299064e382865d11fa064a2bec1770bbd15ae0b88a8a8abb1f2c422843b10ca401c2abd0bb1ced15562228ff9174d154604f85da8a9b040c70490eb02ed14f605480a51e690b5640e82d51ccd14de2ae8b208a67057c30545298bc21774733922102ed03663e580d88633327440f8e6706323c3a283c93b04cd13c60bb82490cc50ea608183a90446240a1dfc74f06d50ec62e283b119a201641df8ef8829b053402b411580fa04541648bd289df2d7c91444ed86da05da272d2ab0d7d126e292849a89c31d3c1b5925c89bf02a41cb8437181d02e675080b889a30a6c1ee44879c7a05ec316447d964631b43358029165d11ee2d4849688c30874690404192e6010202ec95d18a6290c40288090c16181c3938725030e11e42aa806f00b9117e665870304bd112e32d8e6718861d2c40c443384e6074a218c24b03a510ae8368464807700ec82c442980763da201ec03d0076258a209c03d1209103e01d8556822700f401d811287ff00f401d8d10825f00f401d812e87c300f401d8cd8841f00ec01e820e87ab00f401d89ac856b00ec15a4125807604921e9c03d17f50f4601e8f84879b00ec47743cb80761caa1e4c03d00760f221e3c03b07fd0f0601d803d21d90ee601d803d1a05057e01e803b02bd0ed601d803d0d050eae01d8fba872300f401d8c34871b00f4744436f807a16921b2c03b08510d8e01d803d1e950d4e01d887c869f00ec43f4315807a00ec44e430f807a4012185c03d0076414a184c03b007a3f1a176c03d007624c2171c03d10d50b7e01e8c9e85af00f43b042bd807a216a144c03d10bd09ce01e885684cf00f401d8b6684cb00f401d8de2849700ec01e8888845b00f401d8868812f00f401d8096843700ec442406f807601ba0fcc03b1101078e01d8b7c83a700ec68e41ab807a35f20a1c03b10e904e601e803b085504d63a78d0481cf12fc32640b5a1de14e428540a186f6074c1bb408d8e4215b479f408b874609ca043c087149d010e4258029074a10041968c4f086a010c76681e50046008407a836080eb0bb4654404b9df62022021c4011fbd010601e8c011c82039a01fc7f1028500f60258041070200f40458a5900ea2934195803f145a0e2451880a10486029c266813514a100fe025832b045a00f40fc8a5d007e010c908878b243a29141f782cf05ae29242cf85ed11162552025c041007a022c52c8075149a28d41c281e114610106522821b03c500f6125804b045a023451a830b14aa00f41c0832b1e8e3b04528403d9372325c4db8c6900ea2934025822d011a28d45d58a31008200f4132820b045a023451a803d007e0e3c3c5813919d502360fc8a5d00ea293405a8a31011a06aa0f1c08b219506ae0458a590faa0c2c52a80b5146201d4526808b14b20e1c1628a2c816b022c52c83850fae02d4516808b14b20e141858a55009607e452e822d00ea2934020803d136226dc0038c691472099c1818811193610bc1cc906d03ce118a05ac08b14b228f41858a5500ea293402080431ace45c44db820b19da0c24357404b947a0a24025408d9362001c8428a388097295451e8075149a00f402186e720621ae424780b51b9a06ac025857909be0234496404b845a01d452686e70d72129c818881100961ec43da82e30636117c041822702d30cc460440b5816a08b403a8a4d0dce1ae425390311022029c7ed804b0356078c51a81691d2d078e105822d03560af45188221010605a60f18168809701d452686e7045a40c4105881103f229740458a59223641b434b8a3514721dac02580e9136237a416f41ab8416085c10e8a31057a28d20b4c0fb02d206aa15ec08b057a296205ac22d00ea293437386b90b96175c2e8830f20620b8c7ba80b514910c3e116808b14b20e046388a35070a0e1c51882df85be28b205ac0b514890b8e0458a59041601d452686e7195a088451a8a31057b0e1417141f9845a)) (q (ReplayFast.packedGroup 6 0x6fc2118b03142a2cdc0c28245158e2c8490591751726039c6a9804f06c608a4099820b078908d62da878300321ff427b864313aa274c77e8c53046906fe8e1882708461d446358aff163a043c0df8d8e887f0e5404744338f0636ec0b8856b24f234d20c8cab710920e6c6df80b318fa15d453d409d8bfa0272007c599185a314c4ae91570b762024249819103f2074c1448cff001d10c61fc8308833f43d403e819e881b05d41f342779802099a0a6cc630496161a060c14d04ee03042198b3a84b725cc4b78c3b18463aa47df8f8e81831ba413b825b1c26005c5928b51073632f40608969194e090c092c74f1f120df2060c2771c262d2437487eb029a2c1c59280170b3e2d4452f8795159610c409185f7162e290c206897312ea25bc7288c3b1c36308c2de89ff18ae440406081248863053437487eb0bfa2d0c278843108ee1ba469a85df1e32041472744318dd217442e98d350b4e2fa4727425b84b616a42188b431bae009a11cc39b04723dd42c84433997a1a645a44431829a09dc37d86e91c8e2d2212dc7830dd2053412d8ae11faa38f46dd843084b705343c185cf04ee36ec04986e916a2001454b823d0bfa25a46538243004e13ac8408d011ee6096a218c027168510365218cc51b1d0f5e261844c829b09dc0a683b3873632f40f08a3f00e1053613b8b51164a2e64559839b197a33446dc90290f062c5c27b8827029a27544ec86cb1bbe1eda0a6c631148617cc0a64277851a1c0413b435b86b60d1e221834686b710ec4248f80868707f412642d5888a35ba13bc2d5081a09da16ac6fb04ef0b5413b42f3944a119a16ac84907660b548a68b3a85ab00a400b919d162e2c1c5a489fb164909de5838ab300ee2b2c5a48029002e307459d8d41164903561979144816f3be4074401984ee19a41a38f55003216a40b889e101aa130c95587cd0126144c19883d701d1006633483471eaa1e0c6dd809300322f3c95940198cd20d1c7aa8dbb0f0602dc00c86e90d761ae4955927903c201c205bc669068e3d543fe82d5066202da16ac78311a244d40b886e9150e1ae2163c19b14cd039607280ed08650b0e68b871c855b07a458e4277963e07a633a866b001200a400b40d59b7616a413b87cc809b10fc02640c3805e030c5b9810511b9030e0178417103a399c06182c301c1030e017832b005e105c40e8e670cba06bc62d921d0186237438d871f214215bc0f4801b26220bcc1ad8462818706bc62d871b0e3e48f4928402f835e27cc62d82c701aa101c01780c31c022d1c5828b39165e1d4433788271fce275c3188e1b0c7a462a061cc5b13e606bc7c980c3058e0354203802f0fa226bc61189b91bbe11ec3188e67055a10c414d880f136e386c25d8afd165216143a8879b06060b541a182210e1d12ee71185c6886328545818aaf166e193c59684bb1fea0774279867d0eba10c223dc0d5080e336a017c5a90ca649540b98e3f005e11ea06acc5b13e6030c16380d50c1e3d5c3e889af1372308c6ef8605142a2c0c5578b370c9e2bc45968c4d038619f47fa8309055a399c2f7460598b627cc06182c701aa183c30285c70bde18c4711460f9eae1ff450c8b47160a2ce4597866f0b0a1d447f388270c7218d44eb8e1b1a720f2e15c83ca8c0b3d5c57e8b29165e2b5c5548aeb0b0a1d446f483870f0a32844db89af184e19ec33c8e1b1846109412582b90f3623b406645c795fe1d446ff42c78b8e03564f98610818706bc4f98c5b058e03545a78b09167a2c9c3e889b7135e33b46248e171f92123c599903f0b52194c0808b7301864a1c52342c7858e2c8206ac9f30c0a1d443078b051bfe0d0c06a8afc8c1f184c4f9860f164601141a180d5165d184e0d789f31eaa184606a83428c1f1d446d8930914061fdc2038cdd163518164f98b3915fe48546ca87350c62462c2f745f1837a0f822f7cf9313e6316c39a834319b61c3c20d845108b6310c257908d2556085c138851102ee177c07b8bbb06f9171e0d789f3169e2c245998589967a1f444d78c490a173f2459344fd9ef23d5c57b44bb968e2cb46ff8b4a85a30404168449f872e0e760bf868c86871cd487b86b9095e129c6218a471b9e336c1618e668533196c73386530532142a168c3af0fdd0a0e8bc849f1e4909964508264847f01541ce8195003608fc14180830952140429f85d88593047425d419580aa0e741688083020e127c141823b12fe0652141c28305920a12168c4a90b12140213cc0170fa22cba11acbad101107de1ca827916a9022e83e8b2a802f005c424884f10a600247098b31165a0b445868a43011607dc11a8ad7068613645cc8aa916363d546898413104e114e61689711ba107de00b884910a60b4403883428117022c0fb43bfa202370448f408b802e213c1688a431662212400488531eaa0d0c03887010116088c1f7911b0c423bb45f24343802e21247aa8b1b109e0b445218b0d10a62cb45988e1315fa0a546c786e912f107de0498017109e0b445218b0d16622124709800915ae376c1a189c7138225544e98e5116363d543f48d1303ee30046448c57172a0492168c017109e2cc4424885313060b44374829485a30b443398b2a85a3005c429884f1092260c59882951eaa2b5c16883bf08a6024a1dfc017109200244278b311c2600cc4e983bf104d) (ReplayFast.packedGroup 6 0x134c62c404b871e0cac7a384ef002e2cbc1418ac1014a2bf402787fd0096082c469822917b2384c09e8b330faa26dc6348f4105b626bc6118123071e282429082d118b218c42578123065638bc06f8a1a85a30c0c19e83ef056e0b241e381e30a963ac4133413d8faa26e464b88bd1991012e0278017165e0a0c3ea89b9192e26dc67689b118a60e3c195835f112633ac1f780df19a6012c09e87230d3a380c81940a5802e2cbc14187d51362314c1c7832b014a0d7c449922907de12a47518cd2814b005c59782830faa26c46298123071e029407783ef2236100402584a90c62177c2d18176814b005c59782830faa26bc611838f06561ff405281fd17b22ccc709837708464242052c35d02460e3c1958f47013e13bc11284f905a210dc164916d05de02946bc837c85a3132442e42c9871e0cac21b84631dae071c09f42b582ee128c2484295923e092c15a4283802e2cbc14a8ac107122aa4141838105a20fbc88d840105922c3413c8103095e26c48758c5302ee34c402542c98c860b22168c283002e2cbc14a8ac106560e2455483810ffa0d8490e80df161a18646668278852b0a0c1118017165e0a5458687fd1486480461580df07de1f4441989b10f7e2e5a164cd9f00950a56141832b02522caa141c3810ffa005c5978ad7070a0e1c5608aa909ee0b2477d8f211c2610bc1998eef04aa355c88683791652397c0bb897f052a0a0c00d42c995ae147c11fc705032b17d416882c90742015411f81950b5613fc24f84d6874317d438583a085930794164451f802e2cbc28f8017165e2bf43e889b1135e001c6118aeb16360a54596855116663d5403181c31cde30042f84551866610bc4258c7d1cbe44aa14acb1b066610bc00b8b2f15fa1f444db8ced0d861e3c70b8295091e2cac1478ba518fa397c00d817712fe3c948bc452995d6001c4d882788a3f2ca484280c515d513de58687fd14862cac00b8b2f16360e1c554838515820e043fe84f71df6384c2178333051e31f472f87d1021e006c4d78e8b22f113de00b8b2f163633bc00b8b2f138e20241a284c3987a3532249ce5111760d046a6443d85562aa2204c9171011054600b87d5165d03ce1d780f302a10256071809502fe1f320a0c6691eaa3dd420440e38dd612b4071832b066a3fb2071c7cd012b3a84256851f0dd61af42498a6b1a6639c451485a902ee1f2c1058ce30e46130c071873f0ec6204404a886f16d61e7c3d18f071ea60e0407484371c4a13dc57a40e38f96130c1c081410dd63a84256851f0d7a124c53586e1096639c451485a902ee082c6718723087a015c07185f3086e0dfc09091f1014a14a439a855d0f1114a604384f7169a2c947138b3089ef13dc7a88adf05162bca071c4ad0dd614a4071443d8f960e6426141419d4212b428f86eb0d7a124c5358d331ce21f2c67185c90aa215ac08081411e3210f43d6456b8dd6338c75084ad0a3e1af42498a6b1a6617242a88e7100ae2f1c2804551895a326c3d081011b4513de3ea89c313620fbc62983e513bd130e3758a27095a147c37586bd048609245f18a6a892712b40bb821d0d7912460bb855088f726e46ef839f07860f8223bcc93073e0102226c7231e32270c0828f0285af1fc44b989c713aa390434f880510120b5c29683aa888f3fec43244438a6200ea1e2c09711e10e860ca80cf00350e7e4dc8ddf135e308c467439588c61ea42334367844242da1adcf13088d067e1b3835f033e0cc20fac5a1093102764e38e410fb24aa2007c09d1092003c7f881f4846b0e844188f731ef61b648e041f5801e02742da839b216217f437a89e8801f02742da8235001e0d6c2fe400f813a003c11a85f910922c0403b8346801f006404e8029002e003c1ca805d8c86341c6c7400f846a17e400c809d0052005c3f985990c8616d43fe839f030a363c4b989711ca230ec6c68efd18a624d44bb805d057e259c00781f516390e7e3c7839486b70e6c42489e918be1c1c1ad439587420614423904c846b42c404e41b992ce31dc4b58be6813b32f404e41339846246c4158133104d04d63378c23123620ac60081c30c1606e41f041339802181c30581b90ab20f8204ec7fd0b6a13dc3218019013a1e0c00b87e9046a04cc4e9813518a625741998809190a182a099c0190266027411a85b50f061fa400487fd09ee190c958882701f21d3c7ac8395101227ac1f780930e360ccc3e68957073631f414d80d7090a2e421cac5b50f06271c4e58e511bbe34f46c7875115fe2e6461b423580121ff42da84f7013a108c8e1842f026905264ec8ddf1b1e2bec2098ad0826b16d404e87830fd204cc3fe84f70c86024c07487032285027609a85b5001204cc04e842f122104d637485b5013a01c42da80090266190c00c809d0736052412487eb0bfa03a40498333225a23644bf8147099e0b0409a86dc829300245398910813b0e7c82a82430dee08d466f837d02fe3bcc04e811d02920c4400d42358dee25a2099c1331ba600243fe85b509ee190c11a89d513a63944629898110121c8c1f78be91a76037c2de86190b2a48646dd83d6846b16d43fe807102660e541958019001213dc11a882b104e108c3a78c6b22ea2364124897f099e3f0211ac395037f17f42484133872a006400487fd0b6a13dc3218783002e10fc03882352386))) (q (q (ReplayFast.packedGroup 6 0x306209ece67032610643a58c0680a3012c56b80510a51039617383e0810b1aec3da831b044d019e28a871880a3005c5978051165a019c586808502a226bc61182ef15fa2ccc3fe8e1303860edc1418b1b040e3d547698e6f05d617c2042c0511aad019e02887fd00ce355c709406780ce005c597804b15ae0a0c3ea89b1185a190c62981f50b6a282440483fb0531019e00b8b2f05061f544dc8ddf1362314c616864300a22cb43fe8067100a14c48f140678f7e384c78385bb086a05546e54051802e0a0c3fe8b2f00962b5c3e989b1136e26e46168c531c36377c0d78b0d148604c40288583017e002c34f86a90f7e1d4c3aa81b5017a0b8a028c017165e012c56b81af161a084414187d3136230b462987fd148607d459581311372377c4db8bb918d226bc1db86c31412014410d8ac111d6019c1f7820f130225dc59987bd0f7e10d42de85bb12ae0d24174829103f60394238813d0109083e09881d303c6200413982790d360c3a033ca09002e2cbc10882830fa626c409881e3185a314c0fa8b951372377c4db8bb919461b0c0338c59066e0d34139820f08e20212108c3fb0e4e0cda028c017165e012c56b82830fa626c462981af161a2cac14f87fd1c2610d45218c2d0f7e16ec2de80bd049e07d409889b91bbe26dc5dc8ced1c36328c3618a0903f221ec465805105ee0394108846f08e20d3419d808507de0f9c1f2874f12ae01840b78f190e310bde0fc892103c600441188499079a388413483c91a6d0a7e00b8b2f00962b5c14187d3136230b462981af161a1ff452181f5141202fc3ec82998fd209e6616895f0b7a1ab435580e484e71d4c1e441f58f8209ec404400b8b06002a0d7c333165602943e6413d885e1b0c3a78751166620e41998255049a35dc73183990aa902960468176809706bc59880a501162ccc709813d0096467c2118206827b06bc052808b1666005c5978b3105061f4c649833d1412290c7aa82d6814b005c59781af16620cf459480a51666384c7aa813d1b62012c1288b2c814b2c6c0d78b3102a226c46298b2906562cac6ab843b16c602940878aeb010e21642ea81f50252012a0facb3102a226bc62489b118a630b400b8b2f14122c344fb80bf2082468423881f4835f0e3c0d78b3316363d5413c89af184631246b985950bd6043c63e8c4b09fa237a0d7c417165606bc8c788451106085e0d388dc81c70e3c1958376811b038c21d808c840f0a0c00b8b2f184a2c6a071c0e3085e0232071c20715d502d662d8b2c811b02340718b29002e2cbc05a821715d609cc56b832f043a2c6c14c8b31010e0a7c141844d165a00d601a86ba85331cd414c429f802e2cbc5988087050611343ea86bf136e123c2568ced1c2e2bf2139c017165e06bc6e58b31165a0a0c0344217816a038c01283391ade0a8c4ab92530efa32d40cd91f11e320bfc25786bf042e0d0c1bf40b581c6009400b8b2f1666081c5758d6f0546255c929874f0336008478c82ff214202d404084af06ba3cec4368ad7042e1e945608e15070a2cc47698b1a840f2ccc0718f79040e2cc4024827305330a6410e893f095e4232139cb331ef2081c59880e300920a641db80e90b1e17ba103c017165e0a0c6228283002e2cbc0718b291412314c0038ad7043a1f4c4d78c231d62070c18f824b069e2cb439686bf095e48a2046c08d12ae494c0e881eb83360082046c08d0e9e19a40718b2903d62bac1038b2d053e32d458d8273035e2cc2139c017165e282414187d5136226dc4d78c53000e2ee4624834f15ae08cc1e982730bd6044421e429f8aea428434a42078eca1a3a046c025011a081c0ff8d6f053e15b438c868f035e1c8c5758017165e2cc4043828313861b241f7922715ad0a7e012808d0406081c14f801b03aa0dfa071c08b002e2cbc59980e308460bdc5988e1305061f544d78c231eaa20aa17bc0e30846005c5978b3305ee1f544d78c23189200948ed8595057622fc2f3882d09661d3c6a442f7802e2cbc0128381066a09248ed837b0b2a0aec45f896c81c7009419a8e770492043c1bb838105ee2cc40718aeb1ade0a8c25142f7802e2cbc8ed8595057622fc6ae40e38702005c59787d51362001c1c78ad68117022c17b8aeb0666038c521849515520e643ef8d76892b022c0718a4305ee2bac1998445092a048c3e6855702ed038e00b8b2f05ee2bac19984451fd2304459684d315ae12540458b3105061f544dc8ddf136230b42dc8b1b0cd2363c5958afd0eea13dc5548d1301c62c3227bc3331cbe437a17bc08b1662005c59782830faa26c417b84d315ad135e9328a0e89a70cac00b808b16620a0c24a8b1b0cd22cbc21d8c4b1fd2043c0258a571619022e21d8845011512a621d88451c3a0754223449588761252251d1f1234d127e1118dfb07b215147e244959c922caa0e0c1bd038241221aecead095e1afc10e835d0af90d9e382836685df1bf425682ee892308b424a42c7858e0fb21d0c3990666236217fc5e31b9d098e17f81d70aea006a030c2a10536018400d850d1b0a098a1afc5410a690546141815080d301a462242ef90da2caa168c42f014904f600b8b2f05061f5464987fd1412290c16b40a59896102c5338b6e80970e3c19582830ffa005c5978f4700962aa4908878b243a153410e84ef010e0fbc2fa8177095e) (ReplayFast.packedGroup 6 0xcc374807109b206bc42780c109e2006442980f9012602dc56a8b210b0a1b1c5fa8027163d02de019807109b206bc42780c11092002442980f901260494002905d0b0a2b6c05b801703d3096c3ff41af9fa600ca03bc051018100ce03b8033170200a40e0403380ee00cc3c180b78b5203e44f0817107ad00ce03b8835018200a4004820701f2024c05b92b115b600cc4e940b780ee20d4047c019018101de03b808f15a603e40498b0f00e21fa45858f611a1e25540038b110182213c22f408f8f9e07a40528849011e27cc2e6408f802e030431b801900e21f3c0f480a5233a03e4049820f011e02dc2c28f39035d083e1468e0b0ddd07a60f48f6f104207020f4c82101f2024c06092b3002e18dc337807101f2024c04780b70b0a0da40d7c6c715a902de03880f901262b745908007035d023e00b863700e203e40498ad9163a2cdc0038971201501de00780c1011e213c2da807704be1732047c00f0182213c07c80b7012501c607c8093011e01c457c800f018207a41078f6f01d1083e047807115f2003c0608e351f5a023c0388af9001e030420b83a708b22c0c0f48009106a005c73986330fca081c07c87511c7627544e989d713b239444ae8e1b1bbe16ec7298607036e08342928665221507a6047807115f2003c060884f073610ec1a58de10fc615d40f48235088e283c2dc84a903ca261c7b641e9811e01c457c800f018217f48c2407185f6023c380800901f2024c1cd83b3197a0d2c3c180710182005c0078b0b161e2c4c78e89d311d2001c569408f9d062bec1cd8cd1011e213c7eb408f811e083c00481e9024b00241cd8c31040e14ac37b8a330486016467d823908aa0dac0928016841f212421d820e83d3023c0f480f9012600145378ad083d303e4049919d202603a2047c08f03d221241a38b0083d3030465e8b03011e2aec57f89fd01f2024c0048751000a2d6456889d513a6275c6c6895d1c3608cc34d800b115607a4439801683d307a410380f90126167c31b8532811f2bfc060839b01f2024c5c08b0300ee023c0048ad10ea2084600389d316b1083e83e8b00840f03e404987cf0ff61fe400b8029014907fe014801683f730ec16b41f58c662f020e0c0f9190106d60ff8420835f25547e441918a8e264a099c5a90882347c28c8f750c5e098c69f40f981f24594099415581324ac2099c39b18fa02cc21780f906661f74010c203040a0fb48f88405004103e66dd81b5035e05541cd80b3026603e465241339b7606d40d7839b18fa04cc4bf83330f9a122472f91a71f8104ce16c80c1001e0e6c63e8dbb0322002449b87e9002e1fcc1db80bb115a0fbc5218133138220220dac2d90182003c58841af8b66369a0aac2d90182003c2c540e581262bca052c009169d023661e85bc81172e8c70940858ea634b2025c393065639b41788f66805f0c9414440179656012c56b80a51662005c5978283005e2ca404587d51362001c57589af1846314c50481391666384c75a80e502aa021474e83fb0436265404681af06ca0ee20d7c02f1652022c0258ad7014a2cc400b8b2f05061f544d8800715d604e47098b33135e308c7aa8c00811b19ec3af8826810b02940d78a43011a012c56b8b31002e2cbc141802f1652022c3ea89b1000e2bac09c80e5165a1d8c39987230e321b9c04a8d17010906be0178b290116012c56b80a51662005c59782830faa26c40038aeb02720394596876318a6384c40288090e46065e1f787190e360a8c03088ac82ab00bc594808b00962b5c0528b31002e2cbc14187d51362001c575813901ca2cb43b18e1318a6148432388050e461b9c62340e59eaa02945988017165e0a0c0178b290faa384c59989b91bbe26bc61180e5006e0e7c46b8a43012a2bf2072c017014a2cc45978e1305061f544d78c23166630040258ad71362314c3ec8eb51372377c50480e505be078c323869e827310d472440e5814a2cc400b8b2f05061f544d78c231666384c66a8276814b0294045c02f1652022c34740a5814a00bc5948017165e012c56b805116662c6c09c8385158200bc5949085002e2cbc0728cc28273005c597804b005e2ca43ea89af1636014459980a516560394203842f066642144e283e512ae3af4113806102721c643a78bbf021e0dfc36c90f682731cd459540e5984631240178b2900963d5c0cb8e3b00c6090c3a784230dca371c84040a5805e2ca43348f5500a321148628cc1153900be0288b31005e02942038df1165502965958017165e2cb43e889af184600bc0288b31014a02d45998f5512f502d62038845086a36fc41c8b9f1ee502960288b31005e101c0528b33108a2ffa052cb1b014a2c3400b8b2f0fa226dc5dc89af1892070401783b7027208dc41080b50f7a039436740a5965602946eb802e82331b3c36986ab098902d65998017165e3d546d8402f80a22cc4017884502a22cac39a8bff18862f0c2a184e4812f211439a8bff18862f0c25584e4805f0144598804b15d603a40178afd0e0a1cbc595402f8096005c5978aeb01d2093c27e8b33005e014459884d90fa22cac4db89af1fee386c61186ff063e3ac40e18b2d012e1d442c288f1023100be0288b310d86012c05a802f165504f6422844b02a102d657580511662005c597804b027a054459984fd1eaa36c405a4151908a)) (q (ReplayFast.packedGroup 6 0x1afa019c33b0819007e0328033001a384c04385d70e3215b45078c87001a00cc00f808700e31c6c030871880cb0034045808680a72e8c6ea8bef190d00ce004801f001a005c3f98b4d010e384c78c87370e5a01243588405027219a4199836b05a22e0c17282551c522b2c570816f00c21a4486f83850ae22c1c7e58a431b35009e4ff8b24803f003404382d51c2500360148053001a007c19d817b0546009c390861f1d01009e004802900a600340bc8767004e1fc40564027801a00a4029801f02f60cec0bc817300e22e1487786251e8601ec041801b191e3cda00fc02900a601dc006401980121e1a006c02900a60ccc004801f0052003400c87f10b5e146c31688d10cd2014c3df87bd07ce360c2d3848d0e3202b459384b30e9e1d8c7188b3c803f00a400680190fe202942d7851b0c5a18c446880530f7e098c0eb872114960a8458c801f18ce383a006c02900a60cec032800d1d8a38f424b80890065003601387f100520032013c0650052014c8368513179a009a032c02900a60cec03285190e2e1c441f6923d1cd10196014805300ca18bc3158e3d05461c7c2d38ec480cb00a4029833b00f215d45bb8e3d090e18c47ba8a0f01ba0194044c7f1001901e614d83eb05a61c7a00cc51b0b5e006431640718052014c038801902f501c630e802900a60a8c0b8871e806700640148053006605ec30e8bcc806700a40298019067601c40d481a70caa3b14019808880e300a4029802705462e1a00cc02900a601dc0048b250b5e146c01480530f7e2d34468866900e2075c19983e71b061234259801880e32344038869080ef05e40b985af0a362e1472b92e70106142400d40278052014c0138077011a00ca03bce3d1a3e18b422085130a360cec8234033962e00a40298033085e0024014805306761f045a68b6f07ce2b841f78b8f12fe2aca019c02900a6146c468807103aa110403b801e804f00a40298033011a01e4013408d9eea04cc32884d080f3002406f86310f7e2d340468b16804f00a40298333004d01de15092e70a8e0f72013c009006638f4592802900a61efc5a680dd11a201c422083e71b062524013407191a205c403c406580122c5c5a68b2501be130a019ce3d0052014c31685130a360cec8368496804f38f433486150bce12cc51785cb01b900664a485e6801f2d04004c027001e00248098a6e8013003c00480170b5200ca004c009163a167c013800f00e232f459b8585003216d410383ad024a06145558ac30182013c31b900b12e625c4721895d206643cc24d8606806735cc01340198cd2002400c82ad00ee023a004c1850182006465e80710066061403280090182026c027819e80cb0024019824f0d861f3c0528849068e2c7a004c07109b200cc12786c30012061406080270f9e006403280a50296005c424859f1a1e25645ec843b068e2ee41148da524250196013800f197a01c4019824f0d8606140608019097e026c027817d074e081c1b48a1506c624b4271848f00ca024c4ea91c32562108c129832b06f21afc10e8506812701c465e86c3030a03041b48027097e06fa032c071013600cc02784bf004e003c65e8185018200641b48a1506c624b4271848f074e0cf480090eb02ee177c3188f7503f60192004c071035e12fc0138e350182006449986c3001200cc04d804f197a081c07c809306d228541b189c1125a38840e089d51d623004125887306a6005c1fb8912838301c40d784bf004e24cc00486c3197a06fe61d887300c906be0138e35018200644998009006601c404d804f197a067e10380f901262c8450287510b0a209c1df89d513ae27647218e1b1bbe388445583148137026c0c2c17d0309026e65e807101360024122817d01820da4553417d801e0eb4013403382fa00cc04d8009197a0914038819f002e20d41b480c0833f00cc04d8009197a09140228070813701c465e8245004e003c01480171dc6026c85e80c1003218dc79c40338066067c0d78029002e167c55f41af80e2067c65e8ac70b0a27c401987c30246081c004808f0ea2209c39489d513ae27646c68e1b1bbe1b3c0c2879b0572030416d8314833f10fc0134033806605f60078027157e049638183b0811f023c41a8f548067048c01383a700e212fc09280090066108c1958379021e17b461d89d5030a030400c817c830b07dc013417d80121b0c65e8027001e01c410380c106d24ac40948ac6824b32f401380710052005c424809b0182006431b8d4f1e722b1a04dc027013624ca019c071040e15a2007c02706e600cc0c281250182003c0cf8849001201c426c817d16160da458781e9002e10cc588419f8182003c01383a700e2453400c8b0b0f062c3c00b8a431e71049601383a71c6a105c1ba852e8067009c1d38033001e030422c884f1c6a105c7b7819f0d6614ba019c02706e6009c03884d90f9e00cc05285fd1dc500ce013803303ee0302019c82100e213640be8b13154a280401380f9012600cc00b8eeb123a25cc4b887270e4a390c629885903f20cac637892123722af2019c783004e0e9c03884d9037d009e0138033035e091c0e04027835e00240928027006601c426c80f9012603040078ad302fa001c4b880191dd64a445c686c7047a2c443188b5a835f21240d741258066009c03884d90b9d02de179846a804f) (ReplayFast.packedGroup 6 0x26c44d78c531846260481485e4864f1c142568b5680d3003c19380351686007c59f806915dd0c9e11f800f21c600d2189c089070e2a9a187c44107cd0c3689786ed24ae1ae217fc3430d7d0bf6121908085f713e4656912885f312844a580f383ce03ca120c2431c9906fe376876f04820c4c37187b5037e1ae211ec7cd0d761afc1f1870524f2066a0bac4ab0942446c0b484ee822b025440886e705ee41b481886e7085e14f411e81b507d205d40b78dcd1e6a020c01c856502290bde25386b885eb1bb476742df84ee0b7a179c4ab0d150bc633782d685df163445342dd849607cc2ef84a705ba05ea172c7c70f8219bc4ad882685bf098c04142db9032205c1318c4285b30e0c03c42d3834e4aec00b42d1a03e2e84609828c84632fdc2dc828c802b10ec01a82310e46211400a429f93fe2a9a00acd73002a20ec41c86b90db24afa118c035046210ec41d88390efe283c5b14231887600d407182490e460cac0ff8d7302ee0b444188231053e2d8c06b8a0f21763394032856719721fb2168c0e3049235cc41f877f0db226646748485008e2d8a118ce3917de2d8a08bc54f0b3e131c493892b1276229408b909d1f6a1822116c4c5124e24ac15e823104590b3e31d859918a625748a742c78d721afc3828a28806b00d456e80b5a5862b6a01ac9f503fe2b5439d859f016a26c44d789b919260b1c629895d1892377c0068ae1006a181c7c38e411cf620240db84790a4e0eac2828cff069d02d63e8807a812f02d404b42c7908a26c461681ff02a204f43188ad30b3216ec2478adb17fe1cd48468c43080e2f0c95542c1867a0e1c0e0800715650ac61248a26807b19ac01e40cd819a0c3201fc675007d08e6217823880e3465c03841e9908a07a2156c07d1cad0aae30186608047180c011429f8c06197a14ec6030b650a66301851c8523180c34740178c5a005a146c629002d05ee0bd80168507194400b42798caa005a13bc659002d09d630e801684e7185c00b417382e6005a0bcc179002d09c630d801684db194c00b42658a1e005a131c657002d097e28c801684bb146c00b425b8a26005a129ce3d002d092e2d48016848f1ff40068eb4848b1ff40068808807b18cc0dc402d805a00f211ec0250b5908e61cc82c0846f1fcc4ed423587ee10c210dc43b088d083e4078c9884131bc415842078fe635aa102c39916d9080e0068e7483f71bfc194411381fa20da000c001022507de38289a6806300c41e841eb886e0e8209fc38f027d07a620b858083af169c3c041d1908a08220e7c7052485033e38580ce80c30a8c03041cd8e7226a20c0c18102ed071667b80ac838349a407241bf890213a20d7c1c5018106a63e88d95101626c44d789b90c92191c6298c231bbe1f64600803705d9069e3138016833f18ac00b419b8c5e005a065c7d1097e26bc624825d01961d6c3ae8264830b381425685f51d423c0464d417d8ff220aa063c00d1692031c0474009801211f20b8c00908d1052e0048d14826700247e14125801228da07cc00924e5034600485fa8183002456440ad80122862053c0090bfd026e0048b468127002442a408f80122d32046c0091609022e004860081130024591408780122c5203dc00915bd01e60048ab080ef0024387405f80122ce201ac63715c100a61ad86dc8043002401480171646167c23e800d169a3d44303401f888a0ccc010837f003e08141728ba705ea3aec0da87cd0d7e121406d401f86661114010837f003e080c17a83db17ed007e199844500420de41bf803500f20b4c3a68545003e39dc121808700be1af200fc00900520ccc222803507da073c00f819b0046034406d807905a61d342a28d6d07de00841bc83811686177c03b4079804201ec03c8087866611141bc837f0db2116c6ea4079804200d4199844500f644741f6837906fe00a40e7801f049a02a403c407b80423cf401a8333088a0fb4010837f00f6021c0e789990d222e8a043c333088a00841bc8e7700be1aea03dc445066600a405380a9003e09343bf829d174501e622d8f2c806b0ccc22283ed0336008464d8f3d0069017e1ac85dc806b0ccc222837f006a017c17e8078806b0ccc22283ed06fe00a40fe801f03a200d202fc24d0ed600e43738ba30ae220547ce4021888a0ccc0148021058e0f92010c021088a0ccc014805f05f201e62dc8ba280ef2d0400687d51362314c2044065890a1afa02fcbf7054e01f45334021866600a422280211aee0e0400787d5135e312458f810f005227fc00b401f87ca07ac1f6400d801a3c1c014921e801b00347098087003e32d43be877508920194012833300be0dfc1bc83970499017e004800d002e1fcc7098087003e32d43ba84490092019403b8ae1169a0094199805f15660e1c59d87bf021e07341f38b2500f20c9c2508b0680bf047402f4079801a005c3f98e13003e1dd402486bf001a005c3f98e13010e007c65a87750092019403b8025059e089c35c827124c501de1998025089235cc15584850d7e088c6528d7706b21552032c00d002e1fcc709801f0eea021c65a844900921df4032925300ee0cec1bf8379049a09d413686ba80ef00340438e13003e32d4224806524a6011a032c00d010e0cec709801f196a07340ba800d1c26007c3bd8087002e1fcc3ba8cb50892012487790b5204a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec1eb875106b2068c66d86310b862e5468684750061068e1f78c4309560d5209dc7350dd61a2c87b848f041649b497d410d95722b3c07589f90ffa0fb4572874f021a161469c835903be0f2a032c3270e6a0e5c1e680650e0a43dc11082df05e9019639a82db00b204ec66d82df04ee098c6b4822124f212c4032819d8e323c8c85085751796066a09dcc43083211741b9825b05024aac13e410b800a1fdc08581af01d21f544d7866f1846209c600882b1b621d3c23d83ed0c6604ea085c73508061c1487b86b9044212ac25083051296336c0ce81a3138a137c955810b0759100e39a83cd0fee0014058c7d1136226bc4dc8c2d184631246ef84bb088a45ec058875103da43a21e6c36b03c21ddc186400582ca0012168c095011507ce136824b051a07cc201400585a2001418883cd24c10b4600282d1062309b416e89c485a300141e6806904da022c1684005879a0c440d7800503df025462081ee800b0c440d7866f0fee0f343ea89af1846066466a8adb18022c0400283e1006e202a188c66f0fee0f342708dae84830e5c376831104810f3639a80c302ca060451483cd06e609b42d843cd8e6a030c0b2818114521c6c3a781af0725060639a908d1b4212bc07e8c430f9a060466d43bf967e0d76061816515ba41741e683bf0e9e0e4a156c35d04be0ab222cc7f722f50bd61828cda81871cd454782f501850f5675883d488ab10dc46c444f885e3c42148c3b7085e271419983271e221fdc6ff866f05220a8403087d10e9e1d643ab875119e626bc4dc83e1184631246ef81ad006e06f400d880b0d4e27fc57d8579163a13342bb4327880e10bc4e2833312ae3af478882a100c20c9a226d0e315b50c0e1cb8407085e27144a9817308c61e9c041830304c6148a193c17902e6094c00d8b7301061c642ba8326873b2a941c38ad281430e5c050839d210a090c413882b0e9e108c37282fd131635ec79540cd8b0a0332225c5990c66223a1e6c26d0799112634083e0888309740cd43cd880e110492a83cd04a51106203881d24aa07dc12e825f0e2a0cec2208f10888f3dc406641af9c3206ba222c5991d8507b631981b70b7619ac7c3900b030600740f6443fa592060c01841178c6616ec2de866b1f0e27fc5f38d970306136c08b43918c660e4221ec677164d10ce3e883918cde16643fb89b1135e26e41cf8c2d12ba308c1c88ddf003a16ec3038c0109e611cc23f41bf831a06fc08544318ec6357a00ec64100391086131881c881b0ac412944098e8a47ac16f432784c60c9a1f6c7350e361c64514927921190fae63b8a0483df1fdc0f743e384ca15221ebce3715d90f4e92e8c28873b1be41ce43d182e6020a1a5cb7306950f360b98ec48793298c57640298eea1c6c0ec802913161bb42278a291b4203f43ef43c58666427a1dfc735232e37dc0bb8e670e6a20741f79043095e177c06f8354805f0c8c01743b98576375a1d9c4b31d4d034e01280fd03fe3e1c4ff84b3021e034c12489b48763144438c43a784b6005c1b7c36f02f21d9a080c173074e177c2ec810101150eb67a4829885a3092c16885da87570a6439043a7802e407c14642d387421a7a168c24b05a60b442ec43a18cd619bc593402983b21dd4014439b84b6005a06cc17701b2028611d80a0872b1f2c11d8cde87271fdc3378ca085eb37b417a84af1cce48aa1aac6bf04160d520cccc4d049609b40cc8c43080e280c41580630cd2069c12d8b1e833306644158a03189a0e161258dd683333134136881d049619a40d3828d11fa06642ef848323b50dfe12f81a686f700940548509054d0dd619a808e86e7096c38f4129844636dc094436f82e60d9c799817a86cf097438c409d928e30b47288c4912e202721b2c25b1e450d7614d92a7088209d41ee435b84be11021acc6410b6e170a1a9c08f00f603941fa891303fd0a261b78a3b05110d4683f91970e32097c12e825b0882006c8368032859b1ddc166434b86961c621a7c7190e660d2e12d8082868f209c43b869e86874b0c00743398112002431186a6866f023c046809b00122e72159d17705650cd62cc87d10c66342a197cc9b03ce10141ca42b991fa106c0b8414f8b0a003457080930fa2053c4d8830318a6261423640cd8cf619e441188250f360ae448683c501990ca64d78c230cde18dc23b432784b6069a182c41b129508b63a887d118423f3c6d889b70b36165c2ce855b0cf62ee411642cd84be1c620fbc173002d071685986750fa21614797880b136e26bc0e28e1b18921a1c82481b1085236ac171419380aa128407981f6810b0cf404a8069001e02e404287230faa26bc6118b45163e498492e8f8f0cea3b4c063826d23150216034800f012a02e43ea89b71c362ee45a28b3f163e2cd45568ac524ba19d411980850d361e5c5e28001860a000205cc33d070a06ba034c00f059a01a40c980b9095a1c1435e820b16ae037c7508adb0faa26c46518e5506a10b3604a823f00d2064c05c8705095a2d5c0f9800f02a227142c98adb05970c4c1c38ab515564b8c5574069812a08fc19382cd017207cc034816d001a1c142568a8f0c9614ec16592b113aa324c3e8800e859b0c9c0348095047e12b400782cd06ce1f440b689af184605042f242cd8c62003c04987231ada169c16683290faa0e04787432982da) (ReplayFast.packedGroup 6 0x103c4d8404b800a2d0a022c31b0de633ea006c00d000b0014022832b071e012c428840922461e3420f85470555012e20b8851243a3d1c18c4045800a01b456d800500da214439f8e99008a012c09e80508097001403688510e7e3a64025804500a205446f38c430a8601cc14e8da680db21440228bff22d6263c6214051a46e2d12002c00500a2003a034c0890b3e3f740434051800a014403480a501c2089410e88dd01be0e3c195841719b6059431882df010e04ec2cc844b1e4d0146002804500a221140a8817118862f0c2a1890f001d0146002800f000a01ec022805101f2001405287f70012022439a80ad080e10bc4e283331d7a2074038815d0c62399c3a782e5010e06ac8bd4051800a011419380f8808b011439f86ff2182214418d805119c209fa032c675139a1f5425989af1b3a1b72022c005008a02940a882b902e2310c20385390a8613940074045800a003c0028735008a0f3402f4045904201b40028009010e022404d820100f601943fb86331e3a011420940658e6a077c032406d800a030c0074069800a105c0b8405190a21cfc697853f17bd012e42882db0e8e327416f8b8a800b001402581e9231e07fc028821705550146002804b071e2f848c781d1041d012e002804b00d2211421d821b107226944a6809700ed012e00281510c6204f401a884503fe20848628051055210ec025821b035a072c05b8399014e015c05c86c30faa26c44d789b9185a25746248ddf00da045c08f406d8cd22c2c7fe85e70dd612cc48c4069800a012e6f08845087620e40258f7f108a0e5c21d8de1107215d453b8cb51eee283c0e581d706f2119c115871f0a72310a025c3971bc2090c2544005800a012c20b80691632237407080df044a0cd416f806c81630e940f380ff02b501a60258417000a1074036404b800a012c92f816b0096001492f8333089e28a457180b90fa626c4616840700d22c642cc86331cca383c55a848f04721afc0f388fc80d3012c002925f0666113c51481811689012e002804b00d202c408681cf05be07c45a2410d800a012c0348065168902c60ce8b4480d304345a2404b800a2b8c0258b090e0a01a458c85990c661f446868ab500aa10f2034c0c300d1012e0028b4b0b120dac89781e10e9e15cc58481270e460c32002c0050162105c0b288dd01c2012c06f821d044a1d2407a87d1135e308c09081a3084104863a48cdb07620b7c3a7845881630014058818f02422cfc39a832720ba077e0ef819c8243331c0c780b1000a07bc09081f301d24a4456780b90fa626dc4d78bb918924c8411e926107ae1cd4109423d8ea20e64413882d0f7a108c367822906fa34ac574421387320b34345843711b2128407e41f3816207bc0908005039e0b7c0f884e10b2647fc41341ef831e02c400281f301d205ac57387d11372377c0f78aee83e7063c058824f033a13840f98593104e20a43e889b71c36111a0f9c9c5066605cc22788fd23160b7c1398271044208f20cec735064e0f3416d81f105be09dc4098d69062e084c93c8c0b04a606720f8c73505b60f341938cdb1886106420d845104b60d2c6fe8f2321423dcc1ca837e80d70f0c34f86a3029a01ac17141ef864e048c57281c515d1063e0588005049609b47ad818f033314dc08d418f800a02c4125826d1eb604340c79261016204341278069031e280c27087d1136e26bc70d8c230332209c0668b00831f09b4125918b020223f2086c26d0186336c62184af04b6243a058c0b1031e2c4c085c633086502c60c78005024602c4086810b24c2101c1998239089e079c51488fd23161afc25582aa82174334085410d831e02c43fb866f021a07bc6d8829107ad07be39a86eb085a1a2c87b87770956128451482990e3d04360f783ec816304340c787f7000a1cd41e680b103bf073c38280551c961ae417c84a112fd063e0c78add03be02e41df41df800a063c33780c300d2046a0c7c18f03e243340ef41f1831e1cd40c08a290e3607be3a78dfe83bf001409181ef021719bc3fb810b0725063e061810c82171d643ab8b011016366c67981b3031e0b8a002c0050216105c070822503be0b7c5e441df800a2abc0858201158e0e2446e80df22320594589410b800a042c0ef816b20b9077e00281df0216019459f41df821600145578add1bd226bc611838706ba0c442c9915503e6138462e410b800a2abc56e8de9136230b41c38e65077e2c4a002c10b01c20874002810984a635ca002c0050216237408489c501c2089410e80df071e0cac09d81a3866a2c4209dc4170e6a336c6fe841f0a720aaa090c9c50666113c0b9817911fa462c16f827504e20a4c14b801b02f61324764410b82760484085926102d727140b988fd231609c46eb413b8242042c9308005024206bc3ea89af0216101c199844b162104860858005027613640f0812115b6164c577832116222ab41c38de9171e0f4c4d889af07e20fcc21384251946308c6c88c1719aa0c2c0f8822d166904ee09d810b09c2093c02c82410fa226dc4d78e1b18460c0c2c98d25088e259209dc10b021904863828397080e10bc4e28333089e254c26f87a7054e252c11d816b02424202086c4e11bfd042e002873502160c9c03281af01d24a443ea8acf15422ae407589b1136e26e46168ca31c36325c831810d09b2)) (q (ReplayFast.packedGroup 6 0x7f204bc065024e03a4101823104fe012c04b87d48463019409380e904061f543c78137007e08c456a89b118a6190c12283ef057e30b449a89b91bbe091c0b8816484631f544d88c530c86091409b82bf135e308c4dc8ddf04820de46168935136e2ee463480e915723b9c5678247007614c48be85bb0b861f0c075834905d20b8a101c1ef15ce1f4c58889af1846089c0cd412780ca049c052808700f6080c007816b00bd08b63c7822d081e274a116c66f0c86085c1a3874f059e25c20b5c72d0636023c32180ad0dfe02240048597006627544ec81ab1ca230ec6ef8323064a27dc00e843e80670edc019834702d625ba101c08f0c8601ec37f80e50516082c63f800e824f01940938b1903ae28841818ae3096a1f5457b89b1137230b462981311bbe080c12281fd857e0fbc5a281718f1e00ec29685310d3e16ec33485950b3205c20dac1ef000e2b9a0cdc72d006710bc019412780ca049c2c587d5012e012c0b2c03f163d025e21789af18461e3c3968391006700cc04b874f1706494c10b825b04a60592019c09724a61c6c38c834f06ce0a8412f8405006505c604b819b04ba097c19d830e824f01943ea8099024e2b4c0f9803f15a9049e3ea89af1892308c190821f03be072c16d81ef12ce085c362827481332b9c0c7803f15d10196032807b01f603a4072805f014a0224004800f002f1cb404c8e0513aa023461d8d8d1f9222d400b874f04f20d3a04cc72d042e026410040fb814a03ec118800e81f70c6c37f808f01ca001c4e9808916b2003c3a7872d0f6a2a3c093406581f61f540b88b3d164e497c5a289af18921cb47028b091f9201920b8c7d5135e308c07d80e9045606d40b8804a836b03ec07481b50faa08ac4d78c2302e21f544d78b35158a28445808b1f097e030c33a8363019505c639681fd0496005c0b882ad04f2020a0dac0fb01d21f5411586fd044e06d2115c9af18464c845768ae904020c341158aef0e5a381457280c307c1089e4d78c230cde18dc626830d06b907f6337872d189a085c04cc09908461d3c3998071044e368479d833b080a0f9a07dc6ff063603ec57181f315aa3b4c3a78adb0e5a381403340fb86361bfc07d81d703be0b6c3ea89b7135e33b4611821700961d3c396886d0f6a3814247857903a20d5426e416f8e5a019a0a0c06d136103ee18d86ff043e03ec217823101ba05bc2568ea10b1e1f5435e8221028208b45a241b599c613e464d8173170505be06e8231085e0e5c18d86ff00b2022c1428d59050e07f40da8177074e12bc253906d03f605bc1f443a78dfe3c0464d86b881bb0ccc21783970dfe0cbc72582f702ee25fc07b80dd0d7205bc25781fa84631bfc396886d1c960bdc25781fb02de2e0a116c9af18460ccc100830d06ba048431882dd046103ee18d86ff0fa626c40038aef0e5a21b472582f7095e338c0bb81fb01f6044c3b38066834f05fc7f44061849610bc19988ad12ae0f940bc806102f60a840d3801b0303129c792406584960602006c00d00c901ae006806a81430034050409d801a02720a7c00d04590016002814e873f00342bd42cb801a0b2a144c00d05110d1e006834686530034194439b801a33c219bc005066d0dd6002837486a700141a94395801a32ba167c00d059d06a600681a88583001416040c7800a031a1bfc00d19e500860028020803f001400f4027800a009a0aac00d02a90df60068492829b00340a64379801a0e7a1b7c00d08ed0526006814886bb003423d4135801a04d2020c00d00810d6e0068dac86b300346da420d801a08321aac00507bd05b6002816c805b0034016434b801a104a0e1c00d03850d060068c56867f00146dc4335801a26ca193c0050f290c66006882e84070014101414b800a052a18bc00d1f9d0c460068c58861b0034600430b801a36c2182c00513c90c0e0028dd8834300140d040bf801a02fa157c00d055d0c0600683008133003404c42f9800a4c1a17ac00d17110b9600683fc85bf003495842db800a40a2162c0051d35006600280188573001496042ab800a49ba14cc00d24450a5e0068ca0852700142df4291801a470a13fc005245909f600291ee837700340dd4277801a335213ac00d16c109ce006914284e300344864037801a00da136c00d0fb109a60068bbc84c7003463c4241801a0f0a0d5c00d035508f600688ba847300347204063801a018a115c00d11b508960068c268437001450e4217801a209a109c00d0c15083e0068606840300344154093800a024a047c005011d07ce0028ae083e3001455941ef800a2c5a0f4c0051691077e0028b3a83af00145a841d1800a2c1a0e5c005164906f6006860c835b003440241a3801a201a0cec0051595063e0028af4802f092c04b818f06b6005a0c7c171012e41b41ee83e705360cec041825d04f2005a090c66f0241060604b8b8302e30a0c39883a682d7003431b813482cb19a40cd415b801a26bc611847b0c620e6c5c141518892281a09ec00d1a4504ee8428ae8824f345c38c4121801a26e46ef89af184626c46298e7b0c6e1c8c1a340338066006a08fc00d0c6e36d208bc269023104360f080b8808b0114162805881ff00343218341067e32cc72240e1807e1f42061c00d0d1233cc0de8e6e812f05cc760836e80a301443e84073988a01b60038aee80a3) (ReplayFast.packedGroup 6 0x5b41278123017e1f444d78329016a308c3a7925d0522025c175858b0c860d7205fc4d9047e162c3e880ff0c86005c4d8803f185a314c5908a05163a09140a783451ab501b600b806b82da0b6c0634067802e05b40918067047e06fa033c7d11362001c0e18aec80b3005c0b6805909c2012c7698b1e80b3005c0b6824f00ce01641db87d500da089c05a874f012e01ac2c540b5935e308c14889b71c36085c29b80cd2221025e21783331d020a6c04b8737050612bc12d835f0a91025e1e88b8280db005c02c87d5135e308c14889b91bbe26dc5dc89b118a630b41db84d90e0a06542c582e507d600fc321806b16420d743a7826d017e0b9c0f18927163a090408c406b826e190c39181970621019e00b806582da0cfc16d829680b3093c00b80590fa626c44db89af000e386c6118af115da2b9411280cd06150166382819501ba1f52026ce1905b201ea00bc04d001e005c0228126809b005c0328045017200d40328017008a02e40d7838101d22b3c0f580b3225a1db4124897f099e00e2022c1e10089005e00b92c3001e005c032843b10964b0c00f80b507020e1c05c831b135609f40d08aad0636212c985804d22e61a42019c42f0855005e0328033011e01ec052805f0112005c03c8383018203ec043864310e203940b5800e802f00cc004808900be029403d806500b2023403380e9001e03940478017010e190c9648bf10269019e02f800f097e048c0478097010e165c32180e702d60cd4131834501da0394213842505c60d6a02cc03300be029403d808f00ca0e0402c80e901ca10bc1978e05010e003c32186fd0f1e08840fd405989b2048c00480a5011e1e3c11f80870c86003c0b580e507ea01ac3ae814a806701941c0803313ea2b8c56c873b15aa019c0d78a9f06361bfc036805915a20a1425f87d1018639bc114837f136e26bc0888bb918463124368830d078101b6032803315b2019c57181af0dfe01b4256886d089901b656a81f301c20e72033cad50e762b8c091806701962b42033cae300ca0e0437e8067030a12b47f68cb706e202ca033cad503e60384569403380ca0e1c0338aa7156a2aac33a803301962a8a019c065089a136433a8065070e27b40f880b90dfe0c6c3c7872d1c0a0e742cb80ff0c8606ac186803300d60702033c06501720e1c062806d00ce2d1405c838701ee162c0258b5d0c8630b46298245068a0b82033c065070202e40368387018a0344067872d0dfe0c6c21780670ece04740f284eb02b209bc35d40cf80da01941c380b9018a0402036c06501e62d1403280f30096019405c80cf04d608ec0e780f3054e015426c8387018a1bfc18d83810f1e01b4199842f0b160cbc085820312e2274c089410b87ca2fdc8368179093a05ea036c065070e1e3c0368a0d163a2c3c90a8aed052603fc0d5830d00d501b603283870f1e01b44e98aef063e2c7c33a8beb00d503ce05c826b04761bfc18d89e700aa073c1c380c50f1e1cb408581d716320c0c59380f303f6080c1d0895512e241244b382d3021e12cc2bc819309f503ce51081d704760a0402880f282171cb405c86ff0636279c02a826b039e0e1c062822d04360b6c0e581df03de0c1408583b703f618cc09a89d503561f141be410b83de08ec3c78281021603ca116c387017203141168b1d071a2c3a116c0b90dfe1e3c0df83b70b1607ec31d82218406274c09a4203985a0fac20741fb822a21b20dfc0dd0fa1044e1d08637068d03ce1b992ab010609744bf80f281bb26c40038098818b03740c2809701ee075c0628af681ef07f40a087d0812f061406e86ff06361cb443682f70d76025c257897f01ee08840bb81fb06ae0a940898767058606fa0fec2db0396077c06581d083872ba49908ae50197030c06541bf8e5a1d9c3da41b583ae042c0f7406b800e274c4b8889f006e01aa0cdc2c116b901ce1558ae7154216646c4406580ca4b0c00780652586012c03280b52586007c0394171936226bc0038c49079105be222808903962b545538b0b0c763622098c1b515a50486807819c822b12ac250906d17063ca40b9925902f5040637f872d1f3621b204bc6ff1c95019608a80650262045404b808702020294056808f00ca1b9c18d800f0e5a08b204bc11500ca025c0984101822a040403281210263049c007412182e2003a080c11500ca025c07481270202039204bc0950636025c0074115822a075c090866f00ca1b9c3ea89af1846312410b874f03963a3c7c34121822a01940908131024e012a098c1710095048608a8065026203a40938101031d04560328121024e04545a281658faa05945884115824201943ea89b118a6049c0b781011cf61c8c08a418b8c6e26e46ef89af184619bc10b830d06f209042484101812a092c08a8c9b04f204020b7c0650242049c3ea8141196d049e0c68a2920790486032816f097a1f5418d86e7024205c409381650b1505c63b1872d06a206fc81e416f80ca04c604a8044824f1f540a08ada812f1b9c3b1816e80cb019409380e9012e01ec0528087001e023c32180e5015a062c4ea89d313b2394462981311bbe460412283ef07f605c20c5c0e5011e190c02f81358386066c2cc866f026a0804186896f07c200dc3514097824e019404b8b1903ae28841818ae324be1f540c589b113720d641888c2d1bbe))) (q (q (ReplayFast.packedGroup 6 0xc00280350002016401b80b9210a066a01bc1ff0faa26e464b926b006e1f544d88c5304da07fc1ca89b91bbe26bc624800712ba30b431b8e7b007e1c8c392806703a622cc05f4059800a10ec01a800100b2069c05c4059800a00d40ff801700b2000201bc0171362314c1ca89b91bbe2c0c29b82071cf63fd401d40038002001401a843b000602e412182fd238a459c26b8e38800700040028061024600d40ff80170faa26c401b81ff0faa26c462983951372377c4d78c49000e25746168637040e39ec391803f00ce19ac4ff800311e9019e0148b1e806f14dc08d803680c3001401a81ff002e00041e780b900b302543ea89b1135e26e46168c5312ba001c6248ddf006e00fe1ca8637040e39ec12281b70e4a00fc027c935140100fe03781d3128222cc02c80bf161500de1018b12800b005c000816d006e013c56e873b15aa00140d7806115a2022c1cf87d11b2a108c01f86311fd22b4c84b80fc80c300040bf8fe908460dfa002c04f0e76005c56e89f5006e0e040b6812300c22b446ca880b06fe191c32481db036610a4393800480c31f44091804f15aa1cec4fa801702da00044d78c93065200fc61182d715a62d64100830d0c6217d4125874f15b6108c0f080af01d232dc740815b07b60182027c037000202e4842819b0fa2000401b80b9210a0e1c00b810d02da26c40658007018900de00b816d00021f544d889b7135e26e46498c531c36308c6ef804f13ea2b7439d8ad504720c3401f8ad3012a2b4446b803700aa1c9c0d182b71a6d013e0638001002e05b43ea89b1000e01cc02b89b9192e49ac6ef89af184626dc6768e1b18a6089c066804f04da09dc03680cf070a0244033830d027a16148884091812219ec0ee83150349033e5518aa70cea06a2027caaf16062b1c29b8b21009e080418690f321e20f82066c0950dd603740538115110d031e00b800102da024c3ea80c7019a048c4d880070196033c062c9f90189033e00b816d0faa048c1948399000202cc12482531bad032e09180170332032a066c399012a1bac06e8333085e31f40f58153056225fc05b84a1028e05143dc8fa0818f005c3ea89b1000e0004039816c818b4c840d48ae480e70dac09d874f1da501b613b826d15422ae457285852202019c33d831480cf09b4123805584ee099c8ca81e280931a24213817c8003019c0f9805503e20e1c00b81df03d21f444d78c49136e2ee463489b1185a086c039819d00da07fc73281ef0396012c33589ff1f0e2fcc340859f00920ae408884c1095a0b1c0a186bf0e36082c3a782610d360002039c06700aa1f444d78c49136230b40f981f100da07fc73281ef0396012c335859f00922a3c15c406d80ce005c0f481df02da0b6c185406780aa019c01a806d035e07fc00b86370faa26c44d789b918a625740038c49192e377c10382471cf6091493583ef00e61c940e988b3017e2ba41dc816e81870aec3e640bf873627fc7be8ce680e707fc31b80c316422e9c0ae839a80db019c01a81ff00aa005c0368387155e27b431b83130fa219ac4d889af1372324c11c91771892377c39388f5053d01b6033803503fe015431b87d51362314c0038e7b048a1c8c1f7806d1e7a02ec5d3406d80e62a3c0364067802e05b4033801702da02fc07480c500aa06bc00b87d5135e308c11380c707ae2c7490a80ce818f06bc3a88ed3035e1f4c3a88225136226dc4d789b9052e314c70d8bb91846325c33d867904da091c005926b018e0f82062c055035e03a400b816d20ba1f4c1138b21018a00fc58940bf802e0154165824f002e05b405f8055002e1f544dc8c9724d626bc61182911362314c136821f044e091c0668b1d242a2bb4067ced3007e0b7c3a7809721d103363ea89af184609dc4db8bb91c361d44185800b1da619ec06681e307c2249c1738118817f015400b8aaf1bd2087c11389af15e2308c29b8b2105220b7c0aa830d042e00fc1ae825302b643a431882dc80ab015405f81f301721f4c4d78c490732033c0ff843b0396012c4ff825516e9033e02a8017017e07cc05c8064818f01bc13882e71256045a05fc055017e031c00fc43b0732007c1998d7704aa397c1268cb51add031e02a80bf006a02e421d81ff07321f544d889af0282001c624825516f22ba2061caf102ce2b1a05fc055002e05b405f80b900cd02fe00b816d017e019c3ea89b118a6015409182470186032c13680c7161e00fc58e40cb935e308c00b82c50a6e0dba061c0170faa26c46298247135e308c091832900aa031413680c7163a485476980c305bd031e3ea89af184609dc4dc8ddf136e2ee470d875106163b4c005867b140a2afc176806f220208bc49585850231031600b87d5135e308c29b82df052e030e3a78096817f005c0b6805520ba3b9c3a88ed3254101663ea89b112ba30b42cc911904f616ec0dd820d0a0901561d78059104207fc01a843b221a015400f833314fe44b472f897f196a006c41f85170cd21c6439180bf0b160aa439b8b8302ba012431d81ad1382246c10940bf82ee060202ac05503be063c0e583210fa219ac2cf8317136226bc4dc9107185a31246ef81d1007a08fc0f7405580aa01b60b887d080ab1c1402a823f0fa226c409880070cee2ba202cc01702da0164033cad915ba1cec185405980da019c1db8059002e) (ReplayFast.packedGroup 6 0xb7c90a812f0a6d018e00087d5135e308c1488425084e26e464b89b118a6092c257828302663d6c93580590e463c640d182df07f20fdc02a853680b30004257824b0506177c2ec8ce306da13d41f1809e809b008402c804c80c30fac50040598faa26c44d78c93185a308c6248c4d08b2209402c800104a200b422292fd126a001a02cc0010faa26bc6118459189a20944dc8c9713622574195838f1e8e326c2778521095e13b402b81330c620c441f783bb230e06f493585590469015e000832b071e3d1c64d8e0480a7000425784a70d6a0032026c001071e094401b802d00b603440b2872d007e122c026807d082a37f4077825d1f510136000802f09dd00fe00080b1000213bc64d832b04b61c6472f8766807b00041c788ff0162326c27786b9094a055a016c6fd0076029c02b82ef000200ec02b86fd071e446c277816909421404083802d0d7100ee000838f0dfa0cac17d403780020e3c195824b1e8e326c27784af05063814099403587ee00ea019d26b000d00c6000838f065601f420a91591a324a62017c0811e32096c6fe402d8f560b22003c005000d00a600083a30446240c0828f19025100863e98099003f2bb4990830b04562bc200bc56101dd00466b98000801b0cc404f9270800f18dc1784005867a0002001c36901110006001800100f6005c002800d003e07840038010803f002404781ff0c6e026c04683370b0a1c8c00786c703b21dd4072807100a5001e000807b002e026c00681ff000a048c26c8095010e0024044808f0c6e02b404e8006801b000c0028001002e0e0404d807b014a024c044800d018203e4026842f066602cc63e81eb02a60924087897f016e133c0ed81e7028e051400f808d0b0a0ce4007859f1e320b3200fc6eb1d09004602680c0800b000400b8003013601ec056808f00be00140ff863701120024706801f010e001c4a38c2d013a31244b889ff025a1a8a003c0870112167c0478011000e3d744aa89710079007e000800500be023c0ff8637002e0224007809b1c1a02340048003070201ec00f8079009a030454780210e4603948bb889f12aa04b44ff401f84aa10ec11f8205003e1dec8bc855f0ada009407e910f06ed002e21d8fe880070004007800300161dd40ff8001011e18dc00b809b0052021c01681390cd20b3c4aa89711b1e023437586dd07660222016c00303fe000401480870b32023c03d80e5005e0d4a014c003001607fc000808f0c6e005c04d8095011a16140168139005219a439182b2805b000400b809b00160254046800303fe023c31b807b01ca001c4b8900b0111002e000805f000607fc00b809b00f602b404786370016021c01983b7011200247068011128e027448d803707360fbc8e74011801202240438599011e18dc05689f700d2477c5ca801122ee08dc4aa89710a4a06e423982f5064600c2008c7250e4e01bc49184990022060c22b802c8067000c0ff80010016021c2cc808f0c6e01ec0728125005f001c7ae89c712aa25c4728803d0111002e000800f0002005c04d800303fe023c31b805f00160224706808d095a10d40108dd704aa05dc16a82a312ae32d420283c51e320bfa010cea11bad002e00181ff0002023c31b801700be026c03d80ad01ca049419080070516271c4e089551336082c48d8089001200842cf8fc9073603c4281823d011a05840b186ab0d5a12b414482bd001e139435e83ff0e461c143cb800b01820c1c0fc4003800a005c0498001014a023c0178087006a03e40448009001e000c0198b58800702240478643002e029404d807b000613640a44033885e0ccc000808f0c86005c04d807b0e9e3a0403a803300f2114c689403386660e648968e5f00661cdc746403781d6190c12282af138e1f1c72880bc805f00140008017014a026c03d80ad011e16d404a808d0b0a00d40608089001200dc5ac89a113aa274c4eb89d90e4a1c9c47b8e431876314c70d8ddf096e091c3cd8d8f03f2200c490802f069a096425c4037800200d400780f90e9e10bc2f48dd6806b000400280a500f60224006c08f210a0dac072874f042100160008017014a026c03d808f00be1d4400280f9011200241b48b59011a274c0018c53010e12b400780350c6218dc00682dd0496025c78a828c806b0004052808f029626041f78723058e3ca2006c6310c6e092c7ad40058002029400b809b00be1d4403d808f011200241b48b59011a274c00380e50006021c11f80851d422a3c3918f1919ae10140b9827903ee0a3412f87151f461a42001c6430695000600b800303d207cc000800503e237a44d889b7135e26e46168ced1892377c00681ff1cca07bc04a81d1064e072c04580d30cd627fc805817711ae04ac3188c3f09cd003600b800303e600140f88de9135e3124611800103d205b413b81cb05b6018c186804b014209fc07483e102a20d041c28304800b000400b800303d207cc10d8123000a07443e889b1135e26e46518c491bbe00340ff843b039619ac4ff88d71fea3cbc08781b1085244b40c782fd02410036001801703d200140e887d11372377c4d78c23136e386c193812302da09dc09e81cb05b63cbc03188d703660b8a002c00303e600040868001002e000c0f486c3012a1bac0e587d503de0c144d889af137200346168c491bbe075c0f681fe8007)) (q (ReplayFast.packedGroup 6 0x272400683810656002c7a380a3042a022c015401b8002001400f800d16c6043c195800b049e07fc09185630716240400d80210fa226c44d78c2d18a6312403083c9004e015c31b8e7b0baa091439283f903c500861d4800080370004195828f1cbe006c21d884b0ee220e200fc00d004200b4017803f009a00d400f87d1136226bc04c8c2d18a6308c02788590baa3ac448f8054805f007c010800d005e063c019800106560e0422a854b0d8607a40f781d7024600644d789b903960b6c6118c491bbe071418683d480670084035802f80020cac0068381005e11542a580450246007c010816d008200840b6801f0fa226c44d78033013230b46298c2300c2011c588829500922c7a023c737008d0116000832b09de01f4952402f8002007c010816d012600c427780810a4201043e889b1135e30b46118061005e02640338f19076a0d92017c02d004202a42a5831d0042024c0b6801f001a0e043e889b1135e30b46298c2300c20a44211846507de00bc863872705562164184404196260384590403f955e0e24563401f800200341c0802d007a0cac7a384ef095e013401a801f0fa200fc12582830265007e3e88001012a0034010802d007a00d41c0832b1e8e13bc02689af007e007c61180591e32019c92e8b59140900f6000800d0702040c8758be2807302a43bb8188805f1f4462a81a2805b000424f8001005a0084049816d049e00341c080391a3200c488d808b00561f4424580b5067e4974020802e8057000406c84af032200aa01cc215000100b600080210ac6048c0b6824f1a320ea41f787d103fa26c405a8c530ee643a2010c021001a0114016803500d200f400091871022446a016c00100420114006838100a61b9c016803d009a020c31b84450cde35cc02d8423087231346e689d504e600e461d8e1f1615016e00086e711fe312c06b8485091235e449c8039038e1e7c3d1846a80a700041958021001a0e047a3881109dd01360ce838903e100860008021001a01340f8838904a20672026c0210076048c0fe81d6806b2b341c48ab48043003401a8021009a1f444d78c4900a62c242858b3c80a71f4401fcc930652001c1c489f0806b00340108035159a0e2455a80370076016c068803f168900d6000800d070200dc01a848b0097042400040358002008401b802d0fa2034402d878f024602c401f84ef0a4202644d88c2d00c2314c42c804b0cea15fc01a404b935e308c5f5836e806b06b401a90c680430944000400d804200340324021801a014c000832b001a00841c7804b008e235404b405383ae1f4c4d78c490002072c50b8eae804b127c0004015800a0052006c005004201c4037800d0faa26c46298093004a1c8c0d682f900623c62012c06f004200343ea8041135e308c4d88c531926011c03b8001012600c42778081008e0e3c19583d9004a122c14c83ef01de4a6487a8ed703924bbc6254041936230b403d8bed01090096091816d008e2bbc14c8eb1100647fc020400d801a1f4c4d88c531cf60014012801500410096006806f0fa600940918033865205b2012c9b9192e01bc019400d8002014c03780210fa600944d88c5303460fbc0508001013e151425386b70019014e000806f012200843e9802506b226c462981a307de18c403980530143087406440538002092c0298132804b000439180730142009410e836d066212bc10c92708143014c04fc00103fe024c125803109de0a0c15a85df02060b42039c00103fe024c0188e9680df00840378073004202ac04f80a70042027c37380730f1e1b0c39186b9091e1f4c31b8d710141027e03980910042020e00086e71faa042201ec04500b61b9c068803c80e70004010881122361b9c039809f010502ae3738073031a0a0421840a797a20d6203dca0100f502860c58b18813f0414077404780020e3c1958047059a115204ec00103fe1bac3ba81cd1d8e34cc36e8281099a132c1d54091813a0244391811e813b000401086eb0656025e000838f081a35ca03dcb1900f62b9a048c00100420e3c37581750d150216649800702d9011e000838f06560b3421b813f01c6054c05d82490036094c02381d5088100ce649803302d901ee1da8b1280ef2fac1ac4073995a0002038c1ff002a047a037c76b015501a6000832b04110086010806900cb01943ed406d98e60002034c02100d21f5400bc9b1135e31246298c2d000207fc5b1810f002d01a6010800103fe0cac5b1810f0faa26bc62489ff018501964d78c49000207fc5b1810f004d018e00084ad020617d412b85e102ee13b42d380d480af28540288b12802f000448989ff07de005c585404d80ae00b2010c02103ae0134031833f0725018e010804d0f1e06d401081d7009a19bc0e580570b3e1f6c6b182b8809b00840328021006e00040ef8251003226bc624802d03960b6c1828d0f03a10086010816d0042018c3c7804d15ed018e0108b3d00c62c9c02b87d30742167c82d8b0880c7018c010816c80c700843c78af7006e01360008b1914420c0c3e9831106b226c41f783f907ee30b407780df0886170a015c0011d2e1afc111807680431f544dc8c93192e0084194802b000d008600087d5135e308c4d88c2d009a024c010838f006213bc031806100ce3c64017825b0e320db487590a11e2a150c91a819e80cf) (q (ReplayFast.packedGroup 5 0x1401e84af0002013c0078437005a012429c85a4801f000c04080388013001c0498007000600c40218f1905e5001601280038016003c01a801d0016000c0ff805f0032006c01f8637000a004404482551c1a0934046801f053a00bc256804e800b002c01a801b003200a401d804d0056021c06f83ef091e166431d85c120ed000e01a801d0016001404680a50006017a002c01d006a002c028805f014a1d44002866f0c6e335c10b87230e4e1c944ea89d313b230ec6c6895d1bbe01b406086210d360024043806300f202242cf8bf304660e6c33e820f213a004a004c01d00a21d442cc8269030e00cc1dd815f077a1aac18c4005803a001c005803500a2024c02f80a50ea200c40218027010e190c0448009029600141f78e51222a0102013c00b00b21cdc007401d800e002c04d400780160d0c0058051006a009c0438643000e1b9c3c780a5011200242cb8301000a09cc4aa89711ca20c341a089672112007426d814c804f001c373809509e20042003c00b0686002c007800b00be009c01b800b014a001c005803500a2021c31d86fd10da123c02a8552806f002c007800b0e5a381401380a500be001e005803500a2022433f859f011a001c68740278016003c00580270e9e00dc052805f00a200d40058089010e165c004864316b200141398c3b0dfa4b240464027806e1cb438c825b0036012c0228026800f30ec00340559ca2001a029c00b001d014600580ac806b002c047400d8022094c12480348017002c00b800d00363772000c36d0001013e2768000809b3464000404981c60002002c00505ad010e2778000808303bc000403f97b2000201ec891000100ee9008000806b32c40004033800a0f1a017c8d5000100b609980008057294c000402789160002010c40b0001007e47f800080370e3c00040198656000200bc40100010036000800b065a10041d28c3908c210441b0807f01ea00340ff8043189e10d401185c503ca01d4231400d80360004006800b242207bc1d2832d08020d8406f837500310036000800d002d006e000801780160cb42008411002d003600083a500160cb4200836101be48443c780190fa226c46498c2d001a41cc50040198002002c200832d00760e9461c836108c203d42528741127200042308253074a0cb420083611872020407a84a504ca1234794837b09a9005e0498001074a1004217846500ea3ca2006c051000e2c62005c949000200340058017003e2d8c08781ff13fe0a7c1c48abe802f000400f81ff002e2d8c08781cb13fe231c4dc8018802f007c01e80170fa1002e000801f001a0e041958b6300361f24000801f0036) (ReplayFast.packedGroup 2 0x2980030002005c0068dd70036008421788ad18fa255c06d8023023a02ea000c0030016001c0028001013a0cdc0ff400580060054000c007001602940498009000e002c0018035003a02340188043008e18dc3378001010e16640fa805d12e60fbc7288bb50081000602180811e32))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h52 h53 h58 h59 h64 h91 h96 h107 h112 h113 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3167,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1508 96),(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3997,Z1000,Z1000⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z460,Z3582,Z460,Z460⟩,⟨Z1158,(R Z4108 u53 53),Z1158,Z1158⟩,Z1851,(R u114 Z2687 114)⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,Z1375,Z2023,Z2850⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z884 114),Z3937,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1532,Z2315⟩,⟨⟨(R u71 Z309 71),Z3425,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4018,Z1045,Z1045⟩,(R u114 Z1722 114),(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨(R Z522 u107 107),Z3635,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1223 57),(R Z4128 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3830,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1411 91),(R u57 Z2078 57),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3291,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3957,Z931,Z931⟩,(R u91 Z1571 91),(R u48 Z2340 48)⟩,⟨⟨(R u1 Z370 1),Z3471,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z556,Z3670,Z556,Z556⟩,⟨Z1272,(R Z4159 u53 53),Z1272,Z1272⟩,(R u70 Z1947 70),(R u114 Z2791 114)⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1437,(R Z2142 u58 58),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3322,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u52 52),Z3977,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1632 96),(R Z2377 u112 112)⟩,⟨⟨Z424,Z3515,Z424,Z424⟩,⟨(R u7 Z1122 7),Z4061,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1822 u52 52),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z596,Z3737,Z596,Z596⟩,(R Z1318 u122 122),Z1979,(R Z2832 u53 53)⟩,⟨⟨(R Z760 u32 32),Z3897,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R Z2169 u122 122),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3181 u58 58) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z840 u113 113),Z3921,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1512,Z2298⟩,⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,(R Z4005 u53 53),Z1004,Z1004⟩,(R u65 Z1681 65),Z2401⟩,⟨⟨Z469,Z3591,Z469,Z469⟩,⟨(R Z1184 u32 32),Z4112,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1879,Z2691⟩,⟨⟨(R u6 Z642 6),Z3791,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,Z2038,Z2856⟩⟩,⟨⟨⟨Z35,(R (R Z3233 u59 59) u64 64),Z35,Z35⟩,⟨Z898,Z3941,Z898,Z898⟩,(R (R Z1555 u27 27) u32 32),(R Z2325 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3433,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z4023,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z530,Z3645,Z530,Z530⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u121 Z2096 121),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z939 91),Z3961,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1576,(R u48 Z2345 48)⟩,⟨⟨(R u1 Z382 1),Z3488,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2610⟩,⟨⟨Z562,Z3708,Z562,Z562⟩,⟨Z1286,Z4163,Z1286,Z1286⟩,Z1952,(R u114 Z2796 114)⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1449,Z2147,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z3981,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1637 96),Z2382⟩,⟨⟨Z434,Z3522,Z434,Z434⟩,⟨(R u7 Z1129 7),(R Z4080 u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,(R u114 Z2675 114)⟩,⟨⟨Z607,Z3743,Z607,Z607⟩,(R u91 Z1349 91),(R u71 Z1994 71),Z2836⟩,⟨⟨(R Z787 u112 112),Z3901,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),(R Z2192 u44 44),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z868 u50 50),(R Z3929 u53 53),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1517,Z2302⟩,⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4009,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1694,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,⟨(R u96 Z1194 96),(R Z4118 u53 53),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1884,Z2729⟩,⟨⟨(R u6 Z650 6),Z3818,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1403 91),(R Z2061 u112 112),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3245,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3945,Z911,Z911⟩,(R u96 Z1562 96),Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3439,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4029,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,(R u114 Z2579 114)⟩,⟨⟨Z538,Z3654,Z538,Z538⟩,⟨(R u121 Z1252 121),Z4138,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1924 6),Z2782⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1419 96),(R u121 Z2109 121),Z2906⟩⟩,⟨⟨⟨Z162,(R u96 Z3305 96),Z162,Z162⟩,⟨Z953,(R Z3969 u53 53),Z953,Z953⟩,(R u96 Z1617 96),Z2360⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1794 u107 107),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z574,Z3715,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4167,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2811⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,Z2154,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3987,Z981,Z981⟩,(R u1 Z1644 1),(R u48 Z2386 48)⟩,⟨⟨Z446,Z3550,Z446,Z446⟩,⟨(R u71 Z1144 71),Z4086,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2679⟩,⟨⟨Z613,Z3759,Z613,Z613⟩,(R u91 Z1360 91),(R u71 Z2002 71),Z2840⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R Z2196 u59 59),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3933,Z876,Z876⟩,(R u96 Z1522 96),Z2307⟩,⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4013,Z1037,Z1037⟩,(R Z1716 u50 50),(R u48 Z2437 48)⟩,⟨⟨(R Z500 u27 27),Z3613,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u96 Z1204 96),Z4122,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3826,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R u91 Z1407 91) 96),(R u57 Z2070 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3951,Z925,Z925⟩,(R u96 (R u91 Z1566 91) 96),(R u48 Z2333 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1260 121),Z4155,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1429,Z2124,Z2910⟩⟩,⟨⟨⟨Z189,Z3318,Z189,Z189⟩,⟨Z963,Z3973,Z963,Z963⟩,(R u96 Z1624 96),Z2365⟩,⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2627⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,Z1306,(R u7 Z1974 7),Z2815⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,Z1460,(R Z2164 u122 122),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3352,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3993,Z990,Z990⟩,(R u1 Z1653 1),(R u48 Z2390 48)⟩,⟨⟨Z453,Z3568,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4102,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,Z2683⟩,⟨⟨Z622,Z3763,Z622,Z622⟩,(R (R u91 Z1371 91) u123 123),Z2011,Z2845⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,Z2269,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1509 96),Z2276⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3998,Z1001,Z1001⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨Z463,Z3583,Z463,Z463⟩,⟨Z1163,Z4109,Z1163,Z1163⟩,Z1852,(R u114 Z2688 114)⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,(R u48 Z2025 48),Z2853⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z886 114),Z3938,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1534,Z2317⟩,⟨⟨(R u71 Z310 71),Z3427,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4020,Z1048,Z1048⟩,Z1724,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,⟨(R u57 Z1225 57),(R Z4129 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1909 6),Z2753⟩,⟨⟨(R u70 Z674 70),Z3831,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1412 96),(R u57 Z2080 57),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3292,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z933 91),Z3958,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1572 91),(R u48 Z2341 48)⟩,⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2594⟩,⟨⟨Z557,Z3680,Z557,Z557⟩,⟨Z1275,(R Z4160 u53 53),Z1275,Z1275⟩,(R u70 Z1949 70),(R u114 Z2792 114)⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,Z1438,(R (R Z2143 u44 44) u58 58),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3323,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z974 u52 52),Z3978,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1634 96),(R Z2378 u112 112)⟩,⟨⟨Z425,Z3517,Z425,Z425⟩,⟨(R u7 Z1124 7),Z4062,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1823 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨Z599,Z3739,Z599,Z599⟩,(R Z1319 u122 122),(R u71 Z1988 71),Z2833⟩,⟨⟨(R u96 Z768 96),Z3898,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1471,Z2181,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3183 u58 58),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3922,Z845,Z845⟩,Z1513,Z2299⟩,⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1009,(R Z4006 u53 53),Z1009,Z1009⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨Z472,Z3593,Z472,Z472⟩,⟨(R Z1187 u32 32),(R Z4113 u107 107),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1880,Z2692⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1396 u27 27) u32 32),Z2043,Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3234 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z899,Z3942,Z899,Z899⟩,(R Z1558 u32 32),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3434,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z4026,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u114 Z1731 114),(R u57 Z2502 57)⟩,⟨⟨Z532,Z3651,Z532,Z532⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4135 u53 53),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1920 6),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z682,Z3840,Z682,Z682⟩,Z1416,(R u121 Z2098 121),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3299 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z942 91),Z3962,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1578 91),Z2346⟩,⟨⟨(R u1 Z383 1),Z3491,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2613⟩,⟨⟨Z566,Z3710,Z566,Z566⟩,⟨Z1290,Z4164,Z1290,Z1290⟩,Z1958,(R u114 Z2797 114)⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1450,Z2148,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3331,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3982,Z978,Z978⟩,(R u96 Z1638 96),(R u48 Z2383 48)⟩,⟨⟨Z437,Z3524,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4081,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,(R u114 Z2676 114)⟩,⟨⟨Z609,Z3749,Z609,Z609⟩,(R u91 Z1350 91),(R u71 Z1997 71),Z2837⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,(R Z3930 u53 53),Z872,Z872⟩,(R u96 Z1518 96),Z2303⟩,⟨⟨(R u7 Z296 7),Z3390,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,Z1695,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z481,Z3606,Z481,Z481⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,Z1886,Z2730⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1404 91),(R Z2063 u112 112),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3247,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z919 u27 27),Z3946,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1563 96),(R u48 Z2330 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4030,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,(R u114 Z2580 114)⟩,⟨⟨Z539,Z3656,Z539,Z539⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4139,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1925 6),Z2783⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1420 96),(R Z2112 u107 107),Z2907⟩⟩,⟨⟨⟨Z163,(R u96 Z3308 96),Z163,Z163⟩,⟨Z956,(R Z3970 u53 53),Z956,Z956⟩,(R u96 Z1620 96),Z2361⟩,⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u107 107),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,(R Z1294 u58 58),(R u7 Z1968 7),Z2812⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1454,Z2156,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3339,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z3988,Z984,Z984⟩,(R u1 Z1647 1),(R u48 Z2387 48)⟩,⟨⟨Z448,Z3563,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4087,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2680⟩,⟨⟨Z616,Z3760,Z616,Z616⟩,(R u91 Z1362 91),(R u71 Z2003 71),Z2841⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,Z2263,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3207 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z878 114),Z3934,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1523 96),Z2309⟩,⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4014,Z1039,Z1039⟩,(R Z1718 u50 50),(R u48 Z2439 48)⟩,⟨⟨(R u91 Z503 91),Z3620,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u96 Z1207 96),(R Z4123 u107 107),(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3827,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1408 91) 96),(R u57 Z2072 57),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,(R (R Z3260 u123 123) u125 125),Z88,Z88⟩,⟨(R u91 Z926 91),Z3952,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 (R u91 Z1567 91) 96),Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3467,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3663,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1261 121),Z4156,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1941 70),Z2787⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R (R Z2138 u44 44) u58 58),Z2911⟩⟩,⟨⟨⟨Z190,Z3319,Z190,Z190⟩,⟨Z965,Z3974,Z965,Z965⟩,(R u96 Z1626 96),Z2372⟩,⟨⟨(R u65 Z412 65),Z3510,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),(R Z4058 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2630⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,Z1309,(R u7 Z1976 7),Z2823⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,Z1462,(R Z2166 u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3353,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3994,Z992,Z992⟩,(R u1 Z1655 1),(R u48 Z2392 48)⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,⟨(R u71 Z1153 71),(R Z4103 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,(R u114 Z2684 114)⟩,⟨⟨Z625,Z3767,Z625,Z625⟩,(R (R u91 Z1372 91) u123 123),(R u48 Z2016 48),Z2846⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,Z1499,(R (R Z2270 u107 107) u112 112),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3179 u58 58) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z832 65),(R Z3919 u107 107),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1510 96),Z2283⟩,⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,(R u65 Z1675 65),Z2398⟩,⟨⟨Z466,Z3585,Z466,Z466⟩,⟨Z1170,Z4110,Z1170,Z1170⟩,(R (R Z1875 u5 5) u53 53),(R u114 Z2689 114)⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,(R u48 Z2028 48),Z2854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z889 114),Z3939,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1549,Z2320⟩,⟨⟨(R u71 Z311 71),Z3430,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4021,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u114 Z1725 114),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z528,Z3642,Z528,Z528⟩,⟨(R u57 Z1226 57),(R Z4130 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2767⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1413 96),(R u57 Z2081 57),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3294 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),(R Z3959 u107 107),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1573 91),(R u48 Z2342 48)⟩,⟨⟨(R u1 Z377 1),Z3473,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),(R Z4043 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2606⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨Z1281,(R Z4161 u53 53),Z1281,Z1281⟩,(R u70 Z1950 70),Z2793⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,Z2144,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3324,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z975 u52 52),Z3979,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1635 96),(R Z2379 u112 112)⟩,⟨⟨Z431,Z3519,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4078,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3741,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u71 Z1991 71),Z2834⟩,⟨⟨(R u96 Z771 96),Z3899,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1476 u125 125),Z2188,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3184 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3927,Z847,Z847⟩,Z1514,Z2300⟩,⟨⟨(R u7 Z293 7),Z3385,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z4007,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1687 u113 113),Z2424⟩,⟨⟨Z473,Z3595,Z473,Z473⟩,⟨(R Z1189 u32 32),Z4114,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1881,Z2693⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1400 u27 27) u32 32),Z2049,Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3943,Z902,Z902⟩,(R (R Z1559 u27 27) u32 32),(R Z2327 u125 125)⟩,⟨⟨Z315,Z3436,Z315,Z315⟩,⟨Z1057,(R Z4027 u53 53),Z1057,Z1057⟩,(R u114 Z1733 114),(R u57 Z2503 57)⟩,⟨⟨Z533,Z3652,Z533,Z533⟩,⟨(R u121 Z1249 121),Z4136,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1921 6),(R u114 Z2780 114)⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,Z1417,(R u121 Z2100 121),Z2902⟩⟩,⟨⟨⟨Z141,Z3301,Z141,Z141⟩,⟨Z947,Z3967,Z947,Z947⟩,(R u91 Z1579 91),Z2348⟩,⟨⟨(R u1 Z386 1),Z3495,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z4047,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z567,Z3712,Z567,Z567⟩,⟨(R Z1291 u58 58),Z4165,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1962 7),Z2803⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,Z2150,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3333,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3983,Z979,Z979⟩,(R u96 Z1639 96),(R u48 Z2384 48)⟩,⟨⟨Z440,Z3545,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,(R u114 Z2677 114)⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,(R u91 Z1356 91),(R u71 Z1999 71),Z2838⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3931,Z873,Z873⟩,(R u96 Z1519 96),Z2304⟩,⟨⟨(R u7 Z297 7),Z3412,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4011,Z1034,Z1034⟩,Z1698,(R Z2432 u112 112)⟩,⟨⟨Z487,Z3610,Z487,Z487⟩,⟨(R u96 Z1198 96),Z4120,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1889,Z2736⟩,⟨⟨(R u6 Z653 6),Z3824,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1405 91),Z2064,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3257,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z922 u27 27),Z3947,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u96 Z1564 96),(R u48 Z2331 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4031,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1747,(R u114 Z2583 114)⟩,⟨⟨(R Z549 u44 44),Z3658,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4153 u53 53),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1935 70),(R u114 Z2784 114)⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2117,Z2908⟩⟩,⟨⟨⟨Z187,(R Z3311 u112 112),Z187,Z187⟩,⟨Z957,Z3971,Z957,Z957⟩,(R u96 Z1622 96),Z2362⟩,⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,(R Z4053 u107 107),Z1105,Z1105⟩,(R Z1797 u107 107),(R Z2620 u59 59)⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,(R Z1295 u58 58),(R u7 Z1971 7),Z2813⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2158,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3341,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3991,Z986,Z986⟩,(R u1 Z1649 1),(R u48 Z2388 48)⟩,⟨⟨Z450,Z3564,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1842,Z2681⟩,⟨⟨Z618,Z3761,Z618,Z618⟩,(R u91 Z1369 91),(R u71 Z2004 71),Z2843⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,Z2264,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z880 114),Z3935,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1525,Z2311⟩,⟨⟨(R u71 Z303 71),Z3422,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4015,Z1041,Z1041⟩,Z1720,(R u48 Z2450 48)⟩,⟨⟨(R u91 Z506 91),Z3632,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1212,(R Z4126 u107 107),Z1212,Z1212⟩,(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3828,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1409 91),(R u57 Z2074 57),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3955,Z928,Z928⟩,(R u96 Z1569 96),Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R Z553 u44 44),Z3665,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,(R u70 Z1944 70),Z2788⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z968,Z3975,Z968,Z968⟩,(R u96 Z1628 96),Z2374⟩,⟨⟨Z417,Z3512,Z417,Z417⟩,⟨(R u7 Z1118 7),Z4059,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,Z1312,(R u7 Z1977 7),Z2824⟩,⟨⟨(R u48 Z746 48),Z3895,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1465,(R Z2167 u122 122),Z3095⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,(R Z3995 u107 107),Z998,Z998⟩,(R u1 Z1656 1),Z2393⟩,⟨⟨Z457,Z3570,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4104,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,(R u114 Z2685 114)⟩,⟨⟨(R Z627 u69 69),Z3769,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R u48 Z2019 48),Z2847⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R (R Z2271 u107 107) u112 112),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3180 u58 58) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z835 65),(R Z3920 u107 107),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1511 96),Z2297⟩,⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z468,Z3589,Z468,Z468⟩,⟨Z1176,Z4111,Z1176,Z1176⟩,(R (R Z1877 u5 5) u53 53),Z2690⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,Z2034,Z2855⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3232 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3940,Z892,Z892⟩,Z1550,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3432,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),(R Z4022 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 Z1727 114),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z529,Z3644,Z529,Z529⟩,⟨(R u57 Z1234 57),(R Z4131 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),Z2768⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1414 96),(R u57 Z2083 57),Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,(R Z3960 u107 107),Z937,Z937⟩,Z1575,(R u48 Z2343 48)⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4044,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2607⟩,⟨⟨Z560,Z3707,Z560,Z560⟩,⟨Z1283,Z4162,Z1283,Z1283⟩,(R u70 Z1951 70),Z2794⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1445,Z2145,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3327,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z976 u52 52),Z3980,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1636 96),(R Z2381 u112 112)⟩,⟨⟨Z433,Z3521,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4079,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1825 u44 44) u52 52),(R u114 Z2674 114)⟩,⟨⟨(R Z602 u5 5),Z3742,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2835⟩,⟨⟨(R u96 Z777 96),Z3900,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1477 u125 125),(R (R Z2191 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3928,Z856,Z856⟩,Z1516,Z2301⟩,⟨⟨(R u7 Z294 7),Z3386,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4008,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨(R u96 Z1191 96),Z4117,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1883,Z2698⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 (R u91 Z1402 91) 96),(R Z2059 u112 112),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3237 u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3944,Z905,Z905⟩,(R u96 (R u91 Z1561 91) 96),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3437,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4028,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u114 Z1736 114),(R (R Z2511 u50 50) u53 53)⟩,⟨⟨Z535,Z3653,Z535,Z535⟩,⟨(R u121 Z1251 121),Z4137,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1923 6),Z2781⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1418 96),(R u121 Z2107 121),Z2903⟩⟩,⟨⟨⟨Z161,(R u96 Z3303 96),Z161,Z161⟩,⟨Z951,Z3968,Z951,Z951⟩,(R u96 Z1614 96),Z2354⟩,⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z569,Z3713,Z569,Z569⟩,⟨(R Z1292 u58 58),Z4166,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1452,Z2152,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z3984,Z980,Z980⟩,Z1640,(R u48 Z2385 48)⟩,⟨⟨Z443,Z3546,Z443,Z443⟩,⟨(R u71 Z1142 71),(R Z4085 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2678⟩,⟨⟨Z612,Z3758,Z612,Z612⟩,(R u91 Z1359 91),(R u71 Z2000 71),Z2839⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R (R Z2195 u44 44) u59 59),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z875 114),Z3932,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 Z1520 96),Z2306⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4012,Z1035,Z1035⟩,Z1704,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R Z495 u27 27),Z3611,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u96 Z1200 96),Z4121,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1890,Z2742⟩,⟨⟨(R u70 Z661 70),Z3825,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2067 57),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z924 u27 27),Z3948,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 (R u91 Z1565 91) 96),(R u48 Z2332 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z4032,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,(R u114 Z2586 114)⟩,⟨⟨(R Z550 u44 44),Z3660,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4154,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1938 70),(R u114 Z2785 114)⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2122,Z2909⟩⟩,⟨⟨⟨Z188,Z3317,Z188,Z188⟩,⟨Z962,Z3972,Z962,Z962⟩,(R u96 Z1623 96),Z2363⟩,⟨⟨(R u65 Z409 65),Z3508,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,(R Z1798 u107 107),Z2626⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,Z1303,(R u7 Z1973 7),Z2814⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2161,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3351,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z3992,Z987,Z987⟩,(R u1 Z1650 1),(R u48 Z2389 48)⟩,⟨⟨Z451,Z3566,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4089,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,Z2682⟩,⟨⟨Z619,Z3762,Z619,Z619⟩,(R (R u91 Z1370 91) u123 123),Z2005,Z2844⟩,⟨⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,Z2265,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3210 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3936,Z882,Z882⟩,Z1526,Z2313⟩,⟨⟨(R u71 Z308 71),Z3424,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4016,Z1043,Z1043⟩,Z1721,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3633,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1216,(R (R Z4127 u53 53) u107 107),Z1216,Z1216⟩,(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3829,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1410 91),(R u57 Z2076 57),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z929 91),Z3956,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1570 96),Z2339⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R u6 Z1077 6),(R Z4038 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z554,Z3666,Z554,Z554⟩,⟨Z1270,(R Z4158 u53 53),Z1270,Z1270⟩,(R u70 Z1946 70),(R u114 Z2790 114)⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1436,(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3976,Z972,Z972⟩,(R u96 Z1631 96),(R Z2376 u112 112)⟩,⟨⟨Z421,Z3514,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4060,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1821 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,(R Z1317 u122 122),(R u7 Z1978 7),(R Z2829 u53 53)⟩,⟨⟨(R u48 Z752 48),Z3896,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1466,(R Z2168 u122 122),Z3096⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,(R Z3996 u107 107),Z999,Z999⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨Z459,Z3581,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4107,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,(R u114 Z2686 114)⟩,⟨⟨(R Z628 u69 69),Z3773,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u48 Z2022 48),Z2849⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1502 u32 32),(R (R Z2272 u107 107) u112 112),Z3166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
