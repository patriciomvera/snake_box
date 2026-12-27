import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (lf 286739) (lf 103915996995733) (lf 14832804045) (lf 3514795)) (node (lf 10330428900450345582600) (lf 68723839311931) (lf 7584194667) (lf 128655343566906)) (node (lf 12013854883) (lf 97322144410151951708749891) (lf 203416228479026) (lf 12013854883)) (node (lf 11879686315) (lf 15906480325) (lf 3244301) (lf 11879686315))) (node (node (lf 1679533) (lf 66524816023605) (lf 15504007363) (lf 3457393)) (node (lf 12550627475) (lf 106115557187741) (lf 132507057873101) (lf 138552693194836)) (node (lf 98967590576290) (lf 630853) (lf 141303956300009) (lf 98967590576290)) (node (lf 11879702699) (lf 696403) (lf 3391773) (lf 11879702699))) (node (node (lf 10403111059) (lf 12416524441) (lf 1612349146650951718) (lf 3375485)) (node (lf 12684861595) (lf 9298023808194401697948) (lf 7449960495) (lf 12684861595)) (node (lf 1384489) (lf 180324605132808) (lf 139104127525053) (lf 1384489)) (node (lf 132503030849705) (lf 1531274456545771540) (lf 3359035) (lf 132503030849705))) (node (node (lf 117108257235091) (lf 11584834534455804051482) (lf 136355080093864) (lf 116559507521576)) (node (lf 158333969637400) (lf 11806208975238779568176) (lf 1657386792662171696) (lf 158333969637400)) (node (lf 129204227498147) (lf 5167996997) (lf 3187075) (lf 129204227498147)) (node (lf 12148170899) (lf 16644776088) (lf 3178833) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 16980353181) (lf 3457381)) (node (lf 7969822186296669536392) (lf 68723570860077) (lf 7315742797) (lf 116561118134336)) (node (lf 29139809902627) (lf 15235326147) (lf 1859795) (lf 29139809902627)) (node (lf 11879686309) (lf 14027448519) (lf 3162383) (lf 11879686309))) (node (node (lf 1695903) (lf 35737953443865) (lf 1053968771877191842) (lf 3424627)) (node (lf 1946378261) (lf 139100906021045) (lf 139104396091597) (lf 2031736)) (node (lf 56628003282983) (lf 14228693186) (lf 136904835801273) (lf 56628003282983)) (node (lf 16040452267) (lf 679955) (lf 3227941) (lf 16040452267))) (node (node (lf 7748434236364146507923) (lf 106115288703129) (lf 9076870068535266394310) (lf 3473789)) (node (lf 14832378013) (lf 4362592315) (lf 132507192090799) (lf 14832378013)) (node (lf 97318121824421) (lf 181424519471170) (lf 139104060407996) (lf 97318121824421)) (node (lf 864788446912544936) (lf 121510599237781) (lf 3350935) (lf 864788446912544936))) (node (node (lf 117110136316053) (lf 103916399648923) (lf 13355938164705535475786) (lf 131952670539816)) (node (lf 105563922088092) (lf 11806208974138999439392) (lf 141303419363505) (lf 105563922088092)) (node (lf 129205167055019) (lf 6241787981) (lf 3293443) (lf 129205167055019)) (node (lf 12550824099) (lf 14161633435) (lf 3424597) (lf 12550824099)))) (node (node (node (lf 145138219417609) (lf 855785096216887446) (lf 1859683) (lf 3457383)) (node (lf 32437539397651) (lf 68723839311925) (lf 8389533805) (lf 131954281152576)) (node (lf 3557105701) (lf 15235375299) (lf 16712130791) (lf 3557105701)) (node (lf 15906218149) (lf 16040714439) (lf 3293455) (lf 15906218149))) (node (node (lf 5570207763) (lf 11511056563710483300376) (lf 195720318304324) (lf 3408249)) (node (lf 4093911069) (lf 106115557138589) (lf 1080994218401956012) (lf 136354877866086)) (node (lf 11745435815) (lf 581699) (lf 1121531562716496056) (lf 11745435815)) (node (lf 1450033) (lf 1728707) (lf 3195179) (lf 1450033))) (node (node (lf 46731190509587) (lf 136901614280857) (lf 9076870068535266164902) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 106115691405487) (lf 131407411994799) (lf 8117414157133615939732)) (node (lf 8560118005452542083208) (lf 13758980291) (lf 141304224751809) (lf 8560118005452542083208)) (node (lf 3959857203) (lf 972894631594852500) (lf 3547567) (lf 3959857203))) (node (node (lf 954862087519248530) (lf 855787295844221098) (lf 131407546245323) (lf 1474612)) (node (lf 3422855203) (lf 7121298999747529801888) (lf 9445818464107210014896) (lf 3422855203)) (node (lf 3020251173) (lf 14027432139) (lf 3482023) (lf 3020251173)) (node (lf 29140480991253) (lf 120960373571738) (lf 3359063) (lf 29140480991253)))) (node (node (node (lf 630829) (lf 1107989974287171734) (lf 811043) (lf 3285391)) (node (lf 12550643867) (lf 68723570810909) (lf 68727060930605) (lf 126458065109076)) (node (lf 99517145063587) (lf 46734412128323) (lf 3080313) (lf 99517145063587)) (node (lf 7449485359) (lf 14027440332) (lf 3277079) (lf 7449485359))) (node (node (lf 10134659219) (lf 16711622837) (lf 195720318058532) (lf 3506553)) (node (lf 6241624093) (lf 139100905971885) (lf 7584211051) (lf 138554169589866)) (node (lf 127005338427555) (lf 127007486173379) (lf 208915598639164) (lf 127005338427555)) (node (lf 62126769446957) (lf 51132995624981) (lf 3391797) (lf 62126769446957))) (node (node (lf 46732801155093) (lf 136901614182553) (lf 136904835915945) (lf 128653061865496)) (node (lf 10671579287) (lf 12819325103) (lf 1080995317645164718) (lf 10671579287)) (node (lf 10994520702001000833058) (lf 15772278987) (lf 141304157634752) (lf 10994520702001000833058)) (node (lf 3959840787) (lf 188021991850006) (lf 3457353) (lf 3959840787))) (node (node (lf 10671562903) (lf 855786745484361882) (lf 1071986469458493610) (lf 105565599039546)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 9445818463007429755056) (lf 11208532131)) (node (lf 7315267629) (lf 14027432133) (lf 3178761) (lf 7315267629)) (node (lf 11363464596172608782356) (lf 68725718556701) (lf 3195229) (lf 11363464596172608782356))))) (node (node (node (node (lf 548899) (lf 846777897163571364) (lf 16980353237) (lf 3375461)) (node (lf 119307280507029) (lf 33539064504365) (lf 68727060930667) (lf 131953878499386)) (node (lf 15235080355) (lf 13356277955) (lf 2023651) (lf 15235080355)) (node (lf 11611234469) (lf 15906611405) (lf 3260685) (lf 11611234469))) (node (node (lf 13691617436) (lf 31339638497305) (lf 15504007331) (lf 3482023)) (node (lf 837756402579759250) (lf 139101174472891) (lf 132507057873069) (lf 1884262)) (node (lf 98967590600869) (lf 696389) (lf 141303956299993) (lf 98967590600869)) (node (lf 11879702695) (lf 5704933443) (lf 3178785) (lf 11879702695))) (node (node (lf 14161207443) (lf 16711622825) (lf 128108608643239) (lf 3391869)) (node (lf 14832345243) (lf 9298023808194401632412) (lf 7449927727) (lf 14832345243)) (node (lf 31339370061863) (lf 180325276237832) (lf 140754468831452) (lf 31339370061863)) (node (lf 132503030833321) (lf 1531270608053633044) (lf 3391803) (lf 132503030833321))) (node (node (lf 117110136283283) (lf 11584825526706189451290) (lf 136355549880488) (lf 1376296)) (node (lf 106113677910169) (lf 11806208975238779568160) (lf 1657386792527724592) (lf 106113677910169)) (node (lf 129205167038635) (lf 6241755211) (lf 3195139) (lf 129205167038635)) (node (lf 1532083) (lf 14832787659) (lf 3342673) (lf 1532083)))) (node (node (node (lf 1597603) (lf 846777897163456660) (lf 139103053717709) (lf 3359079)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 7315742765) (lf 1572928)) (node (lf 3557072931) (lf 13624729795) (lf 1859763) (lf 3557072931)) (node (lf 12685025453) (lf 16040730831) (lf 3211535) (lf 12685025453))) (node (node (lf 1695919) (lf 66524816023593) (lf 7315677221) (lf 3506547)) (node (lf 4093878299) (lf 139100906021037) (lf 139104396091565) (lf 2064508)) (node (lf 1324083581899038754) (lf 116561924366530) (lf 1153058410315186392) (lf 1324083581899038754)) (node (lf 12819226791) (lf 1745107) (lf 3309861) (lf 12819226791))) (node (node (lf 1220629) (lf 136902151184565) (lf 9076870068535266394278) (lf 3539325)) (node (lf 12684861589) (lf 4362592303) (lf 132507192058063) (lf 12684861589)) (node (lf 128104447402149) (lf 181426532745291) (lf 909375) (lf 128104447402149)) (node (lf 1080961229026328744) (lf 119311307415701) (lf 3408193) (lf 1080961229026328744))) (node (node (lf 117110136348821) (lf 103916399583387) (lf 13355938164705535475754) (lf 136350717116456)) (node (lf 105563922088088) (lf 141300197744829) (lf 141303419347177) (lf 105563922088088)) (node (lf 129205167022243) (lf 6241755205) (lf 3350935) (lf 129205167022243)) (node (lf 12550824083) (lf 14765670602) (lf 3473749) (lf 12550824083)))) (node (node (node (lf 1245321) (lf 1107989974287270054) (lf 843875) (lf 3359083)) (node (lf 155033018785810) (lf 68723839311917) (lf 7584194637) (lf 136352327729216)) (node (lf 3557138469) (lf 8338874188302428700867) (lf 2040055) (lf 3557138469)) (node (lf 15906349229) (lf 1071971074416656582) (lf 3326223) (lf 15906349229))) (node (node (lf 1812127763) (lf 12953526453) (lf 195720318304292) (lf 3424633)) (node (lf 6241394717) (lf 139101174472885) (lf 1135039063399170220) (lf 138553901154406)) (node (lf 127005338443943) (lf 6912794691) (lf 2072701) (lf 127005338443943)) (node (lf 62126769446959) (lf 1728659) (lf 3309867) (lf 62126769446959))) (node (node (lf 46732801122323) (lf 106115288604825) (lf 9076870067985174806694) (lf 105563317338136)) (node (lf 10805829787) (lf 106115691405471) (lf 1080995317913796814) (lf 10805829787)) (node (lf 8560118009301034123400) (lf 15772262603) (lf 141304224686273) (lf 8560118009301034123400)) (node (lf 3557187619) (lf 990909030104334484) (lf 3359043) (lf 3557187619))) (node (node (lf 1237015) (lf 855787295844221082) (lf 130307900137643) (lf 128654940913716)) (node (lf 2886000675) (lf 9445602264933595545776) (lf 8892402629997261095088) (lf 2886000675)) (node (lf 4094009387) (lf 13758980293) (lf 3514795) (lf 4094009387)) (node (lf 33538930286629) (lf 14094516378) (lf 3408215) (lf 33538930286629)))) (node (node (node (lf 147339658756124) (lf 1107989973884518550) (lf 7181492323) (lf 3375473)) (node (lf 102815008776339) (lf 95507501207548606221221916) (lf 8389501005) (lf 128657088397396)) (node (lf 99517413499043) (lf 5167947843) (lf 25233924152) (lf 99517413499043)) (node (lf 4228243499) (lf 16107839694) (lf 3408153) (lf 4228243499))) (node (node (lf 10403094675) (lf 12953526441) (lf 1612349146651181126) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 139100905971869) (lf 7584211047) (lf 136355548954736)) (node (lf 15503515811) (lf 13826056386) (lf 141304224653533) (lf 15503515811)) (node (lf 62126769446953) (lf 46734814781461) (lf 3424565) (lf 62126769446953))) (node (node (lf 46732801187861) (lf 1531963) (lf 136905372803241) (lf 131951596797976)) (node (lf 12819095707) (lf 12819325087) (lf 1076488969238724782) (lf 12819095707)) (node (lf 10994736874783114616866) (lf 15772246211) (lf 141304157569216) (lf 10994736874783114616866)) (node (lf 1482931) (lf 136903762026649) (lf 3162443) (lf 1482931))) (node (node (lf 10671546515) (lf 1548349) (lf 1062978719843958954) (lf 116560715481146)) (node (lf 11476967587) (lf 1597507) (lf 811091) (lf 11476967587)) (node (lf 4094009381) (lf 14832771277) (lf 3211529) (lf 4094009381)) (node (lf 11363446580124630417428) (lf 1567320846287667276) (lf 3277149) (lf 11363446580124630417428))))) (node (node (node (node (lf 141841429446674) (lf 846777897163571348) (lf 14832803997) (lf 3391845)) (node (lf 119307280490633) (lf 33539064504349) (lf 62129722712141) (lf 136351925076026)) (node (lf 8338730055520019054755) (lf 13624713411) (lf 2023635) (lf 8338730055520019054755)) (node (lf 12684992683) (lf 8707854109071898132676) (lf 3293453) (lf 12684992683))) (node (node (lf 2211886) (lf 66524279119913) (lf 15772442819) (lf 3359091)) (node (lf 1286173) (lf 103916399665325) (lf 139104127639757) (lf 1917034)) (node (lf 1368103) (lf 5704884293) (lf 141303956185305) (lf 1368103)) (node (lf 11745452199) (lf 5704933395) (lf 3277089) (lf 11745452199))) (node (node (lf 12013756563) (lf 16711622809) (lf 128108608413863) (lf 3416479)) (node (lf 10805813397) (lf 9298023808193998979228) (lf 132507192090855) (lf 10805813397)) (node (lf 31339370061861) (lf 180325276221448) (lf 140754468831420) (lf 31339370061861)) (node (lf 132504104607917) (lf 12544200348022960848916) (lf 3440955) (lf 132504104607917))) (node (node (lf 99516339658901) (lf 11584834533905444192282) (lf 1925227) (lf 126455112319016)) (node (lf 106113677893785) (lf 11806208975238779502624) (lf 141303419363561) (lf 106113677893785)) (node (lf 102816082649251) (lf 7315497035) (lf 3219847) (lf 102816082649251)) (node (lf 1466531) (lf 14832787611) (lf 3375445) (lf 1466531)))) (node (node (node (lf 13020446866) (lf 12819308711) (lf 139103053717661) (lf 3408231)) (node (lf 7969822190145161560200) (lf 35738221977645) (lf 68726792478797) (lf 126456722931776)) (node (lf 29140078370853) (lf 14161600707) (lf 1728691) (lf 29140078370853)) (node (lf 15906250925) (lf 13893198023) (lf 3244303) (lf 15906250925))) (node (node (lf 13825851550) (lf 66524816023577) (lf 6644342821) (lf 3252619)) (node (lf 6241361947) (lf 139100906021021) (lf 1135039063399416012) (lf 128658296356966)) (node (lf 11342766243) (lf 14228750533) (lf 1153058410315186360) (lf 11342766243)) (node (lf 16040452263) (lf 14295916739) (lf 3227943) (lf 16040452263))) (node (node (lf 29138736029715) (lf 101716973658265) (lf 8781695141208057757862) (lf 3383707)) (node (lf 14832345237) (lf 4228341807) (lf 132507192058031) (lf 14832345237)) (node (lf 128104984289445) (lf 113813212455107) (lf 901182) (lf 128104984289445)) (node (lf 1080969475564880044) (lf 990910679573217476) (lf 3440961) (lf 1080969475564880044))) (node (node (lf 810733705035423890) (lf 105015911211163) (lf 13355929156955920744490) (lf 138549740404776)) (node (lf 1335331) (lf 141300197744817) (lf 132507057856721) (lf 1335331)) (node (lf 837765199746654370) (lf 7315497029) (lf 3416479) (lf 837765199746654370)) (node (lf 1482805) (lf 14765670554) (lf 3490133) (lf 1482805)))) (node (node (node (lf 1376393) (lf 1107989974287270038) (lf 876643) (lf 3391851)) (node (lf 10671595675) (lf 68723839311901) (lf 7584194605) (lf 138551351017536)) (node (lf 10773132750418941878306) (lf 1613893) (lf 2023655) (lf 10773132750418941878306)) (node (lf 8707709976289488486564) (lf 7583965261) (lf 3522835) (lf 8707709976289488486564))) (node (node (lf 5570256915) (lf 12416622761) (lf 195719646969892) (lf 3449251)) (node (lf 4093878293) (lf 139101174472877) (lf 1957999) (lf 131957099724906)) (node (lf 15503532199) (lf 843847) (lf 208915598770268) (lf 15503532199)) (node (lf 35737416605737) (lf 1744981) (lf 3309873) (lf 35737416605737))) (node (node (lf 29139004497941) (lf 136902151184553) (lf 136905372803303) (lf 116558433779736)) (node (lf 10805829783) (lf 12953575599) (lf 1080995317913796782) (lf 10805829783)) (node (lf 8560118009301034107016) (lf 13893198019) (lf 141303956250817) (lf 8560118009301034107016)) (node (lf 3557187603) (lf 990910679573102740) (lf 3457347) (lf 3557187603))) (node (node (lf 152833727062034) (lf 855787295844155546) (lf 1071986469458690250) (lf 131953475846196)) (node (lf 3422871587) (lf 9445602264933595545760) (lf 9445818464107209818288) (lf 3422871587)) (node (lf 7315234859) (lf 14832738507) (lf 3547567) (lf 7315234859)) (node (lf 31339638464533) (lf 1810525) (lf 3473751) (lf 31339638464533)))) (node (node (node (lf 1417373) (lf 1515577) (lf 7181459523) (lf 3408241)) (node (lf 10671579283) (lf 106115557187765) (lf 8389500973) (lf 131955623329876)) (node (lf 99517413531813) (lf 5704818755) (lf 25233924152) (lf 99517413531813)) (node (lf 7449468971) (lf 16107839692) (lf 3195163) (lf 7449468971))) (node (node (lf 12013707411) (lf 12953526425) (lf 1612349146651181094) (lf 3187075)) (node (lf 10805813403) (lf 7084401006900703232156) (lf 7584210991) (lf 138554572243056)) (node (lf 15503581351) (lf 15436669122) (lf 141304224653501) (lf 15503581351)) (node (lf 11216124826914795126824) (lf 51132995510293) (lf 3506485) (lf 11216124826914795126824))) (node (node (lf 10182981046451145187346) (lf 34638710399019) (lf 136355549880550) (lf 102265856147496)) (node (lf 12819095703) (lf 864796144299262110) (lf 1974385) (lf 12819095703)) (node (lf 102816082665643) (lf 1053955576194228418) (lf 141303889133760) (lf 102816082665643)) (node (lf 12550840499) (lf 16644776148) (lf 3195211) (lf 12550840499))) (node (node (lf 86871620378770) (lf 35738222026805) (lf 1071985919098699946) (lf 1523770)) (node (lf 15235063971) (lf 5033730115) (lf 811059) (lf 15235063971)) (node (lf 7315234853) (lf 15906513101) (lf 3178765) (lf 7315234853)) (node (lf 11363464594523139899412) (lf 1567303803253391388) (lf 3342685) (lf 11363464594523139899412))))) (node (node (node (node (lf 1335443) (lf 828761849185206420) (lf 16980353229) (lf 3424613)) (node (lf 119309428007061) (lf 68723570860085) (lf 8389501035) (lf 138550948364346)) (node (lf 1351717) (lf 14161584323) (lf 2023603) (lf 1351717)) (node (lf 15906218155) (lf 14027448523) (lf 3326221) (lf 15906218155))) (node (node (lf 1433759) (lf 66524279119897) (lf 15772442787) (lf 3391859)) (node (lf 2214830107) (lf 103916399665309) (lf 139104127639725) (lf 1966192)) (node (lf 56627600613411) (lf 13691822274) (lf 141303956185273) (lf 56627600613411)) (node (lf 12819226795) (lf 680003) (lf 3178789) (lf 12819226795))) (node (node (lf 14161240211) (lf 106115288703145) (lf 131407143526567) (lf 3441021)) (node (lf 12684894365) (lf 1564735) (lf 132507192090831) (lf 12684894365)) (node (lf 10920724719606218129416) (lf 1663051) (lf 140754468700348) (lf 10920724719606218129416)) (node (lf 132504104607913) (lf 1531274456545656852) (lf 3277117) (lf 132504104607913))) (node (node (lf 117108525703317) (lf 105016045559963) (lf 61030076801067) (lf 128654135607336)) (node (lf 88521290514584) (lf 11806208975238511067168) (lf 132507192074417) (lf 88521290514584)) (node (lf 129204361715875) (lf 5436448837) (lf 3227907) (lf 129204361715875)) (node (lf 1466515) (lf 14832722075) (lf 3391829) (lf 1466515)))) (node (node (node (lf 2751668233) (lf 12819161239) (lf 1135028616360984732) (lf 3424615)) (node (lf 1269787) (lf 35738221977629) (lf 68726792478765) (lf 128655746220096)) (node (lf 3020234789) (lf 15235342531) (lf 135255098540210) (lf 3020234789)) (node (lf 12684992677) (lf 16040714443) (lf 3260687) (lf 12684992677))) (node (node (lf 1812111379) (lf 66524279021593) (lf 7315431461) (lf 3375481)) (node (lf 2214830101) (lf 106115557138605) (lf 1135039063399415980) (lf 131956831289446)) (node (lf 127004935774371) (lf 1630279) (lf 1153058410315055288) (lf 127004935774371)) (node (lf 16040583343) (lf 14295916691) (lf 3408169) (lf 16040583343))) (node (node (lf 29139004465171) (lf 136901614280873) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 14832607389) (lf 12953575611) (lf 131407411994831) (lf 14832607389)) (node (lf 128105521160357) (lf 13893214411) (lf 141304224751857) (lf 128105521160357)) (node (lf 1466419) (lf 990910679573217428) (lf 3522881) (lf 1466419))) (node (node (lf 954848893111279762) (lf 102816351084699) (lf 13355938164155175485482) (lf 102266661453876)) (node (lf 2885984291) (lf 141300197728441) (lf 141303419347121) (lf 2885984291)) (node (lf 1053937981860438178) (lf 7315628109) (lf 3449251) (lf 1053937981860438178)) (node (lf 33538661834773) (lf 14765605018) (lf 3539285) (lf 33538661834773)))) (node (node (node (lf 368669) (lf 1107986675349635222) (lf 811075) (lf 3441003)) (node (lf 10537361555) (lf 68723570810925) (lf 68727060930637) (lf 1736788)) (node (lf 95119098552483) (lf 565315) (lf 2039929) (lf 95119098552483)) (node (lf 4228259887) (lf 184725470322764) (lf 3277077) (lf 4228259887))) (node (node (lf 82814444134824463330082835) (lf 12416622745) (lf 1603340847549022244) (lf 3473785)) (node (lf 6241361941) (lf 139101174472861) (lf 62129856929895) (lf 136355146301546)) (node (lf 11745419427) (lf 6912794691) (lf 208915598770236) (lf 11745419427)) (node (lf 62125695672361) (lf 51132995625029) (lf 3375413) (lf 62125695672361))) (node (node (lf 46731190542357) (lf 136902151184537) (lf 132506789404841) (lf 1245208)) (node (lf 12819112095) (lf 12953575583) (lf 1080995317913600174) (lf 12819112095)) (node (lf 1400875) (lf 129206509461699) (lf 141304157634800) (lf 1400875)) (node (lf 3959840803) (lf 680007) (lf 3375433) (lf 3959840803))) (node (node (lf 10268893331) (lf 846779546229620890) (lf 1071986469458690218) (lf 136351522422836)) (node (lf 6644129827) (lf 9445602264933595480224) (lf 9445818464106941382832) (lf 6644129827)) (node (lf 3288703013) (lf 15906480331) (lf 3383707) (lf 3288703013)) (node (lf 11363464596172608782372) (lf 68725718556749) (lf 3178845) (lf 11363464596172608782372)))) (node (node (node (lf 1679517) (lf 35737953542185) (lf 15772475619) (lf 3441009)) (node (lf 12550660251) (lf 106115557187757) (lf 139104396091627) (lf 136353669906516)) (node (lf 94569275629730) (lf 5704884293) (lf 25233924152) (lf 94569275629730)) (node (lf 4228243495) (lf 1728595) (lf 3277083) (lf 4228243495))) (node (node (lf 14161191059) (lf 16711688377) (lf 1612345298024710182) (lf 3219847)) (node (lf 10537361557) (lf 9298023808194401697964) (lf 7449960551) (lf 138555109113976)) (node (lf 1035923583082487970) (lf 180325276237892) (lf 141304224522429) (lf 1035923583082487970)) (node (lf 106114751783081) (lf 1531274456545771588) (lf 3309881) (lf 106114751783081))) (node (node (lf 99516071190675) (lf 11584834534455804051498) (lf 131957033582760) (lf 105564391079976)) (node (lf 158331889221656) (lf 1581121) (lf 1657386792662171728) (lf 158331889221656)) (node (lf 102815948431523) (lf 1679437) (lf 3162371) (lf 102815948431523)) (node (lf 12148170915) (lf 14564360344) (lf 3342667) (lf 12148170915))) (node (node (lf 1253401) (lf 35738222026797) (lf 1941613) (lf 126456320278586)) (node (lf 11476983971) (lf 5033746499) (lf 679987) (lf 11476983971)) (node (lf 7315365933) (lf 14832738501) (lf 3195149) (lf 7315365933)) (node (lf 11363464596172608667668) (lf 1567320846287601692) (lf 3318163) (lf 11363464596172608667668))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168405d40378b2a00da012c5910049160e2c780248037161c00d45818b02006a2b4c583003500162b480048acf159c0024705884e1c123b3c4130ecd011e28e86a8808b011402347a187661e823bdc5530ef51f960f287e49023145440847e78a2a1f9a3edc23d0fb51ce60ee87388efb108c3be470188461c023f9c5510fe51f561b987d49023078c3f3480f819e103c01082c4901b1a6c405c4b90a9920261ac83ea900f13c41c584f8900b0d6420f84cf08e9190e321851c900711cc1f845bb8c6a16ea400c6310c2b191430a472f8a221cba321c6430c611ffe25084a300451ff636c85448ff7058c13845898b1200923fcc18702dd1fde02a829903f1161600d85ff0b090cfe18a833e8ac7158c00247f582d209c23f9c2a30a89040608080ff04e1190e32286430a6d1fc60b582708fdf034c05e80e68fd71fac21d47ed88b614b230dc4910a6d182e30d860a8fd713ec1ec47e989c214dc395861c8f8304940398210895f09e413880c10dc512b62568021095d011e02387c08fcf04d410947e58276086a3f1c01f003a12c23f0c3ab0806151c3c1821987d6064c06086f10045084610c850704211d3628a874c8e37198c353867d03761c6a177c33b07120e4427942eb85de0bac10947df803e008415e47dd840e080c065806e8fb70b5c03c82148fb31a04140868e8c4f189c28047d783160af231ec413082a1ab22c4c63d0b111f56182835c8ecf10ec3b384308c0b191430247d383a207da304c3bf0c1210d23e8c4870a691f3e0dd84e28f7314ac3dc852c8f1312443c445e98c6a17a23c4c3230f120efa303c6350c0d1c2e24887530e1614d23e6c1e701451e3e3c782f08f0f12443c346218c461882300c5190eda0efa2f6c5ed0c0207e22ccc4810f4516362c6802480eb00942c786190b3201d23d0c00901421e823e5c6fb08d509be286835b0dc209bc1f947c9850e14e2319c51b092218ca385c70b0c81186e326861a8f8f18cc28d46058c0a1c1a3e2c1e304e11f0e025831507a11f063db850e8f7f0444383460f8c6a183a31cc6390a3d1ef620f84748f77076c13947b9848a0f7a3dbc007001210a23dac21d0096179c3d447b384f614e23a3c5130e8d1ec60dd84e08f5f0c8c1df47ad87420efa3d5c24f0a591ea61d083c08eef1ddc21946c98a021b2428f47a78276114a3d2c2c90a9915b628e86310ada181421947a3882a10ca3d0c35d07e5173e3c583230e4915d62ba85ce8d971b2c303479f84721e6a3cec32108611e6e0ed82028f331054244832508611e5e22a854f0a591e5624385368aff105424084308ac718fc2b1446f8afe00921b2c46f08d60d941a44793897e10f23c8c22103a209f40fb457d8afa006a3c7c2c70a991b3639f85388c671b34319478d874201641e0478b864610c22b0c2270a39157e2b0855e8f131b342f446398c7215cc1e0473f8e7e191a3c3c5350eeb1dd43214785852214e22edc4310d9a181a195c63d0bb50b06182837306550afe160801d057d1e0e1d583ec881b151c2a2840d0e811e0611d877f826a054a393c2b70e4d1df6266813908951dee15a84ab09521b940118779856e151a15ac5430a8a0ad4372c4090dc916e615982048b5f16bc2dc47778dde14623bac56d0ee718c428c47718ade14622ecc6230bb11dbe0ed82068edb1c8c318476b883e11222d7c6450b5d17c632685f08ed3144c29647678e16180a3b2c41b0ec70cd421d459383ba0a74101456b804a15ac2c947618a2614ba2ebc60b0c9a175a3afc4ff07851d7611c85308eb70acc2a3475983560b723abc7250e111d0625487408eab1b2c2dd475389761d46209843a887f104c21f474f882612ec21e4737859e1cda3a6c13508951d2e261854c89ef0e4427b459b8e8a166a3a4c1ab00591d1e11c852e8e8b19142dc47438c8a18123a0c4ab00451cfe28d856f8ade18ca39ec6330c6a17322c5c0250126162c2cec63f0b391cee0f182a304e51ce615482728e6f078c10a4735897a1532399c51303b608e410a4731850214e2397c45904aa14b2396c6310e571914321472986b60fca2f3c5e70ada18c428e4727856a008a2b9c5730bd91c961e186098c12188c2f546018c0216f2391c6450bcd1c8612785308e3f106c25f843a8e3b12ec2a6471b85920b822d6c62d0b591c6611f852c8b83097c2bbc5770b811c5e25a854c8e2b092c389c5550a591c4628f86ed8dda16e2387c1db0a2608e410b470d83a20a1c0fb470b8c9a182a384c32308691c1e20984328de30dd437846f987221be2382c16b08f91c0e20a848108d51c060978459089d1bfe288850e8dfb105424384688df71904309c64d0c251be60d7802c8def105423746f582ca09e2379c4b70d451bc61bb854284d3143413483ec8ddf1814376c6450c611bae32b80590ce1184631186108da31b4400246e980960f02373c0a107d915c62b886088db7001408986da8dcb101c01146e388ee11f40c98377004515fe2c58565803615942bf455f8abe0012370c42506b611ea36fc05b0dbb001436dc01b0abe18f42be45e18bb618f42f046d9894e129401146c58a16141c36246d789221b5614885368da70d5418946d1804a158c31f858a8d9f162c01246cd8a6a1b2e2b786468d931894326862e8d8f0c2418284748d8b04d422746c38232081a360c06907a1) (ReplayFast.packedGroup 6 0xed40e880810c8e19242dd86210fee20e418c41098cc6074412d85510a9e1a2c35382c904fa087c38d85cd0b9616ec2ca88390fa6097c2a68109033a1b3c25c85b6850b1d540fc40e1800200bc070815a836f06dc24c84e08507144c298423d88ea14ec1f540f7805e0992070c1d1050620b2027c845009d02ee1d981e70a1d013e00b80f70d561aa431c86630cae0744355882f0c6218bc2f886370c2216541d5840307da023c02786a3066a02ec130871d04fa1a9c2a9868a81770b1c164854b0d161fac220823d0f81013e1d586ab08060fb404781d10b3620bc31886370c5e1d0c2ca8621009e1534130827b04fa0a1431385490d4a0ef425c86a6809f1d141d586ab08060fb404783eb068e08941da81d1059a0b242a5858b0b061a2c2e885a50aa6038435386270d4a12141fd8565050a02ec0fb804b009e04241e98563062a0e9c20e83310b0d12161ca848509bd1e460f2873f884e143a31cc07f0756100c1f685af1031189e28a841f0756100c28783eb03ce07941ad800c8b8b04f422945af817e00ec03643bd8aa6127c3478111106503de35586a9002e198c112869703a216bc2cd882f01ee18c43a18745022207ec02983b9077a168421c8419082e0dbc36e459d83a207e4130825f00a620aa18cc58b0b8a0da42b240f78cc6089434b81d10b5e166c41786390c62189c34585530d4e1cfc2a684bd0b2a1c8c18c86cf0b3a024c13283a101ee168239fc7230b1615941d088228c4f20bc31885950e8a1c8c11286390b3616bc0e882c904fa1e442a6825f0212067418c45c58a96162c26f85c186de15922dbc5b102b516be112851d0dda21222cdc2250b81162e16686ce88cf12742ee4017802e19c21fec28902eb127429b410d8d9e126c2b240338066024a00bc017104a198c34b810d0152089410f82230d520ff434540a983a20a1c0ba86470c8216ec2bb81f904c21534054802f0b6e162a0bac1d1050e1f2429b836f02ea051c05680b704c207e42dd85c4821b1a5c164868b021a089411186a907fb189c32b410d85921a2c34b873f0d52144c4138657001e020423386468103074414387c90a6e0dbc0868147016602dc3fb859b0101051e1fe85690bf50436086883902f216bc0a3473f8e7e0a1c0e887c90a6e2144430c0b70e231c440fc485186de0ff42fe85c1003505d60e881748d971b2c29b483b897e1ac2416c10d03f91d8611f876086e30dc41cc46278a26209a2e0c7111075005e4128851108a198c00b85c1043a153428984bd09861a9c41686a28b8315342dbc1d1050e067412f85c508cf16ec31340178cc60e84143854d0b0600942c4859f0b66005c3e4853707ee0fe424e857c802f074432386410b7616442bb826104be03dc233815b002e0434049805303f905d641c81750b8216da422c663050e1aa4112884490bf014c049485d83fa0f0408483a290a32094166866307420744143811110a20fdc1fc885d0c8e16ec2c881fd0832105c02986d090bb217429b485182221f2432386070bd2214242ec49d08dd0c662c483190d9d2096412867090b7144422948598ce612e433a4857900e0e6218cc57d0632158a42ac419082e158a412c6ab104a20fc34b48258cc6215434580a7814e18622dec6a3097e1a920dac5131049029e10f827d059207442db85bd0e8a15dc2b985cb04c2097c2a682e305c2067405381b50b121b3c2d1857d0b3a037c049805907521ea41b583c290ab074408882b5056e11fc35284150866180c1d0858e874b1a9c25c86a487470e8c1d2856290a703fc0b6485186460efc27d87088c730e94029863886330e8c18c83be909f0c8c21c477988121de2426c42702c211da425c3a10b2121260e88285108f016c0fc4489891211aa419c415098220ca422c1110e221f4a421c1110871210635e84bb0d6520ae0ce858a8433151c2a1821907d90ade15b8407081220aa41fc4030fc31f842a1483d8d4612ec353483b844a20e60e88838877707ec27d83bb086904a61d183a50abd049e09481270da120e6141810d03ed1c662898718906f0e4419d48358b421dca419c4330d9e12242b24831859a11ba417c2250a3920b622a852c8a5f144c1ed82450a5d209e1ed882690571b643938544905307442d0482784ae14ba412c2450a590ade2a18547056e1b62411c325077d186613e8618895f05ac257482180d60ac4102481f835206b408241398272114a40ec16b0ffe11da40dc7ff08e920661f083ce902f11f42fc816c8f27106c3c944b7896e11a240ac63d1027121c21847e5882a10c239dc491090e1ad2380c42703be143a379c4e509d611d2326c3ad084a143a322c421089118fe37986a48c6b077c28780fd040518b6102820b03be047a312c00703c21892315c7550a6d18a623a85f90965189e088870c8c4b018c311c207040a063c08f461983a2087c08881f68bff0d6c18945f988ea061c23e45dd821e1c1a2eac5150fc9174e167873a8b931444380401b8b92006a012c5ff004900162ff80048b0718642c145698c3215a22b3c62d0acd16a631685a88ba318fc2fc45c38c7e17722d8c63f0b61164631a85908b43191431340bb8c8a02ea2cac6450b85163e326858e8b0f19342c340378ba200da180c6230601140631585008b2318a4280458f8c4a1402180c5d50601161e2e983008177)) (q (ReplayFast.packedGroup 6 0x6923fdc2ab0ff51a3e32c822d0d1d23e6433812d001923de08c82028953151c2a184a90db5059e0b3802c91eb0b6401642a185420a7c01148f3855a0aac01147cb882a1e5424387ca906f112c41b844e8ddf05fc377417782f605da478c4c711df132401646c987421b22476c4050802008a475c069018e0324376850d079d221e20a888691d3063c473c0cf058523960c98191041518b603282490c59230628a8217089e230422548e383ce001c38782390072188a0b6c47b08ea06a40b647fd834e05b23aac40708121b6c3fe42bb8576150a15bc551056d0246288875480a3144422c844a806f15942b18051012200da470c33b11bf002403e48cb81b2232a46ec1070329236e209878a91b3026413b48a7824a229a46bc0dd00910dc61c383708f130e843c441c9830207223b3c335097e1d9a409c41510252356191888291a70dd41ae48d187e60fac06180a2919f007420748cd89221a0a465c041014523262098430918f0b041f983eb01860dfc20748c58262084a461c47f08ea1cea460c0dd0df120560d6802c8e0f119440a44d589161c1a228c0bf00451136228844c89a7134c01584d490eb07b400b45b783c616da385c2250e1521c620a88748273108c09c4853884e21c238dc23b0e3506960d28852908b03ec42247d380821f4a45fc2a30a8d22f619d844e83f30a1c0fc48bb8a26143a45cc069049a081a45bc235040522d603483e091670a1c29b428387b6096414148b181f6047a457c2a90a910ba6025820a837b05ac23b419785c60ba40cb81bc8ebf10543af43d587c20f52456c4c30a9a067c45348ab87b606da454c3250c01229e209843c914b048c08248a383b6161a450c487082a1e54219889f84f6041c101489d892a15f244dc49f0a85226605982e2912f001c051489587421802449c29510470fe429c41b987ee208a0d9c1b3037122461d8850e8c171b543058646911f08ec3f346e787661b9a3a5c2cb0e952236140853691170d6c1f5475f89021dda20ec227083a01643af46ef82f20b8221ac5190dde10d2444c0a104ed221e2438432910b12442ed4883866a1d9a440c309064d21fe184885088a3140c228487d8a2a143a43dc069079d21e6289845b048614b243bc2a903ba09c243ac48108d11fae10b87eb042921ce004806e90e305ac23d486f840e080c065886e854f0a94153802290df064c0114735832e1cd2390c4590e41125e29a8539092e0a2c2be486d8a8e150c156874085771b6415d854690d704cc225479d89361e72434c54d03321b3a433c50d0a0a084c10b886581ba01f2036c0cb00d9218e103803f0fb906e60dc846e90bb033c061827490a30e041934847864e0f4a422c18302d920e6191860090670324073482f840a0824127811e8b4b0c9418e85a4902308ec1678810905b042c0e981fa905708ec108476d8eda0f0a413c41f09a21c42412c49d052614da40cc4570e990a36146811303fd015614c805503fd1e8e09f81ad0f45205e16b807c8fef154429644e388b2138a3f5c1ab027d1fa60dd82910fd1172e17085370e56172a3e9c0d900f91f0e191862b8c561e2a0bbc17705c11f060b482788f47069423b478d85220b82147c28f108d1cf628e873d05c51d5622c85308bdb01642f6878c8e0712e4381474f8936210c14bc36b0a69038614b80e08b8f100c17ec3ab07a50b9e17e8348853715a42e3829a81630b9c05882e08e3b0d9c1b487ac815f02d417180b3015e1ea205ac0b9016a1ea238dc13105aa0842388c16908ed1c2e088856c8b4f04a42d381148abf105c20c855e8c5713ec1e141f98c5607e2074c08d0112035407446dd864a0c7436e470782261e8a376c0690409175e2eb8342866f0cdc36846db85720aec011464181320fc231cc6470a6d186e139818504f1182e148821f022207da2e8c7b10e8618720fbc6070b7610cc27e81f68b6f08e4289870f042600e416d807c8b4b042c36d4175852e05d22ccc41903a616822b9c491082612ec2a68573066a10ec3b3870b0c1a0dac3a1872b0e0e166429b459b86d6166605c817b08dd161e11c82128ae712ec248819f032e1d3c30584e08a771084280c4230019138e09a824302a112662858816891f1314225444180961c4220ec0590ac21bb40fc417181de05c40ad43fb8eea14da1dec5730a010dce0c982bc866312fc2a6431f86160e3419d431982221662144c2cd0e69088e191857e836f144422a8530833b0a2c29c41098512038624c85368153123c29b40a78926138a040c30506e60c9a027c5af07a5005e3388017009e198c08486ab0102155434580a9014e1a5a054c21f05920ed40544081802e013c08486ab0cc61a9c040828703a2051432386410c0e16ec2bb826104be153425e84b90d9e16c4088849101c221542194145850e186a040c017009e042435386ab0cc6020434b854b028a191c32486210b761a5c0ce85e9050e06dc34b83a10b16074442e83bf00b60c7c418419d87ee0fe40db8830828b0a1c3e4853707ee0fe424c88308103005c02781090d4e1aac143866303a20eac04087c90c8e192430385bb0c42051432b83db0222124442187c303f905162a581d104461fdc41c8831072a125c26f40818756152c14381d107ea020432b83db079e012c24885370fd2191c2dd81f9028a07f2040c00f0446) (ReplayFast.packedGroup 6 0xd44011434787ea0d1c1f548cf81421b9c30d827307e623b40678375081d22d612488fa9027143413c471189921c423fac9350fe91ef61ac84c708e91ac61e688b507a50dfe261843a860b0d5401642c58042233a160c7bb04ee069c0b74267831e0b120e2c1c5060a0b041bf832d080a0eac04083f30d62232c1338459137d1d8e32386070ce51b1e1d8802d013e0fca182c2c1060a100c4b14305838a0b041bf82670d62259c00483b1060a0fcc06180a30046034c3b186c70dc21ef425a81850302155c4e04763862a204a358c96507560714160837f110225ea0e2c1c512c9176e34982910ced139e28683e50c350c9e15381dd1341071616081c5080624920e2c1c505820dfc22d88810102100c20283ab07ea099c18a83f3064e09b446587330bb50c9e0e2808107560fcc160837f11020c9c47682670d8e1b840d48979096a131c2738185005a034c4e1468188261d8a0e2c1c508b90c26050800c838b0b0420188ed07ea0c540e289670d020c2418286c712f2264a0e2c2c1080623b41d583f504ce0c544b3830506120fcc23081c50d031a0435885190c621cac4c6c535125f121c35241c5838a1b84379818513190ad62a882b48c1324bc30449c38f9a0bde17b852705e1270617b87cc937f1ccc4cb49bd848a268a451c513114519ce4de87e50ce526f63f288430ccd204e35485190d5618c43a188130d4926ee1d883ea8b8b14542e249b9876225ea3f8c1e90fe126de135847a933707a44cd49b5813e09e23dec4570f7926ce20f897a9363057c08249af83d200324d6c4b90d7926ae30a846a933705ac13c492d83ba0a7449646818d7e1acc35c899b0a3119d6456846e8ba3005c34086750cba19bc33c84b90ba126a609e8212934f0eac1f587830faa2696014857e9347265403e476f83b608e43b7850f01fa188a4d0c20904060944037499f8a1a0faa3bac7750a71267603c802c933718dc25f841b0c221d8a4ccc3ef01460ecc1f548758906138233ac68310ea19d2340c68110ea19ca4cbc0170cf9265606c83ee932712d43e6c68b0f4a19f205ec0bd0f9922de0ed88b693231d8c351498f84c609840cd815a903f143440f8940931b0bcc17b82530fdd16062c081149317022405b8600827300b409c800c931300e4006497f92fe1a820d4c475035211ea4c3c1170209252e01681310426086c120894a930b04741014983916619c24c0c205029e08224bfc69d0ae61a624bec28704c52586213816708ed025604a809d12c2008a3dec08108c213143de4961909a003209bc213001a04dc01648dd81020c9c1bf83ea910b153435ac63f0d5e12fc35a426792c2099c4b383b1061209b241dc24b040909b60f188ba84cf25844b3826d05820fd418a826712ca100c49c883b0a3218c439585350d5509b61848305076211ec13683f290771adc20a888484cf259c184830512c20b044b288ed12f20b044b288ed12ce25f423081c3062a258418283b1058e0fcc41d826d04ce23724bec96112ce0ec4184897b83c621f24bcc16308f525de19886a289b324d40b1847708f60d6426c497581ba00b24b9c50f0e0225c60f0800c92df0e84350496d819a033c104496b8f9a0fca2f3c5e70f5925a611b876e92ab076c4aa45db802e1a0434384870bb52586160837f12ca0eac0408327001225824b3c2c106fe0c9a4b0c96107e5221635f88850d752596160896386fe0cb22edc63d0bb5258606180db0145257e1d988090059257606d800d07660fb249ec93d0d7d256e157820892b3074413e826092af156427a845c8d631adc35f86b10ecf121c3b349558466188a160c9510581254e2aa876092a30eac4a7c08107d52536181833a9297010403e49458d7212fc359424d849a0812160c2c1128a0faa4a4c5210a1d251e0ed85b8928b0ec419445538aa613d22bfc03b0afd250e020807d0afe02324a0c3b1127f0ecc00649258d562494353473b8e7614da49ec6b10ae61aea49dc01f00420b0a49cc73b0d72120435e4937907a153249ac1af034e11da3b6c0db07dd15fe05f80a281171af42bf86b881131db428c40718112022c0628070887b106c21e49338466080a498c3350e3d24be33981110ccd24b612486ec907718f42a6843510761ada495c24f11ed24a61278202924f108c37f49258ae61a8a491c12d020924861018209049a01ba48fc6d50d152476156802292370e0c23a491983ba11dc25087ff11b30a9c46c488b8762222a255c2b909561512220c44107a523ee01182af11f5245e2858206922b0474105491383ce244a2e8c31909021742489c1e5001924461e980830799243e03c8210921b08ec434490b859e09ca484c1350476115c460888e85ab0b5c16a802c920f1344267802c8b53132c266802c8b0316a42c0416d86b605b2482c1db046a1f9a1bcc1db046a21a21a6c34d07260de41894903819a01ba0e6c15302a206240e6490183b608d446248ff8fba01bc42ec01d023d06360c481ca830f0e2419d40c9870615440c682f705e6032412b8023030e1fbc13a418d8706063401180c310ba09cc0d081e90396127c0b748fd8982162247dc065040921a609a8515042d0abe15882af004517062e083ec8f1b0eac3c185c187d60264171c353004505e614885cd0c8e1e3417186d50f0a05e443480b30b810696284847d0bf2))) (q (q (ReplayFast.packedGroup 6 0x181219ec2c9082618343a1872b0f3a224c2a684c308cd04de03688c90496116c289876103b623341ef850907660ec43ed833d026e0d6426387bd09da0e4a09bc1db05aa04da466c2390e02076c3b7850f0fd610944c448c98d461aac35284bf0f9a01b422d867d002e092c2c3c513097e076c37e860d0f260cc409282c70b0d1d9e19187670d490cce39187ad078602dc199447380b611ca45bc38f06b922560c780c1004521364e8880386a611d23e4c36b139d1ece1c8838f0626003225bc41b096d1d561ac86288e631b8c0c282c28e3714d429c88cd09220a043484711848e046410546f386a6246a35cc683111a1a42300c3b313a517fe06082c28bfb0dd41f945dd823a188a2d5c48b0bb90bf617e8623040e046c47645a7807201f21b3c01d06cd169628382048b370ec42ff457b8d161cc433e4553892615f441681fb025210bc1e1447380a61692230c5af0f0511760b1888888a31b642a4440d8132200c45343bb8eaa0aea1a2c8e511d90cce00d85fd07fd01b6036845c820b109c08240c7818a031c10242f98942170207ec11f01fa03ec4ec42e983d226c215fc1e904ed0ab60d084f4854b069c139429f880610342a1874101821e0a08bc7430e8a0eec2d0406d8d521a8c03685190c6e2594308854b0d0102562bd8344811f07c4044406d8d5201b4230808f093e07141d584030f060fac2a4888b0a860bf41a984e508a20254155857e811f1a8c20985190c62127c08b808f0a120e7c2a185490b421394379847706a606144e88023055a065e33e81d10ce1023e28c86370c22023c340411787ea11cc34b408f87d60d4c1ac8399093e27441f6808f1116146408b86310b2a12d42a580950cfa19c401689590382154c3454117893e1c444e682ab0386058c08b8889001902ce059819684a70a84464419583e20f0a0a7c4b50f4901b603686a8812f128c152406d80da18f42308141012e1acc35c89450a3218c431b86150c221e4c38f8331033e1b3c199858d0b8616b41b280f30255025e03680970a3103b61d583cc8147047445b40978d46166c352406d80da1ffc251847f012e0eac47689bf07d602fc04082fc812f146431887430d46236c34b406d80da071405180970d55028e1d588ed137e0fac1a9845105f9025e28c829f00da05b423081410c621cac051871b07ea025c076411582ea15f2076c6310e561a8c34b80ed02ea2722051c06d053e11840518115012f0ecc1f683eb012e0b8a08ac1ed0c6205b40a080ec813b109c3de809d005903b63a186a30d2e00342098297064603b43c58709093a04542d385ab13161612051c461053e01b4318872b02da0fd4051853903c209ec0ca8353004603340a7896c832b07841d983f3007626020a7c14f040905fe08382e882db002c212816c81470a7c318872b07ea14e429a867d0516126c0bf8697001a0c8c2be80ed0252180204ec4c912c101b6355829f013a071423081950f061ecc036803b05f901b63c1888b0386007401081c50146003404a80db01a6045c27282bf05f2094c03682fc8f670eac3584195853e11841fa81950a3218c4395871b8cfa1f2433841958a3218c4395811d07ea1ecc45b409d853e1184162888b038600740108195001a0ecc1f683eb119602741ac88f112be0e6438d8956832b109c0b0891313a9045e08b816103290d1600883448bf310941ad85f888e70c8c44a429f853e11fc25187ff0f1a026428c86310e861cac426847f0a6a14dc1fa827b08e5213635988db0d4117061a98852853f11842e0878d02c6248c3c681c302c600841d58711001a02840f588cf11120fcc14f83590ab20e6427a82db11e1170623085190c6e1844426871112c617044c3816b127d261e286850908ee11ec25a83e90a9a0b1c13c49638e22258c0b58169127e261c207835306120fca4c3c0cd01320fcc1ac800d11af07ac46788d70059258e4b18987081d258e04c80cf12c5276e0b5800c93b3229c4ebc35308f51c46212835b0f7a1c44363498786a611e423d84c70992236428483f291b3027c01648a783ba2364011484d858a222c37386a302c6003421381e9109a261c25a88a693ab04b44c34923884e045c0f48922854b0a940e18163023a0652257c42703d212ba4e9c1eb119d272e16589ca88cf1d0c233846e8f1b23b43c6491d91921fec48e49d18db615220cec3f9033923261398271013223222ffc4250bfd273e1b784309193058c01148998c7615d4318872b052a226429c42978e561d0c24d82971191272620986310e861c1c31b8611115a1cac39189c8939b1b942e0436d86da14d2411c299104522c60c188b09397224c23749c98d9e159405ac3f9016a14e2383c325093610c237ec9c70a1a1bf22cdc6310c6e1d0c3958611110e1c1c3e88795115a166a4e3c7430e5622824e2c111110d1bf630a872b0fa20d1c37e493585aa0852327c22b045a193a498c06305f91e8e1fc83f70af91b0603b800c8ccf0eac360404f937e23b40274367875601ac49a43418ad6178c1a0434381fe1e8a1a0c34106860d9c1cb46658cca24c433349c384f60fea239c5c107de14342398276910b0b1c44249c18542242e0f1890a937f23b43c1499385561b9247ac2db11e9259e16389658d460cc4352488983d622224b1c1e304ed24d647683d291f70ec41f683eb0132) (ReplayFast.packedGroup 6 0x3262a880c9117d04c60e0813102a50a961528276872724bc29b437d83d21cfa111c6a704461a92199c3f311a60fb2197c3eb0726101c1ce42f983c60b6446242e789021ec2160c549070a23ca091c19102450a161c0832c81fb0f9c4bc4073850a14e2022c6a30d2e01cc07e80450ef60b9a129c5550e31011607e8517008a01cc0f182cf04a612842e08513047e08542aa87610582003403b83de81fb249407e85330d461a5c353863f066503f603982b7124901ce34b86a30a4203f403984ab05cf086c35284bf11a9086e35284870d5501ce492821b0a42145c02282a901fa134c0ee82390a2618d4101839f023603ec07c86e5114e21dc38788af06ee23d4039837d07260cbc1ec85f50c221ad43a886a28437249407e82f90a2e011429081dd05ce1edc154821b01322684458888510ed0cf6406869c864f17cc35342f981fa0b9c2148517008a148415481dd1252047437288fa85cf145c022852101fa0b9c17c421b83ba086c13b8021003a22c419342f983ba08e4289826d0fd60ec423342e78a2e011415481dd125204743728651115e0ddc4a083ea81fb145c022852101fa0b9c0b4c1dd084e05ac0b48919098e00b404f827705f20a9a173c66f0a42109428485030a2e011400682e705b20cf2173c2e7005a0284284845d86b20fca173c2db00f61cca0b4c4c902d2246207ec517008a148407e8509084a109c49282a905ce117400642e78dca22bc25282e681fb145c02285210cde24940b5800703ba0aa443b81ad04ee026436c89a109b203f2337c517008a14840ee851301760b040064651854e008c04c821a87cf0f9c13a462d928209b22ffc61b02dd177628981e30425148635185210d2e177429984bb0665148629086a68bdb150c4c985448bbb1484492455386b61b1a2a0c2c509d9148628b80450a4214ae2a7886d080e102447987410a89148633886ab0a421a5c28b80450d461a2c28981e30a560fd4373876706b2131c16087050019148633886ab0d2e145c02286a30d160a4428981e30a421a94160852b07ea1b9c006816b11ea09e4257809f11dd14ae1d087850c8e17a43d7452183c612fc24387950f96191c0ab86070f7e153433182c704f2027c4a542c1884a2242066c027013e0fb41f98375101e0b142078277019a0b04290835d001605ba290c35b13b513e6446868a867b240419e44f18aaa136e43c80168317062c27a4045808a1aa224bc109092d1036289876e873307ac4d740c981921fca10cc2b1043106a628a81a886c312542a94037874600da173c40d00450b0605088d68437077416040d981b2250a064c5410191086600e862c83f307440fc42078a2a26a20dac1d112f906b60ef892a8353108c3d34179884e2072076c40301d90496284881e81a708cc4a340bd86c20b9a04ec0d3017900be017898e808b011404e8125056e14cc353867f0a41049604e8125008a154435a87cc821b08e41ef853081d700ec1f64045813a01b42a78045021a226a022c09d0a9e01b4289852d043a06d443c84ab01d60fd420384090dca1d042a2827b031613c440384db008a009c0d781ad00fa086c0e780170cf619bc2f68650821b101c20486e50e8215140c5885709f103ae2a782190a0a0f7c29540d78352211423d40d181a2035c07540bf8a2608e4296409d924a027410e80bf0d461aac34b867d0d16104c16483a1047219c40cb859102f102763518413017e1a2c35586970742027433881970b22191c3e6891f11262094261810c813b1a3405f851300da081c04e8530840f144c09b85fe813b02fc35586970d460e84209868d00da1d9c0bf888b127602741f683eb01820d6416187ff0732081c0c587010a4613e2103c00d03c2017c2ee8206813b1a8c20986ab0d2e0e840bf867d0d160b24284850d076600342a6809d096a046439880cb040d1c4e01d8205040e24ec44a46e9831e008a2ffc1db07da143c01d8917040a1dbc08e85fe826f076c1d983b110ce04dc3ee40bf847e144c0368712807700ec05f806e8d1b0b14092855511ce0fd435186ab0d2e15ec20986470bd2212c0cb82390baf073c27f86e90409049603687690472090c4cb406d80da04942eb83ab107e100c29283cf0f060f3405f81c50db2269a022c04500120ecc45b83f28baf175c35181250a6619fe25d83330d2d175e03685d708b61a9a1dec3bd077d175e4cb806d024a12ac2eb87570a431a34290867e8eaf1d5c092806d0cfa175c3adc4bb0f4a1a2a3abc06d024a12ac35346058eda266201ec19111ca00f410145f390161a922ebc1db04720ad42a8875b070621bc0c886e48957153c254c4ab0dca12a201ec03d00dd049609286a28a430b2449b44ed870612ca21dc5d70875119e4c4862286670e8419186811106183424a84930665049635581250ae61a9a092c6a30d56049433e434387560cf2092c06d119204941d5845b002e0cf628988cc82ff0c8c19e81cf0b1e180c2f2870902fe0f0a19ec323040a080c02581070ead04de07c800c824b01b446481250a42149c27584e508b619f400b88cd0a120ecc1d887bd08ee00344b083430e1e01e4433412580da116c33e801700da19f4464845b026e144c3a388cd07be0e7c1d983b1013b076c11c86630d2e1a2c0068335067a10fc092870f00e6020c03c83d9040e02742f9810708fe)) (q (ReplayFast.packedGroup 6 0x1a5a257c9850045124e249889c895b044424881f6894f144422c852c892f11640b2435d89920d72222c50b0a1a0c4a21bc05f001910a62098776882304640ef82b312410fa60a4844e87cb0abc48a8022873b089c0ea804d03f50e6e3a184d50e5610543e887950f920a640a3438d80d609441ed88eb01190e2e288879687131a140fc8676870b0c8c34f437b8cbe08bc329437392da2682162c30b067505b616284ed02d90d3e08487a3092d0d1620a88348307108c311416f830605ba0d9c4e109be1c740d942c183b601e4160433d884604bc1c8432f8646022213fc1b30aca09fc170432d87620c2c46841a3883e11640d142758a8e09d42a1422384461a5a194c7a90d2d0c1606d82f787e60e34185833285d311a437d873a85a31f7c2a442c1846e0852155c1c3023a055213cc1c302aa064427942758fc60dca134c9830cf9099e185864484af1084287420d83ca249a0e6c135039907c62218216809f0eac02741eb87b60eac43d806904a20d141ed82510cce071429841ad90fe07120d1c4d110d5059609a824311821f9a092c4c906161362080c8ff0c4503fe268847c819f17fc13c40cd8c0e10dc0f8859081930cec22440a1808a03fc29580c90a12108c20f853b01421b9c06683f3058a00ac1a780ce819b028409286e68193011407f84550a2203341f4804501fe033400580c9058e0cec22a851102c9033602280ff08aa14444a080cd0996132422483f306720c22066c0ff0a560324022851108aa0404169809f058e03341f981eb001a0c2c0b2c717089103fe02280ff0056059428484210846107c00680a10dce0fcc1ba81a3058a033e207816f019e22220d1c0ff02ca142402284230842003405083f3071a0e3c373837507ea107c28584110056032416385110dca23cc44487f9030617b40d684590886149c471821700ee068c19e854d10b2016432d880b0cb106b6163844d041e083409a80490406012c0d1c33d07420cf41e085eb0ae2153442c8709064604443398609090219a20b2c62d01fe0324163804503520c9c2678704824b17f43d040cd808a057c066412385a60b44016410189b21d2437c844a81ff23d406440fd835e135a064c0c90a56180402284550a2214ec07e84cb0722112419c813b001903f6022845504a6011422a851101fa002c0f4877d005a027c13c80ff117903f62958601008a11542888101001a0ec409180fd06161b1c1f984cd0132112c20781a307060dec279412387d60fb404f84d906160032080c60102ca1ffc006809912821ca207ec52b058a011422a8511089e112400684cd102a0ec40b7809f02be203c13a40c9808a048c0648601035a144409282c5058200a401580fd04ce07a4080839108b2072c17482f704e620cc1f2825712920bca080c0c9020204bc1744267835a01144a0800d118e0ce436941ad8a7601120afc1dd0dfd032606485510e5d049609180450dce09a4092839b055600340d483ef013206b425683990a220ca4133845905d20404138815f00460e141c5838910b50ba6355893904f60a741c9876304d70c8c34b426787220404150838507160e2422441a9871e0e340d441ad8aa222fa091c0450246142c2108423001a028430086e70c361b92091c123008a06b4133860104d60ce40068399124e0f941398279101e03fc451426b84ce011407e86ab0c0200ac014826b07620c14463831284d714441cc800d0a1e0f94139827904f6055c07f885b096a1f2c3524267808a00ac0148511080e1b9419684e70a1e07a40f583990f660ce4182832e81fb201407e8540835b048c02286e707360aac1cc800d065209ac2568267073a061c1c68385054e06b2133c04502460e6c25682ab06521b9c0068399073a061c1c6838507de0264011815f04e2099c09d82e8873b0e7402242ab805600a41d8830507d509ae02281230dce0e6400682ab071a0fbc13582a9035b06b4214426b894e1164222826b0a8e149c2ee44a78a220fa609d83908557048c373804507320e74006426b855609ac452439d8a2204ec0d485d504260e3c4de439b8dce133c44584af0019048e02281230c0214ec160c123024a1504300804505820e6c4dc833a873701144dc851107320034287851707ca1bd426b42c1808a05961ce815d904e00b2092c12506760c2c4dd41258736048c16084ad0c0201144dc80450a220e6400683290a1e145c26b816502ba049404c83e904e20e1437442c18c020114288839d11160cec09c84d10059048e0228123083e09a420387a10a7509a602286e70a75048e09184c70089048e022851104d21b9c269839b094e14341d8833b0652003428b84d702ca057409283e9058221dc09145178a22216c09c80ff1369129e4bd804481fb101c47986e508121b640b180fc84d309a4286891d094a0d4c2a489b707dd09a628789cd04d2129c2a444d3808a134c20f853b0f42101c37344d3808a131c22c85110dce134c1d883eb07da0c2c04f84d9889e205422444d38676172400644c9871e0e34224439188960e4422744c78dca139c4bd44ab805a090c17c448791e21ffc23c446b883611aa214c1dd0f7609c404c80a1116226820b2c15d10260fb20aec6e702ca057447d800c87cf1c5c23e439d84aa027c300899b0019095601380290aa5007600f801d0965070612a85550fd9) (ReplayFast.packedGroup 6 0x1be28683b107660dcc08d800c80bf14440ed879f00be046c0c9403d80120fd407680a10d2e1a9420a8323098e065c1de4009801203b40228511014201c4106803d00de005405d850f001a0e4418583ea80e303b40048245053e011428880a10a1a0ec41d9800d0276085c109807900e206a415f85510ef21812038c33b01fa04e201ec00901da011428880a1041a01bc28781db007901be12285110a16108429d8077042a085c4ae844303561fdc16e403d81da011400482450a22028405d803d0fee0fac288829f01d6049201ec29f01da011428880bb0a1e002412280a1007a14942a382750e4e1bc44cf403d80e20fb404e80d8801303b401e806f001204da020c5110e4100261d98009000e02840f8804107d907c6399870f12ba1d6209bc06f053e03b402280a107be17441218090825f04d422640eb86ee0b42037c03d07660a7c07680450a22028415a85510fc6151c39386f107e2267c465850f0a2208fc0f88718807b03b401e8551073900f614f803d00de1f8c2a480c107dd01be07680a1053e01bc022853b007a174414f80ed008a1164050899f0a22143c09b8941067a04bc26b805080df00f414f80ed008a144412b806f133e03ac100819284af007c3f189d0832700341d8825681d703b40754137804e266201ec29f01da011428880a1007a152415a8137024a007c1a887df00de00341b081930403093c3614193853e03b40228511026e049401e854901420ad407587de826f00f42a1852701da011422c82b5040227441a8800d06c204dc493403d853e03b4022851106ee049422c84b10fc6064c2a38527007a1544100c29f01da02842e84125824a099c280835c824b0e3c26b88b7004e14ec09240ed880610bc2e380ed07b6118414f8403040215241d583eb06ee12c40c8879e840310bc07683db08060eac2e383eb107e148c29e84451262274410083510a1e00340818382888b100c230442f8806254220ec4030756253c1e6441184b2129a10fc21f0dae0a44256864687d3070400b43e78a1a142424b43e58d4a120435341a7883e069c2e282c501fd0e761ef8760853f0e7422a854f053e01121cec39d0a9e144c3dc439d8a9e0a7a024c049001901ee03d800c87231164362438b83ea0f0a1c1c8a310ca1c3a193c67d05920c9a1c0c41f10f90d5e032835680bf017c1abc2370409061e19d818709ed054609a84570fce21a406e88c10b5214ec211844d00ee061c009827902420542120c241121d0c6e0058423106d072e2b086310e8a1c8c02c8227092a0c6c044841d09fe072a18dc059044e20b4217839d03fe02e436e43138ac60c6c2b242d983ba09da169c477071e11ea166c2d90f8103ae11c813701d6103215fc02900560b72142c6c510d1077e2028044837f0a8c138414d9116039e373800c818f031c073414b82d60afa08fc4c3059a1532071c191023d00e62868862803b091c00e805f007200340ef88f68073038c01c830d0616052c0c884ed07d5052e123879a81c7007402f830300720a1420f824701c6133c0a5814d08a604bc0068357088a080a071c01d00be0c0c01c8285083e091c071814b029a114c097859b0019053628382028297064408c814b0966003428283770625038e00e805f06060a1420f8247096a11c4268802d01c6141428383130406046400640e3883e091c07182030a1a11144b940e381c6107c123878f029a0fa200ec41f048e082c2d2838101c60074483814a803b0e040718247007200741f2837711ca13b438881bf00560ce44af800c837f1c4412385a5005a0b4c0df81a30aae0bca1c0c247007200741f28377041623942d2841f070205340a4839105f9052e224814b08a50b4e20f82d301fe00b21c0c24705e21c441c0820485a71ff40d382d300590e06163841f03ba1ff41f3403981a6091c01c83810606019402f841103b614544a0850e8703142c2108423086e16e201cc379120a034c01c881686c3077c4b8430383b607dc1c083831262091c181800b0232108c45c88f910f90c0e0ed81f707020ddc0068421075a0c4c19c82fd85aa24120fbc24710420abc25741cb81720d820dbc515026a115c20f848e830306040e5415387ee123429a413d894a200a041c24f0105036e0fb8638819308e4041c0db07161154288871501060324355857b0c8e17a434b84d309f613fc42540db8142032606488ab00261154288852d03b6059409a88690a12107c0a987d309d20bdc22640c9836e22ac22a80c9027a132c26680db001600b40ed86250c460f2426c40db8c4a1404312851101b6003209ec3ab0c4a04f400681df124d04f61d58511084219141818367027a137c0ee896a827b18940ed84d907920bf2064c62508aa144409e82670a021324064413d915611542888715096a02041d581db05fa1f342db844702bd020e11c81db010604f4312853b09bf0eac37f44d993461db4399413d8472020c455801308aa14440ed83f50e2a24140b288690262037429d86e705b9020e11c81db08aa14441fa871509b204f4041816510d20fb4020853a827b14241d8894101b704ec41b40838142076c11c85110eba103404182170e66137c09e80db05b9137e1fa83ec89b311541fa85110472076c1c580a10e2a1c4c09b83ec89ab14241d883b3001a04bc41b44d38d2e09ac1df44c78742)))) (q (q (q (ReplayFast.packedGroup 6 0x186c02482c7041e11344b241ad83c61f4c18484210fd5060605081e3019e144c22d8243050612ac00981810fa621a40d2c967042906061d583f3137e0e1c13c40bf8756033c3c688f106fa128c0b185f9015b11e41848359013600b2028c513015a060435280510cfa02740504051815a014405f84da83030604331846500a21a2c05f8671033724bc305418190f202b60568465074a06043e640ad8d4a0604345867d0a661e9425a883d083e0144289844b015a1bcc1a981a507d506060c580510d16028435383ab03361a942b981810d45066e35384b90a2614b405f82430ce21fa4331418b89221a9a0c0c41f04d9014634581810336115435184130a2602841da809d0d4a16f41428050813b033c1d5878d06fa23c425181630bf2027423c824f06e2062a0cdc5330d4e249422c8663043e19c40ee8459014209bc1d581ad056a0adc29483d083031a2c33e828100da0b2422a84590d4e198c00b81bb0382066c144864b045216242ba85a305ca060434b80df07f21e220d3c6810d45060605f852f0302117a0cdc4910376172a095c58d0b5a04aa0a9c1530af9001e0f280068333076c12c4193883e05ca0c0c1990326018a0b9c4cf08f90136286804c8287109c23d40f381e61dc430b40f3830216342d686cf097612dc23581730c8e1924307856f0c421e4c28d84e101e6050c09541738a6e14d405c817306c615920c0c41b0976202c39a819b030221d20d0c0b9028d033e06782550341033e0d0800b013e009c0f182db019d068604f89bf07320b6c30d410582d604120c0c9ab0c3905860b0802282fb24bc3e34007842e001c10940ab83420602019c25f04ca02ac01940fd857e0b740d781a681d3076c09a8905046a0de446080fd040902b620f84490eaa0b14314409389960bf2026c8b90232018a01ac1db056624ca018c01507b603a42a88746805f107c4838452800b091c2c94001805e1654395828703a222cc29c8001015a06d4077800480031cac45982870a720dbc017817d0b2a07442b4859f08561684018800101de0132018c02f0e5622cc0be82870a720dbc2c285b30ad2167c2ca81d10f2a263c01a8092800b05f42ca872b0f2a10ac4c785a10b660ea41d38004805f1d140e8828703fa1cac29c80b711660dbc2ca802f006205d4131883104c1098e2b4859f012501360498262805f1d140e8828703fa1cac29c80b711660dbc2d0802f009a04562af8114805f074439588b3125e11943a2828703fa1cac1438539016e22cc1b7859503a205d42cc85690b0a167c2cb85b3005e263c395882310bd0c2e14086cc860b076c49942ef8832075c2c742ed8a2a081c4ce821485d3244c45d42d1808a250437f42cd8732143a01fc23903b6064c01f42b9801a081215bc50b084610840068182856b1084211800c848b1cdc3e9890a831309140c440e984a203a20ccc19908190a1611c8586829b0eac2898791029909d619187e480bb12e4438402f80ba0004017426f89be0282129c1af12e90706248888c807f1bfc3118039007e2174439400f8a26070433186a504a6115413384dd0d4618f449784bf066a220c3b28321062e195c306800f0c2a10ec23483490bc20e5a133c3db0a2609144a988ab0a62116c00a80e90ce21a2c49786d50c8e183c305866484b308dc376425788ae20640e3812f08420bba097c457025d093e1848276847f16a43a4844c841b02841d583328403032400b402b808a0324050802b132d07c60ed893481d301a41ed838d01d1079e2be8493022610e204ac8c10425006600c836f06d20404421809483c3146439688228357115c0e3837109e501e620f8078832708e40ed85110276064a0ccc1db0a22083428784210019064e109870f000f0374003418987b614c2086c10b021a16620b2c7c91151054e0cc858882731254087884e826f1474318872b07ee0db42f341339126054c2be89cb11fa1532092c2970ce9048625e82cb0a99045e110851b0e5a1b5a086c4fb09fe045a080c855086610c4085831281fb1084211898881db21242ce40eb88ca0ba206cc36108cd02ee0ed8356813b09bc1cc409b83c60b3203ec2b70011018e1d6807c801b018c006409181360032030c061001900fe01f800c80fb0ebc006404380860032003c00700f9020e27c867c80f3145405d8791001901de27d8535076e10c2038c5030a16085c08187ea80bf01a44b44051932219c41cd860c807b00ac004851108b200f4009805101061eac127805f0ab501be365843880bf1dfc176890480a300ac020c071007b0f6c12c80908057010401e8259008a1164050805f005601dc3a682dd00dd00ae22c802b0266014422684210675017e01e804500be16a403bc25908b204d41f3807904820c14142405f808200f412c80450012156c2534041807a027402280410a1614ec03b890c8083011422c80a100821164288813500be113c1968836813b011428881c0807b00f4022807188b214440098243026a138c3bf831b03120482037c50b0fcd017e22c81e702c901063a68029004e135a01ec04507be0102004c0ed00121b9402f803d057201bc08e824f1252082c0f0890280df03b400486e5007a0ae4037805f008a01c4288823903b60834080850f0886238a038c05f01da00f402285110219017e076804500121b9401e82b900bd) (ReplayFast.packedGroup 6 0xc220d5c1ab08e904c61ad842508e900ce413841f026211d41ac835b06a6048c01682a1006506ee1718474836b0e2c42740d78e861cac06b41b186a60faa0d7c2250cc506b60918272834f191c0d341a586be069424441a793960cc20d2c15711e609c2015c2d9054a00aa082c4070209068e15488770e7200ec1028209046a22c20c4c6cf0b86105437b836505fe1c7a0c1c7d5134a0fb20c0c97b08461084030417f87ea14fc2eb4043800e010c10b4173884610840ed82370d8221a400740958a2a108c09d809481e7120c079401986d60062017c515005d05be28c805c820b08dc082403d83d200f20b6c23303e1059e34780a682a316a40a8415f8ce20884345415188ae04bc3a6830f0a160542004c00907a9056e0048388829f00241c2414d8012176a09fc0090d6104f6004893c827300241ee4137801219aa07dc0090d2502c6004855c814f002435b40a180121aea03ec0090aad01e6004855880bb002435f405780120f82023c009008d0146004869e808b002433b40418012118a01fc0090d5100de02e844880670e640224031877e0f0402b86dc8013002403e8136801f142c0284009801200dc3534009801219f434582c9006200cc3318229037604843678589001e173430f80b104fe124c1ca87ce801f002433e868b0592003c35580330cc6202c35284dd126e107c018807f0b7618643388627007d00ce0198037853e04da019c0330012028433e4033826e002433e868b05920a7c35385f30a26068c14f803100fe004c22c8243039900c634580090cfa144c32b8137053e1a9c01880fb08b2104416487a50be612d4020841f09aa017411e403180f2002433e868b026e0a7c32b80fb04a200c433186a7098e04fc1648697037609ac40586a5083e05342f285eb0bde15dc17785710c421e940908139004a160c25a86cf0b66167c09e815b0db605fc27e84170066029c01b414d8f5a0f0c1fa804b0f4a12d4426888b0a7a0d8410240a7872a029a09fc0090cfa0b2440583bb0d4903ee004867d026e0a7c050c6a70eb61a8a018c1370cae00c403cc009132d00ae07d816e8013144c0f180a107560024326814d00f2100c01589248013002409bc00f0d5504ce2de81a68263109c0de410583b61b6c05d84ae820713ec216808881ff01a412640f98a9209ec22040eb83aa159a06fc3f51319035611981db042502a609982930151031e3d4828d07860dac18e857d0ace0754147402981be1cf2013c23303b60b5417880c701aa009c0f882110a2a00a206cc2890b120d3a06bc43303e614da067c0010ee5032609b846e817f104c21f837f025502b60ed8380813b193c1bd409187ee1592038c2f109de0bd2036c6ef02ee10a2015c1e3019e0eac289837d11e2053432681df005623b202ec4c9058901462118421086e060a024c477039213d2022c09104e5010628984b50ed60e9201ec12d020900ae3ff8163015900a607c813e801f00f400780290055003e0148049001e00f601e80298082012402280a10cfa00a406484f08053028401480450a6601c44cb83e700f100a635380490142144c1258491017e0ac4157835300a22664014899503e10146024853300a20d843538491017e0abc1a98045083e0b44289850f049602842a0880501ae11ec01c87db02cd014605080708083014428983ab00ba107c28781db00a20174020899680bb19f402485130d4601b42b986a70e2a0fa2028c0490a2602843c683ab02c6014435185730d4e155404e4051883e0b341ad817301fe1b1a01ec6a70ae61a8c24880490d4a00f433180510cfa02841d580d90ce20c6430185710c26192402e83470a69036612582b702bd014635385730d4600f43528415074a124402480170206092c02886fd03621874405858b058e170c45187330276036407584c682071a9c2b986a3007a1a9420a83a50922012400b82890496014437e880b036218740ed82c711461ccc2b5813b0bbe188c06c804b01d6173c34b40eb85f61a9c024824b0a2607ac46f80d5090a0bc41a4827b01d502fe35385730d4601241258533014202fc20f807106c220ec10186ff0096041c1cf869706461c9442740bf8092092c35284150d2e131c0bf407182da222a028c6a70092092c35283a509c21bf430e404f80a61b7a024c0490cfa0144299855b009e01c43528201002e0d0c02240718d16012433e82c912ee013c024867d00a214cc100855a809f0144299855b009e01140db803c809f090c02885330ab6116c34580490cfa0b2428983ab0506004c09880710f2202fc285842511ba013c33882ab06ce0034161882e809f116c141801303da013c25181c30a9a055425a884504f20dc423c40bf8a261e4433e850f05d20d6c0a7849880e31a94198803d0d45012602885330ab6144c05080cf017e078c02484e50b5206240c0807104860692038c5130d160144299855b014202fc02484e50312060406785a9075609b40818070830302841d580cf0fa6237c1f9838f0419012605083ab04da144c02885330ab602fc06781810092149429384eb038a11541e8807104ce169a0cdc8df1311012602885330ab6144c34580a1017e06040248103847219c40cd86628093144c050818900a214cc2ad80bf03020eac13685310092040c003404983c60eac0d682f70f060fcc4df83c90622)) (q (ReplayFast.packedGroup 6 0xea421f84ff024a16241a0812700ca15e4113801080cb0a6443086cc80ab146431b86110c5e22b4318872b02ea17c43a288350b32075419b812507b202fc03a8111044a0152030c0990ffe027a02cc05907420c8c28c81e110720cbc31883f700a61cac08a80f880b300644b783230d66104c07c863102dd00ee318810d0a3218c439581750e860784383857d025220d40ea86dd011e10d201ac3eb06b6039a00fc1c708ae1e0200cc01f003200fa00fc77b003d009e12480e500ca023200cc6a7003e006401a8027020e1d7c35240278032009c00f803501a6076c15980bb0db2114401d88b100b2046c0a183751169016645886e1086d015e02b804b85aa0bb201dc01f056602ec0828450804f007c00c8035056600ec013801f006a041c069804b0566195c3518663082608bc2b6851b08fe18c42a4872307ea100c19440278466076c02b82d5004e081c0c64057883e22c4169819301c500ee00c801f01a600d408c80570566028c08386a3085211fc2a4894100b2100c01d4057920a0de416b819a8033006435283a507ca19c420a870b0cc6015c33e81970ebe0d1408583a70752158c2c5854c80af007c16781e3102206fc35181570a322004235401980ae19c4030867d010e146431b85d90c621c8c3a1869700fe131c1358829065e20e44c58019009d021e33880610cfa146431886370c22189c35184130ea60f5c4144061803e0a8c16785d303c61fc43fd80991282032c011405780ae018434b406d84ba202a02bc0570839019e40488d907d9018e3c5867a80c3146431887230e861a9c32b826b0ce21bac1e381cb0f85013e1e181e700a6157a018c88f0053202416a4021809e040c0fd401f807e1a2c058802900ce018c0998061016200a4033867d014a1a8c24f85190c621d142ca87a5003e057c0438670803f1e9425a813112260eec00f8409080e14fc0118021043a08ac101811d0cc5008628c863b0aea18c4391841300da00842638834804307640eb8030803f274400f80cb0a120082018c4ff07ea05fc01882370cad029624f84c5083e06dc23a801706a602b41f189d080cf127c04f8067080e0d4c0bc88531281019e04d81e311e6052c139827712820b6c0b1802d00460d64204864080b3032c1f68409004500a6014803e808f1054245810f086500a6352841500c21a2c26380290d4616f428c88350c6218dc3a186150c2210f43d2874b01ea1b3c0c4812b0b6216ac0ac4029882a018434b8029008e057c0cb86c8808f00a4031867d0a9a018434b868b016212d426088fd0b1a019c02380590c6218ec3918575015d019e345822d0456195c3318173103101662fb841500c21a5c29980470d9218ec0ec81d70aea159c075831d0db6179c1af83fe8053018426384150d2e1a2c058853300b212a40af8671008e1b24318863b039e074c39187450c2a15d403381d3098223f42a5858d0b4600a202cc061098e105434b868b0a660164052815f0ce2011c3648631039e074c39187450c2a019e2a682c7059606942c1858d0b1217ec03380c7063a016c1ff85e6814b0184263869703ba0aa428c86310e4616842a682c70f7602640d181c9046e05fa02cc061098e105434b868b098223f42a5858d0b4602940af8671008e1b24318863b03a61c8c3a285750053031c057805903de00a2052c0a50ee21732052c2a900c2131c34b853301d602940e483f5107103ae26386970d1617dc20a8519106a18c43a187230f3215f41ff848b0bae03ac21940cb880e06c2058c03f0d4e018434b868b0a3218c431b87230c4202c409080ca81631a9c0308155016205c200cc053003105c625e8697098e1b3c2c48171092609ac4c541718a3218c43a1878b10720cbc42a83f500a60aec3384155807e0554193868a82ab02c40aa8409080e23cc2a2815507ea04cc03081710046064447981dd04121ed4437415580c20554457817082ab01843f1815502e3057c28e86310e86088a0aac2a9039104ce030869681ef075436e80f681db10840c3408784fa03b2010c6d9010e00844e840fd863a1b4207cc7430e46168407bc1950e1103ae10e817681970c8c1d0898b0b12124c0d94089920a0de406e80fc810f1b640dd4085864604841d0898b011200943678589092616cc427878b02e213f407b885480cf074c075406187560182031c1df0d15018603384030266032c031889b093e15243ef80c1057a1f5c0c2818f03d20f4c1e683eb00ae0d6c042808700c2109c37184e502aa265a033c03f0266100c0c1805701960794031815f0806060c1e580670e82100c338867d03a203e2099c403019604cc24f854911e605e61a983f1013f05e404f88f0826700fc0f2806303d6057c28e86370c22060409941eb8b5e0fb2065c40301621f82060c0cb01820f4c04083f083d30204440847a83bf0b2433e406383be018c36d840b00d20eac0f2c94f07a5077e03186db0552015c20583ab0362060a0e6c2c90d05060e1d58183079d064e0d4819283930724457418387560fac0c183cc80c7100c2a485470332002403180b08013015c00483cf060e21420e4c5470e8202c2096c22b0cc5018e0358740809b1414031804d000f04b400341c5929e04fa0e1c13b000d07061a4846c837b142c21384250571048e14e8805104e048c016809f0f7505e604c813102f2) (ReplayFast.packedGroup 6 0x87431183ab0016211a020c041008b1a8c28c86310c5e18dc3a184130cfa1a5c26380451069010600c8009003e00de345822d0cad007e0008009043a01340cc805f011e028408e80c10045006603a80370012004c01b85190c6218dc308872b00321a5c351867d033a0ff4092401980021cac1d5801f0332017c281827b055e22c429b847f13ae006201bc009043a1a8c33e85190c6218dc395861107fa04940ce86970002076c02681f708020712010c3f307d6030c40d40138cc608bc32b4009801201d2008c92f0e861cac29b87d900220a0413a8688802310540314009801205f4497851b0c621cac29b87430d4a10543c58020801b000404982568013002428d86310e5600340098071006e19e4341867b104a004201bc51b0c621cac38d80370d7214dc4468109051202e40648688806f124434e8691039a0152018c08900010036004851b0c621cac009807b08fe14d41fa800d0082000420f851503b608cc04a894107d611c401b400d8002002428d86310e5601ec23f853507ea14dc13d8013048e0c0c00e80390002076c018400980260024006851b0c621cac03c8049010501c61d580ac8013004c004800d0a3e18c4395807b0002128415787ff08fe00540ed8233027214d401383f5016225041028029018a01c203dc07b002500360db80128013000426280b5001a1ffc035840504320022006c001083e02cc23b813111620d844ad806b02c2003205ac001098a107c18181aa80f7000411981db00f6201402540ad815a000202bc0010466076c02b820280db1cec33e86a70d4a01b438140398002250408c803881670eac20081b080f7000411981db0a2a201416a816d01aa081c3e9813b005a2504394807a816314540e140af81d20002003c001046a001a051c51b0e5a1cea032c017009e0a6a022c2ef082618440ec8165023e019407e8044802701d4351867d0146146c31887230e561d0c209804f0c6e184445680130d2d028e28d86310e86104c395804f0c6e18442ec8001075622b414b8573024a15ac14585e30d9a0e5c1fa813f066a0cfa02ac2810a360c2c318863b11320fdc395857507fa1e940a982e0803f00040ed8233003e00040ed87910c9a00344aa401f8002271c352401783da0002008c89302420322000c03f0002057c0084001800200fa009c0b50191000603a86710022015404880a30002057c01f4001807e028c0008013035e19c2000c03f0ce2028c0af801f0a3218c403a8001125e18f406b40018a3218c400080170cf9029e03083f306b60d641cc81ac814b0b3c3e240a3802200fa00bc3ab002d006600c821a81430064474409f803226b204cc0191081024600c892481170064045408f803224ea03ec01900f901e600c8078811b006434a408780321a82039c0190d7901be00c86b280bb0064207405b803219b202cc0190d0d005e02980611381004603a8017002219c2029c401094205e200bc0170d4500462b9801080a3146c31b86110c62104c3a1872b009e18ec2ba88ad024a009414a85b501661b32027c49d0a6e05ec219401188260042022c4ff03b20cdc2b586cf0bbe158c1a58300802f19c400b8075008a146c318872b0922045c13488110d150116338801700ea146c318872b01c21d0c00f83b5092218cc02c81a10a6d005e00b86a6806720140ae40178066005c3388075036e24bc32182910d1500ce00c80170ce2007c1da80330d7a19a4348851b02220a4430586310d9a127424d8745008a051a019c019002e007c33883b500f201d4019804988fe24bc20f84c508ee11d41b882ad009100ce28d87c70c621d0c39586d502ea14dc32f874f0341005e00b86710026013c28d86310002014200bc6a7002e19c400f83b50a3a18c43a1872b00ea00cc02980598e9e198a029c51d0c621cac29b853502ea0682019c47f125e1314019867c80a32044341404f8032004c35e4045816e02e40ff40038656000c07781c0804302e421987c902f6051a00fc019003e008409e804f00a60064010805d003e02842488051008a03ec0a686d7029e191c03786070bd207d431540538032008402e801f0142124402280870c8e181c2f4805309f6053c218405380a2053c0da404f8032008402e801f014212440288045009e03ec0a686d701b6191c08581130c0e17a402981210d9d014e1d1805307f2016c03983c503aa0c742b1405381221594080832500a60f12027c02100a2007c050801900ba011424880870c8e17a42dd80590cfa056c386804f08e61eb202cc0190c0e01744088059026e09ec256404f87f20fdc2dd85e90c0e124438681f908e60ee402780cc810f006402e8491028a14dc33e827b059e078c02c803b04e2180c05381570c261c0a02cc01900ba204401d8137138a029a010c019003e00844bf802100b219c2010c6970ce201d4010815f00ab06bc40880cf0cf900ee4d989410fe205ac0c988f4803f007c01f40138476004a00fc6970042057c10e8671035e0164009c01f002604d40a882d704810086338851d0c621c8c395874500ea05d402a80210076147202ac51d0c6213f427f805480eb0064355402189f6106420b81b9004101ce14c83f900b601ca032c71f0f260cc40cf833680ab1d0c391872b021a16840ba882301ed004628c86370c2222b4318872b02ea176419a8055074e))) (q (q (ReplayFast.packedGroup 5 0x62c00f400180560002035c1bd000101a60b98000800b00140004063860a000202fc1f70001005e00b858080bb0b04000405b802e0a6a02cc0970001015e09f800080ab0de4000404d920a0002025c2a7000101161198000808301ac000403d84160002018c1dd000100a614e8000804f091c0004025846a0002010c2370001007e000800903ba270c07f401d8d3202a43564015802a01d200cc00100d200240ee823700be066431188b104f61dd41fd83ab07ea11fc49783d30102050a00ac0010a3218c43a1872b0012077411b801311421a92009c009001e25040b480008023000408c803c801f0024030809b001e000400480610f760b6c22e802c801f000428c86310e56002413d82a70eea0e4c25083f502f10036006800f001201f40008249053a0b3c17980ab0149003e0008009125a1a5c0078323001a146431886370e861844045801100de0264340400f801a002416f825b0a3218c43a1872b001e004400680908023000414e801d0245003603a85190c621cac3a182df0012096c006800f802e26341c980b90d4a1054027879d053500360008009053a01840a58941014d002e00083fb113e1dda004c009001a003c00880410016004c00a80190a3218c439580d88033004400780090cf208ac32e4015809a1a22009c691045619a2005c00f00160046004800f006e0004007800d002605cc28a8135120a0de416382bf04a6114c19d894d061a005428c86310e8616540088059011a021c039854d013e0212008c5190c62003c0188010802b000402f819901422442009c045003e003e00a8009002601d40008009001a005428c81db043a0244025800f0c621854395806d06b2133c46183fb04f6015a00ac00100320034004821d120a0b1c00a80b100ea1a9c4a0880b0f0e1a941fa8028802b005c006814105be002403f82310b7e19f4353828900490036004800d043a0064024800103b6115c09a890506f20afc46080dd047e05cc470400d80ea006402a800900260004006801900aa076c004821d02e6012c09c80150996009c28c86310e5600844a089c70352206c35240218002015400a8139004e076c02584cb0a2a1f6c0b9805b0352225c1f7802101bd016e00080270a2a076c3ed804b02e6255400084370afe0ce41aa834d00ba0fba02ac00103b6145422b81351212071c049812f015e0bac076400d8032002403a800d0026000400681db043a208428a804b0fb601a40cc805f12aa09ec4588519035218c4395848707250036000830300190136115866080830234115805a803300640208009009304b4345400b8002002404e819900be0284047806903b6) (ReplayFast.packedGroup 4 0xa405288b100c500160028141001a002c007892f0c7a004426e8015006e1a2c28d80a30f8e15b414a82930c6218bc1fb80170e861cac07880770b1d0046007863d125e002c0028141001a14641fd86310e861cac30a898d003202e400883f70526006c2ef801d08620c743bb8167038203bc00b401d8016003c00281410a3218c400c80110e56014400e400f81220094002800d0072003a00cc00d0caa1a2400f86988017001416f86970016004631e892f0012096c28c83fb0c621d0c395898d07f20fdc032400b800a0244004800d004e00a401c80a6800b001431e8019001200c4012800a800b001400c800d006e1f1c1fa80090756004401a40058012009c0028029001a0b3c48587d3105605243f782f08033124400c401f845a014200cc92f08fe0504006800900321abc00f803700a21a4200fc3ab006200a4013805f00d610043fa806680330eac004800d0062016402980610096017c011827300821014068400d801a01d200ac69901e61a6a006c009003e1454015800d0042006400a85190c621cac01683fb0a6a1a9c05c80490d161a5c0908293019100b623f803307c900ae16d805c8043007c034851500420054004804d00aa0be409a82c705b600b42a686a7096a12e422986a506720044360401f802a024200cc019002a)) (q (ReplayFast.packedGroup 3 0x1c3e982db11be2624005873b04f6000401e400b826a00240188515001a009402a804d05b6237c02187d3005e0c7c1f94003802624bc1fd85190c621cac4c680b90e8618543528003082a1f9402387c90afa0cac47e80bd08d1000e05c892f0d4a221c20a817b0f9215f40018016800b002c00a8005001a027428f86310e86003c35280110f321a5a008c005001a027428f856f125e0fec00882930d4a1a5c0d386a2802b003c31e892f000a00341d5800b013a147c3e3863107ea1d0c218831500ad0046002800d013a147c31887430e5618f4497800904b61f1c1fd804f0f9202e402d400f80260242005c0050012) (q (ReplayFast.packedGroup 1 0x198c35384b905cd00260018009000a062c1fd827b0075001e0048029001a145402282448003001400185190c621cac00680090062009428a8055009a) (ReplayFast.packedGroup 0 0xfc03a80050a32002400180010c6e188400386a50d16))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h43 h44 h47 h50 h52 h58 h59 h61 h63 h64 h91 h100 h107 h112 h114 h122 h125 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u43 Z2388 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2394 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2399 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2401 43) 47) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u109 := (R (R (R Z4132 u45 45) u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1301,(R u109 Z2360 109),Z3763⟩,⟨(R Z553 u44 44),Z1485,(R u50 Z2754 50),Z4085⟩,⟨(R u65 Z832 65),Z1661,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z832 65)⟩,⟨(R u70 Z1086 70),(R u70 Z1950 70),Z3375,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1388,(R u121 Z2528 121),Z3829⟩,⟨(R u109 Z625 109),Z1510,Z2782,Z4121⟩,⟨(R (R Z896 u66 66) u114 114),(R u50 (R u36 Z1705 36) 50),Z3083,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1139 71),(R u57 (R u43 Z2067 43) 57),Z3452,(R u71 Z1139 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u91 Z1409 91),(R (R Z2619 u52 52) u59 59),Z3873⟩,⟨(R u70 Z667 70),Z1530,(R u63 Z2821 63),(R u70 Z667 70)⟩,⟨Z951,(R (R (R u36 Z1823 36) u44 44) u52 52),Z3204,Z951⟩,⟨Z1196,(R (R Z2140 u44 44) u58 58),Z3589,Z1196⟩⟩,⟨⟨Z451,(R Z1451 u61 61),(R (R Z2697 u100 100) u114 114),Z4037⟩,⟨(R (R (R Z764 u8 8) u15 15) u48 48),(R Z1609 u64 64),(R (R Z2881 u52 52) u64 64),(R (R (R Z764 u8 8) u15 15) u48 48)⟩,⟨Z1037,(R u6 Z1912 6),Z3318,Z1037⟩,⟨(R u121 Z1252 121),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3689,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1320 u122 122),(R u109 Z2365 109),Z3780⟩,⟨Z577,Z1490,(R u50 Z2759 50),Z4091⟩,⟨Z847,(R u65 Z1676 65),(R u121 Z2942 121),Z847⟩,⟨(R u70 Z1095 70),(R u71 Z1991 71),Z3382,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1392,(R Z2537 u114 114),Z3837⟩,⟨(R u6 Z638 6),Z1514,Z2793,(R (R Z4144 u48 48) u112 112)⟩,⟨Z905,(R (R (R Z1743 u66 66) u100 100) u114 114),Z3098,Z905⟩,⟨(R u71 Z1152 71),(R u57 (R u43 Z2080 43) 57),Z3491,(R u71 Z1152 71)⟩⟩,⟨⟨Z417,Z1413,Z2641,Z3877⟩,⟨(R u70 Z674 70),(R u63 Z1538 63),Z2836,(R u70 Z674 70)⟩,⟨Z978,(R (R (R Z1874 u5 5) u39 39) u45 45),(R (R Z3209 u122 122) u125 125),Z978⟩,⟨(R Z1210 u72 72),Z2156,Z3613,(R Z1210 u72 72)⟩⟩,⟨⟨Z463,Z1460,(R Z2721 u61 61),Z4044⟩,⟨(R (R Z789 u72 72) u112 112),(R Z1613 u64 64),Z2894,(R (R Z789 u72 72) u112 112)⟩,⟨Z1045,(R u6 Z1920 6),Z3325,Z1045⟩,⟨(R u121 Z1260 121),(R u109 Z2320 109),Z3710,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u91 Z1369 91),Z2488,Z3789⟩,⟨Z586,Z1494,(R u50 Z2764 50),Z4098⟩,⟨(R u50 Z860 50),(R u65 Z1685 65),(R u121 Z3027 121),(R u50 Z860 50)⟩,⟨(R u70 Z1102 70),(R u71 Z2003 71),Z3388,(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z377 1),(R Z1396 u27 27),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3859⟩,⟨(R u6 Z647 6),Z1519,(R Z2802 u114 114),Z4155⟩,⟨(R u91 Z929 91),(R u43 (R u36 Z1748 36) 43),(R Z3102 u122 122),(R u91 Z929 91)⟩,⟨Z1163,(R u121 (R u109 Z2107 109) 121),Z3519,Z1163⟩⟩,⟨⟨Z428,Z1417,Z2645,Z4018⟩,⟨Z682,Z1562,Z2845,Z682⟩,⟨Z1001,(R u109 Z1883 109),Z3303,Z1001⟩,⟨(R u57 Z1223 57),(R Z2167 u122 122),Z3620,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1476 u125 125),Z2729,(R (R Z4055 u48 48) u112 112)⟩,⟨(R u1 Z800 1),Z1634,Z2907,(R u1 Z800 1)⟩,⟨(R u6 Z1063 6),(R u70 Z1935 70),Z3335,(R u6 Z1063 6)⟩,⟨Z1277,(R (R u109 Z2327 109) u125 125),Z3716,Z1277⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u91 Z1373 91),(R u57 (R u50 Z2497 50) 57),Z3823⟩,⟨(R u109 Z616 109),Z1500,Z2768,Z4117⟩,⟨Z873,Z1698,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z873⟩,⟨(R u7 Z1120 7),(R (R (R Z2059 u72 72) u100 100) u112 112),Z3427,(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z396 65),(R u91 Z1405 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3863⟩,⟨(R u6 Z653 6),Z1525,(R u63 Z2808 63),Z4160⟩,⟨Z937,Z1784,(R (R (R Z3181 u58 58) u61 61) u64 64),Z937⟩,⟨Z1178,Z2124,Z3564,Z1178⟩⟩,⟨⟨Z437,Z1421,Z2682,Z4027⟩,⟨(R u71 Z723 71),(R u91 Z1571 91),(R Z2857 u127 127),(R u71 Z723 71)⟩,⟨(R Z1025 u5 5),(R u109 Z1892 109),(R (R Z3313 u112 112) u127 127),(R Z1025 u5 5)⟩,⟨(R u57 Z1235 57),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3656,(R u57 Z1235 57)⟩⟩,⟨⟨(R u91 Z506 91),(R Z1480 u125 125),(R Z2750 u125 125),Z4077⟩,⟨(R u65 Z821 65),Z1638,Z2911,(R u65 Z821 65)⟩,⟨(R u6 Z1073 6),(R u70 Z1944 70),Z3351,(R u6 Z1073 6)⟩,⟨(R Z1292 u58 58),Z2348,Z3743,(R Z1292 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1317 u122 122),(R u109 Z2361 109),Z3775⟩,⟨Z557,Z1486,Z2755,Z4086⟩,⟨(R u65 Z834 65),(R u65 Z1670 65),(R u121 Z2936 121),(R u65 Z834 65)⟩,⟨(R u70 Z1089 70),(R u70 Z1951 70),Z3376,(R u70 Z1089 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1389,(R u121 Z2529 121),Z3830⟩,⟨(R Z627 u69 69),Z1511,Z2783,(R (R Z4141 u48 48) u112 112)⟩,⟨(R (R Z897 u66 66) u114 114),(R u50 (R u36 Z1707 36) 50),Z3084,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1142 71),(R u57 Z2072 57),Z3469,(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z409 65),(R u91 Z1410 91),Z2624,Z3874⟩,⟨(R u70 Z668 70),Z1531,(R u63 Z2824 63),(R u70 Z668 70)⟩,⟨Z956,(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R Z3205 u122 122) u125 125),Z956⟩,⟨Z1202,(R (R Z2141 u44 44) u58 58),Z3591,Z1202⟩⟩,⟨⟨Z457,(R Z1453 u61 61),(R (R Z2699 u100 100) u114 114),(R (R Z4040 u48 48) u112 112)⟩,⟨Z771,(R Z1610 u64 64),(R (R Z2885 u52 52) u64 64),Z771⟩,⟨Z1039,(R u6 Z1914 6),Z3319,Z1039⟩,⟨(R u121 (R u91 Z1255 91) 121),(R u109 Z2307 109),Z3696,(R u121 (R u91 Z1255 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1321 u122 122),Z2372,Z3784⟩,⟨Z578,Z1491,(R u50 Z2760 50),(R (R Z4094 u48 48) u112 112)⟩,⟨(R u50 Z854 50),(R u65 Z1679 65),(R u121 Z2943 121),(R u50 Z854 50)⟩,⟨(R u70 Z1097 70),(R u71 Z1994 71),Z3384,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1393,(R u50 Z2548 50),Z3840⟩,⟨(R u6 Z641 6),Z1516,Z2794,(R (R Z4145 u48 48) u112 112)⟩,⟨(R (R Z919 u3 3) u27 27),(R (R Z1744 u66 66) u114 114),(R Z3099 u122 122),(R (R Z919 u3 3) u27 27)⟩,⟨(R u71 Z1153 71),(R u121 (R u109 Z2096 109) 121),Z3495,(R u71 Z1153 71)⟩⟩,⟨⟨Z421,Z1414,Z2642,Z3879⟩,⟨(R u70 Z676 70),(R u63 Z1543 63),Z2838,(R u70 Z676 70)⟩,⟨Z981,(R (R (R Z1876 u5 5) u39 39) u45 45),(R u63 (R u47 Z3231 47) 63),Z981⟩,⟨(R Z1212 u72 72),Z2158,Z3615,(R Z1212 u72 72)⟩⟩,⟨⟨Z466,Z1462,(R Z2722 u61 61),Z4045⟩,⟨(R (R Z790 u72 72) u112 112),Z1617,Z2896,(R (R Z790 u72 72) u112 112)⟩,⟨Z1048,(R u6 Z1923 6),Z3328,Z1048⟩,⟨(R u121 Z1261 121),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3712,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u91 Z1370 91),(R u57 (R u50 Z2490 50) 57),Z3801⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z1496,(R u50 Z2765 50),Z4099⟩,⟨(R u50 Z863 50),Z1687,(R u121 (R u91 Z3029 91) 121),(R u50 Z863 50)⟩,⟨(R u70 Z1103 70),(R Z2005 u111 111),Z3390,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z379 1),(R u91 Z1402 91),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3860⟩,⟨(R u6 Z648 6),Z1520,(R Z2805 u114 114),Z4156⟩,⟨Z931,(R u36 Z1749 36),Z3158,Z931⟩,⟨Z1172,(R u121 (R u109 Z2109 109) 121),Z3524,Z1172⟩⟩,⟨⟨Z431,Z1418,Z2646,Z4019⟩,⟨(R u71 Z714 71),Z1563,(R Z2853 u127 127),(R u71 Z714 71)⟩,⟨Z1002,(R u109 Z1886 109),Z3305,Z1002⟩,⟨(R u57 Z1225 57),(R Z2168 u122 122),Z3621,(R u57 Z1225 57)⟩⟩,⟨⟨Z474,(R Z1477 u125 125),Z2736,Z4058⟩,⟨(R u1 Z804 1),Z1635,Z2908,(R u1 Z804 1)⟩,⟨(R u6 Z1065 6),(R u70 Z1938 70),Z3337,(R u6 Z1065 6)⟩,⟨Z1280,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3718,Z1280⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u91 Z1374 91),(R u57 Z2499 57),Z3826⟩,⟨Z618,Z1502,(R u50 Z2770 50),Z4118⟩,⟨Z876,(R u50 Z1699 50),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z876⟩,⟨(R u7 Z1124 7),(R (R (R Z2062 u72 72) u100 100) u112 112),Z3433,(R u7 Z1124 7)⟩⟩,⟨⟨(R u65 Z399 65),(R u91 Z1406 91),(R (R Z2615 u52 52) u59 59),Z3864⟩,⟨Z656,Z1526,(R u63 Z2811 63),Z4162⟩,⟨(R u91 Z939 91),(R (R (R Z1794 u67 67) u100 100) u107 107),Z3198,(R u91 Z939 91)⟩,⟨Z1181,Z2126,Z3566,Z1181⟩⟩,⟨⟨Z440,Z1428,Z2691,Z4028⟩,⟨(R u71 Z726 71),(R u91 Z1572 91),(R Z2858 u127 127),(R u71 Z726 71)⟩,⟨(R Z1027 u5 5),(R u109 Z1895 109),(R (R Z3314 u112 112) u127 127),(R Z1027 u5 5)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z2265,Z3661,(R u121 (R u91 Z1246 91) 121)⟩⟩,⟨⟨(R u91 Z512 91),Z1481,(R Z2751 u125 125),Z4079⟩,⟨(R u65 Z824 65),Z1640,(R u57 Z2926 57),(R u65 Z824 65)⟩,⟨(R u6 Z1074 6),(R u70 Z1946 70),Z3352,(R u6 Z1074 6)⟩,⟨(R Z1293 u58 58),(R (R Z2350 u45 45) u48 48),Z3746,(R Z1293 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1318 u122 122),(R u109 Z2362 109),Z3776⟩,⟨Z568,Z1487,Z2756,Z4087⟩,⟨Z840,(R u65 Z1673 65),(R u121 Z2937 121),Z840⟩,⟨(R u70 Z1091 70),Z1952,Z3378,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15) u39 39),Z1390,(R u121 Z2531 121),Z3833⟩,⟨Z633,Z1512,Z2787,(R (R Z4142 u48 48) u112 112)⟩,⟨Z898,(R u50 Z1710 50),Z3095,Z898⟩,⟨(R u71 Z1148 71),(R u57 Z2074 57),Z3472,(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z411 65),(R u91 Z1411 91),Z2630,Z3875⟩,⟨(R u70 Z670 70),Z1533,Z2833,(R u70 Z670 70)⟩,⟨Z962,(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z962⟩,⟨Z1204,(R Z2142 u58 58),Z3593,Z1204⟩⟩,⟨⟨Z459,(R Z1454 u61 61),Z2700,Z4042⟩,⟨Z777,(R Z1611 u64 64),Z2890,Z777⟩,⟨Z1041,(R u6 Z1915 6),Z3320,Z1041⟩,⟨(R u121 (R u91 Z1257 91) 121),(R u109 Z2309 109),Z3707,(R u121 (R u91 Z1257 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u91 Z1353 91),Z2374,Z3786⟩,⟨Z579,Z1492,Z2761,Z4096⟩,⟨Z856,(R u65 Z1681 65),(R u121 Z2944 121),Z856⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),Z3385,(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1394,(R u50 Z2551 50),Z3854⟩,⟨(R u6 Z642 6),Z1517,(R Z2800 u114 114),Z4153⟩,⟨(R u91 Z926 91),(R (R (R Z1745 u66 66) u100 100) u114 114),(R Z3100 u122 122),(R u91 Z926 91)⟩,⟨(R u71 Z1155 71),(R u121 Z2098 121),Z3501,(R u71 Z1155 71)⟩⟩,⟨⟨Z424,Z1415,Z2643,Z3881⟩,⟨(R u70 Z677 70),(R u63 Z1549 63),Z2839,(R u70 Z677 70)⟩,⟨Z990,Z1879,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z990⟩,⟨(R Z1213 u72 72),(R Z2164 u122 122),Z3616,(R Z1213 u72 72)⟩⟩,⟨⟨(R Z468 u66 66),Z1468,(R Z2725 u61 61),Z4046⟩,⟨Z792,Z1622,Z2897,Z792⟩,⟨(R Z1051 u69 69),(R u6 Z1924 6),Z3331,(R Z1051 u69 69)⟩,⟨Z1269,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3713,Z1269⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u91 Z1371 91),(R u57 (R u50 Z2493 50) 57),Z3803⟩,⟨(R u109 Z610 109),Z1497,(R u50 Z2766 50),Z4100⟩,⟨(R Z866 u2 2),Z1693,(R u121 (R u91 Z3040 91) 121),(R Z866 u2 2)⟩,⟨Z1105,(R u36 Z2023 36),Z3410,Z1105⟩⟩,⟨⟨(R u1 Z386 1),(R u91 Z1403 91),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3861⟩,⟨(R u6 Z650 6),Z1522,Z2806,Z4158⟩,⟨(R u91 Z933 91),(R u43 (R u36 Z1754 36) 43),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u91 Z933 91)⟩,⟨Z1174,Z2117,Z3550,Z1174⟩⟩,⟨⟨Z433,Z1419,Z2678,Z4021⟩,⟨(R u71 Z717 71),(R u91 Z1565 91),(R Z2854 u127 127),(R u71 Z717 71)⟩,⟨Z1003,(R u109 Z1889 109),Z3308,Z1003⟩,⟨(R u57 Z1226 57),(R Z2169 u122 122),Z3627,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R (R Z495 u3 3) u15 15) u27 27),(R Z1478 u125 125),(R Z2747 u125 125),Z4059⟩,⟨(R u1 Z806 1),Z1636,Z2909,(R u1 Z806 1)⟩,⟨(R u6 Z1067 6),(R u70 Z1940 70),Z3339,(R u6 Z1067 6)⟩,⟨Z1283,Z2329,Z3721,Z1283⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1375,(R u57 Z2505 57),Z3827⟩,⟨(R u109 Z619 109),Z1508,(R u50 Z2771 50),Z4119⟩,⟨Z882,(R u50 Z1701 50),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z882⟩,⟨(R u7 Z1126 7),(R (R (R Z2063 u72 72) u100 100) u112 112),Z3443,(R u7 Z1126 7)⟩⟩,⟨⟨(R u65 Z402 65),(R u91 Z1407 91),(R (R Z2616 u52 52) u59 59),Z3866⟩,⟨(R u70 Z661 70),Z1528,(R u63 Z2815 63),Z4163⟩,⟨(R u91 Z942 91),(R (R (R Z1796 u67 67) u100 100) u107 107),Z3199,(R u91 Z942 91)⟩,⟨(R Z1186 u8 8),Z2135,Z3569,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z443 u2 2),Z1430,(R (R Z2694 u100 100) u114 114),Z4034⟩,⟨(R u71 Z729 71),(R Z1584 u127 127),Z2859,(R u71 Z729 71)⟩,⟨Z1032,(R Z1901 u69 69),(R (R Z3315 u112 112) u127 127),Z1032⟩,⟨(R u121 Z1249 121),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3663,(R u121 Z1249 121)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1482,(R Z2752 u125 125),(R (R Z4082 u48 48) u112 112)⟩,⟨(R u65 Z828 65),(R u1 Z1647 1),(R u57 Z2927 57),(R u65 Z828 65)⟩,⟨(R u6 Z1076 6),(R u70 Z1947 70),Z3372,(R u6 Z1076 6)⟩,⟨(R Z1294 u58 58),(R (R Z2351 u45 45) u48 48),Z3749,(R Z1294 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1319 u122 122),(R u109 Z2363 109),Z3778⟩,⟨Z569,Z1488,(R u50 Z2758 50),Z4088⟩,⟨Z845,(R u65 Z1675 65),(R u121 Z2938 121),Z845⟩,⟨(R u70 Z1093 70),(R u71 Z1988 71),Z3380,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1391,(R u121 Z2532 121),Z3835⟩,⟨(R u6 Z635 6),Z1513,Z2788,(R (R Z4143 u48 48) u112 112)⟩,⟨Z902,(R (R (R Z1742 u66 66) u100 100) u114 114),Z3096,Z902⟩,⟨(R u71 Z1150 71),(R u57 (R u43 Z2078 43) 57),Z3488,(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z412 65),Z1412,Z2633,Z3876⟩,⟨(R u70 Z673 70),Z1534,Z2835,(R u70 Z673 70)⟩,⟨(R Z977 u52 52),Z1852,(R (R Z3207 u122 122) u125 125),(R Z977 u52 52)⟩,⟨Z1207,(R (R Z2143 u44 44) u58 58),Z3602,Z1207⟩⟩,⟨⟨Z460,Z1457,Z2713,Z4043⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1612 u64 64),Z2892,(R (R Z787 u72 72) u112 112)⟩,⟨Z1043,(R u6 Z1918 6),Z3321,Z1043⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u109 Z2311 109),Z3708,(R u121 (R u91 Z1258 91) 121)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u91 Z1365 91),(R Z2381 u112 112),Z3787⟩,⟨Z580,Z1493,Z2762,Z4097⟩,⟨(R u50 Z858 50),(R u65 Z1682 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u50 Z858 50)⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),Z3386,(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1395,(R u50 Z2560 50),Z3858⟩,⟨(R u6 Z644 6),Z1518,(R Z2801 u114 114),Z4154⟩,⟨Z928,Z1746,(R Z3101 u122 122),Z928⟩,⟨(R u71 Z1156 71),(R u121 Z2100 121),Z3509,(R u71 Z1156 71)⟩⟩,⟨⟨Z427,Z1416,Z2644,Z4015⟩,⟨(R u70 Z679 70),(R u91 Z1561 91),Z2844,(R u70 Z679 70)⟩,⟨Z992,(R u109 Z1880 109),Z3301,Z992⟩,⟨Z1216,(R Z2166 u122 122),Z3619,Z1216⟩⟩,⟨⟨(R Z469 u66 66),Z1471,(R Z2726 u61 61),Z4049⟩,⟨(R u1 Z798 1),Z1626,Z2900,(R u1 Z798 1)⟩,⟨(R Z1053 u69 69),(R u6 Z1925 6),Z3333,(R Z1053 u69 69)⟩,⟨Z1275,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3715,Z1275⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u91 Z1372 91),(R u57 (R u50 Z2496 50) 57),Z3805⟩,⟨(R u109 Z613 109),Z1499,Z2767,(R (R Z4115 u48 48) u112 112)⟩,⟨Z872,(R u50 (R u36 Z1696 36) 50),Z3052,Z872⟩,⟨(R u7 Z1118 7),(R (R (R Z2035 u8 8) u39 39) u48 48),Z3417,(R u7 Z1118 7)⟩⟩,⟨⟨Z391,(R u91 Z1404 91),(R (R u50 Z2566 50) u58 58),Z3862⟩,⟨(R u6 Z651 6),Z1523,Z2807,Z4159⟩,⟨(R u91 Z935 91),(R u43 Z1760 43),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u91 Z935 91)⟩,⟨Z1176,Z2122,Z3563,Z1176⟩⟩,⟨⟨Z434,Z1420,Z2680,(R (R Z4024 u48 48) u112 112)⟩,⟨(R u71 Z720 71),(R u91 Z1566 91),(R Z2856 u127 127),(R u71 Z720 71)⟩,⟨Z1004,Z1890,(R (R Z3311 u112 112) u127 127),Z1004⟩,⟨(R u57 Z1234 57),(R u47 (R u43 Z2181 43) 47),Z3652,(R u57 Z1234 57)⟩⟩,⟨⟨(R u91 Z503 91),(R Z1479 u125 125),(R Z2748 u125 125),Z4060⟩,⟨(R u1 Z811 1),Z1637,Z2910,(R u1 Z811 1)⟩,⟨(R u6 Z1069 6),(R u70 Z1941 70),Z3341,(R u6 Z1069 6)⟩,⟨(R Z1291 u58 58),Z2346,Z3742,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1386,(R u121 Z2525 121),Z3828⟩,⟨(R u109 Z622 109),Z1509,Z2781,Z4120⟩,⟨(R (R Z894 u66 66) u114 114),(R u36 Z1704 36),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),Z2064,Z3446,(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z403 65),(R u91 Z1408 91),(R (R Z2618 u52 52) u59 59),Z3868⟩,⟨(R u70 Z664 70),Z1529,(R u63 Z2817 63),Z4165⟩,⟨(R Z947 u67 67),(R (R (R u36 Z1820 36) u44 44) u52 52),Z3200,(R Z947 u67 67)⟩,⟨Z1194,(R (R Z2138 u44 44) u58 58),Z3586,Z1194⟩⟩,⟨⟨Z450,(R Z1450 u61 61),(R (R Z2696 u100 100) u114 114),Z4035⟩,⟨(R (R (R Z761 u8 8) u15 15) u48 48),Z1587,(R (R Z2880 u52 52) u64 64),(R (R (R Z761 u8 8) u15 15) u48 48)⟩,⟨Z1035,Z1905,Z3317,Z1035⟩,⟨(R u121 Z1251 121),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3670,(R u121 Z1251 121)⟩⟩,⟨⟨Z527,Z1483,Z2753,Z4084⟩,⟨(R u65 Z830 65),(R u1 Z1653 1),(R u57 Z2928 57),(R u65 Z830 65)⟩,⟨(R u6 Z1077 6),(R u70 Z1949 70),Z3373,(R u6 Z1077 6)⟩,⟨(R Z1295 u58 58),(R (R Z2353 u45 45) u48 48),Z3756,(R Z1295 u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
