import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304359002361) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 11274616839) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13356277955) (lf 6778806339)) (node (node (lf 9961593105864873607174) (lf 3326241) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 14429659287) (lf 3457357) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 138553766936676) (lf 417811) (lf 417811)) (lf 5839167571) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 68725718556701) (lf 132507192074417))) (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 15704342535) (lf 127005338427555) (lf 127005338427555)) (lf 55531042086981) (lf 15772442787)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 7315529805) (lf 13355938164705535475754)) (node (node (lf 101715094462613) (lf 3195229) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337452052) (lf 139654889193596) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 16980353229) (lf 203416228479026))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 589841) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 128108474179749)) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 16107044936) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 62129722712165)) (node (node (lf 1270031589472165906) (lf 3539301) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 104465954029718) (lf 12617996332616565440534) (lf 140203907735783)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 17114587343) (lf 136904768684216))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 16643981329) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453701) (lf 131407277777095)) (node (node (lf 117108257235091) (lf 3162439) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 128657222615126) (lf 3288703017) (lf 3288703017)) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 2214830101) (lf 3162479) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 14564368537) (lf 9372026984762097385646)) (node (node (lf 8338730055520019054755) (lf 15436128358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228358193) (lf 17248805073) (lf 2089087)))) (node (node (node (node (lf 548883) (lf 17249067257) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 589831) (lf 56627600613411) (lf 56627600613411)) (lf 15235342531) (lf 6913024035)) (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 11274879016) (lf 7315234859) (lf 7315234859)) (lf 129206509461699) (lf 136905372803241)) (node (node (lf 7895918115861830975622) (lf 3375445) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 14832853205) (lf 132507057660081))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 55531981545509)) (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 100344827939109294114947140) (lf 131407546245347)) (node (node (lf 119309428007061) (lf 3162463) (lf 119309428007061) (lf 119309428007061)) (lf 12819308723) (lf 120960776315028) (lf 61030076833871)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 1024061) (lf 1826911) (lf 3080313))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 14362001425) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 1044961022799544484)) (node (node (lf 801725406134829203) (lf 3375425) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 68726792478821)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (lf 466969) (lf 122060287959238) (lf 140203907735727)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 122610245099679) (lf 208915598770268))) (node (node (node (lf 1286277) (lf 3424537) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 12101424440460528091144) (lf 127008828350631)) (node (node (lf 954848892909928580) (lf 3375433) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040845519) (lf 139104396091627)) (node (node (lf 6241361941) (lf 3375473) (lf 6241361941) (lf 6241361941)) (lf 33539064487979) (lf 122610379350219) (lf 62129856946225)) (node (node (lf 6778298403) (lf 16107217008) (lf 6778298403) (lf 6778298403)) (lf 4094042145) (lf 17248788689) (lf 210015244501054)))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 14362001415) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734143692867) (lf 15504023779)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 125355600674856) (lf 4094009381) (lf 4094009381)) (lf 1053955576194228418) (lf 1117020816129425576)) (node (node (lf 18143619768329) (lf 3490133) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825623077) (lf 136355146301546) (lf 3825623077) (lf 3825623077)) (lf 46734814781461) (lf 9298240007367613317292)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 121510733455565) (lf 9445818464107210014896))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 17046683655) (lf 26940786647049) (lf 26940786647049)) (lf 954875284410613892) (lf 1603336999258325028)) (node (node (lf 5570207763) (lf 3391797) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 131407411962059)) (node (node (lf 7969822190145161576596) (lf 3342687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819308695) (lf 1761367) (lf 69826438291535)) (node (node (lf 2214846489) (lf 1105925) (lf 2214846489) (lf 2214846489)) (lf 8389107741) (lf 1576329145188204574) (lf 25233924152))) (node (node (node (lf 756683911430455428) (lf 3326223) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393151171) (lf 61029808365639)) (node (node (lf 46731190509587) (lf 3522881) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 122060220711062) (lf 140203773485263)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 12819325103) (lf 140202699579551) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 10201137176) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142137864) (lf 1044962122311188646)) (node (node (lf 47830836387863) (lf 3490121) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 16107913328) (lf 132503030833321) (lf 132503030833321)) (lf 62127843434569) (lf 130307900350669)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 122060556427466) (lf 13577312605488510795824)) (node (node (lf 6778363941) (lf 16912523388) (lf 6778363941) (lf 6778363941)) (lf 1441185969377509408) (lf 999920078052524192) (lf 141304358887647)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 15301640199) (lf 11745435815) (lf 11745435815)) (lf 55531042021443) (lf 15772475619)) (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 6241755211) (lf 61030211084387)) (node (node (lf 10330428896601853558792) (lf 3424599) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3422855189) (lf 138554572243056) (lf 3422855189) (lf 3422855189)) (lf 1531270608053633044) (lf 62129856929871)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 8389107771) (lf 139103053766813) (lf 9445818463007429755056))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 10920724715757726105608) (lf 11274616849) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1026937276964839556) (lf 128108474425541)) (node (node (lf 5570256915) (lf 3522869) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 1785928) (lf 4228243499) (lf 4228243499)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 1540282755446358086) (lf 132507192090855)) (node (node (lf 10805813401) (lf 1187845) (lf 10805813401) (lf 10805813401)) (lf 138551150198956) (lf 14967070879) (lf 136904835801273))) (node (node (node (lf 237573) (lf 3227925) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 963883583311200390) (lf 1612349146650951718)) (node (node (lf 5704458261) (lf 3178821) (lf 5704458261) (lf 5704458261)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 68727060930637)) (node (node (lf 1286173) (lf 3195245) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 16711885015) (lf 9372026984762366017742)) (node (node (lf 12013854883) (lf 1785989) (lf 12013854883) (lf 12013854883)) (lf 140200551866527) (lf 17248805085) (lf 140754468831420))) (node (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 125354526933016) (lf 837765199746654370) (lf 837765199746654370)) (lf 1486246156383641666) (lf 136904835916005)) (node (node (lf 10268893331) (lf 3244363) (lf 10268893331) (lf 10268893331)) (node (lf 1080961228892078224) (lf 126459138850916) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14027448525) (lf 139104396091621)) (node (node (lf 14832378013) (lf 3424627) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 120960977551514) (lf 132507192107241)) (node (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 5033730115) (lf 1153042465383121056) (lf 140754603065534))))) (node (node (node (node (node (lf 548869) (lf 141304359002353) (lf 548869) (lf 548869)) (node (lf 1026915284316102788) (lf 11275395112) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 13624713411) (lf 6778806307)) (node (node (lf 1302673) (lf 3522851) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 138548666662936) (lf 3288703019) (lf 3288703019)) (lf 129206375243971) (lf 136905372803301)) (node (node (lf 10671546515) (lf 3178833) (lf 10671546515) (lf 10671546515)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (lf 5704933443) (lf 139104127590605)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 1567303803253391388) (lf 141303419363505))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 15704580202) (lf 15503515811) (lf 15503515811)) (lf 97926090784102505085681668) (lf 8634112179769926238370)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 13355938164705535279146)) (node (node (lf 101715631349911) (lf 3244381) (lf 101715631349911) (lf 101715631349911)) (lf 1387139474911428628) (lf 121510330671253) (lf 69826572574799)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 16980353181) (lf 1859763))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 1187912) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 10403111059) (lf 3162431) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 16643981384) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 68727060930667)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (lf 104465551376534) (lf 122610110881991) (lf 132507192058063)) (node (node (lf 3422855203) (lf 11274616837) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 17114587295) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 3277079) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 16644186232) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 40136939708425) (lf 128108608413863)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 131955757547606) (lf 62125695672361) (lf 62125695672361)) (lf 16040714443) (lf 110016824881924623630434348)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 136351858360472) (lf 136903762026649) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 4228358177) (lf 17248805025) (lf 69826438225983)))) (node (node (node (node (lf 548899) (lf 17249067249) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 1105992) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 7181459523)) (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 129207314800843) (lf 1117024664621465828)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 138553901154406) (lf 1466515) (lf 1466515)) (lf 1744981) (lf 8855504637150434525356)) (node (node (lf 6375612447) (lf 3473785) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 14832853197) (lf 141303419314385))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 59930162274341)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432139) (lf 131407546245323)) (node (node (lf 119309428072601) (lf 3211615) (lf 119309428072601) (lf 119309428072601)) (lf 12416606375) (lf 118761551593620) (lf 61030076833839)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 8389107757) (lf 69825364418639) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 14362484822) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 1062975421309026468)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 14631469140) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 3506535) (lf 120409073885339) (lf 120409073885339)) (lf 991289) (lf 122060287959190) (lf 140203773485287)) (node (node (lf 3422904355) (lf 589829) (lf 3422904355) (lf 3422904355)) (lf 69823216705583) (lf 140202699612367) (lf 208915598770236))) (node (node (node (lf 1417349) (lf 3473689) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 12101424440460528091144) (lf 131407143297191)) (node (node (lf 954848893111279748) (lf 3408201) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97318524526761) (lf 15302606948) (lf 97318524526761) (lf 97318524526761)) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 6241624093) (lf 3408241) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 122610379350171) (lf 62129856716849)) (node (node (lf 3020234789) (lf 16643981317) (lf 3020234789) (lf 3020234789)) (lf 1441185969646010416) (lf 17248788641) (lf 1720444884026638398)))) (node (node (node (node (lf 1597573) (lf 17249018097) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 14362402902) (lf 96218610196643) (lf 96218610196643)) (lf 55530236715075) (lf 15772459235)) (node (node (lf 1695919) (lf 3375401) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 126455112319016) (lf 7315234853) (lf 7315234853)) (lf 1679437) (lf 1117024664621465768)) (node (node (lf 31337759301641) (lf 3539285) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825623061) (lf 138554169589866) (lf 3825623061) (lf 3825623061)) (lf 51132995510293) (lf 1957999)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 499771) (lf 139103053766869) (lf 8892402629997261095088))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 17046757502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1026932878448541828) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 3424565) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 129207851638955)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416508055) (lf 52232641470535) (lf 69826438291503)) (node (node (lf 2214830105) (lf 1089543) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 14967070935) (lf 141303956185305))) (node (node (node (lf 237585) (lf 3522835) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 1612349146651181126)) (node (node (lf 5704425491) (lf 3547567) (lf 5704425491) (lf 5704425491)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 68727060930661)) (node (node (lf 120409073868947) (lf 3441003) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 14564384981) (lf 140203773485231)) (node (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 12819325087) (lf 9371950412022486253726) (lf 141304224653501))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 47830836371475) (lf 3539273) (lf 47830836371475) (lf 47830836371475)) (node (lf 797232803100295312) (lf 16644784248) (lf 797232803100295312) (lf 797232803100295312)) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 14832345243) (lf 3539313) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 999920078253801626) (lf 13577312605488510795824)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441184869865881632) (lf 1153043565163249824) (lf 141304358887615)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 15301927012) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 15504007363)) (node (node (lf 270353) (lf 3506473) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 7315497035) (lf 61030211084331)) (node (node (lf 10330428900450345598984) (lf 3473751) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825508373) (lf 139654083887216) (lf 3825508373) (lf 3825508373)) (lf 12544200348022960848916) (lf 62129856929839)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 14832804045) (lf 811091))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 10920724719606218145800) (lf 11275477032) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1630279) (lf 130307497681093)) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 15301640264) (lf 7449468971) (lf 7449468971)) (lf 15906480325) (lf 1062978719843958954)) (node (node (lf 32437673631771) (lf 3424613) (lf 32437673631771) (lf 32437673631771)) (lf 104465954128038) (lf 1540282755446358038) (lf 140203907735787)) (node (node (lf 725166411895472272) (lf 1089553) (lf 725166411895472272) (lf 725166411895472272)) (lf 138551150198940) (lf 14967038159) (lf 140754200363224))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 1035941177349128326) (lf 13208364209366475784230)) (node (node (lf 5704491029) (lf 3195205) (lf 5704491029) (lf 5704491029)) (node (lf 3288719401) (lf 14631485526) (lf 3288719401) (lf 3288719401)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 2214830107) (lf 3244397) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 14564384921) (lf 9372026984762366017710)) (node (node (lf 15235080355) (lf 15301640197) (lf 15235080355) (lf 15235080355)) (lf 17114325167) (lf 14967054545) (lf 140754468700348))) (node (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 3293515) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (lf 16174948559) (lf 132507057823949)) (node (node (lf 12684861589) (lf 3473779) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 122060489179290) (lf 132507192107217)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 5570617411) (lf 1859683) (lf 140754602934462))))) (node (node (node (node (node (lf 286727) (lf 17249067261) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 7181492323)) (node (node (lf 1433745) (lf 3178789) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 14429642899) (lf 3211601) (lf 14429642899) (lf 14429642899)) (node (lf 3959840787) (lf 128658296356966) (lf 3959840787) (lf 3959840787)) (lf 5704933395) (lf 139104127590573)) (node (node (lf 2214846491) (lf 3408249) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 1567320846287667228) (lf 141303419347177))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 15503581351) (lf 16107044871) (lf 15503581351) (lf 15503581351)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 14631256122) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 13355929156955920744490)) (node (node (lf 119309428007063) (lf 3277149) (lf 119309428007063) (lf 119309428007063)) (lf 1387141673934684180) (lf 120960776315076) (lf 69826572574767)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 499757) (lf 139103053717709) (lf 1851570))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 14227767313) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 1062977070778040516)) (node (node (lf 12013723795) (lf 3309887) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 16912449608) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 62129722712141)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 122610245099727) (lf 2072701))) (node (node (node (lf 1417361) (lf 3375385) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 16912449553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 44535120437257) (lf 131407143526599)) (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703085) (lf 136353804124246) (lf 7583703085) (lf 7583703085)) (lf 14966972615) (lf 110016824868412175078228012)) (node (node (lf 6241394717) (lf 3309935) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 16711884953) (lf 1974385)) (node (node (lf 2751766563) (lf 15704563818) (lf 2751766563) (lf 2751766563)) (lf 4228325425) (lf 14832836817) (lf 210015244632158)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 14227767303) (lf 56628003266595) (lf 56628003266595)) (lf 1017924579749298371) (lf 7181459491)) (node (node (lf 1695879) (lf 3211559) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 117659019165736) (lf 4094042157) (lf 4094042157)) (lf 129207314768067) (lf 9150666052579048063144)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (lf 51132995625029) (lf 9298240007368015970476)) (node (node (lf 2080595991) (lf 3506553) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 16980353243) (lf 141303419314353))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 125908377182403) (lf 1603340847750594628)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 13758980293) (lf 130307900334283)) (node (node (lf 6789122479188201341064) (lf 3277151) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606359) (lf 120960574849172) (lf 69826438324303)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107741) (lf 69825364418591) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 1785873) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217785703672605851654) (lf 1062977070777794724)) (node (node (lf 1677893651) (lf 3440961) (lf 1677893651) (lf 1677893651)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 6375989323) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 118761685827734) (lf 131407411994831)) (node (node (lf 6644129827) (lf 1089608) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 140202699612319) (lf 208915598639164))) (node (node (node (lf 1679493) (lf 3490073) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 1477220814650114056) (lf 1071984270166999238)) (node (node (lf 1237015) (lf 3424585) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 15436824678) (lf 132503030849709) (lf 132503030849709)) (lf 1712209) (lf 132507057873069)) (node (node (lf 10805813403) (lf 3441009) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 121510733373595) (lf 1657386792662171728)) (node (node (lf 55528357437477) (lf 16644087928) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969646010400) (lf 17248755921) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 1157564759124410608) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 1785863) (lf 11342766243) (lf 11342766243)) (lf 46734412128323) (lf 15369789635)) (node (node (lf 927837191354318982) (lf 3408169) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 5436448843) (lf 1117024664621449384)) (node (node (lf 18143619751945) (lf 3359063) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094058533) (lf 139653681234026) (lf 4094058533) (lf 4094058533)) (lf 1531274456545771588) (lf 62129856929895)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 121510733455517) (lf 9445818464107209818288))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 10200743953) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1026937276495052932) (lf 1603340847750348836)) (node (node (lf 3422740499) (lf 3473717) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 14227767368) (lf 7449485359) (lf 7449485359)) (lf 14832771277) (lf 1071986469458690250)) (node (node (lf 7969822190145161576584) (lf 3228003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259559) (lf 47834326425623) (lf 110620845065368920025317422)) (node (node (lf 10625473221738958618640) (lf 1106053) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021021) (lf 14967070927) (lf 141303956185273))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023044291) (lf 1612349146651181094)) (node (node (lf 1946361877) (lf 3359043) (lf 1946361877) (lf 1946361877)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 62129722662989)) (node (node (lf 837756402579759250) (lf 3457387) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 136903762043093) (lf 140203773452495)) (node (node (lf 12013838499) (lf 14362386518) (lf 12013838499) (lf 12013838499)) (lf 17114325179) (lf 14967087321) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (lf 1486230763086635074) (lf 1071983720075411622)) (node (node (lf 10256524826167014998022) (lf 3162443) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1080961229026328720) (lf 16913219708) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12396576851988690042896) (lf 139104127639757)) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (lf 105016045559987) (lf 122060556427418) (lf 1657386792661942320)) (node (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 1153043565163184288) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 15435874311) (lf 15503532199) (lf 15503532199)) (lf 55530505183301) (lf 15504007331)) (node (node (lf 401425) (lf 3522857) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 5436448837) (lf 59930565173291)) (node (node (lf 10330428900450345582600) (lf 3490135) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4093943829) (lf 138555109113976) (lf 4093943829) (lf 4093943829)) (lf 1531274456545656852) (lf 69826572574823)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 16980353237) (lf 811059))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 10920724719606218129416) (lf 12482723857) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47833655337027) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 15435874376) (lf 4228243495) (lf 4228243495)) (lf 15906611405) (lf 1071985919098699946)) (node (node (lf 32437539397651) (lf 3457381) (lf 32437539397651) (lf 32437539397651)) (lf 104465954128022) (lf 1540278906820018198) (lf 132507192090831)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 138551150084252) (lf 17114587351) (lf 140754200363192))) (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (node (lf 32438747488291) (lf 16107044881) (lf 32438747488291) (lf 32438747488291)) (lf 1035945575395639430) (lf 128108608643271)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 125358687682646) (lf 62125695688745) (lf 62125695688745)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 16711622825) (lf 136903762043033) (lf 8855513644349823500462)) (node (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 17114325151) (lf 17248805081) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3244321) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 128653061865496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 10671562903) (lf 3342667) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 131956697071716) (lf 483379) (lf 483379)) (lf 16174948557) (lf 132507057823917)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 1810525) (lf 141303419363561)) (node (node (lf 774711505958748292) (lf 10200743943) (lf 774711505958748292) (lf 774711505958748292)) (lf 6644359235) (lf 6913040483) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286739) (lf 141304358969585) (lf 286739) (lf 286739)) (node (lf 25841275035683) (lf 12483354682) (lf 25841275035683) (lf 25841275035683)) (lf 13624729795) (lf 6913024067)) (node (node (lf 1695889) (lf 3195173) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 14429708439) (lf 3342673) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 131956831289446) (lf 1532083) (lf 1532083)) (lf 5839151171) (lf 9298240007368016167116)) (node (node (lf 2214846487) (lf 3424633) (lf 2214846487) (lf 2214846487)) (lf 855787295844221098) (lf 1567320846287601692) (lf 132507057856721))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 16107233392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681115943859833552900) (lf 59930162520101)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 13355938164155175485482)) (node (node (lf 101715631349909) (lf 3342685) (lf 101715631349909) (lf 101715631349909)) (lf 1387141674337337364) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 499741) (lf 139103053717661) (lf 2039929))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 14228267092) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 1062977070778040484)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 17046683720) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 62129722712109)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (lf 466985) (lf 122609976533143) (lf 140203907735759)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 140202699612375) (lf 68726792364093))) (node (node (node (lf 1679505) (lf 3408153) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 1477224663142154308) (lf 131407143526567)) (node (node (lf 702645114753925252) (lf 3342663) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7583703081) (lf 138552827412566) (lf 7583703081) (lf 7583703081)) (lf 16040714439) (lf 132507057873125)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 1117012018962530456) (lf 62129856946257)) (node (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 4228259873) (lf 17248788697) (lf 210015244632126)))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 14228185172) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1613893) (lf 106993846205060452603936802)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 14631108648) (lf 7315267629) (lf 7315267629)) (lf 981897982156300482) (lf 1080992019110461608)) (node (node (lf 13745439023113) (lf 3473749) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 131957099724906) (lf 12550824083) (lf 12550824083)) (lf 51132995624981) (lf 9298226494919463764140)) (node (node (lf 4228112411) (lf 3539321) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 14832853149) (lf 9445818464107210014928))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 16912539772) (lf 31339370061863) (lf 31339370061863)) (lf 125908377247941) (lf 1603340847750594596)) (node (node (lf 3422724115) (lf 3375413) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 14832738507) (lf 130307900334251)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308711) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 8389107757) (lf 1576312102153994270) (lf 25233924152))) (node (node (node (lf 684626317392527492) (lf 3293455) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034123428) (lf 1786001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217821735768159698950) (lf 1892455)) (node (node (lf 46730922074131) (lf 3473729) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 7449731147) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 3359083) (lf 120407194820755) (lf 120407194820755)) (lf 8120639529) (lf 999917878962077846) (lf 131407411994799)) (node (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11732696719070832476190) (lf 140202699579599) (lf 1711436585126035516))) (node (node (node (lf 1417373) (lf 3522841) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 1477224663142154248) (lf 1071984270166999206)) (node (node (lf 47830433718291) (lf 3457353) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849705) (lf 15705260138) (lf 132503030849705) (lf 132503030849705)) (lf 62127843434573) (lf 139104127639781)) (node (node (lf 10537361557) (lf 3457393) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 122610245001371) (lf 1657386792662171696)) (node (node (lf 6778331173) (lf 16912449541) (lf 6778331173) (lf 6778331173)) (lf 1441185969645944864) (lf 1153043565163249872) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 1785991) (lf 127004935774371) (lf 127004935774371)) (lf 55530505150531) (lf 15369789603)) (node (node (lf 1187857) (lf 3424553) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 5167996997) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 3408215) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094058517) (lf 136355548954736) (lf 4094058517) (lf 4094058517)) (lf 1531274456545771540) (lf 69826572574827)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (lf 4094124061) (lf 139103053766861) (lf 9445818464106941382832))) (node (node (node (lf 73735) (lf 3211529) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 10201735192) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172895966150788) (lf 130307766132963)) (node (node (lf 5570224147) (lf 3506485) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 14362001480) (lf 3154468903) (lf 3154468903)) (lf 15906513101) (lf 1071986469458690218)) (node (node (lf 7969822190145161560200) (lf 3375461) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259543) (lf 52232641372183) (lf 110621361574202983892762670)) (node (node (lf 10805829785) (lf 139269) (lf 10805829785) (lf 10805829785)) (lf 103916332482716) (lf 17114587355) (lf 141303956054201))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 1612345298024710182)) (node (node (lf 46731190542357) (lf 3391811) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 981871590655615122) (lf 3178861) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 119311441764505) (lf 140203773452463)) (node (node (lf 11476983971) (lf 1785861) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 14967087313) (lf 140754468831452))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 14630977560) (lf 129205167022243) (lf 129205167022243)) (lf 1486246156383649867) (lf 132506789404901)) (node (node (lf 10256777031044682629126) (lf 3195211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080961229026295952) (lf 17047437438) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12396716465226540220432) (lf 139104127639725)) (node (node (lf 12684894365) (lf 3391859) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 999920078253801626) (lf 1657386792527724592)) (node (node (lf 125905424130211) (lf 1187847) (lf 125905424130211) (lf 125905424130211)) (lf 4765294659) (lf 1153043564894748832) (lf 140754603065566)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 15436144742) (lf 11745419427) (lf 11745419427)) (lf 55531042054213) (lf 15772442819)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 12482838586) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 88520954929301) (lf 3178845) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387141674337452068) (lf 139654620758136) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 121510599237781) (lf 62129856897103)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 14832803997) (lf 679987))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 12483436602) (lf 101716168335525) (lf 101716168335525)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 15704342600) (lf 7449468967) (lf 7449468967)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 32437673615379) (lf 3506533) (lf 32437673615379) (lf 32437673615379)) (lf 101167016493206) (lf 1540282755446259734) (lf 132507192090799)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 14967038111) (lf 140754200232120))) (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 16107315312) (lf 58827831861283) (lf 58827831861283)) (lf 1035945575865442438) (lf 128108608643239)) (node (node (lf 86321931657363) (lf 3342661) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703087) (lf 126458199326806) (lf 7583703087) (lf 7583703087)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 16711885013) (lf 9372026984762365821102)) (node (node (lf 15235113123) (lf 15435874309) (lf 15235113123) (lf 15235113123)) (lf 1144019321196232862) (lf 14967054497) (lf 1153060608667254972))) (node (node (node (lf 647215) (lf 3277089) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 131951596797976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 118208171548823) (lf 3391821) (lf 118208171548823) (lf 118208171548823)) (node (lf 417827) (lf 136354743648356) (lf 417827) (lf 417827)) (lf 1080978823360118928) (lf 139104396091597)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 68725718556749) (lf 132507192074449)) (node (node (lf 1026913085091496068) (lf 10201653272) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 97322144410151951708749891) (lf 7181475939) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9c11e4c87977a24da44dc1af0269226644c89eb06ae226a606c2050cb1226e44c89eb181a27cc01480270f5a261441488b112720c8c1938be505f61e741c883a9138e27bc402889a98ff181462ac4450ca5303644c89eb0052009c01287ad130626144c68833105220bc4d188b1127221b408e8323064e2f9417d879d07220f8c1d489c70fce27bc44d881113ce1c7438b87a513be18644f14b958c261e92494c4c718fd21464c88928904f020441388509047213441189af925a16ba44cc349113124f61cf836c91e3250c4d288e8913303b460680f118aa226401480270abe273c627890f122220b4417893d116e0c9c191839107520e4c17d879d13de271c44dc9b9005600a40118b950fb21f6c0b986bf097a01d4319870513b5226644c81af005600a401380250f7e1eec1ae89cb138626bc11e8895113620a441788b1121623c41938471075213b44f785f90afa167428e89ce935f00a401383e905ce0c9c4f388b50cfa1a0c41689df13b624f464e4899804a009c08e886b105a23bc44c802b00521efc1ae89cb13862f142368239047a0b6c22289ae98ab203c409880913de279c4f98c870052009c01283a9064e313445883bf078a0f9c41489c7112a0c1c19e834306ba081462a4c87901e27bc1d48c86996f277c64e89da996b0d143df4cb38f3e1462658c40108b532be1e28c53138d30364e98559181932b61d483ec981b274c0768c0c9957054c1c74ca98df601d244ec8311139329e3738792994b1cc43f248979312225a651cc03126d328641588970479327e60c8bba993b00ac0148bf498e71bfc6394c9b965e22ca64cc445192f1c7464ac5fd0ca5324e2fe8656992317f438e8654991f08743374b81860e2e02646cc751129322e273879699131d543fb4c878052009c012811d064e31f44334c8585a20252641c67d0f75320663e88ca98ff13243f24c7d933222c263dcbe90fc931e62d9854a98ef23ac63ac999127131ce380807498e32634637c93310d931b638e87e698d716f43fd4c698e4e196a633c82b130d21c64c8887098cb261c4c488cc98c72334630c82b130e1eaa62fc7e909aa1f9a439c99310e5315e62b88ae98bb1eb460287e898b714e426987e498b31c8c3f24c579066268c3f44c558466270a629c30706793136014802707520c9c45788b1189a22ca628c89907d620b44674c4f8056009c6244c4d906620a441589a31196266c3f383eb0ed21f2a5cac9b900462e52625c4fb0f2931262808518988f20b444c4c458b8a122c2bd4c438e0a01d2620c5a90fc930fe3a087f8987b261461dc999132d30e660188ae986f15543e04c358aaa1efa619c829128930c62a985bd0a952f665ec823897e32fc444c4c2f8b921542616cbcd063d30ae246857a985316242ba48b9906222e2613c559178d308e611890a984b20cc4d187e6984720a4610c9850f59307e3d78985133222c41914c1d905e244260dc6311833146460bc93d12e2243a60ac911182724cc45b4c119332242a607cb75116930362a585b313ad302e38e8c098f62301e3f38c059306300e4d289a29803194c5ffcbbd13052ff65c287ae97f7261c4c4896c97f3171c2a84bf78886194a5fac5fd0c612fce4778bf192e2262a5cac7db071a1f642d184bd17292fa65f489a297df26c401189b786160c2401049af936e00044d780810422212c5f6c981111d2fae1b588bb906622ea5eccbd911312fa64198be793061eba5f2c2fd17c700a4013832297c311b45ed889a909302045e9884897bf19e43dd4bdd931a11b45edc82f11e12f66416898b0f612f5e37787d897ab112429c84d50ca52f4e40e887302812f4648c8989135123964c088e4979f1d043cb4bcd8f5e2e0e5c188b0978b00ac0128bc4979715645e4c67d178f204c3dd4bc588da13142384bc390ee22964b188a497830bf41cf831e977f22bc5dec9a512852eee20f8630977317f43174bb790122ed62b287be971f12bc5c74bb38aaa152a5d8c3f9092e11d421288f5132223625d7c6490c8e12ec37e8074975b192432384bb08612e762738b9c97571d5c2738094975309dc35e4ba78bfe1b043504ba58e721af25d1c5ff0d921a7a5d0c5ff0d922cdc34f8b9f932a253e4d2894e973b0b5404a4b9b900e1fda5ccc61d00412e5e2588b95853a01d25c9c3d50ffd2e464a189a511252e3e25887d6971b0dec2ba4b8b8c3a1e925c4c6170f492e1e3a388030fed2e1649c8b83933226124a4c97112912cd659a800c97030f541c44b7f863e2df60f1864a96f70c1c1c44b7987b217443ff4b7782a615d25bac82d12792dce29d851716df2dbc48a4b718c321e925b7c83312112db632586450d0e07f25a8c00d03e22d425b5c59700e92da61da8b4096cf1adc35e82a9096201d25b2c84916c7018440e883c96c31c5432a4b5f9032034c5aec81700192d6e30f848d0d752d6630f862100412d5e0698b5581b62d4e0068b5180c2205c4c8883a969f20043fb4b4d860e0e1a5a5c8010ff12d2648a8b4790662d164c187a896870f541c34b418dee1bd403a4b3f89162cf62e5857096771e8c5924b398da62cde1d487ca966b020440d899310912cce424808096631f24597c82b13352cb64ba89a513052cae20284030d692ca610b8670964f04042a64b25843a19c2591c02f017e05bc0aa808300e9) (q (ReplayFast.packedGroup 6 0x15f405180a116e6298c29d8db9122a032c06c8833146e260c6a64b73948e15f42d480ed149614046dd8a3701b22dca6ddc0a30142018c4de80f906be03a409b4d4d9a9a04da6dcc50116e536de65d89829b6b20cc48a853a9b6711145214db181b228da436c6c110da297a6d7c2e70edd327e64f85650abe28dc06c8a469b5b16dc2fa4dab8a0214526d4c41f1485369e38986529b4b02940508da386ba343a6d0ca5f1b3f1c5c3f24d9d8e261f9264fca4314b6034464f881c9b371c4c3fb4d9986ba0cfa436c6c910da20345334c9f8bfe327a28fc0d114b617fc065851f146e15845238d990aba292c5218c9f8a02107c64f4d9994c6296c068851f146e158452385ff1486365e6798bba9b2b0c9c6c9c3910fb9364628085169077018423a88f51075363e05280a1068a343a6c6ccf30c5d362e3d88b850c5d36262808b2d8f422cb43d74d87844619d26c2c58d0fb5360e2ff862e9b0312442bd4d7f90061f5a6becbcd064d35ee69f841f183135e600d801d0c461e9228fc10b0a3d23464d683ed106320c4468451f810e019c03189bd149e03ac073851f003a02fc2488578911f1c9c32940d194b617fc0f180d1105225146758a631af635e44474d7b99d6298c0f7835d147535e605280a1049a095c10286890d02297c5b08a56965f2cbc49d4ceb99d603426bbc4450cad35d605280a1043a09326b9c7270ca935c611583ea9adf10743164d6d882610f42364d6b8a0e2d726b4c6bf1acf20443eb4d5f8a0614145a94d278bfe1b2c210862c81a30344447c1ef147521b605380a50d7e1b0469348198d921f2a068c1e3014a02840688a571032298c340888e9033034452b893903c6296c05280a1103221b444748b18bfe1b04316486d8bfe19fc31686c114bd20660688a57127222c40f18a5b0bfe27dc4dc80a50142025c315821d049a0d141ad8a430f6228dc69f841d0826260c4c3898d03d207c45238833105620bc48a88cd10da154c5258d5f1ac2018441d8819102e003428480cd0a7a359623181189ac306cc06a81169abf27dc4dc809701da03bc0068817103220ec03081b301aa0e9c19083ed05f635561df8342979f0034446881b9326206a5b2cb650101223e10e8250907b029c052806700ca1d045e788218e1e1e4a068ca5b0bfe208452f86c10e2a24e40f1862d107a298c3d48983130e20cc415894312da19543b781bf0516034241eca43083e20762af8a4681a308a448588b113ee26e405280a1012e1ea44c18987106620ac4a1896d0caa194c3b6876f040a0fdc24e8461049a0d14447881d103620f446d800d00c2108c18080d10a0a0c840b58516911f0ac44fb888d041d20864cb81e314b617fc6aa8d610f6e298c3d489831066250c4d181e91abe29ac393822913ee025c32a86531486110c3f287e7057a065c040884b1042223c1074d638d4e1a8424d84749ac3265c2ff80a50142093412b82050f66298c3d489831066250c32a872714d6357e4018a670d922cda6aaca5b1aaa1afc3648a671ab7354c3eb4d598a02292a6abc0d50641312606c8c489aab24e40f18a5b0bfe18b46aa8a630696355a5a3cb471285355e52d85ff03c6290c20f8a471aaa298c3d789831066250c2098d591ab6355c32b4d5d87260fb26adc72714d61cac38981bf045222f445889f71372083c3fc888d077e0f5440e8a3f10360bf41c9836d001a02b41904d598ca6355e22285531495355605280a10d120d7412b4d538b1a293a6a8c34b05fa0e4c18f4bcf814e02944018bce9a9f20ec0304d4d868a1eba69cc5a91a71352e1d48d498696351e63087cc9a8b2cc44c34d438a02350606c85169a7f107c3164d3d883e33cc3164d3b86a21eb269cc571149d34de1df83869a6b30643164d339a5e17d2698ca6b1a5f16dc5274b5d90322d72696c5b3149d34ae22285389a531ea406c8d239a462632693c79914bd34964cf8d23983a145a630cc61133534861d487cc9a3f03641904d1d8c5a2cc449d4d1b8d8634663e48d1799d6265a68ac41f0c5a305c28a496581021cd4427892f12c9344e607862e8fd70f143f548f5932223d21ddc403095a10da1dcc3bb00de0ee2688c7db0fb2169c6394d0f843a0952686c745044219ba685cb8f091d337622b8cdc9a1312f403a85a30e1d341e25c84309a0b156455b4d03897210da680c7450f2d33fe05180a7149615642fb4cfd8c22192267dc34d19f3011c08e4b6b8b322daa67bc5570a9933d61a587ac99e72e143d44cf185de1e5a676c9cf19da313a677c51919db242c675c82919d326143d44ce78fd233964d48ce398ce1ea2477c97111dd338660387a8905b23bc4168cdf93161ea266ec7430cd9336e35f864499b310042924cd78bc604d266ac9e30d92276a669cc11130933461528074999f1c7462a4ccb86be1efa661c6190cd931364f58c4d1986332a666cc110a39332e44c89bf0aca32d2664c205067d331e41989150a71330e62689eb19860d1c4e186870d021a244ed89df13ce327449d882b13362ce440789ee998b32fc3e44cc3868a22644df85650f8132fe6018994984b1c746124c4d93d6313444c89bf176b0d7c5da4caf8e762e6a626c9eb01da32fc4078813101227bc4f389f3189a0efc6574cc1905222c45e04cbf91320d7c4df4cbd97a214e248cc989123132ee4d289149973) (ReplayFast.packedGroup 6 0xc82411c8230101210e030892f10853bb63cd862c9dd71dbc774cce312d93b9e36187ca9dcb32fc70d4ee38bfa2b3240dc81b001923764c088dc9dc3241446dc99311b53b7e3608ad09dbb074c10041d983b2075c1c34edb9bfa1dba4cbc999132e1f2a76cc74b0ffd3b5e38987fe9dab0b2c1c74ed38e4e1f92768c277070d3b3e3618ad09c9b0c3c7264ecd8b8e1ffa4c3c9870ca537ee34387bc928737ec4a149878f3614f2415c82b130d3b2e3b787cb187625aa764c38f070e05c45b34ca98d7e1dda384c6fd19511c1e38380730e1123864c888e09d8f18bc31a860108453b1610e833a9d87088c1a14ec180e201bc3854ebf8b261f6c75ec5750ae20aa40b88b8f00e93aee22287a91b6e14fa75cc5ad0fd13ade3ce8cff0fcd3ad622c84d909ce1e4a759c3d317393ac62d385a500e93abe2d085a300e93ab626285389d5701c403983b69d531eac5ff86569d4f0e645554bad975a3a9601986489a2b17f468a497792ee1e82751c1f70c8d31de63b846c990b010c6424ea18e920f5c3fc4e9f805e00cc2954e9d942e025274dc6830c993a662aa85289d2f07bc7458de49d2b28ac04a4e93834e1542748c3dd0ff53a3e2fe85ff16093a360b88578986711143d08c330ca5211e4c888469d17303c18f4e8988061242643c653190e18b2743c02f02f631ca5ccc7a1173214e2742c02f006614b2741cda914ce20bc72f8a6292c326444b04e81810203d4426896310c536a64a38a4f0b2620bc2be8da914c539fe17e831e9cfb145460b86309b53294c52385011b52334a73dc3d5068539e61ea83b6905f293c2c6882e9cdf201c3dd4e118d921f226a6c6bf0f9120be5278589105d268e1738776933f18b449cc939133225ac6d7490d8bfa3842417ca67128e20cc05380a30afa291c48685f70aca28dc69080d9105e267a48ac3bf0681243640488131486243452b8a6b14be1c744a385010afa111448a89a5132a348248ac9151286268c29e86590fce03b410283bf078a28fc6a0c3070685329e05380a50e72329a486c9471066293c2c68a670b12291c2808e6f0afa39e42f387c11a42266c4c4890d1a82353273cc0a7014617dc2b28a371a8239de48689891ceb266c6904e6d8da639b2739c989121939c61c287a49cdf293c4a3857d0cf219f45298a5f1486354c53386d30b12291c2808e6d883e2cc628a8b31121939ae41489a69cd3385c51f493b931224ea731c5010f92382e4cd8989121a35026f6c2fb0f492d664de89fb020a2d624a3ca4f0b1a251a434c98910d133fe73189aa96e70b9c1f849479496382c5318a4f106615f42c4855919fe291c2a585491bda204c4048105146e297c535843b14ce0ea406c83491a42266c4c488b3128e0c8417d8b730f49399e4cd88ed931223b2705cd531c1539660428065137a27ec72c4e65814e029435f87950f321ce433b8a5b0d92294a731c9490ca5398600e80c31b01397e3d489851332265c7064e5d8d660e3a72dc71d0e2e295c30c8a5a9cb3077c5ac827a936f1e944de89fb136d395e0418063060e395618581549ca71d2c3fb4e518bfa1b4c69f4e4f8e261ada71fc41f0a392dce2fd8b731c7e295a726c0c30711392e329871514b539260f783229c8f14e43298e459292246a721ca570e4e296a6e8c7131ba1390610b866e9c7f1c743294e3d8e261f9a71dc3bf067538e633c866e9c6f389c52b4b7b877e0f145bd4e359b6e1ec2719c3370f4925be4b8896e9c63203c2fb4cd38f52334c28a4c138df2029c052880d0d061e62488c91118260c82717c3c50fcd38b62228c949c571d043a58a5f14b60344714c6c11b05389e38e84451c4b32f43f24e2385fa0c82675ca5b0d8233ac6c1484b90960202710c4450a79300660087a89c3f19dc3224e1d8d0a28ea6c7c3591b1e28ea70dc6c30f91386600e81531b01385e18387a49c2b1b043174e13973e1a82708c6d30c5920ce70288329c1f1afc3234e0d8afa34823e8c3a90fa1382e2be8e099a96299a703c3d50ff138162c48a4e9c071eac3698d449c032ef44ca4dff8eda37f64d18dfb934a25a26fcc7610d6937de65f87cc9beb32fc3f24df39a8a1eaa6f8c399147d37be38e8de09bdb028c050810106be04d26f5c3090f4937a638a86050ca5369e21d8da69bcf0efc3b787130ff133de0808cf69bcb07bc5dc4de383de18c26f0cce50fc92dee5bd8a3e9bbf029c052880d0cfa1e5a6eec947105720ac4d487e49bb719e43b04dd98d7e18b2696c0d9064520ce6968832986730cc4bb4dd7935237564c489469ba707bc18f8c0f1775348e69187ae9ba31c7438b8a5714b6373e30c86b49b9b1eb46e5c985105320a44cb8d209b9301944de81d503f9371600d801d0c452e6648b899912ed242e414890b1a852dbe2808445083e14e45b7851496e727ec4de861b173120ce5238a4b0afa028c05085d516e620cc5318dc50f5a2614414890b1b2236c6065812f1b61371e30887a49b8b028c050834506ae370e09a8a369067176441987be9b7f0e443e648339496291c2d4857d0bb220cc6a6482f905e24446c84833868a140406c8d911212242c4198829122a22541ae8a3b0f7636fc29c4dc183de0c9a6dfcdb314ae19e433e8a4314a6297c6dec04703de32e26ddc1ef17e936e6173823a9a9b0d7c51b4b7381da291c52585010b52))) (q (q (ReplayFast.packedGroup 6 0x3e8e080854a9f43082c1048b349f3f0e4c1904f9d83c635427cdc7a915e53e6632486451f2f0a9c0fe4f958e2e2bc27c9ca991ef22c5a7c8c2e707d53e3e080833c87370e6c7c6c1eb063d3e2e11e823b037e08427c4c949135638ba685c6ef1a163ac43eb4f8785ce1dd2685c7050c261f64152829b0c961adc35d842d09c6342a7c2c8f51a9d331e66389829f07103c0f18cfc9f0320c44d64f7f8c0a3df62228e469ef71a0c3234f7985ce0d1c1f54f77934e1f927bac4e708b13dce30886790cd93dc61a78f4e9edf18443224f6d85ba1dd27b5c62f16661b2c5b14f69879a0f2c5b24f67937a3d965c18cf49ec719f43de4f618ac6332a7afc859107d3a765278e9c9ebb214c7adc8af13793d6617e88d29eaf0d7c3de4f55840a08ea7a9c8d3134d3d46210851498af0f1462b89bc9e9f1eb44c18c031e9b0f143f449bd872626f27a5c2690d713d262e785d100313d1e79a84090a993d1613b8ec89e870d64023823c9e831c2403a842f0c953cfe16782d303c13cf611086749e7709dc77e86b69e733bf435a4f378126138435e89a504f13cd602280410a9935ce3028d729e573cac799cb150d922c0a798cb1516362c34797c7150d3d3cb60d281549e572c547928b029e533a3c364862c9e4f25dc4ac8f258bfe18b2519ca33161e1b2457e4ea580623a92791c61f0f493c760d481089dbb186c336405181420142519c6c30da62bea517c61f0c420082515c52b02fa1492513c1050679288e1cf87ca943f0a5c35b4a1b873e1b4c4fd8a1799361f2a509c04100860d02507c07102a9282e02280430ce9281e35a89a50e21280e35b864b1333074c4cc49ff8c261adc32381dd133127ee0f78bc093f30d7c53c49f1891a12142b484330a4926f617e8347136b07bc18f49b1891a10324d2c6b5053a1af24ccc29903f9264e0f68bb8804327a4010498193aa26024bfc9d112fd25f64f8897c92f727b44bd497993ea25e24bbc9e512ed25d64e6897492e327044b8496393c2258a4acc9dd12b124d64e2893492672724499492f93b224ba04ac9bd012924864de8920923b26ec48e403f805a00fa01ac9b30069231e01188c6932300c476e498985863c72028c02d00a1013e016804e80970264025404981320122026c0990099012e01b804a809300dc024404d806e013204ac9b50129006600c8094802f005c04a4015802a0252010ca2700412606509802092ff283c010497d945e00824bdca2b004125e6519802092ef288c0104975941600824b8c9ff0041258e50f802092b3286c010493594060082499ca07004124be50b8020924327ec010491d93f20082045c08b004102260448020808b011401040438086008201fc03f004100d601a8020918f26c4010408d811a0082020c041004101864638060801b231c0064881918e2202040c92f010123ee49788fa9083258c420482592c62092307c9810c1d207e4c0881e9113260444448619302218242cc98110b120e64c088389203264c4ac48ff9326248247bc99311ed22864c988a0910f264c44348579326215a461c9911185227e4c8889e90bb264442e48839312220a469c99912ed21364cc884c87ff26641ff48bd933222f2429c9a510a521164d28844839f234c0e740bb91a602ea460c8d3118121be469886e91af24cc48e44a992e212a23d0c97f0f4123564be87a0910725e43d0485392ea1e82427c97b0f41183e49a860e89532404254484d91fe12a21ffc8d707fd211646a83fe839f220c0e740bb90a602ea040c84f01012106426808080c32114030483f907e0182412c84100c10036412800c903f207c0064ba98c422ea2643c5fd190d3ad60228eb49af3031c6bc48178052205a754c5fd1d513c0e3098f029ac30d246b04f218e2a31fa634c60518d13ace0228eb29d870c247614d0d8c3a34325d5c04517552e9630c8ba485d3027417441b5813606d206ec02701b907ce01481f281ef00e407b40f5807203d2107c03b041d084601d8210889700f4225444f807a113a226c03d089910960158424976300ac5d844238056108a27ac09f09e9012e012804a8093009402444f7813e13da026c02500993b7614c8edc9e3b029478e4ca78cee329a658c0451961341e0198d069b4b1a046d24d038066340a22cc04508b11176022845c88bf011422f445b808a116a21ac0330869014601f805089ff029c27f40e7805e039a074c02f01d10bce05282f285ef029417b42f9814a0be20ddc0a30375013e01f804e973b01145ce410980820422218c033086103ae01780ea85eb029417a42038062080a113c043044d10de0198436886700cc2194439806610e2100c031040107fe01881fe83fb00c40fe4e89895a3a221ddc03307753c7e34387c0902f17f43038609001a07cc40b899111093c7614b82f49e370c1c7624f1980e60ef278bc48b0ae13c5622b86749bfb37f43f34f1389d2136c3cb4f1188c21db2787c48b0c321d3435a495592e22552780cf010f593c36102843b0ce13c2e4c18c031b3d3c2647a84749e0f0c7c459c98911653c164c2895193322542781c6f10d6a12b43224f01932e261277fc1a507113bf637586ed00e93bee35f876e9df32d043ec4ef784de0e1a77ac1690f99211e42380809de70a7413d4987888a261a213c46f08e20fdc2134ef181aa0ec41904eef82d2) (ReplayFast.packedGroup 6 0x32c2b08528a23b028c05389470be9446e1e591198e4a1f9a621c7031885445e20f88b0a22b400c0f78a50a227106c233510b8c261bbc01880330c9520ce419910aa22300bc01989d10b3a14ba419c0a3014e20cc2fc510f94fe0364569510d8b3a14a2885c0a3014e17da884c59d0fb5441e01e80390a79441630288d2a20713d4819c061120d3f0e17e839d20652d7e5af8d4e9f270d3c6104f7185fa0d1c7b88fc3220628a453083c51f25440e3d5898f220320c487fc3c521f53f0e1a382fd162e289452e83c507261eac4c2898318fa22f4601832106da0dac62f87e703223f0a7b8c3471ee243f61e290fb1f021fa27b8cf71162d3e4e7c9839320ff233446588c9116622f4601839b1cfe0db483f836aa1f70e4c7c850f9937a2baa7c9c3931f2543de22290f58ca61e6c29c508986124222879c3a121e31b6c3e550ef85261f2a876c6d10f9543ae07a853aa1d319e43234c0d88763032873c60904121952872c52521c7100c870c4ad08653b1e46d8b6303da3b1a86fc57521bb421c29650dba0121e9286cc5930a493fde0f18ff6a18b10f486250d7819614b286ac6110d25434e2c98528a11f423c0da5031832240c2823c877114e184c5ad86bb090a43240f1832501a6143c0a0888300fa07360e69046a1a322cc19050cf85fa1fa44d390cd987622f469087cb20e60db436c90cb82be418283fcc5f0fce07940c882bb16661c5c83f50bda17a19b2864c4310c95326e64d8d20a18f0d3468f4cff8e62110c67f8ca4a18b141c29c50c385c61b6c3b750c1813a1dd285fc6790f8142f621d90bb8a0214e285cc35f0f8142de7f08848913703b444d50b5878a3de61c98f78a1670cac3d250b1815a0dca857c5a90ae942b68438574a12342442b850ab8dce1912854c64b214f266435d50a581b63642851c30b0f49428633b86110df2191a84fcb110bfe2bfa84ec4f30d8a1db284dc309213318843d2509786122e2284ac04708d9424e8438578a12306942bc508f908221fa837c04720dd42361128674a11703b408c5089843e0cea661caf919862bea843c16f017e039a777c2fd1ddd212617e832106da0dac06981911091421637787dc9ddf0e747775083894e2d8a840cb3320ff2284131507d88de290283dc39306d941e60f283229f3f0d4469d80d9130a31f47cf50778dde192a6abc2fd073a355a83ac98b12921962839c3a10f960a241b54f6d8e4a3db2838c3cd07962cca837c92909a611ba4c9c6df132541b60718180a0d70dac1b78305028127fe4ff87a4831b1eb457940b3831a02cc0a05069856608ea833c1930312046a832c2fd073e34843e584a717d641840af816906da0c84831c8b3117d41862c188251249417e0b48bcd979a0c8282ec5630f7d416e00b8934a0b3005c4bd50578f5a28a25f5c2fd17d53d7e7af80dca0ab217407a50538a7e14e405b80f4a0a32cbc3e5504f8156142429d504d8c26192a825c727161141262aa856314e9411e34e8262a08b009c01288990231410e3d58a60a0830404099503f88e2290281ec8b718de046281dce7f073640e60f28b52a06f1424059853aa06b10b4292503185fa0e7c420884710ee40c469087cb0afe16046a78beb87360a245f588aea0630bf44cd8995116622ec818836ca067036c192503185fa3f84190902f81a60502816c50501a6145a815c949109d40a62fe8dd298b716ac62d502789a614e265ec5ab197a3292812c6190ce9408e06b811ca0431f6c3ec870516d5407e20f846ca03b180c300881a82b70d1c1c983c505fa22bc45b8c7d1176300c60e88cb06da0dac3f387e907da0fac0c882bb09aa056c17088471666209c43c8d4f10e624c40da81410b5e03642848d910946146280dc5030a0a206a80cc40f0c91405e3098646a02b075c13c50138aba3e8a808c0db01a6353c41f8b5d107208240258238a01f15f42078cd2a01b1404574500b92223642804c309061625e2803c8e7044615442e28fdc91cf088c22b8fdc889b209c42588e710c203d4069844d200b107c28c50038132027411e5001883e14543cd8bba9fff0ad415f82349ffb1eb44c28c111a4614747d784211a9d3fee28280d31a45105628184150a293fe663388be9fef103c3254ff59fd2098a7f9c0d30a313fc609c85749fdf107c31a4fed876e1f6a5e1c1411786098a7f5cafd0e2e2bea7f4c5030c16220a7f3c62104da1ada7f2c5010a753f8e28088829fc30bf41ce8fdf81b60c827eec019002a010a7edc0470475126e350849b0d4d3e5e324864503a23e5a7ecc8731142098c1b88fd7815a05027e7c6110dce3f3a7eac6130de6192a7e9c04708e13f463088fcf8cee191a7b5c5ff0e5e3daa6d0c6ef0df2368452d4fcd83de2f3473f4fcb83de18d27e4c71d1c5d3f1e58c871d16153f0e056815d10930aec4244ebd8fb63af43eb4ebf8b261f6c3eb82a91d0a3afc7e186ef0e0601d40b8817b0af214b47e2c4e11d113f0e2c987db0fae0aa47428ebf1f8605ec03a8b8f0af202fc7964fc38552164c742852d097610cc03a84031d193f0615281fc9f7f1ce43364fbd918226b27ddc40f0a313ee61a7839b85fa0e6a7dbc3230a231e6c28886309f6b15746654fb3981e0c8a7d8c67919f93ebe281850516b93eb606c8a6c9f571b8c030895e9f5315543dd4fa794aa28745b24fa58aae)) (q (ReplayFast.packedGroup 6 0x250c8aa816b051a2d8a4a1c71d0da60af41598c9112861dba8acc321182a145a8abc61b0c3a25da8aac4d122a7065c59951518a0e10f429e514f843a0d74129514d819a0c04190514b87520d24459893b064e0c7c06a80cd0f3a0bfc31786310dba1b7c2098b5296c318145b0463f8c7e190425f5149802e00640204fcd869e3f3289fc7390cdd44062539060a1ff00bc019852ea19f15342728cb0a19b0c8c6078bf4a08f10bc70f49d98b1a293c4ec503f88da2822817c09f013240fa7f4c6f90fad27664ec8eae9c1f02f407349ff81962f32464c8110fb5056e2ce858915e9002617e815b073e001451c89c314022a5c1e289ff1192383c3d48a99205e15942ac87e922361f9c62f8a6d151a2a242d6871701b2020400488a71336265445988bb064a3f0e818836a9c1f0e7c17e89851306319c61d8c031a4243cc3f4857f0b022d8c86648c9938628e454585610abe29b454c8d3b119226124ffca0114720e7c17e8fe91c1e2a6481787e922361f9c62f87130e2e1c7454a8a9313fe266c4ca88b311760dac1b681911f8540be28589c314720e7c17e89a9134e22cc61d88bd1a421f2c879836b06da15fc2c086bf0da61b0c12c8a8f104a210c54890471529383e7f48a0114720e7c17e8e0f219e266c4ca88b31176300c1b5836d22361f9c62f81910e2e3f0e5998873114240c41928fc3205d433e50089c314720e7c17e8d2121e615fc2c08b6319c6433645f89a906da446c62f819116653fd606c8d3b17060c82707cfe9138628e41cf82fd0fd226a44d3891918ce30ec45e8d2121e60db42bf8581151e209443b80b30f560d445368fe51c1d3fa650089c314720e7c17e8fe915323fd446489a722361f9c62f87130e2e1c7454a8a9313fe266c4ca88b311760dac1b681911082020442d88a720622f0419280ad02ba41961a480dca0630704142826293ff18641cf87cb0d7e1b4c548867913fd3fd64e18a39073e433a7f4c9c3147223246744f718e4638962208e249c1f2a342d98fa297d707140f9425d8a0238d429d400582b63dc412e8beb078a0d1c00248c9873e0bf486640059c1e3fa47fa9065000a232487f40059a421604879857f1086229c1cf87cb0d860bf445d8c0320620dac88d800504c53fd68328e0f1fe9419617e913f17c5383e50d839f14a2419452a867921fe23344658611116630ec5e087cb03c6383a832c71d1bfa43027fad0651fd344044d04cb581b20462254c4f309512fae12e8a2513ce29741e28cb50aca157c53f8ad3069a2faa65aca5d13ce289465a834717d70e7c17e8beb1336265445988bb18062f04190839b06d60db43f38c5f03ca034c0c882bb1096020440f88a71fe92fae1cf82fd1a421f2c2bf858117d6210c5b1895d1fd21b844fd88af1176300c1b5836d0fce317c8a0c19105762cca7f4c2fd207a22cc7f4832121fb034c81d503d917e26a48a04cb5868e2b4c1cf82fd207a266c4598cb4a07b29744f39064989b009c0128c4d17c640f44df425da1fa09728a3c6d30eed09761cf82fd144a279c52e83c50fd226a44d38c3b117a34843e5907306da0d1c0af84a71086257441f88b3073e0bf44fd8bc106421b840f280ad103e3fa483040098a020e7c17e8d210f9643cc2c0857f0da61b0c412883f16c621dc599911b1352269c48c8883117a0dac1b6825d028202cc004853d088a183a818c39f05fa22ec601836d2236317c81851458da61db28a0c36b0d361f9a875c50101a643aa663c7ab0a02331a7fcc8c1134132d619080cb22662bc20adc3651ff2056c54d880f196a16a48a08a8ea277146483fcc1d11a932d617e83c507261fa44d488b3196a15942af8a6d1516347e1a48d1e996b203c65a8393078a0bf43f489ad106226a4459880f06420fb406581af1fb22a2c06c8ccb14d93f66407859d0a5e17e42f984db096613fa62bc5011515056e7fc82fd18ae056c5168a6516320f141c9834720fd056e2d482fd06ca203c0ad913b0aca157c2ac91411fb22b2453a914387260d1c87f8c81218d45062c687d70fb63aac15483b702e205dc2bb85f5227b135c27f513b82b6203c2d4836522760d1c89e913f98fa232c87f513d901e43e41e290fb17be23246128aec9fb30bf42d685ab142a29341e28393068e43ec46688cb119222cc45e8c031cfe0c841cd836d22361f9c0f2815d16661c5c7ec415b85fa28944f38a5d072644f42b2855f14fe2b4c0ad90c6a27b203c2d4836515e244ee2c685f30fae1f6c0bb913985520eda89bce990a56166c89ac401086544ce2c48528a00b036480251318b1a276262bcff918ae43f458c4c57a1fa315a887c40709be116287ec34721f943de6ea891921ed315e40782fd06ca0f141c9834718ae1fa457e89a9135a22cc6ea88311cfe0c841f5822b226215942af910ea26327a452f8ccb0f7629fc33c80d9160e2b4c6b98ebf1a162c3a897cc7915d538a60f78e28a25b0d346965081982a14627fcc2fd1ee22a6c51c8a0115322a5c1a583c507262fa43f4911b0fce317c38987170e3a2a54549861921022a4437786b704b20dac7fc87aaa1030e4c17e87ab130a31f445e8d5106d60db40f481f103224202895c5bf0b763f72894c8b1224f328c6cf507fa0fe43ea1b3c3670fcd44965ba884ea24700dc01d8a1903de08e2890c0d919f5430604f90c0a23f) (ReplayFast.packedGroup 6 0x4400789b523ff1eb44bd51fd8026004400791fb8b1224ba820c0130022003c4da897b006600bc820897f0a5a15f48fd8d4b12f947ee0088013001e41048f4c97f006600bc8f451f98026004400789b5238325ec019802f0a5a15f41a587ad130a30ec69091c0a3d747ac4be51df8026004400789b50f5225ea820c0130022003c8ef9040a3ef07bc6c551f5835606941c551f38b822e1a8f8c5c301294106008800f002626d44bd834b05f641047fa8970a0830044007801323de27d44da897b069641048f8855b130147c682080130022003c4da897b005e00b43d68983131e32ec41891f1025a03b47f285a9066e1fea8f8c1af07da0efc2ef87faa083004c008800f136a25ec017802d026603b482089d50f5a0cdc4c187fb197616a47f251ef860e27241e280130022003c4da897b069626ec4d987ad130a260c63e88bd18063f843f387e918be21228f6c1af025947ae019802f0026004400791e9a37e14b28f3c7490e8e02528dec0130022003c8de51e591da11c28d0c6010c062d724dac00f0022004c4da91a112f9478e035802d0062094c12b82c505e942060f7841f17760c8c3cd90809b77004c008800f0cfa1a244b18dbb1269477e1c991b8a39f244428e51c986c21efa5dbc2e7046926d60098011001e25d44da91df13ba2edc814c0130022003c404881313ea008422586d3166e27844cd86811d1745d449a4bb7a39e1efc1d48bb7233e27448ef89dd083e47244da82fb00260044007902900421b4c8f18681126a07bc7458fcaa3c7477c4da91e186ba1a3a8efd1cf136a2edc8cf87a300260044036800f0062432433c86870d061afc4b189350042477c3df80130022003c49a83a905ce476c4fa832918d5477e40489f523bb0ea417391db8e3a3b2a820c02f005a41028e7c559176d26d65db80130022003c4da83450f821574752c34912e126d65db89b5116a22dc5ba8c1d239e3a944e2835d23b315643e04ea58f463a944ee8bb7233e27444e6841f03de18c48ebc79b0a31473e4e689b51166266c45a8b750f463a944ee8bb7233e274420f82fb137626cc00980110046003c06c80d301b627042ae87c106c224d41d48d211f96374c2bf86df239b18043018b52936b1e8c75289dd176e467c4e882fb0026004400791cd01b227042ae87c106c224d41d489b4a39b0bec1d48320976f0bec0098011001e27548d0897d239247344e88bb712e2473c4ee89cd083e0ea48c451cf8022003c00991cd13a22edc4b889d5234225f417d87a3006600c432486790d0e27344b1893523aa473c86351d5888a011c06c8501116a22bc45b88ef19763074637846f1a56145c67d84ed0b5215f40d791d38bea1ecc2f84a17942e0c828e8c99b0f95473e1cf91b8976f0d7c5db51c78d0640a44ee4bb78aca00440078013234225f43df8bb70f82204c4fa8021060e27248e38008a39b157c74f51cb8afe2d4a8e4c345001e004400991a112fa0d244e08bb70aca27d43df87c1102600841a389c5238f1a1c34089dd0896258a8d0c06b00d2203c89891a0a38b07bc173916d119a0faa8e1c41f03de39f28e0c97d237f164c49751bd8b9a24ba8ddc44512e946e61838932a36f195c0788fa0a36b1d248d9c3db0ff146c620f8974a053004c008800f0cfa1a244b18935205227328d7c0db235b10848d5c41916a546a635f86d30c9627728d3c853132946963028e46a34713842bc51a18fb60c1c1db519f8aaa3a7a8cec5530a51360e0f88d82a3371bcc3788074a33301c4037870ea32f14f4722ce450cad465622280470cae23c6478846ea327111c2248b3499a31f643eb864702fe33428c8c3e3022d463e1d983b51d6201d425d87d6a31b3afc2c987db0fae0ecc1da84bb00e946061529180a317052c2bc51898a0203648c3c9110a3146164cd893b0c59460e2668476a30305c41de517f83de2a728bec38905360e3a8bdc76d22f32fec3d55177856e071c130517587520d1c0f7916c933f17fc38b899ea2e731d44b54ec789ea3b1c4825171875a06cc1f9516f893e4182881c7cb0f920eb41d5849f220545b649d88b322d718bc8b4c79d063d27c68998589210e15d44f885789fb316743eb87db05523f6403a84b722cf17bc2fc819f03753f660bb817b1fb14596892862ca2c70ea41a48327229a2d460f48b509f7f14c432b820506760cfc1ee81089e2318647df4943875e1b7c3e548db8c060bfc469444b8da617f438e91630fce112c32989451baa30ec4b687cb07c21dba225c71d22c61f942fe86d3007a3c44268894312da25ac49d8dd518762ee43168c9d19221f243e583f711b6238c225853322c9236e25181bf11b6206c211850522cb0c54441515d807a45724a1c71d22c61f942688f11007a1f9c4a181970bfa1b4c860876d108e240c8b2862d16ea26743e4849f09e94596268849d09e9458e3699161934e456e61d8b369e231c742fe86d322b61f944d489ab127625bc788862ca2b7111421d871d0b52456c8608a4912da24ec6338e51148a1ea4530915f8aaa15228adc71d0da6457c3b7915b193a24dc5ba8c03133a1f9c1f087caa2bf00f438e85fd0da625b44b58969127630ec6018bb90c5a32743e487cb0fce0a4420e816b128645765b19154a2b700f438e85fd0da61db43b784f308c218b449b8b75180626743f387c90f96)))) (q (q (q (ReplayFast.packedGroup 6 0x11147b091970a022742789c011001e004c24a89ed12fa3c4c4fa91e7004248bc8a086870cf224d48ee8962a3cf3c4c4fa800f0022004c4be849513da26d40358069006600c474d8683077a1afc373864919fa2cdc4f285fb12c626744ca872712aa300c71786a10fce48ec4994f13892a27b40358033006249ac4f488070d061ef467e835d244e0f6c1ee82f3012a479c7898b9aa4d7004c0078011092a27b43b2922f0cf2258c935893512fa4504019803124da192c30989e524e31c54937c2e707523b2a936d22f136a18dc3d2522f80d600cc0368031245d49ae1ae868723c549a63e58c3b1195125624a89e10c2214ce4da87a489371c5c7174495892a1e9c01980310c9e14cc24d86bf0d26193224dc0130022003c24a8935069e1eac4c5896f130a30ec299802105ce126c3b7871512ee442c3e5897c8937004c008800f092a24d4299802105ce0d3c1d487ab12fa262c885896f093514ce0098011001e125449a834f006600c4299864b0d7e1be44be922b8f561a6e8ad89848a67004c008800f092a24d41a787b1131e20c44c288bd18fa184c4f285fb0c9e26ec4d980230d36275429989f524560efc1ea83db07ba272404a83931aa20bf41b684c106d631941f581e511a602e40c282af0a0e2cd2299c9831806262c4a489850c2627942fd80130022003c24a8935137626cc01187270fce1f944478d73079214cc26884471f420c04469522b9016489e4da80110ff21fec8f38749035235c611383428d3726140098011001e24d41a78d710e261c9c4fa869b10161fe234dc8bd1876004c008800f077e0f541ed83dd139202541c982fd0b9e0dac5c3869b166e25f26b8c98b1292004c008800f126a1e9c4da8655040a35c419d834302020d8a6b8c98f1062260c601898518fa0efc3f389f507aa27241c98d711aa13c2689887d68937279438a876e892b0d2c009800f0022489c4b187ad130a262c4c18951129212541c883a9074a0e9c1c9897d221627943028f0900421c5424d86549e131be4915449b8026003c008896313ca18144998c031376008c329926b24d2002c0e3849b0d4e353c2658f08a4d308a4934888d041d49ae4da806b00220ab415e827b0fce2d0c4fa52699376008c4508b6322ee126a24ac7ad131e20c44c58949130a31f4009800f0022489c4b182290c4a26cc01980230062125435f864b245617ec309802113ca273436387150ca6195421f92671aae083c4468887103607cc180831e9aaf0af46ab5267839206fc18f4d5785620faa24ac7ad131625244b7898512a231f4009800f0022489c4b18229137600b4011803124ce0084780897d2216279438a860522f61dbc34f86a10caa0b6416f82e5038e0814107824d17da12541ad88a3107e25c46ab9176a44f00cc0189226a0ef184c83b526780260044007922b0df23c044be44c5898a13da932c41f23ae34fa8a0c0130022003c36186d3228225dc30989dca3e317048f84f8d874a3e32931c3d7070d49861d2831f05170a2c1f540bb81a602ea92fc275071d497644481f2a4b7134432948299052232a92cc27507ae0e3a92bc3a907d5495613d838ca07307ac81c4fdf874e3f7a929c80b0fed31963d68c6507d949462d584410a71493e38b87e6a49b20944928586a4971a043e05249a2a2206a923c033005e154c2935207a40e1fa2922c3a91fe9490e2c4852ca483326c190491181b224446a1523f8afa1f3291ec72d108d48ee12c8d368097236441a804b01b2108a91cc6dd1f9648de25187c8a1e30ebc8785235883a127c23352338f5a48c66db853ca45f1934386922d8c261922915c03300621a143265229806600bc85b52278cf633f2912c0130022003c2ac856513aa25c44e69223883e4622888c0130022003c4bf855f222148862bf87c8a43f2124830521d856e211a90dc4cf07f30fe423a51ef8b9a15c25a2c85316893fb62b8892e9d3f0d447fa49b5936a0c1c035806924363fb48f789d1060e27244da88051d3d486e89889b4a4331c8c2d587ec82c70fc40b183eaa42f20143fb521588ca1472909c49d093e36aa908d20f07da05940b08d90a41f05ac0b38d90a3730de413c49b580260044007897d136a46e27b8c5ab1ee1477e2db87fa936b26d48ef8985241b30ec5115201873e3c028fdcd170f9547be0098011001e00cc01791fb0a5946a65b18195166526d60098011001e26d401087a3228300cc01891a8a08307c41d2831e936b003c0088013237226d44e892011d3f27d41c991ee936b004c008800f23d64104019802f0026004400789b512fe3a7c2f3852c936b48348ef898f1062260c6018985117a30ec4da920113ea004c008800f05f646e44dd89b300460f141cc8e2f1a4241cc62f836d06d60fb40b2857f16c64502906d1df1306300c90089f50026004400787e924170f148dc49b58026004400789b524130d2c4bd520584ea1ada900c80b208147e62be8dcca37b003c0088013125d42de2c9852ca08341048de90b7240a27d285bd0412402260c6018985117a31f41a289bb13660c1c4e491f907260f1471789d10fd2317c85b520798be208a900d041068a48028ded041068a004c008800f136a25ec3d580130022003c8de89f50e26260c6018e2f237146f682087490e8e02548de83290ff5481619487f8a407144c19152018026) (ReplayFast.packedGroup 6 0x4400789350bfa00b40178e3113a226d41af897b0f5247dc0f78985131631d463e91bb188e2fd45dd804aa37b0b840f68234936b004c007801112e226d44ea8935005e00cc4ee80d9237623ac4ba8e85888a107c84a4e318b123a124dac02d005e46f42d980690026003c0088971126a0d8c8cf855913a2152c06c80ed2376219c71881188097129420c804b012a26d28e3c45b0aa146ee01989dd03de31d463e8de517ea0c9c1918295074e45028b1c39305fa3a5a8a0c03313ba26ec01184a52053106404a8d4ea0230ec406a83269f7f16ac6524dbd88960082664c1ef21021e745dd49c98e4e1f9a346c4130c0218c204ac9b300460c0417f8b5c805b00b44e6403185b20faa016c0950026004400789c912f640a44e8802f006627740168031083e1ec44c2898f18ea304463e88310d1a2714129821d04ae258c16c85fd1a7e2eec0f481f11b76036418e89c123da49aa4fac0ed1991105649484f6812b00bc0098011001e27244bd87b1131623bc4c28c7d182231d401989dd205227444d98023012a27a44fa89c50cfe27344b1841f0bfa18b45dd829303d236ec06980d901b636f425084a7082a11c45ae8e8b906a01226dec9bb1366008c5b18d4f106e2d74024843f08d936ee63e8c11137626cc01185190a3a1e7c7d784a71fbe353a4fac0130022003c3468974809700cc4ee8419084207bc4dd89b3004603640259011051e08f24dac03313ba07bc4dd89b300460c8c7c680d920211a3601989dd03de26ec4d98023083e2eec8008fcb0f361e743018601094e14647ef8f8d16bd025601780130022003c4e4897b0f62260c65d898b188e261463e8c750066277481489d1136a1d944fa89350d1a07bc1738e29137a08d44bb8933040a186419d83d307a202543a6922693eb1d944e480330d1626d4035802d006245024e4c03313ba40a44e8802f136a004c008800f139225f440787bf0f7a15942ac8971139a275406c841f0a021464484890f177a2dd46238dbb004236f44e2922f12c617f42228fbf192e27d24e4c011001e004c81489d1005e27244fa916310263a2c0105163802600440078975005e40a44e889c913ea00440078013075200cc4ee89bb1366008c20f87bf244a15942ac879f12e2275406c85191212243c4898e73197623bc45c899b24a2348459c89430afe16040309163120e10f427b84669d1700cc4ee80130022003c22586d3167227844cd8a1ba45e3a2a4e4c011001e004c1d4803313ba20248dd89c905fa48943e191c70042286c59c89c5133648bc49d89631ca225d28ddc9b507aa1fe419d87fb05a647c2888ce771b5540a68dd91e30022003c009850b00662774888855f12fa40a43e04ea581da3a928f1c55f0f7d47062af88090f7d46ee009800f0022470287fc3c916c93a961df833c93db200c3fd41338f6200be0098011001e04cc4bf9209068a004c008800f1d4a00bc0168f610ac604dc2f590fe8267004c008800f1d4a478c48b834b13da46ec1a2802f005a0d1c4e2813324e546ee008800f00260d144da833d01da04044ea8347138a48bc8dd8962a4e701ac0168031049a094c3448494a4d700cc4ee85fd136a0cf419d80ed020208144ea8501088a465a099c3390aca04ca8f1c011001e004c8f183471269478e1a589ed068a49ac8f1834524d946ee28080130022003c8dd853ca4db204c3de526b80662774009800f002248bc4b185fd182231d43448021139a394420f8bbb12fa18b435f831b0a3a15f491dc80f0fad48be0168031229f1a048a751ed805e00b41df833923da0fba913c9b5067e19d4076843b08ae27548f3c5010a79450610e8ec5092a0932885c5711e2713a435a4f098ea2172c3ff4973864e0bfc11481f292d306240c587e8892b0b1c17a406d8ffe1df43fd40698202156c63c4033806600c424a89ed1e2601a44f486f91d3501a6009800f002212544f6806d12c63c4c88589e5006600c43b2871500d2193435f897323c625a24b9c031006601a432686bf1e26442c4f28013001e004424a89ed00da258c38a835d12d324d417389690edd01a624a89ed00da3c4c88589e50026003c00889630e2a1a1c49a80690f6a0b9c4b4876f0d7e3c22034c011092a27b403680690d0e44c40078f13136a0cfc0d3880f0f7e15642b2810892d300440078013092a27b41a3806d00d20efc789910b13ca258c38a896912e6300c41890fb12660f543f389f4a2630b44113406d806600c47d840698eca3c4c88589e5092a27b401980130022003c01889630e2a01a432686bf00da44c41ae91e2a2630814009800f0022258c38a8935044e0b9c169876f12da37546b98b4b13e901b6008800f002626d419d8343068a0d7c1ae80ed12e224d4173876f12da21a40098011001e01b4718c04712e901b608c80d9222101a6789910b13ca004c007801112c61c543b2849513da26d40368687126a273417383472282089c19d83430f720d7c3da8971008e01a404881a9033613fc71840698026003c008897101da01a408481bb233e274406c811910d625bc3ba84ed226145064e68765136a01a40368093011e13fc8a0833b0f720d7c3da81bb226344c42fc5141811e00440078013068e0b9c302820505a6203c8a0835f12e2011c11d8893177a35cc3fc89f4a28326d419e80ed001e1efc2ac89d50212)) (q (ReplayFast.packedGroup 6 0x1ccc32c9283857a1f9a5bdca5316f620ca940c5711d393966318879d06452dee5bd87a89caf101c35a4b7b931625242988b7b14ce204452f8db3192d2dee4c18c03130a30ec3f080a70146020c0328063010e1f141d48b371a4220641de86bf0afa296c2f885a90ba61f943f48713077e0f145bd8a3f1cae15bc1c381531cb21ad293fc891041d1bc6378842b0d6a139c2064d1383de344c4de527d8d120d743de527b8d821a7a870cb2b21c144c619f9131067949e613b86baa4ef209c4b3527584ea0e1c16a86b6a2330acc88c43a38f921f3436c83a31a9d46de5de8cbb21ea14e429f87310f36141c28491b6a1eb2ef465d90f4a4e70a4c18c80611a9e234c4af8627038a1b843058b5ca4d71044289832706420a4c0e1830116a5491e2aa8524a45f12f40bf8074a4531d0c2dd84ea9d5f48942d18eaf18e6489e1d987d8a44b1f6c3eb83b518e5482e49d88b322d218c2904c67f0437086c33751ff8dba35ba8fec589233947c63f38c5f12d20ad459951ed805600a431a51eb937e28d442151e980c2257c37051e38c4e45a28dfc7ab170a22c28d1d1a30ae946ee51b8017003200544b84e7980ca018c73c51b18af23a726d6c8051b5946361728b64801f003c8c6518f801e463a895c00f2255452600791489887003c621519b801e466a77cc00f1df133460078cd09fb3003c7ec4ebd801e3af2810c00f2041239e00788e69fbb003c7ee5007801e401a7a0c00f1e81342e0078d0a9e77003c79d4f45801e3d12045c00f01153ce60078f388113003c0444041801e0102509c00f14250236007808c8087003c0214f35801e3cd2022c00f0089282e0078a0a9e8f003c7a34eb1801e3ac2384c00f0e113abe0078eae9d93003c7644efd801e3bf2688c00f1a2134260078d0898e7003c6394b6b801e2daa5cbc00f172d2ebe0078bae96db003c5b64075801e01d25b3c00f16cd2d060078b4096d3003c5b451539d3a36b605380a31b593fb60bf817307152d1e5a38f20993746fc8a987db23623fb464d8561233e46e6296817b01cd454e8d88fed12b217748a951b19fda46fc64d8525233f12ec2194fed801e46fc64d808d0dde1c0c248919f23723fb28cfd19f0abe25ea8cfd19f236246e6007808d19361bbc38184911242310c8df80891e6a14a40b7817b0af21f6c40285d2a363003c4ba91bf19361be401086ef12ee1e8c02180450f52262c4a491b10a5a18f433889631e4246744c051b1801e46fc64d919f1242310c0bd85dd0fb5467e00791bf19361c0c04686ef09223fb28a9c00f237e326c04689210c4a24bc2ba8571096212445a0816f228310cc2964dbb801e36ea64dd1bf193624ba840c4ad091d40a614d91b89937003c3eb87dd13ca00843d18089193616a44e2880f0bba25e44bd913313aa482c8148c390fd940a61c882fb1ffb032c1a583209b77155479a4c9b8aea2e345a8c17102a9286e389867493d309fc15549e58b3a359a4f0c29904f1275600789d493bb131c8a949d58e261c745058962939b16b41e487ec938b20143eb49c1884210645a849bb8a7a134429d49b384163ffc32a451181e214ec0c5811683cf06bc2fa404b83da079c5a94033801e010c02082fb05fa39ec499402f83d20bfc191402d8a02008e06c89d080271e7c6e9401199362f02007c03313ba004c008800f005e00b401189c106be0d6c4bd893503de1ec44c2804b13ca17fc8fb86c90d9a25f48f48c750066277431889b30a22036c8a088d2809b18643a792048097012c02689e08a671d2c3fc413390061fe2026c6190a65008e00780130022008c4bf810b009a47aa04ac1a10211013602589e1005a013404a899b166d0256016804b13c2013401780130022003c63391ff006627740098011001e286a026c03313ba004c008800f0d7e1b4c36489e912ee1ce430c804d00d719fc647404d8c321ce4035801306c6467c33e8f110cde08941798eb48047036401989dd005e004c008800f004638c463e8985012a24d44e689d112e9008e06c803313ba00bc4dd8023009a07bc4e2890f12262dd445c8323064e1e741d38133006618c44ee49c5805e036402689cd138a14624e8c41f183233224e6c03313ba07bc3cf8323116a2dd484089cc938b00cc4ee80130022003c8d849b3806627744dd8023182231f419183270f3e0e9c28c8133884240a2026c02f138a02544c2898d18de013204ac0130022003c016835d026625ea026c0d9006627740098011001e304463e804d064607a48d88c1118ea00cc4ee85191b763bb2025c02d005e00cc4ee80130022003c025822906ba0d6c4bd89710f5226144c68c1118fa31bc4ea89d101b238c40268323001e004c008802d00960d744bd835b12e227544e8803313ba00bc11487a9130a30444c68c6f18fa0364718804d1fbe491463a85fd137626cc01181e91ffa02546dd862c812b00cc4ee89bb00461084926404d81b200cc4ee89bb00461e7c28c8421083e106404a88351a9e01340d9811c9c630e940f8832693ab00cc4ee80130022003c016804b06ba25ec3d489831976262c4a4898518fa0d6c4b882290bfa00bc4dd89b3004647f492389d5139a11147548653057e24bc914897d07524534933820f111a224440d850722a22f546958195010126d610280ed0685012e0098011001e24bc01989dd0026) (ReplayFast.packedGroup 6 0x15e26d9c43b1b66292c7b6c1050a9938764198e1d1d07204c52f4e1d8c2e18544908067010e184c2488a5b106620bc05380a3010a020c70e8a670d8617c440485a914d6367c4d38c3b0f960e6474e8a3f1c93054c2bc4e1d901e20ca6e1c7151b5b1b0c9374d8f9bae1f9a66cc40508652dee5ba899d166d2dce2af82dd148e290c2808445083e14e43168c75122d20ae202919e8c1f36b474e443d905e454a16eca4b0b7a4472103c7130e961dbc3618a5a81e70294050821d06b60952025cb7b14ae290c41580ed009610f433d8a3b1b1e1ec44c688d701e60b7486240f3809620ac0768b7b14ae10f433d8a3b1b1e1ec44c1898b11de311c33b8a5f148627dc05180a1012e26e407980cb015604bc51b80f1008e0b7429a860f17da207c10380d501b2211c7c58a4705c638142978d4f081e13cc7e9460f94862dec52b804b087a19dc52f882b01da19ec51d8d8f0f62260c07982dd0a6a028405180cb025e28dc02380f10156262c62389f7012e212c1038b7285bb012c5bd8a57087a19dc3f080850106021c3d392851d3a20cc2c6881481e7012c41580ed16f6295c21e867b1476363c3d88983130a304466c804b105603b45bd8a57087a19ec51d8d8f0f62261463e867714be18944fb89b91806367c0798db5103e183c28480b510a503ce5bd8a57009610f433b8a5f0a6a300c41580ed0cf628ec6c787b1130a31f40798db516e5081e16e8207047536d617f907881e727dc04b80f3109636c639283c70fd92dce41580ed16f6295c025843d0cf628ec6c789f71372206c42f8b729b1f028c0508dc296e7290c5bd8a57009610f433b8a5f0a6a300c33d8a3b105627dc04b87b11316263c623883116e603c4023884b0e4a0b743f682bd04752dce07a8193030e2dca66cd2850afa38146c88a468a6b300c62c443d905610f429a85070a121e7c3cd8b7b14ae012c52987a91306300c7419285130a31d45218c11131623bc65d8cd9148e1fa43f282c1032631f46c784c90e46119c52f840f0cfe149c51d80cb1c91363e4fb809713722ccc425881b10c207a4829863106a2103c0178a4f8196149a21ecb7b14ae294c3d4898318063a0c9428985149e290c4158cbb0fd21f941608713032631f44fb80971372494429c884b087610f433a821d11b628ec40f834f03de02ac180832299b303b420f8db0949f20ac0768a4316f6295c03386110c36294c74184330a4a1ea45238985083e30446d8404b905603b45218b7b14ae029c05280671b1e1eb44c2898318ea300c02585fb0c32184430d8a5b14a63a0c21992850a4a1f946cf8a470e26297c7b68d3e8097290c5bd8a57105603b46c787ad1306300c65d898b11de311c4c28c110a62021c5278a531d064a140258a470fca1c4c3368cd908b1012e07689f70146028404b89b90a02107c29c85150a3210ec21e80cb02d2413c0978a37021e11c424f8671040a087451d804b0471293e5bd8a57105603b46c787ad1306300c65d8a4f250a1f943898db5217a291a6dad0350a62021c22c866c949f36d45338b7b14ae20ac0768d8f0f5a260c6018985187630444fb80a7014a025c4dc857d0f921f3435f8295149e1fa43f281930e260b043c98a5f0e46381436c8b33148e483c5b14a4f9b6a299c5bd8a57105603b46c787ad1306261461d857d0f921afc5278cbb0a6e16245238e1d081e19126dacb7b14ae20ac0768d8f0f5a260c60180850106021c6da86ef0df2296c52f8d9f250a163474e4db596f6295c41580ed1b1e1eb44c28c7d18221914323840f03c636c45238db50196148c6ca4db1814602842808db10a3136d68698a4e9b1f028c0508d8e905720ac5238db516f61ea42808a57010a020c04389851306304461d8cbb0a764a1474e857d1d06163428a861114ce4a1e2078cdb0f9120ae702882a9edb1afc3c9482b9b6a2dec52b9285169214ec29f879b08761ea441587131eda08743368a3b0c224a1a7b6c7130ce536d66da8f6d148e38142924f6d96f6295c944867714be19ec51d8a4313ee025c04280831372021c28087a9130a262c4c18c11187625bc65d853b0a7a26ec2d692851d3a15f42c68cd314ce106c23087cd0f920a549078b631eda2cca6dac40f25164a345238cd30f5215f44c192851b694a369458e05250a2d2429d528b810a020c0438501148e3a74945858925094a2e5bd8a570f522634637898318064a242808a47085a020c04280871d3a18f433b8a5f0cf61844521882b1b3e1c4c52d86b7226628ec065928b146e0d640238118a5170384004892104ee28fa944cb7b14ae019c5298e83250a1ea4415898513061c4c63a8cbb0a763f943cd8a47250e28ec33f8a5f0e2e296c292840f0866376459552878f523a0c4c28c75250e1492724c34f1c914a1e529840f1bc5370e1a283591b854a1605380a30b5217c270ec50116f6295c05380a3014214e429e85a901da17c42be8515182226143d68d8f868a04d46c78a3696f74a143d4898b130625245bd8a431976300c4fb80a7014a025c4dc84451a5614fc87a879b0a12141c389871d0e4e1cc43f4865714be296c0c986e71f4238743c952858f52260c5de8c03010602140438e9d014616a405385f10b12291c280858d14ce15f42d585ad13ee025c4dc87a919a626146088c3b1b66145c3e487cd02ce129414a8b631666))) (q (q (ReplayFast.packedGroup 6 0x34fc35f87d7138a204464f4e1586a23fd4659c0d919652d662d48e1505ba294c3548a630c9e147c52385fb010e1ea44c28c7514862eec5ac8ef58812116a5acc5510a922d640684e5b8ed20fba70ac2dd14a61aa4531851f148e17ec4fb80971372292c28087a9130a262c4c18c75182223bc4a48cbb17aa290c5dd8d3f083e111469582931b56146432986570a7a48d40b482bf2351377e14783ea9ab320143ed4d398d7e1da43ee839107d5147e16e806719b2147a121c34304860cf2356c7a9170a18c228fc083010a021c74e81cf14ce0b746d4852d14a6149428f86210c3e248405f85750af21ab42ee87d6993f42f452f42dd993e26a40e78a670c22184c69c8d5914be377c52586110c2e1854490861314b6073c533808705ba20145358d9f0b5204148e342dda23a0b749444ddf8c22073c53386131a72356452f86a914c6295c52d87a9131625246ef4d59814e029404280870df21e4c3cc88030ec534e664f89a90d52298c3088a570c26296c0e78a670bf6029c05286370f52262c4a48d5914be290c69c8947088a194c447871314d6200c3ca4d3980ce021c30986150922073c5338d7f14d634e470a87e49ab31aa4531861114ae1ea44c589490c26296c6ac89471bbf3c845214d598bf6184452b86a914c61ea44c589490c26296c38a8653087618dc30b86151242073c53387d71486111452581050a9a17742a841cf8d52298c3d489851876073a4d9c1530719073e70681ce8d5f1b2431741cf8d5e028c05385f10d5e0214041808700ce073c309861509224a020e7c6af0d52298c0428083010e294c6ac86190c42187c49087a90152261461d8c7d039e0d146ef8a471cb626cc5258ef5146e036474e8b77147e0bf41cf83209deb03ec8e34e5b8afe1b743e449b38d52298c3d48985182231f461d89431cb6036c28089f7012e26e477a89c113653bd606d8c750bf627dc04b89b90c5a18c436992729cb714044fb8097137200bc6c885190b0215fc8d54e1d825203aa6efc087010a020c6ac86211c3a187c49086af1bbd38760338cd893671aa453187a9130a31d42fd8bbb1485073e52986a914c6186452b87a913162524623898518fa31d44c7861f0c42248405486970d5e1e8c2fd808500ca080470e86dd0dbe396c51d8227069e27ec0f786311366103c13281cf0832291c29680bd067d073e4dc8097107e27dc0e78209103d099663e8c3b07623bd419341cf93ee025c4dc883f1a9e207c44f82ff04ca073a72dca57124217ec05280a1010e09341028a4308b6195c2228a4b1c8704142a84e1d8d52298c30c8a570f52262c4a48985187631d430f8621124202a435785fb13ee02940508097010a020c4dc80870f9236343168de503e207a420784a314760934102865707ee2d746a78581148e377e74e852d017e15d26acca530d52298c2fd8e1c8d5f1aa453185fb1a5e35646ef8a530d5e186470eca5b01a21b246c646af8d52298c6978a6b1ab2377c52985a9014e029452b844b0f52297c4c2898318ea30ec60187e50fd23294389872714b61abc6f1c5dd0f291abe1df87a30bf627dc04b89b90d7e1abc3e487cb0c5a18bc1c8816b0522128c1c38f69147d377e3548a6314d616a470a8de09ab3356452f8a430d52298c6978a6b0096292c2d485fb010e377c4c2898318ea300c3f287131bc614945238e1514a634fc3648a5b0c323db270ac6110c26390a6f1c0a7014a019c66c86390c761e4a6efc6a91b671ea45314d598d52298c6978a6b0b52339472d4d1d8b663a7264fc6a919c6298a598c6d31a3921b63d4898518ea378a354c6a9148520863618b30903b021404185a925011aa63548a530c22295c3098a5b103a297c38a8067010e18542488db3105e17ec04280830abe291c43685dd250120763548a530c26184441780a7014a021404180870d06204c3cb91530ec51aa66d9855f148e290c40e8a5f0d521a2451d8db30f66107c4108a570bf6029c0528c9f0f2a1afc316893f17b615642b28a4b1d0a28da64fc6a91b661ecc4108a570bf61c4c436c82f014e028c2ac85f5149616a441ec5011ef91aa640e8a5f1b66029c052883d1496327c43686a910261e62436c0a7014a204c3cb483d8ab236ca410c81d14be18946d9882f0bf6021c03386190c3619f452d80d1107a2084248886d14d61c4c3178937180634e43f24821814e029403280671bbe208240ecdb30bf6356470a86191039385652d80d11c29207652b8d590c4a36cc0338a4319b238748d88a671ca220728d8c82f20f21f5a70ecdb3105e17ec0428083010e1afc356862d083e291c2b1852d210e46c26acca431b6635642b28a369ab3019c4178db30c4a356470e8a47083e24fc60e80d90a3214042ac8a4a9c3b33642964d59927e30746d9855f00c6290c0658a4701d6107c2ae8d590a3136ce41780671b66291c29284051c3a10ca741cb75133a2ce26d9c8331b663a0a7b6c6210c3e248422d8f6c9b6720cc70e8a531b66290c2fd841f0c5a24dc601882f014e028c2f88809251316a485ece5b14d541e6407880914ce112c5354e5b9cb61f926d9ce1d14a620cc41780850106021c36986c114ce296c40086190c42187c5358a571242396c6d98c97129226ac7178a3f20f216a45bb8e9ca0f3188430f89210f46021404180870fda0efc74e81531cba) (ReplayFast.packedGroup 6 0x310665d8c0318b5304e4fb8097078e0f245994be786ae4912307ca3701a2299c3078a5f1026298c6e58d3a96b327dc04b8fbf16661aa61e387330fcd183e51b860f0d5229ac40489219a76298a354ca430c1e020c04280871d3a0b742808a3701a2299c28581cf0f5239b45318a53105e1aa428888f91cc5242e0238353197123e60e780670d7e1b0c52d8645086212342b88dd118811aa641787b30cf24a1471b460f85ba28dc485898485bb029c05180850106021c525894705ba298c2ac8b588a2326a44d38e7318764a1c28a44a9881e336a226cd1d1d390b765218a3705ba034453387ad130a31f461d8c1113ee025c4dc83a91c2a348459b841b0b0249aa1b7c6bf01a23c0453342dd86a228da11fc3ab07d503d626384d50ed903460428083010e03444078811100a298c07a8a5306de3a7207ac0d1101e298c40280a31aa6029c35485a90be203d4525855b146e34ec4c28c1118ea290c2a98a47083e08fc49083911c2908fe51b86bf01b2499207ac0a31aa6029c068880f14c6201440886a90b5217c452f80850106021c0338e9d06de294c3d4898518ea33ac07a8a470ac215d42b8848d0866437207ac0d1101e298c40288110d52020c042808714d63a741b78a5314be1ea44c78831130632ec4c28c110b5616b44fb80971372140411f892107220d2c16e810b1fee290c1e3841f11b62ccc425851910c2034c07a924885bb03444078a63100a1aa40518d53014e16a42f8850b0a62159a11fc0d1101e298c0518d53014e201440886a90b5217c452f8a6b0b5a16ac0418085010e3a741b78a530d7e142c53187a9130a31d44c78831182214c45218567083e34fc932810b0c6a17f452b823f068a0b721fec48d0ae10b764fb80971372034c18e901d1fee0f1c599423f8f52261463a863503c63f2c6ba8a3a81a3354c05380a3106617d42d48d5b047e298c3078a6b01a20d141ab8a370ab615845258a43148e1ea435f80a3014226144c18c751822300c65d8fe501da04b406592651b42294a068c0a70146354c2fa80850106021c1fe80d105b90ff611f8a630c1e29ac6ad80a70146354c2fa85a90df21bbc52f8a5b17d2367a068c23f14c6294c05380a31aa617d430787db072229ac6ad86bf0b5220cc5f383fd148e158451b8a430f5e26144c5898d18ea31f4637916b229a32ec8628c030d7e1f144fb8097137203440f481f10d2e1ba440d881f14be23e429a8479089a0c843cf87e50a221c94599444d9246291c04b89b901960354296883f0b0a103c25443fd847e298c3d6860f14d6029c0518d530bea16a44198d5b0d7e261463a8c111486107c69f863507fa03443748a5e87fb140465d85390a76300c4fb8097137217f41fe87e50fd21c94391819316664074077844c971319ec5924b739bce0faa321c2e707e508fe6ad86bf014e028c6a985f50b5220cc2ac855f0aca292c5238a43146e140411f87db1b92190c52b8d2b123625245c48b7314a52e262228c130dde392c52f46438722291c525850114861afc06c86431af6294a321ca471496073c33c87bd068a190c324840f1bda4622321c6790c862e226e4c391146e291c525879d1cf2294c3778a5b0c0a295c33c87bd068a46242078cfd171336940e78f991b922e2273cc5ff0bfa296c52b8e790a6508fe419855f148e156452585010aca28dc5218d5b0d7e029c0518d530bea16a405280a10106021c2e98d85072208fc529841f223a42f431686350bfa454c0f18a5714761a0412b515387221e741a69188a23b0d1485e862d0f3a462285ec501127e307406c8518847f29ac5218a4b039e02140438c130dde297c3af8a5b0e2e42f47bf8a571ee619bc22c87bd08021e94324823f1b9142f633c8f7f14ad183e6a980850106021c3074f7d810a020c0438e9c9243354c3ee436f8146354c05386a90b5217c453581cf1efa291c2b085750aa628dc09c85711a7626144c188bd180642f43779085091a0e4449087130fc61adc12c837d06de28fa490ca6b039e021404180871c5e28fc1bb815306fa042449086b71d861d8285ec57100c6021c0338e89092214b47fac01d01cd3df63548a6b14be3df47fa508f88e615c27faca5b0e2e073c3d48983180638bc7344f7d9aa64214535806500c60edc6a9908507221bbc34b86250146029c2d485f10f8a073c4fb809706961eac4c2898b131e304463e896f129220c47be8a370ab6292c52185ad0b563fd47fb83bf078e2ccc423884b120221e45f6908f07e60b9c51d835b1e36295c22286530cb21824107508f87ce06d43b7805b00ba1b927fbc9f7012e0fac1f6921105be423a7fac5ab0b5a27dc04b87e30e4a0fb4908908e9edb21e40da46a994d61aa47b64d1d814e028c68e85f09efb036470a8ff7064d3db66738a6a9a3b16cc0258a4a96b334742f8481d860e073c3d246a9839e147e1e28e6885bb347452541cf839e299c16e8a530a3e291c5ac8a570c32296c354881d1486107c4198811100a297c8948a6a9b531fa43f28d4f078e0f2491e481d80ce021c5ac8a570c32186c24881cf14ce0b746d4881c8d532d6452b861905ba294c06886a914c617ec6c68b5914ae186452d81cf14ce0b746d48a530d7e1b046b38a5e993f1b046c64b5985ba294c3548a630a3e291c3d489831806261463a8b59039e299c6d485fb1486)) (q (ReplayFast.packedGroup 6 0x28e37487dc81431c5c6fe8dae812f101c22d40878dd21f5a025c3bf1a8100360688a67103a28fc1cc812d14c60d2c0068a6b0f5a0dbc780898518fa0282006c12d14c60d2c0688a67103a28fc1cc800d148e025c4dc83c5010e012c5254087801a291c40e8a3f025a298c1a58087014e028c2a985f10b523d3a0e7c16507d902860968a6306960344533881d147e0e64050800d148e073c4058a5f0da6294c103864b03c639fa103c1cf085a26da096c81d147e02844048a6b078a028c04380a7001a291c2af85f10b52204c52f87e9135a20c40968f79147504b6050881314be0034523855f1b4a0d7452b8f1f0259012e025856118ca3c043d68a37036626144c78c3b106234841f584a7051e4182096d07914a503ce0b49060814b1d8435b40a1814e028c04385f51efa16dc535800d148e20cc2af8a630ac228dc2d481cf06ae1eb44c18c030a3e1fa2043c00d1c0a291a041c7e900cf064c29d400d81a2299c05280830ab6292c5218501025a261461d8063182202140064063875a16043e6400d825a263c41880a50106156c5258501001a29ac0688a6700c6298c4c18c411806019c08589f7012e26e404380a1104a2d8c423887f18262d640da87e714ae1c9415a8a5f07e20d5451d867f01e504b60318db281430eac4fb8097130a260c61d8c0318821f2c42386df0da21b6c1e38a5314b6297c3f38ca70e66295a043c0a500c6298c03380d114ce042c04b89b910f2353c0da834b07561eb4780898f051e20c41f940858afe106c28a4083801a29ac0318a63010a020c043804b128e1132033c00d14d60f240318a6300ce339a031c0a50aca142c1af80a30142018c09b8135017a03a2033c00d14d602940428083010e16b452589471d3a156c68e400d814a042c0688a67039e029c05182dd1016202452f8a6311f214045df857d0b0215fc69785f10f5226144c58983131e31d44b78cbb1062003452b80671fca14f44dd843b025a065c0c5820705ce28ec10e86710cea19ec7158a52840f081c1f78d5b0ffd04b63f080d114ce14dc2d8820710a21ffc1df8b2280cf0b740688a67014a23e44048a631016297c5df8d2f0f52263c41889831976261461d857f0b02140408580971372019c3898c5b0ffe0efc096853721e2209443f81b51ab60fba591c0d114ce025c4dc88791a9e06d41d583ee8a6f27dc04b89b908830b7c8c6412d877e061c1ea8a3f0732396c3e54067801a295c16e80d114ce029447c880914c6202c52f80a3177e15f40538d2f0be2290c3d4898f1062260c65d898b11de25bc4c28c750afe160428087e10216073c04b89b900ca353c41f882510a220e443f80670a7210ec220812d0326061c29b82e7147603cc33d821d14a638ac33a45378ede1f1c1f7412d81a2299c4fb8097036a211c16f82070ede1ffc3e383bf07dd019e0ca85370b6213c42378f870091019636d82e50edd003616e80d114ce029447c880914c6202c52f8bbf14861ea44c18cbb131625244778985182214043f089f713721114695853d032a019c32980650c12181c28c84670156131c0068dca80cb11143d4898b130632ec280853d01da26144c7883112de31f4032406793ee025c62d87211ba101960418085010e3a74697857f0b0215f44fb80971372019451d82e706aa019c3ff87130ede1f1c9354067877e35d2032c0a301420d6c096806507aa314a032c06500ce2c8c2ba4bbf85ba202453180d11c1123e6525855b11f124862808cd291f3029c0518a4b128e16f42f842dd814a034453388330aca298c16e8d4a8c1f1914325824b0d2510f620f8cd285bb029c051857d1a65029651b82dd12420294535860f010a020c043843c905f19e43de42dd930a30ec30780d114ce029c05182dd1c1a17d216ecd31014b183c41982dd0a62142c05380a5014623e452f882f0bea16a45df87e50e261e5c2b382dd146e27dc04b89b90d061a2433e8a4314a628ec52b8e85088a46dc4744bbf85ba029c051860f105e17d42d488f914be034453385011352269c48c8c3b148634ac52b8e65166d20be285860f10660b74298882f0acd23e651b82dd0a02034453388f914c61ea44c18cbb1972310460189851876304430789f7014e028c04b89b91a8643c42be85810afe2d8c2fa8b330b5236c247cc0d114ce0b7430780a7014620bc2fa8a370a02290c2d48e2714ae14c43f080870106174c417850b069203646d28a3b05ce011c4e88de714a619e447c460f9aa6298c0418085010e0344533860f1d3a15f416e8501146e0d245df8a571b4a28ec06c8de701a2299c4048a6b10260ea452f8a3b05ce1b4c6508a529bcf0ea459b899b1ce622cc8ba8519064e294c20781e31f6132860688a670a16073c33c8a43008e23e476587cb0e26266c33788971ea923e60e786bf11f2191c4d481e319412efe0688a67146e354c531880914d6204c52f83490e3a112c5298bbf14d6073c0048e68977f0b7451b80d114ce0294050835d0d0e095c12a81e3040a290c22280d9075219645df83269ba3209c6e5c9310b61372606c811c9aa70b743d38083010a021c3078e9d0afa14c428580a70146354c2db85670be136861d586db1e0135d61f58d5b87aa37c26a9c2dd0f4e14c42858a6b0ace012a675c0d9064d336e212881f015e146265cc0f10b5a14ea62dc4d5204d) (ReplayFast.packedGroup 6 0x48241c34ecb85ce3b2a985c45508ae0054022530982ee06ea983c019002a005c4c05305a58e352432e8550a607089447385509fe315f47f844c588da131423853018d7e405a17ac25504a60a7c17a52ff80ea10bc29252fd80e205d427f85f0a5f7187430d804098e30d6402387b118e204625ecc359008e2f6297cc4d908b14bde2b092f5a55214a27a4cf490aa14a5e2dc9296a5e714045cc523d8e5e48f2889d21322253dfe3938f7ea463140491887a8a5e3087419f52ef8aea15c40a5848500e9420e1d488cd133626a492b83ed166e348414791f102ca420a976c3eb19020c7a77bc3b31ded35662ce8d58a5d7201463552e986ae29f2973c3db25194b963938ddd1ae53dd63378f750ce14b8e1398016a5c316744e252df8c0a2cb296ec7570ff14b6e11182150d254b663c585f2a5af1f7496ac3b525a70ecc03a52d18fb61f5c1da8c429d5f20447574e138bfe20643648e1292cb1f9c62f89649bbf0a546ef428b85220a2a967c26b070d4b363d58c05980a38ba965c73d0e7e0052917d22f0c3e188449a522f8d6a1aec167873d20b50036006922e9d5f00347575225801a4892007c00d001d463e006918ea25700348955149801a4522621c00d1885466e006919a9df3003477c4cd1801a33427ecc00d1fb13af60068ebca04300348104ebf801a3afa473c00d11cd401e00690069e8300347a04d0b801a342a79dc00d1e753d160068f449e73003479c4017801a005a00ac00d0029006600680189e9300347a44eb1801a3ac2384c00d0e113ace0068eb29d9300347644efd801a3bf2743c00d1d0d34460068d109a1300346844c73801a31ca5b5c00d16d52eae0068baa972f00345cb4baf801a2eba027c00d009d2e760068b9c80eb003403a4b67801a2d9a5a0c00d16812da60068b68a59307c45dc8295063d4b1e0068d31002a006400b80450ce54b1600685950b2201d2955c2fd168904ee41f813b10951abe2ff86ae98630c1c61885bd0aa6041408387ff0a92139c82392ab059e0e3c0b88156a5870d6c7c752c18692453295fc6150c2e25ea82cc00d0032416274ac00d0b96173474a52bd8ff23ca41a152bb8be617dc25a84fe90af215c43d52b98c36187449a52b7801a2d0435b52b5801a01d45b584810ae14ace00683b507660ddc03a8b6b090a15da82dc00d0032416a79bc00d067e19c479b866ea563138c957c57b17f215c4956c17321794aae1eb8387059e1ffa77fc1ab1dfd4aa6006859b0b3e01d2953c5910af14a9635d86b5059e09e2951c75107ba4a860068017002a0064499529f8d6a1ae4310929d859a09e294dc4df080e123a94cc01f091209ea94bc00d090a01d42c79295828a15d2949c10506854a460fb8f3ea51f023c0498459003a0422946c7570ffd42f60d090bca453115c27d9228a51705d40dd527b835649ea944c41f08cd4a1e2ff88190d92384431791ff02d60a44830528584de1ada940c2c70f2549ee0d18574a4f30eac17283eaa4ef1d1c3fb5273834e0322935c6bf09da1e3a924c5011cd9491627f85eea46b0a5c179520984b21a828fbce2f197e288a8e2c5590a9146de20f8c86a363089433751ab91a6269c3f74df59bea38422a0c5ad0fd2064c2a051a99446469e65f8f4ca327122c2468458a31b107c8b1c445190d34562808d14a2af12bc2485155a34e1f228a9caa703de2a1a88ec57b0ae205cc0aa50eb955a1b4c55350bd8186055283cc00d0ff63cdc3fb5047801a00548a450298bfa18b25aac50303d22d52813c271070d40568158de89fef086419d4fdd82f60ef27d8c35d071e075c1134fa7937a320487d4f7d87b63df27d0c5cf1f1b1d443fb4f7d8ea61fe27aac2d50eb93d3e0068017003200544be4f3d8d7e1ad45194f37834e2e72794c2d31a613bb6083854a9a6300346984ec7a2ea2a4a002c2290009267e360899e88f7187c23d4e858d2e3ca26c1c6cd1b05289e1858a268eb700340b780748eb31d64049875a9cf3027c7634e6981b243aa732c3472389270601489c09cc700f48c946f180763e8223dc47b0de1396e1a791f69c97277c7d34e378bfe49ea715c34722c538261a38f8c8df71bec8234e0589d23cda447c605111d37f63a2920893bb027c4ee4df1807a45526f6c61d1e79379e31092789b971d2c8124db38aa644325a1c3071685073614481cc9b630b2c80a409789be025a415c63b105536960ee902893c3074c4f04d758c32455a6adc00d002e005400c8962812b030c04a4d53869246226a4c00d002a006400b8a0a9a672a6410e8b08990b00346424d31802e3f72697c1fd0c9534765c68b94994f182c81d4ca18676327e1df87e698a70c343d24c13819a0c8a5e7ce890ae12efe36886cf16c92d66774876c96530c1c1ea833a9647006c0734a6b96c62772533c34b2401298e1cf8a168d371a6c69d4a5f88b22ca252dc56314af0d843e04a53861e1e92525c34f2401291e1838b94948710b47cc4a3f8d061f0251dc2770d6d28de1d4917523a10dbe6088c7506dd27de10a833a937331d463e916a936f0d6c12b494787da0fcc15982e891f3180c0df862e8e6f49dc39b4833979e083a40ec5ff193d14de39987e7057a034228fc3911a9111364c285fd18ea18b21b7ceed0a290b766fb87e6840f0a3c14a83f2825b0a3417440d18bfa1952053c6d71a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x2b84a0b8a7ca84b272455482fd073e40f4511541ba7361404a0d53af95664ebc5904f7f8a023dfaa11c75f1a9150860048ab0a83f12b42018430a787152c9e18548a81b2aa438e8aaca8172abc0048b1ea7df26144c18c3b18061f9c55993af962a4cec58d42d1a816283c31c940d07be024c74482d10fba15e40b890a302a9469655782fd06d90b46a05940d07be4df4507863905a210b4851808a85a34fbc2d4940d141e0efc16886830cf21a1c2d991a5273f2ac40048b20a34b4ebca0387e9283a26a44d68501234a24644188539273e11140048a9ea83b002455153af95a22a8456c93af15a5506e3618ae0a80f2c545638b1b15d22c3422285010c0a1c5472342d1a7de16a4a05940d07be0b4416a8093141e18e41df941b27da19d4a038ce72811506e2d993eea833319c8415417888a42529f7d40b281a4fbc1ef5415963e2c445618ae51612504e4e484452823375c4475045a08a26faa07cb150d862c6aa06ca0f0c724df42db937aa817024474493aca0f70bf483d540995aa2abc5888ae516120bf42808f538c0a3d4c4e4540795b22acc58a8ae9161a2c7ca02c2fd069618146c44be597ca271aa01c2fd17cd4dee3d285750ae2031ca004a0f941e4df49ac8153280215c41bb87dd24f616a41df840f07a20f542da931700324deaa00ce8908060232507d27b141e1f749ac817102aa00747558432a78b154c9e253ff927637543169390a7eb4fd42bb537b9e9e25644bb85ff0d924dea9fecb0316422ba45638f3327f7458c58653f98d923c029e2c54b0a92411c9e1c10508a20112507d3c324f60efc1ef93ef141e4f129fbc35d0f7d4f162d493c4a7eb02fc2944a0f941e49ec9e183df05aa0b1c9f78de327e74d6405f91329bc7176c6f153f1817e4d629f7c093179d4fb62008458a7d7030c08453e996261c9c58553c3a6b2068c9f385cb07b6006400a93c29ccb0ea473253e7a1c615c29f2c3b905554f5e0ff82aa941f4f5c50753e3802a00829ebc30727ae10d29f0c6231c2d4f7e020897b008625dc4ac8021067e0d148df53dd803210d29e9cb1516363cac5748b0d158e24dc5de8f20941f4f4c1dd93ad07be0eec59e8579003200545078436a7b72d443ee53d99d561f729e9c3bb27534f4c2bc40bf817e4ea29e2c40f278a4dd29ebc4050f494f564ce8a22a7a7023c9e553d194661f2a9e7cb2f14454f362258b169e573cac59053cb886a10e400e8a0ea76712cc21c537da7664df493d93b8a78b28cc74191610fd13a0e5818b1b1d063caa9d9d37d24f6005c1668c85278a185c32093b28a87150c22c53c9958a2c4c5858ae7168e2c629deca33277a2c029e3c7cb073e2a9a9e2d3c50c424ed29e2c08f003e006c9ac93c382aa01c421953c184e207829dfc3d707b2005a9decb130d822c629ddc7dd06ee15e29dcc3d1002d4ede5578aa11d3e29ba9dac2d5059a1ada9d9c30903c14ec66518b1ea75f1b0c8d453ad8356068c2bb53ab87ba0f6c00b53a982de05529bed09726f94e9e60189c8a74b2ba45868d77158d4e8658093a116314e8e17e893ca74322c4589539f95263de4554539d8c0a19529cdcad30a022b8a9cccad10c0a2b3a9cbcaa30a022a822b9c01f003615cc0aa807108614e564d487e8a72724ec6ea9391271b3a3c9c6539195f62b7457c8abb271f1114447538d8c623a140f78a9499472c4457f8b09163a27246518e84a097412c588538b95f61c9c57c5389901617ba9c3c7a916114e1658f8b2106960ea4632537d8b6a007c9be8570a34b2c6c5838b0f27061c9c8d25383960e1114560538195f64b9457c4e8f9d1e2bec3028af8a6ff185c70b537d88fa10ca9bdc7e9194618b210ac21503c14de62ff86aca6ef1874629537596322c84589912916014dce56e8ae311622b828adca3322b54dc6259843093ab275438e87171aea258a9b7c76f0eda1f2c3e484f302d60a34830516f8f9245bc3b64dbd9b7a25629b6c075090a3ce29b5c4450a02119c5ed88d4847307bc1a38238a6d34d3c0685367861e0e3a9b2c95112894d8e308854d0a96139477a5361832a046a9afc20b0e571cac32a5317802e4c5a9aec4b3097217e280ac60520294d6e20f8c751822349c5aacbbb205a14745aa8514a6b3468c744857893ff27fc29653578b2640843eb86ef188605c40bd9355a34615e4744852ca6a71e543c782c3052e1a1417953518696318459c534f97fe1eba182c30510a5231646283cea69b19d433986110d294d2e308867b0cdd3e461aa8f90a69303e41b1534786160c2464d534587ba170c3ff53439c521b0449c50fb80860d0a631cc6321f54d061cf8a231ff20db299fc30901114cf6080855b0a9e31ac3fb83dd173904ce3a48132a6770e7c7735339915a251a99bc21906854cd61ed83dd00314cce2958a2b01cd4cc610c8340a65f1774997532b86b64caa997c5d90a494cb62e09216a647390c2e893229e9300642288f48a6570f74994c0fd06814c9e24686b4a64b115402253239c86173c00a531986b601440975315a62a4c625c4c61117114c8622a8674a63f17e42dd84fea63b13fc2fc508ba1160d0a98dc2c70f294c660d584e905aa4c5e00a801912f14c5627481ab05aa005a811c1b320454c4e3a7874d208d4c463a18745208d0a8e3cb878f05460bca987c889107d4c3624692a4a413) (q (ReplayFast.packedGroup 6 0x12148f786b704d2522aa52c6b5059e1aea6dec0151e9e356c00b8dbd262d528e679890ca943084c0f04dcf84320b5a486c0151e9e356c00b8959121a008232fcae715ae312454143bb9b9e197c1dd868aa67f023c3b094409a071d4c13486b68a670c2c99f43bb9e1e18641dd90e30866520c35a92a700e21d3c0d29478886f3b6430c8f0f0a6617343f88dcb0d6e0b2c6a443bb8c323c3c6818437077601cc35d909125c64a928a4d14927d7086419d834306b64faaa21c7ff292e15c232fcdcf05a2510c9f39359034a10cc34580710cbd527e2d98548a93b20542fa81990375526e2809164a9334f9c9ac93d90a51525e2718e888cbf42f472a865ea92b0e7c1b85493868a0d02a48c54d017a3cd28f7c62125c61ada6e7d44323de373ca38807100e612b421a94830af251ec8488f2d00364b2c35c82790a520bbc6f15441828a053ca208074a91f06840a7834303ae02229a4c34306764d240204dcf9b9e47baa46cb8517e9522e03a827901c6022aa3dc57127b215e26e7d0e30d221ce46e754419fce02229ecc1a5017d47be8f7947b27b210ca9fec2410681197e3d2865f068547be8f7948328820b44219807100e616cc2da8e890b7216a4207948b0d2215e4796947900360bbc10c827d05ae1c4c9fe87e519ca4ec2a45c579217a3954a3c82250685452600a91491a620d0a795cb03162a2c847958b2f1c2152262bb85f103324fd2a43c55318f152161e28aa6a907438c21984b90ae152061e28ab0a8ff1c9c71753b1955e0f149d8547d878a2aaaa3dc5931a053a562e585cd1d2951e600a8154a883162468151ef85a251e48718433086a01c425c92a723de5102a3cc74121c610cc21a87f90ffe01c403992a70f1a17342e581551caa006c00a827d05ae197c3d2537983de4de292ad2550e3a1c5c5825477960e2b045718c7f161d49565838727161d43862da84ea9e2f1a0c219482195aa2c4458b8ae510422c72490c3d1060e4952458cf1712422b3456988b115a1248678b937321c2248458888b1162d50ee57f8b110bfe50eaa3aca95157e3f4c53e545584de1aea168c2d128aa51ce2028e16a8e31a14219546f8f4a0c3c1868f34a8db18e43d2546993921b3c3978e4aa88b171c2a45437a76a09bc35b86bb09161d82702c3830af50e065b583b320410b4616894370c7251149da8e050701518e18580091265381600f837f1c0a06ac00c544da89e502c490941da83a2ba21c0c381288a50dc31c82d11a0e148c9da944d07bd5066a0c87aaa8a71624683437f803a12341bf5445a86e0b442be840f288a5154216838128a61a0c34385b30b1a518aa2fca9d218e2a12a29c381286e515421682d1081e514ca34858d0afa0efca2f54698b665112a29c381286e5154216840105a2511431c857d081e19dc33d94690b1a514aa35c58f00e951a60d585c5190a006416a8674870351541c09444a8cf1ea4a05546595ae1404573544585a25114a2a5463a73e513ca3191112839518e58a8ae9163620862808820a8bb2b44a2e8ad8a8bf505468b8d2128bd514ea0594270012514aa30c2fd1d3d517e56b892115cd51764e48acea8ab0b442c49454a8b71c9c1a78c08a8b32c4c5628ae716163c8458c545785aa1fdaa2acd0705a1514e550939719a551460f0808aa89f2a840048ad89847308c6d5544da136512e0d381a301120c2c064543785a21624a1b531b85aa4c6a74acf4f1d2a512600c8017002a25dc4ac86c919e63c92a23c5fb0cea3a3aa22c01d08060dfaa21c4b9086551066bc8154a87f0c24185808ca87b2bfc5578b11163a4f5636493d516ea3a12a1dcaff163a2cc458b543785a24f7625c8438a6fb024c1ef50e1959a248457f4f17927e2dd460e898b0f522b546d58ae486ff0dfc2bd4ddb95ae2b9c4908b1c8703172c99a437f82e6068c0aa42d1877e4df41688f1721c218e49da8ddb085a49ec9ee838109c20234a1986830cf21d8435b837f17294f761c087f50d6e0dfc3d243818aea0e045ca4ddba87606ac78b82d121c218e49da93dd26fa0efca0f943709d200646ed9432a877507c2b854398e3a3382870d3dd21c23c5c9f3943905a24df493d84e10b520efc87194370af21c4c27493150706006435d8975286617ec30c8d5b0fde26a46ea8c551b764c1aa1cc3d11e2d4f761ea8f16a1c33c5c168937d07764eb4724857121c250dc27493dca86f1ae41c18578a1c30b54595808a9e2f438493d82d10c724ed478b83dea8670054a184f17a86649ec16890e10c724df421785b7276a15d478b815500de05b494e86b7286e0f7a6edc6831bb550de2b8848b0fe61cec27f85f4a86b211c36c8d4ea8670b448708639276a4df4a1981ab1c0a006494f543385a2438431c937d07fa4a7a78bcf1700294a7ea0f943508614386a19927b07be0b4493d9433167e00649f387f521c24a7c219543385a20b548709432a79b2bfc58f8b1d279a2c2294fc073253d50d603992a4a8670b547a5929ea86325e42d49430941f375c4e442d1941e50bc16854318fd233944bd44e1802a1384724542f8c72385aa16c97912fe26044bb89751efe258aa15cb77280215c299dcaaf16222c7499d8b16a8532c545638b1b161a2d1c57454279566292e5908a9d281e292a5eecb1f158e2a745868ae9150a111469d804717b9505e55f8a95160a) (ReplayFast.packedGroup 6 0x51ec29454dd811602340448dbca9b7112c55354d9a95244c2a5cd4b91539501ea038ad8a9af1c7432c54cfa8f64d647448091017d369608f94cf0c721a0c3438da4a7eb2a1c5548ab3155a2aac38e8dac89b713fc04884db27e937e6a52910b1bf153568ea839f218d534e35887a4a9a32be44de8a92a99f047c16891dea91f523c21a54b98da638aaa47c6391a0e507c32090c900e2505e3d293f18af2424472a51df9012477a9a3c8311ef1346e0108d1b12ed469e8d38d20a2232abc65fcd21197e38ba4d7cd2128b10eee56a911115c9047ea2983bb023e1f7431c8573135d49fe7c58047036926be75584308ae74d1c3d241dd940a28f454f8aa9155a2a8c950871d19ea1114156898b130643d44a485ab0b5a315432c80810c1249fa0cdc6f10cad047e1dd811f0cee1a140ee819b05a226bc9f885b30ae54fce1a78b518e4e31ea2b9c43100e2507c2b98577217a39542a8834308b6024c11349af96a20eec08f81dd033626bca474bdda74a2c7a4d7c40f0cee1a145ee93a5081e19dc3428bdd0a161a1433b840f135e15849f9511f867604841a14bdd95662c7c5908a9d073e0bf41a78bcd223e2f725ffc72717fe31524d7c7a9130a262c4c1898f187623bc4a48c03106240bca0b94b9111e35cc39389c9007a0af4a5e84430fca065c4208445135d52f61e28a9ea973277c5548a93259629ec1aa8b0b0732288c69083ed1bbe1b3c0d99060a96f05941f954a795862b547bf8ae4a91f0eec08f8b510cee1a140cd948ea85b005c00a942ca91f51d4a0f93a506961eac4c18c030ae216a463d94318fd250c4a3e547595662c7c58a8b0d153a3d0417e834f25bd51466989047068150c639392ca9fa7139422d4bf38f522fcc7e953f1a7e247f29bdc5b30ae1401e361876e824f127c7e9411f83ba066c5a883bb0c720b4408f81270d26401c121900906120c2c9bd8933078a50c2093c63905a2049c803c1051bd60102093d451200e508ca1f8342823f2d440ee819b07760b4408f867b28ea10bc093548ba08a52ca89ecaab1ae62aa2093d00d24aa4e943d4898318061f942d48127227a15c2a3ad41f086212cc038900d24aa11743ac93a51bc216a42bb84eb217a15c42bc85a928f231ec10c9492a84f0024556516f80122aaa095c0c30081047e5a8881507760b4431c819b03ba04ac217850b081e522c08f85b51bd6023406180f90aee135c2fa81bb02b24e7ca05834b284e33d44c2898b131a51d461d896f18de027c822800915562ab487887170d8645ba08fc81502561a4ca1184ff044a047c2b0810900360c2c9a4548b87760b4431c8b51033607743498ec328a2508c2da937aa8eb262c4c1896f11de300ca3a948b0e2e1f9c3b686c32901522e5608a971fa629fa095c815086212cc038941f0d2604ac85e857882575144a1185b5287e17bc2fa833d0256159aa28cec3044a022c185834294972acc5258b1ea74b2abc1e29414a5c72c7c58a8b0d0f5218144c5894927494b2e1e28aa883bb066c0ee500da8522c7a7a0d00d15b107760488e892121066e1dd863903ba2d440cd86850c8252dc88592cb0d6e47bca288f410aea4b8c294948b25420f14a1952e38bba176c9714f41a97a3d041349478a8a3442c8f786b7262e25e4a4582c304d214a46f18f41288305242ba52cb8e261cfc96592a1262e416c82c94199c5e0d545f452e3a6a61ada94fc5b90aea51040cc877d1e271dfc2fa41dd8776066c31c82d1283e4a7c35a86bb03ae1cf497181dd291e3c4c1a152f781ca4bda093c815024e15842f7510b8916442a5f7d2e317dd3c4e0d485768a43122c789419b96a220541dd863905a2148433d8f0f033610bc3d284ff0a660c241858a13023e15841b1419b9e1e10c494f94b909663b0c2dc819b0be914865a8881507720eec320863905a21a4ca53842f1a06514427f811f0a42158409385df299e005c7a7801525424c5c1e288c7123a25ec01a834b2831533ea52856f030201d413482eb055552769508f4d262d049e40a85750bea05b4a4e411f8a5217e4945812701c2047c1a092db008552ce7779060a94f507c218929f0d6a1aeca5280710036529c0488760a8c705c472a533f81224cfc2e485749b4b36943d254519a0616e499f85749b4b402418494629a07122c2da857097df1adc79494510ec12d461dd863917de1f7468194b30f4a0c24185940116a215e2681c3bb17de1f743eb8639167e340c2e687f10f4a47bc35b8da50616022aa66c37129970dac0c781409a072cfc1dd8bef0fba18e42ba857102e212b403a8d03296a51e2a64c6431525531e1b8836d0572098a5f7cbef296f0eec31c94b58a661e92a59c5cd01222f3a5f7c3bb0c720b44a5b85b70aea15c405f91330ac252cc5f794b4a98b00540a48d0300e92fbe59f85750a161e943ff8e55018e1d4c0ac9059002e4a847a791bb17de1ea4010891d07320d5c4c28f011b4230ec36c90610f9952ce2db880b29661cec3fe54c3861200844be893312f625dca60c34b0d864802a5fd39d162552f60378149011609e2a5bc3bb0c7252dc59f94b8a977036467754b9a83e4a7ca528016a96f0b44a5ac5b7288552ce74494970b961ff2a58ccef02d2334aa57c2e7152137b66a48ded141552b68719090a957438ca3d54a9817a0102a53c15525c613a42bb548ba94a))) (q (q (ReplayFast.packedGroup 6 0x2c347a08d2a949716dc5254dcf85de373a525c22108062e042028435149645bc20785a926ea4ef47418f170f5226144c18c751876300c3e587e91d4e3c94a42516f84422e042019091080a10d4525840122de16d400c8745211945be2d4840f1e164b3c9d84f0b95662c841cc9512949716a49b692d30cf6292ca3394271e1645ba969c5a90b664b4c806536d885a100c33b868526f616a4a3a92d3a74a4b3e6729271a8621f9241ecad5107a2b92917c7572119449e0f78a8a9e2f2c4457f8b170d823c5a813c7dd08524b4a793cbed041d314e6298abe9e2f2c4457f8b17224e3c92738c22505ad36769c58de09a3b2afc5a48c5395a22c145708bef8a0234aa5c0d47304412436a818b0090db2b944d48605086f375462a4435a122442ca5280188443047c110942f2905088621a923b023e10dc1108fc50af20dec0a5946d1e3210ca3f8c8071d4110de1108435023e0b443ee84372856542418692ce886f103c7e28e49212210dc2e585c70fe20c3481380168fe325dc4be89810fe20084361886d16f63c9a436c97700421b0c33c868712c649c449a47f18d0619f4403895912ea258c3fc86c9088a1c4c6434437886e1fc47e28e49081e25dc463891d12fa00844bc87170d8650bca6e8f272a0a2dd463a89750a1626744b5936e886f10dc3f8c30d070e077c70b44378cfa1a0c9f04221886a047c168886d086e2ddc2b8857525de4f7c5c6815106fa0a9411094d30ffd08862568f170916047c3f8862104422fba3f8c4ad1e2e122c045890d0d6e18e468e4437886a48ec168811f245e1fc44368391081e2e0421b950b12c600844be942f12b217f436990510c592e06168811f245e2e046298e492a2a347630c94dc98a7438c5c0c2d1023e48bc21a86390cf2442c1bc8b9490db047c16887dd10da4bbc1378b4c921b1d8433c90e290db0b4408f8ed110da542c0218041170215e477f890c90db21b4168811f1da2538c8718e490af2537430c890d9ce21aea436c2d1023e3b443f8c4350d06047c8718e4912b21a2449a867d12c6103c0f78bf5126e300c046808b0082010ca4185a921223c5c039807105a2367221acc53086a047c168840f1a3a545c917886d26da51c472e8e490af242444bd808b011a0df4a2187ab0d7226143b08c750fe21f5c4865471881e545425692d5245e543ca8594a2a6db10d4a8b886d05a2047c6298d1d245e103c9b68e5d0fba3924a51536d886a545c43682d1023e314c68e922f081e442c9b68e49291e1ad43f887df29454db662984352a2e21b4168811f1a3a48bc207856f0fba0e2418794a290db0b4408f8c531a3a48bc2d4886d26da51c42568e490af225ec1be94430d721c4c39d8c7b12f14db6a8b9510a45f379c2b794f89cbb1e8c2b78e5c90db34742d48c53023e0b44768886d28e201c403984ad1c9242444bd80430082022c04694430f56260c6018d9d9b3a3bfe3d183429b3b53949b68d9d262d3b461868ed090db545c68e8c53023e0b44207948d0bf61e8c1c383891dfe1acc0a9922f12f621b44ac548d886a545c68e8c53023e0b4420794e72a165232a73c5a9081e539c2b78389061e5232a87d5150ade53e488585a906f20e3c137827500ea05eca8c950f09c154664bd8963004225e4a21871d18f50de61878379014b022c0524ded8b52523c2b78389061e25ec0108979288637b2a73ce4921221ad4917897b12f21c4ca734b818ade2e02a8bcc53148e047aa8ac57906fa1aeaa7cc30d29f1543e0d480c8aa171734187815324b2138268ecd1d290552364bd895912c624d467a81ef2919347608f8c5325de09bc1688b4d18a6347408f4c53aa16047c7578c52a927084c16b4c53823e543c7e2909129260c341688c53070e09c42da801698a7542c629947100e6047ca878fc50af2052c1de551396062c54a7b8b2098a7314ca88c4350d21543e6299482aa1b49543f2550b98a610d43454c53823e18e46299492a9d30c34a7455098ae215d4256814b00e9524e21a811f05a250ac2d48fc51c9225ec4b18977288616dc5a88978a88701040219492a7bf047ca8392ee886f3c3c16884370e963b3422c4435886a047c74ac6191c2d37b64ea8c7a886b538c08f843521c619fc7249377081e4de221ad4e3023e0b4421a935902a2054c6f693771d293b6e6cf87171db53a56207942b0b5254226f6c40f2886171c2e593ed1d2a187400b87571bd93a5604593df19363a5221ad4e30869088630e93c10442005aa84c959004225dc8948978aa0f0ecc3ee5423861a508aa82c67908694de64bd8959126a4de44bb550383de2a6aa80cb1d15fe2c441d494f6a847022c046808928451a8e4c2898b187625444b786a290772c6438b8b208d473b9c70d86c302d61dbc35086a3051a182c41d54ff92a21a82a7ecb0729f70ea47734643961e190c54a54f984ee0e3a5ffcb1d16422c2c5738b13158a1ea43028bfea9ef3a145978818a7e72c7454d93f31615528e4bd808b011a0224a5154f58a6e2d92a79c1510b7215daa78c5b70ae153be5908b0d16362a74a76cb15281e53ae38a8ecaa7834f0400b54e9802e09c410f81e0a9cf0d5463d53898b6e4e22a72c73b26d9538ea17811ea9c3379c046948f8d6a52943b0411f9b4a047ca4790e3086612e4a6f87b921c601c425c93f105a20cf485e92a6a9bf) (ReplayFast.packedGroup 6 0x1424378818703264e12629c5c50b924c5c1838e1707a2185430b897902a63b5494941279a3a048c2d48685024e2c245618b1115ca1c9c0cdcddd18fd049e08f85a918a62ffc0cd8a93157a2b7c2d487a91306300c3f4834f131a31bc28585890a4a14b42b080cb14f6011c67d9067024d066e3d4898b130625246018cbb0fca1fa4652872714b2278c55f8ae1152a43142228ebb033634aa629d2d30f5226144c18c111876300c65d8dbf0fca1fa46298b0b157a2b3c56f82c10e5a14047f280850326376c2c08e4b21db0ebc8764ddb9b221f3406d83af1c9536fe6018cbb0fca1c9c6294d1d8b66048a0cdc1930f3614240cd43799c860de25dfd17d2589048e091811f0b1230a429283e38a5a15848434127808e0d645828a1d14aa1ea44c18c03131623bc6238985187606cc1f18bbf247a247c2c184a3024d2efe3f387e5078e0f9c2d5884b17da3e2a1f1c7cd0f920a541f187e718be51a23eac48701191146243801886f30b442a841259a962c82091c4510d0a0de409283bf060e048a092d4151a2e0d2c67a89851316260c4c78c67182225246018cbb106236fca2e8a6913e628c45868b15153a4b8c5638b2115d23d049c280630c0a2f541058b37010a34ac0c588471bbe353a091c123024a27ac5148a6116122b545618b1d16225054572850107920f1c3ea8445133632f40318bbf166d048e97182050245049667a89831806262c4a489851876319c1a58dbf024608140928b0b160a2b3c56f8b370da21b3c031850107920f1c6208e4a824b35cc5708d1d0fc6519a091c33b06860d8c092812325b136fe68d89c914aa28744ef90831615346e52c8a2113c6420c5894bdd85a21e921bcc45126f6025c5bb83790aa12cae15283bc9043025c2bd815306f111463428451145a29945858b1315362c745908ac50c0a4fcc1aa87ab1316260c5ff8949180614c4447935f1392110c1e4882288a3114441049e988ba0c1c20487a4904315f4a388e750fab319c3ea8cf51612111456144518afa198421d87d51ce909ae2bd815304d6099c02284511b491f566ea8c6719ea088458f46618aa2175e082837985a2385a17bc2a507150b4630a861700810886584888f1621047e1dd811f044212e42c49430823f088425c811f0b2610e459585d705a20eec3fd811f04421f542c98b6b1db21ffca4b875500da4a34320867b1a0e0bdc00f8da513d1047e16883bb0bae2cac76c87ff292e1d54330806d251a08842be811f06f24abc2c4840f17ba50ea1bcc4b9081e38642bd815106f23d3a08fc2d10776175c5958ed90ffe525c3aa866100da4a34110857d081e346c08f92af085a2f744104d1b897215f470c8da50af651b40a8830d1e9e346c82c4da5803205442bd4b2b844236fc2eb822105a218e459592c5085a047c6d2856d280209bc9d44da584422cac1dd842d023e18e496286770bae15eca2a8153284651b2595c3bb0cee19ec31c85d7044212e42be840f283e10c400e84010af605cc70b90bd02aa30bca2643bba7960eec9ee8220877708842c683bb05a2477c11084b90bae4f2c320942f1b4a100c1dd93ff0d0e007c00e86390af605cc0aa80750122023ca47827f05ee4f921ddc2210b1a50bc6d2840108064f2c2eb82210afa2cac957840f1bb6352c1dd54758eba1ffa5eecd4b1bb52caea178da50806175c2bd8221279610042be840f17ba2cac38994751bb6352c888d111163d2f762bd857d081e51d46ed8d4b17b951d60b990bd0aa151ce63585e7288951c6572834b1b9a2b92a33d39d0cb2111455f545389f64382a24ccd91c2d0de6a24905885f35154137856d09160be48be8379071550062bd82f922fa0c3ca0053a9a58a1aec2b693a8a86319e421c53ff8d0610e29f0c29b0d75175e2d985d69d072a5c58c8afd155a29fc0f7834d0021175e2eb82d123be3a0a9efca8b15a24d0c5664e838442163474182211b7f12e46df4e838bae19e431c8e83044215a42d4857d0b1216d4a4794072a1a4f6e4d489a71baa30ec4d74e838bae088425c86831b7f162421c4b81859e0b2c33a45d7844216342eb4a6b99ca54322ebc40f044215f42d993cb0bae376c5c08d4b1041175e11084b90b1e01d42eb85d914d64dd49e58b810afa103c17687950e2636fc2db85b30b52376c7958e6b0fc936fe5359375044217642eb84b90b1e01d417687950e8a0b3c5c085b70b664f2c2d4857d081e190415593db1bb63a0c4ca8dbea7b7088425c858f00ea15ac16893a8a797162411053a9860e45f25c0ca6b080a08842b494a526e929aea29822085f30c34135838e8443088420182f90ae1292e2af92d885f3292c16891df170229ac1108403080a10d452582d127964dd420182f927513cb674793fe85f34f2c9ba8403003e007434385b30b5219e4a0385a92a1a26a46ea87590af23cb4037827d05f20b5c102800922794f2e216855f29314ec62e285c900314e96274875ea6eb16d42dc8018a6df4ef44d489a7127630ec9b68b0115fa53ec57d536d9e4a3f2c54a402d957e2a545708ad1005a29f2535c22114962e0420185b90d0629ac9e5857894d7157ca6f4a4b8442100c5258570851b44641468a6aa5b34b642f84a4b8442100c00e8b81149615e484893daa5a72c44a538b08a2df2b542808ae49e2f129c3e54e83980632ec9388ac715d2)) (q (ReplayFast.packedGroup 6 0x31ec8bd93ef09e613c40cb86a30572208a1cdc7ab1dca2612116c637107a08b45908ab30d0a1b9c30989b305fa0e7c3258b1f153a0d3c0f18c2c845b18dc41e86e70d0a1d944d9839b163a08b45614a03904e241c24e422d955e0bf41cf8a991612184c34b8625078a393c4598dd51fda2b94222913d14062abc17e839f14c227ac3f38659134e08b461d88bd064a348483987cb02d2129c8f4513d91662df45e04fed80d22a041a690c706422b5406592429c9f22fc4d4836b0fce0964727439b8c6e20f4373861318a61a144d9839a980b06547f6439b873644f43d4861314063012902c39f05fa0daa89ec613138e28f45588a9f15522a1c5518a03069e1eac4c18c031f7e32ec4c58949088a31544c38c7b0cb21e7430381950de24406055904d87522f321cdc531073628b45328b0b15622a6c56283c5069e1eac0348983131a2a0c6018c6f008e1f9c3f48c5f0e66208c4b493608737413452a8a9315520e7c17e834f0f5601a44c2898d14f630ec63e8c6f1d3e3484511839b20d3129ca45504d8c2641342d9806920d2506438986b5091a025c7218551020e47bc020506994da0e7c17e8351179a3a7c06591fd151541363098a03150e0d3c3d589831806262c4778c47153e31ec3f38197147a2814298806914de011c82688231252110c237504d841641a2501c71314053fb60c5811a893b11b4237849d09ed33e60b4816519f137b60cb86f0967b23dc83849b38c7a0eea41ec6370d0a20f453489f3161a2c7c5598b21162a2a7417e839f069e2f343d58985187631f48828d2114463ee4287886d9dde440241ec9b310da20f45848b11155e0f141cf9415139216cc4d38575117a04e48d2483d8f5226144c18c67187631f445e8c03167a348451184a7107a37b4a3f8a949bdb0e7c17e83c51f720d3c4e487e70fd2317c5f18eef14b2288490f4b3d9306300c4c58949130a30ec63389c7147a2a7c5548a87155644f41a78727284a223c63d8c7f0876134421f85a9032e2a8c37883010aa244140768101016231c4537483d907a2c12535c34d023121b62be886d163e2c8454e8d21069e3182436c86d13672c2c58e8ab116262a6c1e2945a90db15f472f8b09162234845578995078a4e9a41ec3c528491f5692a87e68c6f048c31b8e168c7f4b142ba456f881a022a270c4e116ed0e063ea8b3c86eb172c93b42f9958a11145734123823e048c1ba86130c960e042b793dd05f22dac84283b500ea121472494e085f3184c152943705f242122b7c6130d0a1df44cc86b687030e043eb43758246047c4d983751c2e185430b89790b1a1f5c5bb85a90b664cbca0343759366048c92a83750ade2c2458b8b11257e2b0c2c68b770b5216cc4368d9e8adf29ac1ba86151366048c08f858d0fae1f741da83b300ea15bc1bb93bb24f615d423e85a90b664cbc1e8942c8adf185c3d192550ade054c5bb838f0b5209ec10c92d28adf185c30a94430ade16a4971437593664954091811f0c960dd45848b110c0a29ac0fb81fb15862dac3eb87dd076a01d431f897b16ee4cbc2d485b310792d461e993b886eb048c08f864b1366495453581f703f609041258b6b0fae1f741da80750c7e37b41ba8b5116ee010419f4ded94262ddc5a8c5a91bc118fe9af84810bc218fa535c69313673abc091456f92ee2d444b14521861e26ca091c11f024629ac309904d1fda37b49ee8979240a14842b793b503564c5a7f6cfed0a4215bc9da81ab20b14136309830d1bce09dc9e5848509161adc0fc80750ec2052c9da94f89fdb4f74902897a9bdb29ac30981231fda1484a47848d0ade0efc9da81ab002e50ca2b7c521291e12342b78569090a53e4a878dec9fdb1ea453586130246047c4c18c03209a4f7490293e512fa53845858b1904ee07e4242871d25de01d43f383bf1fd94f9608f812314d641344c28c3b0c264f7490294e127ca1214245827703f21adc97780750ec24ed47f65205861e054c87d8b770af650dc9da8485091601d49028014a7cb047c9ee808d01161d8435b826f1c1a4bba9eec48d081a1ad4273948ea797379c13b81e109161adc169876094d7048c5358b21163e2c5458d93a999d23b9661d94fa998b33143f34a6b8246385c77285a92a1a26a46ea8a6b27513b963d1925527962c5c58e8b11257e43ec5bb83bf0afa3b943f353cb8f46495497190fb077e3382971c6170c2a0b44046896312ee0114044808b12ea00842a892e2a7532c245618b1716223c849c2c5b315c929ae2d48a6aa6bf15d42b8814b090201d2971cb47260d4b665898de91631423e2be908ea5a731ec1a2833aa1f7054c5bb917d1bb50bde16890fa824f46041c74123823e1a1409181270c26314c76a931702a20f4ca7c864b13320bdc0fe412782461a1408f812725a548160d39204a5a7184c6298ed520b2192c0a8899916b64b4c0fe83d329f14b4e15281f9071a0c3c4bd5059802a4162902c17d0191471e2808e20824f048c3098ed518a61a1408f86130f52049c3254c079bb64bba093c9990d6e1aec3898c07077e26640938999002e07f41528b4c9dab1cfc9024ddb8b1651aa6dfc0970aa1347600c9047238d314e245873d0d69049e0a882f7252d048e0938ac70d0a2a7458f8b15161a27cc53481230b52314c57492e3088a3aec3d48983197643d48628d2b0e52) (ReplayFast.packedGroup 6 0x258a0fac1f504da0aaaa2ec2810d2e3f1c11487650afa397c4adc9ef145a2c2c5628ad70bfa107c6cb87a919a607a44c2898b0a0a140c40f8faf18220dbc477895b106a147437180d928b951b60248470a8d7187c24689a48a3f16a4091851f0d7e1bb4a1287a9130a31d461d93dd28d22c029eec6bf27b951a65858ac515ae107c814451f8b52048ca2d851f16021ea44c28c3b1a4215f45bb85750ae251a44ac451fa8d6147aa34c151091651a2a35c50b0b52516c2c48c291a062ddc9778151050251a44b18035118e25d448e897d06963184939c5fd166e0d2c69086dd0f5641844c581cf12921f8c0cb83c70ca631542688822a1f70c3c87d92730029516e30f848d18a63b546d2451f8b523f1ca2d8c07159e2af4585841f04de0bc45ad851f16ee51ac4b1451f84de2d6c3d48985182215f428a879b0a3d516e2d48fc7180e17f42d482290eca09bc1788b5b28b62ddc95f946b8c4207d410ac30d042951a63108ed5002d516e1378b5b0afa352c140822913de28b45328ac515ae365c20f945b06961ea40f48cd3072226144c5879f1f5e31f41b788ef1fbe3a7c41a8d4f28bb012425084708a3f147ca2dc2ab0a42078c0fa8d9712e94e9e27e93a6a57f00d4463891d12fa25fc1a592bea89b2c24588872714c227ac6fa87e51bae0882622c307188a510c702873d0e7e4164993c15122fa18fa702cf4512f6187c9934c4587a60f4482c848b0e7a381435c45c982a60c3c87d8c45071e172413a80149e8b18841868f44a8870c3c87d543b9336420ca19c3c721fd50c64599082a85f1cc42248652a85b0f4c1e89058a853264c597cb2f1285509696292eea847026c04e83f097072e0c3185419802a416aa0acca51ed21fa2a00c389070e052c9dc53f3987648dc87f53ef9ffe1f9c15982bd04694f96375811f274d4afe3d589831806262c4a48537131e20c44c292371876018c4a192bf10862d8c62f88ad16660ba40c583f09363187c4d853dd8f9215f497753cb84161ccc06853bb894e18b29dcc26f00e94e9e37584850b1612fa0e7c98f1062261461d83ad039e1f3291bcc3b18ea1b7491b9028a6c300f401d8656a57f17f44c28c75253a260c601898b129214dc64e8c3b18221f8c0cb80d10ca600ec26892bf10454d1e2c68811010d4cfe1e387e6a5a7121425f423f85c208fa966c4a50f9137662078dd9077543fe03190fea57f16b45998b630b02483c3e6529d88421b743164f85899a0fe26fac7e5134e254461d89a9127637d43578e8510322e8c251829102d6132c7c283f8a48726144c5898318ea30ec4a48c030d5e3a147088819111e14dc4e48291094605ac8ae510b833242be0b681baa11307bc3574fc782461a4266fc951187638448478ba29707144c1934a138aa61492116c34f21121eaa0eec35506ae29b209dcaa90e4e2aaa091c13b163e08b44d981dd0c261bbc091864b156618de0f1827999ea2e0c6a841dd8276442c5638229161a2c543028fc716362c7c51889f3069633d4a1489851316263c63e8949106237a45b0843f03ba2acc6a892ab05fa0e4c0df8bcd1aae02c441941dd845a048c6218599029616cc2ba413b845a26cc7e386370276184c377864b03ba2c2458b8aaf0e3a09e40fb81fb15864a945b58485210a01d40bd81711c5e14b42ba89a915aa16a42d9891917de2b9213cca99155e2c5c12dce2f078a4d1c4d641dd936608b409d86ef0c26192c0f18fc727ba18dc885822903ee07ec12592a516d61214842807502e23394952848b04b61c4c35b834b253a09e43d58a13011e26145138c7d1aa2077212dd0af0fc904ee66f8b110c6e2abc7e38b17161249541e28e2f1352269c4d589ad1baa22f44b78831044235cc5308a2913d60bf483d83931ef20dac15b81c704b6083c5618bed213a110c09d513d9c5e2a8266fcce3135218dc7e387d528fa4b2c30294bd24e2495466f819712de252462a86530caa00f422182bd1046430452e510b9f8e1a4a86dc5b90ae93f1e11686a38df216346b3422d8c6e08b43518b1f1f8e2c8468b8613156626cc51186bf27ba436a844cb7d13093fb667189529f8f345c9d74df98b0215fc6a746a38d462b0c7f68613161208b458b871d0c6e2abc58e89b3211237e45728445227a26a44d389191baa30ec45e8c550cb218241028fc7077e0d040768986a1130d147178b7d134d37e63518fed0c2618dc5578b1d045a26cc89e89a71876288c69086bf0afa4f746fc910b090a4cfc82c93b52112289c509521f8af605cc8cd513d8d4608b431b8aaf16123f2458b4fed8d4608b431b8ac316222c2458b871d155e2984514933b133626546ea8c0304423c84a8687e72236110c1e688229d970e647654fc7955e2c7458b8a6113d64cec69090f30d2e184c51193a3240a129c35f815f04b21adc35d88430916229c3b082ad04c53b9607c80409a9b181c3294c2d81ea13444b68dd5111d20f635f8b368d471ea431b822d0d4630b430983c505fa20f25becc7d1876288c5e086bf16f930b630989b315621ea45568aa90e3a26144c18c3b18061f942d487a506120c2c49983fd27ba15f46a6483d9306300c3f38fc7130a30ec633839f14461afc72746a38c6e08b4351834b24aa4b32351d255138e281451e8ab1153e2aa45568aab168e2a8c351835100d229ba351c6c30f56)))) (q (q (q (ReplayFast.packedGroup 6 0x45f494f914887770eec871918b1df917267e3831d03ea2b1455e85fd06961eac4c2898318ea30ec91b8c031bb2250c2c48ac5148228244e5850b04521d9465287e50fd21ccc29285610f5229c44c783511062147e1d48fe6863b1a5c0fa8123063a27ac5148a6116122bfc5618b1d15aa17f467f895b122e269c3f287e90e26147c7a68aae8a3f0efc56a8ac317de2b942e485b30a3e38124adc41f0bfa31d461d8bbb253a250c03181e91a9e20fc47a8faf08ee234c180881f087e0ffa18ec69703ea048c7e382290eca258418e895b15762c045668aa7073e0bf43d48e9f130629e465d8bef00d22b724adc69712c217f45aa89ef145a2b1456b8cf31562365c14982fd0f5207a44ad8985094e234c95f86e296ab17f434b8b5519fe460c5068a45139e2a843d482fd073e26144c18c3b18fa22f491b8c031a420e843f490711ed222840b4815f064a07a4a6351838bfa107c6cb87a9005226144c5898318ea304461d923711de252469f902f26c21b7c59e4b55939628245208a9f156a1ea44c28983187648dc60183a100c650524b0ca5513be2af457c8acf16161ea44c2898b130631d46088c3b11de300c4a180630fca1fa416089571a9e258439a84c989a613249444957a3fe1e6c042431d863a2aec5808acd0f5226144c18c3b180632ec3f287e90e260efc7a28bef15ba17244ac861f091a269435a86bd04ea4ec49ee431d8d2e08a43b285fd063a27bc5168a65158a2b5c679841f1b2e07c40f4895b094e1b8c4ab895d1f5e51fa18ec5fd04521d943d489851316260c4c78c75187648dc4778949180620c429b8ca50fd20c7464e936116aa29147f9c94307520d2c7f3cd2107924184651c08102ca4ce25aacc75193a17f420f8d971a7e40bc14993f2967b018c0f48d4f1f5e214c597c3190a310c7655a8a411412272c61d894327e508861108d3e84d313f49f242218dbe4fca0fac12304d228a45308b0915fe2b0c58e85fd03ea2c443648727063a2b545978aaf287a288c20e8413133626744ca8dd512aa300c110869f0fce134459e8474965f2c445978b090e4e17f45618a61145227ac1b29273128a269c1108d730fce134415e81970102211c4538b54965f2cbc6c14b558d9245dc70986a10762254c6a7893b23fd0c765848b110e4e2bfc58e86c914c228a420f91b719463a148b184d1032e24dc4118bbd057a35ca0fac269163a16a47e381f5063a2abc17e8b55258a18fc1fe8571027212142458075028a052482c897b0e7e0bbc139949318a60efc35f934096ab048c2d486ed28e10c762d494250dda31120fac269163a048c57f8b090bfa2b0c56a841f03ea0c744a186df23090c764f58a2914c22abc17e85fd063a266c49d8e73110647fc5dd85050a0607a440f883f0b02036c71f431d955e0bf41cf841f0bfa1f342bf831d0c6224dc4a088531172143c192431d94c2018c4f58d4f113e21c417e839f083e1a5c2fe8a29063a07a44848faf110622fca6381911fe605020fac26915aa2c742d4851f180e516c7e38ac302462bfc20f8b090bfa298451489eb05020bc40fa8fe71a42266c49d8e7323fe2d526afc51d0a2a036c6af4fe7a8b615f45bb8b8d12f63f9c629877d0efe05442fa819d22f907d6137852103ea25ea18ec41f0bfa018c0f48d4f1f5e23d4429830116ba10fc8c1884484d3048c7e3822904d23a3c18e8a5114322be49c58abb24862bea18ec26902463a3c7e38229063a28b45328b0b16262b149f492438f5226144c5898312a225246018d73111e272415e84d11be210fc0cb884b11ee2fb46b181c7041d0c7618e826924861ea21d0c6df07421f2a921c985187649cc5828abf1286278c5108a59130a30ec9215273987631d428585a90d92337c8f6872714aa4a1c55e52438a1649ca18ec26902460c745288a1915f24e2c55d8afb0f52262c4c18949180635cc4478c7f13920af42688197104533ce6799468863b09a40918e8f1f8e08a43b287a9130a262c4c1831d18ea252460189ef145a29945858b13158a2b5ca348d73111e27246cb841f1a4e1b34a51431d930a262c63a8c11187623bca53831d24862afc69f89432881490e36491ed1a7e29049218abca94f2b3c5688a45139e490aa51c2bd037e45746f8901b2961510636486dd0f8e29644f18abf15a2107c2c08e1516c620dc482804909890c7663a8c11187638443e68abf15a22eec20f831d0a394e9e04684908a3f1e143c386ed04da3bf2134c2691dfa1bb43c387850a3d05be0b79295a1c614b228fc5a904db376c2fa816d0ae909a6136851f04d216a4091930d023e4e9c6ed8075252a51044ac426d84d2047c2d4826d29334b1431f8571090a1d6c296426d8a3e09a47e3822904d952364a18d4e84db4c3408f85a9274e376c03a94410b5209b494ad29518a509b63b2826c98a718846298da79b4e005aa3fd4b110854c3600f861f26193ce60dc85669b4f1cfc8f742698a3e16a4091826916022a9c52889db05021a5c3b29471159a1ea44c28c3b1a42288c031857f23d109a628f85a9024651c4134440d8c3e12342068da71e7151c6039858918520ff494f80bf2281517685e8dbea57f3ebc4ab4269a8ba147c7e382f100de16a495f85751a0642f40a780c728f209a41dc82ab0482092c19f52bf8b520ff4178876504520ee40fa826da57e) (ReplayFast.packedGroup 6 0x48fe35b87a3071d461605b918387aa01b287ac5c70fed3fce07d80409bc309bc6f08b5b12f13f9e06989c09f931b546af4fc7830e06d27dbd47b0a59234646889c89eef1e7c7ef4f4b8bfa3d2a2cccb410b322da43ed4f4b977227043164e05a10e4d626faca7d15a251845554de184de14822cbc59725aa1f626ebcf591eed36de6eb8c969067054c04643fb8e3a17f451489eb155e0f1417e8e2f1352269c6ea8883117a324464b83fb234a0dac05c81c7056e20ca6cec5970fad09e613c8aa89a3303948994c5396821f725ffc3c507260bf47274b8d934a509210ac62104ee0852529c3190c61048e13b81e0816f02dc091868a8f172c647e48ab08ad32b4c2258ad6824b2b8c2258ae6816f02dc5638569024a16a40918b1f161a314c2c98b8d07222ffc3c2878b023e1ea44c18cbb069627fc3cf82fd1a562acc57492d525a6294a5ffc59317fd314e05b8ac7024a2c3458f8ad90b5216cc1a58ae90f5e36dc5f74569816e04945638b0d0b662ba458f8b210b52048c58185fd0ad21ea44c2898318ea32ec6ec8d2b0f3e3d041a583a913fd27de690857d0a4d15a62da85b9262e15f42b4858f1bb627dc68c4b3da7e251742ba477d9a9e0c167d7830516b9049605b812316062c342fe8125167a1df42c68ab307222c7c1a582fd0f562f344c280cb18ea31f46ec92c90a5a0d2c3d58985158e2b649a38ab305fa28c44f98a69162a234c287935a8efb049459e83b507664ad405b8b6b16ee25e496a81230aea15c475e837d06ee0544348847d0efa1e34a499316971b2e343ed4b3d967a04925c6c7850fb92cf64088d84824b02dc0918b031b3a266c09283b916420e4440c8b15167a2e341548c06971b2c841c88819162a0ff45bb897904ee2e3462981511bbb0f4c1c74b3d96420e4491f41259b3a266c05b8b21024604945598a230d7e3ccc59e811f28e2526259ec123016e2c0c5908d9d13362acc51186df0dba2c342fe8b1f146227cc5348ad9158e107c6cb87a9130a260c6088b3c9b8b001c18181c1299936a61b883c30281049609180b71b3a266c0928b211b523ccc59b4da996ee0ff44bc8277061a3b441c681a302963bf46294125824a2c7a6cec0b71b1b338c58f4d1996422c7c7998d18824b15f40924d3d861a0e32679c2cd0711333617e8852993b0bf44884c458b2634445ffc0870fae31cc743817126a92d5623982590d4d27de77e873f1e95127663a8c7d1f6e234a089cd3b01b233344c240b78246127474780b716122b0c588872713ee044a529c593244a1e1408f87dd0a4a14b41da855701ce284e6e28a5293ef16a476989a91baa31549c24961913e45da05bc49d016e044c75785a9259d24f6a4289c88227044c05b4915906e51b2431c29b0fb91726724897e8a3f0c64677449da68e02da1ddc39306960faa18ec2fd154508862ba81f5827241ea089c58d10223af205bc12303ea02dc0898aff289a2c72089c1230eca3f1c0fa80b702262ffc110938b1bba4e42110ce8f063a295450e89df157a2c143d48985130631d461d8c0323fe0884708881902d636a218ece8f04520eec67f831d088a3aec3d480ed007226144c58983131e31d461d923711de25246018831193a08844ad853719261fa410283bf03260d040408b33068a22b45b18d21075210360b28946863b2b844e98a4906390eee4e58a41157e0c7639387e51bea5042089c0b703ea048c08981230819088636f8d8d05221f2a089cd9d04423a3c0898abd160a2b3c3648d3c84434fa46f0411399ca3a3c3f287e9194a1c9c3998a591442278c55f8ad10f52261463a822082230c244fb40b7816e2b0c0fa8b1d1612048c57f85fd14c227ac18e850b081a2b942228111155e3d344d489a7127622cc48c8dd5187622f48ff8c93040a0e84695853f1a421e7c07690611dde057c1a28915127904467e380b715862c24091831d081a2b9422285891a0609a40fa8aff077604444d489190a7e03b4183942d048504462228589163a17f467f8a61145208a43b287e50fd21c4c39985250ac22a041d48349079221044138081124a241c4568113119623ac48b849d1a5614fc088810f0f3e251c36f8a1682272c742858c75187647fc6908b370b061afc0ac8c450a3e01d205bc123016e07d43b2831d15762be450c8a5113b6103456e84451d761ea44c2898b130631f44778949180632ec87a87e9194a34ac86287330326280c3cd879f0a1221044258657103e218c0df9053021e044c19140b799ca02dc0fa87e90b920c740918fc70f521034965948113162524477898518ea142c11487650bfa32749b0895b130a48dc652898f106230ec3f287e905823fca28fc2f11bc510362c4937b21c6147a05bc5c9063a07d40918fc719ca16241dd840d016e2c2a28fc589142502de5328a2d13de16243b287e50fd2329439985250aa615843d48ae7150626144c58983088a3aec1a883c918fa23bc65d8539140602dc42590c5021e00bc40f440d8b120eec28582290eca1f943f482c10a4a154c2b087a9130a262c4c1898f187631f447789491062103452a8a1d13be2b7c53d894306a2348459b84a720c2147c778879f1881103661d8c750fd217f491b8c9d12b6250c206495b813e0264524844508dd10361df85891a0609a4285830728020e443e587cd0d7e41840ac8075081a)) (q (ReplayFast.packedGroup 6 0x46da7eac5931d7936763818d9c9aff3f543fe468b82d249321b4c4452029088605b8d7f04421a2c58b8aaf162252d45618369162e2c4458e86c316121c5430294c5299b1fdc63592b11ea953165578a23133a255434f847326834dec956934086d32c743618b090e2a18145728c7f088a251461d89510d3e1a842398369298716242b84369963a2b542808ee706d24052956c571255a15eaa5ad47f016d51a617e9014a43f0bf47bc88310f411a2e05b82210d1626cca3487510ea6487c82c546984421a2c3099469016d3f9e06d8fe6a8d351a49add34526b61ffa7f1cfe315c9529e583939b29322c3a110c0b728fe0882a51c4e30921524e62187dd0c960a941db547f8b1a201475e54458a022b72a01c3db0ffd4f762248de8a777024400e848702aa15ea9aad0850aea0a94991c17100e94b8e6a892a09fe30edc0b885749beb1aac4e24bc387d60fb4157818517851df608390468c6f128c9dd43f588324d52110cd7f04421a4a121cb0f1f0e2a52116d40314fd088605b868b136635fc116822119c64f743898243163227bc5168a6516162ac45628b1315ae2d1c30287a915ce26144c58983256225444b789491eaa42746f4843b087e1544957947308e615d479786a7217a1b1c12f81590ef9090e12183f51afe08b434589b32786299c35f86370c952cf663e8d5087eb35fc116822119c6090c3d282fb0d1626cc9ee830b00d2530c3d483f5130a260c61d88bd12a234842be85710aea2cf4239813902b23d241cc8a2306e2129c1448df51dce1a7412f8a5d13ce28943be8ad29e932aa45568aab1cc31b0c7974ce38122023c3ae4243816e1a2c6bf822d04424b8c7a493c30f46338c7f8899b077e524c12184e31cc13d269588e611dea1542110c22d1afe02dc7a48b1916162c4c38a8605158a2ac43fb87ff077e2d1c3d48ae7130a262c45e89490ca610eca2285e704413d2605b87f70ffe3d2405b83bf045a35fc6df947e9e9302dc7a483db077e3fc49504f49816e0efc1168d7f2646024404983bf0f4a50fc19b8f4928fd4c8e05b868b045a35fc30b92e3264651fe9e18ff199c60e6445f899b0f9a3fc49d153c395522ab454f8aa3168e2aaa991c09326464f0c04b93e58bce15c27eac58927cd09b643d81b4845b1a2c9f280b70c2651a43a9822d1e9e183c4d9864b13c22d6ca5a422d816e4f943a9868b0c2609b4a3489b31faa08b2307d19b0d56163c3074fd58c261e943f986f31faa0a645ad8532a8c30efc7c853e5816e1a2c309946927ca5182a38cddb0ae94f9605b868b1afe09b44d987ff077e4f9435f8cf5130a263c61d883114462ab454383a91f2151a63a8848b28d2376c2b853418bce31e2136c68b136602dca388ddb1a0609b4a3087531e9e1fce6ed92970ae1183e0a2857684db02dc3458613136651c46ed83fd1afe51fc681845b294615c4242929709fe01d40ac826d26821d4c3558f290fe6411c3078340a6831ffc3d4898b11de460c4c78831130632ec4b78985187630441df93e50d7e288c4e38a0515522ab454f8aa115464e5c9509341010a471c156819501ea0d2c93c8b64a947376c1fe85510f4a03141848040a8ff26cca3f8692a933181466652b189ce4ac2730c0c31cc215ec2578574a92738342b849af930a262c61d8949135d487e90f86132969487e90f86f31faa416e14c8b5a845b4a8400a822d20b5487e24683fd243e4c32a3fd49928e307ec7ea546d88e63cba8f7d1ef298a022a797c6051e5d51a624589a48d1735fc34552d38ff60b549694a078916281aa30c7ff268a0f6c7a7545d9fca516e4dd85b0a89b30ec4a887cb1d4e1a7c38a8a2315594ec605f8526897b12f42b8524395ae350c5734d7f816e16dc6bf80b724864ec2a20c803188950f61ee9058a30b0f6c0364d7f9afe16dc05b4d7fa30a35faa12c3d9288602226bfc0b70b6e02dc6bf806c82db06640b69478a7e7066405f4d7f816e35fc92189b3259e1ea44c5894927e650461ee83db28215056257857aa8230dd43fb9307002a356c00b80190e2625dc63f8974a8030e7c95053f38e761b9c9f253e78aea14b40d180bea7cb184c9da86b713c2192a47acc751876254447a4b8d89162e32939c80324e54f762c492869aff35fc05b85b710164ec6036938587ba0f6c1ba9058a6b70f6c82c535586061df290dc34f13f5460e52a895b1481366e00b801912b135fe05b85b7016e460c6bf48f59c223a1440c86c90d5e00ac251839102d60a441c38d4f04b223d4350921b0d492efe2b58bbe9aff02dc9218d9b0b6e16346bf5347956a2adc2808ccca6832aa45518a9f272e34aa99ccaf91576315456e50f5959e2b247168ab49e730f746c0d479003236026bfc7f70ef235fa789c3752671366e05b924321ea16dc3d4898b12923c4c5858b01158a2b9c6cd8e2c9e2702dc3d48985187616dc690857d0aea02dc9218f1321ea1ea44c28c3b1a4215f42db83750fee01b43bf874903464e242fa80151e72055287ac5b718d643d46df83750e923472789c0b70b6e490c2c48c290ae2438c29680bf0346066478987fca6731fdc036874925a70f747a752cf8b8e43d41ba806d0e924b2668e8dbf8b8e069c0d18dbf0af54afe602804705d14ad61eb8f4501154a7e9f392878aea02fc29652738e761fda921c80b016d10d630f848d0869) (ReplayFast.packedGroup 6 0x20243fb871323be0efc7288935113640ce5438dad15553d6e7ad8a8c91373a1417e903318ae2a24546889b152940ce1cf82fd1eb614047678abf0c0a487a7adcdad15c13b3e2808f5b088a405453e4e859d9e3a1249ac8090fee477c1ee8b9d05aa1d4476589b1260e4eaca00801523760bf44bf89751eb624d27aec7f70ea24b4a765c7fb0fee3df495146b38d66538c11046b384420bac4d98fa104420bac3438787273e1e1c11082eb13661aca44dc60518651ace343944f0d6650742808f5d1136271c51e8ab327ea28145438a9f0e3a184c7b88347075230cc93786bf0db61b64325943b03c622cc8b4489b8a021a1c028839f00123b2ca778ac7153a15941af8613088a0d1c1738b7d1196245c1f9889b0a793d76280879d05fa271c51e8ab3140a2a1c54f871d1ee20d1c9378c550db61b646ea943a9d970e7c004945f158e2a748ea8a849ca32ab45718ad3152e2b0487e8a7e9aa737647d042eb85d608842c48fa1295a4a7a175c2eb04421e1c68e91df10121ac635887f6927b0bf47ae46b18e261ac41ee83db127a2bf45668aa715762b7422282fd0a02405457d8751266a4eac00a8958927b1c4c6a98e510da624f49e74e518bfa2ab4571939b158238b417e902a9aa738045694d1d9a3a088249ec6d30bfa288c4cd8995127639449a3436786ce112ca188ad9236e2b1a1b3cb1b15a62b0492a91b685d708843c382eb1d1e4ef41b391c5087624f45808ad7158a536c8db493d9496288c4cd89951276300c6a9893d1605354e6a9862d15a6107c5604367aa12292c9de93d324aa049457d8afd15760d9c56e4125824a112c2b48ac1270646da175d0331d9610e4175503387fa1e1ca7294452a1231b65258c6d1aa62b3455d8b0315ba140490e4c6d94962b8c58d89e714ba2b4c9cd8afd158217f420f83c505fa3d648b28c6d26d6269c36f84a10b0240cc20a544587fa15c43d280970c4215447218040a7e71acc9cf8a4b001252e458146b3a84e2c6a175c2eb0d6534565718ad315fa345456053d3a7a62c0a359c57d0f0e4ef4747822129c64fcc8aa8a4b05fa1aca8aac9ef14ca2c645808ac515ce536c34546b3949645543599444a9b72c6438e8b20a9ab2bf438e8b028d6717f46a9939b22a91ac64f78a6516322c0456b8ac50d162b9a175c22129b615f43c3835d1bb6538c2c794d529ca1e942fd862129ba539c0759505091615b435886b30192040c6de821905d60b5c1df8c6d2a1327bc5328b1916022b5c5628b2115ce1c743454c6d949634844cd899518060bf4441939b18da3d02a82d2ad0af60cf419f814f04320f7aa73c35d01f22ed42b2833f0bd6091409a54e586120c2ca6e5243a4862a0aa6dc7870d1d53564d893bb08bd50c692a871516293e862c4855f0a4936fe00b93e291e323c432944d789ae12ac27f43678c0a3c844a28949187625444d58ee706ce1a8268ed4e10f661feca6687f71b7e3e8416a8d1ca7ab107c563468b8a02107c7169163128a1b5c36a868aa7a72b64563841f27a548762228cbf9c4e3dc42d6871d154e294450c89db290a0e648fb8e2f197e3adc36d86d91352269c2c08dd5117a353c32c921d06d54f3e5518f0ba31a2a7a700c6d3154243d47008a229aa71b4c2258ad91aa62b1a765c4850b1615c2742cecb1515292e5258ab29b3700546cd4d53a79e3942525d4db15591e1e5258b0b04421e1c65782210d062c343448a55143a277c5498aa9259653441a394309497088452582210d061e1c6578d53160617f45598ac70d122a7456c94e31e823c2a6a9c2211496354c56b82210d062c042fe8ac515621a24a718ae70a02540c17e8e849aa708845258d52a1fb0bf4a6a4d538442538c34186891aa6276c50c8abb14a22b345538a9115ba140417e839f290a0d1c8418e731166220c04283211fc2181c87e4f5ba3aa431a6a9c22129c61a0c34485fd1aa6271c51e8aa3150e2a849cb8a05153e454c222841f28520d1c1d48e7d197a482c2bf943a9aa717f43448d5315124d1c7ad4d538d124e4c1cc85fd1aa63c4e546834705fa374a6a9c41f073217f440986890a022ed478982fd1aa54e4e4e78a45141a2a2c4de8347078a50c2789ca6d1e170bf40f78e8590a624dc5dd4c5798ae2a323c3c787102608825deccdf128924f649e8afa8f0f08845de85890abe17bc2928787023d2ef61108683177a2aa457c8b05159e2af4585841f27a92ef611086831e261a24a718e8f27e62ef45738b21162627bc5328ac51602140422293e9083e321c32986cb0d9a2514345cc110d1636aa5decbbd157e2b1c54f94e515752ef69f98e8f177a2c0c56e92cf272252142808445128a3adc4694bbda7e6107c5de8b1513c6288452c8a9515c23a9ca148501088a32f474286dd27260d1ca1d4e859e5a47425dec6c9177a2ba455194c523ed2ef620f8e85126e2ef4222888f1e154fce56b8aa115a22b3456c8f3927e55396a5a93f38d9247da9c6c41f2719292e2c48c290abe292c9f985288d171a2c28c54e38ab2538663c8549012e4ab2a62cae90e4e2b82a5acabf0e4e2b1a967d38b16053ce6568872715b13c4e11088070ff60dd43fb87490ef2047c78993e70b22165479c4b9f973e288a789c221100e1fdc3a4871306ea4b3c3fd86831e260f749d593351ab64c1c00a897512b225dc4bf84450d92))) (q (q (ReplayFast.packedGroup 6 0x34162848d6a895312a45858ad71562088417e83931a0a3b2c5418d1f116a22bc4a48c031cde1e2c5904e6f90123d74a2c4d0589522ac41c982fd15ae2b9c2808b0b050a0884409927d1d962a6c54190c71cfa22bc589860510a532766828e7c973715946bc497189ea1dd2358c71d23ed12a6142862504421ac45cd8ecb1cde12a453789c7147a2aa45508a05272e2acc5568349075225c43098569133626a48418d2121e23efc1e3857f21fd15a606c8e73116631242b4832697630ea41908a17115e22cc36c86db188250ea4b8caad15522aac773899b133a26547398dd512aa31046248f2117623d22254c399173608841428ecb1cde1ac464e861321463b2c17e8f0b00120d743e087bd0f4a179c18483fd12fe12a44b84f0b85fa2b642548a849d97159485c4c9d87323b2c64e8f0b27363d04a0d943123ed3c2e17e8c9d1e16002492a835d1c5e1f044d489a70aca22cc8828d1f14f9295e2b28a56993b2c345828b0724aa3272785d3af162a52644ca4ecb959e2b645698ad11e72327636191f69737202414282210f7a1ac41ae87bb23be1fdc16a83dd0aca0d143898c9d17362b8c98387511eb532763fb8713155a3b2c8194b9b87ba1fdc16a822107322e6c309875121464cd48dd93ab05fa12a44bf4b9b87321c4c7aa84dd09c62e6c7428e970afa327274bc5f5215e15da742ca7f14fa36b45364b9b9d0a2b4a358c28504421d944098b9b1eae49f43de83451cfa39bc3588aa913be287452a8acf161a32bc53d4e6f95922a8c4e98a4914222ba46578a748d631ac451e8a05272e2acc54f8aab14de2a1c09d8445008e181465e888f1c8e30cc4a585ad1d6e2f6c1e38a028d630e643588e6e9cfb184c37386450c8e507c85346b18a020e6435882fd1a3e22bc45988530c0a2c54a3e8d1a8d632a1417e83c50d6139be4e78a45141a2b6455a8a7315160f148418445008e22cc4768dd5111e11b473f8ad1081e078c9164d7986c21f0a657c3c520551ac654289bf13fa28d453e86b121052e6e409822123be32bc5cd8e6f06ea1d242b283dd27564cd4a0091bb25424c1c00a897f006625dc68f8501115e52646ad4d058c261b9c3228647283e07ec0fb92a4895303641a491890952298a65fd41f13c352944f086ba8d631814441456983c64062142c2850ad21ac48e2843b0ab22c045858ab104422f1c636cb211632536c7c48c968ad30a1456b8ae70a022c2c58085fd156208842b48b2118da39f43c54c6d95ce2c045858813158a0bf44fcc5010bfa35e22b4c28516162c0456b8a6513de20243fb8713158a1a2c58c837525a50a1614289f9238a15642a5856918d91ac62ac854b0d624712636caa914961ac640490788ad30a141108569159e34144048b0d2596404c53d8a55143a277c8154569850a156474b428593f215a41428af915fa2b742808abb088a1ac44048cbf16050a162b489f9050a2aa48758a4b154620243fb87131e150a162b489f9044231b45838adf157a1b4c1cc8501083e492451185810afe266c4ca893b1ce622cc60188bb1fde18b43ce8f1310122c347b892cb223646a41b585ad050a392a789cf130aca312453d4c6d93f21ac44048c6c8d6327e463686b123bd40ae1cc82fd20fd3c4e3e1835d29a13a5e4fc822123aa202487e87c09c0320243dd456993f22b3c5668ad30ad22b6440487f70e2638024fcc813044227e4682c5590f7527e68158e9706ba0d7c4fc8aa7272e2a1c53791c3153d27e6815835f06ba3a5c4fc8af9189b2b7c5498a7b0a02470c55e49f9a0560e641ae8e97189a276c50c8a5113f22b74548850105fa431c45788531d1e32bc581948520fd313640982210f7617f4815839906ba3a5c6268f131a093136815835d06be3a5c1a288130f4e08842808c4d1026477c657837507b60f749d59411005a4cd400a89450066441274bce971541475611087ba9d2f0e645668acf068a0d749c98a8b05fa3a5c56c86c9195e2b428e6c50123870d34011502b844249b26bcd02b1af1313617e8399189a17f417e91c301b20c8445a88af1166252442993471af23d045248a11078a420a8e1c2fd150a27f451a8a7114ea0f148418dd51af1432e83990cb06d943f61ae93f2a1a315a4566507f8692036476dd0d121053b3e2808ebd9e9a39f67ac89a69ca30a9403a4d798a0217f44278b75083e38b49b5862d0e2649aa68ec34d150934562fe841f1269183e68a8b0685d735e400e94a30af50886110860f05d524d683f8514913717f449e4787958e2a747a091c28d67107c73e460f901e163475e44db85ce1b0476d42eb84420bac26d89b31f41136e3c382eb044216242af8fa121c6047c25d84db29110bae1758b0b15521e1c58382210d660bf41cf889b13661a1c549834723be20241df87f70e260b543078dad1609183e30987511ab6183c32581e305ce4bb244dc2eb15522c2c1cf86b304422b3c57c91df10121fdc55e841f11361d44a7b8b04913720243fb82d507ba356a359c2eb159e1e1c1758b0d155208843598af90d0e0022359c2eb16162aa43c38b0714aa28744ef82210da6288c4cd893b1ce62af4a71841f1fde2b7c31681f10a02492404285190b02034c8e642eb84420bac4d98fa10f0e088417586b31a3a1a1c4d98809176a226c5588b1915ae2b1454d8ae71eba0bf41c98ece9137) (ReplayFast.packedGroup 6 0x349658186ef162919463ce85b70b6a16e42d48e4f0ca2277c52a8d5b161a2c2c15692cb234e46a43f4857f0b02269c61d88bd20e6481442188a7039919462d485b71c9e1e6c2fd85b50bfa181461c86511e9a002469289a90d0e24646bc8ae717de2b126bccf4d134e30ec51186bf0c8a507ca478b0f15c2333e7138abe8ca3393c5748a31163627cc5348b21158e2fbc32889171876018a61ccc391a4a1a0c64e947d15c2333c55f4d25a90a2b7455d8ccf8fd22f445f74c399606349458a4b9986ba1f0a1ffc3fb0b6e16a41ff8acf15be2aa47678b0c8fdf1a246bc43ff87f616dc2da85b90b521fbc551939725422acc55083ff0b1a203c3eb8a9f17de246c4a48b99199e2ab25ccc6bf15420cb43748aa7027646321ffc2ad147a271c5028ab1153e11145f792f3197a245c48c82ff060230444d480850fd23b4c1e48827166623f440d847708220ffa3f7c3fb0b6e16d42d48dd7101e16343eb87db05520e4475583b702ee38ac3f784ff0bf215945cc87eb85fa2ba45718a750e3a347c61c87ea8fdf2b2456c8ad3078a1c743f789a91baa315455a4e2b901e16343eb86bf05fa0cb43748e2b21962ba455b8add298a0f1420f87ef1e5a26a2865c50111aa234c46b89a717de2b1ca5a87ea9c572b34715927d1515375e1fd85b70b52432a5ccc2fd0a022e6422293831bae2b1a865c2fd1c9e432c5248ae913a6284457391a7078a0e4c2bf85811e9a26a44d388b3110630ec45e85050a06143c839836b064a20fc0e0881ea4d7347c54250cb8a020bf446a88d311ae269c5f78f4d158d39a668f8a789c9f0bf452289cf15b22b5c1c991a7078a46a47a684a7134e30ec45e90ca9a4b1a0c64e4bff802a00645ff4807802a006400b8974895312a44034c25a3763df453e4bff802e25fa4fcc80d24f924c663e8d1e900f0e4c17e8d1f137a29b23b9c80724f9196e1508794865b1a0c19643fb850a2c24110865b0b1a0fec2fe860515fe2c447f890851d564d521fdc65b0b1a0a1455782fd15ca2b542808b0907f62bfc3518b170ee62c4437789c5163e3d6438e892b934e38ba3b9cb17155e2c2438a947f11062c7c4d48e2e87f7196c3e28285155e2b9456a8b0914c227ac1108773162e0fec58f8f850e261a2c56143fb962e2abc1c9800507f523061e28b1e8ee70bf440889f91585196e142865b0ee62c7242fd35b0ea641623b9c2851612181458885fd155e2b9456a8501145229844f5885f162e194406d85811a4a018a328c6090c0e18142fe850111821b6c17290f3133626744ca891912de22ec328853d0a721dcc358892a8ee713542638772925706542d8892b126221cc41380b3078241ea328c65100c923061c982fd17fe15fc42788c1115e0f146124bff87260bf42808d21133626547398919117640b440f88751146531c0598141032214ea460c39305fa140442788251a9e22bc4598877113e2d7445d8cbb1336531c0599037137649aa42fc28515fe088464e484f9a9e20fc5ae888901a60c84192834703e51e869c287fa8cb70a1456a8aaf163a0bf4572850111a6245c42789490f422304429899511060e4c5848a2914c227ac3e58d2100c61afc2538e4f0eca53ec59c90f126762bfc5b188251a9e20fc309885f10ee227c46e8bff1cd249ac22484d51376196c0599081038e531a734c2fd0a02234c48b8d2b1cd149ae1c987cb1a42129c17e929103220f0c83d4e6985fa140446989170f422304429890917323f9422380b3084a41ec28c83c31cd1393e1428aaf07262b54572850105fa214c4ca87cb1a42129c35f8063110626a45848b1724d62bfc9368b1f078a50243098e4ea4db140417e88d3122e28a453087e1158649b45f752918b6224ac4988b63104e0f04839526d91a6245c222853d032a213c4a48bd51866195c15f8dd0a4d728a453089eb0d921b7c5888b6324d62c7c7178f4d0e6616b465e8b32a4d71cec40593850ff9375e38e8dd6a45b3c2c57f43a3a1e60e8a050c6c101413f664078fd881770c0405d50a78eca429a90fc30b2525342e9ab8d0a9ed71d2c40487f70b6e18642e087f90356321433a8d49059a1af49da84b12535212626a88488e5b1cb47b54e79a3da39e2881c09f220543ee0a990faa3e302748f8521d80de301a29ac5ab0a693f662af8fd8997b112465e51d5811e4faa6dec0191b7943fe8239304a1fb05f497e45238a46533a875c30d278104c698c8130a173171c9574c3187aa30c2531c2fd14c502ee28280ba9a33158468c50af8ea64ad2853c64f2861420617e9494a0ff154ca4f437f86fe0ff26c3c61d1b0d41e62de933ca077185c9484db5869e36d2473c22511cd3cee3108f3a9f0b16dc90b4497892e3e122a1c4e50a8540ce049929887f3125c1fc46fb8c221bea815c37b28c51fd63fa9314a033100c840400d8552003280bc09b013a0fca7f8c6ef202d3ef63908d570ca93e7e38f8b329f1348046c489850c0e30ec63e8d2100c63544190857f0526034c81d88169eab02b4a634f499f3e2a0a785c6130dde191465fccbf0c8d0a16142880f1e153c4e1e28e2f1f7a41ea785c2851cdf16346c287d705523fc2196c80d20421be419687d70c2a2dac15282a11d364dc43cc4bdd864212a666688ae865b367437c8cd0850b12a414282210ab21f042a5832d020a2f726b5c32d0f49)) (q (ReplayFast.packedGroup 6 0x375c1df8e4d09f60a8c389873d09c63a5c2be83a905ba15ac56c4e7d95ce2b5c5808ac5153647345414e4da37650646cd9307100e47345ff4dd7a1b60c1c409944302120d0c6eb82271a62052c0ec84fb25320ef415087989c3b02946dec81317693676179829705420e1a665c09126e21d8a4c0c0a512eb204c93e45c9854e08022b5cf331e61101600f8f9885ef17d4885857485a32ddc138826726be022a075c0a50d063abc4098dfb0f761ef473e82d10b5216d42dc85d501d60f4417b84051c9a3872202c3071c2e0bdc30a815321c23922075cbff01d64c5a168c0a5102637ec5da868321b60b4404984fb0546138c74b858b0b1e376c3848799053e3a6c5d7840508610b4605290db0d06204c6fd8e7d27be0efc1e88b51003200544bb93171ab6201ca09930681d7006400a8017260e201c6ad8f7f12ed02963d3832d014a16d4168856b0b1a376c07583071b7a45f2075c2d11bb602942ec858f0ad6175407544ab8c2609bc8cd86ba81d70c1c66587bf172a45f4075833101924e121bbc56523921a3c3dd42d185a202942d485c9280e0ddc66793bd095645521bbc5c9014a0b4440787db0fae2ed496a84b106ed178e183835d1b32321419e43779c923c742d4940724aa0c1c2dc85b50af20ddc19e834322920d1410292af270200b49728c4c8b930c1c16880a50b6a3c8c2e48dbd1c2e39743108e4929b91726407929289574584a8642d1814a16d42dc85e305a2291c6ce89750b52501ca8689a91baa51644d38c3b166e1afc9aa92551d0a0c1c3d285c90c2a1ee49c28e49092212ac038916692eb02942f18a470b523674a03950d13523754a2c89a71876495416885b90b6a3a1459b86bf26aa1ed42e4c0a50b523674a03950d135239cc18385b526fe1e9430a85c9092239244ba82f68b9301cc0fe864d081e507c2e48e49189226029aac30726fe1e948988615012a411c2bc83d119e64386248917d26a936761ae8dfb0bba3c7a168c0a50aca4d5c02882d08bc7203c6ce87da85a31594665835f0bc60b4409a460fa7061914258807483bf4d9434f412594f629fc2258a78814b4e4c2cb80a527a64ef409283bf279d049670b9393014a284c2cb93d30eb20c1c667915521b60494a6e81df03b60e3c1a193c12155049692a93bd0812102c2bd85710afa183c3e4899b133a37544b790e11b5e4e440928a92a1c30d748a4833d21c202542f48bb4a727165c05289629e632c345748ac7231a2c0a4b1c3071e464264a6e8153288615ec2458dbc814b4f7c1df93930afa165c052937f1c2e17ec30a896302a615ec23993db0faa2c345748ac716362c54590940f1e624d9479053dfa8860bda9e7d2550fce26a44d38dd518762cdca2c53c186be02529c9cb77014a4e169bf8e1705ee18544bac3bf12c725dc4ba89631302504c4bc42f7a6fe0c1c70b861505ed029630980a50b1e376c8cd945504de50dc9bf848b0ada123491f944301161d821c2c96907d902961fe8b770c26340c2ba92ef26fe2e541c286f301494e0e32482a70c8945568aa8b0aa6e34dac0a8944329f202229b5c08f012236929abc3611e3d436e0a8830707a645f46ed90daa6ab01c41de4597901e16346c28597076a4b5425b8b8f0bea17bca798565037549b69de926d15f94d1e1ea87faa67b0b4c35e53319e722b3a70ec30f02a600540648cf302f6387298ec9e3144229645b2531993b628645288b64a523011402085509f1f04041af92911f1d4c561ef945099e733cc1c653058f321e3c16482f2a5fb452c8415099861a4262979cd3105e937ee1ae8dfaa2af15ec8ab8574a56b2c4c58c934315354abe9ef8ad2a54b2c345818b1b153a2c548539342a4131afc3e992089fef0c1c1e88ff6941f283c4474dbd87a20f4c6de52a38a92025c2b8529f8592095294cc2a907794a4e2cc8596a523321419f50138082010c19f45c58aba404c0808e170b8a3bd42a6526d95f22a4458094eb15f549665668ad315b22b440508a8aa45b49543f64e4f9c9e39ea667cccf159d1c36038806f0e191726256842b09721722868ce4912f1432e325811f0c8d0dd61ba8f4e9cf734c482383071cf509ee8be827aa15f0d7478f50ab860e0cea6a6c4471a993ec6207846c85a3385c07c82d09e5b17341ec87fa9b3b367496a4d99860e366249cc9391bc93b3e01e80390076465a2cbc5970fad3af61ec8ebc9c5738ac187815324b13af60a894f91c9f023c2e694251b4b12346d24e2b8ea609d4857861f091a1af26ebc307067a3ec41a14d799fce0c7a667d0d115b130e6a1987e88ca3184c85543fb865a0fec2db80b7155e2b545728501161216a432885fd0c0a181c3048b11245a2c7c1e2839305fa28a453089eb163a46a48d38f4d094e16044d489a7116630ec45e9073109d194675e8b1e87ff0d6c998432d87f616a42db83ff0f3a0cb455485fd0c0a181c3048aa715561fac5588ab3154228f44e38a0518722ab438e87e51352269c4598c3b0ca11fae2c6880f0dde1f5a328c3a9166e018c69090f1094e213a196c79d0b6e16d42d486510b1a203c6c287d707220aa475583b702ee0cb43f58acf161a3d344d488b31a3e29ec2b2931c8fd7203c3cd85fd0c0a34946bc84ff0bf215943f58dd70dde333c5874dd78bfa1e6c57e8e2715750cb619680871d1d35e69cc86ef1599) (ReplayFast.packedGroup 6 0x46e2732c5cb1911086e3a7821a940f1d345034e1d88b2178a218cbad1f3207f403984309c3308741ae8f371d8937de40787ba9baf1c5c5709249157d36664078e6e9aeb2ab45438aab1b5a2ac26aac5c5080e178a686c7bd0bba1f0267fc74f0d79337e2bd857102e64eea2b6c3d725b9136e1eb928c84d31d54229866c83b7010c8ef826b0b6e2024084cc890ad9010e13580431c2e186c30e8619021205440d58caa821309ac084867d1c2e184430d80430b6616d4765856b01d611643a282250ce504261358e1704d21a0430c861b0f46010c2d485b509b6054c00a8cf302a6005466f83d11302076c8be810899bf203c2c692d5199f2e3c72444db8c22187430d8d75257200844bc84db12b109a61358e170c32187430d80430b6616d422c8269190a1e5c339426984d24b1c339808b0596076a134d3a5059e09a2655c08f01120c3c13d4c4d9a1a005a5decdf70fc91c3e7a0870e97371afc7e8477989ca13a433645e18e2e2e9a29ccae3273614e213dc27b071d0b1616482c50cdd176e2ed85e10f75175656c8b1b162a2c0c88b8ac68b2f0b2c167866e814317542ec87ba808709ac70b80a1102619f43dd85590f7a165c30c86110c3a186c3d1877912c6116497d8d75008625f44bc89590ce61c4c66f89a7121b35543f34779902619f4049808d0e8613eca2182a3065e0cc46cc40a184d6385c30c86110b2e4ef430e861b0142258c6ba808b011200844be897912b21d7c4ea92c719be1a044b58daf283102862cb826b1c2e186430893bd0c3a186c046815328862ddc2bd83bf0afa138c26f87790d0202845de8b9b0f9224325dec0a113d22ef48bf4b9b932a300c4ce896f277a2e6a3bcc673065e1ef42f387c08143028465589e9277a1de458d8e6515391de69de8c4d166e266c49d8778995732ac665d2b5160132ae9de8cab163649bc54e4cab8fce456c4d34c4da77a4582375c6eb15a530e622b91c4977b27a492c93bd01421f244cd89951276300c9b68779083e07bc5444b9b8fce2dbe58d8daf15392d360a89156942709bc37686b68ef349643f389e90d5e1de24f4cfeb1605258e0a9896316ed26060388f1892c7505470c49398bc632145ce866e904333cc87d479785aa1d7a3c7c043008a19c23c3c4e309be361a3c0c019002e4a423bccfef157d1c3e56c8ac7153a2a148e18b028dd71c5c568462386ba3c6a2f1c6711e5219b22e2c4e309be19b22b7c66f09ce19c2142c6111c2d09ae13585b7050a0f548ef456d87b20f5c73d456b86ce411c2f1443990261a245cd436786ba3fda135c0a50b660a1413585b3238a025c2bd88130ab2385c2e28ef5221613ec2fb426b814a16cc14285970ad6333c8e2843b0ab24a8c2be856f277a09ac1df856d08721baa135c0a50b660a142cb91c5087615ac2ac92a30afa15bc18393bd012e15ec0a98ddb04d6188c1c392a50722495493682eb0f92266c1b38ec68dd72c341b38b028adb2c849f4856c8c470c1c70b835d02221024809456f814a16cc14285970ad6258a2b6cac5161646dc580456b8b6647142ac88210a9504960928a828a4306742fb445f960e2c3c22ec6050d4102865908b0116322a6c0508b12887339ac3ea432d8032005c00a802129f625da175cb0b16022c6449c8a9a855753f4582426983b6022a084cddb092204220edc30f195502963d380a5065904261be8578805b00b457d40eb8b6a16e472640a583b6029440980eb059e0b54169845c81d7076c1e8810903b6024c22f80a501d6204c15584ed0bb61eec13480eb1d1e16a44c080a510260c1c5da87bf068a284c78e8343040a0bac5868ae9158e2a748ca8a8485d74e0401692e5189a2b3a155c10903b6024c22f80a51d5e03ac409852104d23abc4098307176a284c78e834305960b141c3838f05561e52134c27504d210e49ff923f02a60baa290c7970f1e0b0c176843923321c3c94c84b109760e1c29087a3061a15ba21cc6eb1dfa10e40a5936705d511761838bb506860bde04a838e8213076c1e881db0126117c05280eb28860bdc9d982eb014a3abc0758e8f2886076c047898110260c1c5da8e7d02120d0c70b82050596087c311840b070e15c41c8857d0ada11743e6899b1baa15ac9c88acf1e7243d22b5c93b1baa4e349c8445d957a2adca5a8abf15762ef4a3342f790260bdc6ed826705da1e540068b4c85d73d144d8808a8557052c94c41db814a3abc075898116de15ac22e87790f021dfc38981db077e204c1838bb521b639f472684e30e7a3a5c747857d0b16163c6ed82eb037604242fb87b9067e44c40e881d705560e4416e856d95b21e1c581445d814a3abc075898116de15ac4098307176a436c72684fb08ba1e5417982a100de0a5c2b6445d89f63abc86d8813176a0c1c67f919908ba4a642b6c1bb071a474c2b689e928a5076e0528eaf01d626045b78813288630e46658307176a385c084834303b6089a61cc0a51d5e03ac4c08b6f1871366e150829707150bde17b85650bdd11767798b97003e005c22e945299ff487477e4c39a886204c1838bb521b63674726810909f60d0c17b8795044e00340ec4b6f8b5216d42dc9375002a3d3ca0c80171b364c1c4038bff1ab64c5ca1488c7006a24742fe8b6f17de33fc2bf8917123230ec4d48c388ad7029475780eb1302387473e881321b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dba7bfc03d007248c45084f1d883e33ba5cbcac3083e2bfa505c09314162e5c0454f19953e445c5534ef3975e07ec03a4edd955a1ea403694a713053af6a11844116c60e541f54e81872a2d8a733c4072239395633c86110bc5392601c8e8096932d2485d4e4395aa2b4456693f915ad372e364922a9b4b2b0469f8afc8b2b1f6c2ca87d69b032b245698ab51e422b3a660c14920d9137e26f857a972f0f6c10f830906852e3688a8a38967f0d2453143e38ea6500a0aac07507c605524bdcb01192a2c2a42fc5330685137e26f840722ad0cb66718b8c865701c4240808902a90b46168926283bf0f640a8917c83330cb47a74121962617fc58040bf8c361874045406d824201b439d85b724a501b62c4806d0b6e077c11080bf02420cac42f897b0331217e09085b70b122cfc19580bf10bd25ee1fe85710aea12140a2814f00ea466c3c6897a92c7399c51147f39d7a416205fc5b7024202fc39d9252817f066409085b70b120ff4614806d03be088405f87f3029e1bcc3c68088817f01b42db81df044204840cc86130b1215c459f8da5185202fc899856112c61d4c3558f4f254246ec3238d3b06a2078c660898492c716dc2c4857103be30a405f91330ac206648fe806d1b4a048459f848507fa142c4b187a9130a262c4c68c3b18fa23bc6379183172e005400b92a1237600848798d2114460d448344b978c2647bc8cd8149212e022a4b1c6131e9e47bc8cd8149212e25f20efc5b70242162459f8c291c56258a0ccc5b70242162459f8571090a13fc61481df033217c42b083fd2906437a0efc5b70b12077c5cb812083bf04842c48b3f03bd35fe7068b3e972f0ff4a419286971b068c3ff4b799dea32c432249af9a0a234a1f1c5930dee541a0efce2b1cf505b60bd85c6824316dc03685890ae2025c83f85b70b1215c42398da500da0cac0908ac316222c2458e8ae502da2c5c40587a082db181438a86c303be3c82090c1210b6e16242b88c29135e202c5c684fb1d1235fc3a4816d07c617ca4d7c5b71b4a04842c4857108e601b42858b970ac22de49e193c914b22c3c9748cf51b4248044c2898d135e1b6463e8c6f29152de69e193c916f218143d48985131626344d78c7d289a23bc63786cf0da2460c1a5948a96f30d2c5bc4b978b1244cc2918524971b202c61485892712149e2fa85612215048619585b70b1230a42b88151060e2e4c1ea84e3292e3ca419d914906860d8c09085610a4d2de61cd8b0692c7054473d478d8c2e07e432345c7988601d43ee82a50c8d11361be8b970fb90a9e22687a884af0bc412b82a70f251656760913886ff1ea44c28c3b27a109fe8c787da80db01b413f85950b8e0dfc2c48ed90c322cfc2ba93e70346164449c437f84fe01b42e38ed90b2a0dfca418589290e30a42a981a7276116563a586190b8e136c5c68b7921fd11462e3809308ae390c22843359602396c54d427f80da171ca438c2920fe030c0d0845708aa2eac0228a0b277e3b32036c06d0b1216dc6148b3f07fa3b640d18459190a372a036c5b700da1e3430887a504fe1d043ff83350cdd09fe13f878d0c221e9403685b712c62e7c2b8857b0b2a4b1472a9383085a14ca5cfc6110b8a3a24322870d0c1d09fe3c6861100da16dc4b185930ae209fc2e28e888f1b01b42db8963065616246148da50ae211cc87193e70ff61ffc40587130eaa4ef45d1928712d626140a7878d0f522c5c592cdaf15311e363c2878d080e2c9252fc7ff07b6087496384df0ce51e363c28a5f01111e1630d861d0111039e1a58bcc80db162403685910c221e942db89630aea031c943852d0a4a05142b080e68b2318f408f427f8aea4a1c0a2949280db16dc4b18b9f0e825104036867f0fee1e343c2811f27ce16549628591230a0f746c0845100360ee413f4cdf90322aaa5cfc589065616dc4b1857108e6438c6d293bd19be1c4c5d189850f522c4458b8aff163a2abc5cf8e3697474ef461d89511c924f447538ba3278d392658c8b131c6e2c026d2c8051fa9337e9f387fe979f0ec483049638b6e258a134c61b04d1258e26d8b9307aa0c1c3aa93271cf50cde5888aff0d922c72195cbcf0656171c5d9915f08ae11544b18a0b16e20cdc76c4a0ba55a12448ab80712179258e5e785c722be115422b855526ee282c4b18f3494172f3c5b8874b0c324264715830f1de6282c78e8da48f73101c76e45cb8c361e92195cbcf1e7247041af835d0656184433c90a30f721e3a195d1c1179e3e848718e490656172c2e693ed19be01c42c892a729be51e43db8f7e99bf10cc66c922f1e390cae8718f192906186c66f93350f4a1fec19587b50ce139268718bcf1e72385c30d8cd9290616442e585cd1c92022c73d4f7f87b64b7279cc309171509fe13f93d688a3114488e4787843a0bd2228c4510f0e4e9a798ca9b16023e9c5584bcf90122f3a727c3d51c5642647848e4e9e5b0d241a38a6c9e3b172c2e680189e331004a414ef38b961d442458b8d0af6187c4194ed7802a006401f4e97877e3b5a742d2f31e524a7a5e7cbcf1efa3a1479683d51e1239ea742cbcf23be3df41ee85b70fee08843a887bd002a0ca4a69911c9cdf438c35c90e310561af25e7cbcf0b961fdc27194c2979f16247d085b7179d003e00790d88f7310b47cc87b9266539ae2c987db001e) (q (ReplayFast.packedGroup 6 0x41b454a41999556278c4058b0f14b201b45688ea70b6e1eb47808da1130a263c36986d9187631f445e883100c60e8c41f8871113e222489c81991b8a1d540f994610ffd06667538aab0f8a066489c81831b8a0bf41908fd7298d08b60ec880b03be08b455194c115c508b60ef81d90176117c1a5880b00da2b4c55683992736279c5128a5d0f8a1f843d68f01130a260c9de86cf0da230ec63e8cbb00c6353c428822d098214e42708b070c0a44142238fd489c3202c4f38a2514ba01b45698aad0eaa41a4270422d873201b49cd89e7144a297456985b720fe1ffc3ae822d09c32a5c17e8ccd0642034c653422da0da08b222fd3a903bd07660ef870d12e60764582834b00da2b44570880b161e1ea44c18cbb130a30ec52c89e309821f840318da10702353c4288abf07372fbc22f91c687031b6491041d983be25cc40581d915be2b8c3d482d385a626120ecc34b12e6202c0ec8b070c0a279c5128a5d00da077c38684c11746140404880bb0b6e1f843d68d89130a260c17d8c111876254465d806323f213841c081bd1a9615fc1ea8b9311ea1c4c1cd86d1107e353c46e88510a7211142238cda8a7314e4919845f832a16c21cdcf0108be0e4412c8b4283b3077c386839b068a0f545948d170b6e510c70d8ee70afa0e440ec838087370e6c0ef4ba3939e2b3c56986c30e2a2d1c3d48985131630ec4b790f492e71c343aa85b717251c3640580bb0b6e1c343ae90db1cf51c3605d8e7b0b6e0f64a2187851c2d0dd60a885b71c3615f42ba41df817616dc0ef837518d61fdc6fc878107aa4ac21bac0bb03be1c344b985cd06ea4f224b9c5b71cca4b4c3fb470d8b6e51fa0efc0bb0b6e202c4028b131632077c58586050e2a4f24168832d1e9e09a4600843b12e509a62db83d51726138c273947326f5077e40280bb0b6e077c13482d108a23d3c306cdf9029f06840a78bf91d864c92134c8051562202c134871305fa01b456b8ae70a022c6458990fb22161c3454d8355145a27bc532806d15ae1eb46c489851316182c3068c7d12de36bc7d386c507e91c368368f4887eb0e4c7f0884e84d316dc0368ad715ce2ac458c8b13145a4d143ff8f4f077e2d7c0908b010f520fd44c2834506aa31d454d870d04d12d7e2db87ff077e2ac48348a9b14170d5463141df817620142db8b93060e1d547a7815103be51c2503c5b7100a202c5cf857a8e1b19ec9de8b011a7e2b1226dc5b71f0a0b543fd40bb8b6e02ec1ed87fa87af515c63542d38d8616dc61d89511c36423c79742ab8eae1fda05dc08f0b6e202c40280bb05562c4458e8b170d860f5c5578a23133a25541ed9403251a0b4c584921f1e5e11cc88e43d7817620141558b1d10162c5c58886c30b6e0f5c26d94fb1d9a2c244cd899d0e2618146ea89550d3e11cc9bd9473087637a2168c5b70aea137c2f38548855702ec03688051016023c04985b700d20f6ca01928d0e260b4c90f82d11416447473384731d1251cc5fc8575217a1c344b982ab15a608b455642ab92e616dc11087a9130a30ec63e89511746193415581e31cc244e24b9cbf901da01a45588a8306ae0e4c50342d187b602ec2db940305a60b3c389928d00d201b4402880b060e2d0c594834307220d140768a0716be2b4c52e8b0f13ce29fc69d82d1130a1b2436786d1187631f4031897296bf201403680bb0b6e0f6c94694030e260b3c5a1839105a62ca41a28307068603b4503806916be2b443d58985131630ec63e896f00ca29f40318a5913c60d143e586d30db225ce41f888906c63a7c06c897296bf31847874a0780d201b456b8b1315062c2c3d58605130a26346008c1118de2b1470a80d91ac9190e2be937a817701b4402880b140e02ec1fd806d0c863b749d48ad113c6288452c8aab15c23a9c58285011a960bf41a592ab1e02129c2c08bcd1b42181c3048b5e8c872b5c5738b131562501458540bb8b6e500c16982cf0e260f6c503880510160c1c5a18b2906860e3c1c8834501da04e40a591d5077a0a0405d8b11163a2c5c6d68a98817701b46f680bb1eb62b8a05dc06d22b60ab428087ad246626144c58983131e00f46088c3b129232ec4188c4f05563f9405d844722c229643218a950316439c731516198763c3c88287cd00c6297417f91caa2b72b445678ad31b862a2a6f6cad714ca2b9c4f78b1316162c6454d87ad0c0a262c4c1898f1802252465d88310176112422394bf1fca37b47c842d18f5a261461d85b71e020b443e44f0f8b6e386c77382d18afa0e441684e91930a262c8bd8c3b12924f748814a078b6e4b9a2e6c5cd1d2112f630c8d4909163c3c25e8a06a2af101c22c432b802a455c88e8015065612428aac8d70a7942e637e879288a3024422b845108fa42e28a4c6110cee19b289ccd51155537e60d381a309be2fe23c0c0150f0135e66088c7d1af214521d1d0f31bf20e8a6a4ced90e9618641ee8d48a01f0ff480789b0a21717fc5a250fb82422d1252fc14106e109a6134943f0ffe0f749788a5f255943d6881876ca1c30b94363876ea1bf4304627876f0eda484c22050db87b21ffa83fc3dd27564cd49f1506d97120874834932b175541a610e934a903b00f401c91e714210fd63d689851822263c4189211189e508c63a89830bfe20748df8d271b120a2c1fa4fd586060c127d3c6c705c6) (ReplayFast.packedGroup 6 0x2ee82d930c81672b649ea8b0280db2e5c56a4033806616dc404806d04d6399415581db1ed6090a019c5b700da02ec01980b30ea2122c13487f705a20fec05d8033016609a455787511f0a2c742db80930fee35fc4d088310ffe202c58b83bf097a41a40ef40b3806602cc2db80bb0fee1fec3a9943c816700cc059806d017616dc0cc813f07f502ce01980bb1c561fca019c0bb0b6e053c7c680bb029e00cc2db8f7d0b9a1fdc39d822c80cb1bb450f8790806702ec0a785b71ca600cc2db8c6b07ae4b22019c0331c9e093c2db8e5300da3df42e680650166356a127c5b71eb900ce2db927309b61fec13c822d0d2e16dc0368f850b1a136c3a583fd0ff60efc127822104f24a845ff8015002e3b5c0198cf507260d2c4c2898f1d3e31f44188c2525c63e441f581e328320b644db42798b1a3e146fa93ac849f166495987de829f02ec4058805029e093c13c8b1885a316dc9a0424f8176053c12782798f52261461d8d7e849f09a42458805101609e412784e10bce4dea127c269100a0d2c55882fd00da201440582690b6e3c2413c8b0b0f52263c418898b1292261463e8ae704422ac456b83bf145a0e4c68f831f06423de41dd92611506078c0698a9b05b2205c1ad824f040a35dc562427984d21d4404985b716be12f2134c48b0ea216dc5d48c070af651ac419414f80da201440580bb0b6e393c0cc83e3027e053c5718aad16322b4c52e8a25160e41fc1cc87ff0e2608b41a587ad04f2262c4c1898f0f3a252465d88310caa355c13442798732279c5128a5d1f121eb2116c0191b7d053e05d814f027f16dc1f18199027e041c3c0414f8b6e02ec4028e4f00da01940a7822d01670bf41a582791efe0e642db83e30d2e1f843d589851306263c61d8c7d117a32ec4188d2121e6018c80b857d07fa0b440c180b313a60e8c438889f179a0c7c0698dc50282531a059cc3b21e630442808c4f01650b4661d90f31efe005400b9307118e1404059c0b3074509e61a5806d148a273c3d58985187631f46908a2321e621b2116c5b707c606640368acf1ab62b7c2808cf505fa060c52a89df073226144c78c3b11a620c451190f30702018c3698b63107e21ec444827906962f9c0e281f3036a08a4a64414f80da16dc4028e4f00ca0f8c0cc8b0b15ce2b5c7a787a9268a262c4c1898f129232ec418822d0f3a053a116c06d100a2b5c5168a6504d20f0416f83ba829f1c4c3d4898b129235344b7898518fa30441a5814f045909a69a2871307ba060c28085b70fc22f5432a8c011ba2081421d8fe5201e03b442f422d8e2628b44f78a650bfa18241c9831f07ea0b94149876e829f484c0a7917a80cb0f8c0cc8aa1138e281451e8ab115464e5c55492a1045a060c9a287a90e2626144c58983131e304461d896f129232ec418806506964844134879d07022f5462a8b63088224144b842698f52262c4a48d4d12de01944c78831130a304490887a9130632ec4c28c3b2542060c51e8a05138e1f841c08b2d1a9e18244288b5d22025172116ca3d138e1f841df87ff0e261d4c95081830f52262c4b78065130632ec4c28c3b0702018c6a78b631186214448283cf00fe0b7c1cd897083333b641ed8d48827f16dc63c8bf90bce0ff422d40b390a2227c43888bd11a6181c3048b5d298e02cc81b813f28b5053e25284a7184502ee2db8199029e02ec3d08b16817702ec0a78e650b6e1d941169347299908b60cc80bb029e01b473285b7268e0fea0a7c0bb03322c444058805162e2c74361814f04d22abc2288a23161213844ce85e712aa51b49bd414f83322c444058b1715ca053c584822d133637547908ac2845b06644028b1d1622202ca7d8b16829f06645888805163a202c58b86c300da02ec56a85b70eaa1ffc1df83d5155e288c4cd89a1127620c40a781df9ef22a620a7c75520d2077a05dc199017641642e680bb033241642db880b045a0b446fc814f065908b60cc880b017616dc116875d26b508b60cc8805163a2c444058b170d8601b41168aaf144626744b7899b11660e6456a80bb20b216dc9ad8713164a08749958a8105a70bf468f422d80da066456a8ae50a0208b405d819920b20f6440585b728e908b60cc8805163a01b405d905910162c5c5888375133a25544cd85b707b205443618ad50ffe1c4c1168a0715fe17fc5d3888304b20bec1c7422d933a25bc4cd893b1b5e2a6433d81df95fe445c56141998b6e066411681df0fee397c27194f0845b02ec0cc822d048716dc3fd85cd266a4eac195422d833216dc9a341d98d9e1b4441f419983be02ec2db880b03320b4409c822d03b22aac121832d0f024ac476687a9077e261445e93a283b30764168422d8332077c05d822d05a204e440585b706fe0cb43c092b11d9a01a41df87a9130a30ec45e82d320f62ab2169c6c314460b4a270c5b729c10b4e5378aa905a634ea1bfc2d1048716dc228860d0f0108b60cc82d1017607662db815104d21e020ccc80b00da077c05d85b70fc207641168ad113c629645878aab15c23a9c1bf8199160a1ea44c2898b1306263c61d8c7d117a25bc65d883100c60e041d190f3107e2d8c43888511112241427084c1073613d429c8a9504863a5c7c845398c4a2aac11491391b8a07ca270c75d268a117e00c8015002e25da0ccc80b1d4e0dfc0cc92e906aa))) (q (q (ReplayFast.packedGroup 6 0x1e5420584fb091d00c6292852909761d6a010c5930085006655d86c1157d005e76f8acc802b304c01f8d5b0ffe416400b8019002a01148238d310f52260c601890d0e260084812845e80431ffc82c812f1e9e1ea44c18c03002a34c400b8019208e00fc6ad80310fd216a4486871321fe4c1c2d680450ce60084a0c8355039e263c418823f130a31d448e88c7006a493c91e822d1a9e19dc4ac88070bfe47fa0aac57f0d9e1f22097c7ff20b20084a0c8355025e260c6018019002e00548238d3102aa1c4c486415582aa00fc6ad80151a62005c00c80452049055600a8d31002e0064823803f1ab61ffc82c802128320d5409789831806011422f890d0e261c5c339822d0cee2564403892f102231149bc841f12fd04be3ff87ad20b100fe00c8017002a411c6988ca7262e00c43ff9059004250641aa8ca7262e1ec44c18c030fd21e04983803f088a201a01fc807194e4c5c3ff9059004250641aa87b11306300c3f3873318be006400b8015006a24743f48c0b0f024c1c2d6884110fe272422f892f108e16a44c588ef18ce00fc463904718c646ec64d897f185216242b08571025e1214841815512f9326e1aa87b1131e20c44c588ef130a30449089113036a353c17083f098c7011c50147818b521e024eacca50e62134432c49338f3a0bfc180881f0de2212c3998654923f1bbc30990a88e1b38d471040218042304a37bc70d0979008600c8017002a411c6988031004102de48f84a71a9e160c1498cea8043006400b8015006a231c48e87ff20b2275463380211e9e012e1a590828043411c00c80171a6200540108031877e0f146a089328043005c00a8019006200844ea89831806011469880b7249e117c8128d5b0e3a012c71785a9126624bc18386f71dee301a37bc58d0fc20f7c00b8019002a011469890251ab61c7402585a925661f7437b92ee816f005c00a8019006227544c18c030fc21c4c3af87611c5e186470b8932806327544c18c030032005c00a80b700621c4c66d40b7878a326a018c9d5131e20c44c18c030ffe41643f08c631ab6272422f86e906963a74408858d016e1f7c3c883910061336e00c8017002a38bc64dceaf1265318e4ea89831806005c00c8015008a34c433f87ed9c7a19ca025c7e1208e34c4a4e804b0fd927563ff87a920b11c365b4870c8fff326c653931718c6203c7a78017002a00643ff8021208e34c4a0c800905ce0d1c4998307068627541df8cb38fce3e0492b4c6398c64c1c6539317002e005400c87ff0042411c6988c9b283232cc4ea835f2376336c486ce2f12660c1c4864cdb86be0d1c01082e7135226b47398831216a24cc1838343077e495c1f5897d07221f6c7ec857d1a8625fa64dcca706ba32ca631c5590032005400b8f349827329c98b47ffa08e34c400b8019002a2474463803519b646ec1a487ff1026157c93e88070f765064341895903de329c98b8c13060e3abc1a18f4f077e4bf2609d3170032005c00a891d118e00d48238d3112660f7c1e289bd068622cc64d90831e9d1ffe3ff930718c6005c00c8015008a411c698867d0ab2304a3ffc017003200546538cb306ba336c022853118c61ffc7264cdb86be329c659c019002e005480983072629329e0198e9c98c709ac74e412f81ca06e40974c259ab2167415489c498273d1c3384bff80de09bc95b4bf98de64a124c8c5070c16234a4c4c561206903fe4c88989049903ee07f80fb189a01022f1c5470352178a3c7c79f06a20c82194c32f065222f463e83bf1aa20e4c17e81e306d60c8412c80cb289618740f0477d9712115410e867b0c2215bc834921f0f1e0c24761903b0ef917de2f785f7179f05e40dd452395ee434c29190d8880700340bf861f0c9612e420193e100e92ea63d78b850d5d2e8e21a90d096bf29340198a6896af16447d04b25897214a250fd16d23a1281e2af9132936f230c4bbc03310d90e5e1cb8e8092e74a6c35a47858c3a1e1405f808d258d25c67a0803310650a8e22c92f901260a8a47acaa719be2ac2461cf33164121b65758af50d922bba42fcac5083e2c02151c743054520ce1ba8aca90530b1468047ffa2921d0c72a47f38b7e15642a547a1a2fa3f741c4427f8b3a09fa306d0d30b26424a2e6c555219e2eca05ec52b266602f400e8bb31fa61532270c4e11b19029e36a80a689c317340598ad9160639cc49d8a69146227cc58d84e11642255c369862d0c6a1e6c301860103e22d5c28c44e195b202cc40784e1176a1832134c26915ed13866338cf5163e0e4c270470d8fb61bdc4ec45cd8b9a02cc56c8b03116624ec3068439153a0d1c0f786eda2d22eea306c8b31ce62a14659926a8c0f09ac57b45cd87520e4c5908eaf156516de3c680748b33157c6fb453983de1b4c8b644e1849e2aca26dc43f08862cd225ec7d90fae0ecc4ec44b796ba0e9c6a7445187523b6a1fdc6810f790fd62e2849087c736c499e43d795b23d0428c43cf95ea2bb4575844b15e10e6e58b8b0916c22c421bfc033016d0dd62808ada865b1ea458e432b86a20c0460942d198ea360c61d85ff1c22206431b8bce85871f5c25b85f88557137427485f6815f02bc0b38b5284f30bcc16182c7070d09a61ae924b04d5093e0ed8af68487270428c41df84d62a920ccc3a905ce20a41f5414f80662a9209fca63155d) (ReplayFast.packedGroup 6 0x20a65508a6f153e2a1c8e18aa683772a0c56b81bb158913767988b1885570aac26e897c901b05e40cec19d257504960928a84900f1b6c1d591da83772a6c8e18b0082f34aec0bc81ba8ea31d443a980148bb700b440789d90fb605dc25ad31f0be5031625a80c5101e100a062c22d0cf215545ca80bd0cf210b42e680c5061236ea2d2c26b159512d6343822c89531864166908d22ae33fa123cfd9005b176c25a84a9096a2a942d284b5005a19f4344824715d62a3c44d8aec8ec711147228d2a895312a456546e9a00a29b22edc4b51572169425a802d0d12091c4068aeb151e470c5da8a768b4b12d42d2880d10663ed453b802d1572091c5758689151e1e7c3cd834d03de176c5dd8c0f1a59176e25a8acb0b4b157c406879f096a00b433e8689048e1efc1a28aeb151e201c57644b5805a19f44068c4504d512a640685a51a21008e5508aa7150e008c54f41338122023c3b140eba3e604cc8da812e805b20343dd8559101a1ef41af880d0f7a0d1468487db072227e425a86e9048e3a5c91286bf005a03ac5758833068a17fc2ed8ab509522a7a2edc8331052176c2ff8dd31a262a82414ce7b0dff0bf454345db94da2a2c9118a8c81d720343dd85591eae3a5c4fc84b518e634243ed8171244a1bfc37482471b3209ac07585db0b6a20a42bc861b09213a5e406855f0f753a4e1e28aa49d0b2a54544938f15190326064808899e31d146788014826704cc29189ec9d031fe40d587f69a1312d437482470e02342273dc2fd1542470c537410385fa2aca020c103008112d640687d70fb205fc3dd85a100ea0a842f28798848f203434186f91cf61ef43eb87d902fe0a8403a84b9096a3a6c12393049cf71be4341880d0f321eec2f287d691f7098445388fb092d399e9ae913482f34aec0388179248939960198a8e9cc32a543648a909c3f10b43254dfd90a624dc4848bbb1b970c6c28c41c98c12234c0e48656896f00bc71884b7064d126e54b8a8709362a52692cac1157e52f49274c8b960617260198aea880717242014c51853e0bca5ebc6111c3d247e3ec87db0e0a2762291c5c10a45235646a8ad88663202463585590b7a0f743df921706622e742a748d580662b2a3fac35305ce0e641e28c5112151bd630986e71ef5100e30986ef17ae1f5c0bf8075054a100c86445c98dea1f5c5c784b9123d148e2e18014861f0c3c044432988b24be464542578cfe2c0c698821d162a17fc692900901f20d141ae8257068603b419492fb020a040c0618ae9262219cc21d88d515660bf41c985c90fea25c457b852309be177462248d5843a19fc692900904ae0d0c69880f906b60ca497d8103262219cc08280c30c3a4a3c13d4329a0120d0c338866f0e8a06840d483288feb455446a45c9963e37f459042579a62087433f82570ce219bc2b789390fea068c194c4df15ed095e692900901f20d7458f83450f5e261412b83d306522aca12bcb031a4a402407c835b06ba2c7c1a28d31162a372c590804f0c3a087433f874504ae09441778eaf07bd095e33f85c9048e20443c840f9843a19fc76292f1034e3cdc98892fb0c3a19cc08280f925f2013c12b820104a537f64618f009a4b2c0c33f821d0c3619c422a866f0e8a10046fe801f1a6225d46928b1e9cab0d6c9944d25962a17fc1a58dcb0f5e2c844c2898318fa349455982fd199a0e4c4b8832115ee032c85b4d25860e3acc1a181a104f5347600f861d1ee916de2af8bc682db2acc17e86250d2e42bc54e816d0d7e34948cd86f316420e7c511899b11664bd406580e51a3a0c820b6d0af0c26191421785b7164239542c990d302da42122dbc6130c8e078c8578a9d156639845428347002215f429480e501c216da730cab3073e184c32381e3215e2a743dd8ac705fa0d3418f88b5188e397e409890b1635395630986450c8e27844cc8e53a032138c35b4e4f96060d743099099172a3e64187842d011110162b786711eea4fb4202473d8e7a1cfc00a4e4d9c620c8c017832706020e9c8d64e3d901e2ed220bc81b082e2d8a71ac4e1158d38ae3a68f149c2306ac00a4ceb875233aa4bcc3d124bd169696a880d0b4a48922dbc525206a10bc8cd85b712f137e6048937c96772cec978492192420e226fac4af253517462e880149bdb157c6bb8529206a3746071808896ef0ff45bb80889a7b09dc69e4dc58e660f2c3f34dbfa5361ae26d6d3c3155d368617a808f1d0936368888b1c9aff186c22a85e38a9216ec2a685e30a9135de95492fe9acb2a1438b8a7c9ab71d343a780149a934c9433a808d19093506337856f0ebd02360d58e9281171c5c58b4089811202340458014828b05142bc4d31843a19fc6534d018aca2f223a2c7450e86005266fc5670be5336e895855099a3127c4d14ca78c3244fa64dc03315b5304e53a8a8d156e2b248e18adc979f2c745de8b1e96cf00cc578497f80662bca4becbcf0bdd25662b0910c925f07a4003802f063e059c7af4533a0d21df410e8b89173a069c19f84550a6524769628fb6921b1f9416087e8918f00542e08f8c900f07bc2ce910d0a4a032c20790cc8f0312f462185a3076a1f6a3adcc4711de36e4786846c88bf184c37787d70c8a12e4668440b86ba2a5211fc76907e508b62ac8df6825f0f7400a40458fb6168c77c403fa1f22a3a01ac6b916ce)) (q (ReplayFast.packedGroup 6 0x2a7c78c841f127e30746d54e9781d21e92746c4d5056a211a73dc619029139ae36b81ed1fdd2e165c28f2481af160406b8d229c9f1eb44c28c3b0afe4b346114e4580c605546a79433247a1f9a651cca31c3b48dca7a4deb8dae0e940f8916a9bc30f2475c4ddb8e4a4cfa50dc5a90a8e286c3f24dbb8602034c191449d8f361e7c24e43fd900a1ac41fe4da18a461fea20bd01d0c5e18b40f484168cbb197477a4d5594463fe49024d179166347a684d10d0b3a039481a8c430f1b35dc3c680e099ff1584294903501c113fe27f84d90b761522675c55b1f451186230851490933f8442440c38066030a660c0e9269102be01380ae974700cc5d14cab806637820ccc347033130c61a48cea92f3053465540a5806602923f5c03318610c2e1838978828f1fac05f40e9861203a2044c147011105360a68088820b041404440df81be0222070c0e10111054e0a98088818f031c04440c181820222074c30b011102a60548088803b00740744157803a055a00dc01b02ad12d654d8bd9158905d62cf919d02ea12d2615c6ef001a2bd2463c8c70ab242ba614c555215d2d664638b518abe42ba5a4ce4f02d9299e0048aa493631f947a6940c918f1bbc00688c715e9247608f8a7e918f1afc373800d0eda2bc454791dd15d91db6006876d15ed20860d783f28feb050ca7c478b94c62a923b6c8090de711ec358cf7d07ba231a23dc80907fb1fec3fc87530a450f8e5788a8f15ee29dc55287f515710a361fe8149a146426c04440e38ade3682006c6f31bb60a34377919b001a0ff423d80890292038c61491330bbe0ee4660428d82fa1bbc373800d0d7e0a3458c8b1714ce2ab2146c17d00660f8c377800d0d7e1ac4410817d00660f8c37786e7001a466c0ac828d15522b3c5858b0d15be4e1c4ef8a55143a26144c18c3b180628bc48e428d8d7e1db41468f7f14191db60198ab314ce2c82146cd17051a1ea44c18c030f150a3638e81590d7e1f2c4d889c7147a2a843d483811316260c6f7896f18061db43b7828d0fcd26c635f87c90e3a43cc4d8849f16b126c638e81590d7e2d2467689b11dd243025a4c71d02b21afc4e98a4913632d8c3d4898b130625bc601876d22361f944ee87e68d632c7458f8aaf0d622c2248ed11b070243cc7258f691d7120863798ddb23364dec2d9847b0aea12342c8c1490111150e0fb94a088f7184c6f543e3a1361bcc6ed800d2336184c1f18d0307fa02240a480e30af230a489992970d56150c846801487fb1234216891c87c71b9c019817d0de6376c006861308f602241fe848d26ea16a42d983e30e9e164421d90692816513c5a4941c8b2326c42c8867288f7184c851417d8de6376c8cd861302fa006c00e81490aea340c6f685b30b7209ac33c8e1c82fb1bcc6ed8613212e02241fe848d26ea37b413586790b2e33fa006c00d2336052c3798ddb0b7216d400a8579091a0c3c4bc4173861e2e52006d19b02960034a7c8d3d02fe15dc2458b50801b466c0a58c2b061e1bcc5bb8173011200340be882082e72ddc245857b02e6054c03a847b011128be2808c40936715fc1d4898f1062261463e8c672876211c1038879016e06d2187c30d061d1f4e3cd87c90a1a18b208fc043023e3422110c5f30bf2170427f411f823e3e84578411f8ac60d7c3e08043023e26cc578411f8ac60d7c3e08f6104422bc46aa87d3023d08865b38afd00862c94571840f15822c1c58d8221277a49548b142218086158c1af87c116362c648718a2f1c2e0882592c1010b9908861108dba945f28bc66c80e1164936ee55691a70afa537c5784d99a65e3e8a594cb2907aa20243fd87f90b8617047944b6996ce2c6a110c5a904422bc2536c5a707662da475887d68b4f1f6c2d38ef88087010c5368ad29aab158c05f859321a603946294a6d96862d9c58d942715e2158c89985cb81c2172c70b40438a162d9c58d8af10aca010c53694269a93420c1d48f06944f0d7c2ae8fa3164e115c51381ab1a921e8c7c74a27944e35526a4c55d164e115c7d181ab1f1e2e74184830b1a911de649c856f0ef20ce49814d55a64a151c7614d1d835624e2688c1e3229d34261358af0999f25d4607c97d017e1c1c6078c45823e3e825c5ced31716223a607c35d12fa157c3e04b8b8b5210ec8af4785a0a218d23afc97d05e32d0c258804f0aaa1a043c242558d020d743af425384aa094c68e82f104012d0e2b18a6d86c2492a4bec97d04d627e63408eca92fb09ac3dcc68106ba3ce4027875fa29e1d7c687478586ba08748a78d0f1a3a1d7e14f8200817f163440780be89630d7492542c5843a19ca05fc0bf004209ac162861121450b1601680210066010c2ca40bf804209ac2e580bf0066010ca0b80bf096215e40b8880f204109461628250896300b405f84b11d823a343ee45cb8c36187404444b1817e0084135803300864fc425885cb011112c605f802104d600cc02193f1171502fe91d802d004209ac01984b1017e19e438582a9101e1f6a05fc0bf0f721e141fa40bf89c61d7ca51808f017e3552010c0210ebb203c75f4021901e00cc01081db001e1f6c2b192d5199e39aa084c1090ff50f661ec80148e0b4b447588705244d030e18383d5268e1fe42748ce30eba4af41678b43071e0ed406181569137203c3c04539868e2ce41d485391335) (ReplayFast.packedGroup 6 0x1eb44c7883105b2024c3d1861d0c3604ac73082971c1504ae30d861d0f4628cc3a187c5043a19cc2728e1b0256137e26f886c9c3708741a183bf24ad0a5e17982a1052e0e340a9886c9c330f4c4bc4e0b930a30ec69084a70f8e263c418898318061f1447a8f4d078a16ac0e78df787d60b6c61e47ed877e0f7419787ed1185366e0748343044a0054179814d1b3536667e68aaa9aeb1d14940801498130efc6044d1199ea260c60187e70fca0efc2d48aeb290a3316183815122fa51c2651caf90d922c124bbc7c512ed31e63088e61005a267c2fd85310c1a34045ac891516620bf41cf8dd3122124d63e2835f126a28cc409905c98b3076c43649119cc21f144cf8be10a022bec36786d114a2276c50c839f05fa21b48638911006622bc459858111862d8c62090712079313622a8457020e31340824b3b86b62cea07dc45508ae03ea59dc10116764bc422a80e8987b30e457d86df263930e636886c92631020e2d6808297c32b843648adc96b32b443648acc96632afc3648aba933f267c1a38a9a933f0d1c730493584d621b248aca7d0d9229e20abc5230ff9006e0ab81a10035055e09581a102ad224e2a984570a911f3e6a780a703e218d2398cca50e62496a3aec9831806262c4a48537131e20c465189848bb7017c253849f082e3f2c48a4599883e1e6c3568d3f03de07c40f48faf106a353c25384a10a3a11c406c80488a6719ec1bf45118f5230f4031422d8ab62c9a0efc73117ed0526399928326d1051e31492028047364428a902d235d004e3ad8aad028e077c54f8023144e29bc2ac84b1150e004c33c822d15620cc44ce8d2080272a7c3ad8aad154e1664550841f03be008c2ac84b1150e289c537814f1566224c0a3899f06a62cc45558ab1101e01141c880130f9d038e1ae8532804716645508a9f15464e5c449875b155a051c0ef8023154e107c758893515560bec5b8402381c62ed4537875d156216649cb8dfb0045038e2cc8aa1153e4e5c3ad8aad028e077c4078ab11cda2a9c33c86111d9629bc027814906ba08740718c8e8293053c5598aa30b324e5c5508a9f028e077c3ad8aad1cda2a9c33c86110a2237847b889c7147a2814543833106a6243c4ce8149010a176c3e4475d8b322a8454f8aa3272e1d6c556814703be39b455386791bf61d7473a4893954a224c55381df0cf217ec05d8aab0b322a844498aa703be19e47658a6f0f361d6c5568147017e2ac47058e1a8177003473d80bb0c8d224e0ef85fb0c4a09543cd87cf8eb616644148893176909563408e191d960c2402782548eb71d6c5e481de8eb715940168ab10b322a840a381df14de013c2ac8aa3272e350c48988b90eb62d64414475b83be051c5378599154215645518d431ce6266c48988b9005a2ac41d48c310f9e078c5cd459983be1664306c55f179116665f08a87155a077c30686790b321d6c5378ab1028e34844ce8331153d2f860ef8b538abe12c2306c60d06ba18340ef855f249518363ad81df154a2d4c4d08be1017e39ec2af848d0c192d4e8a9875b150e2a9c5378b5315622f844cd89c7147a28148a58a9e97c3051c6908ab096a722743ad8a6f005a2ab44858a9e91272a9c5568a87101e14e4558414985ce052444a8893188e30ec60188cf0f92376c62f8ddf22e250d20a4c0470c2219e44858db903c608143238e390d7e1c4c662414783be051c550855f09622a1c0a48b53028e091c5504149828e2a8455881df0abe2f24556857d045214e455386790c2240d47008ab302922aac38b8d7496a7051c550875b83be157c5e48aad16863b2c71e8a870cf22ac429c8aa68bb71b6ca19433186a6011c3088c470eb63e0c48541478a16077c0a3867d0cf21a045568aa7150e0cc49cb88290a7238f4558433183be051c54f8679154e107c33e8aad0d0215f42ac8a870a722ac440783311566267c55580451d5648ec15485db1681051e0ef8147154615641168d7f154a16cc63c8c3903be03a408281070c3a088c6268e190cde1c4c9898d74828f2d4c2b28a6f0a02142c5f08ab1101e1ef41ae80238692008c0a38aa497c329bc1a4804f153e14040ef89c7147a28142c0857f154a00cc5598be1133626a48418b371bc23164a1988431a9e16ac6208f7112ba1f94484923d1892107c3704c59966e1afc140894321da2a9c5558611261a05225f0c1df11661d745accd1118612d4e54f8df7156215fc552803315663b2c0ef8df7156214044e38a3d140a29bc1a487c10f760d74409875d155a266c8418f7121e250ca592c5ab18b11d7673988b3189230c420781e319fa454a0efc1df0eba157c5e38aad15522d4c5438ee90c262d6454f8b25154611146cc8be121962a925f0c40f03c619047658a6f008e2f844854d999f422a92592cedd0abe3bd45928d989deb1d74774855f017a184c2168e969dd32aa43ae855f178e2ab476e880915661c744078b531ae93b763ae855f1dba1eea5e3c683178d3b7e08285cc9dbb2d5c5524b5396a21d760a7875c932717f463a91ff0d1a31d463e8993202245345a94a4b881e02f23aec1df0abe1d740ef8813005a2ac45538f6124fa2a1c51b86c9155627c4552475d9552292c5588aa50eba077a1bbc80906ed27864f090ca9db7158c3e04ed78d0e191a766c4351d7f03a45ca4eb983d2127446d4eb18c4a)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c0e7814883470a8c3e289771186260c60186a9011a3a3c4c5894903be4d844c28c3b08ee14c40d18c3d00a60eb403187cd16b221b441185b30aa63e8c25c85cf122911de4bb87c5118617440468209066e0a8c7478cd503462f843d484451d9e26144c58983168a32f44778949180632ec4ad81c9057e4e444478de11c422ccc05a88f7103611dc20988448ba31f142e889b6857f195c15f86528ba3023474782a30f8a082419b85d10f52262c4a489831806261461d8cd50346077c35486650f9a0a541d68c3d00ee0f2416387e9029216a467589148ccb1f1410483370546023474785d10f52262c4a481df1306300c43687c70d524d844c788310a6201a448a83570b9e405c411838587920e122e8c08d0f8a082419b82a31d1e3354519876517c21ea422285070a1226144c5898310da30ec4778949180600cc4ad936118aa195c46182bf259e077c6f086df0de238744258a03075a20e43e6804906ae1d722e7c7c504120cdc3e3808d0f56263c41890171d1e0a8c4c5894926c22634637898318063354519876503be1f94393938b0fd21b7c1e4814919f21d7225cc7c504120d2c19b4149854602343e28209066e3a3c1ab87b1131625240ef9361131e20c44c68c6f1306300c4c28cd5034628cc3b28a5915f62d8c70e814911560f240d887e9257e0fc2104c7c5041221b2105c07109fa12e48b3420984122f840468a330d7e082c13544df8aaa0d7c05e420b988a309a104c2091466173c93e4209854628cc3b287c51cc2267c26f803b041608242e889150cca2bec52889b7088a223c507894b12920f245ed89ab1f7e318a332c04707520a8c222808d1d1e335451986bf0d9207bc52c8993112a23ac4a2823d08de315416c84ed0e26204c3ca45d1811a24d226fc08d09be174449a89148ba302343e2899f1cc20a8c2228e8f0cae253444e9123171a252c5ed8c6f14661d940239195180a08ec26382db18c5173e4098a3289bf02343e2899f1cc20a8c2228e8f0cae253444e9123171a252c46b894518fa30ec1d48cd503461d8c862879f0a120c7c190903902d2348222cc03315dd10562e785d0858f1b4476989c922ba223a151c08d194504d64058ea10a461fda079c16519f502360468be10f8a25dc4618b31025639844cf813501e60cda0d1c6dd0d9e2bea079c7ab1306300c6f08cbb131623bc623898518fa30ec6909115094e068c1e382a3145e49445e2879f209a382407942a38f56261461d8d21094e262c623911522460ea44c788311306300c4778a330eca211c61e88d912060164031826502ca10540f783f30462109a0d1c9851876348425389831806319c3e281cf1a36317c3f3872f187904d6095808d17c219945988a330cfa068c151861b236200543068b590a0204d2151c67d08b2361c336867318f208940098e190029068e519867d02561f140468be10cca068c3368c79002621b4519860d03b5068e519867d025602342298813054504ae4bb808d17c2199451986bf0cfe01ac16287a30c363ad422c812b06ba03e2046c7c5136e023422a81a309be041c76182c70fe603a4083833d068a1f1419b87ab130a30ec1d483c512f223d226fc2c70346023422a80e908ae10ec5988a330f8a239c00a834306760ab40768c4d02020d1433e867f122a0cdc73080470f5631c44c58983131a23bc6018c6f08de046c83384a11252137a163c1a3011a1154074845708762cc451987c5058e239c00a834306760ab40768c4d02020d1433e867f122a0cdc73080470f5631c44c58983131a23bc6018c6f08de317c3f4811b0942301426fc16118790b1e08387f30f8a0cdc046845501d2068c0838343043a398419e83450f56260c6018c5f0306263c4188985187634840e787c7094e37da0d1c08d0f8a115c1638015034606ac26f42c7811a0efc3328a330d7e1f1404782ad07b60b1c46186670cd228cc3e2867f0f0619f419b47838f8a267c3d589851306263c0e78c3b180620c46908c5f0f8e129c1c28c3c8cd3115c6268d750f2217b42a54667811a1f141ed88c3044a0efc22a80e9146616a42a3833f068a2f2c62e8336811b1afc51986650cce023419ccd87020a0ce430d8674811b02342a8854d0b76378c16380148ccf199433485510cce19ae2dd85bf002919a651986650f8a361c08381050c36423400a9229090e21b2162c67f0589199e1128eff21191996334866517c2115407486668cd328cc3a2866517c21f1408386688ccf1f1451987411186199c19b87450cca2f8408387130cd60cfc1a18345181119a6617886c8ccf28cc3a2866517c2041c3f946659466199c29887451662204c3068b590a0204d41ae83fa826b014433280fd0aca0d7c0db81348ccf1f14519874111861d1438983371a221b243d4898318061f9c3f283bf10da16a4662947c8ccb2d6473087c5122a470c4888c5910510a5e3e28a3310260cdc35f87a30c3a186c14b87930e8a19943338041067e0d0c1a28be90fd90a5e30d861d0f8a28cc40983370f060a5c5f084590ce608741128e61133e00543d781830082382c1e98d9a852f186c30e87a314661afc3e28105052e19a41a18d750b7e068c26f42978ce6089466d412b8f8a0cdc1a58a330e86024c46187ad1306300c6f0812b00d615bc3368e610446114c70580e9052d04ae3e283370696) (ReplayFast.packedGroup 6 0x297451285ff0dd64e6c20f8d351e4a459449f8b75060630745ed899d010a35b43e583a1015d07b62cf86790b8600cc4f493bd0e0e1a045878b13157e2a5458a87250e46311437581db083e004c2e78a7d02f22b846eb857f0b023a9c8d487850b5a07b498e45cf83b6004c55f841f00662c5454a8a5913c6288402385cf15c216cc8e2843b12c611b22e7c41f249214042bf85810bc2266c49d85cf1cd6353a2f0c501074643cc42385cf1ed216b49ca45c395e20424577871715ed167e92a859f0b9a00cc2e145cda14e2c322e4c1611c95170e57685bf8e2a2bba2cfd25516d1166e58d90a7161a19e4340824c8b2f076c9d7456d8abe31143e0456b8ad602fc2b6456b8ad614ac2c9856d823e2c622b5c5890ad514ae1838f230a5515ae7d0855f21c6537a2a3d4db161514ae70b909b16ee054c18585792346005493d8e5c8a43203c37b44dd8cf23dba26cc7390d6d12ce07187b88427024c10990ea88b31c5c71b43d9875e43bc8b4438b868e0b6c1e3872f1965047e1d4811f03b60e2c459855f1f42162450383d9210e2a5c9ac90af13e10f660ed891d0692047c7d08589140e032c843832726b2385c0f7861315f90e2e0ed8033163624741a48a5d13ce289408f87c521060efc1838377940e421c3d0433396ce004c58d835d001102862aa83330aaa152c1bb842d0b9a028429480c11b8d028633c80a086ef15542a585250142155433c80bc86670ccc2958a2b1fea52a2199c42d02090c7606e80071ea90b0e2cb92350f250aae63889f517b10a5e03987031a5d080629183d881ff05e42ac82ab01fe17642cd859f1766457c70791350a5503fe0bc8559248e467407f8401086601c459194a90b9a12c492380ff080246740bc843300e22c8ca5485cd0fe64c2c155880f02120304259919f21c609347968bb30fe6467406585bb101e239c19f83430f6a0efc1e88b9d059a347426e80130d720a5c53140ff82f2467492390e30556203c2ac8109238a153416785bb0b7e01c4037817b002a1c442198cd9003e080407f8d6b0f8109365908b031636049629c8a9c81ff032c02787b505861a047fb8219049a049400980ff05b20b2435c93bd063a2cfc590431d85fa0e4c1e28349064232041f542c3a10e032c796868f211a2e04389874f0f2e0e2c66593bd14c6004a155c2ab238a16fc2dd80150ab215347d487bf02f204241ae83330d1e0b0c2be859b0b3e1674167852b081e3364846874f26de286c79542cf9fea2c8ca4842c382f21564923919d251617e49ae84fe855715643df83451f5205e415580cb06ba0524347928b08ae115433192bb002a03a42a38343077e0f4400982c31cce491a161c57d0b3a13748978e830da6298a155c559226d091658c85e11625088654e94ed161905e671e822102f215640a48ceb0b7615aa0bcc1bb02123b2c1108681002605e45808b0b18da10ec1164179802606ec0848ecb04421a041b0855923920524080822d19d605e404b85a90b760914658865d002a0d0499783bf173a0b3479e86bd144648344cd89a7245a38d2110cecb0376289c34741bb9d9615649ab8051176a1ed4080817999ae152a084c809176a202437982210b7a04240dd8809178e05248e2817909b217da110c809037604245ef803315da04240dd8e010d0e00cc547810903762f1c1558ae115c6370c53a810903762adc5e388090ada2b9c44d824700260c745648393218e036445b8c1d18de145c67d857d035e0b0c11042ab80662ae41678459021206ec5e38033055615b422c844528d206ec0848bc716cd0aae6e18af0833b1c847cf4109821206ec40482ab0e821d5c3aa86690a460054048819c855704240dd88091c02170c3fd82d505561d1c3bf852100290aae40481bb02120ddc40680910555170e40481bb0f7e380408485230e924782167c2cf002515b60198833048e2bd2084c1091012381c2e481bb00661bcc1ee87bf00260d74747886d1a262a3a1b4c7f72366148a084cf6b0b9206ec404836917920f740848b130a722c3a1eed32d1d0246cc00a410983762f242e483691ed64ef42ff81091a26004a1b4c1bb1c021a0473242cf90120f5459493470ff231ac1af85c3059d06ee1b481bb10120f6c1ee85231912005223dd3ed19f90da62ac803315b606ec1ed83dd002a148c40486f308f615642af927700261f844b8803306d22bc223dc3d503750bde6c08ad0837715642b2880908f606ec08487f90cca1fec67182cf8a461704167830705ee4af20ddc56d08f61f842ac855f12e200cc00981bb0cd20da655c82fd15da0da457746c9a362055a334c8090ba106ee0198af108f600cc5778669006606ec5764669901230fa0ddc0130fc215642af89710aca00cc30281bb068a0bf46668393115e0c84333ca7701b22b2a0ddc5590abe1594333802d00261f844b880330cd21a0c3028229199a06ec49b908915d519a640487bc8ccf00cc3b98a8e8ccb20243f88da08ba34b746d0456d8ab2326a084c809021215b429145cf927639cc3168519019e468225cc009002511de3408c8e84a70d7410e825287b30f643fd42a39026157c3e1420990263d82046c08d1661068e17f81f2829316fc776408d88ee1f1410483370f5221b40468069122902364bb808d0f8a230c10483371306300c0d183c90fce4b3c36f82a31392)) (q (ReplayFast.packedGroup 6 0x28e22e9c39f05a5095630c82548b7f29341cf82fd1d3e28d42df850100d229222dfc5bf14720bf41cf8c3b14461afc3d38a4d18fa304446985d301a60c940f1862714a214cc7dd864c8ba70bf44698c3b144601e403b8053117a174c43a88a30282073484045d385fa234c02a8c7d111235442e7c62717d516fe61d8b5f144601e403b8053117a31f41cf82fd069e0f1419092052746034c287814111a621dc45281cc8b3f00cc50a409586b602522cbc04d002915a60288a9d069e2c7a28ad42b1f8a15e2271c48d28f513863d4840b97f61dda1b7cb3716410c0e301830310a50c2644581f2858f30447e4836e82ff1e7c17f91ad0a2905163d182fb16fd03260bf817b028a123406442a5803e188412342738d9e0b1a128d3cb0e660f1c6c7424d8972014211ac3bf2411069e3098ff10dde26643228e530d7506660fc807482db14a429280e51682409a092cf97080901465638a9d00222c6c0288813024a05b45da8a8482db2c6c3068b0d15d211142db8683160607bc0238251026f31dc5fa4125953a004458d80510b6e1a0c58181ef005a2c843068b0d0abe204c3df8345024a02f42078bf5128222e44fd820b28921d6a092c0111b7a2c6a028c0111636204c0288c830c0d014630385650ab2004458d88130cfa1c3c308801d905e42cc20240118eca02840928b030c260934008855f0bba179c3d9801d0c8a507c2b88af680231d94050812516061db40288011003e1d9405081251606100c309813703b60c3413b8de70d6e091ca0f84e31302137493a8760826f01443b280a1024a2c0c30981370cf232fc26e41378c0e01463b280a1024a2c0c2018b21049a0ea454e834700220b9c30981370eda01440f1899903a207540cc810302da4bb43da8e3a833307546f386b709c61d8416a9275230253e209bcb030cf22d2485f40518022007c3b280a1024a2c0c30990cb0c9610bc0288277048d01460928b030eca0284309864b085e093432387b52196004400f8309048e09cc0eb833b067e069c1ef401d8eca0284092876d160500463b280a1024a2c0c3b687650142049458186130332004400e90cb15ed00763208eca80231d940928b03033202842018b21049a0ea454e834705ce184c0288f9916da192c3da806f054a078c205801302062df400892ed112a232c2be83bf046a0fcc10281af067604dc07490350039102e6558af683331d9405081251606100c590824d07522a741a382e70c262b1c542819916da192c152829903c6397c44a8c4718fa2df4467831f00260fac17d8d3683332a143b280a1024a2c0c3098e17081e1d9405081251606100c59083a9153a0d1c081819915b2507c06c918924822ba43218af683331d940508125160606640b6424d824a2c0c205855f0499123e43e81b488170494581848f0ab2102a247c48f024a2c0c5748ac715b22a143b280a10c262a743038679080a0cc47cb890f081e3122247c12516061594205cbdf0c0d100e4078d0b080504963b280a1158e2a740928b210a42004c0f789bd116a311c4858e3d15090cbe2078625158e09d473787130e9e4fea128caf7081e3e82123c6b70d76138c24742219e7e1d8210bc00f04d507b61c383d303770f4400a411f8126023c2e940a183da047c4ce896f1336375458a8b1b015e2c8436180a115d206ec56c8ac709c23c8458686110cf22dbc1d4835d217e159454283490ad106ee56380a115d22c6c58a811f133637547908b0d0abe2c84361899d12de02bc12384b11539028658a8b1b16421b0c08f899d12de02bc0dd80ff02f2013c1108b6f0c2219e4050821703ee09446a04221837603fc59083a90ab22c6c857822083772c8408f899b15ee2b6445981db0026040c563839f09c206ec93542479b5e2c6a08fc11f15b20cbc71e8246865f2c5458d94fb164109363dd819996ae2bda078c0f101de2cd208fc5bf0f8a142c2cb8af6815f042408f832f162a102c0cc80af0e261f14a7d899b133a0424563859f0abe12542588a85049a0cc454e459f82122b1c27090691d962a741988a84865f102c08f80af0e26167c2e7832f15e9173e08f85bf95ee167e01980bf16410cbe5a78b4b10020f6c0d587bd002a0cbc2728672892b0d7c76d4477a29e11dc10e835d1a1e1e8c19d829f092915ae38990688817066408f85cd00662bb40cc811f0b9a00cc2df4333a9f62bba0cccb69023f066408f856b1631047e0cc92550e26047ca139069199e2bc208fc40b0abe066405787c10666047c1d04199833202bc765459b9bc22f4465c440b83b60e820ccc1990dd61c5c3f08d650ad62c4c391872515de076c0098ea705fa03641a48d1f14c631f4465859a83331c5c057855f0f82102c38b856b162649542cf853903323fac142947c8b3f15f42cf83a08b870f240d88cac8b3f3e847028a068b371da436c86db047e45c40d8931c8ad702fc1d0c56b15e102be05780bf15de0e8405780bf1f2915ae38b8aee8743042405781ed817e2bda057c5c30066166c2cf86790b8600cc4f481ed10761a0438b8a97211224fc5ed85c303da1c5c0578ae30b3e1a0454b8ac1123a011c33c803313d21c1c62285b3238a1bac21d901e815f07b438b859f0b8619e40578aad0ad6076a057c1ed0e2e2474560859f0d022a5c02385c3006619e44f4883b277a1c1c62285310e2e) (ReplayFast.packedGroup 6 0x288c3e684a702d20c7431280b1031e20948f4887711a61a742df42899876288c45e82fd11a60f1434e9204831f0bf461d81c50ba622f48398b3d118102c618e8c7d05fa0e7c1928c3b0f9a05a45118e7f0ba6010c45e83650a1e02c41d182810da20a248398371031e050443a885901ba0d445888ad515e6184c14643a38162143c0b484a7004e209442d9064863b31f417e839f064a30ec3e68169004e39fc18e850f01620e8c83243cb8e7a1ada1d1cc3b073e1f3451184a7038a010c45e82fd10aa216c438882512860a248398b0306e20f340a0431d98fa0bf41cf832518761f340b48a23094e009c73f85d30086234c18e8351019a28a457f91a129190c7617e8c3b1446023434b8c7d073e0c9473f85d3063a0d2c57f431d98760e7c3e681691446129c0138043117a0bf44a188db104a210c43b885b114e0c7421a94c6839b07342858c3b073e1f3451184a721e2010c63e83a3079600a4331834f2965198e1d183cb1876288c369839f0f9a43c477388bd0cc517e630990ca87470d943e28c3b0ba61d9451186bf0da60e7c3e6857d15e64cec7668afe839b30ec02185d30cca27ac0e2876515aa0e8c44f887100c62c7c1cf87cd144622f463e82fd000a17e4192850f01a610d446981cd06d9199661d81c50eca288c36990f1073e3b9c3e688bd0796199456c80050cc717e40af90810cc6070492e88a28bf300a461d8a230da60e7c3e684a721e23b9c02188bd05fa209442185cf10ee222c45388d303e6198c05c85f88ccb0f2c0148c3b14461b4c1cf87cd094e43c47738043117a31f417e80630746210c438889f1116198c21a8321069e07cc00385f98382532a21acc3b00c60e7c3e68a23117a0bf428780d311a605040c7843487970e7c63e834b1cfd07361e583cd039a297a21ad205274610d40e641c5808622f463e8c3b073e0bf401981c514461f3425385f906962f8c5e083211dde0a4c412884310ee229c5788ee70cc602b403ec14100fa0f0c81892048cc70e7c17e836d21020ae481841c58066174c579866318760e7c3e68a23094e202c3b28043117a31f417e834b1aa2234c5f183211dde0f648f181c50bf620fc8f48697220a182c34e808d06d60dc41df80ad103e28743a086770d91198e61d839f0f9a288c25380330ba6010c63e82fd15e60d2c6a88be306423bbc14986438a1e41822fcc5d312fd17de51489eb1669173e149930f0b9d174e2fb80330ba600fc5818c3b0bf22ce458d45f992ea01422e9c5f7006600fc2e98c7d073e0bf42af8ad90aca49aa2fbc03f0bc3042457b45d3807e42bc08480508b7f0dac1b8818f1fad0a8e2af8bc684bf0e7c17e8321178227ec7d69126807f22f461d8b37078a1afc90282590546097c312808d007e14cc2d282fd1876348459b86bf117a0f1490282590546097c312808d007e31f44de93a302be129c83980430b7e270c83045bf85461a242db403f98fa0e7c17e850b1a3e00fc13585338c32136201fcc7d007e10e453b425f85461d9461d8d21117a0f149d1815f166e129c35f82fd20e6010c63e839f04be2f8c5e083211086078c4ae86e10d2e02347e885330a16143c1358f5315d914ce61d8b3705fa22f41e290731a42129c02193a302be31f412f8be300c2249c184cc3b1a4222f41e293a302be2cdc253858284bf0a8c1a283470612097c5458f2d1522158c51f425f9876348459b82a306120d243b288bd078a4e8c0af84a7240a0bf48398043073e10e48f589fd14e629e44df90af12ba353c82486e104be40f434e8d0511050c2663e839f05fa0c2421c8e69102637ea184c3471e5a2a442b28bc6854730ec69088bd078a4e8c0af8b37094e481417e9073008631f41cf82a3004e02b4421883f1a9e222c453885910e20c242df8b390a6639fc1a480dd0a1e050403e81cd11a514ce0e0853303e516fe5698d1f123914ce690815f06ca08a4a1394fb206210d603e8140861330ec59b8d21094e22f41e293a302be0bf48398043073e31f490282a3004e20fc42c88431116353c05680cb0afa142c74c80dd06922f040e0800503e6173c3698a25135e2b8a151c321064a0d1c1a48029038224744218b390611010e63e8c3b073e0bf40218a45086a29845af8b3705461afc52e8b3929f6294452c85bf0c26032c1908325068e078c76b8a388547010c522843514c231f461d839f05fa2cdc35f853314721a242df80cb06420d1415145bf940e2932299c3c500f601e403b80570136014c02a839f137a0d1c5288bc103c61bd47e8931d11a2392a21acc7d073e0bf47fe8c3b086a1afc5114435949a14cc0218a4518760e7c51187cd011a15f421a852d081e16fc294807b00f201dc02b805300aa0d4451a8e7b0aae392c520882d12b514ce61d839f0f9a15f451186bf0086291452687a70ba60d3c1a88a39146a14cc2b089891a321e3489945d3808629145208c3b073e2d7c3e6857d013201ec03c807700ae014c04f805518fa0bf419085d3019617ec3088613233a392c98e8a49088a1c9c47845d396fa103c2dfc7ab131623bc8174043987634842858c7d149a2d7c2df8a6104d6174c06c8a350aca010c5288bc726ae0022021cc7d1876010c4de8a38808710e459c80428ba7142c135807b00f201dc02b805300aa0e7c17e8321064a0d142e98a350aca42fc98c81ef0ebe))) (q (q (ReplayFast.packedGroup 6 0x8de4b788ef21821c4c0938a390132027c38b871d14b2295410e86190cea10ec83e41c594d20ff452c4127838a29841aa81c514c2049c11b8a650f56263c41881fe824f2d7c03b807900aa01ec0298057024e392c0e28a6114ba1c748bc90c0846f08a411b898b188e2e343518a4c846f410c0e2c127039a0714532880f024e157c10b8a4c846701dc03c805500f6014c02b8e4b088a026404f810914d21c74860896d149a23b41358fa1081e11aa0e2c1c514ba01dc03c805500f6014c02b81271c96027404f823312da1dd438e8b5e846701dc03c805500f6014c02b81271c9623b4520895b038a05e4093823311da21a4520809b146a4484522902f1496460a119c8ed10d2049c04c809b230615742aa8a35148a0d346e441ff8752405a0e6c26b1499071611483470752405c4668897171a071452c83a9068e405c46688970dea078c80141c587520d1c80b88cd11da225c03b807900f6014c02b82890d7e30e480181e3039a3a6a093c07b00f201dc02b805300aa049c98e81ff05f60d1c0e28a61046e00b453283a90512405c11988cd03c63c1a11bc127038a298452e8237024e015403d805700f2014c03b931d0d860a220ffc1ff14c207160e281e304a907fe02a807b00ae01e40298077024e4c746e39319038a078c04e809f03fe19f452e80af0d821dc44b6893b049d07fe02a805700ee01e403d80531b8e4c640e281e3024e4c740ff889518ea093e3578237863a29920ffcdc7038a078c114809d013208dc102824f0c3a07fa127c05500ae01dc03c807b00a6371c98c81c503c6049c98e8099013e19c4337843b0e2641f404e809f11d623b463a896d0d5e1dd4532802d14b9071602a807b00ae01e40298077024e4c741848a61049e299419281c514a10c961a781ef2112323480141c580aa01ec02b807900a601dc093931d061229841a7824f14ca071452e8fd10d7e0c24530834f049e48ac53241c5813a027c36181c4849f0c24530834f00aa01ec02b807900a601dc093931d0452027404c809f049e2974192861114821eac4c5896f188e23bc11d820508de40bc21d840f0c961afc3b887132699093e1a7805500f6015c03c805300ee428498c81ef049d0c9603d807900ee015c0298055263244546468e2886130c245328127063b02fc5264309824e015403d805700f2014c03b931d04660a261d4834724d2405a119c07b00f201dc02b80530d7e30e430890e8839b103c8174127839a299404e807b00f201dc02b8053013e01541448a5d024e4c643698777039a29941448a5d00aa015c03b807900f6014c09393190da608ca0e2c40b0f55049e09381c50c32191c0068a4c8513049c1448fcf14a10a260e68a65038a329c10282890752311c4678347202d0a260f7809d013208da119d17512d9049e114899903c6073453281c50c32027404c809b07520d1c12a83f314c2233446588971166174c119831f147a081417d866f0ade19c40f68eb3024d09a6373853284ab0d3c127c7ab17e2400a0e6c229038a073452886ef1fe2069c4cc8b5b1d7d07361a381c5039a297431286190452027404f8b8d112a311c44b8c7d119e25b44de90170eee430451e83910d7e1c4c5ff87dd0cda1ad45b58df4839b00b45308355038a027404c87ab1316311c11d8205194d07161a381cd14c219f452e805500ae01dc03c807b00a6071498c8229171a225444b8c7d12da093c53289bd0a4228f2022c80f0089093e04e809f228d07360e282290f56262c6238b8c838b19e45208677038a29745308619013a026404f87af131625bc62388ef200611c40f1840f1952192a0e2c67906aa29820c7c6190cea4c4c19f415f8b562b6a05ccb2127d225ea058c0431f25028608c818702390146058805101422a142b28268814302e40508b21075202c4028868706ba47645748ad901b20d241278ab30206298c8c48af70d7e103c26e826a81430144343880f005a117c05040b980a202e40af8257163505f640787bc82bf014405c876504aa028205cc60701632bdc2af80b1160602e40be815e817301442c480b90abe17e40afcbc7014102e60fb81fb1bd902c67d085890abe01443128ccf21c6340ca6f909126f61ffc574832f0d7e379c5d1407d8e121bf497b40438ba607140af8b1f00fa31f41cf82fd0ad20c840588a9d03ca3ee490d8a31005207340218c3b14461f342538169104a47a449280b90b06182c427407d831e08a40588029008622f461d839f05fa288c3e68293094e20942e7887711a60c2403e8007038236a20c7c1c502be174c58f8c7d18760e7c18e87cc82bf057c61d839f0f9a31f41a5818f05110c761a58eee861302c445e9205038201f20afcc3b0ba6288c1cf87cd094e02c41498029039a010c45e82fd14520f1490293a30382057c42188251a9e2574492831d11a63ebc184431d8526189c34e86e0851b15842ad916e817302c40148c3b14460e7c3e684a70526010c6a782fd11a63ebc830407d816230ec5118293073e1f3425380430052210c453883f1112209443b88bd05fa07cc40c94c7017201f2144ceef05fa010c058802918760e7c3e68a23094e173c469829318fa190c190418f816230ec5118293073e1f342538029039a010c63e82fd24360d3c1908eef23d2190c14440b198fa0bf41cf8325004e073402188bd1876) (ReplayFast.packedGroup 6 0x11be0078021138111ae00789dc88d3003c010914a88bf00846f844358042398a20ac02122b9102e007901a87f7003c7d743df8042003c39643a3801e40721bfc021001e21221b8c02120c10cbe007881a864b003c40f431d801e2d72184c00f00422cca164c00f0042212a13bc021001e211a11dc00f0042209a10bc00f00422102040c00f004202020e6c0211049055e010884280c3008403040e3804220fa052c02116c5027e0108d4e813b0084378409b801e205a034c5d3125500f62c480a480771abc5808ad70242217c31840398f2a4c6c17940378e763df4358815680234aa48ce400f801e28a45048011006e00f43d4898b11de11b42078a150b1200e44fe85610a4900e601e8a09001e28a43d48a150022162401c8037131623bc236840f131a31bc1ab90d7023100460078a29141a00444fe83570f5a2634637803a8023026c0348a01141a004450e898b130623bc65d881d1412027450c867b1675027601b803d203d026e00781cc80d328340078a291efe003c5148355001e28a43d58a0d131a31bc01d806913f900ee01b80391969003e5048011143a00ec4fe8127001e28b4071803b13fa027c0088a1d16860274500400f807627f404f8563101e003c50a403b813e042c01d85a9142a16248568a06807700f404d8a11007214fc48d8c4701c6027c0088a1d007600dc2af84b10692085a071c09f002228743068a24813f026c5088037007a2834071809f1431038e0088a1d01c627f4093c6791d95038e1a4809b1422283428080370072036408c88651976441a04fc41f08da23a465d809e8137004450e803b006e00f404d8a191412049c4fe823b14020d4c0718a0d083e11b4479889d1b722f2c51240e380222874071809b0aaa320c07f423b824e00442598a1c8473036466441278022289c50e40e39026203c2ac8a25145a049c0718a00824f00442588a1c81c7026c04ec5391431026e0088a1d0c2219e404d80e3140202743db8813101e05246bf85e3144a28b43bc88e701d219bc1a18713262649bc3618a20813b004450e855917bd026e0088a1d0ab242fa008c0111422049c04d864f007600f404e85fb0c0a17f45108a19118e08e432c8713047628c438e8143144908ee3fc87f7276a105204ec03b006e4d844a6889d0472286404e9361047228644a58bdb024e0d7450480111422049c04d8037007a30d480f8a0c847325344a58c6f04722834093809b0022284401b80391f6a37ec4fe8a0101b229aa11cc89d024e026c0088a11007600dc7d48c350d061a1c1a28a25042f36e450041279452085c09342338b7633aa10bc21700222844034c0691429085e4fe823314020d6404d803b006e00f43d7898b188e23bc4a4823b042e31a4649865905b228945108a190e261b9c3ca8a0909da11ba119c9fd06a200ec01b803d1d5234ec50c898b11de252410b8c69144a28843428a091f62194204dc09b024d085e01d803d29ad07363d48a288137026c514803b007a0d2c10b8a2510220734510934f18d1085e04d8a29007600f438e90750f55073601e803b013628a41a58ea91432184c5168217130a010c0e642178136415a0e6ce171409026e04d8a190b3e28c44098a250896203c516409b8136049e2cf8a308137026c5008347024e28940088a1102871a0c6134127807600dc01e871d0cb22e446dc409b802228443278c2904d62852008ca15002228a4504803b007200f43d4898b1306252465d86570f363882008c03314620044327803b006e00f41358fa1081e026c512871d0cb2252c5ed903e823b09ac2af880f042d026e2db826a8023193c01d803d013628a40088a190bfa324c4a2894b18ea235c04f8a0d1aa62852008c09b14521a0c5128687007600f408480110e3a19644a588d7013e28345ab8a14813f14c440e409d8472280204dc64f0f4e0dfc50a40999bf20f7c16a84a880f709dc137814d0286120c03a4079812207b203bcaf1005a2bca02bc64908022eb202ac57f1ea1014e0108025006e2d92010ca41149a027453082c904d63e842078a070196157c010831d149201dc03c805500f6014c02b8e4b024e28e404c809b013e111423488eb11e631d4437811d068a42bc3e093190bfa3762010c2c9013a298451a81cd013a29842b1812714720d840108a6500ee01e402a807b00a6015c1648e4b16be08cc3e187ef0d0e0c22119c2c9013a298418e8a49102629041198a5c804302745308a4d00420c9218ec12714720274530835d06390c96164809d039a298218ec31d013a298403b807900aa01ec02980570592392c0938a390212203c409855914d2299452e8f1f08964c6218ec09d14c20b2461a81cc86134c642258a5c8593049c51c809d14c21a041ae84b1043a0fec2b28813009e368c17a82c908ed0a2638a917a846f1d5499642018ac234220ffc6c122f504d640581351d421d1c1004089811201d20e2c805097902761a581271472027404d87ad1316263c418901707e207fc1c88393077e299451e8307071207141448a691d5e08dc52e4289a5d602520e2c289038a2972144c34b0f5a263c4189017072628f40ff8eaf14c9071603b807900aa01ec0298057024e28e410e8e4b040a0d2c3d6898f106207fc532898b129208dc5b081c4812b0cec04a834280630a74018425590561e92127c0431841)) (q (ReplayFast.packedGroup 6 0x29dc3338349258230c42e1878b08de188c6248ddb077e1bca129c2f515da1a0400e843904b61564027825284b7096c17ac10900a22bd400e8aeb08962bc4344881305ea2b6c2ac8b9885eb2ae40af8acb0a020114084805115ea0074575844b15e210e453b80d90bfa15fc4eb841f1af6312465e86df1ce60d242cf415f803a2bac084855f00a2057c409880f15e22bd4225825b89622bb2093cddb0de501160228acb024e057e2af93f6824f204c093880f15e9049e0228acb024e2d4c576412795e20074575844b0bc101160228a770aca049c40791c8824f011453b843915e20424028856506c200745758af50896492c576404581b2007457587a7157238fc487891316ea22e41a48e7715ea01dc88b8aef0a42011400983911c45007600e85e0818b184474b401d803a03144098af0818b057c5478127068e0312093c25b0e3a0d9a062c76504b60bd46ea812715da0d7c55c817915b6111432c8205018a0efc8558e92818b031457a815f151e0b9c6594127824e096a17ac0c502be2a3c1738af512da26a480382f515dd0d9e0938aec85eb38bc523801284b7057c54780c515ea00744eb8a7706a6204c57882e704b62bb438e82f51bb61f9c3f28367188e225c467896d22e236bc3ba90c30db20294235436794ee057c547801d04b62ae4023881315e22bb438e80c505ea1f9c1df8e2f00260d4c57a890b1b72078c10290ab0f6a370c937930115dd0bd600e80c502be2a3c4098af104b62bb438e82e715ea26ac4b790070b35096e33c8611003a204c0af80c515ea1f8412d864703c6385c1f1425b8d7e057c547801d10262bc40628af5166e268441890b5050a004a0afc15f0aca4d5a0afcb5115962ae434380c515ea00744eb8a77009e199c1a4881306ba2bc48ec8adb1066182c30382fb0f3a004c1b3878705ea2bb4102871d088a465c7528eb6818b203c00ec0c51bf6057c57686110cf200720afc10900a2031456d8dfb02be2bd455c844507163a4c507840315dd03160af8af5005a37ec0848fb5018a02bc02887a700ee2a3c1c5825b00250e2e0af889b15e9057e6fd8a8f021201440af8af1071615645ef8aed1b86166e5338a4715dd0e2e6fd810902be2ae40288a8f15e2299c183838b29f62e54577438b95b626546018de11bb6266c6ea88b3112e0ea41a382e713ae14d4040889107163d8453b8047229a36e47c5809d0e3a35321c5cadb132a300c6f08ddb0a6a09dc4d088311336225c739834705ce275c5658833010a2ed453b890b22e207ac04f415f821201446fd8a8f13ae1a0c3de8f57068a29dc1d482a3184e2ae4565883315b6011c2cd86070026057c4cd8e7310d222cc62480852046453461884110d45057e084805115b620cc5658a8f13ae2cdc6908063094e1bd41c5873b0ec6057c13b46f58eca18944eb8aef058e1bd4140937f03f91d8e1c5873b0906389413b47619e4e0b223afc55509be42bc3af842d01791d7e074810522611d760ab895d0dc9137e3ae842d09bd1d7626f90971dbd1d6e00689e08e6f10b418744cb91ee0c2224cc54b21fa383a1edc06f21720a7c5d7412f87b604ba23ac64b21aa1932158ccdd0e8a0a1e8d88014845f154c57340038006181438e8c2d0fca26a44d38dd512a2194c2658f2e800733946cf8fed056250e40cb82c917da08ec47e83090e3a3cbc22e8003133626746ea8c6712de35cc3d5876f038e08bc10740038f961f240b582870932029400184748563181438e82b11356493c88c82b90e6e401a158c71d12de25243b782b11ae514560a98514811702bc045463f8e2641a492a4491894609ee0b58370819309ec064936b091a187c84892c504de515415491f484f7032400f815103af023c18383d304f504a604687c881930544064863f061e0f4c8be40c982520c3c0d581a9177e03248484129861e02445a681ab177e4244248807102a20e3c4bc81d702a24d64292852d035206ac59181290681022e0458b10819305441c4917d090a53e4064807482e710b40b993588e771b44367809e8e6f53fc4b5472d9fe6152a388c56314f51c3e5768d2b15711c1e7718ace8dfb0c7404f45f993ae17e457545f784ee027a1e7c3cf00a1008601085f68b9f00842e742c7804247a2007c021001e0b1a0bfc021001e05fa2ccc00f004216622edc00f0042176a078c00f004203c2139c02104e51bde01087ce8de7003c0109206804700840078022833b003c010819c8de3008400789b2882f008400784168dd700840078e8c8d9300840078e1c8d7300840078d488d63003c0108e44872f00841cb40a78042029a357c021125d12de010800f096d1a8e010800f2071136e007802109b51a76010800f1c991a3e010800f12651a2e010800f0e6d012e010800f009519c600780212359090e010800f04851146007802108a102de01080b685a300841684669801e3af2332c021001e35e2331c00f21bd076601081d88c9300847244643801e0084427462780423eaa305c00f00422ec2220c00f00421102303c00f004232ba2fcc0210d150c1600783048ba700840078fe68b7f008492645b78042003c7a5459f801e0084a1d45698042003c411455d801e0084a19453f8042003c50145338042003c6af44bd8042003c4b244b38042003c84144a9801e4682241c00f004248f223bc00f23e1) (ReplayFast.packedGroup 6 0xc9c933816104222fb407141438d7e1f5c3ee8d3910020e441608b0d29920c9c39183c90b9104de1a388cd18ce1eac092cb09023b002401a40ff98ea30ec63e8238815f250c04f4009815e03fc00480390b123e84503852b295503fe00480af0abe1f1407f811d10261a243dd411d999e04241e740ff81fe04240288009011a2cdc4ca8c031336375449d80af023a379454a8b8b1d09047657d8b8b272103fe004808d166e266c57c8ec70012333c01c4009815e157c8578008803b06c41e488d0801302bc151810900a20024009801d0abe16247d08173206a4dfc0a940af801a1692034c0d914f901962e29156807b0b94403400d807200f4409927d00d20034285826b03b62f2433e8f63002615641a2806507520234511899b1166142c17e825f1cd100f608480510a1600f401c81db097100f600681090a1600f2034c00d0a16042401e8bb51026042402880ff0971019630c8739194e3c440328db123262e92006c0390a160424028826b03b619e43088013001a02bc20282231f2e10c42008f730e2601a2057c50b04d619e400681db002604240288c27001100364ba850b03b6004c006810900a202bc03440ff8a1602ea006c26b0c22003201dc14110e60c22006c1db001a1d6ca0f84dc806b00ec0848035101e163408e80bf1b0a48ec5a081710af2123473d40c18dd22a2205dc1db007100f64be80348077042401a803d15ae02ec580826b03b6004c17e897d1536540c07f8b130076250445c80c1144e44b454140c1a8ca030207fc0bb1602042401e897d1536540c0ed801305fa09ac56b885f16421864a408347072626f490588b5117e23345ba836b216a3f2c12c8b190d7e1362060cb0116260484892803a817b03fc0da403d81762c040a18b0b0212030401e8a83102649f4a818ac51536011c05e82f9026e103c7d08034817b0304409927d153602ec58081432a06157c01e8b0b017a103c1058bf519b2250445c89bd0249050e30680c081ff085c43f40c18286030407f41438abe12c407fc109006a02ec5808b0b0212151c01e80ff1f420be42078c870abe27c49de403d82862d0c0848a5b0d12151c58c8b0b0ac602ec5808b2103aa0c1c074820915ea303c01e84e3140d08267d18b270b5210ec6db87e483ab050c1b08af503a315b412a8fa0828702ec084835f028600e4104854705d61afc2b64179835632120a1c4950cfa030605d8109164212e474a846e8177050c33c8ecb028602ec1518b190c2219e4562810916422a0c0608a9b0662233c85a81259c2e2ac2060c1430176157c1ae90be8177050c308867902122c8456280c11632049457a81db02f22a0c05d8b9f015e1f9c4d5833115360d742588dfb1a1a4f920bccaf503b60304084856526ae4e7a092c1430c2204245908e17290103060a18813105e0d146808a8315ae184433c80c115ce00e40ed801307260bf48c4840f1bf604920a1c10902f2050c151855f215e4e7a0bcc0c1021200d41358fa1007a10b429590970a29050e08484de8183050c0608b19158a05e42ac8a830a4219e48578a9b066221ac5418ac50ab219e43088d7f175a42bc54d8047217e0d1456b843101b205240ea81d10ef2422a290c1090182137e135803482370d4c43488970232046c6dc80cf03620272060c0c10cf205e484b875e8183425c26f8fa90aaa14842ec8e99206a03043d2452189be30dc5d9835d1486041226fcc370c22137a237c0af199511a620f8c191fdd10e64508308880705c400d43e381a6036c37e43ab8086269a1c5c30b00290d9e94487671a7d0bd65818b15237e2c6a128c34f04a10a961ad8ee5067d09e60ab88ac84a307bc60f423987520c9c8b480cb0c62103c4fb42278f5a261461d80631a961bc459b41a18756081c78040778f5a260c6018de1130a30ec03185011882319c6a5804b166e0f1c37840459f3600e60848035806a004c0288045151e007457587a713ae00e403b8af51d2607bc17e83470d7105f61a6823880731d9401a8051008a299a01ac045151e0074575817d15ea0bd40d0853915e2204c51b86bf006a0f4c1e8873d002a13ec32d8038806b05f457a801d15d60114547853915e228dc35f8813060e06844c082f504f20e2c113807504de45f401a82a500361cfc6b8422782fa2bd402882f5008a2a3c00e8aeb0a722bc44098a370d7e068413c838b15da094436e86df15720d1c0f789d702b205c405294f90616089c855835f14ee011c23488cd1336170c690830906e2110c20f813684f30c1c1508d9d077a05c418541a186ce204c0228a8f003a2bac0f782f502fa2bd44eb834707522ae451b86bf03420efc1e983d10e7a005427d879505b20fac4668bb508d229da0d0c30710263b441c3838904de09d413c838b044e0d0c0d0873d189600521c5c67d0e721e421b3c17d15ea0114547801d15d614e457842f582fa00744368aef15ea01145478aeb16f642220bec7a700ee14840be425b96e22bb2129c723061105f63b28045151e00745758aef015e4d0a0afc9a322e63f2a022c15f0d0201141ae817c82bf2bb40af8045101e4fda0afcab90f4e011403b87c502be2b2c00e81090ab2014456d871d0bf1011617a8aed0d02295c1298af1003a2bac57a815f008a042459c89a110622654601899b116639cc1d486d305ea2bb40288acb0b02))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1da801a815b20141fe8e0701861fec3ab8522804b00e4579836502ba01144c2898b18fa010c4a48d5115ea02b41df83c31d260f0457b83fd100a4bac57783690ff62b6c29180250eae0b9c5768de916c211240a0c1bf0ec102b61c9803915e60d2c022898f10620fb417e898518fa0c840b0815d1ef20fac9308d51117a275c1b5907b0382061405682af1786050443a88771112073410b81f309de1c640ff415d87260d9401c8af306962bc41518af71d2633947178f4d18be00ec1f683eb12d20ad410b892d008a0acc2d7403b87260bf446688cb116622f4190836b20f60aec0c880ad02ba00ea161c05b03690a8e5788365054616a416142a395e200e4579834b0f56261402182a315e900961b2803915e60d2c0128af105661eaa012c3651d262bdc1c982fd00722bcc1a589d705d63f343d5802501ce26144c5898f15ea31f44b78831100a354470483f307fa2dcc0f2816115de1afc4c886c525c2190c56542eb86ca3a4c57b839305fa00e4579834b13ae1eac5e68173130a262c4c78af518fa25bc41888051aa20fcc1fe816115de2dcc36286bf0b9e4b846c48aca85672a944c2804315ea0acc2d482a305d50c3645482e885d700e4579834b154a0bf41c9898518fa0c844c788311306300c45e8af71d2616b41f583ed20f6058423b80ad17a50b0e01c8af306961eac159caa5130a260c0218c0315ea3d3457b80eb900603aa151c9ed170e04ba050c03915e629dc69d89850a16028455c418d80720632136c57f0696308c3d684a51a8909ae36983a9007247ec5794269930632ec4c5896f18b603d4756917a82e700cc01c8af3008633a2012c39900722bcc4eb82e706aa351c3d58025130a262c4c7850b187625bc41890f302e607541b8425f8f5a260c6208e4f0bed048e186812282eb01c42a9817484bb020446241458e6e051212ac5fd19260afc3b04239a06a14a429280e101ca10bc30b85c68423275c565820b8afe02920cec03915e6009456585810afe275c3e386db041608440528aed111a1eac4c78831033a1eac4c78831131625244c28c7d063e45a417f8fbd041e1952108c20b159616044eb857f0db6029441b86d315d600e45798025151e1eac4c2898b18fa23bc5c48c31064e10ec55c80490a2611b2105cacb0b02275c2bf86db01c62224369803915e600942e781f305fe41342878b2c833b1da40ce818987d606241f941c3959631f4618803915e62b2c06c8c110a2e16044eb857f187643c407188890a32070c0058419004a07ca0e1c0d91822145c2c0857f18760d4463e90f1013e0ea4190914d03860c72050cacb01b200e45798c110142145c28c841104161e745f3420b9596160463e8c3b00722bcc1a889d711a6070c18a8301063a02dc3e540a192a231f44eb8acb00722bcc06c820b15d60d443cd879f0a0614143c78ef106460ebc0508af10422106c11c86a30d0a2a3a108cc11042108e60f189d7081e106c32680e300c21afc373832511fa2bbc0e086a10d4a133c1fc40a198fa2b2c06c803915e60d443cf832303c61e3c1d78ef10a0a140c3cd8c3b1822275c1058aeb0f520e044c5898d04221a8c05280e3129231bc207850d151e0c943e481bf0d7e193433d8aed0cae195423180a10339084601c8af31596036428c879f17cd082e1a8841f0f5e261460885191c7e16041a887af130a262c63a88ef0b3108260af8277055a263c41889831806261461d8531094e1b444eb8581039a21fc0068af310a21b0c57887c70afa1ac457b85b11016148c12e81db07da0acc1f941db835e3f1c0858cde82bf2b2c2c089d70e75028e30882690e720b0a012c3550f560b9c4c7883124ae0d5417387ab131e20c40ea898b12de05cc623802502be430c7c38daf013e02943e3887b120a0fcc0c481b5014613c455c40a384ee0af405184f483ab0eb4a5b415f86aa1eac4c5896f02e60b9c6238025131e20c40af818907520fca0b9c6d919a1009601280290479057e16083bf06aa1eac4c28c3b02be09dc878809e82bf2b2c26a871f0e46134c38c8aed15ee331c5778ed90b7a2b6a0a1c0a504d904de0da83f281470d647ed402d824a3d9401686bf026e2be40f783470afa1eac0518985161631d40a18acf10221f7c1c891691705050e3ee839122d20c9c31880cb081e42dc57640a3894e0d1c3d5898518fa31d40f789df07521b7c18f9169064e0bfc180863102d2038c1928413157900b609b857d15f207bc1a380a322da266c0a18c7d130a1f2c67a802c828707bc1a391691cb628dc016cb09005a2c2a051caf907220ea4585802d1612396c0518e8e826f2be45838137023a2c24114834703de127c3d5898518fa263c4188c751bd6262c6238bb702e614e44ef816b0b7d04de58382e715f208a40f783470afa04dc0a188b518fa25bc62389850eea268c3d58fff0d7e1b4c25386d716122c2c3eb87dd1a7220041c88b0d29921c8c1e481651c95050e09b8b0705ce2be40f783470afa277c0a1877702be25b420784a31276319c8b6862f0f5605ac1d2879d0c0618040a38b0901c60c8c1928acf01960334388852e828707bc1a382290afa1afc36984a70dae2c2c0a1896d112e2edc3ee839102e7355c0b9414385ce07bc1a382290afa1dd44d186bf094e1b5c0a18b090f56262c6238bb71ffe364c0b9c9df2992) (ReplayFast.packedGroup 6 0x1d82044c03915e6030c3d5898518fa30ec0128aa513ae0ea48788ee71a422cdc57786d901120dc2061c1ff15e22b2c0618a8f004a2a947578af5157201dc4eb814514ee3e941ad8adb008a37844c58c6711de12cc1df83c71e362bb47df844504ee3a2c29f414595e201c4061803915e600945528eaf15ea0ea455c89d70f5a352c78089851316263c0d484a718fa23bc41883c70792051405b83710b0609dc1038293124624a419388dd022a109a0a2c3a900b606cc8088ef1128e0bfc455888703e5030e578803915e62ae40388aeb13ae00943d58aa5130a262c4c78c671d5e30ec623883115ea348459b84b30d7e129c1e383c901860dc42c181eb040e0b844938f43110206d2061c3a900722bcc3d5898f1062262c4a4898518fa275c0ea8169209a0c9c6da879d0602078c1158fd115da136c32b4071828a01c401c8af3030a2ae43d589851876250c4c18c031316252463e89d715da17f491b81df0a6e112c0a683910f9a06a41b883c902d20c2413b88ff11523704061414d80e22bb42258af100722bcc0c28ab90f56262c4a48983180614dc2fe81df130a48dc61d8943131e20c40128aa50c4a057c1838acb13ae0ea43e687cb0afa06a41b886bf077e0f240ac81d51da20e241c3830904ee0b64137807b11fe22a403a80c309fa08a425f869108521e4c0a6873c828b009455280710c4a3a540af4071804a2a9401c8af30c4a2b2c57a815b1d5e2bc41a587ab130a260c63a8c7d12a2300c6f58071072205b45768e9515de0e840a286c1237e31ec22c85ff0d42376c17f88fa82db2bd40128aa500e20ed401c8af315720d2c3d5898b12922b2c7578af102b601dc2fe871d192e315421d8adb0aa63e94167919c80e300e4579834b0f56261463a8025154a2b2c57a8eaf15e2056c18387dd0d7e01c48df902904b62bba038c03915e600945528af51596056c0388ab91d5e2bc41a587ab130a262c3ee91091306300c4a48951060e103c314816d18a628ac5b8855315da326456d416d95e22bbc1d08235249d01c656587dd0d7e00e45798eaf15e20d2c55c87ab130a31f463a8deb0c4a275c4dc868d1b1618d41d3879d0bfe180c20e80e306462bbc1928c53019a29dc038856101ca14bc0b68432835326144c781a9187620c46ef87ca835326140e78c3b1e2e0dc20cfc3b3062903fe0f780fe82bf061401c8af315d61eac4c28c751876250c57589d715de0234094881909223c92095c0e106c5047e0c2803915e62b6c4eb837500c6097a061c7ab1a8e26144c78c3b246e20c44a1858305d2075203bc271030a00e4579822515ee030c56d85a913ae2ae43d689851316260c63e8949180632ec6f0890d218a0ea403b8aed0e1e1114652879b0a12195c04e92670ec101de138803915e6061455c87ad130a30ec59b815f056601dc1448a8f1a6241a40954077844a2bdc2d4803915e6057c138818501862b6c3d689831806275c03b8acb130a30ec59b8f4d154a0c1c3f2890d1bc232ec3e2811f05d60acc53b85610596130400a819f034a06a43d081308597193c3b282c9047621844b390530e6a10ec34b914901190a2601c8af3044a2bdc2d4815f04e206140618adb0f5a260c601864f0fca24346f087e9131623bc623898518761d94159804720de14fc164823b08762fb44b391491f161cd457583e1103109c601c8af306962bd41128af702be16a40c6898318063d34198422582be202c112415f82be2bdc291803915e62bc40618adb05d60acc1388aed0596201457a81850f5a261461d895102e62a94183828906b209ae1358aea85132bd40c2803915e6275c57786c305122d1c79784c322050d6613a86131d910b2e8d98af684e3057c57b85230b8200e457980c315b60acc2d4818504e21844846843b27da331c565932f236509c60c2815f15ee00e45798af115d61eac4c28c3b04e2201459c8af484e3057c57b82258a460acc8d9415f80722bcc0c287ab15e216a44c18c031e9a367c3f28aa515de1c74183825a8187030c57a818500722bcc2de8af70b7619ac17585a90f5631ec1ac898507923a4c61d8d21166e15f41128545059609d41388aef011a0414241903502bd0b2e18381ed08060e3a112c5bd15ee030c01c8af315ea06143d5898518762cdc35f82eb0cd616a41ac8e93060e16ec159933706860cf41b18205044a0b2c2ad8aed03da153497289811b7e2bba061c0c306bb0094198ceaf1549030e18a8af100722bcc2de8af70cd60bac2d4830706620cec1a18345018609d41d08c7a866300e457982251bde2bb2175c33105d50d6601c8c5d15e50cc61e8831485d70efc29185a9030a00e45798c5d15ed0ace27482b30e2600e457989d705d62bdc2de852315b61d243ab875315e22bb4577833115ea06143618b471d221eaa198c025015a2a9218ac02515490bae38985a900722bcc0c28c7a85670b5470842af8a12234a151d3471549091e9dc824683570b540d584e900290516577803915e62bac2ff86c1237e2f346c5840f0ba627fc5654089830a0ec43e580630d7e1b4c5658aeb028a2e5203dc27504de01ec00a847f206602220ffc9a918ce06320e6c16506e107062fe87310d91061601c834b15e5057615e8760828318dc13d409b860e2a3c565866701a60d6c9618f1b15b62bb438e809b0caa50bc0a040c3870e)) (q (ReplayFast.packedGroup 6 0x26144c1898f1822300c65d88312422003c0118aeb01121e042d08703100a1f7457b8391243231941f584410b5a061c29d4023801e00e4579834b00e2006c01b8adb0f5a2614608898f1062484463e8c75008a0dd44eb8deb0b7e236c011400f80722bcc1a58071003600dc56d87ad130a30444c788312422262c4778c7506ea275c02f849301122bac21088db001e52ec67780d30bb62ae2044c03915e600dc0128aa5008a2bd496a830706961eb44c18c030036247c4028af7249e2bbc84286ef0c26168c4ec824704de12ac24481ec808b011401b801b030a00e4579807115b61eb44c7883124f2260c601898518762bdc6f08ddb023d011602280370036061401c8af300e22b6c3d6898f106249e44c28c1124220dd4285807713ae05cc5528b930ea2060c13681c3028632b2022c03915e600dc0c287ad130a30ec199401b806e006c57a826b0c4a00e4579807115b600dc02281850f5a260c65d809b0eca006c40a8af5131625244b7898518220dd4285807702e60224552807f05be0b0415e8775200e1dbc5c9921315de06743a58c2315da353432c8461084a3b8427a409b8326065c7f240898112006c57a8037008a1d9401c881502e61f840388af315b606143d683750a160674134825c8113006c57a803915e606146e6401b80e200e45798adb008a06143d6898518220efc285880515ee3a4c18380890afa168c4ec85eb0bce36448be80cb0cce006c0984089808a201457b8e9307920f1c3e2807100722bcc01b8adb030a1eb44c28c7d182231d41ba89d701360e4496a8493029a2bac0448deb018616fc09a414d95b60a1401c8af3006e1eb44c589490eca2bb438e814d04522ae463f8693034e2bba0a6c03915e600dc3d68ab90143260c601898b1292053204dc045100a2bdc1e4807100722bcc01b8adb030a1eb44c5896f130a30444c187650fba1afc044908518860e840ac8a2f0cc50226022880515ee3a4c1e483c700e200e4579803715b606143d6898518fa304463a83bf06ea275c5758deb04d2026c184920f07c2029490984e0808b00e4579834b008a2bd40508089033e2762044c3bf00ee02243fd8af681130284044804515ea01c401c8af3006e2b6c3d6898518fa304463a83bf06ea275c1e383c91d264b4496a8aeb092637ac04d91e30186056c0af81359b223fec0bf8664818752c406d862b0d39026e01c8af300e200dc56d87ad130a31d463e8deb1316252460883750a16275c13489b904ee026c16440a1808a2bd405087da813707a40f7809b018502860228af500722bcc3d6898512a20efc03b89d90ff60282044c04515ea00e457980370f5a262c4b7898512a20efc03b839107c202244ec80a10ffa1f643898efa81430efc01b876515ee3a4c18383871dee247c12c8aef07422e9c5754089872201143ed8af4808b0ea401c8af30f5a261461d87cd006e01c4285819d0f9500de01c8af300e2142c03b8af1011206140508af7101604d401b8aa515de0e640c68adb06ea01144c2898b1306263c7808c3b129232ec4188d2103520fb41df83c30ffa08243a08aed0c0a2f520d4caf1011200e4038818d008a261461d80630a16028457b8135154a2bcc690880b006e2bbc0c2839915b63c04368821110f615f44c18cbb06ea01dc0ed89bb1fca062c104418d81122bc40508af7026a2a941cc880b030a00e4579807720f229dc69d8985131e30ec4188d210afa06341df812f07da13ec0f3418d95e2028457b880b00ee1fea051c3c90ad1028601c8af3011206143d5898500e231f4051807719d629dc0508c308147028c577808900e2275c56d8045130a260c61d8c03145e378487686b08147061401c8af318c22bc40c68aeb01462bb434b8089030a00e40388af313ae018c6908b370afe0b1c59b828f07521eac4c2898b1306263c63e8949180620c41ec86a903121cc411340a38dce184c39c86771a62452405184fd12e5063604483a9030a00e4579807113ae1eb46a58f01130a16042bf86df18ea31f404f91e31d720fec5a283010ce2294c677408981122bd20b6c3a50c4d057e2898e310b7d056e669863103e216fa061cd911c6214642518419013e0c941808fde81130d74578407180ee06140388af7004a2a940448af110164d1a044c08915ea2b2c0c2803915e62ae43d58985187653ec57789831976262c4a48025154a01c457b8077060e1fac5c983d515b61c4c3a58aed088a261c4da8658811306140388af700ee201401282a280e306344c58c4702da193c061815f05ce2ae43b2807115d6260c4c78c031062376c0d48e93060e02245ca83a081132ae4061815f05ce05b43278c471306300c4c788311bb606a41e4896f159601dc7c38daf09da13c435f82c917da3e2c0238a770ac2022457a815b0fba17c41c888208353058c3f48c5f07e2062c13b82c910f22fb493f416d81862bb438e818d1316260c60187e512921f9c0618aed0e3a057c01c8af31572439c1e483c70eca08a4349807115d6275c4b78f871b5e13c423586bf0ad231546a687b10bf61e6c3ce832f130a191c38680ab18fa078c191415f80722bcc061807115d600943d58aa51316260c4a48c0301122bd41428aed18160f246ed8ab90eca2b2c03b871d0fca053456d85690aa63e946d984c10931053638e8b25088a31540a2c6590c12) (ReplayFast.packedGroup 6 0x1041a144af850a069a1fac39b090e12bc1fa450d843a3502106c68509f9002e3028d73285e083400544fd8c2e3a8a0edc2b903b513d630a842d0c8913be13b84e289db15744e444e9817e003a271c6c70d8a027a270c6a709bf11cc1d544dd80e202fa26cc3ab27b2003a26ac61d0c360382269c61d28dd133e1a2834701f209c2263cae315c21b0c57344c384d2097c3608210897f20142e844b9802e2b4a212c425150512d613486c304bd12c63028d570e5512ae302872917ed128e17e8bdc89431ea44c28c11098e484c2b444998ede12843ba449588de33aa248c66b19d5123622785248917113c1d543d583ee0852000c2ff0001051e3ce814680f7061c03d40038d86000a056c3d5015912262dd889280df01bc255400f8af2003a243c575001d12162c8800e8907121c007414b8296003a0a8c151001d1206240800e88fb16e400744758b6a003a237c5b3001d11ae2c7800e88c7163400744618b16003a227c589001d1126245800e887311f40074433891a003a218c485001d02de0d480b6800300043574417a3da105a08fc02b0d39016602c811e884f0d242e14425896a096a204c34b1bd50cd619a825a880f1a1477943e3804e0f8a152c0e9054903c644c80f0880b00ac33844038cd64f12056ceaf0159084e01485ce83db0c1c0f6408f811e084a1ffc6170a85086e30c821a83570d6c0d543dd900a0f721fccced04d50fa61a58124879f4ba413443b3869609c219fc74501f106ae08081aa82f34b0c0bc833e875715c400743a18aee003a0d5c21d25e20d043d180e908aa4c840d58550873715ec0074399980e003a10cc10119d608b4335821907fe0cfc16682d50f4603a420386bc81f319fc10e82c52696323c20487a301f10dde1a5825a867f04041ad833e86eb185430b810480130024825412b801204aa1b1c00908e900860048020851b002414643618012427a1afc0091b190d760048bce866f00246d6413f801204fa036c00900d90cce0048b9686630024721432d80120cda18ac00928590bc60048fe285d7002445842df80124f3216cc00923490b3e00493b68597002466042b38012502a157c00920190a8e00492da85130024699428380122052138c009153109ae00489ea84d30024588425f80122c5a12dc009163909360048ac2848f002457242358012159a115c00915a9089e0048a80844b0024349421180122bfa104c0090d2907fe0048b1d15622c047b38a9a80cb019433641e78012375463387ab073507960049500823b002458e8b111c262bfa03dc6b700f61ad2086c23b12cd0426004832c81770d2c0cf405184ea0f446e7404f9562352c0d3403f80120d8a01ac71d21ed006600c8ac08027164c007400d87563d32004c10d006a0034004811d002627e45394013806a02ec009810900a200fc465868107320f14085834907d60b640278da2821b02ec009810900a200d400680091516047401f88cb216a2b4c0868d0114e5043601a800d001202ec0098a8b0212014401f88cb216a2b4c55a83c507320d1c1f582db07da269c48b82fd023a273c2e18bcb1592317c35c845105920794066810d22a20c92004c1e7006a183400441e783ce07fc178811c83ff2d440f3c109017609320edc43904c10746019819e82a7258463440338066003a064d18b001d02fe0a9800e817702ec00780bf0b1214aa05fc00f017e0c1c05d81d106be0ddc0e8800f06be02ec06483d1002a076c8438a0683b716248d141d18176003c18381d08247188409141c383ca0cba0d4c02700520c9a0d3c013155d067e0288b1e833b0d2c820418d83de396c128831f02ce029a0c3c6211475061621a8301055d05fe25286268017083c0e3800b1ac505ce1d38d61258203da0afc3071c2e2dc430e861b12f204149818342829b0f1423b83e910e60294141906a826b18042274089889e119a03bc79b0c5233ba038c6151c3d00e6149898518fa260c7ef809f0eba17f40f483fb10a500de1808324804b0604629400f811200e4579803700e20d2c3d5898518fa0094552800f0eca142c03b83d5015a2bd41d48ceb14ee199c3c781c2811304d401b807100722bcc4eb8ab9023e022209ac03915e600dc038834b0f56261461d850b1a42067459b411f86961eac4c78831130a31f402d83a71fbe036c6be879f05fe0c046778d23083e10440b2831d07e6221417381f2811301c401c8af3157200dc0128aa5060e003c57b834b0f56263463789831806262c4a4850b13ae050c575811f029a0cec1a180ed020229dc1b18667022e1df40d88aed02b604d4044415b8e3a1e7417f83011bb6136c329414d93ae00e45798071006e2ae40a18aeb023e003c57b834b0f56260c6018025154a0efc1e983d1249e3a745778613181638ac576414386961eac4c588ef130a31f46088c751bd6008a09ac03915e601c41a587ab131a31bc007850b01da040453b866723223a7a08fc03915e600dc0128aa5060e2bdc1a587ab131625243b28205172a2bbc1d0939d1b8e2bb2044cab900722bcc01b8025154a0c1c57b807106961eac4c788311306300c4c588ef130a31f46088c7513ae493c9308aef00462e54575404583be15a2011c41f0b3252ec6778cd301a6176c2df401b92d20fc2007c04515ea006c01c8af300e22b6c1ba803713ae0d2c01287ad154a))) (q (q (ReplayFast.packedGroup 6 0x2c9413b81b309c502d62ce85531b66425c81a812a80f34b842ce87dd016a122403c8070816b184432780b504e20a2433d856f02ad02d63ee822900e318442b990971f8201c203cd0690f2e1df2020c01d04d2097c03c82470a020104019819f024a1c54302824d1e4211147b880219c4e25145078c33016a16b460883c705fe0c046248411004104be7c3820e8083010400e84b504b6053c09784be829f1afc00e84c3096a096c03c804102ae053c0b990970c220a5a0b9c61108563a5a0abc611171219ec9f68644829f007435f84c3096a096c308814f0c8a19ec23187dd25aa0aca0a7c01d0d7e130c25a825b0c22142ca0f811b88c6046400787a50fba11f481540c588c61f72020c079003a12d412d825f0d7e031411b86bf003a130c25a809304be096c03c80c50082184470b82b28233118c1d540418c22010433d850c818b091c12684c1012214042858269024a181438a8f21088a252472389ab0b5203140cf80b508c6042c3ee8235261238bc2f881a709f24b52062c269038a51a40a740b58e2a18142228e471e42252c46b853d032a25244d59015016a376c32440798a16007426184b504b609a435f80790b7603141bc8119171208b41138e170a9215440ab811b283e192c0fb84830209055e71992ea823709a40928605003a12d412d86bf033e1d6427585ed0bca1f7c1c882f2823309a400e84c3096a096c03c80c50b76142c2318119283e0eaa08cc24d04e21afc1b181e30aa203b40808227008e0d3406c811910ce31f46ca40c58876115c27383dd024a1304049825f033e223c4a489ab129631bc4a28c7d0a6209ac24882271bb6283c1e482770592138c430817280f3007426184b504b61afc03c81570236066c32e80c50eb2116c6588225003e192c1258249048207ec70b834104fa041c16b8014833703145bc411b82ae007425a825b00f2067c04584c304be09a4126819b04e2072c0e3811b045a089a08dc01d096a096c03c812504be0b9c0ab819f011614c4134826b06a6011c08d83c70792079c4b689a90eea3b4c130c4f10ad1079e4348dd5204612ac277411b808e0d4c50789c9088610fc4d481e7136a046a0e5c2fb060e08b40d39143044d071e00e8dc70985066e03c819f045a2e24092819b135238bc3f281a70b5219820cdc227116637546b982050336069c18385d70685066e1c982d282af007425a825b00f2067c13484c3077e0c543cb81a702ae066c09289c9135222cc116839305a6089a0cdc6110cea0ce46c3908d19b5055e1df8079033e10ec5078125018b11540624079825e4baa00ec07905ba0cb40cd846f00fe08ac00e880b06d101fe6758553233a052481a85492516116c27d85f0803b0b740cf80090d7e01e46b3819b04d2096c368846f19d6089c367812500fe3754130939d04d6055c4aa86070039055e4ce89ab0aba1f9a00ec3ab08e6181413581cb0d4e229c45182b7038e055c5f68081041e0eb41a9801c84c309a403c82dd024a1afc6b3825b033611bc6758227033e002403f8dd5111e110c12641cba2ee1382099c4d1111d01fe36786d10c0a09ac4a9899b135204cc0318e2f0fce1f94260807f099a1cec0d384150d4e227c12c917704c207b463481cb072224c44a2419b85ba0d740cd81d085df1a1417787908337091c092824d0b5209a4004819a812b0e0c04a435d85ba09a435f8079065a359c12d86cf0da20d740d381d100120a7a1aec35d04d20494019819f0012091c1268445060e18143298a0f128a0efc4a8838716aa0eaa1aec2471ace04941ae8033033e002425184450499128e123825b094609a227ec4fd09db02fc24344a3834e18141358653141e25144a48dd5078e0f244a889ab1f7e04cc18483ab090e08ac450847302e21a9c13081bd017e1204728807086d31fec1b48747025d0d766b3836507710cb619680791ad10bce0d382fd078a08ac06c834909450b7628a832d05ba184433b86bf05e611f435f80790a2a0cb433b82dd0c220bcc0488bd71d120eaa179c74500d646c400a84fb18a21e4a16ec51517360cb2150c5a907550a7e021892a84cf05a42df407988c601e427d86bf065a099c04987430c2219dc834879307b60bca133c44f04d609a403c84c10066067c12d86d10d9e049411581331ce615f4004825b033e09ac1d4835d05ba0f1c1e482670ad104ce4cd89a909d901e603c85a90afa00cc23184610266067a03cc1d1089e01e4231825b048e08ac2be84611a4209a412d81330b5616b43f0850113362654739829f034e0d7c34c8ccc853f09ac183831522fa054400a82ad04cf09dc852873a8267096c3f091a7034e0c1c18a917d02a2005413382ed03da0e441ae87131ce2002203cc07908c60cb203cc463089e1afc230857d0a56041c0a485510bce179403c867708aa1e64683829f0c9901e6019819f026600249a9879506be0a8418380788a5700cc0cf825b0a6209a400a82ad05620494004860506be0c1c18a8267070e0e445de82dd0f9a0f244cd85691baa496a158c6110cee0ac2230c46108d601d2291d41f0c1d148627d84750be9145e0a8847d090d145635f88110a27118c3eb44a3834e08ac19084a3115e140445d824705b211bc09c8486825703a409594d88a1f33dc7e98fa48083184433d84fd20d208745c486450eaa10045d5812f01d2) (ReplayFast.packedGroup 6 0x1eb44c589831292300c00c8c430fba4b541bd84391b8e005458387d52a1a0ab430281df032e15a200ccac115a61eb44c28c7d182231d458789e715fa107c2ff8d831d72349c29980191eee16fa061c7a9083e2e12010c0c3033e097c1268247002208ac13485011ee21c5c0f381250c0a31fc22280208187030c0ad8285055d056e00880c30f52262c4c1896f1292300c23181e705ee49541a5947702b62adc5708adf13a6427430281df03d9056e3d4898b12920bdc1fc8983180649544e6898b129251dc4b7898518fa54346ed8b250b52071c3ee92d5092608e455f8b0500b2056c10f80a084732c944e68ddb05920c2487081ed014a2af47ef8d4d006d087e704931c83db367c92781970e2e07b20e3c1c71885079e14280c386ca00443e2815f069605cc061821e80331ea44c18c03131625bc4c2895118ea079c5a280191b2e0c6478e40c38f5226141a58c7d01861e742ff8be3157e2c3c568823380b2050a10fc15f0f520d2c0b989831806262c4b789db15f62aec56e8afd159a27a484e8de1145e07b66ed805921c217da061c7a91306300c4c5896f130a254463e8c7503ce006425c8d97083e00a4149937305d6140425380c30b7d079e31781f103d205ec0f08abf1a7e2b420f0cd9f249e1c5c07a819706f105ee6d28ad282e702cc17a415f84220074134824d033e0d84123825f045601b488b808b03ce140489482eb127e31d46bd85ad02d230744b58662806f0bfc01b415783d21ab2088c3a7014d03ae36a8d6e8193052c1c440719c2e187403840ad8a92152c22a84d31fe501c670b815f0c360f441e981052616154201ac431001e00c613e81510e79004e1ad81108023167400880eb1ab202b461289c507fa3aac03a870b02f614b4216863b1d2d004600880130df22792009c0110026438c757859d001e23244f281710e020eda009c0110b3a14b42ce88c91d0e2792008c59d002636cc2a981490a4a00c459382330202100400a80e901c2087c88f82cd006a00449b181f903c100d600980310b3a154c2928b27080203a40a48233002a36cc070821f223e3e8c0bc8cb10412135449c40318766004e018819f0b3a032400981a7078a0e4c123825f049a01c44d489a7135a22f441882d9216a04e4138800f090e443c2d48b89006a0492038c3c504be38bc3f4808b0e3a16a43779085024a0b4c0ab807080271674009856106b903262ce80c9053605ca064c24704be067c126859d042203242b089590a4a03942e5840f04fe049438e91630d7e00743ee902705ad00c6018859d03da15844c489590472149407480e101ca18f43208639054635dc43181e083db00c416e86130b3a07b4685829d086615ca19bce2f06de028455142dd83da00c416e82af19ca0cdc3ea42dd8b3a18442b9842d292614b4201908707ba1f6a0f6c0310b3a07b414dc56108ad07b601881738e0a167416e90850fba0f740a58c42813303f404c403182e615842ce89590a4a438c26c859d02e61584292830721c6256422d800f08fa11d400a83d100624b5421480e1043e447a018c7dd006207b20b9c0c9002705cc2ce801306c63aac1db8b4105361f5c244852d265e0e0a1b1c17b02e214b4871800e802716742d3829d21c6004c215429d89b20eac2ee8528819303240b941ad87a606b2064ca6d0b3a0b740648c5282e70d8c0b9859d0b2a177422483dc82e716740b982dd0fb905ce760859d05ba0c1c0b98073097614b48438b23124105ce1838075053a0e340f6908702e645021aec35d12b1128e6d782708913438c66c86ba890711bc22dd0e507550b5e96a843105ae379c07044578a4a08e4217863d25ad0d8e2ce8525221a421c1b1444d8b520aa2224c3ab210e4a52064c0c90296438c215d32f090d100e0bd817106c614b21eec48706c64cba16ec59d25aa0b745c7918f21ba003a1d9c59d1b6611bc1c1d087090d0de60ed8ba686df2c6c1e28aac866f0abc1e2833685e70fac1f681b105e50da65fe863486c7003c7e2848682e7120c0b942a796060a9c586435d8a4a438c26c435386aa2a721a0c0091c5a049219cc8c306dd0cb62fe871f17ed019e0cb806685e706cc22042dd85ae421c0078487095a4cba16bc5290a5a177425683aa82df192c0f18d7c8027004c629908502dd0aa63eb87db05520eac2438b8f26450b4e22483aa84fb052c1298f3b017d094e219861f0d69092630e8e40829f156c335814f0e5908dea52801508fa0eaa037c44900de071211ac72504a504ae30c874d0255080610086b4841f1ad45098201886201d20fdc4f509f907de63a8c111b963fba0f3c4f10e4637fc59240df829634f40c080df039710cc00741c78296121a0e2c461033711240b9c475075500466bb80e50021053e2ad8d7e8257112435a40b58e3a3baa049c34f076501e61a482268083096c1bb8c7a803b1afc00e84c3096a096c020822b0b3a4b840cf87dd00f202d409585531b66052484b903508065244049845a8257049404582690b3a091c1268c7f088a252450789ab078a54340d385a9060e4b541da83ab090e10e42408151089a02fc1ff8014816b1afc00e84c3096a096c020822b04d201e42ce87dd07224b840cf808b016a091c12f827105ce049435f92e1033e09ac126822518fe1114100894d1292283c113883113560f1c1e4835307e6)) (q (ReplayFast.packedGroup 6 0x22629887250e461c7411a82c911ca05bc27980eb083a1804044416f939e0e5c7c882f302cb2a2c10c8a7282c31c4c38e815f959e04f630c80c8826f1c745678619156a273c39187130d2e1f1456487a9130a260c4c78c03106203245508de1046a04dc0ad8159069631d409e80eb0cd1056e5a08200827b23fc47b88bd0f3a18041d18479027a017427986d5083a1614426413d872e19a409e836c826f18644d2910f289e087481240c997fe0c1c012847d08ea005413a83d11d91015e237802588c60464218843325aa01d4276814b1a79006e00b801101922ab400d86ef0c261ea44c2898318fa300c71787130d6a507c010cf9d20ed006e1a58011002e0324556836f0f52260c601898f1062339c00d85310042015c0c58d5c804338bc15a83ba80372b0456987a91306300c62f8e2f131e20c44c288bd182231d457e841f19ce1a5c3e28ae32736484461185ad1e3a118c01080cb0f3a17f400d82b505760fc41f58373035e0e4409c80248193004400b8137077e0f241e3830706963bdc3d689851316260c63a88ef180632ec0ad8127060e2b045698afd083e03240af8c7b12521344944415f8a6215a463d40c995a61f14571939b24a2308ca588217124a161c24992d5019201d20adc3bf060e3bdc4ec8ad30e261f8c7a2815b0dde184c1ac90850d6a0e4496a941f02de3c0c14b847f20ee036412080151caa29fa0adc71315821a5c57e841f0992006c8148bef0d7e2b8c237825309d904de0088017024e0d2c56987a91306300c3f38713131e20c44c18c03130a304463a810d15822bf420f86970f8a2b8c9088c2308c600842fe87e9160e16a408c8433221e361c27641278c261bbc0378463018a08dc21892d4821b11bc2318019090e10c40a592d518a5015e3d6898318061bca010cafd1582279c6cb8da50c6e0a2c313401b821a1cd200bc011002e00841348b15157e2c3c5558ad128fa1ea46738983131e300c41887e71bb61f5462f801b0c7e2a541aa82e71f220fc40b1839512d24c7410b841b094221fc5f981b4803709a43d489831806263c418898b11de261445e8c7513c62bec02b8137152a0d54173801b024d04de5708afb0fce1c4c10e81ab079e049c4b483f10ed61da49448d3f0876511a02bc41f18be376c2808de1296233bc040830904ee029c4538fef1a7e40c4022c79d21620e8a010c017002200840af8045033e27cc5598ad9158e1ea44c5898f12de25244188057026e438484e815b161a18142558c01087605841e183c106120164052416193e6067c1168a8506ae0e4c179415b8022005c010815f008a015c09b8ac7033e2b643d4898b12de4274870898f1062311c4c28c11156627cc327817b06a62a741738f8709e2056c1e183c105920c245f68397014a3e2c1f9816102ca485209bc057008a2b1c0cf80170042057c0088ad90f52263c418898b188e2acc2e690a70e321c6c0bd8353153a0b9c0ad83c3026d015e0228ac7033e005c010815f00222b643d489831976262c623896f130a31f455989f312e20abc574864f02e6438484e805706a62a741738f8709e2064404d83c105920c245f680a51f161194a5841918f52262c4b78daf0d7e263c4188f910722031202bc611033e2e2433d8f9d00ad05ce3278ae9002225c40cf8ad90f52263c41889831976262c6238ab30e26316c38d906906a62a74173815b013604de10b82c910fe2fb47c5804700b20e4c09b415b9416067a022c173002e00840af8717008a069c71789a7135625bc00e8daf04e205ec0ad812482f7184433d90690efa0b54286415b92a2056c7974045808a339469240458a621c5c3d4898b130625bc601924f0fca376c0cb8045093609847c340458f52260c601924f032e0efc4c589490a621df49658605008905ce00b802102be1c5c0b9801d034e38bc4d5896f094609341238717034e38bc4d48dd51e42049448c801104562e2421d910f217616a408c41738022005c010815f0e2e1ea44c18c031a4a44f438b87a91306300c927898b12de42741e29397138e2a8c7b881ec82bf0dbc58d825f0f52260c60187e70faa1c4c83494268043005c008802102e600740cf822b02be0ccc108808b1e4a24dc4a7815b1c6d05ce3d4898518ea17544c18c03130a31d46928717249e521488b913c8043005c00887c504be2c6c5608aad15a60dbc57e87a919ce107c2ff8985130631d445e8c0302f6349c71786cd0e5e008429886f301ef064483d402195a6279c12f939b05d652c42df40178022008407b8017033e0044115825f04d20074010833304223c9449b894f08b2056e239801988de046200bc0210022005c00c80f715f5045e20880368033004400b8ad100322afc4f187c50465005e0108011002e03de2378463038e1f741d5848725aa0ed41bd837d283e054421c84811b8e0054276861707fe089430740178022005c05d8172802f00441b28019002e1c5c01087c508de118c1d5847301ee2aec1a58e371e0a1eaa07bc46f0e2e14c43d489851316260c4c68c7512de300c6379117213a43846cf924f069601644ed81ed013e16fc0cb8ceb125221747fd8a790eea03dc06c83e7022d005e00b8acd0bfe0d2c3d58d8b130a262c4c181f103d225444b78c0303c100660108b1b15820044587853106ca1f1423784630756121c0a581510696) (ReplayFast.packedGroup 6 0x45943018601004a3fbc234893701a6300c19787e71bc208d2012c501034e0bf48b286010c060e4c0f8802503ee0c6c4d385190fce37846ed8909046a22ec4508fc2804b05640d382fd0a0209ac8c482270372009427991870196034c0c0832f027220dc16c804923ca22fa012c3e30b7e402a010c61908c6033c044847d08ea2ffc0ad8015076a052c13a8cf30d7a10cc187401b8036005c022802480370094008801b15b22c6c56387a9131e20c44c18cbb131623bc4c28c1113e6005c4b88ae900422c345f791c7088a0654889804707ae334ca58846708da02ac087857d09e24214220839120aa20d443c8049036a0d541f94047808e0efc008801b15b22ba45638b1b0f52260c65d8017004a008458691c701da184c377840f20ee1914112824b27f9011e00d8ae900222b6458d8ac70f522614608898b11de005c0128021161a111488989831976471c5f7819512e2184c377898f106225244f98047081e507c1eb8cd32962119c23686b50156043c2be84f10e2642142208c551a9a0e4430483ef064a123a023c01b0f52261400b802518fa41dc0f18d51024e2aca010c01112e22b6456387a9131625bc4c28c7d024e3c2c33d8a9d05ce008466994b1008e0044785867b153a2acc4f987c51f7216fa023c4f3094e1dda010c12715661ea44c28c7d081e0082012c01100362b6458d8ac70f52262c4a489f3160602cc0238ab300a60f0c1e08025161a0a9c1968277014d014e00d8047156600440598b0315b22c6c56387a9131625240128b0d054e17f46cb8053192a034421f81bf0f52260c4f98305014f016405340538f52263c41887690775009600d8017018e00440598ad912e252c45818b1b004a2b1a023c011003602cc56c8b1b002e014c06480a1008d03265818b1b158e1ea44c5894913e62c3415385fd192a034436b86d51b2e10fc02c809f037e0fec1f18f1c814311bc0674053802202cc5818ad9158e1ea44c18cbb131623bc4c28c750d2e132402983bf00ae0b0456c89f312e22ba4a58809b0d1609dc053902880a72b1c0088ad916061ea44c588ef099202cc4c78831130a31d402380a1161a0a9c39085fd0dae1b543b4876706ce11c421d822d150a0d5c0b183f10362014a050c7130279011e5638b0300222b644b880b3296200964f987c50285006e00b80250036011600c84331d7d006e00b80250dde01141e383c50792006c34b80110f8a1ea44c58983131e25bc6238c031062049c7858aa3153e14d410b82c9010221fc5f6895d014203141c880470c9e0cdc1148224808f1894554867b150e0d541738daf1f1612641f986e5008e0b0a050c6130dde1c4c38e86b50d6e2aa4a0f910f0cea41dc14c8db0804b01141e383c50792006c00b80250a6203240508aa7153e1ea44c589831292300c075832d0ad21f92064c0170036011401283c50e3a0324075caa9018f11bc2318019090e426c5b88433018d032600b801b008a028601283bf00af0c1c77b8056804b0f1c1e283c9077e00443d489851316260c608896f1292300c07b80eb004a2a9c55189c701922a7a012c9831976262c4a480250142272c55d8ab70a02118c0448abd0bfa2f546a682c9069600dc6c440a19306261463a8c11131625bc012894911de31f434b87c5060e3bdc4ec813515ba14d4040895d01122be499c80a1088a1e746d791131c121b92044c74f0e9a0464044413598061f942d480cf196e03242b4832d15bd032620f8501026900967a2830701923bdc30f8025038a02fc23e838a826b14d4a588277014e198a075c011156a2b34564913d1c5a03ac56780cf0e9e1d3408cc47d002903de3d489831976261463a87130e3a1c8c3f1823504ee03ac08c80c9154e2a8c4e38a9f272e03da08cc5fb0c3232dc57c8adf157a107c69f85012962029a07bc41f1e3a52c482780a701ed03ae0af8aa0808b005c008804519c21bbc30987130d6e1ad4a0f9077053227640e987a91306300c3f485a90c261bbc129815b090a121a022c04519c1033e231861901122ffc01240898e9e1d3400a8151074210c435592d6808b006c00b80110112011406787a9130a22f4086846f08c62a9c0fa8486819f14c438e87c50f52260c60180eb08de0064219896919d603a408c834b131e20c44c68c6f07e24114067411996e22af2067c98b11de261463a87230e3a046447188e1019d04663b58769251204d469f40cf906a263c418898b11de26146088c75019e058c0a140cf883e1dac3b482e708e234fc9328049019e0e8a075c7250a621bca022c01700361c7438987a91306300c0228af90c3203245538f4d0b5203ac887811881d72be434b8cc3204a08741044045802e006c00880890f52260c6018985117a1c743898045026e37840758aa2826f1ea44c18c03026e032430c8abc808b004439287230e3a1c4c34b87c5046a05841a587a91306300c37988a104ee1ea44c788311306261445e8c1118ea0fe42809211014e050c54f83030cd2017c210826319de0114316416180220584064861907d1058613b87a9131e20c44c18c03130a304463a86f307f2484406480a70bf6186469f8abc826f37843e289d315be18645ff815b02b2050a07bc3a31a7d022655a8acd026e1ea44c2898b1306263c63a88bd11de300c4188161154203ac044835506ae0592075c0f71e99)))) (q (q (q (ReplayFast.packedGroup 6 0x27445dd8fef01b6478c029816c80e301c4553402b802e0d2c0158069000a02b458940d781f6033e237854a815b001458089ef0ab6033c558807188de02b2015c02b00d30234915402b800a0484a32800506ee0014580885f158a00ac3d64017806601a41158227002e0014126821104b634c474a8271034e0d348e182fd073e1e6c6e9401780d2007403482270456005c1a480d9000a096c038813e8187001408d40c1875610cc2764069800a005c03489cf159a29cc56b8d3b130a0b440218ad101673a54550406980d234c40ee87af130a3a5400280b3154e010c58040b398ea02cc0219153150e29bc54f849d238502ce0028a83158a05f454d4069800a01a45808a79011a1a6a034c0c1011a01a453e80c314e101a604683511a763c044c2898d075e0ec463a8c11187631bc034815502524114059809e818300144f78b1315060d440678ab100e311bc03840b38f5a261463e8c1101b200bc1fd8519028e035a00bc005002e09ac12d82110456089c0cf82470c0e069c0598e95003902ce06c834907522cdc50b899b05fe0c0473988b31a86312471885810809005e002834b0f5a26144c68c75187631f46379045002e34c40598acd14e62b5c89383a912862cdc808832b063e1b7455a82ff01c61a3419240b3802e34c41a587ad130a31f461d8c11021a018c0608b0312e22a141d480b281830d2c3d689851876304463e8d31021a018c34b898d18de41143b280c1152229e456e8b37186209b40f582c6821b00140868b00802f00141a58111002e046e56b83a90661044612b8110802f0d2c3d689851876046c002834b0f5a261461d811f131a31bc822898f1062260c65d8c7d18222b9c0908a8328ca490c32f8a2f11a6036446d8e310842005c2df83c72421047e0028b010237023459b410d800a2a0ca81865f01b2047a060c0051cfa14440ee87a9131a31bc82289831976300c4c58c47130a30ec608810d0182250c02a8c1303de027c0418c4127de09da088c00516422c0c54e8b1503de2ea206bcb2d01ae0bfc1808404821f0c4c6bd40cf8bfe1ebc4c28c7518fa3ae40678f58821b315c0f7849c82070844115806d293503de33580c681d715f424340c785a6121c0a8801480d32bec55f806924c903161d1862c8157146437b80d30951021e254809e805700944c2400580660012014c7390021009e015802700523962010cc4f13a5006635f801184a639ea002c005010e00840cf8011045602ac0d380c504d20494302800908c6007417e8393018e0064237847319d61a7c1138d1712a5031e17e81250c0a0f1412382f10a0222fc4a991ab20f61a7c2d4813908e60e82062c0ab0042069c00284631022031c01080051022118c7f4821106c200441158247018a140449e827081d331d460888d3165e18ca068c2fd07263f0c6a840b381b24b041218d7c804300140438005102202cc0108b03162a004456c80ab156617fc4f980bb02061ebc4c28c7518fa234c75c80cf9a4e360c7f083fb013d00860028811004202ce37c8512804302ac01087a9000a20442318983180611349384021800a204423180c71d5e0314059834b08c620443eb88c90d7e0e4401080cf290900860678021154d033e06785ff1b322a52067ce5b151a1bfc6c440c5843a19fc23188110fae03143bd878900d619cc30d8328816720440088aa119ca3d342d480b2819311f41e540c788de0aa2043c81108c6021a062c81108c61f6c3eb8c7302ee14842fa847d19e102ce23182a881573abc00240a7959e3a7c53d40a1860e4b0c1e88490813711bc70b83750a95008601087ac813311bc2a4408987e204b41f640579fbe30549084053894a129c6d540398f5a262c4a48d4d1306300c4e6896f130a31f46088501145e376c18482c9006e2d147ef86090cc60cbc6dd902d094e00e2023c7ab130a31f463a8277031a1d8447c811124cd01161c9802199ce26144c18c7d117a300c1bf8e2e80370bfc3b0401788320c0401b84050592026c90840058022005c00d819f04be08ac0028021024a1c74023824700a63c2c0d382251c5e26a445982fd0726347c0224053802e049c002404784be049438e824d0dde08ac2808445024e031478581a707223dc47138225078a38bc2d682291d6e26a44d38dd5117a072432c836b056e1d82010c017000a006c00881271e1619ec15940058036067c00b800500420efc1e28057034d0086002801b04be067c00b8021024a1c74231846f090e04e4789810d034d0086002801b0422004411580170042069c1c982fd08c611bc243813920f622fc45989bd1a3e09c4022c219044d008600b80a1000b006c108801104560ccc12f819f049a005c1238501000a0f140d38021024a1c742fe8e2d128a009663a8c1111a62cbc5dd40058022006c115824d048e1404108833304be067c13587c5000a049438e8e2d231a251436b86d5182236ac1338518800b006c0088017033e097c1158333042200840d3861905660014012804500a6011a022c025002208ac0108619008a014e0748433023500960128011045600842318b4102e2014c023804480a7072c0744025802209340cf822b048e008401280c4808f0d141a492f11d8a02641134045834e0e4c17e82472312089c10e835b25e2026419d4025834e0bf4231850104d61a5c3e286bf1682) (ReplayFast.packedGroup 6 0x14e02d81eb05c2382419383f3060206d442b80dc8053001454d86bf05021b346ef91bd04062c4c1df82050246186439c90251cae0b2a013c16902d60c9a011c0e10a5d00463d5898b188e25bc4c28c7505220b8c31a8777047a119473c40078d7e00a40464001800e0014008821104b6000412f86d304560ea459c806d13361e1449d8e730636475c316400780660014008819f0422096c000825f0da608ac1358007119625ac4d383a91672287c4cd81e903e224ec73980230033376c1c280188047102c011858101b6037c28d830108320cba011c20b014a105c21080d30a350066184823512524512003c0050022084412d800104be08ac1358c3b07021b4c3e4806318ea1f4c63e8c11000e051c0554011800a004456b8acd00024d445694011800a000400889db16022bf41d4834b00322be46a387ab0afe16044c2898b1306319c0198c8b187625bc4a48c0309665354354803d0aba0294398892913aa2234304812e8033001458087ab130a30ec02180ad023d004600c834b00210066002800106962c643d5898518ea31f4204898b11de30444f78ac500b2008a008c7ad130a304463e8c3b1286004463a802700a500463ce879b0c06180402a83e300ee0c8a000c0010422004409285fd0456093403680eb006600646fe8501048e00962378ceb00f1006600281250bfa096c1358765033e00942828503013a00640f4832501de07c4074857f01c503be1d88581239d0276002876504d6096c0cf80250a02091c23780d9044e0a347d140258bfa009468a80c310a6459489d88eb128a15fc49b86df01a6077c5dd81e9013903ae2fe822b01de03ac0e840ef8f3e0c441898c1a81d700142fe822b0f3e00944a281df11d6096c135876501d635ec28c86df0dba39cc2cf40eb800a0c0417f879f0bfa08ac12d826b01b60c6418b86b3241615fc4cd8943013903a628283fb080a027c28e8c172539037e1d8858101b64902067c3af03e2287a061c3b10b02036c8ac40a9911e35cc4e482bd0869001e63a8c1118763ae4469894300c60c042028a530a3100060088007159a1c1c46a834b000a1d944e78ad7159e2ad40248ac90f5226140218aa105a22b444c589491306300c3988c3b1286263c41888ef246e31f406086c91c2e426430f80a9013a109c00040c182b20ec477e846f1a8e00c4075409d80c2027c483831d09ee104c21f846680931ea44c589491306300c29b8731130a30ec4a188ef088a005c283850919261e7c06086c904ee14fc04e8085106a0d4402440c18b5a339c0c98eba8127385c84c861f020a033a041c5070a12020a042c3b120be351a041c061013e237c18e842302ad005e3d4898b1292260c60185370e62261461d8943197631f45a288db01060c0421a86c90a7a095432481ef069e4042003c0330022001c5818017010a125453c4085800a2c0455d87a9130a010c553898b129231f42888af913b61d942378085012634a4038857d1d1e02ce24380af82963bf40184093800a03641a88b0113b61e7c3c78d2d075e027c1fd81bd037e35cc57d82c71be615f406040858afe106c089407186a21ea44c28c7d182214440428d2929762d1420882ff060200dc18e80e3075e02dc7804017800a2c0455d87a9130632ec601898b1292261463e8c3b1822319c57c89db15ba14042228cbd010602140e48071002e0d2c1ec859e802f0afc00b40718f5226146088501010a260c65d91c7088a262c4a48c7d187614441a894bb01de104418e80f1013e0f6415f405d83c630c200bc501168a0c0417f87a9130a06143249230800f1d9400880af00ba1ea42fe8071130a262c63a88ef196e005c61d8063182231d40038eb911b616dc04983510b32023410c8a7080bb277c55e841f0f5201744c2879b0c06180463a8c1118763c744ab894307c502be002876513de2b1442f8b0b0bfa01763d48d97130a262c0f781e903e231d4608802511de1e7c2cc83fb00ba20d44818533098a05ac74f804880e301c405785fd0f5214444c2898b18ea30444778cb7002e236c2808599156d02be56f89df157a140420f87a90a2210f478e89850afe034c61d8025095202ba038c00528ca2b1442f8b0b0bfa00944c2810880a71ebc4c28eb9002d00ae517859e802f1ea44c28c3b128631d4288929d013e0fec5a28301080a147c35640118066005c24a801080333ecc5dd40118022084401587391a6209c4002825b003228da015c0110456091c2808211003a0d84015824d021e040a015c01106c2007411582470a02067c108801700da03a44d3802b04e20d6c10e833f01f239543898c9e805700141268361003a08ac280821104b607bc4e88103062e287a008c00500222b5c1a580c30f5a261402180b280230d2c01580170022156c06f87af130a014c02180710696005c008802b01be1ebc4c28053008631f463a80df1d2a2a7c8a983a90dd9014e0028c7d182231d45808ac510be3ae402940df8e7219fc10d8249029d014e0028a9b2a0633247e58bbb20021a348b484a7052a0f8a008c053069600ac3d7898500860044056ce95154d0046029834b00561ebc4c28043002e34c43d7898518ea1ce400886bf1dfa3c040dc846b0722037c54f91531fdd014e002834b00562b9ca328005160227bc34b87651a622a6ca8187af130a31d46088c7d158a)) (q (ReplayFast.packedGroup 6 0x2ac2001c033000a002c580800715f2003c57e87ab130a010c5538c3b21e2263c4188983180631f44ed80010a162c0ca6a80030fca2bec2d48d21166e15f436c848b06e2031c243843303aa009c05f94af03c61884047400f80660014003800b15f22c040008b03001e4b3c7478afb011a047c4ce899512aa300c34f8ed308e6113c150400f9842001434b800b001e2b745808b030eca001c57c80010a161eac00bcc3b1a422cdc253898318063efc6f086a9061223fc48086e100b6160a007c00500162c041d48b03000e2be4298800f259e3a3c57d808d023e26744ca89a112aa300c418869f0d523b4c1c28011899a15a2007c0050002002c58083a91606001c57c800f1196269c35483850a62113c23786f3090e02bca42400f800a00040058b01008600c4553400b8066001c000850b001e08a400580170f56261463a8cb7003600b40088b1a805b17f43d589851876250c63a86d31c0605043e5401ba6a22c1a00bc0050016003c00380170f56261463a8c3b196e006c02183391a422acc2be80af0a2e121c39e847500a2005200dc765045200463d589831806262c4a48537130a48dc2fe8c75187600444c78831003625a41e481cf04f2022200dc5fd0e6214dc0e08081075a22b42068d46802f002c61080070752277c000850b1876010c40c8943166e34845548b050d7e1b742be83710a2e02bc01a81590e7a121c107807508ea1e8c0dd917c80231b7c3e582910c5d002e0028007161617f459089ef001e08a400087ab1316260c4a48c030a6e1cc400580111632151c6058c9118f6065c00d80468023001434b87ab130a31f463a89ef0eca005c0088ae7089e11bc059805e802317f43d589831806262c4a487310a6e37840084017800a17f44f782ff03d200bc0ce831f177218c40b3817e80231eac4c58949130a17f40c28254801700145858b210f56260c601898b12921cc44c289ef27d22c4c05c8c7b0fce065c22f88f70ad21cc41648bed12a2002c0c2400f801e001c000850b0f56261463a8c3b18fa32dc4a18011153a07bc91c80488023003c00387ab130a30ec4a18c75196e31f400880010a16005c016844b246e2a5c0f7804980aa3482016c943160e2a4c70181ef2472015200bc0070f56261461d894318ea32dc4c788311306300c4c5894900860004016801700922a1c06083a9070a0702024c55301fd005e91b85fd0e6214dc3b28c3b1286142c02981ef009a158413281c1002e109c53a40178bfa0124041801680a730ec4a18a8d1bc234843648277061a0752026cc7503de2fd4207848c805b2a4c0168d208063154c0494011801e001c000850b011a3a3c3d58e5b130a270c1688a94801f00140038b0b0bfa2c84a818a9b13de00043d58335130a262c4c1898f18ea31f46238949180620c45fa85370e6200440078b190a8e32546058c9118f60fdc0cb868f008d003e002869716162a6ca818bf5094a17f439885370d7e142c3b2800f156201346f08ae7089e11bc0188486809b08ec4af86e3074a0b841038e3100a6045411e400f800a27bc0078fb90c4d00460028b0b0bfa2c84398853713de4fa405c8c7b0fce439c0cb81850ad1001e0198006801f0e747e64007800a001c0078b2126a22c0a007c04d00d20004227800f0f56261461d8043002101a600780070eca0004285935113b627a40028765277a1eac6f9917b130a127c61d90f104f64f42026c00726a2003a008caa70a2e20f4034400f800e1eac4c18c03000200440268b25001d0136002844f15ce08bc241400f889e1eac4c28c7512a2260c60180770c321a5c45e8c7d0a62376c6f08081114e013428b8d5b043a0c1c812910f0d7a02540074087a21e409203bc00516021d9458993a1048a11646cf924f0572133424b8197099501b60028ac4809b0014558948101a100460028001089e001c58087ab130a31d44c1876513de142c54d9503284238a428b8b1300d21afc19a8fcb137201343cd879d045e15841288c4115062b140b380cd083a0044043404d800a2a6c5808001066a3f2c3ce840f149e0942003c005000e27cc5818b1b16420004285844f0f56261463a8c3b00860b444a18ab3162a013469886bf153a1f2c0368df2800f001c0028b190752000422787ab130a30ec02187cb27a22ab435f806b8a2e01a60958596800f001c0358d3100d101ae003822900be00a6000844f0a2e1d14014806a80bf00144f78ab129020bf41c98ce51c5e3d3462f803b07760e141f682b50dd622a4174805b00be4984831814c80d719fc03582c50492186c88784e8800f0014000800716022bf491580051602023435f8a91089e01340588aa6800f0014000850b000e2c644f38a970f5607bc1d48a37130a351c36f86dd18fa0152003c001000e00a62378553089e116a003c029000e48aa036d23904f500a60028001089e2a6ca818ae70f5607fc4c28029066a26e41b4879d02420e442078251009a032c77e852f029601660c085df090d00a600287ab1306300c6f0898f1062262c62381ff0002113c35f802900b2013639c812b04a601340c3811909d9016600295030f56261463a8ac50d1a07fc1838983180631f44f7800102422c4c31886cb081e01642b0852f01960c8c18084b680b300145629503153627bc01f8a83084a0aac06a820507be328202ac02706e1) (ReplayFast.packedGroup 6 0x31f4690857d090e02bc58a860519d62a1456380d90f1e01c2010c00f0082023c036802113be00bc5828acf15be0ea4026ce4f0f5a3c044c2898318ce1b4461d8a2f0aba012a010c02100a600d400d804d0f5a18144c589831b12252460182ff0602378405440218c4a1d9404b87ab075226144c58983131e304461d8c7d1292300c418802100c62cdc69086a9070a129c1398ae1058e026451781a1021602f204bc9cf15922b443d68077875226144c58983187631f44a48c03166e34848768de1094e0dc40b4832105fe0c04054406d811e003c237806d13be00bc5828acf07522af43d689851a963c04608858103b233ac53d80a7022e3852036c531011e025c03b804d0c0a01b43d68c7b1802260c2218c030d52028c4e44097811e01141b2800f008218943b280970f5a11bc4c2898b130626346338c3b18fa25444a48c0318de33ac03190451a962cdc354804b0afa15fc1d584730132181439390ed1da61cec353841502a5026653e82c7052630c204bc53126624e641d48ab50f5631ec4c58983131e2524601883103be1aa41c28568811f011402086130dce01bc76a8015011e00bc6a5857d0a2d023e02086e7008a01bc3098ed5002a060c03f80af001e1d940478035003602343d68cbd130a262c4c18c1111de25246018cbb0d5208ec483806d013a471c0e4911309ee119c20880f1012e011a047c6e70c263b543d5806f002a11f404740978616005423e81b701fa06b2047c985187634842be80c680ff1b9c057861308de121c1cd846b08c210cc107826f061e377439e4045808a019e016819f00b3093c5594045801e0114092822b034e013e0248043134e232c1cf82fd04d6037c30383c51c5e0e141f68c5f0e6602f2022c059001e013c01a800700aa01143d6404f849e0ea49cb8aa9138e2a8c5508e4f0f5a013c65e8f01130a260c4c78c670b02167c149828f18fa300c41881a11862062435480bc80b3003c0338059049e0ea455489c7153e2a8409d8aab009e1eb478086050afe319c3688c010886167a02cc00f00ce0104373824f009e15f402c406788de00d400382fd07263a7c675804680b311bc0cd83ab012e10cc2a881071b4e0412007c0670092067c092824d0752003c04c80ab048e09a400e80090c0a1f2c21b899a801f01241d48041049a0494135844f034e003c17e83c50086114446588eb134e032c92b83851c5e14a415a86f30012158422280590189019e285807f161a00b44f98ac70752351c3d589851316260c4c78c3b0086252465d8831166e2acc253809901562ba458a84b109561b441b88085039e1e7c033825c80ff010403f80990f56262c4a480ab011e00bc036801b00ee31fc026408f815602fc04c87ab131a31bc4c28c3b089e142c312876501824114068808f0199034655e8b0514f62a4c8768d21166e129c1b8816901e5023e4c18c03131625244c2808f1d09033e00b8984819b1eac4c68c6f208a263c41889831806262c4a4898518fa2b7c55b8ae1151a29d4a6283a90d520e1444792c121ce136a060d37f19fd02fe22785170f5a260c60180ab017e1c240a58403090e11d400a830719e502fe342844f0a2e07ec10684f50b5211d405f87e5002a0f7438982ee80ff010428586250eca01fc3d5898f1062260c601898b11de261463e80cf01821a5c06640cf805e01b400d800700aa017c04e8dc51bc20eec7df8d51046214fa066c98500862aa400b8aa2819301f41068cfe80b31a1422786130dce194410684f5085e101c6e8848500b214a203fc44f008211bc03f40c58dce184c138824d089e089c84a840f0a5a192c84389990192121a060c9851316010c4a48aa9153e2a8c09d8c7f155502e60a881d7003e0fd2056c03500862a82047c6a91bc2005c3028727111e439c0c2404180660062014c0ab034d0066001819f005201a402880010006084402483a904be1b4c50f81e91672266c49d88b3132a300c4d08831133a25bc00c808f089e0102047c26b0ac202b2020c0030092097c10886d3019e0ea450f81e91672265460189a1106226744b78019114201040d3895503c209a40f1853904e208542258289133622cc49d826b011e02b611392c1065e0314209824c811f0c1c1ad82a5011e3fdc00a8453031d01066ed83c51aaa493c1314029800609ac0248211033e0ea43b280b9034e00040148271146e02ac00e4029800609ac0248211033e0ea43b280b9034e00a4001819f04d6012410883a90eca02e402081a701560002047c30707a603f40db81310be6069404740ab889e0302020c003024a01241d4821104d60004285801d04d2002405680cf143e0b445d080ab03d2232c4a289a709620102060c517015e066c1c540998aa6113c2378099012e0eaa05cc2fd00860f1446589a70fd2495c3f386b9070a1bac15a81ef03e20c32020c8fb1da5001600280408167001426340b1800a0dda056c00503c902ae002811c809f0014027409d800a0be204ac0050a8d024e002835e811f00143d0408d800a5192044c00525b1020e0029420810300145954077800a4fa2034c00505bd016e002945880ab0014a404053800a27ba028c005050501360028b128093001412d4047800a2a0a01ac00515ad00c60028b18805f0014585402d800a2c8200dc00515cd003e00283b8801700141de4007800a))) (q (q (ReplayFast.packedGroup 6 0x3784354802183420a4c13b8c311ed9005e009801700421eac4c2898b1306263c6338c3b12de300c41890f1003e277c5678a9309660ea41c28381003a0b9c2ae823512521dd200fc985187643c44c788311306300c4c5894912de31f438e8c0b0752348459b81a9094e00ec2ae806312521cc47c3801e80431eac1148017002600043128985187631f402190f10042277c5678aa907520e0403180a1014e038c53d82ff111207cc6184021930a30ec878898f1062260c601898b129231f41148c0b0752348459b81a9094e00ec2ae80630e62007e1099168802f1eac00483a900262b4c4f38b07000218944c2898b1306263c6338c3b18fa010c4a48c03106212cc0318d21166e2ab43548385077e12542bf830714fe008461880b70fca0a4c13b8133058d004e0048013016200bc018809500061eac6058005131601542d48949060e005c227805b0756121c3098c2b03360054219814b00f649d427680810441005e2a98a470a9210ec04440138a160d2c00f80130752005c3d589851316260c4c78c3b18fa2524601883121e2348459b81a9094e00ec0e694c880770ea41c28ddb0e3a01041b882e703a9005e1a580030c4a002458389e715c61eac03b80ce8027007c1a580030c4a142c00482290f5626144c58983131e319c61d8c7d1292300c41883a91a422cdc1c281a90afa129c25983bf078e004c00b90f10076010456f85350612392c443808503460992020c371010a1e7417f86550e621d8201dc71d046a08fc53d81b30149005e4c2898b12922c1c5718017271e2b02009c01319fd007e1a58003001201442a98041003e05d43d58d77130a01cc61d84ff007501062a9834b0006002402881750f5635dc4c2898300e630ec60184ff008200ee7069166803f000c7d28cf709ca155c080850f26c632c400f803a808300247d28cf70b5213944d8830702f100ee00482251f3100a62378398804710cc1d5400f833e002412f81250e3a012415981a70452010c1268945134e111462a800f22362c940a240218e2649541ac86131d9200541378460803b43c41c080630149005628b819b002900462a9809a801f16b41e687e8801700cc01640098012003c32780b10016133c1a383490e261ce43a0874504e20a24113801d033e39541e991f7034d003e0198009001601e4007800b048e04940cf804900120d1c1388011049a1114010822b0a0232f40118269003a181459b899b132a24646ea82f11806150463482ff02ba2722011c68500da3272010c44f01910046005800f048e067c135804900020844285824d002209a41a082d1128900460058125001e091c00483470002093422282110092067c0148561008600344a285a90b5a16ac227848b04aa438c21981bd0045003e004802500170d2c004c0330082002430886770016003c008847d00da02e2007c009001601240d38043033e003c113803b0042010404889a705fa09ac33b8611078a38bc35c871303c611ec33640218092069c13581490aa6181c115400f80160104004803b030601240d38043134e232c17e819f0cee1844085800f0042091c115850101860f1492b8f4d008a38ba01dc00b0092069c02189a711960e7c17e819f04d600ec2be844f0456024c06f83c5070a495c7a68607008b32b43758f6c807700243a280410cee18448d88015008219dc30884fb19ba11d4337906900ca19b411183a108a612141ed81fd175d002e02080090cee1844005801108fa054428b839b089e0132008c6770e8a0044227846b08c21c2401d804b002900463a280450cee184427d84750022121c37d814b07b601d2026c46b0a45012e17687910bd21e4a022c7450c2219dc143403b8cee184427d847500220f6c23040118c22121c1d5814b0a45002e00580590059002e004864f00821d94005801100a6006c003805500be0e4c6728f4d1c5e378417e8c5f00760eec1f682db0dd611dc25e8879008a011c3d6898518fa264473f914d0385011600d810b004206d402b80348023002c0048041075200443d68f01130a260c63386bf187631f40218c03197634845f28aa3153e29bc0258fd11bc20f1c0f18265063e02dc3cf925104ed004633b80210f5a26140218c9d0021008637d844f0ac201f42948fd119fe03940cc4011938e2a84551804d1555002e00480410cee1844007800b008e001c1c982fd1d3e039c01a80cb089e4672005c0090082184433b800f08de0ac40a481070aa615443d6800b08aa261463e804314de01745d6400f8ab6035c2f1400b815a3082004c041001e01141b280210092067c092822b0022091c183806d04d200740048605166e266c4ce899505e2255460182ff08ba37847df87e703b609641df8281070e0e3c0a5800a80db0c1c30986e7015e01bc76a8315002a45f423085168023008402483a9024a067c02280410a6211bc03f8269003a00243028b3700da267446589a712aa0e143f387e50d3e0f1c008406d987625443e8869f0afa137a010c045001e01040108b0d15b200b44f983a900da2ba44b8826d0f5a352c78089851316260c4c7857d0b02252465d883100e22c5430281d90e7644144288037088e331c919819517aa16c2038c6bf0c4a1d9434b861300de08dc76a82c7086210cc00a82811bbe11f403a83bf0fea13b2036cc2108de00b41d489f31876) (ReplayFast.packedGroup 5 0x300c6338b1b15a62b8c51784b3070a16042cf83c700410046009800507520d2c00186110f56261461d8043002253ec70b8005155612545b882fb059d00461a583a900121eac4c28c7d0352010c63380130066000c58d8ad3155a12cc1838011092a0efc54b8ac1007e29fc19e80d901da31c2009c0050696000c142850b00660ea400487ab1a8e26146338c7d0086265c0d48aad15661b6436d86c3096651f45b8837105f60212008c033000a002474a817a801f0a14002c033000a0044123800f0456004c0cf800904be049438e826b009200f400d899b133a2654739896f1806376c4e687e7164a0f9413b8499013e16048524011800a0094009400f800a004c1a48227068e09c40cf800904be049438e8069009201440088247049a003c00a89a9134e375461d8c7f1a4209a42be83d519fd004e002819f0012049403480130456013c0d38017000a091c0cf800904be049438e8049075209ac00d899b132a22cc6ea8c031a9a376c4e68b25059200dc17883210c12034c192401b800a0124092800904be067c01e82470e3a112c1d4826b00c60e0400e80e3003626a44598dd51a9a00dc17886090c85006e6ed89cd164a0c2200bc307045601241d48017133626544d088b31baa300c41883850012097c38e87e51bb601241d48531092a15a411387310f3a347a00bc049075200243e58d21096a15f42378023002d004e002819f0012097c092871d00d201440088247001e005400989a6802b00243f285a9089e0eac24384d70a4e17ba009c50b0092002461d8c7d166e348435f84b50afa184c009802700de00540f1851729d2137418540138092002412f8c3b166e1b64690803d04d60dc2008c005033e002412f81250e3a01a400989a71c5e00440d340138092002461d8043166e069c52384b4800b001400940178c2611bc01480f709da2fe40fc8f3e802702ec004802d19ea261461d8b37281e010c5598a470005001600480130002189400b8053016200bc0188095006a33d460580051316065c1e38949003e023400d8cbd00723534164803725bd007e05880090062302c02a830719ea262c4a485a9077e14c400f80470202156c1a18c0d0a9d007e004803119ea260c601898b129225bc4c28c7d182202c460583c7032e036401d8041003e0b941d280b505260c9a020c197094212648bd83e1094a385201dcfdf0f3a1cc42b4401f832e014c03080a5082a257c1848de90dca03d200bc34b0026005c3d5803b130a260c6338c3b21e2007c4ef8acf15be0e04015403b80122c1c4f38ad327362b8c1d48cbd0f5a393c6a58f01130a260c4c78c670b0231f460188310b3e)) (q (ReplayFast.packedGroup 3 0x1c4c04580870915001e00181d100061f84003800b0012003c159400b80060014308867b191e1c4c2578003053e0122003c7e10031000e1a5801100061eac4c18c030016001414280050012001c041856b1c5d0046009801100660ea41a5800500121eac6a389850afa30ec59b86bf002e0054035940e802b00cc00b834b00121eac4c28c3b002a53ec87883a91a8e2cdc25386bf18fa06a44c1857d18ce001400d859f145e01ac059401b80d62b4200bc34b0f56261461d801521e20ea46a38b37094e31f40d4804318ce260c03380ad00562a8a00ac00907520d2c6a387ab130a30ec59b84a718fa06a44c788311306) (ReplayFast.packedGroup 2 0x120014001804904be001c1a2834704e200340198f1b033e0efc18a800b0002084459c89951806113c3f3819b0115003600181a70066000c0248043134e001c1a38271000a0d2411381ab0c9e0a24004819f0016003471780010b52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h48 h52 h58 h59 h61 h64 h90 h91 h100 h105 h112 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3291,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z896 u90 90),Z3945,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3475,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4029,Z1057,Z1057⟩,Z1883,Z2682⟩,⟨⟨(R u91 Z510 91),Z3675,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4151,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u57 Z2067 57),Z2794⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,Z1466,Z2348,Z2892⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z3969,Z937,Z937⟩,Z1710,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1921 6),(R Z2722 u61 61)⟩,⟨⟨Z556,Z3743,Z556,Z556⟩,⟨(R (R u26 Z1292 26) u58 58),Z4167,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z2158,Z2813⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R u112 Z2369 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,(R Z3991 u100 100),Z981,Z981⟩,Z1751,Z2583⟩,⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),(R Z4109 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1958,Z2754⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3783,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R u91 Z1373 91) u123 123),(R Z2196 u59 59),Z2837⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1536 32),(R u112 Z2416 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4009,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1800,Z2626⟩,⟨⟨Z451,Z3642,Z451,Z451⟩,⟨(R u32 Z1174 32),Z4127,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1999 71),Z2776⟩,⟨⟨(R u6 Z644 6),Z3818,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R u112 Z2262 112),Z2857⟩,⟨⟨Z840,Z3928,Z840,Z840⟩,(R u32 Z1589 32),(R u112 Z2469 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3296 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,(R Z3955 u100 100),Z902,Z902⟩,(R u65 Z1682 65),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),(R Z4036 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1890,Z2691⟩,⟨⟨Z522,Z3707,Z522,Z522⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4155,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u57 Z2080 57),Z2801⟩,⟨⟨(R u7 Z694 7),Z3861,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R u112 Z2356 112),Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3331,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3973,Z951,Z951⟩,Z1724,Z2551⟩,⟨⟨Z368,Z3545,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1926,Z2727⟩,⟨⟨Z569,Z3750,Z569,Z569⟩,(R u91 Z1349 91),(R (R Z2166 u105 105) u122 122),Z2818⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u26 Z1494 26) 32),Z2382,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨Z990,Z3995,Z990,Z990⟩,Z1763,(R Z2591 u122 122)⟩,⟨⟨(R Z417 u105 105),Z3614,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1968 7),Z2758⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2217 u105 105) u123 123),Z2841⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),Z2421,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3434,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,(R Z1821 u44 44),Z2636⟩,⟨⟨(R Z472 u90 90),Z3652,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1186,Z4131,Z1186,Z1186⟩,(R u71 Z2004 71),Z2781⟩,⟨⟨(R u6 Z651 6),Z3826,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1433,Z2304,Z2863⟩,⟨⟨(R u26 Z854 26),Z3932,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u32 Z1601 32),(R u112 Z2475 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3304 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z924 u27 27),Z3959,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1695,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4041,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1901 u69 69),(R Z2697 u100 100)⟩,⟨⟨Z532,Z3713,Z532,Z532⟩,⟨(R u26 Z1271 26),Z4159,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z2126,Z2805⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2360,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3339,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z963,Z3977,Z963,Z963⟩,(R Z1741 u100 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3564,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),Z2738⟩,⟨⟨Z576,Z3757,Z576,Z576⟩,(R u91 Z1354 91),Z2170,Z2823⟩,⟨⟨(R u32 Z745 32),Z3896,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u26 Z1500 26),(R (R Z2406 u45 45) u48 48),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3390,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1783,Z2606⟩,⟨⟨Z428,Z3619,Z428,Z428⟩,⟨(R u71 Z1153 71),Z4118,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1976 7),Z2762⟩,⟨⟨Z622,Z3803,Z622,Z622⟩,(R u26 Z1391 26),(R (R Z2222 u105 105) u123 123),Z2846⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1571 91),Z2427,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,(R Z4020 u100 100),Z1041,Z1041⟩,(R (R Z1825 u44 44) u52 52),(R Z2644 u123 123)⟩,⟨⟨Z481,Z3658,Z481,Z481⟩,⟨Z1202,(R Z4136 u45 45),Z1202,Z1202⟩,Z2017,Z2785⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R (R Z2323 u105 105) u125 125),(R Z2882 u52 52)⟩,⟨⟨(R u26 Z863 26),Z3936,(R u26 Z863 26),(R u26 Z863 26)⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2483 112),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z929 91),Z3965,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1701,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1914 6),Z2701⟩,⟨⟨(R Z551 u44 44),Z3719,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u26 Z1277 26),Z4163,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R (R Z2141 u44 44) u58 58),Z2809⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1485 32),Z2365,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z975 u52 52),Z3981,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1745 u100 100),Z2570⟩,⟨⟨(R u1 Z386 1),Z3570,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),(R (R Z4104 u45 45) u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,(R u91 Z1365 91),(R (R Z2191 u44 44) u59 59),Z2833⟩,⟨⟨(R u112 Z778 112),Z3900,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1529 u90 90) u96 96),(R u112 Z2412 112),Z3098⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3415,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,(R Z1794 u100 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u26 Z437 26),Z3632,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1163,Z4122,Z1163,Z1163⟩,(R u71 Z1991 71),Z2767⟩,⟨⟨Z633,Z3811,Z633,Z633⟩,Z1395,(R u112 Z2255 112),Z2853⟩,⟨⟨(R u65 Z832 65),(R Z3922 u45 45),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1576,(R u112 Z2464 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4025,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1878 u5 5) u45 45),Z2675⟩,⟨⟨(R u91 Z503 91),Z3665,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1215 u96 96),Z4147,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u112 Z2039 112),Z2790⟩,⟨⟨(R u70 Z674 70),Z3837,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,(R (R Z2327 u105 105) u125 125),Z2886⟩,⟨⟨Z878,Z3941,Z878,Z878⟩,(R u1 Z1647 1),(R u112 Z2487 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3292,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z897 u90 90),Z3946,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z301 71),Z3486,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4030,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1884,Z2684⟩,⟨⟨(R u91 Z512 91),Z3689,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1234 57),Z4152,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u57 Z2072 57),Z2796⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,Z1468,(R (R Z2351 u45 45) u48 48),Z2894⟩⟩,⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨(R u91 Z939 91),Z3970,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1715,Z2537⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1923 6),(R Z2724 u61 61)⟩,⟨⟨Z559,Z3745,Z559,Z559⟩,(R (R u26 Z1293 26) u58 58),Z2161,Z2814⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R u112 Z2371 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,(R Z3992 u100 100),Z986,Z986⟩,Z1752,Z2586⟩,⟨⟨(R u65 Z405 65),Z3606,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),(R Z4110 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),Z2755⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,(R (R u91 Z1374 91) u123 123),Z2201,Z2838⟩,⟨⟨(R u1 Z800 1),Z3905,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1537 32),(R u112 Z2418 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3427,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4010,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1803,Z2630⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,⟨Z1176,Z4128,Z1176,Z1176⟩,(R u71 Z2000 71),Z2777⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1427 u90 90) u96 96),Z2265,Z2858⟩,⟨⟨Z845,Z3929,Z845,Z845⟩,(R u32 Z1590 32),(R u112 Z2471 112),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u112 Z3298 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,(R Z3956 u100 100),Z905,Z905⟩,(R u65 Z1685 65),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1892,(R Z2694 u100 100)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4156,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z2117,Z2802⟩,⟨⟨(R u7 Z695 7),Z3862,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),(R u112 Z2357 112),Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z3974,Z952,Z952⟩,Z1725,Z2560⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4085,Z1105,Z1105⟩,(R u70 Z1935 70),Z2729⟩,⟨⟨Z572,Z3752,Z572,Z572⟩,(R u91 Z1350 91),(R (R Z2167 u105 105) u122 122),Z2819⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1496 32),Z2399,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨Z992,Z3996,Z992,Z992⟩,Z1768,(R Z2592 u122 122)⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨(R u71 Z1148 71),(R Z4114 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1971 7),Z2759⟩,⟨⟨Z616,Z3791,Z616,Z616⟩,(R u32 (R u26 Z1388 26) 32),(R (R Z2219 u105 105) u123 123),Z2843⟩,⟨⟨(R u1 Z809 1),(R Z3915 u100 100),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1549,Z2422,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3436,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,(R Z1822 u52 52),Z2639⟩,⟨⟨(R Z473 u90 90),Z3653,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1190,(R Z4133 u45 45),Z1190,Z1190⟩,Z2005,Z2782⟩,⟨⟨(R u6 Z653 6),Z3827,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),Z2306,Z2869⟩,⟨⟨(R u26 Z856 26),Z3933,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2477 112),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3307 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z3960,Z925,Z925⟩,Z1696,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z313 71),Z3508,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4042,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1905,(R Z2698 u100 100)⟩,⟨⟨Z535,Z3715,Z535,Z535⟩,⟨(R u26 Z1272 26),Z4160,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z2135,Z2806⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 (R u26 Z1482 26) 32),Z2361,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z3978,Z972,Z972⟩,(R Z1742 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3566,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1944 70),Z2745⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,(R u91 Z1356 91),Z2181,Z2824⟩,⟨⟨(R u32 Z751 32),Z3897,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1516,(R u112 Z2409 112),Z3095⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3410,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,Z1784,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u26 Z431 26),Z3620,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u71 Z1155 71),Z4119,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1977 7),Z2764⟩,⟨⟨Z625,Z3805,Z625,Z625⟩,(R u32 Z1392 32),(R u112 Z2250 112),Z2847⟩,⟨⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1572 91),Z2434,Z3199⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,Z1852,(R Z2645 u123 123)⟩,⟨⟨Z487,Z3660,Z487,Z487⟩,⟨(R Z1210 u96 96),(R Z4137 u45 45),(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2023,Z2786⟩,⟨⟨(R u70 Z668 70),Z3832,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),(R Z2324 u105 105),(R Z2883 u64 64)⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2484 112),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3966,Z931,Z931⟩,Z1704,(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3514,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1915 6),Z2704⟩,⟨⟨(R Z552 u44 44),Z3721,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u26 Z1283 26),Z4164,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R Z2142 u58 58),Z2810⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1486 26),(R u112 Z2366 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u52 52),Z3982,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1746,Z2573⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨(R u7 Z1126 7),(R Z4106 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1950 70),(R Z2751 u125 125)⟩,⟨⟨Z583,Z3778,Z583,Z583⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2193 u44 44) u59 59),Z2834⟩,⟨⟨(R Z786 u96 96),Z3901,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1530 u90 90) u96 96),(R u112 Z2413 112),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z4006,Z1013,Z1013⟩,(R Z1795 u100 100),(R Z2620 u59 59)⟩,⟨⟨(R u26 Z440 26),Z3633,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u32 Z1168 32),(R Z4123 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨(R u6 Z635 6),Z3813,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1409 91),(R u112 Z2256 112),Z2854⟩,⟨⟨(R u65 Z834 65),Z3925,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1578 91),(R u112 Z2466 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1879,Z2677⟩,⟨⟨Z504,Z3668,Z504,Z504⟩,⟨Z1216,Z4148,Z1216,Z1216⟩,(R u112 Z2045 112),Z2791⟩,⟨⟨(R u70 Z676 70),Z3839,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R (R Z2328 u105 105) u125 125),Z2888⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,(R u1 Z1655 1),Z2488,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u112 Z3293 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z3951,Z898,Z898⟩,(R u65 Z1676 65),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z302 71),Z3488,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1886,Z2686⟩,⟨⟨(R u91 Z516 91),Z3690,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 Z1235 57),Z4153,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u57 Z2074 57),Z2797⟩,⟨⟨(R u7 Z688 7),Z3859,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,(R (R Z2352 u45 45) u48 48),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z942 91),Z3971,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1716,Z2541⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4081 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1924 6),(R Z2725 u61 61)⟩,⟨⟨Z563,Z3746,Z563,Z563⟩,(R (R u26 Z1294 26) u58 58),(R (R Z2164 u105 105) u122 122),Z2815⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u26 Z1492 26) 32),Z2372,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z3993,Z987,Z987⟩,Z1754,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3611,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),(R Z4111 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),Z2756⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,Z1375,Z2203,Z2839⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1538 32),Z2419,Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3432,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),Z4011,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1812,Z2632⟩,⟨⟨Z460,Z3645,Z460,Z460⟩,⟨(R u32 Z1178 32),Z4129,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2002 71),Z2778⟩,⟨⟨(R u6 Z648 6),Z3824,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R u112 Z2268 112),Z2859⟩,⟨⟨(R u26 Z847 26),Z3930,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u32 Z1592 32),(R u112 Z2472 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3301,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3957,Z911,Z911⟩,(R Z1687 u105 105),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z310 71),Z3500,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4038,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1895,Z2695⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,⟨(R u121 Z1260 121),Z4157,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2122,Z2803⟩,⟨⟨(R u7 Z697 7),Z3863,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),(R u112 Z2358 112),Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z3975,Z953,Z953⟩,Z1727,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,(R u70 Z1938 70),Z2732⟩,⟨⟨Z574,Z3754,Z574,Z574⟩,(R u91 Z1351 91),(R (R Z2168 u105 105) u122 122),Z2820⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,(R u32 Z1497 32),Z2401,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨Z998,(R Z3997 u45 45),Z998,Z998⟩,Z1769,(R Z2593 u122 122)⟩,⟨⟨(R u26 Z424 26),Z3616,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1973 7),Z2760⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,(R u26 Z1389 26),(R (R Z2220 u105 105) u123 123),Z2844⟩,⟨⟨(R u1 Z811 1),(R Z3916 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,Z2424,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3437,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,(R (R Z1823 u44 44) u52 52),(R Z2641 u123 123)⟩,⟨⟨Z474,Z3654,Z474,Z474⟩,⟨Z1193,(R Z4134 u45 45),Z1193,Z1193⟩,Z2011,Z2783⟩,⟨⟨(R u70 Z661 70),Z3828,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),Z2311,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z858,Z3934,Z858,Z858⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2478 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z926 91),(R Z3961 u45 45),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1698,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3509,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1909 6),(R Z2699 u100 100)⟩,⟨⟨Z538,Z3716,Z538,Z538⟩,⟨(R u26 Z1274 26),Z4161,(R u26 Z1274 26),(R u26 Z1274 26)⟩,(R (R Z2138 u44 44) u58 58),Z2807⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),Z2362,Z2909⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨(R Z973 u52 52),Z3979,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1743 u100 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z382 1),Z3568,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),(R Z4102 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1946 70),(R Z2747 u125 125)⟩,⟨⟨Z578,Z3769,Z578,Z578⟩,(R u91 Z1359 91),Z2185,Z2829⟩,⟨⟨(R Z761 u48 48),Z3898,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1517,(R u112 Z2410 112),Z3096⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,Z1786,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u26 Z433 26),Z3621,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1156 71),Z4120,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1978 7),Z2765⟩,⟨⟨(R Z627 u69 69),Z3806,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1393 32),Z2252,Z2849⟩,⟨⟨(R u65 Z826 65),Z3920,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1573 91),(R u112 Z2462 112),Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4022,Z1045,Z1045⟩,(R (R Z1874 u5 5) u45 45),(R Z2646 u123 123)⟩,⟨⟨(R Z495 u27 27),Z3661,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1213 u96 96),(R Z4138 u45 45),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z2033 u48 48),Z2787⟩,⟨⟨(R u70 Z670 70),Z3833,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1455,(R (R Z2325 u105 105) u125 125),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z872,Z3938,Z872,Z872⟩,Z1640,(R u112 Z2485 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z933 91),Z3967,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1705,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3515,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1918 6),Z2707⟩,⟨⟨(R Z553 u44 44),Z3722,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1286 26),Z4165,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R (R Z2143 u44 44) u58 58),Z2811⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1487 26),(R u112 Z2367 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u52 52),Z3987,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1748,Z2579⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z4107 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1951 70),(R Z2752 u125 125)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2194 u44 44) u59 59),Z2835⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,(R (R Z1533 u90 90) u96 96),(R u112 Z2414 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1015,Z4007,Z1015,Z1015⟩,(R Z1796 u100 100),Z2623⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,⟨Z1170,Z4125,Z1170,Z1170⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1410 91),Z2259,Z2855⟩,⟨⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1579 91),(R u112 Z2467 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3471,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1055 u69 69),Z4027,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1880,Z2678⟩,⟨⟨(R u91 Z506 91),Z3670,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4149,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u112 Z2051 112),Z2792⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2329,Z2890⟩,⟨⟨(R Z892 u90 90),Z3943,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1656 1),(R u57 Z2490 57),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3295,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z3952,Z899,Z899⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z303 71),Z3489,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4034,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1889,Z2688⟩,⟨⟨(R u91 Z519 91),Z3696,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4154,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u57 Z2078 57),Z2800⟩,⟨⟨(R u7 Z691 7),Z3860,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1476 u125 125),(R (R Z2353 u45 45) u48 48),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z3972,Z947,Z947⟩,Z1718,Z2548⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1925 6),(R Z2726 u61 61)⟩,⟨⟨Z565,Z3749,Z565,Z565⟩,(R (R u26 Z1295 26) u58 58),(R Z2165 u105 105),Z2817⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u26 Z1493 26) 32),Z2374,Z3052⟩⟩,⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨Z988,Z3994,Z988,Z988⟩,Z1760,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),(R Z4112 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1967 7),Z2757⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,(R u32 (R u26 Z1386 26) 32),Z2214,Z2840⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),Z2420,Z3178⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3433,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,(R (R Z1820 u44 44) u52 52),Z2633⟩,⟨⟨(R Z468 u90 90),Z3651,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u32 Z1181 32),Z4130,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2003 71),Z2780⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R Z2273 u100 100),Z2862⟩,⟨⟨Z849,Z3931,Z849,Z849⟩,(R u32 Z1595 32),(R u112 Z2473 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3302 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z919 u27 27),Z3958,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1693,Z2511⟩,⟨⟨(R u71 Z311 71),Z3501,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),(R Z4039 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1900 u69 69),(R Z2696 u100 100)⟩,⟨⟨Z529,Z3712,Z529,Z529⟩,⟨(R u121 Z1261 121),Z4158,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2124,Z2804⟩,⟨⟨(R u7 Z700 7),Z3864,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),(R u112 Z2359 112),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z3976,Z956,Z956⟩,Z1736,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z376 1),Z3563,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1940 70),Z2733⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,(R u91 Z1353 91),(R Z2169 u122 122),Z2821⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,(R u26 Z1499 26),(R (R Z2404 u45 45) u48 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3388,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z999,(R Z3998 u45 45),Z999,Z999⟩,Z1772,Z2594⟩,⟨⟨Z425,Z3617,Z425,Z425⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1974 7),Z2761⟩,⟨⟨Z619,Z3801,Z619,Z619⟩,(R u26 Z1390 26),(R Z2221 u123 123),Z2845⟩,⟨⟨Z814,Z3917,Z814,Z814⟩,(R Z1560 u27 27),Z2425,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3439,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,(R (R Z1824 u44 44) u52 52),(R Z2642 u123 123)⟩,⟨⟨Z478,Z3656,Z478,Z478⟩,⟨Z1196,(R Z4135 u45 45),Z1196,Z1196⟩,Z2014,Z2784⟩,⟨⟨(R u70 Z664 70),Z3829,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2317,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u26 Z860 26),Z3935,(R u26 Z860 26),(R u26 Z860 26)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2482 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R Z3962 u45 45),Z928,Z928⟩,Z1699,(R u121 Z2523 121)⟩,⟨⟨Z315,Z3510,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1912 6),Z2700⟩,⟨⟨(R Z550 u44 44),Z3718,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u26 Z1275 26),Z4162,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R (R Z2140 u44 44) u58 58),Z2808⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1484 32),Z2363,Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z974 u52 52),Z3980,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1744,Z2568⟩,⟨⟨(R u1 Z383 1),Z3569,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),(R Z4103 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1947 70),(R Z2748 u125 125)⟩,⟨⟨Z579,Z3775,Z579,Z579⟩,(R u91 Z1360 91),Z2188,Z2832⟩,⟨⟨(R u112 Z772 112),Z3899,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1528 u90 90) u96 96),(R u112 Z2411 112),Z3097⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,Z1789,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z434,Z3623,Z434,Z434⟩,⟨Z1158,Z4121,Z1158,Z1158⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨(R Z628 u69 69),Z3810,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1394 32),Z2253,Z2850⟩,⟨⟨(R u65 Z830 65),(R Z3921 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,(R u112 Z2463 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,(R Z4023 u45 45),Z1048,Z1048⟩,(R (R Z1876 u5 5) u45 45),Z2674⟩,⟨⟨(R Z500 u27 27),Z3663,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1214 u96 96),(R Z4139 u45 45),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z2035 u48 48),Z2788⟩,⟨⟨(R u70 Z673 70),Z3835,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R Z2326 u125 125),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z875,Z3940,Z875,Z875⟩,(R u1 Z1644 1),(R u112 Z2486 112),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z935 91),Z3968,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1707,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4078 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨Z554,Z3742,Z554,Z554⟩,⟨(R (R u26 Z1291 26) u58 58),Z4166,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z2156,Z2812⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1488 26),(R u112 Z2368 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3988,Z979,Z979⟩,Z1749,Z2580⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),(R Z4108 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1952,Z2753⟩,⟨⟨Z592,Z3782,Z592,Z592⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2195 u44 44) u59 59),Z2836⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R u112 Z2415 112),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4008,Z1022,Z1022⟩,(R Z1797 u100 100),Z2624⟩,⟨⟨Z448,Z3641,Z448,Z448⟩,⟨(R u32 Z1172 32),Z4126,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1411 91),(R u112 Z2261 112),Z2856⟩,⟨⟨(R u65 Z837 65),Z3927,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1584 u96 96),(R u112 Z2468 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3472,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),Z4028,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1881,Z2680⟩,⟨⟨Z507,Z3672,Z507,Z507⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4150,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R Z2060 u100 100),Z2793⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2346,Z2891⟩,⟨⟨(R Z895 u90 90),Z3944,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1661,(R u57 Z2493 57),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
