import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17248886993) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 3252619) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 855787295844155546) (lf 188022797254678)) (node (node (lf 253959) (lf 141304224555201) (lf 253959) (lf 253959)) (node (lf 101716705222821) (lf 12886007872) (lf 101716705222821) (lf 101716705222821)) (lf 35738356162593) (lf 139103053766861)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 113263053914246) (lf 6913024067)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (lf 16577454247) (lf 7449731143) (lf 13355938164705535475786))) (node (node (node (lf 1597603) (lf 1859795) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 52232909905995)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 16912539772) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728433) (lf 6510338139)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460905) (lf 123157785346106) (lf 12953460905) (lf 12953460905)) (lf 58829979607107) (lf 15638225061)) (node (node (lf 14832345237) (lf 3408215) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 53331750395977) (lf 1639370194860736556))) (node (node (node (lf 1122439) (lf 1153058410315186392) (lf 1122439) (lf 1122439)) (node (lf 12148088997) (lf 12483338298) (lf 12148088997) (lf 12148088997)) (lf 106115557138589) (lf 999920078253867210)) (node (node (lf 3422740499) (lf 3244303) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 14630920282) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 123160269373598)) (node (node (lf 6789122479188201341064) (lf 3440955) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 15435874376) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 1612349146651181126)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 14698586323) (lf 16980484301))) (node (node (node (lf 368669) (lf 140754468700348) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 16644087928) (lf 15503581351) (lf 15503581351)) (lf 4228341807) (lf 68725987057749)) (node (node (lf 46732801122323) (lf 3424537) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 11953868503918561476612) (lf 123710025179297)) (node (node (lf 102815008792731) (lf 3391811) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 128657893703776) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 16712016103)) (node (node (lf 53330676293657) (lf 3457387) (lf 53330676293657) (lf 53330676293657)) (lf 34638576050203) (lf 121510330785989) (lf 131407411994831)))) (node (node (node (node (lf 286739) (lf 1153052362330144944) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 3449251) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 136904298930389)) (node (node (lf 647199) (lf 17248821441) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 14228185172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238511067168) (lf 123709890928797)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 12080185396) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 13060772241828601151522)) (node (node (lf 4093878293) (lf 3359055) (lf 4093878293) (lf 4093878293)) (lf 1107989974287270038) (lf 14027448519) (lf 131407411962027))) (node (node (node (lf 172037) (lf 16712130791) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 1089543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714830349899919622172) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 3547567) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 11275477032) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 6510338079)) (node (node (lf 10330428900450345598996) (lf 3195187) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 15906709669)) (node (node (lf 2214846491) (lf 3539287) (lf 2214846491) (lf 2214846491)) (lf 12953526453) (lf 15101206733) (lf 15906726093))) (node (node (node (lf 1122313) (lf 1153058409375531192) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 1089608) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 999919527894007962)) (node (node (lf 10134659219) (lf 3522835) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 7969822190145161576584) (lf 3277117) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 14698569875) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 7449862207) (lf 1286289) (lf 1286289)) (node (lf 31338833174537) (lf 1187847) (lf 31338833174537) (lf 31338833174537)) (lf 106115691405487) (lf 68725718556749)) (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 136354877866086) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 1908905)) (node (node (lf 88521357631641) (lf 3309933) (lf 88521357631641) (lf 88521357631641)) (lf 11584834534455803985946) (lf 119311307415701) (lf 16040960209)))) (node (node (node (node (lf 1204357) (lf 1153051262549885104) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 3187075) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 136354476007636)) (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 15033491552) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744829) (lf 139103053717661)) (node (node (lf 2080579607) (lf 3424553) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681342992) (lf 126455917625396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12101424440460528091144) (lf 1859747)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 14966972619) (lf 1071986469458690218))) (node (node (node (lf 1220741) (lf 3080313) (lf 1220741) (lf 1220741)) (node (lf 10773096719422698307588) (lf 1187973) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115557187741) (lf 122610379350219)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 12483436602) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 778331)) (node (node (lf 88520954929301) (lf 3473717) (lf 88520954929301) (lf 88520954929301)) (node (lf 11289668610479358230546) (lf 123158187999296) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206375243971) (lf 129757943185572)) (node (node (lf 2080595991) (lf 3490139) (lf 2080595991) (lf 2080595991)) (lf 12953526441) (lf 6107603027) (lf 15906726061))) (node (node (node (lf 684626317392527492) (lf 208915598770236) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 14630821978) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298023808194401697948) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 16644186232) (lf 12685025453) (lf 12685025453)) (lf 15235375299) (lf 12986944728738600452128)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (node (lf 93089501971846011145191444) (lf 136353669906516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241755205) (lf 9076870068535266394278)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405299277976) (lf 51132995510293) (lf 7449927759))) (node (node (node (lf 1417349) (lf 7382745150) (lf 1417349) (lf 1417349)) (node (lf 10920688686960707141640) (lf 10201653272) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12819325103) (lf 105181121517887267174711324)) (node (node (lf 86321931657363) (lf 3391773) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 102265856147496) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 9445746397716005191888)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308695) (lf 138555109113976) (lf 12819308695) (lf 12819308695)) (lf 5436465227) (lf 61030211084387)) (node (node (lf 123708011454623) (lf 3342703) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559963) (lf 972894631594852500) (lf 16040927409)))) (node (node (node (node (lf 1335431) (lf 203416228479026) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 1794139)) (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 9298167940976811278492)) (node (node (lf 10671546515) (lf 3162411) (lf 10671546515) (lf 10671546515)) (node (lf 12953460911) (lf 105565599039546) (lf 12953460911) (lf 12953460911)) (lf 1663051) (lf 15772442819)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 16040845519) (lf 1941613))) (node (node (node (lf 73735) (lf 25233924152) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 11275378728) (lf 11611185315) (lf 11611185315)) (lf 139100906021045) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 1187912) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 778271)) (node (node (lf 119307817394327) (lf 3227961) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 1892455)) (node (node (lf 6375596055) (lf 3244381) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 680003) (lf 1941709))) (node (node (node (lf 630801) (lf 141304224653533) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 15436128358) (lf 15503532199) (lf 15503532199)) (lf 1564735) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 3277079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 46734412128323) (lf 123710025212113)) (node (node (lf 10404368998033204142098) (lf 3408193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 128657491050586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 9076870067985174806694)) (node (node (lf 53330676293663) (lf 3506535) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 12544200348022960848916) (lf 16040943823))) (node (node (node (lf 918828892453732484) (lf 141304224751841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 12080701492) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 123709890977949)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 119858042454056) (lf 16040468655) (lf 16040468655)) (lf 6912794691) (lf 9445746397715736690848)) (node (node (lf 1286173) (lf 3424585) (lf 1286173) (lf 1286173)) (lf 16577405079) (lf 5302214727) (lf 59930565173291)) (node (node (lf 123708011454617) (lf 3424627) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 6376022039) (lf 15906709713))))) (node (node (node (node (node (lf 286725) (lf 17248886961) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 3375481) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 188021991850006)) (node (node (lf 385031) (lf 17249018081) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 589831) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 126457193447558) (lf 6913024035)) (node (node (lf 2214830101) (lf 3342667) (lf 2214830101) (lf 2214830101)) (lf 16577257623) (lf 7449862223) (lf 13355938164705535475754))) (node (node (node (lf 873787397950718084) (lf 1859763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 3383707) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 52232909905947)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 10200743953) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 6510338139)) (node (node (lf 31338296188951) (lf 3178801) (lf 31338296188951) (lf 31338296188951)) (node (lf 7084346957107568115856) (lf 126456320278586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175256455500821782594) (lf 15906660549)) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 12396576851988690042896) (lf 1639378441399271468))) (node (node (node (lf 1237127) (lf 1153058410315186360) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 12885426181) (lf 12148121765) (lf 12148121765)) (lf 139101174472885) (lf 999920078253867162)) (node (node (lf 5570224147) (lf 3260687) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 15033171985) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 123160269275294)) (node (node (lf 7969714099905612644488) (lf 3506491) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824083) (lf 15704342600) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 1612349146651181094)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 14295916739) (lf 16980484269))) (node (node (node (lf 630813) (lf 1153060608667254972) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228341791) (lf 53332555767837)) (node (node (lf 29139004497941) (lf 3473689) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 13758931139) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3424579) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 15638257833)) (node (node (lf 87045020344130017658339344) (lf 3178861) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 32439015923739) (lf 121510330785941) (lf 131407411994799)))) (node (node (node (node (lf 548883) (lf 1071986469257216176) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 123709622493337)) (node (node (lf 647215) (lf 1157563659344150720) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 14630469639) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208974138999439392) (lf 139103322218701)) (node (node (lf 7822230220957885309060) (lf 3227943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416622121) (lf 116560312827956) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453641) (lf 1892579)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (lf 1107986675349635222) (lf 14966989007) (lf 131407411765419))) (node (node (node (lf 303109) (lf 2040055) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 139269) (lf 1351717) (lf 1351717)) (lf 95509714816837451367415836) (lf 12765561280206010400794)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 12080021521) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 6510338127)) (node (node (lf 10330428896601853558792) (lf 3375413) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 12885491776) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 15637979301)) (node (node (lf 2214846487) (lf 3359067) (lf 2214846487) (lf 2214846487)) (lf 12416622761) (lf 1008921229322190992) (lf 15906726061))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 1810525)) (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 14161600707) (lf 53332555735073)) (node (node (lf 7969822190145161560200) (lf 3162431) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 123159530176596) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 12819095703) (lf 3195235) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 981901281160872082) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 901214) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 1105937) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 68725718556701)) (node (node (lf 83417800140907063963435012) (lf 3195163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 136349643374616) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 141302345474257)) (node (node (lf 102815008776339) (lf 3293509) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 16712016041)) (node (node (lf 123705863954589) (lf 3342701) (lf 123705863954589) (lf 123705863954589)) (lf 11584825526706189451290) (lf 121510330671253) (lf 16040960177)))) (node (node (node (node (lf 1335429) (lf 811091) (lf 1335429) (lf 1335429)) (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 123159866671256)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 15435874311) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389105) (lf 9298167940976811344076)) (node (node (lf 10256524826167014998022) (lf 3457321) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751783085) (lf 128654940913716) (lf 106114751783085) (lf 106114751783085)) (lf 1477220814650114056) (lf 15772475619)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 16040714443) (lf 1071986469458493610))) (node (node (node (lf 1351813) (lf 25233924152) (lf 1351813) (lf 1351813)) (node (lf 10773132750418740527108) (lf 10200743941) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139101174472891) (lf 122610379350171)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 12885426193) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 6376087631)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482931) (lf 126456722931776) (lf 1482931) (lf 1482931)) (lf 129207314784459) (lf 127558517031076)) (node (node (lf 4228112411) (lf 3539291) (lf 4228112411) (lf 4228112411)) (lf 12953526425) (lf 5704933443) (lf 139104127639757))) (node (node (node (lf 756683911430455428) (lf 208915598639164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766243) (lf 15033171973) (lf 11342766243) (lf 11342766243)) (lf 9298023808194401632412) (lf 53332555816989)) (node (node (lf 14161207443) (lf 3162391) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 16912449553) (lf 15906250925) (lf 15906250925)) (lf 8338874188302428700867) (lf 1585320401457250336)) (node (node (lf 50031738740763) (lf 3309887) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497029) (lf 8781695141208057757862)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 1531274456545771588) (lf 7449927727))) (node (node (node (lf 1417373) (lf 7382745150) (lf 1417373) (lf 1417373)) (node (lf 10920724715757726105608) (lf 11274616839) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819325087) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 3522845) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 105564391079976) (lf 11879702699) (lf 11879702699)) (lf 5302198343) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (lf 16577454265) (lf 5436465223) (lf 61030211084363)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648939) (lf 990909030104334484) (lf 17248936113)))) (node (node (node (node (lf 1597575) (lf 2023651) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 52233044189259)) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 16643981319) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171377) (lf 9298154428528259072156)) (node (node (lf 711652314142883974) (lf 3195179) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766697) (lf 12482838586) (lf 106114751766697) (lf 106114751766697)) (lf 58829040083011) (lf 15772442787)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 8781650092566125297862) (lf 68726792478797))) (node (node (node (lf 188423) (lf 25233924152) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 12080021509) (lf 12148056227) (lf 12148056227)) (lf 139100906021037) (lf 122610245066907)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 14227767313) (lf 3288703013) (lf 3288703013)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3277113) (lf 119309428007063) (lf 119309428007063)) (node (lf 1532083) (lf 14227767368) (lf 1532083) (lf 1532083)) (lf 129207314768067) (lf 61029808365639)) (node (node (lf 6375858207) (lf 3277149) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 679955) (lf 1941677))) (node (node (node (lf 237573) (lf 139104127525053) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 15704342533) (lf 11745419427) (lf 11745419427)) (lf 4362592315) (lf 68725718605901)) (node (node (lf 1220629) (lf 3293463) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 141302345490653)) (node (node (lf 10404369013426501156891) (lf 3440961) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608667668) (lf 136354072559706) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 1908967)) (node (node (lf 35736342732825) (lf 3539303) (lf 35736342732825) (lf 35736342732825)) (lf 33539064422427) (lf 1531274456545656852) (lf 16040943791))) (node (node (node (lf 253969) (lf 141304224751809) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 12482723847) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260913) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 123156577386536) (lf 11745452199) (lf 11745452199)) (lf 6912860231) (lf 9445746396616225063072)) (node (node (lf 2214830107) (lf 3457353) (lf 2214830107) (lf 2214830107)) (lf 12819259543) (lf 6375989323) (lf 59930564976683)) (node (node (lf 7084274890716363292816) (lf 3473779) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 102816351084699) (lf 5570617367) (lf 15906709681))))) (node (node (node (node (node (lf 155655) (lf 15638077617) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 3408249) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 188022797156374)) (node (node (lf 647175) (lf 17249018049) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 1105992) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568176) (lf 123709890928845)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 126457663250566) (lf 7181459523)) (node (node (lf 4093911069) (lf 3440973) (lf 4093911069) (lf 4093911069)) (lf 855785096216887446) (lf 100949364644900102929465414) (lf 13355938164155175485482))) (node (node (node (lf 1089541) (lf 1728691) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 57349) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 6510338127)) (node (node (lf 18143619751945) (lf 3211569) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 15235326117)) (node (node (lf 8117414157133615939732) (lf 3473751) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 12396644407632502292496) (lf 1941739))) (node (node (node (lf 1368199) (lf 1153058410315055288) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 12885991488) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472877) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 3293455) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 15033573472) (lf 7315365933) (lf 7315365933)) (lf 14161584323) (lf 122610177917086)) (node (node (lf 7969822190145161576596) (lf 3522875) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 16643981384) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 1612345298024710182)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 14295916691) (lf 1957999))) (node (node (node (lf 630829) (lf 139104060407996) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (lf 11732417495893935505438) (lf 68725987057741)) (node (node (lf 46731190542357) (lf 3490073) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 14295802051) (lf 123709890961617)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 87046200935750735069642768) (lf 3195245) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11584834534455804051498) (lf 121510599237829) (lf 1076488969238724782)))) (node (node (node (node (lf 548899) (lf 1153052362329948336) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 136903762026649)) (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 14630838362) (lf 1400875) (lf 1400875)) (lf 106115691421873) (lf 139103322218653)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 119858847760436) (lf 35737416605737) (lf 35737416605737)) (lf 1477224663142154308) (lf 1925347)) (node (node (lf 6241624093) (lf 3211601) (lf 6241624093) (lf 6241624093)) (lf 1107989974287171734) (lf 16040730831) (lf 129207851638955))) (node (node (node (lf 565253) (lf 2023655) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 1187845) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187765) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 3178761) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 12080783412) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 6510338079)) (node (node (lf 10330428900450345598984) (lf 3391797) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 116561118134336) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 15906414757)) (node (node (lf 4228128799) (lf 3391835) (lf 4228128799) (lf 4228128799)) (lf 12416622745) (lf 1728595) (lf 16980484331))) (node (node (node (lf 79790579942186610048679940) (lf 68726792364093) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846892702916925472774) (lf 14228168788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7084401006900703232156) (lf 53332555817045)) (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 15704662122) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 1585320401457348688)) (node (node (lf 1269787) (lf 3211583) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 126458065109076) (lf 33538930286613) (lf 33538930286613)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 14966579351) (lf 3228003) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 1744981) (lf 7449960527))) (node (node (node (lf 1679505) (lf 901182) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 1187975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575599) (lf 105180088500219139439820828)) (node (node (lf 83418980732527781374738436) (lf 3244315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 138548666662936) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (lf 11584834533905444192282) (lf 990910679573217476) (lf 17248936169)))) (node (node (node (node (lf 1597573) (lf 811059) (lf 1597573) (lf 1597573)) (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 136354006204568)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 15436144742) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 8265136760400524181660)) (node (node (lf 10268893331) (lf 3506473) (lf 10268893331) (lf 10268893331)) (node (lf 11879702701) (lf 136351522422836) (lf 11879702701) (lf 11879702701)) (lf 1477224663142154248) (lf 15504007363)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 14966972615) (lf 1062978719843958954))) (node (node (node (lf 1613957) (lf 25233924152) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 10201636888) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 121510733439179)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 12886089792) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 6376087583)) (node (node (lf 88520954929289) (lf 3522869) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 128655746220096) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 129757540286628)) (node (node (lf 6375596059) (lf 3178845) (lf 6375596059) (lf 6375596059)) (lf 16711688377) (lf 5704933395) (lf 139104127639725))) (node (node (node (lf 237585) (lf 1711436585126035516) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 15033475168) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 51133398294605)) (node (node (lf 12013756563) (lf 3211543) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 16912621692) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 123159932829786) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315628109) (lf 9076843046387410583718)) (node (node (lf 35736342749209) (lf 3424615) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 1531274456545771540) (lf 13503516619794991923246))) (node (node (node (lf 1679517) (lf 7382745150) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218145800) (lf 11275395112) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 864796144299262110) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 11274879016) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 9445746397716005191840)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416508055) (lf 6376005711) (lf 61030211084331)) (node (node (lf 123705863938201) (lf 3359091) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648923) (lf 990910679573102740) (lf 16040730801)))) (node (node (node (node (lf 1335443) (lf 2023635) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 52233044189211)) (node (node (lf 1695903) (lf 3326211) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 9298167940976408625308)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 116560715481146) (lf 11879686313) (lf 11879686313)) (lf 58829979623499) (lf 15906709731)) (node (node (lf 14832378013) (lf 3539285) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 1712209) (lf 68726792478765))) (node (node (node (lf 319495) (lf 141303956054201) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 12080685108) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 122610245001371)) (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 14228267092) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 119307817394325) (lf 3359035) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466531) (lf 14630469704) (lf 1466531) (lf 1466531)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 6107586627) (lf 16980484301))) (node (node (node (lf 368645) (lf 140754468831452) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 15704563818) (lf 127005338427555) (lf 127005338427555)) (lf 4362592303) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 3375385) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 11953832472922519257092) (lf 123710025179345)) (node (node (lf 10404369013426501148690) (lf 3522881) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103915996995733) (lf 138553095848026) (lf 103915996995733) (lf 103915996995733)) (lf 14832738507) (lf 16712016103)) (node (node (lf 53328528777241) (lf 3359083) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115755) (lf 121510599237843) (lf 16040911055))) (node (node (node (lf 385041) (lf 17249050849) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260897) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 3326241) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 126455112319016) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 1859683)) (node (node (lf 1946378261) (lf 3490121) (lf 1946378261) (lf 1946378261)) (lf 12013854871) (lf 7449731147) (lf 61030076801099)) (node (node (lf 8264866511433774596240) (lf 3506547) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844221098) (lf 6375923735) (lf 17248919729))))) (node (node (node (node (node (lf 286727) (lf 1153052362330144976) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 3424633) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 1540282755110715414)) (node (node (lf 385055) (lf 141303956119745) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 14227767303) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568160) (lf 139103322218709)) (node (node (lf 7822122132367603810436) (lf 3162407) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 7181459491)) (node (node (lf 6241394717) (lf 3457357) (lf 6241394717) (lf 6241394717)) (lf 1107989974287270054) (lf 14027448523) (lf 130307900137643))) (node (node (node (lf 73733) (lf 135255098540210) (lf 73733) (lf 73733)) (node (lf 15235113123) (lf 1105925) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 12765570287955625000986)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 11274616849) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 794719)) (node (node (lf 10330320810210796666888) (lf 3309873) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 15906709701)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (lf 11511308769138242289688) (lf 15101206735) (lf 16980484331))) (node (node (node (lf 1630343) (lf 1121531562716496056) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 589829) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 990912328639266970)) (node (node (lf 82814444134824463330082835) (lf 3326223) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 15235326147) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3178813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286643) (lf 16912449608) (lf 33538930286643) (lf 33538930286643)) (lf 6241755211) (lf 1612349146650951718)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 14698569923) (lf 7449960551))) (node (node (node (lf 9887797121271134814212) (lf 1153060608667254972) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 139271) (lf 26940786663461) (lf 26940786663461)) (lf 12953575611) (lf 68725987057693)) (node (node (lf 46732801155093) (lf 3522841) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 14295867589) (lf 141302345474265)) (node (node (lf 120407060603027) (lf 3195205) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 2040041)) (node (node (lf 87046201075363972919820304) (lf 3244397) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11584834534455804051482) (lf 121510599237781) (lf 17248936173)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153052362061512880) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 3539321) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 136904298930329)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 15033171975) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 1677910035) (lf 3408169) (lf 1677910035) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12101424440460528091144) (lf 1859779)) (node (node (lf 85837127663781805736280084) (lf 3293521) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1107989973884518550) (lf 13893198023) (lf 1071986469458690250))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 1089553) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 122610379350227)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 12482723857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 6376087631)) (node (node (lf 10330428900450345582600) (lf 3424565) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 119859653066816) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 129757943185604)) (node (node (lf 6375612447) (lf 3440987) (lf 6375612447) (lf 6375612447)) (lf 16711622837) (lf 696403) (lf 15906726093))) (node (node (node (lf 79791760533807327459983364) (lf 208915598770268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144904496058220550) (lf 14630469637) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 9298023808194401697964) (lf 53332555817037)) (node (node (lf 14161191059) (lf 3227925) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 16643981329) (lf 11879686309) (lf 11879686309)) (lf 14161633475) (lf 1585320401457348640)) (node (node (lf 50029725442067) (lf 3244351) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661720085) (lf 128657088397396) (lf 33538661720085) (lf 33538661720085)) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 14966841503) (lf 3309923) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 51132995624981) (lf 7449960495))) (node (node (node (lf 1286277) (lf 770110) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218145828) (lf 10200743943) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12953575583) (lf 105181121531399715726983196)) (node (node (lf 83418980840616371454885892) (lf 3277083) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 4899528771) (lf 141302345441441)) (node (node (lf 120409073901723) (lf 3162439) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416606375) (lf 138554169589866) (lf 12416606375) (lf 12416606375)) (lf 1695823) (lf 1925227)) (node (node (lf 123705863954585) (lf 3309935) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559979) (lf 990910679573217428) (lf 16040927441)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 136354476007576)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 15704342535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 9298167940976811344028)) (node (node (lf 10671562903) (lf 3522857) (lf 10671562903) (lf 10671562903)) (node (lf 11879702697) (lf 138550545711156) (lf 11879702697) (lf 11879702697)) (lf 1477224663142137864) (lf 15504007331)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 16040714439) (lf 1071985919098699946))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 11342749859) (lf 11274616837) (lf 11342749859) (lf 11342749859)) (lf 103916399665309) (lf 121510733439131)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 589841) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 778319)) (node (node (lf 101715631349911) (lf 3211577) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 136352327729216) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 129757942939812)) (node (node (lf 4228112407) (lf 3195229) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 745555) (lf 2072813))) (node (node (node (lf 368657) (lf 1711436585126035516) (lf 368657) (lf 368657)) (node (lf 11745435815) (lf 15435874309) (lf 11745435815) (lf 11745435815)) (lf 9298023808193998979228) (lf 68725718605909)) (node (node (lf 14161240211) (lf 3227927) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 46734143692867) (lf 123710025212121)) (node (node (lf 10404224882845128286226) (lf 3375425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 126458467762266) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100344827939109294114947140) (lf 9076870068535266164902)) (node (node (lf 53328528793625) (lf 3457383) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 1531270608053633044) (lf 16040943847))) (node (node (node (lf 1679533) (lf 17249050873) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218129416) (lf 12080021511) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1581121) (lf 139103322218715)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 6912811079) (lf 9445746397716005126304)) (node (node (lf 981886983952629915) (lf 3408201) (lf 981886983952629915) (lf 981886983952629915)) (lf 16577405095) (lf 7449747535) (lf 59930565173323)) (node (node (lf 123708011454621) (lf 3391859) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 6376022087) (lf 17248919785)))) (node (node (node (node (lf 1597587) (lf 2023603) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 51133398278171)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 16912449543) (lf 129204227498147) (lf 129204227498147)) (lf 106115557105825) (lf 1826911)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 119859250413626) (lf 12953460909) (lf 12953460909)) (lf 58829979639883) (lf 15638225093)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 53331750412361) (lf 1639378441399517228))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 11611218085) (lf 12482723845) (lf 11611218085) (lf 11611218085)) (lf 106115557138605) (lf 120410684874907)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 14630469649) (lf 7315267629) (lf 7315267629)) (lf 97322144410151951708749891) (lf 123160269373646)) (node (node (lf 119309428007061) (lf 3391803) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466515) (lf 15033172040) (lf 1466515) (lf 1466515)) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 6107586579) (lf 16980484269))) (node (node (node (lf 630789) (lf 140754468831420) (lf 630789) (lf 630789)) (node (lf 15503515811) (lf 16643981317) (lf 15503515811) (lf 15503515811)) (lf 4362592287) (lf 53332555767885)) (node (node (lf 46730922074131) (lf 3408153) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 10201137176) (lf 3288719403) (lf 3288719403)) (lf 11953868501719538221060) (lf 141302345490649)) (node (node (lf 87421711769747) (lf 3547567) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 126458870415456) (lf 103916265447589) (lf 103916265447589)) (lf 15906480331) (lf 15638257833)) (node (node (lf 53330676293661) (lf 3391851) (lf 53330676293661) (lf 53330676293661)) (lf 34638576115739) (lf 119311307530437) (lf 16040911023))) (node (node (node (lf 647185) (lf 17249050817) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 12885426183) (lf 128104984289447) (lf 128104984289447)) (lf 35738356228129) (lf 121510733455517)) (node (node (lf 117108525703317) (lf 3457315) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 128654135607336) (lf 16040452267) (lf 16040452267)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (lf 12819161239) (lf 6375989319) (lf 61030076801067)) (node (node (lf 8265006124671624773776) (lf 3539315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844221082) (lf 188022797254726) (lf 15906513073))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31161e58842988719842ed4c418fa230fe355886a987b1a7c4354c3b8d1e217261cc853186f2814619ca19142d30c63e98874985f1a8c4374c2d86660ea41c44c11946e2fde015802717cb2f941394be797ee244a5efca2b144a21bc4368583185d25c6120836492171a7c4374909864212ba44bc7c100f10d462e08c32849f04340d8812306a228dc12381d3023a00ac014824f14be0ee44158bdb07160e3451d83250676116451f890906b624b445089771216225c52b490b805a009c3b28b8b09d62f9a484ca2d004a101c209840914c6290c43d884510be2184257856b063601e434686910c25225e02d8a2b005600a40018001144a0d6c49588ab127a267c1f282e7049a24244858893112e23ac460815917ba0232127c24f146e091c02d80030002289422c82ed049a242444988eb02ae0f7c1eb8bdf14760ccc1d58384849f28dc123805b000600045128c2d12e2093c52b8909105a224c61088eb14760c9c0ab4971985a00b40148817106e281445089950bae292c50188ab13a2267c40a8325029a25c4618881d0ed230d452183b106420e14608846714760c9c51f4c3583c2294c437869f0d62293c619c6730c8530c602d8a2b000228946108a3b064e055c475889310da22fc617c7d3011924d64548934985b28b40128c2514760ccc1d58c2104820da440d8365033e1da45e24c2b932a2284614ca051069309e2228078984b00ac0148c23906e281450c892d06ad308619983ab0715307e453899a983b266c60dc9c91265306650c8994982f0f144234c158dfe304e3e3874098230ef41208282981f20ec3a08c0d979a280a605c65110a5302627a8740980f25ec5fbc9f314152ee6430840310be1a342b58bb897c70cfc19e80228e7f280448543db876a210a1a8c3db048e048c0d8810d00b628ac01580270002289439f8a5f10560d4413b890f114224b45fb8a3f02ae0cec5f188eb071e15bc4498459117e0234177886c97ef2f6c6008a3a97ab0c9c1ab4351848e2fdc1708bdb1476016c5158001144a2f5404688bf112623ac0ab832717f60d445fec3e517f322ac49e4bf790562ff25eac82b0ade2f8c5ea8a3e97c70cec5f1838e97ab15bc5ea8a43090612045ed8a3b064e0d445118bf897ab20ac5168a27076a0e34237846d01411cfe091802b004e2fdc09181d3036205340868a2d144e016c515800300022894170873f147e055c19d88eb112622fc484883b011a0944501856f1156267c4e88c0917ba2f540f08a4f14b6294c5f18405054e028435e81d097c728b4513847308e2028239fc2e107b6048c0d8805f00b628ac0168027000600045128be3011a22f445f88c1111e224c44b88f5131623ac485883b02b209445018a0b115622944cf897b0e7e07842d28517148d1cfe2db805b1456079c35085ff0e7e21aa5f1c1b1180e2f8c24084831076280c455893d133e27441f28815102e25c25f1cbe318130b840d8805d00b628ac000899f17ba0564474888f12460c42603c2e100b6000c0008a2504a2242444988eb1076056450185b70d5e3016455899f180717fc2c0886a98030c9c5ffc02b00520d5a5fec45909020e341da8a4297f70c240e984070906104c5218a63076a21ec2574bf98612074c49e83e5080e120c52183b5110a12ba5fbc27717cb2f944894bf58a262fa448a4bf38eba21025f8c51317d3229c4be4bd38f5a217a4b8c4fb0bfe160c3a0489b8f8a21b21f1c3c1110a210a1f0c8c1140225c21edc1b105ce2f4c1ed83e307c2091c091810d00ba016c51580030002289444d81590b6e2fa41a888ab133e27d45ee808d117e224c48d829717df1bfc40c4bed948e13dc2894bdd8b6e1abc27d85fe86a300ac014892b14060d445ee8a3a97d70ea448f4be985ce28ac0018a2504a2242c44b88c1011a1abc4374be78a26291a5f2c8a5141620da5f1c8ab17c3280c41b4bdf805600a41a88bd7906e2ec65d8892c923f110c257489b85ce091c091810d00ba28ac0018a2511d623bc449889b117e242448f808d052e2f5c51d8bd513a222ac5018bdd97b620ec52f4bdb866620ac1d7838a97b3220c4204bd7824600b40158029004e0d4449688a112ee291c28985730a2d2f560018a2504a213ec37f87c90e812f4e02e805b000600040ab829511de2f464f6891e979f0c9c2098352979b288c4e84bcb8ace01e25e4c43f00f12ede2ae8bb6978f12d42a2852309ba25fc5088964978b1ccc39885690f7601e25e1c7330e6215a42744bbb8b2e2eea5e0c2a90f2d095612a87650ea92efe3eb8796977b20a44134bbb860a02825dcc2cd00f12ede2af885c976b20941fa864297671c444134bb1943228125d7cae501ce2c3a5d6c9f313ad2e0e5c1800e973b2e743244bab81b617525d4c353174f08ac39a4ba582e2190a5d1c6010baa2e7e5cf899e974322844ca85d4973f22ac4c94b9d8b92171c0114b9b8d0201e25ccc7910f2e0b642af8078972f284c47b4b95917e2e4e033889311652236446800e97231c6429d8794971f003c033888d142222c23d9c7b50f6601e25c6c335085a0ffa5c5c823103e2dda5c4c41d10a12e1e2ca86c2970b14d42694b83811a224450988be970322fc0464b7f909e2df64518a1a96f727d45118a0296f3131c261878e96ef09643aa4b75820217c25b9c0310196064c0b9808f00f1) (q (ReplayFast.packedGroup 6 0x238c097897d14760ed44158c63147e0c9c0158029004e0d5c495892d1156228449e890f12ee31c45f68247146e0e3413b845917f60f9a4bec10d049e09f46648c5b14860ed44158027005630b45ed8459048e2fd451b827312fa291a471c02b0052237c47188a1114a24b4489897b18b22f5262dc02b005232640f08a530c12292c62d8a3b18ba266c453893306b60d5c203841d08120c945318a3f177328b40128bb910be21840cb856b189132660168029004e04bc46e88df11c622ac45088a513562654489897b18b228ec64c8cc5080e298c430864b0bb6292c304867d14a6293c665c5b70d42189a664c82b0ece21024bec02d004e2454453897d198f21bc2fe851284fb09f46304cc5883a326213ec27d107a3314451882b18e6313c1c48a3b067632642048a3e84fb09f4662c1e11145330e411879084fb09f4451c885148509f60138029025e238c452891311c2228c4ad827d1476326420e8cc190ee298a13ec82b0056009c6278bdb06660ebc22c8247108e121c203827306ca09f451b4c939926176a65fc9951432270a65ecc9112f132ee40b85d6997309dc51b4cb7875e211a65ac171080932ce3dc80789963110c43049179152245a657c7a51015326e3e8886a922328244884b9d86b609c65be8852849f093c0d8814d021a09c452f8b9d08b2326c1d2839d074628dc51d8a43066630b440d8b8d147e0f5c656c391106228144508995142e28b40128c5d149609041b2843f088201e422184e714c61cd43cc8850990700ac013833307520e141238272973b05346418a4319360e941ce8a3714762e744168a5700b628ac0008a2510da21bc3e987d10d6230d25ceca2d144e30b4610846d08de094c12c80a114ae289c012886d10de1f1c34f86b114b6293c29c8b9c99571ee44084ca78f7a3122641c029004e0e8c6414271849e0434415827108b2313c51d8ca714860ed46318a3f110a0f5c4218c99073232a63b58a3696fb2df44974ca788b205341ca8c99080e0f5c51f8ca186760ffa5f8cbf113b1323e3308c8f18b90f665be899684e304340d8824f07b20e444158ca704e2311e51d8399146e2fd63b5884284e320ac0868bdb048e210c3b58a37148e06c4016802b004e21bc65085fd17ea09c25f6c02d004e311c5f68a56994f21bc44186a714a5328e62e8a4a87b3009c014812f11c62294489897b18b228ec64c88df114224b4415802b1946290c1da8c63147e0f641ab4c6388ce318a652c2590ea13166016802b004e2f6c123827318b2291a651c027005204bc47088a312b6328a62dcbdb048e316a651c4891943016c5158001144a21bc43686b70d620b9461a4c9f8fa621b264ec597101d326e014802719052f565ea8a3a993300ac0148027025e0d6c64bcc8111bd325618080a09927265c36a8c9191462712647c99b10a6229c50f4c8d875e2112645cc8112b132263558c878da632162bb886a990704bc47288a7141a20d2640ca19125931fe5068c7d9392239263dc7c70e9131e64198c779146281a474ca1111d131d65038a0912b531ae437858310d930d60468159117e09fe50988ea849f06c40868123049e30d413f4c05867631aa13fc1d3180a294c13f8c7388b22532638c02d0056009c1398a47146e144c27b8c4714ad2536353886e84ff290c0158029004e253452f882b076a313c1c4838d14760c941ab892d1142243c44284ad10860c2413f8c6698df0ea42568bf718db0c8451b494d9486294c636805b000231bc0ab88eb11262534353886f10d60bc42324c6f94c6294c41a8a05114224b4516802b004a0f4c5e78a3b185a0ccc1d4881b105a0e1452b8bf70d4e28dc43582570642094c3e287c7094a296c21f844105562e62636c14d10fe31a451d8c25064a0c9c51f8c6b88660ffa602c1d300b628ac00086c703ce23d444788bd11d2055c0ac8c0518a31ac4611c45910dd3016521802b0052301452f83b5110e313c2548a3b080e31441ad4c058b6e28ac5128c230d6211840468835180a280a611cc23148531a622183a90951308e611882d17be295a62ac3210959308e0158029185a28ec1938c22986b078412781230362043461a848108fa3152633c26d146d319621c83fe98ab11640158029004e315441a8a5f1056313c51d835b125a2284487826d08b628dc51f83b918c70cec1c44c5588b2053402f805b145600ac0148027000228945018a05141622ac45088a5133e24b44ca8a1712260d6c62e826d147628dc19983ab071220b452b845b08ba28fc0ab83ff11d223ac21c888f1126298c4da88bf10a602345ee866c986b0784529824f02460534086802b005230d452f8c5514c6318462d8a3b18a210741ad4c619106294a62fc6b110dd3176016802918a53156086802b005221e462a8c5d14760d5c1ad8325064e101c51f8bb9945a00945dc4c5d90f2316e415802d005600a40138bdb075e21143048a4b148e16bc2eb89951142243c4bb827318b3144c51b84f704b2295a62bc4e700f1315643c8c51905600b40148933114e266c6288a37077221143048a4b18a716bc2eb4c51925a2284487802b004e09ca627c82b06660ebc1c44c35824605340168029106a2814450899510de17e435885d7149e292c2e08c34989b10344294c4b914a244a44bc86110ba1124225889698931f0c03c4c478eca) (ReplayFast.packedGroup 6 0x179c34a4d378a7e192269ac45b185d34ce5eb835a9a630e8c41b495d890e22a6454895c9a5f1f944074d2d901634ae3e28d298d4e21aa693c3af155934361d78d0c9a4b0ea42574d238c9617ca690c5b91119347e34f86409a3b21f442e4d1b84d6122a68ccac51a2f19844274d1590fa219a689c33306d534461c888369a1f16cc2da8b8e9a1b0ccc1b24d0b866e0ce40114d0990d6341e3e2874e9a0b11641c7489194262242681c1e109152e565ca808c9a031e143c185490a4533fe1e2828a99fb038c1aa4c5381ce314a67dc7c70e8533e63e385f899ef0e5c193840906a533d635385fe916322c40334cf38d3e1bda678c45910d9338634f86a319c133be05880af072233b623384a499d710741cb8ce999ae214a5bfcb7f140d339e2d78ce581ce1752671c39d106933863208ac0911f11641fe488d911e223266fc459080e12aa66ec4f70bfd336e5bf899699b3283460f85d499af31e450d4cd5909e2f7e5ef8a1699a710744294cd181ce0d524bfc08d0faa23144df89ee90e3116c4384451942225fa227c45100e6113a667c5c10c8530ee43f8ccd184e1ef461d4ccd90c2217c3488ca6995716a46554cc78762330612c8288984f111c61345658aca15843974cb98fbe09743a84cad87620e1a624cc4919331a2c3e0885c9893312464c4ca983ee1a3437a4c9990ba217c3468c26991f2edc29e4c858ace13a2641c70b0e6531b663687bf0f7a277403c8c6f888e2182636c85d10be11144ee4c6787323186025812e973706fc0e584aa93bb1a0c5cd462190aa285445589dd13ea1e043108818925b110c1b348e591ca24b2623c69f18231f144354bf1872e20d25efc8a1173f28144184b9d98ee20c24bdc9f312f527461998368914b25ec4528a0b1061268e3cc872e91473064502424f85aa01e2001ca5f049e000c45148e397e21d02451c7670722000451988a31052212452b860d0c1e238c5258a4714a6264c2d784f70d4e25c6455899f0bfd228e1c888428007093c52f8003105625c44518393195125c64518391000228cc423860d0c1e292c5298cc1083a323a001ca3b0006297a127ca5f049e20ac0008a3307761d9c42148e38c1a328a127ca5f18c2093c45148c79436213a127c24f1476000451988c70c1a292c4718cc0918f20ac46389138ece211a487c45b1299239650c890e91c71074330802b00522e72463c001077628ca453ca091345225e5cf85fe8e93288c4cf424f8006000451983c700b71d9c4158842800704344714001821a093c52f8001074a0e741d18a371476290c00183330722206c656840712e1000e6108c2d04b2116464c4001849e297c44b8a3b02220004001882d14ae016c515802b0052009c41a8a03140a283445588a1114e274449688e506ae30040978815118e079c47a888f117a252c5ef846505da0bc43a485fd10d5231e5158a250d4e25344358c9b0fa6227e0468465118627b44a84897849e04440008003148620b452b881f14be04340148027106a282c50688a5114e244c472812f113e222444b489f83a620d450588a51226290c1d4805b1456227c0f388f5111e22f45ef8459190631b4256489f8752253422c8385048e31ba44bc82d14ae294c353894d10d611643e38c8314b628dc3d28bf68007207c52f802b0052009c44b8a3b106a281450688a1114e24b4472835b180204bc203841d147e0784531800314a5225e52f882d14ae28b40148027004a20d45028a0d1142229c4ca88e518ba04bc52581e114a6231c44f8a630d0e225a463ca5f105a295c0138029106a283445388e5025e078452988c710fa298a463ca5f113f20d450588a51226231c50288a1142e227c42848c78056009c23e8483190a32e244fc83514162294489805f00ba00ac013879917ee28dc13b848110da2f7c3e388c70f42227c4f54bf790362ee612087690e6100061278a5f022204340008bb8972f2e5c4db4bb9948600ac0148027106a281450688a1114e24b4472812f17722fdc51d4bb9906a282c45289131486016c515802b004e28941998c2d075211641c5886f10da253412386b703ce23d444788bd188e023452b82e504b2319a449c6ff0bf313dc3a04001849e297c0158029004e20d45028a0d1142229c49688e5025e0784529800106ae0d6c6008325080e107451f8a63000721f45dc4001849e297c41a8a051142265462e8a4b021a28ec199800114ae000c22c886f0d62293c2e0870b104d00061278a5f106a2814450899518ba292c51d8333140622ac4fa8111021a311c45f889312520004001845910de17e43588819149e1bf42e0882680070ccc608400194760ccc00180010662116c437886d0d621f1c5278a5b0b823316386882697ef30041ab8a3f064a318c23383b1071e28dc1238bf69933295c642c86d0f8e296c638c2410ed2316e38687a50e6131662ba8c84988f0ccc5ef845918230e3c1c4824707563042484c3bd1211310e2ce850e97f700b40148c4297db0cd42168364927b023444f88c6849f20ac086824f072224f4623810d049e0e4449e8bd517da294c52386091496313c22c802d004e31744ca88a112ee331a5f6cc73189d2f56415884492fb104c1f3493d91c628ec1ca88a291c7313c6398c6084fb27445118974849f009c014810d049e09f46648c5b14860ed44158c63147e))) (q (q (ReplayFast.packedGroup 6 0x36e60f086d49b6f13dc6d9c5ff0e8236b65d689a497e720a45f94da782862a926c4ccd3156930e62038c38940f11641c3499b866a331248fc75d0ea106a645580b3035202bc034806d123e1a6437c864b1336101c56a885314362824503883111062b426b1c82d0e9d266e45580b3035202bc034806d123e1a6437c8ad51582192c4cd8ab5110e2b444188a051ac628643cc8d87942e213a4cdcac10d62266a6b0c45908b636224cdc091011e01ac034809300da21bc435845908b61f14558833b07fa0ffc0ba801d003e0ab429e870d0f4a1e3a48fc1a9158222ac05980af123e26545688d611b0e266c3ad876910fe2b145648ab915522ad435183a11076280c511899f1b0316dc66e4d638d6216dc5028a031432288c4d68d629ad7359441d4d639ad6189c4378325029a11641ef8d809ac3247c05980b11b5934e627585fe991b20c445185d298370ce4413491f8f8a06a456088ab016602bc48f899b90fa1be24cac7b7016602c443b87671021247e56288eb8d4621aa42dc70b04821d7c399469b9336306c1aa41a990b62b4403680690352182434d8ab90c1e2a9455e8ac10b6e1b9c32586b1123e2ab44758aa50122023c325882b075e0ccc4218c8d01b6358c1b484390e42209c23a8d61189d247e0738d49191a264c511899f0bfe13ac27b882b15921c2c68448eb816202bc1e0891e8b97007401085ca90b72b04358885a9183230404648a189ee180a42dc1a9158216dc3738a690146192c42d8835140a280c50c8a23132a26b44fb899f0c4a189c435886f0bfe18041788581036e12e405f808d117e284c47589811a722af434388a115a934e66a485d302fa15140ab852507be1df440c4ba38eb61cba42dc1a90dce2b04325885b072216dc05880af1b6628244d7862710de053422c84ad156a0e5c5d18aac90b70e440d486e700d201b434d860b1b3e2a941d18ab4907304340a041a9958202bc056806900da2b1434a86991a72369c42d814107221834568811d0352192c2db86a1129a06dc43582f114d2028c41c8a051406286451189ad133e189431385ff0af202fc6dac08d118627b446c811290b72b1442d8ad10d4230443b38d8690b72a9456286a3173a216a6d9ca07106136c63b48aa890b702cc05880af0c962714367886b10de07843e28459156a21fc42d4da7821a369c0d4c6a314d2028c325811d0c1a2b442db86011342267c50c8a23135a270450186270d9e1b344a6886b02f606a462c82f1011a230c41d89ed08fe23e40f14da78d4604343258aa50b6e18044cf8a231382280c6d88ad1016202bc4a686cf08b2078455a887b1b4d36c605880af129a1b3c671845903c22ab455a84430752129242dc85b101936be3e3886a9b5b1edc4064d47874a351c55449c79392271a69bc01f02e234da1fdc8250a762e441fd86489b5713943a5c72f0e96134a6d1cda30d9d36a63cc87309b4f0ed42564da58826214a6d1c749138122ae4558093011e1b0c33986c4914302cc0588833140a228450b886b109e1f143cc880c9b4304040a54d9f816202bc61184ac9b3b20d45684b7f96fe20ca6cdc41319d136666278aac9b2f1b3c4298d959866270a6c9c33b07f9364607d836a9b1f11f43674d8d982220323c4c7890809362e6088d869b1332845584d87816602c44078859101536161998aac9b0730443c74d8187fe2ac21f0c3e1011935fe64888309afb078436749d5941227526bdc0e71ae3336441b4d6b935627d4312881910d6146437e877d0f8a1e3c5664c6988b621ba5f5c0b1015e2faa5d1c333015e31a455a886f08b6319455848ab8d3e192c049808f0d861b1436b86770c662e8c4558d6b15aa2b4455a8d71106a28144508a1710de334c429845908b62ab42038ab11af30ccc1ff4d778776184a6bac06b1462086c1224d73934228644fb4d2781ce349a6b8c0af015a0e441d18149154935ae6b58abd11562b445d1864b1ae22a9441880b1015e28144508995142e35240738aad075212bc203844310a62b5242dc85b095535c605780ad0292050c1c880db185635226b5c093011e35aa6b7c3a303c220d43678c919922281a455c093011e22ac6b5c6db0d8522ae4558bd49ad3101c42948ab957a1a7c3258d110db622ac1dd8aa4991b16bc3ae8ab9159213dc44bc8971a9122ae6468aad0b5e039c6a489931156267c41588410bfe359c3ae8ac89acf13dc55c4d118126023c3614ba38126023c361810d157a16bc34f864b015e02b436d8d69155a2e8c56886011ace267c06d80e711562a945018d1102952e8e55e864b0d3e1b6c6b48aad021a16bc6b58aa501ce2e8a6b5c0af015a01a45188115077604240a54d699ad235ac6468ad09ad704342d78601133e22ac5018d6b067204545528d1106d209045548d6d874a20da6b5c0af015a023c536811b075a052a6b4c10d01b6359a646c82b1919359e2d78ba29acb1d245014d6381b6039c1b38aac9ac3023c53680d30235357e455899f0c0135763e2880a9aab02cc0588d549ab7192c37b4d598b5e174a6abc3b919813556608880e9aa70ee405880ad198135461dc838a9a9f0d6c6a6c40710c9352e35386cc9a9316bc2ea4d47816202b46a2c39119812dee40c8b7b106d350e4188ad09a83097c3ac4d3f84be1d5269cc06d00d234e269ec67710c134ee22d886c9a73) (ReplayFast.packedGroup 6 0x63e50c818e930f28644d6493f943224fa47fca2311fd1616511858492bf288c4d548bb92be22ea063c95f018d25164af894491cf257c4734985939226c24b1c9c9134d155e4f98556842b27cc10a481993fe20624b0c9fd103124a64fc881891ff27d440c48f393f62062384c9cb0e1123c64e687089193273c3844585931216122abc9870aad23164c28556897f258425f48c392c612fa198c9290661085647f8214831f23c40c748bb91e6063a063c8c9018d0236462808c916f230c04640679176019a45ac8b500cd227645b8066801f227400748999132003a44ac895001d2f0638d8bc09b571c546d5474b8e2a1d2a733c83516c537d60238df49af70e746bd4d378b9234da732c87f18d9392e3868e4a98f71bfc63d4df3808e37ca622c76b188937f619e8dfc9cc320b47304dff905a37fa6f1c3b31bc5319619a8c649b8320b46e04cb98e2e32e2654c88119510c460548310977f1c4c5df430f81520c3a0f1c0a703c5079e05381e683cb029c0f240ed805203b2077c02901dd08ce0158232846300ac11841138076044a126c03d0499094601e825089fb00fc27e44dd805a13725e3c02d178d138601684e089bf00b426f42558e2e0952027c027009d0136013804c8b4b02ac2d245a38156168a075c02901d536ee1de8dba995f1d6c6574c85806a32126a9c7651aa5140602385008a07011c2814505808e1412029c04100a516ae05985aa820b00c408241078062041a084c03102110c8e058832283f702bc0fd4201815e0802028c04100a107f605781fc9777011c5dd4b87839a2e1a08dc043023513a601a84e8821700c408541ff815e07fa131c04504c509160198244933f02bc4cf4e15806238526eac55b1ba9398e3b588469cc30cec6ff4e5f83c20e542434e5d83461a7472dc07708ad396629c86409caf14e43ca4bef8dee1bc40fc861493ef28644fb8bee9cab16642c5880e9ca720242c68810826b119c09a4e518a721c4c3f0878e93c327cc4f04e499c9220d2727c23f051539361a9892f941224ba717c6b11691277e50c89de917f064425448b39c661f3404688bf142622cc717879d0f36019a725c7af0f1e156c3974e49942e2812723c1c907fd39162d486f69c871ea43d580789c831ecc42f4e3f85420ff271ec18b10a522f645e808c9c770b341564e398a16181271bc5670e6938d628a851709661382719c6671c6310944294e2f90a2213c21284230cca019a716c6ad10dd38ae071842506a938a60c583549173019c4df88b89c4f1ac4712c5b70bfd388e3288b489c43070c2564e1f9866268270ec665109d386e0fb84aa91232244007496b937e25aa661ccc307f925a6500896892cf284c4b34e198866217a70bc4eb0c093856065819302110886110821f07f9384e275874e9c2319444274a179432285c4284e0f85920ff2706cd291695382e3518dae9c0b0aa41fe4dbb84822fb24ebc3431b75267e0de819103f904d61d88135070a091c702882b16a220b45a68b3b09ee20c45058a0313e6288c4eb899f0e8a1d1c40986ff0f8a17fc5a786a70f4a0c843b48b4b1112202209ace0507060ec455e8a4d1c160c843b484ad094e0a240df819b085e04d403c8cab03f9382e702810d10562d444168b4d11122d2c3538df91675380e70187409c0b0ec47028b51110a2fd2704c40710a1381e2db8b489c0b0ec419d838704b22d341238c63021a20c45058a0313e6288c4eb899f167613dc3a28e039026180a700c247021a0e125ccc40507fa06545cc4cb38f7632ca4b7ca1112dd37fe12c83869bfb097c1c7438d8b8219f44308ccf0c820b640ca8bb700f10e161c6881f070932964168ca49bf313dc6fc88309bf720d46fccd650c09371e50d89c50cce371c4294df78d7221ba69fc717105a34fa6fac5010b12165c4054df388e62eea6f8c2ff055937be348868f00f137b6345868d00f137ae3518d6e9bd301d403b844c9bcf073c23a4de586d20d940cf81069bc711bc08b83889bc32c942068b3497872f0c6efc0350e6537764fb88189bb708dc3984c95808a32526ecc031006a17c26ebc7670e6d133e3218645099e14fa45eca1111793756261853e9ae720646b985fe9ba700c401a85f299eb13ac67a4dd1864e0d4a6c5c11f1a9117764ca81a90bba362c3398ac50ece2b2405980b11a5a1e945668dcf8f8e34a26cfc6a7076a367a4d1c9a3109d362e2ee806900da1a7444180b30162024404987671022203c3d287e49aef0cec1c74d55908235dc4214d0b946229b46854caf816602c43eb8cae9a4f0f642e949979412265a2eec75d0bba20a40d4806900da349c42088830d3a17044418ac5110a2ad4414894d08b61c2c6de8ab09a4f21dc42045dd8eba362c56a882900d201b43258d270dce2b1434e85dd0c1a2a944428ab50d4e078436789c31432285c6698dc11559349e6c5882910862b540d4864b1b92355456286730c1e2af455285af109e286c50489971a4e17526aac6a71aa9362e3ae81a90cee2b143538d8a91c328244704dcd910a2fca6e5c41d01ce0e546698a1b1412265c4978355102e17524bcca0912f1372605980b10f321d6c4084dc7830a1b3a66fccdf10d91e363c6840497c728c45368be29b8b023c034833b1b870cfc0b94dc18e1636fe19988269b7b0cec4134d879432361a6ddc0d107fd)) (q (ReplayFast.packedGroup 6 0x1bfc6db40039ce2000c7488eb798d22cc2755c7670e613a465628a551d222d846d78e9716bd3aa61e68848800739c40014ac1905621021edc82b07b5000e0018ac1121e2cba74dc8cf11d92b065608a511d51000e0018e9b14722aa47488aff1b5e2bf474bc75d10520f6a001c90f00061bf474b86ff1d561d7441488410f6e3adc39784e50bca219c16a82451d87085c69f87511d83165c2804ebf98223aea755c0030dfe29645648eaa9d2f16dc3db87670e5e3a5c5f985e510b93a5e3b387b70e5e13547618e9709ee17fc4d2897b0a1a21ac2ce87c5100d3a5e5958b4314922ae474840038b6e0c9c41785cd1ae6262447f89611342270c49589850c0221bc43580031d2e08ac75f8ec09d8729645648b331d222d9a760c7b70ece3adc39884f70e1a2d0a75fc7c71d6d3aee385875d10521d3a75bc7b7132a1d9c6eb8731006a1c2c755cc3b166508562e68e71042a2d745b28b1716e22c0c2db8327073620d45028c81130e23c64788988842b08545878e9f147a2ab461d4e9591d61f1c3ad8b10842b39c410a8e9514722aa437e886f10d6116c3e28af31d222bfc37f8afd0eb620b43db8eb69d2b39c410a8ebb130e320440986fd10de21ac22d87c51d560e6c74a8a5115822cbc748883516b2280c37f874916ae17fc3ad8e13905a384a74ac39b180221bc22d846108c621ac40985cd11e22a3c5618a55158a2cc47488b610e0a1c1c3be87cd0c5a23040aa889491e30e6c600886f08b61184231886b102620d45018a0d0e92271c2ff86011d2600fc25d873b0b023a5c460822d1d2a23c210ac327042a2c0457c85b71d7b26245cf4215864e3aec4c485b70b7216ec5278a8b157e29445608b5b073620d4505886f10d6118c230845b0f8a2cbc7488b590f8e1f345ab88c10eb61c2c41688950ea208b4149824704293aee502886f08b63ab47554eb98e161cba755c86b0f8a2cdc75587c716d21edc3ad870b105a3ade39788070e9e139c75ac5890b553a5644a877d1d293ace2318eb188c22e52757c82307113ab61cd88349d5729845688e9116d93aa67488b591d4f21ac3e3882b076a2d5c752c7611085211641588449d4720ac306884587762112750c10d07113a7e4878b069d3b05545c74e9b921e2bca74cc89111aa044a744c60d1d113a5e0db8e93007e11844358581116e22f446888f91d32189c36781511d2d3a6619386530c9e22c420783591ba202dc1cc80ec9d2f0f5c0f183991ba13a5605f862c87c300fc230886b0b020f8427e4e938156029c3694e919d0a1a4434787b3184e217a747cac10036005c00c89b692df12ec2b985d50ba60384283854b12dd3a3619389889d1739c44374e89879a211273cce7902ad3a1e1dd88429d0b217443084470f6525be26e896512de223438184fc9d0711846da4e8191ae230273fc1e3113a23e273ec8f503c539ee2d8864d0d9a1b3c62c88b711f2078c0bd81830c4e17544cb89ae9cf309fc5c04e778b6e180273ac6cf1912197c5ca4e739ce60e841cb8aee9ce72bcc1cd8b069ce31a9c3588b549cdf2d8c3288b5a9cdb0aa45cc4e6b820611041b34e69874a012c13b4dfd996601e46efc4e70e691d6617f83030451097612e87589bbb0aa4721879099f7390c3c74c4989ca185c2f84c058c2e17ba5b9c09f0b222a863cb8a1305552a762ca859109a52a6637f8cfa952b07240b94a918066377a546c09b0d851b06019803106d11afe360809d0d7d2a2604c80950d852a163f687f70f1d2a062e18719104d29f60e6811a94f31c543a74053815a014a53ac053029529ae2e0870d09ca14ec2f9878f1426191c3d78b7294032804535884e94e317c40d085ec94db0ce42e288268c6322ac33d863094d721442098b0f0ca22c32518c2c70f21289e4db865113e9288e02380450eb1286639a8a0984322822318c6310cfe284c03c4a019402213a509c78f059a1e5a508c1e1073e122a504c2c9048928065908651163d27fe4408c488047293401149fb948a27ea4fcca6513f127d652a89f493e729844f949ed94ba27b24f2ca4913c9273e51e89ce939b28d44e649cb94b2272a4e4ca39139126fe52089be936f29444db49fd905a37f24d8c467180909564148254935b28c44d84955945e26b2020c02f008100de5148036814300944aa4053805e014a028c02f00a1013e052804e809b0294026404f8072013a026c0390099006e00d80a0803300640504017802e0282011ca89004527ee540802293f32a8401149f59522008a4f9ca9d004527b654c802293cb2a1401149cf94f2008a4e6ca710045272e54a8022939329d401149bf94fa008a4dbca8d004526c65368022935b29ac0114097812e008a04ac0950045011e0238022808b011401140418082008a01bc0370045255651380228133026401140438086008a033c95500cd003e4aa800e91fb255447e408d937e02324c7c9bf131d23ee4df88fa91b726fc46d48b793da22da44ec9ed113922664f6889891e3280447848959402225249cca011271240e500890291af280446b48cf9402233a457ca01115d1c2650987088663284c19849ab942627924d3ca13136d260650989809237284c48d490194262402466ca131199252e508894a9233284448c49079422241a469ca1111a524a650489289187282446149899432377225fca19097d) (ReplayFast.packedGroup 6 0x3d1c0f180e703ba0d5479d840710c13d1e47a88f7117a3c0c7a2cc590d9907765218a7f1566039c1ab822d03b93d0e1938619154e29cc5808af308b6102441a886d10de281435686ab190224fc786835507ce0f940708f129de33bc47a0c39100b53bc67788f411e861a9c77887b710be2174203864b1ba224c4495893318961d244e3886f08b20ed436781d3095a0c241378247070a04347984f439a521a9c7788f410f6e1f141e9885f10ba101c32586831ba2113449982d1138e1b342ce880c9e8308ac7a087b710be217422285dd13ba00d46eb4f41845e08b401586a7064e21bc415845b156629fc3b3884307762b743db81dd90be2174203864b01ce0d544998c1f138e33942ed86cf0d9a3bf40ee854b11613cfe63389e49e7b091c54c4f3b948a3ce63e189dc9e6f16cc38289289de31a9c7784f3581ce397c64583549e671c6c14f87909de33bc451c8aa91cc93cc62d786009e5f16bc4944f0d864e10446cfc0e906a92e6e0018d9f1e1a2e6a796c01b002e01125cdc6a717353c761aa817d07cd3c5e02582749e231e0c2a4878497372e6c5b84ed78e661cbc10b8ed697372d4c581839b106621bc230846310d628146408f01141a271c505897b189624fc30c8f1115a62a7c19387b117360d4c1aa822d01b63cb478e8b6f0e1a3c8c5c08c9b1e2e2daa791c27f12360a5c1f580b902b13c765a985c114c62b4c54f86190f9a3c745c088bd0cfe2e4c47a8f229e5b21bc230846310d62b4c54f8179031605f40c18f1d07d61b4414b8c5912362e025cdc86f08c2118c203841117351ec63e285c116062b54532822b06ae036c7968b6f0e1a28243cb87910a661ec439680790cfe17ca796c7c515a62a7c3e387cd16d622f43ad870b105a248c3a88311048e09ba5cdc86b1736326c3e68b6b16de3cae3858f178f4a3c5a5cdcb5314c62b4c54f8619170222f45c988f517363c9c5b7870d1e423ca63d287349e4f1f1453287c71e3a2dac07c870b0eb620b43a8873304be13940224f258e1a1ec439a4b9b8a822ce45a985c10c322e6c791c5f31e4313543388b4703c6168478fc04b0a2d2e6e3e285c115aa299433f80791e3a2dbc38687b10f220b1c14d829f14262b5431c85390a7627e419f8b9a9e3b2b5453287c716d63c6e6598f198e163c5e3ad87309e230e6c5698a9f08b621b443785830d5a20cc5028a0f190224fc4548f109e1b3c5c7864b9b802e2e6c06c4f11864e116c2048f109e2f19f478ac7b710b9367e0018d9f1d9519c65318ad30d9e1b4c2a68067137a19c26cfcd9f1e1b1a9c7864f1385d630d2788c35507ce121472f8487017205ec18580ed119e2302787cc6916593c365268abd18d239945964d9f9b3e0e3633e886110ba0b642e08dd3071a1eb43e08079032a067c32385f31e1316446ea4d9f8cfa218442e82d907a601a46cf844c9d631ad43598ee90e0e22447848b808a8b16c441a8a051832261c2e986270c4a21bc43581530a8a15f47584f0b8fae1d3a682cd0510d93c262308f078f9e21b2769c7671da53c1626a85d69e07198c32f8b929e030e6c767c3271d9d343e116822f1a1d3bfe60e85da9dfb16cc2da888c9df7197c76e4ef998d22c1a77bcee913123bd62df88949de7291455a8b3510be218434887b29de331a45794eef88c621ba776cac715262e52775c5070d993ba63828ee78b7a2622772c1e30da93b8e125824917053b866d78b5e9dbf193c76ec5a10d993b6e26a8ed98e661cbc76bc2d704893b462b285aa9d9f103c74ac22f06a539ee13b8275040a09426aac5bf0b7a054c5c140039ce2000c6aa8b5316ba2d9458b8a9f15a62c0c2d7864d10de118c230845b16723b145b8839b106a28145068c19138e17540738e7a9aab35547388e951da23b3c589886f10d6116c3e287c7160e2c443db88090e1620b476b4ecf9ce2355474a8ed11db616dc7678afb16c62d841cd8daf1cce3b645af4edb96922be45ad8b590b5e0e6c6d7883516ae3b66501870b0e9217fc4358ed589d61f146b14ecf8b6e21bc767846308c2116c39c8daf1d4e2a5c5658b6d1daa2bfc7568b6c9d9f16dc437886b08b61f14767870b1db219343db88070e5e167426a86cd197e174a4b8c97114053b663858b2d105a1edc4048ed78ea21cc418f825f04893b3e5b48ea715fa0e6c32687b7100e20d42ce8a0d138e1b3274aced7161e2c3474a88eb16261f147674ed7864e3b642db8ed716c620c45028a0313121d242ff886b0e761d6c5af4ed996922d6c2d78831140a280c4c487490bfe21ac39d875b16ad3b5e2db886f10d63b64231846108b61f1439c8daf1d9e3a9c54b8acb1dae2db276cc86f10d6118c230845b0f8a3b3c3ad85b716d23a9c5638a931daf20c476ac64d141a35ec4e38e7a9d9f1c343d6878f10ba217c5db8ece9aab39c43b38d5510de116c1ed8b069d4f2d346d78b4e9aab3b447388d551d4d3b4e437845b07b62cc2753cea716b13b3626a822b19053a9e4378ea708b62cba6aaced11ce235546d78ecd16853b4638687ad10ba217c39785671d9f068c34a4ecd8b6e0c9c27b85ff1ae6269437e897b0f6e21ac39787c509aa201c2ce850c9aab39c476688291aa93b36437845b07b62cca10ac0e70c9a1752001c21500062d94765c76707b6243c59c400380063b265878ec79d3e3b163b383da9d23)))) (q (q (ReplayFast.packedGroup 6 0x1994719846108c60c9c2098dd11d9e3e341168b9311720fac5c089210d560a5c459886a9f27116c23084631f253e6619386a71bf63e646128a5e9bf700fc01d8dfb15353e666d286650826214471986191f293e5e6e88ecf171f08b45c74f958d4e250422d846108c60c9c7c48f8717263b3c15c892b07d61d240ac85bb017e18027c9c835140a32047678b9317021aac7c34f9189ca17b27c7c8b913d21e827c6c3271d9e0d5444e80b911de05627c3c9c511ee3e1c5c04f8b97ae3c027c4c9c511de23a445b88f50d563e1e62c81e30da53de60d686ce92df000c4b7894d1bee3e147bc8f87072221b441587d31d4a2d7a7c3c86d1b530c9c20987cf0fa60bac5b08b5f07ca1c4c3b08941128a24bc5108dd110a208ac6d44f799f0a2bec30c8a8f14a62b0c7c383931ef13e1e6358f83864e104c45b88bd11de3e0c6d288510cd219ac4588bfd9d9e0ae45fe892a9f070c9c50d8a15125e2fe47c183e69f0b2bec193841316c60e6c7338a05186624fc42883e510da1e643ba828d0f8a3d643c88b609edb18647b64f83864e3c341aa8f8181c205627b6c6611b4a286c4978997064e104c5fd8f6d07362a6c5678b8104fe3df40ac80e906b217547bfc22d1ead3df62da80e10ba93db63308da51436265c5fd8a1f138e31dc4978327082620d46e88f0d1d9e0d5454d8acf045a03847a2496f8006116c7b6896f1ef13dee5d688f29ef33b145984c038d6e300a7bbc5810bfd3dd635b8c9a92df19846d28a1b132e2fec50a8a1f138e286c4538997064e1a9c2d786010d9a17fc47f803b12dd3db67b68afb16023dce3308f7197be36927b6c46108c618647b68a8f14a62b0c5b1839b106a3dbe1cd8327082628145018c33190224fc6d288511e02374478683550aaa08b407085cf116222d444a88ff11d224643828159052e0faa7b6c45b08c2118c22c884b07a619846d28a1f138e3d941c8839b07322a6c5678b370d4e3dae367886b0d9a074c2bb84a9095a22f416888f508aa05e40f14f658cc2369450f89c7143631dc497899708c2118c19384131ba23c347678bff06aa08b4070883515362b3c7a2c1dd12bb1aac7a241dd917a25745c040038006077458b8b0f1eca25327b4c0e5025d3d9e72985aa9e73218479c885e9ecb2ab451e845b1cca2c1a7b1c6a7161d3d6e45e8b811e063d6c7ab8d709eb7039406f895d91621364448438d85720faa108c6a71e61077600181dd16ca2b14108838d1695084657d8ac314a62a3c193861904222cc4204839312ba39d41aa80e715ca1d9c7434f598e161c347a5cb5f0f8e2d82743c82b1d0d39d61c9840908b60c9c495893319022fe460f895907ce0f94436886f090e12140da82eb0b0605ec18688bd170223d4458827f03ca056407385bb1a922e6e2a885d692bb2bec1088b3116c6116c1c98ac3151e21b443787b70b06102441a8f4b141e06bc4ae4211958a295463641dd864e000c5cd81dd1606084457683991cea2ce422d8f349eaf16cc2da88909ceb39d47628b709eab319c5a34f5389aa1cca7a6c70d0e6139d6073839914c62b4c54f83270c320f4c6718a05141a32044e38f0d1d9e0d541ab8407081208b47aa8b391e9a116423184610f8a21a47a18e7519361f340e98b6b16de12ac385882d063e0c643d2875b0f221d447a8c21f05553a0e2318e8284232c0c108839b16e20e4c765cec51671084630c8b0304223b2c5b8421195a62a7c41a8a051902084459c845b1eaa33da108c835140a320408e8a6315a62a7c23b8f511ba2298c5698835140a32047678477153e04747a88f6308c2118c50689c71e1a3d1c3558b811e0622f445888ad1e860ecc22c8a0b1896306419384070b5e26242538211061209b42e984db009d3d4641a8a0519023b3c7868a0d138e08b47aa8f4d08c611844348f4683bb2e6c0ee80029e6b102479a4ef18d3635220eecef103ba3d4c5808f511ce53d4e0ee8ef107360e4c59b8ad114c239920eecef1064e18640ee84771ea23d6c7a98835140a283464089c717fe3c34767835701ce3d5c7ac8f6308c611843538f479e8e078c73a4f63864e20d45028c8106ae039c0708ecf1e1a2ffc50689c71416312c49f886d10de1ab43558f5f1e8622f45c088ad11ea248c458827f1e06078c0ac86d507da1684106804f062209b27b0c0a5015209da7afc2e505de09ba7aec2eb17293d6e23b83270c3200ac116822f1ea620d45028a0d183232044e38f0d1eae3d647a68f5510d2118c2308e751e8e078c0738f4318b2326c3e686cd0cbe343c45c88c99312175c25b88c89e8720d45028c191e853d665148a6918d93d5641a886f0d561ab44368a0519023c3449f8c19045a00ac1938f55127e3064117822d00560c9c32f8f031a1e22e45c089890f9e1f4c17588c9096e0f941a785d69eaf28bc0518c6c9e9718647a54f559e923d542d985d3096e26227aac899112a23bc46081591e9d3d4e5308ad118d93d465548a3918d93d3e17583ec9e9b20d45028c811e1a3064435886d0d5a1aac2308f43917a23045c088b11e0613647a4889483bb3bc47a186a703b93d2e41a8a0519023c3449f832710be2174203864b07ce0f947898f498b6a03846b844d98b6613642e94f3b89aa1cd20eec32710de118c230845b166e2ad45598a7f148620d45028a0d1902271c7868ecf1cea) (q (ReplayFast.packedGroup 6 0x28544978bf906aa0f9c436886f18d605f405c8da9036a30d27e3c27f02b12ff619384131b4a21442aa8bfd1f8206040c583e706aa3f1649789409f872d2c22d8b311f860e6c1cc8b630e7b1cf45724fc388b62cc47df8ec516c5325e19384131b4a21442aa88e51f82061c0c58e2b192e04ba7e0c66d113a26ea472c22f1d9e0afc47282769f7f335c2098ac314a60c9c6d288511f76062c7decbd706a93eee2aa866d137a3e2c0334005800a25327dcc01913913d761938a05190224fc6e883e510da0b0c7ae4fb7803227ca78ec327082638cc50d8a15125e2fe478e4fb59c662df47154bfd864e2ff27d6cabb149618645a8839b106a3eae1938413140a30cc640893f1b4a38cc1f3886f0cca1ab47c6400592de000c22d800515e63eac7628b009dbb199476e4fab809e0e441ce845b08c2118c7d2cbdf15ee1a9c2098da510a2199443587991c662b5c3538af314e628e451b8aa9154e1f144598aff1e822e4c15a870d0f1e1e442998a0900f21cc40f980ff0eb62bf40298af51f0f20e46fc4f4191aa3e1c5c088a714d71604061c6050bfe030c089404f94e628dc553846108c6104c41a8a05186632046d28e3310a2374433282c3009d00164b78003000a3d045354251972609445c04fa19d8a2cb2744c7c716d129ae00183d312de00141cd8b5107321a9c22d8b37159e2a6c52f839108c2118c22c83270826212c5ea892f114e29ac50f89c71ed619943338e889f2b036c2f74a6b87220e6c1cc8b5117aa229c49786a708b6118423183270826369471986651f2a270c49f8a6b10d53e561cc839b159e2a6c52f8e89968a3a247c4c8cd17263e9411783589d1323dc5c081e3190f167c3694a6b87a6104c42887991b4a192c5a88aeb08b62cdc5678a9b14be118423183270f8a22cc5b68a6b0e1a1e443c78053051a282429c83eb0e6a05342f48ccf0d8607340f6814094d72d442e08ad114c23e9c3868a6b01fe03d42f6879113e6139c14f807897ab2bac35385c1159e2a6c5688a5f08b6118423184590c320c9c20983d31282286c6e38f871b4a21444358f890c9619943cc87c511662e4c5b682b907d605340ac870d14d6333c32380b50f2216444f9821f054a0e1408b8018800b001427648af876a2f52002c45b08b2001405380a501522acc55d83b510563a2455186a71d2627144708911025a380413a400588b6116430c8f9511c22444002851b007600e401e8a7f025a0ed40e984ad061209d228dc413064e24bc1aa80dd1c5637441168ecf17fe24442308463115e287450a8a1f13c22fe44e3851b10d6321c7c688b107d624647d688bc990f21ac22d846108c60c9c209866512ba1b3c0468b81024a24344938fa11e45146e2308463064e104c355886911822e0444a8b931e46146c3cd87050f0122be2098327125e38ac7678bff08c2118c6d288510cca013e45888b9117a27a4355886b11661e82002c92f08260c9c1aa845b0c32001450f89c71f5e3eac0028a1f138e28545fc892f1d9e0c9c5ff845b08c2118c02782518d56257462c86651cfe1b4a027c413125e3744116832706aa3b3c5ff8911116e02344608b8111a223e44868927115e2e4c79180ed03c6199405e86d51252168437f8311009e0942002c413125e3744116832706aa3b3c5ff845b08c2118c6d28e3310a219947c688b11726227448c88f711a2078c0768005017a22f449486ab1f620fac4a189c7190d3ec63bc82969f2b18644a089c5143636947cc8931125624cc625874918fa3e547d8803f007600e409686c90c093ec67d986a71f613ece0148027000204aa7d8c86b0e92104c4288da50cca38cc23084630c3222cc3848c590b021b4c7c7822f057e181409082768e13118423188b7170223bc38445598ab216aa7cac45b1f2a3ebe53f8a870e7a29ba7cac6191f3224c4625892b14363694332841310a238cc4a0845b08c2118c7c486a71f0e21ac7ca87091466290c39ec82b1d111c266d2866508262144719846108c60c9c5c988b3045e0ae415f83eb02b20314004800b11fe1c2439e826e9f2b18645258f949f33286c6d2866508262144719894108c2118c1938bff1ba23b3c7c6822d11620fac48c82970eea34a2276cf99143631dc2768835159d13b67cc8a1b125e287c4e38a1517f231dc4538979122213b27d6c7cd052d13b6209832706aa13b47d5c66703063ea635386ce89db20d42098dd1045a0c9c1aa8ecf0c323ea4325866509d93ea654d845b08c2118c193841312ba22dc0468b8111f224344938f230d4e1b3c43581e3024a3e863e3831104a3094413a4f999b4a38cc32586651f423e644978979114e31dc2764fa796a217042f744ed9f420c9c5ff8ecf113a2344209835501b62e4c2308463106a2d4454d85c117021aac2f984d5168a167c7d280dd00963e5c276850e9f4b03b47d1c0bd016e18027d0c32708262b3c55d85c11f3f02940558835140a282c640897b06aa036c2f984d51f3b145c55b4f99864e3e647ce8029004e00045ff893318fa04aa7cecf9912823694332841310a238cc23084630c320c9c7ce803b000e00e454d8835140a28346408c7d1d9e3e3409688b907d61b24490886b0eea0a5a7cecf99082621446d286651c66118423186191f3624c449a8c4b141e20d469488b31f1e08bc15f827700962d127cdc9411b4a) (ReplayFast.packedGroup 6 0x3a4c6fd8f469fbf15545c941238006048c353886f08b63f7c7f2cfa116053f7e437845b140221bc22d846108c63f7c6484fe3845a0d5a7efc39901ce3f7c6718f5b141a271c4ae4fe18f5a1cd267ec327082233f279ac3271e693f7e05580a7014a1b5409788e113893d6e0738399064e338c0028a05141a30646408c7d18020d5c1168f5b007600e409541238006048c58186a710de116c7d0c87f15e53e2e74186008247000c353886f08b6048c500cb5310fe2cb2091ca01159e048c7494a0190de116c5008c9196e221fc59b4a0190de116c23084630736001402d8ead140a283464089c718023d1c54f84d990fe29fa091cc911d59016e1cd883517623c32002c39b1f15000e001800500b6048c5878b0d0d461362091caef162a2c3c58686a30ca2212c1e9886f08c6118422d81231436287c63b89c71ada2c1c4378459155629dc5878fa115b1048e5878b0d0d4621bc22d846108c62c543288aab14ee28ec1e98a0110a60b1420b8123074a20cc6488fdc82472c545558a771476048c5874f6b882a214415c83e49d93118c2308b8080b70014764805a9d1731642c0851489b313644374bbf88b63b9202dc005162a000c1e9805b16162aac53b8a3b161e2bbc74583a5106a28145058a03141a31dc6198c4b0e92271c353886f1b8e118c230845b160e3f7432586651ed621ac3e2886f08b22c3c425856f1912326c2c087cd03a62c445898713177e101c42887990f220b2c22a8195199e1b0c04d81cd13fa0aaa5dfc713155a28f42558319063e39dc302810d13fa0aac3c88bbf1c8614ec0b1809501f206927eec86f08c2118c429884f0d9a257420a854f17293f361f283e9065e05627c3caab14ee28ec2308f6b97022e4c20a8851057e0b0c7348b089d172c545ef8ad9162a016c5858aab14ee2ab451d8a3d161e3a2c33286670d4e21bc435846308c2116c3e28b0707663d045c982b5082a21443cc879d16261c343c88a090e6237f43ad81f301fe014c5848ec79f0e2c42745cb15155629dc51d8b0f10a6213c6268415082e1a9c437846308c2048a02dcb0f00b63b1c58a405b80b62c3c57783a1074a3a2c5ef846108c619845558a771476214c4278415082e048e5ce89c502453b9620681e1090d016e577805b1d922c52745cf6310dd39de5568017003600644e744d988b63b14583405b961e198441a8a051416283460c8c33175a271c429884f189a25742038415082e2c1c02d894c8247257445e825111ea153c772405b8f3219845558a7714760f4c22c846308c22e045c984d90f36153c2a98b130d9a1b542e9870d10d2074c40985b51eae12ac101831f06320aac3c887d716223b8c3a14005800a0f4c001884b001e016c57d8aa714e62be432886a3185e369422c846308c2116c50d8a1f15e6265c45389c71d162bdc7b58b011d462b5c36781231ced3dae5798afb15f21a8c5398aa707220e747b54e8b8d460e442d88ce51ed5016e002805b1d153b4e6198da480b7003c1cd800500b63b4c5b1405b801e0e4402d800f07220e4c1cd839900060014353846108c611641e9884b1cde2a6c5678b371b4a287c4e38f6a9c4719847114faf88c2118c1938b5116b639bc54d8acf0b621a8c6d28a1b142a287c494895f138e1894313886b0afa1df425e8151127a22dc4c188f90a4a078c2a186d0801f001419380030826003c57d8aa7146e29cc57c86510d4630bc6d2846308c2286c50a8a1f125e229c63b895f138e37441aa886b106a2c047d78af71d462b5c367811f1ced3ebe2d880e1125218941058fcc801f0014001800f1f5e3a2a7edcb5516c6335c20983271b4a20d47e9ca05127e0f9c30e886e9f5f146c769ce711da5146e5b18bd716c6335c2098dd1045a0c9c1aa8ecf16c62d545618a53151e0f4c5008da50aaa197445c892113d230a428d8f971dd21e8239ecf590e61146e49f873c801f0014001894d001e0f4c23184611fa6146c498893512f628845008da51c6615543288a4f15162afc7518ae3167a012c4728b931f91146e0078fd308b61184231832708262ffc6e88ecf06aa08b428d86510d46369450d8a15143e229c4af89c71f5e3ed406e86a31d261b3c7ea811f1fb300fc3024faf9b4a287c4e385cd1f5e39f6749895d0d9e22f40c18e7c8a372a2c55f8f991d46146c5714fd388b611842318459064e104c42583d31e8a19446d28a1b142a287c4978c7712be271c5ff8dd11d9e0d54116883515362b3c7e98fd79f6a03747eac6a312ba1b345c08b931122150c2de86249fa72cdc5678a9b0d462bac7d0c3b31ed53d165ad8cd7157e2a2c5278bd718f23e6a007c3270826003c6178a4f15162afc5a486611b4a28545fc83e510da21bc63582eb0d5a3e0a007c45b1fa23e8419384130cc2369450d8a15143e24bc4af89c717fe37447868ecf06aa08b40708f450d4616c44358625125215f43be84bd1fa614944c1806714ce003a7e9c5430d993d1607086611b4a287c4e38a1b132e11842318a8b157e3d127e8cf6516922d447e7c6511b353f362be84bd17053f2e0d880bf02b13f265c0859f09e614527e1c1b7035a04b261ac1bb0d4a2e024b7c1b31f191cf605c80bd07d626241748fb0800b25bc30c8003000a2bec5a58fc317fa0e6c1c9839916c61cf45984bfd9586294c547832708263efc5b18bfd1436))) (q (q (ReplayFast.packedGroup 6 0x2ccc6d78b349e4300a401583589e3b20ac4234d959b4a36543664f1b9436285450f892f12be271c1aa8bcf1d9e03741168fd49d170fac11682968e13250450d8f9b126224ac625897b1d161c22758c3951e6939f62d785fe9cdf0cfc19e89fa9ccf31a459c4dfb809e22140014c9192be27025eac39919fa3b3c5c944ed929a013c001845b09d923262c7853e89db221443b8b3882472324320404f8006048c425888b08ee013c5808b6309da0e645ea8b5119222d6c7d78c2e99232d8c3308da5143e271c50a8bf9143624bc4cb8413064e3244437886d07ce0f9463586ad05d63db2648cacf1536297c5b1832708c61184602c6a71cfa25741ac85d51efe3b225eac04f1602048c001884b111613b41cc8b6308ee104c3538bd51cde3012624c7a50e5d2f560278b010246000c425888b09da2d8c1cc86a708ee104c5ea8c059b4a286c50a8a1f125e2fe44e3886f08c2118c4358acf15362b4453083271cfa257436783591d9222f4115822d045e246c47a81e302f205ec1f582970f8e3c6c5b44bd5809e000c091884b11162c04276839907222d8c33386650d4e21bc230846310d617345678a9b14be11dc209832717aa3d0449788a71f1113b65b18b01180a13b44a64c05959e2a6c52f8b63160211dc209832718922d6c73786a3185e369423184611436285450f892f12be271c5e783551d9e08b47eb8e7c8a372244764404f8246013c5478a5315862bec1cd851b0c3230145a58e671f0a118c2308f6e8a37146c7ed4c058b9a0e6c30c8fbe809f048c027839b180a3dcc57b4c05809e0e6c00181231096222c23b8c0515f219447b84c0587361a9c1ce839110de118423185cd1f49013e0918c0514e628dc553804f10de31ac35688351e3a104c5028c331b4a21443328f5c980b048c6488c0509da30bc7d68b48992319846cd44ed9fa23d942764c05824630143518c491e8a20d45278abf1f5531262e684ed129930162e6886f09da3f3c7a24bb38b5e17fc27b8b4494d71cd4478ca090f29234e0748d488c9f172419f882689b31d6c38587b70e61048e001812309b22d945b1864f1ce22bec2e0869f16ca19f4321814d064e3ab4502893f11a60f9c20387b710c9234e6fd8b648f630cf435fc71b104d19c619e8bb28c9f3ac400146318c4e151c31644d980061a9c437845b19221a9c09185cd09b22a7c5698a63160618c4327839b15a62a7c437845b08c2118c4358835000a28145018a0d19021d244e38f4f0ce2078c47a88d314d622f2318c4d916061a9c09185cd0c621afc4788b5c8d7f2c0c1cd8ce3140a320467e85cd141a271c00286190ce2280c3a48a0b12f6312c5318ad3153e21bc22d846108c621ac19387b10736320456a8a6314ca2b4c54f87c5064e20b435f8b6f0f9a3b243ad870b0e9e13ac302811f1fc612ea35fc82d0b821c4c413833f067a288c29d86410cfe33ea318c6310d7d2e1e02585128c63186426c8b030736338c5028c8119fa28344e38a0b12f6312c002811d0d4e298c5698a9f10de116c230846310d6048c2e683270c621ec65b58c9b0f8e3b2445b8b6f172623e43d2870d1e421ec439a46318b820e6c56a8a650f8a20b43188b6f180a1d6c3858c490ea21d3c12f82610b2a2a245c38f2d067e072406c4c0581b60d5c1158f268c6320b42e08a650e2618c4413833f067a27e429d8c051eb6191a26cc6a710de116c00184d91f4123260e4864689b3000c09186a711921362327c39b10de116c23084631d5a28145068c771902271c7a78f930c9e1b3c4ae8fe783c6355645b88f889b321bc22d84d9073611842318ead140a280c5068c7719021d244e38c011e9e3a4c7c98d55116e23e40f18f478da615343674d5590d6160464481e311ea234c06148c9873621bc22d846119c600145028a0b141a32044c3897b138e300467e8e9309b23f9c4648f471d922e4c32786cd0a86189431483d71aaa08b46e84f4790d63d1c7f4c04b1d153f9e33e8ce3141a271c5018749140a32041cd886f08b621ac1938fe70b021f346448605023e0d54203886510fe1e9c59a4fe788b619f42e08ce3141a271c749839b140a320467e8c01141625ec002811d1d922e4c7a386170b4217b426a8f1e8977043c44885b9131212ec2ff4fe58a321e3a478cce3140a261c64083270b6e23c27adc193019604127a7c86f08b6118423183270822280473e83549e8f21fc5954e29845a03b41ab4a01864e38a2091c00302462d945b18a011d6337ec4374a0196962bec5618a53151e0c9c0018a0116aa1acc35a805b000a3ab47588a050caa187449f8b931d922e047a7886c9d6316c457d839b1586294c54783271d5a3d245028c191902261c4c485d30dfa3ac426a8b610f5a1cd41158a091ba21e543c885190f8a18ac1eb886c94032bec1cd8b4b15862a3c30c805b1d5a2814640893f1bf621b46358f1308122802789c32706aa0f9c1f280e1036a3c4a6fdc45b140321fc59848c990fe2cba091c00302461a9c437845b1fca21bc22d8dfb11922802687c7ad10c92326437845b0cc6197c64880e7073221bc230846310d60c9c6718005140a283460c8c81138e30041ab8e93045a3d6c45c808519361f3468788c89bf721bc22d8dfb140138a62088e289bf721bc22d8663192221bc22d846108c60e6c0028ead140a283464089c71802) (ReplayFast.packedGroup 6 0x20cc1cd8327140a32041aa80db1fb612ee3588b5c869f116c230846308b2104420784070aee0e6c363850915a619bc5a3804b1066282c5068c4b12f631f47cc88b7011a23e449381e7062204bc1a78e6887c3116c1f08a2f01462b4c55d8c3b15650f8622d845904a20f8425d8b53157a293459687b71f3621f44338ded063e12ac3768d8c8977116c22c825107a6155c3cf8b39111212ec57681f9076612b416884550d1203fc37d86f51fb605142d381170d8912ee1cd8a63153e0c9c4198a05140632043a4835506a621ac06d822d1fb612ec5ae479f90fa1a1c78a45bf81b63ef22abc45b08b20c9c2bb85bf0aae1424337cb3915da22247da45579d5a0e6c1938a05140632043a4835506a621ac06d822d0976155a318c31f101912ee2db86010bfe12ec2c08ec887c30e6c19384070aee16fc63c83e08b7f0e6c6124577953e2a1c284c87d1f5d137e25587ff0df50f8675684df10d626bc1eb840f08220e6c1938a0519020f842848ec91d66233431885bf0b7a03b47f188908a1315f42db862c87c3116422d840709be142420886c70f3e3b244d3866f07c114265a98ae1165a21f47da43e1881e118422d8463011a249c18884111d662814640840707360c9c2bb855701b60d5c116886b0f8e118423188c10e7e22dc46c8a030e92282c6258a050186218c1f088950b7639ec4c4850b0a121dc43be88c490c7002c2dc8f8a8aef22dc46c893d13e2280c3a4886b0faa15dc5a384f701851e7e43584630b0210441cd832714061d245028c81018617fc46a88d90b7616e44668e291131137e756886b135e0f5c207841114061d2426f85b70bfe18b431385810a8e3aca2bbc87d115634f477944df881e1044203839b08b6118423183270d8e137c76488b711f2079c2bb80db0aae2d4c55e8a4d165a39945a445578aae3f6c5ae887d10c115de5068c7d14061d245028c8106ae04a411684ba89bf280c3a48a0b12f621ac3e685770afa16047f486050bfe043c2d685b909be2d4c5a48b4f10fa19dc3d3886289bf28146408a0b07361b1c7ca84df06ae036c2f785578d0e19cc5ae44df845a225444689e7116a25943cf84df0aad3e565028c810c9619bc4da888d045a3e541ab4bb181ce338c5d883549f030d647c083eaa0072f7c428420b841608c2800c5af1ad618027ffcfc10d663aca7fec1b505d62e027fcc9411ff13fee4438e96935304b447389a89ff30f943ba886c9edf28146198da5082621442aa8c810736280423184611d661acc7b78fba9fef196c32e8eb29feb28544af862492e320cc2d789709b37192c6cd4ff38b6e0e6c4198a05140630cc3a48da50bfe21ac0c5865b09ee3dce2798f729fe3307c4b04fef83f21bd27f6c39519a13fae2d78af69fb7170433985ee9faf101c6e84d3d9fae34f45ac4fd79f42218433b8a509fab1f1c4364fd18d1a21827e7c887115d0f8623183e09f93039c6334fbf95c23ed60fc83b309513ec626d850c91573ec405780b311561bea7d8c0af01661be27d7c68710c13eb601f803b0c053eae2a58eb29f4b09dc13982e106213e865e98f9b888e27fa7cccc590afe14527c9c39b07262cda128c003009e2c3c12886a7110a3be27c4c4f71f0f1d0440985fe9f0b20a43b088469f0727146e38edd1161362e45389971b163cc2128cf411096013c587800311161a9c12842ef85ca0bbc13a425190de2c3c35382509d8f0b0c428425188c2118c23b8b15155629dc5568a3b147a2c3c5778b0900a620c45028a0d18ee30cc4e38dc71fba21ac76e86610f8a2c2c7c18ad904a20ecc15a841510a21e643ce8b130e1a1e4450487311bfa1d6c07f81f31d8d3e0e4188a0d138e31dc6e38a0518663b744358a0b12f6312c2318fe91f0d3dfe13a827305760c427b9c46108c624f475989f1082a1f547b8c79d10a13db63ae87309e83013c7a08b169ecb1c0c12487429ebb3d6c2f94f4180063d3c6348f409e9f013c7b14f4190fe2c1a71bc70d1c6e3d027a2c3570bb63cee1158f3a9e831c3439a87310fda39d65bc84e89b5316c42e94d55829a0faa5eac4ef17a930160ef818b0d9d2ff606d85f28e7b0b8c13a44ed8b8219f42f7404f864e000c02784ed151e294c5618afb10ee2d9420988851662116c1c98bfd169621bc635886d1b52301439e8a1b142a28844978bf911523c341f38487036a35540f2473d88b6294c561886d0726104c5478da510a2195c3cc8e75179e08ac3b3873c97fb0e4c22d85cd17fa31a2602c413064e0e64745892b126a2fe451083e71b4a06d432b8f828427084c7d84bfd97fa1864738496f925e0d52384c8b91242104c193896e89db2534276804f0006116c4428af289db13b402780030e1230144a64f3596fa3692602c413064e118c230845b110a2cb45218ab314fe19846d28a1b143e265c49789c7180a3a2e1cc8cd09bf72df41aa496f979e25bc745470989da013c6fd86a70e113c6e2e08e708e131c24437845b15ba244e415860d0776244a384c86f064e0e647da841308c6118422d8a43156629fc3848b2f0ca23c6c6d247098c3221ac22d8a7f1566290c19383991f6a104c59587091436287c49788a7138e0d547678edd01ba3acc7cb858117ab16e42ff47098096116c53f8ab314860e645ea892f0e112f566d286650096118423183991f322f544bc8fc89e4f)) (q (ReplayFast.packedGroup 6 0x21442aa879912561d245678a9b14be11641938b9b16d23c6462180e31f823b2c2db88fe9737369402583991d0a325a3bfc04b159e2a6c52f839908260c9c67e8bcf1d9e0d54115822d01b603746128da5143628544bc8b9b15a2298465986890efd3096193841306aa036c5e7822d04563b3c5678a9b14be192c4318851143628544bc877f17373c645b484f717351dfe5fc8acf15362b445308a5f111211643d28cb316da07dc25581a50ffe053437b83eb0d3e21ac3e6877f1d9223fc2dc889090c73b3c5678a9b14be1e642aa8f1910c525ae1cc841308c2118c1938ead000a28145058c33190225ec6d288511e4233f45e783550f321554115822d01ba3c644f3804b12d621ac7cc8c250b5a17043374c25864e104c7568a0519020d5406d8c331b4a21442aa864b1e42282c4bd80050be63e7c26a8eb3007e144a4b5c04b1fd23bb43e387a113d225ac4c785a51c69279e55b8a8316823acc7ff8c9a888f0d3c209845b04a21b1c2238f93156629fc59b8a43106e28146198c811b4a21445e78ecf14023eec7fb879904563dbc64d89e689bf3dbc7f9444784a222241a78459088e3efc61285fb1d0620dc5028c331902369432584de9d073ed457545fb87220e6c25481f915d5137e19384131e4211642fd84df11122f3c1aa822b01b63f6c2f788210e62366c0fc84ab100a1bea6cdcaeb14de2a8c57186b11fe530967da8ade8bf700c401a85f4888f0d3c1cc8447006200d45308a4d1b3617d2223c399088e24d450785fb106a2d422fdc25111120d3c2238935141e0e642fd8e8318493b2e2aa88b91ffe27a443587710f413a0e0258413126a28844288da5141e24cc63e892b0e920e643638fb31d5a2a6c5678e830eb6239464b8b691d0b2f747fb4e83926a283c7568399126631f47d9892b064e23fc37e87990c961d2422d84630d8e1cc439784e5191e036c06e8fdb0bde2d6c40e85c50d6227cc2ff8203042e13ac3aa88ae991f24d45078ead159e0e644998c7d1f66012c2aa8c67030e079c47b88e51725310e025893318fa0e64633812b03a6043425589fd063e09122fdc34f126a28846d2864b0b5a17bc2f684d501b60d3c49a8a211b4a192c507893318fa24c44bd839904a23094025839918ce04ac0e985fb18861bea612c8331689111e1288399069e104c22c83270d8e38ac5e78f211d9e0d54115822d01b603743118fdb088e137c78c866f8732104c3378a151406369442888330aaa2a6c567886396d23dd4759466f864e1d2447f866f0096218c457c6b10bfe00fc27b84ef09e62b1c28d486387322d6c55f8cd7192d19be59e8ab715062d043808bdd0a35137e44488ab19661a2426f462387322d4455d8a871676012c41a8a0514163dbc619897b10d6369464b8fe91fed111e2d688891156104c1938fdb0bde192c34486851b4a32cc03c8a1b142a0c7c63b8bf909560b6c376828d101a0fac3e2883310d6188c5ad434f88b609441a78883088e3b2a2a2c609115d111e22d83270cde101c22385450c1e218c56e80e71d1616bc495893311fe307c37e85d709aa1edc3b3872e90c7220c76244478cde220c22d88630a8a182455e8a4d165a39941ed8e85088d19be44185768a8b220c664444796921d845a786b11b5e2d321a7c45b064e09441a7866f080e111c54f8ad314c62ce45b8839b1d5a28145018c810e920d4c1aa822d01b615145a98bb101c22bb40fc83b300a62d1c0a085af021a3cc430186b709de146a2a2cead141625ec6258a05190200141cd860b191e2bb2223c45b0a8a2cdc2238ad114c227fa528c4e7174515161cd8327080e3ab45028c8106aa309407080e706a608ac501874908b61edc78c8545156629fc5998b2b0b5e13dc7ba8e830c0515163db839b064e101c7568a0519020d54070805b06a608b45ff8c19000a21f42308463088a21743258677035237b45148a2f14a2151435981dc9de7144c5414e29815602947ce4c2588b6218c6124d3d8d6621aa431c6870d1619dc0d48a4d184e2cb2337c45b08b2218c5b8866f07363ab40028a0514163204625897b191f33f45318ad3153e116c2308463168e012c5cd84f709e62304046873f124e0c4473d4b9b8a2a144c62c8faa882313545fe434f88b609441a7841114c22b445b88b3710fa218c613868b0b521ef45cd4a358d6236ba208c45b08b20c9c1e9839b0822101c5d88a3515aa2ce4576888914eb07e41d984ad05a211540cf8a7494cb16a437d4a3590fa22ac193839b080e2ec422d83d30f6e30943458677034628d4597844d0b620b2c16a8833140a29944c48b350dfa3c943ca87910b26130c6474a35984e00bc0188a35195307e41d9814a984b1edc68e4b9b8de21bec34f849f1b1910461cd845b08b20c9c2088bb110c619ba532cc8113120d4c37f822b13cf3c6459944118736116c22c8411081e218c3378ead140a283460c8c8118fa339c325845908b619bc073832706ae08b41158b3911122b5453284df1e322dac4f3886b0d3e1bd40e98f5493cf298c5698a9f064e1f1c3e88b6f1d663b243868f5717363d1226fc889196607dc26f48c5940a3ab2431c87d0aef1edc42f4557863e12aa284c5b10c4d0d3e22d834f14c22b445b88b5118762cda1f0c0c902090d3e22d825107c21a7c1a78b53157a29345968ca913fd0d3e1cd834f0f3e) (ReplayFast.packedGroup 6 0x5400980111ee627cc412803500620ccc4e7800f004617cc325800313f220c45028c331b4a3e2a001c013002a004419989cf001e008c30e89fb1ee627cc01a8031104a17cc3258f990d0e29544188a0d138e21bc367845903a612b425483210866000c520461d802a004c0088f8b002a004c0088f7313e600d401888250be6192c1cb840908b620d45028c3310a621bc7cc89f8801f005400980111ee627cc30e8333139e003c1cd8a39005f1da4017400f95221da40098011002a3e745028c33104600d4019800f080e1cd43cc87b710a227e2007c0130022005419989cf0c3a3e7454889c91f3e283463e84af03a6003c4e680e71e7d003e30e80130022005419989cf1522003c7cfc823006a00cc3fd87349523208c5484f9586f60502007c4af03f2003c7c5402f805e00cc7ca4f9d802a004c0088f73106227ca30ec0150026004419989cf148a1874203841d0aee27e27cdc1cf0392100230ec0150026004419989cf148a0cec52081dd88b6005400980111ee627cc1cb8325145e28a40128835140a283c60c8c81127e22a41aa83531e1a0f941f3886d10de31ac24280e1040e0aec17581b51e2618740ee4f99904a00d40188015002600442f9867d0d0e26dc3518a549f2b0c841454f8d8776211a7c5c33b137d3dce411803500661d9c3994f6f8296051c0df81fe9eab1e9c3c74f4583c2339c791ccbf0d9d3c861998a3c9e17207c411836f107e1d5276ac74502223b8a765c8ff14293b162c886468387070c0ff4e8582020d9a741c6031b3736b43a24ca989ee012c3a2827d84fa145264bc4f909f62e0a647c449089601e25e5c85f10ba11242258bca849f217c42e87310346093a10ac5b10429315e2d780e70d36175a612c3ff059610125e4c2e7041a0a525cdcd7908060bf471d4aa184821cc253ac42103b6122a4f3c81506a525ae5628019002e27d2472c7131e15230e1d78386915f00fc5c9862290c7104c32b870986aa30742ea466f877e2fb2311c57f0bf706ec5c044ef8b7213bc30145d181ba146e19583548a1f221476244478bde17c40d18c56871b39ac5e4434f8e521cac2b6405b90462a82002c34f04a2111c2fd83d31096113c4448459064e00145308ad100b62bac30581f90766014c5a884ad05a20c6422a81a3033e05040868117022a0e3450a8da50cae2d6c26f85a70d762fba26fc0190036010a1c6cb510b5e2d14444874911fe180430186fd0d3e13ac27b8bef16d220143fa8d6280b72b3c52f841308b6118c19386c70732016c0738e8b125624cc49a8bf918fa28846d288510cae19a43358b450096319c09581e711ea23dc4748b931f960e3202dc399159e2a6c52f841308c2118c19386c716a22d14025805b143628544978979114e2fe45e78ecf06aa33f411680db01ba19bc5ad85c10ce617cc26a84df0a1e31647648eb31e4622442a185b90e0a230a26fc4ef09e6146a02dc04b07322b3c54d8a5f0826116c2308463064e3694428855500b624ac4998bf90e9231f426f8c67025a038c06e85d10b6e19bc35888ff0bfe1c0c7b9886a8ba315543368fc1136a0ae44748fcb07d5137e0c381e711ea23dc45e89a70d6e13cc712866c80b7104c4288da507322f3c67e822b10c500162e8805b1d5a2814640839b18663694500832708260d547908851000a1b1c311860b15762a1c59d84df1f75188e7568a051866369420988510aaa32041cd8a01064e0d5479080050d8e29bc5518adf1ffe30922e8c413064e0e6c3638bb10ba117ee12883d3069e212c223844f111222ac22c85fb0c4629d45754623869e016c1cd85fb04a20f4c1a7884b088e113c444845900a61c2466b86228e13113c57083b303f212b40a582d10e11188e1cd83d31096113c5eb86228e13067c22a46239b4a104c42885550f320e6c19386c71e422f3c7678355140208ac06d8f191fb6279c6548d9a8bf709441e9834f1096111c22788890826116c2308463064e1b1c1cc85fb1762039c7458a9b159e24ac49989350e9231f45108da50c9619ac5a28c6703a6079c37a88f50d3e22f42798e7c8bf709441a784470732104c19385fb16a22d143118a1b142a24bc4538bcf06aa08b406d80dd0e111dfe3598c9a8e133f6c5ad8a5f0cdf16dc35888ff115e21ac2ff86fd0eb63b52311cacf1536297c363862312561d2420988510f32369432583d3109604745a2804b159e2a6c52f839908b21b1c3378b6911ca2e6a337c44f11123c6416a824508aa00744fe819b14fa1bd2311cda5082621442aa879907320c9c67e8bcf1d9e0d54458822b045a3f0406e888d1e3218642de866e8bf709441a786c70ba325ac3114447888e116c22c82510bf6174459b88891d0517461a7805b8736104c2308463064e20dc5028a0b000a016c6198c81127e25ec6d288511e420d5432b86690b9e17444c48e291f1a1c243bc83ea8bf7111c1a7841308b6118c19382510d8e0e645d880e71d1624d45108da510a2323c5a24447869e0944223845b0d8e17ec59b8b2d0c1625ac56e45fb8826116419386c711121dfc7df85fb1d06182c756800514de28cc5518adf140a3dbc6198c811b4a21441aa8a01184b3fcc7dd477f8d8e1dfc5a8862394960014311477f8732222420986c712d62d14025877f126a288442888e51849310e3eb8750984b24d45108da50826))))) (q (q (q (ReplayFast.packedGroup 6 0x27725e2c003178901e600180788f67000c3d94ccd8346065c200417b8f6e05ea1aec55b0a7905ee0018095013240e40bd886506ba1b0c6664f3f8746078463a4ccd904a190c5da8543832a05ca1aec003135a30ec4fd8f3f13ea30bc4db417b800640e44fa89ad187627ec04b8099006e2554050864b1bde19f415a89b72076333443b89f30d460d744e785b717e228145068987138e189c312886f12ba1b3436781b30a8611740bd8b94a077000c4d68def207227d461d89fb0876243c4df435d80060cd441187b706ba37bc33e868f0d221124121853d178a33344018a8505660b6a1aec003104a2194647835d09ce17ca81cc6871a3940de16482aaa06b1ac44355033833212aa2fdc19d03f915de43f84430aed15d62ba85faa0630e441c2502f98e60e127d0c0031f4121ce35c845f10e540b620e8856835f044435c86008253044430081af02513e864408fa0a0570ec42338e60a0530ec41c250279146175a812c76d1091151644385449e6b3cd45e750238d6231a2810c41f10a1407e3f486f6a03b1d8c652501b864637d280ac4f7202316dc35085fe9fef16dc3588cdc9f3f1a9c6b74f298d6a21ba77bc42501c60d6a691c26306063fda63cc4a910061292609cd2310a501c62db807094c311647ea4a5d8612121252cc10d042129362d38806949331642d24a45915a013251ec661190e205c672488f88be2e52038c6b10c0101be63c895a806b1a8c36740338b6e1a8430040318cc23562012c5af0c05005632085990f1d004e0d681af10dd000e01a8033004a298400187b71bad0046180826280070044009801513f200945308031139e000c038806f006a00cc2878dd70ece291422b87990f4a1ccc6418b8914ba1bf44e58a1d0f8e278469d878310da223c4df4031800600c40198a2f875e0da2514c8510d8330cc4ac4025804a296401980350eb6320a228c3b303f21292017c1c5023500962288a45002a004c008802f13921b040018035006200cc01287350f321edc4fc8833140a30cc4288b89080e0dac51e40258e1a297441086fd08a2291400a8013002200bc4e486c1000628bc514803500620094019883b140a282c6198bad149228f41b584070f8e21b44358c131a76117c22e857f137e22f480a89f91c92214c3ce879b0c9622c42f9866b1499292600a8013002200bc4e486c11076282c5d68a050e1a297437e8451148a00540098011005e27245178a29004a1f1c436886b18262a6422f85f70afe13e4771832b1311114600a8013002200bc4e486c11066282c5d68f9f08a21bf4808874088a300540098011005e27243608ef7139e20cc5058bad1f3e3d9450289df186600d401987351e521e643db8a5d13f2292437f884f1c92104c3a087430f02108c21284f109ea151c2284f9fa0363ca47cf501b8e1a3e7e3e38a5c9def000c018803307520da2360c00307220e6c360402f802a004c0088ef7005e27ea41cc8390c0500be1d8802e9def004c00880151f3e273c1cb8ef69f3f000c018803307560da277bc0150022004c001803100663bdc203836b139e10744fc87b71f3d4066176886c9def40643cc8f9e92330bb480d445193be28bc5148025116a22c448c845117921e14291889506563bda102c20f040a0d4a80dc2e109093f863868fe0a033005400980111f3e1edc72489f8a02f15cc2d24f29806a00cc7945015800600c4019901388720daa808c4f713c9403e32b8852a01b16c432b85d4a017220c5f94e9588323a52804c41906a60aee15d8484818f03840635007880e0ffa802c6611b493ffe3308cd29ffb0a9c2024ff785f61e427f9c41d09092e3e1178b8e9b3f106c6cf4c75906a31d42434fe98d6e13cc2ff4fbf8eca211a643c41d01ce19847df46a58d4a321a34dc0e70d36339a7dfc355125e286c6694fbb8f9a22f2447c28d111d3ed605c81569f5f0bec1564d659aca180a7d5c70d0e653e7e01a80330ed21cda7cec5c10be53e66351886f0c4e11647c5c14d07fd3de67898fc09e4316c47904f738d523de2213c89d1292109a790c0e710c538b6221836a8d831b0451e4dd9885a0ff26e9c4631c5929561ce8bb09483152c2a68d589473187424381870306352230ec18d031235220eec4131c91003e12b846d0709000e30e8a4d000600440098015001e27e443f8a4506660cec4e78a410812077230ec01500260044001800f13f221fc522861d1e41003e0018825006a00c400a8013002228e452a800f0046376437385f2801f3dcc0078a0f1152281449f8c33000628e452a8889148a374c00a801300220c947c58a2f1452009422d840d1a7631347b58c6b07ce0f9424381870cd22e4c7fe4f73800628e452a8889148a0054009801110de3cfe22d8f8a801f000c51c8a55111229140078dd3802a004c0088f7313e60e5c7904a39802a004c0088f7313e620c451c8a051866214c19d8a4108263c82548c2a70f2128e641280150026004432586611ba6008a001c003104a208c01a80331472374c5268735002a004c0088f7313e60e4441a8a0b175a28141928823145e28a401a802500661ccc3d287690eb629744e489cb15321bfc3e38741049609244c4886d10d63d5c3114a398c96000c1c8800f140a30cc4118035002a004c00880330e6a1e643db884f13f1003e00a801300223dcc41a89f28007) (q (ReplayFast.packedGroup 6 0x43041d08aa9009a430c56490c58ec62f32861c4f71062282c4bd8a490a29430620f88351c92283c15f88a9091542fe33484db0ba542ee85585cd19c202cc05780ad011e024c2ee860f0de642ec1e3814b01e620ac85f845908b62ac419983870d8a209c31d85c7080a087c4d64df788be37da85fc0af2156183c2ee80b3217b242c37950bb877602bc0568069029605240648108a15742ac45585cd016602c405790bb0dee1a7c43587c5101e1d9c30a50bb8b9a42ac45585dd0c2942e622c889aa16f171c41350b581ce0d6a859c3b11bfd3dde2c18f7698071d246014ba58b922e92858ca690146117422f8b80a15f08ec1b550ab8b9a220c85550ad94d2028c7ba8b81193f117464f50ab95a2185427650a999a60f6480650a7988e2032849c53b212541ee83d8a04a14b103442850a3820e0daa850c41f0909425643e9094a13f14ec32050958f6e42525bbc75f16ed42762628826a1330e6462b5095a12a21726e2c6f7011e024c3624d61959a0244047806b140a277c4368d3b08b235845588dc502e20ff414682ad0f06088437f8ac9105a426284dc9ad0a02350284cc9fd070e04ec08d509791ea079284ac6770351424e15489ac99770da40648de497630e745d880e7197542460eb86ce996321fc658508f857e121267cc67d035133866708ad10e162b243868acd0dfa20c45058bad19f22ae2846c1710805422e60c8b9e981b303441a5089815e02b41c89087822a0502085c13f0215421632d884e9c7b320461984251c7a0d6a841c82310360ec41c4508189da2b42697c6250ee621aa670c70d0e1602cc058809101261d9c6708ac5110634ba83dcc3320f3195c4274ce180da024c386870f0a7e2b343858ac90bba1f1c6704fe38b5e36da670cce110d5369e62f8e8e9ac71b042434ce1904233826a7c1710c8d351e34f874919b92f3605880ad04b20edc14444ed979a2b243ad84ec8bfb0ca47f144ed979a2b243858bcd159242040868d47106a280c3a484ed20f621ac3e285fd157a16bc70985fe8bfb17f4683c5c31f2117f604985011ac513b62768ad5179a2b24840810d1a8e20d45028c33016602c4325884f0f3217f46ae886a8bfb13b456a8bcd159242040868d47106a280c5028c330c96213c3cc81a90e921a9c2fe8ac50ce62af483c84d50e5d13b63db8bcd159242040868d47106a282c6258a0519023064048808f01261cbc39884d50456420c73b8da7157a139428084ed01b617ac6a744ed8122023c04984ed1d1e06a435885ef10d620746834da7815e02b42d785d701b6039c6d350838e6208ac39784d5021a351c55c80af015a01b4550823b1552420c55e84e90b5e175c26080db02862a940258273105a091c3aa508389ca26b42e280fb0bde13b40d44d47815e02b46a35081a1062af48408bcd106216bc5648091011e024c5028a03183230cc3a4860100e2084483d8e8f158a192c33b85d30e162b544d1c4d51345420e84080b30162420c32581a90ce619f45628ad50d4e20c4502886b18661f1442787991015420e8408bcd159241ec83f860509d621ac3e2882d0e161d3a3abc81b0ead42065e6875b159141fe4b18a0d106141f64168826a0f702cc057869f0d4e1bcc56250798b5e2f3456480b3015e02b42ff86030d3e1a9c0868ac50de6192c2e98c19140a20d46a3c3910292351c5524bcd979a36c64188a0b14062eb455c8d678e9229a405980b1014628b427b8cdd0c0a3e1c40985bb0b721f143e387d110de1d1456681b70f4a3b8c6d8880a979b20c45018bcd0d4e2b14047809101261ac474780af0d3e02cc3798673157a16bc33b8ad50c961adc35c8a69014628b44188c8d140a30646198d670baa213c42981890aa60b145c98b8120331f4c80c8746a0ef06dc4605075820217ba839c90d049941c63d784e30f1e165c269506f88ce41b40c98b8ca0db0ea41b3506b86422022834c82b20cf1db41dc8842a0cb10e419a83fc80230e2c0088388a0c7007c083506185521e5282cc36906ca067c82c505f866a0d9482ec435086e01e282dc3370e220da41b287310e66067c2b4905985b201e282bc81f07fe10140d182cb00f13b565e687491f0e17fc30287d1102616e42dd8ed49f0f2f343a48f86a0ab1c4439a4ef58ad6068c03c45bd8b7a3bd2829d04f0d1a37b465390518876217a73cc62d0c4a06cc0c08e78a09f218442e843d194d1ece3d9844b10c1252e209842308ca252c458459f9dba1b34367859f030a2e52826c87f06422042825ccd710a641263648c74a08f21b4635801305ca2e02822ca33154622e2821c0fb020605d2762c5c11d8a333a65fc0e9207a32fc6a4504181a629f281fcaa50032006c00b89cca07b077c33186cea077209440e83870716072c08d4bcb8122023c04985ad0b8217fc3508e8e8007000c5e5438d80060e32647c003191d137e00184de9c83000c720424f8006093a223c003088d3ce60018f389e5b000c7964dfd800637f26eec0031bb939b60018e6c812f000c04b4a8980062a2267dc00319f5025600180948087000c021409980060262022c0030089011e00180469447000c5114def800637ba659c003196537b60018dec9733000c5cc4e438006390a6f2c0031bc9329e0018ca69877000c61d4c6d800631b24ffc00313fd309e0018c269ccb000c73249dd8006) (ReplayFast.packedGroup 6 0x308a5e6cbcd154a024c048808f1a1639dc6718a05186609cc4288dc51712101c5588ced15692f365e682731d7e08dc4d680f521123c745e682731d7e08dc4d680f5015e02b48434ebf84e63afc1c88f1d87922ad466b80930122023c68590dc9d7f09cc05880ad0ed20a2a6a2c10107860da2685c27304822f346858831140a30cc4288407182f0eac1b24bcd8b861394417804d179a17b42f98c1719ab040430b4c1789ca170c5e685f301b617b400f8255159209cc048808f00d2024c73b8105027e2ae427b8831140a282c6198c81175a1da412a8ac904e6338405880ad0e660a2411582470e8a20544288dc517120d5c2038ab119de2ad25e6c64b19a909561398093179a42ac2e185c519aa26b4280825515a12f36139875f0122023c0498d451d7e39dc60b8ab11b8a354c5e68a1b15a22a9463b8ce29d7f342c272885a9a8b09cc60b8ab11a8a3afa67fc24119fd371620988509a8b09cc3af80b1015a35141398e4903ba101c2068aad156a09041de8364982f0134139875f1b8a305c56884ed179a185a60bc0930bba305c2f984e5135a140412a4c1780d2305c30685e910b6041260bc8290ebe01a47c28c17079e041275fcd5315a1371600f804d158a023c04986c30a021a9c2088cd51d7e2b426d8c60d079e3c72208c04d158a024404780930c9619448608e8e84e709cc56884111592013456286a71b6110461398ad119c210446e28be3067a0ccc272875b1db110468558cd484e72aa42088ac90eba20a4670827309d61d3c6ccc7c5216109ce554841115922ae44898aa5009632bc5668d990a2613544898aa5009a2b142878ab51a5609ca86ecb891ced09ce1cf804d158a0784670875d0e6608ac4148ab9009617740498ebb0ea2140412385c304e617cc48a80db18fa04ba6ccc04d158a1a9c53480a3145a25dc4ba8c330e9234a44a6860505e211640db810d11663662208c4110a1e2ad2208cab912262a942ee804d158a0e7c0f084f7009629a40518a2d0d4e3b544e088dd12ea1b3c09785132156104286dc7671e39436621c8864a1af04042f950d585521e42869c253070d434600e8108a15701345628091011e024c330865121562af2867c48709160b8c18750cd803a085c6f24ced816202bc1d88ceca0ef013456286a70e9229a40518a2d102e0cac194894d10d6300c300889505e241da61ccc391061432e00f81049b0f1a9c2d786611b0e17fa864c2bf058a122a863c5550a9e1b52862c6ad2187117c43750bd816e0d5251ec395147942c60268d29158942ae2e08e8e91870ccc4615095874220ca53ac5c90b8e26b2455c0b1015a0a2c10b828883531e9c42e406d8c2213b2026cab903522b4485588ab212a2b540368ab1081a013455e86c7014628b422d8a74a1271a7c6344d61830e121a0d4c06d156242ac22d80af035202cc0268abd0c1242f253ac4ed0c1631d47248835154a076c5028a0f186622a46268c5f090a155415f8fc09157013455e80af015a0e441d18397154a2ab43058da080db02bc0d480b3009a2af44558ad10c121bcc34f806d10d522ae455909521562b5403681a9009a2af43638a6901460244047809309da182c36f8aa5074620d45028a0d141e30cc63e88a910d621b4439833b0d6e1ac422c845d216222f474789a71246170432090c11ac2424c42985550cda018453a818b030e42e6630830ea127028c51684070842107c1fe8b930f36424c5664d61809a2af40d488ab0dbe43042e08641212a2b5443684590c162a941d18e49080e358484983fca13702cc05887990eb6202a036c04d157a01b456687c519c2024c3e3833b159220b441385c50b86426a036c04d157a1f140368ce10676209c85c882d159142e6455888315a242ac0268abd09da182c55283a3106a280c3a486df00da06a4048808f01263fdc7478641218214ec85c89aca18305c466750b999c20aa45e0c7a50f2101b6049806d0b8217142e1853d178226b2855c8ab11122ad2701c4f71c05382600e81729b8b338483e48ab8352013455e909515aa02cc05880af11561bdc304869f15a2371455a8831140a30cc435886f0f8a116440684ab0f3238226e2d09515aa02cc05781a90dee37140268abd0b821864455860915a22ae43058aa50d3e1b1c67080b1014628b41d18835140a282c619897b10d621bc3e2845b101a2ac43cc833b109e2144210841f1f82209c2a68551105a143427b8ac89b8b02cc0578dc50353013455e8673035101362d790b90c960132840c6b910de37260db8600809b425456a804d156a42ac840860f15a22ae44188a030e92173405980b1015e22245f7869f10de337422c8ac9095612b46e484070722392285cd0ab2102183c568804d156a425456a8889106202cc05880af140a30cc42788530f32101c40690b90955361e6c389a0a103013455a88ab110e420285dc5af1919013684a8ad5157216bc8608a05186642b460c90bf009942b621088ad8cd6214a026d0c1141e22a485585af212a2b5485d8ad11406300c6fb811d0d8e29a40518a2d009a22b444e8b93117a23e485890ad03ca21b456482e509120e848628aa8a18342ec6a148ad883e29a40518a05140630cc6018851117a1e7422e8acd10da32bc3e98ac8809b42ac55c90bb15a237dc84a8ad5023a1b1c0518a2d115a23d44c588b103ca))) (q (q (ReplayFast.packedGroup 6 0x34b600f811a95ab071456a4d198eb61d42688c31f095d33fe0268809100e0c7c2d48ded184e219a67cc1cb01b115662c3855899df09445824ce1858e0c8a656c2571959336e6c586ce995f0a343c14c9784c21d4264ac7c71625321e16a83fc97d71ae443781b70c0d2f8e4af886f10d61894178857d12fd2f362ae853e97973b2c4274b7380e61a7256ac0d102e5137e026801709bd2b467118b4b0cae2d52566c1e11e463392564c257070d2b160cf8456957b0ee4202821f04c52ae602680190036005c4fc4ab583962eea552c30301470134051494b883a252a002c3450009218e2d88862809f0d1402747578e322a923a9c04d032601e234bc7570ea51a4e34980750d2d252e212894a800b09940024ab1807e325a431c32710c52ab63d28e36955300f47714aa58a5241c253ac3271e4129a60538fe694b3295c7764a5187263a52516c7b914a128462cc8b72935b170c6d54623807e188a12ec71704b9265638d9060801f0ec400742138572084a473c2fb1ea113b610c903684ab013400c80170036272a082c04d0032005c00d89fa805f034401740b3809a005c00d8019144502c6580825916d102be0268c9481470064796409384222d4a048c2450e69023e473899c80db08ac26a8736809b013455c4069803a08ec6f2404d809a2b4405180b101661d9c6cc880a809b01344178068809b01345628105156a2654051808f00da219421c890f156101b6568804d19f201b2047c99515a2041455a8091011e024c73b8397015e028c67087310456041455a899515a20e5c4188a030e922814640804d158a028c12a86a709da2f5483b86110bca35341a945dd8682209a082c0a3020a02cc0588767110a2042082c5dd155a01a443f8bea80d301345628ad5020a2b3469480690f8a1f1c84d8ac8820b2b446578104918f214c36782c51157004c2cf45dd868a17740518ad5009a02cc0588091012621fc40688110ed21d6c7a087e5156210cc5e948579832356241cc35306b60cac07645dd8bba36645688aa9073601a43cc80b30162202c057c75b015e2b222eec04d158a01a43cc80b301621da469645758f3a1e6c5ca441180960e7c13b425599c20954051872e84e728241fe425584aa1d9c56842558eb604160268ac5159220c45058a03175a1a9c6b340af809a2b14353883b1416280c5d68d66815b007408240a38f321edc0348ad480d7007c0b94069809a01a4568825500d901a628780ad1156286c63b8d9d115628844548a1f138e28544af8a1b132e02b40268ac5156a10441a2827304aa2af4330884b19c20244047806b00d2024c41580a304760ebc2d785d501b60d9c22983d3104e29d474786a1207a1b3c28481e103b202e40758e9b02ad028e67f8aa9156a2af40268ac519c229a40518a2d015e101c41385ad0bba0da41e38aa503c228442ea85d30daa1b3c243830b061a03942a58b930ae917762d68bab157902be1d78364815b0134562841104aa2af4330884f143631dc6a18a1b114e265c1c88ab5009a2b1405780ad19fe2aa41cf8aa51a92036c2ee441184aa2af40268ac50cc202bc0568091011e024c73b84110722215c4638ab5072640b41ca8aa914362a946a98997114e16bc6a48ac91572036c27b8838918f143c42bc0930122023c73b8ad117be0e5c55a804d158a095455e86611b4a215c558840719dd22ae12a8abd009a3462208c41104aa2af40268ac50cc2336a208c255157a01345628661118e104456880930122023c73b8255157a01345628661114e339c6a48aa501b62af40268ac5015e02b41dd85dd94b20502208c255157a0134562837d8cc22dfa139c41101260244047827315a20ccc73b837d154a0954425806b00d20f4c22a81dd012602440478e77016202bc056806907220e5c55a833f094a04247ca437d9b0a095455e804d158a19841ce8b7e84e70cfc1998273009a2b1412a8abd0cc23384048808f012639dc6ba837d154a039c3b3873309aa3bfc1398aa906fa2a9412a8abd012602440478e77064a1774745437d812602440478e7704aa2af40268ac50cc2212c4558ab5205a286c4cb892f06f922ae0348109016202bc056806b079a05041bd833b08aa12921bec25500d204241398aa9157a024c048808f1cee01345628661109629a405880af015a028c0358069145a2f8c1dd833b0962050455884550b5e35241bd8ab908263df407484a5217e3e5c1c98ab484e7095455e804d158a198403480b1015e02b4048808f01261dac67f8e7702120df455a83cb05160a24115884f143624bc139832501ce0d642eec41308230cec558437d812602440478cff1cee1dac1928255157a0134562841d1712286c497837d07220f3c6438aa486fb0c9405880af015a0a2c144822b06b2039c139caa506fa050212ac04d158a2f345688ab904e6024c048808f19fe39dc3b585dd04aa2b2475f84f7179617cc2728d110d4e0ee45f188ab135a20ac78e810d0c0a10444d04bcb809a2b140498091011e33fc73b876b2156170c2e28bcb135a26844558c330796362275fcbcd15a209cc75f90878ed636c275fc0930122023c1398bcd15a233fc73b8069020a007c5f18ebe9e3b01345628c7307111046619884f1b8a10445584cff8ed602c40568cfe9d7f2f345688ce100d20d1408285c51a1720ac4134ced8d3e) (ReplayFast.packedGroup 6 0xc048cac2a30451455e3a69156a3270c1417e8790a32322244065157804213a4388872b00ea156c8ab918f839e071c3225157803a0064057817305fa191c4128228a2a3064c0b9474d813a1d3404f833d22a2170400e87110e56463c2c885990f1e455a8c7c5c11cb2170404e809f0e220cf400e91579d8a05cc03982af22ad46361288b28a2fb09445918fd5164925f6193897ca2a300848a8917ca04f409c418518b828e05240cc8108a3131bfc3a15187969e1bfc5a65185a1d2460e1d48364a30316bc58e517f82e601d4274517d813a1d34010801d08b213a403a8173121619128bdc865092221723a6c3410e9a3b142e083f90e221cac8ab517999da19028bbc4f7182945d61df8e84a2e725345b1517196de3f545b5516f96da3f545b44e899d122db23a6cced0e9945b6739883a8e9b116444d874ca2d720c45b4516996da36bc5b45163a2c62daa8b3c32322cb222c406516395262d7c5b48b4d16223a568778e94a2c30f141b2515f8d4e2d928aec6a716bd456e54c874722b313dc5a1515784520e0441351559b5e2daa8a9c6611919454629584e8a29f1a9c5b1425384a608a28a6c64507e221923a6c72b0e220d0401084e90ab61584322859b07f2140c3a68228a2972e244278b2d0cc22cc28a4c43d00f1451e2b084e8a28b09547ea89eca28715347e04ce380ea006c00b8041033a065c0d081a319c628146199143228a40dc4df4ce389be207c41a839106ce050467151458c96005c00d80a309be450c6268da5070a27ec1d489cea287068c0d0864b002e006c40f837306ce39dc6d28cd3137e119c4fd4ce3a07e338c73b514180f214cc67d513f83960714202513d96d6195c5ab509f80ea01dc22a4fd18b8e427a4ffc8811fa227fa89dc1b9025944e612587cb8f961d0a532c88914c944de23684aca26b0c843b18288a267277422286830cee26c4233816f094e12ac1d981fca26311243df885ea0270cd4809512f8b823b146ea86468b7f16fc2f9512d901a201c17982c70ed20c8a879c07921d243ca895c7691dfd44a64118368a24f08dc5e151258e161d7c3a84e9d82a23a72891c11507a105ee19f833d02f54486022838ea23f0cf404a511d87660e1288dc6df0db617b288cc1170709218e0738b1910c62ce288bc41d090d44561db80530285444e552875496ef1c2c5bb511188ce0ffa887c2f71019443628c86249ed3076c7b4510b88de02bc19983a908da137c1c547e38fc61f8426f42d3901e201c1698322a213240c45a50178a7636aa657ccaf07f9145e28990170a2d441e03c910589ce17b263fc3a5009620ec63f812aa2070e940258be4a203162428050ff8c1636b42f750fd84760da287dcc37189943e602981488ddf014c0a381410dde18426a9c6bd1aa53eee2d78d72844f1e4c3c7822705553ec63e78fba948329047d850f78766318a87ac76320993a463e38e909acb16bc6b28830a1e703f41b350f184b220b41c550ef8d4e1984877885321e220d450689c71b1e2532878c479129943be33086a71436287c63b89c7106a253423f86cea1db195c31550eb90061fdc16d50e9888210fc03c50e5a1ca190a873c5c1199e439632081690a6601e27efc41d12b6286c7f984871712334c15f9047030e3f7a871c5c70b92272a870cc8b06a538fe21d8e3ea1bf0eac199902ca1bb2ba41d18b34a18340ec1298044a1630b2c15750ab98221e4284dc86110ba1ef4647508f89ce422611d8734a0c328146198413064e3f4c6d242a5854a00626efc459185d2f5e5eb8cf696f71bfc5bd45e38bc611242258dde8bc720941b590610bc6329c432507790021bd2838c47100314186412810306d5417e218842f00f1417647c81e48bc3208439a84e70bc2219482dc43d20b310ec03c4ddf904201e46538ddea0af21f480f50538ea23b043aa504f88ce0e1a4bfc86d18d625fa160c2c5211d0aee16082ba9deb1f643ed8016809b013477a5037809a415a816c04d20b14096026905ea03f01348294fe7809a413a7dfc04d20b53e860268fa080070134001438d809a0e32647c04d191d39060268e40849f01341274447809a111a79cc04d1e7137f60268dfc9bbb01346ee4e6d809a39b267dc04d19f500660268018802f013400b401b809a006a6f7c04d1bdd32ce0268cb29be701346f94ded809a37b25ccc04d1731390e0268e42994f01346534c3b809a30ea636c04d18d927fe02689fe984f01346134e65809a39924eec04d13b92f160268bc480a301340284bbb809a2eea03cc04d00f13ee616284269f6f16bc5bd4f95809a19fc33d80789ea304040cd819d1d0a20942f74ee3875a04047714f41872a1742796c70f0e2227ca790c04d00363eda78ec89117260ca45284eff809a090455087330ad24162776c04d20b93b8e0268e8506d20e3475fc2d50346114a74dc2d905ae0db274ac831141a271c5028c330d4e16bc3308d291c661b3c6bd895d10de004c1788a689c8f1f9c80f4e37809a006c7dc4ab5809a20b41c58755156a1d42711c1cf1c8d36b602686850d1201e26d5c7950f1e0bfc1554d9d809a006400b801b137d366617e82aa8f6701343d9885c9b1720a47df4d89879622148124d859b5a18126bac58f099214f26b3c0210a6e0ab26a9c04d0a6601e433c81630c85353641487650ea1350e1a18341139d)) (q (ReplayFast.packedGroup 6 0x1152912ca011f81488e5968b3900622cc2910cb5f0bf22cfa90cc825103a0e3c051921900890a5e1f583e705d20a5a90fc41d1631487627b921b9f0e280a45fc195117d4866412881d04b60e3a90bcb4d19ba2cea819c19f206548560398167012e0aaa909c0e7204d288e7498ac284bb470c6c8920d003102ce059825d144503260648042a42319845af520fa41a14cc9028791053647fa906c78f05fe1e52905cb53162e314c576511f867e447a904c5931ba9481e20983eaa40b1c6c15287909e67058c0b68f3300f1480e0e2816d071e087c04a5123871e0e1c8918042a40334a459851ff80f20aac07c8096a3fb19040e486469e673ccc04a51fb964645748fccc69166547de5b0918f129947d61c483870086096c26f41c9839245428f6c7df063246428f4cafd1646001458851d59652116c59c51af8f8e34ea8c9cb27166e116c8b7518f964a116c59a4e57802e05ca2f2c3c106cd0fe635d859a81ab1d9c06a43018676342a06ac5e50602171c8c98e570e5603541fc86830cee1394263801f08b213543b4875b1cca014c0ff918f0c2204248d791eca21f0bf417b82da87f31cac18085e50b8e464c72b84c1098603542b391d50cf201e48f485c70c920fe41f882db100a443a8eac0d50ace0c042f284c30b8e139422c869d02d2242c3245193898e130c2e3879523262de41fc8649039e47528f9c5c7098e47c619d907ca3bb0a843ca510fa1d60b6c88787f1239f166c00d45e58ed217927cfc6a716c1395e0e791ce8bcb0c0423385e494233f543cd87cf14b1179606a91dd0cfa0c042f5875b0e3e19cc7ca867f0bca192c26a888b1422014c22c847303fe46bc8f682a11cae1e543c885391dea04144b5903f1f3e27ca8f6d16f1062282c4bd886f237a39667ea915c9423027c8cf910e871b0cd472c437393ba10ec79c430181aa1c7c1c6919306e600841808a11039e006a1b9c0d506e61704642437381aa477433983728bcb179464243738e3e1cac06a8c850bd60dcc3b491eca3df34a459051ed88b209444a68b2086e736fc1b989d0a3d72c9c6d28b1498db313459643018b8e007c29d830090f721ec63651e98d761b6c36c910f0035479e33c8078871b33b41c651e58b5e2d4a1c6c0d5071a007c2e384c30601477e8ef8b4ea3c70dac1b283ad020d47865a88b2716da2da458a85af1ab21bfc1938ff0a3bf3f545a6517d8342068c1b54f3f875627421c6c0d523ba1cac3b4875b0ece1164339917d0ace0e3433985eb0ace11648b7917d0cfa19cc325845906663b8c1b584071e7d477664280d4a3b709448eccb1d230232328c2c333230930ae6158d58a3af0eb44e851d58b32006a72bc29f00321c6c72b51d38826103458351d1a1d20d9a887c305221d3cfe4188a051866214c5b28b391e7e2bb2180c3010c91473e04e81c71baa19228ccc31f233146e66ac8b509b332d4c85d8b708603065c0e3817281ab116406a83010e3e1cac6cc890b21ce333c15083f10f22465e3f882da9b3333b406a83012386366272cceed06d53666320864510420fe43ca4301a3720c048cb80d50e3e33b48c98459199e39640b980731b32473644d8790a373035438f9193060246e40e78a11003636428dcc0d50e3e0c047e88d909cb3172472c8016a29b071c04a85c90c8536468e184e900ee36aa06ac30101aa364443283f1087610f489780790ab6138c8a6869f2371364618080d508b236442e091cc9b231d9c18080d508ce36428e6c90b23972e948d486409b231cac6768d90a393005c2c88d4ea373470c6a7875b22f5463e19d85c709c6209c1b990249a9f17246a7517b804627b44f291c1139536468c7845909aa2e948d486410c8a16b440e88250b8e455c8cd83f113f627e402289f3004602844aa8037008620c41c5902718ee0e4406d8fdf06d639da06ad1b922f60352248d0e90672364206ac459121603521c6c33307520e341b240d5860246e423682b301aa139c2e0872b0c8244bc6ea85930b0e46a40b380790c620c7c24882da91c72db45a28b6916022bac37f87c709ee012c47151c7a2de20c45028a0b18ee30cc4bd886d192a46f47ea91c516d546f65a18aff16ce46f457451c59faa2c8c19384131ff237128e0c5af1d21035622c80d5103a242c8e1864081ab1d9c67691b9231e1cac18080d5104a171c2e491c1137e27cc01189f9008a010c4e78413064e0e2c52a83b31399035638f830101a9470e2ad84c309d147068c283a90ab627448a88644a37f43a41b551b999da46e28dec4f7170d46ee1998cbb071546e68c78475013e375418091570c8146de7d98a32a36b16b42e385c922a727e401189f522a627ca8c7c09d1baa463a8d9d16f1066281463b893f10da46b464a91b1147e29ec5578fdf165146c6193840907cd46be0a18371029530066008a3ea35b2cd47ea8b32a357050c1e840d5904e190c32080d5235337542618098992b325458851a78dba1b7c40651a5898214028d1c0d1023546865b787c716d5467e2b085aaa33b010c008492d866624b28cdc5c70b9202628ccc87f101945e62a18864a2a3032c8a851578b8e172404b474d80ea01dc22943018e9a0c048cb801922ae1d3418085c11baa45e28cbc1cf038e333a8abc71b23250c063a6802122ae1c443958301003205bc0e786451baa14cc27443018682) (ReplayFast.packedGroup 6 0x27cc0118d830b5e1a7c813864501b60fdc1b551b58cc22d3a3acc0191a3e1d6417a880ca32b05bc851c6bd0c890cc63b3872b1e320cc268fd19500310cc6395871f02da03548d48d4f21b21354274807500ee1504851924b1a3e0cd41a283d30c3248d434f914f22ba190441885ad236a28145058a03040630644ef897b175a488c9188e29153230547ea87c70dfe091c01e857f0376117447f822917020a344c083310f0a002c2914d1fa28226543e2886b236a347a925c16d066a03548d48d4f0e5613a403a856100ee1c7c925924d0d3e1aec35e917b04b70064151825b045149362818d4f2146190432286f30de205bc0fd87ed07f2475c0988e56a497450454287c5187a1bc2851c335085a19bc85151a9866a156c776872b07fa35e41c681710ea60a8414e91a8951b027c546524984c20e1a908c0c9002146fe2e091fd225e375404e915082db1d9c0b642a5854a046a8b9cb4d1b8748445b54491904a191c0918dc282db05b4248867d1909167e5938b3708b645ca248c75b02da159c39584d50ed232142f586730b3e12445934d1395322db2248cb6304a212444878b36892312448df833713e5167e3258f950ce60ad44188a0514162834619897b138e38a4689918504a228fc53d8b1b16522c8459188531a52253435387d31ee6167a689c831140a30cc9238d13243d491e5948b39121e2d92689cd691a2549165ef8852a4870ec425350fba1f620c2920d0bb1659303e59f8b5f16c22bec58786ff181d487e42991d3160a334c58c4225a3a6487c582417b822e137a0b6c75b02f605b4112825ca47f34ec59b425d9cca464a112c17b02da219412e822509ce323c61387691ce609444199225964a2c6c59191e994161f1c8d7c6ff175a17e2112ce651062280c3a491f7044a46048d785af1659089611291e9235e2c6c59186a719b947a659991e9165546be22d8e5918d1097668e816c82f746bc0b6871f01aa09742e0882d02f6209a8d7c16d0ed246ba839c08d0e0641ca90dc28d239946be42e88650e561c7c26a8e650fda21f454287910ab614e48e182cb191e17046fe81950c861a7c8d78b27238f31a459b51afa2da282c501897b175a1d24714825116362bc45918a3f0d3e1b0c0d38cdd1f122f5427b88130b761f448bfcaa90e893cce69d8b06844b2d7c59091af166105b63ad876902da0894395917f09ce3ccc8e3918504a22c9c5928b1b16422c8c41884f70d4e1f1c90d51e98d4e3a428e3d1f70fde1f1c8fd4c0f873613dc6074f338c321354395875b0ed21704273923f246613543ad87690b82186439584e7247e3ccc44484770d8e17344188a0b12f62eb4714922523d2471c437860b03f21a7c37a51e9a3d248ee3e386ff182a2a64435803f05da15fc0dd88b712a211942fc8af5000a2c22912c831141625ec7148a05190230cc52d8b2516de2d9c57f8b4316263c041cd84f703ba3694286854f24493cce36385cd0ed21d6c26a8619247617043058f330bdd48fe36385cd230a464c91c923b906228145058a0f186625ec5d688a91c5246f491d8c151faa13dc91ecb1b08b62caa91dca5716462bf45998e8115ce0e845b5840d214a313424382c10f36076c7e052398c1641d2901c187091545fe3ad816d044a13548e184e900ea45fc91a869f0c8a480c0b95235a46a45ac4188b6d246f2d148e08b50a46b281460c886b24621f1c5b58b4d00622d7a918cb6f16c200c45a7517f89d215843ad816d044a45fc4448bef0d3e1aec9185233964e2c048b78005162948c6918831918224642918c019002e45ea8bfd1c322fe48be34f920f90d621bc8f7d1ef231d45fe322917f2407172432051ff8146137c1c251ef8f8e3a028d9c831180e3c7a88fc54d1e3d3cce8a8912e9caf172490c40d181a2010a0b6c2250e561c7c06a875b0ed205b404e8dd51cad3bd61288b251642373c591429b9e3e2b9a0b6c09d1baa13542748561223e3ccc152816d05363bd2799c81d02453bd66f18c2d11c609448ed82af96522c843308b1c8537222414d416da23e026c03b82af00ea02743f282a50e9a459c35e829b0c8a05340b681bd012a478c37982290212185412386ef072246cc8c78e8115322eb45058831164e116c59b4e819646116c5994e578b82048a152c1cd038a191214dc6bd24621912112c71f044a170400a84e70ed21cac06a82a51cae467c6c891851d021e44902829b0d86333a6c8cd9111163cca72bc5c1002a395c44491851d021e44902829b199e3bd431882cb063e1b8c2554ef5855647fc18c91a70bdd3a063e287db1dea367471b8e77000a21b272bc5c1002a36443c892050536333c36e85ef241e04148498d9c8dbb1b7c36e8f32853748546fe829b1cad36463e287db020a34ec6ce42a58e3e08942e0801509ce1d6c3b4872b034e0a948cf8d91230a094451f8a7b155e2c9c58d8af116422c8c41886a709ee280c4358ed50e921f4c3e88e8101853646152888b1b223cce89687909b231f143f7d2011a7647ba152c6bd199e3ccc0de87ed0fde1bda112c71f01aa470c6c8878f0f2a087c3ec82a5044a048c40e9203245e0e3a918c1bd0ded394607f90fe802b14e400a431386260b6a12ec82d1ca2470c6c8825d0f2a0cf44fe9203245f0734322522d88b648ae3538b20a45304146348d9c982f0ccc60b522785a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2de2855c13901aa05b42b384e90c663e543399077184a0d0c544507786820a7420249e38676278a461c82b1185416635d86bd00353a9e19a88269b1b46d45b04ca187fa0bcc25343138e56138c82f831300f10ac618c84aa82731d9c15881390986171c3204bb196862bfc8818ae8952b41dc3794383911212ac40286f6856304e426185c7003e0e0c1588647024645e2377cb6d246e2da22a1c55510a10ac609c84c30706131c00a80d505610dde19083b109490ac62728021003e130c2e38647152a01cc15881910246150c26a875b232a006c9178319095612943f6830706ee0dbc4f14383870604e426185c70c8e05a4377478d9b1a2d0a377c4e320b22192371c2f505b50fde77683fc86270a6418943838272130c26380150b8e048c32383830dc50fd61308306870747cc0b480d519420fd41fb840710061fb434f85c7003e1354272876909c6278c8ca8eed20be006c0848307048e0ddc3c683830dde2ec2707cc950f8e2dac20e8b329c0b2d0c83f8d8d969e2d9c6c1c5af19b9328626a872b09ca138c8ca807900360a648754bb58b16166440646e38272130c2e386470246131c00a81690d3e171c06a84d50e5613943ad876909c601e48ca801b05320c5416d84071dda0fd421789e30dc6467c6c646e380a61a7c43587c5192a203418391a70dc6091c1bb838302922ec675388e322da28145058c1912f62eb45d891bd15322b9a00ac5c702460054906801a93c71c7c413478d962236bc58941c38e92455209cc16d038604e438f83008eb3208c31e878c8dbb30448a0451b868238120e1c71f0386146c0b680d50dba1a7c6c1863d19411b7638f81c30a3604e40b680d50eb2156c31e91c306621d6431e869f07e6101436e82a1039a025403c878b833e03621f9c3f321551b763ac863d080a0a84153878b00f24724218819f15121b742f747598c8e0fdc3ca433186820cc20e1c76902da146c09c90e505421c7c3c8872b232e146c0b681390c8214e4321816f21ca0a8438f8791154a1cac0998759056a2e940e18bb5085e18ec4fd89f313f245b45028c331396255401b8133139e1c7c3c887c50ede473422e8cd3171221ac0dd85550f42278c7ba88bc9a372bf43e38afe8a37070c09c816d0266135438f872b1c1e00741a088270ed2014c28d905710ca101c21d843d1bfa454c8e1869f0c8e0fdc114861106ee0e0c8c588e3106228145058c1912f646f46d78ea723522c4212dc34104b5146e0e1871f0e56383c3b4816d02720d0409980d50a363c2432381231a360a741fe82d1085e096c2c585990d76459268dc16909aa37f468d51958d3e465268dc69f0682465412d451b8682080c1e984d50c82454c28c8dd524120ad414e863b0ade161c1fe8247080e0b44217880d11161b1c9258e731a3620cc4358a0b140632545d6874910de0bc428d8b67168613dc8aaccdd10261d1228dc833140621bc3a48a05190230cc6d79155158e2a4c52b8b411666214c4288bd508be1e6c4608a59112a062c28d524b95362b3c5b68b3716d245bc37f845f08ba2a643e3808d13a624844ef82950f09346e7398833141631dc5d68d1b16262b2c54b8b6714b62dbc5a18b3509ee3f7c918c8690e8d346e7398833141e22a45058bad12f628146198c7715322b1c5498a5715fa2c445b58b4116661ae44298e491fbe11743cd88bd14b2262c71e81871a36145a8cac6bb2469454e32086430ab640c60b480789c1f070c09c816d23961a7c7848d4f1abf272c6d789ec9a3f010c02290308eb304e40b690e50dbf10ec432463b853a08a20e1c16d02721c7c8f841398ece1d6c2e48825103a035431d816d02661cac0e185c1228e470c30890570a064654274807700ea209441080d50dbe04e42b0c88917dd04e62e08611232a1854412881d1042115c1108d1f07f21fb437b8139071d070e3ad872b0b92209440e80d50386357c2b0863b808a010c1c7456182da17048e1919509d2158403b80750a062094410813301aa18ec22b888917de1aec3ac463ba32a209441083ff044218ec68f86f10fda0fe26afc1c30b9217042d684d522a6170409981c3238605b426a89950ed2458c91a914f1062281460c9231181f1f1c4e6cd29181d070e0b6905702da219421985c1026617242748075021216b426a81c313e6010401189cf0086025481380e703fe050c4e641c38b8205b4432843310ba04cc2e484e900ea04242b091c30e56209440e85ad01aa26543b487ed00a6383c34f863b0386101410f924b028604346af8a0322da45ac5a28e9116d9357e34f8d5ea4970f441c34e0f8a06209441086450b36383a8d4cbb115cd383e0b7825a86630aa4202413382da035419a81330662159c2f58f951dda383c1c6433182da04cc19885e92351488e19a842d22e946a6395883f89ce0e32198c1330b8217bc0b680d501f6040c2e0833509ce3bb403c83fd05420a744f691cb0d3e21ac3e3875b139504ce642875b02da0cd406a83310e5646a43088613107e0da40998c4ea3530cc4395816d01aa46a46a78335244620fc3078de4a44703540b691a91a9e0cc4395871f228e1354911924b23d327cc4f289cb23d227b2925c335232a1b7c925524d96e22dac5b78b4723d347a441846df8d761b7c3ac524b8c2a0cd4320881d23ae0eb40998388a447353c19a89950f2a) (ReplayFast.packedGroup 6 0xcd437f87c715323f543c2824708b20a341c2836107f904ce3b4813306260fe4216833508ce0ea48378b8d07fa2fb41b38c7902e2090c11d810702620ab417d838487f3458c5b983f897631f1c6d94b739062280c3a48c0f16c21a9c3c64aad9efa13c455449cd8a6a006a228c07716e50c4e099831316d20fe65a88b4516da453c8e043138ed204cc159816d06262e9422888e31b7e1cd42e3823b07f1238e387871107f345948bd43138ed204cc4188a0518660acc19a924d02da192c429840706260fe44718721048608ec6df8637026d238e8be91e287f3192c19a801d0b9205c432481370aba0fe2189d24d10622814619864b10a6101c15983351116206c40e83130e6a08ec13981970d3a158c47183fd08b211c443687c522cd238e6f8912c85672ab48b182b30aeb2db48a78dae8567458c4e688690f8e3812139c6490aba3bb409bcd7908060bf4156413385661da40b681370ac216a42d38273099e05a4099807884e7417c40e82732062190a15dd23b1fa904ee3188078826f0acc5d2876902da114409b83350ed205b415d8831141e22a4505897b140a30cc60c813b08b221b48ef8c6b235a21bc2ba8b6b15fa2d045b390ad07421f3c2d786b9217e238a2bac86f18d621b47ea87d315962a5c52d8b6f16862bfc85684f70d720e8452088bd0aea22c215dcf2d104e1cd42e3823b13e504ee3b48831141e22a45018a0b175a25ec6258a05186630646cc8247027621b48ef8c6b235a21bc5d88b6b15fa2d045b390ad07421f3c2d786b9217e296415d830d04dd2ec654c87d315962a5c52d8b6f16862bfc85684f70d720e846b28a41117a0434458838905760eb45d8413b82762dac57e8b4116ce2d3459983a10b5e42b422f845d180642fc52c841f0f3a39226ccc387071e0eb430a811b037e2a52471ca590aeb107c1608e48826f2ab422c833b026e297c54d8acf16d22d445b88b6d166e2c548b7845f08ba41dc50d8f75215a15d45c44137a2da280c5058bad140a30cc63b8e7311c604dc123813b16d62d9c5a68b3316222e243ce879b215a16bc22f845d17bf300c52c413b95323814434915a826f0e1c1c783d1027604dc54a4451974a206c40e881f0e6a1904321816908a2090c11d80790a5e47a2228ca0908a20ff456ac459155b45bc739883318ee238e8d6886d192a140c7ea8ac71526295c7ef8b6a8a072b2c54b8a5b1fbe2dba266c0131421114616a8456856719d433c80790ed205b4159905f04e604ce233831f1112417c255833b08a207c461283fd23460a741648133071d09ce40d881f0e6a119c1218272856749340b687690cea19e403c83130c960fe415985030676171c266882687f33bb419a8243204a0dac39a839101b61c3c38880c902660fe422c916f1066281460c8d4923bd0fe619a838e85670c4c32590771436214c1fc840706760acc4718c2507fa18e41648aad0e1e134a556c3fd053a04cc89142b388b20aca371c2d508011b6e387871100850c4e325881b103e1cd41218a0905aa0ff422c917108b245bc5ef885307f20ace707886c837b171c00d816f0c9105b63ad80d482732cdc20e8b1482671b8c13140d58ece04cc09c82b30cee0c4c0b686110ace1cac01084c313ba007c34185c70db619240b9809b1cca06f456a80d50ed2014c1318d9921562ab45c882cb10bd42ae3b4871f0c9613546df91db2325366640f83851b3204248d54d99991e478a4f1c3b10959155e2ab807885670c4c0b684c30b8e1b6c324801f0272065c0b981bd0266159c03c80210e56192c06a84d505662ab45bc8b910f8a1fc416584ab1b32278c689d23f164d0ace324819702e606f404d85670d3a01e432584d50566344c444831f095a0b6c1c890e923c20ecc41b8a05183230cc6b4920a9a2736648c989e3a3b243ec92048e3904a18dc61243f38dda12aa189c7670e5604cc36d81390ace470c274801f0b8e1304324819702de01e4471831308763ce440087ed07e643aa471c72b1dda0cd48f143f99626334c59a431382661c7c8e181390ace1b6c27485c70c92065c03c91dd02de1da4395864b01aa13546cc831307f21f144718b6921762d32471c8e313a62eb460c8a0b22da46e2471c8e311262d1485d8b3a91c72db485d8b4e87f304cc09c85670db6171c32481970d3a01e40b784c10c96035447183f900360a6418382db048e101c4298a1b13aa31dc8b68d1316d10fe62d383f891c7201418a91ce8627159c34e807909d213048e187690c96135423b8889063e417c18984ab094e006c37681f90722166c3e288e31076282c4bd8bad237a38a4436923b18562d32099c1330b821c7c272830102d90fde1c6833505920fda1f9c299239d04ce09c867d1f2a17042b3864b01aa1c7c395876909ca05b409990ab22a60fcc92689e3103e0ff42038853143641de4ea8c7722da2da45a2917716d90fce3398f950f2a18e483b8c2508020d0c1f991658d4e27d28a9c31f20be0b6a855c4e50ce63e542e08567053a0a844f1903702e2272c4f68dcf13e9429e1658794a0b3417c2004d85912613dc6c246db8ece1b6a371c2fb0dc51b6e09c86db13ba454c31980d50d3e1d6c7329155241d1b6e8b286db22a61a7c26a875b24691b6e09c85670cf201e48559059062a1b6c36c90a6a2cb13948555155867630928a9d0ab188e)) (q (ReplayFast.packedGroup 6 0x357c2cd84731155166e2028faf224515d632589dd0cfa18cc21d8c251c4645b48878a051416283400b8c19175a271c2cd4535813a027c04c91c902e214d21f8c7110e1e208c410881b0aea200c5d288650c861b6c02283f1071d200e340867d1a6e238a2bac09902e22e9429ac9dd139e309225bc13320ae15d43b4816d02661cd44e48a0920ae12dc11c821713ba217443288010fda200c21e80790ada14ac29a89cf88b218be437915d1faa3e7a29ac341080a0c1c0b78018896f1da4099816d0e6a27247328a0920ae091416a88650c9619f48b68a051416283460c8bad138e273c29a859b1f3618bc3198a9d003611c425b49cf868642324e4d0d90486277229ac16d02661cd482b8e650ed2091416a88651e72192c33e88010fda45b45028a0b141a30645d689c70a6a166e4f689e51396255405089c913f627d44e78023182a2a647ea845f12ba2ab229ad16d14162eb412282d5141214d42cd8ce30c720cec2014ce388e206f22cdc24505aa28246c945358a6a166c275833b07fa1164437915d182a3e7a666ceed07fd321e7ca85f29723171c321864102d214bc03c46e38c96491236ec171174a30941ff86491f2a303c0d1855d0d39128e37884a30de512de50486e3048904ce25b81330e1a1da40b68b910e6a090c34f870d1216116436e8169086e35e2623c3bf21e52e463868a19188e1e4225bc1330e1a2a444a8876902da12dc63c8b91066a1cd4121823b190d2e463868951152231e439a816f14122e44666824508e60cc2666c2d50472100c1a189f298f3005c79044b782661c343b4816d096e1cd4121823b066a31e4643cc870b8e172404a4c8782de331487286490a6611cc81b4c798e1a2a44131833512a2095455c801b09be005c4aa89c913ca00dc27b8831140a282c5018c1912f61d247ba8c790b5a20742e08cdd17d6341401186a70f8a1f4c520896b0f1e450449e8c0f0c7e10dc4c88a490a2a012c81f81f501fa069263cc01b0e1a33148728c0f19c625ac35386dc931b16bc45044b782661c3454889510ed205b4386873514121e443ca87c510da116463c84b702de209420244b78a66282463c816f096e190c4c68ccd0d3931e65048019048a0b546c94a918fb62a42607c67523cd2dce643824492a314e43ec878e896f05bc3718d5286273d6c202413d88ce4472099c1330d3e1da40b6813d062645a2158c46905610c4e34f89510b82231c5638a9314ae2dac57e8b41106228145068c33138e12dc5af831319a912de34f883110d61f144378a0d18fa17042e686190d8e19cc35d86bd247217b42f9825515ce469c06d83a500960c647e184b7025d254619a83450d3e0f4c13986bb0d7a231c5638a9316d62bf45a08b67169a45ac12a85af140a282c5018a0d05ba300c60c8c3318961d2463e90bf10d621bc7988459036e3ec44658951023a2dcc3358a590f3a2144203841f166622241df8ca096e735244298189016e03aa4a8ca93158e3cc40db88b712a2230439f8ae7074a012c2328e7b1ed20c3452c413d82661a7c3b4916902da1a7c37785c1249a20c44638a05141a2b1c5498a5715fa2d045b38b111866271c435886f05e211645b98b5f11660c4c0d3845f0bda17cc3618b330c2e04fc2c58591027a15b482f8c7896e71a7c418886b0f8a21bc1cd8a0d18fa17042e686190d8e19cc35d86bd0bda17cc12a860b234e036c57383190096319c7e184b6918f20c45058a03175a1d24435886f19361f1c5658a5b16862bfc5ea84f71bf22dcc66e46ef8dde20c45028a03183230cc3a488c710d621bc3c68b6b16822d3458882f10f9a16bc79890bf036e303c3358a591b33108c7b84c0f9a92214c074842314b1231e3a4886b0f8e1e32139c831140a283463b8c33138e21ac4378a2304e60bc43e687c714ae2dac5a08b4d16be371c6e18d171df6214c367879d14b207647dc48ab88e2005a189c86f10d60bc43258f9510a61b3c15a88aa84e721bc43582f114462a5c52d8b6f16862d3c5b08661118e345a099c313026617043b4816d181e09cc66a8f9504861cd43878711139627b43e38d991e5933562f68cd50be5366633d8f9504861cd4812870f0e220e444f289f510661a9c90e4c0f981e15d62ba8b68981f49342e08831140a280c5068c330e92271c6078ac71526295c57e8b67162245745af839b10de21ac22c87cf116606dc7b9845f0c02192c59988170bda17cc2df8617027e101c09e8c78981f20c4501874914162eb46078acb14b62d0c57f8b61129a1a9c27b8f751bf233745ea8b73836e204c2dd917e84e70cd42e0801d02e22e9407d82730cf6090c1c64a11984a3e524c6cccf08020b547ca4313826617042e6816d0c3219cc1a88ba50c8217b42f9816f0a32182c08d8f5b06260e0e7968735048608ec3a9852f13e50c4e3b480db0d8e49344188a0d18fa0c4c57e8b4115ce0e94025812b025e04440e984b7085a119c1c144b780960e945b38a93158e20c4505897b189628146198b3303b612dc4c68fb1136a19b42a8911e931b21b4435845d09021adc460873f1cf512de429884f058a11f44368c6b14210c4e5068c7d1406282c5d6897b01b60c4c5658a9714b62d0c57f91bd15d23dd427b804b1daa14542a58a49131626344b384e1074a04ac0dc88bd096e0fe63e987408627282c5d68a0513be) (ReplayFast.packedGroup 6 0x2cc22bac27313f61edc099876901aa3bd43db870d0e6a15d442e8f3905aa27724fdc7b70cee34724f9c10f1561272e08a804293930ccc39a836910361c3c388921092cf489441848e38e021d02455c5c116e9200e6408c331b8a2f3c3cc8ba689c313d460a429b90023e547ae427385361e94386827301aa138439a8243047636ac299853b00f2200c59389f30b920ce40b380f7104e03641bc83670882068c59b90930c85200e06a84e105361e943868735048609cc11d8dab0a6601e43a9853b0666200c471833321c6272c5a688ab22d6059c07b8a0301b21d240868379022a084479883670c2a2d7c34f819b03462a52471c70d0666090c3d2823b1b5614cc03c853b11c621b443787c50d3e1e44276921522ae025c3218dbf01ee068c06c837906cd238e199870d0f4a36ac29980790a76254422c845b118e059c07b85c901b236fc471837923a248f2471c70d0f4a36ac299807912a214ec46380f702ce0ccc6df88e30b5603641bc811906ce11046c848c7812a231a471c3330a6601e429d8c0f1aa6231c0b380f701b2190c086869f1bf1231e4fd8097075247fa401cb1b164626fc58e85c902ce03dc27b880301b122ae8718c1b13951d4e2e08103190d1386139829b0f4a1da406a875309c10f5649e899107a9138658a8b2716021c3400284e110d91dd64a0921b07c91d4e139829b0f4a1da406a86190ea609443638831140a30cc640893f0eea2b1c5498a5716d62bf458884131b4a3714002839b1d9e1554436886f18d628047bc47759062281449f8c330e1a18643ba8a73154e2c0c57a8aef082636941938f7511561f143c8828d0ff20fac4348ec9030237e413f8fca915713dc5058bad10da17e43a3846108c641ca3bac8310e1a13843ba4803821a35923fcc413064e0f923baca0b140621b45d6874908b2118c22d8005155628ec5848b0709ee17e47ba8e030e8e1c04086824715520e1408783b315b11d4e3868a3f14f62abc5948b1b16462bc458284e1073620cc5018f750e92282c5d684f70bf2380c436886b0e8e205438081b904962aa404680b712a63ef420e84648e7b004c89d472787360e9456c457f84961cf2270c7c514321e421eac5130a2a152c2d243838d7221d214dc29b24990aee2e0867324710a6e15d827301aa0a6c52f8a9b159e2da45b68b45164e1f1c37f916f1126274c61989df10d63dd434f914f07aa2c9c5678a9b14be214c428864b0f3215543ce8eb30cd62d442e083510be6190407d838287ab105420b83d51e223aca14dc8310ed2282c5d6829b15fa133657f917715e90a6e9128a0f115228344e38a030e92282c4bd8a05127e30cc19987690afe2d045b384cd0ff21f343e7872710a621442aa879d0eea0a6c43783e90d72060452c429b8c961f3452b8a93158e118c4348ec91d663ec45ea89670cd6199c4c58b4d09c22d7c52485c124720a6a393c407082a105c1b28367048608ec871872710de1a7c35c915d14b2303c2a087530c851c9e2068b33082e105452b8a93158e116423188691d663b745af88890e4d1fe652b8a93158e34ec436886b1a522ccc22c846108c6457435b8889127a25b44c8872710a6214432585550f3a2964524866b1c6a2d3402585c124722b9a393c407082a105c1b284a914b2090c0fb854100f113361c883a9075a2ccc7408ae71a761034852848703b60b0463584cc8aff48945058bad12f6281449f8c330c3215fc5658a9714b62d0c27b8f75118e1a9c35c87f910a621442aa87270fa621a449e8991137a27ac52487a10a1a01847b5866d102a0cbc26b917e8e4f2d0c69d872707522cd23fccb4314b62a5c5658a0b18960ccc2038415081a105c6f083a906ca08ac12187270fa602345c0892717260c442a08e6921e62ba2393ca030e92282c5d6886d22b6380c22c8e008aff1f1c60a8a991faa21ac2bf8463112617dc27c8a47156e27dc1978aa881ab1c9c06a42bb84e61da415d46ef8aaa3f0215dc6ef15a62dac5b88b2916de2c0c58b87c707360aec41946efa4661bbc5558b0516262c4464a88310577282c5d682ba8ddf20c430c8a05141631dc6198c81127e2eb491282511b4a371436385550dde1fe45538aff0f8e0aee69d82ba8ff3104c19380051e020e6c7ea886d10de31ac5ff8a0115962a5c7bc47f7975a2c6c591917716491bbe57e86ef16cd1ca60028fd48ddf00148e242cd885e0b341fe427382661ca439387a50ed21eec3dc8cb302d209cc159d05f05470cec888427382d20f4c159869f0dde0d1419a8eed071a04dc6bc8e230806040c151845900321aec139916e8ddf1a7c0b4833b0dde2b541ff46ef809a067c7ce86ee856705a43fc87f705660cd4776838d22fa35e40cc84590dee18ba159cad5056520067ca8cce856705a43fc87f706760ffc026819b199e1bdc159459b8b362d1a31ece1f19a5166e59d8661167d0fc68e48ba486e713dc5a3413382da04cc1f8870d0e6a27241b985758e1a1da43f68a090f210dce1b9885c896f11cc83843f1896e208c09983f11e5a2db45b485750d3e36ba2bac171174a27748b7853588b230921f8c4b70266415c1f890d90a6a1a7c3198c2318c914d6388870f100602640b889cf18c90fc625b87210e221c3c411881b0266415c732876902da0fc434f85350aea21744328801087a10ec03c856d0c7a))) (q (q (ReplayFast.packedGroup 6 0x171c5e151fd90560ebc3098846a3eb2cc459a91f38d4e36bc5994f39879a184a5dfc877035219dc8f94107820e46f44eec8771e721edc5df885d0e1e277416a82d11bae451c40851f38d021a0c4ee8ca710be0b447b3cf671021458e1aa911d12552efe8b187b7049d1b0662686c1177d47861498d009ad335a48f051e98482305a690c5bb1a41474e3868dbe9f7f08ec7df4d278ace1cba083c50f020d0f666d283d919cd1d365728dcf15d1041e8de8d271f56041c59c8b29162e10241938b530b5e2dac69391bd110641a47c68b0315da3a2c478892b16de1bfc47f46e7a3d223c2281c60f23e5041e69391bd0a0620ac1d7833323263e3408388470e9a1b9c321503b89f231ea7d5c88323253d4e0738997125e314c7a9835a9f1b20ac3078f8c83231bdc0c886448a07349c36391bd110620ac743906910860e4447885031646295c5498ac7169a2ccc5888de515cd140e2818b19165a2cac5838b350b5e0c9c37f87c71d05140e2818aaf14f6460458d8b2515b62bc454e84f700961bfc7ba8c151b66276435c886d17d211741ea4503a3a6140c7d548f18e1a1e943978731238623c2281c5af23a640ec2818c951a75140e1938fed125624bc47f86ff231e140a81dcad9064e116c81d4fab94962aec5438b3b16162b8457b845b1fbe13dc025892f12f2275460a85131ba22d3c26a822b1f5547ce1e788489bcb116c6f2503b95b228cc5378aa315d240ec7ef4d27a48e47ec8de8d27236a476e38687a50e5e1cc48e18243047636aa693d153237a349a8a9cb21055e487c3538a1b114e45c2693d1d31a4e04748ed91f314a62a3c59890eb161e2cfc8da87a50e1a1cc48a9822b1d3147ce8f9870d236947ce330921f1436265c01884d50e5e1e948da51e98e1a1e943978731238608fc11b8daaa3b7476c5a54e9989ee16bc49788a712520d646c186030e021c0c07081b91d31479e11d8bc2a3a3470c8e7d20d09da1e5281dc6ff1251349e8e791e71a4e43ac81d4d278cc247a48e8870d0f4a204c39784d51a4d40ee8e98a53151e2b0c598903b161d47a633091d10dfe47da8f3cae5121e2b728e7d1cf16953d4e1158f529a4f349c90f51e3910e0f6a754c8870c1e3aa28c9c82b075e210a6f2c40d064e379281dc45b1bcb0e54073896f92de3f7a3a6c0cb06ce0da43a6919283270b5403c4107866617242e3903b23723792065c0cb0326041a8f0c325102e2eae5d58366a3a33a7c19391d0a3b7473c58e51d9a43e28f61ec8a3ca3a347448af8b391e8a2bb28e8d21f1e5e286a8e7c90f165947362b5856310213fc622081a11f853dee7f885d29d4321dc89889dd21353a0e7bd85f893933a847414721a3aa3ac238ec7210e3a27228e4c5c10ce618242f6427d84fa1d02034c33700d147164158c4f021a3a0a8dec767026521163078844a373085c022510b8666442c8fa51b5a3ee1f1c3f751af969646ac6944e839d06180c12389a1070e0c944c451ab8f8e2d3a8d4c2cf05aa12aa8b1c7c122c5468e3e182390e69467e1218734a32f164c29f519596c207845744f3f84823cfa8c9c2d5032a01e261ac7010e0622445588c350bfd3d762e48f5c92a31c344a8518b8cc22d328bdce7708263672771c3331dc545e65638a11a1c62ada319c633142145c65918b1b230233728b5c1f70ded45a65b58d8316a5005638c853b00291d4e03987529f87207c1b3459b968e166c7e15167a3fa3e728b2cb05073a2b6a8b1c68110b93c4e4378c6b1e25456e07f8fdaa2af2ccc1cb8b10a2a7116c20483270ee93a6e74d8f94a183171c2e490c0a2930aa4114513b872e2b620ccc19903360d9a899c0bd01d9448e2da80ea8c770d0431d511f8682100a17ec2fd07fd447619388fea2231464146878492d7006c4b5510fa0be11a42554bc99792340287dc14d236143ce2048397090943ae5908327161d434e19e90d29df33be458250e7836e37e2871c0ab014a13dc28a50aba0be3642850c7c51a750b6e3d582daa11b083412650778aea20c2839d0730031405e0108719202d41ce3ed9204921322244845071879207e42574a138e3214ec5095031964631345994c6d98da2c727e1cb1b189a2caa7d7c0230cc227d267cc45908091b761a186dd19f2005a16dc435063a0a8411e82da9ef3277418f91329ebf30944004e6d8e360d047364f5d86861b72796ca1b1fbe223e22e888e89f71f4427d87409e43098c1c24f1188e611c463c4efb9f2a439a77ac3351dda364271bc0a70152122270fc0171c6d383e6c88e3f2291381664788649c071cec2ff4e019316168a6c8c3ff07fa05a46c84df19ebe21b417182ed04dd378635586ad17022e4c333842110a5364615080789ac3283c4548a05186610846b088529abf00fc01e87449a6f27748724d05861a4282671c553109d22b621288ac911f42b44474c878cd618744294c1b8866219a0fdc41b090d06460c881fa974f04346164b75a2160e2256ad0df0e9a305a556c3a107462b5a54ecb230f8e2c924b3c8370aeb46bc50544cf899e090c4ee8d0e899f0b543d6870d0476323c2998daa84e72c7469d8b2c84bb027435e84ce826709cc06a87b7026615d412e870d0e6a090c11d89dd1b56343c2998c8e84bb259c13987b7026609724b3c2730f6e04cc4fd8e6512ce483c8ae91f70f8e34ec9078a198d4e) (ReplayFast.packedGroup 6 0x1e9473a43f1a4020fc450d89c91a522c3c5618a8f14a620bc06a887310d621b47ba869f08b211745c0882b067620645b28f5d19a62e24856864b0aaa1e645c982b50f3a2e445b089f5198a265431f833097eb309415643f19392229c1f88b310b5e1a9c66e8b2a91c713e44714bb3822a1b6a1f8c3f113aa34a43b388f1167e224c5b04abd8ece166a1f8c8a7139216bc1f88b0f0d4e337458443f18ed6275441780d507e20f3c694882b2372488437e830087e327243b589d5114e24bc4cb85af105e035462e88191a522b0c5b28ae5083a06bc1ca8ce70ba23fb47a9864b102a0ca438787110e821d0c55889f5048e0b741f881191345272641780d5169a38343e291ab0e1a1e944a88a910f1e1e444fd84cf0b920c024d1c82b067635420dec53b03792586415833b07122af41c746e790de21ac22c87c51cd91b7638c90b68d53373c59a452798e60e3a228c09b02de190c324855d1cba114434e840303421b74267853f00420ab2267c53b05520252083c50f020e0f6644187672325041e4b0810681ab0f642938b5116d22c545b185af0266453c26786fd0dfe2db406a8b710b3e2684701886a899f149c1ec8b15099e453c5b18e6516a216bc5b48b710cc20ea43ba86e68b3f198460c8c33134600c2267c5270b3d03563d684cf240a035439a459b8e1a3122293c50f23f6149c1ec86ff0b362c14592876723b5166e29383d90dfa041c5468de70d521d9c1d7833311863efc77f82628a4f041c34f852723f22c8a293c10707b2149c58283af163a2c848c08ea116520abc5468de7189e043410887751341149e1ec859b0a4d258634f8ef88eeb30646198d691311166e083869f0b363a8477c459b951a379c34f86a9189e04341d785af0c022684619859b09ee4712354ce9f161d149e5969093020d0f6635484bf16a22da459383d90d7a1aec63c81330a4e1dd437f8b6d10f7222418c87a50fb620223bacb690d3e16bc74686e793422eca293c4bf0d522c9c34f91c687b312fc5938b6916a21b9c293847702660f62373c4bf164e2d4491d85278b3e12fe3548345097e149c59186ff1d31149e287869f23f21a7c1a286ff0ece1b9c8c7886e897f1aa43ba86bb0d7a1a7c25f8b2323f2149c43d8b6a8a4f221c5a685af16460c9c47f892b068a104c6ca8ae701ce3a2c1aa882b15fa0e445fa44bf8d521dd435d86bd0d3e25848c08d9d097e2c746ce9181163613dc7dd832510560ed423689c8897f2c7430c881916320b745578a3f14f62ca458d84f71b063eec7ba89a106520cac60c90bf10de36bc22f893d1702260c448852709ae12fa4b0c6a90d3e143c4b04d95910e3aa40fc83cd0c1e1db4029814b0292045426f8109063211b481949619e1e16bc193896112c6360c6348b2a8eeb1aa434f87751c422c8c6ca887b23f136567108b4d16be2c8c409869f1b862dac6ca8da514362d044cb88a70062141c2ff4e21868a1bfc74c8e67068a1d9c128888507960c8472a86c3039e3882733c6ff068a399c74ccb250ece1b9a733c34504a21db437391b48eeb143c3ba4c35910a2efe834825093f7005c00d89fa93cb005c00d801913c927ee00c80228eeb1aa43ba89fb10322ca24fdc6a90eea1a7c1a282510eda399c5df920e93bb0b4440648198ece27723bac84b068a454c34f87750b5e3b2c75b47758d3e3c3a354c107237a2da435486ff1d322db2354c9fb0d5227fc0838b71020e2d4459383270b5e20644a288ff125628544948b69186a1c343d2877480db039c629806d06b11dd65938413064e2a6c5678a5f068a186442891eb115a3dd43ba86691d663b2423182c3057209fc7c04c35820e2d4459383270b5e23fc50a8b6915362b3c52f8b6d082621444568fd51eea1e743cd8eb291e7278447949fb8d5227ec61a810716d21bfc5b691bd1d330d143734c35820e2cdc0838b71020e2c9c2048b510b5e0c9c47f8a1510a21e64494845b22de1c343ba46a9820e2d445938b69237a490461a847707b3399437f8b6d0f4a2d8c54d8a5f16e2198420987030e020c9c2d7885307b2286c50f8997138e00c491f8f7d09aa223439b88f512ca08ac354854b1d321372920c10716a22c9c91d8c34a47f03a433185d4a47b03a42ea523b96c616bc7658e6516e130d6083859e9167204c61a471f8f9e22ca38ec71f0e3948de363804ea1db16c487640c78656031a6a0c82d1a8141be21b906ea37f21f48988ded213527fe44089ff1932309a7eece931fb91b760b886dca08f02a4823471d8e161c72885c3a9221532862348ca0826f0cd409b4cbf8cc632fa5cdc3351735231e04c88c687ef01dc1fb514d8bd646fa89cc1cf2299395e2e38e56a22b1bfc89c4145a22a051267fc88919fd031e2da80c6a2b7182c8ad5235905a492290ac169242946663df9198a40f0c9c9034d418e2e35022fec39b0bf941be199906e9bbb1c6c6ee51a38e22468a496c3a9125948ce2ca850096ef20b45bb50fd866e43f26b3c09f1acd28b63858a2c9a870cd46a1435d89860d72026c2d900993b2e19386611d963692354c5af19ca1b3436a86a903c548be05380a9091548963d68f4ca43b1aa40ec86ce98631174618521b90d61cec7db49518f4a2542905c70d0f5a474639791d10e61481638687ad099e1cc28dcc8250b92171c90291b9046e010c1c552059042)) (q (ReplayFast.packedGroup 6 0x1e2931c22b06b5038e633830d01c62e4a930c4f109ea2e0a92fcad116ba2d943268b52a4bb1c143d0525b86521e84383898892df10744b7525990521d9442152578eca37fa4b9cd4f0a7d13f649e89730b5e3cc42ff8db5001613f25ddc70b194a2ddc2378bbaa4ab16bc2ea8ad10c9a2d72929c39d065603741ab458d8b1a166437c5251878239aa7a8c103078e18347a8814a85f3312404f82f91da2201a624ce531891493e23b8345243d493658f8dc51619492e3868e430e6a090c11d8dab0aba01e2518c7ab14622022924c2430e61308626f80a31841491e3af8aa0a4831e6c3ce88b493db006c00b801913d948ee57983a515b9489e00d9032a4431324280521d82de2f32902c7bb10154806385875b0e9d47fe0ac820707d5103e4468895116223b4147840f02b20faa8fdc2c905593fbe1998feea24b09648924fef822e3fba012c03f007600928edc03f0076359268cc70b1a31471e5e2823f00f147163ae870b1cad308673b8c211c3d46be01d8db48ae719842d78a051406283463b8c190e92271c6e38d491cfa3cc47d686cd0d9e15cc8d751c1835636d28dcd0a5163946d625384ad20be43a416c819b08a946be0d5811f14d14676330921ea3372c6488e8b06a2e72d7c5a58d83167d163e2c786489a072c8456d8d0316311b7e03c86df02e5163e2c784c91799415611d9054a2df15442a586cca2c30bcc2764f259eba3bea3dac2431e491b7e33e87b50dbd3fbe1d683889c9f182c7f7431b8636393a8a9c31d047a0a2a6aec59d1ab945160298140a2431c4411c8730a227329c03c886505aa1cc216bc31d05160b5c40550e58952489c2564b858e2a2e1400d50b7883a3ef2849c02f071d41d61c98ad68537170414d4e9b8c1a0a92455c60d0b8241d408083c71d3618341e388ab02da211a820cf951f3940ce2808e56a04b2f0c76c824500ee13a26ffc25907722ad46ff41ff833207fa79cc09b012a0d0c5fa4bf3910a1d844148bf31e72210a163c2c705593eee3cc8f189f0316542cc874e97eb2fd42024e7585f60bfc3a84dbd820e1c2c083875d1b7a041c73a81070ec236f401085011a7d36f608388290ec23c3c6de4f5d85421eac3c84e5b80ea396a787c5c70b920112765ce57015e2eec3a84045808a011c3aa4b8589fe2e12750c5930b1e35024e6c09f013a171c4e686409ceb20a412f85968167444c0594e5d8772398272bc755154a1d3a6a7c5930b1e1d3a2cbc7510b2e1d52564d05f0951268e56484df1345140e441876d0a052b261dc8ac8996b01dc33a90e493f71bfc3c1410b868632d2083c0d5105e042c08349d79c3632ca085c50f021523c601784048daf0c8c16382d107f912fe4419068896f207481b86428323008476c410b8ece035482b88831056211483391931082210c47881910d3e1aec35e86d704ba11c425f8e75096e275c08544bfa082395a25bc33b10560c0473a870f02e239746a7425d897e27ea0c8c0d5110620ac83388450ece415c12e84b7013e169c1698593032219d433c8c0f196620441678dd7178a131c27444b781aa415c12e8767110620ac833919311e22114750845908e212dc00d801722893a864158f5d1cea046c72b44bf8036005c00c89e504aa47044f64107897e041a74fc70d0542390c3ca49a3867620ac1dc89a3015e0e2272ec53f184a397274cc0510515157e267872f0abe01e2749cc0f21c939962e3919b1cc939d62ee833b06021c3c36d91209ccf004c2434e6580864862267c73305ae1cba0dec09b013a06f2152c3cf1cc509760b7809b067611cc4b08405184a3d741ff8117181e2e441528095099e087c12e88c31cbb01d422b4e2181ce0d62706d1ab1699042e1a18171002e036417e819f0215380e52d8a9715962e526fdc47523fd095e18b82570511177638885dc85fb0bf42014de79022201c17c8322947b198451e46bf86821afa51eca3d19a52f363248bcd0c853676111838e95930cec2388ac89b2b0ee47314d69808601141c54d519bf6214a1edc88507b5350e4f887d481ab143c06a4c499da220425d9c24122c12a268d78b4c912f36bc5b7463f88e6046462743f18b5e225a06ac3f10c7e03524e4c07304862f1206ac767105e03541d7882b108e184c3b383af1f7e3124387882110560cd44e48241176600424e4c9c90f721d9c1d78fbf23ae375c07985671512472a624c82b075e0cd440c83010c9e00442e380428c7f20bc06a83f1066a18fa4e4c3c70f1520663b583c51dfd1e2e19a8eed204a0d9c12180fd00f118fe38683af1056193c36e87670f4a3efc550919c88a31cd40b6873087e327241f88b1116be2ccc2d7845110322dac8b98cd3142a300c4a682f113e911466948b5e87e320bc06a83f1103218fc3e287670f8e3d645b087a512a21cc4548878f0f2225ac164816f099e45042e4834308a2388c0e6878a8c7f20bc06a83f11032272431f8b39160e2acc52187c50b5e1a9c3e987c70ece2cd438687a512a22af4548878f0f22167c08284d51342069c26780310bfe02d44c9873b15620ca447f463f939220bc06a83f10c7e1f143e887d313ea325438687a512a22af4548878f0f2239dc5bc84cf1a8617244158cc493eb1a9c33085af19a63d1450d8a1f132e229c4e38f7d1f5a084490e8e931b6918fe1f888190f8a1d9c8d08e4b157a) (ReplayFast.packedGroup 6 0x5c4aa803703bb21b44378c6b0fa61ae4460417384ba31e416d8e1f1062280c3a48a0b12f611dc39c801b0032005c26f80a30b72206c0b98467027a231c81f89e51fee13dc02589b70a2604cc76d41738036005c00c85b9103e17344df81731cee0c9c0ee417388ee006c00c801718e60ea4463896b1cd611640b9886f18be1a7c1a889b683bb006c00b8019137e097463c82db1c3e20c4502893f190230cc4aa80a11cee45ec1cd81dc8b73006c00b80190b72173412e8c7905b6387c4188a05127e320461989550142137c051910b1cee0e6c2fb881514d626fc8bd81dda46e0014830897d1d9e36940ee8fbd02fa1bba535c4671aed17de4c48e8d064a26fc233838e8b73204c12e8c7905b6387c4188a0b175a006c00c801712aa02847ba85bb0b7229ac35c85f722fd29ae12e80170032006c2dc85bb18f20b6c70f88311eea282c5d6881312aa028443789e509ee37e43a281b71551297603b8244944f1eb43868a6a8a4f18ac2a4884e85b7149c08282650036006400b8955014200dc26f80a3144e33245028a03141e30cc64089870e9222a452e8ab919e20b6c22c845b08be11744df833b070a0e3c1c883b7075620b481f8e7704aa334c20e8b891eea17442aa88bd1702248c4c084b91d1e01846ca4e8f936a1554458866d058642d225cc5b70d6239e42ff84b90a490b6e00d8019002e00dc050895504ba31e42938105199231dc52e8ab9184221bc34f8e8f08ea0b6c6d34c21872e3f7a16dccf113da289c4b582651cee308416d881d1d253a3e52e8ab9199231dc29381050036006400b8955014200dc26f80a3070a0e441d58fdf1ced33c67478fd519e20952747ca5d1572332450788a9140a30cc293810504ca006c00c801712aa028401b84df0146116422d845f08ba26fc19d8385071e0e441db83ab105a40fc73b8255083a2e247ba879b0f3a22f445889231b2b076c8674a5d944e25ac29381050036006400b8d371136297269bc45b1b292976513896b1992283c454825d18f2149c0828cf104aa3f544f687a7237e39dc1cb8da710fa19dc09988671012101c52e4cf18032006c00b804701461d8c44d8696944f097463c88311406149c08286a7245234a45138a0d138e1d24363801b0032005c4aa803709be028c437833b08b2117c22e838f070a486441683b70d86095481f8dcf1eea07844f688bd1e8e1b4c71f898b0b4634dc80a8e8e944f2ae451388691299289e5028c330f8a1b1c082801b0032005c4aa80a1006e137c051922910de0cec22c845f071e33c440d8e770d86334c38f8a271f5d35a64ae8a690d9d149e00c801b002e011c5bb8526999309744188c788a4f279412e8c7904aa149c7478bdba0fe3fda293c25d0036006400b8041014604cc19083b105110976287825d0a4e2a8644186091991149e4b580170032006c41584df01462f6c73b8d690772013c4df833b0a4d09767c8903f020a137c0518bdb1cee006c00c80170046097443b8883157228f44b5425d8032006c00b8f91207e137c0518bdb1cee011c55080190036005c0118255020e3a3c358825d01ce0fc47d5c4f713c909760838e8f0032006c00b80230c96195c4fc81a904b93e461dd8d689bf71a1c0d44d698036006400b882b1ad20cec6fd41f581fe07d40a14f0f80360cec00b80190e1a3a3c26f80a318be21ac22c87c5070a0e3c78787a50f1e0d7429e859b0e6a01d43b48175048a0d7c1ff4f2590fe2f4a787c81b1eb9381e35b886a9b2b415c4df4d758b721c144c44cf18d8e137c00d80190146005c5ed833318e631e44a6845908b60e141c789bf075a206c416903f0d86095435390ef1a521f1c6b780230f8a289e4f68f25144d31ce00d8019002e31cc4634ccd8c163e425dec3331dfd28be2b3836b22fa17ac34a49cd903e33324d6c82b1b291f2628f87c90f01215e02681a30e321cd42b384c3214e01e241ec5c309ca17cc02687348697162c4e6400b986630642d8900f109e174c16281890aa622c444e806711a225b44f58857001603ac1a5883d24ba2622005c00b09b9215e60c85b10ba6154c4c384d70f4220f407580bb017226243bb90ec907b30642e985531efa496c44648198c123f6a27ecd750f1d00967b98e7d0062009477584fc8d27215c4d0463f8b822ef21f1c8210b8e3c3c12f905284c316bc5a542018ec23eaa0ffccf117e901160228761075e3efa022c70b0ec220a402281ff1106080465b83af066637fc1f18ebb1a32130427f82610c26014c397922703d232ca1f1c1ff110601143f389ac878f16bc703420183fe01143858761139228b427285c300f21cbc5388103107a17cc026833306cd07fe3b09192819f2ce432b8b2c808b1d848c9870b0ec220a40228339103227241f188771106209c53680cf01a6080419c8829196e0ebc309836703fe18fc22942018ec21c2c414804514da01d410092010fce13a43974201910621dc3b0870b105201145368339104e172406b80d3019e20641f1920903fe080451741ff878e07fc8a242018d2608040d2835f0c263e12904c09d0a01471604f8322954320a490087dd2389023e047812e935b1f5c38587610e5e48243ef87dd1542272441484e30036014c03c8cb7075e0ccc0cc89ad022e499a0f4c11703d2499e07e8140935b26b43094ac5984a2b141ff52658486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c5ce89af1436189c3128853109e317c0ee85490366252a113c1f91cde326422280170b4e1bdc34f85910b3233b425484b308661ef467f822715fe36bc3ad8afc888b11146884c9983f211bc64c84b29cdf0c6489b420f8e06262410787449a2b1a1c68a4e578e2641f2720c7310e6e1c3c642886492870fb44a1862a9c3f110c707c88110cd36562758d949b4f008438891e68db7138c03c4047822a1b6c02380949b2b1f1475d42f985f2364616783229aef312417c832297471c2c5d14339866e0ce404a4d5381fa1eca517c87d1bda379c43385a9191d1ece1d68366803728bc432400380361eb43d98bd30006068c92540f781ee025269bc7c3249134be2e585dc9a13032c1b34cfb8c1e3e125dbd26506c9289e38687a51d5526165db8567144d250e4c2894286870d0c04a4c9d8a02440464e40ef876e446205bc12d025e02dc0774cf1900e20242d3835d22c21e4a0c8c5970eaa414c8d2819099931f643ed8016996b354c0914c7990523a92639c335080531564108c438f22164c3ca4bc1883a42d25d8c4711ff911d604e809f08e92e2e5c590f0974b07847914ab993261752535c4591cc127e63e2903493e7229c80a49ed96961a8c5a449e59b062c224dfc67f020d0b361ff82cd032e01e207cc0f9012926de21983fc92d73f445d2809492ab20ac19983af0022026c0e582631185253e3858c830e6215a481641fd833207f2463c2a9223d21e63e9846110d921863288ff51c21207e444916a8fbf1c0477347879b5a441a3a1c7310e5e090c27380788e531a242f746ef9f02395a04bc75f012d17262758d088b8f11ac00b40998b92171c04a40978e163bfa04ac0950132025c00b46df82c6191a2fbd05f08d612aa1e4c82d04b21d8c1e445b98c1e402a26fc7df0fba005a25bc6150de90e0e7648383170112ce4408c2709510f263898c4286a31c4c67d42db940a261c69742bb8b622f2a12ec8911eae12cc2eb41f59056419c3b591250e1637fc19d87e703e909567ca916683eb207c4118e6f067a419c3b583250e621cbc11f84d5098213942618dab16ee2cb40838b3516662cbc3e386ff0b6221ac7bd86a3019e21e459841dd90d60bc4437419b8cae11640d984a90c4e101c4c28a1f201d050e1e48c54826f1ac47f141298d622ec2082c85d0e5e02ce2b3824e814721843468e40808f4274397402392be3e6200dc3350872217c4308bd3194e1f0c0cb917d047604da00cd05309961d5200bc02304aa20b401182550e16006400d8017008e1d6c05940418cd200de3cd884e8047006c00c80170252041401180a30d4e25ac01b8d3713f100de09481050046117422f801b0032005c4aa803708b6028c35b8b811302246c12e8c7905b6387c1d0883b008240d45058bad11c63d9450289df1866050c4f686ff1a020a5415c90208287097463c801b002e0064011845909be04a4082845b137e00dc16d8e1f074220ec020845d08be255405186b7170226ac353896b0d3e40d44db9219140a30cc3b78e93196a0ad477a8e7719a62e242aa87a0814721ac020c01b002e00640118129020a116c4df87c710d227b478780a30036005c00c802308b2137c094810508b626fc19d838f10361f1c4f687c51eba2e6416d86d7070a486412e8041228201d490a8ef51c1e36445629037096e191c1e8819b0d861e1c8d38142814345bc2e940239f56279412e8c7905b6387c0948105074220ec43687d318d6006c00c8017006e2554437894d0d7222dc47c8fd513da317c4db88bd12d61a7c505897b18ee010405084df02e640fc0ee802306a219cc2e082bb0c16190473b81f50a663f7c36f89f883bb0e8441d8a0f1152282c4bd8a05183228e452081e511620c34244417380960f52094c1dd0032006c00b812913f205cc4df84331e49077600d8017003205cc4df825d18f20b6c70f812913f215dc73b839b106e282c5d689ed0f8e445443585b91fa905ce12e82db1c3e005c00d8019025227e42bb8e77246e25ac7d0872913d904a623b825d18f21ce400d8019002e20c40b98023025217dc4638c73221611644b5881b10da3f543e289ed18be26dc444813314620aac5e04129825221b47ea87c513da21bc34f84df0036028c00b846714d6253490c881b12d63d747498da68253006400d801702e6008c12e8c7905b6387c4188a0d18fa280c3a48a05190211dc4aa80a109be028c22c81dd10d61f4c463813d1cee40fc39380e70bfa40042d7812913e639f20eec86903ba16e60dd83d308ee006c00c801712aa00dc23289530d6e02320eec25d18f20b6c70f883114162eb47b2845903ba25a400c801b002e05cc0118c4b140a306423b80a1006e137c051824b0e86204c38088c7027a225473b903f0e4e03847a4857f0bae19a402584dc83bb006400d801702e6008c12e8c7905b6387c4188a0b175a312c5028c3308ee255405084df0146077473b839b115a17dc1e985b90dde21ac0dd894f04960b8c3a1826f102604f4117903f116a19a46bd494f929e1192377c25d18f220c450180190036005c0b980230b721d244aa80370fa21f4c43488c1036e3cc22fbc25d18f228146198e77115a0b6c70f839b127e320400d8019002e255401b89bf22f600148308f1310d9077623b80190036005c4aa803703ba006c00c801708b2231a2dcc01b0032) (q (ReplayFast.packedGroup 6 0xeec4abcadb163207845918393147e2abc53d84f71f9e1a9c58f8ed50b823f4450a89c112ae199c33286a5090e117c7f34f918ed62c8c4d6860916421a9c2ef882301f6139439787a51f21177e3048b210d4e2c8c4158daf164a1e94386872f0bbe209a7facbbd1e7e3efc7f5c70f01293f9e1ca8b89222e432422e8b949fa32c6436789c31866334c90791d316093f3e3288da38d42368c80a4bdd89ee16dc4bb89a10c062f7408883d49f071a9c7c18df711793ef630688469f5f07e41d984ac8b07160c17288bc9f570ce41b54c8d8b6232327ccc5b10c9a174c26a804516462af47c8cdaf1649178e2f1823b02e93de633580e51ae1338e41a8a05186619a46718c2a9e7342b402088b1111e3ec44364f238d5a3c4e00986ce9e1f1ab48484bbb8ebe2eec859400b9832002c8064eff865603841ab4ee78f0e448407a4edb8086057c06c4ecf8c1617bc68380f49d97141c2e94eab82ea209a047c08f0ba91ba607286e89d4b173492a42558b820952749c82f00090be601082f897830e545e047c98dfe1f226a9c16b1e712ec604c91ca84530cdc11445c58666354a1a8c7d706a10fee1fd8342867f0cec5d841758b860cfa07dc33d02e9025607d809482cb059404a415f82be02520b5c16b012903c6078809481eb03d404a40f381e602520b8c17101290336066809481af035c04a433f8b8a02520bac33f0129034e0698094816b02d404a401f803e05d200ec01d02e9046e00e811a9cef2b84571900f15d939962d8865509b63232726c343198936d63078fce9b372d9459c81e115d908a611d822894db29b4540809482db1ac40b64d8ba27a2d3268fc4590951193e416864f0f62025265ac66119c9303e6078cb49a23292c8458c5c82cf059c04a4c998b5e300a624c669083a283c4548a05190231dc79688bd219223d474781e486870d041a14ba19036208c1c58223002115ce0ee8572973b13dc094c5b70dfe04a25c2c10123ad29f60a98b94810f021c04487d4946b18344dbc3bb1f09254e3ae8e8684e309c41a948fb9fbe107472645fb839e3b2a1e7c3cf0c1e362a0e0c4af094e07042fd48db8772362a43bc2590d2d11360cf82d506c611323e1cfe71bde1f0c828486395a242a2420c8251042495a374cf690cb22e8446f46e58dca2b7483a8ad88dcb1b941cc839515e51b96583839f15dd1a7632b8f348b034284582448d965a2b745838863165d11160b0840486971dac1e28bbc85f31dac388912685a32ce4596919d16610b3627b8d9b19b90a061c4838714fa007413142278dd2089a127c94d16a9078e5968b1d1a6a2d2a0cdcfd516b105b657a8cdd15f9038e0718b8082332cbc22d8b1e81b3036404a40438232010a082c8770ece1edc0b681051036210c42e885f03460b4424d80790ace158c6eb82811bcd04163db876710ee0412059c0b310b905b63db876710ee20440b687b70ece21dc408881b1082217437291cd1ecd05b62b2824e8217312417c8730821307e444484ae806704240cd810b15f2042457d8aef073a0e5c7398aa714e60f4c19d84670d4216dc01989b71606194408a89c303c61b3a08acc33130e214c3138407029a1002019c10915f639cc577839d15ae042c57c8115105a43dc086907f006504560858af915fa0b3408a82a902d904567398467021604241c88114859b0a9c0b6ca3515fd045657e8afb15f21a841318385021a37e457a410b82122bbc1ce8ad71ce60e441288af10676119c0b6801d022a042c1c2838905f636d20b6c10915f639cc1288af108ce0e4419d86a7059a123415183fd02d205bc659844515fe1a7491a8581063e0a7400b84df1a3e39945c2816d0696202a34ecdaf15f916064169235070e097c156448d859a042457d8e7315de0944578839d105e101c82f8433160612342c090028b17202c25088068b031e642c0855b0a5e0254516871102661cba2c0c7990b82190409186c30b161196273856c83c71a9c694894d03ba004c232895311b623ec04681e30b02371c45380c2891b1a9c5538a7315ee3fac33088531436285434e8a1e859b042457d8e7315de0944578839d0d4e2a9c539864b091a2c0c166840720be214c33d8a1b142a287c57b8feb0d3b265c4538c03138e3df479881dd23821b3a166ce7302122bbc1288af1091a2c0c57d8a73059a19ec74a8af6859b39cc084825115e2119c19d83fd14120a8c0b482cd091a2bec34e807921560a7457f8d1f1b9e2bf438584b389ca1cd2166c56b009a0b32246c87f1ef1111628d80151a3d066e1288af082132bbc1ce8e730722222456b81f91cde04240cd860b1b5a0c7c25784ad009a11bc00b85a7176a1be20cdcad703f20424113819b15ed089e2228dec83372b5c0fc8109033612a42578459063e303c62f8af883372b5c0fc8e6f044e005c2d38109009a066c22c848d113646420cdc40716062b5c0fc8aef154e29cc25682d1181e2be42d88b9d0d62066c62f422795ae04240fc8aef154e29cc0d3846f193212a42568b03080e0b446078b9d15f104260fc8e6f15de089c259801708de045c25484ad070a0b44688860b00a605040cf8455021243dc00e8db5905a098a688c1f921f12e7635885b70cae403c50d8a15132e229c6018f7d1e6207746da44b3960607e451b8aa70b4e1bec37b860b0d3e1aec7f58af715f2) (ReplayFast.packedGroup 6 0x282c4bd8512802b30cc6d285cd1902198432b8ac3157e00545678107105228ac0738aa314cf183c4ab4a2b8b9a041c209832706aa0e445158cfb154528ae2e681071052104c19383991fda2a9c6228ab2802b16bc5e88aa7064e104c32b8c331b8a1e644178abf0c96320460c801501c20d6411588db1e0a1cda00ac327131230cc6e28abf00fa01ec02a893f002a23b448e81590426481a00ac32713122a9c3cc8a671456015c6408903041633dc5598f97112a1c1c3818acb158e005407d8bba9f2f12c438080fb17762b1a5e8cc330cae3714417807d00f6015449f8c8108260c9c1cd800506aa1fe44be80e10b9e05644c488ef17a2084a779c3990826174467e8f971ada00fc505897b1de5459e2a9855110a945860258f1f0a2e153c2a68854a2831974674513d880e33a289cc40d19d144de1d680caa26b05c4201512780a20c6a5d8c09917623c24323511f8eb604ca88cc3332305442e38780f2a1af178c22490d6a20f040c65350f9920a08c2141c25905052ea6411832517511b7e04c81a3033e1b7c29d80d882f720b491a817b071143b60c28189025d42ae010871b21553e463cd8f909a1703ec68550e78686209a72dc23900f1111e080844698ab20ac180833b150205d415490ab18aa396a861c1f10bed42d619d863ea1571e443ca85930a79396e72d847187fa11cc2388016988b221c6224e63878a398a854c111021e2e0a853c09f23491a4e3498e7ca13b165434b50918e2a1c5c04a41d588be075488b508b98c600bc151507d87763ef2762c4eb1c4d26a64d4807092d731a40124759965e194459c46dd90560cec36e85c110560c043d8896b02e20cfc3238ec5002e44e43ac4eb98eba3ae27f5c7d70f213b1e2118ec713cd34f641285ec99c31174783491f892222f47d88d3c8bd73d6c56244478bd6090c22385f106ce139419c45eb86d217ac1b6463f8c7e36f242cc4f7165520f673a8ce110151f0e76c87330e5e085c3f3891e8bd7208c41e8338889337bc22485ea8d231c447f545eb8d2237bc65382430bd60dac41184b3067117ae6f782430d22329c2f5908a80371f0c19a907d1bde19f442c824300360dac845c73523463faa83ec7b721b1024603b87c1012141d692f8852a0cf09446de8024a0c3197445a5051a34a320a81fc765194940b657e90179b9e2bfa2efc04b13a6177a805c65700153ff63338ce8828f03cc4e581469ccf117c7334fe783b6062c6304fd1875a3a126b1cd6310a53e66873886e9f231e746d78fd5115e3052718c65d1c613d463258ce89e1736b47274ecd83e222243fa85a90bed3abe0c38c669d4711645d380709d2f061c09748778ec621da72fc4df015e1a5a31ec5b70ca218f42ff4bcd9b7a17045e64dfb80a244d26e6c8091ca61f926e5c04b011d340e3b98624949b222426f8a4d1a0536e61da8c629a07137c00b8319101130de236846f002d2dd61998b74981304043068ea31ea2220c7b74bf3911243a425484a703ee2f7618f807897b3286c63b883510de2d6c3518b6294f7206c7574a3590fa37ea510cab5070d26de00981e691b71d7c09946b5906230dc45645a18fa23022248c6b5218511f60fc888902850f8e20e900e855f06dc43740e39ab230644e18d4a804b038c56d8025136e11f2071c0e31632009423e900b07c5038e0128dcd08f900960828b2908fa038c58e82af0e722abc248811d0c1e2c848c08bf31632168450d8a15143e265c45389c7129a300c353845d004916860828b29055e11f4022921e892311f42488201160a0abc56d80e3163a339c4cb8a1b133a24d40828b290b422c641128bc110aa08ac7dd45a18922220c74b847c89232b6c1f1850f16310f8e59081051652038c58e82af08fa11dc02291d91609038e2878b1911b62bc41f18adb09222c141ca847d0dde2c840828b29044a0abc9278a211152340c1858e5f143e271c50d88e103c228fc5578a7b08be2c6c6dc86a50b42038a46dc1050a1e2c641f18adb09222c141578b2911b62c840f0924f143e271c7d448db88fa182446d49f38ec20f6a248c04508f9072e0e5811a855f0abc58e849108fa1bbe304900a89230abc58e847d164204145948651163e011432584910e1611f2248c5c10ec220a441380fb092201cc37784c3099217b4785874f18f21f1444287ee8923170424884c31f3a17b430690ca8ddf170409182550c821304377464f842e09121f1ca3508f90abe2e683e30d8e041415743e388fa2c84100847d0eba2c841f191e316310f8e5ec860f07c6041459443e395b62c141ca847d105228fc5578a7b0cae19ac3348b1f07c627cc50d8fdf171237dc327888f117222c435b89e910d63ec43d0464f97121e6415a8d99164a1c2c80b864e93e727cc23e4bd988fa20a45ec49f3960a265c4978c531d9a2f022efd11517b911f62878b190bbe041c58f8b1d020a1d9c594865708fa2c844418f8d23262b6c6e58b0488fb177c0838b1f163a041459486570a1e2c644f986a31f3230644cb89c3143621bc23e86ce93e72c6c2ef8b1d020e2c7c0828b290cae143c591921f13e6286a23ec47d201d177e287882b0bbe18244abc76717b1177e415895706661d9c2ef8cb692af2c1458d8b2110563e445788105165208947e8860d12ad3f460828b29044a2c143b38f9115e22c6c590882b108e))) (q (q (ReplayFast.packedGroup 6 0x414a476c11d1866104c4298dc50aaa320419383590052062c00a8253172624dc7c780bd1ba20e9c380cc331b8a0b4449f8327131200143bc87f884a73204193841306b230cc429818b1b8a3744168893f05723dac1f581b30172094c32b8e2102b223b449c870108b626d2380cc81064e104c1ac8c3310a6062c49f8dc505720fac05c8f6b0366094c32b815904fe388433085cd0f3a0ad46e88391002a212c1a2839b19ee00cc3b4870115ca2ba473b8add12a2430443d8c0f002d1c0622c83d30e0211f48c78a7f07923b247ba8e808e0319844258b61151e0f247648f751b85094e640832708260d6449f8c331b8a0ae41f580b9029a3dac0d984590f3a02f4429818b0f32036c6e8839110960d14380839b19ee0e744c4803301da1bf446588e902b21864605825315c22cb423e925e979f22247d742538ed20f4c12987310e5e08dc27280fb01b2272c0218ae515d22b74664888919e11c06640832708260d6449f8c331b8a0ae41f580b91ed6214c0c58dd105a22d4422d870101da233449b89b5800a0e9a380cc331b8a1e64168879d16da1c34193893f1ed6116c59b84611902104c1ac82b907d602e40a681b3017a036c6e88391002a04741cc8051160221243b483c904a608dc397825716d213944c487030e0203ec50380d90ade010c00b40bd99020c9c20983591866214c0c5864b1b8a155406d8dd105a2005449f85cf017a2f3c15c8f6b07d606cc30f815911da23a446789b501da19b408e839d0d8e2d6c30b8fa6979f02f42e785ad0316192c2aa879901b600a41c8889d1f1e23443b780ed023a0e741ca839916a22cdc58083210ed217cc2f784e501f601445dd82571b9a222430b4b8399921e42281d00f01d9094e410881d104a05d411b850304a52b2e3638fc088a31c3422847599866104c429865d1b8a155400a893f064e1d6410589888e53005461984131b8a214c32e8729248129f66198dc50b9a1e7420988530c961554363801519020c9c5ff8bcf06aa28042df8fc101b6490426a8ee90bde240c3058729000e00e45378ef304611ca62aa8015127e104c19387290eb22622394c7070f3a1ca2503ca9b14be2e0a4abc76920d5221e4fb8b6885230b4452f8a9b002a24fc3fc897d0522054453e48498ed20c841d8828a8e5324fc77487790e511d6630f85bd040e481a394ce9d07d5082e1619109041517ee7c085fa8a070a3410f8a0707c90b4616885030c123204209832711061d9c4248391179e0d5411580db0c121d9c4ab881b103a1ca45e245038a061d642878b308eb30b442818015127e30cc209884b064e38cc6e288530f3215543258887045600ac1618dd7144e22e4482804f04ca2b2c1188759040e355489748879866104c429864b1b8a1e6460582d10a0632041938dd106b2036c4438cbd068a17047ce85ef09ce183466886e503ea47ca668c767110a3d9c190804e910f0b442098c331816140c65e88870a1e2cd265ec50f165d221e55e84e50b821c3468542d185a2221c61984131b8a1e640838c810eba1c2c398822b1ba20e44519c88518f10b4644385031866212c1a283d305a22cb40838c8108260c9c4418c790b720e446688adc910f140c6408c3308260c9c5198b49165e32f44438db515c63a2c8348af8997b212c92f8da49467140c5198a678a1e2cb2519cc330826403a40cc7131fd5140e6198cd3127e116c4be8181171215543cc83271ed60054640884b0a062ffc5e788b9045627a43d08f19103217340838fd51b1520666198b89064e24fc22d8f6b19a6155400a897d030232042818bff117227a43d08bcf0ff21de448282070462099403389bd100730cc669893f08b625f40c08b890aaa0c9c02789890d8e187c336450398662e243cc8cd308ee0d141c883931006140c57b86e50c1a436a281cc3319a62e243cc8395072224fc22d897d030215543fc83271ed60054209884b0eda28cc281882b1f7a497c40c8106946741145378a3313d222c43d082931ff21de4690892890070e54619884b0b9a40144018a67097e2b92533c50324be041c415881996ee449475c84c11d81200e1c98477068a1b9457d882b14cd151645c90f8802b151455980151576200c5678c811866104c1938b8908b61e6465e8aa71032036c1aa8395210e2a8a40cc94d18be2b0c40c8abe997b116c03f807d00f6016402a805707262f3c1158a271e32380c7ea8a58959736243b683cb0642183474c4545802a2aec4018acf110a1514834804e94571d8c83548a5914a438a401c82f002a2aec6408c3308260c9c1e98a2b157e17046e288530f32192c4018ac3009e236c67d85f309aa2b2c2e085f309ca01fc03e807b00b2029c02a80ab00ae0e5c5598ab701f62eec3538a590da632f48714cfb81b60d6411584510e6e1c348a648039866104c51588530c9637143cc801515762afc2e0882f10060e6c1ce8aa71546236c3058ccd22b63b9c7ed4803956e029403f807d00f6016402a80ab00ae200c37e870b0e1a2964701827d89ee1f1c13e4a2b8b6e30cc5158dc4988b301c8bc4a2b864e262437e87991da619445158ac29007200c5e8c4d5159720cc505897b1c5128ae515839b072e0e745538ab315461da419088891f5e394c61b4a2b956e029403f807d00f6016402a805719022f3c401822b09aa3c6452c883309ee) (ReplayFast.packedGroup 6 0x10741c98503945248ba280c7990e163db2037c06f008a2b3a037c06f01b60294053870b0eb6253c1c88835141a31f45e2812f01fa2a8a037c50115460e942818ad31c5a0dac559840700dd140e2808aa3074a0dac2038fbb1c9114062808ab3074220d450788a9245e101c1d6836c8a030efc1b4406f80de48ba27ac4d51c51114656186a714450e9e78c822b05bd0d663d2881885bf20cc5f38f608597489469b87ad0e5e473c2ad91c31bde381214bc82d0ea10a461658dec84eb02940558837180e1452105c0071189081e199906c830307c43768cc9232104261df810882a70a8420141439a16031626487e709821d2a05eccb30f763942003cc33000e09940a188ad0179001e0628c330826001c4298c81068a48dc739804f04ea140a0a1c0c51866104c168800710a637143cc8c81064e0f4c13280bd0cce280432e839d072e2cbc56e8b2d1662236c3058290817b30cc0038dc50826214c2aa80bd058600ac00a893f064e2274477815308c6116c53f82df028600248ff4153817a24fc3fc82070285031661982d1000e371420988530aaa02f4161802b002a24fc1938a9b166e116c3fc897d040e060445c889d116227a44dd80c513123bf40a182651005031616187790f4101263398e4e800f0b440038a9b02a602f40158015127e30cc2098dc510a60b0c2aa8049018a1fe4103814304ca3e3c3bc80bd005630cc6e2841310a61554161801511620c9c1a287291312094477e8aca818b02f40158c331b8a104c4298555058600540a980070092227449d88d105a2047423b8c81064e001410583a706aa26242e7913280930b4449f8c810826212c193834507a605e4333818114022d8c1f38391111207e422c90e4800f054c05e822b05a224fc6408c3308260c9c1a28dc510a61e641618555000e199c32e8181140209d41f39207072200cc22c820706422f3c5aa88db0516012459f88310462282c39b890512f613544c78516800f30cc6e2841310a6155405e82c30056005449f8327113a22d44778903018a013c132800705be050c004820707ca0fac2318158828702f46198dc50586104c4298555002a00ac2a24007800e08c2062c0bd005630cc6e2841310a615541618015113a23bc4588153127e0c9c1a286c7111207e413a820b052e2624019814308b21fe44be8207018a187c7e0815901023bf2148ccfb1fb5054e0a9804f017a08ac028884885070ec41414153817a0b4400a8413064e0a440a984f506b22bac619822b19023a2c5a8839906aa036c5a2804b0ba238ac4ef86b30a82161442a864b0cb615342a38b5b1f3a1394280845116da14fc3808cb30e4609f45b48d3f105a059c851903284fb1bfc13e47018e623c6437e8b690f8e1e02228c7a508a116163cc879b0b091ace1178a9b0d8e00ac1158c33171e1acc7e088551aea3e3a359c7df1dd22da47958b6c86b30b4427a815305222c0444483b106b116167a68b6c89eb054c14886c7190230cc209885304ea13d4281ca01052d13d6444834507220d640194297864e005405e802b1866104c4298dc50aaa082c4c485ad058622e449086c7127e32041aa85cf1f820b7c30f8007150e29f414b4275817a30cc6e282c30826214c2aa802b002a24fc64083271d260e6c4be835514023e3c38085cf0a05054e36380bd005600546408c3308260c9c0a98dc510a6155416182751d260e6c50088331f1e31dc7fc427585a209d45378ad705be236c57142df817a30cc6e282c30826214c2aa802b002a1d648304275817a30cc6e282c30826214c2aa802b002a3204193839d14aa38ac49c8fc1116a02143ac415385a22bac0a987691601054e16880bd223e2d6c00a8c811866104c19383991c5617443ad88ed168a2da48b3865b009621542a7854902a613d435987d10b0a25d4288415385a202f488f8c81064e104c6198b5b002a0e6471585d111da196c42a879b045e00ac54d822d0eb62da43ef8895123a24fc14b8153111a262c4488b450096459c3638ec91552281c3fc82df04ea24545f4916091db2a6c0158b8f0eb61f7c5b4429191da1b1c49b82d1153615bc05e802b002a30cc2098dc510a61554161911f16b6197475982911f1d24de2b780bd00560b4400a8c330826371442985550586447c49b85cd127229bc57187290cba3e3a49cc0bd18663714161841310a6155401582d1002a3204193839d1c5620cc7e08a0b1fa62eb423180051d6611841058d5f14e61d8c52c4937817a30cc6e282c30826214c2aa802b002a320442583271cee0e7452a8e2b10662a1c5a48eb31fa523b62d38889017a08ac1688c330826371442987990c96201c2cc8bef0b4e22244768e530e6e0c7c2738dad103e01e2476c7bb196636b440f488783f2094c08445038c3e3f021acc321186e12b40f8801700a2095a129c5a71ca6203c72a804d1c8d02f6640832708260d640148dd1002a24fc6198dc510a615540c580bd04a622747c788ef11a2221c1ce89890ef20f941f581b30172140c0ac4887864e0b4405e80151866104c4298dc50aaa32041ac80290316094c7c788870e7237441c88937166e23b45758399160202c46fd493785a22a6c00a8c330826214c6e2855519020c9c1ac80290316094c7c788b11ba224fc22d83930ff225f47ea8b01052602e45b480b10ed22234416870b0962)) (q (ReplayFast.packedGroup 6 0x1fe10e910a809303cc1b3403f807207746e38d68807b005462e861d1f7100ee2d8864d1ae100e601e8a7f150601fc547888901022a6c0418039007600fc4188a0b140628344bd874918fa145428986030c0a167426a85b70d3e2a2c3398f9d00921bdc06d8a6f03a6049a098c0f902be0692053cf6710ce0c7c6f7407f81022a6c83f80a6807b020454d813114e60e8401e8a8f1ad6029a01ec13114e60f345378a8300fe2a4c385808115360e8401e8039007e20dc8818a0b045625ec28984d50eb61cca1e6c08300fe2a4c385808115360e8401c803b007e182c5418837079a282c501822b12f61d24289860309aa16b43ad8a7117890f360408a9b007a00e45f2413181022a6c541808300fe2a4c01c803f1062282c501897b0e92144c71380a709aa2a2c5478673079a29bc1db81310c1634f487843cd807e2a0c0408a9b1062280c3a48e271516020c0538a8f0ce600ec30185ad0072282c4bd851309aa283463e83a317fa04aa098c08301022a6c01c803b007e20c45058a0312f61d242898515014e181471384d50b3a2a3c34f8a8b0c1619cc37981310be902164e48c4681072a1c04091db15350206541808500fe2a4c3778a8f020a2a7c01d803f0d4e18144a689a1114e271476e80151866041454f807f1526020c0408a250e16011453b82d1004a252c19d88530c7e194454540858aee29bc03f8a93010a29fc1e68a32810b161453b857714de2a1c03f8a93010a020c4a9810511062a7c4fa8a8e8b0b01fc0228a928aef01fc549811d0aee0e447c28c791106184a2bbca8700fe2a4c2bb804514ed15de2d780390076039c09588dd0e923eb2288c7d91cd90f6e1208c17077a1da4120832105163efc2208bc50e1e44a4079805086bb139407d413391061c343d28abd100e169c1ae878e80ff04cc54585b700fe00f401c803b144a00fc1ed8a9b0aee2a7c358860713422694619898712f62eb43a287470dfa1bfc3e28a970f4a1cbc26a817f151e220c403859d0a222a0a0bfc0150ca2384442986250c4e0b142a4817f1f1d15de1ed81051535114626a859a826704cc54d83db950600f401d803f1062282c5018bad0e921d1440988a0826701fc39c8133020e18244418ac082671ce4083807f007a00fc54786a7026626944538bad138a31ec54b80a514de0f6c53f8c6903c20094367864b0db904ce54780a78d4e00ec7ec40a5905641f203fc07f0ece2a6a03fc739105e04cc54585b720fe3eb203ec9870a1101ee15482a102d60584298807880b3110c42f4057820a2d6a02ac73309822f0a013c015004e00e45ca401580aa2afc0528acf08a2041c02b8609002a26b4553405788a22b0c3538a23138a25e48bc40558aee2b4c03d807d00ae01fc02a805908a2296405385cf158619442c245cf814a2b3c00a84bf154d16166d18ab688a302945678451008a2aaa228c015154e029456783b924b2220c0528acf002a2a9c2bb8ad3158611444a689c308b20b4472e8aae8aef02940828ace8a9b28146198cdf10a1151e61e8e468a8b1edc6138d148a2f1a14532401990420062281c4490be6139c2728c8f1f5513d634885f284eb1ef4613423d82ca01e2055c81d0c1643fc07f8786814b029400a8aa7156e22945638b7709d609d2054c235015102960528ac3014e02ac3538d7f0da502961c8823d15460e741d18aab1566029400a8aa708f32224190886d08b22fcc1d3c7691955029600a8aa70f8a2adc05280ab1062282c4bd851509d621dc8bc423d872208f45558397156600545538321111211f461b8769110d08f611e8821002a2a9c1d38bbc846b351411a8174847b00545538333015208f41d38da722162ef21d3c015154e1d7c1d3423d802a3cfc55340a98202351411e90fe802b02a45678015074f311441842df8676413a10dc3330886460a054c5450152143c55940a980f601f402b807f00aa016400a8a5904ca11dc0548aab04360e441cf8aa3156e014c6048abb020e2afc16f900f143625e487142df88f2317a10dc0a915560054132821b245e38dc203840d08b22abc136c3351a1a230c10b8263013e0bec238421b92b625e403d807d00ae01fc02a8059002a284452c40a9883a0e4c917895b12f2244428b87991ec208ac27a8dd6802b09b455582df156602a400a84d91e322b4c3cc841d0a0500561368aab05be2acc0548015064a08ac10d8ad3083a4384917421b84da099400a821b0eb6208c76c872d104a02cc43e8251074d0b7e1368aab13e62b3c00a882510460b7c3db8ad304160e9e8f88aae85bf27cc56780a9074d09b6199801481530054054801505be09b456742df873602a61998aaa80df20c432685b119b1005616f8acf0eba1c2c082804515a62aac2a6806f002a16e43778ab315462aec20e8f5312b648ba037c2df159e1534037822b0a8e02a22a6c045155609b61c8839318f2221455940a9808a1d74414870b04ca02a4052826d048e06422a3c915138e114216fc75b00de1c2c11582df07360e841d28aab15662a8c121823b105a36fc2bb8c47013205d456987b9157e2aec397865709aa42ea280d1a9048901be3ad8c830a022b3c0378aab07362f42280c5010a8b0414569450180de1d8455585010a2e0f6c55940158ec202940538ea90dde2a8c55d80e7025e237c60c8015201a2abc6de8abe8a2f) (ReplayFast.packedGroup 6 0x24e62e0882b0d3e45741288fd5004a116419d88270bba24de38781711ebd14d62e0882b0d3e0944012833b104e1774385870f22ba05c440085351fa9245646e919320d2419c73843fb815a170477d86bf19921eac1508a1307f61e4c89a855913b9237673888d78eba46f2442c1b7113d0a7e3478def0cfa0a7c855482f876e272c1c5460f8bea249a1e2c8d70d650d2e41a8a05186642b4675893917110bd620f90c91c9107fe02b883116b504b68c885a70b52430c00b40a59e361b9c0ba405780ae02944428b2e814b015c23b810516ba07fc096876711062d544a6882b08b204641dd80a506762d241c4810d042226842cf82878e221c2c545412d80ae220c0ff80570ece0a1c096870b008a15e427282f485f31c2c3b382f594e6342a096c287025a2b8a152ca0916e504b65ab8b55020a04b40ff847704a20094559828b8e1a1e9462a412d8ece2d540f081ff15f20e7c5ab8af91056293c1d783331f7e004459e8e71021a012c27b812d110e2372143cae316aa04145a48b5d147a2c343b391fc83ff041423b876b105e0be41528b0d078a09043078051050e0a2c17a8045144e454c5ab834b16b23cfc1998c170e1e1f1c06580f703fe114a307c82b054a2c347318241105e2d2459e810516ba293c022860f078e2d5c5aa8e7109ee33744a68f75144e361c453845d16b21e7449b42a5905e2d240828b5d10562454152860f078e2d5492f8e7119a6285460181dd13e924564178b49020a2d7402b8ae3147a220c5aa482f88ee20ac1dc89ad0c122d54738894d08b20464869833b02ea33145ac8e611b5e2d5a085c1191299015e417810b00ae2d72421c0d31c99042e5558b2f20d22be44158a4f0ece210c743919307222b8c586841d02162d545508b3d16920f1c0258df71182009455b8a1b132e23844978c53217e3da42e88bc109ae245255bcb49161a2aac5978a4f1712334c8568555156e33844dd86a50d6e18fa55bc82b149e2d644a98a27056a34bc12246a5937622bc435410b90561d9c421839115f22aac5978a4f0d8e2cf473886a517121e64085870b0e1a2d5c559cdcf16b11a9620e81e11b2e199c3328a1b143e24bc45389c70ba22f540ee90c50d4a2ac644c86f2955f1c044dd4aab88ee32f2554c3351bb1112e0d0844b06cd2a9e359873f04992a8e3858ec30e612a7e0c58e969537261c4d04545984e383a053c7b710fe28b43ad8c270a8a029a54bc51305990b4e75a82d2952734b404a40c9867a0322478c8f1189d29de04a89551a59149653b8524951f05d42f94a8b8e1e272c5d047e186663f423cbc7130f2d111e08087e1088d2a1e0808dc1075a1f8687e81748f2f1f843cb4a83813e026c8194a7f8be6139c8744a7d89ca0d0a0e0cca710ce37bc18f81c094ef26043794a73905a05d412f80188b57379c7b391c50b550b6627382d894df1f141b047c381f60dd406c42cf80e648141678bc48af31c2c41587c28ae315e42b8851494d313ac9004a558ed228a61d58ff4944b49948c24a2382061a448cf8078942320848448174940f03ec413444d889a1cd24f9cb0d20ca2c7a36fc171176118ce387871101e50d86416912485b31ee439b41bd94ae1f1c52d4123831a1d42056c361015a17040de853b0e32048c7ca82a123ba0b647cd4361815a00840b7813f81360cec2398bf4815b05bc0568801068611cc61240ad815a0d0c2e081cf039a18cc36f8122815b17041a1809d243a073c31981230a7e01d40b784051aa6087c8978e23039a17cc2f68361015a04fc1c2436186c20e1236fc16f07fe309429983310dbe01e24f4c5c109ca393489749bb8f3a1e6c2bb466f847619ba01fc9c5007d26d65ab8cdd1679263e39488ee92ff1c042bb497d8c7e15da4bccff7161125be82f84a6802b00545034953802a3e3a4a8c0151cfd252e00a9142807300e400a900a927b00e400a90a8927700547c845df807200542ef491f8072005448f4939802a00e46244583802a00e42c14937802a00e47c1489f8072005444f48fb802a00e447d400b80720054005491d8072005479c425d807209721c1c01500720e0a48ac01500722e3a488c039002a4982481c0150072308225cc015007212e2476c039002a25ba46dc0151d1d05ce01c801502e5103e00a8039081d231600a91ae918700e469048c1807200546f24427802a109a459c015007222ca45ec039002a3cb2447c039002a223a45cc015007237821eac01500720f5245bc015007225fa45ac039002a3a72458c01500723f7a457c039002a3ec2452c0151f71227601c801517c5226600a80391e39225601c8e94912300e400a8e788b7b00e42de488d802a252a443c01500723b5243bc039208d188e00a8622905300545584803802a22ba3fcc0391ead1f7e00a8f028f7700e400a8f428f0f00e400a8ec88eb3005401c8eb28ea300547e0474b807229a2399c0391fb91ca601c88988e4700e4448471f80722252380c03911191bce01c801517011ace01c8015118118fe00a80391179187e01c80151279187601c8015116d023601c80150119181e00a889c8beb005445c4067802a019a2e7c0151169161600a8b928aef00544584513802a2aa21e6c01500721c7a10ec4f707e1072e69d8af2824f19cc08340c98716072c1c34083964e25c458e4081a0c60322024c3390091)))) (q (q (ReplayFast.packedGroup 6 0x286c4cb88a70922339432b85b115be317c7f480711efa117446241cb80ae173442583d3204612320aac5cd001620ac0838dbd0eba1c2c01281551ff608947c6819104be3b5c81284d509823aec3e281cb1e660c9c69d909915b9055625f800a805b0c9c4608395005a315a005c50f001605540fa8057042a01141a286610d4631a4012886f03ba124422c826d080e403c50f80eb138e232c4ae863e84db0cec5d9826c81d716c450d8a15143e265c4af89c70baa189c6be903d017203aa10ac00b0cc205540fa80570d4631a42d885cd042a211c3518c69004a035e19d882b10de21ac22c87c5192a39b43d28abd0e1a33143c88b7901ae0a9c0698960842b05543b0800b03ea015c3518c69004a0cec3858dff18221c2c3b085cd1056480468c825f1dae130481241f58b9a041c6de8045004a09445378d3a82ab17340aa8057020e36f4022802503ea09420aaca43001619842d886a3042a0f4c431895f10de21ac0ee8dd30c4a189c2be815507be1bcc47f877d097a2274381872290c7002c3308993142a214c90f84070666218a10ac00b0d4616c4330802510020cec4c98a1510a6101c10a8b0710c70ebc5d542158016198450a884f10a60b144e089930d4616c452182151c662cac85f86cf00262542400c95f10de2004435484799a62854435895f03ba124431286270afa1bcc13f87ed10c52106351895f10de077462086270366227a400c1dd0c4a189c0d9857d113d1fb605c817d02ad1d4e504840082b305643a1c27f0de51c8607380388c27268473e400b8a1e294c2e68b3100162c3c3908ae5175e1d0c6de86128e87173443180568e4304740058b0f1662173402682610e4236f44b5472194a6173402b886318be00e443580e108be11744d08f77118a01c2309c8c10049002e0228767001617348fe400b8b9a041c568805714a60474309800b1341184e02691728bcf105c3ac45e5820a049a2bcc247144114d60b583fe899f12440ee86f2898716c46ac89930e92257c24881dd00e2189c05f88c486d30da40f244bb9c860a8429a443f915e15da1e5cc590c7e38021b4c61d11f10a2e0338990824f0a2c55081270e161d74145850f105608041b4845923aa397485a819100ae097c76b843f20490da614581270402220c385875d105641a40c8825f1dae4094260889b1d75049e1458aa10a1e049c8ea8133820e317c02b41278516049c25d8132824f20ac08391c9024e170427286dd0ce21b7a099cb6b1b5e2dbc1458369020e21ac3e2876702650da6550828b9056457c1b4828b0b820f2c5b584c30676331444b44c38a1e457c4b58b3887970a2c287915f16721c2c85a896a8517015c1b4850f0796366c5768b470ece2ce4415828b14520ebc1998fbf008a2c0c008839f009604344d4428b80ae0da42878b650ece2ce44158d3516520cec145870b1bfe0be60c88ed709ca0be2145c0570a1e2ce45b28d3516520da45b58dcf05162dba1b4c50f07962bb43b3915f16ca2ce44158b530c2632dc1b443cb8ece20ac743907d07961c2c02280c50af209440c88b2904be36f48128057087f13044fc8eba879747945a98b4716ca143c8af8b3916d6041c8b4894d1eea015c92f89a1114e116c22f845d043a261c4e286f30c4e09fc6028fb4818b1c2c6ff8ca516ee210406280fa8783365481a4369962e3d1492f8dbd0e42009219bcf3f00210a6e10b826284ab1c3c261872e84470cdc85740d58f72349a026c04d028639c406a8dbd008a30d4012404d8446050c34f8e711e36235c14d83cb009a0ce42728753099e157c12a404d87960a6c1e0882b11ae211c45592510e8601342f385e90abe19140179151013a2dd2026c3c10bca0da4026872d1f390f2e1e088230d221794894843f0e4a410214dc82b066a10b475386910bc9088e738814304460f2c415876b1d36014418d85c10d3e0a6c40084e509ce01e4338816684470944111802489a3208c49b42238b82050c415869f076a119c180833b05be088c385826305f610141fe8171085e3e545c843fb92361bca0a1c1431ce10b5e07080e912fd050e16b8025028613447cf83fb04a2161e08385c11056474a268ca1905ae009422d8e5902860b5c01283fb808a3d3a0a1ca1905ae009422d83fb10561db42c380d510820f2412c84d11a9a050c3aa458787720fec3b68a1905ae009422d85c11b62014412b85870e1a1fb23f9c5590f251fb641587b1004a209c685853b2142016a2c3c76d1b6201447cf84d11cb20ee43b68cc10fe640fa268cf9f1faa1c2c8ae42d787f620ac34f8dbd015a237419d82d70fda137c83e84d1122a0ee42c349158d3e20ac1fd8dbd11ba0b5c3f6907d09a202b426f85c1060224545d044d19b7a1704056802f1a5a19242c98bcc85af1d9c4158dbd11ba0b5c2e0830109a224561d78f9f0e1624e2268c82b1b7a41f446e82d70b820c0442384d104460322268c33b0b821a7c48a858f199e192440085e709a2309406c845906fe1a5c3174915867600bc0b8871500210b5e6de833b015a20ac34f876d077236c44d1805105ae00bc8788587939e0e2216bc5c10c9220042c382d691bb1704056869f1df6332435f87ab0542284c29ac79302e214e419f801687f720ac34f85351f3e39c446e802507f636f246ec8dd23262efa29ad06911ba464c48a85351ce1) (q (ReplayFast.packedGroup 6 0x3ff2158c04b00ae2d6c0428835141a31f4505897b140a30cc1d4833306ca274420380db10a2214c63f812f0f32043436586c91e3e1354437845914f61cd20fec3a9066630dc25281fd037e026c5ba8385105a0a6a0c3c3a9066639ac57c82b11d0a081c1b280db144a08ac57186c708ee021402b8b5b149e15040c38b3d009635b45058a0d189631f4734812b21da04bc15e81ab03ce181c47c42b187522be420390e905622b8c30480db0a82061e36385cd08ee021402b8b5b167a35b40258a0d18fa04bc095811119d2061c3368b9703cd182657185410d8e17341d4808500ae2d6c52789d104562cf46b6804b140a282c5068c33189631f4734885119d20afc54f8750856307e430580531b41021611982b1010a2d240548b2f0722015c5ad83d915c60e9452a8af887b307e430585171b4243a448480528153015c5ad83a107462be4571833301510216119805716b6182404283a507b62be2042cae30b9a0f1c59e8609056207e4119833311ae2c7c52781ff140a280c60c8c330e92326485f8c87210222241dc80850c7e187c2bb89f1082a214c428864b07b21bdc34f8d830faa21aa042c05710f207745ab869f0e161d6c2b080d5010911e63e284788c13212c46b85cd04660e4402b8b5b165e0e841d18af915c60f1c1208f3f15aa182406d873509aa409a46bc2b104660e4402b8b5b11ae09046dd8b2f07462b8c30487691779235e02b8b5b15f20e941d08ae30c1a2cba451c40711ad0ac602b8b5b05622be41d08b2f074a2b8c5aa82330722228c20390e911ae2d240ff810109ce281487e8c3302ea304a46bc6612489228e119805716b60ac457c8333074a2b8c5aa839110960d9c7e880db16923a9445181fe856308cc120805716b60ac4425925f1872305a158ca550467015c5ad8b0d072e0e6c57c82b1161a015c5978b5b04662d5402b8b5b167a20c450280071ce225346208df903ba2212158c05716b60e74571839b15f20e5c59782b1000e2c7c233847c91570bb455342eb963e001c158ca0503fd08ce5ab902b163e001c5cf41b580ae2d6c1a28ceb048a2cbc1908889056217dc729801682fb0f4c119805717e22d6a0acc409064e256c4ac892f127e0d541f291b105d606d405c817d02b108ce119818380ae2d6c1cb8b1f064e10245028c8106aa283c454893f08ee046435c8485090e46c40c1887701723f1a394c72911f108ce6348b1e8413015c5ad8e49149e0b0c2fa890512a608cc10487071f6d226e02b883516b510a6303895312922dfc2144897906a280c6018ce312f90d061a0914890c72d4c5a88ceb16590cf6199833d1db1211e26f8d18907b39d4156437f86fe2ad2400ca0d138e12f44ae889e807f31dc25e803e8ffb178c28185e90d221cd2293ca7d175109c632d8526815b334c5be841d04e23cd41ad88170652189c312886b02fa15f40564733938a286c6e386cd109e214c399854f11491db61998e568e07139c86b46fb8f6e13643ad8243145d1ba6556923a8a4f26bc50d8526891712140d6848a8dbf1da472043d987b2195c3358a4f13750f6652583d916911b7638583590fae20f235fcd05061a107c22e836909151aa621092028cab0e9478b460d83f20eb42168467111212a2304c633225117ae13685e48b7b11f430a44c78a3a195431244bd941a271c79143b9875216a42d38c3717e5016643f8058860346646f641d7864241c20dec4a50ffa12a20bfc8890ed20c844eb906a820f21bc435847723de0cec22c8345109620ac1368f4b02fe192c3288057020e17040eb83010bd617cc263912f0dbe00bc6ce417f90d611dc1368f4b18d206f40bf8056837b11dc13681bd03af244c08341bd90d63d2c20e81bd0f8e2b9c0f08d96837b21ac7a5841d232a365a0bfc86b083a002c0de817f001203b60ef8d968013133c4668cd3143e271c50d892f083a02b4004832906aa35f4076417f98821f345b340ad99a628544af886f08be077420e84cf0d6609fc2de86270fda35441958156806f199401b405b9666002c596826d068a20ac595817f0c1a014402684f703ae015c056802504a20b443b689a10c0a21bc3f7920f021a0ee422c87c504ae434c1c480fb0a76016a056c26d03ae015c0568b3283af09b40058b2d02fe01343068add16562ccc59890151f9e25347ba89a103ae0b4425dc1dd113d05fe5958b33148609b459884bb00ae1a8c25e876f0b6e40544d08c33130e05fa25ec26d16621a8c79344bb935a09b4599804f004a02b60058b2d16621aa419d80ad0b8220ac35f8cc90dba2a044df84bb1f2912367408c5e84db2a8413643f188be3f521efc41d1436334c428821507b319744dd43c18c1220ac33991c90b8227a468385dd02e109b60058107169a12fc3b3800b15ee2d2459686c71f1a2b847178b3b1bee3dd47fb84f7009626944bd8c3107a90856248877f0c7d07d65a68ff71675037e6a792208017037c1ec800a83970a9c67c41a183421bea0aac1ef022e052206fc7670016478c7c684bf02aa015c32b85b10dca072c51d8b0915de2c1c56c804b0d6237dc3748c6903ea037c10a8993142a356442784d509ae1e6475c872f16221bf47ba8a96842b1ac44af8c03099e189c13f815683eb1ac410e83f107822c420e5c0570cae16c40e581f515ba1ac46738801132507d632b85b107c6) (ReplayFast.packedGroup 6 0x2a20cdc70b23e21d7c539412396920584597812315f22954586817d163e415c5ae8b3d0d8e293c0cd8ae3076e07fc6fb8a0b18ee25ec458845908ba39845ab8f75046313dc0edc63f148a0f520cdc161165e2d240918af914aa2c3402b8b5b02fa2c7c82b8b5d083a2cf43638a4f106a33ac7248a051416283c2148555190225ec454845d08be066c46d87510cda18fc86482c3137231641ad8969024a38d20cdc41d00c2076c77b8e2b219e0ca449289010461048e0b08b2f00ae2d6c59e8b4904ca099c586844715c620ec5028a0d186631f40cd8b5d024610847f388528337058482b86fb146a04640cd8b56888f182c1d684468247015c5ad8b3d1066282c4bd8a051866099c586833302c22cbc5a486c7149e048c429884f080e107c7e88ae3009611e42e7806712d226445248e3488f3153c2a991b28247015c5ad8b3d10662814619833302c22cbc5a486c7149e11e44288407083e048c7e8894b0aa246cc57144799066283c4548a0b189621342aa84290ea219b422f90c9061a0b0c23c426780ae2d6c59e8161165e1b1c527817d10662c7c5028a0b141e31dc82b8c33189622a45ae8cd3171222c43cc855508ba117c13387510cda08bc864830d08f326f473488fd03c9099e20e805716b620cc50788a914162eb45028c81149e1aa40c590b706b617f440a832b0456099c78c8b5712221d12214ca05141e10a461988a905822142214ca051ac230cc2a1875087a303d404a83d0874f081455340a981522c3211ec5bb1311089e1d9833b02f503360ba807509ce17cc8658f5b019a0ffa0bfc3c71ae105860b0817f0fd208f45ae82270c960e9c40f8cb2874f1a7c6088160847b1fa43f588890f7a329c613868d03ee12ac37b8305039e166400b4227810a05fc3cc805716fe2d6a0bfc17f167907f64448e450a8905fe0bf823c836b0c841d3417f82fe2d6444481610f8a015c5ad81fd161a11dc3638a4f010a06d45ab875b149a069c0f8886b10661a7c5028a0d1866001c63e8d99163e11ac76686f71022192c190831f16fe214c57c8dad0f36101c2128b490b0a12a447b81e71f920ecc57141b5810a015c5ad883302c21f142ba417f911205843e2805716b607f45868477149e1dbc7d0870d19922d740f88085106621ac502869f1866001c58f846b1d9a1bdc3258853080e109421184290956146c2a087f1063e06d4398416183fa2c3411389ff16ba11e40bf816116b21e943868233140a001c58f851b19861e3c504807b07fe0d0c5bc873482c327fc5ae8233093205845ab822708f205fc57c89ff16ba07f45868477140a282c00384a5975a082e88a86ff09f63f546d781bb113d0586113847902fe2be44ff8b5d111207f4586805716b61d6c5268807101216a418f807904162c7c0b087531e31126602b8b5b13fe2d74113888908f232cc0fb84ab0ff61ffc18c87990ede05fc57c808503fa2c341058b7f163e192c37b869f1b5e2d5c19d83fd1c4638ec00b8221213911e64ff8b5d03fa2c3423c85a920be0baa23cc40708f21e644ff8b5d010a015c7248b5a88f3101c4ff8b5d010a222402b8b5b100e2034190849f15f220cc6748a0b1406192c5d687490dee1a7c02b8b5b10de293c3ad8b3d16ae26d46fc8bd5193613dc40985bb036e144c3a2430191120c04613868b0b521ef437b849f10190c0644482750602329c3ff8e1a860316a44448cff0a8a20141f9427591120c04433881f194d08f64ff8b5c80f70a9c150807b002e14b46b3823c8467021444d422780ae2d6c0fe8b0d044e08cc1cd839d16ba2be45718c3711020c842d3919104ea075a113c1fd161a015c5ad847916ba089c2d382f7163e0ac60038c28844f015c5ad847916ba089c0fe91910f320ac223cc22708b211e48c88301194e242c40f44798b4e30da17bc4690b8d089e11382f703fa2c3402b8b5b0642169c40287ff15f2005c67f846b16ba082c58f42b19066281461984672499089e676832115f2125c249849900ae2d6c0fe8b0d0df21bdc1138b5d1d5a28140038467163d07f644482b1010a015c5ad83b91066281461981fd064211e48c8880f094a1d8c1de890916ae11640fb8fd51c862d620fec05716b60ac4042883314061d24505897b18961b1c57c818703fa2d24571857916ae0f1c0d78c990c132cf402584f70aff05cc3e9857f10d915e641682b103fa2b8c57c805716b60ea4199875b0e16253c1158b3d0af2440a1dec321077a129a23cc3bd08f1129620390e910a216a43cc919085c3032c15142b196ba086c1218ded0f6e387a104c05716b6021441a8c771096293c5aa925f0e6507f60c383c700ae2d6c0428187169220d45028c19041207f41048057030e0ea4425864b24be07e444483b90ac233b4254420980ae2d6c0428187169220d45028c19167a42fc57c8a030e92282c6258c33068a293c20388a310a2214c5aa864b0cd632648408209077215846f8869f112e187c4358d830f3a350a0fec5d501b6081a0c3c3a90666021402b8b5b1cd6061c0fe8ae3170a45d411d8a25080e05d430441fd87520ccc7358a2500ae2d6c042818716aa2be459e804b056208ac5f284a5106a282c6258e6905c204745278541047605d40fe860999d2192c2738cd483fb0c241a28477080e0af40fe84270b0a15bc6e986f2894b20d45068c7d21da))) (q (q (ReplayFast.packedGroup 6 0x8f45ac405782fe2c340b08b5d010a2cbc02b8b5b01522d54527810b883a0e5c67588351c92199c3328c770f3a22c42c290c508ba042a11ec0a916aa34a40b080a900ae021444582338f8a08363d2870d0f221e3c2ac912c838b1c6c86a418390520cac11e417d910e030a0b0c0a91ce20582006ca99049a08340068d0082c305f45ab817f02c22c7c437886b1b5e11643e28b5906761b9c3d3870d0f223d5403d83ff20b6156c048ce4b0ed202420bec17f02c22c7c054817d08b20cec738886b0f8a0d8438591f10306172c15284d88313470c3c7417f810a2cbc0548b5502fe2b8c0f0805716b60e8c52790c5031211740e28b5d106a28145068a0f18ee30cc4e388a91912063617a863f031a371c7a38576838b062422c817f068a058458f89f318ca11e443587c5005e071440d882d16ae36bc5ac86e705d5071622c8161163e31941a289f3087205fc19a81c5071e0eac11082fb04c608cc0659091030647c2119cc6507ee0ab438582ea838b0d9c1c480cb038a410a0c4c0a916aa021459790c502fe2b8c0b0886f10da31ac119818916b908ce0428b2f01522d540f0805716b60e8c527883520962f645068a0f083e271c454848905ca063645c90c71c3906260428b2f01522d540f0805716b60e8c1a2884b106a28345078c7d138e22a4244848705ca160c15e8923128e262c21580630312063436a90b90b4505fe0b08b1f066a015c5ad8085165e0eb41198af907421e2c0bf8b5d09fa060c7e8810109ce101c7a885f289fb015c5ad817f16ba021459780a916aa43bc5a4417f875a058458f878b010a2cbc02b8b5b04662be41d0833508721f04381836721b22d2406d864b02fd08ce12083ad02c22c7c27e8a1b18ee08cc5ae851b8872305a27ec161163e0cd46a2836502c22c7c0548407087241d45ae42b788b621dc241827f0b0a0adc7e644f5875a0ccc64785c5176d05860428161165d12ce22d904918d1108e206904b10dd0ede3488725107d0cde410844909ce13d2188c7110e16206c31989cb075a0cda0c1c18302e9082643284070b7d061e38784b28113219466182a11bdd021e195871e810b02a40428e7103b902160548b5500ae13f45ae8b5b010a08245ab8835140a30cc0c38b0d010e38cc5278b59006e366403389910bea249c2e7873f0b0a001c58f8a0d138e280c3a48a0b189611dc188810b01121ab4009886f0da606dc81585a315f238e473d410b8a261aac3794087830e2c3427e8b5d00ae02a45ad8085041220d45028c3316aa293c3b78e330a36042c42884230bea27bc04383b7111a22da1dbc0a916aa1a9c0ee40878d5a021c435410b815213f42a1925f0216061c5868b5d00ae2d6c042820916ae20d45028007163e1f5c3898f5d0f321e3c3ad8559076d150e1048b57030e2c3427e8b5d00ae2d6c0428835140a001c58f87d718661c4c42788530f32101c3c78791055201ec151451b89fa2d7402b80a916b6021441a8a05141a271c6198b550cca213c2a78e710d99144e5028c33079a21aa27ec47900ae2d6c0c38b0d09fa0e6c57c820916ae02a45aa886b129a1f1422c90b31046407227ec4fd18762d2227ec05716b608245ab882d08f225c4275886b0f8a480223cc0a91ce10bae03d8f54841302a41048b5d05d639c42198f251b5e2d62175cb3d030e02a458f825108f208245ae82eb16b212663b4920a88f3082461d8b5c85d7015c5ad80a916aa20c45058bad140a277c37f82510b421f1c54c8c151faa21e46e982650f0e2a9c10684f113023402104c187161a0824175442985da227a1dbc73110160c8412242358f1e1564405420980ae2d6c0548b3d16aa31041e9847702fa39c46948df905e222120ffc1dd1001061e0ff8b5d068a11dc0548e71030d07fe0ff823516b107fe054834508ee2d5435381ff16ba061e1048a55030d07fe0548b550d4e07fc50187491b9e21ac5ab87c50eb61c2c053882d0e9e0f1c69c429f8cca1e6c5bf424f8f3a1054724423588863c920c1c05716b602a40c18b5d010a20d4501810b0b5a2d6478d82348307015c5ad80a90b5a042c5ac8f1b18762cbc11a8a03030508d60548b550e92373c437860116ae116408689fc830720d45f88b0d104a015c5ad83a107462be411a8ae28217042c22c817d8152093a0b0c0a9121e2d52085c0a916aa042c58f8d2b1cd9042e0858b5d0f4a058414f823b1c0a139c7f0416182162d74586817d18762cba085c05716b6021461483d30e3602a45aa8007161a08ec3d2873509ce4614085411984821c2c42d875f0e6215a486f40a983062d6408c816101522cbc52781ff140a280c6198c991bee0d2e48e841f1ee1060e08c808500ae2d6c66b816103062d5c3d2870d0ede0464042805701522cbc3638b5b149e42b41db8bb9161a334c5c4866912a62e2415f841d106628145058a0f19022eb44548ec7193e122c27d834a876f04640b08b2f00ae02a4856818316ae02145ad86c7149e2be44198a0b1406283c625897b1152327c2d78c991bee225c30486be83071e94386882d0fae1d6c1e492010dba16a427e412389da3c6208ccb5d0232058402b8b5b165e0e5c8df8b0c8233058409190570231048e8df8161165e015c5ad883510de2c3482b818281532d24054812284cf3bb4273873504760d8c54740a982c22cbc02b8b5b072e) (ReplayFast.packedGroup 6 0xd020e7c4c1228d00ce01983ba838f0e447398b07073a2b7412c83c5022e03bc0e781c721e2116441283c90ec613f45c543c59ce60abe26f8360838739cc0e18397055e2ccc1b083c509bd0abe28e81c3072e2cac4188a030e92282c5d68f890fa214740e18397165620c4501874914162eb41ce84f71bf2337440985bb07f20abc462451d83860e5c50c450f8c8a015a0e1cb0903862c3c1c88f630a1e2c4473983911df229ac437450f9bf2043481741c39ec639cc123825922ae2c2427b88311416280c5d681c28a07192402b43c59ce60e441cb839d15ba045c1e28b3304b20f243b18b8b21e20e144128459038e073c27ecc5f0b1e015a1e2c397073a28640d38b2b018720c427b8a030e923e1c06187d10fa60f12004c0091d11134600485bc87a300241e844bf8012218a25bc009229d005600480148107002404144898012344a23cc009096d10ae0048f108273002409c43fb801233521fbc0090ac10f3e00491ea8163002405843c780123e4a002c00900090f0600486108777002458043b580122d8a1d7c00914bd0d460048b36868300245b642fb8012222a17cc00916e10b460048b44857b002430b426d80121852100c00916a107560048b148267002457540ed80122da2075c00916c62dc45a8866114be453c06f8c69047a03ac02b811f083e03b403a85410a6615dc1a88b691eea049e86281dd0c7d047e2d7866110a6365c50d8a1503c207644cb88a7180617543008fa3020b077446240ed801211dc09c8c231de903ae2d786610ede431443780eb113a28544e08d8f10a503ae3308c69047a0cec4378459206a1f1437381dd1eea0bac4fa88cd01d61c343d2885300b6401a06fc42101d9031606f874e80f70d0c29a405b8f2201ec3c7404d8c3e27c2022cb19160a2ca4675823c804b05d46e040098a1e0022005c4f70b6e35ca004c009004a01140058251009a1d840629068809b041400580450012049c0268ef900120094634805a808b002c022804d023e0024907411f820a049c005804d008a00240128345023e47e42c380570ca234d45218b2b202a229c399411f801601340048eb70049002e2f2800b001200941008b2d08b6047c58580450265047e08f85e50016080459685eb03aa0f3c57041d58bca002401282d112b21d94206845b023a0e54242830900a2355a08fc5e5001608042f5811f0b722b8208fc5e5001608040048025165a2bdc1368b0b05a2256459d845b081a0e4c242830b090e26841938a4b03aa31ac47d88ed0d6608b406e811f09de1c7a136c0450bd508062f286ef04d906b610c91fa83130fec14a4161965a1934598414386861e2487340d78ad615743c9400990560cec00480d70b82331406b833b001220ac2e0882707821c2c4e7870f0e2205c45fa8a8d09a1035e06b85e482231c6c1a040d78a1e035a083cc331c21035e4258009067620ac06b87a50e1a3154755823b144d035e088816101ae2d845af81431b5d035e02b86a30ca204440b080090312295406b805b083a365c317847f020d062602b86a3105600243b3907d02c20cec0c483af1f7e05d40088a77005e0d9c21b8eed1966139c2f9856310d621bc3e28459101623c41798bf48313058402b86a3105600243b3907d0dca035c083805a82c3002419d882b0eba1c2c6ff804505f1053e7088851161e1074598411195420022056c97b02e500266de83d3020a049c00580ad029e00240d68b0a8013053c088882b1b7a002417d8189075e25540b08d2d108506b6093800b169a11dc7178a4b00ae09b492f82bd1695053e4158dbd00120bec0c48713008a1f5c7ae8245144d04460828127015a36f4004800b1c5e015c088800b105601142dc876116162d2c47284eb0c7904461dd882b1b7a002417d8189067600444e58719104e131455e40ad905636f400482fb020a049c0058189165a0ed416f8c63015a272c38c81110f4a348a088c82b1b7a002417d8105024e002c59683b518c602b44e5833b0e32209c2658de30fc63aea056c82b020a049c0058b2d076a318c16f8dbd00120bec0c4802f067e28cc131400987a636f40c481050012049c0058e2f015a080458540ad87a636f402b8189020a049c1e3800b1c5e00240568b4f1b7a015c08281270cba06240058af714960f4c441884516762b840258399022226a481a8c5f00e21f3c3e681ad1342227c61986a5171104466de8057024e197432d818900162bdc525882b021a043c088814f1b72033a0a7c6a51712286c50a892f114e300c5ea8899099d02b60058b4f15ee292c0a78883108a2cec570839f04022c2c6708cd314362854453895f18062f5430080ad045a24f2100c883108a20ac59d8b4f04020ebc0b08b4d1c1a04346c24009824e002c71783c7169e2bdc525805724be2d2c0a78009161601147058b4c829f002c533400999a60e4c50a886b12be1f3400486270c4a02b4267814f0a420e2e116872285f7172c3d8421196be08445a64189820a0622175c77f099d0af620e886b1b2e1f440ef800908fe21ba0c4c127001612fc6de89ed20d2049c005876b10d603143e28e0d0e1a166c3d28188849b076422f8486805700a4015835a847b0094593417f8a4214744bf416186660e2c8668010815317cc28184e70e5a3812042ce6d066a2e643d282670f1e01ec6bc405780ae)) (q (ReplayFast.packedGroup 6 0x44e385875b14e647c2082c2430b55038e1da832706560572024c04901c6075417c84b7008e0d443cc8c6910d608f4004831109ea43643ad80d481c712dc19283b50f320d14193823d129a21ac22c87c500120d84416875b1e32168c15240df8a9e15542a980e28177019c4f587a2809312dc0238351076a0d041d780df13760d0469487cd024d011e05d817f008e08f402482f904020ed4330832703aa0ecc197811d102e20543ba89a11386374c4ae8817096e04143004049847a0c9c0ea83b3065a0cbc100811d076a0ebc221892d043613d406d823b009212c439188d5096e044c04c852f0c220722089c8170c9a35244c9874912be3cc431381b10225011e05d83b506821e6423383b3064a373c076882d0eb60e242d1804682ff02ec40b83b506820ebc3cc82c9059a106c91181d506520cac25b863310ca0be43ce865102fd18ce05d82c9083612dc82f8a2d0d7d106e192823d064e0ecc0ea8e85020243a487e84e7151d0b3616480bb064a1704166823d064e0ecc0ea8e85020229fa166c5c10592119c34142c981760c943cc82cd0c2a18f4164823d1dc60c9c0ea42cd81760c941a082cd047a0c9c1d981d51d0a18cc87442cd8c9602ec40b8341075e488c0ea8329065612dc16689b105f21e740bfc41b05a226ec0bf87010c4a2a6c5ea42cd987609be0cb83b50c8e28b400488ea83f71a8c39940bb88ee0c941a081fb04de0b34325867f0176370438ac0ed096e36ba33fc3a91cd62894319ca2d01da18f425dcb9d05a10b361d482f908ee0c943cc867f059a208405d8e6b02ea423c51240bb90420d1417c8133076a0ebc10084b701761d6c2cf87331386336a05dc2010f3220845dc83bb02660ebc05d80ec859b0c9433f8dc101da0f6c1dd84bb040204cc1d784b701770b4440b8815059a087427b824901ca02ec319869289770ea425d467f87520ed432886610402170425dce6b144a139c15e85ec84df07ec17c83b506820754193823d04de12ec32886610402170438b82b30c8628b434f867e897709bc0fd81d5064e08f417c813308ee205c1da834109761c5467282010b821c5c1598643145a1c7e34f86be8e2f17047ad82bd0bdd1c561da83af1832265c4e18a1b1e1e0f341a4c4b710d50b8e28c864084df07ec0ea8327047a119c17c8133102e0ed41a083af0c961c541008cb5133230644cb8c4b1386286c4ae8f0f10a622b41e68407068e0d244dd886d054618fc4cf82ed05c60ddc13783ba8e2b192c0ea8327047a04cc23b8325076a1e6425d82c988ce18f431c905f056601e41fe82c9053a061c0b844bb86560ca419382f90f3a205c1d786a3083605fc312898713863c3c4ae84bb10dd1bbe70580ec8c67135c557441b85f2205c7188a1510d60b1e4af8d0283f71e640fd823d064e01640ea41fb886621fc42f41d982e218cc3878826831f119c1fe82df1942129c11082c682bb0d141a883af1faa21b48628c6b10de1b5437780ed0f9e0764351857704fe1f7c0fd80e9083605740c789588ddf21b43e786ee8e07184403c46fb98e60bf40d646efa18a31ac37946e58f9a30fa36ec45f08ba2b3436e86a30d561d0c0ae46dd81ce0e540f0845f08ba2b34672808f0d562674013841b117510fe21f886a83f70d440ea83af10da31ac36a87c50f9e07642bb867d03f51b5686288af10d91b2e43f8c1a8d93217c42e8611184d1b1643f8a2a8d7f19fc1a046bd873204ca352c6a506a11aee22d83411faa03b2354c23d0d4b116c350c94d0769072632081c900ad1a661a086959b9e03b2346c6150b821a0e19d83b50682373c07691f10e2e1c540b88bf5151a190a340c3511afa0ed233fcdaf01d907660ef81d912f919f60ea83c706c20eea33dc6ff12321f2a33cc41f0b0919de83d883089fb0d141ce84fd000e2bb2057c0af108d19d61939162838f20b438b825f144106e659581c3160e0e741e381c71666216436388311416280c4bd8bad0e9206e440984fb07f2076c339c6b91f3106e666e88a11fd206e480c81da8b732cb42d78ebc810b1c3404240df8cce037a2b9c75b0b710dee353857280b7071402d40a98bc602a21b8c37106f507a61d681e886231c3c188464980e63a7a30cc6190d89191e30c86988c8b186434a401d8c32007200fc619003d172e30c85ca8a7b186429e41778c3205da02bc64700ad190632080568c87190c02b417182e2015a0b3c16700ad18f633d80568c7319fc02b46378d06015a31ac63900ad058e0b1805682d305a402b416f82de015a319c63700ad185e31a80568c2b19f402b452f8a5e015a308c68100ad182635e80568bd71aec02b45e78cf2015a2f2c67700ad171e33a80568b8b19cc02b45398a72015a295c52b00ad14ee29d80568a6714cc02b40998132015a2e0c5c100ad130e35884c2881f0c9c20745c38056236a2dec6a10c79064638581908b731e9436e402d881200b22d1c0211545168620a85e6898f1da48e340a9889202a21bfc5b1098d0dee1bd837e8b1f0e9463042d780520b5a2c3c0fb105d15e607d8eda8003000449e401b8872006a2bac83105f115a62368cac86230ce41884227986e089a1ecc3bf07b10b2e38682ca8033207400c4471867611c22b0c3a916e915464168c968a87170c66642298e2208a229acd11075d1476385924689fb459411e43c5a1ba) (ReplayFast.packedGroup 6 0xd0414086f703e2127c21f4281a0be119c19d888905fe126c6318281039a12c63ad8a4c85ff16a4655880d176a1d6c3f2421fa0be16a421784670676222400f82ad043e03241c7849d0236073437b401f86320bfc406401d80361e6436582f9065a119c19d813306820a8c1fe801d063e0c6415682210962424a00ec467111212ac0fb81f1003a007c258c82d01a303b437f85b70d62102a00fc4671112129c1d883bb095607c40fb843f003e46442d4807905320c1c12388090b3a1d6c07682d10dfe32a200fc09f06762a9417f838f0802007c068443f911204b400b87dd083712ec076440b9b6e0b421f9c46711120ea42168bed094e090c11d8319055a2aa21f8c5c70bce2f744448e5310220bdc1f943eda386157a1e8c5a70bd61bda1dbc16f0c120ffc412864285af1c1416b439f82d20d6e36d8170869304cc1008dcb05a10cb600d888906820ebc3cc87c500121d6c5268809100e069c18f85a9115e01e40bc89ba864b1da4444832103e232ac2fb431d99ce075205cc0b90bb10b3626488c882a31a7c32140bb8b6202ec32c8151059a25044d783ed0ef618aa16bc70705ad0b362d88f3712521c1c3bc8777116a250a164c5e510b90a1626a8ba284f322240eb87690642255c0288dcd06060a1210dc0fb07a24842005c4b700160b4206fc62519221b3a024c2cf101609e4327401b80360d04024820101ca037c0ea870b0f321d6c39784d5043612dc2d78d59059a264a10dc3b50f32193478c823b04dd065e19a843921b21bec06a81970c89037e1a0801b0092086c1dd82c901be08f2182c5030c8615744b940df84020ed425b85af01be0b344c989c1125648fc1828d590d421b347b9886b03ba0f2c28387711ae50c161d787990c96198417c80bb0d9629441a842cd91fe1dc443542c98436013a11bcd350479086e072821b0092080400d83410b5e1e643af870b076a1cbc26a82c905f2198411b8f7a85931d7c38586c521ea1f7476842378ee234a210dc3510f320124072851d03aa1d7c3858201076a0d8426f80e30e5e20b412c8b77098203ec0218587071e04cc22c8df31d6208f20ecc76901c506263b488111b9a202418282ff08020ff40b488230aca131a0b5c46102bb187c00a898323c101261da83410f3201240ae86950eb6023c0b583211bea2dda0b5cf19047a05ac11d825082d71d6c0478a2d047a094404a90e9040d0576024879901ca0416516875b011e417c78c875b0e16119c4168a830b4606b4200816b02ca137c81980792402162416740e38e22376a066c2e90311023e38784e50e5d0126352815c808f1da40ec401b8682011c0248133019a0eec04782c9020a0d441da81e1102e0ebc10d845b08ba117c11e801b01c60be43ce8237138630cc42988b9084210fa11bc1e11f51086e1a8839f076a078440b83af043608f400d80e305f21e746b184210daa15da10dc39f076a1b0417c85e31faa3704076410585920d1404785cd009204cc0238351019a0eec1cf83b506820ebc2aa8105047a116c166823704350b361cf81e121923b94243840b0175086e0f0895b11c204bc36a818b119602da082c5550592023c02380cd076a0d041d7879900360be417d879d0cce15dc10d80ed1e3228b43ad810484370d447ea83f108ba086a164c08f019a09440aec23d02260396004834881c71e642a0854f0aaa15243cd82f920b6219430a86a30da23244312408f809204cc0238351019a0eec1cf83b503c20d04100808f03aa094407380e501c6153c2aa85531925039616182c52192322c1ad40e3876a0d4451e832b102e0ebc05d86630dba038a047c0490402011c1a881330f32057411d808f0e161d6c39784d5102e0ed425b80e50c9a09be04c8dc081cb2e942e9408f868203b47ea800901da05741218049040203341dd804706a20ed40998341075e1e6422c845b047a039417c808f046f012c16840e5a1b231940cb88eb0e05023e22f845d073e078440b8661011e03944dd821b8c7e1aac6d7415d876a1e6478c8698819b0124099804706a2205c1da8341075e1e640ae879d0f361da40668201147a19840ea851d048203b439b84d50ba630644cb89c3143625740bfc88f1fa903363b4879902fe03340ecc24117720edc39b40cd82ba05fc3b4804710960bec1328351009204cc40b832506821e640ea813906520cac1ca821b046e08fc164845700f2139c516872f01da206c7ea845907fe033413781d8859305d43cd879d076a04cc0f083af02f226ec2fa8701124e12c486780f902ca256c06c88a7021a12dc300421b8ed20d040c38f190e620b6407687111ece3f5418e831708b201e40b28bf482ff08f41938a5503a9057602480470f320be40ae817f047a0c9c0ea82410bc6112460b87fd220a323a0bfc351076a04cc0f0876902fe136416c82d101da416c432864b1b4618520bfc3b5068208fc6f7886520b628b40768fd508b2382c346415d85f2011c1a883b5009204cc0f08817075e1e64100815d03aa0c9c1ca80e7047a05fc115823f04362194203905b06b615044998c81183e256491f90c90175086e3258acd0d4606c631b870282ff0754100813306a205fc82d86de82ff0ed40bf84b7159905fe325864d0ed21cdc39884e30ab62084388817100ad057617c804706a21e6428e82410012146c093cd3b0479))))) (q (q (q (ReplayFast.packedGroup 6 0x12c407686ff0b4e01b20aec1370402057c00d88891c9e00741a087990dee07f41dc85a705f230dc196815d00da1bfc076882d0eb62e8c78c85a3234a2ddc280415d91121bdc2d38c370b52393c09984ab063201aa09bc15f003622242e6813704aa057437b85a7186e12a41d9847882bb04dc3cc801b11120954433815f03ee07c40fc8133003a08f4258827508da30dc24b84951b9a169c8c887690b2605740ea833306ca0d3c51242758b9a09d40ea829d87720fda13ac1f90266074c444886705f2173400388df04ea1bc426883bb1f920b4213ac1f9026607dc0e988890b520b4403c8fc9063e490c1dd4255826e17340af801b11120d0432582550bca37b42d8831f063a074c0fc86ed026609d414e84a707220ec41d483bb03aa039c1a4429d83e2137c07686ff03f204cc233823d053a46fc0ea429d8b62039c14e431d803609546f6831f0bca16c4325813711120d042558d25095e119c61b81d5076608f417f813301da039c37f829da23a2ae210fc8891022394c376821e84ab192c09b801b11121e6417c825505fe1d6c5268c3703e212ac254831f07220ecc1d4831b026607543588ce714ea264c11e895f06763e2c284425585f204dc00d879904aa0b420aec3bb0732039c168804b05f2001c20988df02b909561a080ed0dfe192c14e8255067a1f143f885f913a6306418e8467047a2e7400385c70bce28940ea431d91122f3c253813307520c7219ec8890c622e7418dc5c70bce01e214ec8890b52169c3768c3709560c7c14e807884ab03b41a086ff1112204440383190f8a1f9412a829d973a179a140c051063601e20d5c05104ae37320aecfc9025606ac1dd83271d1624c44f08bad068203b437f82d1050216c42da85b309c24454004815c8503039c1cc8674826f17340af801b0502169c1fb879900360a0404e829d05fe03b4004813684ab2224729831f04aa01e209bc5af05a217e409b89d30b8e417c874823d1d1a075217fc01b0b4e22243cc87dd0eb6201a14ec3410dfe12c407642818b9a057c00d83410f3230dc03686fd0dfe03b414081a30eb63c6406a8192850320b43ad888907ee29340f886f508f213447d78de30fea03ec19e84c1240101b614085af00d90a060af801b11120d043cc820105020a741dc90e90d0a28b427382d10dee03b450881f10be62e748a88642853b0804140823d0f32006c0ea829d0d0e36b413e82d51e310a760ea8201050208f43cc801b053a151413e875b105a2e8c78c85a3234a0b545bb8244853b40e484f428182be006c444905f085e1a14785801c84fb002407682f9000e0a04168406d8b9a057c00d879900da075422183b921d20be419683f711120d042e385670d622e8c06e8cab100e0c643f2406d880e057c00d83410f3201b411e905f08660be40da832d077609f4099801d01ce0e6432585c70ace339c358899d01ba24d4931873684fb16a4444822703f203b437b825585a204dc2e3406d868a101c61b815f003622243cc83d3064e44744c9892b04aa01b409981f907663ebc737831f002e115408b88bf03a101b60368e8b0ed20eea12ac5cd080e222461385a90d161bdc37881f909a204cc74583ba843f30dc255415f803627fc17c815f0eb603b43b483bb043e0cb4168801b08da0c645e781330096026c04f83410dfe1a7c44487990c3217e47f1827d1b0a274c100859d021a1714181801d070a08f41d4800703a9087e1a082d10036087c00b8b9d0bd5087e5ce860882bf006c1a0879902be03b43e387990036222412a8c3706820be40af80ed0dfe087c00b8319179e20441dc86d905a2075400e823d000e0a064e985f884ab169c2cc8806843f0d0407684bb0c11057e444870b149a20b42fd81f1039a30b44fe815f0a021cc20afc259205103763ad840a80d7222443382f9047a0d041d7806b08b230dc2d3881f0dee289403c81d3092e07543188e53000e1f743b488df13a603b48c48c1507760b4443a8f6504960e640258c670e7a0374488406b847a22241a0806b02be143c0bb80170a7e07c425586f7100a09520bbc8890b4e164c40f813a82bf222443382f902be005c2d3881f144a01e40ea8631000e1f744e980ed11260b420afc8890d8e07c4255837709521bdc0e883bb07521fd41bc837503aa0b4468c80070bbe03b2035c23d00d6057c00b81770b4e207a0afc88910ce0be40f884ab09521bdc18f83910752201403c81d505a229d400382011342023c880815f1fee34fc076406b911201ac0f881630aad01ae44480170b4e207c03c8e0900d618c404c91970c81007600d888906821e6419d84670d960be43ce879b065a007410f83b705460ff40b4828100f20c7c14c829d025a005c04c85990b261902140c4670676087c1fe82a307e6075436582f9111211dc1a080770b5206d400f83bb055a0a041109092843f0fcc0ea86cb05f2119c19d84770682417c0da83bb0502087c202802f0b5222241c4838f0936127418182ff0ded0a060998399075e206c41680ed05a21bfc27b804b0bf2274c4ec89db19022fa448b8b8709aa1cd41158ef70c1e3e920dac889036900763cc86cb05f20cb400d8341003a0a04416841a85030cec444828117761da419085691b990c0e18c830310190a0682f85a9068216dc358828123da102e07686ff08150a0682f85a91112) (q (ReplayFast.packedGroup 6 0x23c26c8a2d0e1618542e0886522260b5424e819510321f5c321923311ce1a5a01ac1df0ca600d229fc69f1ec62864915864308b643ea28ec14d0661146e437886b08b21f1404445178c2a1e9c43284f520b5141e0b88a8d17e9123e2478b3089eb14cc02b837986f205bc66444f382d211142f985ed01fe0af2268c6b1241d13260dc83a32275130638591f0894311cc0e84397872e06e224ec5c1033e065422285f2893717043218445223512561978722891f116c590446d88b61196915920e866f396490740a98152323c3478336889b13cc3578e2488933a843cb444580ae3c24321443f940a261c2db8c5f0d621164313814d1af110ce9078c5f245a2862054c44910ca441c0544337991e10e42f187c109ce0cdc22685f288370e8457d890f15e1102e297809487eb07e4305851687e706ec6e440c984be03221c3c735045634ca005c6ff00150ab629c8640823700841a18467105a097c1c3838f0766046a04fc021013e1d5c156406f85f201bc5b241a180f2311c1b3826d03410f962e3831b21d20c7c3d58181095d0db68e781c906d90ef629987948577195c15d43b7833232ca1bfc05b17190de60b483771bba05c21bbc53b0e321e3a1bac2a123ba0bdc31a9058869f14e417b4349a41a265400b80990c12190218bc5390c92265418b433d8f1e3d74299807882bb170404780e302b90cb64358d5d0d9906f665981f3086206f218ec1630c850c5e18d8099060314e42f5864085ff101c2508d5b10a50b763518651007d0b1e0b4805684eb0d141cd803283fb13e43804137a0b60ffa094c70b16ee1d7c8d2872e817747c42628c8509d2436452e406d8ed20c5c404401b80da1c7c00d406b914e360c168401b80da0d043cc801b003a01ac05d8d1d05f21e6c3ce80ed06a2002469d823d067608f416884f7026e04a20c9d03502b904a637f87411faa04a44e9845913be0ff4888864082bb05c43214137847a1bfc1d787411faa274c4ea845d08be277c7ba903502ba1bcc32086430402246c28c81950f0a0a5410181710a5e064c0c340d1801203441a0413193aa17e205dc06d003600241a0801d026221f417c879d0f3621f417c80bb01d904c6036800901da01ac00e83410f32217417c879d0f3602ee16886ff06a20ebc2fc89d5206a3dd42e0815d040101b600e8341026e0be4385875b1f7604c44e48239027201b42d681750132080432b80ba80db04dc7dd870b0eb61e6400d801d04fa0be413a820103fa01b430441fd8f32006c00e806b026e1d6c7dd870b04fa04c44e4823f05f207f404d81ad013a2e8c6ea827504020eec0ea83c7045611c4320869d047909d6385882d011e281a098cfbb0f32006c00e870b0eb609f40fe806b174609d45168a7300f20b1c0f58d3f026109d63cc801b003a1c2c3ad8fbb04fa2e8c04e82dd234a080409b875b05f234fc13a42dd8f321c2c3ad8fbb174620b41638b770eaa370432742c7905a13045034131811e04c213ec4df203a154400b85a71b22202a0fec79903fa3c6212ac75b0e1620b480e92010dae073c40541fd803a1e6416a81fd043e2e8a0fec799003a04dc16a81fd04020be404d81ad04aa370411d8275813201b632b806c84ab02742278457067610ac222421f8eb61c2c41684df203a48042a891a509fe406a0fec75b0e1620b40478a73140d04de3cc806b1a3a006a035c01d00361e6403585a703fa006c09b85e5003a0d4400486b110e2415c11e4137803601ac2d3801d0f3204dc0fec09f0fba1c2c3ad836110160b3c191413780360d0400e806b01da002409b417f8d62360a0afc3ad0f1504de37f82f90f361e742b78351075e04dc100815d13aa17e4168415d943605fa09bd0350b8901b61a08201003a0d4409b82f880d701ac03682f90402192c00e835100360d0409b85c7063605746698853189a07542038333047a090c215838d06ca44dc612415d803a0d441a082f9026e057435b86b90b5e286c50a899702be08f4244877100124474385875b139207520afc3af067610ac612816f002e0b7414c863f08e226ec77688d303a90576634823d067610ac612816f002e0a6418a886b0f8a0fd400441378b5e0ebc35880bb084226ec06ec1dd123d02ee358903510a60b1c50a406d840216bc325801d06a2006c1a083af109621f42f28ded203e0ad411e86b108b646fc0ea8409064e02ec036837f0ef226cc4a283e480db24a44d786270c4a05343b9887508b2116c8aa823c80d7006c3cc85c5206a1f14004882d17464694900401d803604dc100801d0d0e0be4196806b003604dc100801d1b5a0c7c34485c506821e642db86b101ba087c16a806d0dfa2f12035c01b026e080400e82d10b8a0d0417f8254803b04dc100815f003622243cc8e4f026600740ae81fd08da30dc24784970b4e46443e2859308ca01aa0fec01b02ba07c4444815f05a20d043cc81fd06021b2426f8255973a03b20fec1fd06821e6400d815d03e212c407686ff026e08040af88891c9e007411e8255002e0c64253827d0752075212ac1fd06821e6400d815d03e212c407686ff026e08040af88891c9e007411e809f04fa07541d49119077a081c14d823b15260e120fec3410f32006c0ae81f1096203b437f81370402057c168849f03fa46440368593173a170432041fd86821e6400d815d03e2) (ReplayFast.packedGroup 6 0xed401a86ef0092028c1da800d040200d432685b10d460d443db80a103aa2b341a08ba309aa174c4c9895f0c4a147c26140a1876a0d0437783b50f6e13643ad870b032e08da01ac04901460d4401a86a880fb197c050403580920d0405180350e29012603e80490f6e028c00681e30176193441885b1140a30642e98285086502ee051807d091e317c024407d87a6012410280bb043201f459a8b67049b19343518c2f05d6124413f824313862814367847f1069090e2d88c190a3501f632686a31c1621ac0ee8b330f9a124429386f3106a00ec13f8a050fda01f210cc0bb0092028c108cf4b206902ee02487b7001a13643858ba30982172c12680ba840b0124051800d1696081470688ea840b0124351833b0f6e00343ad870b174630bc43584590f8a154412a4049814601248fb80a300922d840068b4f166a1edc01a86a716ce08140e1915912e1081686c864b0c2235bc0af8ae88093081410886ff0a7a028c02482431665012640986fd0f6e028c41684d91746012411584d5038620d45028c191902174c3258865080e279c2ab420584221bfc01a8a5701462d7c59987050e0e205429e915d040a070c5888835200232fc5028a03190232646fb81dd00021eec4628419217900d63db803509b1084629e80a3001a086419b81c3042247cc5984211906a281460c8c5d14061d2423684d103ba36bc43590c504222c443e68fb712e2030446286f30652039c12e446d906a281460c8c5d14162eb47b1915d1faa327c0dd8fb70652060c60a43378a7a0864051833714322ccc2d78e9116550cde29e8219040a028c121c46d066d081629e87b7040a436432586370c22057c03c86e9048620d48098a0501b630646a442198f6e028c006882d09b21c2c024822b038620d45028a03190200d410c85af2335086610c886b18d2020c10fc7c514d108667b18cf7245500d65d1870b0eb620b48f8809904be448410c8d3f052e087c6f980348a7b00340518b4b0a7a373c5a6453d801a2cb40518b4b105a13643ad870b045601240e18b0b106a28145018c810e9233dc58e91f10b5a026467a8d3e809308ec02445278c9a16c4435886f092231a43e6847f099e1b3c13f89c51386265c28dc9870baa1fb42844517a18a26241e580c10da6078446244d19dc22d82242d09b226206c2164c7ad0f221e3c50491c31fc1028e24287a710fa028c164448590fa1edc164848520ae1342278c837185628143258c811fae219a242c75b10fa1edc059c70b01662e8a21ec5b10cb248f221dc6b10f1910a68118b1c871f0adc24242918722132473990f1022e0aba126c9f92039086e3048b82814746fc3d3887d20ae1c345e9885d014637a410d8dec814721f40d482910145086e16a8c430f2a215c29e420982de18243214205887247a20efc1bb085106560f290c88227367c60e8a3881bb16bc4369081085102a635880dc8033026412f80188123182400b408982ce190a026c04d0fa9012604c8dbe801b00341a880890f3e00341da804901221a8c38687ad0152317c22c833b206a146c3738e3f0f8a416c21e8dfd048a1da472540918b82145a024c00d06a20124044c23d08b61e7c350404982261e7c00680e4806b0cec89f838e801b00d459580350f3e02a458380491632013c59881c3106a280c3a4800d0d4621ac3e28361202a2cca006c03500922c643cf8b3101522c1c0e188351ba6282c5d68a0513be32040278265064e18543db876903be2194599840710f231041a986b30de608ac39f8981244a1cc459a86fd0f8e0032024c035165600d43cf811316661edc59880a9009223ac6178e0b0f8a116459a8e6d01121c3482d84e70121012601a879f02262ccc598883114162eb43db80a9160e290c0e186150b82145c4328b35235a416c6208a991b5e305417681bb09ce1acc2788208806b00d42a48049032a02a43cf81c317c202a43cf82050e9234d45919015163508160e190eb1642102402788330ed228146408353086608ac912419581521e7c0248549006a18542e087b710ca101c102819482a305340a84205838620d45028a0b1406283c640893f175a1d24454853f049a31a45918b1b186237e427b8cdd1f122f5440985bb0fa21d1446282050001065605480350f6e18544328de90b8215243cf8b21091e013c436876918d23d64889869f032a190a01ac55d043602a43cf81c3009215243db86a3106a281464080350e1a1edc43790350a361b9c22c87c5080e10ec82d843d0a4e37f47258769054908260438208806b20d450187490d4600d4705855f9b022d0a01ac835141a271c5018749140a32043518a5716ce2d0486290350f9a3b7c01a8bd503ba296435982b5083237bc432905b09ce021c1a985bf04561782043c329010d157610d804901521e7c0e18b5f167e0e1e4198a030e923fda10dc5490f6e0124054879f038618542e08865080e416c27385f301b634cc1c3822b10361c3c38882d90ed2086a2a4c5490f3e02a42abcf631df115263cf80a9161e01240e1854916122c442a7c83b14061d2480a45498f3e02a40248b110386170428b8c951626259c584404981521e7c0e187b7145a136411585490226077c5eb875b0e162c84351886b0f8a20b414b874f1d6a01222a4c0a90f3e2c3c0898b0508b630bc0ef45458af2137a0efc75b0f6e))) (q (q (ReplayFast.packedGroup 6 0x14ec29c8082887b373c1a0406f8b8210f2001c00300dd13f600184fc81d7000c07540458006011225fc003097d0dce00183728a7b000c75f40cf8006033a293c0031589149600191e48a3f000c8da451b8006457a278c0032319136600191a08987000c2ba44b980064752049c003012512d60018a628933000c5b742fb80060bea17cc00305f1123e0018b38890b000c58b447f80062bb2236c00316a5115e0018b6a88ab000c5b2445380061152227c003089d112e00184568887000c229443f80062c0a1fcc003165101866198cd31712155400389871902280c5078c770e9222a44818f751bee327c379863f1302269c4d588f50f42018486482c30cda079492984b8869f22241fc42a18b820934150834f00ad0a8621c824d20be41641ff82a1068601e429d863900ad10f621c824d056510e631e87a909e91096328884088331a7c281440f8a72140a201c74921022f7a0e5c209049a190c02b869f0bd614ec43780170686072a1fcd191025a16a4153905f19850fce4198a030e9225e2156c2ad16810e6e4448cc9100e20242d382c886f308542bb837588424502191c17305962b62187c003168d0b9640385590f1d0ade5908c011632042c1e491f680cb000c59c8a631652475419384091a7631a4635815921e6399c24382e50b06248c187806100ca40247e282b685e71e44518880905e60c8a0d2c1a50dc2190a19bc7490b6e1ac481a8c0321020774026407b80f6005a16dca030b6e1ac416d889c85d71d242db82eb07e6317a18ec60906390bc60fb8180855f012c15742eb855a22bc81a42cb91120ecc0fc860b1cde0f440aa801685930c6400b42af941a31f42c285cf11ee233c4db80b6855b1d242db8c5f206a42047f482f1009909663908a04823f000c1da82f9096e047a005c00b00a20964157846f01dd0a16212866b01d2354212ec4250cd603a43844255982a2a647ea82ed105109360b48e4306f1090e1fc81f2843320c45028c190b5e42fc5018749131a13dc5058bad190230cc35a839d2426043c26b8701000215dc76383f883e716bc75e832b065220c45028183118a35920d4c1a9106107061028cc8836320d450187492102225a0d4c0391409060621881f28167222419083b1040a0aba005c3210ec6331a001c00313fe002a053c5a904da0fdc53281f1093e2ed430c4059830212aa024c2f7002e07c4254400b8006002c19983a90092000c43f848519620164225856b0c890126001844310fe45d473581c08017000c43f87b700161d6c059400b809206c40ea800310fe1edc10c823d064e06a41a0800b01d90126001887f0f6e08640248cef014e06a4001887f0f6e08640d88049049a0124053800310fe1edc10c8243105a1d6c3858275246e08dc58e4243814e06a4001887f0f6e08640d880490485029e0d4800310fe1edc10c81b100922bec5908b0f21d62d841cd85b716f62d7c05384d917462d2c11584d509e1093605382428353000c43f804917a606a44c28c26848748dc54e88ea8433386400140498092000c3db8769209a0c8410c41ff83fe317a11bc6a70b9225c210cc00310fe1edc7b385631e2905360a68b12840b07c423784ac8363000c43f86c90f7e329c0d88c6e83e70bdc25541e3877e07cc07e814a832f1c1c207406392ba1b3436783cb00c61d2a0b0c70d06ea14e4324414d873a2ba209bc6ad113d008e2d8864d004504ae29d850281f70ab4321816f002d037e3938032817716bc58540a38096163c09581e7021e1ca2024c9ff000500d64798782801b30641218f7d131d000e00680a3006a000c02480bb06a20ed43518d35047a1c343d3886b10de1f1422c80df01f502ee00680490146070c41a8003006a1e9c3b7870d01761a8c617886b08b21f1406f80fb03c6028632680a081f70cec02d813681bf1c347258769059102ee01a800d01461e9c00180490e1a070c41a8a05190230645298b3116962c3c24885b1087a02ec7a485d309aa1cbc5d1876916be2cfc57d877f193e399426b8ab0817700d43868a030e921e9c051800d0c96343c05d886b10de1f142478f5520b6156c5d1917281771ac400140498006012405183b506a208dc001800d009208042d880a3076a193435183330872008c4c989c10baa1a0406d87b30265012600180350ede028c0068049165a2cc40b0883101431a8c2d88a051406283425e8c19130e22744e3807d0ba618940ee877f096a1492024c0490742000c01a876f0146003405080bb18e22bea05dcd350c9a1a8c2d88491185e0774435824d08fe01342be80de81431e9c05088308093000c01a87a70ede028c00688351406124405085b10092028c00180bb091e317a05dc003106a00d43d3843921b2192c21f40a1940a261c5a58c2f1a6a116458e90d918ca192c0a68cca80931a8c326889d1a6a0932001c03501460034050800301760944024823c8177028424c40838af21b0a024c00d006a028400180a3038620d450187492456020c8b840038e1a1e9c00182cb150a14cc8e18e050f6a0122041c0a10f4e1f5c05d837701f6395c04c922b010613ac6a040bb8f4e1f5c38983c90f1e0944299876d0c2e3812050c7a706f20284308853309ea265404c40a1867e0cec82d88c707fe100c04c84730542005c03c85390c6e0b1a024c63700f100d602483410146) (ReplayFast.packedGroup 6 0x310423b82570b621a8c420886f03ba2704789889e814305ac041806f014206b45af8b0f08aa294c5988afb083a42546748a051416283c334866b186632045d688a92296327c733893b12a608bc7638bc109f607ca0d6c06f02d60df2050c0a1169505ae23b808304a201bc0b581ad161e11545298b21106628145058bad0686095c32b85b11af600e20d6c06f010609440b58477106a282c5d6832d09e2115c62082bd035a20d2196c06f010609440b5883508ee0dea0b5c47708da2d2c5a68b1d15ee20cc5058bad04162d3c23b81bb04ad020e037808302d6061e1a880e581d603920b5c201076a0be4076847702d60f4c0c381378682007400486ff1a2e21b450e89e10f0631046d782e9026d061e076817d8f4a1c3419083b505f219843b484b70b5e0f4c23b8187065a10944e0416b876a0be433080ed03aa1da411e83cf064e104c79a8a1b143a354411589e101c2374c6208c5b0682002437f8e0b1faa3cdc0b5408384ca01bc0be808307c22d7c5878b4b08aa294c598841d106a33ac7248a051416283c63b86690cd630cc4ef8bad1152240c64f8e6708b210047a58b6109a21bfc6cc89bb123a200c483857b18f642343c2440188aa2d2c5878b3119d6195c41a8a030e9228146408c330cd619a4325841d1c92294c3b7824d12a60cc419f8ec70586026407d82611f6e3bfc34f85ff065220a21f0c06f02fa0df6050837d08ae20d45028a030e9228344e3848f193e024e6208c190a3614940498e7d1b0621ac03e873b0a2d0df641a8a0d138e28146198c190cc20df45fd84bd10a6257416283e116222c1c8568c9f123a18fc4a988cb0aa6431c2e985db03c2448a1f0ca0518663ffc1bd40a1906a283c4548a05190230cc585846d14962d3459684bf229638cc620841d0216327c86286650c7e254c46582f50586078441c4083810609940508835140a30cc10b843307c206f2050c2650ede20d45028c33042e06f405083e1a33a01920dec46d000e2c720bec06f08ee05f41e98135106a28145058a03183230cc5d6874918ba06f45af8b0f08aa09844568ce3193208cc12b8f4b16c236644fb80dd0b9e40ec04342578e1a1e940c342339832195c6738038830f119c0c341bd80de05f409a883508ee06b41bd8256835b119c3b7870d0f4a02840c3c07b049a1f14159833110d614cc04c841880f7093419887910f1e0cf41bb82a70a7210c403d417d88ee01bc0418835028605f4585837b090905f641a8a030e920c9c15884570a3611b490d8e7c82872c741bd83f881072c3c22a82b1164101be03783b501da050c128823d02fa0bec21e8351076a075417c820d05a21f643ed84f7085616f41268331010505f6037814304a208f407683b5096e10f40b2c7a50e1a21ac0b2886e828703b41da80e306a20bec487812b847a06b421e40e386421da407683b51b9e34a41a087c5037901be03782fb01c609442e68233106a28145058a03175a04ac5af8b0f08aa294c5988afb193e37dc03086ff0f8e30547b28182825702948fa8257218a04ac80b8c41193e187446c8dcf0e92296c5a184f70d4e05f2095ca571622042c5b340a585f6029410687c50fb621ac436869f0d46116407d8439049a40dc095814280df11dc071825105ca01bc22a818704ad01be071825108ee20d41728a030e92282c5d683e116be2cfc1a18ff700dd0f8623b82e5030e18bc1f08c951a510f8641a8a0314162eb41f08a05186638cc50689c714061d245058c4b14ae45745a08b6715fa077476e8d990a2615dc2c28403002606dc46189250da61814116850b1f490f8680b820b14b62d0c27b86730d4e221c06141878f4a061c2e082a1087205841d3c63900f10d0e5af8b6104162bea172d22b164621bc0ee8c9b163619cc44f42bd83be12620ffc833094a282a0ddc6a30ca207fa0c3c6a30f4a1c34617886b02cb1b9c22c87c51eba016c12281871bfa0d0c21883fe81c7059417d80e3161e34a43e2820d1929038e41a8a030e92059417d826501c6115422b837304ae40440d6806481c720d450788a914162eb45028c811866059417d800704660bec3b48265067606b431791f5037611646698b890c9619443cc815d01c6023c28341ad86761da438687a50b3606b439882e501c6023c273881d047e332403c80f90af108ce3f7823308c9095e22b851b1b5e126210bcb07161e121458282250966487a0ddcb5f1e9613445b08b3f166221b48c481bb09c2107433d83a682cb1da41908165161e34a43e281bd19290596190876902ca115c28d8835141625ec6d7886b09321f143d2859b101613542ce830f06e614320dec70d0f4a08d20d6c7690f4a3314071817482cb156406c855b08ce0ec4190876900a20af414482571092085c0d68175037a1c9427384e520be131c0b28400837b1da42f88a7119660f84841872e81b30cec23383b10ed206f4071808f02ea272c07a908301b21cbc0b284e7098d156e3b4870d0f4a166c071808f09ce131c0b282b28ab30c8423b8769106628145058007175a2c8c5908c4103be2c9438687a50b36038c04784e702ea131c07c8579199208d20efcfd51b5e077c54c45578b8217140e5454988ce07e41fa83b3159114fe2338d92834717141504059911236b418f842f00b1020e0ba833b087209342938c2507fe01e40d180fb00ae)) (q (ReplayFast.packedGroup 6 0x1f1c1058c1510e6060a08fc11f140902ae41a8a030e92281464085cd0d8e04743058ecf0bde080c38885dd01b602ac11c825b0c7615bc12383810442101c0158355102e0cac840814f16822d9c5998ce10de623142778722829f282c5d68a051532047e0308b3480db17142e082090aae01b46598169093a190c2f5801706760bf2036c7690b8a1704104815d03b2023c34f85eb02e221ac00b849b0f8a01b2085c037002617343638835140a283c619893f1152042c51d8485160e2c14112921f10a237dc22d8c750aaa35841c7410b941e22a4505897b140a320408d806f0ede042a08dc457091e0c3c1fc84b900ca0dcc43c8df721e63dd467b826b07a9042e5028c811802001c58c80611645041e05e81d91d9d018e3b485c50b821c343d2859b03b2023c27384c701f2059c0d285ee806f004c2e285c11112042c031823d05f2075407682d1000e13dc4bb89d3006e30541a087a50602041c050c7a50e1a0eec16885c50b8204cc5c384d50be61cd47ad8a090436190a031c0130216171436380a1096a121422b830f07f20dcc41b8a051416280c640897b175a305424c8063087e014c78082cb08fe012c4438cfd170e145435b854b05161692085c5c50542020c08d40a18026171436380a100a620d4505897b0236042c5888b0516122bbc43c8f7509ee19cc191410b906a042c037411b80a6222408d85c50b82082400b831905e20b2c233833b111232cc08f85a909ce007c18985f2823f417c03c829908e1046e2e285c10b4e17ac40f8641196614ac0bb410b911217142e086c703461e9418080a5020f182c72785430bde182483980f4814b20d45028a0b000e312c4bd8b2316362bc456d8f7509ee19cc025857e814300dc0094083864206d4444905f031232cc0fb83d1030101be5028a0b000e1fda031c769036a17142e0870d002a0c74263403786421da40da85c5076200c40fc81f7050100c644483d1186e12b200ac7a50735004e00982f9006e018c0188013006e08042d883b50d460be432881d500de020c0508341003a029468b88eb10c20ca41958a150f9a1f3c290801512be21bc0d98508814b16c435182f90682007447582bb0efa218201bc013076a00c4351806f0eb61c2c516803705f6042a01bc3b50d460be43288477001609440508341003a23ac08387cd0f9e270c4378f73113d00c600982f9006e00c4031c351027200ee08f82008063004c17c83b5006e080433081d500de11dc01d80a1003a12dc68b85af1b0e286c50f8997114e271c0188ce721020774775806280770be41da82010cc240ac19081d505f21d6c11e8f3504560a0a01bc013076a01bc2e0803706a2243c260823c806f004c037800b04a2028401b823c8027029401d8455161e004c598841d14a601bc08d80a1106e2d846748a0519c21974619891f1376053a08dc06f014a04165379034814b00ec22a8b0f00262cc420e8a53014a2d2c41a8ceb1c9228145018a0f18ee19ac64088a91162399c22e82611932225c31f82f511ea170c0f240a58076004c03785c1014a09442608b20814b11540cd811a8077004c03780a5030e1a8c0828485091e11b441a803b0c9a281450684bd01d203844c389c70a1234d44ae815704fe133a082c6a30e72194441a810519d628146b78a3b00722c2a0c3c06f145a029400982fb0eb61c2c351810b90d61f1441683610aa20b4c90040a580de061c3ad870b035a01bc0c38835014a004c17d875b0e1607cc5028c3322961e6410b822f0cc23634525810b165908be675837b097d085e3eb82f2830f029403781870b82094438591f107f1061e03780a501421704009870b23e209446778b19147e042c59240a5814a004c037875b0e16061c0d6c1ad08d9061e0c381f3961643bc5834187906a28140f983c9106a280c3a48a0518661d6c385882d194a0cec5bb818709be37cc429816f200d07ce619921f042e19840de40a580de099400980a5090a066c03240a580de28b438584c70c721704009811b014a13ca08dc835140a32046198217000e0ada009c01300de046c00580a116c2294c22a8b0f0e722cfc41a8a05140630cc71881b79b320bac09fc9bb210a15da09bc6570b6220d412c8d708237004c22a8b0f00de20d450280071642046c09b4021905a05bc09f80210609046e22a8835140a001c8158b208027004c351806f0eb61c2c41a8a030e9221ac3e28e132021004e009806f02361d6c236870b035b20b411b411b802601bc0058251014200dc1fc401388ee01bc39c8013020b013441a401380de020c00980a1020a20d423b811b06f62c2a08dc83514061d245028c330eb61c2c416833b08ce061c429840705460ff40b78e7509be046c00b920109fe05c20c3c6611b1a292c69486a7129a1f141e69201036e385a09bc82d0eb6130404c825f03210416041806f106a281461980a1002600dc7088799020901363288a0d138e31f463b86a305ba21ac0ee84bd12ba3ecc02685130e6500de2e08105196618e4279401380de020c0508251106a28344e38a030e92282c6258a05186611dc3ad8af119de28fc58d8e33164a20b401b8d990b0a249491581910a2621bc0ee8247002606dc7bf8e390da502861ac8a091e55020e005806f80de020c12880a1030e08041da82f901da11dc09b823d076a0be433080ed02d7) (ReplayFast.packedGroup 6 0x11dc3638c191866277c00381bd18ba22b459291810082366441a80670c0e06c4506896d11f2022c3e78c7d136e21b4435845905d21a7c0598af1019a2b6c6298fc9023d0336059882d11121d6c0fc83b31f5e0644254831f0c9e0bfc3ff8f18806f30a40038037106901162e285c111121d6c72780bd0c12293201bca0b18962c6c2e288890eb61c2c41680b315e20644029824704be0b2c76c8adb09aa195488191b3061208ac2ce8f19178a203c3cc81f70f8a153201ac75b06b21e9443d81228003004c01b803507a6000417c81d501da08040228351067602941a0801b00121bfc5c48a1b143a3cbc4f0832913f637dc7ba886d019a0a3422c82b507fa10140b4844a814b0cec38687a5049a0c5c548842b002e3094198831b01320822022c037000208040768035002601ec1a0801d0012011437f85af05a2014c27b85f91b66274c4ec869f13be258c4fd8603051a043429f80a5085e417c136831b0b52128a06ecc3313be213c3c0864b05c5000601a80370026000451d8b0b090a2c4405d8835140a282c5018a0f183230cc5d687491152321c84080c7160e327c44b82b5083e0c6c724879d05822c4c22c824d01f6072a063cb1107a611dc03d8b13008a082c5774001806a0f4c01b8013018e000406e8a5708ae2d9c5998b4d083a046e67188351c9228145018c770f3a30cc64c888f1205037606e84b5091e11b424c88350dfe282c7db8bad06520cac6fb825481bb1b1c09880dd106a10745028a0b1406283c60c8c3319022eb44548c5d115a2e246698c9f1cce155449d89530236326417a811d06d103765218b3519c620d437f87c71eea28145058a031f6e30cc5d6874906520cac4568d9901ba15dc0fe8c7a82631b1c5258b2d169e20d420e8a05141630cc6408bad1712334c6cc8df70aaa1d440c5835506520cac12a411b95d2254c1618bc080db01b459a4001818e00d4009870d0f4a093418b8a91002e000452b8457166620d46758c770c96240c104845901f70cc404c400180261e9401a83170e1a2a4400b81a7018e093401b86c701f6123c2368525106a3dd45028a0b140630644bd8bad0e92327c30f8991061e0dcc4c6820f1482169428684d70002046c23f40fb8f4a0c5c3868a91002e1824126876f026220d45028a0b1406283c60c8c33175a22a462e88ad023609b407d813d19d62e24325866912a62a540e982f4827b306462e8b2b15ba13dc2d78c99041e0862098c6c714962cb4030883481f71e9418b80170c1203ea08dc33f002e18240f78117094103ee1268a0518ee30646198c5d0236240c66984590c960cc404c80fa82372b742288c5280c3018450240c7806a0f4c01b80130d8e11dc03d80450236295c22b8b6715fa2d342d78ce3106a28145058a03141a283c6198c4b0e9231f44568d99210216142bb889711ee23a40f3815b00a62d047e48df115ce08b4052810d09de031c380411f978e137438287848237004c01a807b008a00dc0858c0d0155042e02983d308ee020c41a8a051416280c60c8bad0e923174266820b168616bc27b898d1932083c08680a504322ba2052c467111207e41d9813d1cde05042548263033e4342041caf703fe2d3a03dc70d0f4a093418b82f700f60cc466480990412171c0b0831a80db1bfc27d81de808b06d43b4808320be179c65983f0806b00dc00986c7008a0be41d781d501da080411e8327000e26844e9806d05a216bc27b8fe904ba02941a0801d00121bfc63d803511fe0b9c1478993070642fc2c2401591121da41908014814b1e9438681d51112029443687c512ae1e443c78a0923861cd2052c889000a0eec3b4832107620056102801480db0be4003895908260c9c1d78351050a230422d8d3b1cce121c63587d306d1011601b80130d8e01b441a8a051416283c640897b1152011408d8484808b20d450788a9140a30cc60c82251c92011451d8b0b16222c1c58280bb190e327c22d810a808b001c022406d814a121422b846d061e14941fc8373106e28145058a03183232044bd8bad0e92290478680ab1b063fa435c83f9096a21e403686f3087e3c042c240a58d8e20d45028a0b14063064619893f12f62eb43a480a514762c2c5888b0501762c24643887919c613dc7ba908111421874379861f0362083c4778991082a3f2c2d28e490a1a0ae426b849507d5029641a8a030e92282c5d68a0519023064363806f000e06f4600870d0f4a46048b88b231636018c7f488a10d7213dc3b4810d041e02941d9821903f2451412180db102a0d5c79d85d682170b040d84045844a2c645918a3f163a338c41a80451eea39245028a0f18ee19ac45e82c3057e320445482f51782122c64f836881432c6484a8af080db1e944448769064241ac00a87c503e221b422c89e280c71e9438691d0806f004c01b806d05f203b4168813900c6155c1a0801b00121bfc42881311435018e17c835105a203b40ea83af0b8a170411e844f064e116c00388ed12ee036c69d85ef0012182c27b8063014101b601b8013021620d45058bad0aae02ac0368b11161232544498b128157115c18784d911261262036c55700da20d45068c7d140a30cc2e285c104120f4c2e686c7015646dc08f8b4116ce2b9c57e8b331b32334c5c485550ea2062c757411f94162eb450284cd029e092c124811f0dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x189428c8b9d041e0d04006870d0f4a069c664878e8063000401485b70d6203b400e80130d8e0b4427b80c502663fdc4d089a5130e312c4bd8bad0062069c192846b0776012c5ce8b8700b20d0426a857106761c343d287350c5a1474152403185a203b40628ff7134a25ec09984f7006a0eec5ce8b870682135419d84670e1a1e9404587350a220a92015c6ff140a30cc4ef884f0f02186c6d740298002004c3638029004200c403080e7106a33ac50286570056028a030c0f9083a018452b8b41106a33ac7248a030cba0cdc17589ba80c303e42e686c7005720d45068c77005631f47d98c9f07be0182015c41d140a283c6198c81115238c46698b890056124464f82150cb623d40ca857681f32ccc1c38b2a81cf290c09b8b2c81c3154c20f8952819b2b745798d6d14162eb403640bd8e1a33247ae405982e6012c12582ef0e8d00a60008031003a00040098021005220d45028a030e9201640518ff7148e08cc59d405980420c9441a8a05186638c45068c7d14061d245058bad08ee0f4c06291b701c211ac19281f111121c343d2816500b202f467940298002008400e8013019a20d450280290147295c1198b4c8053008401480a3021503360008021003a004c01a80c508ee0f4c41a8a051416280c5068c33175a1d2463e8e31236e0334070c0e1168206dc5b340e1899a082c358855e819b1c343d28cc902ca022c7ae878f0d3e36b42968176806b22240da855b0642417c066868903ee443c01a40cd836a32cc03c823f04f100d61908769036a222400b80350b4e395440f40c59112152205ec5a91d9a016c15940a38e1a332404587a50f1e016c29682b281173324444801705ee0c641788cb3069d00a609a86570b6220d46b88a0500521c82032c415082e254a01accb30ed2131c3868dcc803b007401a823c806f408c1a840358002075416882f9000e26847fb80ec80630fcc588402d90662dfc6748a0b082e2eb443c893a803b000400e8b1117b62c2200ec01d0043115c1c3830e803b0ac400ccb2317b62c6a000c01300021c2c3ad8037003a019430480a50032008200ec03703aa0be400080130d8e08f419380070826256405e81a705a200b432585c504021a6c77885af01c203a400e83510912116c7f980c518d1007617c823d08260c9c1d78035003a0d0442a8a1b142a265c79b892917f242fc0cb402d802602f43048037047a075417c80310266022c01682008117000401b82f903aa08f400980bd105a027419383af0eb61c2c045835108b634ec47d87c5045641443a7408b905a0064304875b0e16222401a808b03e211bc0c886f504be3b6428084e50bd215e45e24031806e004c00081d5017a069c17c823d000e256419386c7023a028c10085af04ba00c41a8845b1fe631a40628d3a80631c2c3ad8030805b00b41a8888903e211e205ec03705f2075411e800712b2104c19383af00021d6c00986c7017a17142f38201196629341a88489050a116c7338ff318d22304062d1170b06425a05ec00109be1d6c38580130aa2005c3ad870b0b4e17ac416829706c203143a7825f0a1e13fc0b382cf048a2f1201bc0010eb61c2c009803700ca18240b780190412140c2e280f880cb1d6c26f801900ca17142f3831b196602f4073801680331d6c00c406589be03343ad870b0b4e17ac0328643145a05a4167807881f3179c1f640e7862a2024375880a819b137c385875b0aa2005a05ec75b0e16169c2f5801900ca0b3c18d40658e16190c320816907d901162e084c0806f000400986c7006e28ec2428b05008a2c1c112845b00ca173441a8e49140a283c6b08c331152487c16080678aaa1d42032c45b090a28ec5858ce3106a39245028a03141e358460c8c33115201941608952808b2c143ad870b111200d4589804515b220d45028a0b140630646198c4b105a02cc57780650b822c240c8824704be19548818ed9061208ac2728c9d178a03e42a2874e80cb1d24242824f14762c2c05d8ce300c901162428a3b008a2c2c05d8835049e338c5028a03183230cc3a480659932321c84088970eb23c1a01bc0010e72004c01b8067096a123c1fc84b900ca10246348d3b1bee0c9c635815921e6121c185858310ee22dc47a80bd08fe20d45028c811aea37442e8838a817b1b1c08e80a303ca044c23640678026000401b86c7044a019c41a8e49140a280c63b8799186632040038749243e300458c8b1b15b6240c78c8df708ba08ac71e83530b86205c7f4863e80cf1d6c0518835140a001c0318066814728b42e085c50c1602f42f78f191d9e03fc72d4067947e2c7458c811b164900de3638477006a00dc25a83f90932019c2368525061e03ec23f80cd01ce0c9c6b68a05140628346bd8c811aea1d2463e8a010bfa06bc05140fb806e00d41fc806708da0c3c29284990eb61c2c005843f106e281460c8c811d1a3c0407d864b006307e444483d1076639bc048803081f735246ac84db05ad00c61d9882d03f222241e880310dee30dc0bd87f5104a03143204067808a11fc0338d6d019b002c21f408b8b8a2224516870b098e07dc1e883210b821d6c24e86430c8212ac0b182cd1cbd019e022847f061e17142e0875b0e16282c625882d0166064421f824704be440c32a8ed904560c242728bc503ee03e40b387c3006100de6148037006a) (ReplayFast.packedGroup 6 0x22e4198059163a338c0008b1d140a30cc60c8c8708ee050c5908a030e92022c15a831b22e21a7c14e405996463dd45058bad12f6312c047801900021b1c59185c10b8a2c6c91c84f70ce62b6c0008b2307b60164578408f88ee0b92045c031000228146198a3f08ee109c4288a0b175a2c8c1ed895304162bc203dc83322722814507806f186622a48528fd5058215544a9406f88b63582028c69f07ed013e5af918b206100ce32881fa80630d14000402989fe272a00ec5c70e1a1ebc29983170691005634f80dc801f118c79440079c2241e45a540058d723bba000c001000a1ce4003800f03aa0d4433e83c7072a1f1426f83bb016204cc0778473024d003e0008007000a0e5c0dc82911ce60cec2c08360800f001c0028001016600cc00787270d7a0752007c0050052001e00287390002001c0e183510cfa07541c9839509be0eec058813301de11643504007801e0004002800b006607541cc8133105a0e443ad8015047a0cec11390f7038e1f740034015801e0014005804f03a9003e0008005001609d406f882d07220944582822705be43dc3ee825f000f272c27f9200800b00041c8800f00a20754002813307320e541dd83510642222400a81b50ed206ac4448cb30a3e07dc61b8253095d001602880ed03aa0be40078001000a0f1c1a8813907760b4427b801d040216bc7ba80070682006c37f8b891436229c4ea8f2f17d631ec19488ab1fa9001e10082d10ed2001c4d0817f014a018a003c3af05f2001c11980a50479007600e80310b821714083401d8ed21e94386808f03b21cc40ba80f5047e43fa002c05100020e44007801d00a601bc10085af01da0b4427b81d505f200141a0801b00121bfc60a8e8313a60d1c50b4005840216bc27b800107220074143888903f239bc01981d50f4a022c4d08e7d0c0605fc34f810d00f6451411e8e15000a21b43e2878f0a72005c61b81d081170ebc17c8007046601ec11e406f911207e4737860b07ea05540a5801701fe169c2c68cb3027501460078001072201bc588808b01be13241908889002a06d43b4814d00a23f5422c84ad094e07dc8938452811701bc588800f0d8e000408e808b03720e8458484f7106219cc02d8a0b0d6e25ec64f81da811704740378485162228ec00786c700020074019808b01762c2c41881a91eea28145058a03183230cc49f897b175a1d2464380c721022c1443c86f304fe028c58484f7217e26341ea8585118a3f2c1348415065e48c41f340a380de2794588408b91120474584805b0d3e1ac42e28e4e80df003c000839d04ea0e5c00e8ae700020e7413a8397003a22241908391002a06d40a687c700a213f44e9889315bd0146233896e803b2224190847d03ae07e461b876904a5003e000801d03aa003c0998399072a0eec0718350801f007425b83b501da075417c8001001e0f1c1a8813905f60eec634812b0075003e00e84b7076a03b40ea800105a2003c1288699047a0be40b282010cc205aa007c0ed076a1a6423b811d076a0be400782010cc208740be894d1eea0d34074823d08c611843a58d96803b00041c881c3003a28ec5878b110d4e01bc06f8ad906421da40288b09051213dc41886731bf2091c4378a0b1406043c5d687490e8a0774459406f961e1a9c08e805b16110076000839d003a2b9457386a700b62b7a00ec00104ea0e740e1806f011609d41ce801d026a027444a851b08ae0c3c24c85251d2102765af8b3f16c23d2c83b408b80020e440e18275073a01bc1e0809d0116021a04ec7a50e1a1da41908467046a332408b81ed01de052413d8730811700040e1839d04ea01bc23b8831140a001c0a18b2080df0364007801d810e01bc418400f81b21da4190870d0f4a166c047873103b2139c4e580f5047e05d4263800f055615e466487f30039021e28d845700b60c3a030cff7167d016e33980c2803b1e94664880a802706ec418400d8ca22d2a000c01d001a00040098105105a016c17c81d506a208041f1903514361f144538ec52401016e8b68a030e92015681a821f1c4d00d625c8c5e80270074009800d111200a401a846f03e202cc416875b0e16064412f85011db23c645e18055098a29e441387eb06de081201ac82d0eb61c2c26f8551240209b400b84ff0b2a440437886f9100e06746594029816622240fc83b31cde00a404e846f022e08142549145063e067c1138452805320b43ad870b09be005c14b92010b4e097c27f8807139632cc0789144803b0034009875b145a1c2c00e84c7194a1a243e287dd09be04a40f58546803b1d6c385882d14e619c4413835d1db100360008013003a00a417c81d501da00341a8813900621c343d286b10b6e00d41008657206a0f8c3e28a150f1e257c886403586a20be40ea85b70d621e94386813907a60b4401a805b02663fdc7ba8c5f1342117464089871e8240d444887c51fc9016e239833b0e1a182c0f78117028a149c608805a806b0b442db86b10e1a1e9454883d3017a332400b8dad038a1e3c2b781750a3214dc2c880b503263fdc62f87d31342261c448403181da0ebc17c83410036002437f8b89143a27844fd87c90f0212446d78fd505d2148430d86b3010e1882006c02901da07541d782f9003a0f4c00086b10b6e00c4100865705a213dc6c186931342269426b8987175a)) (q (ReplayFast.packedGroup 6 0x28c51685c100f2040c31c85f309ca013412f8223197242c41144007804a001c05f8835140a30cc02f806f109d017e00c87991746135400c80bf004a001c38580b90b5a017a05fc001004a02fc00c40c385f635da050c1190001009600080190eb6028c51680790206028466b800110a2101c11180248143000400c87991e3208ec012404d82ce1112007c5af0361003600085c10f6a288c1d385f2800f00c40008833140a30cc0508019001602ec23b80c3001a001c5bf88511c22222432e86570cb6101c5a78b3b14962c7457b800f082a0abc09f8ae1115e0efc0fc8d1f10d90036000801901861d6c0508da708ee1c2c39c87990e5e13540068889008712c40f880010752010c23784a8801b20cc0068c8d0099030e05080190183000405fc75b1b4e09ba05ec1cd0ac1010e000882d0eb61c2c39790e90aca138c2c587dd0086137a047c00b00a61d6c1e0808e8143000400c8a2d21d21d6c05180a100f102ee3ad80a30fae0d64795859b11ce13b48538696817300044168dbe816b19446f5404d809a2d2a006c65700190286081820680bf017c05040b3905a0322051c0010e162722050c835140a306461985d318d901be06786572371017e06786570851017644481f10c1211e2021c0430ac1004600083ad06662e143f08101047614f40088175008317cc27289ca803f44ac00040198082006400f80348083006400f84b907f20104000846d091e115c02e843f212a282c501897b0e923f5443c8c691a7631ac24c87c50f4a1c341bb878f0a661a9c002830f06e613a44c6817320aa02d4462405d8002123c63884d91a75010600c801f0972123c1fc800108ae295421f9095141625ec43c8c6918d6146c18783730d4e0014223817308fd00b618682c304ed0066020801f091a010400f801900be00b40378001003e010400c805f005a2c7402e8657227a47a2016cb1914862cd4067802c80bf000400c804114aa028c02f806f9066116c5028a0f00de30cc45490a5189a1dfc7ea800f10f20b042aa8e0280bf010400f8a3f153a2c940508af1141600ac5d6879d0f3644541bc405d8082007c51f8b1d0142195c2d88a0518ee33a45bf8c19083e10843bf8491193e0de430e82710aa623bc05c815680331dbc0208833140a30cc3bf80a30922327c30f89eb003202ec852805d00be1e82051c041003e03e2044c0010f4a1c341bb878f0672209c04c91c320a9019e18d808900f10106033801f0082295c5918b331d022d34206883519c631d45028a0f00de24fc4548005071d010600080a300ce007c4198a051416280c5078c19186624fc4bd87491152328c0208c710166047405e80bb10f22cac5968f75000a13dc4c68a41190e2314046863f0aee030405f8921082a16e41f582131c9102f6363801f163245c48c08b1d1bee327c85686b7112e01ee30e905d05e901064198a0b175a28144ef8c331832019c00f807b241e3dd43e386ff15323f5435c827311c60bb430f8041190e260c49d85230f0101ee8c78b25166a296c03d40678002028c2e085c52472173452a801f106a283463e91b7141e22a45028c330d8e02cc5918b331d022bf481890a500de341403340b3906a283463e91b7141625ec36380b310f202ec5798add16563dd400284f702e502ee22d807a81671b1c58c8af115b62c6c6fb8c9f009613dc053cf7507a9028e00f80a316462ccc740842316bd028e00f82fb0fde1f143e3820d23ed01964758454803f007c0108001003e018c0518457077202c41878a250a4a0192051c4570986280c3a4851b0a4a33741874065906e171c5018d4707ed018e051808a807b000429d836c803f00f400f8063012a0004031888906660ea41dc806500e7000403a807303ee11040d04065800220cc5028c1900c60ee41d48333111232cc51280650ace0fdc34f886b0f8a201c39589d106ca036c053900d023a2d3402d8b3a80cb00045128cb31066281460c8ca31406003c3a4806307720f6c82a8065087602cc3258b7f005a0b6a059ca05130e16dc1fb856d0d3e146443586250cae3832032c5410ede026c3258ce900ca2dfa04dc00107720ea41fb856d0a62164461b86190136010c79040958002222419983a9077239ac6598a2509ce1a1450890550be615b434880950a521cd461b83630952129c0f882c880c720d45028a0318ee30643a48c5f206a21a403184770b6e45cc90b8bfb0065018e0008835206a317c4348a0d18fa28144c38333075239ac6598a250a82139c50883fb0c9633a420383d70fc218a48db857d0b41007e000806311120ee405180b1196628942e383f70d3e17ac304886b186e005c3e283190606007c18340b1800222241d4807503ee179c5f983d1186d028e00083b907520ccc2e08e6b0b8a32cc51284e720aa15b420585f280c700041d483db08ee022c02983c100c61c7405187a5014a01a402c8073088236ac103853b01ed016600080591449029600081e30149028e0518832814b00045128cb307520ccc02c85330f1e415487e8cc90ace072440e8de280c7022c419847700c6028e544837b0139023e00083a91f7e0c440f18cb3144a1cbc2718146811700041d483330b8239ac51284e70c7a0fea02cc0770e1a390c2998daa806700c4019403d806211dc4198a05183230cc02c8b1d19c6022c33b803d201d) (ReplayFast.packedGroup 6 0x2f64e6800081773f0c00040b9871a0002034c069000102be01888a4814b3bb4000409f9976000204ed06f0001026e6dd8000812336fc000408f97ee000203fc3a9000101de081800080db0ccc000405f86d6000202cc3350001014e21a8000808310b4000403d86be000201ac241000100761d58000801f0efc0004003800600140298035000200740078005066a01fc0018041004100760008053000a01bc00e870b0eb6272401e401d8002014c0078005066a01fc21f8003091e42545058bad015600740af40538002003c002833500fe000c020805300b2115c385875b0146017a02cc4550a9e0c3a029c001000a0cd403f800300a60164385875b0146030a02cc00f00b100f66d38053063602645d1803d073e1112007c0050006003c036803580021d6c3858335075a057c416894f0f7200d413e406d8002003c385875b1392001419a807f0006017e06187b902bd003e0078001000a0474188815f0f72017c3f084070dc6099a007c001000a0cd403f8003001e1c2c3ad89c900a63c645d180c3047601bc18d8099238600f422282c706b5014e00087a5196610dc0b480fd04462e6a007c001000a0cd403f800f00a5015e02b8000801f000403780031062281460c8ca3141e22a4501874914162eb461986c7023a00140af801d00da01dc43691df1a3642b41d08d05001e021e04385af2101003e3e9800e80ef20c45028c191946282c5d68c331406117c04384cd074201da043cb4d16ce16bc601834a80ef117c22e8831140a30646518a0f1152282c5d68c33140601d4856807680eb2cec8d591870bf101b600283d300b701b45994057805202644cd40538002001419a807f00a6000c1d6831102be01d43dc805b010e0f047b7808f0052093419f83bd00ae02641f78016811f2a24877809c80af000419a8029049a14cc04c80f307fe015c1b18856810f00040af83110fc218f4133405b8006047450c8b2b00b62cca03fc0010786021a03dc31b007901de64c807b001d01be00085c50b8248e201ec0290132072a01ac4731fdd00a6000824d0552231c38d8eed0f520ef200bc001000a09346bc845908e621bc00b869f081d002e32584f4800700040148005244611b41df8335085a0d9c06d800b0c1a000a014c001077e00143c58335085a0d9c33780f309c6488c08e87b91746017c005c001000a10b419a83bf0f160d9c33780f309c61ee45d180010cde02641df8335085a0d9c3c5807706ca01fc07984e30a5e134c29f809f0a09001e57b83a515c100160008005000e0e444168333001600d4374870b007a1d6c0518fbf00a600a40bd80af06e207bc0f49145196601e407984e3174500a6000875b1f7e0ccc41687dd08ea48040148388807b0004002800700160e4401a86e90e160ccc3ad80a300a6030c65983b701fa052c54383c0806b00041998096801700041998005105a001c1c8800b11120ee401a870b0eb6028c03980791966035440383f70fba02f426f400b800200140058007072200d40478025018237046ef80010eb63efc4168c2d01a613142658d2d174648040df87e70fd612b201ac0010666001400383911cd628b45124011887e0e9423f4005806a001c008803d0dd2024402080070dd2026c08e8831141625ec7ba80050742327c0378af4800b001c04d883114063dd43a48a0b175a25ec502893f1866306429a86e9023a1b1c58c8b2d15e621e400281a90b5e321c046861d0de624844778b2b09ee263485f83d5118a3f2c2c28269065e10543a2885104260faa04dcafd07422cca048c447000100f601a8007007a024402780010666001c1c8883114162eb400f8c710482206c1e28f3d23750246003839100020ccc043c311003d01be3638df70461013e57383a31665004601a8007009e0044020c48f074210fa008c035009e0044003841b10622cc41bd8b2c8023000400386e906660e4408087e1170a0b5429e84430332004487e8053103a01040a0404f806a013c22a84b91299013e01e8001006a20c45028c33009e1fbc3e38c7123ed00f652a8000806b0004003803d006a11fc1d283db087d01866648e43101900d6000803d08ae001c1c8830f0666018444483d903f20ee4026846d1cde14947fb8b9d1342126460c80350f4a01cc5128077010e166c82a806f0556035c3f881c0810f000426a84e30bae036c8a290fd139501be00090550135018601e8059823a021a01ec059006a001c4188a030e9200f42db805f074a05b201ec0950079017e4188a05140630643a48ca3035207d202cc001007a001c1c883b90162025401f8cb3144a46442e387c5187a0fda01fc001009a02c4199888906320c7c01f831b00f211e402e849f002e14ac684850e809b00041dc888903f239bc01f86f70b8e0c6c874831f021100fe2f58090807b11dc003803d006a20c45018749007e01845af403f98ee0b7401983a5146d00f6000803508ee001c1c8808b106201340128069007a00fc1d2902c807b000404c83330f4a1c3402c8dbf08823fc41b3803d01ed013601a808b10620f040298477000e0e4408e8287014a027401fc6a7007e21ac3308e0c806b0f6c000402595f60e945724019800220b4358883b14061d24751886e800f00940008007003220b441b8a030e92317c038803508b22e9a012c0190182000441680bb0eb6))) (q (q (ReplayFast.packedGroup 6 0x24fc443815107d1008617d820c803b000c03180ed00160d0437f8009003608f400e83b5000608042d780ed0162035406782d10b8e01446db400b8006018c23b80ed0016001c002800304020ed425b866100d600c200fc003000a01641008d1710da287422c89e1195d00760018007000a1bfc10086611a2e21b450e89e10f06310414983dd0f0e1fe45e540198006014c075401780061aea009c8a700650046029804100b2222403f82a3009a063c06580ba801701fc02680d50162222406f805d007e0182003c003075d001617c8003800a000c003800b0142004441b8a030e9220b402a80c0800b001c005807b091e000c23f8d310026115c03d848f000611fc6988a03193e28344e38749140a0e8c00280170042014a00bc46d01261152005c017000e002c01e849900060284008883b000a01142478ce1123e232c5068c7d1416312c187847f087e012c2e680590eb628b405180a500f205e403b80b700be08ac13b848118bd005e003800300160284008800500320112005c017000e0014023843f0016123c22b800308fe12d41b98d310d62221c5014017800a002c003848f000611fc02b8d310027282c5d680aa8017018c00380050082119c04e8095018e32cc03280c30f8a036c26c40078006001402c80070722002c0098097005a1ba2009c00b000e000c03d804f0722001402c80030dd200d404f801f01ae29ec53083c48017001c001800507a6011c3748aad012a0094009808a800f001c00b802b003a000c4198a0d18fa46dc5028c33183200bc1ba806900162d3a017c02f1659001e00b802b000620cc5068c7d000e46dc5028c3318ee280c3ad80a3145a01e40bc8a73105a0014023870b0e72016c19b8069815204fc4dd902080b7001402c80a500f201dc02f822b00062b745798b2b0066440c59882471b5a1d542cb91a50be500b60028041000620b403f809d018e01a40408c628057001c0608045000900760038017003a00a6050882d0e161d6c3eb85730b36073c3a7401d807a001a00bc083000d002e32b900f20f203846d44007801600ac0038833140a306462e85cd14061d24619800507a6005c00e8087106633845028c33215a282c5d686ff1faa13ec22f8070803b20cc5028c33215a000c60c8c5d0b9a283c4548a030e92282c6258ae916ce327c7ba85af19c642040d8863f083e0bd44b290030f320b0422c801d15fe039c01681250242409c6b284f909b90076001800500b200d400e808f013e0e2200bca0b175a016a005c76f005620cc5028c1918ba280c6198075215a002c32b900f20f20ab43bf84911b520b1464f863f0aa615da005c7a5000a1c3454880290132005c20380a50016491203ac02b1066281460c8c5d000e026c50140718c7e1bcc4dd8b7f1c9219a433c402b9066282c5d68071005601d45a6402b800a011c03880071066283463e8a030e92282c5d68003018a02d436380b9019a46dc1ba849100562bf45b38b4119c21134025808c8057282c5d68c9f099a029c3e3802a816b000c8fa9035017a02d47a540c58b8200140238071000e20cc5058bad0006031436380b9019a036457e8b67168233846fb804b011a1f34703408d800620cc5068c7d236e282c6258a051866023430e863f121a234473d80dd1ac202dc4dd84831c91037623d848110a604bc0c580b681b300144198a0b175a28144ef83d3193e13340538daf0dfe2a6460a8fd50f8e1a7c27d82490c46037448d89810f3a13e414a8d00814f282c4bd8b43009613dc33980a6819b2b9c574917715bd03164198a0f115231dc8fa80cd018a2d9c5af915d0dca338414f90c503c2371c17a8a58818b20cc0668003141a31f48db8005141e22a44e38a0b175a28144ef8c3318ee0f4c64f80c509a22d847a58df71eea1a7c37f8a9911c60374046861f0f3a24844c18bc8819b000c3a68ae6818b327c62081e1218a063205cc003000a0f4c0668b32808f00d43b4804705b232cc03b80b88057282c5d68c9f127600aa05ecae715d2382c5724071800e20cc5018749140a261c05e870d0f4a000c0028b4d15c22cb464f8f7500e2014c17d8b4b1a56083205ec70d0f4a1dbc0038833141a31f45018749140a261c0018005236e026c02b82ad0efe327c05e8071800a0f4c81a8c5f00e216dc35887c5021e3f9444840bd80063fdc56f40b385f627e410640578b820934029805708720bec10680bd08e6332204dc0d7000600145998af315ba2cac07c84f700a628644434007800e173403dc0050082000c17080c6805f000c4198a0d18fa46dc5028c33183200141e986570b62403c0d48b7f1b523de42a980ae800f001423b809b005e001c03180950422000c4198a0d18fa46dc63b8032805f001404d80050192010400180c500fe119c151829b005e0e12029c07b00a60164126815300f5020e0028041000620b403f908a807b001402c8713000620b406c82a904be02cc2248111007a11c2003c003000a0f4c00380831699005600a8dae81cf0afc1618410819311a415380c88003068400040e3a0aa0002023c0470001037e1f2800081b70dfc00040d994da0002042c0850001035e6388000806300c43994097812e000206ac3b90001034e3da8000819f289400040c995520002063c2070001031688c800081871a4400040b7806202da05fcda70001) (ReplayFast.packedGroup 4 0x1e3c7ae80db025a0bdc24b84930b4e14b4000401380060014003804108ee080432b85b100b20f4c1da86a30046264c50a89c100fa345c80786cf030a02ba005c00300120344005800d00121ac40598c110e1a3d746d68c5101090036001800901da0044002800300121ac400682010cae16c4076870d0f4a0b440bf84f713421a4c4c384d50c4a034c07185191b55004625d8340801b000c11e8009006e002e001800901da11dc04a8003000a001c35885b705a20ed40098cdc8013000c00280ed001a005410085af00160d4400c83410036002437f80110d8e0b4427b8f750bf23f8c7ea89d313b21ae422e8c1918662fa41ea90bf215a214420f80268023000c1da803b080e007a005c003002a0034076801700160d0400d80030dfe010400f80110769005e001800d0f8a002438687a5013a0cf200ac003000a03b42e08017003a0d0400d86ff05a217e400a89d2803b00340318056802f000c00680630f8a00242ab8020801b000c11e801d06a242840028003047a00741a8800d002e1e94386840d007602243c78377103a14cc8e18c6901a6038c34f8066801b000c11e801d06a234ec0028003000e170411e801d06a2116c20680ed0f8a002438687a501ae1e443c783bb051a14cc168800d09ee1354010806f0b8a04cc5c3897712ea)) (q (ReplayFast.packedGroup 3 0x31a411e80bf10de40d422c87c5105a00a441e9201022a13ac309400b801203040004007800e2224000875b001201b403f80d5017e01cc6598042800f000c0038005001208041da866108ee00043ad870b096e16bc2cf80311342270c4cb81dd210239f46a5807d1d960f2a004c0010e1620b43ad8a730121000600180ed0012002c1008001001a1ac435f8003000a001c363835101ae0eec168817f09ee317c7ba89a1134a117c22e80ad00710036001800106a2002c0724001800600240768011001a01040058059001203240098889000233243ec81f11d9a388c02486f9001e09b2000c88901921e94386804100b2) (ReplayFast.packedGroup 0 0x3000a001c1a880010eb6028c3858009040216bc00586570d62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h44 h52 h58 h59 h61 h63 h64 h91 h100 h107 h114 h120 h122 h125 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2902 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,Z3854,Z790,Z790⟩,(R Z1478 u125 125),(R (R (R u43 Z2193 43) u44 44) u59 59)⟩,⟨⟨(R u7 Z292 7),Z3306,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z988,Z3954,Z988,Z988⟩,Z1595,Z2363⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1794 u100 100) u107 107),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1366 91),(R u7 Z1977 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2942 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2287⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3331,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3976,Z1039,Z1039⟩,Z1628,(R u43 Z2383 43)⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨(R u120 Z1207 120),Z4082,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1869,(R u114 Z2571 114)⟩,⟨⟨(R u70 Z677 70),Z3718,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,Z2022,(R (R Z2776 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3099 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z886 114),Z3912,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1519,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3385,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z3998,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z574,Z3593,Z574,Z574⟩,⟨(R u121 Z1260 121),(R Z4107 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R u121 Z2096 121),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3207 u122 122) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3934,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u63 Z1549 63),Z2341⟩,⟨⟨Z431,Z3434,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1718 u50 50),Z2468⟩,⟨⟨Z609,Z3623,Z609,Z609⟩,⟨Z1307,Z4142,Z1307,Z1307⟩,(R u70 Z1944 70),(R u120 Z2678 120)⟩,⟨⟨Z758,Z3806,Z758,Z758⟩,Z1442,Z2148,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2907 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3861,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,Z2261⟩,⟨⟨(R u7 Z296 7),(R u120 Z3310 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3958,Z1002,Z1002⟩,(R Z1612 u64 64),Z2368⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨Z1163,(R Z4051 u100 100),Z1163,Z1163⟩,Z1803,(R Z2511 u50 50)⟩,⟨⟨(R u6 Z650 6),Z3680,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1371 91),(R u71 Z1991 71),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z840,Z3897,Z840,Z840⟩,Z1505,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3339,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3982,Z1048,Z1048⟩,Z1636,(R u43 Z2389 43)⟩,⟨⟨(R Z550 u44 44),Z3555,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,(R u114 Z2580 114)⟩,⟨⟨(R u7 Z688 7),Z3724,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1402 91),(R u120 Z2051 120),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z141,(R Z3104 u122 122),Z141,Z141⟩,⟨Z902,(R Z3916 u100 100),Z902,Z902⟩,Z1525,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3410,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨Z578,Z3602,Z578,Z578⟩,⟨Z1274,Z4114,Z1274,Z1274⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u121 Z2109 121),Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u63 Z3231 63),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z959,Z3940,Z959,Z959⟩,Z1562,Z2346⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),Z2474⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,⟨(R Z1319 u122 122),Z4155,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z766,Z3816,Z766,Z766⟩,(R Z1452 u61 61),Z2158,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2911 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z3866,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,(R (R Z2270 u100 100) u107 107)⟩,⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3964,Z1019,Z1019⟩,Z1617,Z2374⟩,⟨⟨(R u43 Z481 43),Z3510,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R Z1187 u56 56),Z4057,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1822 u52 52),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u71 Z1999 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z868 u50 50),Z3902,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1510,Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3988,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z554,Z3568,Z554,Z554⟩,⟨(R Z1237 u27 27),Z4094,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1884,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3739,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1406 91),(R u57 Z2070 57),(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z924 u27 27),Z3922,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1530,Z2332⟩,⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4010,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1685 65),(R Z2459 u64 64)⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,⟨Z1290,Z4120,Z1290,Z1290⟩,(R u6 Z1923 6),Z2642⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,Z1427,Z2135,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z974 u52 52),Z3944,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u91 Z1571 91),Z2354⟩,⟨⟨Z448,Z3452,Z448,Z448⟩,⟨(R u7 Z1130 7),Z4034,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2482⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,⟨(R u91 Z1354 91),Z4165,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1962 7),Z2701⟩,⟨⟨Z775,Z3825,Z775,Z775⟩,Z1457,(R Z2167 u122 122),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2276⟩,⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,Z1622,Z2379⟩,⟨⟨(R u91 Z512 91),Z3517,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u120 Z1198 120),Z4077,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u71 Z2004 71),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z878 114),Z3906,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1514,Z2311⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),(R Z3992 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z560,Z3583,Z560,Z560⟩,⟨(R u121 Z1252 121),Z4100,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,Z2594⟩,⟨⟨(R u7 Z704 7),Z3745,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1410 91),(R u57 (R u43 Z2078 43) 57),(R u120 (R u114 Z2791 114) 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3198,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3928,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1534,Z2336⟩,⟨⟨Z417,Z3427,Z417,Z417⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1698,Z2463⟩,⟨⟨(R Z602 u5 5),Z3615,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4135,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),Z2646⟩,⟨⟨Z749,Z3791,Z749,Z749⟩,Z1434,(R Z2142 u58 58),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3302,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3948,Z978,Z978⟩,Z1588,Z2359⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u71 Z1146 71),Z4039,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u43 Z1760 43),Z2486⟩,⟨⟨Z633,Z3654,Z633,Z633⟩,(R u91 Z1358 91),(R u7 Z1971 7),Z2707⟩,⟨⟨Z784,Z3837,Z784,Z784⟩,Z1468,(R u43 Z2183 43),(R u120 Z2897 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2903 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3858,Z792,Z792⟩,(R Z1479 u125 125),(R (R (R u43 Z2194 43) u44 44) u59 59)⟩,⟨⟨(R u7 Z293 7),(R u120 Z3307 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,(R Z3955 u100 100),Z999,Z999⟩,Z1601,Z2365⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1796 u100 100) u107 107),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3670,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1368 91),(R u7 Z1978 7),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2943 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z834 65),Z3881,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2289⟩,⟨⟨Z315,Z3333,Z315,Z315⟩,⟨Z1041,Z3979,Z1041,Z1041⟩,Z1629,(R u63 Z2385 63)⟩,⟨⟨Z533,Z3545,Z533,Z533⟩,⟨Z1210,Z4084,Z1210,Z1210⟩,(R Z1874 u5 5),(R u114 Z2573 114)⟩,⟨⟨(R u70 Z679 70),Z3719,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R Z2034 u56 56),(R (R Z2779 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3100 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z889 114),Z3913,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1520,(R Z2325 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3386,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z3999,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z575,Z3595,Z575,Z575⟩,⟨(R u121 Z1261 121),(R Z4108 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u121 Z2098 121),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3208 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3935,Z947,Z947⟩,(R u63 Z1550 63),Z2342⟩,⟨⟨Z433,Z3436,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 Z1725 114),Z2470⟩,⟨⟨Z610,Z3625,Z610,Z610⟩,⟨Z1312,Z4144,Z1312,Z1312⟩,(R u70 Z1946 70),(R u120 Z2680 120)⟩,⟨⟨Z760,Z3810,Z760,Z760⟩,Z1445,Z2150,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2908 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,Z2262⟩,⟨⟨(R u7 Z297 7),(R Z3313 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3961,Z1003,Z1003⟩,(R Z1613 u64 64),Z2369⟩,⟨⟨Z473,Z3501,Z473,Z473⟩,⟨Z1168,Z4052,Z1168,Z1168⟩,Z1806,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1372 91),(R u71 Z1993 71),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 (R u91 Z3029 91) 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3899,Z845,Z845⟩,Z1506,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3341,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3983,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R u63 Z2390 63)⟩,⟨⟨(R Z551 u44 44),Z3563,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4090 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,(R u114 Z2583 114)⟩,⟨⟨(R u7 Z691 7),Z3733,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1403 91),(R Z2059 u100 100),(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z905,Z3917,Z905,Z905⟩,Z1526,Z2329⟩,⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1681 65),Z2450⟩,⟨⟨Z579,Z3606,Z579,Z579⟩,⟨Z1275,Z4115,Z1275,Z1275⟩,(R u6 Z1918 6),Z2626⟩,⟨⟨(R u71 Z729 71),Z3767,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R Z2112 u107 107),Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3941,Z963,Z963⟩,Z1563,Z2348⟩,⟨⟨Z442,Z3443,Z442,Z442⟩,⟨(R u7 Z1126 7),Z4029,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,Z2475⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),(R u114 Z2688 114)⟩,⟨⟨Z769,Z3817,Z769,Z769⟩,(R Z1453 u61 61),Z2161,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2926 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R Z2271 u100 100) u107 107)⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3967,Z1022,Z1022⟩,Z1618,Z2376⟩,⟨⟨(R Z495 u27 27),Z3512,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1191,Z4058,Z1191,Z1191⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u71 Z2000 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z870 u50 50),Z3903,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1511,Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3989,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),(R u63 Z2396 63)⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4096,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1886,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3741,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1407 91),(R u57 Z2072 57),Z2787⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z926 91),Z3923,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1531,Z2333⟩,⟨⟨(R u65 Z409 65),Z3422,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z4011,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1687,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z596,Z3611,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1924 6),Z2643⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1428,(R (R Z2138 u44 44) u58 58),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u52 52),Z3945,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u91 Z1572 91),Z2356⟩,⟨⟨Z450,Z3458,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4035,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u43 Z1751 43),Z2483⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1355 91),(R u7 Z1965 7),Z2703⟩,⟨⟨Z777,Z3830,Z777,Z777⟩,Z1459,(R Z2168 u122 122),(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2936 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,Z2278⟩,⟨⟨(R u71 Z311 71),Z3324,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3973,Z1034,Z1034⟩,Z1624,Z2380⟩,⟨⟨(R Z522 u107 107),Z3519,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1200,(R Z4078 u100 100),Z1200,Z1200⟩,Z1858,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2005,Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z880 114),Z3907,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1516,Z2315⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3993,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨Z563,Z3585,Z563,Z563⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4102 u100 100),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1895,Z2606⟩,⟨⟨(R u7 Z706 7),Z3746,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1411 91),(R u57 (R u43 Z2080 43) 57),(R u120 (R u114 Z2792 114) 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3204,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3929,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u63 Z1538 63),Z2337⟩,⟨⟨Z421,Z3428,Z421,Z421⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1704,Z2464⟩,⟨⟨(R Z604 u5 5),Z3616,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1295 u58 58),Z4137,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z751,Z3792,Z751,Z751⟩,Z1436,(R (R Z2143 u44 44) u58 58),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3303,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3951,Z980,Z980⟩,Z1589,Z2360⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4040,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u43 Z1763 43),Z2487⟩,⟨⟨(R u6 Z635 6),Z3656,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1360 91),(R u7 Z1973 7),Z2710⟩,⟨⟨Z786,Z3839,Z786,Z786⟩,Z1471,(R u43 Z2185 43),(R u120 Z2898 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2904 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z795 1),Z3859,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),(R (R (R u43 Z2195 43) u44 44) u59 59)⟩,⟨⟨(R u7 Z294 7),(R u120 Z3308 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,(R Z3956 u100 100),Z1000,Z1000⟩,(R Z1609 u64 64),Z2366⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1797 u100 100) u107 107),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3674,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1369 91),Z1979,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z35,(R u121 Z2944 121),Z35,Z35⟩,⟨(R u65 Z835 65),Z3895,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3335,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,Z1634,(R u43 Z2387 43)⟩,⟨⟨Z538,Z3546,Z538,Z538⟩,⟨Z1216,Z4085,Z1216,Z1216⟩,(R Z1875 u5 5),(R u114 Z2577 114)⟩,⟨⟨Z682,Z3721,Z682,Z682⟩,Z1395,(R Z2035 u56 56),(R u120 (R u114 Z2780 114) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3101 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3914,Z892,Z892⟩,Z1522,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3388,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4000,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1675 65),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z576,Z3596,Z576,Z576⟩,⟨Z1269,(R Z4110 u100 100),Z1269,Z1269⟩,(R u6 Z1912 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R u121 Z2100 121),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3209 u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3936,Z951,Z951⟩,(R Z1555 u27 27),Z2343⟩,⟨⟨Z434,Z3437,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u114 Z1727 114),Z2472⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,⟨(R Z1317 u122 122),Z4145,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨Z761,Z3811,Z761,Z761⟩,(R Z1450 u61 61),Z2154,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2909 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2265⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3962,Z1004,Z1004⟩,Z1615,Z2371⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨Z1174,Z4054,Z1174,Z1174⟩,(R (R Z1820 u44 44) u52 52),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u6 Z653 6),Z3690,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1373 91),(R u71 Z1994 71),Z2745⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 (R u91 Z3040 91) 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3900,Z847,Z847⟩,Z1508,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3351,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3984,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R u63 Z2392 63)⟩,⟨⟨(R Z552 u44 44),Z3564,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4091,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R u114 Z2586 114)⟩,⟨⟨(R u7 Z694 7),Z3735,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1404 91),Z2064,(R u114 Z2784 114)⟩⟩,⟨⟨⟨Z162,Z3178,Z162,Z162⟩,⟨(R Z919 u27 27),Z3918,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1528,Z2330⟩,⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4006,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z580,Z3608,Z580,Z580⟩,⟨Z1281,Z4117,Z1281,Z1281⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨(R u71 Z730 71),Z3769,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2117,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3942,Z972,Z972⟩,(R u91 Z1565 91),Z2351⟩,⟨⟨Z443,Z3445,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4030,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,Z2476⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,(R u120 Z2691 120)⟩,⟨⟨Z771,Z3823,Z771,Z771⟩,(R Z1454 u61 61),(R Z2164 u122 122),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2927 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z814,Z3873,Z814,Z814⟩,Z1490,(R (R Z2273 u100 100) u107 107)⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3968,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,Z2377⟩,⟨⟨(R u91 Z503 91),Z3514,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u120 Z1193 120),Z4060,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u71 Z2002 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3904,Z873,Z873⟩,Z1512,Z2307⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨Z1057,Z3990,Z1057,Z1057⟩,(R u1 Z1647 1),(R u63 Z2398 63)⟩,⟨⟨Z558,Z3570,Z558,Z558⟩,⟨(R u121 Z1249 121),Z4097,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3742,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1408 91),(R u57 Z2074 57),Z2788⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3183 u58 58) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3924,Z928,Z928⟩,Z1532,Z2334⟩,⟨⟨(R u65 Z411 65),Z3424,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4012,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4132,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1925 6),Z2644⟩,⟨⟨Z745,Z3787,Z745,Z745⟩,Z1430,(R (R Z2140 u44 44) u58 58),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u52 52),Z3946,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1584 u127 127),Z2357⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u71 Z1142 71),(R Z4036 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,Z2484⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1356 91),(R u7 Z1967 7),Z2704⟩,⟨⟨Z778,Z3833,Z778,Z778⟩,Z1460,(R Z2169 u122 122),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2937 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,Z2280⟩,⟨⟨(R u71 Z312 71),Z3327,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1625,Z2381⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,⟨(R u120 Z1202 120),Z4079,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1860,(R u114 Z2568 114)⟩,⟨⟨(R u70 Z674 70),Z3715,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2011,Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3097,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3908,Z882,Z882⟩,Z1517,Z2317⟩,⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3994,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨Z566,Z3589,Z566,Z566⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4104 u100 100),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u57 Z2081 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3205 u122 122) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3930,Z937,Z937⟩,(R u63 Z1543 63),Z2339⟩,⟨⟨Z424,Z3432,Z424,Z424⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,(R Z1716 u50 50),Z2466⟩,⟨⟨(R Z606 u5 5),Z3619,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1301,Z4138,Z1301,Z1301⟩,(R u70 Z1940 70),(R u114 Z2675 114)⟩,⟨⟨Z752,Z3801,Z752,Z752⟩,Z1439,Z2144,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3304 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3952,Z981,Z981⟩,Z1590,Z2361⟩,⟨⟨Z459,Z3475,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4042,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2488⟩,⟨⟨(R u6 Z638 6),Z3658,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1362 91),(R u7 Z1974 7),Z2712⟩,⟨⟨Z787,Z3840,Z787,Z787⟩,(R Z1476 u125 125),(R u43 Z2188 43),(R u120 Z2900 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2906 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z3860,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R (R u43 Z2196 43) u59 59)⟩,⟨⟨(R u7 Z295 7),Z3309,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3957,Z1001,Z1001⟩,(R Z1610 u64 64),Z2367⟩,⟨⟨Z469,Z3498,Z469,Z469⟩,⟨Z1158,Z4050,Z1158,Z1158⟩,Z1800,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z648 6),Z3675,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1370 91),(R u71 Z1988 71),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z837 65),Z3896,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3337,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3981,Z1045,Z1045⟩,Z1635,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨(R Z549 u44 44),Z3550,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),(R u114 Z2579 114)⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,(R Z1400 u27 27),(R u120 Z2045 120),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3102 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,(R Z3915 u100 100),Z898,Z898⟩,Z1523,(R Z2327 u125 125)⟩,⟨⟨Z391,Z3390,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1676 65),Z2435⟩,⟨⟨Z577,Z3598,Z577,Z577⟩,⟨Z1270,(R Z4111 u100 100),Z1270,Z1270⟩,(R u6 Z1914 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R u121 Z2107 121),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3210 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3939,Z952,Z952⟩,(R u91 Z1561 91),Z2345⟩,⟨⟨Z437,Z3439,Z437,Z437⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u114 Z1736 114),Z2473⟩,⟨⟨Z613,Z3633,Z613,Z613⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z763,Z3813,Z763,Z763⟩,(R Z1451 u61 61),Z2156,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2910 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3864,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,Z2268⟩,⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3963,Z1013,Z1013⟩,Z1616,Z2372⟩,⟨⟨(R u43 Z478 43),Z3509,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R Z1186 u56 56),Z4055,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1821 u44 44),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z656,Z3694,Z656,Z656⟩,(R u91 Z1374 91),(R u71 Z1997 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3901,Z856,Z856⟩,Z1509,Z2303⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3987,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R u43 Z2393 43)⟩,⟨⟨(R Z553 u44 44),Z3566,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4093,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3737,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1405 91),(R u57 (R u43 Z2067 43) 57),(R u114 Z2785 114)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3179 u58 58) u61 61) u64 64),Z163,Z163⟩,⟨(R Z922 u27 27),Z3921,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1529,Z2331⟩,⟨⟨(R u65 Z403 65),Z3415,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4009,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1684 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z587,Z3609,Z587,Z587⟩,⟨Z1286,Z4118,Z1286,Z1286⟩,(R u6 Z1921 6),Z2641⟩,⟨⟨(R u71 Z732 71),Z3773,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2124,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u52 52),Z3943,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u91 Z1566 91),Z2352⟩,⟨⟨Z446,Z3446,Z446,Z446⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u43 Z1748 43),Z2480⟩,⟨⟨Z622,Z3642,Z622,Z622⟩,⟨(R u91 Z1350 91),Z4160,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1958,Z2700⟩,⟨⟨Z772,Z3824,Z772,Z772⟩,Z1456,(R Z2166 u122 122),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2274 u100 100) u107 107)⟩,⟨⟨(R u71 Z309 71),Z3322,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3969,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,Z2378⟩,⟨⟨(R u91 Z506 91),Z3515,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u120 Z1196 120),Z4061,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u71 Z2003 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z88,Z88⟩,⟨(R u114 Z875 114),Z3905,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1513,Z2309⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),(R Z3991 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨Z559,Z3582,Z559,Z559⟩,⟨(R u121 Z1251 121),Z4099,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3743,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1409 91),(R u57 (R u43 Z2076 43) 57),(R u120 (R u114 Z2790 114) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3184 u58 58) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z929 91),Z3927,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1533,Z2335⟩,⟨⟨(R u65 Z412 65),Z3425,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1695,Z2462⟩,⟨⟨(R Z601 u5 5),Z3614,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4134,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1926,Z2645⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,Z1431,(R (R Z2141 u44 44) u58 58),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3301 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u52 52),Z3947,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1587,Z2358⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u43 Z1754 43),Z2485⟩,⟨⟨(R Z630 u69 69),Z3653,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1357 91),(R u7 Z1968 7),Z2706⟩,⟨⟨Z781,Z3835,Z781,Z781⟩,Z1462,(R u43 Z2181 43),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2938 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2283⟩,⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3975,Z1037,Z1037⟩,Z1627,Z2382⟩,⟨⟨Z528,Z3522,Z528,Z528⟩,⟨(R u120 Z1204 120),Z4081,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1866,(R u114 Z2570 114)⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,Z2016,(R (R Z2775 u50 50) u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z884 114),Z3911,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1518,Z2320⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3997,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1661,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z569,Z3591,Z569,Z569⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4105 u100 100),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R Z1901 u69 69),Z2613⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u57 Z2083 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3206 u122 122) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z939 91),Z3933,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u63 Z1544 63),Z2340⟩,⟨⟨Z425,Z3433,Z425,Z425⟩,⟨(R u7 Z1113 7),(R Z4020 u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1717 u50 50),Z2467⟩,⟨⟨Z607,Z3620,Z607,Z607⟩,⟨Z1306,Z4141,Z1306,Z1306⟩,(R u70 Z1941 70),(R u114 Z2677 114)⟩,⟨⟨Z755,Z3803,Z755,Z755⟩,Z1440,Z2145,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z3305 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3953,Z984,Z984⟩,Z1593,Z2362⟩,⟨⟨Z460,Z3483,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4043,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1365 91),(R u7 Z1976 7),Z2713⟩,⟨⟨Z789,Z3841,Z789,Z789⟩,(R Z1477 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2901 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
