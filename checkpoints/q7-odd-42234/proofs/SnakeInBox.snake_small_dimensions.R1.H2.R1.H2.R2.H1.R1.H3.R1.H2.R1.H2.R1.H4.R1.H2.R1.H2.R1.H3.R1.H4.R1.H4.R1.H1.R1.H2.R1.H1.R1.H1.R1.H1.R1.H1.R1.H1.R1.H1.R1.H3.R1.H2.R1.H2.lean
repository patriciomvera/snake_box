import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 70927023726655) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 1105937) (lf 29140078338083) (lf 29140078338083)) (lf 11658617006051033448476) (lf 122610245066955)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 70925010313297)) (node (node (lf 1237015) (lf 3490121) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 14630518874) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 10537361557) (lf 3506547) (lf 10537361557) (lf 10537361557)) (lf 1396149973103820838) (lf 5704933395) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 1148553160883421374) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 51133398294557)) (node (node (lf 1450129) (lf 3506473) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 136350717116456) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 7181459491)) (node (node (lf 10330428900450345598996) (lf 3359063) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857203) (lf 138554169589866) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 131407411765419)) (node (node (lf 4228112411) (lf 3473789) (lf 4228112411) (lf 4228112411)) (lf 11511308765289616048152) (lf 51132995510293) (lf 129757943038128))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 11274616849) (lf 3154436131) (lf 3154436131)) (lf 11732696719070832476190) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3473717) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 1603340847750348836)) (node (node (lf 7969822190145161560200) (lf 3490145) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 1695823) (lf 13429788191944845393964)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 6376022087) (lf 206716776947768))) (node (node (node (lf 1286277) (lf 3260687) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218129416) (lf 15301640209) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421857) (lf 69825498701855)) (node (node (lf 83418980732527781374738436) (lf 3277117) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 17047224446) (lf 4228243499) (lf 4228243499)) (lf 44535120453641) (lf 7449894951)) (node (node (lf 120409073901723) (lf 3457387) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 16040714443) (lf 139104127590573)) (node (node (lf 2886000675) (lf 14630469637) (lf 2886000675) (lf 2886000675)) (lf 105015911276699) (lf 52233044189211) (lf 68726792364093)))) (node (node (node (node (lf 548883) (lf 1720445434923434046) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 11274616839) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 999920078253867210)) (node (node (lf 1695879) (lf 3359011) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 12987084341976450695200)) (node (node (lf 204823) (lf 3244363) (lf 204823) (lf 204823)) (node (lf 97318524526761) (lf 138553095848026) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (lf 1396149972701069334) (lf 6107586627) (lf 16040960177))) (node (node (node (lf 565253) (lf 70926889590881) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15301640199) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 68725987057749)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 12886376500) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412161093) (lf 15772442819)) (node (node (lf 119309428007063) (lf 3490135) (lf 119309428007063) (lf 119309428007063)) (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (lf 100344827939109294114947140) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 3383707) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 1531274456545656852) (lf 203416228479026))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92370185240710) (lf 12482723857) (lf 92370185240710) (lf 92370185240710)) (lf 140200686117039) (lf 995415378645057692)) (node (node (lf 14161240211) (lf 3408183) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 128655343566906) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 130307497681093)) (node (node (lf 50031738724379) (lf 3424613) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 7449747535) (lf 15906726061)) (node (node (lf 88521357631641) (lf 11274616837) (lf 88521357631641) (lf 88521357631641)) (lf 32439015923739) (lf 188022797254726) (lf 136905775456473))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 16643981329) (lf 101716705222821) (lf 101716705222821)) (lf 106115557171377) (lf 69825364451407)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 15301640264) (lf 7449600047) (lf 7449600047)) (lf 1477220814650114056) (lf 196819964149798)) (node (node (lf 981886983952629915) (lf 3309933) (lf 981886983952629915) (lf 981886983952629915)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 7449960527)) (node (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 855787295844221082) (lf 50033349713947) (lf 14020102025498287898684)))) (node (node (node (node (lf 1597573) (lf 140204310388959) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 12482723847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 999919527894007962)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624713411) (lf 827491)) (node (node (lf 83573018345606) (lf 3211601) (lf 83573018345606) (lf 83573018345606)) (node (lf 12953460911) (lf 16643981408) (lf 12953460911) (lf 12953460911)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 14832607389) (lf 3506553) (lf 14832607389) (lf 14832607389)) (lf 8120639541) (lf 14295916691) (lf 15906709681))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 16643981319) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 68725718556749)) (node (node (lf 3422740499) (lf 3359023) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 12080382004) (lf 4094009387) (lf 4094009387)) (lf 97926090784102505085681668) (lf 59930162520133)) (node (node (lf 101715094446217) (lf 3440987) (lf 101715094446217) (lf 101715094446217)) (lf 12550840499) (lf 15906480331) (lf 68726792478821)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 121510599237781) (lf 1859795))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 589841) (lf 31338833174565) (lf 31338833174565)) (lf 864796144299262110) (lf 1826911)) (node (node (lf 46730922074131) (lf 3522871) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 1572936) (lf 15906218149) (lf 15906218149)) (lf 5302198343) (lf 128108474179749)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 6375989319) (lf 139104127639757)) (node (node (lf 725166411895472272) (lf 12482723845) (lf 725166411895472272) (lf 725166411895472272)) (lf 11584834533905444192282) (lf 1540282755110715414) (lf 136905708339416))) (node (node (node (lf 385041) (lf 3326229) (lf 385041) (lf 385041)) (node (lf 128104447385737) (lf 17046683665) (lf 128104447385737) (lf 128104447385737)) (lf 869299194305118384) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3178821) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 17046683720) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 1612349146315407398)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 3825623063) (lf 12396576851988690042896) (lf 8523735119)) (node (node (lf 11476983971) (lf 16643981317) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 12765561280206010400794) (lf 16980476124)))) (node (node (node (node (lf 1335443) (lf 140204243271902) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 589831) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 68725987057755)) (node (node (lf 401425) (lf 3375401) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 8338874188302428700867) (lf 876643)) (node (node (lf 18143619768341) (lf 3424597) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460905) (lf 136354743648356) (lf 12953460905) (lf 12953460905)) (lf 5167996997) (lf 130307900334283)) (node (node (lf 2214846487) (lf 3375485) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 1744981) (lf 130857723297968))) (node (node (node (lf 319495) (lf 3293443) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 17046683655) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 121510733455565)) (node (node (lf 10134659219) (lf 3309873) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 14832738501) (lf 68726792478765)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764072) (lf 990910679573217428) (lf 17114800375))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145828) (lf 14630469649) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1144019871287591070) (lf 6510338127)) (node (node (lf 46731190542357) (lf 3440955) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 15302393956) (lf 3288719399) (lf 3288719399)) (lf 13356253318) (lf 1044961022799544484)) (node (node (lf 120407060603027) (lf 3506535) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740181) (lf 14027448519) (lf 15906676909)) (node (node (lf 1335331) (lf 589829) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 136354006204568) (lf 136904768684216))) (node (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869298094524989600) (lf 139652943691934)) (node (node (lf 7822122132367603810436) (lf 3375433) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 16712016041)) (node (node (lf 4093878293) (lf 3359091) (lf 4093878293) (lf 4093878293)) (lf 4228276263) (lf 1728595) (lf 16040943823)) (node (node (lf 8338730055520019054755) (lf 17046683653) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 122610379350171) (lf 139104060407996))))) (node (node (node (node (node (lf 155655) (lf 70927023595583) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 1187975) (lf 55528894275619) (lf 55528894275619)) (lf 11658900734477227884572) (lf 122610245066907)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 10201333784) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 53332555735073)) (node (node (lf 1677910035) (lf 3539273) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 59930565173323)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (lf 1396149973103820822) (lf 745555) (lf 140203773485231))) (node (node (node (lf 73733) (lf 70927023841401) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 68725718605901)) (node (node (lf 1712273) (lf 3522857) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 138549740404776) (lf 129205167022243) (lf 129205167022243)) (lf 46734412128323) (lf 15772459235)) (node (node (lf 10330428896601853558792) (lf 3408215) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187619) (lf 139653681234026) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 129207851638955)) (node (node (lf 6375596059) (lf 3506557) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 1531274456545771588) (lf 811091))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 319523) (lf 11275477032) (lf 319523) (lf 319523)) (lf 106115691405487) (lf 139103053717709)) (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 1026937276495052932) (lf 130307766132963)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 5436465227) (lf 15906726117)) (node (node (lf 53328528793625) (lf 1187973) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 6376022039) (lf 206716776947768))) (node (node (node (lf 1417349) (lf 3293455) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 15302008932) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 6376087631)) (node (node (lf 83418980840616371454885892) (lf 3309885) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 14227767368) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 6644359207)) (node (node (lf 120409073868947) (lf 3178861) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 3422871587) (lf 14630821978) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 51133398278219) (lf 1711438235534458972)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720445434923302974) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 11275395112) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 999920078253867162)) (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 12987084341976450596896)) (node (node (lf 188435) (lf 3342667) (lf 188435) (lf 188435)) (node (lf 106114751783085) (lf 139652607492186) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 13355938164705535475786)) (node (node (lf 14832378013) (lf 3424633) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 6107586579) (lf 16040927441))) (node (node (node (lf 1122437) (lf 1729453183866994808) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 15301927012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 53332555767837)) (node (node (lf 3422724115) (lf 3260715) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 12080185396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505183301) (lf 15772442787)) (node (node (lf 88520954912905) (lf 3539287) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 121510599237843) (lf 2023651))) (node (node (node (lf 79791760605864921497911300) (lf 3178761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668787273862) (lf 12483436602) (lf 95668787273862) (lf 95668787273862)) (lf 140200686117023) (lf 1135028616763703452)) (node (node (lf 7748434236364146507923) (lf 3424567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 4899528771) (lf 125909316706469)) (node (node (lf 50031738740763) (lf 3457381) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782372) (lf 5302214727) (lf 139104127639781)) (node (node (lf 106113677910173) (lf 11275378728) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051498) (lf 188022797254678) (lf 136905775456441))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 16644186232) (lf 97318121808009) (lf 97318121808009)) (lf 106115557171361) (lf 8523604047)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 91277957943850287122169894) (lf 15704342600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142154248) (lf 1612349146315407398)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 1712209) (lf 7449960495)) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 12483354682) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100906021037) (lf 1810525)) (node (node (lf 1187857) (lf 3195173) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 12886278184) (lf 102816082665643) (lf 102816082665643)) (lf 15235326147) (lf 7181475939)) (node (node (lf 86871620378758) (lf 3342673) (lf 86871620378758) (lf 86871620378758)) (node (lf 106114751766697) (lf 16912449632) (lf 106114751766697) (lf 106114751766697)) (lf 1053955576194228418) (lf 131407546245347)) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825541145) (lf 14698569923) (lf 15906513073))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 4228341807) (lf 68725718556701)) (node (node (lf 5570224147) (lf 3440943) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 59930162520101)) (node (node (lf 119307280490633) (lf 3490139) (lf 119307280490633) (lf 119307280490633)) (lf 12148170915) (lf 14027432133) (lf 59930565189709)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 119311307415701) (lf 1859763))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 1187912) (lf 22542605918217) (lf 22542605918217)) (lf 1144019871287689390) (lf 6510338139)) (node (node (lf 46731190509587) (lf 3309881) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 14228652116) (lf 15906349229) (lf 15906349229)) (lf 598087) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3408231) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608667668) (lf 7449731143) (lf 139104127639725)) (node (node (lf 864779649745649808) (lf 12483338298) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559987) (lf 136903762026649) (lf 136905708339384))) (node (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305118368) (lf 139652943790286)) (node (node (lf 117110136316053) (lf 3195205) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (lf 58829174300739) (lf 16712016101)) (node (node (lf 6241361947) (lf 3309935) (lf 6241361947) (lf 6241361947)) (lf 4228325415) (lf 12396644407632502292496) (lf 8523735087)) (node (node (lf 12013854883) (lf 16644087928) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 12765570287405265141786) (lf 16980476092)))) (node (node (node (node (lf 1597587) (lf 140204243271870) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1105992) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 53332555816989)) (node (node (lf 663569) (lf 3408169) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 11275075624) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 811075)) (node (node (lf 13745439023113) (lf 3473749) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084346957107568115856) (lf 138553766936676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497035) (lf 130307900137643)) (node (node (lf 4228128799) (lf 3391869) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 51132995625029) (lf 1071986469257216176))) (node (node (node (lf 581639) (lf 3326211) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 17046757502) (lf 3154452519) (lf 3154452519)) (lf 69823216705567) (lf 139103053766869)) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 1603340847750594596)) (node (node (lf 7969822190145161576596) (lf 3375457) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 15906480325) (lf 68726792429645)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (lf 1116998273120764056) (lf 972894631594852500) (lf 17047683319))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 14630920282) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1144019321196232862) (lf 8523620447)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 15705047146) (lf 4228259887) (lf 4228259887)) (lf 13826056326) (lf 1062975421309026468)) (node (node (lf 120409073885339) (lf 3539303) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 14966989007) (lf 16980484301)) (node (node (lf 2617548835) (lf 1089608) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 136354006204568) (lf 2072701))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 12886147096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 53332690051153)) (node (node (lf 7822230218758660702340) (lf 3408201) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 136355080077480)) (node (node (lf 6241361941) (lf 3391859) (lf 6241361941) (lf 6241361941)) (lf 4228276247) (lf 696403) (lf 16040943791)) (node (node (lf 1351717) (lf 17046741118) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 121510733439179) (lf 139104060407996))))) (node (node (node (node (node (lf 286727) (lf 69826438225983) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 10200743943) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 122610245001371)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 12987084341976450695248)) (node (node (lf 2080579607) (lf 3162443) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 128657491050586) (lf 26941189365801) (lf 26941189365801)) (lf 129206375243971) (lf 59930565173291)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 1396146674166186006) (lf 680003) (lf 1144045712696787118))) (node (node (node (lf 172037) (lf 70927023841377) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 786439) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 68725718605853)) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505150531) (lf 15369789635)) (node (node (lf 10330428900450345598984) (lf 3424599) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 1071986469458690250)) (node (node (lf 4228112407) (lf 3539325) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 1531274456545771540) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 385063) (lf 12080021521) (lf 385063) (lf 385063)) (lf 106115691405471) (lf 139103053717661)) (node (node (lf 14161207443) (lf 3522869) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 12483035194) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 32437673631771) (lf 3375461) (lf 32437673631771) (lf 32437673631771)) (lf 33538930286629) (lf 5436465223) (lf 16980484331)) (node (node (lf 53328528777241) (lf 10200743941) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 5570617367) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3326223) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389089) (lf 8523604059)) (node (node (lf 99516071190675) (lf 3162431) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 14630469704) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154308) (lf 7449665575)) (node (node (lf 837756402579759250) (lf 3195245) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 16040714439) (lf 1957999)) (node (node (lf 6644129827) (lf 786437) (lf 6644129827) (lf 6644129827)) (lf 102816351084699) (lf 51133398278171) (lf 1711438235534458940)))) (node (node (node (node (lf 1204357) (lf 14093889002892771967038) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 12080021511) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 999920078253801626)) (node (node (lf 1695903) (lf 3457315) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 12987084341976316379168)) (node (node (lf 253975) (lf 3457357) (lf 253975) (lf 253975)) (node (lf 11879702701) (lf 15301640288) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 14698586323) (lf 16040927409))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 15704342535) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 68725987057741)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 1053967672365564066)) (node (node (lf 101715631349909) (lf 3359067) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 121510330785941) (lf 2023635))) (node (node (node (lf 684626317392527492) (lf 3211529) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95668720124038) (lf 1572881) (lf 95668720124038) (lf 95668720124038)) (lf 140200551866543) (lf 1135028616763637916)) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 4899528771) (lf 130307766132933)) (node (node (lf 50031738707987) (lf 3506533) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 6375989323) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 12080021509) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051482) (lf 188021991850006) (lf 136905775325369))) (node (node (node (lf 918828892453732484) (lf 3227925) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 16912449553) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 8523603999)) (node (node (lf 117110136283283) (lf 3391811) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 16643981384) (lf 11879702699) (lf 11879702699)) (lf 1477224663142137864) (lf 196819158614054)) (node (node (lf 2214830107) (lf 3162479) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 12013838499) (lf 15704342533) (lf 12013838499) (lf 12013838499)) (lf 846779546229620890) (lf 12765570287955625000986) (lf 14020102025498287898684)))) (node (node (node (node (lf 1335431) (lf 140204310257855) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1572871) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 53332555817045)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 11274879016) (lf 129204361732267) (lf 129204361732267)) (lf 14161633475) (lf 6778806339)) (node (node (lf 86871553228934) (lf 3375445) (lf 86871553228934) (lf 86871553228934)) (node (lf 11879686313) (lf 17046683744) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 131407546245323)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 8120639529) (lf 14698569875) (lf 15638077617))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 25841275035683) (lf 16912449543) (lf 25841275035683) (lf 25841275035683)) (lf 4228341791) (lf 105180088500219139439820828)) (node (node (lf 5570256915) (lf 3178801) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 97926681115943859833552900) (lf 55531981545509)) (node (node (lf 119309428007061) (lf 3277149) (lf 119309428007061) (lf 119309428007061)) (lf 12148170899) (lf 14832771277) (lf 59930565189677)) (node (node (lf 12819095707) (lf 3277185) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 121510330671253) (lf 1728691))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 14227767313) (lf 31338833174537) (lf 31338833174537)) (lf 1144019871287689374) (lf 53332690034767)) (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 14631305306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 581699) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3424615) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447603) (lf 7449862223) (lf 16980484325)) (node (node (lf 864779649745617040) (lf 1572869) (lf 864779649745617040) (lf 864779649745617040)) (lf 105016045559979) (lf 16644776148) (lf 136905708208312))) (node (node (node (lf 253959) (lf 3424537) (lf 253959) (lf 253959)) (node (lf 128105521160329) (lf 92369177608216) (lf 128105521160329) (lf 128105521160329)) (lf 869299194305052832) (lf 122610177917086)) (node (node (lf 117110136348821) (lf 3227973) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 14227865684) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 15638241449)) (node (node (lf 2214830101) (lf 3342703) (lf 2214830101) (lf 2214830101)) (lf 4228325399) (lf 14027448525) (lf 13503584176538449985582)) (node (node (lf 12013887651) (lf 16912449541) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 122610379350227) (lf 16980345020)))) (node (node (node (node (lf 1597603) (lf 140204243140798) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 14227767303) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 51133398294605)) (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 42336097181763) (lf 811043)) (node (node (lf 18143619768329) (lf 3490133) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 131407411962059)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 51132995624981) (lf 130857723101360))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 10200743953) (lf 3154452519) (lf 3154452519)) (lf 8523341871) (lf 121510733455517)) (node (node (lf 12013707411) (lf 3391797) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 12886425658) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 1603336999258325028)) (node (node (lf 7969822186296669536392) (lf 3408225) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 15906611405) (lf 68726792429613)) (node (node (lf 14966841503) (lf 139269) (lf 14966841503) (lf 14966841503)) (lf 1116994424494424216) (lf 990909030104334484) (lf 2039929))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 10920724715757726105608) (lf 786449) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421881) (lf 6510338079)) (node (node (lf 46732801187861) (lf 3178813) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 16644571256) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3391851) (lf 102815008776339) (lf 102815008776339)) (lf 99517816152213) (lf 16040730831) (lf 16980484269)) (node (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 16644776088) (lf 70926889492573))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 10201137176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 70925010329693)) (node (node (lf 7822230220957683957892) (lf 3424585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 1925227)) (node (node (lf 6241624093) (lf 3424627) (lf 6241624093) (lf 6241624093)) (lf 3422871575) (lf 6107603027) (lf 17114718415)) (node (node (lf 29139809902627) (lf 139271) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 121510733439131) (lf 2089087))))) (node (node (node (node (node (lf 286739) (lf 1720445434923434078) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 10201653272) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 120410684874907)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 128653061865496) (lf 58827026554915) (lf 58827026554915)) (lf 5570617411) (lf 12986944728738600452128)) (node (node (lf 2080579607) (lf 3195211) (lf 2080579607) (lf 2080579607)) (node (lf 1369121227842879504) (lf 136354072559706) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (lf 1396149973103722518) (lf 679955) (lf 16040960233))) (node (node (node (lf 303109) (lf 70927023808609) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 1106016) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 53332555767885)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 102266661453876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 15369789603)) (node (node (lf 10330428900450345582600) (lf 3473751) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 483379) (lf 139654620758136) (lf 483379) (lf 483379)) (lf 7315628109) (lf 1071986469458690218)) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 1531270608053633044) (lf 679987))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 12080783412) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 1135028616763703500)) (node (node (lf 12013756563) (lf 3359031) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839556) (lf 128108474425509)) (node (node (lf 32437539397651) (lf 3391845) (lf 32437539397651) (lf 32437539397651)) (lf 33538930286613) (lf 6376005711) (lf 15906726093)) (node (node (lf 10625473221738958618640) (lf 10201636888) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576115739) (lf 6375923735) (lf 206716776947768))) (node (node (node (lf 1417373) (lf 3522835) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 15704662122) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 6376087583)) (node (node (lf 117108257235091) (lf 3277119) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 786504) (lf 7449468967) (lf 7449468967)) (lf 12101424440460528091144) (lf 196819964149830)) (node (node (lf 981871590655615122) (lf 3244397) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 16040845519) (lf 8523735147)) (node (node (lf 87650737709102135901454371) (lf 1089632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221098) (lf 52232909905947) (lf 1711438235534327868)))) (node (node (node (node (lf 1335429) (lf 1720444884026638398) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 12080701492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 990912328639266970)) (node (node (lf 1695919) (lf 3522851) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 1859683)) (node (node (lf 87421443301523) (lf 3178833) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702697) (lf 15704342624) (lf 11879702697) (lf 11879702697)) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 14832345237) (lf 3473785) (lf 14832345237) (lf 14832345237)) (lf 3825639449) (lf 14295916739) (lf 15906709713))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 15704580202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 68725987057693)) (node (node (lf 1812127763) (lf 3457325) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 119858847760436) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 1876069)) (node (node (lf 119307817394325) (lf 3391835) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 14832738507) (lf 1941613)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 121510599237829) (lf 2023603))) (node (node (node (lf 756683911430455428) (lf 3178765) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 1573009) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 1135028616360984732)) (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 5302198343) (lf 130307766132901)) (node (node (lf 10404224882845128286226) (lf 3539301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363446580124630417428) (lf 7449731147) (lf 130307900350637)) (node (node (lf 106113677893785) (lf 12080685108) (lf 106113677893785) (lf 106113677893785)) (lf 11584825526706189451290) (lf 188022797156374) (lf 136904835801273))) (node (node (node (lf 253969) (lf 3277077) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 16912621692) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3490115) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 16912449608) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 196819963920422)) (node (node (lf 1946378261) (lf 3244399) (lf 1946378261) (lf 1946378261)) (lf 4228325427) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 15235063971) (lf 15704563818) (lf 15235063971) (lf 15235063971)) (lf 855786745484361882) (lf 12765570287955624935450) (lf 139104127525053)))) (node (node (node (node (lf 1597575) (lf 140203773386943) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 1572999) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 53332555817037)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 15235375299) (lf 6778806307)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 128658162139236) (lf 12953460909) (lf 12953460909)) (lf 5436448843) (lf 131407546245291)) (node (node (lf 2214846491) (lf 3219847) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 981901281160872082) (lf 130857723298000))) (node (node (node (lf 188423) (lf 3260675) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 16912539772) (lf 2751782947) (lf 2751782947)) (lf 8523341883) (lf 105181121531399715726917660)) (node (node (lf 82814444134824463330082835) (lf 3211569) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3342685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 15906513101) (lf 68726792478797)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (lf 864792845361676440) (lf 990910679573217476) (lf 135255098540210))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 31338833158153) (lf 14228267092) (lf 31338833158153) (lf 31338833158153)) (lf 9371810785588751483038) (lf 69825498701915)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 1572960) (lf 1433647) (lf 1433647)) (lf 647239) (lf 1062977070778040484)) (node (node (lf 102814874558611) (lf 3457383) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 14027448523) (lf 15906676941)) (node (node (lf 864779649611399312) (lf 1572997) (lf 864779649611399312) (lf 864779649611399312)) (lf 105016045559963) (lf 14564360344) (lf 1121531562716496056))) (node (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194036617376) (lf 139652943790238)) (node (node (lf 6641530511650192507012) (lf 3342661) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (lf 3825524759) (lf 114912791199888) (lf 17114718443)) (node (node (lf 15235113123) (lf 16912523388) (lf 15235113123) (lf 15235113123)) (lf 68723570860085) (lf 122610379350219) (lf 139104060407996)))) (node (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14228185172) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 68725718605909)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 7181459523)) (node (node (lf 18143619751945) (lf 3539285) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 136355146301546) (lf 434227) (lf 434227)) (lf 6241787981) (lf 131407411962027)) (node (node (lf 2080595991) (lf 3441021) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 46734814781461) (lf 130857454665904))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 335911) (lf 10201735192) (lf 335911) (lf 335911)) (lf 8523341855) (lf 139103053766861)) (node (node (lf 14161191059) (lf 3424565) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238059478307651620) (lf 12482838586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 954875284410613892) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3440993) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 8707854109071898132676) (lf 13429720636300764741676)) (node (node (lf 8191210140627843104918) (lf 1187845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116998273120665752) (lf 990910679573102740) (lf 25233981561))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145800) (lf 1187936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421873) (lf 69825498701903)) (node (node (lf 83417800140907063963435012) (lf 3195197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 16913006716) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 7449894983)) (node (node (lf 120407194820755) (lf 3441003) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 14966972619) (lf 139104127590605)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 105015911276715) (lf 1794139) (lf 70926889492541))) (node (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 70925010329681)) (node (node (lf 7822230220957885309060) (lf 3457353) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 10805813403) (lf 3473779) (lf 10805813403) (lf 10805813403)) (lf 4228177943) (lf 5704933443) (lf 17114718383)) (node (node (lf 55528088969251) (lf 1187847) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 121510733373595) (lf 70927023726687))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x279448a857b09a6196c683c84912421722682c38b0fa5340e67f87e29a0326a44cc4cff983a266267bc9d90d22134c65d8ce90dd931ee63d89f099d721244a886ec98f731ec4e68109138a009c0128cf7063e0d3c45e88c1118620fc42188451136252c48e8cad0fb232ec4f486f719d62722656c5d3195933f63bb8bb499f721244d38caa99f326a44a24cf787662752675c027004633aa67ac65b195633ce5fb85c8990726344924c7b821227141d68027004627546798c7b19322f544ee8c6f122e246c41f88431136252c65d89e90dee33ac4e44c7b821227141d68cf30ba627744f28c7b190533ce3e987d90f72174c4fc89dd13b22794269857b1906196c678cb7f0b9133be4d4892098f7245c41f8c7a99db31bc48d88431296339a675c23f04b92f563d789bf004203cc5ea8367059e0da2674cbd71289339e3798ce5997627a2671c86112e2239a670c2250dea1b5a46fc99711bd337e3ae84210fe5337626986e699b71a8c3db4cd9844a1bd466bc6a30e861b5a64ec547193933561d18c4498cb00a40128c6498bb0cc4202836490cb0e8c62e483d80fa20f44324cd387ee0f32668c951135223e2667c5830ca617b2666c7b30e4d332e0b18610990726fc0148027004a00842d486130c5227d43fa87f107e2106c20f841d0e5e273403683530ebe169c46089e90f46210c4a586be98f7226c0138023190631ea341c68309d933263b88806998f0c7c1a74cc582c60fba661c75700d9228e20d87f4908f211c451489d931a2272660cc1d128932fe65b87e6997b30cc5e84cbb8052009c6064cb98eb62d4265bcb3b117d32d659d891899671a443734cb189a632be34886ec995b31bc4ee4cab8cb6202a654cc8f1135329e60e893a994b0bec0484ca3908224fa5b8cb71134d328630c8688993f209c32f868b193b15244034c9b91ba100a64cc3a70fa9325e4ce88bc992b30744044c938df21f4a648c8fb191f26744a34c8d9322322e4a1887699132fd45dd4c878ece1bc2642c841131521ee4ca887a99071be411f89c8990306f422c4c7f901615544044c7d80fa054442e887d932e21f263dc25d0df2272263ccc1f101531de2e48553100d31d642489a7101531ce20883e898df00a40128c6e98e312f40364c6f8af6169a636c843113d31ae3d488bb135225e2634c4b70b6d319e3b0806c98cb18a42d44c63917a20fc44d825c98c30c6423a4c5f8c861fc262ec31908dd316e18c847698b31f9c62bc98918ab26744cd4c53907e266c3f34bed805200945f64c5196a622ea627c4471691313641f89529897209c32b880a989310443f94c4797d6231a622c31908f1310e41f8c4193121f0a462c847118930fe1d88c12987b0ec43e94c3b8eaa1e8261cc41d00d930de4c4899d117a0d3a61ac845123930ce2d38c31929625dc48d4c2f869e30b648e8c2b9286230a614c8fb184f267448b4c2597162302611c3a31843089413c4c1f930e30764d489a698331a4460c4c1b97ae261a60cc029004e1af460bcba30f89305630c87e698270c6413f4c11931e1f1a607c4d10dcd303634886bc981723fc4bb898e9813269c4248c07930e1f0a602c6f30fa5300e1e588d590922352600c7550fe52ffe0138025069d2ff6422890097f71d2c3f94bf989ae17242aa86e697ef24945fac98d13592fce1d387d297e31a643d44bef8b06198c26b85c897db15f42d34beb90922fa64c387c497cf1f145f2cba1117922d603e885b105e22d41834be3883611e25f0c41b0fe522ae4b888aa97bf0c841fb834a97bb208c3e04bdb863e0e3411f834f0dda2f6645d8bd7935225425eac7af0f5a16e42dd836703222f4e29c806c97a312b435e4bcf8d221aea5e6c1910c9a14bc29e872a979712f42d9836b08322f2620b806c978f15f43d44bad8a5e2eb25e2c905132a23c25e1c6d90dae14ec3ac806c97831b6436b853b097d2ede2b28bb6977f0a8c3964bbd922e251c2d386bd019a07ec1b54bbb904620225dcc6930e621c2a5dbc2ff01212ed63dc881897670a741f74bb1935222625d7c5cb02122a0a5d6c5310fe12eae3da83db0c152ea614983ea974f1d743f94ba58efa20625d1c947174326744c44b9f821a042c5ca4b9d9506036c5584b9b87021ba45ccc8cd172f25dc4ab4b95848609145a0cb4100152e4e06685a4972307ec36d4b8f87d206f43054b8d82c6182a5c5c84312952e261048a9a970f04241c14b85895a168a5c1c23f07012e062e585a516ff2dc44904b7d8a7a1c925bdc4d315cd2de63a2872496ef0fa43d7881a96eb1eac3924b738b462dc6424891496df1b6c36a86f704512d66005820b16b12db631f806c96d710543a84b698e4e1cb4169853100d92d9e3bb872696cb21745b1c059106720cc4284b61905a002a5afc6a90a1e1caa5aec0dd16b7002c5acc059105a26544274b5787022d564c38b539352231a5a7cb4f10b52d463ae806c969f26544874b4d9092134c3a9c9510dcd1d463a9875100d92d2e286866f0c112d26198840507d12d1e21b8808968b12b45734b4387160e441b28ab0968301f4418899710b92cfe42e807c967b1f8c59dc841133d2ce64bc89a9130d2cde24984910e492cd607985ba966703cc1b44b31844a1b62597cb2d165e0e541128a92965f0e2c1b28b2d87222aa2595c02d017606040b2807f00d9) (ReplayFast.packedGroup 6 0x28404e87c5071609dc119879d105b1d9437446eb872a1f12071ca670d26251c4bd899b0dd6290c1048a47177a368c07183f106c2293c20d840514de292c3988d990d721fac2bc8db681c71bac5218da30412291c0718dbb147d038e6a98a6b0dd6290c6d1838b0f8a26444228877130e21244638bbd0b32082452381ff12f607ec533869313fe26fc6e1836b063a365c2c2858702120e140058db904a620b4092882f02ea038a6e1cd5314d61bac5218da307161f144c8884510ee03340848db89b8312ac35c4dbf8b0a2d826dcc38b024601145294da3977a354c53586eb1486082452381fb1b4628fc1cf87c5130e26444248845118e21dc6dc836506da0c740668109070a094c0914dbd8e621faa6dcc3f10dd6290c1048a471aa629ac4cd8d9f9b12367a6d1c09f013a01fc50180f306d204dc19a81149b3f299c5378db51b0320a452f4bbd8dd6290c1048a4712f6245c0fd8a6714ae2ef46c98da2977b299c48b897b0dd6290c10381ff0412291c4a38a571b4a1a4c2bd8d9703f627fc4df80930106017c02d89c31b7229bc6cf8a3f1b02184c6de836b177a03e4253801b014a02fc05d800b0a2620b4417884f00b218843078a5a9b0336946c085a5094e36826deca67128e1bac5218209148e36e46c48a6e9b73295c3498db89b3f04d46cf836a9b770e945274db98e6236c26dbc613093616f26dac7310fc936ce11f86ec9b6335845294daf94a6358452b4dad8afe16045ad4dab86660cd400f4da58d261ccc25786b89b031a4c35c85a90b461ccc6d54d538dd6290c1048a4712f6251c48b81fb1b02354c6d24dab8afe36826d2ca671b46369452b4da9824a369e46389a910e5369653386930d721cbc3988a6f0fe218ec2d88a5b06d2160c6cb4da38d2615ec6cb85a7019a0da26a9ca670d261f3c6a986b89b0336045294da193fe26fc04980d101b22d6a6c0c6b709361bac5218209148e07fc103899b12f607ec25684ab0942295c6c08d9b874e293a6c0ca5f0d5e020c03f805f00ba016c6c085790b06366c52d87630c761fd42de841106b603b40b2860f1a6e144c33c84970f721eda6c0ca670d2636026cfc4111b32292a6cdc9ff137e024c2c385830016296c416882f109e01646cd8a6f1b3b18ec3f84d9b8142027c3178d550fd536063d48a4f18ba36026ccc3270f51365e18e87a89b2b0ec45274d53814602846a94831932e20c25b2cb6500f9364e2568a529b2304242e640e390d2038a6c7c1090709363618f83829b171c44386851b09f1361e1d582808dd707ec53386930146028404e86eb0e5e1cc43ce87a114de1d9437c8a6b0fe6361c13b82330dd2254442489870f8a0e445238d898836293a6c3ca6b14a61a4c1c58d858f8a2d365a689869b030c9c5254b3381ae0d32375c94703f6299c34980a1013a1ae452984ad14ae1bac5358d81071609dc1c58081140609341c8839703e6291c5998a3e9b03299c34981fb14a612b452b86eb14d6028404e87c5130e21244a88d8104ee08cc6c14d8194ce1a4c0fd8a53095a295c3758a6b0f8a261c42489511242231c25086af0146028402f805d19ba1d943ce87631b02360e26986ec9b031da40fd8d83086236041d183af148e28fc18f8d7d0705360e372876714e61da43b289ff137e024c40f8651173e173a6c0c08100fe10c42288d81148e104419887f50b620daa6c0c9ff137e024c18f8b9f070535fe1d18a4e9afb27fc4df8093020604145ca46eb8146028404e85d30df228fc3cf827b0502134c3b2823307160eac3758a471af7255c18f8109108623341c24d798642292a6bbc765103535d61f38a4a9ae71e143ce4d71909e01626b7c38b0f8935b634986e69ab7194432b8d5a9ad70e743e14d69967a262a6b3c44708e935962bd8d6381b616926b0c4ad0d71357e2568d170d7135764c487be9ab7182452d4b61905e2d826acc4d30b91355e1cb87c49aab0fc423c8a4e9a9b35344c84d538e5e1e826a8c0a11a51353e4d18d4d986a16926a5c38b1a93267c6a3c8411a8b262c3e14d4381b60d326a0c4ad1a7f1ae469ecc310b4534ee142828b0bda17ac0a4814d09ee13c45ad4d39984a1aea482c995120910a6248852d0989109e2148067084d34de2c6860a98bf34d461c875b18bd34d63fa87f30c8a32e24d3c7e7133221244d38b469a670d3c1a8838b07e211e261cc41f187134c629b85330da934be5d685109a5b14e425f4d2b8a721312694c05d00be028c3b187a09a4b34843af87611a49349e690875d0eb634965b6806d1a47107c3fa4d218fe21fcc20e8b6c9a3f0e6468ec045024d2db63208b6c982315842ab879e97432e843e2489f84ba227c4218c109a0b34143e24d1b97da27725a8c18b0a7a2d4268cc31908e1345e5d187be9a2b0bf413f4d13935a344664287be9a1f25dc47f4c43988622f261bc027004a0c7c61b87c29a1b1cbc36a4d0b886e32aa684c9ed0e6227a2682cc6f19ef309c4c44ced908a2642656c2cf00d931ee1d687d497ab0eb43e9437193e231ec1c58cad1a0a0ddc1ba837117aa27341c689c90dee33dc4f44bd58f7227e408489c519da2f544ee89e50af600a4012865b0b4e2454424892112f2269c2e487a90dbe203a682c109138a32b4676838b0fa933b62e98ced13b932b61c58109138a34143dc87d913f2174c65689dd13b2)) (q (ReplayFast.packedGroup 6 0xd2c6128bd09c23036c6a687c49703028404f838b17c6293a07fc08300fe19e402f805b0c9e2e0407f87b90ba903fe5c0865101fe175452b86131c26384270ac1370bad38463e986130de63842709c7b314ae1f3c2eb8bd5076a294c0f68b7f14c61d5436b41ed80ba270c0f682289bf724a42ecc943119d03fe6fd87b70d1e01fc04186750bf2295c5c0857b0142027c50189c3149e384c35286a7003e03fc53585d91c2a11dc23c84470836292c5238b399b320e4459c4e15826a04a406540ff94ae15ec03f8a0300b6270c70a83b3074e044c07f80ca9c2b028404f847708f21f4c218844708361bdc5258a47148608fc1c683211b320e044bd899d1191384e52b86510c2638465318e0f96fe294a706c01900361ab26fbc923133a25ea5bfc57b09a612b42e48b7f0b452e0652b8df714d62e042bd86510c26383451f83970f8a378e6f189869c1b027c04e813f02720e2c705c0cd1c1337745d0cba1122d381e3e18cf71bb937fe3e186891947328c4c54df794ae02745c0809f1bfe04fc51f87d50af6194430980a1013e020403f87af0f7235cc4908849122a377406d8df7148e293c23b8e05880a116a6ffca570ca2184c6ff8e01147d33c66788ddc9bff366c6b78a469bfb366c5234d6f8af6036c6f78ddc9703040452b857b0ca2184c04f809d1bfe291c5c08a6b0b9637f449080cd01b6212451f89871add380e1d78a4e9703295c30986511bfe291c080857b1c0628fc06d8b809c07027c04e807f1406045405c81411c030ecc5274dff813e027403f8a031bfe38045358113075a0502700c1010af6027c04e807f1406172c4908849130e044c6b7cd6f028137fe08080cd1bfb15ec5c04dfb80be016c2fa86489bf333bc4c34df7819a036c1b38a469beb11dc5274df38af635ca676c92919da1f126f8c05b138602fc07e4def9bc624526f3cde7069937b63ea845d010201fc20884509bcb028c05087770e8a1e726edc4d314a535b63b2879a9087038c5338693108629cc6b68a530d76251442489511b89210e0718a670d26210c53787310d76251442489511bb6294a421c0e314ce1a4c6f686bb0e5e1fc45298bd114ae210c2d58de50b06296a6f6c9451092294c6f085790af6160c52b8de514b537ae2bd85a29bd31d943734de799de22ea6f2c7b90ba628fc529882f01c61abc533807f00be017402d89c31bca1d8c31d85bd0fea130424884930036183c3db83db02c9379634980a301421e843ce86f90eca290c02284d30dce254442488f9128a13a435d849b0e6216f431d8a6e9087297c2e98a3f01c6299c349884314e6196c6b686bb128a378e42489211ae704242e54d6d8146028404180810e5e35ca421ca5f01c6299c05180a109a637844248945179e1cbc398879d14de1d943f88d6d0c76255c52d88430ca6249c2e44de189a61ee45338693124225442e486e70ca2252e3b28818905f038c5338693019a20bc51f894b14ae294c2bd84ad1979375e4d488ba929703344a58a6f0d26174c07985b114d6291c6948989107e251c35d8dc98e5e1fc269cc7650f3934a61c887c492971a4c398894b14ae174c5358a5f105237524a5ca530af6252a417c0e30d5e20bc69c8dc91bae34a45354ddf87561f4a6eec57b0b49376e02f805d0d5e1d8c5338693014602846ecc79d0eca3372694c0a1013e293c23c87cf1a51375e53386930142027c52786bb08f2251c1c58ba09bab345c35d4dd197461aea6e4c6af022e20bc6e88dc914d6299c349808100ba016c4e187f50b62295c07f80f900320cd405d82a707da292c19383970af6374e3d48b3996721f126e4c05b13861ee43fa85b101fe03e400c801b017e0cd46e44dd1905e37443fa8dcf80be016c6e74dd1822e20bc041807f00be016c4e187f50b6203e400d80bf0176144c33c86109b9f16c43244dcd8d261aea6e5c5130c2134e6417872f14ce1cc43f98a6e905f299c69c873114de36244178a6b07e203340718a47073a2f9c1a94d9f93121f1269cc82f14d60fc406680e314ce1a4c6cf8a47073a34e41a94d9f87e2299c34986bb129221044cf8d9e929735842568c32905f0fc408b86af0146028402d89c3105e252c39787a10fe21f242d880ff01f20d6c00c801b017e372635687b69b8f144c307494b81c6299c349894b0d762514424895114a6134c37686f91b7308fc521494b94a6038c53386930d7625144a58849108625444608db90fa61ee45398dc589a6370e3b386e69b730fc4066838b06c20d4c523482f819a038c53386930d5e017c02e8a6f0ec61cc452f882f14ae36e44cf884112921aea6ddc65b100d36e62d887310146028404f805f00ba36d43f588250c32293c5398a5b0f3a1e843e78477088e205c5958d36905f15ec314882f0b49038e0718a4e905f32d43f540e3905e29ac07183b1074e290c1048a469677028404f808100fe1f4c23b87b908b5038e0fd882f14d62cec5218209148e1abc050809f00be017423c841b0ec6038a6dbc109147d368e0848d97864e0e0a071ca4301c620fc4a98a670d26028c050879d0eca354e11f86e89677028404e86f9050121de59d8948905f038c41f898912a6293c4178d6f10ed2ef6218843708ea102c52548778142027c3e2847908360e4452348458ece1ba2417c1fb14ce1a4c357805f00ba1d8c3758a430146) (ReplayFast.packedGroup 6 0x3b061048bda9d7f1c8c30848fd931a23f275ecd490fc539c62188e709d7705dc3444eb98d321d9c6a94eb794e62ef45398a5f104e3abc3df8eb5931626344d6880891a323ac4684eb3892e144a758c01b0182372a754c72307dd3a9e11282769c87031c0b24ded8eca1c9a6c4c9c3140636ac3db4bf5933a3a9a5f5cb97124d04a60948a6b1b12298c3488ea914be296c3098bf514e62e045f58a4e97eb194c4138bf49baf307c4034d7786761eda5f5c5830ca62fac7214bf59d5e3a1a094cea91b12298c09480ff17ea29cc3dc881d0faa1f4440c838b1a021be43c38a430fe60fc46f68a4704120c7c11f834b1bae35da5facbf5149d3a8637c8ea097eb3aa452f8eaf14b6195c5de880f17ea25546c48a630d22376c3734eaf814602843b2879d0e8a1d9c5334bbd8142027c5de4ead9c32201a755c33119b536266c48ea980be016c3264ea793361f8a752c7430e493a8e2c18d589d2303341c581409b1336247484ea19b721ba274fc7bf1d3b33dc2d14e9b866a1eda6c4c76514b636243bb8a731d3229ac74a8a5e9d331d5474bc0a301421bcc3d04e958cae209c743cd13100d36263aa80a30142020404187850f421bcc37a8a6b14a6290c6c48a4707363a1a6c4c755185736243f9491d923a30ac1a64e938936168a748c755014602843ce4e8f9bf60e0a5f1c0a1013e0e9c5f14e8d803200742cb4e8b86fe1bba744c383173e0e02743c7c5131e25dc4ab8e8490bf217c03e4da3872e028404f8e110f8a291c4c3841b135211d44638da29d0b1d946808cdc9b4710c42238da3149535a66b487be9d07134c2e64e8198ae1efa6e7ce55149d2e061c88b81148d37164c389a91242376c2e4412994b6027c04e805b00be297c324864d1b9e04a46e281370ba60e2c5298a6b0b06194c3e289871cf326a44908d589b8b297c07f8e7914d6294c2c186531d0229cc05180a109a61724493892912ee250c4ab89b11d0638b43ce86f30e8a298c53386911b893a0e53980a30142027c04080830eca1e14407874508621e8452787cf08ed3a0652987b910321d946808e7f89a639f62e489271cf725dc4ab86e69cf328fc52f83970f8a39de4c389a9124239d62c186531ae5355637a8a42825304040948a731aaa195c4ff80930c26045c2e98a6b0b06209c2e58923124224a44ce89a9128624bc49d89b10bda1a243428cab100e05b40cb8c9d05d237d603e886112e2221c0e34d5580fe280c0894ca7994e1a22639c437064e202c70e83828253184c6398a4b0ca6160c08089ff0142027c049807f140626fc08983270252172c491899d11ae24bc6f28a671a7637d46aa83ca9beb028404f84311be931ce08080ff0142027c03f8a031cea20743d787b914d6044c08a85830ca604a406085cb08ee31cc4908b2d17d525064a189409ceb111c5274e738036058c6e54e7182020e0a737c7b50a1e2d7c1f286109cdb027c04e83ad0ba6395a732c5831ae5392e41f86889b6f0e2c1d98db70705352e39786d692a30fc43f3484987ee1f9a420c8110e491fa639287b307d103fe07f8e651cc6184c3f48a4e907f33bc49d47e994de028c050809f1082352c23b8479102e0fc43cf879d0e5e1fa44cc899b109220fc4a889890f7e29ac37986f914c6290c529823f1961352e050809f07160e9c1d28a6b147e352c08487e70f860fc44c38475109210c422388c71b2e292a420ca6f0146028404f805d00b6291c7368817102a111c3cf879d149610b439783f708f21fac4cf8d4b108229ac4a483b10f9e392c5214e6d948e0c7c53780a1013e11dc23a838b07e21f9c4cc8d4b109229ac46383b10766290c51f8e6b821239a611f83849ccf299c3bb879c81ff399453780ff1b0336045354e43925a25e42f687a902860c7c1938a47189e292a680c7770d32299a07fce6514de398c07f86130146028404f87b91c861f543e985d3147e293c23b84790df21bcc40b844707e2290c531879d14960e4c11f86910e5e0c9c6804e439cc61ee47328a6f0c26028c050809f0716390c3e78a4f07620e9c3d0879f1486291c39788170eee0c7c23a8a6707e208fc34c8d018fd634046bb4e6581fe020c03f863b0ce9390e3e8838b1cc6293c1d88c9907661bcc5218a47147e294c531831f047e011434882091c8609725d8c7a904ba2ec44bc4e63810601fc33c4e51814602847284e619c321bba72dce611cb637f2730c9ad1082255437c8a431cbf1a446d94e5d97ae266272dc31f0716028404f880b0862293c23a83b107e2290c3f38209134a23141a54e5986620fa272bc0f302813956050809f08ee11e421883f11016394e67f87e69ca31e843cf872f0eca393e3f18e4d99fe201a725c0a301421f443ce86f30e5e38e45314e4998aa24f2723c6990dcd391621883809c872ec46bb4e418862206a6f4c4c91bd138ee0668e3a9aef231c4a883810dd210c46bb4e3f81da0daa71ec3b901e60efa71dc49b0b75383670687b69c7308245e74cf999f2231a71bc987109225446a94e358e3e0fba719c9870f7d38c605180a10f4138be3b388069c5b028c050879e9877028c0508c3a9c571d944034e298e5e1ae2713c0db069d38963488d529c4721244bc831f0f51388611f87a90dd23136626897a9c3f0e0470ec9ad119726344654e1b8de6298a70cc9ad1c2f26344aa4e138412))) (q (q (ReplayFast.packedGroup 6 0x34642058afd11fe1cbc18c847703823c143b2877715f2391e2698e469e0b207c3ce86510ad61a2a47fc92515f6231c55683910f8226244ce899b06323c1423848c7880a3462449c7650ca2207a42dc7bf131226744cd8f55063e262c4c689ad1e9e261c4d488c7127e263c4bb88ff117a093c52a89dd143a216c4048807087a197c03e885d132e21444498f571eb21f9c1fe80590a42149434684ed023a047c1c2834f03b6083a42dc31f0f7e262c4c689ad1e9e261c4d488c7127e263c4bb88ff1312267445e899b096a216c32f85490aa61a1427587e1023e0d3242dc31f1ea21d943978f5514aa277450e807d10ba265c4288f571eb22bdc3f386f507fa1e6c02c856b0a4a1a1427288050dca0e02427c7bf131626344d68f4f131226744cd8a5513ba28747a9884f132a216c7ad8809100e10f432f807c9eb7277452a87bf131226744cd8f53109e265442d831f131626344d68f4f130e26a44638a1d1ea21dc403e4f598c5a1f8402c88f385760d2a25ac7bf131226744cd8f55130e26a4463831f07223d443b2898b131a26b47a7893f131e25dc47f88bd049e29544ee8a1d193e01f442e885b132e265442888f310963d4c3978f5715ee1bd43cd856b0d161a34402862d0fc212d41c1834d0236011a25ac4eb09da11f425a4f578e761cf402c4f558c5e0ffc3f34f538fca1f8c1ff83fd0c5a01627a8c2e905ce0e027a7c43f1e9b19844054f4b81ae0ffc1a64f49887a2d927a3c17b06993d163d383849e871824579485780b224e442b4f418cca160c2e44f338f461ae2785c61915e5249652b89df07623ccc57e86f91e7a2bfc18c847107e210142048407155a01b44928955904a2bd2492c3191e7e1d9418f83b115c63d044aa89ad09a626343778925117e08cc1bb8f0a9e833cfc3b28f4092ab25544c689ad1e8336ec57a4f3f8f3214dc3cf4925924a25547804f3d8df20ec479dc7b90fa53ce60d884769e6f0c7c084838f070a37ec2e74f3598aa248a799c40b0fe61fd42388473059a14f40c5806c9e631a4457b48319062002a78acf1508e93cbe3b2881f0ca204243e289871352231c49083850dca173a419c059106622da666cccd07cd23d64c288f49e5b0b6c16c83809e5703341a64f299222265c4794f2788161fca792c98d124a172a791c0bb030203f20f9c1f303e20f9a790c7b30d461a9c78fc2a707cd3c7630c87e29e3726744cd87e49e330b0c1f34f1784861a743744ce380fa338c2204f159e120fa25a7c571169e01f2789c2a307cd3c4619883e69e1f089462e4f0d880a11ca785c34b03f609e2784c1ab02fe0742780cf010dcd3c1e37b87d29e0b0fc43f24f038b062bca780c7a30b993bfe1f783e703062da2706c40508dd171e2e3838499871d6466140c98192383277ec327086e0f3277dc58d0c761fd469b84558c120b4c0c18bad00d9114e22a808b08a53be626987bf1bf2173a75dc99f127e18bc75d87e69def10fc336880a9deb0be41534ef397ca0d2a778c6450c8601b2777c7c118361bb2776c36906ca063407c4bc197823bae01886d89dd314dc2bb4d418d2235026efc6f91bbd34fe2be8d3e9dcf25ec3d44ee5895a2b92771c6f315b13b8610c86d6973708fc5cd4d99935225e46cc4c91992213a2652c04119493b7e3bf844d10353b762568ad09db700b401885ba9db32b0455f8ac31daf15f45c24ed5841212b46d14ed38de61b72768ca1701212f1e2568bc70d722e2c4bf4ecf8a6a1fc2766c38d1d6f082475b8e389d9728cc0484ec9803600746bb44958c16183424a85129d8b060c3074df79b3237dc6b94ca999520972626c4d30f5231343734ec1932a216a75bcc2506953a4624885129d0b1b9c67486b89cb700b40c68cb89cab1ea46fb85c89ca300b401885bc92db26544b649479b263a7a48bca4f025218ec59e861314d6297c48b8eb714c61a445358b810f8a26244ce8947117a379407186bb0e5e1fcc1f8841b0816291c5258dc586420d2a6d1c5a318621af248bca6314ae15ec04f809d1b8a29cc5278da3147e245c6ed8e510202173248bc923124226744d48917130e169474887c49ca31a4404f809d027204fc06683a5075e291c707cec1148537162bd88270cb637143df4de197d617225b9cb9907012cf659e8de11bca2dca6f0c129167a18ec52b8e9914c6297c3098a730cb6383a5b9c129167a18ec52b8e9914c615ec3098a53095a2dcc6f04b3d81fe184c5378a5f167a20945398a4f0f722ed4680881d19fa1d942238a4b1ca21f4472d8b991d41394652987b9014602844218a630de61e843e9872f074e3a14523898d07ee373e4cf87ea967b297c53780ff0c2639545298b3d0f9e1bcc531884319fa29cc32d8dce967b29bc59e8a730cb6394259eca6f014602845da87a10e5e2cf4742c9551d09395652f80ff0c2639543798ec514e63b1e3dc87d09d8b184c07f8a5f1caa1bcc53780a301421e84397874314ce1d9c6818dba9cab29bc531869114a6134c72a86e712a625544ce898d133626b46dd8a73176a1ddc5338ec38e621f8a72dc7b9103a1f5464c8431148e0c7c6db4e5594c6028c0508765176a293c539865b0f3e395452984d31cb539ee1f887ea8ea726a43a94dab9386280c6d54cb5996a168a48cc98d123125264c6894890eb263443a49019cf626ba2ecc5d91201) (ReplayFast.packedGroup 6 0x28de2dd818f0b6d28ce19a85910f6d282e07f8639141528be3f283f7156218645574a2b925e18644c04a0780320cd45034a2780d20592511c02f005a0db250fc691047e286e47786ed142f17141c24a138db626a60f589a8941f08245ef4a0b8bee18f44db806c940f03b4501c36906ce0b3c1154a018332255a4fbc4c10b6d265e4cb87e29377143c24c49b78e4a0b1c39649a9858608a24cecb370d4612f42888724932f2b1430c8ac2932b081c5e7498d904a36ea00fc9df003d26164eb8984930727dc4c1498193ce26024bfc9f312fd25f64fd897c92f327bc4bc497793b625da4b8c9cf12e125964e38964928727ac4a14939939624e2499c9d3126524be4f1892e8123270c048492d938624b2494c9c1125100f6015803c806726e401948e9804223a2027c02b009d0136015804c809302540244047812a011a025c0950095012601a8048808f00d4023404b806a012a048c9bb0121005e00b8090802b005404840138026024200fca1f003d261650b801e930728dc00f4981944e007a4bfca33003d25f651d801e92f328bc00f49779436007a4b8ca0f003d2596503801e928728ac00f49399416007a499ca13003d24be511801e925b280c00f49299402007a043c087003d0216042801e8083010400f403d807a007a019c033003d23a64db801e8113022400f403f807e007a02cc8e900b1002e474800a90e323a4438407d927201f241cc939107121564b88854907725c441d483792e220da41ac985106922564c2889490db2614436490d932e2592483c997120d229e4cb88a690d7265c43548e5932a2392452c9951149223e4c6888e91df2674773448d933a1232431c99d10c523b64ce892e91af267446b488d93522232175c9a905d521664d4885891d726a4496486191d6218205bc8eb016d236e47588da90f323ac43c488992862222459c943126522c64a189288a5325dc29442bf92ee0afa0f3c97703cd1ea64c187a8915f26043d4488f92fa1ea2446c9790f51222e4bf87a88a532434294448d91da1232444c8ef09190bae45882ea90cf22cc17542bf915e0afa0f3c88d03cd218e44581e690c3223c0f348599112079a05bc867016d01f6431807c90ab218403e405990b20162429c85300b120ee42a8058801720ec00548399072002a41bc837001520d641a800a977f1aac5df4bc78d262f1a5e5c03117953a163488e84973f00dc5cf4b9580722e52791c7c316212d4604f8b508193031c0644eb18b2a3ac2708c39d1c2139ce2ca8e729ddf1a4477749258d462492643c699190d30f637b8c3c986f0e4461b430781320c1a0e3c097038d038601280e08423009c108420d804e0832109c0270425083e013820e896700a425944b1805212c2024c0230091011e01180468ae7026c2b94571813615c2025c0230095037e01280de9e1f0e9c62e4ee987463c3a696c0a31dd134ae0188d2c89b300c469540438086136226dc04309b5130e01884c2809f00f40274577814615da07bc02d01ed03ee01680fa81f300b407c40fd805a03f218dc0a10635075604f81d483af027c0eb404d807a01320e8c09f03a12ede0218bb6822700fc0894111807e0442125c0410495045601f8114897f00c425f4231805e08c20e9c09f03a509260208248849b010412644c580621312260c0310981131e01884c6845f00bc117422b805e08aa116c02f045908a601782289e13027c7844e91805a3c8a6a2c52d1d2110a6018842899131bdc3eb498b842e088415349558322193c427c06b085d12d652b89df096a111c57f898b0632255457e884f1ec9266e6448d44931712d42238aff13362bd44c58f5a97e31434304499b97e21eb425a844715fe287c52b8443088a024421889df07620c6437c8c111eae1cbc7ac8f6515fa2bd465589ab133a266c3f186130c323d0a5f8c4b5088e2bfc7ae8f69109f0ec44278afa92f726744bd8bf09ed33d7425a844715fe2bd44138c9315f53d767ae8af49ebf0ec46494f5d9ebe0ec47ae4f678e8a1fca7b2c40b16a211e27b1c50d0e493d7e6498f5c931726b44c6898b1ebd3d860e784789ebf1efc57d4f5d95f612d42238aff1a263d6e2188caa9eb3159c2ad879e9eaf1e642ae87a09ea714342b44f2f871e2e1a4b0c97712c1231e46387c29e3730246dd4f158e36183a45fc98d117d25764ce895c9e0b05fc2394f018cb63cda42ec7b9103521467aa876d00fa21744cb88511ea61ce439b8058924b1d34392852d0da9231e78d898890b706dc1f444b5924a2bec46384b5109f209c57a44b594ae277c18c8f010632249457d8ae3096a0ebc53f83a3155a0e2c4638af510b6213a780cafd081611d45a8c7f316a21fd2760c7470e9201b264fc29b07cd12d625a8af4917b05ec3f344b5924a2bec4638ae314aa277450e8a5713be1efc4c4898b133a26344cd88bd127e26b418c847108ee0fc4202840b0812101c0e08aad15fa01b418f8391096a0d2c3f2851505763d3c7aa8809193e3d224abcec100f9231e57a88c715fe249457d8a5710522bf418c840b08e211d41d78f091e2a0fac5bb833705f21ddc3f98921858e0a9a463c92515f62b8c57f88c7075e29fc1d18aad1ad6261c4d48921131e25dc4ab838b063e3cbc08488ff89a63c02463caf5124a2bec4638aad07221f044c5898d127e263c4bb895715c6)) (q (ReplayFast.packedGroup 6 0x16942d185eb01aa11f426e851d096623c4482895716c213ec11d81fd050e079a7ffc6150d0a151451489e909123fe448a88eb0bda17ac0a685171fbb1a7434c8fdc9ff312242d285a301aa137428e8ffe857f10c415f8a9715e62ab42c183210d2223bc4648fed871a2e0a484c69111190afe218857b057e27845108a5915322abc584820906421a4444687a9128a245445d8ffd0b46129c1c68fed046e0f264688380857f15ec8048ff9151e1a4415f8305864e23ba15fca45141a273430a857b124624f42e485cb0d0a1a242a281992016245448d8c3511d617b42f58149029a121428b88af065a0f141e48831106a2cfc484885309f60c1410382bea017168c2568aaa9ff318542bd87bd06423f9c34888af186a15ec7fc50098af610c45128b1313ca297454d8ab104120c847f288c91246172434888af11161ea461a88b3171623147fe85eb090a401e1c68381046e3fb27fec6130fe21fd439783f10d7e16841a84bed91da2fb430a85a50bd6168c342868902ea029c2428519013600ec7fe8691151e401619088ee9fdf3fbc4d64fe387661f5250fca1f1fc640063dc881c9fc73ecc7f18ac515822b3c5638ac30c2a40046138ed8a007172c348819f11de053c191883510fd40065608ac5158615f430a8a491422248c49e89ab0b92172c34286891016201c2a2819905d2215444090010bda24c448c8ed8a0030664057816d029d0afe39a82be9fc73ecc7f18abb155a2a3c5588ab3139a28345228aaf0c2a15f47f08c2711da168c2f685eb095e129c0a58149029a3ff42e488b11362202c4038439078e153c59f88ef0d2e20c27fecc8f0a961a44477832d106a242442984fb0e6a26527f1c3211f663f8c57f8af715e6160c7e28fe09ff71fc43fa841f0ea13f8e1908fb31fc627a45148a61161a2c7458186150b063f8461388ed11de168c6ee85ed0bd6120c06d80d5029614647fe8ffb1fff12cc478869d16c13ff64588cef136224ec40584391f813fee2e484dd0d0a24ec7f9cc1d1ee53f8e7d98fe30afa3fcc54d8aa50c2a3f846138ff98b4612b454a4ff79ee63fd647789aa9fe715f47d987bd1fce2c547f28fe09fe32eb424c853b0a721fc27f6c321069e371406e80d507e20fcc41a87f510a6184c7df4fe78afa18547f38923127a172c342868906e206641c68fec9fdf1a444474fed8d22026c104857d0642223c45787a9126230d446285ed0bd637746e281490a2e036c1f98feb838e3fa641d88869fcf15f47f2c3211f893f8e7d98b0b16022a641c6857b0412296451089e11fbe3f864d58f729fbf0c846138c9711de0d3c6e286950d2e037406a83f316c235c47e4c6271f7f12bc2d14a1f9f7e207c3b28a1f15f62a8458c8b0715962adc2be83210d22388250fcfbf103e1d947e48a1f15222b1c553839b1fb71f0c4c78b971c49287e50f8af7152e2bcc5568fd98736160c7e3c3211fb1287e7e38a8f15661efc4c4898f130e2e5c5a98fb5064e287a7e3c3211f8e15f47ed8a9b161a0e6c7ec4fdb8afa0c8430a8fdb13d22a74514839b0f8626244c38991184e23b44778cef12821a7434c869b1bba168c2f58bef0d0a035428e8fdd89f620d44844fdb86423ed47eccfd30f853f5e190839b04121f0c6828e9f1312261c4c884af094e309c64b88ef19de25046ee834b0d2e172434280dd01aa0fcc01d809b16b53f563df8fd39f8a26227e3cfc71ab93f267e58fc9158a194c5614fc99f923f465588fcf8ca62aba7e4c3211f923f364c48fb69f972bd43298af29f933f1c2be88ef0d22194c5864fc7960615ec7e2c69111dd3efe7d98fbf15f627c45888a3116322c1c5658ab70c2a15f41908f95135a26ac4d88919111e23b44a08fc51bb93efe7e38fb31f922b145608a1114922a9c56186150afa1efc74a8989130e264461388ed19de30744a08ddd0bda17ac2e5880b0d0a037406a8fbe9f933f1c7d98fba9f8f3ecc5938b1d162a27e451c8a71154a2b3c57f8b0b157608242c187bf0c2a0e6c19089891d3e309c64b88ed11de12bc25385a5069617b434b80a902de0fcc5ad4fc58d2a1a5c2f68689015205bc06d8b6102963f0e44181c69f8315f430a86850d12327442a8887038e05b40ba85ed0b4a24644984fbf833e053c2a182e910fa2cfa7deca9307362aa27ddcf731f7326b46428fb78f863ed61ca8391151d3ece7d9865b0cca2c027d9cb150ca62c2a7d8c32707013ebe14a87289f5b2c4430c8b069f570a8c77f4fa981ea10641b34fa78212173a7d2c397072a29d27d1c7ad0b6a12443074fa1873e01141304f9f962a18645854f9d836207427cdccc300da3e6625e86da9f2f0be417e81f89f2b2b2c7b98b269f270a8c76087269f233b043924f8f811e157c7c6c72d136e0a927c5c5630abe12627c4c06500c219347284f878376044a7c2cf7314f1211634c88449f072c3c30c8b049f033dcc55e4f7b9ef63dfe591873116393df60db81649ef72c8c7ba8b1c9ef320bc5314f778d221cc435c4f758d261ae2775c02f1dd53dce21b880a9cbf2c7472f8aa49ee3022c33c4f6f805e00b41b446778d560ccc3db46738cee02343394f6d8112021433c4f6b8b1e1aa43db4f69837604527aec36706da0ccc115404f813a013a7a1c00d001e0cea773cb0d0c322c0a517c1091501265e4cb8a2f0fc528ee51b864d0b6d) (q (ReplayFast.packedGroup 6 0x405e1d98ae0a02723644988d3b079521c63578fb30de640448098ab5155a2ac4557857b0c2a3dcc4d689ab1362246464188ed128216942d185c90b9617ac2f686850d12029c23e84f10292137408c84b301be21c447b501595e62be42c18fe6a02740447d9901306422bcc582857b1fcd404e19090111f66160c7f38a5b153d4046351874b0fe21fcc36a8539201f06443244fe597ee201a4f1c0db0c2a169215fc2351f660afc4f18ab91546296c59449e39f66278c58586f315c2160c7f286991bee2a347fbc5d31f75278e7d989e3155e160c5548a47139e287c55a83271fcd278e7d9832113c62c042c18ff715ad403637986d69fef297c4f38a1f1fce2c3a7ddc3b30fb1278e7d989e294b73dcc4d688cb064210dc7f649e39f762b5452d89e3143e2c147b989ad1c2e3fda7fec43707053fde54c8ff7047e321a7fbc4d315c93eee19085831f762a4c4e58a43143e2a7c7f3c6990ece23bc7e6c9ab100d3eee7dd868f1f9a1a647dd4fcd8b061bcc3aa86d509363f3426985c9124e22c468789b109ca201c2b587650f2d3f365688aeb13b6294c50f4fbb8b060c843de85991caa23bc44688af124624f44d588bb1166172c405880706e23f9c0fd87670eaa1bcc36b84d30d462baa15fcfb3057e2c2455c8b2515462ca42c1832107361f0c4c4898711de30747e642bf857e2aa44e78a4718bd3e563b38e94857f0afc53989fb18be2b8215fcfb3057e3eec55042bf9f660afc7ca89ad190a3b6456e8a6b13e6317a7f9c58f097612627cac3c11f2a3f361cd88070f461f0c4c38cef0dbe172215fc321057e2a8454c858311de3f3215fc321057e23bc2c18b07073620ce3e184859fe6261a15fc3c1131226ac76c8f94846b3ecc33983c1057e08d458d8ab3163a2c0c19085831ee626b44478ad913d6298c50f83c78d322c5a11ac67307820afc2cc8fb3046a0f1c5848b1315722c944fa8aa31652160c76c820910650f1e7d98ff715762ac44e68a0d148a2adc55785831ffa1efc74a8989130e23b44778cef183a0cb419785c90b96202c2a981a508720f1c42f85f3090a20d27fbcfb306421a447fb8b0b13c2288452c89e31532296c583820907363b6456a8989130e287c6478c97183a2c1435d834b1016201c3b687330e6a0fd4804c43b08722d927fbc3210b0622344c38ff7164e3b645524ff78642160c7fb4ed987361f0a433ccfb130d20ce4c489871322325c4768cef183a25042e485cb1fce202a11acfb30b3208d458589e11442278c54c8a5b155e2c24104832115aa287c58286931ee626b445f88cb111e16142c38437071a0e041c18dc5069e08dc08483f501c220dc437451790660c1a11ac5831db2145c218823515722ca41908866846b10c42c18235157632ac7fe9002846b10c42c187bd06421a4444688af11de222c72a8945127622c445989ab00763f7c2e5880b06e227ec5398aa504123f9480486131de217ac34485ed1a760ab427a848509e206640a4814d16c6214c41a8b3f046a079a804c7f10e5e38e2803cd731519145e2c1851715762ae47fe84371956400e4d68327111d3ff652389cf0d262ad450f8aa89fdf05345ad45178a2e2a8c52189cb18be2a4a28bc3210b063ff480185171652219e7f78caa8a2f0c842c187bd0d22223445788ef111e395449d88b1116623244d588d900763f7c34286890b9617b42f5880b0a8a145c0e0819915c20dc40a4814d090a3f9469d83cb07e20fcc23984751ae20e2c181895716c23d4411a8866a0070c842c185990d222234457893b117622c47ef90030b953f8e2e98fe29ffb0c842c185991ffa2234457893b117622c44598fdf0b96400c10485830bda0f0c1c68dc4a0071ef41b882090642160c30d8617071a35cc0858dc5069e03841f98fff90da214a7f3c1a51fbe00ec21c88070aa621544ab886f110e3ffc2f6868902923f9a7ffc3210c36185c6b883f306a23714053839901c13ff67fe843716513ff634984371fc93f9e1e181c7073237127f2c9fb14e62c8c50f8ae09fbf026c04b868a9fbb1d143f84ed9962a2c4c4f38a5f15620c8456b8a1f161e1a4c7fb4a1f9ff61914321875118721fca15fca1f057e2b1c76c8aa69fb323b480185ec9fa30c7c4774ed98d220c7c5608ac30afa2b1430a888d122a3b6215fc2bf1f963f447ebcb0d0ca62c0a7e8cfd1064210c42bd8fd90ca627845108a5915323f5c5844fd9864210c45128b1313ca297454d8fd79fca08244648691111a251448a88bb1ffa168c25390068917296c00b8013002a24ba15fc2bf09162bdc58c89e9153a28a45868ab316063f1e1cd83210af618543e18989130e264461388ef19de2fb64a085c90a873fe4342448b89162a5c5798aad1fb22bea245c57b0916150c55b8aaf0f7e26244c38991184e33bc4a085c917da172a2a1c57b0a8627845108a5915322c1c104839b0f863f7c4c44543864215ec2a18aa10d2222344c383910f85150e30a857b1fae3f9a245ca9b16222ac41cd8fc6857f0afc57b89e9153a28a45868ab316061854190857b1ffe309c47688ef0b4a168c2f5848b01aa146480485c919de24ec34285431fb9402e259800b11ed402630a85a30a32169406a848b145227a42a58fdc9fff15ec190861514c228a44f48923127a17242e586850d1215140cc8fff111a22bc44589151166) (ReplayFast.packedGroup 6 0x26ac45f8c8518aa235c42483cd0796184c0a182830f7e2a847d190e1871e29d27d1c58d0ba61f542dc85b70f561ebc7d180cd01ce34dc307893921c20d42872c0151271438e4e48a4106420fdc831865b101626b44d588bf18aa235c6e2834d10920f341e582af03ba02a4316885310ae20ec44a88ad1102083c0a88db500ee0a3a86ec38d21b943862af81fb0cf207e4045824aa1bf00544bf50dd8bbe0c841fb906321b6267c4cc88bf11aa30746e28f95069a0f341e58809101607f405482e30cc2054444088ab0ece0a3a86dd06306420fdc42487e50c5a300c32d880b135a26ac4d88875117e235c4a08bff069a0f340548fdf16c6436c429506386420fdc83150dba17a24444368079033e065c070868b024a01142b850639eaa267c4cc88bf11aa418a86ccf55196e3d2a601c3211805435e7ff80e0a1ab268c4a08688a03b18b480e50d3814e161c2e54c9d96c6327459f50d1862e11da867c885167e071c2b6868a993b197c52d8c9d0c5a3fac34550cd8d32223a865c705051d432601280230212048a863c5070aed43162768a50a187230c6458122a18337147ca81fd16b542fe25d85b6a17b0c847ca834d107602a485dc88102a142c611a90b1162a2a9485ac38d216942e60cd8688a16b18a4424899f117e24645388a3913f20c841fb8dc520d63e541a681fd01aa15ec6f5888f09062d846b884a915e142c6190823507ee10dc85a89e514ba42c403b857b0cda42ec40550b19536177c85c838d14ba279419083f70ee642c440450b99536177c85c50bb935a26ac4478c5511ae21243f283cb0c6218cc38281e50566215c456828ea17328944f28a5d071a0c841fb90b718fe42c64d689ab117e315446b906b1f2a21241e68631216221ec6b850b786420fdc42a8957110242dc42487e50c6218cc6b88c039f2a0acc60188baa16f0c844cf8999117e235485883cca16b18a4859c84919f733ec4cc50b1864241ac1a680d502a142be2c080d50b4942b65cb888a9c271a447094c778cd631da850c5530b9133ce3358cf3199141fe39d8b5a94b7197c83f4235846a296c85050ab8d262ad2840c613210142a63fa87f30ec22db2853c957167e414468f8d4d0b4612bc2538d7101a620c2852c69117a1428655c90a11551428e4ab8b3f20a2428c68f8d4ca14703640688d71094620c2850ca47139e349a84fc6970d2a20c282dc65b20e1296e11a8a5b1626416c56b509d8d46426e3b38b0ea0b7297c4f38d2694b7296c82d4d1f8afe160441846839186322c61a88c11a1e2e2c06d8045095a422c3418d1ea133126c36c50698d461b5a52dca5b0469348683487511a41296e52d9092a12f24746ee425391de23ec4a984eb04a61bb284ac88d128a1aea849cae114e627ec693508fa11e2b72848c09501320982847ca6b13e6349a846c1430c15422e25685a30f462f42844c2dd05ce0962843c48311dd42163e18989184e35342d49043095e35c23fbc7f70c160fc40a183cca107160406a8d4c894715fc25185a2a1030fc43fa507f993a1a1226ec4dd0d1541f625685a894b7196c52d50698c82348a52dca5b20d141ee0cf8382a0f33f7c7f58688a0ef1d544f550758afe1a7c44750738d560a6439350718af6172a837c10914e941b62bd888ea0d70c841fa80dd069941a654989cb1486349a833c1b108e9419600b80130081418e1a6816f079941863a186daa0bf1a8c3a786daa07308243488e390ee640e282ec2090d81416e594865b14b62a8a22ac7f50fe211543054efb8ea21fca762c63b0fea1fc4169858d1ca23bec762874b0ebe01b40c1818d0c1e16f482cc55f1a893b1631d87f50fe20b4c2c68e511df63b140c6806d175a183c05d8f7c9d8b0b4c2c6863b1ca216f429d84c100da1244762505795622abc32b8f729a9b35343e150558d322c3a829c49b0b4d4146315862716c5413e1cd8f9586423e52826c34f20971e8c2cf86bca09307f41028daca08f30b42d45045873230be06d8c2f1ac5410e2bf858116c14106313901ca0231bcc8084b858afa18545c2503f8b1620d281ec437207708fc7d850398d7a2cfc2928b62a06f1cbc3f950358e8201644b55033841238ea818c4dd0d0938ee6478c970d7a38ec1a7502f930e3074816c767168d40ae34f90298b1223ba813c1c70d19409611e902384722d02810c7671baf375c3e0501f8c2e40762b78684a037070423a50158db21b5416882289f8f34c42bb4f9587e608141a545438e96150c77887f097db162c2c4814b1681150e3b086a30fe60b3c16286db0e4e1cac25d85611a5d0afe4828d70846b3ecc11a86af057e150c57e8b0916262ae451a89f5165218541908f7310e315ec4d689b11232320c5f6888e8a871abc7d988710a862c9c58a89f914722a9457f8b0b1f8e2aea2a1cfb310e2150a683cd07130d150e2a18ab1156e2abc7ca8e95156a1d9480d4543864240742c18543202a2c4280ecaf3160e15ec80ac7bf1312261c4778cef183a3f062e486df100d150e19086af0b06150c4058807087610e43b28fe7203640545168a651f822c7a2a1c583135a26c448c8c83190a223c4a085c90b961efc01d837115f618542a14fc18f7e18544c88e1112823f0280dc6a30e961c943f890198fe62eb480748719f6621c457f8abb0af60c84379901116461a6472a84d315e1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9288cc7390fc9445e34e82390dd1445624891138a5a1302888cf0b0b79435686a8848a21f134c272510d8afa168a885c143079d44262659100a1970b6c12f41e583ca432a883c4bf0db532de65b88489a870e646a15105996e0d32881c58d1f6524063b884d112023322880c5850b9143fe60e90fd9c5e2b6a87dc10120e143e62bd85c8a1ef23ac49d50f59efa183a858d0b10c1143ce3a186d498fb18a463e50f18db643be4d4872aa1b3186c86c50ed963e1a4c58c50db8d561eda86cc1490bd942f602284e8a16f06dc06550b1836e183a82bc1c71fd31a2c28f86889e8f143c4c24f0b830202ec07b4cfb830216f2279c32109e52cce3ae87f8910f1d2c3fc44f387ea3d1a243c32107ea2cca11ac235090e2aec5478ab109e62abc30c9057135a26ac4d888cb12823fa2279c487046a2aec4438aad148a28344e68ab1151e177c7858cfb135a26ac4d888cb1c2e315446b895d12823fa4316862f0cb60c9c21b90b516c635c443d88a521620e4c1c18fb1020a040c057823704760f341e88b61167e1f84147869f0eda13cc38550b1864e10dc85a8a770ba642c285ac3f90fca0acc1e550b194ee10dc19390b5047e0e2408690b0a16b0ecc55450b18c5a2734522862f1ae2229443d8b631222221421b8327141a1f6411f8389108a02bc0e383d10d1642d403d90b10ae142d659f828f0ee23c5a858c6f31566134c3b98cb2a0f710ec21c8b3e9fd331543f387e307f20fec32d8fe9086e0c9c1c98b869fd329144e68327086e08fc1c4810d0d121a140e385211fd133ee2438cfb1575418e0d88678a04f1cf44ca4ffd864e3ff2785c4871e162aea7e1c80b087210ec3f387e30d0a296c1fc852116c93c2e55b8a8f1f6a10dc6a3c7c3130e2d4c81d48c3847e2d5c5ee4887951e230c1c98ab10c5229144e68cfb135a26ac4d88919190631544a087e70fc60fe41fd865b0af6221a67dcd0b1561300e295857691872ac421b8cfb15622a3c21b8629148a28344e687e70fc60fe41fd88c31806202c4d689b11232232c4a086890d0a14846b8832707063ec408c823720861692621ca470026005c00a89709807196c55848c38c521f9c1fd83f90fc610dc52289cd0cb615ec65589ad136224646418941110f37ac2e586890a4a20ec4438199038d178652d8957193a220c2909026890f08d424385e1154a0e3455288c315fe3e7c424899f190a320c46588bf16160c841fb834d019a1f0c5938fb31806399454648c3a16a2c522f0c487046a230c1c685e0932f18a478545e1890e08d42f088c395362a6421b84e68bc3121c190823507ee230c5808437132e22ec46288d5183a26941e6880b0bc221224cbc43707ee37147ca81fd18862c0452e89e5144a0c841fb83c1132e2124293862510a63ecc4058583135a26ac44788d7079a053434d88349887266460e8fb31015230e2438235086e230c67d84e70b32436a49acfdf14b61a244ab81751f85230e19083f7086e139c4f08a2114b22bcc31488491332235460e83cb1012202c63f82e30cc242da273c6190cae212467f880a890f24d4552838d216224d457f858d154a29c44fc8b150bbe0c8411a83f7090e418c27388bb118a2d4c46a89a5079a0f2c42487e5056618b441d8881070602be0cf80af02a1139e57f88c3164e418c53889f906420fdc1a684e7133e266446588fd11aa0f3462190ed20f642f2621c0a901c221a443d8383033e0542273c3f706420d34066906314e228e44fc88490fca184c31685b90b7a174c24d8a8d15e2033c02290c10b0a132c2738f9510ae22b46e281fd06420f341e590bd00ee068c8658e549187310c4618c7d9a922122461c3f706420d347ca906314e227e43168d4710a6236443683cd0f862bc485e80a91322067c0cb80e1191601140924487a16224d457f858d154a2c542ef8321046a0fdc2438b271186267c4cc88bf119623f446a834d019a300c54690ed21b20c8445f834d151a033c5528dc503fa3e545388a3913f231f442b90c1079e22b4170828f0d3e161444750ed95e201142b78fa389a613aa601caa50ba6013c57083b3027a040473448c395fe2a942c68487164e177c1fb88491eaa1f94316872f180623044618d0f172e322c7d187390e7a2c8c58e86a30de61b5c4d4872715e21d94875c4d3047e1bba7d1c61315fe29c451c89f916c63e8c5468af1008a439c2198b3f21d315b426784eaa1cf06940cd8124a1c706a432c8b3e9f4729c451c85d30b6e126c578843508662cfc267856d09c9300e3098a71147227e41908dc51f2a0d340fe8857019a22b42dc85bd0ba6126c5468af1019e011486085850996300c63e83cf09cf236447e8c8309ce19ec2e44c7d834242f2601c2e1051e432c3838889115d121e6a483f710923d543f286130c5a310c1fb8aff0642351c46c8a71147227e46e28f95069a07f44298857019a21b445685bd09361f0c5788989131e343c60180e1218201142748489090e23ba601c0a9015a0f3c47782e1219524d685885df046a3e8c54d8437071a29744f28a2506420fdc49a899f133222fc46a8c1d069a0f34404880b18fe05bc0548773034631f249ac32107ee21243f28527180618d40b9817b079a0d3445f88d88c6b18d441d8934a1bb310c1a64fa3a162177c190823507ee10dc86e8a9721c60e2c32d880b135a) (ReplayFast.packedGroup 6 0x3da48d691c513be35bc4e383b31b9a04e43e78eeb238f276c5bf89eaa38b46b41c58253001a003c00890fb1306279c8dd87af063a1ed43d9863b1db6174c49787cf13b625942c18eeb021235cc4f5892b11a20e0c218881b0eca134c3488e7ca35b0d54129800d001e004487d898323723da4198897113ce46ec3d7831d0faa46b431d85d3125e276c4b2858309a635641c781091e6e24ac11f88d113960e0c783843113d6206c34887651cf946b6007800d00220cc44b886130f5e0184016802b00ca277c3248d6f0cde19c42fc89c7012204dc22681d31036102c17c83ea86ab0034007801121f6260c12991b913ce46ec18e87b500c201941aa8671125e19242c18edb0ba6276c4b28d59125623447a191ad02120e2c1d58385238708fc49c4355a3721ebc1aa881b0ace1dfc0484355801a003c00890fb13060d544eb51b9976a279c8dd831d0022003c00691b9125e160c4ed84d30eee27bc34c8e54a3831df404851bb8022003c00686510cb6194c4fd91b9125d0d562238f4306aa46ea87dc25313ce018403287db0c9a43ec328865b237227ea8dec447103943ee4f382530c26018403287db0c9a1ed43278edb0022003400785d312ca46f44ed90fb13d6134c348802b005e3e9c4938b970dda08cc11f89cb04fa0ec44eb51bda1f61f3c37c89eb00220034007869113b6134c3ed831d127246f44fd865b1caa16142c388250cb61a4426989c11372008448091c1127e267c4d68ebb0d1240743f188071016070c39e82e916c947064e089b90042320c70b85cf237f1bb40839024a37b1ebc0318061237219bc33880910efe3b7c40d84490856288c7a151b98f5e1ed40088065176a33f440e877f0efa144c04891b7836a184287dc7b3006200bc87d425384a6275a87dc6f30db1371e008800f001a1be449c8e1313b5252e257867f894e2d6a129c7b51ca2277c006800f002246dc4c189e70c521ebc8dc83f11b8e273c19883a713a61f4c4ed8253133e26644a58c1d13f620946854253863a15ec31489db0f5e1ecc0188011001e003401787e70fd61cbc36d8ddf13d624e425684d30d222dfc6d1867f04a5252e2bd87af0022003c00689191906385c2d184ad13d61bdc49c84d31ab208fc328894b0ddd3d2644689989b8f279c3da8e5113be00340078011236e260c8dc83f10c521ebc19e833b07b60f4c7a489fb103a371c32883b31ade25927a4c629104a196c3f38d6f133e271c64190fb1e91371e3da8e5113be1ebc016802b00220194006881d103619447b485671ade271c09b81cd012219d43c18dc6a37318a43d7802d00560044007800d237625c419d91b913f6111c40e881b0ca23da42b38d6f138e0ecc09b8471039a0bcc04851bb874e288a8dcc65b0c52003c006833d067635bc4e383b31e9204540d6844508e53d2632d88250c5215ec4e089b9005a00ac01083b3026e07044ed8689127e24f449d89191906315460e85a30b921f9c3f18f5519563d3c25484cf057a3d228dbc9d7236b46bc3fa51b383821a228d8c55f0c1d0d567a18355235946be007800d0836102c19d51ad9e86288c20d89d6a357270c008800f001a04241c188cf116235cc8388583003e3b144974dcd8362074a3a7c20b1b991d363a7874d00d946a611f869b070a042c41a51a7875a46960798366a34701a40338762a3430fc41b5519f8b9a46765f586eca337134c02286ed19a33344275519989aa135c5a051978842108c0364bd38fe61fc4210842317a532b63f987f10dae0644656519591de464e4a986eca31f104c20a918ea32323443d4518f9de201b429d87f093c715f44f1501782b6183a2eccaf115c2134c80b849b063e0e2c1d983b1151a2a94084823f008a0e142ec84e8a31b1d0c3cb518b8b06223a8c0c6591f4d405e80b9180a3130424546518792a61ba28c2c18507d946063d687cd151a4604084831f0716461445d8b53070a08fc55283b115c1461618f87cb0f560e2c1a781fb0db22b8458e83b104122a928c1c3e9058a0fba8c0c0cd01b616ec57f517f85be078414649219cb20fb417b8920a2fb089436b517b929222fc35d91798f4a0d2a8bbc519096144ce89986b8a2eb297c00a801313012d661018b58a2e70ff439e87e4a2e31a5c19188eea2df00ec5b1916a985b0d3461685a4a2db0e9462e516b8aa206a459f516987060b941c244cb8b0a132c2e65167819e0c941a64c718b7216ec0c88c7097933ea45e451658d9e1b4429f4f8d8f663e328b1c015002e00fa334c669199145860fd8bdea2bf00b401885bea2bb19946ac515b8de61b528acc49b0b6d431604d80952189455e60089eaa2ab1d543f851538afa17b28a8c0b901ed453e3b28dd6a29b0c5c3ce514b860e09625f2c0db1ad62f941a6514983ba0abc147514783be083a8a2c57b0b9637e43e14d4b83f6352a861c02500460dc45ff90c3138926964cc88eb0bd5236e46d89a4a28730d445751418af62a5a89fc69b11dd44ee89d8b3ea27b0fc46e2513ba13e223289cce17190644a289bc6a1106944d661685a6a2672e2c4454c678ebe319a848d09104122982898c03b006e1732897c84b009144b6130825d05b20c1a895c059122544a626991278dce1e8c2e451258c5e448e1fd87e6a24324fc75d901d1ae1392672487e2a23f0b74173825ea23b0aec3f2511b87f2)) (q (ReplayFast.packedGroup 6 0x3412987c312fd08ee3098011001e0034129897f00920e2c18e89c11372008460e823b1446260c31d91af125e202c40389e705d243ec39787ef20ee1d144f787c30d261db44c48991111a323c81589410b161a240e0819b08ea2cfc18c8831127207fc35d4a23983a184c008800f001a094c4bf804907161ecc018802f0f8626244c88c8518aa25043f187e70e5e0af436d89eb0e762fa48458a23100d422e60e8613138226e4010880505d2279c3448a5b1d7641fe0cd8b649dd7160c2f54be99016288e32d89e684771ed43098011001e0034129897f00920e2c3d9803100ca00bc2188463101620248d7876513061f0c4c48c550fc61cbc36d879d13d61cc47c485771ec625e2024c011001e0034129897f0f6a1ecc4e08031005a00840178a2312e2012400f85bd0c262fa44fd89851dd6260c41187bf1312263c4c3899118aa31b460e89410fc61f9c424872f057a0fc41ff89330db627ac398873b072225e45b1823b08620f7c6f68bba8477184c4e089b90022003c006847106060c6449c89e70412296c7a7825904762cfa775c00f002200345118049003e2fa44fd898504a625fc018802d0f6a16f430991af13ce209c3df8987132230744a0880b0d1210c40e0847708e60c64205823513a52fa65118be91e86275a5f4c02d001a0044007825312fe288c4b887af063a00ac40d881d0efe1df43bb809113de1a640d88671037624bc09b858312ca22341ce8be88093288c3d789d7009227ec7758f43103620743bf877d0f123ce40484f43888e3d0a775c9d721f63bac3d98031005e1b6c4f589d7001e00340088a2312e2094c4bf898307220044007800d04a625fc18e89c1137200ac010802f0f8a26244c78c8f192e2e5c1a5834d0412080c10580d501ba272c18c827713b608cc25686910dda1ae4266907e9dd701244fd89d7001e00340088a2312e21ebc1f887f313060fdc49984471dbe206c40e84730efa06c404840498022003c006825312fe288c4b8831d0f6600c401780491046260c77589390736422c36d87f313d60fc41048be797ce0d2a845c011001e0034129897f0e5e1d144f79077073608243498c170d753bae008800f001a094c4bf80491046260c4eb8a2312e21ecc031802b005e0c646f382770dea276c11989eb095a1a4477587c51312263c6478b970d722114374872f12f21d943938f2705ea0a92775c011001e0034129839112fd0126008800f001a094c4bf8a2312e20e44007800d0022275c8e2898f172e262464787b3005600bc77580490dea0c644f5827713b608cc2568691108a1ba435c89790eca1cbc39382f504990126007800d0022288c4b891c51312325c62a831d0f6600c4017893900920fc41a5820913d61b6c39787550fca260a024c9d7001e00340088a2312e247144c4898f18da3bac49c804908e210c44c38b53063a2e0a024cc9718aa309c6478011001e003418e87b3138226e40188021005e0c0c3c886db13d608241a5834f04c20fc406d80d501ba412c3f9898322e623bc8b88695213e2d844268d71009218c48454eeb801e00340088a2312e2275c8e2898716a6263c6368989192e0c743d98eeb13d6379c49c820906960fc48e3830304b20044007800d2385471e008800f001a379c49c831d08e210c45c14de7805600bc6f351c58022003c00682530f7e25fa6e8c2091ba21f028dcc1bd036e0faa511ca2313ad46be3da8031005a0044007800d0b7a18ec497865713cd288e8d791b913f64714008800f001a094c4bf8a2307e20cc44e9841b1306208c6ae8011001e0034129897f10461ed462a88d70fce3bf430981431ca2182c4ef861f125d471619889d30022003c006825312fe288c1f8831d0f6a2704010865113ae106c4c188231ee626b44d58c8318aa235c85a87e70fca3bf430981730a4e39446b889df10f6187c0579070a3731ebc8dc881d10321dfc3be80910896275a8dcd1af14461ebc030802d005600343288f69237246ec4e381371b9a118440d91c18efe47028ddc011001e0034129897f063a1ed4018802d02120e5c1c188cf11a222c44c98d7320e2160c00f87c3125e16f431d89831052279a8dcc6510022003c006825312fe0c74016802b0ce206c449781370b0625946b98109072e3a3a8d7c33113a60044007800d0f5e00b40158431086e27ec40d881d0efe1df43bb8651012227bc33881b103761a6449781370b0637dc4b251ada08622441065135860615ac69c51078d2a1a5c5b0468384121a0c1a74fc584123f1287dd1af0fe53f162568bd1069e1e8c89a4edb923a16a26f3c3190501371e3798dc713d52de62bd80db1bce35ca1aac141027a06b40e9425393ce0034007801121f6260c129861306aa277c8dd87b3220e471a1aacedb06aa27ec4f3800d001e004487d89832376094c30987af0c7624bc4ed858309a63564491892711da2e5c2f584ef0fa61ecc008800f001a1bcc4f586911cfa370c3b28b7912f13b6e4f3800d001e004487d89832376094c18e87b50f6646b431d8edb0ba624bc3e789650b063bac4f58d731f8a248a8d6c9e713be46ec3098011001e00348d6896523720cec1d389d6a3730044007800d066235bc4b851078022019401786af20ee441a8d6c3b313ad0d564f3800d001e00448dd82530c261ecc030802d005646e41aa833112e2) (q (ReplayFast.packedGroup 6 0x373c4e78f8986d211741b54dcf801a0044007866f125e160c515855f13a60c9c32883f71f1225e47c787290d1e1cbc4478dce9f130c9c4e089b9004243348094f6f90520e4463e4e8f8a9e13e623f84f89b8f0034007801104a6260c8e091db10ba25fc7b78651009200c4016881b0f5a1f144c4898713223154677894113ce1ac441491eb0d0a25c418f91e11266371c338866f01220b5c747857b0fce007c1f885bd0bf20fa2747c00f001a00447b787c5130e279c8f58971131219448f94dc7801a003c008898313ce1ac461389b9004224bc7c4858313be23bc8e38ff90b9116ae46883848b2f0c4423a44659b8e1f4a129d1c104a63dbc4f9885d23b600347b482531ede27cc007801123ae25c41c789c723be47544e5838b005600bc224824d08ce09da129d1c123b600347b486510022003c8eb8971063e473c4bf82530af21eb440d84310892112c048866f0b2e11944b281091d1e35ca232c02d005647c43fa85ab027a119409c51f1805a00ac230845d026d473e007800d0022475c4b8831f0ca2018403287b9103610c422384490896024433791ab138e3f8c8ef864908c21fd2129c00f001a00448eb897123b61944018802d0f8a26244c38cef23e2473c04882d704a647ce677831f138226e401085cb0b92043408591990d3a23ba8e7c00f001a004432891cf23dd47c63288011001e0034337892f0b0647be6ac8976a3b74704016802b0022003c006802f23b625c418f881f086211242258bb512fe04547b7824d0f8a261c5a98381070608fc08489cb138e0ebc13b8467026d47b63d68818a3d31ee464950b98cba42e28f1c10d0b9547864f38011001e003463e8849003e184c515858d1ca1476e024802d005e0da41b5845d103d4706024802d0022003c006802f2382476c8f0897f23c6273c7b7836906d60e8c1d28405127225944e9823f02120c9c8f487c4a3d701240168011001e00340178f6f06d20dac8eb83a3074a10144c1893912ca274c41487c3047e042419391e9930e2d4c1c251e79076238420051e3a382476c8f151e58ce218228f1d1e10eca0044007800d12fe0e443e2898719de263c5cb89e7138200844ed912909a619642e686e70dde1a6c5cf51e188960044007800d0f72207432881bb0362477c4b28d73124e24ac5cb88d102121ee43b28011001e00348e88971063e0e3c1c2823f139630f44f586910dce134c4ed51df805a00ac1d98136a3a30124016802f23a1477641487c2a3b71d948e0819523b6473c225881ca3b71e8c2bc89c1006200b4008800f004200343dc897f1ede161c2bd85830b0a007c49785bd0c76260c4f388290f86263c5cb86e70dd2135c5ca51cf8022003c0068671239d47664468986a3af0124016802f08360daa7b7c04907160e447b751d580920e2c1c68f6f9ede273a8e9cb991f6147461d38368a39f160c49751cd880a0f9a7a6c43b1e99147e28e851f1bd5472e0be81791bb947261018d1ea38b0ebc7ce51bb87b20a928dac43f167d422e1fb88c6a10b10f47a88808a0ff27044dc8021100a0ba475d907f0d113d0e4e080210eca2024403843d22de32ca712c2a10e4d1ac6008800f001a184c3148e51003d094e2c1857b125e007c31d85bc809301244eb423b863a374a024c04907160044007800d04a625fc3d7831d047627ec358877f0efa1ddc04889ef0d32112c40e8671125e2fa62c18dd28d631ebc008800f001a206440d865108623d0c1d291bb12c9167e3b28e24847701241c58011001e0034129897f063a1ed43d989c1137200c4010802f047639444ef8be91306208c3e18989130e309c62a8c97238a1b6c4f5859f13960e8c1d7897112ca45cc06d8f4b069e46d410186312109167e4f58011001e0034129897f10460e2c3e1898716a6262464b8c27191e0c742cf888d238e422c31986310d2e1a541c5831d138226e401087e10e7a1acc3588d710696169c5b089cf01a20e944e351c798aa43ec3f1459f8022003c006825312fe208c3e1898716a6262464b8c55184e323c18e89c1137200848e487e30fce1cf439d91c70d6e167c1a789cf0662274c1fd8437210a08dc7d851c78f4627044dc80210b521af40bc91c6a3931e8c4e089b9004218c4319859b0d721af439e91c783fe36b28e2c011001e0034129897f1306208c1c587c3130e30744c78b9713120c743d989c1137200c4010802f238a27ac36c87430dea27bc49c88450d321d9c373823d047223bc5dd88071a3e45aa8e2c011001e0034129897f1306208c1c5872f118e1f0c4c48c550fc605f4318898716a6325c6138c8f063a46d48458938a36b0e2c4e089b90022003c010800d07460ebc4b8896522e6036c6b8834f0406410c44686b50b4d422e18e908b139e0cc481e89d2a117417410485a1069d2fa68da823b8022003c006825312fe08ec511c82713cd08ee3098011001e0034024838b063a27044dc8021144626244c38c8f184e315411d89df17d227ac84589830fc61f9c15e873b21f6471435b85a902f20d246b889cf20860e8c0ff8938a38b0034008800f0f4646be5e88976a1f7309c47786b10b45422e024838b1446261c11d89df21f6184c1c58011001e0034511898918aa2fa44f58c8f0e5e1d144f786931ac225da5f4c7b300620044007800d005e1b6c39787550fc6260a511c011001e) (ReplayFast.packedGroup 6 0x340088091005627cc03189fb00921f6c129801f13ce209401685d312ca042432d80211ca215e42c685cb125e28ac4918c8318aa23b44d680318fce0fc44e94021801e0034008802f1e1e25c43ed802d0ba625941c789e70cb6276c412831f0c26100c49c8021127e267c4d6901d14b61f9c655898d07fa41fa010c0450cb604244e089b9004221d446588fd1906048c72e838522d243a42e584cb015a408a016c061006200b403285bb22be16343264253801e0034008802f012200ac4f98f0f12e2018c4fd831f04a627ac49a8965071e036c4ed89ef0dee24e4022823f0212048c6d3838493df1664008800f001a00bc5e0868f0f561a8c61e89ef0af624e43b38e209bcf134c79b49cf8cb635ba49ac253001e0034008802f012200ac4f98f0f12e2018c4fd831f1372008408b89e7104a18a44ed857b0cb621c47a78cab087a39e448a893b126a1692129c253129a30d44ed84ad13ce272e3148dea84a7003c0068011005e024401589f31e1e094c4b848f5a20a1f92129c2531396100e1d886f91bcd094e3488011001e003410491ae80570244024802d005e00ac4e7840506d500ae048806313f60044007800d005624e412989eb080623d44c14a238eda255a47ac39117ba263c5cb80310022003c006802f047e21144bc86a320c1100e008800f001a24e4129840b22ad094e1c8831f07820044007800d0412094c4c1840b11ea23743e28989191e325c1a7834b02f2100c15e874f1ece25e247aca23001a003c008898304120e4418f89c1137200843e08989130e325c4768c1d16a60d3c85988f51ba21e8c34b869516c202a406a80a7003e45a46e789e712ae24bc32b88070a9e17ca47ac00d001e004481b898284a708241c8831f07822704010882317ba26244c789871326323c62a8c9718da30745a99173069e0d2c1ff907716c635c442988b710f623d4859825301b6033c0a78f430f461af424084b11f423cb418350b3887e0e0c0d3880aa0ef1cec82e82eb8a461f8a129c20904a60baa2f0c0a9029d0bae411839117ba262462a917300420c7c64b834b07fe27043f1873b10a621b44c38c1d069e26444a08b531372279c17580e1014e45a42f042eb991e412c87d42538722082418f8bdd1312325c1a583ff069e208c62a9173132225044c38b53183a323c4e089b900421f846e8905d0d2e1a542918b61014e45a464e89e680570044007800d05d600ac4f3825314553d0e18f89b9004223bc8b8869516c2040c06780b69cbb10fc082838297cb1f0c271cdf90b9900ae17580910782018c4fd8011001e003418c8977104600ac0178be513d61bd4271827b0e5e1d0c11987e313de39744224be590460e4418f89c100422f744c4898f130e323c62a8c971a1e2e5c60e8b530fce1f8c8b983ff0e5e1cec3988d7116c63d0c3ce856b0d2223bc5f2834f04061adc27289c11372008426884cd16c202cc1c1916923692f9634888a516a60c7c4dc8021015a0d2435e84a116c2090c42c838105c20a42271c031005e119637a86dc85d70e4418f80910782018c4fd8011001e00344c1840b08ca259418c907713be036c3fa861313ce209c6b58be51a9a26244c38991184e325c60e8c8b128216a41a78f4f14b60ae417588dd121e100c02b81770d1a049c2718570a0ef0044007800d1b9e1fd4497861313ce209c6b58657130e264460e894110161a24218901a9b9f00c4016863b1b8f16342de49d38cae202c4e1c5ed0862050c1f442eb96a627044dc80212086255c0ed81dd087a3cb47a882ea91c3100c41d88e088cb0ebc048840b0056003c01783191a3209dc221824c8123018c4e9809108ca0044007800d12fe260c007800d0022475c4b8839113f610dc4f3882710ce1f0a232c00d001e0044048898300c627ec8eb897113ce11941c790b288cb018c4fd800d001e0044048898313ce11942ef806100ca271c84085d313b6277c324861520ee1fc2232c06313f6003400780110122260c4f391d712e2274c19389c3125e3b144ef8465071e0e344e389cb2102196c2bd89db09a6474472a8c3d1b8d1196006800f002202444c1806313f6279c4e1892f1d8a277c8eb897113a60c9c8d58dcf01b6271c1d9865b0af6276c8e083f108ca4746018802f0f561f2436c89eb239f134c8e1c6911ca947063fa87f30c2641de32d8b7f20ed46ae007800d002202444c1806313f6279c84089652167274c21b83270cb646aa840c02d005600341d98141027a073408a4dcf801e003400891d712e20c9c4fd8dcf138e15ec4ed90b31192309c64b85a521020d32859c9fb13ce0ecc007800d002210dc193802b005e0e0c1c081010466477c859846d04ee470a859c57b0cb61fd43098ddd1cf224526e7c00f001a00448eb8971086e0c9c859834d07e21fd4309857b1ac6373c48a50b3886e0c9c45d8dcf96a62e1a6e3c69113d51ac664b8a0e85bf1eb43ea409180c627ec4e984370022003c00689e7104a02444b884e7125e42cc129c011001e003431486b10b1a007a048c06313f6274c4128437064e01244e089b9005a00440078021001a00bc8e8836906d625fc1c583f10f8626244c38c5511ae30745a987e7224a42d41e58f4f18fe0e043168d7105be255a031c04900c600b4008800f001a00bc8e091db04a6260c6e38431088e112422582a50122)))) (q (q (ReplayFast.packedGroup 6 0x20c02f8de51b5e1a9435387550a2624b43f880ff025239cc31d8eb10c22294c2ea8b2b0272491451f4daf9b0229bc48b87f10e5e379453187b10d1e2e0460b86b90d76126c07185b71b5d36068ca8d80a4970c9c856524991de23245c35245872e1eac34784d30f8a263c4c38b9719de1b9c3b288190ca23e9a8cad24514e636de52787ab0d1e028404f92471b6e291c1d38c991bbe11e423b8a43080a10c45258a53064e492451f85d314ae15ec2699194a4930c9c1c98381119a2e5c6c14eb388ee111c2164db7a48e2cf43d887ab010201fc041805f1b6e15ec2c18a5709163f8c5298a3f09a63cdc3288cfd1d661822923c0a1013a08cc11f8a4307621be413f4db7863e1eac34780a1013e36dc23b881d10360ecc3bb8a3f14ce25ec32889231ae536de18f833d0fb6028404f805d00b610c4223842d08f223bc4648db6a48b209452f524389a60c7c72a52418b063fd44ed40c5818a030c3db523f818a045285fc58f217d48f624d86d49a1b126c68687e2a47704fc0a080b9022935566778c1d13fe028c0508093137e134c6ac85cf224e1e8c2c385850eca1d9c3b8880b0dda299c0d28743204a35543cd52398ae21a2a91bc609091548d632d89ff012626fc3df8989130e26446428c55183a250475d87e3131a28ac655873d0e761dcc85c8b64a46703cc2dc4e0d8142027c706523186321e62917c41f0ea1285e3d38a16a2272cdc889522d959e3ae4564522b831e34ac00d80f8a4530a8c395522186d20d940c69220a44f0cc41b29225881a103c036522386661a9c1b483650dae1b640c6853b24430b4c036521f8c32195c2f7521d889a0a843c1921b904248663d58726a42f1ebc1f483ef03220b1403651bf97ae33bc89385c90b9e1dc43d185850b0e46fa893cbd719de449a90ac2bb068601646b888ef12d61acc0ef873f0d3e2d82909c6a70db5484629e819100d940fe2c4903ea41f0cc48d2520d82fe059a5a7c6570f7e26244c389911d2a3a7c4768c1d128212bc25691531016296c34281a105d22d3a905c4130fe548263fa87f1082a32e2903c57d1ba548163a884230fe9370639d8dc0a407480423981cb00d9480618b8470a3ff407434286890ada05dc5b251fd86321e828fdcadf23f3208c57051f78052009c36051f5923a0ca441a51f380b225ac39f51f18d6645e28f5c0ed01ea059a8d8c58d236234da8f0ca3f002a005c0098964a3870c7c8e151df8c561a2207dc0bf01f5476e0c680f6a3af0da405f8eeca3ab028404e827b0f9e09da8e8c23304ee290a880c47d22012f4e040807f010615e42c685c90ca6122a006c00d17a5463e006918e979300345e45197801a465a8b1c00d22c5319e0068c668e9b00343a64efb801a3bea50fc00d143d32b60068cac98e300346384455801a1152854c00d215134860068d20a0cb00348324f9b801a3e6a7fdc00d1ff5150e00685429f2700347c94fab801a3eaa043c00d010d3db60068f6c9f2300347c84a0b801a282a042c00d010900fe006803e811300340444041801a01025a8c00d16a13d960068f649de300347784cc3801a330a77fc00d1dfd3b060068ec09ddb00347764d35801a34d265cc00d1971317e0068c5e9a4b00346924c39801a30e2693c00d1a4d2db60068b6c978700345e14b6f801a2dba036c00d00d92da60068b688ea300343a84b6b801a2daa8e0c191030a0faa8ddc53b098146d63328806a35f14b428851ab858a46ea8afc18302c9455e16182a4974f106c0c587f48477106c5d3841b04761fd283bc18708e908ee0069077074e25fc1d1838b125a349c497841b1de2007c2be87f30e8a32e43aa8979031e250c115869304760daa840c18b03a141fe0c28166a0ef24b420d907706320c5c3f9800d19721d547ae818f0fe941de006841b16a211e2779c391063e3bcc3e04ea787463a9a830c36706d60eac11550378cb61a125acc4af094e2d62444cbf909aa13f444442b78d223ffc4ca9023056d3f162e685510b9526565e789951f890ade8128b3f04b20adc5b15023847a42243744fff840e3f160ff8b5a9f43080c191834e824304240904cf799ee169a7a1c57b13f7036c4fd4cb78df21f62619ccb717bd27ee2568c3313f53cb62698e518b06194c2e44def820e199c83849df808a277a6e7c7771035369e1ff80d706a528ae3358cc893d7160c4f549fb84123f143d28bd093e71d9c40449ef89421a5435e49eb8cca172a4f3c84b008d277e26684e893b7199440549d78b06194c2e549cf895a272a4e3c57b11dd270e2bd85cc938318244dcc5670e4924d63c0866f104106760cd819d1015003600689d6923b0cac2c088ee91fb15142b945478d1a151c2b8487588220daa341c61f0fcd100e7ff80de879315f430f85a484a715443734091847e0f22032c2ff08b1018e150844d07dd012633584cf0b9100be0d68114805b129c41a402b8faa1f4437c83b68043036c48e8d6480231f543e886f7076d003e2be8d650cca37ba006c091001a003c00880211306102c01589f30fea184c0178f0f12e2018c4fd89e7009242040168964809301244f3406181b61a0a024c40b0fea184c007800d002200bc7878971005a271c2e989df2382276a016c65b063e0124008800f001a0e3c08489cf003e373c49785830b96248c49588d1070623b44e14021801e) (ReplayFast.packedGroup 6 0x122c398860b14ce1c64748440386a6297c3898a6b16561ecc3d8868f0b72295c3148403147e176c1c5839d073e291c521836706d20fc40fd822514c61f9c38c899f14ce252433fc7310d75176e2018a3f1c620d4c52f87b10b72295c314871314d62cac040807f0106017c2bd87c31312309c2d18be50bb61a8c33f8513246d176e2ed8a5697cb1a942edcd9314c5100e04f83530f6216e452b809d028204e41c581010e2629ac595857b1bb62f921a9ce310e2629ac59587b1010201fc041805f06a61a8c35286a70a2624b4304848b0bb628fc2018a5701ce16f46db8da11d33306c3e144038b061a94353892d014a1a8c533871314d62cac04989bf0c3e36dc3e18d4d1312309c62a897b1bd61a0c3f1852523960d0439c84029b6f028404e8081049a0e541c88a43149e3a9c52345db86a61a94353892d0e2629ac3d981171b6e0e2c1ce839f148e290c112836901da176a6dbc07f0102020c3d88e3100be0d4c35186a50a26182424585830e2629ac353892d14ce2cac3e1867f1312263c52b897b172e36842de80ed063e310a6d0c68f14a6134c37387651d3119fe2be861f0e2629ac59587b30d1e028c05087c31a9a26244c780cd01b6309c62a8b97148e168c34187e30a4a0fc415e872f06d61b1c112879b14861d9488b86e708fa36821a9c71314d62cac040807f0106298c92c86ab0d5224b43df80a5131231541a9838b24aa310c92e8a570cfe18c439d8db68cff1c4c5358b2b0f7e26246138c9718aa45cc33f80dd0af627fc04989bf242a2d6492f521581ba323c34789ff012626fc35c92150d7919fe2bd89ff012626fc7d08ddd0b4e18cc318867ea4bb020c040807f24aa310c92c86ab24ba1c4c5358b2b0f7e2624354892d1c621ec42de80bb1a6e122c34792618b063f4292ec05f1b014956595871314d649643df8989184e1aa4355892d0f62017c92e92550e331aa4355892d14c62cac3898a6b0f7e2624613925d06a6315471887b30f62028c050808100fe01740418a5724c208ac1b583f10d06122c30487190e3a1e72930cb2b0e2629ac3df8989184e497462a8e310fb61ecc040807f00ba016c04183a324be07ec1b583f108564984341848aa4c31ec45c6525f96561c4c53587bf1312323c347925e86a7298c595871314d61efc4c48c27191e1aa4355892d0f661ec4347835324ba0da40fd86bd093616f452b925f97a2294a92ece310f62020403f8083019a02ec076860b14ae0f24245435394c62cac3898a6b0f7e263c5cb8c6d1312325c64789930d521aac49680a50dfa1a3c040807f00ba020c621822f24ba1cec39e925f14860e6c50782090d7a408c1a9926108fa36ca930c9bf0126214c4ff9261117b08e441a4353992e31541ff88bd06a549864ff8093137e214c6b88835114a0c8c1488860a4bf028404e8081049a09da92ecb2b0e2629ac3df898f172e262462a8c8f0d521aac49680a51c621ec434789ff01420274049808100fe26fc0418db71baa1ae471c820b0406126c2918a4304ee08cc376847d16c235c4319862514ae122c92dc5bd0176182a92cca630e2629ac595868f14ce038c3988dd49d33028c050805f1b021b14364879a9c63294c7188e9901460284361879f0eca1c4c53586511656495e3df912b931e261c5cb8cef22513a66595871314be38c439787db0f621a3c02e805f14c61d8c6c091950d561aa452b892d0b6e16f4728c0e70bb938c6529865116561c4c53587bf130e33bc4c78b970146028469c91289c1f44ac2b84dfd922215c26dbcb2b0fc51c4e3898a630de6028c050879f0e26298c3518e9914de02040418db70f091c4e6fe8b3d0d1e020403f808300be1abc389925714a603347bc84d30d561aa449680ed1886394471886f91c1d3946041808100fe1c4c02f8b3d1bfa1abc92b8f790d561aa449680ed188602ec52984d314be1ec438c92590c1e25142458cef1ca1356e5cb89af13191c4e52b8a531bfa210c595868f01460284389879d0e5e1d14537919514bd1c4e3898b3d0eee1e1c38e8a730fe229bc52f8d5b0c522dfa716c57b1cfd1c4e6fe80a30142210c71687130f414966355805d067a1abc1178dfd01021cbc71c8a43049a475292bc7b124ab36042de5253892613126adc7b11ab549460b1860e9cf3093413d4dfd8f561f443798a6314be1eac3e887d5167a2cac3d8868f0146028402f86f91486294c6c085b714ae12b473c8a6f232a1cbc3ce876524a21af41048dfca4a325145eb8ea09cf339e45398a53167a1fc4757872f249f134c7424e7994be1eac3e88b3d0f621a3c02f86f314c6294c6c085b714ae12b49278a6f0fe21cbc3c386b9103215ec4a286511cf1493e595868f1cce46563148dae9ccf028c050872f0e62399a6d7c4ad0d722e2c4d087e29b03124c2604d678142027c6b34b2b9b0229bc5958a6b167a1fc43a28d8114de2cac5358b3d0fe21eac6d787871d621f426d7cd8114de2cac5358daf14e63a645318b3d0fe21cbc3d887ab0d1e20643288a5309a6465492285b714ae15ec25685c90d7249366478922a48b124c8dd5195965629ac6c08a6f1d633a644218a629b5f36045378b2b14d63abc74c8a6314a6134c6c08a6f165629ac59e87f10e5e1ec44218e85093612b42db8a5696572cac539882714bd2cae3de8d8114de1ec404f809d00ba)) (q (ReplayFast.packedGroup 6 0x20c040807f01c6310c4fb8a6b14be209c52780a1013e027418f88a303f60824521827704660e041c28431020211bc09b83f124e5228e18f80a1013e0274779834f07e203342378e71026d167e52f865b13ee29ac797898719de294c8848599022e26444a08b531312325c041808100fe038c6218827149e27fc04989bf075e290c104831f1de60d3c0bc90d301c221a44358b61046e0e0421e843f219d038e4fb8a6b14be209c6ae859f114629bc53387310d26381452b807f0102020c52f921f0c32122c2c68613191e27dc53588271baa1ae407191588b3f293c4fb8a6b14be209c3df898f130e2e5c60e8d750eca167c4048b47148610c452583a31c1935d652f89f714d6209c5278e0514ae1efc4c38c1d00fe020404188a314de487c30c848b0b1a184c47687fd23aa35d473186089aeb315452f89f714d6209c4518a6f0e5e1f941f887bf130e30747a7807f0102020c90f8619091618bc3168c8f0a1e1c6c6d59269086210dc6ba526993ee29ac52f882713fe024c4df8bbb18fe2f3c3b982b916c9475607f87250e4e4754943880b1ee610c45a48a4aa43f293c4fb8a6b114629bc52f882724d23cbe4fb8a6b14be209c3df4e0593ee29ac52f88271a2627dc5358a5f104e228c5378629149e03fc050809f1c0a10141988f2f08de21941c58a430f8626244c78c5511da2e5c3f18ec30e5e299c1f38b4923aa167c39251d58286297c040807f010613bc90f927709153cbe4fb8a6b14be209c7ad4e05914629bc52f89f714d6209c5258f4d0c52293c3fe80a1013e020403f8b471ee6116c32f8e05071611bc1f88eaf9d021f9a702c437064e297c31489f714d6209c4ff8093137e1f0c4c4898718aa235c5a987e3224a42d47a8873b16c936e60fd8dd49147293c35788a29af3323c35c4b738b7e16e42c784c09677028404f808100fe38124fbca5316e6295c59e8a4f0d5e297c07f805f0d22196c26989f70ba6210c51f8b3b1af2006c2c884c10b7a02f43db4d7994be196c52984d3010201fc041805f1d5e310c6dc85790b1a163c5e98e7d125a14444588765115e2efc6bc4eaf8ffa028404f808100fe0e9c702c4771c0a11e26dcc5d300fe297c32d8a5309a628fc0418b3d0102017402d805f188603dc2de84c1003a08bc040824d1e6e47546dc4b3b8142027c040807f01061f243e6847708f22cec7d38431080a24ac62188d117c70c7c79749f794a61abc5278b7314ae134c52f865b0ffa020c03f86790d222cf4050809f0102016c02f89f717c613042c784910c12122c2c191c31caa291c19383a71496101423c4be38b7e16dc3d68bd99fc6326407b49f7803616444fb4bbd803603da5b9c083010201fc5278bd914de2f8c6218bbd1d5e1ff4050809f16e611dc23c840b08b52dce1c59247063e2dcc9414bd99d5e293c52f808100fe020c314928d07160e9c1d883b31886290c51f831f0412491c7138bd925054a3652f88250142027c23b847908620fc4945ce5310113abe3488a5f014602843b28eaf14de20943ce872f232a294a944c6290fc52fd632d857b0c522fd42e4528794be020403f80830ca2195c24592770c154a1629385210d1949de2879276a5071a4437452818e621a4c6da86bb24ff0fc40fd8364a4fb07a4115527b8f9216da93cc0a1013a0a040f4827ea4ef01fc02d927700320a8c0b25277810201744968163054949d632d8b871bf63e9a939c0cd069a03cc523515d8b064572938c1631a6d49be00c8164a4db202c935c1a50b9549a605180a1013e26244c38c55183a1f8c3f3872f07e21e7423a876508622eea933c72f17eb2fd449152658af63a7a931c6330fcd497e31884a90b45497604f809d00b6050409f80b901f949662f587e309de1cbc392525592a636ca91bc6911ac1366e6cd87d2a46b471c259521589a646fc47c50a18b261eda753c43d177538c62aa90a098ef33bc60e8c76971b16545c64da1843e0daa6c9c77317752cae4d689ab1232315468685a2928f03e41b547138a1e1822361ccef1be5176e3938a6681ff1b0c52b85db14c6294c256871314d603fc537891716561a3c4a387c71312323c6e486b8987712b438c41c383861a225f2c0a51259251e3898a6b01fe2e0453748a3922e228a361c05f0bb6360436147198f7e2e8c35e46c38bb6298c07f8a6f122e1ec42de85b71fba20ba094c63b0251176e07f8a6f18761c4c5358b2b0d1e028c05086c30f7e263c5cb8dd914a50d4e3f88a6e81ff1c4c5358b2b1d02176c35386a5125a0d4c07f81290f62017c04186a30a26184405d8e731496184c59587b3014602843f387e310920fc43978a4706d61b1c3d045db86a6176c52b857b0e2629ac3098b2b128e298a2edc3530252297c3898a6b01fe184c59587b30f62020c02f85db14c61a8c35286a70a2624b43088e730176292c3df8989131e31545cb87e7109236841f88a47149e16ec1b383a50bb9176e3898a6b06a6184c59592350f7e29cc4c48c551cce1f8a201c16307d90d4e1a9840314ae1ec42db871314d62cac3df898f172e3682201c403019a38c43898a6b16561ec4040807f0106017c2ed86a30d4a144c304848b0e320f222edca5f0c52100c066871314d62cac2ed85a50e33309c6ae45db96561c4c53584031c62297c314859914c634444cf87b1010201fc041857d0fc6) (q (ReplayFast.packedGroup 6 0xa026f2c0f31bb70ea41b44d7f80be298c52f882906a608946ed8dab0f7e262462a87e507e235fc1b24ddb8b1e017c53184bb0f7a376c2db85bd1bca37c607985dc9bcb017c53184bb0b1e376c2de80cd0b6e297c00d882906a6020403f805b0106310c07b813514a6134c3df8989131e325c5cb86f506a6017c53180ff0142027436c827f03f608cc37687a507220d3a6d8ca5f105237946d8899e9bcb184c52f88290fc5376e30990cf14bd36c66428d6a9b0f08946c34d7587ee1f926a8c3a306c90d4e5218a5f13fe024c4df835314d620a411f83950f8226244c7898718aa31b45cb8b531bb61bb43f287e30f4a1a7459e862d0c5e46a44294b3d85720ad412c435386a6290a1adca171ae50d4e02f8a6314a6134c1a98a3f01460284040807f01061bcc1ad8a4f0fa61e7c1c583a70eca08fc0848c430dde273e18f89178b56256a1adc05f14c61bcc05180a10102020c3dc835a90872fdc7d3435b8f421e7c3a1878486a7017c53185d30de63eec52742dd8f723f8a071c6912329017e1a9891705ba28fc52f808100fe020c1ad8a6f1086310c6a886f91486294c71c894d186a017c2e989cf14ad017e48b884305ba28fc02f8e0124b9017e1a98083010201fc4218c4306b6354448b86f91486038c5398e39129e231410487b9167a1abc02f8b730faa03341c58cc690870d6c5378353122e0b7451f8a5f1cda295c3148a53105f15ec6a0435b81c629cc48b87b905ba28fc6f2835b1d6231ea1adc91701c629cc6f2835b0f7203fc3db82dd147e027c04e807f105e210c91f8138905f245c0718a731bca2cf43f8835b0f7203fc3db807f010620bc6f887d10b1a1e1c6ba4c93876a324a1a9c917167a1cbc6d8835286b7245c59e8f331fa60d6c8ac872f0ff236c453751599e663f4c06682dd147e245c7368a5714a615ec25685a712362e2c82ec6910d713f4e16e8a3f122e3ccc1d683351ef3027c04e807f022a04da799c0e314e6245c3dc8b3d05ba28fc040807f0106310c79987f10fea1cbc1f88a4f1fc60ecc2058a571496294c2568c2523d2290a612c38d041241746128dc49e67245c16e8a3f01c629cc52783b31a713cbe0f5822a9d6710443fc4ea1895a07ec2d48e71819a0db25e9c2a30e4d245e53582dd147e297c050809f122e29bc6d8882917a6293c1d284791ccf0fc46bece810fc9355e079836a97a7293c0718a730106020403f8c430722297c537882905ba28fc69c83af14862f4c6204d398142027c02e805b1d6611e25e9cc9718aa36c40718a73141e3de43f24917922e29aa4fbcc27191e39c248bca5301c629cc6f28bd3130e33bc4c48c8f14ce1a4c35789170fe21cbc35c8d610936295c6be84d313ed2f4e5c087c485bb038c5398a5f1a722e2c4c78d5714de362453587b9129e211c4a28b5317ae1a445278d510df2290c5298393248e3a8402286ed0eca154c12f825d099a0b740ff8bd31c820e1a6d8c0e31cce29ca6c4c8290f7d355e69c8b8b131e36246ab8a6a9b13293c0718a730d5e245c3f887f51e5e0fc4397808100fe020c20d8c43063e3adc79e8a429a731a447e98d3914de038c5398e670d7534e67e98a6f01c629cc040807f0106399c6a88d391886082452186f914d60e748ac4d399fa629bc0718a73149e34e46d88a5f24d236245358829072e3cca6c4c77701fe01fc02d8083167a1ee45da8a330cea3df42c68d890c1d3cce7e98a6f01c629cc52792691496399c050809f1e6629ac3df8989130e31545a987e507e211d466a84312076290a934c4051acd487e26b91809b1303fc2c6850f1b1147563bb91d1888e206a8acca5f1052422c4638a4b07e2474269ccfd314de299c8ac8d38a3a3359c52751598e62297c3098b3d14d6433e4148d689a73294c7e98a6f14ce1cc4357805f00ba1d8c6d8869114be028c050808100fe020c35c849b1afa15e42c6848b0ca634e473f4fd39b621a440718a730d5e297c040807f0106245c6f287f10e5e294c35c849b1afa15e42c6848b0cea194c8f687651cfd36c63578db1122e294c52b8db10d2237266e48d609b63295c34880e314e629bc7338db09aa3038c53986af014602843cf87771aa13de652583f11acd3cce0fd80a1013e02741d38f0f08ee11e45258431064e0fc43f28109133e232c1c1838904a24742797ca4f010201fc041841b071e310a738cf330b45383618f83849afb16dc7bc85bc9aeb19d48f64bd393fe024c4df810502062d024fbcbd314bd16fe34b81db0d75167e2ee85be81c727dc5358d751e5e2624041808100fe038c62183210d2223bc52f8827130e3074706859f147e325c1ce84871e9a2d4c46b89ff012610dc7b98b4707063ec432b8f510ece35f459f848110fa229c38c80af22920f42706ca5f0cbe3dca6bac9f714d6297c7978987183a209c5258d751c0b197c6644d7593ee29ac041808100fe038c6218a5f0b3e28fc797898918aa209c6ba8a6f22e63d544c38b53183a024c4df8e0d0e762d8c7024e638ee62eec17292829c0b0e744ff80931c09383652f88271eaa0e744ff8093137e1f8c3168b631c0b0c7c72e8b3f1ea23a9a6baca4f08161abc48b87f48b3f167c52b8f2f130e33bc60e89f714d6297c413865b20e232ac1bd857b1fa63cba2cfc083010201fc0718c4313ee29ac1c8859f1e5e261c5a98989192e) (ReplayFast.packedGroup 6 0x323c61386b90fba168a7bcc4d30e623a127a5c4ad249d3cce1938aa69da314bc2894eb18af63a5e7a487e29cdb2b1c1048a909c8b06e42284e278c2218240c281649c37019c3274e0381820592700c05b0026458a6fac99715ea187c5804b5d8afe080c5ae4dd1853a0f9a6e1c5390c9d36de2538e889b6306342174daf8af639543d484d709aa23447444dab8f06206a6cdc05b002a005c00989829b2b0bf445cc05b117132764128c9c9ad71e8c7fc406187320182273c82509cd31f619e8c7c96f30c7c5bc474f8e6a1d3a325c05b030201b2323c64700d2192a6b3c5831fb135563d291f49a871a446d74d39804e3ffa5acc02716b1340601d9198994b009c8244c7d8ffa08d2631c03920492f961cd8dd096f30e3c5bc4a73812e37d2537c82918f929ae2b38f8e94cf1a646e14a63807645aa52fc6ab2451295e23f91768bb31ee42ec41e585660792529c6a51fe5293e3649244949707d48d54a4783d6455a521c05b1da127fe07380ca937f016c65248b9802a41922edc62906a731643e3412995fa416c59440ff84521b6a051c40b0fe9016e02d8a5281430c9c1c24093864e25ea041c4371f61016e02d8a4e810303342d4405f921a2cfa02ec3370f6d016e041805b00be3a5c531405b9172291c02f8a630bb6295c25d8dab025229bc02d872f14be29ac4148a7301fe27fc05180a10126020402e89bf0f3a1e8493487651a021ddc36886f514960aa45338a430e6e1ce43df8989131e31545cb91250dce0d4c88b8d71099a08cc5b081f917c9295e52f8a6b025229bc41485db0936295c5c0c62924c904a60948a6a94e729cc535805f14c6297c41387bf130e263c5cb8d550cb6297a51fc6570c321a1245cca6b147e29bc094c5db09362e0445c861302521f1452b89891857309c6f54a3f94d6297c02f8a630146028402d88290e5e28fc1c8879d0f421f1c37a898f14862e5c11f8352947f29ac6158a6b14e6290c1cd8a3e9857297c4148a730f7e261c60e805b0e5e017c53180a301421bd43cd8bf58eca26325eacd450c112cee5ea85d68bb7176c02f8a6301fe020c36a45db80be298c2ed86f314d5176e2698a5f00be298c07f86f50106290c1ca8a3f14e6176c36d81fb16761f1c4148c2b14dd2cee11f89ff137e263c4c38c6d172e2d4c67786ed0dde1e8c3d286990d3a38c48448775235225ba2edca43072a08fc041805f14c603fc3e2898f172e1b6c376835313521a642ed4a3f94be017c53188270cb61f1c4c78987172e3552496c5cf17ee32aa45cc7f10107017c531872f0eaa020a1a9c7651a021ba20f6c8d11c8a206a05ec04518c6389a041ca6f00b707b4527805b00be298c1d3807f0f722cea03fc6f317e5016e02d8a4f07160d4c52b8a5f0c521f6c05e807f013a020a05ec7db14be2094041cd3914e501fe4d18941133e246405e8083010201fc621835314ae297c31487db071a290c6b58a5314e637ac32d903117e902f6041808100fe310c1c88a6a80b722e4535892d1496016c041808100fe310c1a98a5714be18a43ed891f123223144cf809d149e29cc6b58a431ace34e418f83f10766350c51f405b917229ac041808100fe310c05e835314ae297c31487db01fe016c4cf8a4f013a29cc3dc87b71a7215e41d98d63147d027641287e280b722e45358083010201fc62180bd06a6295c52f862900be03fc4ff89bf190615ec6b28ddd1bd628fc066849b013a016c3db87b914e60c7c412865b17ea223c438809f8dbe263202dc59500b5027602f8a6314be03fc04f809d010201fc041848b13ae040409b8139076a1f3c3e690151d1a1eda6c3c6f31d8d24b645c8a6b0106020403f8c4306a6295c52f862907ee1fac4cf8919117e15ec19083f7069a03545ef81fb20d6297c314805f14c603fc4ff8093137e168c24d86d90dee294c521925f093e430245cc35314ae297c183c8290c523af205ec0bd03db29ac1a98a5714be20a43148d6882070fdc47a40bd863a0d4c52b8a5f0c52020403f80830206006400d80bd0672030c19a8a4b18860fdc3f5899f117e07b451f81fd81b60e3c1a641ed80be298c07f809f013a017409b8139076a1f3c1148bc08207017c53186f302061ebc6cd41039b2a297c1a98a570c52017c53180ff010201fc0418c4303da36c451f80db1c021b6424d90471b2a290c6d88a3f06a6295c041808100fe310c52f831d0732036c31489ff137e350c6c38f4b07ee0ff40fe8a4b066e24b423d8db7122a246c48f8b5318da21e45298045024608fc081838104be20e416d88b9060d380602f8e1a9b6f036c4ff8093137e358c2d490490952294a6d8c35300b7293c1d9805b01fa3de26cac7af00be298c61e8a4e9b0f0c746bfc38f1c4d35ae6b583b11a71228e25d85bc86a7017c53188a314d60d4c04086f7014202746ca827f24f209326b5c05f14c61bdc050809d1b0d228e52f808100fe016c04188291afe310c4518a3f1ad636c44c4898718aa307478e848b1b6e03dc78580bd0fca35d41f88a4b149e49c41f486510862111c4058a729b6f228c041808100fe35fc6218a3f1b62297c4148d6b1312315478e848b0b1a1ef42ee85b891470d4c701805f14c60d4c70082191b6e07ec041808100fe35fc6218a5f10521f0c4c48987192e2d4c4518a4e9c030d4c701835300be298c050809d0dea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ac4d88c8518aa2504413862923ba4a4c3f38685072214849595345a606004c6cd917521be250c47489290066208c3df8989131e261c62a8b97183a1f8c3f38c7f1e9e398c9a1c73b057a2d929a0c06d0a0e3e4299fc3310e4e1d1c76091e9a44a47a299ec1b903660fba060c1b30182045299dc4d30af613945fe88aea67301a4035842c9d333a6494147138b261c4a99bc433086a2cfa99ac22526670e8c1b6514b847a1dac37442398472452a981c01526054cc62568c8f184e36945aecbd1215e16a45ae85a290eb0cc443a435b924623241ad532f8b1a46c46a2860ea65b4bc41b5532b8b7a033486e53298c76163485487f10e96319c0c1818d2362183c6a285bca64f1e743cb82ed05821bd418d532587e24b943f391f9a3f22b72991c06d25ca4ba2990c3fb0fd54c7e37a917ca63b0cbc446531b8f660da298cc22106d93fbe0a48feea62f0fdc6ba88db07994c5643d814ea6271dfc40d5311809a09da987c5bb146e03da986c50f0e494c169809304a6170c5c984cf9d08e94c1e178879ca60b06f42b382ff2607004c00b897ca603159c0de82ff00294bfe3c387f0a5fb1e7c3cb82cd06354bee44a8852a5f3143c946404b9096012a47ec4e911fa13b297bcc551e3932361cf80450f8e3234091489f873e011444f52f5843e0da2979c04f0baa04f2978c335066625f2977c57b1ca94bb629e92ed08ea11c40c583b300da0b1c78483eaa5db14f4166806d030a47041f482ed066e1d141534a238ede288a975c82718f939fe3b386991cfd138e2bd84e30f7d4ba60778366a5cf1044759836701de32e22f8c61f0be14b9620c841700d94b8e2be86151a994b8629d806ca5bb4b7430552df8b1a34dc96ec60902b64b6e283806ca5b3104c64f52d7872e29ea967cd35259e1fcc3f88643232d4b563b38ead10894b4e10b8364a5a31fd43f892cf8eb6465a966c21f0db53e663be8014853f0a7c00a45ad8b5a10842118f988b5b1ed41b592cd0b5a319c3fc52cd8f6a03d41b552cb8812101c03652c9882a104c03652c78fea1fc420a8c66a58b13c45b24f998f6201b46338f98a587482469a92c188263bc271ec3651c7a0daa8f5d1eb06d54afe0c18cc2a57b134c72a52bb852e0f9a95cc38b06d23ed295bc7790ef6004a95ad2b50d521aac49c52b58e4a1cac17c877921c948be5888615160d016e02d922ea407016c901521180b6484290bc05b242d488602d9220a44f016c913520980b64822911c05b2445003602d800ca31f016c8c74bc980b62f228cbc05b232d319e02d8c668e9b016c3a64efb80b63bea50fc05b143d32b602d8cac98e3016c638445580b61152854c05b21513b1602d8ec49a43016c6904f9b80b63e6a7fdc05b1ff5150e02d85429f27016c7c94fab80b63eaa7c8c05b1f21005602d80148027016c009401780b6005a7b2c05b1ec93bc602d8ef09987016c6614eff80b63bfa760c05b1d81396e02d8e5a9a6b016c69a4cb980b632e262fc05b18bd349602d8d249873016c61c4d2780b6349a5b6c05b16d92f2e02d8bca9787016c5e1404d80b601325dbc05b176d01b602d806c96d3016c5b4475180b61d425b5c05b16d54ace15e91e6a0ff0fb41f381b520fd4ac62bd91d90f854abe2bf858117292d5e11f8b570f814ab61058bcf057a0d2a955c7450e514aa602d863d0c7201b2953c0f30312062c8d287b50b7119fe349867ea54b1a94353897ea547016c8cb87f305a20daa86fc05b002e437a765c05b0cde19c47654d438e62350a950c7b10a7614f42de517d80b608948be86d90a76488294fcbd716a636cc3d28384a53b30244ed522580b6489294dc2d305a20db294cc0ef074a3d72708c8270f7e26444a08987183a262462a865b0af618a44c68f550d12384452d880b033a0ba453952978c523b0a94ac05b0ea21c9a949c8252511439602d801721c932a60c28e0290b706f442d4c9b9952303215ac38d047e1a4410486bd128a253c5eb8b53108e231494186ed07020e14811825906960d3c2a981a5056a05e44ab8c9aa5233864941528f8c72183a946c72b0e4a0be4152528780b600540098017126549ce39292730e5149e63d588130e4949de02d87771f221ca440d92738d5649c617b82a4a4d3016c31f8641232e3bea902c05b240a1fc292ec18f06cd47ee8fd8b24a48f209c5585245935a24fc32d898d104a18a47a78a2b0ee61a1475d87e70fc62cfc28f82bd16c548fe3dc87d4996f0ec465b50b797d6173a0a3c7b30f6206ec85b40d3803a142c15340b796c620c40698147016d48a619c833712e12d3e30a857d169d380e0d98e02a3eb12b427251e982b60fb28d5c7671569466611f8243041920e61068839112d17862f885eb034617828cac30d0f3945de1199282a2d71a4c6e951638896112462151598af60c9c8ec51578372032a81bc72f0ad61e5a707c6290cb62dfc2bd89ad135626c448c8c8318aa25046f58ddd0b921f8c3f39037095e05e426b873d1c1d39263cf87990ad61cbc7248684a19f155c601506b93562d1a832c437064e0e2282dc10f0109412611a8aa6a08f1cbc6a0503192324432812c8251c993ffe21b8ff991de26ac4074e4d9c9a3b0a7f9cd71114a0a327ecc4d30ece3a127e9c4ad0af61a446ac87dd12453e3e256857b0d22134c3ee892312a635643ff86e68fbb) (ReplayFast.packedGroup 6 0x205ca039307002e004c0b280690981502e1d48366a80f14cc2bb54039a7a4fde2c691150c1134f63f88d3ca7bb08b416a53cb8ece38b269ecc9b1a7a4f2c9fb9403078210a49e493dd0862126c37c84c3098e013c2c9801700d6183c3048567045619443ce831b08ce3c3c9cf80c11d224dec09b9373275a26b440593f9904a4fe457a53f7a80610c424d93f7280d502600b84c2a80f10a43048593098550165d18f76a80710a49e4844728034ffc52153cb85fe0bc49e553e9965a2b729e5d3dd0f394e869e593eb101626b464287c1274134f664d93e90fe210a49e4845b08524ffc24d8a271a794ffe337860927fb164c2ca80889a7b462430780170026366c2bc801f22ea25e44a186291a7a3dda513c0170026289c26253fb89a64bba9fcc82515ce3f4c58653f78ca24e649c1880b135a26ac6428c550f7e2bec58c8b1f164a4a5c58853f5a2be1fe29f4c42919364fc49f4860ea7e707ec13b535581764d529f4c08b27d14fc62c98595010d4fbe58e8aff1fa62bc29f6cb1d15fe2bc45948f7f01c62c529f5cf7b16514fa626184c70036289a9eec533098d4f1e17882ff27ca4b929c5c06900d610aa64dcc9b27164f7c00a93c727d21a9c36893dca7d3326c9c593df002a0bc417f801d27cf13049f2c5330f394f1e64d938b27be00549e384bd002a0bfc17893e0a7c74f344058c1f27a14f862bb879ca7bf06f40da8d36a78f4f1c9ef53b1878e4f8440593b113594f8638c8b1ca7bf022c9c5801d003213040348165265d4f1e35593cea717326c00e93c727161a9c36893dd002a05840de860d1a8a141c25f53dd866e0bec9edc29d03f14f66226844f00294f5e96b87c0a7ab2a7458b93d393e6386475c53c799364f1a9e8c2351f6e2b2a9e7c2ff05ee1c9a9e6caa5164e2aec1cd8aa516ae2c9a9cdd39b164d4f2e4a28b8b183a263c40587c1164d4f1e00e84c3097e1a9c36880690a5a4f1c9e4c1bd036a18329e3c019002a26fc0b282f70c1e1ed40fc53558302059264dc08d1936023c9aa845aa78b019c15453b5a7062c9c9da8b28a75f30744f94b89904a4ebc5c493a6a787360c57853a99ef64ea49e0c82516194da6558882515754d569aa858d1936023c04680190cde2d2c30491b109fe15840b2806705524da29dfc32119a5309639883f718494da600e84c10da21a9c37a936f0f5e20629aac01d26d24d5267bccf70f7d4ef634c86e8a7771a6457c53b9847e2a6a9dbc57b15814d560468c9b011e4d5422d53b590522c529aec7bf163d4d5664d808d003a00648c4816500d212fa8fdd35d15ed4626337860c9937023c19b935523620f8c64d86a70da21bd49b74c9ba6aa46c41eb87f90b1a0cdc00e8431093647ec37c84c100d614b452f934f0c1219448c481fb0462469c9b993af15de2c6c5518a8b047e0e4c0228c9aa75f4ebc9d9c3c72763252470b86bd274d4dce5788aa516462ca458e8a8d09a63ddc11f810907264a7c4a251898b1a18243288a5f0df246c41eb87f90782023c21893730f564eac787937b1fc646249d693af935a202c407882521354eb64a48e1727524e9a8c4d18924994eae047808d08b14ea61e39390a74f2c5c57493a589a6299a9c8c6bd1eee2ad41048a9ea49b2bc459484d31ef649342e751fba6aa46c41eb87f923f6157c52f849b27224e649c186510862202c4d68949190a1fe424d8a5f27324e0c9d1c7bf27432c7c58c8f7716494e7e231879ca7074e749c18b24a73b208c4138b12a6e30e948d251fba6aa163400e93710c1147e68fc91faa7372c7c58c8b2513e633047bb5399964e2ca458a88290f7e2e8c7bd53978ece2c7a9cac767162d4e4600e934f26e313fc2605355803a4d5437984c2a6ab007424d938b0d4e12fc2968a5f26aa4dc432887f127214e4e7de87c6a7230cdc21887bb0f6e15e49c7938515de39fc5905385a70a202c4d68919190a1efc57d8b110c52168a9c7cb2716522bfc58a938d90524daa9b8d38b003a12fc29686f50da21a9c19b808f26e218329aac66f0efa4d529c5c01d09854e26047936ea69f19bc9a7538790521c629c2c82327072094588538186361e729bfc23f25a94df61d58364a6f72c6c51a8a6d15462ae415ac31f05694de659493778cb62c4a9bac6ef09a62baa9b9c3370c1e4dc61f1936f849607e21e3c691078d4db658a89cb15fd4dae3148e9ea6d313fc25f53678cb62c429b2c69317c94d8e689880aa6c3196c586535f8f761eda9aec62916194d6e1b2836b075203e29acc6930e314d5e18f8b56a6ab007425f852d0a664d4e0218568a6a323244c487bf17c62a229a7c609269b163426153498a6612fa735c15b031a0fb2251c18f0322184c00980170f5e128c9a489330f860c9c4c4898718aa2d4c424898512e20d9c1d283a323c239ac49c44a3802e004c0c7819126921f0c0c28069242e128c9819347888e290a46fc72f0fc5128e03387af032206141f682a700d2485c2188987183a262462a86130026005c3d587e31776202c39787650ca21c94288898100ce05ac0348017002600cc49488e90f5a0f040ad860b0c262db431e9217031e06446cd801f08624d1c32f8661269247744c38991190a30745a98bbb186a0c1c4cf87e7057a1dcc59f88df16c61004251831f215e4d2e5ca8380a6931ebc1c5839106ce25c29a3c80b135a)) (q (ReplayFast.packedGroup 6 0x14e4a3c81bd102e19bca039307002e1302a40c139076d51fe6cd8ecb28fb005c00a801322ea25e44a1947b90521cc468b8f74a8f3515c2c684c528ee006c2488bd4a8ef1314a3ac539098151ce3be914ca8e30fc4a37941396322c7c592941317163ddaa37c7bf131251b662a946b8fce2b7aa34d4671a8a004c5ea5467811a06d4a32cd450c21518e8cb8d76a8b31efc6f58afaa8af13149efc539098d4ebe1939132a60b2b6c39893949937006c5eac6110c0306140da8164898b10c464d8bd5098a4c1436286d1279e4ebc30084bb27be5164a3194010112515aa31d2df1a6e0a6c1eb872728b71e3416a54598b1a516440b88150e4e0f7c3db54598b1a4b7c69b829b07c21c9c4098cdaa75f221c209841507aa01b4296872a8c034ebc0de84c517aa4c1436293cf0c02326c218944d2892159c00b9456a863307c5dd4601a60a1b142628bd5275e205c40a94490e4e18041ef8cdaa75f13145ea944d275d5026912836aa60b5164a0484c52862516c5ea8c9b27be5004328858d08624454a24860f0eca159c98283e3002e1cac4bb868f28c3203ca2fc9ad28bb385c66e5459898a50c45ea881728b1516e2628bd505fe516688a9448a8634fdca04c4c517aa326c21493c924a24ebca1894490ace5022a24c7250e521ec41f1860ea8630bfc59b8086a75f182430687b107c61caa262c7f1098a4ebc25d8c9b27be2f5436293cf286229ac218944928af1bcc0098d3ca8934ebc9ef8bd5098a1b149e78c9b286229ac40b8727280e0a94a1cc2c10f3950c69e78d3717e2059403392710e4e1ddc22d53af97aa131436293cf19364ebc0de8a6b002e289a5c0c01321be005c00f8b8122e94ebe5ea84c50d8a326c3898a2697e316545f88012a22706d404285950c15289ea2693af097d1316a188c9b17aa13149ef845b19362f5426293df286216345a5801727ee205c8898a27098150c65ea82ff22263eba929cb19156e1af46479350898b10a49e48faf098a4ff43048a6b0ace494c513c06b24e513162148a27002e183c26287b1275f01ac9464faf85fe3ebc9394bd58fe22f5269ec97d0ca225fc9da936297ab34f43798bd4a71b38644f94bd5993634f43688bd5286250e4218938d28924ebc32893b5280250b4a2a85930972183c1f183d702b601b418b82d4a8ab25fc9b1897ca75f2e34a29859312fe260c4be897910461efc9d78986a8a72e34a168608a8934e34a1c8458a71b111c9c65431811e0bdc17893f11a8a4944307808707ae056c25c9444a803004c2af92518b2a49429f1c59313094e36a1c844d271a19bc521538d889a50e45c6942d28012f563f88d3d0de62f527dccb2728461f025eacd3d1f7212f425d938d286250e43688c9b08621bd422d808717aa19449f19437a5ca4f1e19a8e3e97ab50e45ea845aa17b2bac54f90bd150d3ee669e86f31f714c5e5908eb91545469e19093169f734e34a1c845b011e351464d93f105e20bfca188d3d0da210c424d91a70f5e182430793551f123ee28d3d38d2872116c17882ff1a7a326c218849b234e4f1c7dcc6510dea1e742b58fb9289e51249d9c82328a62c827dcd3b3286e3ee440553e3a76a4f8c11a831f154d4f1e9c6943908b6023c6a28c9b27e20bfca188d3d0da24f1ca289407273d514e57e8aef1cff15ec73f519b963e2bb45508a890d32466aa28c36d26aa183a8d3d43908b64fc436291a6a8932bec5658b1f15da512455b544f959e2c8c57f8af1157651261908699267548b69168a90a7672b3c19393cca71b50c469e8c9b271a163425e932f2892204c40a86091a8a155ca16815927655126a1c9355286234f436886c51936469c3db866f102e031ca03833b25ca4e7c1b6538d889250e4362938d28922054304944d8a5a124425f544ba5ca0daa9c6c5790b2616549fe8983003e1bcc24d90df271a45d2a24d4390936469c3db866f063a005c0098d9b22ea25e400f86290af61a64a23d1431bd550c6a188452a88b0b5403650bd89a642f2a21cb27163e2bb44f984d328833864533543f930e3074a1a8ae0a19343244e25431a862205ca1c866f280e4c1c228543da76e35cc53c543b8b2616544c25439811a35149e4543795f62b2c58f8ab7064215ec34c8ff513e550d64f98adaa863326ca1885930b2a4fc40428450a863182c30481b51a8a500e0478450a34f1edc3058609018e50b269ecc9b1a7a16349ef9403265e058c0ad942d0c12469c223942f8cf23db42b3855b096e4ece8a6806ca7631944a1751a79a7a1634a018c9b265e058ca1686090ca20f5c3fc83e102b60f8c9ef8431093650c422c82f1010e12dc03682d5276207ec37c822d234e4ecc9b9519b847e466a9d9d3b3135a5062a19c767101d4ec60fd865123f24ec49cd5431889a5002a17c49b274550b66a28491011150ae7368aa6a80734f49ef9403282a116aa14cb19163e2c945768fd98e623f62a13cb2115722a2c3b38be3284b3874407542387222aeaa10cc47170d334e19088d519a5507e58e8b2915e23dfc927541d85fe0bc4a064b89a7524da44a2894f17ae23145c4941b963a2b3c5468aa50732283a9d1d3b52732202c4d68949190a4e8aa0cc80f282f1d9c56d541585fe0bc4047940c97ab16340478bd4a827263ca08c7bf15b9503e3b38b20a81b501c3ce54039a7a4cbc0da94030cde) (ReplayFast.packedGroup 6 0x53ae9aa836aa9d3356457754e7879e523c56f54e584862d848904f33863e3ccaa0ad34d2829538e0db9354a82b5054a6187f0a8c32bbca6a9460a9c32b2c58c8b1f164a1cc47b98cc11ee94e869d087c129aa26246478a06a82b5334a0a939ba76a194424d939b2731537e56e94dd8f7e43fc4c3539ba7361efc4c48987191e30748168a071015535621b8acc940f10dca6a402f8282281c017813ca7d72c745918b2927d621dc76154db96322c7c7bc8aeca9b32b345928a8b064e10dc3df8fa516ab2d545c3502d959a40b459054d5a9aa2b1aa6bc327086e3bf45a38ffd216642d463f83fb1ea200dc5b254d59eee2b22a69cac7159250ac34986bca9a33ef456d87c11312323ca67cad91eee2b7aa66d115098214e430454cb8f7e53264c48c55298f0f4c56f539b959610dc9cd5415a69a5052a62c2091571530e31d84d8a9830c443ce547f8cde19c4a3f54bf802605929aec949190a3ddc9ae54bd8d5a52ee9898014a8af2c6457b91fb24c9505688a84c109861bec03485330a724a3c9a791e502ca004c3bf9253861e1e722aecb1b15de2c9426992d71ddd1316104935887a72b647618ada84eb0f4c379827507a652ec2c984c528ae4aa42da949127a6123c248801d0df21574a0a8459080e494ca55822d285f0e9c1b35253898a515c954827507a652ec2c9949127a61244247855d282a116431e801d003650bc929455d889a524ca598bb50aba005aa5dc3d3098a14e4a5c54ab866252aaa5cc6f309810f4e13a84c507a652de9058b6ca94f0bdc17882d4a4a7164c30883e307ae0b543ca94a687a7494c262853904ea0f4c248848f0b2652449e984bb296e1bd436884310c9e4ed40ad818f0c22502432893cd101626b46428fb7288552de2c9844d2926005c2ad94b58c2206143275491892612442c9872b279e2cdc1f18611037a5242a59c44d0cde005a929c3d30926124413a84c528ae4aa4a5683d328ae1314954863b0b5e16d431e8493091e12442c982750862126c9e9925327621eec30883e10f6d52c61c88ab2a4a7164c00d8431089a111ca498017294a074c08a87950ab6184437d83c707c60f5c16a81fb04e2088409c9253295f1c6456c54ad85361caaa53c2d5260e1e342b48016a927113422780170cde1df42b443d3898a14e41e994778dea1302a33c65b161d4f4e0de946687a71314a49863b294e4ed495485b504ea14e421894770da250241e98407062e0b5414d93cd295a2c7c9e98aa0a95b3ed47db8987183a20248d589f328cb4d5c54f53cd95760c7c9e643d3898a524c13a94770da21b14a5392a90b1a505422c87bb011a05840de83d328c952ae19b822ca91b1ecc355948c87a70a6c3db87270f1a0f4aa53d4770dea1314a49863b04ea111ca5394a5a94a2b7aa53c275098a524ca3b84470b6a14e43689409291218ec954858d294e2b72a54cab917c62a2aa53c275089a092c36886c5088e1314309946f07e252a43db94a7102a501c3ca855729420b52a54c339066e2612a53c44708621edc409932703f20fb40b1893926ae25c27a9c66f0f023d4aa52cadd294720a456b540986625022a50c3e30c21527e0dc8e009937128c6cd4bd596da115e20990a887a70f7c1e982d484eb131422b86c519364f3c5ea86f304e952765628a91159e2a9c55f8a791bcf08fc32d8de697ab00745ea8a6b037a005a13ac4c504ea1634695427584ea326c22b86c5279e1b4426284311a5616d42d7863b08a6116c0dc81af293a1bd49da804f046a04e45658a91154e3e949ab549da9321ebc7c442759936115c36284c504ea17dc40b8724a6a32b2c4248ab684eb131464d8bd529265274954413b886211447229351035e04e413a813aa93b326c22b86c50eee1c94393850d058250325eac59317a9526e1ca8b56a9331edc33b833501092f5600d850f17a9507611a8ace9937526ca4c8c9b037a19bca0e8016a9335264a4dcc9b037a443c33c5499898a524c9548c9b0cde501c40b81bd229a4c1c52154978af62bf25c0c08717013ebe57c89f315fd326e7d785930922326c262549595f62b2c58f8ab70af637ac34c832122853b6e57d8acb15422a2455b80db07320c8476d5485a4ca2bf2a3cc18f03220daa887c08d29093ebe88784c5292618ec2da84570b1a1b4429c84310dea1bcca3c8453286e3e2430083331f5d51e69da823515922b345658a91159e2a9c3b3839b133551a660f8bdca337042453c510f898a115ca49858d28ce18ec95485b50c7a1b44309843109361bd4379804f28d215aca03855d0f2a023c2ab881908a218443d781651c063e2400c82ab05aa0fc4230845d026e466c7da87c5131e343ca3c94951052443c5775495a21e2b9aa3cd479290d51a6954858d292a1124a399468a92b1634a33930708a1524e69584c497432e846f554798fce40ec4cf4fafa85a184222bc4c508ae51e40de85f71f5e51dc59b94918ace005a9a8cadf157a523c3f3946f18aa4d4455b548f87ee2aa2a46c0cb010952267de8adca90f2b345928d47154540ee4658c850f822b2c81d8aa0a90714e4a4484c688af1314a2b92a92906521c0de8679011e156c2b3914d08ad4c1e17f9306a9172b7c4128ad6a90f515ca41858d290e519c22d54898b1a445464d84c0a90f1314a2b858d011e351464d9476a90b023c22d5483898a))) (q (q (ReplayFast.packedGroup 6 0x2b9c5878a9b2aba2ac2abfc275018e4d3469592a90b6a18f429c86130da255fc5768b2509a61bd4550823f15ba55e43b295750dde4b944a9958198aa4d42abfc275018e4d3469592a90b6a18f429c86130da21bd43df95471312263c62a8b972af21d943bb957512a255f65778e47164155d618b847508e20b54aba95772af707341de5579a29a207c2ad9406aaef1dfc3bb877d002a0aaaabad44b074a1ebc7ce881caa8f2b7c3df898918aa2544aa39573aae21f9aaa3c36b06da0cd4aa35571a91e2af2063c7f1018d06ce63186ec818f031c9a681b30dea55c2816d3171c3240b2ab8d561270655be5139569aad21efaab6cfb72ad3263c5cb922d29ff55a4a7f556b82123ff2ab4d02f0f7d55865938b23154a2bc434c839509a65582ab3c7671d0d53fe56494ff153d5586aa887c4aabf2b3c5918aa511860c9c9c2c23f0d324e14445555d8d320e6c6c254fd8ece2d32a4cd4990f7e536658f8aed1cfe2beaa4cc989130e309c60e8807291b1d9ca22cb21161e272c57c53d1a82e375a6cfc97b1b3d4e3e9728d50a70b2e5c9e153678f5a42c299ccacd158a18a4560503b91864e3a791d367164d292e4c68ac4944f2b2c21b9442918715ec57f41b3818e4d3436886c50dea06cc2c689c1144e230c39394751e4634dc2c689c10cf1230e3bd92b7002a4a1c9818d9b21ca25fc1ca8327086e230a513d34d0d8a06cc2c689c1097a031c37a86d104ea022c0ca93b5280e289c81d872729de34dc32881b103761eec3db9499063a292c0fa93d1046a11cc042948d1312261c4c889d1142229245658abf15222b345628aa7159e52741c582ad18aa30744a0811716ae10f47aa901d193940ee9da858d21621d943c6903b1a6e19440d8847508ee4b941c593d1046a261caae8acaa0774ed40d5944508ee4b941c5823515962b1478d8ace944f1bd4045824b0b1a42c45d787650f1a1c8481d8d370ca2289a81dc15f288a0214213833303f13c8ea9c8f9b052a52fa5d7d3270e4d289e8fc94f5135a320c70b8c850f7e44a457641b3a69a1bd406386d10d8a09d424d944d097e289c392872b0eca1e343bc8283053e07d485885792076559c8588579271e4ed428a83f1267206cc30686510362201c23b89ad13560e2c1d28c83190a3154a6c953b1e4618a43f341b3a71e17549da804f028606cc0d5847707160e94a6c9385175e1efcab08989131e261c0128c5511ae343c60e8b53218a196caaf503ba71e4ed481d82352ac653f2a22d4ef02aa1c84a22556788ea06c40d5860c938314344e0430b86160b52a7fc327072a53faab2c29f03f126e628689b8aac7196c5625385a70a2b2aab0c7bf19ee262456088d7064e0f3aaafd4d7158955766eb8af109a6449aaadcad315be272c56b40c78fe2031aaacc60b0c1e19bc6a25557879e0f2caaac1a102a1554e66e8ae6aa9f01341dd8276818f4794063554d879e0f34170828eaa87055403651e58ce2023413a881d0f5a4794305852d1a8a1ddca7754bb8eee207a5ffcbff1399031ea5d858d018e2d2ca03934d0d8a1ddca3a87270f3a4c9c18b831105493c160c18f04818f52ec997858d269a1b1413a80c7294a54bc304866f280e5514408879d0622550c76555458f6e206c721878d030605fc23a40c7a69a52ec37a804f0b1a4cbc9aa85b90da21b1413a95450cde1774a0380c70f5e2044060879d2a9e0564aa683111d96439400a87bf12ee25e434c84d32aa3263c5cb8db2aa9f3e6c18694beaa9b060c0bf836b2a970ee409b40c78dea013c9aa87b71c86031c0c1817f018204dcaa3954988ea1e3440d554787720ccc4c255458b1a54bc304553389a636caa96c3cd079e10cc21a828b13aa28545a054bb84ea52eca96536ba1be00548ba8d9b26d6007aa5dc5950f5a54cc337849b2976206c3bf90df2a8745d4aa0c8291b3552ee33794bb170154fe26986992a7b0c9c72a4baf8f7e261c677953b19ee3a7c066862902722ebaa9dcd5915c554ce3d6881caa5b4d34a968b4b2a6541de0c69076aa73019c0ac8087054954de06d8cf6aa6b3f7c52e484190821822a99c6c50eee51d45134b818cde2e044c1553188e211d41d78f08aa5f3514a83866f103d54b69a686d1289a12fc304860f29e201a4299866f297e390c3bf879d062252949c5836b15b654ae56e8f330f7e26244bd95298af62b4aa93c8cb11b1549697d820caa4733dc0bd8e9eaa43042c68040b995fe37cc546403f817200faa8fc3bf140554761d18368a70b4d9c21b9384aa371c9417c872aaa332d1c563548d811601b415280eb291a1c9aa8bcab32a2b0e441a65513842a07e2a88c783052a1c9aa87c8212a0e1822a86c22106c9542e1b3826f06d554269fb932f29c616e2a83c5611a8950369fb932f0b7219c49aa534da69a503281dd38b06d60d94066838b20762b2c67b8ac0a0772d1c21b903b1359541697282950586004c981928728960db44bf8939063a0e2ca7f5503a76a08d2a80c3f7079d53fe21b8b56a8eb1aac14f8726a81b51d4a0654158d560a64395540da82a1beca3b806900d614b4a66860f21623df400c92b70e520a94047830f281953be0aa815f29de01b2a7ed1f9046a2b2c56794fb9f7a375aa7cc7bf29ef261c60e94f595c236ee6dd8ad6a9e72e8c60654f18c12538c30754efa0e60212a76c0ed1309) (ReplayFast.packedGroup 6 0x323c6878b97183a250486293a7100e1ae438c8f7705d21cf43f08027145a2bac85c8b0eab4f26244c78987190a31546878b9719de1f9486293a70e621cf451689ed15d62c3c77c91091ab244840598b609d0f1e743b28e86ab4b2c7459193db1651534656c94d1163e4f6c59255a385de3c34a66534f97020bbc78680c704ea55640b095a3222a4d3c00a877f053a091c1878300ab470bbc37d54c18efe5302a4ccb1f164a4f6c58c4b819e1a031c30194530ca24164928897f12e225e41c88b8112fa1d9c6eb93b50ff6102c4c24b81818e3c34177945320b24944043849b0fe251fa177c6c50da22e0437a82ef018e3c3419b935ea71319448f2d49920750bbe0638f0d066e47949c4866f280e0bba9c4c3370c1256846a2829727115686304860b0a5a567e0ad806c97031b443628f0d018e180c24d94530ca24164928860f216225fc4b8897902b60e4437a893912ee2e044be87671bae1fc49da4b8192fe1a6449488e900661944904831f1306260441487c309a62e044c78991190a39547cd8b9712823aec2c38585055a1bb480e88bd917a214aacec16107dd566e1cd8dd6a6b34d647ba873128f5566658f8b17156a2a7c1048ef2a98b0a5c0fc4f0d8b1a130c3798f0c985342f461494449e1b163478684c2898b25fc4b88943127213144bc54bd84c60c02a3dd4c51545341668289dca6d725743864f0d8fe216542c6857909363c344bf808713060224042898110524daa786c58d0c061fc4a2680c70936297c37a8f0d276a40ecac794991e461efc4c48987184e3074a2293878ece3c664c695829e1b163425f85330da21ed43d687b1018e09d48f2881d0cde0bba500c2a307dd180e06382750662180c50085390b6a4aa49128f1928112806301858d018e0cc450093871e1a16cc3e787c909820da43db806b03de1be41154f0d8c0616342dc80ed018e28049c38275222a5334a3d8f6d1402126c06386031d6616349c3923304ea16e4a668651222a51ec52f86f901ea3e74260806b21620cc433c808f0ace4dcc78681f703de0f9c78783f129162b6490a93db26fe2a8a90aca65145a2bac4f68a87153e485485e4f0d8df20cc43db87cb27ce3c3418d547b8ca2163485885b901da48cc19887b90cde1edc347947b12ee259435684d31f4e249c5cb8db30df24ad2a3dc7b914be52f29c3c3310d8a1b4425e87b70f96489a500c0c71d66180c24d8a010b6651ec88a9251270d565e198840526e14e1e19886fb2b2e0f1cacc81fb042e25fc4a18983270e2602accc6fb1bb61772acbc33114be25fc4a18983130220a4348871903f654744c25593ab2a2b62a3dc6d11a5712f4a044a018c0616342dc80ed01ea033491980c71d6609d424d8a0128f614b430486511a5625fc4c1898112ca20a4982d59312ed34ae06386030b1a126c13a8eb3246616e407a80ed019a2804a3d852d0c12194402686fb216214cc19882171a56297c9a7856727324c141b282730f394c169da958f07e2101456e92d71bae4c1446355958e622b6aa3dc331244a01b41f38297053625fc4a18983130251ec4bc4a018b1a0cc436286d1097a1bd47cd9227244a0ab41c583e7052e0a6c4bf8977006623a449489831302514c4b2893912f220a432887c70d320114646898f132232146878b9719164484874914b1402049aac9c1091df134ae1988217002a0a74123830f07ce0d8413b46039a56180aa7ec97f12ee25e4a7e897cab1f2c945948b2115de53f63df869929f9180e30184c2aad318a457c53db9eee21dc6da42ef802a4f6c7cb82ef0f39515ea2b8b1aa84f398c5b246038de6180a9edd3db0029180e36880c704ea509c9288eb30662126c25f8069128e180cab491f92076526479187bf1312309caad5569a4a2297c4c24bb3972e3ae2301d4a50c05251e198840522da251a301d1e5097e14cc36886c5018e494413a849b0c061edc30488110cde2e043ce9327002a0bbc0fc46038af21eb4a1d881d0cde180c5d9936aaa8f1ddc9a05427866214b421492250da20f9c72c940902c6192c14d82972859031e06395470b1a4d34ab494b9222a01a403585392b1a1f24304860f21623df433c80190192023c3bc958e9713509ca4e843717113dc60478f70aaeb0c9caba5519a72a5462816d48b205a5646a0b94f4ab1f0a94394558d8b1a53c42dc558b8f5e1f2cac582cf06cd40b681689ad1292385c9168adb1eee4f52a13d4d5284d4f5621b93d4ab171ebc3e58368ab13354c54755878b1a53c49978d452b0b02349aa5575872649d2ab4c275018e551c9a6858d0f7252e440e911500d24a3c40d86710cde1dfca5f5547a69a130aa82c47108ea0ecc0e8534d8de6031a996c36b06ca0eb407c4e438f6a183c8588e42818f031c996863b1a554cb6aba93b52aea031c29c934d0da2126c37a8d2b0b6a4cb4565950315ba50dca25833312fd4cb630992a9055a1efc4c4898f130e264462a8d0f183a25048629547062e4cb411a941d13a2284455f8acd158a1f9c4c68cab0cb61dcc85cd0b923fd4cb6a1b92e528964cb416a8333010a0224a829568aaff49945695575818e14e49a686d10d8a09d4695858d0c7a16d4954957f294a1bd4abc87650efe1ddc3be95752a5e0b14972955d1d96207430887af297e4dbc0af897eaabb560c4148aa315de2c84aae8ab8ab07)) (q (ReplayFast.packedGroup 6 0x7cc24885930036098c614860f21624fd29acd3b329b130a661481f30922164c8589358a823061c7ce53a3a746261ca0853a3983a33bc87e8af1118635629d0c7672499373e6c78a7e9853373c337940703e6164c24890b1002e124c17782630036183c7be817f22be53c413a94c11852126ca09849b0f7e26246478adf15b256547ba8ada98531dfc24d86d109761bd440d804f0baa1ebc1b580c1077204fca958c289b9f126c13a81f304c6164c24890b109260bbc307801b22be3df40bf8dcf274219449d153a18ca211cc1c5939927425382a2bcadd15c2209c56b4263a412098a9f2caad04122a5a926d24d15d5098e0f984910b2642c41319359a76a0c263378017294a501ca60426383e6164c248860f02b6124c1778263216219bc00b940706113e5e3df8989130e323c5a99359150a2acc0848e0c861353049f2865109360c247cb8b2515fa1efc2bd941f930e33bca744f97a8ae4f9c58f8aed15f63e5c58853e78f7e501456d4309a7ca1dfc25b86fb00da0c243ce53e5897201b49d4c77f23294e2691283e686170a4c18552bb9be629ea926caf9231f15ec6ac4f978e62038a7bcc293297a0b52743c3951525374600b831b1e19098e0f984910b26183c858849305de373c0ad82630662194413a849b0df63de400b830f1ba20f9c1f89225293256942998e8684c707cc24885930c1e42c424982ef1b9e056c328849b0df64e6413183f129323de400b9407061e3a1a7bcc49b27123c3425b831500d9098e24d8dcf27321bec0ad827504c601b425b938884c7194418a8f0d002e0a4c13182d49e1b156c2b3879c9ba30a4c17c93e500d9098e131826f060211c43b28add27d2375a6e7c49b09764e22214d4fb100e2c7c5768303935a1a64a2e42ef8b2642c44e0951b002d07ce78681f30852031c0f987f11e1a09d424d830320b2494485882ef0cde373c7bc42ef818e07cc24d860305de1fc418186f30df20f049bd93a9128a2f5c5c08af109a6397a5c0c82507b72c3c9dc8844860709d40f9830304ea031ca7982ef03e61bcc88a9251130625f4412898085df07cc78684290fe2031c78682ef20b242c40f9827517020f6c3378dcf898600525edc6c50f6d130e3dc8ede87b70bbc13a80c70c063c340f98bdb07e22e0482c860f07ba0f6c0ad90b10ca20f0424d86f30df252e426195a500d610bc1188679011e4dbc3d58fe326f64eb44cf89ad0fca201c9ca873124292e0682c9251093625e44c18dcf20b219445c04bdb85de07cc78680c70c0609d43fc8bdb28a6568419b92ba97b7126c82c925121622f6c3378f79066e374400a4f7992f2260c6e7c6f3128625dc42e873109a61d947424bdba0b242c432883c109361bcc37c94b9098614545c0833707ce0a740fb80150f6e15049bd87c90b7203345ed8ab315762aac55a91ab1ef12f6e6e78f97275a2f6c4d68e2f153d3e5e53889f914722c8c9f595a5249a507c31783fd021a1dac5b24bdb878e4eb44d68807272a1d9c1048aeb09a62f6a6e7cb0f162a4ee496a4b818df249444bc897d26fe24e2177c1f31e1a0bbc214c6090a5a52e2177c275018e53cc21481f31e1a031c37991150c1e0f74394877705dd10a613a80c71e2607cc17783038f72373a177c1f30de6031c88a925112861be449c849b0c0625c41048c0d129e211c4a28c1d1e1a5334328897d100e1d9411f838d04b20c0c9f341f384ea031c78682ef03e62e047cb84290c1e0f7439487f10eee4ed2214c52d0852463c96594a49f2f09d40638f0d05de07cc5c086c50fe23e5c9a791f90a5a4b2a5c0cf130ff62e045c692dd12fe260c14d88231b2a25f25c0cf13170249444bf8983105226025c0c60507d61c845bb93b483e709d406382ef170253cc3288f0d0c0653140f994770a5a4944307897f12e20f741c887290eca1ddc6eb897ca9e7297c3028a009d531ecc3028ea8a98b2e0432882ef1e1a031c30182751e2607cca3b806900d614b42999251216225fc4b8808701120e443e08987183a38ac3d983e70e3e261495ac3190f3938aeaa393411c564c0a789c3371e2507ce37d86f50da21b145c082ef1e1a031c3018275298a4ad419b82a303e607e295ac9c129e6194495a860507d2568e19c8f6ca56b49448588725256a25fc4b8897d0eca566aa79c6510eee19c45d5947512fe24e44bb84d30f7e263c4c38b9719de36cc3d18d58a98b1b145c082ef1e1a031c30182751f2e4d3c296860514024d3c3028651229e0fbca62829b0376021403694df831a032a8a7c33907b225fc4be8fb5229e1c9aa62d34f0c0a0fbc15094011ed94d3e30783dd0e553e5e78686c51382031c3bb8727280e0a6c9a08409175d280619b8a00975719c419c816300c650025c0cf0d0c1214b4a3b8b810c060bbc0638f0d25ba0a6c30581610c12143413a849b17560f9c66694ab28b52eae5c68bab080e0b3c90d86ab1f563e5c00a521b92fe25c44a1893927260824a794d958eee486a5c0c0c705de3c3496e829b0d8a1c9c368945b05de031c78686090a1a182c0b092dd05361b143938d950da22e345d58407298a2612177c7f105de4d3c9da42efa69e0bbcad186511702130c62f93a3a9be2b825c0d5a30ca24d3c5c081d905de126c9cc93a32b1e56a43df90b92b4d56a658f8aed1fb22c6285cc3c70f7e26244c789871322) (q (ReplayFast.packedGroup 6 0x26e40f9863b276a4aa431e853904ea126c063860328ee4b2c1168bdb07d20f9c0b1829709892f6e1e094ab066e0ce4185808926f60214a3e897e845b4b2c14d8f13045a30924dcc1f30c764ed4954858d0a72184c13a86c50da21bd425d80c70c062f6c61290212b1e26e43d783e707e21f9c4cf8e17190a4e4c5938aed274a2c7a810c63b276a4aa439585ff27da460c1f58339229e260432d897c984b0c5c96582d497b718ec25d86f5276a4aa42c68539052e0a6c4dc921702c625fc4bc8971130225f41c8865b204126e69c5833917b5098e0f9853904c626e4263c6f3098d26e60f982630a7209d44dc8c25297126e60f9863b255226e42fb853904ea4e4481d8f71062e360478694070cf245340d8878508ea0b1439550b7a5960faa831ce4709a642da81dc1f30bf209d425d92a9018e4fb4ad191829373098c0f9853904ea52e461281f304c61bcc29c84c70c764aa42da863d0b5e52e400e86f90bf2194413a849b1ee226e481d82ab20c6562c64c902ca0c74ecc1168235062e0b549fc83f127dd40ee32886130782485c8c1833127d651749658fe3261526e60f982630de614e426392a91b0252e43288275166e2d7c4dc87650f1a0b1433c81b108ea53d44d68c831c2e44a45684f9788ea47142384ba99a4e515a184c4131751098e13181f306122db47cb903b0a7209d48f2945718720c5c23a8f0d20c5098e0f9830916da098c3378671280e4ea400b51e58ca2349c9d1430983e614e47cb864f0322062c0c7903b04c6194430991e50cde19c4a038309002e5304263801b09361b4437a85d5009e5144a2c948506da3da4a46c139077d5216a4a8e812ae5516602785d50ca250247b483b9027a55fc55b8afb1ade2a228f2d3b5093647929cdc7bb1aed3e5e81d81f30c763e5c13184bb0c26126c9cd866f0ce251fca0383092982532c56e53b1956e2c9456583f729314e6e25d939a9f2f09d40f985f92552460c198863b04c612ec2da863d0b5e40ec00d861309363da49d8866f0ce251fca0383090efe530418682931b9a0c041f5823307e23e5c132826729320504a06c7bf18b215727cbc04f2b3204e4a448f9715b94ec613181f30c7612ec81d86510c26126c9d890b9a76a4e64ac7942921723aba81dc263092600740f985f70a72126c59b8b5f1372546c3b28017281a40ec9468067058a1fcc327503b8ce21944309829b16da4ed481d8807135a24646429458a8a35214592540d84c607cc2fb84932a3626e400b86710c764ed45af92a905860b04162829b0b6a06c459b87650ca2184c13a84751eda0db41c5913995c23e046eb89ad22722bb27b6cadf2ae6267c4cc8c85183a1efc4038b2684c707cc13a80c704c63db45ea94c29edb14e425f85390bf2485c2fa92a927da460c19c947709364e2c7b653ed866e0a5c1f74f6d810e51fc7b6538b97b60cdc4bc897f1306260449c89770d3220a426cc4d32aa21efa131c1f304ea031c30185f70c26126ca7982630f660ce4914872b12fe0e4414d92a91742007a131c5390bf2485c2fa83ef17b60a6c95484d883e707cc13184910b261822901cacd15de2c4c57e84d30cb60c9c97752019e862ae287ac5d3246533061e38cc09efb0cc43db4f4395de2bf45518b1b162601845454e43aad22c3a6e8c331080a0e9c5ec4cc19292385c35c93a697b30f9c176847097132bac54f8ab515f23d0c543430ba5960c2c03642638fe22f6413186f303e6124424982ef0b26006c13a8cc121ea30949c884930922164c00e84b7171130963dc940c97131be43798dd117121ee4aac86712a892e2637c86f309362e245678b2316522c745528c251575374697283a72402480c115945097131be43798651093637442e98b889ba31bcca844cc183e6124424982ef17b2098c37c86f30ca2164c00e801b04ea126c6e88cc1098e01a4035938b1c863df4115955927da4cb487e8235135a2524a694cc184ea07cc00d85930922098c24982ef17b2374437c86f3093633043e4902d281b19bc338881b0efe005a816d02d15c13306131827503e6006c2c9849109260bbc5ec8dd10de6194424d940d19814fe611a8acc99832b8487e8adb1982533a9d9cae127662b7a6e8c6f31ba243d6263806921e94fbe56493db158d3746ac687cf0c1e3c147be4bd98fe207cc1318593092242c4a628dd117b24e46a458ae097b3374413186f317b207cc24885932162531432893ef04c61be437981f3003a2f64263806b04563c3c6e8849b078219449fc937a9ba3098c3798bd9098e01ac0f98593092242c4a6293910df219e40478dd0a723098c37981f30922124c1778bd90b2642c4a6286f9003a131c035822b09363c3c9f683c10ca24dec1e393ad135a201c9ca9391129a30d4a464bd983e6098c2c9849121625314307815b09260bbc37c86f304ea126c25b806d17b2174c9b986791e1a0c5ca5e4bd983e612442c9860f02b612dc036849304c642c4a6282ef003609d424d85b917b22b84a5ed48b2979531633784c3002d52f63fe83c10df21bcc328867928ba0cc491283e705823c32a2ed3b326f52f6603692cb062e2f643e58470a7df4fbc59454139fa62b429facae927f62bda9d9d3ad135a43f28afd2e518520dac1b28155074a03e2131c1f30922164c13186089853457ca75489f95d62a7c44f8a8684c7) (ReplayFast.packedGroup 6 0x2a7c5878cab0cb6134c5158ef91ab2442490dc1a50f46161c0d951c58662163400c8163171a03b481d8639044e5022810d18325513de669b83eb08af0b3c954405f8dea031c22b8bdb0f76558419893b5238a165481087bf1836017c3d885930b2a1b6c10f8f7897b755849da958f17b61efc4c38cef23ca2c3c32d924ca3cb1efc4c38c1d270d47162028331067a4ed41e085df00be27c45188a6915f62a845928b1f162218a434c8767047e3ae496a8953172e197c3308c2718aa25744d792890fce27cc39b8431087a4acc1f38b3f02f20a0c48385a909f21c4202fc7bf131e2e5c02f8b8d0c12182c0ad8947044e087c03685031ef324e475c897880bf1efc4c78b9707b64c5c4c88941130e2d4c60e898918aa309c35786130fce1f8c52d82bd00be10c44048faf101627cc3b9866114ca28b45758a9f167e0e5411f8381121a1e9c92f873e80bf386c4c38c1d131e2e5c20283310d5e2d241f3816302b617fc4a38f790c9e087c28a82a705ae021c24c84c914ce2994516873f1e9e017a8afc509011144e628480169c3701ac70d4f798d4a1a9c0438f2088af2b8422b8bdb95f62bb458f8f231cfd115e37a842906624ed40638bdb171a115c7bc50bd8cb626025edc6f5276a1efc4c48c5508520cc4ac780c70c261f9c1f887bb1ef2184c19880190b2a058c308902d0a5e2f6a78ccef5264d10a657093b52b1e3c6458f8f230ece10a278cd393130e3074a0b8f18a17318a4301503b8c2214bc912902d9cb20fb417b82a6817b2bec5508aed156e2a241c6831f047e02f244fca9f047e227a810d2a50f6e1b6c2c9821f12fd3de67b687b70db6164c10f89849edb1a94353898488af2e343d587ad0f5e1b6c304860b02b6115c113821f00da140ca7e445793523b6c1f3843108ad3b6e167842e9c0f058c5a44e0392e225fc49c839526ad2f6e9128331044e489c1b586db0716033435286a717b610c4a2187c11312261c6138c1d1bba3eba5edce5902c62b74703801e898f0b3c1f54457a88650fc9c9426394ce2c7a0f9c593002e058430840c7818e098c9ef81f284eb1dfc40f426384c607cc29c80c7098d098e22b934d0922164c00d80c704c607cc30982750c8218447018165035634942ea801b09361bd43f9804f001a0fc407e813917b63b6a6c2c2c50fe51b1621b8ae08927013caa5427588ae4d3424882630d8a164c308801b03e606140b281ab018e14e4368861304ea126c37a8493103a207c3d787650f1a361423b915f071652543e2898f172e2e8457c8e4715c53b6611f93bc9b0b2b745edcad31d0e2e82362c457269a12442c982630c22006c0f9818502ca06ac063853900da007436886c50c2609d424d8d85166e2d7c3c682c508ea2f6a6c2c611030a0594045853900da184c24d82ab17b60c5c16a92e527352f6e8fc957f15b9115e063826303e614e4a2684bf0b2618440c2806d08ae031c0f98539289a098c25f85932969180e11f8a9686172c7c9328af8845b4ef49ba40c784c609d40639001018e098c0f985390de652e400d86f9222a18ec95485b50c7a16bc2c6861304ea126c308822d06160594046808b280e1e148a6902c8617013c1e0816101820c2c9c881d3027226e430193729373502419882c32711180e56c937b275a51744cf865b1d862c3a185c317259611d423883b31e1108b606386f3222a1634131861103e614e46c094b90c764aa413a8b3716be546c3b287790f1a0b1400b81ab08ea08b44d68e1715a22b64133c69119b908b69c894f4818f08b40f980c70c764aa42da863d0b1a098c3098275093620743d7830b0036007424886110df6099c0b2808b0356124c1558603044254741b594a528e1180e1e386fb062a126c30194a5084e4ec416a81fb295d180e1e386fb062a126cabc847708ea1d941c583f10c0626e45928d8515dd26e6a6d88290f8a2c34a028b0e8c070f1c9d887bf1312263c62a8b970fce337457744938eee2cda133c27504c608b40f98539018e0c2c24884c525521bec18a85af103a163430880c10f5618ec2da8613093652b40b08493294a005c3bf82931ef20c041f8823304ca099ca4c813d281913163be881e861707cc29c84c1018f07cc31d84bb0c0609d411685af018e1b4436292a90b6a18f413185390c26126c40e86f50f5e485c02780c102c617fc0b094ad061652940e981392912131414b81f907ce08cc1f889b91f6e2c945768aa11512134c3f38109253e26624dcc989131e31546878b97217a1f9c57784d312cb1a6437644c5927225dc4bf897112ca08fc76c84d302124a7c4c3430baaf2309418587650efa0a5c86f897712f21a6466e955d18363eda249c315259654c2116c1f30c7626e49da92a90b6a184c24d822d098a1bec24993eb2b1e50a43df898918aa0f4a249c49309224ed459b8b5f295a1d9416282c317b60db41c583a922723c8ca7b93d697b74ed47b694f91e45131611681f30c7626e49da92a90b1a098c29c82750936031c3019477098a2f6c0b1921b066e0a5c1f383f129a12f6e30893ed23060ce4a1644c58c764ed4954829b20421ecc355918302c6486a116c1f30c7626e49da92a90b1a098c3098275093608b424886110df613149f5958f28521efc4c4898f130e31545cb8c1d0fc64e9c3988b0f0cb642e465544c5862e2d7c1629530845b))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6e38d83ec8d9f101c16383e68853017c36787430dea1d643ab8cc30f22056c2148bdb180e2d2421893b52ac2486ca214c07a596056c62981bd0886301c2c692a90c1e46c400b8512980f1944952956097b7056c5ed922716920e2c21893b52ac2510c63a8c0697b7056c3638bda98a711c423a81cf077910a62148c532812489c07783be98a719448fc8add26ea2b82214d1f902b61cbc3638429244a396421894432b1e1efc74089870fc6307463a8faf0c522c52363d2a91a6d17f68c486c70f5617f4202916d16923c24aa445fd8f5620748c486a70d4a1ecc3d8868f0dea52943288f1902c60fa41f8938b1be217f45928aa115da2c4457d84d31b6618a462989528bfb1efc2fe898f130e2e5c677939327371424577539389a63564376857b0c054e2e30985fd164a2a8457687e709a6267c9c4ce171b6517f656d87bf131217f462a87e7176d3c66338866f1e3146263d591891db2457a8c4c6a70d4a1eac40e866f0ce23b7c40d8c431d96004c3b283910f8a25e44bb8c1b9836391a78cc08714851e56a5287bf1e32261c677898918aa180c3ca90f89e3352943df8adb1312263c62a8b970d321bb43cacbb7294a1f9c269850995c618a457344c58a12017c06386db098a087c3ca844d088e113c78c9165a8022e3278cd0df14851e5606386db098a087c11383310a12017c8c49225080a017c3ca83ef054e3c649f8852b0c1d1e560b1816107ba437c37a824914861dfc04383010a061e548b25189866240b41f3816302b60a9c86f806d27e2021c2818f9989b61262262c0c70db6142437a805f13523e641149389045226a4262844d088e0f5c8af831b23121df42ab879c898b07a419b83ef02b6058476d9387002a19bc26253878efe0c441804f998dea26a402f82c9059e087420190df1f32457e22684472257113c52150dfa2be4ffa7ccc9a90806131c1f39387036e1ebc3288f0d1dbe206c86f90e5002e1d941ca87c5225625da76cc66f17492ede2698aee8bfb263c5cb898918aa1f9c55186991b65142606386db0c261bd402f8bb7164a1424113821f0bfa0fc491284050a6a529478c87e7133e385c76c844d089e0c6c875877d0f393b667cc805e976f031c36d86f500be1424113821f0bfa489420285350a5e529478c87bf131e2e5c7cc844d089e0c6c3ce8765176e1df4a49801312f23b6449c4f9986621bd41f781630bf2058440f87650efe1df4872823f045917f6198902d02b617e42fe806d0f6e14d47cc844d088e204c9c04f9987ce207c3bf82a68a131bd402f89a90a1208a49548337271206444aa806d088e14d41f794c10bf205847cc881ea7130cdc1f683e702b6113422393d900da0c6c3be85598aea1e72284c6f51352017c16482cf043a386c201938908621134223844f0a1252947014509802e1df4284879d0ab2294a9c4c9a9098e17e49c3c3e70f5e207202fc05f17ab2f543f853759f7a4f429b9c01313094d665b687f098eb307463a89f328cd100e19c8402a6af519455a4d039a06202281dd2a90b793ad6198816320762e32715c5931a7b182c304815b0a0601b23c5c6130fc517d630984ef0c11124e0b18b8d23060fa430892a9032202f6297864e80bf031c37a805f017a1a8c9858e252606124c351930b1c4a4c0c0b085f5140234f22fac431088a47e49e640bd80be1a8c712930b0dea031c05e878b21d605840de8a011c560cc472c91830be938ae0de8d3d8db6131e4d484c704511e2e05e805f0d461bd40638eb506621b6c113821f1a7a216c2fac40f244a4d04283878b0a7e1eec2fa87b69a7b19443518e252616005c00993b51a7a10c43df8987183a38ac0ad840f1cb14cf61d293229d6b1a8c712930b14263ad28a7d49729d13ad63288b5f0e4e1cac3b286051d6a06f48dc8a0107de4ed48a74eb58ca200540098c43276a566c49c40bd80be1a8c712930b0dea031c75a90eb017a124e19886db043e4d5a05ec6a32616389487586db02c21a8c0fd89a916be1cac9ac8507045201b49b98337140239ac96f933d088a06bc24980bca6e726a49ac822900da0cdc0c883eca6b30b3c10e83ed067225fa875c01321bd3ad602f86a3018e3ad436d8227043e4ed419890eb26af4d5c2c9859501094d5e3dd8cdaa1d71a8c71283312616366c00b801312ee1efc4c38c1d19de43ac2bc8d590cb645d2875c0170d46336c96e84a322ea196c7154eb5a76a3ad27bcc57b1d053ad602f86a31c4a4c2c37a80c70d461efc36d898f172e26a45af87270e561d9475a843121d63de40b0934d8f6a0fba7bcc507135243ac0b0860b1ef2470432750eb802a004c49c90eb12ed38963bd8e24a61714343bc872480bf017c37a956080bf017c32886f526164ed490d45978886165a985caed163e1d9c7238b97135e4ed4403521b8ca21efc4c78987172e30746778807101633243b38a6513da2bac54f910909a63be490d8d58a54b4d64a6c87bf254a261a88cc3fd22314a9660e8cef2742201a8f2d2b30fcd0c0e1fe87e680bf1bd4ab0805f0b1a1bd40638303238a37c495482270db61a9435389790ece47949524df18b6e37c42de51e58c724aa411386db244e1a94353838b12ee260c4c08bdd0cb644aa181d3b52b1e47945768b1f16221d9c181898ca3cb4ed4ac787bf130e33bc60e898f172e479453289ed15d6) (ReplayFast.packedGroup 6 0xfc46034e1195de48dc57e427380be09cc9b044938a0e297a139d49704e6194496f94d1053601ac24986ab042a0cdc8399513184a53ca249c65125be534418a829b00d60ab42c693f31c22058c19c84930806184420382cf0a1a15dc983915701ce0934aa74e11930225c401988e91252260c32f86610f7e26244c7898718aa0bac5cb8c1d0c0f3d54a134273a92e017c32887bf131e2e5c8bb8987183a4fcc348940704e6429c96e93790c0e0a8c70850bd803e18a44c046078f6a1ec4393872b0eca181c5dd843107dd429e3df898f172e1a44a038989191e32ec4c38c1d18aa309c32893f3217a0a8c1508e11268a193c283861102c625c400f898112ee24a44c183910cbe198461d8e6322e6080c8534e118b2a4de44b8801f1c2226029a2c18f02b61844286934522af0ce42499157002542f63df898f172e1a44a03865127e642f4327850714be1cac3d8861102c64d164b8801f130238444c150bd8c2605ac0ad819123820fb420184310f660cdc9858e25010a4d12139d4970ca21efc4c78b9722ee4fcc1398b8d25ba1ec4a1d82a3217950ee8f485070e554fce354850f261638940f942738662525c3df898f172e19448bb93f30f1a09b418c827329ee50ec034850726821ec41b283dd0c2150ee0369225031e0db29f9c691292e19443df898f172e45dc4c38c1d28760e8c25a840529c20a8ca7c850727e6165466553f392ee00f402093f3187553e6202833124bb497403654e1866247a420183e70a0e10c452f872913061d945dd543ba92e1efc4c78b970ca245dca7b82a328760a8ca4b87bf131e2e5c328917729f2141ca708610a9f301b4a7c94fb82b61842a7cc50d0e424f82a7bc65123d2141c52f872b29c21ec430854e182c626128f4c33123d201b28bbce1b062a1c4c5c6829b00d61a44a7089850d560cdc83995130eca45daa79c76504664fa474c54eb8d56389400a54e1a596534c25a54db8f6217eca5654d9808e148427654d385aa100c0fd8215187625daa68c40d062a0a6c11082d49e330cc49128f1884c72c7c3b38a6913e20afc4038e1904c5533e4bd8952a98b43aca61c161297b460c363530d9f5625fc354930c9f571aac19b8faaa9730ce424954b58ee2135c37354af8886111487552898e76152c43b9288a92f017c37d52dfa5524b7aa49d03b00d952167b98ac4a8fb3d545b2547780264392a38c6890d0a06744ab890f0ae212bc29086b8a8cf465c3fc546599924024405545da24a4022a2cc0bb06d550fe9728331287e2d22a2ad2250662510e1f4943f87ce056ca065089a1122eec16d82e504b126ee35489baa85308f43b99282a82f149c35c540d853601b2175cc55191e1cec175905ca80f00ec01c86eca80b1a444c48c8f0a96261c60e898f172e398c65d8c55184e201494186e7007215449f5540196da4b72931c3ff24c54fbe62f8ada922701645b18913167e15c40ce868a9c53126c71480c6a7db0b0c79751e5a52618a475d8fc323c94fae3368b3f16c6393631991cb0fcd152e257873b0d710afe40389ab12ba31544d689491c9a19fc7bb8db51772148c15c817d0a960afc27c53dfa79a1ed49d653d19312263c4c38c8f18aa2e5c60e867f1eee3b0c6da8a671cc627cc15c852302fa45ba9e6cc8f18aa4a029d9cd2715b148e64899238a0731dc481c53b19aa62a729d6c95d18aa3b0c2fa8bb8814f1d9c564405f814e349c02f53a981da371a02fc05f15c1221e9d4888680bf029c02f8d2528ad221e1138b6d110d4ea6167874b0d46087c8cb850725194e8e1c592471f494dd65a38abc944f25844d7405f814e1b343aa805f144e4dd435186db044e087c5b6928d110e141c8cb5375a6ea423c0535375814e1d5402f8d270dea53fc55e4a27814e1d5402f86f50d9a289c3aa86a30db61fc485482cf16d94d7e84693bea27f44fc860524781de0db2888c69b0dcd2cd62c68b349d1706143084b91992e31546ba8bdf0e5e2e426f6c98918aa32141fb8d750e5e37b247fc4d31d1623fa74dc6c7255244425f3c391155510a61c88aac814f10a436693750d461d0c0538be70db6089c10f928d0a1e4bc44be859526bd2f9e59486f5164e1d0c3668aa515762b3c1fb83210d461b6c1cd81fb17cd029e9ba87430d4610a436680a70db6089c10f928d0a1e3a6c923897e9d371b3405393750e861a8c36d82270852087c37a928d0a1e4e8c3dd93a91272165474d53a9886e0e5411f8c471f6140ee2c680f520754e8e49992478b2a0cd49af40a788524dd43a186a30dea029c9238aec8ae720f44898572a48f2b2c55b8321164a0fdc550823f086e0e347d888c9119a235c5cb83cb05061c9c3b284d30ddd37b646c89ad079620241418dec814f10a49ba87430dea1b34053924710462b34551832107361f144c38b5329aa2e0a9d0c3f706420f2a9c5c85f21971a748d44fb7847a432a053cfb7130e307405386a327162d1a053cf331f6a3edc4c48c9717fe261c5a9898f172e1a8c5088a4915222a9c11f8b57070a10f4053938b8eca284c39340a79bae1ba488b86ef14c61a6c41880a717220d3a9bad3b526e915ce27484eb0a3a15ca9bac6f52ac210a437a956ea54b0e5454846cd8d9a031a513d56d144d486e55a8eb9151d3c661f6871b24a2183c3da859307da0fa4151843128a9301e96e860d0f6a)) (q (ReplayFast.packedGroup 6 0x30ec3df81fb004e26244c789871322321462a82eb172e30744a0940723ca2b5c2028d50a5b708343df8ae314a228643488989131e261c4c88c8f172e30744a08e6319924a0e9cd947115cd48de3a7887722e546b63988f4a9c2318b439d87e29bb34a0c172880896bb12b46478c2716b936b62d485a301ba36b2106c20d1e4517d63a494d084e70a6c201945912fd083602f85df041a0f1c1398a61272a2ba458b8b1b0f7e26244c7898712ba2e5c60e884514ce27cc172855114c6133445389071b1610dc1b9917f0e720ac44634273841a017c1e385df04e629b45908aef281e1efc157c989131e261c647895d172e30744228a6713e60b942a88a63099a229c4838d8b086e45fc39a82af0d7509ce139820d00be525c2fa87be9a7b14ec3b14d17881a088419883648beb16341e38651131231542fa872f0fc6184c68b87630a62182268bc9890e5e323c35d81fb1a7a384468b4d3d80d626246ec92270746384456d45f58bea2624708898918aa2b2469e911b8e7a446a6ecc2ad1312384469ec987183a263c5cb898918aa299451689ed15920bac73192370cbe19848928b648beb26242c686511c222bac2fa92a90d8e2e343048d3d02b605844bc806d0a5613fc00a830f131e2e5c6ec45f59312384418a85f51a2d38462c686510ece4eb268bc2ad130e30744c78b97131231545328a2d13da2ad41758e63246e197c330947c8beb01ac4c4895d18aa1634328840d04420cc416a938f05062b6c3988ec30bea1c3a139c20d00be09cc60dd39515d22c5c60d87be97e3345c7084273841a017c1e387bf1312263c4c38bf1191e2e5c60e89f5146a29b45908aef15fa38444228a6713e630ec2568da50e6a09ca5f8d1ad17e148de58789e514ba4f428d6c989191e46b439891f71ac229449e851ad9312323c2a58987183a263c5cb8c55184e299451689ed15d6398c61d8d6105764d125f8caf914aa27749e8427385ca076c8b78a631a3e548a106c65100be083439787491d8209cc8d68b1b15ee1efc586898918aa4a4a139c20d1d821d2439782730ca2017ca4b824f17e246b62c692a90d8e18240c09035a22a371a5f8c16b0f7e26246478c5517e238443f18d7526712fc63df8989191e47dc4c38c1d131e2e5c62a903526ee1f943f183f927362fc491b8af497e3197c33086290c5a287452a9426841b083402f9360841b2fc406382730dfa1944a4b824f0c0e08344fa8a3515de2bf4566869118761efc4c48987191e384415d9035067a0c8410189f7111a410c29389630e8140d657e8aef0d2230ec3df8989191e384415d898f172e235c61384ad159a29b451a89f50dfa177c589865f0cc242ec7e49523206942ee3d38581235a076c0ee9283100a1dcc1e883cb10aa05c485d46078b1a4aa436386090a0e192c6e3420d8f7e09cc5f892f90ca2525c1278989131e261c62a8b97183a4d6c303861326724b6c4c38c1d131e2e5c4c48c55217a1aac8ed8195041a197c89286290c5a287452a89dd155a398c4ab8deda2e635c2106c98918aa2bd452e820d064245cca028dec8c0f1f9c3f182bd0c0d4d6e5f882730ca2525c9ad94f725b71654305860902b24b6aa7bc33d13124be4127865b0419476e355930b23b60052106cc8f15ce279457a8a5d144a260434882eb095a07646b08bd10e7a08348d6889729b3548c42b53779312315455f8ac1158a4ce407193770fcd4d6ea4b827317e2262462a92f90ca2184c9ad87e7066a0fc4a6c850700da09be0c7826f28f1536619a85950c2202eca85426f84de0d9a738c1fb1ce14be600e86a925f14d6e139898918aa184c3f39497067a1f8c9bb83fb0e760af41f894d90cbe1984a7b8217066651e4199821726b553de4c38c1d131e2e5c019892911d2509aa6ccae713ca2bd452e8a25130212b46b881d920863a7a9bbc73b1312309c55f8ac113a2292425685a902f24aca992c9851486476e3bd947497e3017c9b08bf126ed37a6354850f093237a47c84bf18ca209cc5f880c7292e4c9469b94f70f7e261c0b280bb1b8d059669b8713062a019c063816529b206d40d59459084e11dc1d791db1b8d53de2c68df0a64b09cc5f882ad292e184c99287bf1312263c4c38c55172e3074303c7e70fc61ceca6b865f0cc2181c42483fb148a273450694268c0f274430354d7958a21245584607954e28445248606a64b184c03582210f7e262462a9325278e184c2c68315018e53dc354850f09324c2c26d4bf184e619449bc94970f7e261c5a98c1d1312235c62a8e1b0e26019ca7c94fd29b21654305814302be4adc5f882950e4e1a3c799888d276e15ec52a89dd08520baca6b54fd862a41cca2c876507e21f9c5a39338a9f3386c3899497062a01aca7c85950c1618240af850d256e4f82a7cd4f7267242f48398765168d53de110806b264a5164a79c087008153868218962a9b325c4042893306420594348888d0af2182aa2cc21505320b524fbc9f5146a2bbc57e8ab90d2212b461d87bf1d3e080c4c4898f0b0215fc41a9043184e27dc6878967109616a43a080db29b150ee02384eca7d71aa428789b6a4cb12b49325345a7d6501463f5177866a5162020c085011200f40208277180f0e8c52142738ca2017c139872f0e923b0496f815b0f7e26246478c55180e429e7088b1a980f1cbc3f187e50c26) (q (ReplayFast.packedGroup 6 0x33da106c7bf130e33bc60e88070eca202c218820d0e261d1430586090a0e1434a7785770f7e261c60e88070eca3dcc9299286841b1a44389820d171a3eac2bc91ee8b7f1efc4c88941130e30744c78b970d22501c2df8eadaa6a2db415686130dfa1f6c4058cc91a4e2b4455e907b15ae2b4c08fc86b121a047a131c2631b3b423c0cf49ff991e23bc8e486bc84c7017c0cf94972766098c3fbc7451b39098e3a282630fe11d065628321156117ee32d8ae684c71d145b682630f6217ec6c2872a84c7184c3df82630cb6499457a45bf96da1d14a6d820c891b06aca5f44858136025c346411f8d221efc4c78b97280e26246478cbb132225046878c27095a30ec6b08e9f0b521d042c08d1f00ae15bc942820309da047c06f42638ca21a44106898f172e262446b89870e8a1bf45738ae3157e098c304850728ce2aac190888d090a20142e086e6890b0c843fb4263957e261c60e8b6d168e0ab4330865f14a21a444c78b97280e26246478cbb130e1f6c3b9883d167e25ac66f8aab064222342e08d1f195e076c2df86bd0a4a1d02106c74527e65004209831505365164a698403003d067e02f85df041a067c2428b1904c62c92242c5df00be08340cf958f090a4e5475693a6890b0f1c139890109a63be43df8989131e261c6478d0f172e33bc65d8ca3195e0afe8848b9e84e727645288aeb0ece201c15f9440833f083402f84850b1a12344f88a3114d22c645768b250d22240458882731596134c4fb8f73135a26ac4a48c831c2e315446b89131c52370489485cf223644946f8877316c62adc59f819f277d27de269861325520ab47b989ad135626c46418e1718aa250489485cf0fce1a243b9819923fd244e6478c551b824b6a139c48d1622525c576820d164a017c58c8691120229a451889f1090a163448989ad135625246418e1718aa38a46e08e0704e637c48948d5922122adc3b985871eaa45cc4298d71106a255c0ec819512fe45947b88b8c84e7184c95487e70e920c541f8827292271234242858d041a017c403880b0eca10c47d18163067252e48c18f712552459448981bb13fe17744fb4fa39f561634986897f0e923b0428792a9202d3c666418e17195e44245cf85ce891b017c246820d15d229844f484d31df21efc4c78987172e30746778cc91ab244243d18b9f0dd91236689820d091a1efc4c78b971016134c77c837f195d381e2c6850f1bd2056c31e860e9a23163418c8d1113ee17741d792cb08de04bc6e34d51834a3be2688c7470a0e4a3c39483dd2a61328e04d80951f452fc62698fa69227031c88a90171d8112361068aef091a2afc5288a1913b2344449f899f135a446c664880b15ce4494a2e862d1f851236a4b8aef090a08342468aab15ce1efc4c4898718aa0bac60e91731eaa27645288ae71432332440387730f7e328c48949f78b1a16da246c58d0bea4aa42468747018e37c2246d2a928aa47a403683e320763c6406344858dfa083402f85df090a27c45188a6916322bb45928afb0d2224044fb8ab7091a248c57d84fda31e2bb2246c4ad0d22323c62a8bd10a9645cc93182031ae2214c482904309fa23bc1928835099a12324fbcb2515f627dc5658fe115f61a445658aed1202323c62a854b22362fc45348a3113e2202ca2e8b1093ef2bb44fb8923231d27de5768691095a323c35c872f13ee2fc64d68c83231d27de403880b0eca10c49868e0715b91216106805f292e093c6a891e513ee2b1c24287be93ef1bf4348900913ea28d45778afd17e22b3455c8c3b05760c843df820313ee262429388ef29c21d02804c6910dfa4a0c4809123143a29544ee8ac1155a1efc19083f71312261c62a8c9711ae0bac60e88492236202c83d9009114e05ec0b983512513080caa651238d2224042568c3b0f7e009c4c4898f130e323c6138c5505d6343c5cb8c1d1ac24314a03880b0e7a4a248918aa6a507276450c8a51157e2b8c55587bf1312261c62a82eb183a446c9319464a3cb47945748af70f7e261c677918ea3cb1bf4127869123ca27d451a8a6d15de2bf45f88ab9095a30ec105820313ee149c3a0896312d2410ca6c51e58d221efc4c4898f130e26446428c8f172e30744a08cbb1cc6501c664953525064d1460e82eb18aa309c6478691095a30ec6b082bb251247945585283a5062b8a944d263040635c4821888d23bf0d0c2d34d518dfa083402f8d5123be28d45368b1b15de2bf45f88acd0d22240461d87bf0576261c4c88c1d1282202c83d890d162641043a051df841a017c8ef833d13d229845148ae915ee1efc4c489871322321462a8c1d12822c3482091e4a3bf354419e820d0d22477c48087bf1312263c4c38991190a323c62a82eb172e30744a08cbb280e202ca9a928915ea2b0496dd11b28b94a2640582eb18aa323c3488d610e7a47945629123a01218cc89151df8d220cf41068ae314a228644ec87bf15ce26244c38991190a4a2462a8c1d128247926a8c05f1aa22bbc57e87bf132225044c38c1d16362fc43488c3b057629b451a89f50dfa083448088070ee62c4c820874112c625a44ab8857033a477a6a8c20d00be354419e89e914c228a457b87bf1312261c4c88c8518aa30744a0880b0862515428a91e516193546106949725b61efc4c889412a6a35449a2c4b515a535463488331067a) (ReplayFast.packedGroup 6 0x17540a0530d9c364be41d487772a8e193c21587b30d56141c1b2940b0e524c34523426d866209b40c78191281509b619886130eee193c29a826d1bb64d6e0668ddc84db09b43ce52778f56141c93b5333957a351c549531d8f661aac1159478a61b039404352f18ce2290a94dd4ef07c61142941c29b24a62d7c4be4b5981aa2d62934d4f11b8d496e348925a8ea31d44320926596d61fd292dcbcf16b21ae2929c29b080507c617a81f104993f368028fcca3df058c04451e59c2e21128e4c7a70b493c565cf81e09c0f126c3604d8d82b63c548f44d89a4d2481261dc9b725bd24de94d92a88c6f016449b863683c30e446c6411f854607e2071c18703120d9a02fc05f1a4e494a02fc0e30ca2017c08f8b1d0d222c9c51c89f914e2177c594949715e24ed458a87bf1312263c4c38c85191e309c62a88d7172e33bc714925318762bfc6c48acf1d76381c55d832122e623bc890887b27863be48848587015e2d840f095009c0f16347038b1c9b132c9c58e869116522bc49da8b150f7e26246138c5518762bfc4c38cef131e2e5c6478c850ca228e44fc8a711b122aec9e18d592212161c8b994e49bd3090c5b04d898b1a1a441d18d890662317494093a91f52085c6f48b22987718a42568c3b0fce16a40fd83f1019a0d249998aba9d4302b40704de99bd225f2601c79d18061ca2665c769173d181e6fc87be81c7494c69380e282cb1fec23c81cf1971038e02f811f163a1a445938b2901c62b3c665858d276a525c3df8989130e323c62a8e291d422aec6ba88490e5e3dfc309860724b60592750c05f023e2c743488b27276a525c3df8989191e38a44c78b9718aa332c2c68b2924a6381e6f88d898746163434886130c7a4aa476184172a1a2c8c6f492f09997047c0718acf1652494c02f8b1d0d222c9c57f93b5162a18a43df8989184e315442487e719962aea444c3971519166e5ae8d70865f1a44477832d065e323c2a586331ae224142cd8b611eee22226afcaff1186511a665c3f10df60e8c6654b5da0864c745b040e3a76a047c929805f163a1a440718abb16ba36246af8aff0b1a18242778af1163a2ca459192371efe0f043488b2713f229c458a939909561efc6ea8989040631544ae93ad1eaa1c3c6dcc76b1fe536265c691e50e264b2c4be84938e8e124a6afcb29163a2c9c7bf8d5e96bb047c594925300be2c9c3098b5d15fe4aa431c91c9080e1d2414d93f3080630948f7897d042a52ac1f64b5d8c26047c0718b2900be2c7459387bf131231543488c8f0a962aec51c89f914e245cc5ae8af081c7047c594925300be2c745938331080a038c6c491e51efe2c743488b270df60e8c6dc83649b131a44309863d25522c546c48989131e323c62a8b971c523b0c5918e071d820a6c8f783ec81c7494c202833d0782047c594805f163a1a4459389f914e22bfc07191e51efe2c8c6ae8c8f18aa152c35d8ec31b6a0ae431991e681c7047c57f9253080a2ca402f8b1d0d222c9c3098b151c361efc4c48c2701c60e2c665caf11d4230ea071c11f0c26017c58e8b270f7e262462a8ec316461a44647854b067a2bc4071873d0bb60f044fc8a7123ce05ac76093f30c2605ac0bc806d1a9a14bc24985791995166e253859b11de0cbc1968b60a4a7047c57051ef8bfe058ca0a897c9997332c4be4d5f9abe2bc28f2cb8d0e2625f415183371e260fb40da815b1d82476a8e4cf7f1ad145d68ed930312fa0a842015123866e0fb2833c1bd20cd42eea5783e8a11f0c7c3488209071a3ae41318952a0f70bdc1f4504d86422232820c10920c5405e1689220a013256c756c8d1070d37267e98aec9b3b18ec69a8fdd0fe232e472d8183265e371a60dcf0b1b8d2ea63ae841d0ff521d600b91748b7f2dfc577456fa596110c23a411f823e2ea49da811e855f26246944263991e325c82688ee833f0e8c1108276823f067c08f908e841b38bc575411f841a017c60d820d00be067c1e385df0ade047c3b3826318be1efc4c38c1d1c5e293415742638bbe1efc3b3898f130e343c60e82631c5d047e2b7820d00be525c0cf811f27de0f1c57c87bf1312323c6e4456f841a2bac2fd956684c70abc52a84ad2189047e1e3824f0bbe184c31f8b6d0c760ab43df8987183a16fca8c89911282261c60e898f172e1f6c12785df280e098ca9a8e2f101633245758b0f15f22b2408f907a84c717ec43a898f172e343c4c484ad1876431474f856f0f4e501c6478cbb11ae2c3c56482630cbe198419e90ba8b7f1efc4c38c1d131e2e5c4c4895d078e0f042df8a61272a2ba458b8b0d10124ef43738e2f0cbe0b942668a6313ff229c483917f1b1516fe4c88941130e30744c78b971312309c6478cbb280e16fca9a8e2f15d62c3c57c9041095a30ec5ae85a903f62ad406694088b7f17ec2df887595f229542b745bf931e2e5ca038989191e32ec6878c27095a30ec86285a91d3e07ec06687a710ea098c2b7c767055d098e61384ad0b522c3c55a8b5d01b627fc2b7884d287508366ce8263033e017c10685bf2765104e5b685f70bf2104a2dfcfdd0e8a2db431d85f70bf21efc4c7898713222e5c60e89410826201c3b289b70d1e501c756441388260a6ca5687b307d90836131819f292e017c9d987f70f7e261c67785bf041a15e4693953b1fc3463c5684fa38686)))) (q (q (ReplayFast.packedGroup 6 0x184c177898500260c3c3ce8c030aee0a54034842a82771ddc2ea8819103e1eac93c8727279e141c287929b0c264d6c0c7813a8827463c57e42ef8d52143c17743598df6017c3bb83590632111c8ea879d103e1eac33790c70e490d6602f877706b2157440f84130fe115763bb844d089e476c3df898719de15743d6878f102a50021acc05f0eee1efc4c38cef19363eac40d881f0f5619bc3388e2506b1326e3bb844d089e476c6ca855d0f561eb440a930b2a8e326c96e4d978f62058c75f84029b2b1ddc14d87270e521434136844d2255363634294d69b13017c3bb844723aa0a7c3d587af0e4a551c2838409288536164c48c551a8f55cc56f4c598e4e1ecc1f749bfa2be206a3c7c0670eee1eac6c2929486b3005c9b9429f80be1ddc839829b16be1c9c394850d04da10c4226844f0026380a136c7ab1d522072020c05f0eee01042c6826d1d821d243a3863d01ea09bc6c685b9149e445426086fb0e5a183c00e92710306206c14f85dc84db017c0208777018e1bec3df826f04da21041ac92a9260a10aa1acc3a304de088420b8cd506da03cc0e8426f80ce40ea136c0c70b1a017c136806b0a0e18e4982926884db16340368df1062a08842fa877720e6261c5a9858d1b12184c13683f1058a2d7c5b48729130a1ecc2fb85ff01da032c6ca8ddb020210c496b8c591b2e2b32136c22120e60b5414a824d04da09bc1b583351e8e3e32137c0f301da01344c2827706b23daa136c7ab0f5e1c941b5850f29d9010602f877700821cbc3c88ec10e921d1c3df8989130e3154677826d1082106413783a319aa11c40c3844906da085c13888191db21944197c013002e0cba138c7af06cd09be137877710823624138878f24fa08ac0f78f2f0e5a143400a89bb88924e1a3c7c41910821e3c40d8ed9274610c4224801321ca351c943478f8f5a1ebca25818120ee205430542718832184c0c5847908ea0e2c21887e3290d09be223945484db017c6c4877700821efc4c38cef1312315464787470e923b043c787910e5e1bec2ea89bb04de2b4485387e507e209c400e8333042e1aac0218f5304da206c40c8671137e5592136c21706661eb41b5922129e20604132871b04d909c677690a31036206493886510ce23be4080827103aa064c30281590e5a1aa44c24271875209c409e4eed81d24f8c77650a38f5a1ebca858eed81d23d1ca78429f8f5e03bca05426f8e923b043bb930d04de206c40c8ed90ce217dc396829f24e109be0c887af04dd09c6138836c93771ddc198840f02b651548f48063054615743d6881504de4b722aec44f10323b6432894b300260cbe00f918f12ed09b63d6860b0ce2205418080148083017c3bb826d065e21048ed86fb06321e7402080690aee4ff45a540418eee21042ae842b082e01040e88cd49083112c338881e8b43164c4dd455d888e4754a1f87ab0f5a141c420432f84da017c6c48777263a0cbc034806725f2428c393855d0f7e261c6778eed0666085c8ed867129de182c2bc8ad30f7e26246139177019a0dac1f8946f0b42556a8bbcddd0b4e4e6c25691fb16353bb64c280e900ce0a94a9c898527e20cd430580cb0ca204048bb455d80be1ddc8518727263a0cbc03392f91e5e49dc2ae801906660efc776455d930a0cd42ae5277865e019c02f877721461c9c797931d25f201a413680ef24ee0ccc8ed867129de182c3d692b9103a10c4999527781de019c152953927e2021c30583350ca2032c08087bf130e33bc8bbd07115a5428e98e832f00ce4be4136805f0eee1ec43558b4b0df626140ac860b0c1e19c43918013061e300a2aec0e92a3d0cbe98e805f065e10aeaa3927700d90cbe02f8d8908561efc4c88c8b130e33bc5a9898f172e262462a931d04da1ddc2ef82ad20e64ddc34787ab0f621aa437d8b4b130a088418a90a3103a19443388013052a0c0416a823325ae50f41f8855d21921f9c19783271b9d428e4c282ad0bbe45dc00982d7294e0fc456987bf1322322c96b90c9130e33bc4c78b971a1e2624613946f2736328ca0384d31ef233748c7832f0dda069c2aa8a8b1626090c85153778eee41cc9bb51778ce2444a215d31d04da017c6c486fb0082551c036842b0f621ecc28394f1281501063bb907304420c549cc930b0e4e1c94a8882c50a1e45dc020539987521aa498d80e529e54dde98587270e4a544416282c30a1e26148bbc59522ee004c338860aa5371eb440a929b0c150cbe2bd913123f618a499c8a5d065d4c76136805f0eee0cc498e806900ce056ca2a91e900c6113ca2482a322ca3d1a98ec26d00be4c142fa86faa60b1ddcaa3806d0f56141ca24881a84db017c6c4877704da386c982935b0322062c66a931d0e4e1c942fb881f24e2112c8ed535b9c36551c93b864ea60b111c40f85f9169109b61368ad2926b113c9ec80170026007a136ce1b00be1ddc37d87bf1312309c136893525f24c140c8930d0e4e4d6c199826ea6b706441528087066a09ba986c1910f6609ba982ce1b25f21efc4c48c270c261ddcaa3864f0f561ec43d986ab0a0e49cc394881d054a17e40438f8726b6032a49ac331126a064413749359c361ddcaa3864f0f56141c39482a1126a113c76c8a42926b551c35486ab0f5624d440e86510ce24784009930484db0ea4136930d031e06440c5836d04e2) (ReplayFast.packedGroup 6 0x5114564854b0af61f8c2539125238e1cf4196859a857f017c1718041078e37a46c18b0d26b62b1c2238ae90f7e261c677898f172e29844f482bea6b71efc4c78b9713124d6c5744a1b930e2d4c4c78b9713120e5411f832714354d6e53089e91c8e134c7cbc7690dda0c9c47785850b0e2e7c5ca865d1df13e369d68765103d360e6c186fa825b017c224831120e611c423a8f9d025a371a6c1cde900be0b8c6ce858d00820f1c18c87bf1312263c4c38c8f18aa343c5cb8cef1c524c746c18f8d088e3e5c4fa8aef057f391c26987650ed21bb440f8651057e3be27cbcec31b6a184c1f884710b6e0ebc2ee4d838b1a37c40cf861304663b0c6c18aee9f1b010402f8d9d0f7e263c687931d130e2d4c5cb89891bd20f1c7c689f5159a2bbc55c8e4709a60c843b287690dda23bc2c28f150ca22e7c77c4f1593ea207c2188f149f1b017c1718d9d00820f1c3df8989191e38a462a83191bd21cc47618db50c260fc49ac866f0ce23e3422490731f2d4d6662a8ec30c2616349d68765108231626f4cde90df53fce1cd8a0e9bd3017c1718d9d00820f1c58b8b0f0f7e26246478e29131e2e5c5908aeb09a6099c6e086ed0eca08cc0cf8ab51bd2111c40f86511fe537a662a8b2113da28b45328ac91eaa37a20cfc3190b1a0e8c6f892a9082e08840cf8cd506da04ac0264de998aa0c848b988ef1ae216142c38de8a63b328c52850c786520cac0868d009e8f005400b894285c7431c33d82e300823d1a8fac013002a005c70150a7931e261c5cb931c8cf748245b6875d24150c2e58b8b0f15f22bac92684d3095a47d433d830a85c7017c6ce90c700820f1c1718adb15be2b643df899112821944a9a86710cde26244ae8c55191e177c521844d1dbe1ebc74742e39b3a1efc0208adb15be16348638041078e2b644c48c55191e3b0c7bb8cbb0a460b8a747cec31eee36d4398867f0052148c1f8817d05720f9c6b88283120a1c34747870ea0434be45744bab8bf24082209c7bf130e33bc4c48c5515b6429c9cd92f91756104a998cb950dd93fce4c889412a6a261c677898f172e262462a8c85078e2c5c5908ab5145a27b45878aeb09a645cc8848d590dda161ca7242e398aa3b0c3098db5191e19fc15c817d0e6225741e093ad0c1213bc38781dd05c63fca992cdc714060da410d92a898a74bfc9cd932518a62c4a992cf771b6a19fc6e08029095a05f415c8a5510a6134c44a91990dd94c766778ae915ee134c2bd8f79261b1bb41be888ca60b390c5904ff3949a3fca97fcec315fa2bbc2569450a14f0f1c56c8adb18aa323c76189f5146a29b457e8aef214e2ae439a9330a4fb3b0c56c50c780be431c6ce87bf131e2e5c02083c70df649f4337867125361e3c96893e91e664ac456952f9a31e2bda95cc57b20994ad655f93b71ab11e3e5b6875d0f1d4a6e3b2877f002a004c00b897704ce250a93ec05f0df6431c6ce87bf131e2e5c02083c724322db43ae8cdf27d23ccc93c878f0eca49f466e8ae8a4fb1efc4c78b972562099c5715279811a023c3be8451103d49de00d801d092e35da6e5d4bf002e372a90cd2190f5a115290cd2ff103145de5638ac9157e2b043988d60a18f01047a38adf0b1a01041e387bf1312323c62a83d32146184c6f88e2915b1428e3df95931dd93d1e3df898918aa2f6c56f4c5395fa15ec5fc8b1b1b4a29b451a89f515de429ca7484d319ba12b439a865d0dda0b9ca918b6497b70f4c8fd8e4317572b4c94b8ad686031f84aca95168277184ca63404180be1ddc020813b0f221d14760874717560c0422391d525961ebca21430180be21040b5872f17b619443378f471f1a112440d90730f5a1efc4c489871322323c62a8cef128254d418083f10fca28d458d8afd157241c4085925a860311c423a8c5302fe0994307871b06013e367c68d9aa0e7163483b85b90bba1bec0e7903b875e11da7c6d28718863a046ba4f478316064423c8475071611248b192872116366a5edc84123da206440f84490f7e262462a8bdb16964a1c8b18d751b352f6e0c286110a1a366c251c01509450d6631e83589757017c09d8f471d82056c03187770e921d140208bab17b63d4e33792f080c7018c3d78ede97b747b440c92dd0c221ebc4aa8bda975704ec7608f4702b6017c3bb87490b1a18f496f8b4b0c1e19c45d5850f148611347d580869e8f04ec3a2872f00821efc56f8eed931231546c4cabd1a23523c3f243598b1a182c0aa829fa7ee316209dc04100be1ddc063813b053e3bb46c48f47088e0d646884eed80be0a7c6ca805f0eee1bec64d92b498b3163430593550b790a7e09d858d00be1ddc62c829f1dda0bbc5a58f470ce22eac9924f47a5be206414d92189ddb1ddc954863919360c543ce4c5980be3164338866f1b2a1ddc37d85770f3a3afe1878a4298b3017c6ca8777027601043fb8819103e1eac9e792790e4e4fa4287929b0f82184c6c24359a55217e414d8c58853f04ec2c6804100be0a7c95492dd17560bbc5a58671264904ee02f87770df60d6409d83190f3a365464dcc9b0cde15da6cac06900d610aa64dc7771032207c3d592792616431a09dc6fb00be1ddc09d855d1db21fc43c7cb6d0c7e0c549f0455d8f1e4d6209dc05f0eee0d6437d80410f7e26244c38c5519de2b4409d86510cde19c420991db2ae6)) (q (ReplayFast.packedGroup 6 0x1a943bf881d1b96144c8db40bd80821bd4366805f055620743d587ad103e1d943c3877f0f1a1ddc3be86db11ea180440f877d0eee1dfc3b280bc86bf06ac0bf94be817b07ec3d687bf131231546828d83017a0fc420c835f0fce11dc309848d0c1502f623a8471074a3c243058611031602f26c1c7bf1312325c62a8f331f6a560c69987e7069618a45564d3387e234cc1de4d0595a21efc4c78b971c8e2b6a47ac6010db6227c3df898918aa34146c18d371b8e16dc9aa8f0b035623d26c1c6130c7a18e44a88dcb1a6711d4abd84709a0b1efc568898f172e262464b8c5503f6227c7998fb52ae6184c6e380cd069e391c55a489f844e4aa46f842ab80821bd4366805f025a0aac300cacd16422a8c3df832d8d32286a185c69915b50aae155805f0862010437a86cd0baa1efc4c78b97065a04b4300844b0892227c3d687af1a0a182c304935522723e24113821f061642f40ac801309fe01b2185c33d0f7e262462a87e706160fc41c582709a0b1ebc3d6833d0f7e262462a86131c361f9c1f8830b07163e94138932326aa2d5e297861086171efc4c78d0f263a34143df898918aa1f8c3f382bd130e2d4c613830b0e6e1a6459791cb25620c9c8f34b2f9582180c7d8430b86162a7c3d28b56913f3b6440c8013002a005c3b289791c8e25da300c6cd025a1efc4c38b5308621bd45688d990f7e263c5cb898918aa1f9c1f88adb1c8e1d9440c87af165e4cca196c6f50d9a1efc4c38b53131210c43008d331e663ed444f9339065a0e0411f8a8e913f1efc4c38b531f6a3ccc224844b025a262462a804f0fc61f9c39783bd0efa3b648f687ab0c121b6c2ab81fb0f3a4e7c233923b113e21ac2bd897a9a6731547de8d832ae5180609687bf130e2d4c4c48c55009e184c70d87e30fce55cc397844b08923ccc7da83bd0efa3b648f687ab0db607ec11480190c0218442ab879d273e119c91d889f10d61a64958486b8c06373a1decc4307ee4a1a096c7770e8604b2155c05f0862010437a86cd0b321634136863d255218e4661908d05562b345908aa315de134c34c823f072a474c6d942ab80be01043668cc3211a184c37a87bf1312263c4c88c55192e343c4a0931d0fce0fc41de82270db6529c3d586a710320aaca2d43bd8c261f9c1f887e31986423415694d72ae60c5c22584491e663ed46e58bff1db251cc3d5856b0aae1b6c6c6868d0c2207ec32e81c102ee180423c80a5077a045c0e3888510d62d8c07087371a662ad2846c7770259366699c8e87064e0e0485c93b89b074ce41968aad0c522ac2196c8d717224efc3d8908c84db34dc6e381b526a904b635193cf0e4e03de52386da80830cb433d832d00822c6402f8b251b061944765844d1b320c4476f87af04da2eac839812d156e0c7c07b412d880a565c98440f78082017c6c18ecb1b320c4458c8b250ca20cb4031844d1dbe1ebc1368bab20e61eb455b812d0d9e1d8c29d85311b8e16dc92880f725ff04bc47ac13508ed04b602f832d1b060104765844d1b323b7c3d78b19164a19440318b1f0bbe29a43488e8f04da2eac4a989230e62031c6e3812d15da03341f884d311ea173c1bb86ec84db2c4457d862916fe2bb2031c26d1d82056c031426d85421dfc2268e2504da1ca26c1c041164a0cb458c805f1b32111c6c14e8f991e31544ae8e8e9d1714346f48e8b169530ee2868c3a865b0cb46938d988abb1d142ae42e39b3a2bec2bd924b05c5429e17b92ab0bee3f726dbc05f0862367421592190c262db466f93e90d222bec2bd8acb064e23bc4a98923119229a451889f1292a2fe46db442b8eee1d142ae8818865b01045658b190d22017c5928d9908562bec2bd832d1b06194476582d7064e38a657d857b11de248c447893f14622c443148e551d76135c34490711ae606645394d83903a1eb46c1432d9596112c22490eb1d960c9c3be8b25111e267c57d8b110c524a5c74b8b1f0e5e0cb2215c0411596017c6cc8b19164a163497f8d831d9619442158b1f1c52254c58890a715d938a60208b190e62017c7658691191e31547148db50fc60fc4309812ca14f0c9c58c8691164a134c72a85870b0a2c7c5348a3113e2391c65787690486429c5cf8b6107f2173c64191208857017c3bf881b0f560c4450590731d8254442154d838d22207c17187771b06254a766c32707ee3b3297fc04116222c9458c8d9900be112c22490eb1d960d6476c87ab1bd22c7c398854115960c9c3488a6913e22bb4269915918b24d64309892312a63a5c7618caf0b0a161c4cf8b9526ba197415f5159a9064fda853c4d3163e2c9458c869114d227c4a4c8db50942267c5cf8c83111e173c7c6c5870cba2e526f4cec1261536660208adc9b073e3458f4893836a3162196d1db0a1a4ff49398e1b0c110b8e40f876519ba2bb215fca6913e22bb42698e47094232bc66585ce808301041e382bf05c6429c3df430b95f21efc8ac8ac885c70b8c69382e300be0cb415f87bf130e33bc4c78b9713123154020830b0df6111c25a92ff2736463c4498e4686171efc4c38cef131e343c185432d85c6349c196459b88924c4a196c2bf0f7e26244c38041078e0cb42cd8c53959a2bf42bd8d988b371efc4c48c55130e33bc4c78b97191e3b0c6da933907ee314a196cc55184e323c5328a2d13da2be45908b0f260a) (q (ReplayFast.packedGroup 6 0x3a240fd83f1168538a652e89e504662e7c0cf8ab10722311c0f04637857e1bd41e380411c5218dc56693b722ee2afc563894509a62f5c677888d195e0df47414e298dea0f1c57c8b2115d62c5c2bd84d3095a1f744918953131236967418caf06ee1f1231bc6f5078e01042ef8e29163627d45368afd18a62bbc256857b064e251448a933b0d7a168c2d391331b4a0aec340817b0c6d38a615f86f5078e01044148b0d15ce2bd43988e289a67134c398897b2266248c4a984a11d062fe45cf8cae857f2c7c34c82bf1ec61bec2c68aa100be01045928acb0d9a2bb426990b90eca1e343bf877d0f0e33748758953294a325c2258327103a1eac36d81fb113e2adc699838d069542e65658819103e1eac218826d047e36cc954895b0eb2234436d8fb1044e42361c68ab69ec70afc550869915f615ec5658aed09a63ac61938e3fa15a36ca15fc05f00821a645928acb14d228c44f8824f0dea2bb458c84d30e622c44a528795064e0afc3b2877d04ce493c875895312b212840ca8c8f12ba23bc5fe88b1179e1c342c381dd051220d45b0885f109643a48c08046857f2b2c193879516221a6457686f516321cc47148afb09a629a44f88819103e21043d7915921d609b42a086130c7238fc4918953195e08cc0cf8ab707ee1fac4cf8949111e1ae415f85851f1938fe6478c55179e1fac0fd83f7271e2ada714c57b095a4eba654c609195218425acc0dd16b1373e224844b21d536563148eb09b1b1d8410e86da9b072a7c34c8a9725722a3a6bbc5610a25341600e86a51aed334e50e8a551d112f56046940296fb148ca0b49c78d222aca484ccd3133123d63c08f628f1714344db45fd85fe112c271d287002e0054009801f12860c9c2bd8908898b06bc0dc813e865b0e8c10b836c845b0c9c4e3412d8a0e2df205ec4490896366a020c05f00821b3405e8aed025a138c592822d0ca23b2c6c18b11089a018c57d918f0c5217f493384c4845b017c020812d09c602f41968d8d09c61a8c3bb874304590cb602080bd15da017c09684d309c62c9437a8aa10efa3b648f687ab1d162c7c26286990e5e330c6d9815b12a6182c62a878a845b48749f9872721d60a8c64d412d817a010402f812d0cde3b2c3bf822d0eaa1fc43f98b6d0c7e0b2c9f0422d808202f4576805f025a134c76582d70ce219bc3288acb0dea2a843668b250c022c7c34c83271b662b744a9895918aa250471484490b1a34146f886131b2904b605e832d15f62b2c0208aed0dea2a84366805f09a615ec0968327047e2b743ca90eb10821d943bb822d299e2c7a096cacb0efa207c0968b1f064e0cbe11f869912f6464a196cd9d017a017c02086cd065a2c7c34c858d15962bb437a8aa1164a0cbc2698db315ba254c64b879521d6112c420881d0f0e1eac36d81fb113e2adc1c68bde8f2b1dfc224881e865f02f4592805f00821b341968b1f0d32163457686f51542023476c8c590f56184c31e84d3198636cc36d8953113e5602196c777025a207a05ec0410dea017c05e84e3065a194433786711b061efc4c78987172e33bc197924d17aa13143ab8cc30f0e056c47a844d16ee0fc4965879491eb005400b801311ea25da197c74300c653ac1974d8380be19c433784e30dea1b342c6848d17aa13143ac8cc3255228dc6e380f10bb92f5602f84e30d9a1eac2fe8edf268d138e3aa8bd4865b010405e832d00be1bd42718d831b1b3634262878722be207a6c6c05f0d9a1eac35286a70bfa3b7c64d93469b07017c02086f5017a0cb4271877d1db2207c8f687ab088e13143df872f198626240ad8c550c16184c3f18ade89c71a8c3bb8743243a4fcc39382d50546326c00987bf125200cc4bb893911d2007c269823f072a263c4c3857b09c62e5c5a98cef1ab2069c6d986ef0f4a1a748d48f510aaa217a64dc44f010a284e2ca94b8865b2ebc5ea805f175e0cb436684c50bfa284c8af4baf8eb2330c0ad86c69427017c19686a50d4e46248e28088865b1a8c3bb87430e4e0a6c96f42d58d464c2a05ec04100be02f4328866f0ce20b543aa87f10fe62db431f82cb0aee1efc3ce898f130e2e5c6778d8285ab017c05e80410ce219bc32886f50d9a0b543df898719de453c3df898719de180492692b5131e2e5c4c48c551426326c6c6832d175e365618887e70fc60fc4397847508e253041d2857700d207426c6c449065b004c19690e499371efc4c38cef249a26444a0898f172e262462a8d8d175f23d49cd46018d461ddc3a18d9519361c9ca3a8baf229a1366a6082a485ab123416a8b2115462bbc34c84d885ab1634338866f0ca21efc4c4899118aa25043008d051be209bc44f92a90c72330c18b84170aee0b54abb879c9a0b16346828d8d0c26371c2db85dd026a04bc0788d9988ee11cc18b842c9b1b1f9c3f18d8d077a1cbc2b594c09b071d943bf8013002a005c89489769a0b10c422491f48c031efc4c48c550b1a19bc26d86011be209bc44f86130bee330c36d87e714a61ecc35383f11c7e2612300c7bf0b1a1802246c58d0d461ddc3a1872714161232509c7bf15b6263c4c38b9719de2b4447ac699272518064c48c551f7a55cc7768f330c261f849958aa8891b37c450940bd80821b3402f80bd0eaa10ac69287f10fe649e45b6863f0c820aae16582cf0aee1b6c3ce87ab0f62) (ReplayFast.packedGroup 6 0x1bcc1398acd13ea28d45368aef16362a8c34888430b1a2c4c9bc84d309564e445258ab928f60c8472a85850b0e22f454585d3217122f62698045073246fc4a28899117623e471c825d1f2a121c27585211179292e5518acd1ef65354aba8a8a8957134c5898b1b0d2212ac5514843833e1bcc1398b1b0d631a44901427384da067c67e82730d621be43798abd2722013c11a802f15a22a4c269843714f60c9c1c9927515ad00be07983ad0ba600ba358c19f04da09cc67e86f90de61ac45748ac7153a2c3441284d3046a3dec54284372ae91ac60cf826d04e633f437c8843104a2a6c5738ac509a6292c9b493b9195e0e34358895294972a6c7bd93b9150632bc21b90089087067c136827319fa1be44218a9515ce2afc11a8f7b14fa10dc11f81090726342c70e838690871a440cf82730b1a1be4379884313a229245488a11158a292c269865b0ee63f64553942b204a29e42e98f3321730e346d98e3b9c76254a812c65b09a61a440228399237e25144cc88991b82409c7aa851704c13f662698a911ef629e45f5cdb317d63e9a421c19f04da09cc67e86f9046a3dec2698fd914ea2a6c32d88431a153f6626986911fb210dc11f8db3201304241c990089fb3134c2558a829ef716347f180f30ba648ccac592a89d5b364408483931d5a24aa7b1c8b1115d39c61d392e5095a32f418e888d128a24545e88e710b4d32f6256836706ca03340fd8cbc84e709cc7b1882515ce3e3c57a4cf589a633d27b1c19f04e617ec699cac1157e2b1499c8e848bf734cc4ec8a5115ce2b8c2fd8e0f1ee534ce34886f91a6636da758c65b1f4d36de54d8af509a615ec7584d339a6626ac6854da58cb64e4a699c6910df20c148a084d30957342c250ce191b6509ce0cf86f313d228a45748a61158e2c348fd882526c24be44918c8318aa24fc4d68ebb1f8509b6136819f0de60f1c1398b29281e4de4a30427384da067c37983c70df23d8c1398af1159e2c8c7bf8b1509a629c451c89f9154a397c6d2832712a62e5c25584a11116323c62a8587132a18bc99049f7a7be254a139c19f0de61be41368d331ec616341e385df04e636dc56489ed145a2994587865b104a24044fb823521ea209432d84d3153e299451689ed150e48548df84ab128a266481392db224a32ac6b889ad1906385c2e79429020e255a6dbc5df033e1bcc37c826d1ec60f1c13987671b6e4e44a2f94f484e72b9c2fd882504e536de3b3819f0de61be41368f63078e292c7bd88251536554c4ad8b9711a226bc11f8437064e41946db880e9ef71d9c11a83a727be254c1334a4b99ba2e5c4d78a4a9a6709b40cf86f3078e34cc5948afd15de503c9bc8e2c9ec72c745638b0d104a4f52699c19f0de609b44898d3315d62bc45738ae90a1220e42fd90249a670f1c6998b1d06b24d847164d33895a34cc7ec8b0f260a3a1632d8b7e9a674db46188f7a92270f1c57a8ac113ba295450e8ae315ee2bfc15f865b131a209448089ab122634ca714c99f0fc936963988f771d0a25143b38bd71cbd281e1e38e292abe36947b194d519ba254c5cb8c8f140e3ebc2bd84ad1d12222a7d7c437158138a61e3955f1b4a3d8c66e8e2912a62b341168afc9ec72a545758ae3157e15ec9258eb89c5333744a9895b172e23444d78809101e38a42bd8f8f11de3a261938ac69c532b043018327071236de2e1888a9b4b0afc41c80a70ece15ec2698eb1153d34ce1e38cdd12a62e5c64789af10123ebc2568f7a979346ac55d483995d61d9c5784359a72a2c7215fcaf90ece2bfa136c19f0de61ee48008ed910321d943bf8787018e0d642c6826d0c7218f46e5844b036a18442778adf078e0afc4a9895d15b62ee456c4359833e1ee440c877f0eca3b6480086f310721bcc3b283c706b20c9c55e4359aa520d644454839889602f400a8013002e25dc4a18979235a007a0cfc05f033e10ac41c40b7864e1a442bd888b0f5244cc5cb84af094e1b9c3748f1709ae09145cf80b7167d2d0e3d588189073067c020805f05c71ddc40c91ed0f563a2c155c81f294a1e5442080bd002a004c00b8981105243aa0cfc05f033e0b8c37d86cd1a4a42a43aa86370fe249e432082ab16d91e3e2c6863b08a918de3af863f0fe10b8e0cf805f0dea0f1c31b8acb16320b8c6938db68c6f067c693805f033e1bd41e3921924f22db43c78cdf0eca4fa43e2898f06b32e5c15fccdd15a1067e02082bf033e0a7c1ac88290c6d0d6654d8359161d18de5908aa306b31a641ca8a1b0f89067e31b86f5078e017c02082bf053e067c5908829161d0a7e56688291589067e37a94a506321e5414f8b1b15de0c9c26981e1033e222c44688ef172e261c4918da483c31d943be8cdd1b3602f45cb898f0f8a0e2c1cb8477039a2a2a0cfc58515de134c5368a3513ea1bd440c881f10821ebc21880bd22b231642a086392552067c376895b172e23444c78e891a520e2c55c8bc92a19067e2c3858515de134c53689f5162608cc5cf8b95033e197455c85cf1bf6078214fc6f5049e20a458689e5144a29745738731064e34cc2c28587053e1d9466e8953172e323c4ae898f179e1c346948285051620e214fcae709a6297451289e50dea2c343ca858d1032207c1ac88410f5e10c48ac829f0c2618e46e585411c521bb44a9895b191e31544688bcf0fd6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34143d885790b2a164c7e380851782087418d87a10e5e1d5c24a86130fd6267c185888ea19b5134856d51b148e1caa84cc62915c215ec5958d0aa08b29ec2bd8adb15c21a6432d8df69f1f0c9c7c7503780c2067c65a4f8f933e266460e8273118643345914cb595a62b5c9c886291f1e411435187430f461b5424d8cb49f1f4e44314830b20893d0e0fd9098996b32d4ab94dbd831606fa213c193035e075207dd0010f7201840cf87d3176a1df43bf8cfd08a206bc0da8ad301f60d5e80087b9033e1f4c5da877d0efe33f46ef824b06ae1ec43da85950b26021410f8bc3278a07e21abc1b527a6182c308852f0a261a943db83570db103ee213948f076e34143d885950b2603ec042821917861b5c36c81930e5e126c30987eb134630d42bc85a29a0b182c308852f0a2641246824d5f864e17f62bd86910bf9350e2bd89fb873227ea654c4d31abd1ac634888c9119a232c4778b97135a16142c394b5195e3bdc5ca45fda15a3e3a05bc38f14f5018603087b9033e2ed48008ed90efe1f4c1c580b7074e0ec405e844b22c617f40098017250e005445d90e5141e250a05bcadf00c240043dc8bb50efe067c3e9838b08621d9467e86b1075611440ca8ad7078e32a455e8ad915a627545268a1515b618a439887eb07f202da654c99f1332232c70b8b2f0af622341938d5315211ac656b806120022ed43bf876519fa0f1c3588ad30c5232a2358c99f1e661144358888f036a13bc2bc861099532af456c8adb291e36f2358c99f1342223c4b0857b15ee2ee457c406180c21ac456b4c5195a2350c56d4909859e01b2358c0611e8509ce9c8959080c332a48ac86b107160ec41d9806116262c345628b1515622a6c9dc8a0f086e31447d840619e6609cc900862900c11ac66549159033e1ac45898b0d15ea2b1458a8ab10e821a442bd9005111e254c4cf890927363e3e2bd869111162e2c256826726761ae43b29036992b1cbc3cb4909a9ae3e3c57346b1833e32a48ac91770f5a182c30486b11211244e1c78dae8d63244c358490982862424358cb1b0d622ca2484cf33192a242458e88c31d0b44d45784909904a3a14699843712122122742ce85156532565608aff155a3254412865b038243528bbc19f0fa5244e314827312260c64283850d0aee1e8438a879e992b2bf45608aff04e60fdc412865b06321f9c724847713321d942188c94a2b3067c5f983a70f5a1f6430586090bae453c97285070a6214ac27f87970f420bcc3c240f98176060407c514f84e204bc9aa81b508e52e4e18e87a717260d9a822caa90642411456f4e859d0a2aaa822d57320da267a654cca9208944d63489133895a511a822cad71e872af49c88ad315be2b8421b8cab15b227545268e0e9a6734cc5634ca98c2632a47a1838b074e0ec41d98f3300c22c3457a8b1515622a6c8478b0e9e87067c7a183191d23384c748864e9c2714f47094f43940e32a60cf8ca906320ec47228e918322062c23c4e459d82193c709c5350f41018690082731c262b3c563882500c1384e11a88251c8a4da458e8aa51c262bc2722c3f726d109ce57e8ac104e62bfa654ce45033e013c65483b30bae52743e882351d224da455c4e91a93a08d47998f430bb220946db4ca99c361f643e985d70f561eb4822864f1bd24d04297877b0c2232a41af8e91026d41160e78191031e11cc23c8137221e0c44a4f4e45833e0e9c72287d89e5f10640c782709c8b067c5f987af0f5a1eac1d38e1b0c26013c2eb932300d21d1c297812d1bd24a34a8d872b0c2232a43b2801906be3cbc996813707e2033472290451b6f2c345628ae70d2236da822c57b1bba245460e8bd719de3b144c6913516393b169bc94e89c8b2bf45608af515fe20944d3419f84da3b1407ec19f0df203f270acaad156620bc555468195b22b4c5498a7b041215ec82240c98192412207ed14f04da067c3408bb520020bfc3dc842b1a4e013c90c863f0c82114472281af036a412407e8e150f9e520270ace150fa9412600d85951aee1842340c19f0de61a023a9d0a90c6e465a340c19f0df21a02030c691046a41245608a91157e50ac5628a79095a01843d38da28d0309b4693914f15b245648c0917708aa1fc42bc872f0ea62af45698ad1095a44cca278681162944ce34884ad249e44cc19091aaa2ef349c8bb8ad8a3032b647ee91778c261d4a8acc691283a456411a8613276e2afc5628fdd09a6196c0538e7c8ea71a448ac8ad30ea63b5655d8af1154a230c76a475395a21a442568deb16fe134c48a87ff0ea54566a0e823515822afc7428ac4a29f09b48a0ccdf16da4b4289ac26715e143d632e85cea17331543f55025895a44ca804c2fb04993f660428089010e372a7a3c3a7247d3ab65878ae70d3236da6afc23f1d59334666886e69497044c06548bd895a2bc2421c2c905960daa275c3271b2912ae0098f4684e7209411a426d84da067c67e86f9009e1bcc1398aa515e22b3c5948b1d0d2212ac2c684d310862aec190820909d6174c72f838d1c7513ae58e8aa504122b3c1fb832109a62a34a0d80450732230475b8c6d1a1e2e5c397826109d644d41334843954a00bc72f8327047e2a344ad85ab872604242d544ab833e09b467e827315fe2ca458a862915e21bcc58e84ad0d222b3c1938d5e84e709b40cf8cfd0df2) (ReplayFast.packedGroup 6 0x34b43cc53098d222b6297ec013002e00544bc860112853f463dc93332625244e7e1891325f936ae2248daa9227194448993b7256a3f444914b798cde19c42cd928692270cf469386510642244c5bc935906424ca42bd8321261239542698af1104a2b9a9accb790ca219bc338859b0af63954973c4d312ed2de61d98d2715fa269c8ac823506321be47ac8679037a4b9a4d3c66f0ce2166c99d4913867a349c3289359134e244c5418b1307ee2de2489c32126b627d45368a3516522a2ca6a8912a6b715ec1908f4911de20944919006934f269c57e53598ca219bc338859b23c24cec5bc83f72697349c6cd459b8f72166a99dc013002e4cea4bbc013002e00544bb5347876a3c1a99dc015003d4bf697e8abca6671d0c9e752fda5fa3f0a994d3fb15dd4c8e165879c8c1b1bcc306525ba15e496a984c3210af63d245bd8e54a5fb0c843288ad30af63f8647789231fc14bb62c284d51ca94afe0268280a40325844454fc380c22bec56592bf1f86349c3488b190d322c7c16a8b11146229a44f885df164a23c49da8777055523c631483f70d3a1a6c348857b0fce267c4cc89a31232320c46a894113964bd48578b61106a20c444188f110fe480428e8d6b096617342b680af266e4efa95fc06115f62b2c07e8fc3257e349c97652f581ba18ac2d252ed96220c842bd8b25276a0fdc3148795111a511c48a89991176126c6b287eb15121cbc9768bdf03f61adc36e8b18a5db0e2c1c68aa106323d5c8758dcf25cf073423b52db81ba169295fcb110af63d246938b249f87018456e4851904a3f0a3b7c76f10a14a8e2c692a29b77522c6dd4b4f904e2d3a175c82305d51fbe3f78f26a4cf106493345f18afa17c22a1d3290a853f7e1c1810d02164d2a7e1cfdf1f8547fe7ef91fea48b31949224995a3ee2652428c82510a14ae6193952c9c1f20947074e49904a3922669c9dd19a54a8ea8485b68c030b54300489f8b1a227a8abc16322ad35ae01d8d6aa29f0e948a745db9052176a679c4d719e522d604c88b497b3110c5ec502d866240b294fc33125cd1fbe3f792eca53301ac951528f847e4a7a933c0672531248619889209d1719bc7454dd188863742612c06b184926e603589b8a49716d4ac35113837a444a8a5c699229528fe4128a3e82070c84081523f8eba4532915c3212a0148a62c6928e9f271aac7c94d8d8d4e3632911c33d27d1487619992f481a7023c06944f98a3213e290cc5b5245548561989228a41b06ac90651af892246ba908c2d324213d2619086291e922122900c57b1ac61a14346865d038d47d606e862b1bb941a63a59068832f065c0a851d3a3b21efa8e2c6991f924ab45fc8d7112ae46de3b58245277946b632d8e2e85ab1d0c16a51a9815255328c9cf492ae543369588adca1531a8c3a586d5219a1b5a6bbc6a30e96221c36b40c9878e23ba030c061033e03248c98fdc8c1b42a43aa91890fe21a945b682cf05963b4c9a487a0819301840cf80c92326349c3f884550fea32e43ad87ad0b26060c3e9860d092a0ed46bb808f0aae4bf28c9c63f0c822db465c87f31a0b0b2c340c7a11eae15da064c06122823ccc0648d27033e2af4362868123121eac8bb46819a4e45048c986130c822db465c87f305960b3c34087991eae1e1417e827907162b4c2bd8d04a32711543d691778bae1f42340c681155103260308d272282067c3dc8bb520020bfc22881b501921ec48c491769a0b0f1c8c98d0514f5464e9248a76a31318dc3aa8caca2ef3ccc5698ad90bfa2b42682d19117c5032676c842b08aa1844682863f0c8203242898cb9003a125ca3187f2a2b32bd44128afe9e5f0a2c6c54dbf8b0e36fa1dec21f244503ee371838880c3067c03080fb077a0e9c79d8bf322b21eac7978cc30c9e14e436a4fcd9b6629d2756cb8314e90ef61de80fb00c2067c7568b2921ca2c8434c92029d5b1ee48008ed90179269e4d38afe877b01840cf90e50779269e57a8aad1f5e29fc4128d0b1c3a2f8a1dec19f01f63ccc1de89a7158a4edc5678ac9104a196c7f349a7833e018407d8f33077a269c2bd8fcd22ee0ecc3e987ab0f5a460418c8235104a3ab28c0ce910c12182ca268c110daa3f1c661879f1e0a0bfc3c25177a2ee08d44129369161e2a0c21b897b11922f8a8bbcc3d06320ec43d587ad1d2218243058c111e12351423c92bf0da93f3658a8abb164618a41fb8699288e223424d89151332358c3f58a8d0e5e0ecc36a87ab0fa5269e57a8aff155a3ebc15f93bb131a209432d83f71356269c7e688d70c2615e49af43bd8f7240043ca87d31db2112c1c583b3077a005c8b180150026478485e8021003d43968729036a1df488c13ec28104fa0c3c12650378d461d0c36a86d7289a43ba7c7c7590da903ee07d8ade84e707ec1b640fba06e03ec030819f208a3e3c5628acf0cb609cc5fb92b49f1f067c030903701f641145698f8f0af60c9c8bb50458d461d0c36a86d7289a089c10f928c9f1f4e4484c862927221ecc35186a50d4e3e3c82287e7130a0eb41f880e506cd40de07d903727222b1499c8acf2ae6196c4cf8c83256945de58a8273161e25ec4d550e58d461d0c86ac6d50dae51341118219251903ee0cf80fb06171ee459d8ec681f72af403080fb291e3ccc3dc819f19fa2ed43bf877d20021f4c22883b5036a)) (q (ReplayFast.packedGroup 6 0x183636d80c70dad130e69987bd00c241143b2860d0dbe23c458a87b909862ed476c867110e923c63b286f30ece4274587874305aa1b5c71287250e4e21d4161816111e24d042ca8339134e216c0dd94de8dbf1ef40308d33208a18345698adf155217ec52689d50eca15ec3578ae12222196c3b987671dc62b6c351874305aa43bc71287250e4e3434521849b1246065447889cb0b92029448a86df1a020c8c44650459a661ef40309045135a2b5c3068adf131a17ec5705203948619c440e512ba3060a9a888c60d27214116569857b1a662464554860d2ab6126c8778adb0d324112879c4d5222142863dc90a0a1df1bcc18550a189863b6462190998ce2113c40e5045863e223a49ac7b909863b6449a933b0ce24002803c62b200707143444c3198de30c465d4fd1807600dc01c919e9f8352dc3f84f85889e0584500808b0ce2326c6dbc50f03e5363e287872c926b113449a4d338f7a018433d8aa915be34cc9c88ae115a62b646c78ad69b4b14343bc8d4f177e02226c7c62913aa28545268d5f9c1e357a6bbc80b100e10c43b28faa9abf32ac32d8b7f0af633cc348831f111e223421e893f128a51c26a7c6a921412d665ac834a9a671ef403085fb8f72130c76c92f10bf52de628694fb1bd1269e04581610c16184429789551c36193c1f6818f22ae23c4289801d054d23c628782a3010917ee261912b200113f6086952081fb1a44801406191e2018457d8ab7162215ec4d380fd164e017c79184fd16f21a3c348869916322c7c2fd8b250c52343459589231f812de603080fd164e2b2c4d384fd1e462bec2bd8fc289fb349c9da40fd934e01844788ab715962de407e869909fa2c7a686c629184e315468689ca89fb1ddc420860081fb2bec5888acb16f2349459286290af60c9c4469447122a126c2d280cd15962bec2bd832711de232450387ab0f5e13f432880fd0db21b5411282270eae2a84972933d047e0d9c544838b1b1d13f62bd832711de13f25bccd27064e2c643488afb0af62c445928629288e12b45764a07940e3b647658dcf2625281e40e8ed91b9d269e0308adc910f089487745fb8e96221c6bb86cd0db50c2e35190f280c30c2c4788fd10bf64ccc348869900c22c6c4d38b2080c323c418585fb1fa2018434893330f46281c5629339159e2de45634a0791e20c2c2fd8fd100c21a6434887a3140e1bcc699904526b534ce379904515d62c8c587843719e9281e58e8b0d086e209467a8ae8934f1bcc82240618d321a4497e80608bf73f444d391410bf64edc5628acd26722b3c5038b79904a2b04379807f0f562cac8d690451591281e6998ace8bf745044d38d5f16f201844d386790ace156c1d385fb0de601fc3ec8f590f2e1ebc18b8757267a175a2fdc5fb0af6269c0308651140e1be46db8327115e223472a888f186a2ff44cc803b09a64c749228af0940f2de403089a70cf245041d38bf31e721f643d585d724ce37a45034b798bf6269c8a083a700c206f40dd81b108e611dc1f8841925ca105c6a78b791abf480c5944d4f8de601fc66187ab0daa513429c936696f30c640308f710ca22de43c68791140e141c9a087290d560a925bccb791b6e209458e8d5f15e12de62bd8b791b6e013c31481370fce03346a74b798af62de46fb8a8296f315ec31487e7133e26644d18919190630744a08ddd20e2401c34481191f0917ee4d3914100c22bf457f915916f219e457e915915fe01843288faf101626b4641953b15fa0184328915915fe3ebc40589ad1c2e232c19385fb15ee1bcc16a8f3915f2180c64385c5071117ee57e865122b22bfc7d7880b135a385c46583270bf63ce430183890b8a1bb25bccaf5074e19440de81b108ee3ebc18c880b135a320c70b8da515c5269e03086710cde19444d38b790b3625dc2bd9003864e4af27e8c061154e349c55c8fd126d208d437c8f389fa319bc338859b18850c2e55e830b11e23f44554914115a61a4456c86f327221a3c56b909915bd3f46030866f0ce2254634c93090d1e2b6c7e88a4286172af4478830b15a5244e6138c5511de25445c9430b80c20c2c48986510af64e445708fc3a0063dca185c30b12274504554430b80c219c433787b90ca22aa46ef89131dc60c2a628c72f0f31244e489941315bd244e3dc8adf0d5e36dc3148c510eee206c22882f105ee300c39784ea89fb248c27e48f192262b2c57d8fc30bbe4d7c3488699163e4d749b98b271a4e2c445188a6913e22c949c188f0a6e72c643388600a6bf244c5888acb15f615ec7e1935d26be2c9c6938b11164a4e0c7a4535f9a4e3b2c16b83210af628c43288b2507ee18a483688af1caa24fc4cf8c351162135c3f592f51aca41c439794c1021a15ac5398686a6bb244c56e50a7a14e4c4a65accb50fa14d6666089aca653042453e4cb58bb21f62489cfc3196a244a872c3b30fa532d619e86910d3232d45638ac90de6439265ac6910d324ca465a8d270ca20cf49ac86f31e72439411a8b2126b72c8c4128b0ea6b32c6c58e91fb161a40841fb88251e6a1f9a79cc3b106323d6433c81bd1e7132d655e93290d2232d43068ad8996b0cf49c882350df20cf456c8cb515bd4ca634c869125fa4ca2999cd251a420f1a97ec6710cde166c97e53298ce219bc3dc86990d224bf43bf931305e24c243798d2d8f3e) (ReplayFast.packedGroup 6 0x323c4d78ebb204e40e44c64d3183e6043c69387bd00c215ec6988ab1144a2c3458a8b130d220c7c477888d113623244a98945042a2a6c9dc8209071a50a48138259070252d421f88b4842b349c18c86f907623ce474887d3171a1c4c3d6898125ba0a8c10a8749184934c60f9810f1a4e1ef403083c118a218a44068b790d2234c432d8ed49a6318a45bf8d31104a2bc2698c62919372dfc3148a1915562bc452889d91abd2de6314857b13d228a45308ab3163a2a7418f865b104a0e346798871131a3bdc3b9885f20424fd449588d12195203669383190df20ec479c87d31d222e3438987ab0f5a1ebc5bc92dd0c1601ac3a4840702c2510c8ed87991c4a45d42558431125223a43b2865b104a383c4064c518af62c6c9bc869115de3b14256892326f638b464783190df21d9462886b896e3111c4d3c7ef0145083632d92d483e7043c3de80611a4a08347878405074e087c11386f300fe3cec3d58dd103e640b484e81630eae34c436a8797097202243c241f38de6089c10f82d521de1d0c24d81f326921e5c3b28b71193634cc4c689ad1232272c00f89a7267534ce4c089a710e9326e4be89a722e92dc64c189a71b352cae314865b10162dc46ee47538a1a4ff4307420d821e34943de80610de608343dc8447126a166c8508f3b1db2207484c83b30ca2366c43a91e10c5235ba106c10f1a4a1d4c699820d15ea2ab457c8afd152e2bfc8ac8603063e46b41c6865b135a3f9c4658e17142e321a106c57b041a2ac458a8b0f063e25ec4a983da841b326c2bd820d26d2209418f8b23270a2a92106c6f3041a1eac3e987d10766175a106c6290af63434595892312a6083432d8b23154a2bc434c9532841b35641068af09a67043c3798d2506320ec461e8f390f561eb48c04c9b8af62ae4590831f0d3222bc4588ec48ea71bcc35182d50e8640dc37983190b7f3f1c3d044c38c22056c327402d9232223c2d1832b065200b20f9c4b929225152087cad30f7a01842fd85bf0ea6130c8a0810f0f7a0184198939115be15ec1e38ad703e60eb456c86292b2a36543f1899f1332252448c8c83183a272c7e48ddd2262129c0558c9b14e22a9454680d91329326e8d68ada8b7f130c42d85bf15a5216e3dc8dde8b7f130c8a0810f07561d4c3de806106622b5c0f9d391078e07cc2df8adf0c521f8c4cf894912323774066885b06d116fe9c885be90b707ec35d45bf83e6124eaca8ade83e715ec1e38b0d163a2c6c1ac8629208a2632087c7bd00c2130c0a385fb021d051e19886ab05463b8c99f8779002a05841f684932449043e26187bd00c20cc40f987ab1d6a16fc7b887bd00c2130c198914103e61eac0878eb5028e4adc2df816308b2004c8b2918307d2156c9089380828f16fc198885b037a051c1f88ea9019a4c2a2dfc1630f62365c64d8610821f07cc3d887ab09861ef403083310bea3ad40b1810f1ee20a84308850723d1043e3de806109860cc43a9914103e61eac9c88eb502c60eac087845922ca284c1f486130ca20fc456985bf2636033497e45bf8f621a3c1b180cb020215ec8388923122616fa3e5cb7f15e116fe2df8b1a86c34e44403410f8f7a0184261833103e61eac75a816307561be43eb87b1021e175a0f9c4c322821d4c3de806106623b8c99981f3003616540b1925d1a661edc046810f22ae03a499c83610f96494c72c831b1c8a444a99cc3311dc64974046859502c6043c8ab80cd244e0d9428383f126174c2c9284cf18af633c2999c7bd00c2130c771833122820eac2fa81f30b2a058c92e808d021e269c8ab937d244e03341f887470a0e4d3c985c61315a64bf69c88ddd1232267ca35525d82c61164009916507d2484498549a782c61654198808d021e455c1b1840310b6269a8abc1630b2a032c7c39156821f039408780ca83e71ef403084c31dc60cc475a89850f5a54a40f94ee38ef60a8499f41f38a1e130c8a087bd00c20cc4771808d216207cc309865110b60fc491285390b4213249c885c928da248a771c01708b237a403494549d6b353c6d28087010a290a1b0c163066248941b0850701963e1c3084d33a7da08ac16784029937141c91249a782c6165419892dd142618441ea850724b91d4e3de80610bf61d4a478c6711935047e3518331043e047a3a9c7bd00c2130c3a983311a661bcc4788ee3134e1ec435286a71eda058c75a91830eb2089c70d840d2226529c8b252bd8d4a261275ac3311d6a058c7c3902d06c2032a4d3c3312222269c00e821f178601a4a3c840f02b647a472c829d08b2023428993c8934f44444d3909ca223019c1138bc2a13b4894036815b20593b8e47884c31a661bcc3de8061077a3b8c4d387ab0bae1f5a771c331244a489c1b3822701f240b24d3c757134d23c656987bd00c2130c47887570de60eb41de8d330ea644442bd8ee3162a2ca459186290d32244c4a9909d0dba0894552953315e1427629684b90a7249444be4ee38f7a018426188f10eae1bcc1d683bd1a66269c3478ee315ad411648989aa9dc7196c56d93cb15a1269e36a852d134d34ce3de806109861d4c19886a30de60b5487787431c4a1b5c10f82271a665154912806d2922116442d80850b2a03a48ab4d338a0e269e25c853924a22612478c3ad01dd1b7e37b83ab22f903be1989225244e0d9c11380ef00d9))) (q (q (ReplayFast.packedGroup 6 0x1b42608ebf061a1e6c397905d15b10a7624d84b7109e0a744a18f7712f14bc613680410b1a47bc02e8dc70b6e177407880e719864af436a52b78cde056c0c6860f1b2e3afc2894ccb878e27d45778b211636134c77c8cdd2212332c65751ef84da16346f880411b3a19c43378dc70b6e1774078813502662b7c95b806d256e15dc59687c3131e2e5c1e3929b23de4aee18a828105a21e6a95bcb2d0f86263c5cb83c700d6213c14e827d23df3f04941873123dd4a0e5759533153d0a7619b8015053a4f641f3514fa5ca453a93bc3a922f94976338866f1d7e00543564d859b0a1efa0afc15f18a1394672885b6a4a715dc3cd449389262b62901cb1f16321cc459251ef95ba2b6456d8aa926ca2a4a8c0c3312812103416183ec9d37163474d4ebf8cde19c400b497d8ba625f261dc58d0cde1e042868c3b0c221aa48f74e3b8026005c01e4c7b8d220c7c6d982091c75300e07385ba926f174c2c6923301e60eb449b85d3075a2cd406387d692e31a446fb8587064e4bb4084823f072625c41c287e3224a23243168c8f132925c64cf8c5519060d6c7d349518ba60eda2fdd11506ae1ca2136c26d12e21ee476c877719fa19c42fd86f91d7e34b22fdc9710bf609b467e86710c021ee43bb881b1db225c42c6918105ee0bc460187491d824aa41ab826f0b6e174c799930923650d5e88a8a4f0e5909b63dc8ed912e217ec1ab85d31d8e367463d897125e209b21abc9710bf631ec4b887b90b1a46041ab885b240611462288817036a184493b8c5086af25c463d91810f72494c37987d3076e0d5c40e867112a249721abc451102e0d5a929c97118f61ee42c683c724ba19c480081b50c22314424b9252a4bb47844bb928722ea51da8c0c7b9176a206c338845098f725c43dc8d9d1dbe1dfc98982f11a5a1bcc37c8adf2302174c63d92a30c7215dc983872f157a2a4c56c8ecd155146064b887b91dbe1dfc98982f1230234b2929c7b7063a46ca8f4cd2d0b1a1e7406385770b7a14aca7851b394f62b4448b8a92a3031be437983c715a229ec55e8a9322eb0c9c48b4d7b8b1a55646e34c9b903a50442394beb922e134c3d18d9092e3326c16e87b90b1a3b642cd8f5f002a51dc00b801312ee47842698beb0f6e0c744b886f312861a4448bc4d3047e0e4c08489171b6525c63dc8bf3067625c411f91bd0ca23cda5f5c59b0f722fac3478013002e005435684d300fe36cc4b8823f072635ea5f5c68f19fa19442698bea993719c4225900097832f0480a822900d612fa478d2bb15a512560b0844f0ce2022c04688f12256164c198860b092a386c64d516581c6074a8abc08b010a0ce48954e539ca6201a8a1d3ed07d944ae89583eea2272aec5f18a8c9acb12b46b28a7c96af0a6c3a4872692ab058c5ab8b8c892b255424a884f80d2213a739c29707d92d5e5ab8e72a20b1c2c5138808a1b70c7c55950a595fe2bc455d8aa5151a27ec58e50a18d263b5284ec4d32385426634c870ca11f140c29f507b9b2e100c19b8086a08b1a943538086a06f1a943538088998b0ce46624fc195d254cc54e4b8997122c5a7a5c80b19fe1f9279cc7af0f560a8477f4ee395a62b447a58ad89da30b441174ec59c564d343054eb58f5a485c30545d98bb22aea712c7430d463892715cb8d053a0a4c71580869cff4cec9818017002600544bb8e7f12f13aa60c384789d231a8c14d874d0e5539c67c786d51c9314c403641fd863e07f26dbcc8902c2284c50080849913022c0468db69303089c1b5497d876a322249cc97d127225e44c18981104a4dfa722c9ed145a29945b24e2d93d228a45308b649c3f38747c04dd1a14a2c6a02ec6a700b9365e83d83ec9b2b1e843cb82f30635357e3208cb89a671cc455a4d318fce1f94982873123f5334e94b8ad8997b0cdc86d427d845e09f264dc2a707d531463088ed10c152fd69c68a6696f32aa4549908f15b52876549937f15b508c61678230926b0b4c21747518ea23f0210ace1f1011083688287e683e7450c6b1410f821e1ef403081f3041a0cc47878405042a111c42d93ed07cd20368d98472842b083408787bd00c20cc42028f0f1a4e07cc10a84b515ea2bdc57e8a9715fe45649f6869107ce10c46558ae3135a134c9c44215821e349c0f9880d161a2c545898691042a2de4587421583e62c343de80610af6043c1068f0f028e08541158ae700d639c2406c57b041a043c1d387bd00c20cc42028367019a374478781f31a4e20344c583e7086228743148ddd122a30745fa893515e22cae4128b2a97eb0d644c68b1c9317262c9f6480d8af60e9c198840506ce03347878d27028e2874314880d1bba4fb4115891507ce1d249418c1d086220946554a1d96362bbc49ac691197908360878d2703e61ef4030820d0f72111c49a859b1db2207484c8d9b0ca212ac43a86290d632dfc4bb420d8d62043c69381f30f7a01841e08a1d096a2bd457c8afd15fe4564301820c943b28745868b15161e2c4c5bcc7670e623d2c5734a1d8af631443148a1d16f23dfc6a08af096f318a432d882519352876559862913d228a458e8b79063e196c41283190df221c45fa8e488d6307cc0878d270f7a018469884b5155a2bdc57e8a9715fe456418f8af50cb60e343488a1d14aa277457192ed09a624043588db319a6254c5cb8e17087e) (ReplayFast.packedGroup 6 0x50ca9795071a8a10c42ab8c95234d21061368a070f5e1e54223881f0efa53123e3c26d01822b721e9c67f04ce080c3b58769168108c62698267195e1da45ca4133848e1e3a060c231026618e41e992e50c760304123819f255218f4309858d0f2a0c5c340872f05a250dc20187650efa372c225847107161f0c4c4898f18aa2e5c3f1957c88071e7c69688410aae389a1e9c231048e03040cf813308063a041e94221862a088414043d38c724aa431e86130b1a0f4c3f39111044e1a9c35283f1278e3f62201c1330c762b7a149c56b1ad908c6099863b0182091c0cf86392552184c6c283171e6608c4340872f1ad108c63ca8a6d15de2c8455c84d30d320e443e381e11312263c4c38d2d11de2e5c5a985410b0a3c5437640c184da04cc31c92a9048e03042238041062e207c40e877d0f5e15dc36787a0818304cc31c92a90c7a09b411885af0b6a0a4c198922513724604a048367089e030411081d3009e5232149c133046209b431d86392552184c123858d00820a4c5d784bb061a26140b18955209218442ab879b05820b2c201423184da04cc31d8639255218f43098247008208c42188893244a26ec5d7889f0db926eea6487c327ae0e2c9074975809a09ea449c26d0082091c1498baf1f1e1b743528edb04460b0c20186a71c050a4e59694c90f8508c61368041048e16342ef8a1304620cc491289b907ce03cc14982c305820a5c0268e791c7908c659687c3131e343c4c482310f561ebc7c783c715be4c7456d8e8f15b109964ba8774846320843b282311f1e017495e4231931e2e5c4c48c552afa49f45758267162d04ce136804104ca1634123860b0c1204cc118881581820c049258d452a5e30442dc84630632119c2ee8701809e04da180c58d048e182c1368df1112636742c6860b103e1df41af8c591b8e16dc0aa8f0b026a3662118c13304da0104132858d048e182c304823124964454a838d450a5a02342ab85b90bba0c0438087ab0f5e444493b806d063605643cd86d318510c061368133046216341238609222a35146ce80410c16050c180870197aa543a180c7ab165a3ccc3e18989131e315446b8b9715be0c045558aa7156a539c68887011c8d0c065968c9718aa2af46888d4b17bd08c61368d9d0b1a37c402081331af6371c0668adf165a3ccc3e1898918aa325c1e983011b1104ce13680411b3a09942c682470c1618245c6815b02c244e440a8133088e207c40e82310f5639c240ac58d222a514cad08cc3061b1a9c10e86d682671634123860904ca182c0b0815b171a09b402081331ce240dc521413384da36742c68df1048e1824132860b02c244e40ad8b8d078201042778231026610c452184ff0aae437c03681d9055a0c3418a879e861b2cb43e1898f172e343c4c4895d18aa323c1e38fc115be532c98e8b7d19764d5c6da873117721c3c0be8db884631d943be929b002a12ac6cd8953275a25e2099c26d1b3a163412386090c16058489c815b171a01042ef8821165a1eac3d787c31b8e16dc4c4898f1e16343c09a8133061a13fc2ab90df00da0a5c95d83e704624dba186c3c712ee00542558d9b19463a3c4bc4265848e1e5413680411b3a16341238609011e3514045860b1be231643bf808f089a056c71588210f5e0f9c49a842f109e0c34929424784da19bc3388d9d048e18f495486390aee2054a52905d062e204422494c12422330c16384710df609944dd48158cde09b43388041102a09b4020866f048e4aa4338865119960c5c4088a4f1a59332e13680410cde091c31c8577255218f43098d9d1ea61dfc186879b1986532a14ec0f306d9091e6ce86710cde09b4123905d1b3a09b412394a5053a19bc3bf8811062211248f48ccb0d9a330c83b8dc69997163437d9073254617741d7847708e204bc16992e10b79091e338866f04da010440a826d00820a74338866f0ca2091c4088ebf002625dc00a928710ea134c4bc88e912521efc34c8989131e261c5cb8f97224d091e1368041053a36746658d7b24964cbc25d84bd0ce219bc521866f0aee3db43978cc30da60564043824703060ccc1b5424795be3bb43e1838b1f7a091c18782789edb1dfc3cb4d7b8b1a371c2db94f10bba03c40738f6d1ce1332e14e8d9d04da19442c68d7b0936332c9f38ad8999729b43df898f130e2e5c6778cca9af737c48518ade853b3674338866f04da0a746bd905d9eee3b2a6bdcd9d04da0a74a5284470cde204476f8d7b0f5e031c367853b0d9a1d8a7bbd54110e935ee223826d0b1a0c446e385b725fe177214ec6710cde09b4020829d102b43ac56e88118efe0c44696429d84da01046ce86710cde177c14e87af102a20446968d7b078e3ddc1888ebf002600546cd84ab125225e43df8e8f131135ee40887af0f5619bc2c68fc70f2e1d5c661815b256e35ea7bbc66f04da010414e88111a5a20543d78d9d0ca2177c8f7849b1eee0c3ca3f429d8ce219bc328829d088e3b7c40d8a4f92ee1d9492b429d8b1a4bc482c932f24a20a7425d805d13090a7613680411b3a19442c685df053a0cc43db925d1b02293c3bf844d0a661e6c1878f778f7e263c687931d130e33bc5cb8989078e3f046658e8f25050a760ad849b04da01046ce86710cde194459687c31312263c4c38991191e2e5c6778941253654d4665829d0aee)) (q (ReplayFast.packedGroup 6 0x25ec4a089cb065209b4805430f818619bc3388d271485030e06182f58182043a061c30f0186018c060806105ea3484224878305ae19442bd84fd0622010479f87990f3e06242b5838b0f86261c4c88cef128243e483891310d0a18a425c41198c5215ec4c48987132232146138cef12823aec6ee90f920e244c434286890a8a046227ec30f0186018c060806105ae19444f28a5d158a0c9c3df842d8af626244c388ef19de1a7487c84fd20e10c3e06080c300c60bd46908afd15ea018422487830ca20c4402087990f3e1cbc2b5830e85eb0304061806305ae1944030842d06121efc56f8ad70c5228544c48987132232145c68c2719de250475d84d705ea37722aec83512dd10b606184138aba1e0c85340c38182043c06184490cde030420980610efe0c440208a071e7e1e643d792cb0d9e567c85d44138182030c22482d70ca2349c3bf831100823cfc3cc879f0e5e15ac209818907161f0c4c885f912822c3c9828684831311c423b92cb25ca0b4c0c4842c8bf315ec4c489871322309c677894118de41c487c9535218e25ea25cc57b1626135c342868b1ae604343158a7288272bd457e830f8f7e26244c88c5512821f9434583f120350bd683881190d11030e060810f018504660cc811914e5074e55e904d1551030e060865101860184569857b0f7e261c6778d5915a1030e56e830903a60cc422683c10182450419e80410ce219bc328857b061e104c3e1838b077a030c66283e707de411404392250bf23f1c3ab84b9211d030e22682f505da4f5c61080c2882715ec4c48987132232146138c5519de25046378a5729d254d431489cb1d761f9c3f1826d25650c3e3df8989130e3154677924d14ae53a494b90208613030456941d381821944184806115a6074c56f8d8527364c14314857b09a61a643a08e5483a70c24020877f0cde34b418782f126261eac8c481d286132b741848b2d0f850c262098bc501820c243288ad3008226244c38cef175e295a5e2c7ab1dbd2ebe328857b1a1a53a2209cadd01820c243288412861311341849208971b261c67790f88bab26244c38c5517b6078462941d381822b4c7998adb15b2522434990cc82ff37dc54440c3809e175491d81d302fe061c0c492f307d2030c7b4430996da17e41844a5795ea463c5734a4fa0e22bd24ddcb0d10522c6a4c2ca45212229024aad5430d8d227e046850d1c4d20561c8839714ed1c4e10f92128a47295c5e284f889cb07dc3db426d8a46147434241e196421a4c58d40c184da163406081e10eee10ac27282ab10321eac74544e581821ddc0f084e5033e1c4c351874305aa3f1c39387c78dae1e6c1768a468e2703040f0877709ca067c2c687c7011a205438948939f0a43aa420cb5725bd20465778cb116351c4e38986090c16141c0aa8ec129dd1f1e060858d0f8e13941368041018207843bb8811102b18f431c8ec10aee1e5a408c58d0e26533462c47c79d161eac76c44e5818207843bb92df09ca2d5c3d5915f10411e3e113905e8a931a8c7c744e58f0214345df8c3a891b163460d860a87a7099c58641e1818209b4337867103c2287c1e9905d018209b40f087770ce219bc03184490c0220441888dab0f56282c8f490731d810f4e0f0866f04da0f4c76580411021100e34d92ec87a703040f0826d0ce219bc3288777008220446968ebf002625dc00a8319125223a426987bf28ee02cc4c7823f09362e5c657848d09550f361419556860355541e742478f4e0f320f0c0c104da07843fb94a483c309b40f08adc8463445426087290a66091a0f0c1e10936194456887bf131e343c98e89d501650786060866f0eee09b402083011b3a19c42c68df103c208c2180c63d255218e42fb8ec10aee1ca4160879a84631efc26d85a115be3bb439791db148608c4043424785da1e6a118c58d1ca2371a0f0c063148502ce3df898719de263c5cb8d0f09a63be48848d5909ca449c059810d0f46152499840c184da091c060878f294a07844f88a3114d22bb458f8b11164a281c42086990f5e067c56587c7064e184c31e92a90c720c5c340872f2422330c1688b1904622adc9b8830084630c9c34c84d307ee1fac4cf89491906385c4478e470dda16142c38769173e43d41e941e1848e03043c7826d294a1e542c68231033e0a7c3e3863d255218e40f08317082e1a043978cc305a20f1ca1b84030eca1df47bb844b08ea11c40d5838b074618443e284ef1312286c4ae870b153d1f1e123819f01821e3c13694a50f2a163430488150c150786136824701821e3ca528231053e0c9c0cf86130c7a4aa431c83170d021cbc66183c703c220a45588d2907ee42e44c441e1a94a1e544fa8a6d15de2ae40f083910f8a0aac40f8989130e150421888ef16a616147ef42318f1e09b4a528795088e207c40e877d0f5e530c7bb4133889a09d2060c26d01822c7c34c8aed048e01043e38a070f5e21045658133064e08c49548639062e105c340937105a20c06544938f122e2a82118c58d0c12182c6f8924b0a5a16e48a785dc8267091c060826d02661f1c420804115da134c58f8b250d322c4453489f1156e0c7c18086130c7a4aa431c9351062e267c3408c831c2e223c66185850b0e2c64118865d021a173a180c26d0182091c09987c710822b2c3ca8041164a1634304860b0602) (q (ReplayFast.packedGroup 6 0x1a642bd831f0722395445787a925da135c45888d1149e3f7c0868ce285eb010422894a508921dfc40d87af0f2a194418882d701820f1c17a84f900c20a7c4dd83270baa1514414857b186229b4590953d111e22bc6fb842d11b222c454587c520e209d41d28375021611c468083f105160f2a2eacaf516263f4c57344f9880a2d245ec847502b60e947ce42f580821144a5287950ca20b5c06084f90a8a0bd45928dc916310bd62bd83c7137620a47e88a6d13ea2c8455c831f07220bd22a2cafb10522bf227ccaf51622279452e8ab11a520c7c21644519a4e030433d91410a8a01840cf8b2d09f211448c4877f168515168a080c10cf619bc3388a430efe01842a286370eaa1fc42bb919516d9151659684f9878e2b4c2bd87c503a6261a17acd291312263c4c38c8f184e325c5cb8cef23ea09d48e2404185ea0102271d4792659128e56d8b870d264642116c8b10b9904ce0b08c50825b1d643cd40c3803a3142020c0c1025a010403040bd984e325c5ac85a2808302f402080c3026604b43c088190a1a1eac3d6878b0e5a227c00c82a4817b03040618133008204b411684e3094615140cf80bd09f210c42259287002a21d471d83271ede526c8b194770746221a05ec0c3017a52ea2a2d33b09fb112ca5d44e38082128c116812d0182030c0cf8ad30d462b7c56b8d0d1ab9128e060812d0266128c27c844b09c638ca27cc041018652ea251cad30af62b6455e835f864e3f52182c23f04bd04b6020813301860304182875111261e042868bbf27fa4ffc3088e1b02b6058c036897f0d5204b2182c04101860c1425187ab0f5a204c1af850d29421cb2251c04101860d7c3c0850d177e4ff474586110f66058c6d2435fa2be0c1602083050f561eb43d7835f0f0223d45a59211025a510a1afc305045a030c02080c102661ddc6db8d9b0f5e1eb43d58eff05364b74251812d0c9d0c1606180410eee2082116c0c308560106060804100c2010418281330186111c50387ad103e1df42a290ea8083030c020819f175e0c1406081330bbe0d7c2bd84fd045a13e45878ac9064e3dbc55a86b1153e0e543e192b113121a3c2ea44f989f21efa488c1e9049913e62bd8989130e26446138c5512ba2e34677894118de272c31484850bf237743f187e70e6e1ce40bc8b6300b22444485869912f6130c4e1831f09f22cfc95982890ed61c42116c3c70f7e2624477822d064e2b22116cc55045a23bc94b8e8889fb2c8434c8c531c650d7e061819f0266030457e8af927762b041af8af709fa1ac454b8a1b072a1f0a358c3190746308c1de824c89fb03041938aad08520fdc3e1908b1312286c3978c55192e23bc54b92310fce2f7c2bc861303f61824a8386dc86bf030456083270266030c39887bf1312286c62a88ef152e1f8c3f28d750af20c6430983f1155a18243058cd518220d7a020c0c101862ebc18284fd088e284c0998b4517b6010440e881f0f561eb43be8c29128e1ac436a4947888e207c3b2881d0f5e1eb40608c21080a2d241f3815b1316251a614c0c11a8a1844304815b1b853086314857b078e1efc4c48c271bba31544778c210fce0d0455a4c2191de4eb486d4bdb888e04cc061881d103e1eb43be854510e92d1622381330186207440f87ad0efa366c2a2c1611d6a3144281861089fb111c9dd84b5152e0e5440f87c30eca38da275c8530d3e44da24ac39116890c264298d71106a13ac0859168860b2b740608baf00820c2456d8ad30af6151456f869915ae2af43148305064e1cbc866944723263a1c24d82250db90c260608baf00820c2461083c10266030c56b8adf15b61a6431484fd07162cb496b8e87077a221c1989277092a38ec07787ab0f6213fc5ed44fd949a27543e190cd13120c7c6138c550fce1f8c8e584fc98432b5c56f8adb15b23a0494b4baf9a4e2eba4e1c98719de19744e1918f0ae12f6e3db8bdb0c21306e16182a6975f03045d7867b00c12f6e0b19036978b08941d48364975f2b6c33d8309175e1a642bd87c3130e45040e94451a4f245048c487ab0f6220742288818975f450459644c389ae130a5c6c69904592d1618f92b0938726444a0898719de197483881990d1517e601d8037138513ae4ab8b6102163f12261c65921f108b61168ac488ab2bd45a28b0c826703040878132860b13ac56f4133818604cc3ca8adc8267030409980c30986067c18284550af61e5456f8ad70bf21efc4c48c270e82272c4b7c7430d4648f23a0c09315b517e63ca8abc8bab15ec68684b9958a024c58743058186130c09984b90f2a2b7c2bd87bf13120c143148ad9157a0c9c8e345458baa1efa182cac5161a1a4418244c3818204cc04780c300c6113425c877f008220843d587ad0a8a17e435886d51a8a14e426146b199861d5c0ad8eb48bf3023c762860902b63514738454580c6030c3ca8adb0f7e262462a80c30f2a2b5c6698ade89fb1cdc95944b98186030422ac79515a50df61be86ec84eb19748f14133818604cc0cf877f04ea47b417887991abe1152187c1ef045d04ce09980c38182043c338866f0186005475f801310ea03043288ecb061e366c85e80c12676005400980410d6212ac3df88e9006626244c38991184e25044e58ddd0d0a15ac27e8cef2202434c4bc918f097113f63bb918c897315ec4c48991184e) (ReplayFast.packedGroup 6 0x54009831f064e310c6278932927324e44bb4e27988608ec7bb4939930e33bc02089390915386e34c91d89c070c7c1c88dd29bf7349c4974de790461efa6f0cde10ddd378e4f586651fc9372e48c89e2895712ac5214bc180d63652255c97709561ee45e08bf3188622e400b8015002600f461f947717d643948f04bc19172005c00a8013007a30fca3b84ab047e010424586f312ee250c2698caf12b222c449ccf2d10e912ae45c8017002a004c01e8c3f28ee2f0462184ab0de625dc4a18691047e4c0c00b80150026134c657895911624574497810f1ef6478448b87a71b2112ae45c8017002a004c01e8c3f1782310c1d3823b260651dc5f987ab0f5a1ebc4bb8dcb062e12ac08792a91f5221d433a806d0cb618242838938895725dc269823f091645744938b97195e3ae437784ab01821d943a190ef0e4a2674a264d0d9a1a248a6e5c8b9002e0054009803d187e2f0462183a70fb24c0ca3b84d31b962564458915d125e043c2e991e11d6221d26e5c23f195e3ae437784ab018237263b28dc38e861e6261fc6f9187d2f0619e9303002a005c6e1810f091619946e484ab0de639fc3518bc09b9325dc00a80170026007c43a861516fd370ea3b8dc30f5a25dc1c684d317d647841d985d30fb231ec37984aa97d708fc1c6831f02122fac6fd8e0c9b8721d44bb8fe323c2379ca3b4db98b0a1a7c4774c07969210140b3920d00d20604432851128123a949f64349904a1efc4c48c55184e323c0098015002e007c85e84ad0fce3a7c2d483f1019a412c0fd83491886301c1b64db1904a004c00a8017125223a4019801f217a344c4058f4f087a1efc41289891322321462a89411d764a4c3f38a5b268536967af8ade922324441404d9995fe18a45944d89883630026c2c4f50ed21c2a6bdc58f097616f490886da97471f145d1867e9a2f0e8c68b496b8ba60ecc3ec8cb715e21bcc55284d318f62c7247aca59008229c246ccc55184e15f434187e30b460af40bc85251ae220ec02c886f11ee25ac6bd8d8501be0d0446c88f511dd361600480ab246935ee613857d0b46149447684ad093e1cfc46c80df015602a447787030be1236661385a30a4a42bc46c8b609adb002405485f122a6153427d4d698cae201a6afc6f31f75356e6ad8cdc9abb14e43264d4ba2f638a2690c72f1e39344614483ca985730ac4914cffa5162b82671cf9f1651334e56f8ccb8c322b52662c61300824b444bc4cb18d262b6a64acaf508aa168a62cc331241210443f98cb928f206148a14c538af62bd2461c8c318a30104601406380c62b6a251ca7b09462b6261dc43107ce30c63628abc98533dfc5944c238cca203a610cb0316121cc45824c1195de12b458d4c038af63c0a5edc6c51f612ebe1d38ad6971b460c6d883e896b3267c4988f7313aa293430c85830bda17ac5a5c7e30fce146c0b892b2968b0cdc7394b43aa1a01b259cc5d30b22300a527d18b1615284e7968b0a940f3d7c57049c399de3cb24a7c4cd09a22d0208dc31f128a253c5a98847118a383412e811b069d262e30d900292ff48bc57d49799bea2c24589861515f9251e1c8831f240d23d6883869f0e7d23668b883230e7e22f635088ee913f2b3c5628aa71e0229e2449c1bb0ce9221e57d922f1bb912663d987b5093119e63488dd48ceb19d40208678902714f432447518082017a358c57b0b4a37d430a8b088cf74b9498c806c8ce3323c33f82030e9e31543498ec31b6a2df419f83ff11de214c81f86348cdf02ac0bc8b5a8c030e9c7d4414181ea0eb42e992a70281175618d82ed05e20f9a2dfc545011e0bcc7e387968a8b3d5c2df44f98afa2c2a228cf8119fe55ca215cacb02062ada209c6a30e9a1b6c113821f251a0c46297806c85eb066c0cc838285c72bfc45e8b1c85af2b6453d832709450abe0a8954c8557088c5e140c38e6e1ce442940c1802e004c00a897880c71a4c56c40418182043c03180c300820aac27c82e28557030c215866f0ce23484521406381820104061808f01160b5c0318783055e529415583111b56180422480610ca21eac3d789bb053e0c9c2ea8545105215ec6188a6d146a0bd455c841307160e943e28de31515104e061847708e2038c20b954685eb15ec1c88d291312261c6478c27192e33bc95691f51f92130c13a8b64855f030c209842a81870304087804108a2529406082f509f2030c0cf8061053e0c9c157867b0a8a20a4590869918a6261c3a889bb0d621bac55147518bfa2bba33dc29f064e2bd45878b8d131219ec4dd86b10dd62a6a33dc5fd15cd0abe14f82af0a8a20a42bd8b2115721a6459c456f839a40ea157caf5161e2ac45c682ae818713e402094a5088e207440f87ad0f5e1df406181611eee43aa061c0c3225513e6020866f0ce2417217ac04108a2529406084490efe0c443ca881b0ca21ebc17a84f900c20a7c2b78545105215ec59086990c6f2edca9e456f95ea2c3c5c6892314ad0bd617a804108a25294224877f10361ebc3ca865105ae03043fe856f00c23ccc33d8545105229b44fa8637157119ee57a89e514ba2ac431bc42d1a5115be16b94a50c6e15142bd856f0cf62c7c55b8aed0d32490a33dc6f510523ed433d456f86223cfc3cc92cb0ade330c6cb81cf1e1119eea0f87c48c6f0f0457a8b1113ca289452e8b0f1562))))) (q (q (q (ReplayFast.packedGroup 6 0x4c49488e91456161c2c283c30cda17040d943c384ee12ac0098015002e16142c390eb2606208c01e94770f7e261c60e8a2b131e2e5c3d1892911d2202c4bb84d31df21bb40d28c6284ef12ac875804109160f0c3e289890b0609da1e1c03d28ee12ac1ca90ea84ef12ac875803d28ee09dc4c786ea84ef005c00a8013095643ac13b89430d220f0c6cd88ef191e1ff401e947711d200cc6368b97086619fc6068691072a08fc6a9832b0652408c657855308fa15743ba4433802e0054009827712861a44020848b0786366c4778c8f007a51dc8138c55184e24a4474803303f607fc219801f1486005c0098015064e24cc18f8c43063a0104714840523d510ce30f83c90a96168c25386b70cde1faa1e1cc97191e005c00a801304ee250c25590eb007a51dc1e18c4307360c7c1048e3906961cbc1f887f28787005c00a80130476290a13bc017002a004c1e18983086609dc1a4c411180109de00a8017002609dc00f8041091615f401e84ab21d60d2443a86151d3e126c1e189830f7e2624621831f12f603043a586a30a9a1b6c288806b045115363a586a321e110ce020848b002e004c00a89330786260c1a484ab21d609dc00f87bf131215f41938a4311de1a3c34c8d2f01821d2c5fd841d25190f0e1a484ab21d600f4a3b8015002e004c13b801f0f7e261c5a9898911da31546138041091615f449488e90066187c1e486830fc63a7c0bc82bd0a4a2d8c2198933072a08fc7d883c3266e17c42a685ec88670d2400a8017002609dc00f8041091612ac87587bf131231543418c27079205e430f87e3057a23a4494857d1d3e149442b89691ae221ec42988ed0d5e00cc1e085e108fe35544bd873e84ef0d2413b80170026005449984ab21d61efc020848b007a51dc49488e900660e544c38b53047e3ec42198435064e33bc5f7938b143509de497827691ff261c5a9823f072a263c5cb86e90f4a0e141c081a50d361bbc88b8cef18da23fc084810b1a022d848978fb6925f1a8c020803d002e005400987430eee26743938b570e4a1b6c288852b04524c9c2238c0684ef0d2425590eb0f7e2624020848b01821a64521844724c209da45cc58311dd0d2601e9477095643ac1ca823f0f8a263c5cb83490f4a4b9c3764349925e310c020848b095643ac01e947714860e541a485830f8a262445c897b01821d0c3bb899c925f010424584ab21d600f4a3b8013002a005c1ca87c5130e33bc5f78583047e2d4c4c78b97131224a44748033063e38341c088ef034a432c42f8f5111fe25da1a4c4ab21d6005400b8013003e0d247bb48b9807a51dc11f84ab21d61f144c38b531312010400b801312f623bc1c080c10d1e10c43a187770db61c9c6038a4686930104245857d007a51dc25590eb1486005c00a8013125223a4019823b188621d41cd831f0f8a18544c48c27192e1d5485792f50fe60fc42058c391266145489f433b840640fc47743138d22374a13bc017002a004c62192152256059c033840f1e3d00f601e8a4280bf12ac87594310f7d00f643a89392606196c00b8015002609dc01e89331dd2250c19e9215080a0c4c43a84ab21d624e498188270476366c3df8987183a0e8c4058db108623ea40e88864807b12ac875887512724c0c4138013002e005413b87bf130e30741d1803d117210dc625892f00be304a189c875095643ac49c9303104e004c00b80150f7e261c60e8313126610dc68c431384ee25dc0098017002a08ec6cd8939260621d425590eb1dd2565c1a4894284ef12ac8758c430722310c13b831310ea24e498184ab21d6209c78d431390ea12ac87589392606209c3e1898716a60c7c7a88017002600544c58989125e397464b8c85125200f4474803311720c4c40283191a4e017c6cd877104f6255c0fd834b07fa44844bb4313895643ac5aa87c284ef310c43a84ab21d624e498188270f860c7c0098015002e262464b803d1c0222e48f08313075e0fc41a5834d03f6033413b846d026d0c4e00a801700260c4c4c18c430026005400b898b1bf50c4e43a84ab21d624e498188270f86261c60e8f5b12724c0c43a84ab21d6209c3e18987183a005c00a80130626342c4994313867647841d78017002a004c01e88b907ce38dc1538313058609da71bc015002e004c19d91e1075e310c4c5892f12724c0c255803d07ce510c14d85150a0e38dc351805f04f938de14d8875095643ac00b8015002638dc33a92de9c6f0c7c41387c3130e30745a990b3131231547aa8991128224a44748033003e42f418387e70e5e0ff43928c9d0eca3a9a19dc013002a005c621898b125e21d425590eb12724c0c41387c3130e2d4c60e898918aa24a447480330f660c7419d934b1a3242cc21e86750cb6263408c87650ede007c42080c09a3312ac87588271955262e43a84ab21d624e498188270f86261c5a98c1d002e005400980330cae312c403843105d20c7c8598f731266262c8f083af1c6e260c2058d189c6f195c4c88941130e30744c48c550c323d54719ca5b1c5729cc344498b863e12ac87588270f86261c60e8b532166312c32b880705d226444a08989184e005400b8013125223a401989e31316007c4bb8669203e255c6b88c5f1b3618641fe83529c4f18542be8c2e927312ac8758017002a004c49c87c50f7e0e447134e29802e) (ReplayFast.packedGroup 6 0x1cbc23c84531a320fb412687af06621f4c7688abb23f22c9c13c8be5154902463bb87451d821d0c38a877b0ef200543a387ed035e06f40da87890f0e1c5c3b2872f086202442298d1907da09343da87af06621844768811b0fa647e44048d03135a184c642819312f23eb407893d682371ebc08d87d102620edc2e981350c8e064a098c3b512e9046e8fc83b90776340c13d86130262064a048c1af037a06d43c487650e5e10c42228479071624bc799811b0122267c4cc88cb183a23544078bbb13361a4444785790c2239b41d88ab70bce2c1a736cb83151e2a642f3c5e7277d266e1c58b1917060ec454e40918e5e024455993c11ae902461c587650e5e266c04883b1156e4e0c6ba40918eca1cbc048872f151e35d4527c8251535024634880912b120fdc75b40918122256a08dc38b158e2a9c4cd8acb07620ecc7368a9114f238e411f811a9337208c4cd492f8f1206bc23c87650e5e10c41d3892f2706340a497c1af036a184c0c993c901ea25e23f6c7890f0e1d943979211279206341f88431149e3ac475a87ed2596117479987d9125e174c3e98fb3122252743d682350b7a3afc24d8e8b0fd61864586924f15cd3a2e4cf8999119630744079112925f25e449787eb22b2267c4cc89191d7e15f444685a31d16209422a4ebf960220945854eb5881e10642294eb196522c245898b1b0cae203c34889ab0b0623bc193831f159a103c55c4a4f87e210c49da8a4f25ca332c3f28b2916122c945898ab90cae0e446eb4a4fa76a0fc42188453081e293c3f28ccb933e26646428c1d10123ee2527d3b516522c245928b130cae2cb46eb492fa5162c7455d8b0b15fe1a4418f892e8fdb4e442188ad715be332c94587ed163a2aec4cf8691063e293a753c7b10e4e15843954ea58e4e1cb429885109d1f17242e68653145d3a2e3488b1c9d1314e42dd4e7f81e206442dc413d8ba60eb4079813c9cf33fdc57f4e518c2a2c2a71dc8ed183a274a700c3ed07ce06d422c4c459c76043c3098647020a31147008e511ce72aa46b78a7a9ca338ec08786130c8e04146228e0118061be464987b915a22aa456a8ae122ba0c7c5bf892312f62b641e18ada9c7731145694e37991e309c92d4e018ca23804714c7b91032207417f844f174a0052700cc4515c2043c6228ad50cae2b5a622c10f0c8e0ec42058f270a7a19240c58c449bf7463c5554db1904a195c7274d9b8c7a043a367c3e90d9e061403640eb81d602126bfd2cb07d1355618f8d7e8d63320c48c8c0314ae1ac4a9d41d1979e2bda071c0e303a134661519122995b1dcc21c8808934b18644d28f1c98c71a6c8144013889611240094c438dae1b5411384bd00d9304e2808014980f0b441154bf78f6a475a5ccc65715e92d5658e8b0d0cae2c0a5a1d1f713d1292e3d78364948711141f3499d888a005233dc67b031633522c9c5950b260212043ca8d15fe0e5c0849144810b0214043422187463ea49728b428113013411040878112021c00a498b8fc62ca24c1c2e326d914ae295872492ef05543074969a596111423a49118df2174c026891104fd250e618831f0f7a3ecc56c8ad3016e430c50a8a4d0d2236ba49cc6571e9e14ec8ff4933983a2d4c7b985c31ff924be2be8e969253276c5fb89ea924303341e48ad291d33ae45cc803291c3080c0038fa1069605e486b470395c2010456a46eb8c321e8c62a88ed013a1ade38185ea8be34aa4934455d806e00e4706453b900e0ba440544e3875e316a219c6f71e750f0e351874b04ef1fc436a8539195909b65ea881b0ace20720b4c08d02d2292a11dc4ad14f906ce198841107da40b4033806b058e192475941a78b6e16e429d864a820b10443fa81a7020a18ec08741a788221fcc3fa853d06920cc400c81a71df601b449080bb2531069e033818f20c1041620887f30fea14f41a4833120fe0b1c778806d09c6063c0f5906080bf0e9c1d58a930716017c2088c0118b1017e478892b11a229ec0848abd064e39a201ec34f069605e415e88e0803f09b42d14017808a15ca00aca43002700f400a80170026007c4c1805f126603062058f66807b005c0098015095643ac01e9477003e260c11d8c4307361f144c78b9704ee4c0c75c80c080bf12ac875803d0026005c00a801f130608ec621827726064bac43a4033872a40f200fc015002e004c25590eb007a51dc13b930310461efc4c38b53183a263c5cb892911d2007c02f880b0ee60e5411f949b070e0f0c3d2832b06524c340d38d00803f09dc98184ab21d600f4a3b88230f7e261c60e8033100e1dcc00a80170026041400f892911d20e548a2837b085900ce00a8017002612ac875803d28ee09dc98188230f7e24a44748033100a23fa082c4ab21d600f4a3b82772606208c3df898716a630744c78b97002e0054009892911d200cc1ca823f0aa206cc3d2831f064e0cac1948d53188624cc3b9959723c210cc41a885f087e04141c34433836612ac875803d28ee08fc13b930310461efc4c78b970f4a1bb42668976836712ac875803d28ee09dc98188230f7e261c60e839503662d4c4c48017002a004c49488e9006623bca4d843d0865154666487710aa21bba219d0b3219628ac42f43c38f4e1e8c6a98805293506ce3d184ab21d600f4a3b82772606208c3df8987183a263c5cb8017002a)) (q (ReplayFast.packedGroup 6 0x1f4c1c58c9300be4b44904816919721fd472d841f0eb61d14134804104ee0f1c17c857908c60b5c2188a7b103a19446fb4463954e2b1c5628ac3157e194c84e42f98b7a46ec6c08ec884ef1ff44618f3304d20f1c45788b103a210c453d881d0ca235ca0e8c2d71579017e0b4875d1de20be43c4805f0f72206c40c8cf90fa6118c178867506363114136405f85f205a465c818f0eba3bc45b682690e8a484402f8c45063207443218c9311e107466228c311806184c13487af04ee0f1c799888f135a11a4135405f84d205a43a2875d16da3ecc77882f91972063c0c5818524221cbc0e886430f5e017a0e8c6130baa0f1c7d98c030e02074455d4701878e300c47789532436074647789232042222c5c5870127ca0742380c88b1716511c2568e391529175618e8f330baa365c1f483ed08c6111415387d90032045438044a3a1562aca1ddcaad1f5e0eea17cc1690eba3bc45b6826905f2190c4ba8c93188a3d7c25188f192862aa2251c1690e8a1d74778826912ea311417c86430fa63ccc7af8c9307161ff446183c711de248c4788651200210c42514cf9903606f440c4b79802a19d43bf8bb492eb0be44ba86430fa21f4c0b4875d1de21d1439785d7076609a477886131c2a2db418f8b7919f20eee57b83bb152d33e63fe88c3078e184c67c94471dba3f5a67cc3c71fc12de6778843110361d94771497582d21d1413483c705f2190c3e9875d1de22db4309872f22ee0ecc7d989751c2a2b4c18f8b7927e930ee1e38ff927ea511c2568838985f42941e388ef135607cc1ac8b55101d07ce4458b8b0d7607cc9f24bc7957e35045604b89959e0c8455d4a27837a206a0f9c1f3156a2abc5e38aaa83e7289c54f8a750d2607ca513c209185e2a045438bc714f925d658e8aff21422c8a321c7d102d21d747788b3a89f313e457f42f982d232e40c7875d1de22db490887af0f723ecc02f8a270f3e1d940b4875d1de22db413487450f7232e40c5818524221d6c3978b8918060f1c3dc87af0c861e1417f82f91b2e11d461d8f3312ea557a5c4cc031f6609a41e38613188a3ccc44788af04d626b4458880f086e4ad2513c1690eba3bc45b68c0304d21d143dc8fb3078e1ebc65c818f0316061490886130eb61cbc2bb808f00be190c622826b1e66443c154888f08ea30ec4d684688c87300c1e387b90c8611e49d592171e66289caaf464398061ee47d983c70bb2190c1d993ab242e3ccc513cc3112eb3fd423446438f7217641c587af076e2e2423a8431221e0fb41418767101e289c84c405f92ea017c1b344698f723ecca0c42f3886e50ca13bc3ab06cd05a613b87b90f5e34143f887f30322184c1348cf900d62eb4709863f0c8614d4601879705e611a45f081051b2a0eac3ec826b02d245940eb808d025e1e14856836884d72b3c58e8aff064e3a120b4c7b90f5e1eb408287f10c7e3ecc5f08c310eca203c4d68c8312320eac0828be10fe2190c31f8c031f662eb43f981910c26172c2e4810109923fc40b480cd1bba2b4a0b4c2f306d242b410b826b0f0a021409b816888d31e5c3b28c030f723ecc30982691db63c9c234831908da1f647768ed5963a2bfc3488ed49ddb3bb45598a9d158e0e3411f8437284a3ec2776cf330d2222bc4778c35116226ac4078faf0b4a03342e581010e031c042eb4edb83223654622842499f31fc43f9819119f109de3f887f3032209da682c7f10fe606443d5827784ee33e6682806c84ef1f4c0c8806b1c26190c29a84691b2a31146ef842484d31bcc3aa8cf904ee1eac3e987f10fe60644165846900da14e429a8ed304d2365213bc7550de609da67cc7550de61fc470986808a8b151467c86d69db31ee48e84ecd9f4a3ed454d882915262a8c20d87f31b12499c65c4ecb953e1cc454e4ec589761b6a367c53d24221b3a75ac765251508ee11d8a7e93370ccc4cd4eb18752491a409c7f510261fca754cfcf0cb6010455d4e8b837a19d2736c41b19721d743c88ea91eb934963f8900f0fe533e62df82c906351d2e19983350109104e1a4874b240a2fec0068191082503a607480849997159c33a4c178f5615125cdc7ab0f5e1b7a4cdc331066a4a34248808492eb0eb4974492f8d461d0c806454d975a14e42a647eda0f6365c0fa833986720212116c22d115d1c563518cbd19b6405419c84bb0109179e3bc877b0029129658a8c011a4a102c5678c390ebe2c2c329857d15e212943d587f1175a14e4269953d0db61a648568b22894b2bc4600840b159e106c55d83211a4a2c2c32986150afa30f47968923184e23b44bd85a30bd62c8c24d84ef0a99114e58e8aa507770e341dd43b9906212945b140918e861d1c76087450e5e1d943bd87170ef21e1c3c487150eee00540da81af0fda024458d83b915be2ae458d81af086211e41c583bb1546114c1d88b2488a710c458d8ab907160eec55183af063e311c1c08233182e2f3c0fd897487770c7c71c8cf917050ee63488b290236114c5668cd51546354c5cb8479074e23340198b2482370cc41f640918eee1d1476087430e2a1dec3bc80150e8e1fb40d781b50f121e1c38b87650e5e10c40488b1d0d22046c1c583b908a62b3c19383bb19aa2e6c55243bb959e114c58e843115763b3455283b1276a332c6ba43b98ef61ddc3bc8015088a2b8208dcb1d0d22) (q (ReplayFast.packedGroup 6 0x4b120e9c321115d017e269919d1ab100860f682d715aa07b4010805f0df209a402781d3005e09ac3298ad6804307b40108ad283db008416b805f0df209a462f8af715c62bcc54b869109a636cc4ac88b11e5a2bd20e9c1d3259e074c082802100be1be41348af715c62a5c53f8ac10d2245d20e9c02104fa017c37c81d303da4b0c5718a9714fe2ab49f286030d220e64022831f176107b679981d3004209f402f86f90d2207b45718a9714fe2ab49f28603073201145d841ed80be074c3488f330df2317c8d941d380be1be41348ab3153a2ba45f58a8483a30d649d840218776074c02f82b504fa0b5c0f681d107663ecc0f98f270fe23ccc3098021226a2aaa0e8c1ed07760ad413e81d11e660c7c0518f271556184c82341d184d2017c37c827d077607b434881d30b32429416b81d1056a23bc11d89530c2618547fd83da83db0eec0e982d704d22d540f6423b84d2017c13e83bb03a61be42cc90a505ae07444579447186a115411d865703d90eee02f82b50df209a4251423b8b3212b411d8ae513c62aaa0f9c75b0f2230e45a8847883a70ad402f86f904d207cc1d98483056a2dc43dc859b03a600542cc8ba50b82194413e8f3311de248c0108dfa83e7017c37c82b516e20b5c3dc859b03a600543be881b0b320eec5d2855f09be1704328855b04fa175c3ea8c99071611749cf8f3303da1fd4397861303e5074e02f86f9056a2dc43dc859904fa0b5c1348cf908961e1c3c68777103a17045f087f10ca206c4799861303da11dca23838b076607440e9823a856b0ad43dc805f0df209a420f8c5904d6194440e8ba5089e2de220fcad1056a107c2ae45c185ae09a434783c71fba1d143bb90190e49157613e826904d63ccc3288bb519fa1d941e38c4c883f2b4415a87b90b3209f41348cc504da2de467c876515b212b42d1891517ae099a15acad105ae2b5415a841f020a2b8455e83270d2219949fd441f84d22b6215ac05f0df209a43ed8ad9142a29345498aa9095a08fc1c6841f17b60ad213ec2d704fa300a251c3a70907106c73687f288db2e645794463960615f457b445394fe15f454043bb80d6019c3248ba884fb15e416b805f0df2013c1348c5f04fa174c017858304d62c0c54c8aaf0b820e3463d427d80be1be416b80c98f4e1e8c2c18ae51532245c540402184d6317c135831f04fa017c251848303da0b5c37c826908c600843098ffb01920eea010c26900be0b5c0f6831f04fa09ac251846309061be4236802108a63fec2ae446388c6473c5784463886e118a2eacfaf15fd11b618f846d1fda2a5a236c31f21f60eee18f89231fda11a2010c26900be1be416b81ed063e09f413584a30c2617e42418bc70baa349429a8ed5077610dc010838d105e2a52010cf6707e20c7c02f86f9009e0e0c01090970202033475683b3026e11b40e685e70f3917e63978745178e1756aaf84370abb30ec1dd44a385ae017c37c826901463c9c3f786130e5e1d143c884311eca0e2c1d98c2e890707b4135805f0df223244678c8f1162120c793872f1c7211a2241c1ed00be23246478ce7119e22c44668d0f192e309c18f826b0df209a40648ffb1ece54ec52b861307e24c7495a8469215e17e497a8fc90b4640141c68483218109f618f826b05ae09a43dc8c5f16e2300c13e88c901921d143bb8cfd1ece206c67c86750abe107493944699ab22a5213ec2d704d6317c601805f0df22dc42cd87b9063e07b413487bd08d210c422580150efa2e942ad855f247e137c1e388ef0946248c1c6953b04fa2a62251cc03063e15741c1837109462cba26fc74524e5128e18f83c711de226c4c28dae88d30b5c62f8c0300be1be43dc8269103a206c2b386750f0e1e343bb81b10fe20f1c23b8613111a0e2c1d9891510d635946f541ed84d60b5c02f86f904d22acc86d8a9d15d208fc1c68469163a1ee462f8c0315ee134c8c78de112561d940f6446984d2017c37c8a9d071a08fc2348381086210dc4d38ac688d309a458682d716062ba446788b11e59107e4668b9718da23246478691152608fc6d98209071a097426f8c0c84d72b441348ad900be1be416b826b09a61a446d98a99151e0be62c1909c84d709ac4ac88b11ab10b5e6ce810e84d7160c56a41d384fa074c55884a304d62aaa13eca9f15362a54349826b8c2a44ca0e9cd430412389c57341d196062b9454c8aaf1502350c5794169811a022c3c2405f80be1fd496881690e8a09a40e88cb9083e48243978ad91e6632c416b810f1805074613587d303a205a465c805f0fea107c1f892d124121d141348d9d07162a4c5548ad904122b5456d8abd0b061a4c0e988bb1b8909de54f93a5152909ae0e881691972017c3fa8e5b083e4b4490487450e5e09a43d687b9186209ac6ce85bd15c2126c9ac846884d73ccc1e3810f180623bc445895317162b447e086bb0bfa4f920e8c1690e8a017c90481d10f724b4479982690eba1fd472d8277078e043c60188af1162223c4d68cb9083e30c47d984692a76295c728826a84ef1eb42dc85bd0f9a174c02691bb003a09f20e8c16900be1fd472d92d124121d6c13481d10af20be4649826900be48240b48cb90fea107c9688277021e23c2065c0cb010907460b48cb900be1fd420f920904ee1d143e9838b192609a461881d085af2b4c8128ad084ef) (ReplayFast.packedGroup 6 0x7f664887db021e30842be87df078e0c7c63581fc9b0b05845a44d439ac63d3c6a14d6d95921cc45634d638e761cdc58b4d438a760cd2678c8231e35307e3e18c1f2369272e2ae810e88c71e647ab878484ab0ecc79d41e39c3a342a055c7bd0156078c65b8ad883c71f6c901846307662b62055c3c7162e1cdc39c8a6114521f6c2e98d2523f6324408782571ac615ec2698c2104aa350c6788923124e02ac61388ed172e272c2f5868b0dfe078c37844638fb6480c6b6810f08c60f1c765823f1fae017c12b4d6d8bf21ee41ac87db1852174c692898d135a385c6b68cb72b2535b61e38fc09acb08d40304d638cb63f5c0208c28917b0ca445e4d4d8a6a15da143c2871b1534966928b0c866b0cd458b873d1c890cd639c87311c5909461288ecb066a0e549014d3f937620a4692c731161d2e4e398873d14ca2f1a249c66d24d90cd669f8251092634941c58257078e04f4648810f1842187c0878d43064e01842028b93184e0cd26a1cc03288e22bc25688b104a934fe1288ecb071a34b2648caf90e622bda12bcaeb0e622ba212acfd7204109465518251071a2ae2128caa31a4a0e54901813d15fa2bbc2698b1b1822095c408825104aa32446e8425792a625646478bfd181a095c2744d339226248a62ccc59161d34b66998ab29a4b349455183931515349676583931a232a1c3988a849a1b0c9c1ca916a9a0f195c419425399921dc41294d05895a1e8c38c8d610412082c1019043109635c429385210b5213b406d804691e70ff447987e499f31efc62b926299cf0e4418f90b298f71dc46074a118cee021247dc5d3177901860308abc913f452c47d40619422226456280610bae284456280610de632dc3ec8ec7074e527244ccc7b154e2844379889f152208fc55f813d09a629e48cd8393008a4a3c55e889911f22fcc12e84e90f563d0a63dca110de6227c5488abd1fee31ea44fc89f07622af244fca11157e1bdc78387d90f722e6c2e9804d09a6227c55e8cc5846630fa65fc6a5010932a630c8cb094232af46548f3d142132a66548ac49963194c7258f2c995328445638a91157e010456185830ca6324e11f8b5a91f7134c2c188fb124617345f781070ae528465678021159a28444128ac498f729e45f58abe988b1eb43b04a11958a2afc567865b158e1a444e88a4909a6240478c8acf00422b3456386911ab61dcc3b2865b1202134c62289d11492284449f89ad1d7640747c08f4f0aba2cfc5488b631b6633a48134c45821e31ec6228ac098f72b1c0878ac315820084566861f157e12b42be8d410b461cc448a8ac919de33f432892b498b3194c5bf4c4595862b1c5678abf0cca2dfc30f8021159901861d987bd00421bcc5668fbb1e761f4c55f85d3159e01847d987ab15822094686918e9877174c3eb4c2f8dee1b5a371c7a50dc60e125ccc203173245c22b8c74b06d512ce2598f290ae101e62be85ed0bd635b40a7807909f516b62d6821f01d92f6e31980d91a990ce63e1898918aa18c419c85250fc52f1e1759426976319840ce868891b3309c46c83c897530c9406a834e97331e8c3d382628773427c35d86b904060ee246dcd7511b64e825b8c327106a20c442f93371a212db607687b696b71a4402f468b804a1a2a5acc65b16b10d863fe836096ab1e94865466f804a19ba496c65b125908c63bd82308be316342f84b398d3236122c8c15d22ad163e2c99452835b16340d641679cde0cda076c58f02cd0216076808482af055c042415d82ba0212073c0e701090396072808482c7058c04240bf817e02120b3c591010902ee05d8084814b0294042401b8036059a088c01b0221006600c8166822b006408a4b2f8cce04348384a339612194c58949fb866e336a4d3c7b91b56206440e8781089612aa062c0c5022104e607885d3027126162e58d592651260653d8393152525d653d8a9319522b424a1ca331ed60212484cd99162923c63148d62919b5354a54415982b20212435c57b1a0e1f0a41fc57b18ed1fd62da898125510ce62bd8e9d0f850cde19b83388233261c08c8c1d0a751fbe1ca898f130e23fc5cb8b5319de4a3c6d9810d0f461e948658e311ea2217a1bec17702fa1a2219ac7a509a615f4491895306fa1732197c4d30b060cba0d6c0f10c7a16e209ec0f3075a174c02781411cae04f40d687ef022a00bc19a84bd234a24241b447ef827a0eb42e98e57035a2ce408a478d8c3236c23c1c62d0fc51d8618f8691071a40ca380c23f113623244a989ab04b242cca14855111691a2e2f685eb02de11fc5ad46718fea191477d46498cb6209448a8c271232307463b893d1d763bdc29d8e2a8c870c7c10490948bfb111c23945f98ba61f522e0ccbf0695166e30a84ad1a7d0d5607983548b2b426c58a455d8df20ec465b83191222023c69644578756163449b85d301e648cc3d7940b08ae0da227ac9e514ba2894aa98ab10ce2254a273c38f1505137e768822f00d61a020afc58d02be1844a16930e89470104570415f8b2a006c046815e890711e423881af210111de345883f1ae5107e1f68d97054d0eee9638ef10ec2482a17dc2fb04950b5e4a28c0c856b2a6c4fd8b0c84fb10dc27341f383e62c3a135c7810f0600520f9c1f315f109a63be8012816f02dc554423b8cae38ba0f9ca87160a278c55a41ed89ea)))) (q (q (ReplayFast.packedGroup 6 0x2ca40878b271052366457f8c2718aa1f9c275834186824722275c041021e2c9c57f8b29164620a46cc8c550fc61ce44fc85df11ea309c8578a391186309c2d188ef0a4a13aa6d8cc5524c535ee3518d7b0c1936be85886750c1136ae35280e48ce336ac96086709b5749943f845e19076214c440883508fe17826cecce30fce2ca24bbc593032206344bb850f019534b66968ace9b2b007435585609b1b0b3c0c6806c9af70864111806d02b21b1a14ac77b0e4e0a549a04d6d948e023c8d74d63866e1eda4b5c0cd09364c9228bc2c90d01017e552805f05bf2a3465f8af085b30b6439d873d0a2d017e552805f027a2aec1c68ae10ba60ecc16f896a9a873fdc5704909897627ea02fcaf1154a2bfc46180211212284c379810f047e134c7d9805f18561a6424d830b1645284e0108b2915e2284c58a4d339a662c52509c983122a33bc0878a129a7f00849c84d3380422ca457f8a7113f228e40878b0b1e5a07f44914d2d90922aea692c76112a534463798cb49a13039c2dc4cbf8b561e8c64dc7a7122d16ae08484d3047e36448cf892b0f4a16aa489c91312a53246162872898f706d400c4c718662250c1518b691a3131ae1c693a12a4e2e0a2b0c7270e5615842884c2b985643e21aacb0115620d545414c67810a0d9a294c3b31875127624e852898b30e9c79d4b8f922a33bc4f543558b060e3c18f924882830eb42e9814106a92cb607480ca8b5b16b46cb860b0c1e157c00a45ad82c22e3a211c3fd223a45e2008c42315ba1a9c35287b10f5616ec073801088471ef459687b30f62108c6228c590b7616e41c586cb0b5a0daa596c6a315b61a3c5548b2d063e2b4426987c5131e2e5c5338ae100822fa456a4c598ae2089c63885bb06ce12ec3a5457186d215c41b647038ca6196c3814c218b06474a3afc0e1000e46a20a3c58d28aa051c28387470c72183c17781628c8b528c75745ad95ba2b7c1f8861329460d4a2b8c7b31af61d2a211c42308433bc42108644884716b43af8c6701ea108c2de86d3097615c23afcc210ebe311436d83630ff131163538cbe984316b42de875f897a519a322c6451de2319c113875f06d61ecc762874a8ebf3bc4113864518ce16d436d8d8d197d0c0e30c830281ff01ac3af80fe972706341f54b4d858e0faa59ac31f065d28ae312885283a71a4406481d3111622344588b97117627fc54a8a0f15dd27fe2698d911f99227e5558a77122e2a3a2e3c38d072629da2b6cb17015620ba1bec23f0b8e1bc21acc825133e26b47a7876e866b0f1c1ac8ae9163a356c58642e7808a254c44f42578ece356a083c5830cce041c2e541fd8c3e2362093c6ed05ce1b9a055d59304ae1f6c09392030ada02ac26985d3009a34440fe8d2d06fa2fac79b8cc51d9502ae3ed8127240615b465b8ecb04ae07f469683c709a62fac6d98d1112a63f8c62280aa83fb095c3ed812724060e9c1be81fd1ac627fc4938c83172e26b459a8f3b18523bdc515853b1a4a3aec19a4b358fb6049c90184d3078e1be4376823f1d95298e7fb86f9027927fe3ed8127240615b41be872f1ab227fc2c18d1118423fdc2e980c7166927fe269837d1f4d15b612b89ff19221f6c09392030ada0e9c0878c210afa187c1be81fd078e34cc97c49ff8fb6049c9018c91021e308430f837d16fd15b63ed8127240634b4648810f184215f41be83c7063e3954269825686fb0df469244d1863e082438088ef0af21d821bec7db06fa196c614437d9a4a1f6c0208653184109463ed80411842049c90182dd0156324412b87310c3e3162093c1fd078e34246b187db1a4a1efc4ff825106fa15540938d1103fa1f6c69282570f7e261c60e898f172e262462a8c271ac630a41ac8e630cc20cd43178f55224a1f9c6968d6d02f2565c83e8c9086fb0f1c0fe8257169a1efa128c56d03fa1f6c12b87bf131e2e5c1e38c2918f607f43ed8d2504ae1efc6428ebb18520df41e3898f172e501c4c38c1d131234245c981fd1a4a1efc4c38c1d1e9d049e0fe87db1a4a095c3df898f172e26444a08987183a3214635873109a215b461481271d76350a093c1fd0fb6349412b87bf131e2e5c4c38c1d18d615b4614899112821cc426883c7280e322c4c48c550f7a342439786570cc230845c987510c5e07143f3868d02f215ac09387650f360c6476582511a39049e37384e1072e049a2b6cd631a120f1c0fe8d250fb6298a268cd25078e1f6c63d84d10ada30a437380410aaa3e0c3424c6b8fb607f4692825706fa30a46b18d09078e298e3df89ff808202c4610437d962e1ce453087bf130e30744c78b971312257462a83c71a12358c63d9395108a299c71789f31d2a0b94266916f14c644944ff419986f223ba058c6530c3226244c3899118aa33bc4a087e7057a23b42c185cb06fa1a2424288ef0bda06640588d71078a4c52460c1fb1de507f63ed81fd1a7e480a44cc7c5131e31b418247dd863e08241a588c111762e5c5a98d5310022e0a0fec7dd1a2234940fe87db104a30a40208c210f720f1c6358d2d074e160c3298df711321014198844719360d9a635c7db104a30a43dc8f5f1d96095c3ee8beb1a211f760fe87db05ba30a44128d2483fb0f1c3ed8c91021e30842be81fd0156095c2568d250fba248c79641fd9a2207f469687db1a4a209461485d71e8d) (ReplayFast.packedGroup 6 0x176462a87eb0e5e1acc3798f3b0dae0e2c8b046b386421a3c45c45d998aa1f6c02f86f719c636743f593910e5e171e18c8c171ebd139e0928d1084630cf42e390e0824b176464b83f704622b5c0928b0d032e37141c68a9b0df23fdc273419783f608243278a9a824b08c456b89e5144a176446b8c9707ee1bcc7fb8ae715063bf421b8109071e4e845f18bdf090e459c0ee88cf03f6322c458864f13d6132c54d8835008a21fc0cb81248463176413f88d718aa0fdc3ed8321104a3d546ba87e70e5e149c30982310d5e1acc0fd802705763b4c4978857112e31f4127864f041e334c0ee910b265d1ace11886f318aa0fdc41287e70c2635d43978c150bb21ff464b83211b8a0d4406686b315aa3ecc7fb8a2f0fea2a02359c33d0b1a371c2dc84bd0ba602dc3798681063231f2118cc5507ee20943f38d750a4e3d5413f88d7064202ac37e823113d247cc260c437216908c662a88251aea02ac37e83f70fce149c7aa8c150bb209fc8b9823113c22b5442b883b115a21bc26081fb0412193c54c44c18b32235c64b83f7064237141a8838f0ebd08c662a88251aea02ac1fb87e70c261cbc2ec8c9706420f042c682ef0d660d4406685bd018e130488a8231299a01a40358daf245242c42b3926f054a17ea359cc55104a35d41fb87e70c2617642c691730dfa149c7aa8c1504fe235c190802704061acc42b883b115a2204aa681430c16194421b8fc3274202d43eb47f5871e31ca3ebd1490bb701dc0a845d9821e1ff462a85db0fb625e42ec45db8bb61f5c13e8af48faf31541fb857d0d062094802868f0afa187c5868c5507ee1fac3978c270de63a4c36a45db86421a4460188ee8bb33afc42444a38fae16e41c58f2a84ff293413f8a55094629a404a8097192e0c842ec8bdf03f6193c520820914c21bcc7fb8a3d0bb604246d4956a8c9f32dc37c83b10632174c95f45db83f601cc038806f00aa01440298a7111ea1ee47af8a5114820824530892f065e39122ecc5d914e229744128c7d196e174c1c78a3c8bb31ee416e8f5f147a0e64520451f89a61d9c66844eb90523052251c39109031f14605931c88c7263c68790c484ff31541fb832104fe1fac424846314d2208c47a857d21f615f447789fd00aa26f40298c2718c625ec34e90af0e7e20d44b3446398aa09fc4248c271c2a29642be8a5d11e2209451e8a4d14e20ecc5288ed714c21bcc79d427f8b32187c52c827f021e29a213fcc9707ee0c8413f859d2a2909fe13f832107ee187c47a882318aa35d439787bd14b2325c61388ef08c603541a881fb0d6629843a890530db9118e19088ef18aa23d44118d7500e201bc02888d708c621fc454815103ca48aa231c32111de014c64b83f7112a0b541b6c3911b890b56359914684ff315430f88f5104635d4038806f00a2235c64b83f706420e6c21b834d27424efc06a859d02a223bc44088ab03c909ee2409086810f021c0874259996e2b82043c041010e2c74348805f25520c5437c825904f6022455d8d43151a01341c7810904fe08cc4e793c281131be422b808884f7017c1d585d884b30104503805e84033dac042412d82c60fb2043c041025a021c6f08b28825b01043a88e1300bd021e02080870f561a9c100805f021e4aa431c897d04460c54026827b049a023c17e857702590806020836d164e096410087c284b31f6c02093b48403261c5a9898f172e262462a80410c260db404386a316461f6c34786af13f228e42ef88f50fc61f9c39c873707e208049548b1515fe13ac6e88acf064e0fec47780c31ae22d8c2bf889516ba0a2c12181e70702084c99b87691aa5080662a86130fb6010404386a30fce0fc446f86a70d4a1ecc03580670c9e0804696816307da365c16084628403089c3fa86dc8103126c04040878fb601041b68613147208045938087157644449548b15276a2bfc8ee8989131e261c6138c5518da2e5c5a988df19c2183436a8aa503f6126c11f82590bb6168c59e87a30f4e408c37486ed29360e142a981a51169021e0208201164e1f6c9da80868403010402f82ab021d021e251833d0082021c57f82ab1c4e5072043c04109462c5418f87db06da1abc30989f91472177c47a85991ede47748418acf1312263c4c38991184e31546d88cef1282237c7158e2505aa00540ca84451b6e19442fb86850d12021c39588c326da147c08b828309863564435910120163fac5ca8d6b0402079a715c7db0b3213aa713d2a90c7a3e3c3ac8407178612ec18682c302c6387619b83ec85574aa431e82aa89d701042758b1486db01041b68abb1b56508c1c78b27151a2b8437b8e791c2b16640874e138dee1d426d5c05f154a0e6c593436d871601046d5836d044a017c5528395164d0db698d836d242218326d5c38b008236ac593805f0dee2e6c3e94dab831e01043de8e13043e089c112806d154a14f429c839f0ea22a346d586d49c27063c1c58e1306ca1ecc661860c9c271ef402092110ea21b7429c92e515c137ee1ca8aa49bc30104849458f8b26163c82c860e9ba3010408784eb15762ca459388291b322c8c1e089f90bbe23d46138c550fc61f9c3978c290e6e4acc087804115fe05e42d4849b0ea21b7436a821f044e1a940b1902c89d70104594810f164e20a457f8dd1131236c42754dd1867a508c8ee44eb8082)) (q (ReplayFast.packedGroup 6 0x21bc2f1839d11de1c141e583cf034202a42ed81508bc709fc62a83f70fce35d42938c9706420d4401281e50d5e05ec2ce91f30566049404388d7164e23bc21b87052741167664b83f71b8a0e4462a80870642235c85a8125086e2c9a159cc9706420fdc1a88c550fce05ec6ba8dc504fe235c2ce80ad0bc60acc85a83cf034217940a8887f10da1c3a2f1c0ad0b3a05ec2938025107621bc38741e5992e0c841fb835118aa1f9c0bd80251b8a07942ce80ad0bc61c3e1c780e08bc731541fb87e71aea149c092827f11ae0c84434886f10f620ec8b982b3216a2c741e7843b0bca05420f2cc9706420fdc1a88c550fce05ec6ba8527004a3714043827f11de07941ce80cf14622c648838dec83cb0c8462a8d7501561bf464b83f706a23714043833d03ca52c458c45db8d0603820f2cc5507ee1f9c0bd8d750a4e009413f88d7064245cc8b8883b10ae220443788ad0ebe553430f81e489cf1a8c30641e598aa498c1fb87e71aea235c190859d01aa23bc0a881a127424efc2ed81e486db31541fb87e70c4a35d4293827f11ae0c84273836c891345249d0436d85aa23ba1abca3113e22d02171c6a316cd0496020808711ae325c1fb8321024a0d5c5888b0d06da0b8c2f18b0f0d461ddc19d872705060f2c21884f929750b8e1ab84891536325c0438b1107362f7c7ca8125161a2794512804105c60f3413f88d718aa0fdc190872f0e86330c3f58f8302d6188c42984e712f5122604383571622049458689e5144a010417183cd0fb6529413f88d7192e31541fb83210dea0c642448431089611249d093bf10ea052c0a683910a823d5c5ef872f0e8607743f58f8320562dc2244c7db010e0b8ca528319024a0d5c58686f5192e2c441b68041079a09fc4ae88d718aa0fdc190833d07220d34244872f0e861d5c3f58f83031240ac1d78a8322ce1c3c40f879f1eb215da387c9e5144a1d943be877f10ea2ce484c819505162dc2244c3190dea48c47ab84890efe21d457a856f17390db61fb81fb06d90d5e043804105c60f343ed94a5024a31541fb833d1052186458c87eb0e5e0d5c2f18b1f0d461ddc39389a90c9f1bd491845e3810e010417183cd06421f5a1abc08700820b8c1e6882906420d5c3eb8b1e86af31541fb808700820b8c1e686190fd61cbc092882916321f6ca5286a306ae1ddca5d872509f3157c8d786da89131bd418c86b30db90f36583882916010b8e020808704fe325c62a83f70fb60c846ba87e70c2625e47d682e313c22c047aa83cd018621b41c8834d12f603342cc8579015a16e407081170bb90f3662a804105c62c047aa808707ee1f9c7d681251dce1f6c4bc8b0509120e4435189e118aa0fdc3f38d750a4e1cbc13f88d7192e0c845ef834d17220aec05684bd097635c42b0887b07991226092804118aa0fdc3f382e316023d544f080871f5a35d4293827f192e0c844778391084647ca171c041010e31541fb87e71f5a049477387db12f20e441fb8c55182a279451287e70c4a16646ba852704fe235c64b832117be0d3415d885710a622b443684e711de1a3c16a81df1722126c57387c1131e343c171875f2a9a01142448fee85c7235c815870505c5139e2f2903f03ba48aa244c48909d1049602086af18aa021c0928b07160220a46ba80ab0eee0fdc3f389970c261cbc46b83210676139c21893a105061c9c3d584f889cf010440d881f0f5a157c8d783912655049635788ed11ae31541fb8321024a18643f5872f01561ddc19d84ef0ca63baa1abc32107ee235c3bb833b0082021c2188dcf2742142c280828309f21eac2b0433b8e521c9414187ab1c820f2a092c087192e0fdc588812504160db2092cc5507ee04943f586230c4a2794512804104fe2574190885306763e0c34988ef0bc640fc145870e8677279462a83f7024a1fac311862504fe214c4368857115a35c430f80871622289446b8c9706421bf41c88bdf069a080c3af903f22ce193a092c7db010e0494a528c9716223fcc54d831913ca2894357827f11ae0fdc190872f01561cf439d87770f3a433c1c8872917be318c141820305c73fbc1e741258082021c13f8c5507ee0c846ba87e722e630542938fad0c4a279442989e5144a325c1c88ef323e20cea043c08718aa049427383f70fe9021e2738087024a3b9c3dc82e3192e0d5c16e8f5f04622f7c50781970c322a621abc08706ae3e0c043832115aa1f5e2c1897a86af184c09287b905c6139c46b87d719fa1ddc760881b086206f49d0828306ae19d42af872d0f621aa435580eb0b791f5e3eb81248bb3049427388d718aa35d439785d90155193e88388ee85ab0aec97d82d489f313e440c45d98f72193a092c2e3024a176402f86f919690b8e1fb812509ce309c04382e30fb625e462a87f58fd61cbc05587d78f72235c327ccfd0eee13e640d8431037a4e8433a82830abe1ca2171cb0b15fe13e430f82e30b45021e27381250082021c1e0810f0b1a17642db91152b1917660928c970ba62a34327805e89cf049464b84e70bb2010402f810f0ba62a34327c38f17be07ec3278ae08d6712f434045d9824a0fdc2ec87b90d662b5461e8a990de63cec1d98a8117d62b92359c4e7192e1f6c19086b312f218642e98a8315ce160c1c788ef17be1a3c0fd869917d63e0c54d8743185d1ace64b83f7024a) (q (ReplayFast.packedGroup 6 0x46b4941484981560f1c08787b9000a1ebc3d689ad135625246608c550d76126c3f281fb1b8e16dc1f88f0f0ba61fd678585ac8faf1ee419a80050cb60f1c3d78d0b046a26b44d58a1d1292385c62a83a725024a0a3afc55d196e0ec418c877b12211c3e535801d237518163d787ad1af6088c10c88930c0a01b407580ca8e0b1bcc6618c428d9f101452145fda6020c6a2f1ca5f0a5e365218dc79d260e0c6a2edcce90d75171e028803509a63a1c3f787c48b3b21741f78547836e332a28fc411230a204a279c327159513ae56c867f15b5137e5938acb16321a447e144cb8e5a157c75244a5880a2f62244c1ef01ca1a94115448580820e942028331189e111c2428f05039a006c00c80e506cd121620285fc89032a8c4148a9a88ef00d429d8ebb1c650f4600e928c815f0f2c1e88171015d0a062218f1105da11ba08cc8270231051e4f5837513b504ae413803b9a26312a01cc22507460c6437a83bd050209e401c933520120134095886480730e8c37a822506320a041de841917861a9498d80e5009900de02888250c323c743f385eb0bda0af428d817123e500d650c80391442160c23b8035006e00ec7418fd1124e1a643488d0f145a28a44b784e8807300e451a8d27142900e60a38a31008228e44118a19007200dc01d87bf131e261c5cb8cef0dda1e8c7414147821e010451c8477007200ec512865b0902249c4958c83172e23444d68c87145a008451a8485104a28146558431008228e401c803700763cdc8328a0d028e0182242c5d31f762852240c0411472289432d80370076173a23bc039006e00ec23b8a29195e256445884811442010451c8a250cb6173a240ca19007600e423b8a29195e25644588f2d144911de23b86f3146111de3de87511442160c01c80370076467c23b869114521bd41ca8a0888ef1f146fc913088c7014467790710216307441f880b0a760dec89d44578b26056406543c39d522ac21b6c2a3053605740a9850500d90c160458e0086030c043a28be100422c643f88bfb078630e437a854c860300843a28aed0fe600842058acb1a4e0abc50f8afb0afa1d145f08ab7064212b4348922f288d0b56857810b171d0abe0108b06810f01845a389ad1356232c04388cc84ff25e45198afd182230aa04dc6531e6d025e7af8ad6812b18c47df405582120e141c387a7035235ca011c051004600d45b2405180a229a404b8a59021e09fc53688f5055e02545208a5d00aa54d449d8c1d131a1d942ae8a4c812f0b5415780970136160c52e805508ed0b5652e805114d228f416a810f14b2295413f8a6d0c3e0abc04b8cb114a10b560288a690ba602545208cb714990abe0288a69055e01445348095148229341d886f914ba209479d8a7084ff014413f42bb8dea1a0212dc6f50eaa47f47678c390fe502660018c4080e7102c3d780a30d9e1fca028c051090101c60ab806c80ab194c32d88f480a3293402883911489014652e8095148201443fe88f500de0154536406f88362d4466a40559052186404c87be80a301441cb8a3c80a329c452e882700a2292421b882700a7219c3df4051812a2904528807300e201bc02a805100a63ba4acb8e2d04b62952159cde5042e03b212dc7bf095a118a04cc9911282121204ac25b14d2026404a83951131096e98e825b148a240c4238099012a0e34182425b949a294411f82b30132025404d807f0f7229c4651851f12062994423892f03f6096a159c06f00e2014c039805100aa38b4348823f14a2328c2698ceb11f10abe0108a6c84ff008453442598a8e1a220f4c4452b3907961d18c5c80bf25144cc86bb0fca07ec1f8937c800b017c0028258800f0ed407991a52466115c2dd8e7f1ab9001600285d3009a017c57083b1063230fc2ae82fd1221001657f805f15c2175c08b8a13094a001c5948005187a2e6c55d407787620c6437c8c3f1bbe0a040f484de80eb134c084838f16a633bc7068d9109962fc490f8f8c800f34cc57840058fb61bdc65a831f2722001418c83b10e861d5c0c48b230d322bc41d8831909a6001c2ae82ff1221001e08788c31f663952002c7db0dee171c9c840038fb60cf404381252a0601dc1278125010e000c59381e5004e09fc46b8c5507ee1f6c1908b15276a13ac6ba87e70576149c41d82d5110223bc03a8005000e07741804151929e32ba03bc125010e1f6c9da81250006021c5938c9718aa0fdc19e87e7284613ca03acc5507ee1f9c0f288d727424efc0ee85e50009000e09280870fb64ed400181e511ae31541fb87e700ea10dc9d081dd00ee093c09280870fb60cf4a81407798aa35d41fb87e70a4e079415d802704fe214c0438a3106420b541b6800511dd01d6043862f1621000e64b8c5507ee208c3f38003072213ca001cc55104635d41fb87e70a4e079415d802704fe235c190883b10a6215c4408895115a31f412782d511de000c1598005000e07741e583cf08760542002c1e518aa35d415d83f70fce149c13f802710ae22b442988951076220446b8321041e36d4aa680b502a201dc0d084888007000c03a8005144a083c2758db5055d147e34c851e8567079462a8d7505760fdc3f38527004e09fc1b68a2a83cb1f6c0928087276a325c19083f706a200946e2827f11ae31546ba87e70a4e05ec0f286af0566167441d91f31102) (ReplayFast.packedGroup 6 0x14406140b380a202ca42fc03500a225c242bc0511fbd215601a8dbe90a700d4805402d806a00b2428c03516b9212602891e6908300d445a457380a200d42b9483d80a200d46d6483b80a24ae241bc051006a4cda41ac03500a23fba418c03500a2288a3fac0511c1d1e8602892b28f0b0144957476f806a0144922475980a200d45a7470f806a40fa381c051006a46fa369c03523fd18d601a80511a710ade0288035056d18160288035132917c601a8b548bb7014468045bf806a347a2d6c0352085168602890508a8b014401a90388a7f00d40288ca48a2f014431a44ff806a014464e44f5806a29ca273c03510a1123601a805121c5002e01a800a88af00d441b43bd806a20c21d5c051006a404a1bfc03500a22fb218ac03510690bc601a8b6085a300d40288b3e859f00d4028885e859b014401a8956859300d4028883c855300d4028885480fb00d4028807c8503014441d426f80a2215a02cc05100b108ce0288852844701445b1421d80a235c210dc0351acd07a601a8870834f014401a876e82d300d40288d3a82b301445cf415580a22e52044c10f0f5a05542db85b9265e022406387d9074e0ecc7854089821e1eb40aa85b70b72492c1e0932f09360224010802f0f72001439781a7196e0b44787937b104a4da40f48197161905560448021021e1ee43d687c90f9a05646e38155236234dc3078f710cea06c40de90cf0f0a11cc3cb818d05a639220aac10f004202243e487b902b2371c2e987cd1e120554785821b02d205842028281002a11e418b806d09fe15d429f4169821e008404487c90f7205646e387ad29e24d5486781690f2d086e08785d3004202243e481591b8e3c2c3e687af043601ac80b421b8e5e043c2e9802f004202243e487b902b2371c78587cd1e12055442480050f5a01b429885f10c12317432881fb03d207e6577940f1642410454541e9878e0cd42ed8b8082b31eb488a8daf26ce18242ad8ccb1eb21e5c1668d3c811300bc08787b90f5a1eac69f86f31fee05643e680890b7a4cbc25e8f0902aa330c5e1851700d905560c1815b02aa3c1423c82f108b502260ac87cd005e1ee4379810f1a7e3fdc3d585b30daa3e3c36c8757198602246c6864b030e12348d88e8b08e5056601787b90de6043c69f8ff70f5a16dc2dc87d9265e0e9c7854103983a021e87e805f8e062b5a017c02f00be1d6401787ab22b6017c01787ab0c1a0b2403586cd0d01017e02f802f021e1ee43d687ab2552040c30680870d9a4cbc25e84bb00da192c0ac815b02aa16e410c87cd0b7e151422d8f04820700bc02f8089021e4aa401087ad0e5e040c99784bd09761b4c0d3806d0f9a174c0ac815b03d235146d741e98f72001403084371e66050c3d787ab011e443c1548f0503f22b7c05b8233234e2f2410a41038e5e00bc02f8089021e4aa401087b90f5e1eb43d58dc70b6e03343e487cd0ba61b642468f0b1ee2183c8d880150a62144c0de81b11b1a0074895847300c22b7c05b81031551022608792a90f5a02240f4860f265e14c4a4941e9821e4aa43d687ab034e1f243e683bd03d209bc6e38e71017636bc7c5860883d31ebc25e86d32441022608787ab0c1a087c04386cd265e12ec0ac8c42810f1eb43d5927b0da9017e017810f0f5e1eb43d5874309ce017c95482ef138236bc283806d010e03d410f845702b2224c3634087821e00bc3d687430f56017c95489c11b5e141c17784e70c0a01b43dc82291aca4b7c0ad8e8b1401017e017874309ce1ee43d78223044e0b0c10e82cf16be04b46b2402f821e1ee43d787ad0f56017c1bf877909b6021c03587490aee02246d794ad0e56505403090ad058a0b040f4804f046a00bc1b592190b4202120f4c6f90f41022602f837f0bce1d9401087b9000a1ebc3d68721011205840f483ef07da10c40de83f10c16184c945937916362bbc1b08e1904cd022602f837f0e4244542878779010e01ac2bb87490ef61d94010810f0f7200143d68061168e26ac62a83150b6e16ec3098089046a1d7c6a34089821e1ebc3d58085043607e412583ab01110c563dc87af0f921f343d0831505920b2c1b28234810f017c1bf85e70eca008408787b9000a1ebc95493670a0e4454390903500da255413780f11cd6194403080871ee62aac3eb89ac86ff017c08787ad0f560dfc27a92a90b5a36bc30487250e1e17c22d6c7ab00be13d49a0810f25521ee4002837f00c210dc01087ad219e445481a8a3704de03c43e482351d361e5c3af86510e5e2b7ca478f4a89eb1eac3a489b70e4e433ca1c437f821e1ebc3d687ab10822d5c505934102b6183c2d6818d2069017e010810f0b321ee43d783c700be2c4c5738b0d0b2a2c3c13384f512a62ebc9e6405f80421ee4002865b00be2bbca078b21176e418c96a837f17e91f5e70b8c8317e2099c542405f81561ee4002865b078e043c3d787ad066a1f5c42490fd135a26ac60e8cc118aa017c24d87e30fca184c1f88dc70b6e174c3fa957090931be465b89cb07620c647fb8911009a34523ebc7b9066a02ac00283c70fae01844248613013a267c4cc8c1d10cd21263dc80050cb6287405587b9000a196c1e387af1092202c403843110ce267c3f283f107ce4fb47878bc910d625145eb886490d7014401a80ab0d762d0c1048359153d219e0028e1710cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6403641978d2222340cb82d688ef099c1c4831f0f7200bc7d9800502120e3c23b8267071e042400583890b060c7c3dc802f1f66001441285cb124624ac4bd88d1161e0e143af93b888ef160c2e58de3124624ac47788d10dc20e1216ac31f0b063f9c1c781171cea157486189230d22315447680368093209430c80491246320c62a893f135a1f9c181887e80930c7c30c855d104a160c884804913ae09d416a89ab136231544a08f550606407c83c42d58216209418f8cab0a76003c1ba82cf117e21b418a81df22f20d3c1ff80e08017099c1c487b9005e00844bc800a801f209449f84768017160c18f8fb3000a100c00782d5104a456452b8ae7124623bc4bd869d00150b562c18cf305aa2bd4a9d8ae3190632a467a89ad1d76067421e84f485ab0a544f28a571156248a14ac2d50b0633cc18f84030aba1924632869d0d2207a418a8ef70a760b3a007c583000a045c00785d7196e0a522aec8250b064904477888f087e248c49e89ab1cea11da1c4c267063e1ee401780211f6600145808b09104a0e24601897915e63f9c6b78b050c9237ac24d8ae516fe43bc5814389805e099c3dc8fb315ca134c1c48b030de63fdc540804d17d63cdc6628a98871300bc57284d31602008458487b904ce3ecc00286912386356c3b2855d01922a642e980c684cf00843dc802f1f6600143d787ab04ce2c2455783890c021c1458184a58d222c045728a6309a62a047d38d5b124e1d945cb855d1b662a621c4c021005e099c5848b010f723ecc0028c0315e61fdc4918c83184e31543b7426790ce0e9c2c187b9005e00847d980050f5e12941c4882515de35644938c83172e26b43258267101e2c6c21894d50de6101472c87d9285e11cc0978f088c971ee40178fb3004200141c4882515de35644938b970eca503c32581f9047e16ac4088a8b0de643bc3a18a63166e4d243cb464b80422edc01787af0f561d7c36f827e871300843dc802f1f6600143d787ab16262b9c269864b124e24ac5cb88d1101a20042ca87730ee20e243af86df12f245645bf8b0c8713134c4f281f9277236cc3d2869d0d360e24086810b11030c54167480d8f5e1eac1e986df27721bba325c80d15cd12963dc802f1f6600142528ae70c96201c4d68c83101b2fc452b8a631505192e1d387b9005e3ecc00287af0f561d942ca880d190626b4a42880b080a2d5c6bb8431285e396423981870c9602ec2828f90901b2b9c5f88a5715061d7c09e44a58b061ee401780211f6600142528807135a26ac6418d591cea2bbc4ec8a7d14c607f457144a5874e160c3dc802f00423ecc0028765094a2bbc41c8619110224f44d58d0b1956018421884051019220630c87b9005e3ecc3d58c5511da17ac2778d210e4912961d385830f7200bc7d980050f5e1eac6ac8cf5124610c421b88ed00c22d242528c5d080a050c78283e70be607ac16182a709de3e42433c5830f7200bc0108fb3000a1ebc3d58ab915624da430c8aab1ab233d44918c83086e23b44d680610bd608ec4c689d309de2ad43b284091f211fde6ac8ae48f9b320c465869d0d360bc408580fb81f617423e4c45711011d862c18aae80f32aac2d58a768017309c63788ed0cca187c00183c924be0b5406e800b08ae242c4408078898b24c44cf89ad0bda17ac7b9886689070bc410e44638b5629ea14aca9714fe16ac571407580ea2a8a0d6c0c909a606b45f58e3f0d322a1a0d6c4d314ea2a7c08486990459031e34887ad0ec24952044c31f0462022453e8a8514ea134c3488e3e81130c7c08480890d221ea447788d112460e145f8823f1529022654e8beb15d101d65778a8b17d62ae2017c02f021e01d43fb87b9000a1eb43d58d3f0ebe07e404485d307663fdc0d6804f1bd23b0414a80c7002a16dc0e684c521a24aa20fcca4f1545022601787b9000a02244128a8315ce0e4c084810f005e01d43dc8d3f0ebe1ebc3d584d3008a2fac9478ab110e623e430083a7024613a4382896a81131ee40178d3f021e01d43fb87af0f564de4545823f15de2fc45f5892715722e5c3008705102101d6017810f0f7200140108d3f011201d49bc940f16421a640fc8cb7154608fc3d68ff70de604f43748b1b1a4a2ae203ac02f0f7234fc0448cb7021e00143d6882515364ee4231895312b6234403a8803070e2a0c7fb86f3066a298c3b08ab0870f04241c9838680eb118c5cb89af00ea00bc3dc8005104a2c3c2ca810f255234fc18b86391b36203c179843100c2485c0b084072a09118e01787b9000a209469f8089196e0f6a044c02f0f7201d408792a91a7e0c5c31c87c90f9a174c3409211090501d6010802f0f7202249c84035806a118a028c05100e9054601a805102a10d5e028835691b301448f948cf80a23faa2f0c03500a21782466c03500a234120fec03500a207f2173c03500a20b9a16cc05105b1134601a84d086b300d4028835883db014401a81ec8773014401a83b88e0300d438048b580a200d45e3468b806a01443454649806a19223f7c03500a21fba455c03500a2236244cc03500a238da44ac05111c121fe01a893890eb00d4028894e90e300d402888fe8cdf00d4028866e90d700d4028894a90cf01445a5403d80a200f200bc03500a2005a216c051085921960289524861300d40288308817b014401a80bc8187) (ReplayFast.packedGroup 6 0x3bca09dc21703c900be2c6804101160584186802f003a057c2a4813b066244ac0de8d370d8e1844309863b081a125c9c8811b0f6e0b0c0038a4b07162b7c2988adc82771524017801d02c2163409d863b216234dc2c78503085e4b24599413b8a92057c017801d061a05842c68041058e164432885b50bee26ac62a813b0b1e16da09dd391027517de0208005272243f22dac02f003a15240b0808b0b2206f489587b3058e02342c685d30b6a42c42d78f988b6b1524017808d0b1a17dc6a285bd085e019c5de459182c21524163815f061a34dc3098adf00824e440998999183a017c02090fd00090b1e1638549805e1634644850f0d5242c4954829b295a0b4c8dc42c780820c340af8add27d24e440b08195058e19449bc8d370c2614c66a48132858f2b7c56e93e92722302457093e927220d8456d8aa90f86262462a8ad713aa069a0afc02f003a0c340b08041088a361429885911a6e1b1c309863b0c72101c85b82c7058215240e6815f0b6a11c22f8cb1f07222ad22dac1c1071616d43e786808b6b4ed42da8133133e268c64289410f862c4416a86888b6b4ed459293791bfe2c4a2a4c44502c2164469b8639216e152436345918a6211146c2802f003a05842c681b10b2242c42c785030b7a16dc21792cb216e019c1608bbd026a11ba2c8c1b1088a05849548639216e15261608968807b1ccc01e4531888a00bc0b0858d0a1e42c491492a9053642da099c0ab0fc500be017816102661b1c14d8d3700820cdc8c18445060a484429887ab0e4e1d9431d83f1272210c43098cff15bd14c60b081331a6e0cdc3639183088a0104298802f05360c1416592110b1a18443db871d0ea21e62298c161026634dc31d86c700820cdc8c18445005e0a6c18283f1272210c4309800515be1f9c4cc8c1d00be202a099c02f066e16340de81bb1756186c858402f866e0584046858d026606f41f7859103ee14c401787b68a63163419b808d026606f40b083ef0b2207dc3db80410f75144e5928db516310c360b0808d0b1a152418685b5066e17c48c183ef0f564aa436390b10376186c28985910a6207ac306461b82c20fa48c18507140225dc03645b58b6a1d0c5af82ef05364aa22dac4bb0d4a00742a4830d02c2022c89583310b6a10bc36345b58ea23e3a217c01d0116163495482a7216216f48dc850325920634965842e8a930584045858d005e01742a492a90d8e42c40de85b50b7a17c4281850f00da0a9c0c691b88be301744fd85908b6b163425d89fb265d152601781610b1a152425d833713f64f4c8c145498b1a00bc02e81610a92460c3d983311f1e1bdc26386db05a62d322a4c58d037a1bcc2a4430d82c206f4363858d0b6a17c40b081bd0d8e06e42c686cd27a612ec3a18337061a032a2dac161037a34dc363858d0b6a17c63a88549811a3e3c2a486a5026515762c981630c1d11de0f4880a871313cc44642d78e721cdc10e42d596223c8c3298041160d0a562f985ef0e1e186c119427f9f6a42345504267843e45b2039c44700e503ee18f83271572313c56640c78f4a261c5a9839510e217c47a882ce8093261c677898f172e002e98685cc800f00840058adf00162b5c06381170f7200840059391005e3ecc00289d515aa334c2c1800715a60a542628c831e5a2b42003c02f00162b544ea80c7022e1ee47d980050b32001c554804915a1001e06385d300421ebc3d680070279031e3dc800b00422b7c9c8802f1f6600143de80fb15aa031c56b81978c320b5455440fb801629ea063c33d0f7200840059391005e00140848ad515ae275c64189ad16b1026e3d787ab1dfe0a6c79c83e908e63c140e68f91182601b2018c38f063e20944d689ab1362232c62a89411cba0c0c3f386d3087a3d44122821480171ee401780211f66099c19e831f0712002c5898031018e2a2c5db804d00ea331404d40c78ba625e457e8bb718564bbc13f849b0d3243bc59040318042002c1c482670f7200bc5778583067a3ecc26991c31636357c65b807480170e2413387b9005e3ecc002800b08ee027c0188825196e2a0c54d8ff715ce1bcc26980c6813f16642e98a7d1506271402440318f7200bc1c48583000a33cc133831f1f66100c7f387bd032e00c41b8810d0216027c29d82cf062a1a7472a855d16f5031e0638b0c813f26b44d5888f18aa23b4631869d0fc61f9c2f5831507fe0ff428d82328063099c3dc802f1f660c7c00283890b063f9c0cb800b05ae0e340188b0f0ebe2a6a018c583063e1ee400287af04fa018404f88ef115e223c4d588b3133e00c204fc5830f7200bc7d9800501f6248c4d5809f0ba103ee2c187b9005e3ecc00287af18aa23b43f385ed07e2050c4e983e9135a10c44658c8301f50b5e13387b9005e3ecc18f80050712160c7f38197067a1ebc16b827d00c2192462a8c9711da23bc7aa8f1d0fce0c0c5ff85ed0bd6146c1f8821d0286274c1f489ad08621f32324c8c9124626ac1c285d10dca263216bc2670f7200bc7d9831f000a0e242c18fe7032e0b5c34888ef196e23249dc838485af27943dc802f1f660c7c00285831fce2b9c26985d11246315464b88ed11de1f8c3f384230bd6146c1ff88d8832f11dc00582670712160c18f802f0f5a1eac3098f830c3216e42db8a8301e2126c0cb8b0d0e8642fc25e856101ce)) (q (ReplayFast.packedGroup 6 0x202c4038f7308621d94030802d122a2464475899f0bd617b404e84fb026500b6002804d104a195c7b98061100e1d9440584310afa18a422a802d1262267c2f585ed013a13ee3f384ef02861cbc1f887e8805b01343148005104a195c40384550dfa3d3c29d857d005a2ba492f8e050b460b4424f8907121a13ec2f589a511661cfc4d182bd0fcd00b67a786570a7615f476b89d90d223814016445590723b5c9ca43db93d22362016c02d059d0ad660e88eb13a501de0038c04809b2b5c02683b3000e30145738b0d0b32043c6fa8528809b2b5c0268ab10b322a0c57389e5000e01fc7af8b0d08aa043c54d82511bea1a44022857d192a368c6a08915123607ec0ff873b1a1e3c3c47e89df00c22144487404d809a16640878250809b01dc0028ad71506036c003857d0792013448a891f187a2f5c4628d5503f624bc1ed407795ae166402082510afa151c026c04d15062b9c00380770569151e2eb8d868a53059c5bf44538cae329c7b943d394fa29fc54284531506185489a41d7830e075a1dac02100e9074e0ae83e880eb0ed408781d326f20ed403a8b1b15de2bf44bc8b7e876b2bbc03a8b1b0d220f4c54583b51546326c2d541e383c63ff21e9c0071fc62b7a03acadf000e1bcc7af8bf300e90ed60038da481f703ec47741d3808209442c18a33000e0f4c29481d310b62c6ca748bb70d221f4c4958e7d076a23443b28e41295114a61e98adf18b2001c03ac7d3076601d21e9caef008209442c18a330df21bcc5518c931635074e1d88ade833f0ccc6d0416782ce074c3fe819e83a70014003854500bd059e09683d300be001c32881d3074e377c03f81670a5209a4002452986fa19443fe93610ece3ae44fb8fb283a7151c2948fd70786017c00386511f6646f4030832105ba1f6c7af823103a5151e1e1837d00be001c32885291f6646f403085d912a6232419082dd025a0f4c1d8816704621a6411f8b83086220b440f452980be001c7af8041000a19441be812d07a616340b3854700c21d9c11f866b26c20f0c18f838d042a10c4003805d0a522db419b84bb0de64052294c7b30a5119ae34c93ad230d04b602f8651134e04b4002419f821e3eca096c12d00c21ff47d9805f000e0df4328819f17e63d7c11a412d8ffa3ecc0038651025a043a333c8a705a1198e06a80dd0905151e1be82348a531a940b194bc82cf059c54d43d3961e059e32d8653000a0104128412d805e163496f8cbd0bce1d2414d93eb02ce1ca409690cf26450df602f837d0a8e001441287db1f660f4c0038bf326d2001c08785291ebe2a0c5738beb03f10f4e1be8547000a2094336866b0ffe200c3ed8fb3000e1be4379810f15ce07e41e98fe309a625644ad8a8317fa234400b823d070d151e1be80070a8b1944134c81d04d220621bec7db0ca20b54a5293b51052010458085450e0a19440208b010b061e541be8391072a2ac4766803906322b9c7eb844b09a61a4400a877d103e111c14f8327117208b6116895309030ddc657437d8ca2010458086630cce160c4f287c5131e2e5c24094bb0a8e0df4587804906560ca43e6d1b70bb51206218844709020c9c14f444b889615ba240c989130e318c5a9885686fb19443ca881f0a8e1d943be88ef002a23244a981cd09c612041ca837c8a8b160c41487db022e27941cb8545064e0c7c14f8ab1189e111c2028f09103e33543b284810def21c43e24545872e15142a384312841151ea5d90548a8b0e5c6e9429d874a0a72252c3d315cd0e6612681f10ef61c9a130c007189e46f42a38ed884a3008458482610f9a2c0c56a8ae507322a0416e8af312f220bc5bf82510ca2269a1cccae50dee2a6408b80c90b550b663488209063e0e341a58eb70fba325c39e8700855f01ac18b829b1b2a4f72130cb0104bb1ef41578b0911be2bcc56a825d094a2aba12ec00711be2bcc57286f715323f8c54080450f9a2c0c3de82af1612278410483990a8a252444e88bf04ba09846d382d91c71151600288df15e6001c7f18a810dee2a641cc87cd1606082457280450f7a0abc584882513c2267c4d691731eaa238411188b7225a226c4508c8f191632ac4c690e70a8923864128e1091bf3ecc2cc8c030dee2a643e68b03047e2d6c57248ab8f421f9a43fc6f9102112963e68b03000a3ecc2528ad490cf215410e4811800e0ed461d480d800e377a400d29110111f660038f5e8def001c7af8ad484331a8c00386f70e861b5c36a821909760cdc5b646c98d4a1a9c3d88cc30d9203ac0ab85bd24220fa23e6cad50f7a2c1c00387cf00fe1f323e7c007076630123e6caaf15ca2c1c0038c3d15322fac54047b98a8640423ccc44715a91e5e3a186f50e4a155c3cb4265859209923b7c499066d1d7e19891cc811f023c04586748ea33a3433b400b8f4e2f5c677800a8e3b17b4219c8ed124507b6144828503d90ec61d884328e0b2a043298a828dbf18bc34446cd86622efc91290608d8f001c19882a316d9163e2c784fa8c973244939464999721fe230dc0ed0b79119611284648c1b0ea498c45f7810a16e22dac3f9119d16463da82b28b1f241c168454981e60ea41128570840b12f410245318d461c9224bc7b1259a03b2217c6a3215a1b6a07fc6f501fd0c360788192858f1d2c5e542c38d4a1a9c07242058eae1b720afc20507fa) (q (ReplayFast.packedGroup 6 0x976227844d002a1df43a2826d174a157c12e872884db1d143d5872704bb0f543f941b388220cc4409851f28f206140f581b284ab149446c41d585864c6a0d8c1b11b9a075403481870316174c5b9424b89e218742f54219875e3d820d0c9911282261c60e8bb08337309c3d193bb0b46169413d84a90d3a198a0cbc15f047e0682091c62d0e6e027205bc6e51f4d004609180050fb64e44568802d15a6004426981670ba629ec5f88a7b13aa0cf44958c8311a226b46648807016e0c7c8598f3708061b840aa85871ca9048e0168ad30022059c2e98ad115ae0cf4003804104a2160c796819712462b6409286f300c21f4c1db831f0432053a008cad115ae004454981230082361c1288ad90412066c27589c31289066e6c38ad919fa19440cbc04105f20942091c01115262b444ea8ad70fb600149c8812304a2334c32b81970dfa160c7968ca919ea248c4938c83033631544768b97127e0c0c3f3803728521b4a0cbcad70cae2872091c011005a2b4c2c680238fb64e440028c7d00c22a4c0168ad3067a048c0cb8ad905b20ff40114197800e1bcc38a4123800a1f6c9c881671439008e1c6869109a10046568802d15a6275456b833d000e1f6c37c8ec7102200149c88a7b016e0c7c0cb825d0b1a0044309862d0c5e16e40b380cd09a601445f881091e6e49d445d88731906091421f84a3024626b41fe8cc9004500460168ad30df23b1c56b819704ba163419e82550496004415585b684ab0c7c56b8ad1005a2b4c37c881114f6001419e80b70fb64e444ea8ad90d22059c6ad84d300a21dcc93a8999127610fc8b986d30fcd092e0168ad30b1a0c7c56b8ad10df2204453d8005067a02dc3ed939113aa001c25d816708a2134c0288f3713f649d44cc893b048a2b6c21f87e722321b4a0cbc02d15a61f6c37c8ec7000a204453d939115ae0cf43de8657032d09261518f13109e36520fbc02d15a507ce54285ab153907be33290fc8387092412582fb05fa3eaa074c0df08ae21ba03bc4ef14bd0136003826d144e2de2016c02d00ee1664003804d1b0e1bcc59d404d82ce00b403b885b0082094402680e9078e07bc0e1806083df02ac2be8629064e3954201888d115e134c4a28915116222cc5748a950a96377486990d90c09070e074802d00ee01042cc8007066238a476f81c30b3a206c66581b722563a3427241c3805a38a403b833104c2216c02080e901560f1c2cc816704a215f40268629000e1f6c40b89bf0ab6070c0ec8e8d0f6e07dc0f785fd0ec6468c28a8c7b07da0fc43f5899f1332252448c8c830d62223c47585a3204211a419590270d1507be033840d18f62d120e1c02d1c52001c40b89bf0ab601dc19883c101d2059c42d833d0082094402681c3055a01ac0f780cd2812210c603879c83df02ac1e385990afa18a43ed85a50d62245448d8931133e2f5c5c585ed0fd63f0465d854b02e221220e1c02d1c52001c40b89bf0ab606f421880770662098407480ab02ce216c020804d0c5216643ed831b234607bc06681c30d621edc4cf86ad0fd6006c1f8841e83df08ac03b8331005a098402082510afa07bc1b441c3808216643ed80cd017e1ac400d899f1cf6107a074c02d00ee216c02082510afa16640038cfd0eee206c21881bd16f2157c0e187491d821d1c074872d27da1d445358261244e07be1d6897481d31ecc35586a9180e03a47c486cd17a9070e67e855b0abe001c3bb881b10b61c943948f0d0d560b04938826106350686420825e829f25ec56d4077829e059c016804104a215f40268629000e068403b8f2d16fe248c86d8ad9024a25ec03091d50ad901de02082510afa001c57489d915a201dc7af8a9480ef0e3403b41a195662dfc555414f834201340a78167005a01041288629000e070c2698c2b09364d1c37990ef04aa2b6c59a8a92838700b4379825515a106860a787cf1551053e0b3802d008209442be804d0c52053c0d089cd1be6042473989231256309c47688d10b4a168c2f580d108fe14640e186af07622a3c2d58393047e214c1948384838700b40208251009a18a40b3857d029e06846f9892311da17ac61385a30a32169406c80d1191e39cc4e68007138e2acc4778df7065217847af9027151d06860a78167005a0104128804d13c61b0c48a414f805a0104128859914ee0c7c1e9814f02ce00b40268629076239ca0a7ca77138a16640b3802d008209442be804d0c5229d411880770a8e2a1203bc31f08061a448e1820911de222c3d4888d288e135c44d892312a62e2c4628915095e09d45d492f5056d00b62cc802d021e237a016c077136225044d68919135615f4016804d0c52168c3798629000a315404e86570afa23b42f5851b104a1f9c15e85ed02e21cbc35780290936087401b8ed30daa21ec37581ef0d4a223c05283c5029e070c0fe4077809a001432b857d0bbe00b441285990c52001c0d085a3093643bc87e807f00ee0ecc71781f287b702a40b7814e8343001432b857d104a18a448a891911d6267c04e87e7057a17b40b8872f0bd6146c277880b100e14ec0d087650dfe153c2988e44805b3854128804d000a195c2be88250c5200b44d689ab12323154476809d02661f9c2f585ed0a361bf40b882bd07b63b5c4ec826f0d22238c4478fc3063e1002016c04d000a195c2be88250c52) (ReplayFast.packedGroup 6 0x1cdc75e446984a20f341d58b0714362a621e9c73907f2231a0d9cd891611028e0518c5f03650e0e62f8af286670f4c58142b788363d9a159c827235907d656a81f50f5a15141288b07056e2c241e680810f86261c67781250af22c140ec8b0113c2172c1598aaf0f86261c67785cb190a3aec4c8894116a6262464b8c5504ea35cc085831f111a36e421183bd0612221482b42b3824a094458387b50af22c1451782b301e60e94acb8a99243a2b0c6868b0283eb094458382b716120f3404087c3130e30740928b05160246b4585412589d614dc1288b07161202043e18b0908d207d42948b03024a1e645614125930e2d4c4c4808104a22c1c23481f5086214dc0928327155e526c1c18333043e2a646f28a2e8a53261c5a9898901020944583846903ea10c43488529158604945578333064e286c1c18a99145e085c6f2452988d21e640fa446983ea10c429b86ab1602094458389e1161611a415182b716120eac4c4898f130e31545cb8c1d177635dc63f87650cc23e4c393816b0e5e1d0c3f28b03116a0ae433c43ab81020eaa234c53703ea10c45858ac30a522c0c2958251160e2c044f087db010211a43e086610cbe26244c7898718aa2e5c60e91250a3d07d629b8b0104a22c1c4f0853116060adc58480810f8226244c7898718aa2e5c60e81f5161638142a18aaf0a8e2b0c88d8f4d224a22d22a3c2a30ebe2b522a1c251160e02043e08987183a2c04702898f172e262462a89e122e6000c7aa8ac3116a19846bb41f583ea52ea29bc251079a13ac584453184a214c41e68543161114c60fa94bb0d5600741288b070a522b0c1518f1314020fc40c1874d05fe178c03583631f3623045574529961614a4295c2b7161114a61288b07010231040408251160e1aac0018aaf17ba261c5a9874319c200cc54c451f98aa146688d88b489f73c4c50081b7030600620fac1f50eee19ca15bcc5f15a907d632886ab003a09447d584cb03d607d427d84eb16120f3415b87250abe1444297825116120f340408b070f5a2b0c32887c3056e262439280030abe2abc8d78df0856f1cbc5618b0104a22c1c5848081118e422c1f88aaf06ca2b5415b83a507462c0c540885f153113ee40d867289d7287c56a4363a44a12f436d821f06c6186a273c4d3059a279c2b944e582ba179a268cc1d1c5d128e2698699131e261c5cb8cef2212391c376876902b111a61288b07161231e45ee42ffa81a15820dec2ff037a159c00a436d863e4212069c08104a21f14583407185420a6c1b680150a02034c038445f84a2339c58344578a6e14aa22ac4431339012602487c488a32a045178f451ae5113618c83a308e1112639d822287e7033464643d380722a6219dc251160e02043e18c850fb62784580897905550cb60768c6905f902061288b0701020e5454c42738c523aba040c251079a0fcc1c58b070fb60cb4579897904e62c0c112839715aa2a040ea83d31312309c62a87e70fc60fc4397933501021b6a139c251079a0cb45798b070f7e262462a8c27191e1f6c4bc83f307161f9c1f88ee50b4616a4066827320950cb612883cd07e60e2c583839715aa2a042a4959701e62c0c3df8989130e323c62a88d7183a0c64224872f01560cec3f383f12816183419687b30f6a1d2c4cd928d0b7a141433d433b8e5e565c561832704a20f3458087e11a162c2c3bb833b219e1e72224c0f30fc61f9430983f128160a743da81fb1c0e16f220fc69104a622d21f9c3f3155d103635d83450fc90fce1288391160d0f4e12887bf160d0ede0bc884887631a7418a431b8aa2208c18d43ab84a21f0c58343699606010458e433990461f0c4c38c7706370b3419c821c8553110415488e685fb03b42fb42ef805e0bbc19b816307de46c4150801485f732140d0800e85f326244768c550c323c7435b80b085831d2c4a142b78e5e1d3446380f523410aae49f899f135a3aec34287e30fce139c29087a084d31e8c34780df98aa23b492c405b95ba037c58f8dcf0f02016c22384f3159611242188301164a0aac347869116321e5c3a18aa10e4e1c941418a470abe155c6358269273e292c55b42ab80822b74223828189e62c1c2c182d5048323bc4918d5915d9037e0208b0715ba111c56584f31b9e15042188b1113e20b542c1869901be317c5928fad048224c44af83ab21b205a42f585ed07f21f7c38684f1029608743b582cc848301045838583088e13cc44740df80822c1c2c18add05aa111c56584f31b9e15042188b1113e22bec4bf88ef0f5222bc4478e55288e248c45983ab08fa172c13a824b21b205a408580df10d221bc16682f10502090415c886081bf2b740208b070b060b5422384f3159623bc49185cb02162c4445788b321b230d4443843113e225fc44783ab1bee1ff415580df136a0fdc41542ab92fe2bec583858305aa2c444f888ef115e223c6fb8923186a22cc1d585cb110e092c86c810b05020fcc06f405b80b60aac34c8b1e8557016c56e845f088e373c3c0869116321d0c15b405b95ba117c1f88041160e111c6e782ab163e1e042c1805b164a3eb415b872f0fd60e244cc42b78f3a433c325405b9872107402d850124e50aae0208b070b062b7416a845f088e13cc5658dcf0efa0aac61c875b0ab10aae1f88b07086227c45928fad111e0eaa136cf0d24f1)))) (q (q (ReplayFast.packedGroup 6 0x1fcc12e881b259210543d58bad1f21028e37185cc81031ddc40d881f0f3a1eac78684570aed012e192831480272b540258b09014601cc0408af300262abc0608251160e2c045858827160a1a6424a40738816111c039881d1036332c83387891e4d028e0258b09070609445838013155e34a40518b0315ca12b45808251160e1a445618013155e27844c48c8f17a2082c10180b70166212c42685ad0b423a7a05bc98719de26246138b011bd619f48c740b38d2226246478bd10412263c6878c97184e12b40598047073a54dc24388cc81671a444c48c8f17a2080c1058d61131e343c61384ad09da13a429084cd107a198c31588cd0b4d028e0098aaf15860c840258b09160227840408af322aa1d5430987f3180630e45d68539085e2c1434c88af11de511c458895309862b942698f79093e05644b2409b8dea42a2040c04b18be2c22025c013155e09441e6804b1586000c4c483aa809709441e68b0700262abc58089e100962c2c0698989131e261c62a8b97183a3d547028081160645cc7a788b481032c040258b0b0136198412883cd01462bcc0698987183a2b947028013155e262462a8f55132225044c78b9718da020458389e103be0b440598bbb086202dc54c86f5024a2c1409191190445049609286a30e860c2c25d84bd066e0bfc0ab8d7e816f0b4411f815f032e1bbc11184e1008a18b427a868c8167004c557831f04a22c1c3b288050ece526c5828a990d461d0c18c86f50e4a433c3cd409b84a20f3402580d3130e30745728b0b160238140098aaf131231547aa899112822d4c64b808113c214ec80e845f063e0b444798222809709441e68081160e004c5578b0113c21f0c4c48987132231545a98c8b12820c7c05b8f550166012c04d81170c261f8c3f386890d0a0ff417a8521119d02ce2c385850cb219742e181551c19026e05b8251079a2c1c04087c31322322c4c38013155e2784025809b160a2b942518ef88097161c2c28cef16a62c044f08a8108a22f8c90f8051047e090c0aa88550096439a04dc77723aa028c57980b70af2004c557831f088e09441e68081160e278457280b309364cac2db85bd07e204d404d40b780262abc18f8251079a2c1c04087c3130e33bc4c4844712f62c14a5d86510fed028e0d98251160e2c040098aaf079a02048ee8989184e18a462a80a30b3227843f383fd180602da0d9c251160e020458091dd131231546138629079a1f8c2928dea816f309c47785a50d3a1a6c33140a386821f9a009c1e703b62c240d98251160e02043e1898719de028c58280b70eee111c00994bb180612143288d731501004e0518b05024a079c00987ab04222d5c1158ec10e8603d4109422b880a1eac39287270aae142c038808516924e7c13841df887a364a02bc2bd11ba243c4b1840100ae05e40bb81df0e7d079e0ed8b090366094458380810f86261c60e8b01158608ac0f38b0a84572b0c1938251160e076c5848b01036602043e1898918aa449461380a313c208ac5798979180609cc6f587e3238e0fe412a422b95860c9c00987af0f56076c58481b304a22c1c04087c3130e2d4c0518b05024a08ac9b88a81145e2e1c1c28431047e113454c422b8eee1064972841716d23b0422b84d883cf3d3c70281e68027004c05b4213880a0cc41b58367074608aa108c40501462c1422a8f130ebe2d241508071091605740a986a91f21079e0ed8b090366094458380810f86261c5a98c1d131e2e5c4c48c551602278489280330a3e0cca0efc5a9095a096205bcb0b03b62c240d98251160e02043e1898719de2d4c60e833d16023ecc6788d0b06762b0cacb8a81016e1142009c1db161206cc1288b0701021f0c4c38b5301462c144f091d50eee2b0c40d8819064e10c400986510806150442b41db81460adc58241b381462c1412883cd056e2c22051c251160e1bf419e8b0113c206cc58181df0f7e26244c38c8f18aa2d4c67780a3161202040998db50cfe14ac27589790c5e0fc40fd829d109228bc1938db9070a076c10840a384a22c1c0d98b0303be1a4c37e80a315860c9c8e992cf1805077e1288b070dfa0f3458480a3259e01bc5618c031a1a2a620d9c1b30d5e0944583833d1602278404083cd075626244c7898718aa2d4c67784eb03be093c7748ac3064e44941e98db904de225c10982110d420a2c12181e6842344941e9821d064e215418441df95ca2a6412883cd0756261c677898f172e262404081df042208dc15487a5064e2b0c1f989fe855309441e683ab130e33bc5838b0104ea02042758b53131231544f08db906122b0c1f98a811d1e28bc6b98b87099e45a432d82a887e7101419880810fb6094458383a52b2e0d9c57989791c150c2613a912507a60c2211bc251160e2c0404083cd09d60eac4c48c5513c21e9c60185850b0e21541de82372b2e2b0c89283d3043908de12883cd07562644645898716a6263c687808116022a045178b87008a45a487490e705a108465a98329046e1a8442c838511de0a2c29441df953209441e683ab130e2d4c4c48081067a07ec1f98211046e077c1c288ef08d214a65178c032b2e2b0a108c251160e02041e6852b0d5e2784294821110aa2242295c7390572231a1f9c251160e0c741938ac3080a45b41b58a81145e0fca294c251079a386c1d544eb8c5a) (ReplayFast.packedGroup 6 0xfc1f283d9000e00747d5802f076a2ddc00280130e5e19cc69f8569051e15ac4d18941147e2b5a048c02100ca1c6c044803f066e0cc4003801d1f5600bc03a872f0f66004c7c880f10122001c24c85b30055024600384c90ac620840028d3f1e823cd4147408980ca00fc1f283d9066e0cc418e87b3000e00747d5802f00260a8414d80ed143e3b6403a812d0ce602442e980c5013e16cc5de8187037e005428580890e49027e003803f0f6600747d580ed00ca0a6c017833707b202442e980c51db219cc1f282a1013e16f405287250a0a142c0368dbd0955029600e8fab01da027c003803f0f66019414d802f066e0f6419880910ba6287c03a812d063a004c38d80898ede13243a18f5f0b06395404489c6813f00747d580ed00ca0a6c003802f007e1ecc19b83d9066202442e98ed90ce6287c03a812d000a0f9418e8013054212dc2d78491091e2cdc0368f5f0326072c00a85690ad61e4c238838b0b06261404f892b1906234449f8385147e4ee2048ca1f000e029425b8b37012201b42dc818b0fa21e4423a40a58b6e28ec29e852f0e49024600384b7166e01b483b87910fa100fe003801d1f56019401782a101da3dac5b68cdb0e4602441f480bf014a0bf42db85b91b0214cc01f80430042213c76c80eb0ce615a40df84aa814b008403a812d000e00747d58065005e004c5b68f6b017e0c24048868f01da02940658a11171a3b640028113013f042404f8a76822701d409681570025029603a812d000e00747d58065005e004c5b68f6b017e0c24048868f014a03b466d8101022606ec0ca882102a22d240abc1bd0c3206d45584151800a34fc2c185cb02ba24a4493892b06520de41b7843d172e21e48648ad902a22b4205fc01d01220fa41f880071f562db434780ed1ed6019401780130536184c7788075017e055c06581011126208400281bd1a7e0aa43f341bd800a01d40968013003a2d240da89cd26d21d8479284c4836b0c7c0aec5831ec6172a0abc065054202fc2558007003a3eac017829b1de202441f480ed1ed6284401f85b1171a3b640758673037d03ae003846b0fa902fe003801d1f560194017829b1de202441f4819100da2db439180ed1ed6023405f8a11171a3b6413540bf81da0cec065409180ca001c00e8fab16da1c8c7b5802f05420a6c0ab815d00da005405f8535012102fe003801d1f562db40768f6b0176019414d815700da0a840ae80150e4600bc2de85330123010c2b4885d0ce500be150829b005e4b7c95480150abe46c42ae83e51a9d019600e8fab000e019404887b31b1e0cda048cf6b02c60fba032c01d1f56001c03280911ed602ec1f740918122019400e8fab01da1ecc19883370e5a12442db85d3177a3c2c5c9409180ca00748e080bf1d823eac6668727244a4b2496587b30d5202ec5c640658122019405fc53d0a5e1ca2032c01d012247040324091803a3eac07680070b7a24242fd406580da2d5c00e806d1f5603b43d986a325b219342fd85bc803b02fc00e83e3000e0f847b5809101da058c05d8157036a0194760872901d614448d7852f0b7903ae9d5855f176902fe003801d07c202447b5816301da336c0ab80bb07c60f5c22a942f0ef23d7c76085fb055e1ca418885bc8123001c00e83e11ed60f8c65e86ab0b1a31ec03485610122001c65e80bf088e163450f800500ea007463d83e10c0204d42bc814308622efc2778fb30be624c447688cb135635dc41293691fc6025c541831f04622e1a05fc01d07c6001c65e858d07c23dac35581b500ca3a942658cfd2755007600381bd017e03ac65e82a31a3200746ca8ea708aa0084427401d81d6346400e84091d8100760758d1916d61cbc1f882a30d5600740de843106aa4f643c084cb19f90d5603a812d000a4e447a540eb804203ac05f810585ea01d2075c0ed017e06f40098431000e287c22a844700ea00141b18d6301d61a3c1f892cb08ba17e4280867306aa041441286191d690d8e22a80071ed61aa428583df0ef21cb2075c447037a111422a80ed000e0cdc6b183ed05361c8c38f80eb0196044c0038fe2867703b408985d31d120c22075c0eb00da09ae33981058aea4d4a05fc00706623dac0828405285e346405f8a10820b06f4009810500ea001c218826b0f6215e407686c71a32103c638876500ca113c0028c23135a26ac70b88ed1d82178c52f836309de04b42f58619094909ae00383311ed632f47be8eab1422032c0dc833b00ca09ac14d83d520c109ae08d872925424892032c26b00c90cee391811b244a14bc29685bc837b001c2c68cbd0676163422a87530a1a18e4954861125960a6c0de83ed0f661e2a19dc02f008210c49d5845900ca0cec69b802f0ce90cee02080050ce201d430992a927224fac3f683f10fce266460e816710150cce29186be849324d4124430981da174c68442ff8ad2005217ac01115510aa64cf8c8313d50a3e78e8ad684e700b41da42718b6e23ec2de40e181c20d4212ec061159509560028b2684a313dc2788482846f088c6fe422b8eca08463a186a30e4e1c94867932683eb1aac5e940ff81fe24920f3d2850f05076e62286cb1a5506ce3d186b519ed02be14780ae832f03cca05413583ea03b2092c7f907e24caa069c6a51d8903063fc8ccd05363bc205bc81b175a2dd2059c7770e8a)) (q (ReplayFast.packedGroup 6 0x9cc00c800715ea2ac45878fe3150603240088061000e025c0108a9b00ea000c17340e384e6004c06480190022018457a8ab1143e160c03a81670006248c6ac40c9819209cc57140c995ce00640038fe3019200440308327152a29f4084839301c6004c4eb892b11a239a2071c01100c20104010800500ea20940f140c98fb20062062c4d30b06395205fc83501190066010807505ea008403a81f70032050443f804e8033203400c402b8082004a00cc019004201d40088061005601040b380c9130a1d04491402b804200ac03a402f95a244d456c402b82ce34fc0174019804200ac00c8d3e805700640038ddf00ea059c015802e814b320c155402f800a004461889811c3e00ba048c35d040100ae00383ad0bf200aa046c2950c2e17ba044c70d03da1c2a026c65f120100be0088061064e2e0c8378ffc8033004467e8777009900460468011004201d40b38089005a00bc18f8019000e024454f8a9713923f8c54a8a75035a2fc402080051906027e4d6835913190246044802100ea00b418f80190122043c0098af9065e2b8a048c08d002202240108075005e0c7c00c80071fc602445438a7d0d3206b402082570009024600880071fc608fc044838d011a008403a8167005e0c7c00c81091e6e2fac1c2835b15d6232c4bd89ad01920104002883913190236008802100ea00b40178089063e00640038b0f15ea2a6c34c8fe315ce245c5414011811200441da402f876a00bc044c007004201d40168089011a2aa469f8ad31bbe010409e8a930192118c568408d8112008403a8167005a00640468261000a456441295970b2a2c3c541904115cd02360038f5f0112008403a802d26d22ab4547804105ba1d8403c4089804201d40168019000e02247af808d156a2ab454786991fc601e43d3889e811b001c7af802100ea006419882611e1e10141d38c9900fe00140fd942f078e02ac9f683350d76251463a843108e60fac0d580648113008403a8167005a00640038aa915a602240208005126e2b4487e8a7b135a320c5f8408995ae006456d89d5004201d40b383c10026334c2c18ad11e5a32c44918c5511da4bdc2f6873702da22aa03bc1eb1835019609780e28063199c146402f800e3d7c008402b804207dc03a40239cea29ea00cc019021e004c37e83c1000e008403a8979005a277457a8023096a2a5c301802f15ee00ac3488aad27ca0c7c1c691d5000a456423682d907fe0ff43808c8f18aa325c63188ef181a23842c5821d00b2229417888f710c622542588291006214ea017c02100ea00b400c8023096a001c351874300ca001401787650e4e07d414d807f045224ba032c023000e4752017c02100ea00b400c8af5021e1bf42368825100e26ac62a88ed005a11b43578af513ba004c60180368057008403a802d0032008c25a810f06621014787942f27da046c1f386cf01f2060400d8c7b01c9008e0108075005a0064569401d95a6185456b40198ce2007401580ed140216347898183003202340a184fb026a15e4011807500ca00bc4d38ec114be0014096876509de46bc2f9893111da385c4d58807104a43bc252406580ea04b4015858d026a00740768a011e26060c0a184fb054615e40118765000e1d7c40e800506c226ac4768ec100ee17ca017ca011e26060c124402b8046001c65e802b09ca00ac00e80071ed61aa41f280650e56124401791c119f500be01580071ed60f9435480650e5612442828cbd005e0cc413886710c99019676080230056054c2f3402b800e32f4011801d007e3dac198802b0e2e0fac169921100ca12dc25d806d216e08bc0c6877b0f121e1c2dc824d0fa604c44a840658b7a16dc0c688fa8057001c00e8023007e3dac65e8065011200ac2dd85bd0ce20242015c4b7005601b2048c007005e3dac01185af0c9a14140484089800e32f400e8023007e00bc00980651ed60cc418e86a908f62ef42e9867100ea04b4044829b0e4201b428a84b70ede16dc5b786130eee13243b280071fc600142c180750f7a0d8469f89ad1356393c7298c83111e23b415e8ad90ba217b434b8371021605c424140898d520fac3958bcd092216da017c02f16bd0196003801d004600fc3548cbd00ca063c078818705de031404440918ede159426d4065800e0074011803f00ca124439091c10b7901960118777000e0074011803f0d5201942e980c5197a1cac01780131ed60f64a8d8765000a19cc7d980910ff2064c03a81c10bce072c1b08d3f013e26c2048c5af03161dbc0df8565095501960038cbd003a008c01f86a90e5600bc2dc818b00ca02263bb8673037e179a032c0130046040408887770eca001c3ea8005076634fc6f1403f866e38d46b1402b8f660cdc24894ac8047019401f83e507b20cdc3d98007003a3eac01782a1053603b40118725166e1414285806d095628dc2e980c516ee19cc0df818b030e16f2011c0230122136a011c06505420244255871b0e5e022401f83e507b20cdc1988007003a3eac017829b14a6126425b806d004201d405285af031600ac076800710fe013c09c81bb1042008c55440a5814a072418640a58026001c01580070b6604b40c981c10362208469f828f1346027e4a08ca115ad02460488089007e0cdc1988065053600747d580ed013e123c2de8ef10209027e032871b0112) (q (ReplayFast.packedGroup 6 0xa3631e801285031904009427f8bfe004a0adc15b002505860b0801284fb18ec00942738a06004a138c63f002509b6286801284d7143c00942698a0e004a130c5930025095e2c680128003000444a40bd817a30b2128c39106d909361ca86f6849747dc1dc42498fb634c2120c7b30d9108de09e941c84631474259422f8afa092a116c39f1a39009601286628403290c18241f98cae1baa0fbc02910d5009e013886483e701ac8c041ed8f7e04420f5c3310d9d078e4dd80b683a70a7c12e41cb97ce043a0e4d4b1016d06f621480fc83774a9412e41b5a84609520d8cc37022906b660c811483573ed409641958c12004a0c9c61100250016002939680b7001402d4191800a17c20c7c00527d10636002827e8317001416a4187800a144a0c1c00507110606002859e82ff00142794171800a0d5a0b6c00509bd059e00290ec82af00142154153800a480a0a8c0051b9d05060028df0827f0014a2b413d800a4ed209cc00526a104de0028e3c826b0014a524131800a4e0a097c005077d04b60028aa0824f00145884115800a27c2089c005163d04460028b24821f00145764105800a177207ec00515f503ae0028ab681cb001454440c9800a1eea05bc005163102ce00286fa809f135407290f28083160c74b4021800a013c05987770082004c0648add1632160c34880b70e5e3b0407580fd00422adc3218aa081d7001414040b7800a013c05980c916321a4402080130b060b5405b84f3048102de002804f0166032458c8add0d220104009858305aa1ddc5928fad23aa03f43d58ab70e4a0c7c27788af116617aa059c77701661d147ee87f301d6107405b8c3881d73f74075874501661ddc0208191084a0b2c162826d252a1aa469792aa81d71d14059877719be1fcc9029197016f02dc29792728193001402780410dfa03ac0828ad915be529466980c9000a1a444ea804100261ff4911831f06a63af43e083ff07fa1cec4c4898f130e087411988ef172e2d4c4b6870f04863c5c65785531ea21dd207bc4ad1d3d03260758105009e2b6406480050082004c1e08adf294a334c4ea805f0c8a1efc4c48c8525ee3aec07b410581d603241e0804f0082004c22380fd297619440828ab9139a2acc30c88290f7e26246428c5525ee3aec07b87e6820b01040098583020230dc0828b1b1dce52c43e18989130e26446428c5511da4bdc67789411d760c0c2f5851b1ab22fbc11b8684820b1a4418f91d2820326ec2c186911c0503ae064804f0082004c5868ad701fa2ac418f80ea81fb1ddc8ea87ab16ae111c7d5804f189e084c01681811d8103260278041002603245868ac501f70c9c075c08115cd0326064804f0082004c07589d1159a0a7c56385830ca61a443df8989190a474c62a92f71d760c7c60a80f78e761e82075c04f0082004c07588291376160c32980f681d701040098583009e010400980fb0ca603aa07dc35f163503ae3bb804f0082004c30c80ea81ef1a4431b40eb8082004c3df898911da17b40a180eb16361a4407d40eb91da17b462a8269182a0f1447740c9809e0322072c1270ee903260208013000a529456c8691157a0c9c61040818d22160c5f484d3010101262698048810323bc116407f800a4b5c56e4071800a05fc565404f809e03ac03f87770e8607d4351872500e20104223864f189e52ec26384f8809f013c07280c90d461ddc3a1872500fe010400980f70dea433c0408a470db614b4a2680eb297645349cf843110323e9403687af1f521f144c38b5319de160c4c2870517c60f0a040c74300fe0bdc176808081ef1d0c35186d71ada0c2a027c6a30eee1d0c392807f219e1f1c35187770e861c9486780e500fe1bd402780eb2976530427e914d273e1e7452382a508ce1b6c08a813f289a16cc09b40eb8eee1a8c3a18725219e4c9c03f40e58d461ddc3a1872500fe01042af808f235e03da071c61915ad032635187770e861c9486780c9000a2bb4277804100260b542c18d590866025a064c07f0e861ddc1809326812f001402080130b060b545928fad0bd501fe3a182e280f3001456e4075893635e2030c33703a500b639380710e4900862238409063254c45bb4019800a2c94594939d26f2181c2e440118efe0052003c00513e22b2c58f814d02920942002c00700f2032400880610042377c03f8041000a10dc04b801901c607e467a8a9a8033025c03f8041005a0324002801100c210dc0108075003201e45318a83104a33d2071c0970b56032204bc07f008200b406480050022018421b8019000e01e45318ddf0042025c0fc8a751536134c084892c812f1e8c03f8041005a0324002801100c210dc0108075003201e453180971506209426984a11955025e3d387a3122e032203fc013003201e401680c914c6001c6ef807f0b0607cc01080750192059c00880fd00c100b600c80790192001c010807f1bbe01d4087802d02ce300c57b860316b501e600c80790042010408780071fc63d7c03a800501920044030823526d220940fc8beb150501e61398079155a004403083210192300c7e58d59124625ec477800315f23cc43dc807480f3008404b87bd01c6095400c82dd00ea001c7af80130192004403085831e5a248c0018079151d038e04b8013019200440308437004201d413e88250ec233d204bc01301c6) (ReplayFast.packedGroup 6 0xc1fb8d75234e236c4d58f4b133e068c142828b0512202463f88bf059a0b4438488691122223c10785bf016a03820c4c1cf18b505463aa818f029a05440c6838b06321d5c0c4414d8e5e06340c783190dea1d5466187570e8605ac0c8814d061a049c1c88ab0861b06d40c8816b031a063c18c8131061a0e441cb8ab906b727348d587bf1312263c4c3899118aa25745cb8c1d1282048c3f29099236e3d3c15884fe861b04c41c580eb02220e3c07281cf06b60c341a3c431086e11bc965825c861b062c4058f4b13560fc41a383f718aa2cac12e87e301fa056c309830c86b700143c6414d8a821cbc1c5802b01d21df41c881890f3e04540888431088e043c2b5825d024e016c30c8f1d11b6469c4d0828b050a0a24003814d02960b440b8849d0445004618c92311eae00421acc987183a195c30c82fa86af09a40ca43558eb632e461c821883570cf41cd81aa86a311541f4433b82c60a52182c69f06090cd621e82cc865f0e3c07243058d42009205fc5830b5502960898699017e095401580a5018b062c062810e85ef1bd418c86b30da90b762f590f70d110b4e1b3836b044a04ba0eec127022a062c23b40bf80f21cbc19782d30e5e02fc05b80a505ba0bdc182811301fa1ff4184832f1dd203ac002812702221a6408a8335135627cc7028f4f087a0b2416682d112160b5c93183ff01ba267c4d088bf20ea223c4b083510b7e07746c543358e6e1ce408a8c5512f6498c16b82230b5a0cd44f98e051e9e10f41684335935a385c78b432f80f2097439780bf016e029416e82f7060a044c34c80050ffa03f40938309065e0444314803901d604e47a483f7134216042bf8e5325162584330865f062310e4188432f8e5e0512188c2c902e2242c7974309828a04f2182c1130d3200143fe80fd024e15f432b8fe71ff204f4169843704b90be696387f304e24b2217bc12d02261a6400282dd01fa02942bd8e2085c7000c83542dd85ba04c409382db822600148d689ad1c2e1a6466e810e85531a9c770403185c200c214bc6a509761b520e2c6f5044a33840ed86dc82a70a0417140a580f205fc3978f27063e03ac05f80b7014a0e94774812d02a603f43d387a5024e044c0888629090a095409e89131d71054e0bf80a52b2e0c7c07540a58f4e0c7405f80b7024e1cbc072817f063e03ac20280a502a6184c0e2829705ee0b6214bc72f017e02dc0bf831f01d602940a98421038a0c74a3c82a90e5e02fc05b817f063e03ac0528153038a184c20280e50f4e049c03585390e260bdc81641c5851e0a340368227184a0a5ca0480d30109054e05280bf016e05fc18f80eb1dd204b4202832b0652039418e8127022604543978eb302221ce40a9802b04ae095409e82db038a18bc16b82f108f60be41f48013052a157c22a42f982b6058c353821f1f360a5c61242db9d6600ac09e82550726049c330865f047e3ae4087895b172e011442389af04be27cc16d8840838b044c39b831f064e049c08a80051c5e394c4d887a11282071436f4153863e03ac0bf872f1d66044407287a7024e18640a98c4f05ef062c17ac1430e3a39d20a9c17f063e03ac3978eb30222049c30c80e50f4e045412a813d0cae0aac6418d72814b0c7c075817f0e5e054c75980fd024e044431480e5014a03f409381110c520c7c075840501ca1e9c18e82f506d6062c16c8df302861c7217ac0fd024e044431480eb0f4e045406680f90b4a313c48c8255027a0a9632b82aa814b00ac12a813d0149054e05f80b702fe0c7c0758ee9025a1014397815317c204420a9c61301fa02fc18f80eb06560ca419380e5016e049c08981150fb61ce439b82a50056095409e8005047e054c330865f05ea27cc218843d1cb205c407c847b033e058a17ac7a7135a26ac48c8e1718aa16942d18c870fce11f433741538e6e38bc72989b10f42250480340a5863e049c08a818b014a37ca05fc72f0d5e054c05f82d304b90b8e138806c85b3046c6cb80768403022c03b820085a73c9c03c40bf8d5e0b640a9872f017e049c12a865700f205163f987f104e230e205fc72f02261abc0a982d9017e0b8c12a800505a61a4c17989ab123a235c4d68e17086e3fe44d987350e66045407582ef0b5a08741fa8efd079605141448cb310ea043a177c6930516080c121886085c701e41908be101d502fe35782e302a50236476895d011a17a42f280be811b23b446b83cf0e0e0a2c04642ed82fe3ffa173c19529c6004a123d0591a8a561414a40bf8e2217ac1458589017d052647688d721b2052412342d98d5e054c16c82e381fa0b7662f807885b3062c093802b0c2a2dfc08742d397c201e2074c0e91551042e34c8769181d037e30f857d01bd03a655880eb0ffa008455a80e910522ae462f807311862a9c1e1953f155503a607487bf01d503a6558802b130e33bc4eb810b1cea160c1e1898911da309c4e68021156a0b4c45e8ab918be01cc5568aa71e6618546ee90d9205603a2169cab101d627341e182d285ab416c00a42d39052160c4c482f90e6e4bda058c82901610006191800080171e9400541198cb60462165c4d30fdd0b1609e93f8855f20a4275402d83ea00b2033c0671d210aa62ef864c8037177c00d42a58bbe191a14fc5df0ce5004e3078012852b182c009416382c6004a147c6390025))))) (q (q (q (ReplayFast.packedGroup 6 0x3c432483f1048d09d696782190047063c0114219a59e063c3e18987043216f488a81950ca243fa10cc2190c920fc496780cd031e091e3e18989192e2aa418f834c8433056c0e685bd0b6e03c4082402395ae1f0c6fc80228393095c0e485b883f339d453c41cd8026416414a41c984ae0b9c12385b6836b113c00d41919ed628441b5418d9d0e01e20c4c1a924d505c632b8dd682d3445c0b8408981fa15f437e80a5022a222c4478ff912c224c421d870d011218840b4416385da09720a8c26d032905363a592d3010905263d986ab0d52319a04fc7b525a603b2034c2690e55011e0cf836701da228c3a5404182b609147c98162801f07e4023818b001e00ac0da818d031e0c640a8810f00d21d9402085e7013e134c0a689ac813f203c218856e8083003c01581b50322011c0c780690eca043c0fc818b024e03ac08a8041013d01a6023810f03f2062c093800f005606d407581150082063c0348191000a027e269814d013e04447938148829b320c70b81890b9d01a6007802b008e063c180813d0222043c0fc818b024e06d407581150082054408b818d0716134c03486f50392073410c893f133e26b475d9173029a32aa10ccc831c2e12042e741f9831a07e413a86f5043109d6020800f0056063c1848047021e1e8c0c581b50eca201c4d68c831ab107e634881c883130ddc378400f808e063c0078111060206440a3c6990311003e0c6818f008e03ac18f804102a2045c00881b504f2049c30c87db027a19942c18115001e320c13a8147135626c462a88ed03f24bdc4a08f55060600dc39d9078801f26b433287db024e04f430c8f4f001d09e6023818981d60c7c06240118632008422580110dea0622122c26b0d521c920f8c43d0ee6091440041cd91c221dc6e0414b8486218a034c3190f360c04088831901d6433c340806900d615d40e6825d05c61d940a541cd863211540a5856f0bcd052e3948f9103e21a8c18782788293063c023811104ba063418c804102a20e2c0a4847908e207340e54149808e049c0c78111032206d400280a5022a01041f88145086e1a6432b82f31356235c4ae81491dfa052c04441cb88c2443c22d87fb1a9a4c1a0dec7b30d52058c1f641a3853652b422a827f216d0596136845480af3c5c37486e7048a21d2023c39101d22aec5588827008e06445e487bf131e261c5cb8c1d05264ef2023c18d072203a455d81a307e20e2c0a8818f1562209c0208117049e015c0e486f502ca2ae43df898f130e343c60e8e051e9e077c166884b008e0c2c0e5849b09a613a202bc6fd031a0e440748abb03460fc41c58151031e2ac441389cd00820a240de87bf02ca26244c7898713222ae46138c5505d62e5c60e89410c524a4c7318e051e9e1cf4166821d07f6015a144c39101d22aec0d18151031e2ac441389cd022e317c3df8ab91312263c4c38991190a31541758b97183a25047318f4f05120a2a149c37310110a2e41387e30cf218bc15c84fe85132ac408b87e10786003a142c72516ae09a40364219831a010414241a38512072410c81a3072227340748abb031e1dc462f8ab91562208c3df8989131e261c62a8b97183a1f943f38f4f0e7a18bc45a4289831a1bd4020818d04321d94142d231031d086610c8987183a068c1c880e9157601040c78ab1104e2d1c55382851572102c3fc8d6904f90a161c88219130e30740748abb131a2ac210cc1a304320e440748abb1bce2ae210ccc5f031d073e60e883f1dee0b420d1c1bd031a0e440748abb008205440c7838b039e2ac4413816503462ae20b2c319156203a455d816508f2184c0e08f65028a114c55341cf872203a455d818f1562209c0e78ab908162a9c21b83c326c5073e0de8391156203a455d8827034718a43f3839101d22aec4138e80816b201c1498684808301041c88ab1008206341c880e91576063c0a8820f1572208c4e680b503921cbc08b824f0f7e26244c38359191e315460e87e30fca238494986130c5e06f412b81a30936073c76081910cfe0ae46858848839f03c42de41a38d721b0434b82b9004d053621e843f09fd01060c7818d02a2083c08883190e5e0e2c02080210e8e3b040da813d039e08641a383f103163d2a020c14d031e06340a8820f022203ac18f838b016a0c640e48191008211c41f881a327b5010605a81670322049c0a6818f031a0544107811101d604540e4872f08620a140c580410c3200ac0da809f1e9625241a286be8083049c0c7818d02a2083c08880eb063e1cbc3f18041133200ac60e8cab03690a1602d813c829b02d40c68151031e083c08880eb063e1cbc09381a3029a00ac010861902ce01020a6c1b5031e06340a880b501d60c7c0d18127041e0444087872f029a0fc43f2899f1332268c6418c1d1282062c655843106ea138c2e781c109b905361c5818f031a054405a80eb063e0c640d1820f022207243978471043210c4760819102ce27cc0a689aa841f0c641aa41a38632068c1aa813c834700ac010818982ce03120a8c815065e03aa0a6cc8f18aa103205ac743032202d41cb8391156203a455d87551572208c661816b0e5e0d6a070ccc3039e102423940b5829a1abc0c6818f071603ac18f838f01ca05440da83190eaa330c3ab87430222073c1a38191026205ac07281150e5e093c0c4845504ba) (ReplayFast.packedGroup 6 0x209c4194031801a0c0405b8167007603f42bd800d0602044c05287670316058c7938043041e00c201dcc5f001900c6075800f01ca042418f80fd01b615ec47787a9249200ec49188c5031210dc7e28fa1069a0ac4018406f80de0032138c827003e1efa0d1c00f0f8a007c0d18b0c803f209c00f41a395621a444a34153961a2b1c4138d06828b00340a2875d1972054c69140678d46068c136806684334d8441941b38afa185415a418d9cca2a0a0b0c26b032505460a8829502c200520c2cac5158e2b045c28abe81973e1c065400d801a01e201dd2010e19008e613827f215e1f22006c03b001a03a40158023031e00845698adb063e024e2be8d9e805f318c1d888ee804b00940d9834e801b01e401d8021007600bc01582190afa2b6c1a48755157a0034232818d0f8a024c4c4409b8d320a22017c03b0042010c01d92d10c2600ac0118abd15a615f4193802e80874b442088331189232e4a3c818505b1007e30a86570afa26244c389910342309c4768c1d1282007c2d185eb0a7619a423f858e807701e4570803b001e010c09f802313aa2b4c56b801d155215f432b90830f860c7c4198989034223bc13f869d0d361f2201dc07915c2026c021813f004600ec5698ad7003a2af42be829f08220cc44c48e3b130d00ee021813f0d8a00ea04dc07915c2010c0118ad315b21d6456b4043804609f40218271082604fc55e809b0469010e021807884e309f43a2827104fa1d1402092c91a32098413c828119020a840de93ce85034b241f5829b05021fe213cc74500824b2413c8193053609ac70e42658aaa0992138c27104d209d452f826084f309e414a8281850201b2021cae1027e008c149818f048e1f0c4c38c1d16a6010c6188f3315a62b5c56c8aa9157a1a441c0904d1e9a38143c24043804604fc149818f0f86261c60e824704fa2b4c56b8ad915520c7c021843d087e0ab634887c3130e30744c48e051732474c2df82d080871d14404880b0eca194412281f500860a04138806d050a4b2414d81bc852709f409f82931862014e0298ad685271d1402084111d66046c1408271281909f613e8078803f189c00f427f8afa309c13f427d852609f45708c31027e00ee01d8ad684fb2b84149827d053e261c60e813f03dd0a7e3aa813f0f864f5c1c5818f031a4a7c077853908c90a4e56d8ae104fa1d5409f8293031e1f0c4c38c1d286a0be46184293827e09f43aa876705262af49ba88e9135a2a4c6428ce1044a4f5c3d982c31bb50a4e13e875505f10a2e5d9898e84fb01e413e8ae085132624477898f172e261c005891d117a1f3213fc8ed0b4a0f6c8a9427d84fa04fca6e427d827e008c56b865f0cc20f1c4ea8ad315b61d9c3df8989131e261c5cb8c1d277a50d40ccc785033109e61388356848f06c44e6421980462b4a0ebc32503ee477c35e41bf841215f434987c522d626241918325191e309c3a786bd037e07da0e4c7c5174226243098c97227a1fea0dfc57d0c424b6a0bacaf90d262bda092c693063e374a07fc57d1a1903c6012834e806b15ec01a40c185460182021c2610675008e02180210045010e9678023005603a402183bb00f22b6c0c78abd06421a645f4404380f24b3c01180e90056063c9618abd06420f1c5f44023827e01e456b92cf004600ac0c78ad10f86270c4c34023a59e2b840218ad7031e1f0c4c38c1d0046195c7c0402380862af457092cf1552063c3e18987183a262464b8c7d0642008c13e87550dea1fe41f8834b03f641a421b943480872b44011875515ae2b84967818f0f7e261c60e804302e2312c11d876508622b6c7d580c10d464b2425e80fe8087008c56b87bf130e30744c78b970eaa2b849678aa913aa063c13e825700861fe456d9435259238144228e2f14ce0b940d484bd059e13340258124811b3a8c575404b8646012a011c07915b2008c01092cf031e008c07492c31e661f044c48c8f192e4ab44c78b97157a1a44477802b18c6257446b899315ae275456d82ef236e34d41f880f10caa1da459c8733011903c62c5837f1075018e1018718808709f43a287f904ea4b22011d2cf0046010c570807901e2095a021cae100f2008c12b910301da4b3c0c787c3130e30746bb8aa9063e018c5f4402395c2008c967804300f203c60c787c3130e30743328f80808703c40218ae081e309f47ee404380f2008c13e81c9020a4b3c0c787c3130e307402185bd222a06543288f8080874b3c0c7827d039216cc0788cb91f0209f41e1956306420492011c67115c201e4021827d1de20ab430992cf0046045c0c78c0913b646d440282e90f8626444a08aa915b62b4456b81bf03621db40d0901f0d120b440ba8222837f063c60489db236a20143e1899112822aa4568824703622b5c0d0901f0d1205dc4674043a59e08643a287f92592105403c8275053e063c3e1898719de010c58a8f2d15e1010e0c787c3130e307413a89db236a10c43b28fab03ae0cdc0df85b90b7a041488a85330bf60a841ee8043019615a416a41bf9f56039c0df41d78d52141439241bf820a075c7858bbd22a216dc0df91150a6617ec150804305fd09d61348013008301040b085e6843301e4570821904ea16f424d92cf031e1f0c4c48c8f15522b6c56c86930d7a3dd439787f907e2091c1a18c2084eb4b3c0c780cd04ea)) (q (ReplayFast.packedGroup 6 0x30740a2869104a633bc5a9898913ea00642c285871dee05540b1ca171ddd006634888ef22e20c940068b2913ea04f400c84930bb5054e4c386910255051e39e87e505721aea095c5831c4503fe0068bb681ef339c20f40db867e21544774095932225044c38c1d1312315478e86190e5e02d2030c061002902265a3870d05622122039c6571d7500ee0b38e22805f15f40174025801e009407e80b7021e054c006802501fa03ac05b813d028d0096006802515ea2ab457e88290f7e26240018ac101fe00340128aad15fa2bdc57a882915c600ec0108aff15a6003457e8829155a1efc4c48c5522e63d544ee88e1044622dc1198003158226444a08987183a263c6368c97191e12d454b93e5225a42244f7804509fe012c0d0834b0fc238e2012c00f001a00944f48b1b03c647ec5868ab315d21f0c4c489871322309c62a8db1183a2d4c4a081330fce1f8c37e802107fa236458e84a9250a068452d85a901b6094427a4025804a01ca01ac00d16262ca460e813d1e9e27d49bc803480e700340748ab9139a2ac455d8aab027a18a48ee8307095a03dc4c489871322068439e873b06a61e9c6138c1d16a625042d48a5b02f2088c84282d0804b0094015802101110096006813d0f8626246138c55192e02548b9812b17fe00943e18989173201ca095c7c313121e943d3812a812b003409e87c3132225044c38c1d131e2e5c4c48c97191e27d45948b130d222e640a2831f055a23bc9568661033a06842d68fe90c560872012c7a30d2e1a5404a802482a70034088802b004215f430f80a51a8103761ff863301ba08320a3c00d0af609543488111022a33cc095892312a626ac2498145059a0c7c836888d133e25148b992630a9608720a2c7731bb104ae6478c2718aa2e64477917324c6075a07fc18f096a06aa078c66d1aa24d8a031c5850b0e018a054c3ff06a605ec86e406380b2087447b82f10962018a044c57d063e0492020c15b1d820102039c7bf131231548b98c8f19f2152c10e85ad23a60c940fb8fa30e31010e02187be80e31f0c4c38cef183a124c19c404383fa262201dc00d15fa02ac57b817517ca2a5c84593451581008e0068ade802304244f5400d807600440068d8900450046008800d060201c4008c00d0046106c0088145056e010c03987fd17c2300465c88c324ce022454e8a9b153e2a4453a86930ca637da044c0110046051400682b7008601cc20d8c010ffa230c5f08cb924ce3e9404480a9064e0492054cced03f102260448b0c80e700340118d89001a008c02182b7028a00440398a9d15362a9454f8a971522209c32b86930afa3f0a039c073163a2bfc59180ff159d01ce1ca80730f8a261c60e8089104e195c0958f7302c617544e880a881132bd458780ff1589010e00682b70085008e01d8023001a02241808112811302240158023028d02f618f80938d320312044c023001a0c04011825501d60c7c093809304ba051432b80890225024e049875501e1024e011800d0602008c038c0b702ce0294093814501fa166c0874023801a317c011875501e20044049807100460624006875501e23ccc0a2800f0022455460085830c260fc461c8515017a1f144c48987192e23bc6c18bff209e0d349dd819b060a2baa05ecd9f1591024e01181890eaa03c47998145001e2bd40498b0e8047003462f802280e7054c58e402380460512037c8270cbe1db46eb403d878e0742011c00f001a160c01180730042068a011c0230b06003c0088653007a2c744fc8abb15fe07243e2831f0c2a1d144c48987174202f4704806f184e33bc88091cb21a60f0410d403d807a008e0078011161a279454d8ab115ea1f1410481bf063e26244c38263161e325c5cc8cef0d2a45e40108745165e0fc458a806f0ff619941e08613004500f6006800f0022209c11a87c31312309c01e87451e4e061201ec00f104e1f0c01e801f15f100f600788270f86262464b824700221f6c0548aad15ee2a5c0ba831f27ca00f45f240a9904e195c3e18987183a201c3b6853b131223b430a857d25c6454c2f581a1117a02a427b888083932c745918abb154a06fc57f4089800a1a64044407181d201c455d4189801a00445fd8fdd0a9a30e2078cf27001901c65538827046901be2c1801100de2c7458a8abb1b562bfc5c486150f8a38244c480dd21f62262037c01100e22b14558806f046901c60088827046a2a9c56081ab039d01be19080110356209c5868a9b18a62bd410487c50392262413d84af192e45c482780f08063372c4984011801a096c0378031028a06242c1800d001e0044038807303473ccc092c3c71ba501c6008800f006205140c48583163a2c8c0928aba802300c40a281890b06003412a818b02ce03ac039831f00e2083c0084189801a317c0108aff163a2c5430a86530f9500c601887fd001a068c007814503960f0462f84b5039e05142c181890431073e33288270c2a1f0c0d08c091312261c29d827f10fa073a0e5c7fd0346003c018814502a63ccc0c485830cca058c34988ef13121f0c41381ca82c72c3c0b18ac884332c34587869303971ff40d18ab1063e003c6e98030835f2c3441382188347003418c841b074633542268ba71eca06bc65c81ca8313003462f82b70dfa00c40a285830312068c25a4189801e3ccc189815282c7) (q (ReplayFast.packedGroup 6 0x43a186a30dea4352004c00900f2002409e800101d600b411a825d024e09540c582db0d461d0c00c89ad021e320c70b8f2d2252013c3b2828d050900663a186a3100e0064405402d80f2049c12a8115022204f401683c1031600ec08980a5000a46b434c89ab18aa446401b88a500c500ee064803a806f3d540918036807f26244c38c55183a3d54025402d86321bd4093811104ba000c4d591ad131a37240894009805a2b84016813d001208d40008abd0f86261c56b8c1d027a021c09e803f01da440c6bb403f84221d943bd88071012194432b843102a203dc020921702c200fa016c009027a1f0c0168067154901be4c48c5501623c72033c9f900bb0b2c578402d827a1f0c4c38c1d001208d4000805d00ce054c016802480cf04f400482350f86019c4f28ae705962a6a033c0010f8601744c38c1d005a019c8d58cf080cf1f0c4c38c1d131e2e5c70280671d7206c47a780c72505019e1598a9e805b1d0c0168257009e03dc033828d00d901764e8805b95220b2c55f40579d7205ea025d1190246025c10e402d8cae1d0c3518c4b100e00666bb84310eca2d5c016822901a63e6c19b840907d100260048aa900122b840048023027a1f0c4c38c1d13120024000800300320324043803b8dea1d0c02e8297066d00660c4822b0031009609e81bf1c5e05ea00cc0a70311002600086f50632002455d816f156233c43b28dc32355002600c81530202061418c80010dea04f418f803b086e10fc21e80f1004a1efc0bd81a31312263c34c806f1d2a325c4ae8b970dd2474c02b807d0592002405688ad1216362c1a682b122fd00ee3df8987183a27cc4048dc902f5006618c80010dea00ec064804b097a12ec19b805d013a025400c8cc304ae016a02ec6f50e86336c15480ec809704f43e18987000200ec18c86f50616027400c8c7500ba095c2188105009609042db828f0129027609e87c3130e2d4c4c78b9703622c545918af10d32134c024831f236e042c37685870b0a090c42b8159077a123477c405d875e1bd4185813d0f86261c064803b0632006463a8257086201740708297012a039c14785bc80b7056c02d409586320aea02dc28d03990136146828f00d9012e3e18989192e315400086d50db21cbc0fd87e30c2606040668cc6803304f43e180190b2a307a01dc04b004a00ea025c13d013100ee18f813d13a22b145678ac9157e029c34c87bf1bae013405482af1312261c3308c55183a069c01bd11904390096351874305ed000600080eb004a00dc010831f02ce044c052805b024e044401586190b06222c457803b12c222cc4cc8ccf0fd6050c1f883f703920fac5bb82830eca1c3201bc001004a00840b381270042029408880eb029600aa012c025000201e2012c001031604f412a8127016e00940758111022a16643488037078204ac0258113000a46b43c689ab04ae315404a404b813a266460e880b1aee10c4076804b029718642c1831f1d2d027604e8f1d0c26013a095c691014a052c4cc8c1d101635dc21880ed0256012a0a5c1110e761cf439883c10d2204547aa821d114a0c7c0f8829103ae26b44d5888f10aa080c0a541d79c0a3bdc166403781d6044412e80370ece0b8a0d3c831059a10f440440979e9e069c40388090cbe0cd2006c00d012d061e006818683a700344c541d1801a36620e7c00d03c1072e00681e2839300340e941bf801a4de20d5c00d0589068e006940e834300340f6413d801a04f20cec00d262d066e0068236831f0034a6a4189801a36ea09ac00d026904c60068130825300340944185801a27d20bdc00d16410446006811082df003455c4165801a2a2a0abc00d15f9054e0068b128203003459440f1801a2bba06dc00d1635035e0068aa2819f003456640958f1a48dc34888e11d863d54309826f044622b403186510cbe19840ca82d109de44145dc82e523ca257a031ce2f25aa26ac8bf936a806f003434880eb0222045412e832100060fdc4a989ab04a605147a682cf00fa0b4443688ad006e018c3f281571a96267c4cc9149111e2354915816f1d41018e1fb83210e7a01647aa862f133208342e088d502de4a2201bc00d022203ac12e83f7022a00dc02c87e502ae352c4cf80cf0416252412540598e7a112201bc3f7064218bc06b820c8003000401b8021078e436c5f4802a80a3003458d8b0d03c63c72027c2570082012c0b28012806f000456c800d00022c3458d8b1d10462acc4f4802526c21f146788989130e4e543b38c5511da000c60e8ac7101635dc21880ed0096160c01b404b81ee010496590b707d20a6c19b806d04d60a3400940198cae0252000c00101d20064006810100550066000802b01d2054c3e04001801a04f401280190d221f044c48c8f18aa33940a3805901e22c547aa8175043a000461486bb0fca080c06d400184de25cc10e82330f82261c677898f172e262464b86910b321bf4025806310aa0144000404b91de2fe4027804a82eb1cec3168ebc81e31f044c48c8f19ca03c207bc28f0e8e09d2078c7c1131e2e5c4c38c1d13121a446478c55028e2d4c18f80a901ed01660068019027a1f044c48c8f19ca26444a08987183a263c5cb8c8515761a4412982eb1562323c62a814707863aec20f8059033a03c491c4019801a2ae40068b29027a1f044c78b97130e) (ReplayFast.packedGroup 6 0x3e00780cf0202036c348813d064e1f044c48987126623ba007c13d001d01ce0248af080c70c9c08487c51312263c4c388ef172e2d4c67785870b0a2e1c0509169086a090c0aa85db0dce3e9c3b48264801f003c58e81af158d003e037800f13f22b3c34883270f824ac44c4898714362bfc6478c5511ae23bc5a98aa5028e15e42c385830b0a058c1218855062a22444549199179e19fc39780ab0e7601ec10e83f10fce05ccaa6400f80e61a443e08989131e261c6478c2718aa235c5cb8c1d19ca051c7318253001e4edc0318ac080e701cc03787c3130e321460e91b513b62014a4281ad0c320aaa007c00f116a0fec03e87e680e7000412b808d074601cc3e18987183a2d1c4c48c552236263c5cb8257019206b43b3808700962c3a04ac06f0d060edc1e4403381ae311c019408d827a1f044c48c8f19ca261c5a9898f172e31540468095162a0da45528e5f0d220c9c0ba9125204e354c5c182230aa620da04ac13d0f8226246478ce5130e2d4c60e898f172e02540198a9c812b04f462a911b009600cc54d408d800204f43e08989191e33944c889411916261c60e898f172e2b3c5488ac5158e48b40f8823f204e05d47a78e051d3222d4166876502d618bc4878ec106a609141f8817702f21d2c55e937114f208b412c40878dfa04f43e08989191e33944c38b53183a235c62a8087161a32b47028f4d064e020c7fe843705a2090c85a887d114e02ba043c001027a166404383f107f605243db831d0f82262462a911b130e2d4c60e898f172e42cc20f4087827a1f044c48c552236261c60e898f172e235c1a987e50a4e012c28b807d82e63bf2039c13d157a27445678ac5158e1a443e08989131e261c6428c8f18aa2e5c60e814704a63d3c45a816b0c5e0d4c09983f11d8201cc03dc0010746052403d87af1496088413490ac80f700041d1814906321edc33b874b073209ac856829d262101c630c82a480df0cf40004067880e327a031ce4d00e1018678e87e30c3e2bd2007c66d0876202a000c00f0001015e8ae8ae6809731548928f4d083d01164ea8ad10b8e2a4a001c61915e9000600180e9000200ac01080bd022500ee4f68aeb00762a7a000c003005600040a98653000603a418f802b0b0600840bd869901fe3952000c0010d5e000c015802101d2011434c804b15ce013e2c1804880971f1434c8829055e091c0374045961e27b430c88290ca6160c3e18989190a315447692f71d760c0c2f5851b11b10026549800915b500fe5528af100770b2c3e24017802e011411e911f0ddd00de13b8eb90cca0232018c823086e4a72012c0f1003f33b48ae401982ae2a5c57c800985162f72001c13d000200240018235003203ac12a807901fa049c0888629025a007c08980a5000a4a4c681899f1342266448c8e1712c2307485790991c0a38bc170866102d20c7c83a401f824e0444314825d022a1abc00f89ad135626c448c8c551b62250494987e707e20ff401f401f84ba1d0c3518127022218a43578e05063e3d3c06e801f03ba012c4c6401f8afa195c403853b0eca1c9427782dd0bd600c427a401980322b8400c8ad7027a002401d80198006002409e80010d5e006457f8101162a27e40e88abb154a066c8ee8cf91312263c4c88ebd06a6309c6368b9712820af41f88341007e2c8c157897b22960b5c11185ad0a7e22dc11c4019827a000c0048019003e2ac40a989e515361f044c4898f130e31545cb8c1d16a6498c9dc81df19ce057c18d401f827a0024001801900021f0c4c78b97004a06ac0b780d700ae1f0c0c286fd0d461d0c00f831f293610c401b87650499009609e80090006009400c402f9d7229d200ccaad02ae277457a8a970f8226244c78987132231546368c1d16a625047aa8e050c06077c673815f1c1a0b3410e8841110618b412f8ebd250a04740e34003801204f400c825500f203f4093811101d60004001802f014a00149498999183a2632017c319024e044431481150dea1abc3518743063e00bc0c581dd03d2201c025c4310eca00da017c02f135a26ac48c89e303f900be32b8629100e02d43b280df1279000e09381110c5203ac00086f504ba04e419083f7000630cc4cf89a1041a26ac0fd896101aa3d347028cd70226001434c823b13e641d41884019801204f400086af00322bfc0808b1513f2074455d8a6f23ba420c5678989130e26445708c2718aa25746d88b531282074c3f382bd07e20d0401f8b230d320b5c061897b11ca24142d6802f0afe090c1c08e0d034a110403d876b050d00fe37e88d90a42149434285a30ca215e42be802c8033006456b8009003204f401dcad30046009608c87c28033002409e8019096a1f0c4c48c2718de0094558815318a61f0c4c38cef183a124c4c48c5524c6325c0ef849508460ce2012c13d00121f0c4c38c1d003212d418c80010dea00ec08c8024807704f43e18989184e31bc4c88941130e33bc60e8c550dfa1d0c00f803b037e04a4655853b06f610b201dc0410c521f9c05a83f10ca23464130802c806f010450087270e4a0a1412282a104da1024030402d8082064c135826d066e0d4200cc13d00322ac40a980991589006609e8019005a05bc5538ab5205e4772016c13d005a02640bd87c3130e30740c789f2805b04f406789d1159200fc8ee40198012)))) (q (q (ReplayFast.packedGroup 6 0x1f610f800080a30894000404987460002009c025004600940098021005602ac0248001002600840558025026a003c015833100fa3a1c46387c307e226246ab8c5503f63c740288ba3161d01f60008025026a003c1988e67032d0076064807c8027009401180a100020204007833100260174012813f1d0e1f044c38c1d003a03240f7808780020cc435181c3023e250a03ec07d000102060008013004a04fc00787bf130e0324081807d80d20984755405d80020ea411281d5010d004e01280130045007600e802501310076012801c80270204012813f0f7e26246478ce5002601745524013804a004c09f87bf130e33bc8ae8ad080270204012801300fa02860128ae0802700040078081004a04fc19880f30f7e262462a80130002184c146828f026601b402081f280270004059825701e6050406491150f6e06540098d81254206dc33a855b178101f67438ad300fa02ac1838ad68103009401180810142000c012813f0133045c04c40a180020ea4012800f066246941f880e30c89026604c8ad2810300940118025027e02045708097827e01f400783c10f7e26246478c55014101f6007803100d3000402080688063000409f87bf130e3074007804106620984018811b1b2e39642188c8108b22eec0c981b90eca01f2040c0010752003c1988591234a0fc491280f7015635f203ec72304d61c6c04b828480d30a8c68c86ab244a1d1c034403180021efc4c48c55001e0fc4912864504921d1c3098274804b00040078485000201f4080800f00620cc42028bc5014e0204012407d80020e940078331080a0d9c0669597022e029c09e87bf13123214613807d07922772053c0010062003c2028331178a0e94077836704ce01ac1b2848904c203243db40a3931e2e5c5788a951d722baa01acc2718aa0252018c03501460204000800f090a00c2051c001001e565c25a804d027a028c06d808d0f7d028e000800f009a00c6acb8117027a00c43df40358002003cacb84850146036c3e28987006a055a051c001001e1214acb81170f8a00c64c48c8518aa309c647800f078202840188d1b00fb04f4021807d15fd0286037813d015604cc1248b4323f614240be8e430d26051c6e08848811b00d44c3404d80020c642028c4f088e54c2018c001001e04f42028041169234644c1843104c24d8c328802c801f003c046803100fd012609a80488063003c0468e87000200c42a4800f071608940ea808d009a00ac37a8ce100462f0c598872f1d62126c1f880a10c3e1fac818899e8143023456940998afa3a7c0148042811b0284026802b001e06ec0468099072a160c32980212a7e2a7a024c0490f7d028600080390061018e0008d7d24fe3752018c04d005600c406780db00c603c2018c04d005600c441481c901f6072a018c04d004202ac01587bf1312315478e8030813b2a5c1cf8a7e81330e5454a4097965a0002040c39501ad01f60fe805b15e9014e06b839f02c901360268ae1186204fc029407b872e0592026c04d0202063c080813d037e4d8a031c3270101015e552839f15190136007813d00fa37ec02b807d013204f40078fa50f7e02346fd81170376261c60e8b470eca03241c580470066025a023c00104ae03cc2b88227009a00040318047083201ea04cc00f1bf63e941ca809880fb000409e824f007201f43df8989131e323c62a8b9701322bc46728acf162a2c742699125064e1a4437691d3028e37041218866813304f43df8987183a263c5cb8d0f022e0264586948515ce12940a28ef70aaa139a03ec00f00fa0e5c53c4099827a261c60e8e05132225044c488d718aa323c08b8ce5013244946568f4d09ea079c27f8327098102660079563157e4d8c1ba8ef880af1efc4c38cef00ae32141ac805b073e272204bc13d0cb6261c60e82fb100e18a415f408d872a2a6a03ec13d0f7e22244c4898f130e2e5c60e807d072e2a0a03ec3971e9a315489289c5150a381428c4063800216f42dc86d109760b1a030c431101602e2027c6252641000e30f800280970004130821717ed012662b806080771f144c4898711de2d4c67780a2801f012c007802100561ff401d87c51322322c864804915921a6403e401789a62fbc00b404995b61a64031403b8096012400780210056023401d800f00561a640278ad0811b000411286f5075207548be8583063a1f140a78988810f4c7c0004017820e005a025c001009200e40078021005600ec3e286991312012c03ec04f157d018e0318a7a80931f140078021078e01244c34071965e026a024c00f0056160c446832700922afa025c327117100c62c184b8801f003c0188022801f00c45708001006230c409f800f157a0c9ca4d8a9319b251a4a1a403380021d0c35182450e4a1d2c3db8261289a1c4a018c00100620404067800f007200ca01fc157020204f40a982710ece05c2018c001006227e40078039007d00c6025803100e101ee0008cc318860a5c3d986a7188a0bf42de86cb179501c600080c917ba261c60e800f0072012c4118b470eca1d9c01d86a30e86091439287270e9609a43db826104ae1c4c14c944d07a212fa02dc06f00e1012e0078bdd0002274401c805a801f003c011800f15c2003c56c800f027e2f744c38c1d0d22263c5cb8989191e31540a38ce500f6012c56b407b957a) (ReplayFast.packedGroup 6 0x5c00590c900322a9459188c3047e015404d40198f82000400780b50022005c00989911916002c8648987183a263c5cb8989003238bc34c884513e6094c0d481988033261c6778b53153e08fc6f98871100a0e1a00bc011001e000400e80130f82264464590c913123154613800f0782187c2be868300863af48868bdb0a4a034a008c001001e02d43e0898719de263c5cb8d0f18da004400c800b003e39dc00b898719de263c5cb8036803f095c0648045026e03ec02e85bc8023004c3e0899119160004864801115fe2bd4642800f00b60072008c001001e02d406480868017263c5cb8013151a00bc5434001802600040b2800b02ae0044010807b0f8a261c677817b005615f40c28def01350046000800b02ae036c09e808d0341002e00080230022000400581cf02f6004c0b28185001e026400f844700f604a406b8583021208fc092824d0f8a467c194832b0ed6261c2ed8cef020d007e00880010202004c078807b003d00460008023000200ac08081310002002c01581010346036c009801101ae014c7ed4011801e0264000800b005604040d1825700260284024811d01de029c147808504e60654328807b1bad002e00080230002002c010810100260594048805319da0042005c021001e002c03680148017003c036802680030004005802500263e9401587c5130e33bc414801306fa0632012c00b004202ac0008013001e002c7d287c1131231543f28c8f19ca263c636802b1d7a189431183c1004a03a454e823f16790066009809d00322bfa005c00b0002004c7d287c5131e2e5c01e802510462a945468cbf014500963e28989191e339462a83c70156003c1e08ebd1afa051c5be817d01d1005612b80a101320324022814527da0092005c015005200b4411800a805b004c0008aff154a2c744fc8a8d00ae187c5d08e090f8a1a4425784a701b203444c4898f130e18d46478c6d172e33bc35d90231bde2fbc02c82d08017004c3df800b130e29fc57f8cef002100a6014800f00d2098402080130002026401680af0ca23e94218813d0f824d8c4c38aa5151a2d4c11f838680532b8404b8015801e000400a813f013e009a00bc013154a2a3400b8af0804f028412b80f70082033c07993ed01a900560008013002a208c16f8aa4802b004c000800f1f4a009c04c80a10f82261c67780c91ed600d42f3801500523af439781f501da02140a280b9023e4fb403387290aae4e7a014c0c90052186401840358132040c22280c08063004c0c68665162900a600780a11ed602640098257008201a401681230195000600080290062004c01a807f00561f146288989130e323c6778ce515b601c45694035804200a2018c00f0026028404c804901ea03e40534029806200d409f800100522b4a018c035027e0004018800b15a500c60078035000201a40188ae0806b0004009800f096a00d41e380291046230c444807280530f1c055800f07821efc6be8989191e31544ae8ce5026618cc3188028806b04f40078001096a1efc4c38c1d19de00d4005c7bf1312315430f800b0fc500d60078013009202640258041005a02bc3288060805303a40a382b1163a2c5c9ca9098804f110c1508118801715f430f800f07821efc7578e9f13120af40148525006900060098001004e00ac4ea8a7b0042160c1cb8adb0f8a04244c4898f130e00ec45e8b9719de0cac00591b7020e176a013c0010112093c03183c7027e004c03f93d71d7a26246478c550fca05f456c8b7d028e1aec01381d901da04fc009807f078e2b64009810500e9018e000813f013e01b2000c00f01420264024811d0216030c07381430122000401580f5088e006c08c808b00ed000604883c7001e047407380cd021607ec04c80890026000441180b3163a2a340e086bb1112253464581208003004c024800f013200040508089023a03bc0738143012203ac3df898719de0f1c0318a8500222c72075c3c7001e02841478273032a19443df8063130e2c742688b168123003c05080990092047407381431ed6008406440759d7a1f04309898900ea16da044c0ab01120084048813e811302ac010808881cf03ac08f40898112024404fc7bf130e33bc0098ae1002229ea048c0ab001e039c08e810b023e03240484089815601b612b800f0026028407380f70082033c077806d07d202c4146842680bb0a3c14680dd010201b2022c0a104ae1eda012c6ab0379004e00780a100260174012804480df01bc0444001813e00020a6c2d90001052e0e280008293125c0004145832200020a1c14d00010506169800082770b04000409181220002032c065000104e666c8000826f076c000412b865a0002094c44d0001048e5088000823f084c000411d8276000208dc78f000104663af8000822f067c000403980720002085c1e50001040e0f5800081ff121400040fb988a000207acc4f00010216042800081e7046c00040ef84420002075cd170001009e037802681d301bc42440e78bea0002071c141000103864dc800081bf565c00040dda812000206ac1370001034e03787a0819f489400040c7a44e0002061cfa9000102f633b80008173280c00040b59dd20002059ccd5000102c607a8000815f2d2400040ad80de0e82054c36b0001029e1b3800081430cc40004099880a0002040c2270001)) (q (ReplayFast.packedGroup 5 0x44c0028699002a03f42bd817f1c4100560008255001e00140058039025a09740bf8437047e00540988214802b00041c58393008e0392007c00104aa04c4000800f0eca002c01c812d04ba095408784d3047e39845a3400f801e002c0648032801f002c3a186a304ae032405e813b097609ac08d928c8017000403c80030012000400580b704aa049c09e800f0782028404c801501fa06cc48a89992526238439e8094802b00040018009024e037c0728e750027320c02d400f8002095400581270cae04f42c1816c801700240008003016e0954093813d001e002c07e86290fea026400980411eb602ba009c0010006028408980a5000a04cc4f989a1086225841f382832131002e000800f027a049c12a800b025a00540898eb91c2e26b40008009000602dc4cf88e112be1a4408980a5000a04cc0c3862f00dd002e000800f04ae037c2cc8099014204f405b869104aa012408e810b01de029c0fd828f01ee04ac0a18113014a0014100806500163184328843108aa202c8828541135a25243eb8332801f000412e813d024e02dc12a800f025a08fc0c58d0b02da26b44658e1720ca1714657400f80060024000817f04ba04f409380b704aa093c0c58d0b080605b44d689ab0b0e232c62a88e12236449410e826f05e2234c121808320ca0424056400980020452001c1110003009401180250026003c004807f002e00ac00080a10f8a2624613800312420502001c025002e0fc4004802b0006191200bc027004a003c00080170032004c03f81350051006600780010012004c0978019005602840a080d5016201f400d814d036a02ea00dc02b01420f9c1f482a70176022c00d40298002003c1f880cf06a612f43ab86130292038a013c021001100960078009088e046407a80990002004c0508021004a03e408b80a901c23bd403b808f103d00960048021001e111c08c80f50002004c008cf090132028423a8597062e3c8403b80a901623e6a004c0090046004c004801100f61f144c78b970202000400780b5033a00fc00e40118022002401140118012004c0b28001001e02d406b80f1017e007a004c0091046000409f800f016a2a9400982de801300240008011002601fa008c013001e02d47d2400b851e09cc0ca4009801600240088ae10f82261c60e898f172e26244ea8adb286a1a644228253087e0662004c01100160024569401980d60204063400980160004007801700122b8200bc0510dea052c1028cc301620372008c00b0f822644645898700264324000813900262b845498a7b15a2134c02f870280171f044c88c8b130e33bc5a980010026003c05a80110b32) (q (ReplayFast.packedGroup 3 0x360008005000e0084089800d02fe03fc07a844700220462006c02b0002024a005c08f0f29001e0018001000a00ac09386190316160c05b802102261a64005812d000e03fc07a82f501c9001e00180010056049c30c8583014a05fc44790951262081c0ff8ccf000e0032005c001000a00ac01081130d3201340bf80c4800b00040028255027a000400180090cca160c087812700263562002c00100f2000400a800b04aa00e40968005001e044c09880010d3203f42bd823f021e134c6268bf506f6467a007c00f003a002a002c001001e002c12a801d00090056005801f001f000403c80010016095401c812d001e) (ReplayFast.packedGroup 2 0x201e400080070d5e001401080a5022600ac005800d0006028407f809901ea111c08c80f900ee02a2001c0010006002407e85830316049c30c869904ba05fc0c1953f1bee54f4a23888f02ba100c4cc893b09ae08c4498810d009e1fac343822f0b69))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h51 h52 h58 h59 h61 h91 h100 h107 h112 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3220,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z850,Z3941,Z850,Z850⟩,(R Z1502 u32 32),Z2313⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,(R u1 Z1649 1),Z2449⟩,⟨⟨Z474,Z3658,Z474,Z474⟩,⟨Z1158,(R Z4132 u112 112),Z1158,Z1158⟩,Z1881,Z2704⟩,⟨⟨(R u70 Z664 70),Z3840,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2074 57),Z2846⟩⟩,⟨⟨⟨Z35,(R Z3263 u125 125),Z35,Z35⟩,⟨Z882,Z3961,Z882,Z882⟩,Z1525,Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3514,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4045,Z1045,Z1045⟩,Z1696,(R u57 Z2506 57)⟩,⟨⟨(R Z550 u44 44),Z3716,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1223 57),Z4160,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2742⟩,⟨⟨(R u7 Z700 7),Z3877,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1401 u32 32),Z2135,(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3333,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z909 27),Z3981,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1558 u32 32),Z2365⟩,⟨⟨(R u65 Z405 65),Z3568,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4079,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u100 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z579,Z3762,Z579,Z579⟩,Z1275,Z1958,(R Z2777 u56 56)⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,Z1428,(R u43 Z2181 43),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3386,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u52 52),Z4001,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1616,Z2392⟩,⟨⟨Z443,Z3602,Z443,Z443⟩,⟨(R u7 Z1124 7),(R Z4101 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1806,(R u51 Z2607 51)⟩,⟨⟨Z622,Z3806,Z622,Z622⟩,Z1307,(R u71 Z2000 71),Z2797⟩,⟨⟨(R u1 Z804 1),Z3921,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1466,Z2280,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3233 u59 59) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3945,Z860,Z860⟩,Z1510,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3477,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,(R u1 Z1656 1),(R Z2458 u44 44)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3665,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨Z1190,Z4138,Z1190,Z1190⟩,Z1889,Z2713⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2081 57),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3276,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3965,Z892,Z892⟩,Z1530,Z2341⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),(R Z4050 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1704,(R u121 Z2531 121)⟩,⟨⟨Z563,Z3722,Z563,Z563⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4167,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1926,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3881,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R (R Z2143 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z163,Z3341,Z163,Z163⟩,⟨(R (R Z948 u91 91) u115 115),Z3987,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1569,(R Z2377 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3574,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),Z4085,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2573⟩,⟨⟨Z590,Z3778,Z590,Z590⟩,Z1286,(R u7 Z1968 7),(R u120 Z2783 120)⟩,⟨⟨Z766,Z3905,Z766,Z766⟩,Z1445,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3086⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z4009,Z988,Z988⟩,Z1624,Z2396⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u7 Z1130 7),(R Z4106 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3816,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1319 u122 122),Z2005,(R u51 Z2818 51)⟩,⟨⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1477 u125 125),Z2294,(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3254,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3951,Z870,Z870⟩,Z1514,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1673 65),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3690,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u120 Z1198 120),(R Z4144 u112 112),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3863,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1379 27),(R u121 Z2100 121),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3973,Z897,Z897⟩,Z1534,Z2346⟩,⟨⟨(R u1 Z382 1),Z3536,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),(R Z4055 u112 112),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1715,Z2547⟩,⟨⟨Z567,Z3737,Z567,Z567⟩,(R u121 Z1249 121),(R u70 Z1941 70),Z2758⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,Z2156,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,(R Z3991 u100 100),Z953,Z953⟩,(R Z1581 u91 91),Z2382⟩,⟨⟨Z425,Z3579,Z425,Z425⟩,⟨(R u70 Z1102 70),(R (R Z4090 u32 32) u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1752 51),Z2583⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R u7 Z1976 7),Z2787⟩,⟨⟨(R Z787 u112 112),Z3911,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1454 u61 61),(R (R u43 Z2196 43) u59 59),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3420,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z993,Z4013,Z993,Z993⟩,(R Z1635 u128 128),Z2424⟩,⟨⟨Z460,Z3632,Z460,Z460⟩,⟨(R u71 Z1144 71),(R Z4112 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1325 27),(R Z2034 u56 56),(R u51 Z2823 51)⟩,⟨⟨(R u65 Z830 65),Z3933,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R Z2301 u61 61),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3258 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R Z3955 u100 100),Z875,Z875⟩,Z1519,Z2332⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3508,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1687,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z528,Z3710,Z528,Z528⟩,⟨(R u120 Z1207 120),Z4150,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u6 Z1912 6),Z2732⟩,⟨⟨(R u7 Z691 7),Z3873,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z2117,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3325,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z902 51),Z3977,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1549,Z2360⟩,⟨⟨(R u65 Z396 65),Z3550,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,(R u121 Z1261 121),(R u70 Z1949 70),Z2762⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1423 u91 91),(R Z2166 u122 122),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u52 52),Z3997,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1585 u91 91),(R u43 Z2387 43)⟩,⟨⟨Z434,Z3593,Z434,Z434⟩,⟨(R u7 Z1116 7),(R Z4095 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R (R Z1796 u100 100) u107 107) u115 115),(R Z2591 u122 122)⟩,⟨⟨Z613,Z3791,Z613,Z613⟩,Z1298,(R u71 Z1991 71),(R u120 Z2792 120)⟩,⟨⟨Z792,(R Z3915 u100 100),Z792,Z792⟩,Z1459,(R (R Z2272 u107 107) u112 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4018,Z999,Z999⟩,(R Z1639 u128 128),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z469,Z3652,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u120 Z2691 120)⟩,⟨⟨(R u6 Z650 6),Z3833,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1333 27),Z2064,(R u120 Z2835 120)⟩,⟨⟨Z840,Z3937,Z840,Z840⟩,Z1490,Z2306,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3221,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,Z3942,Z854,Z854⟩,(R Z1505 u32 32),Z2315⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,(R Z4024 u112 112),Z1004,Z1004⟩,(R u1 Z1650 1),Z2450⟩,⟨⟨(R u27 Z477 27),Z3660,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,Z1883,Z2706⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1345 27) u59 59),(R u57 (R u43 Z2076 43) 57),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3265,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3962,Z884,Z884⟩,Z1526,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3515,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4046,Z1048,Z1048⟩,Z1698,(R u121 Z2519 121)⟩,⟨⟨(R Z551 u44 44),Z3718,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1225 57),Z4161,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2745⟩,⟨⟨(R u7 Z701 7),Z3878,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3982,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1562,Z2372⟩,⟨⟨(R u65 Z408 65),Z3569,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u100 100),Z2568⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,Z1277,(R u7 Z1962 7),(R u120 Z2780 120)⟩,⟨⟨Z746,Z3902,Z746,Z746⟩,Z1431,(R u43 Z2183 43),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3388,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4002,Z981,Z981⟩,Z1618,(R u43 Z2393 43)⟩,⟨⟨Z446,Z3603,Z446,Z446⟩,⟨(R u7 Z1126 7),(R Z4102 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,(R u51 Z2610 51)⟩,⟨⟨Z625,Z3810,Z625,Z625⟩,Z1312,(R u71 Z2002 71),Z2804⟩,⟨⟨(R u1 Z806 1),Z3922,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,Z2281,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3234 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3946,Z863,Z863⟩,Z1511,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3479,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,(R u1 Z1659 1),(R Z2460 u44 44)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3670,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨Z1191,Z4139,Z1191,Z1191⟩,Z1890,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3860,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R u57 Z2083 57),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3286 u32 32) u56 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3966,Z894,Z894⟩,Z1531,Z2342⟩,⟨⟨(R u1 Z376 1),Z3522,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),(R Z4051 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1705,(R u121 Z2532 121)⟩,⟨⟨Z564,Z3724,Z564,Z564⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1935 70),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,Z2144,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z164,Z3351,Z164,Z164⟩,⟨(R (R Z949 u91 91) u115 115),Z3988,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1570,(R Z2378 u112 112)⟩,⟨⟨Z417,Z3575,Z417,Z417⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u43 Z1748 43),Z2577⟩,⟨⟨Z596,Z3780,Z596,Z596⟩,(R Z1291 u58 58),(R u7 Z1971 7),Z2784⟩,⟨⟨Z768,Z3906,Z768,Z768⟩,(R Z1450 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3087⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z4010,Z989,Z989⟩,Z1625,(R u43 Z2399 43)⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,⟨Z1132,(R Z4108 u100 100),Z1132,Z1132⟩,(R (R Z1824 u44 44) u52 52),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,(R Z1320 u122 122),Z2011,(R u51 Z2819 51)⟩,⟨⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z3952,Z871,Z871⟩,Z1516,Z2329⟩,⟨⟨Z315,Z3489,Z315,Z315⟩,⟨Z1032,(R Z4035 u32 32),Z1032,Z1032⟩,(R u65 Z1676 65),(R u57 Z2493 57)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3696,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1200,(R Z4145 u112 112),Z1200,Z1200⟩,(R Z1901 u69 69),Z2727⟩,⟨⟨Z682,Z3864,Z682,Z682⟩,(R u27 Z1383 27),(R u121 Z2107 121),(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z898,Z3974,Z898,Z898⟩,(R u27 Z1545 27),Z2348⟩,⟨⟨(R u1 Z383 1),Z3539,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,Z2548⟩,⟨⟨Z568,Z3739,Z568,Z568⟩,(R u121 Z1251 121),(R u70 Z1944 70),Z2759⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,Z2158,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,(R Z3992 u100 100),Z954,Z954⟩,(R Z1582 u91 91),(R u43 Z2383 43)⟩,⟨⟨Z428,Z3586,Z428,Z428⟩,⟨(R u70 Z1103 70),(R Z4091 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 (R u43 Z1754 43) 51),Z2586⟩,⟨⟨Z609,Z3786,Z609,Z609⟩,(R Z1295 u58 58),(R u7 Z1977 7),Z2788⟩,⟨⟨(R Z789 u112 112),Z3912,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1455,Z2265,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z4014,Z995,Z995⟩,(R Z1636 u128 128),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z463,Z3633,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4114,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1864,(R u120 Z2684 120)⟩,⟨⟨(R u6 Z642 6),Z3824,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1327 27),(R Z2035 u56 56),(R u51 Z2824 51)⟩,⟨⟨(R u65 Z832 65),Z3934,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,(R Z2302 u61 61),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3259 u125 125) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,(R Z3956 u100 100),Z876,Z876⟩,Z1520,Z2333⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3509,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z4040 u112 112),Z1039,Z1039⟩,Z1693,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z529,Z3712,Z529,Z529⟩,⟨Z1210,Z4151,Z1210,Z1210⟩,(R u6 Z1915 6),Z2736⟩,⟨⟨(R u7 Z694 7),Z3874,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,Z2122,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3327,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z903 27),Z3978,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1550,Z2361⟩,⟨⟨(R u65 Z399 65),Z3563,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z576,Z3758,Z576,Z576⟩,(R Z1263 u91 91),(R u70 Z1950 70),Z2770⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1424 u91 91),(R Z2167 u122 122),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z974 u52 52),Z3998,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1586 u91 91),(R u43 Z2388 43)⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨(R u7 Z1118 7),(R Z4097 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R Z1797 u100 100) u107 107) u115 115),(R Z2592 u122 122)⟩,⟨⟨Z616,Z3792,Z616,Z616⟩,Z1301,(R u71 Z1993 71),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z795 1),(R Z3916 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R (R Z2273 u100 100) u107 107),Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,(R Z4019 u32 32),Z1000,Z1000⟩,Z1640,Z2437⟩,⟨⟨Z471,Z3653,Z471,Z471⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u6 Z651 6),Z3835,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1334 27),(R u57 (R u43 Z2067 43) 57),(R u120 Z2836 120)⟩,⟨⟨Z845,Z3938,Z845,Z845⟩,Z1491,Z2307,(R (R Z3210 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3231,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3943,Z856,Z856⟩,Z1508,Z2317⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,(R u1 Z1653 1),(R Z2456 u44 44)⟩,⟨⟨(R u27 Z480 27),Z3661,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1164,Z4135,Z1164,Z1164⟩,Z1884,Z2707⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u27 Z1346 27) u59 59),(R u57 (R u43 Z2078 43) 57),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3267,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,(R Z3963 u112 112),Z886,Z886⟩,Z1528,Z2339⟩,⟨⟨Z368,Z3517,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1699,(R u121 Z2522 121)⟩,⟨⟨(R Z552 u44 44),Z3719,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3879,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,(R (R Z2140 u44 44) u58 58),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3337,Z161,Z161⟩,⟨(R u51 (R u27 Z916 27) 51),Z3983,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1563,Z2374⟩,⟨⟨(R u65 Z409 65),Z3570,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),(R Z4082 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2570⟩,⟨⟨Z583,Z3775,Z583,Z583⟩,Z1280,(R u7 Z1965 7),(R u120 Z2781 120)⟩,⟨⟨Z752,Z3903,Z752,Z752⟩,Z1434,(R u43 Z2185 43),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3390,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4005,Z986,Z986⟩,Z1619,(R u43 Z2394 43)⟩,⟨⟨Z450,Z3606,Z450,Z450⟩,⟨(R u7 Z1127 7),(R Z4104 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1820 u44 44) u52 52),(R u51 Z2613 51)⟩,⟨⟨(R Z627 u69 69),Z3811,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),(R u71 Z2003 71),Z2806⟩,⟨⟨(R u1 Z811 1),(R Z3923 u112 112),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1471,Z2283,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3236 u59 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3947,Z866,Z866⟩,Z1512,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3483,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,(R Z2461 u44 44)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3675,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u120 Z1193 120),(R Z4140 u112 112),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1892,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1377 27),(R u121 Z2096 121),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3969,Z895,Z895⟩,Z1532,Z2343⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1707,(R Z2537 u115 115)⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,(R u57 Z1234 57),(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,Z2150,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3352,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z950 u91 91) u115 115),(R Z3989 u32 32),(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1575,(R Z2379 u112 112)⟩,⟨⟨Z421,Z3577,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 Z1749 51),Z2579⟩,⟨⟨Z599,Z3782,Z599,Z599⟩,(R Z1292 u58 58),(R u7 Z1973 7),Z2785⟩,⟨⟨Z771,Z3907,Z771,Z771⟩,(R Z1451 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3088⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3415,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4011,Z990,Z990⟩,Z1627,(R u43 Z2401 43)⟩,⟨⟨Z457,Z3623,Z457,Z457⟩,⟨(R u71 Z1139 71),(R Z4110 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3818,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),Z2016,Z2820⟩,⟨⟨(R u65 Z826 65),Z3929,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1479 u125 125),(R Z2299 u61 61),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,(R Z3953 u32 32),Z872,Z872⟩,Z1517,Z2330⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,(R Z4036 u100 100),Z1034,Z1034⟩,(R u65 Z1684 65),(R u57 Z2496 57)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3707,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u120 Z1202 120),(R Z4146 u112 112),(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1905,Z2729⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,(R u27 Z1384 27),(R u121 Z2109 121),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z3975,Z899,Z899⟩,(R u27 Z1546 27),Z2351⟩,⟨⟨(R u1 Z386 1),Z3545,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1718,Z2551⟩,⟨⟨Z569,Z3746,Z569,Z569⟩,(R u121 Z1252 121),(R u70 Z1946 70),Z2760⟩,⟨⟨(R u71 Z726 71),Z3890,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,Z2161,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,Z3993,Z959,Z959⟩,(R Z1583 u91 91),Z2384⟩,⟨⟨Z431,Z3589,Z431,Z431⟩,⟨Z1105,(R Z4093 u32 32),Z1105,Z1105⟩,(R u51 (R u43 Z1760 43) 51),(R Z2588 u122 122)⟩,⟨⟨Z610,Z3787,Z610,Z610⟩,Z1296,(R u7 Z1978 7),(R u120 Z2790 120)⟩,⟨⟨(R Z790 u112 112),(R Z3913 u32 32),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1456,(R (R (R Z2270 u100 100) u107 107) u112 112),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3434,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z997,Z4015,Z997,Z997⟩,(R Z1637 u128 128),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z466,Z3635,Z466,Z466⟩,⟨(R u71 Z1148 71),(R Z4115 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R u120 Z2686 120)⟩,⟨⟨(R u6 Z644 6),Z3825,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1328 27),(R u120 Z2040 120),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z835 65),Z3935,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,Z2303,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3260 u125 125) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3957,Z878,Z878⟩,Z1522,Z2334⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1694,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z532,Z3713,Z532,Z532⟩,⟨Z1216,Z4152,Z1216,Z1216⟩,(R u6 Z1918 6),Z2738⟩,⟨⟨(R u7 Z695 7),Z3875,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,Z2124,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z905 51),Z3979,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u27 Z1552 27),Z2362⟩,⟨⟨(R u65 Z402 65),Z3564,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),(R Z4077 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z577,Z3759,Z577,Z577⟩,Z1269,(R u70 Z1951 70),Z2771⟩,⟨⟨(R u71 Z732 71),Z3899,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1425 u91 91),(R Z2168 u122 122),Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u52 52),(R Z3999 u112 112),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1614,(R u43 Z2389 43)⟩,⟨⟨Z440,Z3598,Z440,Z440⟩,⟨(R u7 Z1120 7),(R Z4099 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,(R Z2593 u122 122)⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,Z1303,(R u71 Z1994 71),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3172⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,(R Z4020 u100 100),Z1001,Z1001⟩,(R u1 Z1644 1),Z2438⟩,⟨⟨Z472,Z3654,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2700⟩,⟨⟨(R u6 Z653 6),Z3837,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1336 27),(R u57 Z2070 57),(R u120 Z2840 120)⟩,⟨⟨Z847,Z3939,Z847,Z847⟩,Z1499,Z2309,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3232 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3944,Z858,Z858⟩,Z1509,Z2320⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4027,Z1017,Z1017⟩,(R u1 Z1655 1),(R Z2457 u44 44)⟩,⟨⟨(R u43 Z481 43),Z3663,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4137,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1886,Z2710⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1347 27) u59 59),(R u57 (R u43 Z2080 43) 57),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3270,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,(R Z3964 u112 112),Z889,Z889⟩,Z1529,Z2340⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4049,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,(R u121 Z2523 121)⟩,⟨⟨(R Z553 u44 44),Z3721,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4166,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1925 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3880,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,(R (R Z2141 u44 44) u58 58),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z162,Z3339,Z162,Z162⟩,⟨Z925,Z3984,Z925,Z925⟩,Z1564,(R Z2376 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3572,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u100 100),Z2571⟩,⟨⟨Z586,Z3776,Z586,Z586⟩,Z1281,(R u7 Z1967 7),(R u120 Z2782 120)⟩,⟨⟨(R Z760 u32 32),Z3904,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1440,(R u43 Z2188 43),(R (R (R Z3078 u44 44) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3410,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z4006,Z987,Z987⟩,Z1621,(R u43 Z2395 43)⟩,⟨⟨Z451,Z3610,Z451,Z451⟩,⟨(R u7 Z1129 7),(R (R Z4105 u100 100) u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1821 u44 44),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3813,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),(R u71 Z2004 71),(R u51 Z2817 51)⟩,⟨⟨Z814,(R Z3924 u112 112),Z814,Z814⟩,(R Z1476 u125 125),Z2289,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3237 u59 59) u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3948,Z868,Z868⟩,Z1513,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3486,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2488⟩,⟨⟨Z501,Z3689,Z501,Z501⟩,⟨(R u120 Z1196 120),(R Z4142 u112 112),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1895,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3862,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1378 27),(R u121 Z2098 121),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3970,Z896,Z896⟩,Z1533,Z2345⟩,⟨⟨(R u1 Z379 1),Z3531,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4054,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2541⟩,⟨⟨Z566,Z3735,Z566,Z566⟩,(R u57 Z1235 57),(R u70 Z1940 70),Z2753⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,Z2154,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3372,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,(R Z3990 u32 32),Z951,Z951⟩,Z1576,(R Z2381 u112 112)⟩,⟨⟨Z424,Z3578,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u43 Z1751 43),Z2580⟩,⟨⟨(R Z601 u5 5),Z3783,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1293 u58 58),(R u7 Z1974 7),Z2786⟩,⟨⟨Z777,Z3908,Z777,Z777⟩,(R Z1453 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3417,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z4012,Z992,Z992⟩,Z1634,Z2422⟩,⟨⟨Z459,Z3629,Z459,Z459⟩,⟨(R u71 Z1142 71),(R Z4111 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3821,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1323 27),Z2022,Z2821⟩,⟨⟨(R u65 Z828 65),Z3930,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1480 u125 125),(R Z2300 u61 61),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3257,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,(R Z3954 u32 32),Z873,Z873⟩,Z1518,Z2331⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,(R u65 Z1685 65),(R u57 Z2497 57)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,⟨(R u120 Z1204 120),Z4148,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u6 Z1909 6),Z2730⟩,⟨⟨(R u7 Z688 7),Z3868,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1385 27),(R Z2112 u107 107),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3323,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z900 27),Z3976,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1547 27),Z2353⟩,⟨⟨Z391,Z3546,Z391,Z391⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2560⟩,⟨⟨Z574,Z3749,Z574,Z574⟩,(R u121 Z1260 121),(R u70 Z1947 70),Z2761⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1422 u91 91),(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z965,Z3994,Z965,Z965⟩,Z1584,Z2385⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨Z1110,(R (R Z4094 u32 32) u112 112),Z1110,Z1110⟩,(R u51 (R u43 Z1763 43) 51),(R Z2589 u122 122)⟩,⟨⟨Z612,Z3789,Z612,Z612⟩,Z1297,(R u71 Z1988 71),(R u120 Z2791 120)⟩,⟨⟨(R Z791 u112 112),(R Z3914 u32 32),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1457,(R (R (R Z2271 u100 100) u107 107) u112 112),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4016,Z998,Z998⟩,(R Z1638 u128 128),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z468,Z3641,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,Z2688⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1330 27),(R (R Z2059 u100 100) u112 112),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z837 65),Z3936,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1488,Z2304,(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3261 u125 125) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3958,Z880,Z880⟩,Z1523,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,Z1695,(R u57 Z2505 57)⟩,⟨⟨Z538,Z3715,Z538,Z538⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4159,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1920 6),Z2739⟩,⟨⟨(R u7 Z697 7),Z3876,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z2126,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3331,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3980,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u27 Z1553 27),Z2363⟩,⟨⟨(R u65 Z403 65),Z3566,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1079,(R Z4078 u100 100),Z1079,Z1079⟩,(R Z1741 u100 100),(R Z2566 u58 58)⟩,⟨⟨Z578,Z3760,Z578,Z578⟩,Z1274,Z1952,(R Z2776 u56 56)⟩,⟨⟨Z735,Z3900,Z735,Z735⟩,(R Z1426 u91 91),(R Z2169 u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u52 52),(R Z4000 u112 112),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1615,Z2390⟩,⟨⟨Z442,Z3599,Z442,Z442⟩,⟨(R u7 Z1122 7),(R Z4100 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,(R u51 Z2606 51)⟩,⟨⟨Z619,Z3805,Z619,Z619⟩,Z1306,(R u71 Z1999 71),Z2796⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1465,Z2276,Z3173⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,(R u1 Z1647 1),Z2443⟩,⟨⟨Z473,Z3656,Z473,Z473⟩,⟨(R u71 Z1156 71),Z4122,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2703⟩,⟨⟨(R u70 Z661 70),Z3839,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1339 27),(R u57 Z2072 57),(R u120 Z2841 120)⟩,⟨⟨Z849,Z3940,Z849,Z849⟩,Z1500,Z2311,Z3219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
