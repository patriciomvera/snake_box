import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 125358553464916) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744829) (lf 130307497681093)) (node (node (lf 117108525703317) (lf 3277113) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 126457663250626) (lf 68727060930667)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (lf 103916265447573) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 15235080355) (lf 138548666662936) (lf 15235080355) (lf 15235080355)) (lf 68723839311925) (lf 12839492372788570325020) (lf 141304224653501))) (node (node (node (lf 147339658756124) (lf 3227927) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 1612345298024710182)) (node (node (lf 118208171532435) (lf 3506497) (lf 118208171532435) (lf 118208171532435)) (lf 11216124826914795126824) (lf 13893198019) (lf 110016824881924623630434348)) (node (node (lf 10805829787) (lf 3375473) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 1531274456545771540) (lf 1657386792661942320)) (node (node (lf 125905692565667) (lf 1474612) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 17114521759) (lf 17114718399))) (node (node (node (lf 3422724115) (lf 3359011) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 139653412798566) (lf 3288703013) (lf 3288703013)) (lf 6778560579) (lf 128108608659625)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (lf 1080969475564863656) (lf 13758980293) (lf 139104127590573)) (node (node (lf 53330676293661) (lf 3473785) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120764072) (lf 1540278906820018198) (lf 8892402629997261095088)) (node (node (lf 1324114368627269666) (lf 1753174) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 69823350956091) (lf 1859683) (lf 141304224686273))) (node (node (node (lf 46730922074131) (lf 3162411) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 1026937276964839618) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 3375457) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834789) (lf 1695947) (lf 61030076833871)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 855787295844221098) (lf 1117015867454570708) (lf 141303956185305)) (node (node (lf 10920724719606218145828) (lf 131953878499386) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1144019871287591070) (lf 15504007363) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 136353669906516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 128108474179749)) (node (node (lf 954848893111279762) (lf 3440955) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040452263) (lf 5436383241) (lf 59930565189709)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 846777897163571348) (lf 5839167571) (lf 140203773452495)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 1843359) (lf 140754468831420))) (node (node (node (lf 13691617436) (lf 3424537) (lf 13691617436) (lf 13691617436)) (node (lf 129204361715875) (lf 138553498501216) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 128108608643239)) (node (node (lf 1253401) (lf 3227973) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 1053955576194228418) (lf 132507057873069)) (node (node (lf 10671579287) (lf 3482023) (lf 10671579287) (lf 10671579287)) (lf 11511308769138242289688) (lf 119311307415701) (lf 132507192074449)) (node (node (lf 125906229469349) (lf 117659824472116) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 193520556802128) (lf 141304359002337))) (node (node (node (lf 5570224147) (lf 3195173) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 139653681234026) (lf 7315234853) (lf 7315234853)) (lf 5704884293) (lf 136905372803301)) (node (node (lf 119307280490633) (lf 3391829) (lf 119307280490633) (lf 119307280490633)) (lf 3557187603) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 106113677910173) (lf 3219847) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 14430036119) (lf 811091)) (node (node (lf 127005338427555) (lf 1917034) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 6778806307) (lf 141303956119745))) (node (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 5839052867) (lf 13355938164155175485482)) (node (node (lf 10671579283) (lf 3490145) (lf 10671579283) (lf 10671579283)) (lf 33538930286613) (lf 1958095) (lf 69826438291535)) (node (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 1117015867454554264) (lf 140754200363224)) (node (node (lf 10920724719606218129416) (lf 116561118134336) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738356260897) (lf 8634112179769926238370) (lf 3514795)))) (node (node (node (node (lf 1122313) (lf 3490067) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 125358687682646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 180325276237832) (lf 68727060930661)) (node (node (lf 846764701413228692) (lf 3178861) (lf 846764701413228692) (lf 846764701413228692)) (lf 1515577) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 17114603727) (lf 25636626542))) (node (node (node (lf 148439304618014) (lf 3195163) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 131956697071716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 131407143297191)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 7315497035) (lf 139104127639757)) (node (node (lf 1302679) (lf 3424627) (lf 1302679) (lf 1302679)) (lf 101716973658265) (lf 118761551593620) (lf 141303419347177)) (node (node (lf 1026919682362613922) (lf 128654940913716) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401697964) (lf 15101272273) (lf 141304358969537))) (node (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 138555109113976) (lf 12684992683) (lf 12684992683)) (lf 11953940565911115702338) (lf 1117024664621465828)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 7449747535) (lf 62129856929895)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 11584825526706189451290) (lf 119311441764505) (lf 1859763)) (node (node (lf 126455515504802) (lf 2080894) (lf 126455515504802) (lf 126455515504802)) (lf 140200686117051) (lf 7181459523) (lf 9482770506746634698944))) (node (node (node (lf 10182981046451145187346) (lf 3227955) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449468971) (lf 6912925767) (lf 129207851638955)) (node (node (lf 1286173) (lf 3195235) (lf 1286173) (lf 1286173)) (lf 11363464594523139899412) (lf 62128917192783) (lf 132507192090855)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 68725987057749) (lf 1153058409375531192)) (node (node (lf 101716705222823) (lf 126456722931776) (lf 101716705222823) (lf 101716705222823)) (lf 35737953509409) (lf 59930162274341) (lf 3211529)))) (node (node (node (node (lf 1376393) (lf 3277077) (lf 1376393) (lf 1376393)) (node (lf 10994736874783114616866) (lf 136353804124246) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 61029808365639)) (node (node (lf 1252047977422446610) (lf 3375425) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 62125695672361) (lf 13893214411) (lf 68727060930605)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 51132995624981) (lf 62129856946225)) (node (node (lf 10773132750418941878306) (lf 131952670539816) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665309) (lf 1761439) (lf 210015244632126))) (node (node (node (lf 13825851550) (lf 3211553) (lf 13825851550) (lf 13825851550)) (node (lf 3288703019) (lf 128658296356966) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 1071984270166769830)) (node (node (lf 10330428896601853558792) (lf 3195211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132504104607913) (lf 6241755205) (lf 132507057823917)) (node (node (lf 53328528793625) (lf 3375481) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184553) (lf 188022327492678) (lf 141303419314385)) (node (node (lf 56627600613411) (lf 139650057355316) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 15101206689) (lf 141304224751857))) (node (node (node (lf 12013756563) (lf 3424553) (lf 12013756563) (lf 12013756563)) (lf 15906250925) (lf 125908377247941) (lf 1117024664621449384)) (node (node (lf 7969822190145161560200) (lf 3178845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 14027448519) (lf 62129856897071)) (node (node (lf 1008894837821505688) (lf 3359103) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 136904298930389) (lf 25233924152)) (node (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 15772459235) (lf 3187075))) (node (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 127007486173379) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (lf 101716973740181) (lf 7584096337) (lf 140203907735783)) (node (node (lf 12013838499) (lf 126454038577176) (lf 12013838499) (lf 12013838499)) (lf 68723570860077) (lf 68725718556749) (lf 208915598770236)) (node (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238511067168) (lf 13134568224772871192612) (lf 3195149))))) (node (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 126458065109076) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 125909316706469)) (node (node (lf 117110136316053) (lf 3309881) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 126458200178887) (lf 62129722712141)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (lf 101716973625493) (lf 123159329751244) (lf 131407411994831)) (node (node (lf 12013887651) (lf 139648178307096) (lf 12013887651) (lf 12013887651)) (lf 68723839311917) (lf 1843415) (lf 17181941996))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 1612349146650951718)) (node (node (lf 86871620378770) (lf 3522881) (lf 86871620378770) (lf 86871620378770)) (lf 11216124835161333678124) (lf 129206509461699) (lf 132507057873125)) (node (node (lf 10805829783) (lf 3408241) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 1531270608053633044) (lf 1657386792527724592)) (node (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 1144037465017401502) (lf 140754603065534))) (node (node (node (lf 5570207763) (lf 3424547) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 131957099724906) (lf 4094042157) (lf 4094042157)) (lf 46734412128323) (lf 136905372803303)) (node (node (lf 88520954912905) (lf 3162451) (lf 88520954912905) (lf 88520954912905)) (lf 1466419) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (lf 1116998273120764056) (lf 14564384967) (lf 9445818464107209818288)) (node (node (lf 96218610196643) (lf 1835104) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 6913040483) (lf 141304224555201))) (node (node (node (lf 29139004465171) (lf 3195179) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 125358554316997) (lf 13355938164705535475786)) (node (node (lf 10537361555) (lf 3408225) (lf 10537361555) (lf 10537361555)) (lf 33538661834773) (lf 16040714443) (lf 61030076833839)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 855787295844221082) (lf 1008925627905638552) (lf 141303956185273)) (node (node (lf 10920688686960707141640) (lf 136351925076026) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1144019321196232862) (lf 15504007331) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 138552693194836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 130307497435301)) (node (node (lf 954862087250813074) (lf 3473723) (lf 954862087250813074) (lf 954862087250813074)) (lf 16040583343) (lf 180325276237892) (lf 59930565189677)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (lf 828761849185206420) (lf 5704933443) (lf 140203773452463)) (node (node (lf 29139809902627) (lf 105564391079976) (lf 29139809902627) (lf 29139809902627)) (lf 95507501207548606221221916) (lf 15101255887) (lf 16980476092))) (node (node (node (lf 385055) (lf 3473689) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 139653010145376) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849709) (lf 1679437) (lf 139104127639781)) (node (node (lf 12819095707) (lf 3506545) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 14497259716) (lf 132507192074417)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 193520556802080) (lf 141304359002305))) (node (node (node (lf 5570256915) (lf 3227941) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (lf 6778626117) (lf 132506789388457)) (node (node (lf 119309428007061) (lf 3424597) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 1062963875027697860) (lf 9298226494919463764140)) (node (node (lf 106113677910169) (lf 3375485) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051498) (lf 118761685827734) (lf 811059)) (node (node (lf 95668787273890) (lf 1966192) (lf 95668787273890) (lf 95668787273890)) (lf 11732417495893935505438) (lf 7181492323) (lf 141303419248833))) (node (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 6912794691) (lf 131407546245323)) (node (node (lf 12550660251) (lf 3514795) (lf 12550660251) (lf 12550660251)) (lf 11363464596172608782372) (lf 1712209) (lf 69826438291503)) (node (node (lf 3422871587) (lf 1245208) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 1663131) (lf 140754200363192)) (node (node (lf 97318121824421) (lf 117660629778496) (lf 97318121824421) (lf 97318121824421)) (lf 35738356228129) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 2751668233) (lf 3178773) (lf 2751668233) (lf 2751668233)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 1062975421309026468)) (node (node (lf 47830433718291) (lf 3162431) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 180325276221448) (lf 62129722662989)) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 12470386349580669698066) (lf 9372026984762097385646)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 17114603679) (lf 210015244632126))) (node (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 136354743648356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 1071984270166999238)) (node (node (lf 31338296188949) (lf 3490121) (lf 31338296188949) (lf 31338296188949)) (lf 106114751766697) (lf 5436448837) (lf 139104127639725)) (node (node (lf 1564831) (lf 3473779) (lf 1564831) (lf 1564831)) (lf 136901614280873) (lf 14295793812) (lf 132507057856721)) (node (node (lf 1026919682631049378) (lf 131953475846196) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401697948) (lf 17248821465) (lf 141304358904033))) (node (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 139654620758136) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 1080992019110461608)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170915) (lf 5302214727) (lf 69826572574827)) (node (node (lf 123708011454621) (lf 3473789) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 136904298930391) (lf 1851570)) (node (node (lf 1384489) (lf 105565599039546) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 7181459491) (lf 9482770504547611443392))) (node (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 56630687883331) (lf 1071986469458690250)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (lf 11363464596172608667668) (lf 6510223437) (lf 140203907735787)) (node (node (lf 87650737709102135901454371) (lf 117657945423896) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 53332555767837) (lf 2072701)) (node (node (lf 97318121824393) (lf 128655746220096) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568176) (lf 1603340847750594628) (lf 3227913)))) (node (node (node (node (lf 368669) (lf 3326229) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 138552827412566) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 61029808365607)) (node (node (lf 87421443301523) (lf 3408193) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 13758980291) (lf 68726792429645)) (node (node (lf 2080595991) (lf 3162479) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 46734814781461) (lf 62129856716849)) (node (node (lf 10773348923201055662114) (lf 136350717116456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021045) (lf 2089167) (lf 210015244632126))) (node (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 131956831289446) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 1071983720075411622)) (node (node (lf 10330428900450345598984) (lf 3293515) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 864788446912544936) (lf 7315497029) (lf 139104396091597)) (node (node (lf 53330676293663) (lf 3408249) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 188022327492630) (lf 141303419314353)) (node (node (lf 56628003282983) (lf 1523770) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 17248821409) (lf 141304224751841))) (node (node (node (lf 801725406134829203) (lf 3457321) (lf 801725406134829203) (lf 801725406134829203)) (lf 12684992677) (lf 116561924366530) (lf 1925227)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (lf 837768498751226002) (lf 1712335) (lf 69826572574799)) (node (node (lf 1008911880453079196) (lf 3383707) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911276699) (lf 123709622493337) (lf 25233924152)) (node (node (lf 31339370061861) (lf 125356808634426) (lf 31339370061861) (lf 31339370061861)) (lf 864796144299262110) (lf 15369789635) (lf 3195139))) (node (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 127008023044291) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 3506533) (lf 4093911069) (lf 4093911069)) (lf 103915996995749) (lf 12396716473473078771788) (lf 132507192058063)) (node (node (lf 15235063971) (lf 128653061865496) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 68725718556701) (lf 208915598639164)) (node (node (lf 101716705222821) (lf 139650862661696) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 1603340847750348836) (lf 3244301))))) (node (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 128104984289417) (lf 128657088397396) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 130307766132933)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 5436399685) (lf 62129722712109)) (node (node (lf 10805813403) (lf 3457383) (lf 10805813403) (lf 10805813403)) (lf 103915996881045) (lf 131955422773452) (lf 131407411994799)) (node (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (lf 68723839311901) (lf 1843407) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 131407277777123)) (node (node (lf 117658348617879) (lf 3547567) (lf 117658348617879) (lf 117658348617879)) (lf 11216124835161333661736) (lf 15772278987) (lf 139104396091627)) (node (node (lf 12819112095) (lf 3441009) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 12544200348022960848916) (lf 141303419363565)) (node (node (lf 99517413531813) (lf 105565196386356) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 1843297) (lf 141304359002361))) (node (node (node (lf 1812127763) (lf 3457315) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 136355146301546) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 132506789404841)) (node (node (lf 101715631349909) (lf 3277139) (lf 101715631349909) (lf 101715631349909)) (lf 3959857203) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 10625612834976808796184) (lf 3539321) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1116994424494424216) (lf 14564384919) (lf 9445818464106941382832)) (node (node (lf 127004935774371) (lf 1867876) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956063) (lf 7181475939) (lf 141303956250849))) (node (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 1630279) (lf 13355938164705535475754)) (node (node (lf 12550643867) (lf 3440993) (lf 12550643867) (lf 12550643867)) (lf 29140480991253) (lf 1695943) (lf 69826438324303)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 855787295844155546) (lf 1117012018962530456) (lf 141303956054201)) (node (node (lf 10920724715757726105608) (lf 138550948364346) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1581121) (lf 15772442819) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 139652204838996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 1062977070778040516)) (node (node (lf 954862087519248530) (lf 3506491) (lf 954862087519248530) (lf 954862087519248530)) (lf 8781505959783715651750) (lf 1477224662940811272) (lf 68726792478797)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (lf 846776247694688404) (lf 5704933395) (lf 9372026984762366017742)) (node (node (lf 55528088969251) (lf 116559507521576) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919622172) (lf 17114603735) (lf 140754468831420))) (node (node (node (lf 647199) (lf 3490073) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 126459138850916) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 131407277777063)) (node (node (lf 13745439023113) (lf 3408201) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 5167996997) (lf 130307900350669)) (node (node (lf 1302683) (lf 3359091) (lf 1302683) (lf 1302683)) (lf 106115288703129) (lf 118761551593620) (lf 141303419363505)) (node (node (lf 810742502202319010) (lf 125356405981236) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100905971869) (lf 193520556703776) (lf 141304358969585))) (node (node (node (lf 82814444134824463330082835) (lf 3309861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 6778691653) (lf 136904835899561)) (node (node (lf 119307817394313) (lf 3473749) (lf 119307817394313) (lf 119307817394313)) (lf 3959840787) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 123708011454623) (lf 3391869) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455804051482) (lf 123709622509781) (lf 679987)) (node (node (lf 126455112851618) (lf 2031736) (lf 126455112851618) (lf 126455112851618)) (lf 106115691405487) (lf 6913024067) (lf 9482770506747171700960))) (node (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 5839118407) (lf 130307900334283)) (node (node (lf 12550627475) (lf 3539297) (lf 12550627475) (lf 12550627475)) (lf 11363464596172608782356) (lf 6510223439) (lf 110620845065368920025317422)) (node (node (lf 6644097059) (lf 102264782405656) (lf 6644097059) (lf 6644097059)) (lf 35738222026805) (lf 1654938) (lf 140754200232120)) (node (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (lf 35738356162593) (lf 59930162520101) (lf 3383707)))) (node (node (node (node (lf 145138219417609) (lf 3195157) (lf 145138219417609) (lf 145138219417609)) (node (lf 32438613270563) (lf 128657222615126) (lf 32438613270563) (lf 32438613270563)) (lf 141300197695649) (lf 1062977070777794724)) (node (node (lf 47830836387863) (lf 3277119) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446959) (lf 1663051) (lf 62129722662957)) (node (node (lf 2214846491) (lf 3244397) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 1744981) (lf 1974385)) (node (node (lf 55528894308389) (lf 126455112319016) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 1761487) (lf 25636626494))) (node (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 138553766936676) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 1071984270166999206)) (node (node (lf 10330320810210796666888) (lf 3539273) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132503030833321) (lf 6241787981) (lf 139104396091621)) (node (node (lf 1318945) (lf 3506547) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 118761551593620) (lf 132507057856689)) (node (node (lf 1026919682631073957) (lf 136351522422836) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401632412) (lf 15101272225) (lf 141304358904001))) (node (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 1117020816129425576)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148170899) (lf 7449731143) (lf 69826572574823)) (node (node (lf 123708011454617) (lf 3506557) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648939) (lf 123709622509721) (lf 2039929)) (node (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 106993846205060452603936802) (lf 9482761497348356702400))) (node (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 56630687948871) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (lf 103916265447603) (lf 7583965261) (lf 132507192090831)) (node (node (lf 11208532131) (lf 123155503644696) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 68725987057741) (lf 68726792364093)) (node (node (lf 128104984289447) (lf 131954281152576) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568160) (lf 1603340847750594596) (lf 3260681)))) (node (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 139652339056726) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 1612349146651181126)) (node (node (lf 118207768879251) (lf 3440961) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 51132995510293) (lf 1657386792662171728)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 2089119) (lf 17249067247))) (node (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 136354877866086) (lf 4094009387) (lf 4094009387)) (lf 1017924579749298371) (lf 132506789404901)) (node (node (lf 10330428900450345582600) (lf 3342667) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1080961229026328744) (lf 7315628109) (lf 139104396091565)) (node (node (lf 35736342732825) (lf 3424633) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 1540278906820018198) (lf 9445818464107210014928)) (node (node (lf 56628003266595) (lf 1572928) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 123709622460577) (lf 141304224751809))) (node (node (node (lf 1220629) (lf 3506473) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 125358017388738) (lf 61030211084331)) (node (node (lf 1270031589472165906) (lf 3342685) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1482805) (lf 16040730831) (lf 69826572574767)) (node (node (lf 1008911880453079192) (lf 3408255) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 105015911211163) (lf 136903762026649) (lf 25233924152)) (node (node (lf 26940786647049) (lf 126456320278586) (lf 26940786647049) (lf 26940786647049)) (lf 1144019871287689390) (lf 15369789603) (lf 3219847))) (node (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 127008023109831) (lf 1941613)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (lf 103915996995733) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 12839366271999003951132) (lf 1711436585126035516)) (node (node (lf 97318121808009) (lf 117661971955796) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 130307766132963) (lf 3260685))))) (node (node (node (node (node (lf 141841429446674) (lf 3244303) (lf 141841429446674) (lf 141841429446674)) (node (lf 6789194545579406164104) (lf 131955623329876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 130307766132901)) (node (node (lf 810733705035423890) (lf 3391803) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819226791) (lf 5436399625) (lf 68726792478821)) (node (node (lf 10537361557) (lf 3506535) (lf 10537361557) (lf 10537361557)) (lf 846777897163571364) (lf 131956429430990) (lf 140203773485231)) (node (node (lf 8338730055520019054755) (lf 1376296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 2089185) (lf 17181941948))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 128108608643271)) (node (node (lf 117658348609682) (lf 3178821) (lf 117658348609682) (lf 117658348609682)) (lf 97318524526761) (lf 15772246211) (lf 132507057873101)) (node (node (lf 1319071) (lf 3457393) (lf 1319071) (lf 1319071)) (lf 11511056563710483300376) (lf 1531274456545656852) (lf 141303419363561)) (node (node (lf 125905692598437) (lf 116560312827956) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 53332555735073) (lf 141304359002353))) (node (node (node (lf 3422740499) (lf 3178789) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 138554169589866) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 136904835915945)) (node (node (lf 119307817394325) (lf 3375445) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 10625756950164884652056) (lf 3187075) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1116998273120665752) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 127005338443943) (lf 1884262) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 6778806339) (lf 141303956250817))) (node (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 5302181955) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 3473761) (lf 102815008776339) (lf 102815008776339)) (lf 33538930286629) (lf 16040714439) (lf 69826438324271)) (node (node (lf 6644080675) (lf 92369177608216) (lf 6644080675) (lf 6644080675)) (lf 846779546229620890) (lf 1117015867454570648) (lf 136904835801273)) (node (node (lf 10920724719606218145800) (lf 139650460008506) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738356260921) (lf 15772442787) (lf 3482023)))) (node (node (node (node (lf 13020446866) (lf 3391763) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123400) (lf 123159664394326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 1062977070778040484)) (node (node (lf 954862087519273109) (lf 3522875) (lf 954862087519273109) (lf 954862087519273109)) (lf 1450033) (lf 180324605132808) (lf 68726792478765)) (node (node (lf 12684861589) (lf 3457387) (lf 12684861589) (lf 12684861589)) (lf 846777897163456660) (lf 5839151171) (lf 9372026984762366017710)) (node (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 15101255839) (lf 2089087))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 128658162139236) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 128108608413863)) (node (node (lf 18143619768329) (lf 3424585) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 6241755211) (lf 130307900350637)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 14497259668) (lf 132507191877809)) (node (node (lf 1026915284316102818) (lf 126455917625396) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7084401006900703232156) (lf 1585320401323032608) (lf 141304358969569))) (node (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 139654083887216) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 136905372803241)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11289668610479358230546) (lf 5436465223) (lf 1957999)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455803985946) (lf 136903762043093) (lf 203416228479026)) (node (node (lf 126455515512999) (lf 2064508) (lf 126455515512999) (lf 126455515512999)) (lf 106115691405471) (lf 6913024035) (lf 9482770506747171569856))) (node (node (node (lf 10182836931263069331474) (lf 3309873) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228243499) (lf 6912860231) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 3162467) (lf 837756402579759250) (lf 837756402579759250)) (lf 11363446580124630417428) (lf 7583965263) (lf 110621361574202983892762670)) (node (node (lf 3422904355) (lf 105563317338136) (lf 3422904355) (lf 3422904355)) (lf 35738222026797) (lf 53332555767885) (lf 136904768684216)) (node (node (lf 128104447402149) (lf 125357211287616) (lf 128104447402149) (lf 128104447402149)) (lf 35738222010401) (lf 55531981545509) (lf 3178761)))) (node (node (node (node (lf 1245321) (lf 3227925) (lf 1245321) (lf 1245321)) (node (lf 10994520702001000833058) (lf 131955757547606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197630113) (lf 1892455)) (node (node (lf 1252017190694215698) (lf 3350935) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 35737416605737) (lf 1486230763086635074) (lf 68727060930637)) (node (node (lf 2214846487) (lf 3309933) (lf 2214846487) (lf 2214846487)) (lf 66524816023605) (lf 51132995625029) (lf 62129856946257)) (node (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 2089175) (lf 210015244632126))) (node (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 1044962122311188646)) (node (node (lf 10330428900450345598996) (lf 3162443) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 132504104607917) (lf 7315529805) (lf 132507057823949)) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 1761367) (lf 141303419347121)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 17248821457) (lf 141304358772929))) (node (node (node (lf 12013723795) (lf 3408169) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 125908377182403) (lf 1117024664621465768)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824099) (lf 14027448523) (lf 62129856897103)) (node (node (lf 864779649745649816) (lf 3539325) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399648923) (lf 136903762043033) (lf 3080313)) (node (node (lf 31338833174565) (lf 117660227125306) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 15504023779) (lf 3162371))) (node (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 118211393151171) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (lf 101716973740197) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 68725987057693) (lf 208915598770268)) (node (node (lf 128105521160359) (lf 136352327729216) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779502624) (lf 1603336999258325028) (lf 3178765)))) (node (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 129204361732267) (lf 125359358771296) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 1612349146651181094)) (node (node (lf 118208171548823) (lf 3473729) (lf 118208171548823) (lf 118208171548823)) (lf 11215908654132681343016) (lf 15772262603) (lf 110016382146554406048989228)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 1531274456545771588) (lf 1657386792662171696)) (node (node (lf 125905424130211) (lf 139649252048936) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 17114521807) (lf 17249067199))) (node (node (node (lf 1812111379) (lf 3326241) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 138553901154406) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 136904835916005)) (node (node (lf 88520954929301) (lf 3211601) (lf 88520954929301) (lf 88520954929301)) (lf 1080969475564880044) (lf 14027432139) (lf 139104127590605)) (node (node (lf 53328528777241) (lf 3449251) (lf 53328528777241) (lf 53328528777241)) (lf 864792845361676440) (lf 188022327394326) (lf 9445818464107210014896)) (node (node (lf 1324083581899038754) (lf 1736788) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356244511) (lf 1153045214162190496) (lf 141304224686305))) (node (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 125358554259650) (lf 59930565173291)) (node (node (lf 10671595675) (lf 3318163) (lf 10671595675) (lf 10671595675)) (lf 33538930286643) (lf 13893198023) (lf 69826438324327)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 102816351084699) (lf 136904298930329) (lf 25233924152)) (node (node (lf 31338833158153) (lf 128655343566906) (lf 31338833158153) (lf 31338833158153)) (lf 1144019871287689374) (lf 15772475619) (lf 3227907))) (node (node (node (lf 99516339658901) (lf 3227961) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 117661570228418) (lf 62129722712165)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 99517816152213) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (lf 35738221977629) (lf 12839492374438441746460) (lf 1711436585126035516)) (node (node (lf 128104984289445) (lf 123159530176596) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421857) (lf 128108474425541) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75438f4a6594ca23da635c4f90e3931a627c872298cf11c43104c658dbe187a631c44b0be531862208469091d317e28787d898bb1efc3c14c5b887e14ca62cc57318af142c2868a7e98ab1714344844f0be5314e32187b90ed531463438778989f1ee43c14c4d8b8a312e33f85f2989304f403380b690a3001c42887db92921f6a623c14115272a4c01844b18cd219942588496988b1a1c5374c4380ce0bb25a6c06b169929e653c88fe98830c5c162836d05d530fe3fb8020987b0e0418b8c3b98521dea533ca67127930e62848c3780d6148261ac44d0be530ce18e875a986309c410b4a8991f217ca3ecc7d9151130be2388538985b299c4654c2b92861fa42904c2996d62542613c3810ef5309603582ec984717cc53388f698431a0460fc77717d72fac4a6491f80621bb440588df123d22de58c85f48f2f0f043cb4461928e22da1d9c433098211821d8c3b300460ec2604c7c118112e662808b98983b015c0514b2787522c9a60dc4c7098a183260cc6fd039218d260acc15182f1afc3c14c15968a1e0a5f0c47d17c1304e006847b182318cc607c6370dfa072a606c6fd0e89301e3c186bf0d82301a605c5d70c2130263c186bd0d76301e0148c0587521e1a601c3191803004c05e4bff943a153c5064bfd874a0c225fdc5510a952b4e37e8ad297f30c5c3ad4bf795721d5a5fac2af0e892fce13f873c97e30acc1084bef838608325f6c52311922fae3f18be992761d5a5f3c79517cb257c5f1cb6f0ead22c649488b096272c4c3ab47e7891e22c43f389410ead2f8637d863297bf19f43064bdd8d9e2de25edcb1f12752f6619a876c97af0cd43b54bd58fda234429c4bd3961e252a5e8c795179f2bd429c4bcd927e23525e5c95b11a12f2614e81e8978f2bac4794bc580620f2c404891d11292f0e2e58bc188e218725dfc5d90ce92ef62ec8752977706a432585d90d46183a597c32b165d2ee6168838f060d203619582b908311f8601887e110192ede1bb834c976b13e42d64bb391fe256c4554bb18ea219d25d7c74d0a452eb62d38492975710c42404ba989f2124a5d3c39b0f152e96076836897471adc0144ba1874a1e1a42fc7eb10bd2e7e374879090b324fc42c4b9d961e23ca5cdc8f915d12e6635b874696e71aec5b94b9794ca21da5caca6511952e4e36a8b918b8618725c7c471171b170c3104b8b8b861b5430f485796ea215a5c4c791170f2c3c4704b85850e00e23f2c7e511c92a8e55189589707190c3b44b8190ea226a5bfc5ad16fb13443c84b7b865e1db243ac94f10e92de657f879096ef22b45bac94f11e92dce35e802896e3250c416c8eb10592dbe3f2893c905f251c4174b6d927a24fc44e4b6b8fca24f43ac4b6982660f825b3c36b0f0d2d961688362906325244184b638d222b9a5b0c4a70ad92d7e3ad8b5d96221e525adc53909aa1e425acc6db0f212d5e3f689590f292d5615c842096a70e6c1b14b51860a184a42dc85b07e61f9c44f4b4f88b200a25a6c5090a452d2e1b8877a96931f9c42d4b4788a614aa5a2c6c100512d0e3238b4186721daa59fc6f90f452cf649d8b3b929e253259cc553166f1f243b44b35961e21ca599c54f0edd2cc6197876a965f0ae4211487d8fd621f2596c55315dd2cae46487e3165324ec3ad4b27874e00a2467c75d1276253c43a82ee8fd31fa44674b258f7a1db247cc523119b23e449488cc9647233c475887a964322b458fc94f11912c7658788aa96370ccc3b74b19955a21e258bc1a904112c5636a875f16271e4c588c939161f256c4ac4b0d95d624e2585cab90eb92c2649e893f12492c1e237861c960b170c2fb4b03916224a44a04aff95fe2562429c93710a52c061a588858fda221257fc7ed12721d7257ec7ab0f052176459885c8fbb00c43ee880495f718fc3b448b38fd222ca57cc7d9105e037257bc4750a711f763ee883101b92bd646a893f12bd2bce19787c70ed52bc63ae8ab7956e21d2577c7c50ed1219e48e886695db0b141bb82ea95d7256c47f4ae9889a17da573c5c30be92b9622c852915c70c34570c3a3074200a256fc6110c1e132435c802895bb184430784c908b52b6e2738acc95b31c2c273803895af08b433d4ad58b8a19fc3324ad38df600e2568c6f10cf52b3e2e286870cc524264ad8908959b0a2c01c4acb8986094c0144ac38bb62b0a564c6d114412b1e261856c958b130c3c14ac38bba003a560c21d06c92afe1ec83d700712af62f18752957717743a94ab991ea2ade4a7893a956b1d64513490592522412535ca6b000d2ace02e852095630bac0c48612955f0f3c1b14aad8fce23e2555caa311a12aa62ce8aa78b3600e2552c5df0ea52a8e3f688c69543184c306864d035929f6003819714f92a7e1cf8a74953b0b5c54dc2d9001d2a6633a867b04be2a5e2618028952b03b40074a93900a2a460108a8f8fba1fe2546c28900712a2e368861e95131f5c0034a878bca129c33c4a858bca179c0074a8380ca2a060368a7f800e29f601087d7128e1fda53dc8d114f31fb453bc9390ead29d635986b1005129ce168838f06c529c63488a6f87021de2536c4a1087929ae01887db12922012534c8050061299e3bb8a658fca2542531c92d12b624e2530c435086619ca52fc317137929764de8a5b8642261a52cc9bd062e268252bc1070051) (q (ReplayFast.packedGroup 6 0x218a424c949109120564a488149023251c408480f928e203a449c947112521864a38860909f251c427481d928e2072422c93f1089202e49f880a911f253c497404d929e0132443c94f110d210e4ad88429013256c4044871914a223a400c8eb100105ce49481728e9f24d43a7484592621d3a421c92d0e9d2106499874e8bab23c42ea481191de1752289c8c50a25203e4618512859f21c41674173908a05ca405c84302e520264208172809b203c026480190220132018c80b00611ff640480308043200401047fb8ff600823efc7fd0041001e3ef800695af179c56b4d498b8635226f5c059197535a62e18d6898930c546244de98da22f0a5a0c64d16812d4e1688b529833178c60c4ad18bbe2b426cdc24f1b35379e1978bb89b170cac6c54d4b8982352a6f2c64d0edd211e0ce81a504611f5e2e185cd0b9e001c0cd87d7128e211a6f1c24d057d37860a1831507e9377e01383b89bbb005c107821102ea07426edc9590f2537660a784229baf13a426d874489bb1cfc26e87469bab0e543c34dd3894a177c3818672921f24a4487494d929a1d6a6e8c1b708ca18da6e7c9391b9b2c3c6494dcb8cde15b243bc93f10ed36e616c83629217253c4854805820a10723fccdbb0dca00c440289490ff236e4347868d004125364a6893a9b9304b41b14dc78d4e1aa40144dc5844a0d826e1c1010ef5200e40180309b83094c1184dbf88e235f26dec491092610942284dbb8aee0e243bd4db98ef21ddc1c483870aea00826dbc06707120bb26dac10105d936ce0bb83608fff008446f87fe9b631d242f94daf97c624926d6c6810ef136ae2de8746898f1cfc263874499b713e466d87909b53049c2104da79676234a6d2c5570ed935e66bc871c9b472f4c67547db8fb6001a6d0c29f151f0084547886c97632ec41b048a9926e22a26cfc05d05d9235649f88d50a75367602881070119366e0bb81b29b3305fc0be83609b2f256438f4d95831206dc104494d929e25343bc4d9389861b226c8c6df0f21363e11683609b1b0b441b04d8b83522ee26c4c36b0835361e090810502b135f66be861c9b0b193c3b54d838c9a1daa6c0c6910ef1336638e88ff99b223fa6bfc4a3087935f63a4853c9af71c7c6bcc77917472cec4914a9986d20d840848a988d8b1ae45d146c38d86009c3624d7798ea324a6bac7931ae70f044de43df804a008c36343dd87be00cc1ee4c9f88e21d5c64f853e9a57254447285771a561dea6b8c47f09b2139c3a04d6f8b5a133c29c4d6d804a009c1d74d6b89f21b44340871c9ad31d6458686209acf0c2c183810f011135964ef837113e5358e26385029ac3193c646492f925e1d3a6afc4850b5135760cf860e9ab71bfc6acc3d70f45355e32486149aab0b144dd4d538a9e14ba58cc195163232e26a8c00b001a34526a7c5c30b8a28e26a6c1090ad9215e42b81e49007251c4014b1996320baa6a5c4330951352630e8bc70be5351e0878b7291931d3c46485389237251c48d4d458062025c404891d104523d64a788f49a870b1417548cd8a3e23342fb4d41889a122c590851e9a7f1eb43b44d3d8d0e1dda69dc29d0e4534e6348844d1a6f1ddc69acb950a3d232e49f88ca91ef24fc47b4829927e20a2693cd2712c134ce3d8876c9a631f1c5c14d2f867e1dba696c7c716f522be49f88ae9a5703ec2d54d2980fa0c22693c9050c39349633883689a4706a41034d2180b203ba68fc5c30d2230d268ec3370831346e1dd83f89a3313e40a185ae9a2f14e430e890511ad345616d87529a27249c44f4d11972632bc3ca4d0f995e1e42686c29d0cfe31a2685c2d11779342631f86349a0f327c3af4d058da6336c6494d0392c21c84493c929124d34062388cff89f2122a5edc75717b6147a67ec2d50ea533ee2eb81a90c8218425c8c471172133e633f8c8099ef1b542388cf5979e1e42679c6410c19201e403803099e311c429e4cef8c7a1832676cb870b5523a647588e899d71a043bb4ce9967a1dfa673c1890be9339633e860e99c70ddc3bd4ce18eb21a445334cdf95d6252a66ec95710fa0baa66dc71d12b3256466cc95b1241335e389867299ab020c06c4cd397a61dea668c777199f2f4c3c84ccd94ce1d62665c6d519932f943c84cc78b561dec662cb3b11c523d647a8ae699870eec3d14c9588ca3252660c07d061932fe1f485aa997b0d040418346997732ac3a94cb9832a2b9a65bc67d0be532d665887e50ead32ce03582ee996313e42d44caf92be240e49f8902995b06541758b1915d130ae615875c91a3177c33947ed88e213e429c88d10fda23842d44cab8012002c2f448c991a6253c49747e391921f8c654c8e30b55329e28484711557113429c8aab0a3d24f619181430eb616ac3f2c7e5127932961b5877a994706545824ca1853a079a64fcbcb1271327614e871e99371b3c3a04c998a12147a64bc17b0ea53256367861c99271b4c3c84c918d9e1e42647cbf715d13236199876a9917142429047f78042125c23087f699132fdc2fa4c878ebe2ae42fa4c858a12298e3a78a630eb9320e0a18bb4990317142fa4c7f8f4e1e0a63ecaf105e531ee191875c98f330d422688f8914725941fa87eb8fd6228a63bc4a90ad931d64ac87ed11e617d2639c6df0c391df628485710a422e543be4c718be631be5328c5098db) (ReplayFast.packedGroup 6 0x25ea3c2c987106e3c543c287831e3a1e0c5b38c09180a29d470c4b678cfa257c4ae88f71cb11e1641b89871e2a1e145b3895f0f2a0f047938f2113dd3c9e3c3836b1a8621e4556867d1e4b11342fd478586921e141b58d4310e63c7e5878e1e9e2b065478f8f151c393c8e36a89f09e431aac35a89f3192627d278bc9ef1dae192436a89f49e2b065478f8f1507923c5a78fc7831e3b30146038c0914ea3c6e51886d3145d3c564b287eb12ba221c4af8f1513793a164f986d313e92d9e43b8b66906f261c3c8895f10ee3ad441b8e8516cd369619d8da49cb317d43a48e589d0b0f243c8802b12be21dc75a8f0b058a258c474895d110e062c3c3836b05da0d341a58065022a16ac2b78519187e3a144224f1792ca1fac78689bc906f261c3c8895f10ee3c2c41b8d731e2e2d9e5b38d429e2f1e440ca87830f0e0ea478b4837930e1e444af895d110e25943f58f1510ee3c2c162878706d60bb41a6806500d6037441a882f106e05144b188e90fbe15bc2d54f19980e271278bc961124e19f45b98c0714621c7c38e82931c853c5643b8f0b058a0f041b683f31a860bb41a6834b05220a5c0c5806501ba219e419883510ce0864003850b0ba22112789c06b1bc22e041764f118bce088c33a4f0f8a1214ea786c36d02760fd2785c2c506ea3c2603682ec9e0f049c20f4f0585da03d41a64f038026079a75dc6110c1a05d475d48319062218c10c83511e0300fc06e4efb8bae1a8c77d4eff8026124a77ec5d71df718f430744f78d2613dc38e4ef9832a2bc46a14ef7832a17ea777c3a9164e2b14264856d1dde14ca3eec7dd139d3a4e4b287eb12ba221c4af8877058a0f041b68e928fbb3bdc4df427181ea09c43ee4ef786923bb63c3878304be3bb435586bf00523bd6084810f1de715b42998ef189c2352a776c7870f06097c776810f00522b142b68eef80a2384a776c25f0a66132422e802908663532775c6f10c653ba643889649dcf288436a8a249dcb15cc2b78a909dc70c6c75ac2c51d69146e17787490a3617da770c18b0322315a76fc50b0a1a1f6276ec56f1d813b6e3b689bd1db30cec4b54ed793de18fc4f84ed580d6259a769c3c106422d7a768c6a100422462767c67f1a0b13e46824ecd8cfe3b2e27c86d30e393b262a787689d8f06ec0dc8a6a9d8b0db417648a78272200c4534ec38aa214aa760c4f30b513afe09a841e9d7b18443068ebb84ba06b275ccc1b0a053ade14e83f29d6b0dcc759c19105d53ac60f481e702c20702477c29d11dd3abe27c8a429d5b118461f4eab8c7e192427c8a3a9cdf14244af896311962f347374bd597aa24e2754c8e90b512e2636a8b8919613a9e21f818918153a96006817515b93a8e2848cf69d431e546f08e9f8fd6259274ec5cb1d3711c468b4e998c92183a74bc29d06260fca74ac33b0ee13a4e176834d1bc20fd4079803f022a3a4606e8071102e20ca747c5cb0dbe223c746c95d0f213a2e273847e9d13175c31f86329d0f0a746344e8590c21f642e882189d07115c21e4e818bae183273fc4d90a0539f614987209cf70f241e38a929cf30c6c3ac4e77925a2adc5fc4e758c861daa739c31105d9399e2ae8e669ce3205c3fd4e6f91d239b629c85a91cd7121428f4e69858a223a733c33b0ed939963c187871cc70ea453a4e61878e351272fc88f12b9397633e87829cb705143ef883c9cb30b1458f8875111e0bbc6a185c70b9201b403283730fb230fc72bc56f1cab113c28f4e53906e0512728ce5106420c5c4c24e5193160c6c4d24e4f92be2dbc726c7591c97261c18d89a0925b0db44964e49843e19da723c59f0b43168401c4e45801e10e42a54a99845a2a62721c4f709e22a4a720cb3d18a138fe04283a3061138f64c3832512d538ee4e48687138938e6192801303d138de09381589c6b1b1401484590c2538ce1428289030d38c60e4863a9c5f08b46e386749c5b371c3394e2b806e1384714c67b11e208ba713c4e514d938964be8d6b12f1388e09880a49c43136c2834c658b96319270fc9bb1c3b35cc3ca4e119c22386e5248687146d38664e58e179926272270aca49149e290436886629c2704b40774e119492382c51b4e0f9a9e383634385f29c1717142f94df39be6290c3438a309c1313a43898e078066168a702c5e71c070b4c3a94e018e4e1cc43394dff8bca1d4a6fec131014d37ee2f0863295932b245114df985a61d4c0bd83069bef0c2418782d3035d37d64c3831f12d537ce3408691145d37c62ec8457094e14cc33988f10ada1ab452b4def850200e26f6c9c5126e26826f1c2bd04b230561268674982710cc2298948926b002416a893492b70ddc3488937172e1de24a7c02501dd252633988f10d99251e33a893f8c2623ae0bb88ea926f0654576493580fa24ce185830904b606ba498c117100524be253849f08ba14aa496c2c5062624a60ca82ea923b176422b8913894e10f2478c67304a619ea477c143063e0fea475c24f0359237e0c98ae6918b178460948c38f86305244bc2791bc5008644b8020907f225c41f481b912e206a018c8df006122ee46f88ba8ffb24743fe47df923a1f7a3fac91d0fe90b3e49b82ce800f24dc003487f926e21fa425c9371095208649b8820902f24dc40b47f3926e1fca2eac9490ba922e64a48912914b252445c48639292))) (q (q (ReplayFast.packedGroup 6 0xfd27bfc8370b56394e40180f91ca5046e08d804501b910be21789d09efb13b423684909ef7047c08c80ba9ef304747ad442f885e270a7bbc57d0fbe236a782cc2906ee0b14671877908862bc6080846795e20bb2221c4bd0afa23747ab8020885f110c21784671e0a261a7bac02b04313dce43c88b109153c161628377137e3c14188831b06321e544af895d10ee2f34443834d06962cec162837719c636ec3bc8575047e27343b68f4d9ee63daa782cf051e992c065808f05858a0ddc7824f4d9e9a2c06162837719c61de42ba8b010f2a257c4ae882910ee221c176834d0fbe00fc7ad881902360454038801301753dce61f87df0ff620bc40c8f5f00e20374178811b031614fc29d842d000d3c166dd8951129621dc4428f049ee336ec5cb8db696030b145804e719ce201c2233c467130d3dbe4aa88e90b553b062ba8ec09adf207c41c8a69028a35ba04bc53f0a72012404b461b87820f1c1e482c506ee186c3ad893b12722cec43a8887161e338c6dd87791a860bb42ba824900be2a443ef8c3f0ffe1e44534883510c2245c3fc86db01ba1a7c1a8818f0431186e1bb875b127624e44a18b3b10ea2c3c4748ce31b761de46a1857504923ca2233c443085e119c30d89bf063235cc733896a9edb0bc479680709ecf29943bc4f2d807a144429d4f2995223da45344d6f8b5a35bc2678511012e14fa330c7fd0cc2206400080709cb31b7c51e461b885e110c796846683230644178448d89da16b2233c4670c363ca41bb82c510ee0bb46db8d4303163ad442c83c707923d9c4a58955110a2c3c4748791091a3d6c61f835110c23964401448d8f220f041e383c9058a0ddc2ba88370b5616a40188a690162390c42a886f091a20c27b3c377058a21dc176805f1b6e017449b8eb51a860f1c1e48ce30ef215d47ad8c3f0ffe3d8c40189171ece0d4443889650f221fe436d869e9ecf21dc6db8575187e21840c58f65108a143c4df8d5313813ca643b8377058a0bb47b3895511d23ca42bb80f90b553dae2a7855d12e53ca67b3895511d2252c58788771d6a0f041e383c91e523da641b8b7d0aea396e72d85ac9e5321dc75a87fd14d220f454881450aea3ca27b3c37710ee350c0c582c505da3ad41e083c70792338c6dd87790aea3d6c61f8a910fbe218441c8819028a01c40218803108a3d941a8888d10e223a44b28b7e9ecb197c10c461b911225444af8f6510f221cc5a487910d9e0ddc3bc867d078e0f243fc861b099a2e7c36d89c91396271c2ef86430ce61cf424f85028c370f1c1e487fd14d220d4671857506ee1de46dd83c707920b1454887f9032208fc34e824506a2037402580010006210c30d85d49ecb25447b2446788ce25445b3cb6f16cd396637282188cc31ff45348819106201c4021803f108a19841a8448d8dbe0a8c0e081e688cf338c6dd85751cb221dc4578bcd16de0b1475a87df10320ddc176805d15220f1c1e4875b141229a42978533087e13b47b3805f00263d8c233848c9ecf2824038897f008600f42a8853b1431396672c8f6592be222467185751b760f1c1e482c506ee350c75a8f5b03161ffc1a8886904321fe43c84f639a863ad47b0c18b14fd3d7e28880450a753d7622b852a8c37186c0f04f5b858a3ad417687df007e20d406e4f599b3e14ba289c001000a144a7abcaf11dc5110e22189d09eab04642d54443885e110c7a789c29ea71ffc43482189ea301941784b019d6a08fc58088729e7326441628377144e0c6c77c8a1f156a24ec49c8b3b110e2c3c3bc834b0f2619f432e82130d9e3ce433a8a229e9f15c46718f4d96ae252a785c2c51e160bb403280dc9e9314340328520888710bc7a48443138539b62b1876c979f2f3c5cf4443930e35cc22183190ae2338c4b5895511d225445e688cb1e9a14247364f4d9b4a27027a4cf491322266c2b88beb19c53d261e383c91e92289c18d87591e970c6c1628377127624e459d8875110e338c3bc8ee31a863c2c17684bd0316019428c8c3f0ff6001c421882f10c2174406e821906a13d2679684438ae2338c4aa88e912962c3c4a8887711960f1c1e482c506ee350c7858eb505da062c03288371006110c534442f885e2682777c7831dde1e1a7a3c5c513613d164d986d5135d3d0e4d886d313653d0603480bc9e7f170c5744443987e110c3ed4f3d914a29a279dc5c90b8e1f6a217c42f13853ce62eb85d914421b7c5114f37944a1b4c511442f885e273a79ac50b0a1a1f6a5d6c87b105a1fa443c88b1155a01ac009844d1e4e2eb46014f338bb2183a798c5d71d1211ec56e4e6182fa08ba3eec3c91cc110be3ee842f13a13cbe1b68f128f0b142450e442f885e1e147978e4b13353cbe3c2842f1e5b0c6c4e64f2b889a148a794c4f30b5d3c9e226851f0e922ba2135c26b04ea078278ec75b12762c7c401880714d230fc7728443000e14340328c2a8887142c221851e9e332dbc4444e5990fa25145b3c75b139920de5be85a8885f261c3c28313137a0b144c38e5906323c643c18f1d16ce23cc47d8bcb161e1fa43ca83c9078e20dc28485391086135421785c914d21f6c22680650a4520de6028c0914ea20dc36989c11b4a25f2790c8e3196139663c1879112be23dc72c8f19832a3c6278ac4850b59396678c8b678cfa30142fa85c514ea272241bca151b4a) (ReplayFast.packedGroup 6 0x190c3b74ff5863e3e2a7efc6dd05263f7a7f9cfe91fde30fc7f8c5750d2e1dda7f7c5771fdb0dec3bd413989f232c476085ad0aee04e27f5c8e51a563b0461f4fe986f23f9e34c877898db2e2c3488c6d15cd3f96401880710d6214c75882a3048a3f8e1bc87789fc31a3c3bc4fdf9a061e4a7eec31f02860fe27edc5cf0372187a7ecc4331fab130422e4f519ea226827c0c3c11f013e6e7b78ce29eff11c42454f798fe61fea411c82309153dd62ca80389edb036c1a8446988d23aaa7b5c05d0a653d9602e852e9ea303cc4e84f4f82e23d92749c87705d9219e07b8f7681e703cc4e1461b832a3d4479d442f8ffe21a41bb82c51d250dd61bb887310fa2c3c4ab879119c61de436d85790af61a6473d40f3930e219c30d842f01e60dd47a789be9eb7116c3094f4d8ffe3d6c4348f7486eb0dd46b94b97863230921bac7c706e92df65cb82ec86eb3d341ba8f6b12aa23a44a58b0f12a221dc1e083c707922df40c88f7f1ed315c44df4b7d9ed62554474894b161e1e44162837712a221dc45788cb1eda26fc7b4806d05e2077c0c58b7d0a423cd47c74f6987820f1c1e48f691ee33ec42d54f6d8aee3db21bacf6b12aa23a44a58b0f12a221dc75a8377058a21dc17683750f220f041e383c91efe3db62ba85711cf61b6c5034f6b87820f1c1e4837719c636ec3bc85750ae2281c34c8e7b0fbe1b6c41e879112c623a47cd4f4d878e0f241bb82c506323dc47a68951129621dc4428b0f15da0bb475a8791031601ac5038c930db620c47c74f4d858a0c647b883c706ee338c3bc85750ae2281c34086991cf61ffc36d88690f22257c4ae8877110e3a4e5768f791fa903ce07985151ae63a4a693c6e908de349c5cf4eab8a1e14e26b7c001007e064410c4b0185321a6438f488d99c633142d440f38c3610bc3e383e510ce2234079895f12ba25844b18877179a2cec443892711d2272c76c83770ef21a4434c868119c615d46dd8515058a35bc580834d06963d34297805d05e2076c75586d51f913aae297805d05e2062c3b78f531d561c827a9c6dd1ea53ce63ff88689adf0ddc3bc869919c615d46dd82c507920f1c6b78f6b0a5e390c02e82ed05e2076c39086db1e7135be1e383c9152235ba411cbcb115503ce3ca83c707921e443e383e51396324c36d88231ed63ce44a8894b12aa21dc44288e9078e0f241bb8f8f10c63db42bb85ab00360b1407c80f305e23f561a8818b04313db67d885ab0aea14bc02e819115213aae75589c49e730ddc6718dbb1e71208e1f28ed90f8e272c3ca8c930f221b6c36a8fd5179a21dc36783c707923db42ae876112f625e43fe85df104618cc23280969edb3db42bb8dbb1faf25544748cb09edb0ddc1628f8f102a14547eb81951ed93f5e3b789c50c7e271a7eac7910db61e541e383c906ee23944a88dbb0ef21c5c7e9cfb10b59223630d842f0f8e14544338377058a0c647b8888d12be257443b8b3b110e2bb41768eb519c62c043bc818b00ba017c2ba83c9078e354c7ad8c3f06a221847b28219111e1a0450b850f1ec5223630d8867085e1f1c4464fd18a9e3f1e31f876e911b1e443ca89cb19261b6c44688771fa1223618c8aed03163ad41bb82c505da0f1c1e48f711f1e390c7e388310aea3aa44464fd1878e0f2416283191ee20ddc4a88ce31e731de440185750d3230fa797c3151e5d219e4c3861b085e3ce443389ce9f9f155c3b74fcd836e2e2a7e5c5090a713c2e27c86d50e39219e3de87b91c3a257c4ae8965110e1fac4338fc51379219e43b82c5140e27d41e0836d06263c341f982ed1a860d341a58eb5052200fc0c588671e153f2627c87209f8f0c646218eb515213f161e08e9786da3a5a7cfc3c10f2904e609c8a929e73273c79c8f9e9d271e5474989bc9f87384c2b64f9f885e186c3de89bd0a2a3a4c3ca4191858a0dcc0c84f39885e186c4e787bd1ae53c1626f84a88c37186c4e64ab58d46183230dcf9f0c36264418d8f0513fe2ad479c83c9078e3d2a782c51506363c1230dc61b0636261a30dcaff1f3e186c3ca4fc18c263efe47586789f7b18f42eb86b50c1d3eee1e08fb986da3782749c3131d253ede27c8cb101fa16b27cfcf9f17ca27327cfcf9f13851a0e27a86830e393ed62f387529f3f27347cf89ce9f67004c2474fad9f5615b27cfcf9f130d3e86096856c9f3f10bc18d8fad1f3e3e842174fb1828a1ff441e4fad9f5a3e827d7c01316f93eb618d8c331276250c474894111623d5c3c887950db621d462183c707923e3c7218a910b5212e477f4fab820e01440434f9f8eb224ec4a1887511d23b8c3c886db0f2a0f041e383c91f3d3e867d0879486eb1e541e083c707920b141ba8db51efe0bb27cfcf9f0ffa36d441e8f9a9f53221c44d4fa781c6003a7d2c9bd0f82272a7d1ca750f153e864e587c11ae536d61628db49f3f1e541e383c90f221b6c3fe883d07820b147cd8f7f06ea0bb27cec6ab0f1536d61ba8db49f37051472185ac9f3329a443182189f2f1aac3094c43858a0dd46214f2f858a3cba7cac82911c93e4e10986749eaf0c6c7ab4f9186f21de411f834a9cfb1b7473e4f8f87920f1c5344b7d96fa13542484f8d8d3a237a7c5c3c11f0510be21789a09f1301ec0884f878f2a0f1c1e4877b0eee16a441b8379096e2a4a7c2c4bf0a053e0e1b88f818286)) (q (ReplayFast.packedGroup 6 0x1e1c823c783073a0e7c2648028a08b03942b6504392a21de2820c8f70be540fe1b1825106d140f638e903b96121d62136c26d02d2085a6e0cb6506ce0a0c6e050398352183a81bc381062606547cc50358b8240ce44485f2a03b0b5c0074fff993a3f965ba89229fbf1ddc7edc4b51eed3e6647b88771ec317d47abc74b05d53d362978fab125e15b20abc12702ad210642085f29e971abc35683070616043c0144eeb8b920b1c4224a7d831e29f276dc5df1dd53ad61c3869d0ef139e62e482c7111d31b636a87910daa170c348895f12ba258447b89031676249c57385f3171631b43bb87790e3e091c0b084b904ce040c54887ff10da213414f8a6f0331393e1968bb89c5304a40514d6f8bc2341e2f1800e99eb017c16482ec99cb0e0418a887711ee0bcc175806700be1d2c16385f50bee1a6c34e844114fd2a2e2e58a8a98bb181c30484ca90631d44714444390623d444e683c7079239e47a58e7912762cec67183770ef221d418d8db50b4a110a5d5c6f10c692c7628787da956f12f47bb48d58a9613945d548c3856200e2418c4851062273a444c43f0a5520c66048d729023116467747dd8a0216fa330c6b518b9186e60489ee8bab01742334525856e1d0a277c2a303c112263df8786890b000c4c3442f80d630cc55b82ec8857393c3ca437582c608ec10c41e38db611b467a41dba03a254a0b3c167033506462848d070a75000e4618f5100061f720b8c18919c9018e3e48e66805f22244af88d480070ddc16280030abe15642a9802f00c61e544af895d10ee2f3459d888719c61de47f4834b069a1a5c34080f70fbe20d4292831912e217544b9406380c60c644b8842b12e5018e162837700c625444a58877161e26fc5cb819112e5018e1bb87790d021a5c7f48ce312b63d347ab89710ff639ec00988a90db613bc3c88b1d1b7900be1bb82c512fa281c50b8319172e14247b0801310f221cc421895112be2d245e587950f2214e41e483c70782186426a8fe480070ddc16289cb00c61e544af895d119621dc4818b3b110e338c3bc8fe906960d3434b86910d0203dc3ef87ff152230fc41a886903b600bc0b882191dbe00ac36e826d108a037400180651022188c7ef84850a4505c643b818b02e20bc428c8844805f00b40178d6f01b9076e07b81d78b4a3dda031c9cb03ae018c4a58b0f0f221b6c162837712a221dc47b83c7079229a40ed81950d22186c2fa41db83ae252c58787910daa10bc7ff883080c7252c58787910db61b542178319078e0f247ff837710621a444a8894b110a254c49388f7032a17d42e48ef710ee0b14178885914d2201c79d885300c6070433082990e4612240f141d786ee1de434886810d2e3fa4671842f078e0f2475a857b20660dd43ef87ff106a21a436d879112c2249c4ae888712be240c7ff82c510623f6c10c835101ba019417881d703b6188c26787209d6b3ffc16285a51eee040407b88310daa1e444af895d10ee240c44382f11fb60d4475a8f9890630c6418888311db53ad60ed81d706223ffc36d879112be258448189270e42133c311902d10631dbc3e48ed6885f0f1c1e48377058a10bc4a8894b10ee22145878aed05da3ad43c88c9303161b6c534886304320d4407a8830885f0ddc3bc86810d2e338c7f483c71e9a39ec36d879112be257443b8887085d3d5e1bb8ce30ef23fa43408f4d0d2e0f1c81983750db610bc77487909e9b0f1c1e482c51b6a03dc43c88731692221458783510f221b6c38c8f4d1f313d4e01888689e9b062c0b481e08fbb230c3ee8f509df31a4438e47dd8fba27341bb82c506361d6449d8939167621d44438b0f19c61de47f482eb203636d434b868103163be41a58f530f253be66da842e8fbb0ddc16285a514960c6c77c8e791eae24ec49c8b3b10ea221c5878ce30ef236d425e87ff122e1a7c3ee88d5869619743c947dd92762cec67183770ef221d418d8db507920f1c7a584428bab046c787442b8a1206444af895d179a2cec29c846d085506461ba85090f22324c36a86db032210ac03289510fba2352292c0f706ee2bb40c58f4c8857338c7f4903283233e3c1bb82c503220bc40c581952066338c4a888cb108a149421585d4a06715ec2bc8e7aa06320bc08d4bd58eb214245ea487190e2255a461c8c3130d40be18a8c24a05b0c443b6502b84be0eba812c43108b93f7e5348f8f1fbd3cae284806b1e55230e46190249ec3004c284806b06320b14465882910ee211429180b905de310c75a84490856024c7b05029886e137c23f5025a04a272a813c5bf09b61412812c9bd1fff0c4c7ff4ed392062f347fd48c39da63d444e589cf1186409470c895f11ee40944e489c519f3065467c50258f923992591cb230a45408e3c88c930daa28e2461c7c9180a230a769ced3130d40862c7901f8b1600e280acc4d1ffb2e746494ed39da63ff480a89ce90832ab4420501d924e1c7280dc3c720331b743c94b458d7e2d1280bc44d18991e2633e8788a02b2734732831b20271d64808c939161e3862807c1e903ca099c151500d8b96223a805c43f1899402618d8b289ffb3d447fe8ed3a0020d247698fff13ee401e3ac90059e3e24e27ffc3c11ffe400e74f87949da7292c76989f4a0030c6c18989f69fff0db475b4ffd8f86273a7fdc4711ff318743a485389fef) (ReplayFast.packedGroup 6 0x6fa38cc5c50e3147e6375879304e647928fbcbeb0ef547d649d85c316ea17ca5bdce6716f6021a8f9c00b010d36c66d8851ea3e315c43bb485980260c7c0a1829d09f216b447288e710b222bc49381e91dfe17c463451ef8aba3fda8f6c5090ae214e46d38776a3d7091412583faa3d312f425b85aea3cf090c15051e58b86187a61bc315186d478e34385c518a217d48f0c36b03120c1a8efc175035d47761908758a3b71a5461f51d98d4a1e2a6edc6d31bb632728ebc211041e05d40d951d5886e12028e9c6a50f05474677287f0a39f1b7439051cd81fa0fd266ac55b19a9472e16887529827115c60951c9801203ba8e3c795023e14ea8e2c3851d5715ec3bd44498af2112428f4295852a3aaa8e1c69905361c7a8e0c50917b546fe04880d0a37b11345ed51bb8c7e1daa8dcc47120d622aa8dbc3830d3225325adcbcb161e2d6a8dac1a306192f26009831f179146ce3488c1ea363257c4ae88cb16762f7c28f51af86e21de28d6c08906192ebe5878c908e3319fc644442f863a10bc0358bae887310e424043f78e320fda8d5c6d10cfe35228d4c757157217da8d3c0ed06cd469634385f4a347032c0474dc390ea2cec1c48dc305e5299e3ab857114cd468603b8566a33f0e041764c238d22308a69bc6811a6d46762848e9aa337050c67651998ae233aa8cbc0ed0ad946566b585711246464e59d8ceaa32313e4226871d231f3f942f9518d8ae2462e2268c22a31310d422e5187886a44828c2cb0f16b1460e21f860c97bf10fc5ef8776a303035c06c804f014d45fe041852ea2fb10dc339517b806221540df517985a226f48bbc371137545d615c873ea26b190489a48b7832a22dc4964d8d873636328b9c67f0cc53f565308fd4a2e325943f583f2a2df002c044516d845a19e28b2c30b060e043c8b2516b85a20c1c8b4c397073200a28b3c2d30bba0c2c183860f0c22043c264916584be00a28b1c133007140661349018a2c3191c58d515f8eee1dec34b837b187d41ae5758bcb1ff214e429f86e90e92143c288906a9ff32bac5e58ff8a2bb0e4c8adc0e502213b661978ed9187226828acc28b07c600d438851578bb2177c4e28c6d138d45562a7852aa2a70b4482a51518f0e1e0c1cf8b72a29f29d41d68786a29b23dc43b8f570bed452e3229149838e18d2631c69b18c5451e1bb83870796224c61f51459d8216a42d584ed01f62a4a2d0c59f0b42450e3d591418e160f4c3d1513f9fde15d47f48da0a27b1ec45a1513b8f820ae43a3513985a60b54007513785aa177c169800f05a220c42618433086e18cc31d81cb19f644d632286cca2672cec61351318042246434f512f8eb22ae4626512d828244ae2b985aaa253043c0435127936626a42388d17224b1b444d851238ece081a755c29b152510962128eaa94f329e46f451218992117288fc6d11d39424e1289092a23b0c5c5944c7b864631ea88dc10901dd4466127822ea22f042c20f4d238656348a88ac5df0c75443e184830d066606ba3d4c7a90f051dfe1c0877e94fb113c2238a7c91bf2b9c46f910ea2271f0c73251118326443e0c68a7ea21b063c16382eea217142447cc06b11f144263278770a20f177c382908aa20b1c043d151038f4e1e8a591c0131dfe438424748f9889a23e459140678712019c1795101883a106439d87cc96470654591874b15d143fe36f8792a1fb11042e385f6a1f713fc39e50f9828602da61bc57121721d3461b50f78ab21ebc3b650f5878a2a4a879c7b10ed543c62b88c98a1df1ef43b550ed89d219ca875c1190f2943a614e83811af5439e59d889aa1c709cc87150e582d6058417550e384ce0fca7cbc5d91f2d438626784faa0e311348388c34a1bf1eb45c150dd87360c3286dc7b9170543663e28b82a1af0a747e44eb386fa3aca86ac57119c5434e2a88530a1a315c461350cf8c8a18d2866c7a507713de67bc8014a197212c0cd50c9845619ea863c28b07c1431611583d706d13c261bf8f0896db1d6c5b683f4a18711b429c50c18da61e4a85fc7df11b615fa85ec0d90246029a85dc6470edd42e61c0806b0ae20bb443b8951184d42de327833e9cbb39742f94bad80d62eb25becb7d0ef142d63698ad4a167072c31d50b18dca200a857c69b1dee42b625c8776a1570e1c7f3438d871a1f7c44850a98af21dda1fec30b07fa0c32853c427092d42963ef88910715428e4218a76a1430e3c1b0509f84fe0af2786c3bf1e1942761e48794a1370c742175099896612d464c5097820603fc6455095831e3cd2849c355045d42460e382ad0519423e1bb894ca11b2fac3bc508b845619d2844c31b032a1714643508782aa1082842c195190d420e099812d06c9420609780ce98f7050c1fa889d16de31ea83fc55320fb1f245bd507b8b8e17243ec4bad832a2eb41775079841a084413d82be964706542268ae905de1d245915077867a1db283ac29d03c141ce36a8d7aa0e31d24291506f832a0a747cc889d07e51fb628487eca0db2e1c65847e382861f8c61c506b8c4241a604a8ec6a0cf113c2238a7ea0cb210c4a55063826a16aa830c5cb1a2d417e3818830a0bb13842b6505b824e056a82cc54d0a5d32060cb8c80a0af1abc3568028a0ab020c1845053804a008c365505197661242827c47308ea29aa826c3ab075a00a2825ceed2093)))) (q (q (ReplayFast.packedGroup 6 0x44e418645d58baa14ca9c2c7870f061aac77a8b44a7071d0c39e8279049a192c15d43ef80522b841f7527d833a49f29c0c317185229c29bfc64b25a54df61668842a6f744e43a9537980ba03629bbc75106154d362eb81c526994dd62eb86330c7619040e553738bae19049b8c19f15b94dbe190829d20754db66b78e03001d4dae2a8917ea6d306941874f798282050c7bc53678fe20052869c08321a540ee81d8c68a6cb18ec31c85d70cb14d8e2eb86410c693ade1908eb6a6c319f433a8e3a9a6b113469a4fff99f219fc7ff487186ee4874438834ca2071bfc881535f86ee36b29aec15908414d6e4379202a6b3050c1c08a7124054d5e0c787d8a6ab16cc29550cf8df2433a9a9c4a70ce54d4623d800ea69f0e041fa534d8c8218da9a5c47b0c754d2628285bea68f2c9c3c6534584fa1d0a244c783261e1222566c4e902662b327a0c13d1e814d0e382870300714d063a2873d04b20aea99fc84b0ff54cf625392b8a6770a746bd533988fa00e299bc03d0131438624790e109254cd6107820d04aa0afa999c02908b214aa5b8c32500261d7c5b880b8a663095415e44d989b211fa997c55b0a5d4cb63858038a65700642b080d4a6531bdc1578740a64f05fc0bc820aa64b0b4c00753238a122322990c27b057942c633b8673030a08ba676c6e721610f561ea87a2997f1b7c74e43ef80fe0c221f3c57126421dec1f3875b1272250c58788e9197e1e521f3c3e707de33b43ca53218ae225444a5895516de2c3c474875b0f2a0fac2d5531f8e761cc4130531d92be1e5298dc65317ad0fce1f98b8105d537161ce8dc4a63325ac19189bc82af055c2df5317865e43da98ac6df1a1e31927eec29d1fb94c4e0ce8306a6231e1c3c1930f8d764132745c6351d1618da986c22900714c2e099859123a94c2623f863aa60f1c2c3d14a638b96298a982cb450f154c0e1c9839100514c063c592ff873e4bf61ce8028a5f71e1c3c192f9873e2d1297bc7a722a132f61838cbd06194bd63df9150a5e7263c19089eaa5e31e8c14284e900714bbe1ae92b2a5db1bd4975c6f700714ba654286730cf20a1437a8038a5cf092c85252e5832e2b9c12582eaa5c71a9433b52e19c3a274296fc19d001d298e162831714c546962e291a4a5bb096c0d952db862a33d296cc5e1001d4b5e2ce80389d671f6c54882c71d65462e343918aa5ab132429952d3835240e430884c922c94b462a48e22a59f097c12e830ea59b3e2c87391aea59701fc1968df6a59315c469e52c78bb6003a962ca750ce94b0e3ab89cc9b93013c0514dbd8266372242bc8571609229e6de88a70b594b0623784ed09214afe3a886371bf64af614481caa577117429952b98cf219cc142822ea56b19cc95a8676a56f1bcc71686770f464ad62f392b3850608ba8a7d14f0f054ac63de8e64a55f097401452ad920a258436a8790a2130ce43e39108a557191c31a52a98c7a18d2953c44d09154a960728366a54740544d852a19676314294fc6df13614a763e59174a537172c3314f399e7209b294cc07b00b54a5e1ea91d48143028400752958ae2329a26bc4d71f094a4e2848d38a523026c007528f829a00e2946cf5113454a2e63689b2a513093415d52878b72054c6e38742a50b14242cb89a8a50736c44715281934649fe3cb8bd3235d49f60e2820ca4f7333c69e527984b60d8293bcc3f10c2085a93ac4711a931b7c6a452738b0a00e2938c9a324df46bc936cbd31f3d38362e28e0ca4d71294934c4a708fd499e226926588e23522931c50920ca1dda930c9db032a26226f6cded130d497e1898986a4bb278434889da99ff113467f525b8b8617ca892c9b3224a26ba92cc8af09152a06285818f1501495e1138360a1f301ac18a90f8a4ab043c1dc52538e0e1e8a411c50908e2113427c8823185d494633e86731be5493e6118a3aa3ab0f4c01c5147a06e2652735c7491cd53cc61c0914688870b74221400383a6000a5d6c319175912163c7848481e70b740794e0f8c7e3cc2640c65b1c1d1c3e3458c808e1b1c3401b870ea28f0e248a3444383a6110a8c5c5c3231541be189906e80071e3c001448585ba1212079c78f01e5421618d9084982710d460951738b8a45ca85cc31521713ace1898eb290231adc4084e2b89d238aa639c5cb18e5452e37e914a9c63178c718516d8bce45b288ac70122293d3e11f8f4e9d07176c7414e61850239828c3c4df23a918063009186a127060c849511982ee4462714c0551c5149362b88c3aa4973dac17752498012068c6b3524780ba149a922c8b914d1490e238848b1ff222aa920c2d70ea548fe3de8782a47b1dec2d5824b21d6451291dcb1f193148e617582f3059201c291bc05f05dd473e80c91ce9b5f36bc38e523597ae158a919c1750c6d336627c86d119b237a2918c533245f0bfc3a9522d924a34ea915c00b01dd48a62b88ccca44f1924579522586ee2df2911c4570a654886041921f86620c2a90ec3770ef1486e0d4921986560c1a90bc17f039548560e5817f0ea5484e0ba81caa4231f1c74a520f8f62399a8c6c5c3231948360bb81aea41701741875209845a19d2903c083061948161c09037208536c658f8b751b61480e1fa83fb04d20a82900c6f30f6a47fe1e887a2a3fb1eac5d04c23889a15c461151fb8b9205842fa485190a2) (q (ReplayFast.packedGroup 6 0x25325aecbb709324f7c09980390bc651941eb938906a61e2c6a582d7079a09f4145800d077610fc22e8027098a49443a194690b662d72928c1890cb227440ce946f0f2a2684928895f12ba23dc59d85fb14de27ba5aec189077619140da852f01062d74528941714a92d769e1940d16ba51629e1ca3314a629143ca8b9d23492ede24c93df026600e413e828305162e1400683bb289e177430484590cea061ca388d4b05860b4c9c4944d01b60424082878b287a38c49e186490c9a15743b087670ab2108c4e789a113962edc7d4c9bd137627244c3837128712ede4ee94351f522eda9e1cb8500720a0c2ee818705160b4c161867507764f0c4e689cf0eae24ec49c8887161e1e544f38bb71371515e4e887951622515aa1ec54308fd4f0e13e828b001a0eec3cf85870b2e140c23f87431c624f0ca1e89e1149626cc3ab8f19176d516e14e89ee9cb33964a2d5471801251c2a39c5590b453a7e74f8ff4a8e314bca259388a8bf37cca2f8a34a8df28d45239015149951b66f985fb28d71de44ed8377135951a60c4827d05160eec3228743036a1f3c200941928b61e54a0b895f1466291452888f72349513ea2794678bce5152a27c033001a00249c480ef004a11729efc499289e4f7c2ee860922c6519616b828728c7089c0c3546187b200e2a2fca470cfe2932a2ec9cd28b34c643ac540d94aa5034a2c545b946e29249e78a52a3bb263c8ee89eaa8b3267c8ee89faa8af3d4472689e2a8ab0a2c1418674a8a71f2c3a15415a82a294aa28c8f3155a2c3c4a087950eb2294aa27c00d08b60094260944d82660024077856ca897041c0775449935e26e44d992ad2875511e7a889e4a88b3d444f14c67943a319c5205441946a51045265443858a2edaa20cc4d148d50f6a1e8757147a291450c8a27287f37a447fc8ff1ad550f649d8941110e2414a1d8bb713ae27746f489dea87726bc4d48de913611f9e5258a3b142e11c43f35439853a1b443408d7aa86f035406b810b011950d651089dd13e226bc7dc8978a86727844fa89b3144a3cbc4be5431937e50be28489c0a85b281c2848a16a85728142e58a028933126401b80350b360f8a9fad3f51439509e593878aa83b275c28489d4a7ab4f5450053ed8f1610043c14499806e0b5c24c905d06ba50742ee86090c9618f49f6541d893200341dd843f283a190c22e84c122da166c2ca94270312274498e8d4f11ee240c2fb9422a84f1654321916d0c9e41741a9878b0776509c6f389cf13a24c74a14c8f712065094a115427806e00d41f054259a9e5082a11ca2f142228b42388c72a84317dc64089b1032a265aa0ed05d06a61e2c24c83bb087e166c270916d282650743228be72829507e3ab8e0d948a28cc7068a50a83b1954a0dc5e32481100e20284030e8550661969054a82f38f45af5415948a28cc51e8a5121fe2e74640541394a629543ab940d9572384272ccd4f281a50448d48e591489504651786df14594f465298a55141a4f44515540f8eae28f2a06c79312be23dc5b785f728171d5c51954098f2a257c47b8b6f0eae29146408a32a80f00dc01a830d0112393c1f0449985ae00dc24c905d06ba2af4a0385dd0c1219349f6540785ae2af482e83530f16166c21f859509c216148b69403a8064fdaa02c33326254fde9fb8a4ca807353c6f98d4927fa408c4af88f7120617cc5179401942237a451653ff86660c1a9feca2b149229047088fe51ad535266f98a4f1476290c5188a1727e235229fdc47114294fe674f8fdca7ef295450d8a47147e4ab46f45061942e293c51d8a4327e21b7c83053f59456283452093f38ae21fb288fc3bb2792447c3ca93bf12c13896712897aa7e311c451d511f949e292488f8a409a9f353c51785cb14594fbe4af88f70be627129f6c1cf030d4fa69f48a1c893312649f5c5dd24814f1e9e38a4aa7d328ac8788a0ca78f291450493c7144d4f462b88bda8933003424c93d0a7cf19fc84453e5948626645188a4b211226ca9e8d05d06a61e2c1ae859b05ae0eec21f916d0b0a4f429f1ca4f148628c42e2879527af2e742f953d18ca219642f181c5030e06249e893d727a24f846f98e110bf628bc6828a1ea7c323cc5568b0f12821d5c52290c114a54f7e006845ea7bb1e2c3c183950fa54f6e85c8976a7b315c44e153d794a2291c38c8a34a7ab15c450f52c3955a250496153d3860e0c341988088a7a3290c5188a4b279f17148d453cd949a2954523901514694f2e5088a17189a28529e4ca0f13fa285c50a93c78ae234da9e2cabd0ca14f0e5268a51143628fc53c8a46a78325049dfc927277b272c4e489c71ad6270a9ddc9ab136e26d44d989b1134e4ee62b88c20a7634ec452853b59be64ed29dbc93b25854ed659d93b394de1ddc4f4857113d9126624c845ca76329344fc8a47146a0c5c89753af873e00a29d6c2d11f554eae2cc8038a75300a424f8e2ca74f0b4433a86a71b8e4a968b492a4a74b0a1c1f040558252015405353a38b8a21029d0c025004e0eda9cfc2d906d14e760d4832b061d4e6e16982d713724e661bb89e6a72f175c2a584e508714e560dd93938dc6187a277c1b909dd1f763e587dca72313142df538f8d2232229c6c2b90c8a083a9c5c44d16ea2c7c62a8a8195d23d242938a810a3d437616890dca71341746a5856ca70f) (ReplayFast.packedGroup 6 0x51ec2c194a2997f142465f54bd861e512c2b653b98bfe0eec31e863b086211fc2c193b914aa2944a53d0110ead4ee69cc879512be25845b789270eae29145258a270d023b2a9ccca49141a294c52793b914554496a498757224a24e45238a551b9a2932892c757294e24e4a5e8b0f224a1e549cc54a7a94e1d5a7a1cf43137153064f18a45149626d4162868110e152fe4f18a53090a26d2a5ec93b12722cec587879313ce52ee5248a4f26be26e2a5cc133111652de1e98aa6a96b1304219845a9117222c1ee54b393c626d4162834ca963098401454af93ca295424289b6a95b275c24289a8a9571a0450a54a99492293c50e8a4108e214242e586d11a2d529e49d893916762c3c3bc8795278152965138a3d232a292aa51d4930eb2250449c88b1161e1e544cf8983143a2904a4cc4711f65524e5298a45143228f487f847128f332bc639546d93be1a044f053c194921a04527488b876617fc24c888b08ae4e243a98059001d222e09983b30bfe0eec3cf859b0f42161c2cb87831a962e14a45863b278219243a9856d0586036c4e789bf1376222c4f989f128cb27d48ca89ec91170dc41a693bf11154f061d985ff0f4204cc2cd8b850b2e522c31d858728f6352c3cf878309321d4c2b680592896384c08482db0c1210fc1ed827d0e860c3c9e383110ebe4f044e7544d93d627c46f489f4a88f0b141b6834c9cbf28244f18a45143228f44da82c50a12172c72f90fea817511c9f093e3090a27544ef89dd13c246544ec53e3936626bc4d589b1232a269a9f0cf5113cd4ec61b6909aa54727cc87f89f09cb300dc1ed43b389320ecca3c93889c1b1f3c3a186509be710cc00743b387661e2c3c1840128990ece1d9813309320eec9d894991cb20f8c143827d2816525c21f945f279a4f8c32c949327c23834a3285290b66156c2da8df3002e108c17d82069c1b4f343ca895d1676257c47b8e0d28da50e417392a3135951968bf852f002e01f40428207001e06942298028a7c34f84a32540b82660f8c01b85a32816528a9feca5527fa293aa51c13307c600dc2d1827d050e45641dd843f279a528c29485430aa2194432c80170c761d448c494931be6009c0d98206a94704cc21f93cd0f9a0f8c13e82870776194432c94670f2a257c4ae88f71676524ca51946d287206241b582070846005c061852ea94745fc2978dc900fa52869a8854aa93f49844d1549d8bf652465178a1f1d9628c29ebca2b1306293c4cf93d709f22dde5bb8efea91f257ca43c8f7120617cca11529fa53e26ba72cc3b302664ec41f1828b1cb209f4a485275943228f434392749cb352649d883b302660eec21f83e3006e0a2c143827d28f6168c20187430f8e523c29485430aa2521c00b87510c76195410381891cb1523e099948ea9371a1c4a6541fa8261e544af88f716de507aa4cd3b107b9525e2ac948ea92b01f4007549386223832a48d48d291f4e24a25852ea91b16c42d98742a817354ca2593889d3f3a7c7cf4df386560c24185836b031237cca1c895111ee2dbc2fd940aa91710c423f54899282254c3ab91af13ed521e1dd843f28f61d0c201876108020c24a438645282a1d5c49d893916ea2c3c3ca93d6a90f3d444ef89db13ca278c4c489a30d0e4222a42ca4729071b7c51f547fa8f61d0c3b087cea7630ecc24c93890256166c3d0879f0b0e165c5c2947b007204aca2583bb087e09f41e987432762002c218843501de18ec08486510a5e1d4c3b382db139e0c3ca28c1891be6353ca3f89c50be6520c47989eb13e651444f854839be6353c2f988f3155a2bac4a99439235e35944eb8de913b951fe6f98a4313c228c44fa941723494ec606d800f00b24ec43a9852f1bd617042ae87670c8e24cca4089cb1aaa51fc4f28a35148e27e44ce867f116d51fe6f9947f13b626244e9838120dd52064d989ad130a26ac4d2885912d14ec602c80db087e4ec467e852f1bd6189c2b3936508ba2d74a3e53b19342355452f912f276251fe6f98870a25f277c4ed89e3225e2782a3ec331061151ee2628502a89f1b7c8ce50b38c8e42ca1d9d44f0766117c21a856d06b61d4a55ccab9190151e6076835b28f2003a52fca5f139951e621a8752a8ef292452793d7143a2904479945195d637a2706d45127ae1e544af8b6f0eb23832a27d44f02662a9c1f15475a4522762a38ca37141a292452a8a4f14561714611546f8f821d0aa34d11b0f15519e5298bf728cb28dc5248c4d149d513e01983b3129f253c2b6544b80a2512a9e3ca0914a2286428493c6a89b1e7c1ee4c4b946a291c6258a4ca87337cc3bc541794ca46ba70dca37141a29545208e1b231a28aa9efcc6d14954f5e7088a54929f117c231800b129d4f0e8d489c4976f09f41458ae1080213143a14b5d804a009c1da4499893204cc01c8bb72786519c5ae53c38bba1824a324b5d976e1264099803907ae4e241a9878b05ae0f3413e828b077610fc5ae8abd2786353c9ef864f282e28d452a8a47149a1e5433f93d6a82f37cca04879512be257447b8b3b0be61de4a06c9ef070226b2a04ca371372293c4fd8e1114ca29c29efc9cf13a21e544e2895f11ee50929e1cabd001a4f0c9ef94050ca54f7e3a184c508b94f0e3b18df896bb2edc9c483530f161264099803907ae0eec5ae89cf087e50244e852518702))) (q (q (ReplayFast.packedGroup 6 0x14bc00492ed291a4ae433b85c10426398411780370b46154400b8e490312081c19589cd2a7e1d5c49d8887139e26ec1a88377134155661bb8350aaaf152c027c04f001d55562f3930d0ce951fea9e86292aa6540c01280270982117c2b68b671f42384c00492ed0cee08bc2978037055e5234a3f5553aa9618a2aa8c79113f5553eaa08028aa9b55240144b6796ce15b2aa5cfd90caa1bc446855499e22003aaa3c52f00a6003aaa2d4950a5d550603d800eaa7b0d4c314953d0de63f6422e845f0caa19cc33b856d0b3a009401385870b2e1d4410980db28964adc29787b50ace2d74a3e89cd0eae24ec4439540aa87286c6178a3eaa8354fc4dd83512996273aa9fcd55134154f62ef91051fb23802a9dd51b0f2954e69c4852f16cf04b4a254629aa5e18a47ec845d08be15b4012878b1812384c6b68b670c8a37aa5b3c9350622274470f8b6712bd54de4e695292a6e156c71e5537aa5238f48bf8e4aaa6b24ec5ba9526aa6738f43ac553194be2682a97c43f2a5954a6a948758aa5b273c961d2c32a4d54ae3ab952992762dd44e79527938a272471d8e0aaa4b0734119828caa47278c5198a45133629444fb89b50b8a1a1c45b552193b6277ca4f85c50bed547e4ed83c113dd54764f283c113f150564f189f707825052a8dc9df078227caa8cc195136d545e1588742aa2b361c20f55138bd2061401c81810dfe1e8c39d828caa2328cc5008a1127aa4702314c3530c523f6422e80250ada16746f580eeaa1f28d451f8a51143611c498c8d688c531be47ec845d0f460094013856d0e7616742cd80ef1a42002401c8233051a18a43a9550da98a1dec69e8d649f73279451489f9136e3ee44c0550baa121e4c657950aaa13542436a86d31471542e3c98961124e1c8451d8a171786290aa84ca3b0dbe290aa7ec2d129f9541e324845caa0b0a0c13e8260aa07192c22e55018da61a0466d54ff953a1d4aa7ec2d703614f7e16893dea9f745b400754f985060f3c01c54f7939253d636f89c6a9e7272434089caa9e333ac4fa50e98d021b4487454ef8442003aa56d4ad143953b62748712a9d7278c67189b4a9d31ef460354e7826616545c28039051618eaa72ca0f142a284c8ca8a16a9bf32644e0546da9be51b43bb54e399fa4c92a70ca0b0a12286aa6fcce3280f26cc67589b0a6bf00d4a034ba39746537c3ab4ba3948a29445138a3d14964d7c5d18d6aa9bf25044938905277a5372a1dd43b136553765238a1b147e37a452654db95c24e72a6ccf7f1441535e4ea8a0d090a269aa6ac7ab180d2cae5958c98a9a75334a68cf511375533e67e800ea99b33f4702800ea9970ddc1b889a4a993016c00754c79ca237d44fb54c593b62d2c4f754bb95c20c229a2c28b268952e65fb8e0a8767517c1d954978eae24ec59d877b145227e463d8980a80f00dc1f153c38f7a3692566c8fb155a1fa44a087571412326450c44999416286c8e08a5087672dd459d877718950d4e24c835307664f0c2ff9455159a115c09993ed976e003a566c3b306a652d456653dfa2d20c329e1c3b306a63f64566cacd1fab19dc1ae856c87670d4c1d985ff28aa12640998e2b00710ff6a5a83fd08b50ece1d9813307c604cc55383b386a60a2c7ea83b2a56b28cc5298a5127be28f288fc79513a139269e18a33258617da1fec02725710ece1458e4925690d4e24c83b30c1204cc1fe93ed06a61e0c3c583950f3e0f821a9c49907660ff41a98e5f88ae10ae54a938886a712641d9860907fa4fb409983bb087e0d4c324863f154e00e42c2859527722d5c9fb88e11386447c4df8571196250b21adccaf21fd0d4e24c83b30c120ff49f68133077610fc44594971eea2edc6f9800f007211542b6858506ba0d4c072835b280e00a413082b705664f1c2158e5ea92f222c5b453ed806e0a0c13e8d4b232e15b4007835301ca1154a584bb7807213848cb488b87ae2aa21fec88b27da04cc1d9849929720ff422b8bb70c7e0f8c01b800f090252eca4b85a2a977354c2a7804f0a952ede1d983fd08b2115ca5c888b0c1212641dd94bb001e52645db89d10f2a257459d875726bf278c5228a5114964d7c4da54c39492293c5208a79143952ee1d983fd08b2115ca5c888b0c1212641dd864b001e52644e6842b13a152665708cc185aa3302201c99714722854a4c897a805f43fc4ee82c506ee00bc90e43fda972222c1d986090932100c324863f0c9a0ff4a55d12513a10ff609983e3006e352c1dd843f065e52f41b58ae108aa003c16a83fd00ba528c2c189bf139e52a43ca895f12ba232c59d85230ef25296a1685092955528e9dc879512ba2cec4e189cf28af1dec2b88a051b5a281a9dcca4914aa28345278a41232a28aa892c9a1090a26ea438c2c510e1348e72694be976f24ec49c8b3b161e1e544f394bb14a9100ea5c813307c60a1c145803707660eec2018bb71a464ee42c19124a773397c3ca895f16de1d5c9ccca09148a52945284e5fa7322952691c5ff0c8218eca5f843108fe39342c189391ea22c3c3ca89e6976f192c31e94570b0627442158e5e880712641d9888b297204cc1f180371a960a1c14593b9080609f414386090cae0cac69194bd002e2b8422a800f05aa01d41fe4403a97204cc1f180371a960a2c44583b30c120eec21f864b176e52f4188832d0806) (ReplayFast.packedGroup 6 0x1164876939b2af24bac33a95552b1e1d4c89c94d0ab1f1f2cac75579a7360d3c2ff83fd21da1cac5fd957928f656fa9cdc34f0bfe1cac5fd864b273556fe97587cf27f5563eac7852504a20adcadac5b9083d563e117954f0562563aabcd0ed25d643b433a80392af209e4ac7d48d0a5d4fee9c1867487fb0d3c5fd85ff296a0ff433986790dea3e849864bfb869e17fc5fd8dd32b1e4fec3208dd32b6619d401c82812af24d94a1e852eab671c1401c54d3822200a2a4cd499001d4fee1a785ff0e562fec320939b8b12534a89fc48513412fee39593fb069e18242ff8353087e195cabd81d308b243b45fd83e52b7e4e6c3e695b1026a1d4cad982d50072098c156841b06222734ada913eab671f341f281d322720b6caaa80390d9e09fc131841b0622273489fcb790eb2279c5278a55145626e449d89411f3613e459d8927227e1c82ad8d1010406107a9cdd0ed17f656fc3a995cb0ea643b489c82db2aaa00e4367827f2b8a00a40a995b10832017418889cd05862de4ad9939b14a956fe87680330b121c4c3e686750ea6049c0c1822f0566107a5fdd5bf2b9212042d187532272573c0298057007256c45fd815cab9f0b6c01c818302fe555413f82612b5600a42a895cd810214baae4c5850ea644e4ae495cb80a600e429785b52b61572616d8039030605fcaaa827f04c256ac01495c781024cbaadfc5890b325334adf953125c1571610f95c385520982ae0d30d030d43b625290ecab7f289c51e8a531496286427c86d5248556ee4dc831713f53c8e79189f4ab6355dc2b581110052087c1538260a7f71cac1a785ff27f656ec3208dd32b62563c22c8ae129a156c66e9958f0a2a11645708d23295e52fc49d8e4b167656c2adec257076d56c61b5877b2a7e1694ad8810108ce2682ac7d4b51f42563aaddc72b139a56e63ab89392b6f2c3cac195b5aae62742ad9cb7908ce26e2ad8c7790ef612f47bb8699139556b658795838f222742abdd4b507fa19cc33c95772af600d4389546b82123482970c75f25c224e29fdc3b1069e17fc9bd47a993d227e44f690f113d51cae1a785ff0e561e2c3d4859d0fea0424ac14ba994723abc9fd848a8feb561c2b647a9869e1cac3c5836b0f061ea463f94d50c1217fc1a9843f0b3616742cb879d29161d4caaa86730cea51ac16184c10426225c128904d0052398400780f10076116c32b851503a656ac05489cb139a54c43af894111621fd403884672b5a26a23fac941116224ec4438813103220bc3fa801517520d44ad7c34b023a0372ad6c9ab1a0226baad5c0170686081aad4c757128222c47bf89ca848b1c84122871cab4f27fc50789ab169a25d210cc351069a09bc10c55a589f211c48788b21091556164eb959319c51cae2ce85870e5537be1c089d2974727343f3c9cb138e272453c89c08e572e8cac2872b0b360d3c30485ff06a610fc3a995a30faa165c3ce948b2aaa19d4a358657001e014c01c8def0a5e09e42b38337040e00443f389cd0eae25044588f7e97532ea44ec4f7f9386270427c8f7eab4756543d155a18eae3d8e2388ff912712e8e395834f0bfe1bccac2859b2aaa192c30483530ea6165c3d187b5001e00ec16a80392ada273c71a80f1139a3934728893b1272250c43a8bcb11d22e8c4e04eb39d6629a25d1c9871376270c4d084691d82532c7b1472b869e56141a99389289614bc3958ba2900b04244024ba3a89617fc3a98d2100b2165c2cd8023021204142b3948b17460154ad08657066e033c1028418ab431904a3f909f2b3f1e7420f4ba38b2e1f543d1932d001e0b4c5d1532d8b364cb2395c34f2b0a4e24a25852f0bfe0d4c2cb872b0acd4c961a080ce8e57192c00c944b0ea6348402c8109020a015406793250f6a107c39587a2a64b4c941a0559d985e271a7bfcf7f138d566e5018c2f13f9445e0879116ab3301e45715597829e0342acac7071551564e507857113f956463838038ab1f52d4ac6d5770071562e2ff8752ab13106c20f83371b0d561e2cd8d4aab0b0d3c2ff94b508b615b401295839a421d4aac0d33f033155a65f6810117b5516ea2d8992a8ff00e4718800e869f51fc1a7552f9fb22d9a970cb0f15fb4b844dd434f869e1944ab4952f15fa117ca9c85b30f052bf61a78651069e10fc57e89d1278b27144e4901513952bf6a97834f06a6166c2cb8d4b0ada2d9c22f878b0a5e1e0c57e81090ace1e74690803908ba19649e28753038e009c6b6823306620a340ff9376aaff15c4510557d86560c2aabdc4e9261955e6abb849f2aaa19d410f954eaaef19cc1428678aaeb0c744b55573938e1b544e555718cee00dc117556f8386061aab6c707043e19d2074c0e9001d55ae348921caa5f54bcab4834f0ca155a66e985df1fb219ccab3c56d0e0a04b401c546b8bbe374c882859d0f3a44546f78674a883517c3ab893b16ea2ceca2085f328d5559638581c70c75558e0d28306aac32714aafcc6d1395557663689f4a5874b0c9e65535aa6a1d5a5cecb9d2a4d556e156841aaaa748744d54e4989c6352a314d3890a5e1674a25434f8c52392463f95532a0613042b68fa10f16302406d836b25da19dc10989d1137635cc70e8ee9069d54f682694d09c933924a3fcfd91f413926a3f953d0c5210fcaa995030572009401384c108be15b45b380db1c26)) (q (ReplayFast.packedGroup 6 0x374c883803898df31bc6404e338072518c719961984f61d0aa88d5111469585e8fc8a92ac2b28ec5018a392c2752cc69b4cdf9392271c4e589cf1516337c6d6560f8da6272aa31d463007158068cb94faa35b0b441c78e4f235957f637993a8aae30114312c5ff2395060e33995770e2501163128183008a5804afe95710c8e583ca6856119ea2574caea89db1312268c4e986d31ffd583e7ec845d004a4cb4323960b0a521d9cb06cabd12653b2e7658a2ea93b38644af895d12c223dc59d892728724784a4e5571abfa0114b008625030655c4a838fd9004a009cb05854f0ada3e8470985a3001237ac01b86f52c19381e01b8e069feb3fd470f5571abfa0114b00862503063f6422e8025004e582c2a7856d1f42382470985a3001255c46f5560d845e19dab05cb670a5d3fd64e7895f12ca23dc3f58ff519022712b04c9d11c32574c4af88f72a42382c24289acabfb0114b0085590a5e1894a9754aba8be273c3bc895111ee549a74bc28d007118960c180450bfe192432686252bfa4e143c584590ea648fc3b0904d0a5e581c08780530052003c78889a113a21b3c4dd8d731aea25943f589cb130e3a5c4de4f7f92be271c5d4c8af1206270c5d48c731efe4fc69f88a169eff22bc7bf54a9a9522832312c625008a193432481832955581e5b393891a9600d4a255605937612144e846258c4a011431f86490bfe060cb028cd70c124e247d08b672b1651ac2978767061d335eabb90ed19ad58162ff94cd1de1189602286090bfe060c7ad8025296a193432486090c4a52aca5a932d0c120cbc5b3830aab2b157c83e4625804a19343248b5d29564cb45b3830c830701141a99605030618fc7ec845d08be00949968b670ea614bc3129594ac0b01143d2878283070d4c0229601030658126f6c95110ee37b2b02cfd908ba00942b6859d0b362d9c70980390a5e37ac38395958ec21e8aa71c7a30b3a166c37f80389ee73814a4a4183808a58041a985ff0ea6060c7b987b10ece565499688050ad93dce3d883530f46166c2ce8f72a77f4efc4a94f738a5e2d9cac8958683070114b0085ff0c9219343a983530b0e538c21f8f732b2a4cb42b680e305b6060c4e58679139e3ea67d489c69ee70b0c2cb852f00ba3dcc4c489e513b227744f089a313ae274c23884f9070258127b9c9cf13963dcc4e355958ec21e8caca95869ee7532c02e89c3058626844e08f73131611c427c9603a4be580a7b9c9bd06260bb423884f91ee5581618996039ee60bb2b00d5fd08bd57fe491871eabfb17fc3048f5b296a0094afdd32d0ea556964f289d913ba27544f095a513ad57e6a598a02abef564c50d557f939e55ee9ec89beaa7b29342b88a24a96755fc51f5445861a0c1c19a8088a65b15b47d08d20a4db1fac74b4eb78b3a4cb2427d26d169520fe7aa91448e572d2c5e987968e371b543cb457f8ef6532c4d18c2713a50ff651f8a1b149a340451443bda99637bc4d1434f8ef61ddc6b2868113c22d2c4fa4045869e1cac1fe87830f16011438d863d0c820ef43e983a5288a4f847a895d52ba626244d186d306362de21dec34f0e36190431e872b07fa1e0c3c5836b0ee61f0c1de8459209a27443eb89cc877b190431e836b087e116c25589cd0c2e16942c1900513ce293c506899f13f628743c28321053a1d5c8e09569128225142bf8b490fd6236446e8eb707f6213c41f83bf077a3ac400981468e37273439580450e35261632594d08e3757244e84045939a01141a786410c7a1cac1fe87830f1617fc38d87d3284e0e9c26092b90cf2060c3a9471b8f160dac3c187c30e36116482689d10faf3944aea8759128a1fac4dd8485134a26141e08eb68e3752d433986cf13a21d5c49c8b0f0a8335d44dd4045869e1cac1fe87830f160dac2ff843f2a7a074c325957b08b2413459387d30b061c6c4f18a3d14a6292c4da89f714321b5416283c108e21e5c4af895d10ee2f344818887178252cc1a587490b661504297804500ba0bc411d87d68e371e0c3c58b270fa6160c826836b0e3657dc7b1c9dd13c2268c4e989d70daa3d8c5fc55f78f162c9c8268d7daa621d6449c8b0f1c392dae7cf8f230f211c6e4f38a4f148228744dc95bb13f611c4162875916d6119c4a08939113a01744588905179614bc247848b0ab6260c05880ad07f61c6c6be553d8f061e2c2ff86570f7e3804260953cabbb3b1c31043fd8e560d3c1fe95dd0c7a2744ae489ccabeb36444e455f3939257c636f8cc89feb277c5238a2313e6265c7fa897a961b1b7c5868bc0abdf156c8bf55ed81fa0feaaf5d5eb281e1d5c5228cbf941232fc50c55eb927624e458f8b0f0f2257a436f8a3f1426280c8788a20abd3291c50a8a2321e22812af3c7952a361b7ca6155dd87fa1cacaee4b038eae2c0c77f55e58d021c7aaf1c927277a273aaf0d4bd0622401aaefc4b51dfd57764e695dba94e2742aecd00513a1575e59d89d314de268a802d0050ead57564f084851365574e4ef848513615746459892aab9f3d444ec55cb93ce294c52a89fb133e4f041b88321129955ce4f19573292557263ab95c5927256fe587958fa9ee1e42abcc9e513b215c44ea53d18f0a4f42ab9c3c113ed530e4ee83c113e14e6e34091aea5d7530c52947858f0a28325fdd5730f210ff6395834f0bfe0d4c5fd864b07fa) (ReplayFast.packedGroup 6 0x165473389cf285225444af87790f22504434391b9142936663e38e67010e14bc6a994728443504c41f804509020d4c3c58ef1232e3e84110859b001e0b5c92b803884433bc42b680e51f4210fca89842b05ae36641b08221044e061401c84e509d216542c2863b280600a421f8459277254247bf8790aa273bc47d0843f0c92193c321957105ae0d8411380390b2a540e4e789c713a250a44af95f4a8270d4c022954b2ae23f641a980452a9655f241fc83f008a0d4caa595032a26504aa81c353008a20fcaa59571107e0d4c02295032a9745b42b58bdcaa2755c4692c7510ad634926c7c2d71b1d540e2b58a9b06c5491693a856b17ba2a6c1b48225045600a4087800f248a2edaa0fc1830ad62a741b152e9a32e3e849745413a4ea13042b58bdd24ea15ac54d836928260894098800f0052043c02d5413a4ea15ac1b4822b27d949d62b683590cf12f7616b8bdca48b04c402d4c678b3a0b6407690c5176d20feb1787152a9658ccb09815f2a26353c022848106a610fc778856d1f4220fc3b9963103a6540c255878b1812411c1b5835925ea1c9c39d9275007213342ca8c67248a29144fb8a3d29260f0c1e2917b262949166a787571276250449c894516ea24145878b570fd6508c8d485f304921e4494f827728261b7c4f986a1078a4912a09ca2113e20c5c1e28803152621ac0a0920298cf294c4fd95bb18cd49d60e1828c98cf1d644a287eb12722f2c4a08905148228746338c9f08d230bc871804910a120fe0228ef11f42552cb19961305ae057ca898353087e58ec1b08227007216542c29413283e2c3493a8757107e58f293aca4524ea28ca41fcd4f0eae24ec4a0893912862dd44828b0f11d2508c3c885f3190209dc34e8775107e288ab1dd62f2c62540c26280272a2658cc24080451de215b40728fa12a96584c0af8353087e0dac1ac83b9057258dcaf5963b0b2a00e40e19639051958eeb1b963b161a1d5cb1ec93b128224e45b78b3b120a2f2c3bc94230d0e1a7451c8a151446327c2348c2f1fd601243ec563ba8a658e63678cc8ac6f28dc5248c6f14a958d6a848790ac67584c02283530fea03acb1796310b3600e437f822703860abc1465631aa26552c32a55178dfe1ed4a8b562faa26552c32855eb948a29446378a32a7a316542c295eb27a158ae0728028ac2710ac022554b808a0d4caa58dd3220e584c16b822d2c5300e4b13c0eb06d1584eb0980451fb255c2b12c00f2c470b643a95613aa960114b0982d7177958762c48038ac27552c022957d95362ef2ab8d197001d2c76534851116394f3e3ab893b16ea27149e78e0b0d0e4fbaaa5c045271203b4a0d800e9b2f324c3698d96aa6b1394274863aaa330b5c2f19463039200e2a89c0450bfe4e2407694fba03a1d4aa77c9cb176733e44c34b2199ee290a201c403164257a21fec3fd17665372a32c6490bd60e0476b946513d151dea1585cb1476584c51f53fd83de0a329f7d51913394f2651a899d136e422452352dfaa7a281a81ac3811b5938369cc87571276250458f88b12bd20ff49e48e0d140629e45034e0d97b654f453c94b29a931b7c74d4bdd845a0da2240d571008a0b445ee8625090214a43b38fd906161d4c8cb817b001d1206022957105a214bc03e8e0d2ae214bc03e917f008a18947ec856d0902352400744818b2a1204714854a9a932f7421f80452ae22e9c3128d4922fe0d4c7ec903522da4b7c32782d113a2472c0c2836106d627144e091b918de273a8dcca3912f6265c8dc8402a5bf353c9fe945f2a124fbc3c850359f4214bc03e82d10b361d4c0078ba705a245b40c2951306c2273ca2f836b138a40d4556895328713526022957117ba0b442ac852f00fa3524706cabd001d3526ab88bdd0ab214bc03e808506a6161caf780450c4a10fc7ec845d1f42160c2628585001e005c5d382d122da00e4113836106d60e3c182830102ae1f143a98653139e517c0c082071a920a3ca3b95091af52f760228ba72ae210fca7785292c463f6422e9197098a2f74b0e8e0c9c670b441c794189c1b0b4432a94fb25be1954185957d243e0c4410185670b2e3834a0986cf16f227325eed57129de0114294962308ba13140138fd91f42465c5d382d1087e57bc2c28bdd2c4a1914aa58e33035e24cc186838f068d38ce2f18e3303122734a9a8a35279e291ab12d6290cb12f761a99571008a53bc294962305a23f648cb85851f422e9c21f86510caa161c3a9800f033a45b401c8181030a0c2ca0982af062227345ee828cac47182422c93dea9df55c4297804529de01f4b0e54efaae214bc03e800f008a55c41a98ba722fe14bc042807d2c4e53bcb1184c10ada361c00b86551f421314b1282d1033a58ac8b6859b0b2a13a4b17880d060e080c706562f961a0dac1c789cd263258b671d894cac470b44b1154efac4a0b442ff860908b238d48b494eeac4b58943285627aae214bc03e804506a65874b135629801e0b442f1819d038a518ab13c52f2c4e01f48bf96291fb2195400b8fa10b0a003cb15c2d1033a00e411381c3055e0d841808206ac531944b13c07d010a589616884592c4745a401494efa9de0d82b0ed61d001d2c365288a55147e286c52387570b962c32719c5850b6638caab8d57108bd58864e185711409587e49d8b1f2bd158761688abcac37))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c9cc8463004a3f0a9ccd60b0ece15b495ac8051c2549363128c4f0c4a19249268045086610d41108ffd0c86193c21f89bf239627146a789cf2842270c556857112a634f44e4524d808a18942198fa1273615b4072843504423ff421f8453005249342a7876113a2168c92b82b72569493602284330ada03942298029086a18947d0939b0442193c324800b087e14bc9cc924d256a27429cdc59b090200e29cccf750ea60aac10e835729fa098295ac6430c9e19248e589c5139e50a44af8791139254b4a41524d8f8e2dea7fec6250f8a1e0c02286251ffa10cc2c48649129e1564b054ffd808a16242c280390c4a10cc21a95770b0e190c2c1864f0c9210d421f875305a2540a691c95f2b1d31c62e28c708c4b0114219800b0c4a348c2b68fa128d132fe5228cbf1479348e3128045086a10cc1a98fa10442348c2cd85970b0e00e47fe924d0faa4c1c328843f08ae4f1c3ab92b512762c7c59d87a92bd256949cd83fca49b10cc7d0859b0072161c2cb800d001615b470980230466041488d93210cb210fc22b93c70eae4ad449d8b1f16764934af45321a79e0ab4acf524d939e55ec6754ffd9a46161c2cd947b008a10cc7d08039001a10d41108625001615b4709802304660d4ca8b8ffd087e427c4f18a51148a28cc3439489155a382a84fc43f2a553ff637f800d0c7a192c3d1873b2a95348e02284330ada189421a82211f420d4c691924d213e10fc9e6945f13a23ff43ab893b12722dd459d8b0f0ef21e546b28e0b2a3d427e0058e13020a446c21f8659213e1f34ad8509f8b0a00e4156909f0831493621f8353008a18942198fa1086a08842b6800b2236384c0828d23249a008c012843108c64c8432295370f9e4fc401b86fd28f6586431d5321887e4baca7a9414a5d7279c52a963706e227ea926d24d213e4402926c7cb0b0a230c20f509f862254a44e64d23801a002c219856d1c26008c11981051f42446c21a8431087e182422b924d25d6190484f95cb1f42348caf089cca13f15b4082802316ce4e642c187cd083e427c990863aa733274400c8d23061e0cb42b293991399348e69195d51b9e574a9ccce1900aa257cacb8b6f2a654bae386865727a200e49e792eb277253d49cc52eb8b06544497553cf855a10640fb828ca49b115c006800b086615b47098023046604147d0911b087e18f432593d100724f3cab985832b76279c5298a55141a28ac4fd899f06e20c8492655bbab92278c5288a0913ee289cac6c571109d55ce4e89511aae653d65f294ababce1e429e7c64b0c7a0ac420f87272a954bf633f92c38b8a1b4c8c84625808a10cc2b68625086a38343c5518f934e06544c64ffd948a28cc525867f1ff93dfe3c5845325f92f8e4e695310eb224e45e5950717c6290450e87851d352f8ea7a8b788c4b01142198435044215b40728fa1086218942cd85970b0e00e45f18f7f0ca24046ab286589eff0114219856d01ca10d411086250b2e161c7d0859b007251ec5f1843100160d4c21f95170dfe416c7bf86450c760a0402a90110ea61584a88801905860b4404680d1298e463c5288a451412266c4da89f70b8a0e04656518f8eae4f3cb0f50118c8a2cfc219856d01ca10d422980291c1a404498f4f7f97c610fc7bf918f14a2286c50587570a1224e45e59542a31f544455c8a45147a2824a558a2695731d5c55c8a7a9eff2f8c37f843508a6195401482a7282638361ab875297c710d4218843f0c12115c22a8029043a2f8c70687530e1619041ab936504f60982706d3c70eae24ec58f95e91676383432b83fd285a0a9c6d6836b04c12f8e10e86091efd18960228433086a088421f918f17c61894961557da2d20d82808d4fd06c13ff65228a3314963ff470546258c8218944e889cd20223932a33c3911b314ad650392df2382285a6ccc21d2b852f8e8c78045086610d4110843f1b324ad45f1895f2c6a519a6ccc045086610d4110918f0e1a15b40728fa106a610fc22b84550cae4f440148039054e3664a09554b839a0a32a96d29f0dbe28fc1c089f0aa2750446644a7b94f6541aa41cc6f2905541e5028a39142a53de2848c2ea9571a1c8c654738ae23342a09c21d27fa09828c7c045086610d4110856d1f4210fc8c7952ca7e300e415d925789b613a43a151aba9ee2de28c7c0e5087e182422b863d08aa00a49e88039043a3dfe15582611b330d5cac5483f92be172c215c903178108867d090ed2b1901161109413107e01141a9843f1de2465c2b68fa106ae0d6421587830f4a1ee43dd87532b1617040078abd03021c346cc859500720a341478d031efe29045158a37149e13e433f86d1231e1c827bfcd032a121e444b089271396365c390867f09f2287a681ca4914463abc52195091a061e426ccc43f19be271c6cc8a1d146e293c23891aa9b3354243c8895f11ee240ca118c731c1619fc9f84cdf9472292450a8a432a1217fe9568bc08857011411094131de215b41ab8fa1107e10ac2cd80392b1612041b5843f295512063d68d5a8857011441f822128263bc42b6835706d610ac55e8359087e12042ff8c4b9a9e58dca84879112be257447b8b3b2872312a2ffc36b0bfe182431f8187036e337a240d413008a120441f822106d63bc42b680e51f42465c21f86490c9e190ca83845f2c6e009c1dc87c71b32) (q (ReplayFast.packedGroup 6 0x2a4aa05cac30ea5502612d83b8a807096c1b253f1947a31cc52253e392a2254c47b89271b9a52429edc8f711c9470650191c11425328e51e899b1466328c4da53d793ee0e044da53d19ae62742992c01926494f3e27c89fea76b4ed450a53cda2d20b44a2253c7894e003a9dec9b1184e27ca9daca45238228129ccd3df05a2093cabe53918c7e118a990c64908c53b2e7658a1ea5d74c0c1b252c3931a281450089e91ffe269a95aca2314721fb4502504190b226027e1d61127c13ea65148cb11499366620f87630831340e128828c97530a14140863a973b030c20c4ac18b3616749838038929f0e74560480597ca58d2314cbeb0afd1896ab28aa8811b29948d24045808a002c219843505820232201c0ef2896446c011910e87fb36644db43538aba45fa160c78b0ada3e843a98357223502367e18045086610d4110862500160d4c04682c10b36167401c84030fea384c01285970b3a166c2c3843f08c618a42ae87610ece005c3d19307256a2a3413f865307fa514410344038b3a1fd40058e13004a161c2198597001a10fc304863f0c9a562c1fe82db1a063ea44e542c1811a3f0c0228433086a0884312800d00160d4c402803308060b044a7843f08c600949968ba90c8e51c46b28b9d2c692ea6a388027004a06bc5d48b5d288a58425d4d4711aca517c5d4832f29393596a2f92c31499253e21986090c7e11544a78d032772273c70c8961124e270c4dd8d73294635941b889f51ad627c2681c32f15c252f24a7c63f0c9a502a160c403100a10cc1608033129d2dee6a7948685832014219800d0016115401b85050c9a18fc5bd870d0ada384c01182330582552a5bdc56d0f92384c95a81050ece16fa201c4330016115c5bd84029753517cb044b7b8ab254e2402c3b30f5220145d488418b2a4eaa402c3b30866002c22b84028f5313a43884403887e15b47d08b672a72384c88d8d530aba1d843b38023100a4e649eb8df72c210ece2c2961c811b210402284330ada03947d08fc3086a08843128353087e023482d83b30b36165c01c8b7b08061ea432383fd1a06472c9f14d0387fa4ed468147a9880610d421f945f0ca6006498387610ec61d4c8c082c305a252043d48d999416267451a8a29175a26023d4d3b312a223dc4658dcd0f52569c9ed8a00880710fc304863f0c9a1154ac5801900520b0c168835706be0ff413093e304fe1e8c3b08763230226fc20189cb29ca1a0428493b328ee41925bdc435086210fc22b845328be00a45bd86471a9e0ff44e285f31b132dd4681c9232779312ea2689f2876702344208045086615b40728fc3086a08843128353076636246258d030c8e32a6a38945f1396271c9618c6d1951340e21a843f28e21d4c168924d1c31312e006863f0c9a562c38693b9039a0b441af828d1c320a3c4ae8d031676273c4e193e328ca515a1d9c4331f4200e42748595175210d4218800d087e115c975408d90820114219856d01ca3e847e18435044218941a9843f011a166c2cb87b10f4600e498386cf1b32353c1d989bf07fa53942848e9b2c290ece3d887a3050a114c90786532606361c990408d90820114219856d01ca3e847e18435044218941a9843f27224f1c01b8d990b46517c046864706720ab49dc8d4f18960dac20c81350766408c961895f208232a2046cd9928be10d4218800b087e1d4c1688357011a51c400c93cd0ec21d8c2a58e2901b204d41d993cf2587291c5058a35258628a29e7cca91b9a23cc5568b0f12a6324cb108776995328bc9ea86d319a10ece52192df144a28c42e283b319514f366d28d87014610743b3854aa78f00e4274859517514e663239402975310d4218800d21662744b1a895f12c623a44e1843f175228ec50194b319614e464208045086615b40728fa11f8610d41108625086200341a9843f08ae362401c84e90b2a4bae8599402a2170b441c7832f1545210602284331f42161401c843504420d4c31285870b0615b40728fc3087e21046c4910b0c9a191ca2f8d4f2952523cb1a510b88663e842c280390b0e160c2b680e5086a10fc885875305a2493470c940914a94936a2f895f12ba23dc59d8dcd146a49345184dcd9b9a382c4d8524d945e26b481a89eea35b2714aaf89cea217003431f84550e1a52a40e680291c32542410e895f12c20a344818927051e53744e5871f0d0227226c4c435086210fc22b845300522dec32382a70e1a504c1b58c4a96f70874329875306ae53f4130827f04f618ea420c43f0f923664420864706720ab46c48c4a908327445bd88409b9b382c77b899695470d8413c841a90833664006800b10820b441c791ad06c2093c0d74841886a3664a2f87c90ea60b0c1ab88410ece16d420e484188c61f2421f93910eda05541888aa31ffa1714705884111e63734a164ffd932e28544d88a05221625ea551ca2f1402284451889ad12ee324c5518b4c9b33182422a93031b3200a25bdc7c9001615645bd852e9f8718946278fc29feb0ac420f4fc3808a10cc21a8221249a3ff4312864f0c861924006800b06a610fc7e18ff508c600940138b5d265a384c0d787f51c365114a558f5112be23dca904ff586a6011400584330c4a10d41108ffd249a3f0c321864f0c9210fc9cc855d0ec2538c7fa92eaa7330114219843504424934a9c4fc38c92) (ReplayFast.packedGroup 6 0x11bc23583c913823b1c166900d0a1a010c02489bf16e2434c4b542978c0a0112017c2650c9600bc5208a5313ce4f8452a8a49133e26e416283770b4a0c6c233875912762cec43a900d19c6487477185191b6a2ada017c9cf005e266c4da89e308863d442c19492805f393449d893916de2cec58789bb134227240178443130d099609e82650d5a415c14b80e528f70b448b48dcb06cd0a5e09e826520ae1ab414b947aa03b12bc80e547b939a0394a3d93030ada19bc25292eb21063d02a40c22d001d51ee4e8953128ef1d64a0fc93928172c3c5fd426584ca0b4409e85fd0ea53856a84879295370e44129836084cb0a5c1328a4b14a62914649895f12c2240c4938a9a84cb273c1a4880504ca26e214bc13d0c0e1a8c32586b70d8a1cc439a80e51c2a4c0ca0582d127be29cc6de808507760f3401c859513a20a5ca49540ba60603948d38133079a500e82e8038a34f106c20f814f0689385670a93df22d601fc1a34e158cfa273472887591c2a24ec52a89fb13722cec5374be3a34e17742ed875117c549e664f8f0f14052f8e2c38597001e03b41b1836b28d227343ab8be3127257dc5e59257abf249166178509137d2f8e5f18756a34f222c2cd859d234e49063da8f38a34f176c3a88ac301da40fc1b183b9004a440625491969d2f472c02286130c963a5c92081ac9d2f192c475813d04aa06840e6859b157e24fc880812d0f3a3a5a880c93f025a495c79ccd5b00712f8e49d8b3b0ef6273a09ec045027a2f8c2ec8613174e1e0c79c8cbf22023e741cf8029093e5802880c25b1f393ce62ec864b0e4e23ac33a4be393a23ce409e93dd22023ce409e80450f062e9c3e185c12a12160c9aa8be2a20304f402286131e7244040cf81a70f064f743c5839f0052589424d85b718b9440679c8656a1170f3c7a0c3cd00713ce64e889cd0c9604f45d38c091c2b39448d544af85b2469a09ec4af0bb204f48768e1528aa458a70ad0ed0306129c24f9245283d32fe253843d0ce6139c0c144af827a32fc5298a55095e176c2ee800f17d2290452485cb2782242c70a8eb1892a465a257c34914a609944dc80450c2606a44cf87571492290452786d10b964f0449d89411676242c493890519d636b470a86651602187c08184af1e7109965248a41149e1b442e593c117d22cec4858ceb1b5a40d48558e150cca040c25787ff10d221bc1368a8b120a240c4a089250eb21c7c18d8265053d32fe09e963512be25844818b6f124e1d5c54dca3d149629445228de91ad628642c18a26927f23aca0181ac827b04f42ec864b008a472c49f43ef865a0fba49fc5d9112a06e449f8a9a98075384aa14a9b950e19e42b5803902662f7454d8368914f22540dc8038912b1bdc84547fda4f206b20dcc4a50dea19ca09ec9d10c9601140dc8c03027a32fa1f4c3cd1fe904f614b83e9147e2654a34875712722c3c3c886cf0f2a250c41685150b4a16142c495ef0a5614cc01c8979291a0174192801305623dec09e80bc852f0b4416e8349114e16142c483e9147e265451c8a031426503c01c85091276250449c894304c62d6c58f8b3b16922c3c5e5882d08921e443ca8f0f0776047c6768813052e02a43fe857b15261a3c3bc836b070627c43e5832d15451ff6645877b01fe00f4037429794263c3c08f87fd112a201c4298979064a004c1e58eb11e820a5c5494c038372192c6018cbf947a291441f8a189807011465f8b0d0eae0fa449d8939132a28e44d78b3b161e1e443ca82770776300c51087f902260f1429585330b4627c42b380cb09b6138406384cb26064402601c75712722c3c3c886cf0f2a0c6c4a1882d0a2a16942c285890a5614cc01c855b291a01744bc82b10026300c7bd813c87d31d5c4a08939120a2c3c5e587910f2a2e7c36f8a15132e11a42388c9f07d230ba65fccbf0eae24ec49c8b1f16762c3c5e5940b0f221e54a838a3f140626bc50982770dca14247878449023e51dc2bd8a931fc30e1c7f0547799161dec03683871525502e5878bcb0f221b7ca8341b98c9601142c185950b3206e416894770a6601f4a055477808a192c2c185950b3206e416e8349139a229e3ab893b1272250c5b78b3b161e23a43c88795247a09dc37286df147e280c5108d2b296647c476e877b0b561a3c549813b25cd06e64e681b9114e28fc4ca8a39135e288401c831b04c61d745bc893b12722cec58787f90f2a047c29585330aa201745b88978914f06e42f585150eae24ec4a0893912862dbc59d88b1161e20b447487910f2a2e7c13b929f0dbe291c4cb8a231a563b0429585330aa201744bd8b710026300c08f88a714d2169c5488f55870e1dea0dccf55147a28244cd8a51148a26d451385710dbe4c543c881b912be25744b188cb12062cec4748f4927e247c46dd8edd08d61a3c53f4f558eae24ec49c894316762c3c47487910f2a09dc94f923d0dbe28fc5018a210ff252cc7aa523d8f2a1e4413b8a47140a288c2b8923d23e151a629585330106159a41fc6df107e1e421f4c11f0e921444aee413d94721d5c49c8b0f128222c449d8b3b13e204f41f4879119da23642be84b92bbd0fa63bd83e90f2951962358ec69013062c16381b9101112862508038a8a325044828c7313913d4e7a98216a89b2d941b38283046150a621e800ea8431494014541596b6))) (q (q (ReplayFast.packedGroup 6 0x13fc115928ea3833aac0c78c3f1dbe210c1728522a257196c017959f0e2a44ac8e08a3f146a282c5fb89e50b86349c6478757049224e44a18b0f11d21e541dd951d1f1e54dc45c8a291dba1a828e0d12b005e567cacb91c1140627743ab893b1272250c59d8b0f11d23f8c3c88795077609dca6183c92a6e52cc51091450ef5565e16e8a0113b61d5c49d893912862dbc59d8b0f11d21e547cf83bb2a3e54dc50f8edd24f554dea5e94fca38344ac16e85c31a4e47043ab893b128224e44a18b6f167642b44828b0f11d247e43ca953713fe2754aa5cfe32a9554de3ca90ad16762dd42e18c350d3a548493d9536a38344acacf94bd238200a40788be50b86349c3c887950dd60eeca7e959713aa3e7c4f455978b861d5c49d8b75215a30d434e8e7b2b2d47065f282370b86349c3c887950dd60eec8e095971f3e27a43ab893b167642b4a99559793aa274c3ab95211275470615a91c0a9fb0ae419587cb15c2106aa5ec50129f9470619583a10f96106a895c02f2382282c3ab894311d224e45878a3517ee28fc2e18c8f0492196c38a8d270f22565c3758a291dba1a84488891710061ffc875912aa383567caf0802f2c8a590c501844d0eae24e458787910f2a1b3c1dd8a992a52009435393a9008a1794a5e800f296657748e0564585ba28043ab893b1272250c5b78b3b161e23a43ca83bb2a5212ac3538045297a287c1f3927aac87567cb2189beab2f1d5c49d893916ea2c3ca488795297a565ab21c5c31a4e0b4416e8c8f0eae062449d89411272250c5b78b75167642b44828b0f11d2524461a91f90f2a1a741dd95212a5249eca5e89ed071e4862b20c70f14ca3ad2b09c5750d361dda540c44d16ea2c7c5404c578a4e147c0368c56abc31aa4af050e1872e069416883069fc71a747f14bf797ee584a3f8ca910fe222fc00a90e0ac7f3f64299563d8eee4874abc563b9d6a30fab19c5e7037258cab1bd5690ffd482e0c4920aa67b00342f2933cac6700e437b95549c5b1f2c5974c958bca129c21e8c951c5958c68948532ac5f276467189aaac13268cb0489dcac3f55ec3bd55e79dbe244248aca3f141626dc2e1844d191e1d5c5ed818f12762504286850b000e3b7c58f8db1116224543f785270d4201acaf3561993ba2d2c4f85615946a584e51f8a0b089a496ab08c49f22d958266dd9616ac030eec1b455e9893e19e2952c2d1254a00a2af3c015096e124aa5ec501297957861cb82b5044a4fc60d282609f030c7c7c04caf947a291436f84d30f2232bc9f855df9532003c9a9c5e526a5577607682d90b2a0da4ae9c599045600e254cc5e705ae2a62ae5d16d1b1e127c98155c392a24c74756c3c31d59569e7c6869d2b4d56ee257800eab631a6c22795a794ca47c2ad2cf8d14ca53d2acfc02f0ca9565e8b482d107765382ac5c52d2afb01dc00751d9a5fe47629d7cf5113b54d1e3e093469b8b53846e293aeaae741343c5554b9fde39eaa9bc9d92a6739ec7f6c57b1fd954b613c8676a843371ca105529a2d20b44a70c36306c20394a705521967642b47565511981227c2a81c94311d224ec5ba814323d216bc259925a84d709ac3c9826904e60782a7ec6a7008a52f2a7ac69d07061de2489c5e5122553960dd86eb23c9538e25e85f2a9c3089401454bd8d4e52728e6c9450fd624ec59d8385239a1dea856cb3b16ea1a6c856925aa9471efc8e9549d893e132a755c3891d55524e87585aca92310fc65b8044a41b093c906527ba3e215c46958f8725ce1dea756d1c521e922462bd90970ef5113e227869b0be50e2e3ef8891187e1e443ca86e519da39ec1e2838a89131efc24444d38f2225744858b3b12be23dc93d91a51902314456784b9048e040c2698ead214d523e5f491e396ea2cec8f1548389920112936c19523493d8e4d789f1188a28b26bec54d0a551f5e190832312cd198603e8532805f00bc4e8413da91e3e72017c02f052e198409e94830bb21aac30987d7147a292c4f186d51afa067c0d392b9093e3e743c1942700521f4c4fb810f0f2e14cc4af8a090b062f34a7b8a189afb278c4cd8d7d2226524c7a84d7d93c6292c35589f70f161e5c1e0948f12ca49b44da47d7852e00bca4186ab0bb2184c330813d0fae06a40cf81a72572127c3c194270fa6160c6be8f628faf0a5c01794830d5617643098661027a1f5ca489493874a3e72a48d11329a11f5e355878b06d61f5ca47c25b0d5617640d1904d093e4ae2a41d4831399521e1888ee31c79520e33094a6900b2bfc2a0413d805e04f433086ab100a27324c2c90f12c1198601782970d6a04f433089850bb2184c0d581a325723e7424f904c930b273401786b5027a3024a7a4661805e198435a813d1309507e5b3830e805f00bc4e8533b8af615e461f50d386e24cea017c02f13993d2e3038f4a9dc701fc1874b718b9a187227dc6d516250996a7989ce805f00bca0f8756805f274414b84fb005e1a8c2ec8613035609940d192b9094e533a460c0850a6513ee27d89cc859b1f8446082cc89f7099401786a30c960a5c27d494786ee0b141a544fb9c9a24e458789bb0bb213ec3c989870886268227dc6cf128d0b362478491096613ea017c9d1005e0994325829705992ade4528f8e859b27343ab893b128224e44828b0f1376261c4e389c90dbe31cc63290ff1786) (ReplayFast.packedGroup 6 0x3c1a657c28306c53256162884298b301142654b7f85621bdc943421d843a0d82488c78723a61e0c5b98d4702123bca45cd303079a107a28dcb7510ea146c447472986560694103461b9956588a00ec01d13990e2e430826c803b00744e342e1858a063c5408c59111d0076af8801c84a32c3c6c8401d93922734170959f005e007412889db0eae24e4587861a84a31a9402291d9004a009c24f949d232e45b4394800f0bca4ea200ec01d122227745f288b8803b1a94022801d18121e2c3c185330e72043c3ab8939161e5274014839d1c3d007648886a5008a528c5bf875712722c3c352801d13aa3e7c9a389e8803b1a94ab9875712722c3c3c886cf0cb63254703801d094a42c433b82510f1500763ab8939161e1e443758b9f0b8624ec3b987150716044c00e8a68992b16542cc838a92231d5c49c8b0f12212f6e2f2800e92231a9402287910f2a1b3c1dd89111b8a2dfe24f84cb0e721e0a488c7510cea0d543c5461b9f3e186a45ccf9f2a2120561728bec8717140c3ab8939161e1e543c886eb0d9e2e7c4a188e90b8624ec5ba87730e2a24447c7801d902a22e400e89ab06ba11341c54911807230d464782af049251bc4884b0d9532003a488c9d913aa274c76e912d21e90e2e5ba888f212a17da1aec9d9058a26aa058c2491da100763ab893b16ea170c6478c3504923b942e18757128224ec5ba894311d222c458f844d191e30d45ed85270d42143479a801d09e647a40c78493016201ba170c02f06ba0b845198caf14a10b861ae802f2a260d74488802f06ba0b8464a8d4f161a28e44ee86870eae24ec49c8b7516762c3c6318b7f18a248741bd838a961b0d74af942e1961a0b84a088d0f28450b866a791c11472284c3438757191224ec49c8b7516762c3c5e58c6316fe34f4628846902060e2c61f818f05c21f642888842a383134c23894510ead3df607e920289a7285436f879109a651e264ac35d005e544c017858312220d246a795f3147228843438c890eae24ec49c8b6f16ea2cec4858b0f1a56318c6408b7f18a21e441c584411fd61b9c372818f10c2118410b84970ccd2dfe34e8c89048e1de2488d4851991135654c95df001e371c253904486bb273401789c517ca0d74488865b0f221e5413b8c9523821d5c49d89411272250c59d88b1179623a494c8a3f13ba284c5108f9f213a3fbc7f18ec115263ca426a8f7d16fe02bc29f529992762dd42e1949128d2273c5cf8941120a24ec59d8795215a4a64aa589a313ae3ad464f811f2c11470664a835d1222567c3ab89c71c3e24ec5ba87950776196c2e194912382273c5cf893b16761e5485692992a9626ea94cc9d92a6626aa8e0d36b0a6602145b3849f15c238dc4064c9586ba2444acf8757138e273c49d8b75297a1e44367865b0b862e7ca488915134254cc4dd4bf793463e7c4d249158a5614cc0428dc700520ad4a46435d97ca273c5fb835d122200bcacf81d30f221e5436783bb0eae24ec4a0894516de24143f591c128f64a644e387910d9e1e541dd8b3b153209dc28a87150b862e7c8568c951d6a245294cc2b9284214ac2b38337260610640638532922b24547f58803078a047c64f89ea922b27b418b8914992b0eec64a89a901da0b648cb8c9f207e127c0489299005151ee3c886cf0f2a0eec54c9536a8431a9c24f856d099619dc1ac87392b11325600784a7208a32521aec9112b3e0b441ae86a7093e45b48cb92a79bfe003a5fbc911005e567ca5e835d17ca4704a5e92a7147e26dc2d287150f221e545cf86cf0dd60eec295854d0ab62fdc3ab8a1b130227e449d8941127211c464f831d078a21d44588bcb0a720b34024880708d202b48868006a54f4704a5e85a50a2a074c38a87910f2a1b3c1dd82770a5615342ad8757127624e44a28b3b10ea1fac5fb92a7135e284c4bc89f11d6a0c746138a6f097a3ddc48a8db70e9a2d6a953cb3b0f221e5413b8b9f215a268475a92a6a6b711c424852a78b4a14540e987152aea24544de51c1808a3f648228dc686bb57841ae512ba60653825fbc2b90f964c0c20f85bd02a6508248ac38126b50d76a9492a500520d74460947b008924464e6865b005e567c0e9871522564a9c48889c50cb64a9c2e191c114162fdc4f289b7191e09241628757031e245449d84bd111e579c35051c18b86196c69391c113aa269c3ab9533858a0ddc49d8939167621d444390ad161e338c7f187951f1e39ec431810101ee0bc40c78218a383170c693844d191e1d5c49d893916ea2c7c59d90ad161e30d43ca869d238254cc4d152a7945a280c51f89af0eae24ec4a0893916ea2c7c59d88b1161e3ad475587910f2a09dcacb8c3f12361bb426a84d1254d565e6318749089124464888a010eae24e45878bcb0f221e5436783bb153253dc5089537abba003c2f29521894e19ec93dc22b1081244632d81d30e2a170c93d8a0b17ee26dc2268c8f032e063c48a84bd0d42244448b8edf2c6d49eea9b87571276250449c894316de241458788e923f226fc5878795173e42b459d8b1f16ea170c2268c8f186a0924a9091c124f626aaa9bd4bd0eae24ec4a08939120a2c3c8fc8b9f0f221e543679537137d4d6e61383c51eee00c407e935aaa6f0eec5ba90ad16762c7c2e1844d191e30d4124867d2a4247044d282b926061f2ca298bb1083e)) (q (ReplayFast.packedGroup 6 0x12e41c486670dc6063c93b44999a7a282c2268498a717353ca4b938b148e26c489989f2a92f28d44f7913313594e2e59d8b751a7a282cb0a89b70d164e2aa10c93b167634f44e751c1803a161c00e95c1292e24443ab8939179607dc6a785972bfa4704b0f94212a6254fc64289beac3f28b450094f71421470663f930f238150863ab894311d224ec4fe8a0f13523b74a1055fd93ba275ca0e8c2eabaf280c5c889fc9a2b002c006843b1a29525e00e858703ee29fca4b89ce963b21d4162831706da3c3444790e51639525e00e859703ee353c3ab893b16ea2ceca4b9469008a524433e89ef235e276aae0c1f7003a1e9c3d985972b821d5c49d893916762f2c39a954b0769570600e87a70eae24ec59d89cf003a165c0fb8731008a1ecca349497aa1a1d5c49d8941127225145b7920110ea24145e587eb097a525c51689ef13b6287c50889ad145e0c5c7868dbb1ff61a3c54886e10dc629a2a4bc6870d3a28e44d889f313be288c50a8c2f18823fac2349496aa97282c284954294ff1d5c49d89159676273c39ad50d2af24f54b108687235e27a496489ec84c327e44f289b706da0c5c16285d483ef00743798261122a1cc439a86a51b8e29fc00e83d50cfa166c01c83d30eae24ec59d81f706d6469e3bc89ce83ef106c20f91a7020a07dc2b6866f0519543e00e8597222e14bc2b38655029e0cdc21054b797d6487253fc9151b8e29fc072801d0de6166c2b6859d18ce129c01c8b0d87ae2c3253fc9151b8e03c400e85970d4a19f41308757127624e45ba88751796480451f8a3513f227944db95431436170c644925b062e0b14972850f0a22063c2258a7ea40324ec59d9201263f532c3bc5201abae24ea48ac9152402007448a87b507b2161c00e87b50de6195478882b90e85245648a801d263e16742c3859b07b21bcc32a85030e864d5e1578038a63f4d5c0228261003a1bcc3d38739122a0ec432a859b0b3a1e7cb198221293a00e4007931f00524ff603d8532a63f1cec98f821f27f9525e0c785110fb14c7e10f931ea6af00743798655122a4d5c3da82b90e860f642c38f1087b3009401383d8a6af00743799357122a1954b29859b0b3a00e415787431f0a140c10f802507b14d5e48a8261003a1e9c3d98757127624e45b78b3b10ea2f2c2ce85972c660ed42348221001e00ec95b857f2af24f54a6587790d3a4f644d389e913fe0c5c57693571fd54ade51f94f7141508862f284a70441245600e86f3122a222c3d149158de624543cf965d01ca3f541158aa8a4f316a4b175201a40200727eac6750ea20da248ac6f3044a19d433b84a5157e3492130c01d0de6098448a87311b8e1aa435388c11b9618047ec845d0cf6003495987a2922b098402286551182011400e8915004e127cb2e964a922b1bcc48a859728d12f6e17c8dfe84c30074130873117b61bcc1ea94b70f452f6e00e965b2ca61bcc13087310b2e1d5c49c8bcb12762cec5ba86a70d52371c33e86550ac23f54b0a877906d62f6c169819d0bce166c3d1859d170a57025edd54b0b2e0ed43d192b30b3a49e404880d502ba04442b580e317b619ea06ac331256e0352a30c33101b24ade100830e9fab0b440729529218a518263dc5ab2cad0986b29801d0de609843da865505721d0c63d80251e23166c2814c7b8de61ed41ea920107b20e847888159165d0f66b2c802884c3594c00e965b07b20984011933d0eae24ec49c8b3b179631ec00780791f4e003c16a805b0b2e02441da8f0f0a7e11c450143b5876a286a63dc59d2c650ed6afb89eb1696275a130c3d9008a00741308029093e527439c92b684c30074b2d9653076a1d5c49d8b3b0de619542cd81a5056a165c63d859d0072087c1468261036e0dacb0f950e98f70eec2ce80392a0a0dac7ea89ff13d231ec4b84fd5a92e4f644e743b587b20074b2d86551e2257f401483b50ea2127c5b3947c9e231bcc78881a51faa0cc42f2965526ed3f560dc956d25ad0f6600e86f305a2597c012802301ca54a495290c507b23f541168bb7278d597e00e965d2bc21952b2ec0450de600a424f949d1faa1ce43d1565b8f4e453aa30c59b28c1596624f92b6acaf27b45a589d8acab01d400756538b0e00728f2c905124e1b648f282670e3d59463498c3f221a0bbc76f85f10a45593e3498c56ac9b1e1c3c1839b209a1324261964b96ce14cab24c3730482350a45dc8bb10dd228e45190fe9e131d347844a9f953e1e1ab23c49f16cd00be2848e8c803b00bc00e8650ac8b14bcb21c52b2c6f3eac9c456118fa61e0aaf9d5f3001d58264d1831d12d957ce11284aeabe30a040be81d09d1b39a474655e7813a003aaefc74d0a41567e12d8257040d56261d28307061e0b4c1d2878b0d6229d43598dcb2a9701e4a9bd3c716cd372e0728dcb254954ce1cd8786aa27165484555118ae246caa51c2e50bed52366368a24a8f708b40c3471b949a27e438d89e4a8f325b44b78b4b130151be5038c6d1415514650b8c6d143550865ba8ae9032e0b829d4cd470f054df602180709f0b1d0c7c2867680df1434037478d8f821e34211814f16e54d1e61f8edf26fa1f6294cc6a72c2147063c387310f1543d61648006803b00744e850b180020b2c0b1834b06a20efc06e5095845612ba783c2d706cd3bce17085f69da309e43a14dc58266) (ReplayFast.packedGroup 6 0x5a76734895c919b5a544e1953f2d3a0ff42b888cc820f0144083808895670b0c3a68ab306115a868278538a1730b1485c54e5936e213c4d240f581ea5392b4fcb95186d329e4e08ca713895a767a889d49a8311c427c8d40ad3726b433f89b0a86750cc5035699a9d2192432696992d0a5a549f086d51ea2275c4c489d913a611c427c829d1ff2248439056998c920a5cb4b89d1138e542466f85cb0856257c70c56978d5659bab47c787182e4132921c9ef13b626b451b8a01143e25dc1e08f2ea17f1c5491f87bd1cca19f46a7950923213bce2e186d52d1e5a5c85f969b2d321a54349844d09f2490c4eb879712be257447b8ef2ad37208c4d45699ad325a5a85fd0bf141d5a662e1844d232249945075697a55a575ab4acf5113b923369d785c31ea24a344ea8989293e27644b6844d175a1d344665693941a46445155691a93a55cab47c6d513d64ab45c8568d8f7a2e82b44c25d259e5a24183568b8f724c42987d30f0f0d5a26029808891ff26cc4d5943b11fe26c2b43c31912d5557eaaf89c4ad0b57545275683850e0742b40ca4d0daa2952b3fca310daa28dab3ec5c3138959ee3e4841aacf327945058a55145226044fc89b72a3a3cbab3bc9cf18da2712215c42b1381380e2ee8e02aceb01142955673aa121b4452456718ab214aaa1fca0513fe50fc4fe5051a0a2187266fccdf142a1d24590524985a64922b37c5d90c2632fc0d194ceacdb013c499566b84aa095c18650bf8a1211345c8926512021a5434990be9a3f1a446368a0d1a3e27ea0edc1db0eed557eaaf89d0acd328a450d88231499505e50b8a070efa289268fd4171a3d599eb338a311402287c9ea87ed1421599ea28946f18da54f46534da3946228bc9ea8da3192532b64c789eb13520c4c1628cacab63157c5ec55a7865e2b845cd520b82aa157c06b9181025e10725cdc44d17360b0c42188f3118e2ba4905852297371134184830700ba06245cd54e5909e27ba07ad4e506e20f045e880f513f92f462388bd0a9cb27a494a89ea9503569c2e195b1089a2a0457488cd1a4e238c480895d11ee1d342d594e50f2a34ac5d681191f61599632489c4acc7050c05e56619b2254eab2fc43f22a959769648a651c1542fe58f90bf193150962269424acb7002c05150bfa17e148ab2cd411146d595e50286df1419594e4e089c7137e273c4e28e3b24cd42fe08090beac5728f436885cb233a2862931c57124c558660d58612a56f28eca168a43256e26caa92c4e309512d4629988c1168a2d443c544a1801a54942505615968a1e2c309825b075d57f601284a8ab83288c0a1897aaa97284c3688a16aa2f32144f5550f87be1e2aa71c7ab1cc952ee25c94e2a92f26b42e189aea7f7139c27194289cb300d472c534793ba27844eb8a7913bd4ade2e58c94a4f3093c5435277ab0a26a292bd2df2bee57e46f48f6297d317645f45245a3e2270a8eac125025e035a7c9d4c50eee1dec92e869106e227d245dc8bb053d3ce634889ca9e230cac0ce830e9d2f0caca5d4d59947628b4afc86910eed300e159841894f7273c292d57b0eed0ade3d38910818b2734062801d056e166c2ce8a7b0a492f8e6ac803894f729ec01c45258a4a3ce400e4525803a3e4c14b87310f3e2f8c74b41b98bb206e215bc0c5003a3e4c00e8587018a165c2ce859b0c960a5c9a382b70eae24e45e58c030eae24e45e5893b1676491429291d50072270492b82b10ef61ddc1b5867d083e106ca8b832d0a0600940ac45258eae24e45e5894311d224ec59d927724f10f662ec86f30d460f6478886752aaa4fec2929517045d0ade4e785870b2e16742cd92b728d24754299852b0ace032c06380810842107415b83b6a4f31ddc93c80390cfa13aca8b5347803a161c2cb87b5139e4d1c922c757127624e459d8bcb076a49149c5ca03296658629a3c0c5003a0a5c32587b5256f161c2cb875728d224ec59d8e510afe4804a9f87750baa26827c9c6b518fd319e2ec945517d319d488c861294f729ec3988d5a94f708ac37f83d7112a349433b44d595521bfc1eb8c6709a912663528c7e8717371c0dc40f58b8615c43bd895111ee113c4a5888511961134574918d0a3e149c34e874d0a160d341a580f502c64d1a0fbc3711676221c8d7834b0cfa3e4a062c9cd138a00742c3838b18120074062875712722f2c49d8b3b0b2e07dc24c89c8818b271400e858717d200741c587b51222273c00e838b03ee353c5ba9491167629ec628836b0b36167401c801d0f6a0f4c158950f0836107c71b80c50a65470618d8936957327f450792c9143529ee0fb89c88f67040c39cc2471eed0e2e00e838b238216742cd8f38871707dc00e87a70f66165c1c587390eae24e45e5893b167629ec24c961e8e7300742cb8731008a1ecca3447278eae24e45e5893b167629ec9c595f72c3e4adc55c8687089a4ecc4d3438b803a1e7c2cb859d0b361e9c398873b0e4e1ce43d991c103ee1d5c6a789c9138a273ca98893b167601141a4838b092a132c2b6962b0caa31441b594130071508600584a88933126493bd5f72af6552a7b1d621148d0e2e3ac8941120a24ec4858b3b16ea50847b189af136e26944d589a918c63144343857708e20e0c3338c3f071618827b1c759284224ec4858b3b16ea273c3878f63190231443438acf234a)))) (q (q (ReplayFast.packedGroup 6 0x1e8c3678e9aabaf0f4c9294ce38f6216742cd8ce3180a38dc01c950ba47e4ac4a7487b107a61e8c13f841f164e130c739c56d1bd6446a671c2c50f62542c5078a1b2bee00e44b9837707a601ac6718f9b0f46254409a827f10ee39cc21048f58f62275401c82c507a61e8c3678a8d04fe1c1cb4e94e9247e3014500867d2dca056419d90ef1a660334aeb8653040e24040c488f4adcb108420f831106720dac58c898cad3b281ca1f8a0aacc326ec60489bf1382542e4e189cf16db14245b64ef38b36167468bc03907a6337e3d68cc38dfe1e8a1f8c9bb198626fc162970905ba345cb309715142e287450789eb09f21b54b728b6b2d3a3bcc1b683c12d32257c4b089630a165bbc43b8903124e23a466f950b0c3e1a0c122912d0b5a0fc48729702ae2b1424b4e8a2b149e52a44118a372e275a64b77569dad3a2daa68bccc3137e5c242ce8d1713815c3e36896dc9a2f5c3c28489cf0f4a272c2388d170d9e1b443d189c90d560f6c2ec9454ae235b1c6344e5d94621134a7b8e5d11a55c3e4e589c32e1b208c4e2570b862a25aab51c33d1b05330e66189ba9cbb2dd472e542f8d465152661c9bf198650bab30c9f914365a8c52a542f858a274470f942f12bd330eb848cc3291a273a661d709137e0b1416e8cc32e165984b8689eb142232b61b68cacae1b0b1478989beae17286c789c50908e22322661c7ad0b3a166c66189bd058a0db4b858a0f007225cc88183bb1e255c2e284836d058a3254439902f12d5330e1628a2913f2260401c836d1e261bfc66156618f72193cb305709937626fc4e0850916da270ab83c00b001a0b6a662c5ad198a46bab82c7732bee287442789eaa387193c39f4f5f8a1e11cc464411b8b9e17342e585c30a12046c7f4895112a62f3449385390c32470a08dc11b0af23d7a08dc36d058a142461389511296232c5e688851e92001c41988650432046c29d4f5f86da0b14b818c3f10e621843ec888517963d7c10c5703987e1fec3ec884b00ca0bb41788313033501b603685730a415ab636a8e8cace71a540cb8ae68ff31b9c3fc515f9fd2457a6edc67f1bb559462d280f2a5970e8c965555985aa5562a73c47b29cd51ae38a946aab331a54b285359862a4d626c9c5db1b2554e63e596ac87b306e41ec4dcb9b9600a2789c3151e2523fe30b88fe88871e3c2214bcf88ea2f3a551c3cd15455136168944ca50f54e429545bb8b764a1a965c023259537061688dc080070b740014b7f8b762dfa885c3cd2215521ea438e4aa733009c9cc5559804a5662a73c5e129cd529628a94a4a8c70b5ca315373801a4dca9cac5cb27294afe00692bea44b0b149124b0d8e0e2c32394c2b30e5151ae30b96729013173c404543d858a5562a02c2d32809102e2058ba0980f1f0c6034e2f8bce38ba853c4e5287912b625690a69023175c408506586ae51aa0deca91187e29a40de87d896db0b142b8906519c50efe1df813b16d95c0627885a89e671aac79956a182765a82b7fc13b0b5506f636c81bd0c3d5bf61e186eb0f3106e635181b8adf700fc10c56f98afe2544b7bd53f1089545ea8b89f6adeb1b5427c879305c2258c4d2896911d2050c2d642e18daa170c8c886930d2a1e4c4af895d11ee0b8457456f382f20b6ab78d6e51de63a8c50056ef8bb21aac30696c1ad82183ab76c5d90d5604f430756eb944228ecb6e8a38add30f045e84ee987821e5c77494468bd310ec2f456e789861b1ab72ca131de628426a0ca0d1a82293ab71c9ed2dba27cab70c98313723cbc4fd4d41946e28745208a2b0f0a3502b6fcdf513795b7633f9190ad4f1ee48e9548d8f72439a26ec74709ba140a873c6b50f053e2e5a590e71f15228e85c948d2d4e27544ff89e912e22814a6583c10286228a85cd0b91419364e3068d9308791cae4e486df0e5626f2b53d6dd13b25a9c4ba56dda17215c42bf894b2db72c3ca5550b993f626e452a89e7145642e44c14c5f8a22317a8b3c1a322cd4d6e9ad8a40adb314242b891b117f54d6e7a881d314561e1450689b9149e15c46718951119622bc4228c391e9217342e787d90fde005427c935aadaf1dac19d8562ad975b2cb6756d58abe5b32b69c1a90666459c108820d055e0742b68c55f066a1dc2b67c5d90d46183430794b51f7d5b3619e8770ad7b1764351860d0c1e52d40d581a32571537ea6f85d92d795b2e2ec86a30c1a183ca5a81a7033e4ae2b64d4b50c195b1e69d96c6a46b34fc3d69234ad8f0a6c7bc56c5908a172c4e456c383462b72b60d4b52d7f55dc88c8678acc30cf43b554df937a15c45a589512cc2232c35194df0c195af62b89661169626f2b30c94b161e59844e856bb92a2252c58796610f0a29242e58844ad4f0d74a6589ed13565a9c5155003a0063eeaa6fc43f29bd5ae606f8110ad6f0444092815cad6b003c3a981790c1d3a563e4855f1d295ace79c931ead63284c4d7899512f25abe28488f9863223e2b56c2b9041e08440ba92dd0366108c12e8daaad570ae4107821102ea074414482870e8a16f421056a787825a9ab54c7c50ed5219e7c88867069959a651f85572cd150bea178844a91b27745018a2113e226bc85c89789a7328a450f8a21291a28aa611cc230e9234e2017ca55005e286aa37d46f14015a9e18a806b1d273a4c98e56a5889a31bab51c5091f3e) (q (ReplayFast.packedGroup 6 0x273c4e185710fda272a5cbc7b10072282c50383d30f461c1ca1f4b6d934626a44d385090b9e26cc5b691c313712db64d189a90b9e269c284859b0b3a1ec494b80390f461c1c89345cf9de63d443278b6c819b271c4dd8b970b96170c3a5874901ea03342e78c5517a22714b4c96ed149252acb62895e97a338243a489bf1d1a4f447348bd113f539a62e5874b0b824f447348a2b144628a47cf81f712b931564d38c55292e5c4c4d845cf8b3616742e78e9b0f4a453cb478d4e9d3727044df89bd138639a64e783711cbb15c43bd8951185b2f34a7b45cf8b9617044d489a713562694a4b89b10072098c2e789b70f4a30b22e7c5cf0e920dc42b8877b12a225544658bcd11d2322c78785392dfe00f482740cd819a3974b458e69137d3a36b828a1a9cd3170c73489c30c92537c4e74e69946a28dc4f7958d143d39764d38c55291a525a066c59b0b3a172cb3e85c1007203344e44b97938e26ec4e080f5137e2e5c667c50927a22f444e84ca5acaa24ca5cbcb97194a1e944e089c313425a3cb868e5c994b2e5c6674ab3963e2cec4478ca51565333e4e78ccf141e57dc50b8fd70769333e4e189cb2af61fb25fbc1431edd2e5e5cb8ccf2d1626e44d48bf70a1242fa667c9cf137a2744abd884e98ab26e44d589b70ae253925cbcb972d1626825cbc59d0b362e5c62a9665246931563d689cf138615c462a86f30f460f6c13e82831f0a19f48c64c55a31627225cbc9ab250a26dc2b896f88e9f45cc62a849681eb2734017c02f0e9e03d44dd4b6b8f762c86355878281eb161c2c2858901ea271c735874b0b82170c2e589bf13a22c845b589cf06ee121432689cb13921b543c8895d16761de433e96c903052dae2e187491d1a2842590c2dd1cde2c8432496cb13912c8600b82dd146a28444bb837729ee234c43a8b97199e264a439c1550abe460207ac74b0b0e161416e80f50f761e1c3c1836b04be35b41d7810d1cd221cc5018a4113e22dac4af8877205e25e42af934890e71eec3a485c30b96046c43985050b7e157c7898e9b0d562c8274dc5c30e923a3667b8a309cd352348e98d4e90e750ac3558a00823728dc3558a4881eb1d2c2c385850b12169407a811b007229044f88a3f04c6530c427926f0f2a15e42bd895d1676221c7c889470ffe21a47a7411b8b4a161c07a87490b82161416e85c30b9621cc08d8b6b090a39a44af864d179a3a34a7b8a1a9d1b2dac4ae8b3b05ba4c7c33e860d296a060c5218cf71429046e07a8a1d149e27ec52a94f70236234c59d91c490e721cc73486492d96546c6d48a149cd3547c5088da98f2a2bd4a7b4873946e36a4524474f805e161c2c48e9b1406284c4ee8a410a120b14734884312ba23cc991874f147e53a49588c09145a28e480b8a3a8e9f1f245018a130a122774162884310e61d3c3f483771d1a39bc4bc806b169a2e5c176844d132a0c446c18a2c9d1b27741bb8a41058a210c4a58e6912ba28ec90e8e8d0ef63aac8558795097a1b6c73d53239f3e27c293bc64f2d993a6e74d89d513ae0b74238953f2645470e36a8791217f5bdc4af4f13858a28744f58a1712e61b548178b350f2d3a6e4df82c51e262702737ce9502aa0cec2af864f00324602667c64f180b0ce4a9c910890cf0abc8e140f5858a27a45068a0b06da213c1e0926f1f3e12f44ae8b3b110e219a017c02f138e0b742e185cb180a03d47358ccf13ae27544ec89e713b6277cabc8e6f0f221b544f08da98c925b2a667c5c3180a03d474d8da9143a285c50d86d5199e56126d4c749180a03d42e18e9b05ba3d444df874b0b8236a43268f9b26b642fc67b8a249f371d247cd50bf85ba5b649ad4f9b94aa33dc5264e9b98120b746d4864916da3d426d4ca3527aa587c1bb8da70ef52db63e383390572375c2d181331b5103d64dd8c051c0e172c2e185c105ba03d47048f5116da5c145088a15143619343558f3319c7446433a4b6d980a0b7407a8f510e92172c2e18b6d0ee6338c32696ef16422922671ca372de228c25b6c74919c64f445b68a2519ee28aa5b6c74916da2f4452a40f5980a172c2e1874b0e9203d4a4696a71a9d03d616e8ce31ea2193c07a96cb2d76291c86a8a2281eb28d451b93d501ea287a671c9d513d227f4b748a0c980b172c2cd859d180a1ec47798d6319c639aea7492b11a9d358e61c8a1499c71ec464b85cb00720f4c3d1870714863d8c3f68a22992f50ac61cd5d7007130162ce859b180a1e942e585c1007259f44e48c2d8d561c1ca2a87a2980b26fc4dd89c1139e270c5b6c74905ba15c42bf888d12a2232c5e68e6b0a7123d63a283f19ac61cfa066d42f19bd00be4e382dd07e25984066802f143a27f45078a170daa1e444ae8b3b24ee286ca7490bf142100be4dd89bf019a5984284802f2562272ca358e8d13a100be284802f16da2894b568a2a805f5a0401740cd8f6216742cd966111ea03344eb89e113b200e41e987a304fe1c1c602833b084204d461694e91046276a616c9df13b22794abc86811ede1dda602c7b107a61e8c383896d185a542c6028158985b277c4f295790d0230b461c40cdacc2166c2ce88f50f620b74671833b1d3600e41e987a3151a09fc210841b026a053c7cd94e9247e43bc59383a71a66130c066932d0ca6081c64b81b29f37283c50d95f71f353a6e28487b1252e) (ReplayFast.packedGroup 6 0x33c4168833307162edc6b193ff22d61a9c24f92749ac703b4168809b1ac60c146de4d6381da372a04dc0750136016a1c5c755019a046c1cb8cf10716003a678c6f704564e9a1c5c4a702360e5c3aa80cd1f4200e41f0838b004a54a21cbc3970eaa3bac066439784ca1d54066811b05a23a8c2e085e50bce0e5c69c87d1001e2dfc0768cf12636273c6a085711ac6462c5b28e071e2d462e07682d10602372e711805a9ac74ddc02e8c8b2b6e231a6a0d20d035e096c2574cf196fe34e4199876d0ac633c42b88d412cce493c5164397873657cc1cb4b7f96fe280a678d66914692d4e24f9168958f2b1c36648d7894e335a1cbcba70d62372a132c755019a0e5c68b83970eaa033408d8aa11dd63a8c2ed85dd11ae33c45618d6305a24ddc183805d06d609945a948d791ae26fa6b1c3351ac6009c8cb84e10951235e75185dd0eaa033408d83971dd62a8456181ab0eaa033416880ed289a0dac182805b01223c3c46988d716762414a6e92570ef53a8e3aa80cd2396046a736c0251cd92d4e4e18b530efa293466c8a469cdb008c3644cf1ad3a280a5a9c77d147d1f8e2ec82d1034651ea1cbc755019a046c1688b531cda19246788ea30fc6177456180ed1ac640fc35c81ab072e04cca828bb69ac70b440768e23289a0c0402d47e3a18a358c0d18adf004a0e6407292a50fc62d926b1d0c51ac63c8a862c02303562b7a791d16900520394a264ea399e239b432485630edd358e35b8d6299e326fc4e88e6d0eaa033408d8cf10d6e192419a916716a6358c2e08ea295672acc4ae4ea39392513c4e34d638c1a13046b14e6d96a61d54066811b15421f447518e6d13a23c8c4f48a07140a263450586811e930a746cb4f239e46270a736c3331cd93c8e70c895d1676273ca7991f09d470cd49fb93b91d46280ca1f8a069d47270c28495090f223a8c2b8895d1476290c2e58ab29d471e442b8895d23264ad25a9c755019a046c16885d916a6192485f86a3112a183c0d18ea32a5245a478bcdbd07c13a8e24f8d6388aa55c2678c335185931562ec86ad093e335a623c64d06664b4a616c2d122d245ac18481ab00fe00a25a9c9bf138e274475189ca95433dbc3bf839b174e2d1435f86c101ca4a945a98dc10fc7089c5b4477f8d562e9a1fbc613008a183a08dc9c1138e270c3aa80cd1ac630b408d89bf07ee27e44d2877f1a2e3bac4fa86d113e51dfe36785090bd627ec37586df1e463c5c4f985d90d4606e485f88950ce619d45ef8039087e234c0898c5521e214e401d88c70c32413c163884287ef1d540668d63185a046c4df87e3139e0fdc2cd859d007212044e543f7934215c42848aa1119630dc7a48aa1179a1b5c36c8cf10702351409d96ff023e238c4768b3b0fd60fdc3bf4aa18dae1b6447289512dfe1dfc38b86990d2e311c2d747e3937e30b455089d10dd21bac4d08571184e1f8c4a8895511962f344748f491e1e5bfc6a24aa18eaa03346b18c2d139e046e367948d1ede046c52795090bb21aac550411b9ede1b3c2f586d10daa51ac08d85d9154319cc33a94b5044a08b45504c2d937e358c3aa80cd185a25444af90c513da462c4fc85710f2227ec77589f31a2e53c28c5cf6f2aa1431686289c2a24f40fc11850c59342358c4df8c2d12be25443aa80cd218a560a876c4f9052a1c82862cf6f21a2273a5b8c47316e130b661689bea17f192407a4d138e3e344c1fd4f6f8f4a4bea6b1cd63138904fe2b9813f0b550fb64af892511ca0fb42d64d639382358c4e34f5b827616b21f6c79907da1c826b1c9c31ac6208c4df4d639ac6272a79ec8f718693c4e51f91ad14a93bae2cd859d1d3700e4586cb0d05b203b48624b0d8e0e08ac58685e5094e19ea6b1c755019a358c746c7b922a139a616c8dbd207e495402d4d639342273c4e089bf1ac6274473489ef27aa309c4a88bcd2c3d39a67348a2113e257e46138951119611348784e699cd2270a735c7950f220eec3678a989cd326f42b88509184e25444a5895511962f347758b0f11d23d24b7e96a10b55358e3aa80cd1a2f12045544c55894e5202269c58709a6271cb468c54999f51445084b7fa8de2832269c9c7137e1614b468587065e1f242c48ccf143a286c508803909a60ac437b8b7f08462b84a5e84c6999f1614b4685892cfa14244e789c500720ac4a7b844d11a6569c8ce8b75004a140436795271987371ca294be997d226ea653c64d20712fa64e38be9138131feaae89ee98ab272cb3b89d097d326fc2c38cce97bf15c458f8b3b17be43c25e8c7b50b362aa494b8cc2956b06a48b38a618422083413d81d08fdb19fc3688aad121e479479e874e8b9f1e9c9878c7e819b03344e640f58bb22ad2066c9c7019a03d43f68e6b139e03d406687ed0b9e2f447048e6b1c0e172c3a485c12abe315450e8a172bee285436a8cd10cfa43b40c18be914c219d424f91191eb5173e07a80cd0fda173c2e585c3138a1924b5e89c8992f1924b5e4bd18b9639ac2cd859d0f62325c5e8929716da291a5e8c59b0b3a345c3d88d63138615c44e58c392569173e3f68e6b135e268c4d489a71356173c4db93f313652db692980388fdb271c5b6968d139e27043f68bd1137e142462acc5519ee272a62ad3f5149d2f46b4689cf244e26fc4e18b978ae2329a3f6d68d0b3616747798b971382))) (q (q (ReplayFast.packedGroup 6 0xb82132c9bf138e272c36a8f2f1c3a257c4b08963115e249c4748265135a113427c8edd092609147a4cf790b59099636a826513893cbe36a89a313b609962e182649e2f10ec2b64f13a98625e44d78f2f13b90e7e08d839f1d473a8c9dc4ed993da28945148a23206a26aa751d58f2bc625821cfc11b073e335a747ca232b823abc2d64e5793de287c5188a2f12ee050c27c8b8699af335c4df48299cae20a45064e57ab1e257c4818e57140628045c98a069caf54246a78e570c3a5baa72bc61d145938569618a069b97288c521897b10b2265a6d4ca1f146228bc4c98c931ac7256486b435b86b631ca69bc9a1139226f44e58fff130d335e6a78cd71391339e3c584cb25fd335e4e289c713865c3c4e54c7593ea5b8c4f74c57ad3626ca550c9c5139219fc4e548299a9e290451b8a2b149e5c3c524439f873e20a44df439f873e17742ed87511542046c0208557001e03b48cb85950a8a12a402d8025011d2e1e2d68b871b2120a61cf8aa10236010462b8829272d315e2ed85dd001e02749cb482981222744ac7895f105226844de89c321f225aa59ac9a11392271c4b58d91166a32ca1cfc39f02361d4c16c82d7001e0b045dbc67d13a227244de89cb158f3d244c342c185821e2c46bc49b25fd0e7e020875305b22a8432688d70aae022c54e859902ba2b1c5a2839f22b52b1e306878b08aa4bfa46bc64d0ea60b6416b8de50ed2003c19e808b0b320574051854b086218345a2878122b5046e4df809b0082046c3b98d390ae2235c2f285e7001e27442ca859918ae00e41b5909491af026c08d877300822b1ca7d809b02361dcc69c88d70cfa2eda563d5dd01da16545634c5799a62fea5e7c27f041d2e5e12f83b8958f166401c822b28aa12bc559c25f158d2a7ea05894a8c331324231411b8082273c08d8751150a03b430c85952ba60d9a3f6ca9f0f0518666e592fe8237046c3a94265889a13e48c886930d2a0fb447b88cb115e2ba4249818f002a474462b411b85ae0b6400784a70442411453a409b977a0b6416b800f094e176466b811b0ad9011e22a860c808327044e389bf1386026c023804118122e5c4e7409b80821d54066809b1bce0e3c19782650f620f44879910b083607fc9984265813601041978755019a0b441c7830900ba011cb46826516fe34e45168a3b147e57e43488c8b172a47c2132c0470082026cb468b7f1a720cbc3aa80cd05a20e3c184805d05ba0f941a482650ae2322c46388cb161e254430c87770d3625442b8877b0eee34ac9734619946e59fc3c842658082026cb4689ce8137011c0208755019a099404d89bf138e1ec41e887a30d9e353c8ce41b98f62375204dc04704ca353c30c945f1a722dfc04d9263037215c43bb8951129623dc5879635137228dc17285f48c3301043aa80cd072f1ef46ea42658eaa0334775804700824ac404d81db93a255844e3409b9e26011e020809b244e011a0dcc5711916231c4658b0f12a21ddcb1a93c082df0f3c1e68039094a15b204dc755019a011c68b8041008e53a404d89bf1386271c4e785710f8e19244e489d10dbe1e444af88cb1db21daa04dc6490bb206e435196cf0f8e192415c8eb90e8d011e4df89c713860104a748047139e27248ca89ca808f1d540668eeb137e271c4e889c300821d540668da90776011cae5811b17b9011e02085d9013636a41dd8755019a315498194e105860b640b7867d008e003a0b7c57124c647b430c8cd08237039482b409b808253a44e74047894e38243394041938226fc0ed8755019a345c0b782650236076cb45809b0eaa03341688349138e273c2848d4f1386011c19a89c50ae20e5c931877712a2252c47b88cb161e43c472b8c8b088e0104afa899f130601a446f43978d0e27220b7c2650236076c04d82cf02de280c5008a0d2cae1e444af890317210b3e3d68d6082df271c08d81db2d16026c19982650eaa033416883491386011e6a78397008e273c2b8877712a223dc4658c8b00ba339c1854047872e011c51186871451011e1cb8d4f05ba4a5428489f914aa291ca428bcf0f223a3c345868912be25744b18bcd121623a47878539225a011c23987fb187e0b3c230816f09610e5e2848d4f143e28dc51a96590ae22acc3c841db937e272c04d82650eaa033408d839718ea517c4e389c51386273c28486f513921b446758d3703b6254c4aa844709e21fb447496ff13793496a0b8a4c8efb287c3be8a348bd30d642b685e90ea531d61cd87a50f0d0e5e04d826519522744132839702361d54066839b013627140048d4f05a22e9c33e83df288a06240bb8d8d077631d470a4397813609941cb8ca8976f15c43bb95b712951bd62b889ce872f026c1328755019a046c168839b1d4632ac37a8396908f27a45008a07141a28146ed898c8deb026c1328755019a046c1cd8d4f05a24ffc0c48ba70cfa381c42394a91b1a54241dd879916ae257c4798bcd0bea587a1cbc39701ca51140d7825d174d0e5e168944d06ce009c011920d2799026e3aa80cd02360e5c1c58d1701350e2e16885e7045a33c49d386f5007203ac1b3929922d1026e7038755019a046c168809b254e2edc0998d25232d026e08d839704ca1d5406682d119e2358c1c580ed176e350404d8f17231604cc5b24f17a2d6372e24f91969ac71d54066811b072e) (ReplayFast.packedGroup 6 0xa414080e506c902c6020804f0e5616642ca8397137e19b405880d88e570ce43e38d8481b334e401c83cd0456577400785e5094e2a1c33d867d0d9e03645208a3f2bf2334206cc0d90ae233445278a370b865a4a06cca35149a170c8c840b1808219b402783391bca1934058855718aa005c9818a61034e00a40728841079a08ac1b2404f81b2013c0208c812d16245463d8649192e09943958a2113e229044ca897913ba3a7c51f472b937e26ec4e789d127b21caa63dc01913a232942ab833518f5335e9c58a3e98f7387c4b188e912ba2cec4af88cb139e270c4df8571298a31ec226813526f2149a652c9bf1c3e258c474895d167626f44e789c3186f15c4a3c814318f524560278c812d16010406c85990b2a193c6578333002e2ad44e88e1f186e24544ae4c37937e005c55a8e1f12be23dc7028a61031232944e18e1f12c623a44ae8b3b186d329651f8f3f1469320602080d90b2a013c65287b919021e1c3c18d6d16e604242b68d150951329665294d1195f193c09f4ca5a17259e44e18e1f12ba2cec7b4857e99035a9c0274b5397a632ea540c2d10cda003c076859925a200e402d830114cb32bc1b343fd958653ea1eec5e5094e210437b90c881b327440278e8d07ba03641fe44a18e8e1cf413f82ba87fb273cac7896311d226f44e189bf0ae216ac0a1896a87bb01041fe82d1009e3a341ee866d1bfe16542cc89cf137e271c4e189c5001e00e48c692ed045619f42578b530ced036602080d907fa013c7468557066a1dbc32484a10e5b273c4df89c5089a1cb45108a392592299464044a185a219b46ff8ca487fb27444de89bf1386013c74683fd139e15c4ac7895d16760b8221ccac30c190ff606c804f087226fc02083dd0942270c1fe89bd1bea2a021feca0b13020ff44db8a35133a2f1e3a688f88873013c250804107ba03644e785950b32270c21c8311150226fa21cc5570cda1dbc3b680390e6208ac44a8a870872003c04e854a950315c45e389f1131627bc4d2819515012f1e2b889c5130e2684170844d032a0e048a6895089431ee43f640d993a2013c3278e8d01b2010425082d1066604fc5e3861b1ace06940ce8f23004a0224184836b139e32ecadf894a99771dec3bc8f630d0e4f525e3c01705a238146ff8bc6986f15c48f885a90cfa13ac9948038978f003caee85950b322e1401c88a3855e083a250c4a1009d1cb64e289c31c764632250c9bf0082193c09f8e8d1386273c2b884a1137919b616b8fb4894325ac4d0969f184d0e7e5e38c6481b327444e38041009e193c09f948d002e5b4c06c895f12ba258c4748b3b073e270a06cc04f00820f7406c89c287bb1764351889510810e7e1ee839f13d215c44fc439f91960e7a1eec5ab137a050c4b48c2713010366027948d01b2232c4de839f939e26fc4b58c3713410366027948d01b10b864e78c27134103664a888e51b2248f2058cd830c9e04fc00b85d9217e1a8c5de94b5112a0b5c33981d10e5a083a027c9d113960e7c058804f1c3e25943f580d905c10eae27c89c285c328844f894c3132a3f744bc40d9809e0e7c0588e1f12c2249c4b188e90daa270c4de84f90b5a435c0a18966809f2744058839f0082013c32980d904cb0cd47e740d99c3e257c47b89bf275e11347a89695293e2c12027c39f0162387c4b0892700323884020855707ba16641328bd9066a1f443b782971c065a5c4e5870d2a12270c27c871d0e4219f4147878b2ae60eb41d584cb02b6128406c804f01ad09961cf80b129a104fe19e8fce81630e7c02080b104ca005c336813f016201041cf8265002e19b46548b7f1a721f445fd895f12ba23dc4658903167627141708e0506661db43b5854311462e1e6ac8a3e914711342e18ae929220624489800f05aa0c1c1858b5d021e017401485272b3e3f34a9e466d8fa219344148d8321720c444e78bfb1146257c4ae85d910ee2cec2bf89a12af22bb40b893b284cb1f440e980a90aae5a8c5ec8d3904ca04fe4f38a41149e295468f8a3681630e7c058813f1386335c1cf80b10cda04fc00b8e211e5e38148a783330ec229840c48b87148228344fd8a4f130628dc2e1814309f22ba49ed85ac970f27144e38b871e3e23ca5c3c5c315ce17dc33e843f2d2104fe00b8edd105204fc4e148298c9a0ccc55a413f83a604fa336c0b100820e7c2cc866d170e20a4232854b0146307465d4b8783a6379419989c3027f272c4e889bf1c32258c4748961124e5424789896b027e344427c86831f924c545c3824504ce050c6d04d119d1e27ca336c9c3073e3b740588e21008216647978b1b13a2271c4e589bd138a26ec1e08d1108ca152c7148c1d0ada1d4c3368e1c9e5f27444df82e1a486272c1708f139e2627c2170cf2f05c2274a797c9bb07825bd276ec64d2ddd02c61cf8e210082155c19e8fcf20ee37940588cd69ae7287c5129017144502c6054877303a635cc70280b1148228345158a4f146e170c76e88e511ee22bca488cff08ca152c48995e69dbb13e42d681351c3a29d43c0807f28c1387602296908163270c4de89c7137e196c79789e1146238742e1844d12be258c47b88e915d217cc76e912d01613cbe4dd8e1d0782257c47b89c50b863444232854b013a003ca4889129ae727444e1826584ca274c4f489f113ea27bc170c9a51ae6)) (q (ReplayFast.packedGroup 6 0x120c02087c50e8a1cf413c8e7306c20dac1d089bf138a11344e08c6f237106d66d2809b00824bd435c81b50d9e1bdcb2941b59b4a2fcc04d804125ea1ae43e28b97077609f41438283139e2744789879512be257447b8b3b036a219c9a241b5806e120c33e877906d6503425781b5284a26fa0dad4bd08c606d2789c0411dbb1f143a285b10ed13a8e1b58e9d8f2a2f4c3bc4b979b4a00dc2418bf30136010497a86b90f8a2e5c2d88e9d0ed12e5e6d2803709062fcc04d804125ea1ae43e28b971d3b38744e789d1137e563c722895e9c3b08aca5e8e7326423f540768e1c972f1d1439e8279055639cc82986cb172e130c2648361095e1d4416b94289ce71a9c6e3846301ca4e7c70e486789d6219a722c8f712065094a1141b5806600dc48986a9001e06d42f394629c3b2a6470dc913001d378e12e93cc9b4b0ecc0204d7b9436282c51a89b7133a5abc4c04bf3813601043e2864f2daa005c2c2858900720abc5f983330ee2083c2d882890e892fce04d80410f8a193cb6a85850b1200e415780170d722fcc15785890b0a193c97a87c50ed216c43a28747151a325c10582d71acf09740d94bf38776431c3a284eb17e5325e0198037050a2a341b4836104160394a044bf393a2219e4e089bf138e271498e8471089a496235cc04101361f1432485850b12219c64b80391ace2fcc863827d05062e6439f86b925492fce6bd80e5020e1b149cc80290a022fcc5cc4d7b85a22d941b4916904f22e62652c27d0e89325e0208ca501352cd60068ebc90cf026c02085890b0a1f1432496d5002e20a401c8d7b055e2e6464b80e513a2369486393a510ce083c105867d0622062459a856d092a378a6d2c09b00821f1432496d5002e20a42c48585007235ec1578b99192e03946d24de3937e1d2c4e089c7139253dc36f86631216234a6d2c7c52daa274401c82af0ed21dac2d883110e8a0a14546836904160b0c0c48b35966a26fa6bdc6a30bb222526b3c6490f8a0cfc3b54ca58c921f142af8768992f0abc32486c50052219c0d38a8d04150e8650d8a0b147e291ca4285091d39026e020809b005e2fa44d083a109a51c364ed89dd13ce278463689e4874301040178be913420cbc3e485890b0a53a468f8017249220a44df8d67295254241d989cf07421c34147967b0776325c3cd470da9521c3450b8a150d02365a386d4a92a121424830902312be25845e689272bca32921d0c9bf2952542438681cd06d60e841198d7b051e0a341dd879b12be25745e68b3b138214246528dad20c135eea548d7b1426285c50a868120e535eea5495090a1241848118d7b12be1a046c2cbcd1949359e2ec8d671b0a369413e94550846054c82b4da58bb2107420d815304fe09e482b86749b0b0f8c3898de30835359e2ec8ae10742127c35692b89ab30ce4aad4d1f9d2a0cec0aa855f2302193400c4873867621ca68ac4a729fd333e3e4833b2415026e66794a90136271469189bf19a323dc4e490171395333e04d80410c3632a63dd87ec994b2814a7b8a388137026c4df94a92c6a325e4af8bcd19032704284959c98ff005c1084a978e5a2a5c3064c7b999e284a62ac97912fa31b44bb4b8798fe27c2466d0eb07e91cb6308825d0c19186e4e891ad138d17a619e8de4808301042cb80b18bd2013c30d8c090e5a013c30d872b0162489ca68461b8bd201040588599009e186c65487bd247e1e1c1d396e71ce5186e2f4804f29d23a8a2f4c04f2562010405885990b2a17a430d87c70e563694466832f1c0a2bcc696854300722e1c3a882d5001e129c489957709924c825c3cdff12661bdc158800f00f2371c71b8f850506108230dc04f256217a45bf8d39139e15c430d8b870eee46b45a9ca4f0d2228da551c9af137226dc94589ac8c37252c4aa8b0f11d22fec2d484f9149d17a6058804f0bd21cac64b86492d9d17a62ec8753009e4ac405885e90c360cbc70282d515460a5cb3790570c0e0e8ca9b830e9547010402780b1256217643a985e90c360b54702832f0b2a1dbc2a1800f094e244c0c184550c162b84a0f461ba7c2535ca5796852b9e2fec2b8906c8bd3013c95882c30bb202c402083391bca19342ab801710522104156820f04220a0414481890cea19f44e785e90c360ddc4d389ab13723d14a39461b93ba279c4f095790daa33422f4c77912a2252c43b8b0f17f628344c189b906ab01ac1784227804a008c3664181851219ea08dc40d14c90366b2b8a028163010402780b101b2046c75187c71b4a166462a861b014616544e78181039a21041e682b1044e0a3447a83cd0bd20d541af841b0ada1d9c8c3854a8bd3186c3a985e91c8a1d9c5514227879a1b3c1428b5306d654541b2418185ae00e43a983cd0562089c0c0828d06c21b3c1b58b539c362d4c3c84c558082013c05880d902363a8c3e38da50b3216549f58649244e1dac3b4854507ba003c42085db079a0ac475e8eb90e8a115414288b91b0e4baa1eec2d901da00e402d8a65021e468a08dc04f0082046c1c9c3dd07262456336800e872716642ca8f412bb903661cb804e8163013c1cb80d91b161cac0588ca881b301040278397067216542cc872b016232a46f2864d27d6155c2a28543002e29840d380d9001e0b64076803914ca016c1c9808e81b321041e688411b260ab422a820f2606) (ReplayFast.packedGroup 6 0x16142d8863f09a600e22d8c58515b6348c2c28ffd2c3906c61608397005e506c01791cb1c1a18fc361804528be191c16081b128e235942d88a9d001e03b44398595007229941b58dab9976252c9f18b0f0f223c6c2268d1e90e7168c70385b9839654d22d8c00b14da00e473493510b4506c60178e0d0c8e18fc8e581b10d860b042c1858500720f34a3385b1001e11fc5d481b48b630b04017858500720f343e485832396383431f86c3008a517c32380191cd210dc2b680e50052132c2d885b90ea641943b68873083e0c4479f828f0e66365c3c28daa9cd30f345d4843d0ad6126c9754e0d805e506c01783a115b600e47da81b51faa2fcc160800f20c210dc3e48e0d083e16d43b44e0d9c1a15b2160c02f0582190c74683a11cd20b5c60c80390b1203ac0998dbd06d22f74667836b02ee1b3c4e8879112ba2cec4e78cbb0ef219f477e4edd938250c429c4e69805e0b048e58e8d1dba03ac734800f1ef200bc1608edd1d1a190c8e585890c661b3c4e88f230f213b7632183a115b63b7400780391ed33ed40da4edd8c860e84005803920c21bf47ea8edc874313942748632858300bca0d802f0742588c7b482c1006603ac0078b610e2243247bc90b2a1930e847b482c1005e588c0078fcd9ef2369267fccff14093d0650b942d0a710b0601796230ea63d0400780392192168c9a894e717520b041b28fcd25fd0b0601796230ad60b0421e910b89924e42864c7bb0f0e4bfc8328fcd893615b27a0c00f20c22fcc3dd84370f0e41942b643a1805e506c01791cb1ed20e8431f8f4109a6432401c4ab388f653fa269d1070e0a08ac33d856b094e2acc2694f41805e0e8431f8647239626844e78fcd28725034a2f8a6f13d227ec7a08e18a1f3273c7e68778a0c3168c9a88bf287430e847b4802f20c243e42d18bf315b657749a850f9a0c2472c864c0eb1cd2431e0079095894e3e82734c131026639a2836c5a326722fca830c3a11ed200bc6d290610066381c7da8adb036a4d42830cf69007203ac0998f7920472a7480ed12706d13de621b8fa0874300bc8e58f690b122fcc56d961d1ffa3ed47bc81b5001e10c4306867d07413ff6382822b0cf606d49e34fd584fe09ec31a4fcf8b6216dc3b44fcd92a2252c47b8b0f1c3228345278a491f93405c51b4fb585020a1431a4f79a8be472c1d0c9cf13a20e8470c4f69805e00dca9a84e509d218cc32392149e7f3cfc4d94f41889a493279fca07285a28c44be88f91331347e68f8a06908b23dc2fc82e51089089611286a90ce9329616b800d001200cc1e7871119493c6e78d8a369e733ce44e24f378d2227126efc0251bbd2b5e2528ad6930b1714369898495af1c0c56b4f2f88f210f2791c95d167626f44e7957b05c12b6e5f98b8515b618d2789c28b0e2139ceb078d36930b198c4c287928efb1df45084cff9446290c67f8a2e9b47368ca384a6d88f229b2737cabd005d39163de8b429b4735946d1945f06d60e3c65d894b27c62c3c2268a071926281270eca05144628548f68a469bc72a7455e4dab941a26e44cf898311f228da6d2c6370c660a243884d858c8e071c31b4d23ab662a6268fc6d3140933c679b8a2a999f18d40e4817d2c51329631d947f02fa589a63ac9f31bea1cca62ac6d32db930164f789f30b8a31d25f9c637151a18ca26fc4e309be18ca273c63509ce18da04dc09b25f21832017c0410b0e00ba5f4c7c50c9e5b52017c0410b0600ba5d2cc5513012e5e8638ca507c124362e5866490cf126c26545bd9d3a2742269d01d14c90e864ae8b3b074112be1c18f76874326f453789a0873f003c0dac2d91749026e3088ebd11d612ba017c041013606d40178be91342489c26941b58082026c0da839f05a2379c1c7832f061216f44338017020e0d9c906864f0741219e74a8ccf0c9e00622dec7c5065e16f41e7838f1bce347c0d181ab020e51342b694b5217d16f61c78a73083a0554083439f836a01041cf83cd07650e7e04d804125ea06d46d280331cde243435c8d7b137e0e7c36786f71a9e2714b58942511e62bac5e089c0873f026c0da8da5121a010435c8037006639bc97a89bf1af6120c15887c50b7a38745cb867d13a22fcc20d83110e6630141cf8867036e084c1464c05a8221b7cb584bf38cfa0dac602439f97e62714b58839f284930164e88e4520852fce51c8a1524ce28ba5cbc2b128a614045bdc5b9117116f615887c5098e1d1445c85bd0ed1243615880410f8a19245cc88b902a61b146d5876890cf353c722890d1c761992399cffd145d1ae63e2864f180a5b5400b44af85ae0d821d0c7c506725aac88441b58136010497a86b91b4a06d416883a10dee0a141458d4f06c20dac5cb43a18082026c3e286b917e606d46d292f507420eec13e8283095e219c5bd85010e6645a49529505031227446a789c5137e2ba45ab88f296f7026c02092f51b4a06d435c8bf30f8a0e84141827d095e219c9a2867d13a227144df844d16f6348a433ccf1071652f42f291692b7512be263873f22d24a9425780231bc50e8601b84830082219c1b583a11c3a353c5cbcb971b0a283451b96a5149136164e289bf089a2704ac78c6f1b0a257a5cbca1b141628fc52a948523390e86020886722d2140416887c52da20e82433c2d116ca0d8407280ed241a51121d0c9d1006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d45428c398ea62a9e02980590feb1fd42994a859dda165c6558017150a19346c1820b105226ec4e783110c0614cc02e88ff29e6489247fc8ff135d2a162e081591dda165c0dcc9bb139e272c4e4868108560dc46fa81b8885727c44f68cd913d506e64e48681037225e44ca8a2113e20a740a18d12837327244e1842b124a35aa0acc59b0f6205648a092d682b3166c5428aa70ea206e42c38ef30b3a483c3d8803907a6575c3d192f11956165c367827f036a029400589cf137630e459889cb02b2016c6c3841f199e0dac51c8a210d0213e46bc4ccf939623fc1bb94f3075635e20acd44b222e05642b6841f274212a261cc297199e34da542c59b150a2a9c0dc85871de6167490787b100720f4c69287a30b2e1b3c669800f0bba194c61c4cd3954e1ec4907859d1de62a1401c83d30b2e1e8c13f86cf0b0e34940dc85db19a630e65988d0c83731ec40dc8eee950b2a14553c59d154e1ec42ce8c391a461d4c16b8eed02f20b4c0048ef3241e0f4c2c387a31a4a165c367827f1a8234dc686860f0c2239b4ac3932c9a83445c0434c398ea630e402c905d0f62167461c875300b2348c16c8eed00a633f4779920f00720f4c2cb85870f4634943678d371a1a4e2475e4d378a660a5c697c6c30089348eaeb8aa69873166c2ce87b1187216749078d23067243dc01c8d2586721ec41e98d59055a10840868e369a471d4c779859d241e1ec401c83d3001e161c3d185970d9e09fc6698b3105b606e468684571d7934364e789cb138a517c6868991132a265c66c898e9a1b343447f8d891971343651c8a21135e33fe27c8cf91fca1c72669c653052e14cc667c52b222e1d9c9ae4ca58e0a452262bc47f17e5116e56e8ebd035a009c22d4c558f761da255fc4df086e2fca559c02f221601123bec9d5283a276c4ef844d2745134e33e860d28bd06c6382867a8237023c2ce808f2736046c047802f0f620f449838aa68237023c017811b0b2e166c0d886470c7e2dec559800b05b203b401c8d4114ca0f5c586930706d606d43d287630ea6084c1cf945f0616170402e80751a4a2afca2f877d1706134c5cbcdcb13e52e0e4fc899d208228a25bdc00d007211fc3858e309567023c2cb80a7005e06c432380190c7e166c08d803907ae2c3400793070bc21e943b08763239650dc4e58d7b18ea2acc55fc9ff13d22634500885912e12ace559940d202e2ab44a992c91db12ace6d6895111ee405c4e245b19fca34ea0d8c08f0b36165c01783dd0362002c01c870b07ae15160da828108fe18e2269cc5112a6243c758866687bb178c16b8039157e1c2c66741b18236023c2cb80a70b3600bc01c870b07ae003c6fd87a30bc210dc31a91cb038e00642b681b101ca3674068905b0eca033a068c0e51b3a056c06841b18ac634ba08dc587011f00bc0d885e10bc6177c04780eb02662b5a047c02f011e190c0d8811b09a61f1c579876b0ed20cec6b785630b2a15141ee44d38236023c746802f0c8606c42ef85e30bc21d446b780ed16f600dc37e8e0714ca0e7c2698639170a16c2269c5490a86016c180876e873f377c880411b805e023c32187c50236134c1d9411b805e023c3218fcf0f8a16145cb811b007206d413c8c0c823700bc6b781b0811f2acc047802f0362175c2ef85e30ea2046c3238b830b2a35bc07680391a8229946f3839706d6517ca388dab1ac9046e047802f0362177c2f185e10ea22e0c2ca839f001e150c99c80ed0ed2046c3b74b83956600bc0d885e30bc2381c9f6409d92ea31544bd408f805e023c0d88ab31ade03b42ef85e30ea22dec7038a6506d600bc0d885d71ade189c32385df17060e6c97f9197158a1d842a5809d13a2315c69b8e851ce6372a62bc9ef1e3636a2559c585005e06c43a88d6f01da00e4532802f0362175c2ef836b15662e0ea2f90f895671eec97f8847958a465a047c02f0362175c2ef85e30bc21d442e08ab317061194272800f0072168c07685490a86299402d876f06d60c04087808f232e0cf424a8ca5042606d41dd884718ae293c4fd89b91492267c51b867f20dd315e70c895f18ae3d0c6698f1a98af38644af88af19fe25744858c050cc636a46698c56994b32947a18cf11e36334c492895f1c32293c4fd8a491a1a267a669c8f7115e53bc67f4ca59c2a32945158a4f14925b7451b4ca59c32257c4ae88af121619a467f4b83805e06c42ef85e30bc21d441cf8037001e03b45bdc3e120392ace01781b10bbe178c2f085830b0a11fc1cfc39f170a3c4c31c439f873e00e431c800f0b630a040da439f8f520a141cf41b1805e0b040d885b10b1216645594ad78066408a559c7c70c865b5c5c145b1805e06c432183a10b6221ce60c80388b630b0401781b10c861f1c1d08bf30b62168c23d8adb20da3da400745b187425874269c6fd056230342638b7a836306c4160813301d6134c5ee85b1001e0b64895849f1f4116e666987908b63134c2538fa10361134e0d88599058200bc2698035001a11fc65244d3805e0b040d88133072e049c2c4803309a6191c31f8da321063664126823089a706c40178033026603ac80e8a9d006a3f320d8c2c103624ac401785b110e618fc26985b915ae00e22dcc02f058206c495885b110e618fc2698039256218fc26986470b7121ce1d08bf31566168a2d8c02f2562) (q (ReplayFast.packedGroup 6 0x20a659d8828958310ac295859d0b3605743b287af9d6e2f8a215c15d0f5e10ac2eb863f08ae1d4c9c48059001e05fc273948b0c6d10ae3d7815d118243dc0ac8fd9179e15742948fa11582166ca45842b0ed63bb4697442b91822db45bd87a50ec2272c5f98b830ea224cc21589bc95831ebc0ae88c1179e166ca458ac0979f1db43b787a51a5d2b060ae941b1fb2465c554870b07ae003c56087611bf51ebe0ae88c1179e1ebc2eb863f0e5a18343b587a50a661b242618b66998b10dc6fd47af82ba23043d74c9788fe18ca633c5e108fd23063d68e748f5f14ac0ae87af0b3616745b68b7b179e43dc63388c1126a384c554800f02ba17843858c970ec24c1c143863b195710dc2b64c978bc22afc2b64b83970628d2633c159192e3bb46334c9782b21e94633c53300ba26f44e5945f1bea27145c18dcb18ce4c7c81a89a298b3003c2f08752979f0574a0d8bcf0bae18fc8e5876b1d7a1e749b1859b0b3a071c01c4bcf8f5e14ac0ae859b0b3a2db4a0d8bcf239624d496c4bcf9c4616742cd815d02b22f3c16c80ed0072016c532870b07ae01ec3d1903f21992f3e0ae941b0b3a2aa41eb9307001e1d842f08abf172f3eb42994b6d8c8e42ec3b5879d0072071c95589678c72178485348b7926a35ba3d7c55d0a5506e62e288b682bb06e43d289cf0b2e05721d8c55d0bd105760dc815d0f5e1eb477583b1138d20a627c88e30b59206e61f818f18bd0ec64e183b1138110ae4e189a1138a261c27c8691206e48b2201c00b001a0b6c6ff43d980722a345e7415d83721eb43d287af02b2165c0ae89cf137a270c4dd83710aba271c4e589c109f211c41d883d90bb217a43a982c322fe14ac29789a1087e0174b0143d9925e582a1d8c9cb29e633644e4415d82b226f40dc87a5139e06e43d789c3137606e43d787ad139605643d2859b0b3a1e741ec842b0bb21d4c6f8815d080619f4aaa8673093e15ac2ce859b0072533c007956d0762014ca69442b937a10ac4e747a190362372215c9cb1e72270c4dd840392d6050c27c8cc487b306e43d289cf03721ebc3d6859702b21e941ec94f3199d0f661ec8403002e20a21ecd45f139e10ac4dd93bf235d06e61ec8eeb03710f660dc859b0b3a2db42c38159172e23fc2ce815d1dda259c1d8801703721e841ed83d9050609f42ec87530cea19ec66990570ad6014c08843d99dda273c0ac89bd03721e840ac859d07b62e5c72c8b85050609f400b8c5907b2325c79c801712ce54fc5cb81b919561dac103818903660974ab680450b8214cc02e89c50bea23f443e89a12e160bba655c01712ce2e5c0dc83110ece082c0d9825d004e2a1c22e853300ba319c4b44c97925e19dc564852a98cf54fc4a88877233e268262cc5e72aaa1d4c564932702f2448c2954b9783723bac0dc95a302b2259c1ec81b90f422e5a61cc55d067d2e5e61c855d172e1da261cceed1342273c19f876b0ca60a5c2998c6700ba19f44de8df5244a26ea4b3c5970372568c0ac8e590372381424189670bb22474a674967837238140ac859d0f420f6c141896716bb3f64564867692cf244c21dc661001d0f660dc859b0de616742c383d90c9e4d5c47a43d99a2e06e42c3859d07b21bcc3d183bb0b3624440ac843b050609f47c2867d1b8e2b24460852b0aba26f44e789c7138a259c4b4d1af1375259e4a88b5d11ee259c65c896895933f64300867a8373166c0dc48ff8aba41da215c9f5085627ca0dcc1b925ad10ee3d1859d07b506e62c381b91ab623fc0ac8587037224446ad86ff19be09f447a864f0c92273c1dd803308761d4c4de8ac90cfa414c69087f500a6021c4b58b5d22f21de25aecdf512ae1fac4dd8f8313852b2647a8743008a140c29984bf16cd10ee488864919560a14564852b0a662d9c3b3843b001e12a45ae8df8959332ac2998b67010e10ecafe42858c0201120dcc033050a1e8c2cb83d7170a06e447fc55d250d06e613e83d7077606e43a988ff02b23bb46868403992e31620dcc3bb07ae09f447f8eed1586517c2e08159080627140dc89cb15922724368842b12f221644ca48ff9dda056461c85c11956273c4dd88ff0372325e4e589c90da2271a47fc0170c9a360c414820b062223fca65818915da21e443a8877124e241444d895118963b646f08e24850b325c1424d13a09614aa64bc55d0ed241dc5cbc653150b0a5c2954285972e00cc367828b151a09fc1428a850b2e120c00b8753058631bc2cb8159139e325c68682d105ae23fc0078d130d86271469180450a5610f43b3856b040e4b741b24d2398de517c6a780170ed6082c18881890366008c0438533087e17e447988fd15d621f4625838105d5344e32684570e5a364a686cc6f002e334ca2f86c3199e0ccc6468207008a0bfc2994cd38c9a20a499382da992f316416882d71a1a003c74184570ad614cc894836498b3273c4dd81b913962724340842b0b96434c4ca4b9780661b3c1458a8d04fe0a145428c6f15861b0c0ac85970ea22e5c00b850708060d841b4856b192e323462c9168992f09fc1458c972252011429944039586005ca2f87510066333c199820702f6003c2018f16999f26ec4e78159277e4c7a5cbc507172d31beb268787209658c25cbc7510b8206e44e78ac306c20da43618d0d138a0dac8b4856b099610fc6378b96950b) (ReplayFast.packedGroup 6 0x2e1414091050e6219d2445c5df0362380414191048723166c2ce81730bbe2aa40d68159072214b68088bf287230e4423f43ab8bae137c6a5860d1cda2a5a13dcb3b2a1a273a0b9c17304f618f410a427b82e616742cd86f9075600e439d81590b0e0adc3fa8b7b035a03bc23f863904f6334c22e9121098a1d02077c0190016178455f8dfb16ce15b4218852d01de0154a3483410ace0414067473b8f6a45021d5caa907561cec89080448e77166c2ce8b7b0756003c0ac8587035a222c94343ab82b2161c0b982b70c8a16740d6800b0e7651a41d58bd12a451cee022938920a603ba1d5c1590b0e05cc3ab893b1676178400586450df2166c2ce8b7b035a51a41d591410f4637f4143863b086e2d9c2b6852d01de159c08293248757178432282b70df216743da873b0f3e0eac31d8281139e4d8498f89d313b6262490289a28757002c21b862f0ada0a340778023046505ce1d5821502e51fd638581c70c6a1ebe6338638842b166c2ce8b7b0bae2e0c56c4173875605642c3859b0b3a2dec0d68d170b82178423f8aa90e16003c0b98639170a071c3d187d50f5e10fcb03852f0ace0854a2089cc842b0cb449a417382b2161c0d692870ace1dcc2cd8d170bc211fc2e083ab0b3a2dec28a870b001e450c31c803b00ee06dc0e385330fea006402a843f08ba038c255905b019e0c444e6912f0ebe24ec4a0893912862dd45e588e92796270c4e588b1124e32c427c849308d23edc2d6858111b2237469787d900420b2c10a824902e534be39196c728b631344f94d17875616742cd81ad12ce2fcc55f84312c952cfeaa989d8954f393449d8943167623a4a368fa88757166c2ce83ab0071235e33f8dae8757166c2ce8b7b0b0e06b40ac83ab0bc20a14943800f111746842994871a9822942312cb3b110e0ec4537887113a50ec64f2944713f10eae2cd859d16f6161c0d68159250e1d4c1d595650cb20ec4553800e8763002c22b946905b50eae8538391886210dcb2541ad9dd606b21afc5e114da00e20d6c59d0b362dec2c383b1035a0d7c55492f702b2356c00787b50e620b640769197008a299425494691bbd0d7e0d692f70b0e0ec4322863d0df205644458aa9167e1ed439d8731008a51a42f087530a660b0c02e82a90ad610dc31d82811a2e0d94690836b1c961d5c4e485d5127626dc95089ac8553178421e856d0c5e0d7c14641ad955218942eb875305a20b640ac83b10c82161c2ce859b16f6388438583d7260e003c22b85330a56159c0658081018e235c3ea82a9035a184c1d589cc85530e441548418875719f41d5856b09362b2c97543ab85a239344a08927087a15b4317835f051a0a3c4e583ab0e45333e1c48f7691af2d143c588d719cd18962cd83b102b21964667948b050a1892667caa902b216742cd8b7b0b0e333c00780ed0fea348e8d0852a999f05642c383d7260e51a41d88659038e1c2c0e98e210bc2559423284370ada039466791430a5614cc3a98ce70ace0174161835f0cfa02a4146828f054e1b1c2558d1d0eae29644a089271a4a348c518903b143d34964fa8c6913d9348e3ab893b10ea24e45e589411162249c5ba8d230baa44341bf8d25144631a45214d258e1e1fec61f87f3002a12441d58a1718be14e2691c9ab18d226ca68eca45144e292c51989f7136a13e46348925125623dc45788e90e1e3d242484ccf8d861f542659303055a504c01443dd8bae115c9f5962487630ec42cd859d1de20f7466743db948a28cc528899b1a42171469e83db12a12f8e0a58d1c876305642cd859d0b0e0f7456c83b10df22f8c01c87b50f4e334ea3485330a5601742b38077001e17843a9914b0586345c6908a59138a334c4f9868713f134865228a330d0e294268bcd1713ee27bc4f989a52112262a68bc9cd14b22714669ce4d127621d466989b727de0bba669c9a10702119a56cc5870b3a166c0ac85d70e5a18445f99469035a2aa456c83d1838e4d8a1d8c3b107a2166c2ce83dd0f5f05642c3859d0a6614ac2b380cb018e01dc554800f0bc22afc3a98fd50ada419420c43b18a5605642c38567076251a42cd859d07ba161c0ac853300ee1ebc710879d0072003c2f08abf0c6a339c0e3867d27ca334c4fb89ef13e6262c9f389a499a7343468b85c519a5345e5228a2326de265a686ca33143e4dbc4c94cd38856261c14e83db124a31a25e7ca45196a288a215ca27135642144c843db91ee2dbc2fa8e4d032a26d21d8c59b0b3a161c3ea87ae82bb4e2429541598b2e05740ac85df0e02166c2ce83b10072522c5d48e89159219d21d8c1591dd60574552859b0b3a2dec2998b6700a64f1a0acc15d085605642eb863f0ea60ec41ed8b8388ae259e2cd859d18ad0f6e30882f702f214cc02982da876305742eb87530c7e506c7b791cb05b2003c22b86110c1a3af40f683b10a66433c736808682b305740ac8bcf170610ac4b38cd3179e3f640ae81590b361674b05876500721c2c1ed4bcf82ba2f3c86f842b12ce334c0ae941b1fb2166c2ce8ccfa916465c6674cd38ec6011482586c2999f4b645f94bcf82ba259c7ec842b0ece166c2ce9197291635bc5f94b838f5a190c37c83db1a7d259e4b3852a9583071c31c4967958210ac0ae81590eca1d9c2cd83db0e164b5a1edc59b0f4616741ed828712ce2b6a5b6c07d1add))) (q (q (ReplayFast.packedGroup 6 0x16742cd80390b2e161c0778bc30b2e161c0ac80ef015a070c03b8eeb0eae0f941c88263022a05c449d8b3b0e0e166c241859d122606f44d481d9243906f60e180ef0b2e166c24189130b0e056405680771dd61d5c4a088b107ca0e44131811502e2250c474893917962414493893b16761c1c2ce8471185e1d2431081bd03b319f4aaa8d22837b2cfc90e87791d823fbc4d9837909f231a424881d91b4105c63ab894311d224e45e58941120a24ec59d89d913ae27844d18ec108e2327c7fc8c2f08d23edc27c86d70e9214442d690ab022e06f208ac757128623a449c8bcb128224144588a29143629347fd8471193e3edc27c86d7092202be2d68117015e3ec2056c07702b2165c2c380ef0b3a166c0e1865b0a2a1e3c5098a21147600e465a84f904c62c3438387570722277449d89411272250c5b78a3f1676221c49388b1179623a469585751fd23fcc23485ad123602b4a34843f091611b454986ef0232045c08a871d0a761dd43a6834c815b1fec4548a3f135e319c162921d0cfa1a4451684510bb2122c33a846d04262a4c08c834a80ef05640e1859b0b0e01dc37980ef018a02b45548a3d09aa278c15b8a510b2e16740b89469087e10e41109633001e07dc2ec8cfc83ef3f6422e8677098a35020b8c0c5147a286423889e3144e120c4da83bf087e278c4da82c513ee0dc451e80c5087208842378879113e239c4a994eb04c2122c2d688ad16ea13b42ec817107d607da276c43f08ba328c262932888df2ab4458848b09d61d049948279177e328a21cc67d0d4652245198aad24b50efe1628a1908e2244c21c8a330b8623246ac867d077e52245568c62877f19f46e3948901e22ab42fa8197103509864fb84eb0b4e1d04994828f133640041fd40ad8b3616743ab8039137a05642cb8941116224ec59d81c30b3a03bc03b82b704c210fc056846f139e0efc37980c51dd625a433e9633001e0b5403e89c108e2327c245809109d6016c3a0856b2a5911be07789c6877f03bc0e185970b36098421f84830442247433e89c70eae24ec5ba925b138902b6130843f0386166c2c3807701de056406282b70b2e120c2ce85151dd635ac6b280ad00721bcc4de8757128222c44a287eb128623a449d88751676480413183bf1d8235e44eb89a91fde310418b82491e1a2a4453484ed08de122a6bcc67d0eae25143f58941116224ec59d8471091613ac2bf874126521dd42d3828f1ca20fea1dfc757128222c449d88751676283c4ec89ab2c5e53646208317096a36d41248f76815b28a44fc8a1b007227944db8471193e098c5fc831706da0b142338941077e00f4458848b091e13b40568d449acb27c45098a21135e28fc4ee8c671aca2fe433e893b1272250c5b78d2b2c6621d44438bcb11d2003c62084691d8200ec1248c3f105e42c43ec4d6b8442247433e8d650eae24ec9008b7524b628d26b2c9f1135e28fc9008bf884c3070c2cd858700ee03bc0ac82b70b2e1674a348e9b0eae120c4898261240219f46acd6331a47348c0074d4184f21d02691cd230a6501de0ac89cd0b0e165c0ac80770f3b1e74a34407780ee165c2c3879d81de2f0a03bc1590b2e161c03b85670a5501de0e180ef0b2e166c24189130b3a1e7477587572c96127cac8853304c201dc0409201005219f4aa4479d83861e7468bd38519371e0c3c38a750212043c497d63f0ad91e760e18eeb0b0e165c07781591936127c3ce85670a5614bc49785d91f3a0a5c0878c448f3b070c07785970b0e1e747758c9b093e129c5e1853300ee020453a954c99372d9c2998bc3887e56a258ec2b5034a0842371c4eb193518a63148a3f1452286c52389f9136e27942e58bf908e224ec4a08945120a1fac5e186210dc62c720b8d31f02e22bb21d8c9f907623c645fc41a18bba06843074c45968a00a43c5825b0c1d0ff609d8294842b020c18741c382b2273410a80ef02b203142c3859d0b36070c155c8510071070e10a80ef02b203141fe82b70b2e161c6228d172c0e4e2422b84590b3a166c01c85870b36140c2cb82ab0cfa1b1430580e3001e070c08482d30619070e1318d3724021d6c1888e5103860abc10442ab8dfe1d04155802901c62b0cb5a4d37947e28a450d8a4713ca26dc4fc84710b9634be5fc893b128224e44a289051ff21fac58e86209a2f14cc2958b670ace020403b8ac3152d334e8fa8756963b1b8458e43fd82b20ff44e644398a6614ac2b3808100ee1b1421c48518dfe1ed415888f482c327dc51e8a331a4211c452285cb14a226d49eb8a6f2bd6254422088f7179a240c81b91a5185e18840b0851110a1311610a82b7213e31121fec2150b3a166c9208cd31de2465c68b845707f9345e21f8215056e54aa669c21501de056406285870b2e31149f585330a56159c04080770d8a4b1c3064c458b0e165c0ac9469042a0adc4e78a590eb624ec59d89bd1392271462289a094ef3fe453b4c67935e0ddc51f4bd1883a56f42104b838f061e1cb268ad987be40aa380cdeb2236543c70943918f563bba10ac0ef02b2165c5d141ad943229145138a4b19b228f20b9ca35136e42144ce40ef8b2e161c0778173154a1c042cd859d042a37c423f947f052e014c29940ef82e61c042ef81ad02b2166c2ce8aa907221cec8a5888b01de259a445c7010bbe222c253847f222a) (ReplayFast.packedGroup 6 0x2dec37f8731008a0f6c5138a511a4211342b88acd1c150f6e28482d10eae24e45e58f0f1f96024423283db01da016c02e842b889a2fb21edcd6f001e18ec21e82810ad60da21cfc00b07ae03b416c9103073e2992155c0770b2e026c2ce859b09da0aac1a0c07707b610ac2cb953f068211b463a852d146626b44f793b112ed14b6a6385c52a2e14b464289cc8a5b32b44d4446d8032165c03b85610b3a166c8c0815b020a042c012932b0ada50846fe442b93c6277c4ed949f0b8a323a1edca0913d2275450089a71cee2632155c3d7220611b41a0805718ea35ec4e285c50d0e10ac2b882ab07b5015e00c85612302056c082810b021a4cac02b836289db19143fa446d941228144f48a01134e282c18b868724a1026e04d84ed1396272404d8077005e165c2cd820508da26f44e2867f1386261c80b84f90b6114763d289ce89db01dc017870b023616742cd85970c7e175c7448adb12ce522c9838abf0c1a1e943a984cb9cda4cb2236c6470fe9117eafb8ceb1435026e2cb809b17450ff68cc89ce813727344e58597138226f404d82050eae24e45e5870b1f96119449d8b1f128623a44a089270b3a166c22f85d717e618ec3a98297170a0b54983947f0faa10f42b5849b2ae6413433e8b4501e2270c276856f09f211b463483fd0b59117e3ab893917963c3c7e5894311d2270c232826309f211b429685ad1ade04ec0a1803b1a890ec680b89da80af015c6fe420580ee26fa068ca23143e26ac67c8990813701dc2cb85610136034406693470eae250449c8943116224145e592b711d2312ca1d950705520c5c1b682c50b4e119c84d8cb509f2017428e85190b5a124c53181350022284c4bc91bf1e1d080e6af8f40838730d45184171a79e281a068c59b0b2e1674385809b00ee03443ea87a307760a1c9dd8a5f02e2175c9b1863b08fe10dc2b680db076221c49db89c3154e2cec312877528ad05c69dd953f28be1df40b881c3040628648478a1a8407080c5138a5124c62822101d08f190a282a0b8cb7b0ea20b6c296800b08fd03462cd85970b3a1c2c04d817101a21e7c14381ad0c82175c3c393650ea64194655847e835b1e1c56c878282e31c2c2cd85970b3a2dec3fa81710bae18cca458ebc82e3165c2cd87f50b3a01dc00c8561068206b48c08170835b056c086950e82e33cfc63a89c50cfe06b2068c59b0b2e16745bd809b01a20a5c2eb96150ea6009416d800b00b231da068c59b0b2e16745bd870b013601dc32c81c701a205c40e387531ade17843c58d6d095215b407183af054e340a0b8c659038e1c2c33e83df20b605c41468253046505c632c8561051e080c1029181139a1d5c49d894112862dd449388e91a4a27147478e0b089a26fa068c7510c7611fc21b800b0ada4cb488d950e8137165c04d870b1745026e03b859701361732053c43508bd026e0b883d70b36165c04d800b0a89026e2cd85970b3a2dec0b887f500320f5c3d187d500ee1584710800f1ade37ec55f948b0ada029c06894c70136339c3998f3f0cfa06b60d68a2713ee28cc4cd885912fd06b63ab893b16ea26fc4de90171a1905c61eb81710faa1e8a0b8c59d0b36165c0b88b7b05ae2aec328417187ae1dcc71080770b2e166c0b880452602009c25584cb10ce12542b5847f001e4e7c16c8213112e0a04532836b0ea606b42e6c7e7148a292cb158a088b4f27f45038de914050aa651089ff29ee283a0d6c5c10bae4d940d981ad148a292c51389f71466282427c90170cfe113447d8b75116623a449184932e2216b20d6c2d90eae24ec5ba821d12722f2c01d95ab14b202a40d682a900ba016c04885a70a3a3c3c9e545a7820201c43d0858085531d5c49d8875163e2dd44df857315420aa483889ac8553119c179874d138a29f4544421d9ae627fa0d6c757128623a449c8bcb1276242c0d6805d00b6024410e85a91d5e199c3348717139508764ff8f0f141d06b63ab894311d224ec4858b1f035a16a47578aa10ccd06b64ff8c8b141d05c61eb87a30f0205c40768db882e30f5c3d1878100ee003c0d68b4502e21944013894f04b20874231856b055106b633e83d70b2e0f7c07285fd0ada0d9421b82810c761f9c0d644ed99160174831811082e319f42cb807707ae2d1401486590ca25b9c25584c903a635bc0b8843d055211941478d1d09ab1d5c49c8bcb1db912ce0718f8887630ec4528448394b20ef44a6446f947e26bc84789dc88a355d44d043b1876226da21cc1a7041108761eb821c87d71c2401c43bf949a26cc1bb89e08723319c4ee42b794b21d62155ce4b0eb624ec59d87772791098625c84b30b51076652385c51469070e2e08752837b35b43c541719ade1d4a0acc9b1136636b44db40ef938625acb3189bc815f286c5c78a34815b200c7f9407780ee161c2cd80ef02b202b455480af1496031442840af82b202b42c38a2709f203bc51e81c315522c344f18597143211c4131807729c629441f2851502e2122c057843f28d226d20b8c8ad115622c459d8bcb1ff2239c7f9853f0dae24c42d640af858a05c427c888d0aee15d4238848b092206f44a8894b12aa2f347fc88e90a7e1b5c05741bd9fd248743fd8691115211420b8c5cd1ebd02b603b81590b0e03bc2ce859b015a031415540ad8b2e161c0ac879d0159045633e8676815b)) (q (ReplayFast.packedGroup 6 0x178c0e284e68507175c954423ba02e27ba102d0d7137906d6a8889ca83332b7c0d38028818b21240cc40ab94f2272204dc17b036501de2eb930880af2aa40da80770b2e098c02b8b0d0e0e026c01780c519be44143d887a5040a02ac4de89cb138615c47eb8b4a815727644f089d313ae55e411d84651f96234c5e68b1f16762394b8080aa8477278474489db24ba11349418cb0836b015c04d8077005e031428e9104819b177c3238ca4818b01dc01785df0e0e166c2cb828705064454934867a8137165c4e0820500ae2c342cb8077018a033404d94e313860f9413189cf0eae045e2b8893b1272250c5b78b1f179623a46958c8b1f963c3c2d485ab099e0aa2062c9cd0b2e27043ab820500ae177c04d94e30e0e24ec49c8b3b17963f2c2329115050219d433e89c323e2273a055c9d913c22794abc912d21e25bfc2d482611c8606d47f3409b8136081403b859700ae2c34066875712722f2c640409b8136273402b80ab08ca1264586859700ee08141558756815716742cd859711163b6a04dc0570bbe01dc2cb8b0d01361f54882828728aa445433e846501561d5c50c89f71412278c52885090a720dc46d38778815724ec1558b3b13d2282c8d789d4813727343ab8205139624e45e5805700ee165c04d8287222a119476e409b80ae165c88289c100ae24e45e585df0e0e2c342ce859b1f96119488a9565036e0a0496286750cf6008c3558781094e477c3a9947f290e0b544de8941169224ec43a809b138a2684496898681372624a4f907480af01dc02b809b005e1ec48a0409b939a026c2cb805707a602ac507823b18121bfc3da82b1018a286c263873f0e8a19f41ae84eb0622045c3ad423b80ee165c05589fd142a283c04d8a1300ae0f941318a172a961d5c49d894116ea2cec4858927120a117c54594d514224f2c33f871911ae111c38f890d03aa08ec27888bb0e9d02ae04d805707a602ac60486ff0f6a0ac406284c70e7e1d1433e84eb06ba0c4415b875a86bb106c210930315c2097c08683b6856f273c4e181179276250c59d88e90ef216b41b58ebe8157026c03b805707ca098c15b835d0156289496f8a4d147614243ab893b1272250c5b78b1f179623a46958c8b15ee3c3c15485aa81570f941cf8a2314723d8c3ab893b1272250c58f8bcb11d2322c7878fcb0b5602ac23a81171ca50e7e3ab893b16760ff44e1435d80ae026c15b87571272142402b809b06ba53546a789bb192a47f44d0435d8f56375215bc07713fe2814a158a0714061b4453b847508e60adca6a8a0b0eae1a0449d894116de2cec48589271a5633ac6d686632bca15d412187f6856f1b445008757128224145c8409b80ee165c02b873b2286026c50c8a15142e2fac22f409b80ae450c39d8205013629145258a2714a21a04101c5711fae1dda04dc757040a01dc02b91430e76165c04d8a431ec62f3a04dc94311d224e45e5893b16762c7c04d89cf0ae243c4675820281372894514957b1841015e2cd807701361bfc02b802f19be1eb4321827d11e90aa608b80ab1f6106d62b8912d2dfe029a0b0c5710afd029e1c18a9280af029c03b8597013605842e78057019a06d45f583b4836b01dc2cb80a7013605842e78057019a06d42848757127624e459d8bcb185e335a0dac9ff13fa28144f48a0313aa282c1b88c9f08e21d5c49d893916de2cec4438bcb1ff234ac3bc959b0cba1a3c3a6835120623faa02bc09b02c2173c053859704c6081402b8a27143227dc51e8a510ae253dc4698bcd167623940da405780ee026c0b085cf0b2e098c02b8a0f13d657dc50d87571276250c59d88e9036b1dec2d583830276451202bc20502c20b441eb80770136173c2cb80a7018a16742cd8509056e0aa43ad831122ce015c0da83611586003c8b48eb90d6e1154433405787ae0a0413c9459162e015a154c509127624e44a18b1f179623a41548fcb2a8615c41a0cd5f21e10ade3ab893b12722cec5e595070552550c964961e82c3165c053807704c60584066839f068234dc31482b71ec652cc2b8850908e2172c1ae88c88683058404d80a7018a1bfc2cd87a711ea0abc8738340873f27fc4fe8a05285627a450189d5134e11c46974161814e026c2cb8077137e4bdc0b08a27143228f452893d71cb9058603b809b25ee165c0b082b7935227ac236911c82c30adc2cd809b02c20e7c03b92f70b2e029c4df80c5127624e45e583db05510e7e1cf8ac288db26a44f595f72266286a1edc5970a122f7caa1416181364bdc2cb80a704c60f6c0b08a1887b701dc04d92f7014e165c39340a78b2e026c053863d0bae01dc2cd859d15b6440c5f984652296522c1ed875318160b4417b846d137e0aaca2e43db8b36165c2ce809b014e18f42eb8bf3291630648a58ebc855724ec49c8b3b17963f2c1da40a781360aac2e780770b36165c27680a707b628cc51a8757167a1cd21edc52d14fe0f6a296ca09140a27a44ea8a01131a282c190837129350f6e5138a511a421134b2e8a44814f271403b859701360f5c88189bf014e3d8c22693b4814f026c1eb91030b2e166c2768077014e28648ee8b3d1571029e03b85970556166c04d83d7220626fc2ce8b7b0dfe14b405383db144e294422692c9172a43c2053d48b014e2fca296c0770b2e0aac2cd809b07ae440c4df8d5b0b3a) (ReplayFast.packedGroup 6 0xbf43a942f586164ddc1698533182210c400742bb85ee0b043218af30ed60c0417a8a7705764484300800d14fb10c460842bb8576009cb3584dc94ef14cc4b442bb8942131426e91891faa0aea4b4c05712cf5a2c23ac64315e60bdc4b38265023611d44b4499b8bbe53324b4c9bd1bea266a23ac47512d1259e08d896694b3280469e8a0492cf50c44b3496985ee270a4b3c2f70582190c5798967066a314c4b48a2b14aa28342b8899c92d3296435b879512be2f344b4853894b3286c508959313fa34d41da496785ee0b043218af30ac6436c4b38ff70622296450d959312e628744f58f8b13ad296652c896988ca3b6c4b44a59937e1adc4e78571133a1e5457a8fca933b17f44fd89e727d22e545a542f78912190c3e28c8d05ee00342f08c11086e2674378863503963ed433d478580ae1e124cec2c10c861f143b4855915e6046c4b4c99d060726f48bb89ce85ef190c3e28c8d165a2bcc52c896905ee178c91942f78c860b043e28c8d15e62cb452c89690ed60c0c17b81af2cd609747e7874694b311fc26c803714b125a632187c50ed2156408d84890c861f14646896918221d442e08edb0ed2156459682c115e629dc1b5830d00ba29f44de8371139d29f64ed89d513ca277ca0e868718f129de16086430f8a1da42ac8edb1339298e4ae8540933b26fc4e289c9139e133c2268c7092d3190c2f186330c6e1bec2c48a8c8d6f4f444dd44cf9c76273a22fc44d14690b0632185d712d200340d18efd0582117c3928769099e156456e44cf8582117c37c864312d2459c2eb800d03463bf43928a630ed21ad436786b70cfa0cd41698611188e2bcc4e1899d099e273c3c8895d167647c44df4a639d922b724cec52913a20c349ef854106d625744b28b3b0fd62672160c46514c61f141604a638bae190c4b481a305a6311c60c800d15e62b7476484d908fe296637d9340858325a40d18efd0d6a19f43219167066a0c442eb8adf15e61eb43b287250582383c0428d5285830b04042852e933b1de44ce42c18bae184426789c3058229644de89cf259a25aa267c43f14aa27ec5158a0d0f0a046c2b884ce92d3298c4b4847b14c625a42188a7c92d3175c321845f12d229da53eca7d0f8a190c3d685d719f6183439282831c0e072a53eca630bae190c646876b14ee10c460582f70ea529e67ea8c0c94ef175c607845e933b26044ce89f91f022792531c5d7299d29664eb89d523da2792507c0370575266e4e189bd13a2273c4b58f8b137525a66b087252071259e3b487c5138524763278b1a91af0ccca028899a92a0c220add2251bde2df2090d03f24aa0d8a086c10d0242056a40ec8d712ad0b862a78f65123902de2a7852f111a273c05b887712a222342a7876f06720b842a7876f0672074c4d089c5137a3ad45378c2712d6270c34d8577151e4d6205bc54f0ede0ce44de888d0a9e1dbc18883391d92017417089d113421f4438a81d30a6e259c17682f3138a0b240cb896b1386050c6f09203078a0f0c435881d100602642468f95016d0b864d089d1114223a444c8b0f11362cec4e28795139e25ac4e189bd05c23ad41e283c3028636ec2ba848d1525259e1c089ce923b54fc48e889d10ee26844de8ec51375247670f895f10ee2474a8e8fb8923b54fc4d082ed07020ddc4e9488d92ce223409f854f163645547ec891c915322a42a54967911a04fc2a78b1b22aa116422b8d5312ce069c0cf954e92cf3ccc778891c91af1fac46ac9c3134225ac4de8fbb137522ee2a788ba911b235c446864d0c8e23544b391551aa60204a41802892cf1e943dd854f12d2259ca84958f12c2249c4e589c3154231aa4b3ca4f145628dc4b38a4092d3008c53a967492cf13e4524946b0cfe1c7449288f72cbe382a4a7c67f0e3923562a788d49263558c014491d9f5a14ba46bc54f1d9223fc46ac647117714ac46a854f115304c46e4852e911b193c3dc8ec891171a4c8ed4871832a1a447cc42418236279a0eacae70e3e47ec12081d52b0121461c08e929037191c3b547f7886e1fd626f84a8830339840c047e782621e823eaca0d0f0a148a3d8c20f041a0acc0d947a78ea210f23d0c0570b4502fe19b807f017e1dd23cfc7290051007602b801c8f3b067416983a527a51dd65708c0300511d3e0e382ad041d1cee01b8033055a083c5c284188e672b849b480288e4f31ec50e470b825e0f8a384c31d059248da383cb750e1e2cec2e28d3d18a252ec66746ff865e38fa37ad0bb005d1bce168830922d6021495740778bae18fc27380768aff387c5e9857e8ddf26ec90e89a08daf05fc3a884e70c6a1c1433586d19f4200e2342d279267919a62eb87528cbb085c3334629939a529c312c05713a117f6506844d146d173e8d790d312a2265c4c985cd91ee405a2d8c6a9182a1cfa2cec1ab0c1d161e320903880af161c02b459b8d1a1a3c3fd459793160c944b745458d2e42a2296c14707f114764b489bc89e3066c17944ed8bae4dea267c9bf0a3e232c4a889688933191c64644758dea26fa239c43708fd11b65058a072366280222fc5d70c7a18ca1fec0dd02c60d421edcfe92676457a1ebd1b3139505f60be81ca876f03741a843b18bc624ca127c24f04610e7e0d48331060d0a6e14d86850e3d0ade38f871d21320a52155c3b113bd08ee11d89f28553)))) (q (q (ReplayFast.packedGroup 6 0x1b0c195862f0c56081c1569136971f0b541698751001e2e8421e87c326a251a2379c6470c8a18a416a82d3020a02140418029002e1ca43178e1a8947041417f82d3010a29d4041807d0656003c56484a30de52b2626486f3805218c600b8bf08947177c6528027098644dc21e8631002e0832082c5df020a329425192d50de52a3696a8e968de70cac96794db1d2e1b3437891368947041419585df0d5629d473186b117fa0c3c78886f305aa003c88c853308622b2431b870303d62a340a4840b822204ac20c41058656102c0828b9529c629d473186b1061e044437981ff083204ac1f1440b8c82191419592cf0e0a071c5c985df0d6218ec8128532820b2e3c19580390e062e5453a8e6308162ff40828f1116ca0b5400784a310612e56320864506564b3c5c9d2d50d992e3e195814925aa1cca5bec5fd27d112fe37885df0d4e1d0425f867281bf037c2b64b7b820656625bbc64f0aba37725aac55f21b11e6e7c7879a969712d469d4b1b8bbe2eaa58bc7b722812c3612682bc886b10d4006802709924ae257bcb67275a15b257ac18f0002443417580ff1ce12bce730867a95b33e842d99060959b1e4413b87949587190c323848495170cdc5aa4a899ef63cc2247cb49116232846e8848e90f327444de83030d6e45c42a047e9a2261eec3c3836b0fda3554545887b0fd221e4556806b0f762a2255dc55318a92aa628a802e951740bc4de4a89889a148c3c18749196d1afe08d8ba72a660e6c5448b450d7e021437990dd0eca182c29a4a8995162e9ca9987b905a20e6c5548a89157600a43638085045a443a55dc4c90a552ae60428a74951354cc3dc87bd112e2a24168839b0eca1d8418386f3002e05dc90686b104620a041074aa9aa662a2c5d387a50f7a1eec168839b1b1a0d9c0958aa90de613248aa8e0707c12aae4bc8a3b19062882554c2d106ce1d94553c52b0a5e132452b4a8b974e54cc168839b004e1b0437987650a5646243a94a8987360cd48a9811a94ff015c5204a7d8af229de3468776871b0bbc17580ff04960e3252cc0930fb527f600982cc933b1aac2ec8fc0933720dc7b84969804e128249ac333048124ce23892ad17251bf62ad8f5c8a9328342b88a5487e329e47ea86fd07e114862a4813117e501a6034852091c7113427c8b77202d235e0988c1c91a7175c74488c7a57a18da427cce90ead11d619590e088bf0884ab8443b9d52258a1dac6d506821d2467b43419a1e2f0217dcf99208505d6744847b0bae18fc707817503da116a13dc5590a5d095617b827b04aa015c515425584f60954160864315e60bec02b89fb146e050c2d588e316762d2c69e89e711a6292217dc241066a09ec02b898285eb37fca67427b84820ccc3b9878f08ea0b0417d8241066a0c4417b864315e6270c17a827b13750bd612a82c10c862bcc3bb950d0cfa3b6c2ef86f122fa266a13dc9570fd625ac3c786b71f0626f2138c34d04e20d2a120c2c118a609ec321825505ee2bcc17a824113fe27a450589fd04ca25c40a185ab11c62cec5a58a5911a62752120c2f518a609ec32188c104aa0bdc5798341048227b4515843b109e2762120c64315e60bdc12a88c118a609ec17a8341076a27ec50e82651306050c2d588e316762d2c12043b58c862bcc17b82551182314c13d82f506820b7422f88c7163e232c58788e312a234ac2d487770ef612dc125843b076a099461b8f872149234e2ef91ca88bf190c57982f704aa2304629827b05ea0d0422f811b13d6213c4eb445f8c862bcc16082f704aa2304629827b05ea0d0413288d30a4e117c02e895d16761dec1b5830905a20b4c16a950d26a23b6a469c11b089a27bc4bb8bf72989117e08d8e1e868328a44fc8a55143609944c081430b560d0447042f58582314c13d86431182095457982f513f2282c52a845f1932231c1a0cb0f1f3e046c4f242f58a6e0b0413d86431182095417b8af305ea046c4ce42f58c862bcc17b8255118209ec17a88d312a225544658bcd11d226fc1a08fca91a7190c57982c104aa09ec21d950d1db6119446b94c5109e27a47e5844d2476234a46bc53713b62754a0e8aaa887709ec08d42f593da28ac427811b13b109ee17b89c318a623044e789d10c862bcc17b825523de005c13d927d05820bd42d5843b12ba2cec3bd836b137a2d2c0a1896d12ee0b4469e83092b8201f4953443b85f6387a17ac2550582190c57988e311c22cec5878e1f138a0b4469e877b13920dac6ff88d684f73fdc3218c531182095417b82c115e60bd436786f1087617843a982d10d6e27443c9827b12b910ee49a936c85eb24d49b6854f001a17846fd863508f21e8401981ca859f331468384df192d095612a82cf0666314c17b82c10c862bcc4de89d1139e55ec17d89bb24de19f417a84ce85f70b443a98d6f0cc23f648cb42f58442266a12ac05712d20954321852f0a560aec03e800f0bc229f215dc2d3157909563218af305ee25a4b4582bb04aa273c4e189d1137a33042ae898712d635bc74f91cb137509564b4854f0c860b0412a800d0bc23044218923084ab09542f181af004e117421d42559d16477c0ba825504ba35c460842bb92d2153c160864305761d9417a830505f6096c49983b123be003474542f592d20b0415d8765126a35bc321896905761d94160893505ea) (q (ReplayFast.packedGroup 6 0x313c5b9878707520cfa5e1c4a90f724c443b58c4f16e61e1c1d48c390ed112a63dc8c4f0f0e351c98891510d7652345e18bcf189e2dcc3dc87870752454402b86a52622042435d804f809e15b427084a90bc235425e7c7b90ed215642c4802f0b0a3f3c5698bf50071235646a89d0978714cc89091891aa126b67a389ac977f279c16289b8925326844e28929130d2eae0aa87cb08452e8e22b86128fcb1d5c3f28bb4918f231c3194b9d875a3e72498c2d312612e561988ee29727015c51b443b88763e7a5c7c5d7066606a42c3821104b206a483c4b7b801a1774b614b4f88aa00a259ac5d70352161c5a287811dc52c662eb8cee95930b5403c830c958301e4007479d983612822c8c5910f392ae62eb8ebd11a6116c23c948a954b0cd42af8fc6952f13a43d04a818f7a2d024acc43111a5216e18f829d06e20f0442d8bc892630b4416a8df3257124562ec86a31d310af6085841d084609f415e48f18bb2046cb5f4797a1ae25643cb48d78c7e046cb7747ab8c8e04fa3cec59300711bce31f8a968c7700342f18e8a8c63139c31b8e8b29162cd22cfcc33127621d458f806b063a1a542cf8bed085e1d345bd459f80d60c7488685f10e120bcc0819066888b1eec3c143e18fb61114548436185a20d9a116c377163107be3c98bd3263d01460f782d114ca38a40288309045a153c08d422d806e0b443a9854b0bca2a02028c2d114ca01446ff891483df07bc1688361241a08b418687530bca003c028836322c600d42cf83e086c30d841b3862f0256167c01c41ef85a2379c1c7920d06c207bc1e68f7486030c0429743d98b2a16642a183d9158200e20ead6730d2a0752317c36706c204ac1f0462b8ab24ccc2978f5d2a81189e98183628ad308b478345218dd60f1c3c9440ba66a00cc1ec428d80720724986870505190fbe290854a8357183c30681ab169d0aa64c186d312f507fe12e81ae83eb0e845f941238c8224c203ac32b024601d40fa800f05a64c4a0fac12303ea0bfc55241f9826246020fac1f508f210dcab3832b03ea048c2ef81f90c6a0c1c21b8479001a177c05f832b05a219ec4788831025218ac1568b9c83f307d421b800d038e4864168883083eb048c03a807d017e035482b86190bbe07d431d81c51c3507d6091807d017e035482b86190cd6177c19581f5060e1e9ca6641f580ea067417f92a683df0f3c1b04123865602fc06a87330986048a0a4c63303de18ea091c32b02460c22094d4f92565048e168932c81ab009401183a300fe4e7436640bf86560e94091814901aa02fc3588a750d66053c03f83ef061e3c4416882d5001e07d43d5811102521064977812b07c6129c0d84129855a07fc0fe86f30252033a0fac423083a0ab40ff81fd21021bca06ac3a506560ae43c640bf8656048c0a4862f074a01f45d087ab0f8602fc967830f273a0c2478896e707be186416a91390f4e07d49a882010ac242f406a40bf97421eac1958123029201f403f80750f3a02fc5a2861903eb003c3a982d10ad2031e31993fb1b4902fe03e812300fe2d1430c80750f3a003c5d087c30f560cac0a4862f074a07e40fa9351087a130c3ba80bf018e152a0fac12300fa01fc5a2861900ea1e7400781f5006a00dc1af41f5874a048c03e862f065605245d087ab0f8601fc03a879d03f20aa40e381f517c600e20fcc075001e01fc195922f17720c1c8ac935f081615842b4863b03f247545c24569886e4cb2205d3510c7604cc5c241498ea217842f1965517f904be31a84e70e21048e5d0862f00fa0cac3e181490ad2102c091800900160b545fe87530c4e555a091c3a50656048c0978307033a5282097c2d32941048e1d2832b014604bc091841903fe235c183440b82921f0c3e087ab0c5e0cac20595890c51102e0ce81ef0553381c31485df0ea654d416a90c7007105263e087ab074a0cac15481491bf2102c3a882d526a20e846d2440b874a0cac6fc87c100fa2ff41838669020e09746e096e716cd05262ef875302920cac55c41498bbe329453a83a506560c3c1848f1105a20b5400793510de618dc0a481eb08150aa61d2832b0552177c53a8ca50c620c2478882d105aa003c37981492d7118c6154832b0c622ae617f9588951b0eec5f346f38bbe00e455f905e8c632a94154c2a90f821eac1d2807d065618c437989318bae4b4a379ccfb0ea21bcca458da48de71d441d0463187be5a2436342a98992130c37982a90ea23cbc89c42a9804e1bcc01b86b1055208c4261807d065618c2379c4c30de51ca6083856c8de70cac00b874f0da118c61d28bfd020e0d9c5b3462f8c8e18b63de8b30820b191415c820880fb01f41c781050946130c5b38a8c80fb04141958309060e01f40ce8c5889470cac71f8ae11261041619582d305aa041400784a30c5a18bc22b84c920a61ccc04182ff159118be316810509460cac67d86c3057214cc04182ff18fd18b608284a305aa0b4c007832b181243bc3168cfb07be18c4363873304ba020c317463189862e3a317c6310d8d18b6195845709920f7c363873304ba020c564410585a20cac32286410c5e1324316810507be581c399410595720412316c6410992117432286c3226a304c082862d0106005c394462f8c8e0b5416986f3004e130c299808305fe005c5c7862b0f4e003a315c6410c8a) (ReplayFast.packedGroup 6 0x272c04e813f12be17344cb413f88fa272204ed0c12a750226029802f07da02248b083330c8e04fc3dd801707b2158a044c08904ba04fc3dd839707da33f402b8053011e17040dc89cb05b20bf435b89bf013a12a64f78a1f1e3612563cb8992813b027424a899725fa264224ac47d13e62164511447d8da6376c60242fd941a292417e8a4e87db0e5c09f87bb04ba06e40298057011e1adc1f68a0d17a628aa1f6c6b72866490c70c895f12c2258c47b892711d208747668d10837b130c0de4397827e1eec12e808900a600bc02b808f0bae33f43a980590ada013c77880250de504fe12e80890016014c0178783072e18fc2eb968f182e2d143b587f5027e0cfa1cbc1b900a600bc02b825d011e06b424c8bb70f050bf65158983146e238c4cf425d8372014c0178057011e53a43de8b43174209742c18f5105b3277c4ea896d13b227844ed88e3131109765a1943109522712084d53f1ea21df2044c053005e35bc0448057011e57ec029802f01120974084800d1ade18fc3a9817915b9042631f8d6f001e15b47d0810903ea0e843c3847b05b104fe029802f0c7e04fc2b68fa102120e843c382d98f761e82167c63f001a11f212ec1b9011209741ef8d4d0f1509760448053005e015c047932d18b2022402b8053011e4cb473740898372015c029802f0112031c24d800f059e1e2c047923f1ada44e455e4089859e1e0c3b18053005e18fc323878b088a48fc12e9573075a126c04491392c190b3e0dc8053005e015c26180c70c8e18fc36383df04be1e1c3dd87632d121ef412ec1b900a6015c0478fc2818f031c6628d070fe903b623d8dfa818f138c3889525006635bc55f40538372015c28a80c71dda1ef43dd805301da14ac8aa85330aba1d845b3849505fa1e2c33e825d168a01ec70387a9059e0b645248a4f14562ffc66c8a4085b35424b1a895d12c6242c4748d1125362aaa12ec0c701da14cc5b382fd0f16130c295855d037209747d582d917ed09760dc80ed0a5615740638eed0ec20bf43c5853316ce130c363825d0eca19f424a915500a61eec3de80570cc245946fc8bf10d6e27144e889c3139626141f642fd81da14ac2ae80c70a662d9c776876122aa1ef40dc80570f0205fc30a83970cc255cc17e849b001e2af44e889c7138a272c1d7c93313810e5e5b38fab17ee35b416cd05d284105fe087825b060a0eba076c053018e3bb40dc80572c0e4e242978d5301b61d843b2817f08b203b41cb904d05b10e5e02b938901da036cb03878b0c160c3c16cd44913a226eca848ee882ff031c9c481b91fb23e8438080c72c0e14bc7ec8eed0f76354c7d087a10f7a1d943b0843f03720e842e0860123121e2c6b693770312272402b89d11c3227144e5895f11ee19fc2fc4053818e3bb43dd87bd0372015c4fa89f313f627b474280532c0e4e242978d530ec2324c27c895f12c2240c4938c4b01da253c4f740ed88ae11642eb8e8b188a1d4c0bf8fa680a7031c77687bd0372015c4fd8e8513e627d429591550a661d845b38c93092a257c4ae89031216312c8b989ef1816175c5a8875300a65bca063c1b900ae1afc42383970f7603b44fa89f313f62b1c16c8c9312be240c5fa852b0a6615743b08fab010e2fdc625856d004a4fac2eb87f7018d2fd61cb80ed13e606e44fa805713f610fc9c480e517ea40544f74ac7872e015c07689fb13e606e435f888d0a9e45546a9964501022fd473989ee81db27240768ac6980714ac297808117e92b1e0dc89ca81db211c3dd86bf0372015c563854f0aba03b42998fab1c0e41742d1813305b2021c8948bf700460d949f5823085b3002416c4bf7810e44a4a8740ed908e2b1c3b0855d0a9e18943dd83970372015c21f938901ca03b40758bf51c0e1e843d484e5180658d44b188e917ed300ea0d8dfb001d2fde55590151cad2b1e31283970d7e06e4295843f271203945fa8ac717ee2234b1a895f12064054a004bf79ce62712563c52b2712039407580ed0c4a506c00785e11efe10c433e81f50c8e2b1a1f6ca431492285451c8eaf2a123b4c1f64bf588b22d149804bf1801e178402b8533018e10dc57b42d980ae03b416c905d1c0e168c5e7c1332039211e08d8d130f0e157497f884718dd2e9619e881a850f0a1c0e74871862629c41c0887112a12aee326847c8a871f142a14a81970e27e244dc89b1f89235e5d289828a871da485b876c8817102c799854311ae153c5de88f182f2551a46bc5d90d56183479996ef296a1afc7df45438bb21aac3068f3308ae10cc478447d8bba4dc2205c13f111a00ba09fc88d0bae04fcb11840b26e6003a205c88d0c9a175c0dc847b1bf6361446b8bce827f175c540864d111a06e409f8e891b0a5bbc5e7413f837222343268abb027e175c23d8add031206a42a1847d1a12005c2058311137e54fc5f8896b196626825f8c05710ea226c46a4543911a175c326847b15ba07b42a18de497a75b844f34bcf9c8e1ea25e1c2d526a2231a488c9f913d205844f647b99ea226220dcc1b90c861ee4488802e91f31e1c9d4852e895326844c389bf11f225aa0dcc7b90952313c5b9878707524c448a886a50cfa52345e18057137228dc52489e713f606e44cf4bc38f721e1c9888c4f0d4a2f0c3c7876916e604241d491510d762f3c2af804e979f1ee425493110ed6))) (q (q (ReplayFast.packedGroup 6 0x18ac2c18589005e18fc62b40778d5e176403b800f094e0ecc315802f0c7e3ed40d84077811601dc1698bbc81171abc35685d914ae09ec017863f0dae1d4a03bd0570ada16142c4866b0b0600e403b802f2b8e022c13d4077801a072403b408ba0ae042c02e8585014a015c35686ab0d4619f404585590a0a16fc3e489d1032226dc93889a48323355412e815b139d029602b89d120ae03942b686ab0952273a048ca1b012202940c8932f1415138e2a489c2895319f4253866f153a0da41b383bb1d45125635589ce88fb14245ad43ed8e921ddc28b85f287b34d349ba427d84fa4cc208bc939022e2c3c56643978bae190405f903885fb01f42c342d99fb2304c8908672805b00ac01686ec859f1574027852f01023e8a15fcafb2d4618fc2eb855d17ae0aae55c8ea50c610aa61d094ff08f60fba153c00d08f6234a13fc3a30831095e0998ada8213155c2f4802f0b3204242ca80cd007108ee44680c683f700bc542876e813b042432780590ab21f143b88059067a0ccc04e41f18c9e0ce488487c705722ddc01b88f483d705042d641d9812a2a4a0a4c54f123904fe02b861a8213013c02b80870c35031e2a78ec90ede023619c87d0810f016402780570c8e023c09f8559002e021c49a8c8d066649f4a2f86c30fa21d3c0638211031204241b583050a6610fc04689cf029228c450f8f1b19b505267b385fa811b292451b8a55011a3142084c10905aa34a2084c109034a015c00781d90a6610c43d4814883b30214294802914da141c43340c780ae1044084812f03d60c1c660830f2272031c57b41098ea234a46b740878c8e016409f854f011e005c04383390212071439583e503a6015c0f88211031206cc11b89d1009e517c0ec89cb0ab2272436981fb19b6287a0fdc6d3234a23cc5568b75161e24244a989230f2642d4a1c87772bca1a0c13781031b410766a2f8a47146a07646bb8a4c83e3016409f8057010e013c395945f051e27440f88a471b2e29320f8c057009e517c4e8855903e226cc7a18cdb135507c602b804f28be156428a81f119e228945118a1f0e0e57fa0f8c04f28be272468289ca821318ec3d8408780b2023c09f80170ab2153c323804f00ae07c431d823b0eca021c0848087002e082c157863b056a08c40fd421d95a618e20fdc01704160ad40fd8029043a18d474586371ef22b4a10ecd6f23124ff20fdc01704160abc0fd84c31f5a4b520fdcddf051e015c0fd87510bc218bc10e86cf0c72136439e421d84ba21e20fdc6351d161cbc2298866821307ec6b381b3004e1372043c057139e18ec00b945f04ae082c0c48d9b25ba06cc01180870ea20994317953f139608744e8810913da3a1466d40879d1618dc0058431010e14ca132c0571c0d095e12b82bf006e09fc3d78fd484af225ca2f8057139e097401382a704ae04bc3a891890c5e54fc10e8f6b02b508ee323881b04761f420f8c13f00b2023c0db85590a9e013c02b81f104ba273c4e884cf139225ac4e189a1138a27044de85c50dce1b940a18a6f070225444aa89571d3a21dc5e688e90fd60f1496d84691d8216ac1fd8ced100e15dc61f8007032e08e4163880a84bb25ac4d08315137908ee107820d0c760ad40d941f1809e015c4e784cf134226f412e8a6e827f04fc02c86470ed242ec19c804f00ae07c43e8823b15a50976ad6894a847704b40ae41f1827e01648b0808f04f659c47d58e490ad907be3f588d4827f191c02c81ef027e00dc0e387af255507be8b0808f0c8e015c2c180b6827f0164323813f1ade14ac7ec91972c1504fe319813f006a522c295413f874200e204ec27b2c6e59c2047c55d067a42ea02cc09d067a00bc0f78057005e04fc047804f00b224d44e88f231c3d07be2af90ba80b3015c0278058827f013c04e872b005e191c74a805700b1027609f872b00ae023c017809d03de04fc323804f165a42e4b3c881d0e6907be04e8057011e013c4d086b713a2273c4df953f137a5c2c0f7806b1c76056a0f7c97b12ee25cc98e88510b8a1a1c2268509108906f631a81f10e8904fe04e8057011e013c0de89d128be08ec4e781ef2a7e087409f806b1d0a0c540ad423b92fa08ec4c041ef93d228344ea8d1f078207ba11dc983055225b493f896e843b26947a19281137106f602b804f035a1f2402cc05928e106b65a1802e827f1adc0f789ba821329bc1c0970b19b9031e02b849b018d027601791610c8e32342d9805713a200bc49a805881131d44029c2d31785013e0dc8053005e015c0478089009e1eec2af8afb0eda2f6419d81ac809f0224029802f00ae023c02787ab013a18fc2eb866904ca5c1c56e817908b5027602b8053011e022402793c3037200bc3d589c91396042404e89be82131adc4798b75161e248c4e2867f218227ec5158e87133d02761558fc90476087436990170929013e0dc8053009e015c4e88059939227144df89cb25fa270a027c08900a600bc04e8ba50f7a0cf402b808f166a175c167875305b601642b681bd009d027602b8053011e0274a74923f0f7a19f45d08108813b015c04481b900a600bc04786b70c4a027431f85d7027e3d4419a968f16f63f1c4638cfd09da10dc23c8ad8827f277c4ec89e113a626243698d632181027635b809d13be27844ed89d31bb6262204ec09d095228c204ec9bf0d6e) (ReplayFast.packedGroup 6 0x157c62a417582ea3422282c55921b113ee2ac8b368817102c31844ed89f20a5487687230dba200c44544d58c7e5bba247c31f0026175c5a4848f1d4e2f22259c64915dd12a62ed949480932f3448185390a7e2e340249068892b2544a7a895f1fd60b54401448392a2257c6dd8b9f05aa2b3454942e18a9e06e4657891d0e56193c12e8b2d05c111beb5f83f687c315743b7417f8aba573402782cf0a5614bcb058a7502fe01147998fd88453063c1148e78877f509cb0843918d2a064c792437d8eb624ec59d8579165612ec3bb4373a38a29f461f8ead19da1e4a1a1d0ad2c2d0b6e34a837d032e3d8216ac3c50f290afe36e83c30f250a5e875814484ff43ac2d5427d8592019417742298e921d3428d42039e7617d42f9818f07c107de82b81aa8343068401441d580fa40e20d0c1a12af9007e00f81d483231bdc0fb418780ae32fa0b8d1392cd9042e0068aba81cf028c56b407b85a601ea071c93512cd0386654804e81632dac02740ada562013a007c0e1001d028e073800e80e701cc007403b8076003a004c00901450246195827e81172a745de407b8346061a02dc42304fa1072005c057014a002c02d808b00f608a4058407b8116016c05280570d5e176431f8cfd040601ec1978b311f8e459c00784a715b101ee052805b011608a431f807b00ae1aac351800b0fa20afc2b18768811b332c51f408b892a273402b89d1014a26ec351800b1396270c3ab893b12722cec5878b5920364274056407b8bb2042c253847b108201de5d481b080b71aac02d808b139d016e2ec805b011a1abc05280770016015c82b863f0ea6080c36b82db00f614bc6a981910b45022e052867d01162732046c091139a015c052800b29a21aac052800b00ae1a8c02d80e30bb21abc31f8203019a00e404685990ac5023685d808d15f5038e02b800b014a038cae780e30122015c35180a5297e038c02d86ab0d46002c05286af0bb218fc0b8820315b600e47da8fd503620a34253845a840712943818af309cd05c64e580570b3252bca568f5129ae55e45ef8f2081c7024402d86ab0d46002c33e80e302e2273a0c8d05701be19ac8538e8882e31aac02b86a30016029433e963d12aa23a40b88a4f1456152465841718016270c33e86ab014a015c00586a32c7a2554474894b161e02a482b80f1032228244ea8a07174a1f440b8909d203646141f28fd2832315c433e86ab014a002c351963d1fae272a0b6d01b1f61038e4d989b71356080c4d340918d56002c33e8091136e26ac53389a681231aac4e786ab001619f40528beb2c79016e02b86ab0d46002c05290570d5a19f402d809101c629341df92df109d038e078867d01c605b40c88ccb137106463ab8939161e2504493893b167658f452a8a2913ca282cb40901b213a1c744c082c521360dcc721416d92f226bc18e846e81c719f40718a03147e52cc1c8884e81c719f4071816d13ce28ac2a489b906ee213a0b6c0e30eaa1f3433e848309f60eec0b68311066e3d44a3a94d682db19f40a7835d083a0a3c1b5907281c71d543e6867d14aa5a04a578757128224e44938b0f0e3e1c6c3c9828f066e0eec1ae409181c6273c02b816d13ce277436a80912c122de2048c0572b9a1544048416d80ae52dc4dc8ccb135d038e52680e313c1016e02b86ab0d46029433e805b149a293c4f089b3153e487202dd05700b605b402b95cd0aba15445298a3d076a286202dc05b02db00bc4e6405b8d561a8c00580a50cfa273445d89c700ae274402b805b0daa286c7cd85fe8123279c1da89d680b71b543c8895d12c22cec4938c6b167d002e3558057014a415c351867d0016016c2c180912b8e01dc0c8829705aa26d45288a5313c628f450c897f243a1b54238895112962f344818b0f230a2dc43118bc11b7e1e6c0b68a5885ab024400586ab052e1a8c82b80a500b601dcae38191002e007402b867d05aa003c03d85330a5e16d430584b306d60d0c1888a611c790d0e237894d1996295216ac0910b0a162401c82970d461aac82b80a50016016cae3801d00ae19f45de8179002e12a45f782d5068512a604594ae85ab0ab49934297814a0244114c0770217176467e810a832319f45268a4b13c21d5c49d8b3b235e48743bc89f513660dac0a984b30217380c00740918d4602444e540e3a96e26ca048c00b139a160c005805700b61aac052905701e2038c4ee8a03147e2904509940f127624e459d8b0f08fa0242071cccb0c4902462a28fe91cf61e5203cc19f2add016e35586a300ae002c052867d00b601e4252866b0b1200e470183d1012101e602d85d900f216143684091a95e52fc045c757011624ea03cc2290361016e05290570bb2016c2c28077001e01ec29990590b120a5c62b4077894e115cb25405b80161abc05285d900b6003c25383b30b060604382807712260a5c31c407788ca13544e6405b8d5e161482b80e30016015c2b6866b0d561a8c05286ad0cfa176403b91350c0e042c02d8a51297e294c4f1955924de27da02dc05701c61d6449d8b3b03220b5403c8ac900b60dac04841918dde52ba085c6a300ae0294188810b1c9652fa085c2d51e9501de2c4858300ed02462c48583129a0242045cb3b0ddd01de01c80570ea62fcc1e882d508ca52fca6b94ad1c962f52005c6af0bb201dc004800b0b0a)) (q (ReplayFast.packedGroup 6 0x21e42ac855d0f4250d408985c3111e30fc0258af890f31dbc29783111b3d219e28a802f0c47177c31143f786261c5459d8c27110e0f04a2180f714de12f433e82c51f2221d41fb8aed0ffe062448b869f0cb638ec77e8aa9167629bc162888707823e4461384bd288603dc43a83f70ffe2bb44a3884d02c6066c0e9802111ba15f659d8c27110e0f04a2180f714de12f407985a50af90fde92f8b3b184e29bc33e831310ce0c54162887506ee0d24327896b137e27142ae83f70a5d219e18a87730a2a497c4b58be92afd0c4e59d8c27110e0f04a2180f714de12f44a382c51f2221d41bb8313007e1ffc3fd8c3f109a21a440b882f139629c44338d43062a01c428c80dd00563d3c447486782c6066c61380f705ba0d240e995d5206a0dd4342c02b01b90c4e17682f10626058c4e587ff14e21a12431d1090c9e0ce415c855d18fd2176322917487ef0174178818907ee18542ec960690af191c5f48e952d65059e2f6816690a32d74ac5484f887e491a423c8b90071211617195de904f03ac557481d8c8a007240dc3cd2aee127c895480b96763aaa3cccfa10f411c4e3ab8b090e450b2e2e482cb10851a16426819a8c6f2c7cb278db081ff1d441618ab081bf043c06f84a7299103ee07d80ff017907be2ec83f70d0a07bc478875283df153c0f785d907ee5afc252868508fe15742ec83f72d7e129434280571c0e446433a87130c7e46ec31b94cd03da0cfa0f7c5d90aba0fdc02b87d1027a1d4c3c58e07212619d436789d10d6e1e640f789648603274408d912480a30c0402844d5823600bc26a804e800f1a440ca831911f62554495887b21fa17d477b83f31b761d2c2e4844b0ff60bbc02f80068fef14bc295808114ea3dfa3fac5df0aba573416787530a5629d493a843315391ec62ec802f0c7e046c00587a68f5f10fc7cb47ab978e2eb205dc143063e02ea3d4cfc7058234c419f47a7ad8219aa3cdc5d907ed1e5eabe852e8efb1f245a047658bae00ba3b0c3331bc9025604a809314d51d564958735863e004c0a184f9105a22cc05e8eff00ba316a381c6330c6a11940db87028e5f175c81c471b80ae267a381c49110ba3282380c7a50ed11bde19790f2826f0f1409b934e87e70a6434c8c6886db0db41f946f38c4a1bb6b0789c880c3113494985090af215ec376895111ee01841c88c3e8ddb14241ed8fe900c239ec98e46d792a6255449388e918d20a6409c46d18ab241f2363d681147d122e245868787761e52153c63f054d19ae31f8e808cbb3d442ef87532272014c253847b15661e9a311c6f10ce917a66de8a652805169e36991728617120418544a980e20004b7d448baa520e2c24f86a708bd12069119138875b2d1404283ad0a66182c22b938686b717742544205840a261a136c6690c7a231454e4269823626ea133c1a70415094e23d937a8483261c43889a08473094c1b2422d889a11c45c8848b0e2e17ca101c5a7140907a6b4389a080c323dc46585f30a46018483d41e5890a26920ddc6c31c7627144e4820303ca07a40dd89d083d3156488489870a0a271c98b8481045a43da0ddc96b03ca15648848987002614144e387c707ca1c5436f82411382188c3b689a10a560c440ca926d087e23cc47e88571212217c43e81bb121a07a449b823904da0a8c431886c848314144e386df24ca07c621f967083cb1f1c4b589c303e2190c5a18e751662261c18889a10026065493688f311f623f4587882d11d2217c43e81e503d224dc13389bb0bd2274417d87951d822a220f8c9c70f8e17141ad89870c9e0ce40f88ec921e61b3c4e0834113a108b64dd953f13420c441164203938a27243618e3b0482080c19f898704d209541adc35b138d109e5ba903286b7109c4e185c516ea2cec1ad85f318c61ddc4e084410aee237c02b85111a922742134c9870a0a271c2e2896b04d20d6c213c95d1b2218921adcb752cbe17ca134c9c70b4a26f438a89c10c4a11c41ad83c30cd5080e1208311137a1b0c4b589c9138a1c5471d81d306662684101809d1385080e1c085c502865904537895112a6255c47b88771f32243c3f585f325b6063c6f0920307f621ac436826910c21f64101842718861972120c9c5139217143618e3b0482193c363876f0a9e1a1c4e046c79c761b0c4e28087048326f44b58df5130e4814363824113411b1e4e389c9002626f490289a10d8e27042a7876d0f5a1f144e889c3259a050c4dd82d123c6209c456890112ba02ec05e92c118ca31cc16a803d28c91b1e4e485c50d0f271c4e486870c491b0e4e28e3b0d860cec19e83350d8e26f2361c9c51392171471d91ef138e1b0c4de86d70f5a274436f8341138232bc36846d7938a1b0c4de855d1c7649dc368c3530d8f261c90289a08d871f1c73346878dbe0d0230ec3850aee30ea13ac62104ea1872337c3c51199055e012850102ad05260229670816f193c0a48caf016d19ae2388c7306b6241c48283c5116625845cf89fc8cc321dc5e682eb0e9a30ba311c54f1a59120624085908c0f03ac53945ff8f962b4c87d8ad300720ac439f45f9833a04122f4c7b50df247fa2e6c44d0e9246a461a8195032e063c76f87ef187e12f425b8527092601ac00a45bf8c8200722d1c757167a3aaa29cc6e9160d146e32282b922ea1d043e584d68a2f05543e58a8a8a0f) (ReplayFast.packedGroup 6 0x2c3c0cd909d07f9010e3428b3b06ee0bc43bd921d007e2c7c71d865b00864f542f884a9085f15c42178974895321d41bb8971063a33d41aa404396760bc490e8e3b0cb61a1407981d306ee1dec25e803f0492221c43a82c50a2a55d41768db50fbe1ffc0b3881910d2223c254804306ab2cec90e83770ef612f401f8249076e221c43a82c5063a36dc3ef87ff226220d44348c33031e086449c80dd161e427218cc6a30f350bc605989cd0b4a21d459d83770ef6017caba823f9b6a0646162803f16760ddc3bd921d097a059c44782490b4a21d418c82ec80bf00fc59d921d04920ddc3bd84bd076e21d416291c106360bb46da9131063208fa01fc875058a0ddc17883b7110e2cec90e877b097a040402f85eb0cd600fc3ef9131106a223c32f8190847f2cec90e80b3110e0b1444784430cbe251a01fc875058a0ddc1788b3b0ef6040490e8d4300ae02cc443823f1f220d4408e803f0f460d5406e883310fe1e9c52983c10ee11e9e43a82c506ee2cec3bd88871f221e8c2b883bb078e350c620879785ba1e5c72547a390ea0b141bb82f1110e2cec90e823f06a200fc7c8811d0ef604046a18685063a3a423cbc9c3137a145caba477188860ca2335c875058a0ddc1788b3b0ef6040490e8d430166221c28c80430cd608fc7c88351023a037441988170ee119ae0218519020212f43ef88190ee1017e43a82c506ee0bc459d877b0202350c059805f0a32010c335877180e20c744e6466b96760ddc3bd921d097a015c44382c51026206441787df1d6a08fc7c88a3709d30d441e480dc80bf21d4162837705e22cec3bd8101243a12f46a180b3111e13a418e805f146641ecb1d44e9858a2cec90e8e3b0cb621d41bb82f1138a2cec1bb877b0202487425e8887058a3ad473c87df0ffe20d440c8869095219ac10c43c793960ede1db851516760ddc02b877b243a12f4855887505ba1a141e381d306363d446da81d6878f1a141e38b3b243a1a441bb877b215636b444384e88d0b02cc4e643b7967602cc3b880570e2a28241ed8861105e3aac52983770ef648744438875058a000c34282f10a320194335888f076e0d323b8cb3b00ae1c5490e869121560ddc6d6877b110e0f1c3b88a0d000613a634280f7287a13a40b190cb10c91a1659d921d0d220ddc3bd84bd215636b444382c50fbe1ffc0b38835109a21a4447819b09d2012c3424771878e2cec90e869106ee1dec25e90ab1b5a221c43a82c51d560f6c3ff882f10c22134274866b05da0c6c0cd80010d0b058cad7466b96763aac1bb877b243a221c162851900ca223c06e811d0cd50f1e59d837700ae1dec90e84bd215636b44438875058a350c178831d02021f7c3ff8835103221a4254851900ca223c33589d1076f0f1c1e48f4f076d19ae4a394430d0a3d3a1bac375128d13a61bb82c5069a50f4137837487ef281c3488a00863314647bb4313a6161e8a12bc64b0572095c30a416784924cfc0b3425788b213720f2c3a104ad02ce059862483230d2c1a8811d1e01031e19c8de4816702cc18c855910ea0ddc1628f590166031c3e483190ab240b2063c0c7063202cc2ac831310ea2cec1bb82dd13ea48746d686910cfa27cc4f78f5d0bb20644242864d0c1e09740cf879683230b7457681890c1e19340f240c7862626f405983190f8a156443a8377058a44247338f5905ba07a44c340b3938602cc4438b3b06ee0b146dd921d0ef619f425e80c70bd606440c482491aae24543ff884d01e6074c0cd81631eda4e220c8c0b3018e2cec1bb921d0cfa0c6443a82c51a860bc402e82dd0a6614bc22c855d04ba19243e384dd057203ca063c9c51676487471d83770cfa02cc18c8875058a0d2411080c705e201742998d53008a11747ec8191004a009c3cc856d1f4213a48e4822f16b9031e18c8313031206544de8863130d02ce59d80b32ad6272a059c0b316761dcc3c7921d0cfa0c641a489c501e6193406383f70bb2183c7048e0719c50fde59d94f3243902ce4e189c513960c641bb88750bae2cec90e867d0c7e183c0c48d4306223f1c16282f10ef615dc25e8515110e36b48558ff30fbe218440c84a9016619ac22b84f9214e16b47448baf11c10c6659d8319137e43544e143198ee200bc16e87c90f4e0c645008b430c7e175c59c82aa86331e9c3b8802f10ea2cec16e85eb2ad6281c3218e950d7225c41fb831913191e9e3b8802f16761ee4ab588750f4e1f243b5864313951ee63b8802f10ea1e9c3e491bb13891e9e1bb82c506220ce419d8aed05da0fdc0c4806b12ee18fc2eb87b918151dc6017831310ea2cec58f83770ee60b1416e8349122227a43d3956b13ea190c3e288670ee20c44176893700d6262c42b896e90cf154c2af89eb1e5625ba3d3c9e9005e185c43a8b3b06ee0b141a489ef1dae175c43389f5243a36b433e87a713e5219e3e28e7516aa0c44612896e8f732b74006895887ef0ddc16282ed15da0b7449b8ed5231d0c4e4438b3b14de0f0433e894704260c4c1fb85eb1c76188c01782c51676309c537867d110e0f044a3821306260fdc2f58e3b10ce21d4496944301ee12f47c8878f05ba0d2443d8f770b4a1ee243dc3c1110e2cec53783f70bd638ec162944301b6309c82e867d128e084c189862301ee12f47c883e510ea0ddc16e83490c9e0b847cf89650fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c8c28cc90dba43ac7d846578daa4ac44998cc91431067e9588c090bb21aac35e8f9d0cae0dac59384591f2e0624b5f819f093a14cc02e957d08a231f2364c5510b7e538c88992b127ba1544364447788ee35fa364d5cd2c163e8c24f8b2683eb16640fa40bf874a02fc3c546bda9c6444c95885d90d56183422c83be8d0b0c6c342469f9042201a342c195119d19c61c191eb129919861c08661090519ae38a8cdb0d9e0b64295463b8db629a2314c33d07c1097e21b862882171934085833303521d8431d80170192487c9bb830f2272329c308825f08aa002c364465f91d61ff231dc1a90c9a0ccc5c78a60891b0e040a18cc70aee15d44a8894b12aa21dc5e68b0f11d233d42348acd05aa1234759462988ee060a18fc67f19fd02f616890a08177050c18f80bb266e02f230ac1c7204111be2ec800b08dd181e2ec81f68bdb345c027459d8b3a270a2dfd5cd14e9139e01b8753242e139a2cec9c5137a272c4b58859130d166e19f8b328afb115c54e430b81060cc40d4830a8943128426e8a0f0a0512ce2ac84b284cf1764339425984b2099a294c1c50c7513a60d49161066633ec294830a877302141ad9619005109360408110847344e4572415d97ca324a093c5db0bba595202fc19d00bd039e8b48a64814b040c7bb408b806603ac052800d01ce022c1688bce8117039c05280eb0116013c7d09389093618a41dc92ff0d7a1e2a045c0e701d60574045855d1f42039c05280351a9614cc1dc802323e5022e07380570b12022c0658113139e38ec093418596222fe2093c9cd2a622bfc09389b924a227ea093d5310f2227244d0875b129a24ec1c08b3b0ff227b2065c0e7079e181c05280eb024e3e849c4849b0a6614ac1dc930325d6008c12691f301961062073d0950149037e71d8776814b029454e81330262037c7d040a5953a04cc075836901ce06143a9408b8266029404540df81d60d8c81f849f17ba037c01440a584720294110423988ae176c00684e9026603ac019901d05a20ee439685bf04710ee6006803304623e84299908309364bfc0879303077113a6075803327d613a47d081330a3214cc045849b094e00a4118810f2105022e9f5808b01cd146622b808b271113a607584e908ae2a74099903e89d34fac0758133207e1d44168872d0c9a08e649f861304be08e2050c0a1299112f6347868d187d12a672589cc88bf088c01443fd91ca0ff20bfc0ad02fe23520abc02f2bde59c42ac815708b9110e4e6875f127624e45ba8b0f17f6290492d8a36885f05ecb2a85db035d09e613c8b0c88170e947d18f9d25950ff65668d2b13350f1e8e38bc4878346944e443b783520cac15c864b22ce08441048375273a5a0c00b80c310190dd6195864b03520ae4108916707462b7c2ed93772caa005a1aac9bb0f22257405989ce869b083c10881c525b909a61a6895d016609a21a6c11b0a810d2e308843115b90ca63488a1e863315e472a42f18a66116422b904d270d0b5e0008b28853f192c5cc42579c821d5a11fc6a30c4504f6799877f0279086610c86bf2dd908663558f330bbe23ac33a87052426177c20541d7a0320a7a0d3c5d90b39066e0009008832344e42514167865a2eaa06ec0e525d5017e1958bb8807f017c01f85e50bce2a543a88671093e4c0c1b3405f80be206c01f849f094a4c0c413803880bf2a7416b84a708bd012e8dd802e8087183c0cf81a70c5500fe8b6845e8057129c54e400180ae2744000802b16760ddc021877b10ea0b74b288e5101e6017c11f400196760ddc05980430ef621d40e9800114be36d2000cb3b243a0ddc3bd84bd007e092444382c50fbe059c41a800080572cec0598043243a0ddc3bd84bd007e09241db8887058a27dc1e089472886058c07b87ff0fbe30fc48b88db0096223c76f802b03a615f2025c2490bda197c34f4043876e012c021803f110e2cec1bb921d0ef6092425e80dd0322251c0b1819b03a60654898865f007e2cec90e83770ef612f41248c3f00ae0b1416e888f1ea23b7c0eb419b967648741bb877b097a00fc16281670056223a0c8c03f167648741bb877b097a0924021804b01ba1f7c4408819016602a41f28875058a110c0b3832905da223c28c937c81bb02cc1db8a4b110e21d41bb8773058a0b741a480f10aee03dc6da8a27069a0c443e5815507762f42025c3e5110e21d459d8377058a1dec1e3804b0aee03dc6da834d07761e5a025cb3b243a0ddc3bd84bd007e092444382c50fbe20d40c880f303a6059c000c88f005600040b184e9069500ae01f8b3b243a09241bb877b097a1ffc43487fb10961f7c41a8887058a066c628821900960374015811d06e9064601f8b3b243a0ddc3bd84bd049230fc1e38043110e0b1416e85a50f96055402f81670322223c7258a8b0776251c0b18edf1eed010e01f83b70166221c43a8b3b06ee0b140218a4b12fa000c90e877b063a36dc67a8249097a1f7c3fd8355106a212c6198c51033624e40b18b0f06a2427406e404385e202cc34280f305722cec1bb877b243a19f401f8189163e207402185eb0c2a10fc21783fd0632095c22b84590c1e3bf400b85dd041608449c4840d03a23e9c14094b087fb03cc0e98b3b243a0ddc3bd84bd007e09244438875058a27fc4b884a91b760c7467a8c330b361f7c49c884b106a) (q (ReplayFast.packedGroup 6 0x6a481c92d30c22132489c94db08ae10cc3944127824e4dda005c00b016106f619b8dd8835b250c4748939161e09fa0c3c4190e6e10720a4c10b132902762ba8a7680b326f4005c00b005e156402c82dd0a8615643e287690292571c6e3400b80ae002c0ed40598016027402c417d8f8a193c3b4405980b2015c4e8800b1c7629bc4a58b0f12a223dc0308cb9021736444cb40619b2228ba02cc00b1c7629bc4a88a2d228e0274005c02f00b20184326800b0bb2010a030c02f0966272c02b89d1005e12cc4e486ed0d0249fc025405b8166226a02cc02f0966015c4e88485009726ec2ac96710a323d749f58a948083137c23940238a2a008c02580410bbe00ba020c04100b2016c19a80230ea21454017809d0bc61784b2a83b080b7012c4e2804100c2154c0118aa90a2a046c4dd85df0096027402b89d102fa38ec2e081ad00b5018602080231552145408d89bb0bbe012c04e805713a205f43768e3b0b82016483e81870b06016e79e8951235e27d44f5896f13161424030404b804614543b2402380b2010428a810b065e1f2402589c5021605f402c80410a2a06b43e4802f1686046c83e9595065e06f401185b500b506f657083a3093e57ea0d6c17d19a206b2011c30f060e008c89c41ad8a2a0164020907f065e05f44a8943906d62724a1885c51735061e71d89ef0b9e28c2085c0570a2a046c35b818702161dcc4e889c506061a4474e418782fa272a085c17d1396010402b805915522a9431f85150ee605f40858b7b11a60d2c0c489d1023626ec4b5898710b626f20bec0590a2a010417b802e82b708acb0041598cea4a243a14059808201643e48515035a056428a8057060101860f1806082b3056428a804100b21ae43e4802f023643643218e751376154c188815b1bda38ec377415b8bbe1bc458d8edb0b6239849358ad080b31454020805902b61f140be802f0bbe190c73a86f1067e3f3c0de417d808205f40adc515023601040ac89a102b6157c28a80572c0a0cf437a415b8a2a272c12e811b2a7e27144b5869100d6056a02cc9a10a2a015c4e880590dda09a202cc04100b205f628a8b55005d01660ac85150082015c4e8802f023601644dd89a1067e121456196a882b3010428a802f02b2046c4dd863f00ae27440be8b2d227d05f62eb863f055505d62eb863f167205f20acc0410efa145408d89bb005e015c4e881590f8a39d40c386cf02ea35d20c3c5d70c7e4d8c74481ed0695056628a811b00821df41de89bb0f62015c4e886f314c61dcc59d80b302b105d64ae80b31341038e0e681cf050e0a2454c404180ae0102029c5d702e9010628a89c3023626ec01789d10ae201040718f510e5615fa020c515030e270c3d886f3005e18fc08d89bb0bae27443b98571039238642dc895f12ba0dac1bb88cb1676501c3bb834f0082014c269832f109e0c220e4c5711c3225748d88b3b294a1dda0c3c9c30a2a15c401789c5030e038c0f74187830e14544e289c30ae207240f7cc231395072608d81ef1375061e4e289c30ae227440c3895511d2252c44289511196145408d86b71376072422688370a82427428f85270e9a14344de837104e107262b8895d1676061e28a877b005e046c1de80e31f2504265de958e81c3042432e4023a2de008c15e40b1939e02c44d087bb229e013a058c9cf0162273c3dd85ed138a013c4df80e10fd225aa0bec77d0c7e13ec15540e18f76157c3b6833b2b6206e402780e10f0e11146b68a7502a2409a051c0a306c504c6796907a8013152c098800881971d4c0658a9d07ba0d7a03dc753153a115c31f800b030d01e659980170b16163c45d80391f6a3f540e4807b067e4c9c03c4171850205f2004c0092cb605c210aca5d0eb107f616991b48083010431f83ab0bae046c39784cb188d07be3958f50833f0a541fd4181801607ba067c2d10c7e191c08d8753050a2db445b87670a6100fe27c8c6b2ba2124a001cc092562399488994e300060e9401f819f0d5629d435886b3010a06042058b95065a4dac0a7824d0322015429980cf086607f4048935f0f31060604286510cfa005c10a85330c021174219800d03fe0cac25183bf082e083c0c081d0877f1ceca768830842b02141878533062210fc221419f80060e943c540f1865a085201fc3a50039000e001802b872a00767d180e5208a00ac2f44003833e00fc00b92b1222630241f2801d1f3a3e8c3c580f10cfa000c5138a4b136a28f451989e30daa170c6358925124223dc4818b0f2ce6496c29c8793089639ea001c7571282249c32b8003077e26ca32bc9e113b23c2c4ee40038eae24ec5ba8939161e25044938875058a000c4be8a3b146242745cf831d0a42334c9728803089630fa001c003063a25d478589788007406c00186571dce287c510903d0e3e59cc27a8da08caf406c84e8b59100621ac634964903ad007673294e32562444c604801d0d7a5344206c3a7082210348eb43bf93563d14635419fa9c6274201fd4e322264ac460486c91396067c5298a2b148228743ab89411162340421f8533010229d401f9647077d067e60486c92562067c4da89af1e8a56844d4419f98121b240548657033e4ac46048ccb1466007435e419fa9c6444c9588c09147a28b435593dd033d195e958911307ca195c5108a3d0eae32d43f2893901fa) (ReplayFast.packedGroup 6 0x76005896b008a010c4e1805b003a272c0dc89350e56273c4d08023137e015c02c808b15a601e40438e8907ba0f44272835f08fd01e632380cd0bbe3b6ca7f843106bd01664e889bd13761adc801401d8086270c005896b008a01e44e78e45137a050c02d864709f216b447687eb003a158c8b0870100b1007603c89cf0bda0114021800b12d6270c27c8079139e39144de81430b5a238458787a513a2324c7cf89c91376177ca7f801d0f02088203cc71500b6010c4e180450c8e01e44e28691011e44f44e88cdb0d9e1bcc8ab807b0c6501e601189bf008a13a44d0800b0086270c02d8647002e015c4e8807906721d3c2eb8773016e032c1aa40b78bae1b3c744807b808213943cc407989f226844b589bd04ba050c1c085ad198e3a8447088ed0aea15dc1e291850fd6067a02dc6250f1e0114323805b139606e44e78023137e153c17080790bae0aa203cc1b9139e008c4df8043016d016e3c78043008a191c38a823b137e008c4e7804f019a210202cc11b11a9010e0228647001625ac0588057004627444df85590a0a13ec85d9161139626f418889a10086271453889570fd604dc0588381001625ac4e589c514e2254443b92db12962c3c47b869100ae274467282bf031e461453487db1e7611042f94043808a02c401189bf0c8e13ec00585d7002e010c02c861504b201e43154059808a191c0588023137e13ec2ac91611342015c4e8800b12d626f485d83110bae010c33e8a6f12ae1fac09b894b161e254443b83810a0a272c0e98529057e461453488490bd6156443c862b0a5e0b1c11b805d09e101160178045138602c402b855902fa1dcc30d80c70ec201644d04045938e016c3958045139601ec4e040e1815a273a03dc3b50c49016e005896b137a050c02d81b9139613e42d680572b6e238202dc0631382271c238800b002e25ac4de805b005e273c2ba857700ae27441da89cb0c9e01ec1998ab5138a06ec2e18e051a4e0d0453086eb0312125447b8bcd0bea14fc34e81d880f7271c4e7805713a20ed44e5800b12d626f40a189a104ba0e0475086b700f62714070889d12a2120c8f58a6e81c34fac43b8bcd2b3a1d3417582ed0312017448a8e5f0a6501ee1c08ea1078a0f0c2e18d2714d21254548819719c9018e017800b1175016e4e3805b0e56272c5c48624808b0ce4017854f008a2cca02dc00b12d626f40a1805b139e271c66385ab00ae0c0c1c088e113a2268458795f509162fea02dc00b12d606e402b80ad13a226f48cd8bfa8097008c4df40458c9e193419c8d33164a186a005c0e10aba016c0258763008a268400589bd164a483c3e380630c9a42ec30d4063827e012c03d863f138a01144d0800b137a03844c380631386016c3e389cb13921bcc18f413f80b601144d0800b137a1f1c4e5804b0ec603842ae8b25139e01ec31f89c50d22018c4e1920f13a2455c335407b80b6012c3b180e1008a268400589bd241e1f1c2ae8b2503f6186a022c35301c1002e1f2805b00961d8c070855d008a193432790bb138a272c4e3800b1386023c4e787a5111a0ebc4e84045809603842ae8a8524be261c16e804b00b603842ae89c500f606544e7920510e219f434e869b099e272c3d687c50c8627444e18045138d012e070855d00961dba03dc98700b606e44e2807b05ba497c1f289cb053a1e940ca817f01c21fd4329407b939627243798ffe80b703842ae805b1a26273a02dc0e10aba2f644d088ff130e399c4de8769027e271c0c08649139643a44e485d90c4a016c03d89ba830318944e280e10aba1da45ec89a11cce26f447f8987240a1a6c34e867d027e194c3618195138e06044e1876d06221e3c022c6611ea227044dd866d008a49ec543958a827f03842ae8bd9134223fc4c38e67137a04fc3b4418181c215745ec89a111fe261c73389bd0ed202c4005813f8c86272c31f8871138903864df8023139e02c40dc89c3139604fc0c089c501c21db42ab89c11046271c5d289bf0046273c058804f04d2453c4d040e1805e26fc01189cf0f7a26f43d28181138a06e44e580b10236013c4dd80e113a2270c4df84f9138250c47cf81e3087625844b1856f0ae6249c4748f5b09d906064df802309aa273a0bfc9bd134226ec35b953f06d904fe4df8023067a02c419a82691341012e19e8987067626f419a89a10aba1da40bf89cf027e015c4e887c5139621c44e2805b009505fe283817e827f15743b4833b00ae5734297852b02fe1f4409f8f5d0d8a11640d0413f827e27120bfc55d0a5e015c19e833b066a0c440dc804f059e16fc1b582212afa19b4a9f817f03022e04494426980ae046c4e880f3137504fe0dc89cf004626fc2ae8d3f13a20f841889211137a0cd44d083810ed204fc4c3819505f61a6c34e867d0bd606ec3e289c304d2271c3308f51138226ec2cc866d25da49ec543885084d32c6c0b88622827f193c314408f8bd61dcc38a813f0d221c542d289bd004626fc3b980570fa2023c4b581430482261c24c89a1105229ba120c4f90e6a24ac69d408f804626fc047835304810936472895112be34ac2d487770ef63e1c25b92e680ef129c2ef85331c5610c403b803883df1f5c2cb412589fe14043e594fd15c22cbc0928153170a1e7a0f6c3852bd9076e34b8b4a839f1c5c26880a70ef107361928f028393))) (q (q (ReplayFast.packedGroup 6 0x3ad40ca8c3f0e1241ec9c740b7a2d2116430983050a6502d6012855b010214d43fb845c81670abc33e80b18e7e16dc3a040ad85720a7a047c7cb09fe140401c8ae107a60ac4ada408b85720cac20d40878f6e2c5c2c983eb062501ee5a3954480f3406c40183da80ef2e7c1a1406385722eaa02cd4bb0149014e43582a080a31d6c49c8b5b06fa2a4a027ca0b141230f44f4404b95a60a0a024cfb50461011619581c880871bc43a0403f96de06b41fe40358cfa1b143778081029e4572017c5d703aa0c2c98c4023848a2a4200ed13905e9002e2be80fe8013170c5c6827522f5001e3128007139e06e44e580b10046021a003c0230012001c4e3800b0ee646b40dd801d0ab21f143b6802f0a8609ec5ed8156805f007400389c700461dcc8d680090ab206ec00586d11e9900764e180230012001c4e389c5003a261c005896b005e22ec4e0402f8026170c238834120d6349c37588f3104a22ac7c68c611f66012421f895f1fd61e5440190eb023e3dac05a4023800e271c00e8987001625ac02b89d10046270423883b5139641ac4558fb3087e42fc41f89c88047001c0314009805e001e003863f138a00744c38035139600244de804f001625ac2c188591385001e02780070046163c4e14023809e008c4df854f008600fc00e8987006a272c00489bd001625ac2d287350482011402c88a11542273c7ee80510e021ada011c03f006a272c00e8987001625ac0098009137a013c29b80070226008c4e780b10d7e270c4dd804b1056227c47380bb11de346440f836f1dc9012e01a89cb004602c44e184f9001625ac00489bd003a261c14e8013124e2d24458848f18d22f2424985f11389010e01f8035139600244de804f003a261c005896b16661dac3b789bf0aa6008c4e189cf0f4a1afc35b88591fba2714247889e807f00d44e5801d130e002c4b5801300125b7c4de804f13420cfc599876f137e154c03589c301de1eac415848f138900d6004804f003a002c0dc8643139e008c12a859b137d0026003804f0b1e270c00e8987001625ac00980350f7a1f1c4e789cb004613e44df854f0012268401f8889092500fe45680b300ed00d602780350372190c4e78ec9009500d60278007006600d400e803f138a18fc2eb82a723763b245988add00a626fc22d802302f2273c5de85a10e2100fe027803f0012010a01fc007009e163c4e1801d130e002c4b589a10f5626fc0f489cb007e256c03b404f800e00744c3800b009e02c402b8023137e14142ac89cb00f241f43e489a103d205d409681332c0a2714348819505f60dac6e2827906c9013e02b804f0e2a01ec4e7808b011e18fc02c862d007d022e05689c3023626f44e8801d130e002c045896a811f01ec4e789d1010e013a045c6b727f2387a043c71513860074005859d0f7a39944e48aa11a0901ee4e8804f1386001c03d89c50d22008c4df8113003a261c005896b19b61b6c36e86d71006022c7f989ba80f7008c4df804f0e2a01144e889c3003a18fc2eb9501139201ec19781f722ce1bfc46982d1008211ba03dc01d009e270c4e88715004626fca8089c90bae18fc022800700663d4431889bb1d76072c1e784592606363a027c007003a272c0dc89cf04aa008c4df804f1ea201de04589ba809f001c00e800b0f5a230437c83d5067d001e0278007008726fc01180e0800f14540278043139600744c3800b00ee26840f4803f010e271400389c303e200744c381950d220bec1c48387001625ac77b88fb155a22cc4a98fdf1dfd001e021804f00ee00fc00e8987001607a44d089cb010e27144ad89bb12d6004c27c800711663bfc248843f08ca01ec2ef891329fd021e021804f00ee00fc4d089cb003a261c005896b002618fc2eb8175138613e4043854f054e0e841f78465092222b400094ff1375021e02189cb00ee013c0ba89c309f2002c4b585d70c7e00fc00e898703d226840098631036e3aec21f84570926315c45688b51162133459d885f11ce42ac0f38293027100fe4d089cb003a261c005896b0026273c05887bd1cca270c4e486f3063e271431f85d71d9218c475d843f08b200fc593878880ef013c07080431396013c36889c309f2002c4b5832f003a261c00980770c7e175c8b386f7118e27442328491115622c44578b0f230a239c4928acd07e604e203bc043009e1b444e1832f003a002c45b807b23961d4c15d9139094e2bdc03b407b93962724a80862480130cbc00e800b0a9e3f4400488b704a5013e021804f00f302c401189bf137a272c00e898700f218fc4e28871134259c413d80cf2a5d01e6005801d0162008c4df85590ede0cfc13d8b6d05f21d4a02dcb6d0ea5013e0278043003a002c2ce404f808601144e7801d0c7e086402740598c7e007402289cf04321bcc4e589bd001625ac4e1801d00b2261a022c9c3003a002cb6f89bd1396261c4b58023137e011431f85d7002613e438186cf00b31d5410240459386272c04789c48087007400581b90c862b4c4e78023137e01140dd85df16363b6c0b8825500b20cfc59989c10082045402140598c862c6c0b88edb0bbe34c42a7804115a101160dc89cf004626fc321801d00160b043d485d71d120a0c2a78ebb09ce522a021c1b9003a261c00581e91342273c01189bf0a0a270c4b589bd067e29bc460848d13a1) (ReplayFast.packedGroup 6 0x27244e0927b1761021e0f3831100ca0a1c14282b90eae24e45878687083101964e2806513960324604828680cb0dac0f389c5050e01943ab893b167606cc1ca89bb03ce26844e18757128623a449c8b0f063a0a1c1f28bb51f6e18945ac909d02d90196032871503f6079c14380ab010e03864e8875712722c3c8898e188157079c1b58341138901961b581e7138a019409789cb06820a1c1ca953f138e170c0f3845113420a1c05589c10eae24ec5ba817b138603844df80031d86402c4e440ab938e11c44648537138e079c1439431000602aa0bdc1e70b1a332c4e8412f938a01944e385c303ce114414383e5050a0c4438a82b901923e940de8b27074e13ac26284c723ae1b3c008905108e2270476189bf089a124c45688ab16ea2bac5748d950c3d03264e7836b03ce2684143875704ae24ec4e48b3b00021de44dd867d2606127c2b680eb06b24bb433b4065938a079c2288285050e0c44032812f02aa052c0a7841307fe103c4e180c915a621742638b7306b904be03289c503ce11441428287025e270c0bd80c915160eec142828705720dac0f38757127624e459d8b0f03c61374593867d234d078e14282870572131c36786f90f262742064c1e7002211444e5875709f2250445880c882f7079c00884510eae24ec4a088b102f6272c27c80c9892610fc22689bf0a660324295417b850e10441b581e713421f044e7800104ae26ec4e484bf260504be4e281e7050a0a1c188812f055a071c10492dd02f607cc0f182a483e700cc01b8ada83c70a1c14282ad006600dc1b581e70f8610044e7828d04ae2722097c36b03ce2714143812f0f861f2c4e7833f139504be0f38285050e04bc17d82b91bae458a097c1e713960dac4e2875712762cec09781b39b02273a097c1e7050e019414283a7072a021c09781b303f20a940f981e70eae250449381e283f304cc1f141e3850e021c4e889cb050a0c44104828f2226272455086d30e3d04be1438285038a178c0439113025d01961b589c5050a0a1c188874f069a0a3c15c82b3081e272c1a283a900ca07142f1820d0312366c0f189c303ce0a1c38c91131391078e0f389cb0eae13e438c89411392249c0f14065850e27141b581e713960d141ca83a9045e01944e1875709f21c4c4a08aa1124e177c0f1c7210d9e4b12032c287138a0dac0f389cb068a0e544dd953f08a20c4481089c103f2156c4df943103ce26842c889d10856428c5f381e300ca3cec7c741f983f2035a1a2c1e70683273c19fc69121190cf600089ba837b1f0415c913b0d762dcc59381bc867701542b6433984b21e1a19ac5e108f610f2056c7cb01590cce31e85fe863f174418f432f969e2a52192c4371e090c7e2e98a8286072a7401c88731f6a0c0a0f4c2b903d20412023ca950f16176c02392fe85132b4c1449338843b204431e831326063bf418f83cf079a2b4c909821d09b235c4204873c863f18f41898a9d1dfa36cc1898a9d0bae197c1b1800f03550c5e2ee8d5c8427084c05e431584de3d4a189c5db08ae18320bbca952991041e1848307020e05da181ca9506d105de1b08a6502ed01a62b980688603172c871939285fb172c3708b0685f7114428b8284854b0c4484384508477296c0f3404b970a012a0ebc55b0475007e0eb82a48037006c00f42f9858e2bd20a0c5770281097e23d825e805f190401742f787a20f62178c5e1001a11ec463425f8bca097a170c03707e10b6e3b98cba809f44e40274137862a04da169c31705b508ee3df88f8840b11b4102417382e608ea0ccc64b03310b3e1928c0085830c5c3cb42bd86561dd210cd1dd04310abe2f284768557175c17e42a98bc24d2a153c75112610a862608434853f0cac39942958bbe32920d8c5df03610a0e37c8282834f1abc0d342938bae161a130c757196a1f9449d8939128615dc2ba8b3b161e23a48558acd21d63ca2011c4f9028a20e441d87f3002a4b042498fb104c21b6401140978eae11c449c8bcb1ff2025c37486eb0d3d0236526808d04750a263a0873d056209020d7c5df0c65013e0148ac115c63a5c0d74007800e013a143c0072a610a1600384a88503001c992427f800e51a213dc007197909e600393dc84eb001c2b04271800e0d1a134c007144d097600389f684b3001c3e94255800e2912129c0070689093e0038a4a848b001c3e64241800e1f3a11dc00714a1088600385668433001c50c420b800e1592102c007141107ee003865083ef001c51941f1800e19620f5c0070ca907a61058337002d079e00389cc83b30b54566880282830e140a08cc68083010431941d5800e4c644e640a3953a028a0e4c323130506ee297952f0a5505de0bb824e827704ec1e283f483730d6c0d041b78b5207aca5d8c3e834314cc17884590c1655ca0cfc3170eb624e458782d501fd060635185d90cea19cc26b938282ff179c904417d98ca06fc0b48005096102661bf8c4925b602620bacaff1f3d055e3a485ef17d904fe041947c82371e2c1b585d4822b176c5d1402d805a1e4207fc93b12722cec58787f90f2103be7218e5a81c311342e1875709f2323c669893b128206540cb818f116218dc249859f1dca4d9a067c67309ae1d02066c38f05a20c34184832b035d00f601e87da819715d43468ccc818f1a3c1bc894c81771d6c49d88751676)) (q (ReplayFast.packedGroup 6 0x401a02ac1b900aa1a943c592ff0367127c974410d836603ac976405583ce274404380b5050e1d6c49c81b903ae2dcc16f81f70a5e14cc11093891efe04340758a95214e2a5c58780550502563c322824e83ef02d40eb82df06d6021c0fb80a900ba0a1c111424f838a18e2111c75b12722f2c587893b10ea27245f38b79159a1b944d082ed0e9a0b244de89c1078a351429d41f78442590a0ebc0e5271214cc2958081044106e60dc80b504b2326c5c141b9816a09644e887ed0372021c05a82870eb624e458782590fda0c120dcc24f03ee09547678268816b015c05a41a1810e268205ac1a103ae079c0d0855b010e008c0dc80b51f3a0dac601953f044626e47b28466844706842ad81b9016a300c0438f9d1ada1aac2ec86fd0ab6008c997810f2afa088c33a86cf100902d64e8808700461d6449c8b0f0372068470f855b016a1fdc3f68fa314ea4bfc24f829722da55f20dcc1a10ab606e46019286837327440d0855b0a5610fc9e241a183424bd40f386b7010e008c17d41a183ce021c011875b12722c3c0d081b9051a3e720dcc08700461d6c49c8b0f03720a361468afc8373068404380230eb624e458787871f462bf48228fd926a9068604380230eb624e40d0828d0d6e2c3c0dc41a183421e1c3c586c1054a16cc55342a5a7124d520d0c08728b224e458781a1051a1adc0dcc1b913a10a3697f82a5158a411c5cb41a1810e1e1c3c5828d0d6e0682146c3df03420eec1468fab052d06860d089c8860b38644e841a1a8b224e458789d12182272a043c057010e079c0d0839b25c10bee5af89d085d32c2c2fd42df86722dcc3c542ad85be2e9a0d0c05703421e2c8a786a504b23e8c04282968343015c0d081e7010e122480989d08373272c86089c8834306840f387870f1619f40dc8a37149252e421f82e883730ab40d0878b0f0e09645b9808504ba1c9439881e7010e09fc0dc8fd906090ab6156936b05f61534295878b224210c445442fba0b2021498242ad83ce068404387870f16096433e82ad16e61aec3988725087e3f6422e80ed05f60c16822875b2db624e217dca3719a629020d0c78703420962174c27f055b14cc29580850a9a0ab20dcc0830a6644842188dfa83431ad4ab981a103721e2c0128027060a38d2173d2ed25c50b7e3c382ad96e6096212ec2210a5d021e02b89d103aa0c44156900506220754156825d1376021c7cf42c18d6e2f9a156c39b22a508ee11d8a5d04b90a9614b8fab0ada13049aa42978b6614ba0a2c14508b2509a087c0290a5e043c3c5428f804e00947d18a750bbe0e54077428d8ada2b2c1b2428582a6101c66142678cce1994372849684af005c103420da2724c4ca4a42098ea2179c2f2889883e75afca0f41e389020c220dec38f1ba6441c845803901d62d920d9c0e526a638bc54a41838a3623420bdc51b0ce505b624f818281df374c24f92b90ada04b407741458bae33ca09ad5772c39028e88385df02fe19cc25284a7093e422c01c9303014504be36e863a823b1e4437185a8823317cc2fd85c9048e5602077c039261a06c2062c14f00e703942b4811116c201ca056c2431b42007c631844b10da172406285fa80cb13e401a87570e261b748d9893b0aee15d459d8da104861de201ac757161231aa011c625050a019401189cb0c960a1c15c80ad0b4a00d407786cf0e8204744e385d702323ae208ec0ad0b4a00d414280650046272c3258287057203bc367874109ae1b7c13389c8823300d414280650046272c3258287057203bc36784db0e8103be66481e6806b008c4e5806503ce03bc056828708a22fac33e85a5139e00d453d40ad83ce03bc4e7828500ca008c4e5828705722684228831113860b045d580ad07764c0c4dd800112ba1e52077c0650046272c14383e51f4a439a011c1e7004604d2043cbe503cd008e0328287010e301c032808703ce268418e828503a60a1c1f289c30eae13e44a089391286249c4588b0f11d232d45da80fd0232051401194d51076271c4e887f30c82175c64980151392124c3559182810f079c4d0831d050e0f944e780870193270c0f382610c49021e0f389cf07762684228828707ca0a1418881550eae24ec49c8b3b00022c3c4dd8087083a10643db82ad13a21e4456686db178a044c9394087939e1c54032828706d64c0c3bc867d29e6176402b849f13a23244339406583ce268422882870622271403280871396015c4e880ef02aa03241dd841d08321f0c14789cf025e273c34881e70eae1c4c49d8939128613d45ba8b3b161e06cc56682e905ce0b7c1c48f310bea30fc08e811f0e92200483d413580ae2f9c4e8412f83ce2fac75a40ef83ce021c4e5805713a201944e289a1063a0a1c18889c30eae24e4587879501570eec05540c980ae27445f381e681571d5c4a188e91282249c27c83e5196a2ed409a80fd0232106414787130e421a5434986dd01dd021e3128087050e079c228814f019227140f3845106220194143828505721d5c49d878d139e2dd459d812f151a02aa097c9a10cfa371c3bc89c905ce4692064d63903cd02ae4e281e708a20c440328287050a0ae45d589c30eae24ec4d0878d139e00044dd894311d224e4587831d167636ec1f296131d6a2a4441c8297187e224c2d68be7159a13ac1e58741023e19144e38d91193e) (ReplayFast.packedGroup 6 0x24ec5ba804729a20e943c381cd13821e2c7d1867d0d6602146fb8533082a10fc08885f30386036c3a4874b1e5a024c02641e58ea607c404441cd97f601b60f8806c817f272c05f802b00d638f402389c513921d6449d8be51216430436983bb04262b5209ec991132e1b4c33f8034817f272c0358e4d12762dd401589c5010327245d989a080d704f43ab893b16ea0204035875712722c3c5fd80bf008d01ae09e875712762dd458f801700d619f40e681fb008e3994206878a839b04f43ab893b163e2dd4035867d008e1e2c1478b2680d701ac4df41bb894e097c21e406b938a26844b5806b20e1065e71194c8827b529c09e80230eb624e45878197039a100c34380470006177c0dd8599214e21049a18ba92121073601594a683873cec2f9419781c208840dd802b8056011a09ec047294e04ee05f800281c303840234109808e0e9490d410784e6073205ac397008d026e49c8b0f1c2d020604089c4808f015c023406d8bbe02243a9405585a209c4083404780aa02d4023806d0276042404d89bb1ea2192cb7741098bb21a948a7813d02123802036c06d03cd04ee05a80470d4a06cc02391d9016901b64e889bd03ca015404d813b050e1d6c49c8b0f127621d458f89c305aa26fc3ca89c7078626845cf880714d2271403685c304523cd478e888f032e070c0fb41e582760a1c3ad8939161e079435b879483cb011c05a86a50de2177c339849f26a604348838a9d25fe2da41b1413b816a011c09d9004831b0634647413b8d4a2e9a023c1e7008e2722043cd9113e1011e4e88047010e0a1c8d540878eae24e45878047010e02d435a89c70dbe2e9c2a04047827602d404386b51f7a18f42eb8b19031210fc11682870eb624ec49c8b0f179608ec33481790b3221040f28e1f15a60f44023893e847726f443a8b1f050e0b543c88acd138226843728f0f169a09f46a2422d816a1ad4149823b0eb624e45878ba71c3d021e04381e684471434285893b16ea4444574421f8b8a1a2c10f408793a2021cae441c3888e46a2043c9bd138a070c043813a843f064c2fa40878eae27244a188e9225a24e45878941116224ec58f8b75016a171470f821f13421734043421f85762e9c1cd8b7301ca370205ac1e7016a026c12c8b21043d01b6784806c843f26f45f289cb02761d5c49d89c513a2070c10f8287045a268210fc0b5013609648a741c38136270a05ac0b503cd05f64858b750386313205ac757139602d44e88939161e05f405a953b13a1070e25685a6816b026c12c92fb013609e404d80550cfa0f7c10f89d1016a0a1c1a4875b138a24e45878941124e24ec485828713a2088c0e189f31b9e27d20e1c939161e24ec0e189c3045b2dd443a82d3163e0afc16a8b59045229a478e8f3500d9070e49d8b75148617140e1422393a226b44d989b1134a3d0c644866516b2430416a829b02c60c5205ac0b5140d087e04d839b055907662268b228137079c04d89d0836f28142e28a00813706dc011875b12723c7c97a809a836f122404d41a187f2479c1fa416b82d606fa0bec6d30a8102d605a8a048137026c0f3410f8d9e4d4a079c5c30459026e4e8809b137900f65e5850908d23c3c21582cb0079026e04d810f17ce03cc35b410f93962f9c2c183c3078a01543ab810f027624e44a0892712762c7c02a89c5138250c422691852ad2200c44582b6827701544df410f8eae24e45e5893b16ea1b6c0978803137e27144e09431089a10acab48f2d1116043a08dd0eb07f1043e79d8c348213127cab940f38bb21aac2c2878b026a127c97f40b5850e373c3ac409babb6079a043d0a3191e0b9421540819396272480b89be80ab079c02b80810212274c05a89fb010e2694143875b12722c3c84e8941120a24ec485887501e6074c162805501361ad432581b70f1627c41b58521173e0bac4038a690312214c4528f330c1e27cc2e086df02f9020608481a100aa026c35a81d9010e02d414385eb0f160dac6b680810eb224ec4a08945021e21d444389050fd6279c9f08bbf1482310478681d30c96046c0c48f331dea4e24524802901b60c0417e823706a2201c0b190ca821f021c05a81d90342042402a809b0d6a1e2c1b58081027635b449c8945161e1fac2cc884129564bb42ec8675043e043c2a888d482770a1c3ad893b128224e44a28875120a2c3c5e587eb02763e7c4ee89d72dfa327c2388c2f1ff611a43a485110dd218846a290e5012907de16390f48213068402a809b0d6a076404382870f164bfc22c811b05861d6c49c8b0f021227420ecc055013606dc02a86b510224c020dbc63d0d6a0c4c7de88110bae1e2c622825b1dea043c31186f1214e398431c409b816a015412c938480ab015c02a409980ba1a12040c0b5138501564e881e70582274405a80550b32210404c808103cd02663f6822b04b20b9c352849f2601020604380b5050e01542ca85990eb624e458780810a663f648249389208a096416f8b73073a0d5c7bf8753152a026ca8c958e810302d402a8087050e1d6c49c8b0f1386268404c8ec301020b7c97f84532afa378cac740999082098c29b89c51392021c143875b12722c3c3c886e50b8a250c41688e9127621d45ba85150ee61c3c4de82d503b2201c4b588d9036e208449e84f30132160202ac9d103ce015404381b9850e)))) (q (q (q (ReplayFast.packedGroup 6 0xf44d080471396037432282b901c2010c07c875b12762cec6dd96131d6a00044858b750dde30fc062886108c22724a9385c5234a00ac22084ad0cc6063c13386e7042d03e603385150eb224ec59d8707167e031451140e18eb624ec59d800101f20384b098109138103864e180dd9396011c03380e10b0616941f285150eb2333449d893916ea2cec0008b0f0ef2024c3a489c1159a1d6449c8bcb161e471c5ad8bc50f2900f601e89c481b72f2c58791c7282900f600183e51342185c01e80db149a26645128759032a24ec4a0893912862dd459d8b49161e23a49368eb5021a36ec1358c3f0ffe246c437802d022a403a06dc03d1ea2268406d804700ce1d6c49d8b3b01f2242c43a8b75129a0e241c3810d0ffe008443488bd01ba0ba4644843f0e96492a06ec195031e498409880c5818a21043538dc7079a08ac06e41319b9a265c2f784410056099c24b82170dce2b3a07cc67d1c7603144dd40db807a3d441f289a10c2e019c28a875b1276250449c894316ea2cec5a48b0f11d203e475a80db0eee1de4081810d014a30fc3ff8109123621bc4c7819524da403c135802d022b004c794410dac2642bc4c841098eb624ec59d87790eee040c75a893917962c3c43a8b75187e1fec23481f7021217d409882ee82132de43ca8277031e317c8e38f3081b71d6c49d8b3b1d6a24e45878941169221d45b783e50c2e019c28a867d1c761a6c37880a313b2262469587ff10aa21bc06d40f9800600f43ad893917962c3c49d88751ea2268430b93ef14361e44566879501f205cc3a485c5238e2d6c48f40f980061b3c4f283e50cfa028c52386890dca0e343a683c6807b268401e800300ce16944d08515149a5a144cc8759032a24ec5ba8b3b10ea1c1c75a90af148601cc33e8777013302fc7bb4073814616249a1403d80ce14543ac893b1676011c00080990eee1d6449d8b3b1d6a00045ba87cb0b4a2534049836b014a1704255844b215e37344c486f1044a00a40a9858500e60fa4129803c8133019c33e8e3b0bbe1bc433980a31fb22624299953f013103c638389f2808719f471d80430de212fc73f81ae81c3191433e8e3b0de24a7206dc19504d60a8c0f081c11c720be205fc10102060bca049c1030bea52ec39c406783ce26fc01189c513421d6c49d8b1f167621d40238eb500ce02fc04940678eb624ec3a5874d00cd02fe3a485c9017d031637880a2817f171c18c8a8302ae0bba033cb75163e2cec114888f1d6a3aac16490672946148a00ac7571282241449c8b0f23f22e7c49d8b3b1d6a22c423880670a1e14445c6874d016a0d0c40182cd1d8e02ac3f7831d002902d65f3811f193d02ae1c48af11875019e3ab8941120a24e458791f9173e24ec59d8eb5179621d48518e79238e0b2482783430a7a00246a281950636019a04dc0e51b8e0432049c75d127608a43ab893b16763ad45ba85a3089e30fc76f90a30592419c40a91a88113191414a902080a31d6c49c8bcb161e471c028408193820df423e95c3137901ae4a68381137901a62538334808f000c4e7403da11600e40a6841c80571b945bc4003808e30240f380570005006e078941902f207fa008c4571f4d000e4e894a7008e020401e89cb003600ac011800300d20384a688047066e00ac35587830bb25bbc3ad89411162270c27c801100d63e72008c01104021ebc2494003803600f402380031f3a2c9c22c849f133901ae0238b27074e1044af4849f1cc25afc1034069939601a471e875b12722c3c70c804700d602061d28f9d003501ae0348e3d0eb624e45878e1700d203847a8802b137501a600d80e1008e01a41d280b5021206a49ce913900d65424040916f004a55cc4e1867d006902061d6811480d7042489c8047074a4e740018b9d22dd01a601e802300361d6c49c8b0f17f6000c320802b2ddd000e3558047028a000a026c405087100f601190128037272c4e294a70036013401e80a900d6020403487571276250449c8b75163e22c45878b59137626fc80d909d089a13e4534880309261fbc00a839103be3b947934069808e0cb41d29419010603c4104800300d244e46fb920d03e24afc3598679011240a2040c06b0036013401e80a90eb224ec4a0893912862dd458f88b1161e23a40408b59137626fc80d909d089a13e4534880309261fbc00a83911dca36c429385af01f2222a040c047065a0e94a0c80f10412000c0348179039a07c490681ff118e40a433c406b81c2270a034c13b008d0136011875912722c3c70c80e1007a006c4e194d1008e02a4011875912722c3c3ca833717f60a3c59380aa807b272c4e2803d0036011c026806b065a0b447278e3317fa062402e871900d22812035ce4d12762dd4040404d8036011c19b804d05a2393c7198bfd031226fc02e8069991e1d24215404d807a008c04d8758807b006c070803d14ea09e201ec047072a031200dc9c5139602fc00d806b1c7a1d6449d8939161e2d644e489bb21822adc0be401b93962714070806b017e534471e875912722c3c4dd89c3203642745ac8a69009a26fc00d803d1381006e71e875912722c3c5ac909d203629a44b5898712822414493893b163e2dd403689c70daa170c58a8b8b031a13dc00d8f3500d239ea026c0e100d638f43ac8939161e02fc4dd8b59213a406c534896b1796) (ReplayFast.packedGroup 6 0xc2d2872718da019200fc0030a2a16943ac893b16ea1c1c000870d16763ad449c8b0f1282249c0e98a3b148228e49c0869119c22e1c3bc81031eee024c7ed84ab0b823be439186cf003e252443584a7094a41ec8458a990075005601e803500ce005402989d10eb224e4587893b0e2a074c2d2851500622694000870713a627cc2c4809b0ada1614253879500722a740ad40318eb224e45878941120a47e449d90ad0b862dd459d8089128a1fac01890eb078a473454781a080632e7c8fc807700620e144378f7d1875014e01089c6802b00f401a87cb0572014c03980151372160c50e875d12762504000890513ce2e442c4809b0d9e01aa00ac07300a600d415c87cb0e2a00f42d287591276160c4d0800100e2170c00a89d681131a743bc82470be901ce029803505721f2c01e8021135e1d6449d800113ba01c62c4809b25da01ae2b685bb0b0a127c4234053807a38ec0108d4f0b4a019c28a8053199a1d6449d8b7516762b9ca5d87b30ef1014e01e802100ce14544d78a390eb224ec2d28706807b000c01089b7006a160c0018a55007a014c3638b7880a7000c50d865b147e170c3ac8939161e25044828b9f23f224ec43a8b7503a61c5405780b50fc2201c48c885322f605ac0c791fb0bee12ec97286a0807b000c52a948516f100d64d08035008e00842d280670a2a1d6449d8b75167621d475a803d133e0654857805313f6026461340538eb224ec5ba8a41133e06545b1806b149d00f600180670a2a00842d28047006a26843ac893b16ea2cec43a803d00a631b44cc8195160a10fc0388d7d0e4d01c6636807080a73ad451d899519c206548578098807b00843ac893b128a1fac49c8b0f12822414033803d138e160c5cf91f90e2a2cec75a85a500a60654039855b1b8601dc03289eb026e25ca029cb3b1d6a262c16a8c270686200c02981ec80e72dd40ca8889160900f62c187150eb224ec49c8b0f12822d242d2803d0b8601cc00a898e80e71d6449d8941169224e45878b75007a01ae3e58cb90cfa07ac03540718b4a0192035c58925da1cfc2c288c280cb170c00a403d87ca1c5459d8eb500022dd428a899513ba284c0ca90af04d6162497690fd1b86042454887fb0cfa21b440b81f702fe4d4c1518685007638e40384035808e00842d280670a2a00d471d8d4f0eb2421449d8707132d00d601089b9005b4a7c5bc402180ae274401689a100ce011c01e81d300e6008401a8a1f0eb224ec4a08939167600044938b0f215636ec4ed8b5909f2473c05d8ccd14de31a42ba8da0806b26840168047007a01cc0e993810d2201944e1402180061c5428a945f0042287c78d8034804333843ac806b0aea24ec49c857716762c3c8558b59004222f40be89c880e7271400180730bbe169401e81d3008e00b438a89a100ce14549c0869119c21d6449d894112722dd459d8927161e42ac3bc8093071202947ed84ab09723be439185fb0d9e1b7436d801f0312252443584a7094a200c83d81130076546437740738b4a011c01687151342019c28a806b1e36000c38a945f0eb2333481e893b096a2cec85580a5287101ae3ac893b0e0e272201ec047005a1c544d084850eb224ec4a0893912862cec4938b0f11d242ac01e80730112264c50f89db1b762d6427c8e7d01761ddc2ba806a817719f434b8a930226586a044c03d134200b4023875912762cec8558b7500ce14549c0869119c204343bc80a50712019405d826080e7000c01e89a1005a011c3ac893b167625044938b750e2a517c06880df0aea3b2c3ac8939161e2d6449d8b3b1b7642ac4a188e912822d2409e819504d601ae54984f9292500f6001804700ce00b438a89a10a2a169401e85df00d6129c2c2856d0b124d0c01c86730cf6089c115922a80d7000c2ef85a50eb224ec59d90ab0e2a121403989db0b122a749a1961b0cfa29bc666877913de0294255806a80e7000c2ef85a50eb224ec59d90ab16ea1c54242869119c203143bc80a5095612d4857903d13121b3c0398a9d00d7252436684a521162a6a01ec0030eb224ec59d90ab16ea1c54033851528be50e406f8389014a3f6c25c903d1b9a3c6a016c625138a272c001802d007a268432280470112090403585df0de2038433e80f105c22102078c75b1276270c59d961314de04244f540e18e7a135c339406b9c7601aa059c6b716bd022632289a10166162456980e10bbe010c0448dc70083010482240e18b4a019c28a8e3b0eb6253449d838101e102ce32283bd2c5a1bc435b85890b0a3a7405980388157000c4fc89e5030a3e7a016c003007a26840168a35146227bc9288003146a02ac12080dc8157000c51a8e3b0cfa264c021819b13b500b6001803d134200b45269685133227d43ac81950702481449d8939187619f471d869d0d3621d45e580bf220e3d5c17587fb108246a40fb8425142d00b6001803d00ce268430b85150156090402380dd0eb20314666893b128224e44a1894d0aea15dc5ba887516922c3c4748381070e262c61f819524da09ac842891b20f600b43848f2881bb19f471d85df0de219d433984d71da20562055c5a51342019c28a8047015603163ac8ccd12762dd459d8a6f1d6a1de44c590af014902ae03385a50a2a19f471d869d0d36010c1de953f187602ac7bb40439ba6441cb0e403d938a)) (q (ReplayFast.packedGroup 6 0xf9c4d2404d8eb624ec59d8b6f127226fc2b88f550101003e3128015000220442eb8199001601343ad8939161e401c00781d6809b00542eb802c8017270c0058046805b452c420400b802a0004005805300de019431e85d70eb624ec59d8071005a283408689b914921e14615877b0eee1a34171824b063e223a016c75b07ca00b402689a6805b0f943ad80872af600b2043ca05022e2852038cbe105e2422c2cc830280df1bc435180a280cb002c00a8001007a014c136821d03ae1b12029c00b0eb60524946403d847e23ac77d400b8002002c4e880150eb6250c4748939161e0ae431e89bf0ae201c4914400b8572005400085d71022066400a88110c7a175c0058021208a075c19281f480431d6c0a489a0801718f42eb86f1019d00060f3800b007a000401d8a2b000f04344dc8c3d13f500064e18715002a17ac0058001007a001c7a88047004226ea003c00713fd00f6000800b002a17ac38a83e500a62904506803b145604344dc899f0eb6168c49d89411286333461d8b1f16922414474824b108a00f452480cb201a4e5425e8a911dbe3b8443684ee80a7270c023800b00023d444df875b16de0f9400a85712452093449d8b3b0ae21dec125894311d217ac6dd803d07ca014a000c1e713a2270c38a80150016021c00085eb000e011c010c75b128623a449c8b0f12762cec58f80150bd61c542b89229035a1dec41b824b004226bc4d291c52dfa0dcc4019131102612ec8f4851f0a4e050c037402192762cec2b8877b049624e4587894311d220dc0d68b1f12160d24868880b108a27c403293bd2546172c36f802080cb250c474803d8e2a196c89884b70b51001e3ad89450fd624e4587893b10ea2cec4d38065140627a400393b31b762e7c1c0819f2dfa0b542ba88032262204c3388249028648e2000c03d0eb624ec59d80a100020584055400180ca00044ea4087801626fc4e180150c961d6c023894311d224e4587893b16760ae48f8857100e319f408e405392762cec2b8877b12722c3c4a188e9106e06b458f890b108a271c4e485cb0dbe43fc010d00d00422f14285846104de12c2026c117135100f64d5803d05ae2762016c1ad01fd002e00581e6804336ec04e81588017002c4e8400f80ce003a005c00b002a1d640338939161e5714007cc910301002e4e8800f0eb624e458783e500163d44026802d0042014a016c00b1ea2003c4e183e50eb6013449c871500422d5c016875b127201c449d8b3b1b76250c474893917962c3c4a08b49142628e44ca8acd1d823f8407f8c3f1522036c875811f18be21b42d6853f0316121c8074071961e042c6c88a1508e202d48358096809b24e458789dd13ae1e545668b9f016a2f12007c9d100163d443ac89bb07265712005c015009a019c00589b916f21b3c0c0929e8017003c3ad893b10ea2cec02680150c9601c401d89fb00020e0453789e70cfa0c5c189800b152a15b427087a10fce04cc08a94c880e3011c3ad8939161e0134033801500e2270c0598087033e2722059c64b0d462ef41898a9c80e31e44a5586cf0301014e0298d9100e1021e04389f2814326940ba89a2801f274400a804d00ce02cc07a845908ae003c0b7845908ae003c32584dd056a056c014400f953a192c2ec86a301c2066418b92ed001e550405040f58c9603d476195c528b101364d0804d008d033e35180ce809b00540ab817908b2115c54e8bbd02de01320bcc0150c9603d40b9d1ab13a105be362815b81ca4e22026ca9d26060ae4325831709ba2a541b38a6506c657c4026823082b33f8461f41578eb6052619e893a828b177c2c48585007208ac68a81b0802b00540f3400380060a22046c0030119001e0018006827b000c267413b8006138a09bc00305b104c600188d68243000c54040d58006035208ac0030241043600185488213000c39340f9800655fa078c003040903460018e1c818b000c5bf40bf800634e205dc0031ec502be00192de8133000c829407380062522038c003148d01ae001824480cf000c12040658006282a029c003147d00f60018a288077000c52a403580061b2a010c09b02de016404d930306c62d8454e4015938a015c0108015003f000c30d40158042271c00f801513a2000c3ac8939161e2504482893b16762dd42e18035136e26ac4d2808905aa187403b4035808e1c5401a8759127621d459d8dbb071227b461d8031032a02fa01ac75912762cec2e18b75011224e45878941120a01dc16a89bc803f011c02989a113a21d6449d80010b862dd459d8089128623a449c8b0f1282241443a801500ce145485691f9138636ec03b87fb0ffe1f7c61f90eb102e214c43487951b22086c08f803b0a6e00f401a89bb0a26007c0df8e3b1ad23c5492d401f8a6e1d6449c8b0f0f2a0eec28a8513013601640df93031ad20d8c2168751003e203a01ac74d0d0a00d49be403d802a1d64010893b16ea170c59d8089215a24e45878941120a47e44e18dbb0ff6214c44781f7007a074c0b5846b1ad100f61618795077654fc01e809b0c4e016635381b2807b38ec84281488077327c4e04035832a2024582870908521f6200fcb791cd61b3ca90803a802b015c00185a50042019c28a8035007a0054551801f00b2019452740598b861d6449d8b3b1d6a2dd43488ce100b21de2032c01f0b06) (ReplayFast.packedGroup 6 0x6e00e801b1c761d6449d8b3b0ef233348d7804b13f5021e70f89e68103059c039c2b1076501a62fe8e1080cb000404192cb283214cc7ec932c803b30a41f2801b1c76037c3bc875912762dd400e89d10097006c4e489c506f21d6449c8b0f12762dd408185c5297642740158c3f19da012a00ece3b01be1de408189df13b61714a5d808680371d6449d8b3b0036007433e851c803b1d6400d8939161e0074004404fa4ba038200ec00100ae177c15d89d1003a043c2a0401b80ae013c3ac893912762cec03480cf0002020402b804f0eb224ec59d80650cfa1de41b587770a2a006c06485a513760de40528073149e267c037898280e7000402b804f0eb224ec59d80650cfa1ddc03480810ef20dac00d80090192169428a89bb06f2029425c84ab02063f6c4a089270bbe272c38e86cf026e01cc29984a700ba52540af8094810300040078057009e1d6449d8b3b00ca19f43bb877902062dd403489390012074c03e80e10102293c51b8a0d0bfa151408c40e1801e1ddc3bc810313c227544ed854500db113408c406580d2015c0278759127224ec59d80cf0012015c3ac8939161e019407b86cf2b0501960008065001101a6000804f0012177c0708069000201f403640e18002002402785df03ca0004004804f0bbe036c9bd805703760a8423140db8002019619585df018e2b84032819080d31864034937a809f013c8038624809f015c32d804f01b6371c07789d10e2a03ea06dc00101b60024006804f0eba24ec58f86f10e2a015c2ef865b0ce619d49a9849f241a44e457080e1061a017407d85fd0fa903ee3ae893913762c3c4a088b10012185c3ca8b79159a261c4b583c91f5e247a027c00101b60024006832b0c8a0ae425f8ae101ea1aa407d8017271a49f47308ad1094e013a07dc0010eb60ae41f2805702ce00b207ac6f10305003600086f101ea03dc3538dc70d522b8404292cb04ba161429987cb2576054c5ae800d045e04a47fa40f78002177c063867526a6483489c8ae3010a117ca4a40f580021bc42ef807d02f5036e06d800881df4b2c00040e180022b84196830f2caa01fc22f40db80021bc42ef8e05003a0aa407684a70c8a05c456840b98d2202ba04ac75912762cec3bc8b75128620b449c8b0f199a26ec4e089cb16b225ac4c389c50e26406c04982e90b8e077404a80b8819f26ec04089d081972d6403c89be81931d6449d8b3b13a2272c79b8ccd0ef2040c4dd875912722c3c49d8b3b1fd2406c84e804d1385031e2ef802701dd02d600085d7218902ce0c990a481631d6c016c9d1005a270a055c75b014724ec59d957b01bd002602b800881431d6459e9438813b0ca45124097a6fe0002043c00f13b60224852404180820002004c00913a1020658789c1137e427423e80791395019600084a703e5002600494768023000400880530d8a01c4299835b00c901c6000845908ae1824a4c40658002184c29983b9292a140424d8c5c802300040a983a3010a044429981fd0021014e00086c503560c4c3a885dd06b65514299860315c9012e3c98e7b018e2722004c0010eb224e458780090f221b3c4e386df139201062ec86a326a64dea01ec75912762cec9224009808e27144e889c70012170c3ac893b128224e45ba8b3b120a2c3c0448b9f137642741a18fed137d00264e38001007a57bc02085c30eb224ec4a0893912862dd459d8887120a2c3c416808923f22e7c4dd89c1213a0d0c403837b10a61dec08080f701fa25ac23882cf0c4200240b5816906a1010e33e8e3b25da1d0a020c583007a011a005c93b12722c3c4a08905138a271c59d8fe3001500f64dd89d1007a2712005c00b138500f63ac893b16763f8c49c8b0f128224144e1800b138d00569b58000801f0b74000c1e71342011c02b89d10082003c01e838100020a1c00a8759127624e44a28b3b161e1fac53790350cde0afc33e89c900a6010c4e14041800206e200ac057002900f600089bc802b00540f34023857e26f2010c5d90d5a127c2c281348003079c02b804700460002009c75f128620b44a08b4912762cec0388013004203ec3bd80fd02020b3a010c939161e2d64009806f00422a4449c8b0f12822d240978a690f26406408340218eb6250c416804a800326844e88065007a003c02080210eb624ec59d90ab1282249c00089c1010226fca188eab00a2098c1d940818b4a14540a294f3139233344a686d30d060292038c69905321de41238e3880df1a5c27a8ccd09722c0a032c5830081012e7bd8be68083011c02b802313422744020875b0096003a029d0ab1b7601365ac8a691fe22a42025c93b167642ac4a188e912722c3c4a08927138625ac5ac84f9239e04e2020c3e5001e02a4064403d80ae0052016c9bf022e270200ac0012b71003e4e5800180460002005cb3b1fde427403b400180ae079c00a800b000200b4007403b838e228a016c5890b0a2b4c2eb863d007200b4020863d0bae1b147ea80b0805b18f42eb8be1005a0bc42c4863d0bae012c181402d8c7a175c5f0914b2c39002e0f389d12356000400a800b03ce003e4d08157008d002e2c485d90d46229a000c1e70002270a003c11713d5000602389d1002a0004003803d001626844e4819f1379001e005800f005a001c01d402d8002002c0078047002a175c016804d134e))) (q (q (ReplayFast.packedGroup 6 0x42342bd857916ea01b2008c02d001a00442d281d307ca002c0548155002600bc0128046802700042eb8641052633ec0d4834b0026035426482f722b20af2012c00f0016000c3ab893b16ea2c7c59d804f006a287451b8785141a17f452788910d2211240124035801e1d5c49d8b1f128222c459d8b75006a3fa401b85451fda1ffc4418326806f003c3ab8939161e406c49d8b3b1fd22dd40788a010d2242341bd80ad1fb61c4a01aca31140e1134acb8fe31fda1fc2017c583002100b6000800f001a00442d281d307ca002c0018515005e274402389c51376272c34887571276250449c91b3211a2dd44938b0f06f60de480d8fdb015a1c8a012c11921190046000800b00060c44035800d0022175c0178641052633ec0d48add0066004c06a84c9086200a457082f70566456420d4011801a002c02389c3138a1d5c49c8b0f002200940da89be804b000403e80da8023002c182400dab72002eaec8003004a38f400581550f9627441888052801700940018e3d008e002c01c83e5001a1d5c0168046801b00443ab893b1676003409e877906d60192012c0010072002c00183110c8a0ae401287cb006a005c09287450e8e2b4c021807d029a082c3ee403580021f2c15c86450a2e018c57084c702662b4a012c00b011e000c18880750572191401c8047004a270c00b8221042200d44df857117d6037c3bb867d01e900d6000807b0002128c17f852e804b00e4005808f008e0ae40018311008209d40398e3b00a200943678ad316260eec5f1836b17d60b6a012c0350016023c0208003062200e413a8073006e130c30c80250122000401a800b0082000c188803904ea00dc26182b90c8a131c03a91392caa0cec00080d3082651f2028c087146d00de01a82b9001619143a084c500a2146c001831100ea00e4020827500e6009404787a1029600dc048c5e10002011c71d800306224cb421e846501a22fac06f948f27a900de00096552522034a01ac0010016023c01c80030622010413a807300ea19145708037013200d414f81a5163a07a406181c703f2061a01bc00115c20ae43a08503006e4d7c11a880d029e4fc4014407380020ae432280f51b8e01fc0a7809101a60a543854041800200e40058003062201d415c864500fa01043a08ad3012a0004039845304fd01ce000808322724a4403940958002052c0418ae1053e2f8c095811080830004041803b053e140c0a7935f012100ee00084c504fd00e60008003062200e471e801900761f2c0aa8555008100ee00180391386011c71e80a913a20f9401d8045808a1d5a01dc00100064dac71e4039800600e400583110c8a005c01d884080a31bec27e87408073002c001831100a200e2043ca490bfa52e201cc59500721d448a593aa8073000c188803900eb00040e285f88073000415c86450b2a000c188859915a600e407688f5052a071cb2a8105061206942008233212101ce07494c88017002caec4071abde0002037c321131900fe0e489fa8017011c01f800b0f96000c1888e3d13a20554029c073151a1082021c00115c253f4716935f05164a3a01fc00100160edc02980430006274415c803f0f960c4400b8757024a24ec4a08b75167624143bc836b1c5a022c0a6935f07c62e141458257050a06246a785f52845010e00082b90f96005c09285890085014e00083b70572002c3e580030622145c03183bb06d62b842808589008616f2020c0d7013e407c158804108450146000855502aa018c020c7dd15c100fe2c1800b80a2002c0018e3d0eae270c4e880a907ca24e458787910d9e0c440298041007d014e00080830002021c0f183a300a5002e00589ba807f24e4587803f0f2215c406c4051800226ec1db800b8eae002c4e8404592722c3c07c803e8067000432080448007011c02b800325c1006e033879d0941000e02b80028027000482b83a30bae190403a804480131424028400380061d6449c89cb12762cec00489bb13a22c3c84e80ca8013000400180570036002415580330cfa33343ac893b16761de403895ef0b4a1454009837900dd004e4f389e11312004c4b6406f814a261c4b5806f1395021e00085330a5e182422b823880e30004001801b0eb224e4587805713a200cc03886050a66021482b8e1880e300040198003003600243ac893900e224ec59d877906d6015c4e88b0f010e07f404286071c31021e00080870992115c3059498810f0004155853304fe0bc4a4a40338006006c00487591272015c4e88b0f00663862038c67d29e600ce00080c70066021c7018070810f00041dc8532806700042eb860d034e0a9c33440038036002404380030002025436281530f960e8c2c4858500720ac420f83bb0eb624e458787950191000e043875b12762cec2928001010e002400d863d16f600cc3ad83e50cfa000c01640c9800218f45bd89d100670004047863d0bae1ed40198282816b0eec88f4003800218f42eb8b7b011e2f844638eb90b32000a04ac5890665023e000863d0bae0a4c02281a906ea2e543624033839600cc170808f14f1021e004801b002300044088ae10c7a02d4014808503fa0aac2eb80110a66078c2978457065a44e47d382212992151c463401b80ae006a00ec0010a2a17147058093087e169413f401b803a1d6449c8b0f0036021a025c5a50125) (ReplayFast.packedGroup 6 0x2cec587847d0fd600243ef8ead05aa0a4401d403580ae014402e806513a201cc3ab8509211a24ec49c8b1f16762c3c5e5847d212e15148e38081006901ce00a89c080cb001c03889be80a30094001806b00a2032c79b805c804b015c4e88027004a019410a404d941a0574502402580e6000c035804d004901ce02b8073000e01c400a801b021203143ab893b12822dd44588905010e2e4c0798a7e810f009c00d875712762cec2a2804d211a2c7c84b893917962c3c2848b8708fa471c040c2bf014d01de0b2800e80e7000c035804d004e006c52789f514761d5c846893b128224e41b58383070a241458780d505aa01dc518404d804e013410a805713a2019649c8b0f00362fea02ec01b13950136073867d002a006c001806b00a2032403280c301a2023c309805d087e1154a5a8757016624ec4a0916d163e241410194a50a4500ee41e852c804b009406a40158b06001e01d8027000601ac0038073002a1ddc4a88b6f042a014406540158076001c013805713a2005433e80ab0099001e0038c1f00e70054abd40078036015c4e88003002a00ec33e8aa1013a441c0218841002a006c0788757004e0f9c003404381724f5200ac0730076000c00a85d70a66010c22c860b010d010e039806b0a5e14cc05b84570102031c0608176802b009c00d80430006015c039803b00d6005449780eb00c642341b580d9241a099431740438076006c001806b00a2032c069808300862a84031849f01d615b2031c67d2c362a8201dc03b004e015c4e8804d00ae018c001805100ca034404b40638036009c4e8803b018a02fc1f38b86807702bc013801b000600ec52e875b1272015c4e895bf003a272c4e383b5021100ee03980af0036000c03580c90086023404c80630cfa2a84041803b093e52742299570809b297402640af815e009c52e805713a20054026c75912722c3c49d8b3b004e006c4de89c3139626fc07c81ad236e0afc8e2804c815f0054073801b000601ac02880d500ca030c1b580d1011e42348fb867d015e184c34094b508aa58848b680b281cf006c02dc057003d000602d800080ab015400040e3837a0002070c2090001037615d800081b7083400040d9a40e000206bcbbb000103561cf800081a704fc00040d1824e000205bc0b70001022e0458000819f3dcc00040cd819a0002065c1230001017e02f800081930c2c00040bd817a0002063c1fd0001030e61680008167595400040ad86c20002055c2930001028e2518000813f11d4000400f801e560204cd2210001025e8e58000812b003c8524093abc20002048d44d0001023e90f8000811b51f40004087a7be0002042c27b0001020e8b4800081034154000407f9b16000203ecb65000101ee406800080f30214000407381060002037c07f000101b6539800080d70b440004067871e0002032c1a90001018e0ce800080a70cac00040518662000200dc0570035010e000800305a2009409f401b8036274200ec00105a2176407187e305e9006e000800305a20074021802700a2175c31e90c500a63bf458c801b034601c4a5a803f27124114197405380021a8c362839901ca01fc0fe8dc080a3000400e80030eae24e468595be8087000419881a9024e025a01ac0271379007602389d100a600d400e802714ba1d6449d8b3b0006010c2c1805080a701c400e4051804e29743ad893b12722cec5ba85a5000600fc71d894d1c7601044e28027137a53d4027cb0f13922704022c47d05aa0dca021c03f01bd007601a8027003a297401980aa803b00040018035004e019c168875712762dd459d8a5d26d609fc0218fd901ba15b43bc8ccd0136271400e89c8808700040f5808300ce4dac13f8fd90ea615b48c492d5025a1e8426d8968807b297402180331c7600f2003c00713d9010e3ab893b12722c3c4a0890513d2263450089ff14060b54ad2814100ed00d6023803513a20004001803f1c7657bc2d281d3004e42343ab893b12722dd459d8b0f1796037c2c18041008627bc5178a1105aa0e0c28490c306e5010e0078579211a040c0364041940206dc049403f80020b4404d856d0766127c0734035804e00d4019803981461d5a01bc38b000100ce000800301360b440198a6516d22d9201ac0010662000c168905506d645a402c8e3b211900ce000875712762cec001836b22d2016416d4027800200cc001838f05a20e7c1968c2d0612009c183842f0ea500ce02389c5000200cc0018e33137e1d5c49d83d70af6003c58f8b752b2e11341f280030692272c348908d1e4a02cc08c4033808e000400180571c660e3c040802f8eae24ec59d8b1f16ea0f940018349005e003c06f82db27aa040cb1085c50112318c852402f8002000c04d839314e62a345be400380ae000a016c001211a4784644402586d64232008c06f13d100364fa83211331002e01f8121064604c2001d5d90006003471e8011001602a44dd89d1008e272c01689bf0eae24ec49c8b3b161e160c4e0847d004900b602389d107ca01144e14025a13a01e200cc9d1017e042406281170119004600680031c7a000c188800d00320044000815519a90046023800b0eae24e4587893b167627444dd89c31fde42744e5901b1fd20132006c00b03a6003401680110026175c0194013801e272c4df8047138a1d5c34891b31276)) (q (ReplayFast.packedGroup 6 0x14001800100d619a2002c9d128ee05cc000800301ae0072000c04700ae001c000875712762cec004800528720dac0058003001e0152004c00900021d5c49d8b3b001a42343bb836b000601ac07c83b3045629942b581b0801b002c0068007000a00040f78009000601ac33e8063220e004461d836b1b79003600480010eae24ec59d800c80230ecc021400f800a0024000875712762dd44a089271676000c1a483e5137e0034a1c80df020615e404a8243048e0f045178f1b2bca28c2006c0030036038c33e8777076603e2005c00103a6004c002c00d1c76001c000908d0eae24ec59d80df02062dd449c8b0f128222c448580110e2a000c1a4800503de003c2d280410af2002c1c18a91187e22fc4308461003201a400f8007002a005c705802b0959007e5178045142100662c1800e802f001c00183491e4a00542e28667159e058c618401592f607644cb400f801a000401c4005801a38ec000908d0eae24ec59d80df16ea242c49c81d3000a169402080690b0600541c1804e800b040c71d80bb02764f548d285c5048e52ec61f800f08c200140b182668017262c4f7800b13e5005600889bc801b00340088019000500360088003001a0052008c0070002004400b8e3b211a1d5c49d8b3b01be040c5ba894116920f940018349003e16940208579012a090c1238f2512ee38e44c9401f800200ba00bc0091c7642343ab893b1676037c081800300ce0f941a4864500a626fc03a8579012a08dc04880eb152a2b4c2f08dfb009218d423c8b85017900463ab8939161e008a000c0090002000a005c21f012900060358097000203742f08a95125d002602b80030016353c71d8009000e01ac00881ef0eba24e45878017145a018451b401784e200b2008c00b0012001c1f28e3d138a1d7449d8b751676353c71d80030692333484680892976040c04a400b803e000c01f80170006001c008800b00120f9400d83b31c7a02c2005c5830016005e004800703de1d6449d8b3b0022005c506899f146e29044c18a2b13f604ec2e19503238a088c8de40178022002401e401180060024008801580d6016404d8083015a483404240118016000c0358dff000e026c01b80cf032d002e1c980028013015c00481d3000e00440108e3b1a9e005c38a804d001600540128759014233346438385070624ec49c8579001e2dd459d816507da210a00bc0211a9e38ec008800903a6001c0ea9459199a24ec5ba8b1f16761de44e2801702060fb418c8089191201dc8514025824227ea010c021003d005e003897113d2283450080171405008600180110012006601f8032802300241f289bf0022353c71d800306921d5c846893b16ea2cec48580df0af615e401040118006006c004801107ca1d5c49c8b0f00460ecc00c40238006026c05a806c8023004471d8009183e26fc2b885831385008604a8089047a28b451b8a2f2822243200dc3cd045602f2008c0030726007a004c0570036002400880231a9e145400381d528b2333449d8b7516761de44e2804b000e07546a789c5000e08840104023801a007a00dc0570036014c0088d4f000601ac3ab802d127228b451b8251145d006e001806b00ce014c02f801b1bfe036a004c057001100565188a3702ba28ba004c01f00120052010c759084e24ea00acd4f002a14dc008851503a6001ca2c81d5127633344e28b3b0ef2040c5ba85f5011252ec00787df0a26059444740098012000a00ac0150006027c02f8067000e160c0488d872a2601ea00ac00300d6028c35380148023004438a805a8023015c008401b813e033200bc323006100560018093000e01ac03380530572017c05180cd01c2036c44a8453093a0744157908b002e022c700820e802338ec33e81d3000e000c0068a3b14622d4c008800b006227d2008c06b00ce014c02f80a3013e033407080db02da114c713400d8006001c035803f0126016404d8083014600a41b180792d6d002603580590136020c5328840800f011c02b89d10006001c013801b006a29740048ccd00e2085449d8b3b0ef20dac00a805d0b4a250449380110a8a040c00689450fd624e4587802107062a444c38c9d053a1b6c01d812e80430d244c58095046e2c0401480211d090056072806f02a20442008c10313d226340ed84ae80130174006800700e2006c0138035042a24ec4a287eb167629740018057004a1694054867d0d2e1a644df800913f61c6c9e091c5053a0084b0d87df0106044c075883d00fa051c68d4009804e001c038803514ba085402e89bf0d3224ec58f8939161e2cec039889100460022006c05700ba004400689d08023005400380710036009c01a8215127624e45878b3b14ba015c1fb8b530d221a644f78a11238a0afc004400d8022003401a80510eae1424846893b12722c7c59d8b0f179611f484b8545238e020402880270eae24ec59d8545211a2c7c84b8b7500060d244f7898b07220252028c015004e28444f5821925e6263c670829d1276250449c89450af215ec59d8927161e1faca7a8c9d1a760afc36d81cf00773ab408d4011801a00d400380710b4a009c4f48011131a28043ac8ccd1276250459d89270ef253d40ed80a4801b00d4003807100ae00542d28027003602a452789f5140e26640068a170eae33341be908d127624e44a2857b0706) (ReplayFast.packedGroup 0 0x3ce015c00280010006001c0ea40038006001c03f8e3c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h111 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z993,Z4116,Z993,Z993⟩,Z1617,Z2573⟩,⟨⟨Z460,Z3585,Z460,Z460⟩,(R u71 Z1148 71),(R (R Z1795 u67 67) u100 100),Z2755⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1307,Z2051,Z2843⟩,⟨⟨(R u65 Z834 65),Z4030,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1494,(R Z2354 u45 45),Z3199⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3425,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4141,Z1035,Z1035⟩,Z1638,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z513,Z3618,Z513,Z513⟩,(R Z1186 u8 8),(R u109 Z1889 109),Z2777⟩,⟨⟨(R u71 Z714 71),Z3826,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z878,(R (R Z4048 u27 27) u91 91),Z878,Z878⟩,Z1518,(R u111 Z2427 111),(R u111 Z3257 111)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3477,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4157,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1696 36),Z2677⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,(R Z1215 u72 72),(R u70 Z1938 70),Z2797⟩,⟨⟨Z755,Z3862,Z755,Z755⟩,(R Z1423 u91 91),(R (R Z2196 u47 47) u59 59),Z2908⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4067 u27 27) u91 91),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1538,Z2488,Z3305⟩⟩,⟨⟨⟨Z425,Z3517,Z425,Z425⟩,Z1105,(R Z1744 u66 66),Z2713⟩,⟨⟨Z612,Z3758,Z612,Z612⟩,Z1274,(R u111 (R u71 Z1999 71) 111),Z2818⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1476 u125 125),(R Z2270 u100 100),Z3095⟩,⟨⟨(R Z973 u52 52),Z4086,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1585 u91 91),(R u121 Z2528 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4120,Z999,Z999⟩,Z1622,Z2583⟩,⟨⟨(R Z469 u66 66),Z3593,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1155 71),(R u36 Z1812 36),Z2759⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1318 u122 122),(R u57 Z2067 57),Z2849⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,Z1500,(R u111 (R u109 Z2412 109) 111),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3434,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1043,Z4145,Z1043,Z1043⟩,(R u1 Z1649 1),Z2624⟩,⟨⟨Z527,Z3635,Z527,Z527⟩,Z1191,(R Z1901 u69 69),Z2783⟩,⟨⟨(R u71 Z723 71),Z3830,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1400 u27 27),Z2158,Z2891⟩,⟨⟨Z886,Z4053,Z886,Z886⟩,Z1523,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3293⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3489,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4161,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1704 36),Z2684⟩,⟨⟨Z568,Z3708,Z568,Z568⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2803⟩,⟨⟨Z768,Z3868,Z768,Z768⟩,Z1428,(R u111 Z2214 111),(R u57 Z2926 57)⟩,⟨⟨Z937,(R (R Z4072 u27 27) u91 91),Z937,Z937⟩,Z1550,(R u57 Z2497 57),Z3309⟩⟩,⟨⟨⟨Z434,Z3524,Z434,Z434⟩,(R u7 Z1118 7),(R u36 Z1748 36),(R Z2726 u61 61)⟩,⟨⟨(R u109 Z619 109),Z3762,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1281,(R u111 (R u71 Z2004 71) 111),Z2823⟩,⟨⟨(R u1 Z804 1),Z4016,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),(R Z2275 u100 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z977 u52 52),Z4091,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1590,Z2537,Z3337⟩⟩⟩,⟨⟨⟨⟨Z141,Z3408,Z141,Z141⟩,⟨Z1003,Z4125,Z1003,Z1003⟩,Z1628,(R Z2591 u122 122)⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,Z1168,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2764⟩,⟨⟨(R Z682 u110 110),Z3810,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1375,(R u57 Z2080 57),Z2856⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,Z1509,(R u111 Z2416 111),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3443,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4149,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2639⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,Z1198,(R u6 Z1915 6),Z2787⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3837,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1415,(R (R Z2167 u105 105) u122 122),Z2896⟩,⟨⟨(R Z895 u66 66),Z4058,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1529,(R u111 Z2466 111),Z3297⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4165,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1718 u2 2),(R Z2694 u100 100)⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,(R u121 Z1249 121),(R u7 Z1968 7),Z2807⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,(R Z1453 u61 61),Z2253,(R u121 Z2943 121)⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4076 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1564,(R u57 Z2505 57),Z3314⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3557,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1126 7),(R u36 Z1754 36),Z2745⟩,⟨⟨Z633,Z3767,Z633,Z633⟩,(R Z1294 u58 58),Z2019,Z2833⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,Z2341,(R Z3104 u122 122)⟩,⟨⟨Z982,Z4096,Z982,Z982⟩,Z1604,Z2560,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3417,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1027 u5 5),Z4129,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2606⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3614,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1176,(R u109 Z1880 109),Z2768⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,Z2124,Z2863⟩,⟨⟨(R Z866 u2 2),Z4044,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1513,(R u111 (R u109 Z2421 109) 111),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3470,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1060 6),Z4153,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),(R Z2645 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3663,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1207,(R u6 Z1923 6),Z2792⟩,⟨⟨Z746,Z3858,Z746,Z746⟩,Z1419,(R (R (R Z2191 u44 44) u47 47) u59 59),Z2902⟩,⟨⟨Z902,Z4062,Z902,Z902⟩,Z1533,(R u111 Z2470 111),Z3301⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3510,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1099 70),Z1736,(R Z2699 u100 100)⟩,⟨⟨Z579,Z3742,Z579,Z579⟩,(R u121 Z1261 121),(R u71 Z1991 71),Z2813⟩,⟨⟨(R Z787 u72 72),Z3880,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,Z2261,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z957,Z4082,Z957,Z957⟩,Z1576,(R u121 Z2519 121),Z3318⟩⟩,⟨⟨⟨Z453,Z3568,Z453,Z453⟩,(R u71 Z1139 71),Z1784,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1298,(R u36 Z2028 36),Z2837⟩,⟨⟨(R u65 Z826 65),Z4026,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1490,Z2346,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z987,Z4100,Z987,Z987⟩,(R Z1612 u64 64),(R Z2566 u58 58),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,Z4117,Z995,Z995⟩,Z1618,Z2577⟩,⟨⟨Z463,Z3586,Z463,Z463⟩,(R u71 Z1150 71),(R (R Z1797 u67 67) u100 100),Z2756⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1309,(R (R Z2059 u72 72) u100 100),Z2844⟩,⟨⟨(R u65 Z835 65),Z4031,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1496,(R u111 (R u109 Z2409 109) 111),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4142,Z1037,Z1037⟩,Z1639,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3619,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1187 u8 8),Z1890,Z2780⟩,⟨⟨(R u71 Z717 71),Z3827,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z880,Z4049,Z880,Z880⟩,Z1519,(R u111 Z2433 111),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3481,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4158,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1698,Z2678⟩,⟨⟨Z564,Z3697,Z564,Z564⟩,Z1216,(R u70 Z1941 70),Z2800⟩,⟨⟨Z758,Z3863,Z758,Z758⟩,(R Z1424 u91 91),(R u111 Z2201 111),Z2909⟩,⟨⟨Z925,(R (R Z4069 u27 27) u91 91),Z925,Z925⟩,Z1543,(R u57 Z2490 57),Z3306⟩⟩,⟨⟨⟨Z427,Z3519,Z427,Z427⟩,Z1110,(R (R Z1745 u66 66) u100 100),(R Z2721 u61 61)⟩,⟨⟨(R u109 Z613 109),Z3759,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1275,(R u71 Z2000 71),Z2819⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1477 u125 125),(R Z2271 u100 100),Z3096⟩,⟨⟨(R Z974 u52 52),Z4087,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1586 u91 91),(R u121 Z2529 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z4121,Z1000,Z1000⟩,Z1623,Z2586⟩,⟨⟨(R Z471 u66 66),Z3594,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1156 71),(R (R (R u36 Z1820 36) u44 44) u52 52),Z2760⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1319 u122 122),(R u57 Z2072 57),Z2850⟩,⟨⟨Z847,Z4035,Z847,Z847⟩,Z1502,(R u111 Z2413 111),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3436,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4146,Z1045,Z1045⟩,(R u1 Z1650 1),Z2626⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,Z1193,Z1905,Z2784⟩,⟨⟨(R u71 Z726 71),Z3831,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2892⟩,⟨⟨Z889,Z4055,Z889,Z889⟩,Z1525,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3294⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3491,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4162,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1705 36),Z2686⟩,⟨⟨Z569,Z3710,Z569,Z569⟩,(R u57 Z1234 57),(R Z1952 u110 110),Z2804⟩,⟨⟨Z771,Z3873,Z771,Z771⟩,(R Z1450 u61 61),(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4073 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1555 u27 27),(R u57 Z2499 57),Z3310⟩⟩,⟨⟨⟨Z437,Z3545,Z437,Z437⟩,(R u7 Z1120 7),(R u36 Z1749 36),Z2729⟩,⟨⟨(R u109 Z622 109),Z3763,(R u109 Z622 109),(R u109 Z622 109)⟩,(R Z1291 u58 58),Z2011,Z2824⟩,⟨⟨(R u1 Z806 1),(R (R Z4017 u27 27) u91 91),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R u111 (R u109 Z2317 109) 111),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z978,Z4092,Z978,Z978⟩,Z1593,Z2541,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3412,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1004,Z4126,Z1004,Z1004⟩,Z1629,(R Z2592 u122 122)⟩,⟨⟨Z478,Z3606,Z478,Z478⟩,Z1170,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2765⟩,⟨⟨Z686,Z3811,Z686,Z686⟩,Z1386,(R Z2086 u45 45),Z2857⟩,⟨⟨Z858,Z4041,Z858,Z858⟩,Z1510,(R u111 Z2418 111),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4150,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R Z2641 u123 123)⟩,⟨⟨Z539,Z3658,Z539,Z539⟩,Z1200,(R u6 Z1918 6),Z2788⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3839,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1416,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2897⟩,⟨⟨(R Z896 u66 66),Z4059,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1530,(R u111 Z2467 111),Z3298⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4166,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R Z2696 u100 100)⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,(R u121 Z1251 121),(R u7 Z1971 7),Z2808⟩,⟨⟨Z781,Z3877,Z781,Z781⟩,Z1457,Z2255,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z951,Z4077,Z951,Z951⟩,Z1569,(R u57 Z2506 57),Z3315⟩⟩,⟨⟨⟨Z448,Z3563,Z448,Z448⟩,(R u7 Z1127 7),Z1760,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1295 u58 58),(R u36 Z2022 36),Z2834⟩,⟨⟨Z814,Z4022,Z814,Z814⟩,Z1486,Z2342,Z3158⟩,⟨⟨Z983,Z4097,Z983,Z983⟩,(R Z1609 u64 64),(R (R Z2562 u52 52) u58 58),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3420,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),Z4130,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,Z2607⟩,⟨⟨Z501,Z3615,Z501,Z501⟩,Z1178,(R u109 Z1883 109),Z2770⟩,⟨⟨(R u7 Z697 7),Z3818,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,Z2126,Z2869⟩,⟨⟨(R Z868 u2 2),Z4045,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1514,(R u111 (R u109 Z2422 109) 111),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩,⟨⟨⟨Z368,Z3471,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4154,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),(R Z2646 u123 123)⟩,⟨⟨(R Z552 u44 44),Z3668,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1210 u72 72),(R u6 Z1924 6),Z2793⟩,⟨⟨Z749,Z3859,Z749,Z749⟩,Z1420,(R (R (R Z2193 u44 44) u47 47) u59 59),Z2903⟩,⟨⟨Z905,(R (R Z4063 u27 27) u91 91),Z905,Z905⟩,Z1534,(R u111 Z2471 111),Z3302⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3512,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1100 70),(R (R Z1741 u66 66) u100 100),Z2700⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,(R Z1263 u91 91),(R u111 (R u71 Z1993 71) 111),Z2814⟩,⟨⟨(R Z789 u72 72),Z3881,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1466,Z2262,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z962,Z4083,Z962,Z962⟩,(R Z1581 u91 91),(R u121 Z2522 121),Z3319⟩⟩,⟨⟨⟨Z454,Z3569,Z454,Z454⟩,(R u71 Z1142 71),Z1786,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3782,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1300,(R Z2035 u8 8),Z2838⟩,⟨⟨(R u65 Z828 65),Z4027,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,Z2348,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z988,Z4101,Z988,Z988⟩,(R Z1613 u64 64),(R (R Z2567 u52 52) u58 58),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z996,Z4118,Z996,Z996⟩,Z1620,Z2579⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,(R u71 Z1152 71),(R u36 Z1800 36),Z2757⟩,⟨⟨(R u70 Z661 70),Z3789,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1312,(R (R Z2060 u72 72) u100 100),Z2845⟩,⟨⟨(R u65 Z837 65),Z4032,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1497,(R u111 (R u109 Z2410 109) 111),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4143,Z1039,Z1039⟩,(R u1 Z1644 1),Z2621⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3620,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1189 u8 8),(R u109 Z1892 109),Z2781⟩,⟨⟨(R u71 Z720 71),Z3828,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,(R Z2142 u58 58),Z2887⟩,⟨⟨Z882,Z4050,Z882,Z882⟩,Z1520,Z2435,Z3291⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3483,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4159,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,Z2680⟩,⟨⟨Z565,Z3703,Z565,Z565⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2801⟩,⟨⟨(R Z760 u8 8),Z3864,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1425 u91 91),(R u111 Z2203 111),Z2910⟩,⟨⟨Z928,(R (R Z4070 u27 27) u91 91),Z928,Z928⟩,Z1544,(R u57 Z2493 57),Z3307⟩⟩,⟨⟨⟨Z431,Z3521,Z431,Z431⟩,(R u7 Z1113 7),Z1746,(R Z2722 u61 61)⟩,⟨⟨(R u109 Z616 109),Z3760,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1277,(R u111 (R u71 Z2002 71) 111),Z2820⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1478 u125 125),(R Z2273 u100 100),Z3097⟩,⟨⟨(R Z975 u52 52),Z4088,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1587,(R u121 Z2531 121),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4122,Z1001,Z1001⟩,Z1626,(R Z2588 u122 122)⟩,⟨⟨(R Z472 u66 66),Z3595,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1158,(R (R u36 Z1821 36) u44 44),Z2761⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1320 u122 122),(R u57 Z2074 57),Z2853⟩,⟨⟨Z849,Z4037,Z849,Z849⟩,Z1505,(R u111 Z2414 111),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3437,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1048,Z4147,Z1048,Z1048⟩,(R u1 Z1655 1),Z2627⟩,⟨⟨Z529,Z3653,Z529,Z529⟩,Z1194,(R u6 Z1912 6),Z2785⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3833,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1413,(R (R Z2165 u105 105) u110 110),Z2894⟩,⟨⟨(R Z892 u66 66),Z4056,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1526,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3295⟩⟩,⟨⟨⟨Z391,Z3495,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1707 36),Z2688⟩,⟨⟨Z571,Z3712,Z571,Z571⟩,(R u57 Z1235 57),Z1958,Z2805⟩,⟨⟨Z775,Z3874,Z775,Z775⟩,(R Z1451 u61 61),Z2250,(R u57 Z2928 57)⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4074 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1562,(R u57 Z2502 57),Z3311⟩⟩,⟨⟨⟨Z440,Z3546,Z440,Z440⟩,(R u7 Z1122 7),(R u36 Z1751 36),Z2732⟩,⟨⟨(R u109 Z625 109),Z3764,(R u109 Z625 109),(R u109 Z625 109)⟩,(R Z1292 u58 58),(R u36 Z2016 36),Z2829⟩,⟨⟨(R u1 Z808 1),Z4018,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1482,(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z979,Z4094,Z979,Z979⟩,Z1595,Z2548,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3413,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1009,Z4127,Z1009,Z1009⟩,Z1632,(R Z2593 u122 122)⟩,⟨⟨Z481,Z3610,Z481,Z481⟩,Z1172,Z1852,Z2766⟩,⟨⟨(R u7 Z688 7),Z3813,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,Z2117,Z2859⟩,⟨⟨Z860,Z4042,Z860,Z860⟩,Z1511,(R u111 (R u109 Z2419 109) 111),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4151,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),(R Z2642 u123 123)⟩,⟨⟨(R Z549 u44 44),Z3660,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1202,(R u6 Z1920 6),Z2790⟩,⟨⟨Z739,Z3840,Z739,Z739⟩,Z1417,(R (R Z2169 u110 110) u122 122),Z2898⟩,⟨⟨(R Z897 u66 66),Z4060,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1531,(R u111 Z2468 111),Z3299⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3505,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4167,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R Z2697 u100 100)⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,(R u121 Z1252 121),(R u7 Z1977 7),Z2811⟩,⟨⟨Z784,Z3878,Z784,Z784⟩,Z1459,Z2256,Z3052⟩,⟨⟨Z952,Z4079,Z952,Z952⟩,Z1570,Z2511,Z3316⟩⟩,⟨⟨⟨Z450,Z3564,Z450,Z450⟩,(R u7 Z1129 7),Z1763,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1296,(R u36 Z2023 36),Z2835⟩,⟨⟨(R u65 Z821 65),Z4024,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,Z2343,Z3178⟩,⟨⟨Z984,Z4098,Z984,Z984⟩,(R Z1610 u64 64),(R (R Z2563 u52 52) u58 58),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z4131,Z1032,Z1032⟩,Z1636,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z504,Z3616,Z504,Z504⟩,Z1181,Z1884,Z2771⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,Z2135,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,Z1516,(R u111 (R u109 Z2424 109) 111),(R u111 Z3245 111)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4155,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1687 u105 105),Z2674⟩,⟨⟨(R Z553 u44 44),Z3670,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1212 u72 72),(R u6 Z1925 6),Z2794⟩,⟨⟨Z751,Z3860,Z751,Z751⟩,Z1421,(R (R Z2194 u44 44) u59 59),Z2906⟩,⟨⟨Z911,(R (R Z4064 u27 27) u91 91),Z911,Z911⟩,Z1536,Z2479,Z3303⟩⟩,⟨⟨⟨Z421,Z3514,Z421,Z421⟩,(R u70 Z1102 70),(R (R Z1742 u66 66) u100 100),Z2704⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3749,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1269,(R u71 Z1994 71),Z2815⟩,⟨⟨(R Z790 u72 72),Z3882,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1468,Z2265,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z963,Z4084,Z963,Z963⟩,(R Z1582 u91 91),(R u121 Z2523 121),Z3320⟩⟩,⟨⟨⟨Z457,Z3570,Z457,Z457⟩,(R u71 Z1144 71),Z1789,Z2753⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1301,Z2040,Z2839⟩,⟨⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R Z2351 u45 45),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z989,Z4113,Z989,Z989⟩,Z1614,Z2568,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3385,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z998,Z4119,Z998,Z998⟩,Z1621,Z2580⟩,⟨⟨(R Z468 u66 66),Z3591,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1153 71),(R u36 Z1806 36),Z2758⟩,⟨⟨(R u70 Z664 70),Z3791,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1317 u122 122),(R (R Z2062 u72 72) u100 100),Z2847⟩,⟨⟨Z840,(R (R Z4033 u27 27) u91 91),Z840,Z840⟩,Z1499,(R u111 (R u109 Z2411 109) 111),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,(R u1 Z1647 1),Z2623⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3632,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1190,(R u109 Z1895 109),Z2782⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3829,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,(R Z1396 u27 27),(R (R Z2143 u44 44) u58 58),Z2890⟩,⟨⟨Z884,Z4052,Z884,Z884⟩,Z1522,Z2450,Z3292⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3488,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4160,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2682⟩,⟨⟨Z566,Z3707,Z566,Z566⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2802⟩,⟨⟨(R Z761 u8 8),Z3866,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1426 u91 91),Z2205,Z2911⟩,⟨⟨Z931,(R (R Z4071 u27 27) u91 91),Z931,Z931⟩,Z1549,(R u57 Z2496 57),Z3308⟩⟩,⟨⟨⟨Z433,Z3522,Z433,Z433⟩,(R u7 Z1116 7),(R u36 Z1747 36),(R Z2725 u61 61)⟩,⟨⟨Z618,Z3761,Z618,Z618⟩,Z1280,(R u71 Z2003 71),Z2821⟩,⟨⟨(R u1 Z802 1),Z4015,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1479 u125 125),(R Z2274 u100 100),Z3098⟩,⟨⟨(R Z976 u52 52),Z4089,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1588,(R u121 Z2532 121),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3403,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1002,Z4124,Z1002,Z1002⟩,Z1627,(R Z2589 u122 122)⟩,⟨⟨(R Z473 u66 66),Z3596,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1163,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2762⟩,⟨⟨(R u70 Z676 70),Z3806,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1321 u122 122),(R u57 Z2078 57),Z2854⟩,⟨⟨Z854,Z4038,Z854,Z854⟩,Z1508,(R u111 Z2415 111),Z3211⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4148,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2630⟩,⟨⟨Z532,Z3654,Z532,Z532⟩,Z1196,(R u6 Z1914 6),Z2786⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2895⟩,⟨⟨(R Z894 u66 66),Z4057,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1528,(R (R Z2461 u44 44) u64 64),Z3296⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4164,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,Z2691⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,(R Z1237 u27 27),(R u7 Z1965 7),Z2806⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,(R Z1452 u61 61),Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4075 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1563,(R u57 Z2503 57),Z3313⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3550,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1124 7),(R u36 Z1752 36),Z2736⟩,⟨⟨(R Z627 u69 69),Z3765,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1293 u58 58),(R u36 Z2017 36),Z2832⟩,⟨⟨(R u1 Z809 1),Z4019,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1483,Z2340,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z981,Z4095,Z981,Z981⟩,Z1599,Z2551,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3415,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z1025 u5 5),Z4128,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1633,Z2594⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3613,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1174,(R (R Z1874 u5 5) u45 45),Z2767⟩,⟨⟨(R u7 Z691 7),Z3816,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1388,Z2122,Z2862⟩,⟨⟨Z863,Z4043,Z863,Z863⟩,Z1512,(R u111 (R u109 Z2420 109) 111),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4152,Z1057,Z1057⟩,(R u65 Z1679 65),(R Z2644 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3661,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1204,(R u6 Z1921 6),Z2791⟩,⟨⟨Z745,Z3854,Z745,Z745⟩,Z1418,Z2170,Z2900⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,Z1532,(R u111 Z2469 111),Z3300⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3509,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1097 70),Z1727,(R Z2698 u100 100)⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,(R u121 Z1260 121),(R u71 Z1988 71),Z2812⟩,⟨⟨(R Z786 u72 72),Z3879,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1460,Z2259,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z953,Z4080,Z953,Z953⟩,Z1575,(R u121 Z2516 121),Z3317⟩⟩,⟨⟨⟨Z451,Z3566,Z451,Z451⟩,(R u7 Z1130 7),Z1783,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1297,Z2025,Z2836⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,Z2345,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z986,Z4099,Z986,Z986⟩,(R Z1611 u64 64),(R (R Z2565 u52 52) u58 58),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1034,Z4140,Z1034,Z1034⟩,Z1637,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z507,Z3617,Z507,Z507⟩,(R Z1184 u8 8),(R u109 Z1886 109),Z2776⟩,⟨⟨(R u7 Z703 7),Z3824,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z875,Z4047,Z875,Z875⟩,Z1517,(R u111 Z2425 111),(R u111 Z3247 111)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3475,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4156,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2675⟩,⟨⟨Z554,Z3690,Z554,Z554⟩,(R Z1213 u72 72),(R u70 Z1935 70),Z2796⟩,⟨⟨Z752,Z3861,Z752,Z752⟩,(R Z1422 u91 91),(R (R (R Z2195 u44 44) u47 47) u59 59),Z2907⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4066 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1537,(R Z2487 u110 110),Z3304⟩⟩,⟨⟨⟨Z424,Z3515,Z424,Z424⟩,(R u70 Z1103 70),(R (R Z1743 u66 66) u100 100),Z2707⟩,⟨⟨(R u109 Z610 109),Z3756,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1270,(R u71 Z1997 71),Z2817⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1471,Z2268,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z965,Z4085,Z965,Z965⟩,(R Z1583 u91 91),(R u121 Z2525 121),Z3321⟩⟩,⟨⟨⟨Z459,Z3583,Z459,Z459⟩,(R u71 Z1146 71),(R (R Z1794 u67 67) u100 100),Z2754⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1303,Z2045,Z2841⟩,⟨⟨(R u65 Z832 65),Z4029,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1493,(R Z2353 u45 45),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z990,Z4115,Z990,Z990⟩,Z1616,Z2570,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
