import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 126458199326806) (lf 11745435815) (lf 11745435815)) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 5167996997) (lf 130307900334283)) (node (node (lf 14429642899) (lf 13422362629) (lf 14429642899) (lf 14429642899)) (lf 3825541145) (lf 1531270608053633044) (lf 811059)) (node (node (lf 4228112407) (lf 15301640209) (lf 4228112407) (lf 4228112407)) (lf 17114325167) (lf 121510733455565) (lf 3178761))) (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 128658296356966) (lf 101716705222821) (lf 101716705222821)) (lf 57729796874311) (lf 128108608643271)) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 8707854109071898132676) (lf 13429788191944442740780)) (node (node (lf 119309428007061) (lf 16912449541) (lf 119309428007061) (lf 119309428007061)) (lf 11584825526706189451290) (lf 188022327492678) (lf 136904835801273)) (node (node (lf 270361) (lf 117657945423896) (lf 270361) (lf 270361)) (lf 5570601027) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 119310502125705) (lf 57731139051561)) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 5436465229) (lf 2089195)) (node (node (lf 120407194837147) (lf 14227767303) (lf 120407194837147) (lf 120407194837147)) (lf 499771) (lf 119311441764553) (lf 140754468831420)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 6778806339) (lf 3244315))) (node (node (node (lf 1286277) (lf 3424599) (lf 1286277) (lf 1286277)) (lf 3288703013) (lf 58829979607107) (lf 136904835899593)) (node (node (lf 702645114753925252) (lf 3473791) (lf 702645114753925252) (lf 702645114753925252)) (lf 12416606359) (lf 6107586627) (lf 1941737)) (node (node (lf 4093911069) (lf 17046683655) (lf 4093911069) (lf 4093911069)) (lf 138551150198940) (lf 50033349713947) (lf 17249050873)) (node (node (lf 95119098552483) (lf 125357748158536) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 15772442787) (lf 3162411)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (lf 127007083520195) (lf 1062977070778040516)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 7315497029) (lf 129207851638955)) (node (node (lf 18143619768341) (lf 14362001413) (lf 18143619768341) (lf 18143619768341)) (lf 8120639529) (lf 119311307530389) (lf 1859763)) (node (node (lf 10671579287) (lf 15704342545) (lf 10671579287) (lf 10671579287)) (lf 4228358177) (lf 139103053766813) (lf 3178765))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 136355146301546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 57729259970569) (lf 15504007335)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 5302214727) (lf 139104127639781)) (node (node (lf 7969822190145161576596) (lf 139271) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399648939) (lf 1540278906820018198) (lf 136904768684216)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 6644392003) (lf 1004422578034032798) (lf 3162391))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167038635) (lf 119310502109321) (lf 136904835916005)) (node (node (lf 1677893651) (lf 3219847) (lf 1677893651) (lf 1677893651)) (lf 4094058533) (lf 114912858317001) (lf 1892559)) (node (node (lf 120407194820755) (lf 14630469639) (lf 120407194820755) (lf 120407194820755)) (lf 4094124061) (lf 119311441666201) (lf 3129471)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (lf 55531042021443) (lf 6913024035) (lf 3522851))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 120410416455883) (lf 16712016041)) (node (node (lf 1237015) (lf 1105925) (lf 1237015) (lf 1237015)) (lf 12819259543) (lf 14295916739) (lf 2105577)) (node (node (lf 12684861595) (lf 11274616849) (lf 12684861595) (lf 12684861595)) (lf 4228341791) (lf 1558295504352788506) (lf 3195139)) (node (node (lf 774711505958748292) (lf 138551887888456) (lf 774711505958748292) (lf 774711505958748292)) (lf 7822338331541218279556) (lf 59930162520133) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 136354072559706) (lf 22542605918217) (lf 22542605918217)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 270353) (lf 3457383) (lf 270353) (lf 270353)) (lf 11745452199) (lf 14832738507) (lf 59930565189709)) (node (node (lf 10330428900450345598984) (lf 15301640197) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16711622825) (lf 121510599237781) (lf 25233924200)) (node (node (lf 14966579351) (lf 16912449553) (lf 14966579351) (lf 14966579351)) (lf 1441185969646010416) (lf 995415378645057692) (lf 3293453))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 25841543503907) (lf 139654620758136) (lf 25841543503907) (lf 25841543503907)) (lf 12101532526851584983048) (lf 66527500755045)) (node (node (lf 5570256915) (lf 3473779) (lf 5570256915) (lf 5570256915)) (lf 417827) (lf 1712335) (lf 15906676941)) (node (node (lf 1269787) (lf 10200743943) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 122609976631447) (lf 25502392428)) (node (node (lf 3422871587) (lf 102265856147496) (lf 3422871587) (lf 3422871587)) (lf 14161584323) (lf 2883664) (lf 3375385))) (node (node (node (lf 6198790635083801870468) (lf 3375445) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 1946361877) (lf 3441021) (lf 1946361877) (lf 1946361877)) (lf 4093943829) (lf 1728595) (lf 17114685671)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 499741) (lf 136903762026649) (lf 25636626494)) (node (node (lf 55528088969251) (lf 126456320278586) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 15504023779) (lf 3227943))) (node (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (lf 12684992683) (lf 129207314800843) (lf 1925227)) (node (node (lf 10256524826167014998022) (lf 1089553) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104465954128022) (lf 14430134419) (lf 2105521)) (node (node (lf 12684861589) (lf 13422362641) (lf 12684861589) (lf 12684861589)) (lf 69823216705583) (lf 121510733439131) (lf 3293443)) (node (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 8412670172896167501956) (lf 57731139018789) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 128658162139236) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 1319057) (lf 3359083) (lf 1319057) (lf 1319057)) (lf 1433767) (lf 15906513101) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 15704342533) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 972894631594852500) (lf 206716307046456)) (node (node (lf 2214846489) (lf 92369177608216) (lf 2214846489) (lf 2214846489)) (lf 1441184869865881632) (lf 122610245099727) (lf 3244303))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 128106595147973) (lf 66527500754985)) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 1532083) (lf 14966972615) (lf 139104127590605)) (node (node (lf 50031738707987) (lf 12482723847) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 999917878962176150) (lf 208915598770236)) (node (node (lf 11208532131) (lf 119858042454056) (lf 11208532131) (lf 11208532131)) (lf 15235342531) (lf 23622975520) (lf 3490073))) (node (node (node (lf 9887797121271134814212) (lf 3490133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 1663051) (lf 128108608430249)) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141673934684180) (lf 5704933395) (lf 17114685615)) (node (node (lf 2214830107) (lf 16643981319) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 1117012018962530456) (lf 140754602934462)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 125907571876035) (lf 15772475619) (lf 3424553))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 1053962173398221003) (lf 1630362445917470762)) (node (node (lf 10671562903) (lf 11274616837) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 1744981) (lf 17248886993)) (node (node (lf 2214846491) (lf 14362001425) (lf 2214846491) (lf 2214846491)) (lf 12819325087) (lf 999920078253867162) (lf 3482023)) (node (node (lf 10847144907794593103878) (lf 138552693194836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 47834058006599) (lf 13134550210374361710628) (lf 3309873))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 128657222615126) (lf 15503532199) (lf 15503532199)) (lf 56630687948871) (lf 130307497681093)) (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 7315497035) (lf 15772442827)) (node (node (lf 14429708439) (lf 13422862408) (lf 14429708439) (lf 14429708439)) (lf 8120639529) (lf 186922681532436) (lf 679987)) (node (node (lf 10805829783) (lf 15302008932) (lf 10805829783) (lf 10805829783)) (lf 17114325151) (lf 139103053766869) (lf 3211529))) (node (node (node (lf 1089541) (lf 3391811) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 15638257863)) (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (lf 3288703017) (lf 1695823) (lf 15906726117)) (node (node (lf 119309428072601) (lf 16912523388) (lf 119309428072601) (lf 119309428072601)) (lf 11584834533905444192282) (lf 188022327492630) (lf 140754200363224)) (node (node (lf 88521290514576) (lf 119856968712216) (lf 88521290514576) (lf 88521290514576)) (lf 6644342851) (lf 140202699579599) (lf 3227925))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 128106595147913) (lf 66527500509225)) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 4094107699) (lf 5436465225) (lf 1925327)) (node (node (lf 120407060603027) (lf 14228185172) (lf 120407060603027) (lf 120407060603027)) (lf 4094124077) (lf 136903762043093) (lf 140754468700348)) (node (node (lf 12013854883) (lf 138549740404776) (lf 12013854883) (lf 12013854883)) (lf 46734143692867) (lf 6778806307) (lf 3277083))) (node (node (node (lf 1417349) (lf 3473751) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819308711) (lf 6107586579) (lf 2105581)) (node (node (lf 4093878293) (lf 17046757502) (lf 4093878293) (lf 4093878293)) (lf 138551150084252) (lf 190221619183690) (lf 141304291885304)) (node (node (lf 125905424130211) (lf 126457259802696) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 8634112179769926238370) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 125358956118106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118211393167559) (lf 1062977070778040484)) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 12249124497688531386436) (lf 1062978719843958954)) (node (node (lf 13745439023113) (lf 14362386518) (lf 13745439023113) (lf 13745439023113)) (lf 8120639513) (lf 121510330785989) (lf 1728691)) (node (node (lf 12819095707) (lf 15704662122) (lf 12819095707) (lf 12819095707)) (lf 4228325409) (lf 139103053717709) (lf 3195149))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 138554169589866) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729796874249) (lf 15503777959)) (node (node (lf 3422740499) (lf 3359091) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 1504246261309063238) (lf 139104127639757)) (node (node (lf 7969822186296669536392) (lf 1187847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648923) (lf 122610110881991) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 97322144410151951708749891) (lf 1144036915530088606) (lf 3211543))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 128106595131529) (lf 128108608659657)) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (lf 4094058517) (lf 14027448521) (lf 1892527)) (node (node (lf 120409073901723) (lf 14630838362) (lf 120409073901723) (lf 120409073901723)) (lf 8389107771) (lf 136903762043033) (lf 25636626494)) (node (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 7181459523) (lf 3178789))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 90673421238059478307651620) (lf 120410282221763) (lf 15638012073)) (node (node (lf 47830433718291) (lf 1089543) (lf 47830433718291) (lf 47830433718291)) (lf 12013854871) (lf 14295916691) (lf 1908945)) (node (node (lf 14832345243) (lf 11275477032) (lf 14832345243) (lf 14832345243)) (lf 8523341883) (lf 122610379350227) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 139651399532616) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8412634141899923931268) (lf 59930162520101) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 138553095848026) (lf 57727649128485) (lf 57727649128485)) (lf 127008023109831) (lf 1892455)) (node (node (lf 401425) (lf 3506535) (lf 401425) (lf 401425)) (lf 12819226795) (lf 15906480331) (lf 59930565189677)) (node (node (lf 10330428900450345582600) (lf 15301910628) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622809) (lf 121510330671253) (lf 206716307046456)) (node (node (lf 14966841503) (lf 16912621692) (lf 14966841503) (lf 14966841503)) (lf 1441185969646010400) (lf 1135028616763703452) (lf 3326221))) (node (node (node (lf 1613957) (lf 3408201) (lf 1613957) (lf 1613957)) (node (lf 58827026571307) (lf 139654889193596) (lf 58827026571307) (lf 58827026571307)) (lf 12101532530700077023240) (lf 57731273498697)) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417811) (lf 13893198023) (lf 15906676909)) (node (node (lf 32437673631771) (lf 10201653272) (lf 32437673631771) (lf 32437673631771)) (lf 102816351084699) (lf 118211661586583) (lf 208915598770236)) (node (node (lf 3422904355) (lf 109962437656616) (lf 3422904355) (lf 3422904355)) (lf 15235326147) (lf 2883616) (lf 3408153))) (node (node (node (lf 7379382255801213173892) (lf 3391829) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 8560262138234951729288) (lf 15638257833)) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337452068) (lf 5839167571) (lf 15772475599)) (node (node (lf 981886983952629915) (lf 15436144742) (lf 981886983952629915) (lf 981886983952629915)) (lf 1024061) (lf 136903761928345) (lf 17249067231)) (node (node (lf 3020202019) (lf 128655343566906) (lf 3020202019) (lf 3020202019)) (lf 97926090784102505085681668) (lf 15772459235) (lf 3309863))) (node (node (node (lf 647199) (lf 3375457) (lf 647199) (lf 647199)) (lf 11879686309) (lf 129207314768067) (lf 59930565173323)) (node (node (lf 10256777031044682629126) (lf 1187973) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 101167016493206) (lf 14698569923) (lf 17248919785)) (node (node (lf 14832345237) (lf 13422960712) (lf 14832345237) (lf 14832345237)) (lf 69823216705567) (lf 122610245066907) (lf 3326211)) (node (node (lf 56627600613411) (lf 126458065109076) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 59930162274341) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 136354743648356) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1646665) (lf 13208337187768711561254)) (node (node (lf 1450129) (lf 3391851) (lf 1450129) (lf 1450129)) (lf 1564847) (lf 14832738501) (lf 68726792429613)) (node (node (lf 119307280507017) (lf 15704563818) (lf 119307280507017) (lf 119307280507017)) (lf 33539064487963) (lf 990909030104334484) (lf 141303956185305)) (node (node (lf 270367) (lf 102264782405656) (lf 270367) (lf 270367)) (lf 1597507) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 319495) (lf 3539273) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 1466531) (lf 1695943) (lf 139104127590573)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 972895731106496662) (lf 141304224522429)) (node (node (lf 11476967587) (lf 125355600674856) (lf 11476967587) (lf 11476967587)) (lf 14161633475) (lf 1859683) (lf 3522841))) (node (node (node (lf 1286289) (lf 3539285) (lf 1286289) (lf 1286289)) (lf 3288703019) (lf 58829979623499) (lf 16712016101)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674337337364) (lf 6107619411) (lf 17114652879)) (node (node (lf 1946378261) (lf 16644104312) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 1117012018962432152) (lf 141304359002361)) (node (node (lf 6778331173) (lf 116561655005256) (lf 6778331173) (lf 6778331173)) (lf 117111747289283) (lf 15504007363) (lf 3457321))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 1053962173398212802) (lf 13355929156955920744490)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 466985) (lf 46734814781461) (lf 17248886961)) (node (node (lf 2214846487) (lf 14362484822) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 999920078253801626) (lf 3514795)) (node (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 56630151028807) (lf 13134568224772871192612) (lf 3375413))))) (node (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 136353804124246) (lf 11745419427) (lf 11745419427)) (lf 98531217785703672605851654) (lf 130307497681061)) (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 5436448837) (lf 15772442795)) (node (node (lf 7895918115861830975622) (lf 14227767301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120639513) (lf 121510599237843) (lf 203416228479026)) (node (node (lf 12819112095) (lf 15435874321) (lf 12819112095) (lf 12819112095)) (lf 1144019321196232862) (lf 121510733455517) (lf 3227913))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 57729796874309) (lf 15638257831)) (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (lf 11215841098488869093392) (lf 5436465227) (lf 16980484331)) (node (node (lf 6789122479188201341064) (lf 17046683653) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559979) (lf 1540278906820018198) (lf 140754200363192)) (node (node (lf 88521290481808) (lf 125354526933016) (lf 88521290481808) (lf 88521290481808)) (lf 5033746499) (lf 140202699579551) (lf 3277077))) (node (node (node (lf 1630343) (lf 3490125) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 119311039013061) (lf 13282196222757367775272)) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825623077) (lf 5436448841) (lf 1925295)) (node (node (lf 120409073885339) (lf 14362001415) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 119311441764505) (lf 139104060407996)) (node (node (lf 15235080355) (lf 139649252048936) (lf 15235080355) (lf 15235080355)) (lf 55530236715075) (lf 7181492323) (lf 3359011))) (node (node (node (lf 1679493) (lf 3490135) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 954848892909928580) (lf 3539327) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819308695) (lf 14430150867) (lf 1941713)) (node (node (lf 10805813403) (lf 10200743953) (lf 10805813403) (lf 10805813403)) (lf 1564735) (lf 190221619183642) (lf 3162371)) (node (node (lf 125905692565667) (lf 128656283091016) (lf 125905692565667) (lf 125905692565667)) (lf 125908377215173) (lf 1876069) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 126458467762266) (lf 1384489) (lf 1384489)) (lf 127007486189767) (lf 1044961022799544484)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (lf 11142112670088899674150) (lf 14027432139) (lf 1941613)) (node (node (lf 10330428900450345598996) (lf 14630469637) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279021593) (lf 121510330785941) (lf 15168323762)) (node (node (lf 14966579355) (lf 16643981329) (lf 14966579355) (lf 14966579355)) (lf 4228259873) (lf 139103053717661) (lf 3244301))) (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 139653681234026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077023300) (lf 1044962122311188646)) (node (node (lf 5570224147) (lf 3391859) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 14027448519) (lf 139104127639725)) (node (node (lf 7969822190145161576584) (lf 1105937) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 122610110881943) (lf 1153058409375531192)) (node (node (lf 6644080675) (lf 138548666662936) (lf 6644080675) (lf 6644080675)) (lf 13356277955) (lf 1144036915530023070) (lf 3227927))) (node (node (node (lf 79791760605864921497911300) (lf 3260753) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167055019) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (lf 3422855189) (lf 14027432137) (lf 2089167)) (node (node (lf 120409073868947) (lf 15301640199) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 136903762026697) (lf 25636626494)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 7181459491) (lf 3227941))) (node (node (node (lf 918828892453732484) (lf 3440987) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 47830836387863) (lf 1106053) (lf 47830836387863) (lf 47830836387863)) (lf 12819161239) (lf 14698602707) (lf 1908913)) (node (node (lf 10805813397) (lf 12482723857) (lf 10805813397) (lf 10805813397)) (lf 8523341871) (lf 122610379350219) (lf 3227907)) (node (node (lf 1026915284114751620) (lf 117661971955796) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8412670170696942895236) (lf 55531981545509) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 139652607492186) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7896134315035445444742) (lf 1612345848116297798)) (node (node (lf 663569) (lf 3539303) (lf 663569) (lf 663569)) (lf 1433771) (lf 14027432133) (lf 68726792478797)) (node (node (lf 101715094462613) (lf 15435874309) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 990910679573217476) (lf 25233924152)) (node (node (lf 8191210140627843104918) (lf 17046683665) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 1135028616763637916) (lf 3162383))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 12101532530700077006856) (lf 57731273498665)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 14966972619) (lf 16980484301)) (node (node (lf 50031738724379) (lf 11274616839) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 122609976533143) (lf 25502392380)) (node (node (lf 6644129827) (lf 116559507521576) (lf 6644129827) (lf 6644129827)) (lf 13624729795) (lf 23622975520) (lf 3424537))) (node (node (node (lf 7379454313395251101828) (lf 3424597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430763) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 5704458261) (lf 3506557) (lf 5704458261) (lf 5704458261)) (lf 1387141674337452052) (lf 6107603027) (lf 15772475567)) (node (node (lf 981886983818403986) (lf 15704342535) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107757) (lf 1117012018962530504) (lf 141304358756543)) (node (node (lf 6778298403) (lf 136351925076026) (lf 6778298403) (lf 6778298403)) (lf 97926681079912863791333380) (lf 15369789635) (lf 3375401))) (node (node (node (lf 647215) (lf 3408225) (lf 647215) (lf 647215)) (lf 12685025453) (lf 981897982156300482) (lf 59930564976683)) (node (node (lf 10268893331) (lf 10200743941) (lf 10268893331) (lf 10268893331)) (lf 104465954029718) (lf 14698569875) (lf 17248919761)) (node (node (lf 14832607389) (lf 14227767313) (lf 14832607389) (lf 14832607389)) (lf 11732696719070832476190) (lf 122610245001371) (lf 3416479)) (node (node (lf 56628003282983) (lf 128657088397396) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 13134568226422340206660) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 138553766936676) (lf 101716168335525) (lf 101716168335525)) (lf 44535120453701) (lf 1612345848116068390)) (node (node (lf 1712273) (lf 3441003) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 119309428007063) (lf 16643981317) (lf 119309428007063) (lf 119309428007063)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 141303956185273)) (node (node (lf 2214830105) (lf 109961363914776) (lf 2214830105) (lf 2214830105)) (lf 4765294659) (lf 122610245099679) (lf 3293455))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 119311039013063) (lf 66527500738633)) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (lf 1466515) (lf 1827023) (lf 9298226494919463764140)) (node (node (lf 10404368998033204142098) (lf 13422362631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 999917878962077846) (lf 139104127525053)) (node (node (lf 12013838499) (lf 126455112319016) (lf 12013838499) (lf 12013838499)) (lf 15235375299) (lf 6913040483) (lf 3162395))) (node (node (node (lf 1417361) (lf 3359063) (lf 1417361) (lf 1417361)) (lf 3020251173) (lf 58829174300739) (lf 15638241481)) (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (lf 12819308723) (lf 5839151171) (lf 17114652847)) (node (node (lf 4093878299) (lf 16912449543) (lf 4093878299) (lf 4093878299)) (lf 103916332482716) (lf 1117012018828214424) (lf 17249067261)) (node (node (lf 6778363941) (lf 117661166649416) (lf 6778363941) (lf 6778363941)) (lf 125907840311491) (lf 15504007331) (lf 3506473))) (node (node (node (lf 1695889) (lf 3309923) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 1679437) (lf 1630361895557480490)) (node (node (lf 14429659287) (lf 12482723845) (lf 14429659287) (lf 14429659287)) (lf 466969) (lf 186922681647172) (lf 1153051262549885104)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 140200551866543) (lf 990912328639266970) (lf 3547567)) (node (node (lf 11342766243) (lf 119861129461846) (lf 11342766243) (lf 11342766243)) (lf 56630687899719) (lf 13134568226422339960868) (lf 3391797))))) (node (node (node (node (node (lf 548871) (lf 3359035) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 138552827412566) (lf 15503515811) (lf 15503515811)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 7315529805) (lf 15772246187)) (node (node (lf 1253401) (lf 14228168788) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 119311307530437) (lf 1859795)) (node (node (lf 14966595743) (lf 15436226662) (lf 14966595743) (lf 14966595743)) (lf 4228358201) (lf 139103053766861) (lf 3326217))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 139653412798566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120437257) (lf 15504007367)) (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (lf 11879702697) (lf 5436465223) (lf 15906726061)) (node (node (lf 7969714099905612644488) (lf 17046741118) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559963) (lf 188022327394326) (lf 140754200232120)) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (lf 6644359235) (lf 1144036915530088654) (lf 3293461))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 128107668906181) (lf 15638257893)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 3825623061) (lf 12396576851988690042896) (lf 2089191)) (node (node (lf 102815008776339) (lf 14362402902) (lf 102815008776339) (lf 102815008776339)) (lf 4094124077) (lf 136903762043081) (lf 2089087)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (lf 46734412128323) (lf 6913024067) (lf 3391779))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 12175328519692063703115) (lf 16712016073)) (node (node (lf 954848893111279748) (lf 57349) (lf 954848893111279748) (lf 954848893111279748)) (lf 12416508055) (lf 14698586323) (lf 1941681)) (node (node (lf 10537361557) (lf 10201735192) (lf 10537361557) (lf 10537361557)) (lf 4228341807) (lf 190221619118106) (lf 3187075)) (node (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (lf 125908377247941) (lf 57731139264549) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (lf 127008023060679) (lf 1062975421309026468)) (node (node (lf 139273) (lf 3424615) (lf 139273) (lf 139273)) (lf 1450159) (lf 13758980293) (lf 68726792478821)) (node (node (lf 10330428896601853558792) (lf 14630821978) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416524441) (lf 121510599237829) (lf 2039929)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 4094107681) (lf 1135028616763703500) (lf 3260685))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (lf 12101424440460528091144) (lf 1908841)) (node (node (lf 3422773267) (lf 3424627) (lf 3422773267) (lf 3422773267)) (lf 483379) (lf 14966989007) (lf 16980484325)) (node (node (lf 7969822190145161560200) (lf 1187975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276699) (lf 119311441649815) (lf 2072701)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 13624713411) (lf 1144036915261587614) (lf 3277079))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 7969930299079227113608) (lf 16712016103)) (node (node (lf 5704425491) (lf 3416479) (lf 5704425491) (lf 5704425491)) (lf 3825508373) (lf 941365585509941392) (lf 2089135)) (node (node (lf 837756402579759250) (lf 15301927012) (lf 837756402579759250) (lf 837756402579759250)) (lf 499757) (lf 119311307448473) (lf 25636626494)) (node (node (lf 2751766563) (lf 125356808634426) (lf 2751766563) (lf 2751766563)) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3211559))) (node (node (node (lf 647175) (lf 3490139) (lf 647175) (lf 647175)) (lf 11611234469) (lf 120410416439491) (lf 9150634525732254580904)) (node (node (lf 47830836371475) (lf 1187845) (lf 47830836371475) (lf 47830836371475)) (lf 104465954128038) (lf 14430134467) (lf 2105553)) (node (node (lf 14832378013) (lf 12483436602) (lf 14832378013) (lf 14832378013)) (lf 8523341855) (lf 122610379350171) (lf 3260675)) (node (node (lf 1026915284316102788) (lf 119860995244116) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8412670172895966150788) (lf 59930430971973) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 126459138850916) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486430125394151096454) (lf 1612345848116297766)) (node (node (lf 1187977) (lf 3342697) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 14832771277) (lf 68726792478765)) (node (node (lf 119307280507029) (lf 15436128358) (lf 119307280507029) (lf 119307280507029)) (lf 136351858360472) (lf 990910679573217428) (lf 206716307046456)) (node (node (lf 1318945) (lf 17046839422) (lf 1318945) (lf 1318945)) (lf 1441185969377509408) (lf 1135028616360984732) (lf 3211535))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (lf 58827026554915) (lf 119310502125765) (lf 66527500755017)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 1695947) (lf 16980484269)) (node (node (lf 50031738740763) (lf 11275395112) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 999917878962176198) (lf 208915598770236)) (node (node (lf 87650737709102135901454371) (lf 117659019165736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14161600707) (lf 23622975520) (lf 3473689))) (node (node (node (lf 630813) (lf 3473749) (lf 630813) (lf 630813)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 5704491029) (lf 3539325) (lf 5704491029) (lf 5704491029)) (lf 1387139474911428628) (lf 5704933443) (lf 17114685647)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 977398781112287384) (lf 17114587327)) (node (node (lf 3020234789) (lf 138550948364346) (lf 3020234789) (lf 3020234789)) (lf 117111478853827) (lf 15369789603) (lf 3408169))) (node (node (node (lf 9961593105864873607174) (lf 3440993) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 1053955576194228418) (lf 1630362445917470794)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 104465551376534) (lf 8043744303020015894674) (lf 17248919729)) (node (node (lf 1302559) (lf 14228267092) (lf 1302559) (lf 1302559)) (lf 12819325103) (lf 999920078253867210) (lf 3449251)) (node (node (lf 10846892702916925472774) (lf 136353669906516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 56629748359235) (lf 13134568226422340206628) (lf 3260721)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 139653278580836) (lf 128105521160359) (lf 128105521160359)) (lf 40136939708425) (lf 1612345298024710182)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 15906611405) (lf 13429788191944845393964)) (node (node (lf 119307280490633) (lf 16644087928) (lf 119307280490633) (lf 119307280490633)) (lf 11584834534455804051482) (lf 1761367) (lf 141303956054201)) (node (node (lf 270365) (lf 116558433779736) (lf 270365) (lf 270365)) (lf 5033730115) (lf 140202699612367) (lf 3490067))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 128107668906183) (lf 66527500738601)) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (lf 12550824099) (lf 1712209) (lf 1925351)) (node (node (lf 87421711769747) (lf 13422878792) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 999917328870719638) (lf 140754468831452)) (node (node (lf 15235063971) (lf 128654135607336) (lf 15235063971) (lf 15235063971)) (lf 8338874188302428700867) (lf 7181475939) (lf 3195163))) (node (node (node (lf 1679505) (lf 3408215) (lf 1679505) (lf 1679505)) (lf 7315234859) (lf 58829979639883) (lf 15638241449)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 12416606375) (lf 5839151123) (lf 1144042963649282222)) (node (node (lf 2214830101) (lf 16912539772) (lf 2214830101) (lf 2214830101)) (lf 138551150198956) (lf 1794139) (lf 17249067257)) (node (node (lf 88255274378863047984037892) (lf 119860189937736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182403) (lf 15772442819) (lf 3522857))) (node (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 5436448843) (lf 15906726059)) (node (node (lf 10671546515) (lf 12483338298) (lf 10671546515) (lf 10671546515)) (lf 991289) (lf 186922681647124) (lf 811091)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 140200551866527) (lf 999919527894007962) (lf 3383707)) (node (node (lf 127004935774371) (lf 125358687682646) (lf 127004935774371) (lf 127004935774371)) (lf 47834057990211) (lf 130307766132963) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c60dc0d509fd306631e83cf0be9305e5e685f4982b0acc52e4c1386ca0cd2608c3f30782114252ec76714b9303e1fe85209817302c4614c0d8d1a1bf2605caf909fd30264688c078eee22f438a4c0581aa0b52601c3cf0bea3006522888297ff11444b94bfd879e17d457a84fc963f13b458f4bfb846a08ec2b28563026a04e4230845b14a92fe657585f6907b231c41e4361875e123c1f7435f86c2019c1af4bf789ce15e25fac7430e822fce2c68b4297e316f42df8a230d7e28a25f7c2030455126624c84950c112fb6547847497d7126c1f44be989de104429f86cb0d92040c0454be789360fba5f2c6c7130d2f8e02080450a7e251a5f0c05d00be027435e86fc97bf27ac3208a1e97bb18bc0188033120618ec320891712262f6e2e8860c97b30c04023811297af2f544f1864113792f56319863513652f4e276857f0aee14fc05d8589029d29ae2c48a6a97a31c1c28c4b078a8a2c1a53fca7f0e2d2ee65dc8716979f0bfc38a4bcd95021c425e5c36505e12f26429877510ea16ca5e3c8bb0e212f160fe82f29787237c5e0cb370e212efe4548836977b081c1794bbb92321a3c4884bb996562ede57688ba976b09dc0364ba390b217ec3bd888696c70c4c3934b31923a2d8c5988b8311ea2d3c5d182f90e4d2ece0f882f2974715442a58905174624225d7c77f16c321742904b4f85f21c92598cb63123a2d3c17d8b30969f0be45c188f5175e24243948551120a2d841a98b4e97632b9c4654baf970623d45d0c54b0e512d8e48e8bb1170623d45d7890906261c943938ba10aa22d8a5d7cb8311ea152c5d78726976324745b083530052009c5b94baf97060c4c47a4bad86a61cd25d5cac70a412ea645f8860974f29bc2904ba591b621725d1cb2b1743215c3bc888517392e7e557887e973b18bc327865b15bb245456e8910901f1e6c453880e973707c430e4b9987fa18525cbc4e70e192e562e9870c9727174c351860a972300ac0138502971f1d3446c877f171b21cc2d94b8b89b615925c4c14d0afd2e0e17e8b82970f214c4678874970b0eb420b4b83804e00940d0811317031ed45bfc77710ee16ca5bec77510a6140a5bdc1a102252de60a6833c96ef1ac403647df8efa1f7a3ecc8bf0fb12dd6573887e96e70b6c5b8cb6b0e692b76015802915b92dbe1f2860896db18e438c4b438d6a2d0a5b5ca430ffd2d3e5a78b2a96d3290c42a4b678b7a18525b2c5bd0c352d8e595890496c31d844904b5f85720dec19b4b5d968a1f5a5adc40b15792d663dc877b11861c525abc5b316ab1d24573887296032c043ac4b53852e022a5a8c77710ed2d3e42c87350ef623525a6c8171697233c3fe4b498c6e1c5a5a3c6690e492d16467888096871adc0364b4190f61ee259fcaaf10e52cf6333872296770f943064b3987c2145259bc77711791ef646387bc966b22f445f8818966713b42cd85788f7f23243df4b318cd223e2597c71515d32ba43a64b2d8efe23643a64b2b8056009c5934b29918229f430b4b2789a61402592c3450e691f6e3bc87da96471c14590c7fb11b622aa58fc59908e215fa58ec2b9066d2c6e35d806c9633104429f4b178e6a2c5645d8b13919e2332588cae70ff52c3e2a18728961b150c3934abf8056009c55f4b0b8c9e1c8a584c543160f139429d4b058a8e1c8a581c77d10092c062d286cf01152bfe35786fc95fb1ff43ba8afb91761c5257cc77b10b12bde2808af5910a22a442b4af385ae2bc642c8aef90f6200a576c8cf10a52bae53b880095d322e4573c8db11b12b9630a8ae3955e22e2570c59b0a7d2b7e1fd861495bb16f42fc4adb91721c5256cc8e900462b5e15e82bb00411f4645b87d0900f1dfc4034ad5855e2b4e014802705ad2b462078abc959f0f9422b48398ef620e2566c6a90e812b2e2a68722959314843a88ac790c222fc46f4ac58b8a1c12561c4db1583100c2904abf89aa140255ec4e50a8214ea55dc77f11721c5a55cc717156f29fc3fe4ab5881e19542a3862d0e0e14ea559c7c30fcf229c3f34ab1855e0d2c1694aaf91b6222a556c3cf0bf12aae2de85f6955313543824a8f89222a3a553c4e50a8614e2552c28104792a8e1cf848108c60f5441e88c710492a86306860b093a1acc0364a9f8c1a182c24e83e8952f12ec54b4a9d83fe195c3164a9b8b7e1a3c33b4a999196226646d8898952f0a6c0454a958bba0082549c5bf0cf92a46125833c951f124c39f4a8d8e160cac2bc4a8b84860ce2544c37f06fa022a543c75d0eb12a1627e83f307820efa541c5d70e192a064408a7f919e22ea53ec8a911212926524800c94f705d419b4a79829a15e253bc779110929d61e784fc94df29bc42e4a738b42167c0454a718bb21c32537c77f10a1294e00681dd14a529b627a84f3004129ae2c3806c94d30d6c3554a67857e0b040104a658eba1d02531c6a50e8929860e681ca94bf1d7439f47978f2e1dae02c876b0f1529763b2800c94b7177c239868a94b3177c2f0802094af035c52ac00d14a701643b288c70f111ab63ca88c710911aae35686ab00d92946238859f0aed293e3848a36949b0d4c3994a4b881e14da524c0770ed223243cb4a478f2e01da522c73114871ddc4684a419156236c45c4a3f861e04b251ec1ff0c5928ee07e853a9473103c51bc2030c5928d60a7800f00d9) (ReplayFast.packedGroup 6 0xd943a64cad931601f403d85111957193c36f4c25981a31ac4c5875f0e4a193c4c383fd194e1dfc43f8aab184a22443bc88630a41329e1fe8b60981b31ac4c585bf0e3e1c8460685f710fe1dfc44588d90e92265c3638c8c8853262c6358ba312ee15444b385bf0c5e18cc320898712d61444653877f0f6221fc2fd842919520be45bd4ca98136025c5f74ca790ba22ac291870501d20ab41018c9b86220bca288c68f0a212e8e2df84d3079e140442b8779110a17ec556868f0c5e14466538992817331ac4c585bf018e02e44b38ba3132614444bb8c9b0a96154c4bd897309a60f3c28088570ef222142fd8aad0c5e329e3b08c0c9937263c4c58c6b0172259c28889770b7e326c4bd854912e6327e31e8bcd1559326e4c7898b18d602e44b38511018e048404d8097193618bc31f863112d62fbc4c34c9b92ee1c4463fc8bb0eea214c6504511818e2e8c4c985bf0aa2153c288898f12e618f438888b911761dfc3ba88d9110217dc63ac68d18ab297c6204ba38b7e1a3c5d189770aa2153c4c789730c7a1cda5d1cba3131e1cc4468877710aa220c6508c5512f52e8e63a855312f625cc1e78ba3194102e663585e5013a026c02f805d18fe02e435e8c9b131e327c31786fd0ebe32964cb8ca383422d5a650c4d309fd31d62a18c4318ea25da64fc98b0b7e31ac4c98c010bed323e2f2898b0b7e026c6478be09937326c4c94c9d91761c5a64dc98b0b7e1cdc317863f0c6225ac4c38c951933291438a4c978eea23343984c958136025c17c8bee9927262c2df87370c622f9239bcbcd0bed02e605c875d0e6d31ce54085f68e6f041c39b805b11e631ca520c70514821c5a639cc730e8532463178c8f8c9e32365cc89868173323439b80b901c61d0a642c2070c592ffe04e80970c5e19045ff40e380be016c64740b9931616fc63581070e6e31fc64680c700fa01e402f805b11e61d0c288897701c6007405c80b708ee15fc2d78c85131e310c63a4c8d991a265a647c5110b2132363b0898f0616322e38a8c899172321e3bf88d90e91321664288810eea22ec6114c858e1e31fc0838c6b131616fc04e809700fa01e402f85f70bf618bc31f86310c7a0f044b5898712e630e422885590b5e1024288850908ee15da63fc98b0d1e264c63f87611907263c5bfc30b03421c545bf88bc990311dc2bf4c7f8e6e1a344c5868f0e82264a63ec36b18f706841c947378e6e263c19f80c718d60c1463ccafd05b531de18587168e6f041c02d88f30e6e25ec2a180e698eb17ec636c8850ef2215c2814737867e041c02d88f30e6e31b43468c4718e714440734c718bc61c3240fc8e507261df63be881e98db0cfc39b81070ec231ac4c585bf18da23643bf87fb10fe31bc2fb862f0e4931b619f80c718d6262c2df8c6d0c5e17dc43f88850efe1de442e88010cce25cc638864f130d31c61fe85210e060b62636c05b11e631b44b9854d01cd31b6635898b0b7e31b42fb88850ef220043928c6f867e031c17c82da8e6f031c635898b0b7e264c347873712ee15344b98c57119623443bf877711b2220c2fb8c6d8c66261c3638c408e6f134c39b84fe98d70734632898f18da31ac627473796d21cda636cc65131e076c188896a98d7026c04b86690459290e52188829863026c04b8c3098cb17c43ba88bb18c931a6318871098cf18bc3884c65839a026c04b8c6112d61c44317822d18c70be438a4c618c7e1c4262fc20f072131761e283f50861316e26e8a5c98b306840864c578d1e1cca62ac5490a8a25cc60c897698a7135c26c8a5498a316fc34883d10be917c62f88c4f83b625aa626c64f0ec21c92625c8db0f61303604e809b1819032e49588ef011a032c0698a54989311dc1de870c988f1d8439f4c45855a1c12621c5470a8625cc1e78976987723243b44c39813a025c32c840f08a11e5e0cf86198f2e01da2f8c1cd0be2261c04d80970c3109961328261073118663298203044d17c64668853039a262c2f8861918721c7c4c7871111721dfc46c8c3b18831d244cb4c3f8cfa19e42418462987316fc04d8097044608b40f8871b1872263a61dc75d132630a634787308c33184c42981cd131616fc04e809b012e01f403d85f10c321a3434786930d2217cc37e89930dbe19a4335898f0e821cfc614822303e230e2614c33f131e25cc42985f1115a1ff42df82f9043e1c5c45c877f1116185c30a81a907fa0fdc4bd8c290b0615144bf896718761c1461ec2ad055e25bc1bd82f70a5a1d6261dc92b11de023438184e3001a1d943b3878900b230ce06882d4985325cc1fe897b07e625dc61484fd09a214fc08e855c8be318c431985f1131e25cc2a685470aa625dc4bd8967164f03545934619910207344c585bf0bea30cc4c782ff0c3130e630b888b186f1dfc45c87108c33262c2df81cd078218644b983cf12ee30cc4c78717117a1ddc43b88b90efe222c30a83fd083a25ec2a28967186b06842db4c338136025c3348c31862208b230cc09d0136025c335822708a208b40f883f305f21864445877f11721c5c188898e985f089c616c1f10c2d30ae17f82af06820b4a614c3cf07fa25ec2cd897f09aa13f2613c78900b130962df809d01361a3437e86c70c5e18544c34c23860a1c52610c35305fe30266048734948b291445e4c1f8a8e154c4bd8967183b)) (q (ReplayFast.packedGroup 6 0x34162e286149a0704c42b24cff85720cd2658c3f30c29324e0638cfe9103026404b82f90616259c07e85450259107e02d805f0b3616542f8809d01361d74360841f14ca1bf43ab86c71102261a637c0fd160d22064c585c50c5e139403d807900ba016c440898f0a86196c3348727130631bc4b5488189ca2dfc4b3854516fe259c2e2862f0e2222e43bf888b0c2a1dee1f98a3a883f016c02f859b0b2a1b0434686af1306340c4c7877b0132025c20f8b7f19610e261c485b28ef731ac649441f85f2016c02f859b0b2a1abc4c18d03131e1b044c585bf0d1a17c4272809d012e1b8436389870c621c4c45c88bb11861dfc3ba877b111622043dc86150bea0fcc1e084550a7614644b980e9022a031c20f810f12cd313e3358c4e9a07016c02f859b0b2a1d742f885431a031b843914c6f86ba076c637877f111618541f9853b057204043868151067a07241294c6f8ff621fc2fc8c6f19ff0f0428c4cfb99ae1c323b3c1db155517c602f805b0ece17c42cd85908be32a143b3897700be016c4cb859109da15bc2f886bf130e33ec67f877f11b21d3c1b2836b12de0ae43868685067933fe317887f11721c444c786670cd2196c4b9896b13060f3c2de8cfd83b617e267dc6a5013a026c37e876119f3263c67bc749198f331c46c4cab963a25ba2f8c98b132e1d2404e809b11b223743bf877510fe22e45e7898f0ec217c44c1865b15fd17c6338807d00f632ac2df86710a221c8c2f88c430bf533d65f7896a99e71a342fa4cf1813a025c677c40f0caa151c22a4ced8a8e1ca2675c1a10b6533a606a82d699cf19a44b54ce58cb6260a671c8df19c322fc4474cdf83b60b4c5758aac99bb1a9436f4cdb95fe260a65fc0d518161c5a658c96718ff03f40964a8580be016c2cb476780fa01e42d7805f00b6165c03c807d0b5215b44bb897b18fe32fc3b38cb10576263c384892f11e60af40108bcf09a622e445d877f0eea21744298a850a4132c64bb8c1f05761d6c392870912f624bc479865b13063044368898719aa25cc21f8447077e0af40104c1f8626307a0dec05d11e606f40f44c1f92ee259c2ab82f9055a307c06a88590ef6200c16a82b919611d9e65f807900fa16a42b7876718fd3366090811d0189335e00d801d0bc5334e42f88cf11591d9e386897b12ee1d9c4c7875b19a629c42e88a95130602e421480c518221c9408e8776982318bc6084cd392ee25ec269807d125e23cc4c38cd30baa175c20c802119ae25cc2ab83fd0a4221743bf88511942031c07a80c499af027404d80970cc2114430186fc99a7261c4bb897b130633544b9866719a533562698a6f87fa0f3c2908a6f09f9334e04e809718ca0ee41d9845098cb027404b807d125e017c479841907de11423c4c75b0c5e18d4392896b0d820c54214877781aa259a3b3c97712f61c3c2aa8bcf09a6027404b807b125e017402d88f3117222ec45e877f0eea1ddc42e8853110221dc2918521194213f42d885b301d202841f980c707820e74242819f018a114452c862f152a261c3b38253004217544c18c6515561a34532835d06f60cf23b3c98b125623bc04681a70bae00344c1876518ca1d9c55587890d26016254ac92f11e6176c54a4cd18ba21c32667c099012e0be4185812d12cd332e37e86c70d5e261c661c631130531fe4bb897b1996263c6618099012e2dfc4b3812d024e0be40638c7f0e292d465a888bc999701f403c805f00b6332c2d7875b0b2d332e6658726974f2e9c6504ccd83b60b6a665c97b00fa01e402f805b0b5e165c3ad872312ee332c18989669997035465088530eea1ecc188896b03422f643338972998725ec4bb807d00f2017c02d80e90b5e165c665898f0eb61c9c66182f912ce0354650885303421dd43d9810c999725ec07484d30a46332642e8cc78efe331645c8bce98c7318c0974cc38132025c02d88f301ea0c4c072812e9983115c4b94cbf80be016c2b58590997b2e9445c4cbb8c861c5a658c34112dd32b603c805b01860542653c45512e5324609382e5025d31164c585bf18d6304428885f710fe1dfc455888b191e179404e809700be23cc36389870c2a0fcc1fe89730a9a11444bb83ef0762134c1d98c450e19323e4cb898b182231ac2df851119693046635898b0b7e30443338cad12e617dc5cf8c9098231c6c635898b0b7e30444c9868f0bee21fc3bf888b184b199c647897298231c6c635898b0b7e30442fb868d0e7e199c4b98aad12ee30942828cb109b625fa608c87f0efe199c3278973130e329c26884d309b625dc658897e8ef3134c27e44298852199c214854d12ee134c635898b0b7e027404b85111976214442b877f0ef221744428521182217ea65dc54d194225da65ccc110a4132de1f98450885325cc214862f0c6619044c3896b19530c446544429931631ac2df8429132e32b465ac5f71747321c43f442992e610a426d897f09a2262c6358ba3196225da659cb750bed32c62a8896712e602e463585e5131601e402f805d00b623cc3af8cb10d7a160c28d874307d60ebc1d9801d0afa1c34195814e996316fc04e809b0dfa19a4327896b130e011c1fe861511161dfc418887f086217dc1e0868f0a36160c4c9442988523096635898b0b7e30346128997195a17dc43f877f10ba22ac46c85230e0a03a415682f1195f) (q (ReplayFast.packedGroup 6 0x31245e94be59326038c276841f00b601f402f859717ca1c4445d88c1119e22a446688910d8e34a43608987131618541f987311a8e14fc346868f0a1e260c6be8d7f0baa1c3430786090cbe06f26bfc8f3125e008456b8a829afb007405d8c8097cb2f946bdc6310c6e260c4b985411aa93596344833c9ac301e402d8ca695af23cc4978ad69a5701e402d82b9194f0af40a74c6389da14fc08082b905762f4c239802081c7016c02f859118c6260c695898f01c6107c479805f1ac2329c4bd84e51a8e14e4208840f07d6330438888bd117e34c407e8966994f34ac4c78d610d8e265c6b88d2b131e25fc26d8d6118c6260c071809d012e1b1c4cb874911be22fc43088bd0a421c441f9863d194d3586695898f18c6260c071897f130e18c42de8d611aca25ec26d8d7312e635e61fe8d778a4218546baca7d10c535ce04e8097125e01f422a845707ae10626b2cd2b131e261c63189830b7a18c4071841f09ca220429b83f30c2a2aee55d888a9ac33594695898f1ac21d744cb8d719912319a606cc0d0e9935964c38d651a56263c63189830b7a18c4071841f013a026404b8711118222a4448861507e6351c4bd83fd1a7a25cc4b3844f0a2604ba6b7cbc30e913596695898f18c6260c31882f91aca265c6b6cc890e2535ae46f87489acb358420f805d00b635ac3ac4d2b9ac2038c20f805d00b6359469589970eb21c8c6b5c6e10e8235a61bd835c9a573594071874911b2236c4398d2b0e4d337604e809b00f601f466e86fc9a570c4c6954d67862a25aa6b2c7611ac1358e67187489ac3016c02f85949abf049c4b34d5d8d1e1afc4c54c6380b6017c63185949ab717c43894d558c5e18dc6aa48379182011c4548837086135661b282ee9aaf19845674d55959e25ca655c36506d632aa6a9c4db181d2b3e04e8097159d35463888d4f976e13f2646c07d00be007c0dd84750d15318e02d805f0d5e318c36086bf0ba6265c4c38d4b131e32342c84d4d8cba2dba6a5c6af013a026c3b08d498cb61bf2646c74911be22fc45e87110c5e18dc30483e512e5318e35780e3013a026c04c809700b6017c64685d10c8e1b1c30486fd132e1d844c785910a261d2446f88d9117e236c45e88730b6606846318966991b262c35780e3083e027404d807b00b601f402f89870dbe17143ae86fd0b2218bc32d865d0cbe263c4b9896b06061c5c46088a91122323430a897b07e6351e272853695df216457782d49a8b0f0427e4d4386d61d2a53fca7f10a52eae5d5874889ef006c00f84f69a83196c3924d3f8b7e17da3ccc79900ed32363638d291919336e522871095cb2b943884aff8c8e1822211c0e90249038e4bf8099012e016c02f85910b2a038c2118aff024a15142a782f912f625cc26d8d3f132e1d7466d4d3f8aa2263c2a2897b0a9e25cc26d8d3f0e911e6e03b879b114e1ebc0784d3f91be236445f88db10c222f443985210e32108621085b0981b2aec46c4aff95fe263c2a6854312e625ec26d8d3f181a261c1fe852110ca21ec4718c40981b1d8404e809b0c9e1afc39286fd0d5e260c3278ca912d619046064d3f8a8625ec2a689730eb6336e04e809b0d8e34a44c383fd0a42218c45488910c2a18bc3198cda9a731abc5324ccb813a026c3178cca95ff34e44cb896715fe34f645e88bf1a612bfe3ae809d013634f4363898718d2260c32e8afe9a7b1c3c4b9855b1a5e34ee44087189a73328c4b34d3190ee33aa211c0e90846265c698854512f6136c2918d3790ca21ec47187489a6303a44b38d3112f6136c2918d3590ba236c4398cea9a63150c4c78d2796fe259a211c505083e349c2a085450a8625cc4c788810eba1d64174870d0b76108c4c381011529108e697896701d2068438c88c1117a230c45488bf10f6224443b87b90c2a16e4211811096a306842d98b510e3132561868c9512d534be31b8be49a4f25ec26d897b01d2148c42e88db10e6349c695cceb12cd349e45c8551179e263a43cc87b10f1341e2728a4a967f2cfc4c34c25803a05346404685889e25ca33fc92f11e61a1433f870d184a299a58aca990cf11ce658a8738984b1c2c2398a5b066615fa311c6090c460efa59fc5d113051dfe268870c8eeb34bc2d9441f9a4e341c20f875f131e30844c945f19a2a22ea20fcd271326341c20f897b0be21dd44c78b3f0c5e196c4c18d2b0e6a232c3bf888b0d823092695cd2706a6264a59fc7230e4a15442a683110d8e34a44b3897312d6261c0d083fd0c7616cc59f86148eeb264c04e809b0d8e1b046948987131634ac37e8be10d1a1cc44668775117634c44b98d338c6e1c42698c09d012e0f9422b854f0e2a0c2c4b34d2b8c5e319c45c88bb0efe1dd444588cd0c2a1cc41fe8d2a9a5f2e944394d2d8d82262a695c68f12e619744c14d298d8e1b044c385c51315349e20f85f100fa01e42c185a89a43027404d8d209a4b0d4c5d84d23813a025c317863f08ae0f944c14bb197621cd2690c6fd1a3f1a3468ec7311a372ec43a44cc1813a025c317863d1981346668989669a2f21d468ac775119a2eb220fc41f1a0f265c683899300fa01e402e805b06c60d4c39a88cb0efe23643a6836506d625bc15c85ad0ade0cda689c1a11a230d4c687c5b30e6a343658988749a17026404b80fd1a130c4c0964d078be201f403c85830b59) (ReplayFast.packedGroup 6 0x18cc5424b9f875e11da5b0ca110a9a277a542c615117b2e7c2fa4861805e05c45a1485d905a1b3c36086c71436253c4898a17143227c42e28a5f0dc22d0c391835b02d2150c2a689cf13fe278415783fd10aa134426d8a0b14e615e242ac70519a61482429c3fd0c6635da416c75d0ebe28ba3fec02f0066146a3b4c9870ed21e2e36389968ed308c4214898f1ade264c3a3862f0ec63482118c429131e260c33f80e3013a025c2c1897709a608c44c387690c5e18f44b986c7132e1d2446f88bf10aa218465c84fc8ed310a44c780e3130e19fc2c1897709a6147c04e80971aa21da41e083cf0ab225cc32884568ed319fc071858312ee134c214898f0e22354445d88bd11720f041e883cf0792233c45f88db10a61ff443b885d09fe031c4b989871256027404c8097011a23bc29085230b6216cc1f980e90142129c0af8451024a101432c82f9105a25ac464878b0ed2016400681d7069e0ac416942318cfe038c2c1897709a610a44c78983046231a43e3cbaf117108c6214898f130618c4118871f986e2172118c67f07e6038c2c184290a3e263c38f8555130618c44bb84d3013a025c6348d5111760f041e888cf08a2214c27f898f130631a445e88bf10ee22ec46787c70802100c29185b10b6602840cd819f083616f4495808d11de19ac263896b1092212c46388c90eca1e543c5800d00ee01640f981d5056208c40db4a6f855e0b4a46cc4fd15ea17e238fc9830e3e25da466c37b05ed1c7e31884d318d2354445c83c111b61a145b0442981c623342c189770852261c33f8d4b13062364360871f0f131e2462248d981c623342c189771a96260c3b0867f0852261c66e866719aa25ca38fc0e3119a160c4bb8d4b130619fc2698429130e1c7c3338a6f12e5233654288cd0aa2259c6898992919b2a14214867f119a196c46c899718231d7c39148d98cfe10a454288cd0cb6261c28f8d0712e60ff44c98099012e01ec03e87471a3e1b7c3a485d311be236430488bf11b6144c43088730a4e16cc07481a11abd23364c9851f130630444c385bd1a0e25cc1fe88cd0c29341e3338d72919b223444788cf117e233446f8749132e323e3608c639852262a625c68d0e6130464c3862f0c66304260fc1f10c3530466b989728d0b027404b83f307fa1a12536c2b905ed10a635f842894cf15346ab4a5996d213f2445c8bf10a90cce199870c8853193c214871f13261c8c69288818ebe31023bbc2b90e191c7e3b08722885319fc28f80e3083e027404b88f300be22043838c4b0bb617444c180b9111629642c183ef08521c7c3928627188a11445ff8d670aad1c7e071858312ee026404b871f024a1dda52cc88b00be220433f805b0b2e17444c1809b012e15344b98be1188a1c7c3208629045625aa445c8810ba2260c608867e910322044c9805b00be165c2a88d18910722fc44148818cfe147c07188f3125e017c2c188811a961d8436389830e4a265c6478c1f0e1a13cc53683ef11162ffc54e896a9117038c33f858312ee134c1f98baa9103192460889828cff038c20f897b09da19fc4c78a670a7e296438682eb1102261c327862c9103038c440858312ee25ec33f898f1116152c4b384ed14b21c34497841f14ce01e406a88f318c6262c2e28d7d130631ac6834d7d910219fc695cd4b131d341e2a38973188618cc63685f894b325ec20f867f131e038c2768a670a7e222c2a389730a96259c440858312ee16ec625898714b234ac2ea8d0694b3107c071897b09da299c29f88f3125e040452c4d2b89da14fc62589870b76151c4b9854b12ce25dc03e805f1afa35fc683c983188618cc63585f9110a22a442b80d50a05312e03e805f152a17646be4a6792f619fc4c7888b0a8e24bc03e8c4b0772299a625c0e312f613b420f8d070e19299e53384169117038c4bd84ed083e19fc4c7853707e614e407488810b0625dc685810112ce341c38685bb152a34ac4c387270e460be4317861501aa222c0d08c4b021934ae33f898f0ec222023dac8bf0f69341e6958d0715ad360e69488e09a0f0ed42bf4c498d1215fa440c97b0cfe263c07184ed083e016c02f85970a862a9c29b81011326150c68584ed00b623cc497807d189222043948667170a038428c4881930e016c479892f00fa0c44070896b175a146446883c1170a22fc6ab8883130620d62de863519f91ee645f88348cff25ec02d805f0f72220433f4bd38a82341a440c8810b2d19fe5e9867f0e1e1d8a6b0c65312d519fe5e989971326038c276841f00f601f438a88bb117a233c45f88cd11be1cc439a8d61067e1b7c3a58365164a32ac4b78d2b0cfe0cd26b0c09d01361a3437e86bf0c8e262c3478982998705842d94a6781c613b420f88f3125e01f402f84110c4e1c345338d610afe1afc23b47b981c625ec276841f0f7214fc29c8cc308222b5c313870c9987038c276841f125e01f46618549082e0ee41da870d1a5615fa661c98707e62f4c07185830e1e13b403d807d12ce1574611840711822b5c454870d0dbe22442dd85d3198618523dcc0e30b0625dc4bd80e901fa259c611830b0342230c43d87b91b0303540864d2994fa1852624c4ed152a10445f2cad70e192f4e07184ed083e01e403e805f17ca1d743608ccb0d8e1d644c38d290e22230445488910c2a0fcc29f837b05d2)))) (q (q (ReplayFast.packedGroup 6 0xb52413c84b1192209a6cec66d0e5b154c3964d978cda365a6cdc0b702ce03920e1c1c303820cd26ccc04f0aa604b26cbc5530e513656148833c8e5719b42a3872a8d5b131c35680769b27093c19a4d918cda1ca2112c1cd0449363e276870c9b170fcc6c54d8d829606526c5c4bf089d3626117833c9b0f198c3924d8589b627ba5bbc3e30c111ace3598b7699f7030c67d482b918e20aa6bfc20305dd223e45f888f0c2d35f610382f69acf139c2c1874317ee357e2bb827b02d22a3c0364d578ba210343164d258c6e0ff43888cbd0a4d3486468887719861cd2642c5dd1909340625d841499bb0de454b4c43852a094a5fec58d0b1601b25f1c06900d60d725a9c19307092cf6318871315c6186a584c34513a52a7e54f8b0180661832554c5bd17f92a2645687049123150c59e4859883a16c2402c1e30c151126366875f1122147c224859b09da1d645f186cf0706022a224c6c70ebe1cf4360880510b2005c00c88ed129e196c35787250e461cfc532854302ea2fac22483590b22221424b81e904421bf242cc6cd11221d7c58086c70d822014366875f0e7a22445448c430892150c2a58a650d5e285c5058a19139e27c44d284d50b8a0abc06a885909fd21760218b52900b1b343af873d1122298455485430e462cf4621862f0cd20cfc367880516122172554ca610d9a1d7c39e889119ba1a3453284490d9e201442e893f1296250c1e784d509fa216642c8aa910f622ca66ec6cd0ebe1cf44488cdd0d9e2014680885c99bb1d7c66e8d198cd2347a680ca6112a624fc4a589430c6629ca66ecc430a861d7c39e844914ca1a9434688910d8e29845eb86cf1a021d64366880507063372680c5a50b462f5c530880519bb022c49f894b14e6250a621c75f0e7a11246808a64967b13945fa8b33805e00cc28c4b219392271c4e6882d89aa29d239ec5471679112636786cd0d8222443af851f08921cf42cd84ed0b0e1d645f1808b0316063c2bf853f076a11da39ec4490e7a05d4416875f11221b3436788050d821b1c19f8b2100d6018c13b8b330032254c4ab85c51886253c32d88850e46143c5f54c4397aa2c22599c08b0b4a1d640c78aa70b212c260208045127e2c2449b4b21889205d41ae48bd83b60f3c46c48858cb61842224c75f11221b34367880514be09ec35786b50dc21c9439182f90a9611242cd84ed0eb215e40c58169146920b63af88910d9a1b3c40286690e4a1c8c17c83150a8e22f461e827b0e7a1abc1ae816916661122402c2ad055e2212224c70f0e5e112436086c7067e20144168a171416269450c80d50b8a2aa459082d4905b1b1c19f83cf105a28344d384d501aa2bbc27e4c3d8e7e1bf40ba8c3784ea0d7245ec6e511792c2617d8cdf1612250a5aec4e50a86145a539c3cf155217d453b88b0917b133c24b873e91231d7c28f867f0e860cfc52f868d1a96260c360898b0b7e1b84392872305f2150c2a58547188631ac4bb896712e617ec06a889111122c0c16a4891855e1c0415686c70d9a1b3c442867f188e352c61e89870d1a260c0f883cf0c6622f430b4885910a21740208043119921760458a8910b9221649d8a7290bb16943ac482d8eba297c370872505f21a3436386c114c20cfc4028633079e337c2fa88851152200416a80d506222662402ca5f0d6a0cfc36786cd0d82240c49f899d168603540b482d5112220144ef882109aa216c27f4449905a1b3c36686c708922d7452f86e110c230dc391854314021b1c36686cf105a112442e8b5d14be218461b86e10e46150c4858b4306b6272c157854d13ba1c9417c868d067e18cc65c8311136d32e60ed8cb90ecd30de4ad8a050116139428b8c370a35334e4ad808a986f01fc2a085a5170a1d645d7c18f0a7d2d7636786cd13da250c539c08b0dcf16941c1875888931b1c360885d14c21b3c366844913ea250c4838975128224144f9808b14be05dc34686b51686055c1ad816913920abc44889ef09b61b9a448ca73077715e42bd83bb08ed112636386c114c21b34224889114bd29862de85bf1441224643086b509ce146c0198b9f1686214e0b4857c88931b1c36086cd14be30dc43086e104f61a3441686cf0892146c28e87070e1613a427588531446254c48b87250aa215340108b4305f2269c4f1835b04aa0c445eb891703de26f40e581db008e07c42fb8b5d0431214e5d787250a9a224442989029123153413d868d16860d6c12a889110a63462448c8b1115222144488cd30c2e18540f883fd127e00845308aaa99a70c445eb4baf8d1a256c48f898d12b224745148a1101162d0c0bb815706b6275415786e78e0a22c445688a9119e227c42f86770cf22b0c22d823519b9112636386c10d9a297c61b86e70dc21a3419f882d0d9e0f040198b4302ae0d6c6698baf08921c8c4ad898d12b224745148a1113aa022c15781770e0a22c44548885113e17ec33b867903ba117c22d8cdd847218623cac8c70f2911261e08cdd116222a444285f50bf618d40e6844913ce2f5c68fc3110e491126283854d08920f5c4e0822d044e07f416f8c7099bb34642a68cdd13a934664e38cdd855e1c12669c3c11446274439187250a9a0abc17c8311137a2f5c0ed85f519732bac1694c3790c21ad434684d109b6146c1e0803316862e7c28b81690afa2d845068baf87fa) (q (ReplayFast.packedGroup 6 0x214442d880d160615942b18a6f026a04e423f8de4905f170c2e085bd007a13f465083cf019e20ba706c4d5055e382e3828e09960623b2703cb4b11d9381601e84a9105f1014006882e9c07378c5044e01928a25e448482af15da208c6fd84fd0b7a0be41e78a0113ba19543924dff942a37f66f189b89bf70abc5768b4b10460b5c53785c10b86035c067834714ba309c6fcc3d109f937de2328df58eda21026f9c2af060618fc0ed87151772354445d88b911860f441e48aed1696208c5d2887919420b4c2e185210b62035c0678347007a025452a4df1904616f45004de98eb237a26f7ca030da228026f4cde71bd237b64e08a1b1bd7378c4ea4de99bce37a44d889cf0c7e35ba6f4cddb1bcf28c450f892512c226544e289d91412372c4fd8a1503b6136c3888303055e22ec6a88aed1696208441183d1079213fc16985650b86028c0ad8de5868e29526f1c36b11da3786588874c9bbf1efc5234ddd89b6148a6edc2ff1bb31c546ebc8b91bab2b9c6a148ed868223b26e9c519075a14ea6e8c5a30b4a0062257c4af097211526e7cdc3077214ea6e6c07d00f216b26e5ca1f0c7e27126e4c6b300da0f9c3074dc7852a0a640e54dc580fe020c2d44dc3808a010429d4dc1897210626dfc5c50c2d32e665c8d9d945a1a3c50f4d01831a053a65cca2d12b6287a580c0b913052a2653089638d1e17d24afc8a710de256e2df85f48b5700c458045a78b56021c2d34957810601fc2d7495389d2177c386494f832204124a5c09700a9251e675899a928714640b98514927f13ac386493b82020bc249bc069029d24ce30788bf837622fa497c1db156124b618989a492471534487c6550e5123b615782fb11d3076c16948db85760af443e48cf8a9a23263308728918f06841838398917f09bc0f448b783b22aaa45ac635197122ce2148c468043242c01048b1920e22c2457c923115d22ae48f88aa9153249c45448a79236229a43ec90310f921ee47b887a90e3245c438486f922621ba435c8fb10d521a647f886890cb243c432408b91e6022a426c8f31099211e4788846807f00b401f403591d600d2409c02310250156016805480a300b40284053805a014a012c08f004901260478048809b023c0264025806e0092024c0370091013601b804c811723b404540198032022a00bc0170115005600a808a8043251c01048b192860082457c95f004122ae4ad80209153258c01048a792ae008243ec93f004121ee499802090e3254c010486f929e0082435c937004121a649d802090cb252c010484d925e0082423c92d00410206040802080ff01fc0104045808a0082021c043004100fe01f8020806b00d4010481391d20082041c08300410106020802080b3204c02c400d902600323c3c8130f0d01de43880768ee321c43b847a790e21e9a3b9c8a70ee51dbe453876e908b229c42647f7914e1fda3b6c8b70ed91f3645b87cc8f5b22dc3d647a3916e1e8a3c2c8b70f0920fe464883e8fc723243f147e1918e1f823d4c8c70f511f1645f87c49047233c54443ab919e0eaa410c8cf10d5202646788088f3f236c3cf478f91b61e3a406c8db10d109ae410826a836f20840db47ef904220323ddc8210f75122e43d848a816721ec05947ed90f621ba3f5c87b10c91e4e45487928e0b22d438247c991661c123e2c8af0e091e7e45587048f3b22c438245cf90fa173a255c8470955122e422848a8757208c1d5428d8fde0a32135c7ed04d51e4e3f5826a836f1f240db478f8f8a06da059c79f016501de3ce807680b31e4c02c478d8f1a01623b9c78f00b100363b9800c8ee31dc4006476f8ede00323b6c76d0019337e3208cde950b16f45424aa98c662aa2311c5db0c452fa600c8be899f701146804cbf818233ea646c305197d309627a8c248ecb00a43b24b3d8b7a2cf20dfc1bf1919341e2a68d0697c3026c5f04d998b8a187a6bec3151b3933760228cdc9aaf192c6ab4d0b857635f2665c3151b311d9e31a876695471d7466542a581260a9206cc02701b1077e01481de81e700e407940f1807203c20fbc03b03ed07e601d81f8880b00f420243d580560f5254ec02b15450f4e01583d28097177454e4025804a012a024c0250091131e04a84c6809b00940264ca98a96342a5c2c04517092fae0198bea97cf195c6544aa580662f9a20cc045083110560228414882f011420b43ed80660fb202ac03f00a9133e04e84ce81c300bc07040e5805e0392155c09b0555069604c81a480a300fc0284053807e014a12dc25b15492a5e0228a96820b010408243e980660fa2073c02f01cd07be01881ee834702640d1420b8086082a1f7c03307dd0fae01983ea87e300cc1f841ed806207b20f5c03103d507a601881e89b3700bc6cd4b9f891e2e7a1b0c03306c11f2e33187288ecb16f42e385c9001a077c3b288c70f9536f60d082fd072536ee0ba85971b7301ac1b14ac588e21a2a456c8cf115a2b12258c4b10df92f0631e8bc0913f22a444f47398e721c526dbc04f025d1ffe45f87fe9137233c44d4db5831a0cda6d9c24906691e563ca80769b630ff46824daf897e16da6d6c1970b710d5e1ab87349b5703441ab82d48f23016443887909b53136c2904da78dfe17d26d2c7351626217a6d1c5bd13e1203e4078076987730ec0064da1867e0cd26cfc33f018e) (ReplayFast.packedGroup 6 0xe9c0da813702723312714c5c51c15389626d82af09f20dac17d83410e9a237c46e88e50ffe2ea43e288090efa29bc16a85210a460c7c6de8029039e028401e83a71c2b04d46fa4e018a1e1cfa2e7c1810b9e28bc4e18dff1465173e2f282af1c0228c44928961138a282450a830309b61c5445d88b91696208c5d285bb0a42148c1d3834118560b540e681cf01421dc470f8e15145a173c35483fd0c1e0f944f54e1f8d5e182a70cc17d0ad138562e28647144d38067008e03940a37fc4db4e019bee380c6a188df166e380446f8b371bfa23943be8e0f10122d2c15784f9123a25641b582fb068236f416a831f063a29bc1c88135027206ac0eb82a101b21e843f08a5d0b9608fa709c4e907be0efa701c2af1c0626e426d8e0b9046386a701c2af1c1e208c26d8dff142117b62e886088303169c18c85ed0302287c7018a1b1a8623943be836b068236f44d28551125a1c9a701c9bb1bff375c6fe41818b4e0c642f681811bfe28c44e288ed156e2f3a6ffcde31bef376c4e04181830228246f189b6830306046ff4df581b21dbc3d2434383b20d0c15182351c3137ce2a88b6290e704e452a418189b60abc0c089c510e6208c7074873926a23e415784f90b82170c1b583410e9a237c46e88e50ffe20243be831f1b7a04d409c899914ba15443d0872701b20be416a4181855e136c38781db030221cc519874d11be37cc3e24873855e136c70581db09b61c3c2dd85bf10e616342148df30e9a249c5168bfd11da1aac3fd8741101a09c42b184590d1537ce2df85c30b8216f426d88df11ba220c5d488210a4215942b1803d166204e46fa8e0290e716fc43985c30b82076c15784db0e1e1d3446f88dd0ffe2ea440485210a4600f45988743067e0b64537831f01420c0409b8cc598761eac0784181855e136c0c08e0a928f1e8c3c641819c0e170c2e084db0e1e217c43a85210a4600f45988181012216c425388ed06ce1fec523880d187602a42b240958a9a19543914091812a02442db4873945a20ae352873e8bdb17b41b2882b10e6272447e89391362273c4e689cb09aa251c4ea83030c7e1c546a888bb11720f3c1e48aed174a13fc06b80cf164320842b28e1f0ac5251e4e489cd09aa251c5768b2109fe03546f3899a928f33144e689cb139213540ed885f10ea14844a383130e4e1c942a9862f138e216446c48458f8621142634cc58b7a16fc4e886d113a525fe4bf8019002a005c432487390e633144f88a1b122226ec4a689ff1bdf0c0c15784d30e2a22ec45c88c315da208c5d28de990f214846f2c4050b61331666289b513de27b44fb84db055e0c0c38a88bb1bde208a662ccc5140a26dc4848979128a27f418181db09aa3792662c4d3198a24344a4897d137228440ed83031bcb1c546fd88ba998b0abc2698de5138237a43cf8cc49bd3384c6f2c4d31be63792439cde913e224444a689ff14160abc2698e1515da208441184ff09fa158c1d480cf090238942908ba510e616c42528df69c4f0f5400688289c4b13f424084ff019e0ea44a68911095237da70ac4d3055e217c43a85210a4616c42d9817b1c2a1e7c42884ff09fa0354067839d083a12141ea88250f5203c270ac5b1094e253448883a7080a214440685650ac604e423f8df79c2a17242e28df69c2b1b1c50b4405874e129c27f84fd019e107424284049bd337a44da89ef13da136c1578e0b1bdf16f42df89f30da227d26f4cde913fa13541578e1510a21e7c2de85bf1bdd385627f84fd01aa0f3c4d08de713b937a62698de913720abc70585bd0b7e28343688a0e9bd3134c38782af1bca384c3e48af91bd1384e2de85bf137a1b444df4de989a613fc27e80d5079e26644d98de78aa62d8a415cde91056379c3a688df11ba222c5d48b371c26389471384db0a42148c70a89b51bfa27da70ac821157e13fc2b184fd01420e941e78e149c4f28146fe89b69c4b286c6fe89ba9c2b3854711c2af1045384e4dc8e01942237f618187149bd327244ec88fd1272273c4e689cb0e9a386c26a88df15da20845d48b210ef232842b2856308360f2406b80cf1c3d20ae709882b13fe28244db89fd0e9a076c26a8e0111b920ae4158a151bfa282a415c4d31bd224444a68a1f055e1d3446f88dd11c6222c5d487c5104221e427e8ca10a420e9c2b185b109021074067882a9bd31c3c6f4874d1bca27126f4c2af09a6237c46e888b17521f144108abf0a42158c254882e8bdb37a43ac85ec9c43203444c8bfb0cf117b62f689c913b223f449c89cf139a272c26a8e1b15da208459084fd194215942b1841b0792035c0678d371c3f14842918e1502fa208c09d82b11c3b1db43e04e1b91ba1d2270cc6930f25385e18987249c2b16f42e18e048bdb17b4709c9fb13e2378c4da4e03895238142328641079a120c2fe45ed855e17b4488894d1302287c4ff8a0b09b6383c5768821104613f465085650ac60e8c06a80cf026e120470885211c0620ae254840587aa20944158a5d0b921012708c7eb11c6350a701c5210a4612a420e85b110e62b9c3a683710f3517b61578dff09aa380c4e2896911f224d47078aed104613f42de83cf0bda26f44d98dfb0caa2d3a707c8dd1a85383641188dc9c071c3c7018de589aa381c42f88750a4216c459882fb012a129c01e81db09aa38342e085c3105e))) (q (ReplayFast.packedGroup 6 0x4e409b84591bc6286c1358a290d521d0439f868b02ea09c414a859104a2126c0dd860e84d70ea446e882111ca2fec2e6845b08be19cc61d8a5d184e291c1a381d7053e09aa212c42513de378c5058e65125a283a732c97d12922434471887911be1ffc44582af1c5e152c2a389a313be0c0406a82d705aa07340e781d70692391c6138e611c52140450683c10c922f6a730c4d709b2297271dc641155910966f1842511ca1df446e88211012237c3ff82af06d60d0417d8dbd063e29bc16a831d07222b4c09a8139039e075c150823f0fd21f943d380d909aa158c3e283a90eda25344aa892d8cb638ea212c8e50efa2374410880911be1ffc157836b06820bec6de831d07222b4c04984250a96267c49884d517f5109639187270cb624b2094c9b51372135473089c11a86237c471888b166e21e427f84fd0e221c5461185b10b66031c21282f91332065c4d9854901fa04a2730c36b06821d34472877d1b7a2664726c54b16c532ee72a882317a7138c3b6485990b232ec08482af17a63984181836b06821d3446f88e50ffe2cdc3be82d31c9a1c4a731c69f00b22292730cde31436150c6a1872711ca1df472fc36b068236f44964bd390b232ec08489bb06d60d043a688df11ca2cdc3be8dbd1332151472f89c105fe2f4c3894e5f96c6266272ec23f0fce1e925e9c63d0c6226cc5e989bc9c13150c39148599976042442c8a149c0f06840884859855e28cc4e2899712c2249450f83191c0e28c42a18e0911da0d0440087fb100629dc53e887916161cf4513885913d522464638313135d21662a1872705f21c8c31781db0b7a22d43cf85f90d1a122444884e309c21cfc0ba835d04b2216434f861b114207cc52e4e098a861c8c704866713d5382627285430e46382472dc64f144d3826391862f0e4e0be472d8e091111396e0ed82af0b7e396c44688750bf2216430a4e5b968a2d2c2fc8c9305ad381e50f89c51b960c0c3898e071175396627285451caf03f429c4e558b9637a627088229baf07d40f98a48997737a40848dd7124e28c44cb89c5146628540c08303055e28b465d8a270c72171438988bb1046138c2708a31138a0c0c51386390e26230c43c88bb16962cdc157830312c2249427c8341185634c416a81cf14ba1e8406c8e4f833e16ca65dc9c506062f4c4f58cbb11762d2c3238e4e9ca7151428a4e4f8ba21abc3058e45839a30aa6ebcde9021239144e18a2f0606393c51286391bae1c4a727cd4311be2cdc389864317a627a2722ce451a86237c47287ff19c22cdc3be8bcf13820dac1a08e4f05f60e441098a6e9ca3391c6134e4f86820dac48f898f1382060417d8a29072229bc1078dbe9c8f13142d84e459c8e0dac3a688df11ca1ffc59b877d1c8a17445e7834113820bec3578a6f039a182a722c341144626f472282ff18563936109839097a72f4c56884bd032216b2725c60d0c12392613c81e89c8f18bc1b5874d11be2cdc3238e45944626f4721c3030e25390607e82f09c070d1c6f7c1d705a537a60848bed8a8638ba0c0c6a903022ff439f428d89c6138409b8a4883031aec2e9874104ee09c4307868b07be12dc5f6410983021794146810913f225744908a0714660abc6f2cd430f27134c46f88e311162ea46f487c4821317940848793146224944b089c5141237bc4fd47938212380c0848793137228441818c8a8f270abc2f28d4309b6237c471888b17522cdc3e288790a4200f43c98715060626d447c8de49c7f21e42d84793807a2cc46f289f682131e4c50489fb142a134c157865b1c7628b471f85c510aa208c3cf83f307fa217c43a885113d6148c2d885b309fe13f425f8109078211342a989ae9c7f0abc50489fb09a624943918725062626bc2ab80d5083632844288ba5101a1e7c29085230ac6172c2e680eb1c0938f6405886d1c232fec18e47939c2227b44db890912f225144fe84d5055e196c71d8a031c5228046a188df11ba238444587c5104213fc27e85cb0b9a2fec2b180d7019e0f0452e845b0ce62f6c61381cd068e0a8c3c94e118cb638ec70882af13de283c2698e29141a1c9417c8313134603546a188df11161ffc28082d7078207345ed4e3b8ba61aa439f87410c12126c71cc1750b2138de26d8e3587fa2eaa708ce110e4a0be426d82af0e1e1484291803d16621d2446f88e50ffe1f143be83a706d60d041c98a6f05aa36f40cd81ad01423312719c76f0f5d389639285cf8626155a146c1810b9e0a34519865b0e4615441b58341135a38063a68dbd09171df4472428d9c4a27145048a15055e136c4cb89270cb60a34513848b145a171442a83fd159627aa245c5d30d52182c39f874104ee2ff2146c4db055e196c17d8341132a258449285d10e4615442a689af13d606840238e01145a34c43da87ff17521f140888bd914de14842e585cd01da03ac06881cd03ae0fcc1fc8c3b14ba18343058c270c5a291c1e0868d08b613140f88367054208e4245828c9c031aa470086089c63196c3054e259c4a350c472877d06d60d046de89a10aa238be32d87229c4b0abc27c8e25137238b61b582fb06821d3446f88dd11ca1ffc404877d1c570b5418f8dbd072605640518179027a03643d187c09c4b0abc26d8e2511f224d41b583410e9a237c46e88e517521f14404877d0a42148c18e831f1b7a) (q (ReplayFast.packedGroup 6 0xc7a749cbad165a232a748c2af06920b54067813c9d1f136406784fe9d1b16f466f4e8990f216ca6a0c7430e821aec53540cd8f2a291c744829f09fa0f441e48c27019a30ea3f7c3cf086109762e185c11875042608487ef04ba35045194e8b98363a2626b84d918753a1e4018af9100229dc7374e8587821832741c5d30c1537663ca87990eda0f1c6134d4193860bec4e1855f1bb228bc1b5874d11be237447288090efa2d3c6a04e8189da152c72b425d8fde09740844e3381ae033c613878d14ba1e140f9802504310ffe452869e84bb09744e282fb07fd21661a08858983f134c50443ff938a0ffc51882af183e282471989af01aa0d0416a880315f23282719c9c507fe28c418987270e4a154c4f58e3303b6196c50f4e33868229bc400880314ee2be432d8e6f143d307e15783411c9a26bc06a81a105aa200c5a08bd90e7a27aa1ffc99512c22494157855f06061c5445d88c515da2d2c404877d0692380c1a08c2b05aa073c0678e7f07fe2d3c09e831e87ff0c0c38a88bb16960abc4ca8961124a0d0416a80d5019e30ac0e78e03069222e45d2836706d2307c5698a0909a6148c29080f107fe38ca73fc7c10f861db41e38772983f13b4181871511762d2c157899512c224941a082d501aa26bc61581cf1c060d244618879118229f41b2836706d22b4c60f89eb1cf7130c2d84c1f81fa39e42a48a270a7618e41f98407059e1c3417b85bb183d0b3e15d82bd11510976167825d1cf60bfc4e04e7d81fa39e273dc2fb04b939e62a4840f0a75024e10384131c91023e0478093043539be1e7864109fa1bfc5564ad38e2a22ec57687950f32309c1e3876d09b2033c14f43c789ae0f1c27e425d859e2b4c12e4ddf89fa16ec1e0860e95a7157c6a187e791be1ffc7018349055e2b4c472877d11ba202459b836b06822d3c1c8831f063a29bc16a82a1042606ac0678711027a25643e087c30eda1f9c5a6823e84bb0dac12e874c859f0b3c17d8dde9953259c654897a9bbf0b3c6ef8d42956704f4559823e9bbf39bc1b98dde9cdf157c7374e778b7e280a73ac3cf0a0539ce2a588f69ce307c46df4e6f91be237440488e50efa3502736c6af1225396e2a384569a831ffc1a482af15a60dac1a08de31b7a0e4453782d5063e0c7415082a3039e033c09e87c10f861f9c11f8b4d0eda24c44a683131a812d3626b85cb0f89216606a8dbd169a0b5212ec8e50efa237440488df0ffe0d041b5893512d2157c5378b4f04ba2162167c2cf06e61d2446e880911be2ea472d82f9055e0d0417e831f133205f4393854b136e39ae26985229cb70b3c1b987491bbf23943be8b4f8682066c1c942cf8e92237440488fb12d60abc1678259068e29ac39f8b4f046a1a944df425d868e0abc12e8b4f86d60c72167c749059e18bc5a7893512d2157c42cc8df0ffe0d24472877d11ba2024157836b068221641c8831f05aa01d43fbc0a3027a1f0c3fb82a4859f1d2447188791c9e0b3a47cc4d30f890b3e6ef87490abe0b3c17c88e310f2237440488df0ffe23e44b482af06d60d0417e831f05b22664051813d0e4e1f0c2a987731c8e26ca167cddf05f21d2446f888b059e0bf44cc87270a9632844db4ddf8e92237c3ff88fb12d60d246ef8a6f067e1d0c3a0858916850d2615783491bef035c16a4ddf91ba202446f87ff110624d447c8969055e157c1b5834110b20b5418f831d00ea033c0d5813d0f821f0c3e687e70ee6077c628823e90b323943be88dd1012237c3ff82af06d60d0418f831d05aa0e44051813d0502377a3f7c1090fde21646fb8a329c93006400a80429c5f19e4241867c9bef270c517855f1bed38b6306860903723922715c5d10c8e182a6fbc3031c55216618c8df7124e265c4e289fb1462139c2c183030e861cfc6af833f04f62ae450f86a910b20d726b3c2af06d60d046b34df7981637da55cc1db0c7e2ae453745fd83b617f23f7c1090abe1fbc51989c305f638ae6a18dfb91ca1df446e880911be1ffc157836b068238aa3f7c3190fde265c1d489fa8fdf1fbc60589b49acf0b5418f83911b7a0e4c0518159054203643d187989abf1d0c39f8d5f0af1302e157855f1c5924b635587408fdf0c643f783a98b061d0c39f827b09ce1ff46b383a90d521ae4036885982d205c42be851b10a712d45cf47ef8b061d0c39f827b0632016c1ae43a98b061d0c39f827b09ce1ff46b383a902e201b4547857d016e34021d4c27b09ce160c3fe85170a36153424e83eb00da0ebc429429f98161c52094c7ef11c904261578859021204a44928961132a271451989fb142a135414f8a3106061c5445d8aed1696208c27e85bb0752287c61583c1039a1abc30743a983b637ea14fc9fb09aa27144ca8961124a0a7c50f8e65135e0c041d4447f875a14fa1d4c4d5055e109460d81cf03ae2144576880d0f3e21d42b285630b6204d409c83a908fe295214fc2af03b624b44d7854b0e4623b43fd879f0b7a396a094c859021204a4717829e9cd30c0c701c2af1c05399e16b86ff09f617e2717cdff02510a7e14f89f9142628bc6a184d511be222c60d89ad0a96378c7178a1c853f0a7c6a14e658a9638ba5fdc1cf03ae314a579caf10a0524b6180842581aa2bcc60d429f91ba208446f82af063210944fb891d12b2263450884d50f8a15942b185bb026a) (ReplayFast.packedGroup 6 0x3c4e1a982fd0ffe220c16d82d301a2032438082b10bee17e434c869b078a2952788c63f0e253c3e1f08eec9e1b005c00c804095730c0c55c4f0b805e00cc28e4f098a763c1e25c8b8495d72bac7584f0587ce2bfa781c4d50ac93c063578a0a9dff03546118efd956e0b5277dc4d30a463be665e87149def03540874ef591be1d2a779c5011de32be43e44c0585fa3012765c439075a0faa75fcce11752399275dcaf10a011e7653b879c9d2b00dc01d894d03b6086258dc6b91635023e04781db130110b61e5842c9d2300f401c85249cff01644274e6587fa394630a86ff0a41380e32787289bfb0c1c75d434d869a1cd26efc2bb1d95376643b8d211ca10e5e18381a1072d2f462e481f30c2d24a628a84c1875e123c1f541098c9624a202ac075138a042417d89c500aa287c1c6ceb5125d015675a89c51d4e28c426089fb124a271455881cf175a23444458349132a380c4b0834b055e0b540678e7f11ae1df477089af018e3974688819b071a0e4402a83670aa6376426189ea871b232c40688d111160a841c68dd91d2a129426a8562912334342dc44c1938a3a9c5188ab1039a0d2c15782d5018e13044f58e031122154468989ae9123031c1a589c5132a25844928bad1cba235446b84c5098621e43be8e4f0b6601543b5819b0542291a260c54d0cc20f945e8860c821301d40848a330ec2130202ac9c5132e231c1cc8891135e065c09788c900a9301e0d080d897f70d9c30c44c180ea27145188dfd11762d2c26088ed143d130603a8a33180e01d44e28a311bfa230c43c88bb10122d2c57688b913f62494157830306820b540678ebf132a39944b08c2b039e39fc0e686af0b6616c40cd84c11bbe1e7a260cc2b039e0d0475f8e6506060abc26a8bfb1d22130418f836715a53bbe2e98df58dd2182a603c075138a28c41818a330e2a22ec5a584f912c224945bf89af180e3bbc50a8df514113bbe2a284e5138a28c418183411572287c15782d5018e1c5428c88c307ca21e44a585b3032e03f40934df586820c0c1578bcf09b622ec45c879f169620845d28c2b05aa3b4c29081cf1d460e9c6fa4c07935e0c0c1a082af180e151477480c705aa2adc6fe4c0786820c0c1578c0710ee26bc27c8961124a28245e788bb11722d2c5d28c2b05aa073c0638ea31dd2153c4f58e4f01b21e8452e83f587ea3b32776c4e50a821452775c5450a2d3ba627385830a2d23262a988c89bab37544654ee785fa31ec68a88169dcb182c307866107d13b8e33387289dc30c046024b6b96d60b5203ace9300e9360e1fd8d830e913b761f285189d9b13742904e5d975a34342d84dfb8c921ca242cc2fd10b133160b681a2847f2ea415784d30a4239a473587c5074e05f40da8cc480eb08fc08480750ec2270a6b3c4db104508fe03a8109047e1d844fc82fb06d621644d6892112ba0abc6f1874d143a196c3c98a071a130c4c5d04cc789a61482487c553121d302e07e854b1a1108fe15784f91816331c4ae892114260dac1a082fb0e9a237c46e88e50ffe20243be8a6f05aa380c18e831f1db60e440e7813502720a8406c87a10fc2297472a823e981713e46054cc782121d8403a47e79d9a15da03ac10900ea1cbc3b147a78d46182203acd43198e270417d807484d7183c107c8bf0d1501d603a8d43198e27dc4c68959123a28bc4e088dd1042237c3ff888b055e0d241078a1109aa208c2b185650b76116409c813704d6378c5148a1b0d521a2c45f8d450c1d083e6a18075198e27dc4e0855f0fcd01d66a18dfb0f4e27045178a111dba3b8451182fb131a256427c88e50efa237440488df19c21ffc1578e0306d60d045a78d67063e0c741c88a6f05aa01d409a8139039e084c10780d91b7e3972770c9c111be1ffc1a082fb1bc629bc50d81cd1c3f191c2e88e1e9dbf28a42df8a1a9dbb23943be8edb86d637fe1a08dbc8f4f350c46f8b371bf6308c27c8dff137223943be88dd1012237c3ff82af05fe0dac1a08c2b063e0c741c882d504c204d409c8281054a03643d387f89bf7157c27c8d43198e270417d8dfa9db30aec76bc5e10e193b5615d8a829da704d42b24ed1808e10c2767c18d01893b360c6857c9d9708141774ec982ce02dc0704ec78d521d12762c341063d3b0e0e782d69d831aa43074859855e216275fc3030e2a2adc1a44e65860639921fcc4c307f210ca75ec69b116d3aee1b58c7a9d730c3438a4c7b868a31ea759c8bb1d2f2c4c59243a39cde0f3c34c81d118a613f2084c1091d2e27141d189fb1d6627141d189fb175a235443c88d1166e1c545188df31d6f33ac4d749298ba22dba421c4e50a311196232884300b224a40064eb386060c047598a309d6b2c0c46b8bac815305f4054813c9d6737cc4d7442f89860fe42174eb18b7a18d42fc4afd95fa0b52757c5510e4d3ab600b886a9d57005c4554ea98e2a25624a3c94701b13a9e1818ea58be21c52751c0a109be148a750c4c30b6d3a7e1f286109d3b03f40954e9b87ca145274cca6f1c06073c52a4e6989be02a42914e6595fa39a21d1c2fb175a234459b87ff111626544b08925055e0d2c38a8a6f0692380c16a892f146207340e780cf01aa287c4d78e651412134c3bc87c507820e8c2dd860d14ba198461383cb13d53a5e0848e9386d63a4a74ac2af11a2232c3ff88071d22))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad416a4f0b852a0cf2577c0d515de3072369c0d50da501960308033005e019428c8f0b09ce1652739c1db0c8239ca5b5cb6b0e653db648b864717b53d5e01980310c5e18e47ab4c13845e304a7b5c8250f02009406a83d29ed31a643984f67814604ea7b2c715197a14927b1c0330062197c3084f61806600bc2c18f5f89ce146a7aec5431eb713945994f1b89aa3c6a7acc53f0a82105a7abcbdb122d3d4e2d085769e37035478d4f4b8f3e22e25a7c369169d3aee07480fd1d75365e24287789acf359c1c9815f1941359e0b18ca09977152429c43298652094241fc34b0e7118960ee85ab869e0b4a11fc23f1e950a1e1b58d96847f0a1c007801100261d74457823f184222aa1d0c5830a350a1e7a982f91eae004c008800f050e249c45c8ae71a86365a143cf5305f2004c008800f047e22ac1568709006600c436386cf0d9a1b04438808b12361714143860f122618c438988bb0c4a004c008800f0b4a16844858d6710c90a1e36786cd011605dc360891b0026003c00886c710e208fc45587090d1a1b842d589130c621c5c45d8b4512be004c008800f047e22ac38485ab122618c42e28717118229f430b88bb168a2aac0d4861511360ab447888eb00463d6433c867707420a1c2548481148e1e6441f8cbb08c53d660098011001e08fc45587090b56244c31882ad148117a6589873115da208c2f484fc9eaf004c008800f047e3d5638a88aa9ea73d4c7a5cf4b124d3d4e7a98a3587061b3451a4f53805e003c0098011047e22ac01687590d9e1b340458187032204947a8cb7f10f531ce31f81db18e61c4a7a7c12501d239aa7a5c2b911fe0dac0098011001e08fc4558b2f85fe2cba79fc0e9032f065c0924ebb9cd6242a743c1a107262064636cb37184523a636786cd011517062e085c314b91b4e0ed8e8705ad08fe0098011001e23a44578761001e0044009823f1e7e241c38486d30b561c8c39289130a8e152c17c890310f60f3c06a8c6d1d760c4447d4ebb92060ab40ed8bdd1ce70f3c55682d70dfe3aea41ac0130022003c327866910e220d443546d3847e3cfc483800f0022004c1568e730da60d046cb4e73847e0be417e8e730e4d3a3618a872691d30d4c11f8f3f120e3d3c4898f4b11d20ab47464f4f8cb623a27a5cf4b05f208fc17e88f71d3b00bc0168e9c9e9723a411f80130022003c2a5887b060239b633488fa91d308fc0098011001e23a417c87290a962e6e17e887a91d33ad447448f391a22eb2474c7090b56244c11f8f3f120e0ab40098011001e23cc06a88f70a961ca418a886b06a623a2479c2ad06a60b52369c65b1d1a244a312c2dd0eb108fe485870b00c200cc017802d0da608fc28c89071e9a23dc0c1c12f0256060c0d1423f8da6242c007801100263d2c457823f120e1c243b087251736199c4898e6d120508fe3698625124e242c007801100263d2c457823f0b061534432890309b6313471a88708da7242c007801100263d2c457823f055a1c2c38488f30b062ccc2a688650e42240c26d85ab12263d4442f88230b7a16fc48b88a71e9e1b4c20a4f51981e148448b83f31e9d23ce3b088f29e9b06845e48c1c91e7241c26982f9055a1c240098011001e0c4c43d88f30e4216ac48984250622076c43548f3920e1c240098011001e1c8c5cd891311e639b666a8f489737004c03280310bca39b477248f38cce21f2312c90b047e003c00880131e9622bc479875b0e1601840328f4d097a2e6c36e808b0b4206442c88b330a9a10547a787250c4a0bd27a7c70905be1c843164b9b801e00440098f4b115e1d6c7a6890b047e23cc385806100ca21c47a785a1032221942c884db166615344818c0f10c629f41fe8f510e4a0bd43178b9a9ea3240c1fe87090026004400783110e4221ac2d58bdd122616f46bb4f4f9216004c0078011047e3d2c45788f3097a1b3c0454f4d921608fc007801100263d2c457875711e528d61c0808a91e71d6c3ac829b11e61b6c1c1808a91e70ae4156870b00c2004c0088065001e21c447988650b22136c599854d12060ff4360891b0b8a2152479c75b0eb20a6c38588f300c601840328383011628d425b857e9e9708fc03080650e5e1c2c2cb8b330026003c00885511a2621ea6cbc2b910d11ff60768dd6847f242c38580130022003c3fe890709a608fc6cb88ae9e93193c48b4d97857223fc008800f0026241c59288d111161ffc27e8c1b11ee0c4c7a4891311da0f3c47d8d9710f93d2638480330062196c3064e8d80260044007864f0cd2199c438886b1d1a240a7a3c0d71e8b0f441e48a549e831e7c465423f92163d04493870b0ffa241c15688eb00460ae447f834106d61d3442c88df11ba202418e823f063d3d0e25a857c9e83018c030875b0e860ae41ae4f3f8e16150c5994f3d830e068a69fc1dd1a7d3cee2928d759aea186a79cc66708ad3cde1db84ad08313cd6200840314912ed63a0873f0c1605d45da4f3386b20d6c5fe806d093a1cfa798c4d518353cbe1d684189e5b0cdc138833c835f0a1c0d7823c9e570d4c17d81db1e53220c3ff85f71e4f1c041694f2586f60cd2791c48107a53c862e18f1f85621f12529c1d514a535660f88d5886ab0d5434d87329e3b170c15888229e370d2c16a8af109fd3c662ed85dd114d3c5e101831104513c5606482b305a9) (q (ReplayFast.packedGroup 6 0x2b448382ed047e065c43e808b0062060c17882ef11762d2c47682d511f603541008f6311ed00c647f8011001e004c1a08f3f021a22ac031891305da00b401883650e2a2ae446288fb0efa08b414ec29d0721022e79f80130022003c08688ab015a241c1768033005a132c22883f308161034485887109a61c5465e8f8e80c33cfc019802d0026004400780610042065c43e82d10116132c205845085a3004c008800f021a22ac056890705da08fc0c182f111862d04474408b86f20ddc04541979e7e004c008800f021a22ac056890705da018c489802d006218f41e78719117623145a28aed0efa381c47d8229040608b4438829d0b7a2ab45be80d505a223dc0cb8f3a80c30044007801300623cfc08688ab015a241c176802d09a61c5445d88b9168a2bb45d280611206381c47d8229040621c41fe8f8e80c302b448380130022003c08688ab05da1c5445c8ba509a63cfc11f806107e614947c780e9122e0bc41798209081a0de404540618a3e241c019802f005a114c2ac80611d7604927c7c2ed00c6244c11f8525167a2ece0748bb29f1707c411448e98026004400780e901fa23a443d4f6381f2022a79fc2ed00260044007810d115618bc38c88c1177e1f6c45d8b4b15da2d140318913015a241c47580231e7e23ec3358653120621c41e785bd0bea2ab413381d516fa033c06a80d71ec6121c1e3843514ba1e040244f6391e223ac011876b184e1e0c7a4ca5d00920fdc2184f3f8c5e018c48988f111d6004c0088023001e076c703887d0ca221c43b38eb107a20f2473682b3056229743b68e9d05b60d3c1a8878c9d3b018c48983c907a2076c47888eb004603547b58e3304c6086a736c0631226076c47888eb00460b5c6f780d51c65381e031891303b639ba41ac7790233222c479410d8022003c00980ad120e08fc08c87270e4a20d443d810d05e20bcc703887d0cda195451a4e0780c6244c0d080d51c0e2f647364e0781aa1ecc5768e74821b068406a806312260bb40098011001e03a408687b30f622bb45d28e6b0042151c73a8902906b0464392872700c6244c0568907005e00b474e855300c2242c4818125079e03a4735885f168a20d262ec19b0c3104660078011002604643b088ae823300440078013015a241c1768bad11a223544458ba910f204640108e9d10f62f2e7b8870318350466017802d183a39ac2d98f3f11ed02b60098011001e0464703887b015a06843b08d11115d1ff60748bca815b004c00780111c0e21ec39387250a9a240c7ae890b034218bc1768063122623c447580130022008c00786690c9e21ac43881db008e16cc43b87b50fb21ee47a48111043231741fc80ad0ff93d265d48c0f1e910466009800f002222ac08c8f5097371d14379874283070bb40318913047e1c64634863f122e35fc47d41198022003c00982ed005e00b40c1854512162f3c45c8ba500c204940748ddd10ca3d8475288ae80c308fc030811903460614178418380c200bc016818285db004c008800f05da22c45cd82ff11552e6e17c80130022003c5cd8e0780c200bc016855103050bb67b188d117522cdc703891f1f160bb47c74f8b8022003c0098b9a9d3b152c74e42ed85f20184017802d05f623ec1768f8a9f1f0be411f8ebb05e13e2e01680310cd208a279dc063122618cc2de823f05e20bbc07480fd03e2242c26983fd1e750bb61768125030a068a7b1c011001e004c7b182fb10d53d8e17f891f0cd20be47b14f6d8ebe1c927b1c0130022003c39287611f153d5e01680311e2f195c78b4e0785f2018c489802d006231a448b8e0711f6080c63382289c0f018c6308912832f00bc016836505da065c1ca4d8189a61492609c4bd0aed02c6374875880c700cc01880b1123e018c3578884946b0a5c105491b802600440078e07008e21f42a6890711d306846c0406391d2249c0078011002622bc058891f047e018c03080330062221432d83630d1a1a8c3068a4d123616ec46988cb113e2b9c6a186790e96304c43448e98162247c01980310ebe196c3928bdb062228d447440b1806600c40588f6c98bf2c4c40b40b1802600440078f6310d60c0c7ab8033006202c4307868d0d5e22bc52287128163004c008800f1ec621ac1818f570e3223143be88bb10122d2c58985bb0c2623c4475802318be242c64489271f1e0d941bd8381070623fc045834118560abc18f84a3063a2cd41c881cf104602c40bc828109ba29227c7c0130022003c474875d1f1e0d4c45748e9847e00443ac88e90d9e064410582f69f1f004c008800f0eba1cd44574c5f80260044007886b0606317a7c5cbad115d317e4608a7d00260044007886b0e1e08fc30b81f118be3e2617782f701fa0c5a62fc8c50efa22e457388bb16960d943a5892706f623fc1a08c5f1855108e21185249ec70bfc009800f00223e241a988af0d5e3d8a7c4cf890d1a3d8a145c28b1f153e360d881a905a53e2e14183909d83174c7604f89802600440078f630d5e1ce44574f878ebe1d627c2c76116153e0e26a84fe9bdf0d3c6f74261869e0b4c13083909f030a941cc48438a8a210a7bfc24d06793d6e2a28f5a9efb1f340ef4f7b849a0df419e4f7984a60cea6fbc3511bed2cd638a8b3507253dde3f882a48bcf179c3894f758b7a21c27b9c6570e513dc61a980d51edf) (ReplayFast.packedGroup 6 0x1c2c35a886107d6146a489c6f3050d242e0078287109a2d0c00782870e1623dc28a849d12060fac28b8045007e05c43a1890b0de61152485c6f5050d240e357828691f7003c3848043008a0f0422385f50c5a3dd247bc00f050e21345f948f18a9e049a194c48f08e90bb61388328850f0bb439f8a5f0ec20a1c45548eb86163a1a432c169029d0a1e4548287165d0bb6007884d05da2fd45328761115233dc45542ed801e020c2c5858308ea21944268bfd055a1c2c384807f0082011401a884710260cfc1ac827110d21a2c45382ed115216b41b5853f0042136c3a688dd1012208470842ed801e020c2c5858308ea1c244268bfd04e21a2c453835910d21cec19f8041008a0bb42248b07157a22ac43d84cf05fe2d443178c3c85db003c43282ad006a211c40980211b8a136c54386c706ca21c471e82838b8a1f1211fc26f04a107661e883c914a506762c184e70e8a367c28d410b8ca21142056c1f50c2d018e0768522806707640e88a548063003c0218041055a0abc4668868805f075415882d680472edc280401381aa0432008ceb51561003e00780130022018c4898031004623dc187886b062622ac176863f0e3200bc6448926805f00bc3638916805b2c5c38c40239a622cdc5d487ff0fb2018c489802303ba003c0098011005a22c4017891705da00cc1a78907115e0b4c7b0870310ca1c5448f8f571eba21ac48582a303423774463810b103a086c43c8e9d17b9008e0078013002200b4458802f122e0bb401988af1a62220c3da87d90f722cdc7aa800f0026004445881a100c6244c0098011001e3d5c43581db1eba242c47888eb00463e142a6891b12062f74076804717b202b41fc8219043603441e682830c31022e1b28dbc80c306240a84033805e245c019806100cb23445264061805e245c01982ed002600440078b371eaa1cbc0318913002600440078f5710d63cac5ee854d00c900ce031891300260044007868f011500b606a806312260bb40098011001e00b41a789071696205c45d819d10d60a8c463402d81aa018c489810700620bb447880130022008c0078061041a076c18b802d10ae216c53b8b0305ae0b6c380833f06a20d4c457823f00c6244c2fd868d0ec21d02016c2ed005e245c06a80610062041c1068317005a00cc280410d8c820f3c57b810c805b018c48981db00260044007870309a60b5c0108801005a29dc73989028067018c48980610062041c1068317005e245c0098011001e0f3c43e802d183a242a016c655006600b4207854708a508fe1e8823e80c30bb447d819d1176230c5a08060833b004c008800f00620c4445582ed0e29018606a8063122623c40118aed169601846fb8b7d07a20f3c3b58783009a2dea030c0d500c6244c47880230e0614041e883cf079201843c08c27009a06740894907869e077416d402f801e004c0088031005e0c3c43d83111b1523fe081859d0a710b4620b853e805f003c009801116660b44458802f09a2241c4858033005a23fc2908c0f07e621f42a6866708a523fe0078013002200c401783131a6a21ea168c013001e0044018802f062621ec59984d1120e242c031891310d60bb406a82d11066217c43a8cbd03423a7443e402f966613440318913002600440078907121622ac63488b9174a230c43c8033005e00b42908c0f0a460fcc43e80e911fe22c46ca88f70a9e113c09384bf1b5936560098011001e362e5bf88aa91ff004c007801100c6244c4558c6911722e94483890b16661344607887d0a420fcc461887911821f6c45d8b45006600b427c88ff10f615640d08daf089d2cce483890b00260044007886b00c6244c019802d166613e42698d951c0e22ac63488bb118222e44618b45177e2e9443c88ff10f615640d08cbd10fa14846c585b69d3b00c4019802d0a4216dc1f984bf089e1c842284e07920e242c009800f002200c4189887b1e9a2cce483890b00c6244c0098011001e21ac31a80311162381c189887b1666076c0d0854d12060ff474e88af1ec2219426d87750a413a76009800f002200c4189887b00c6244c47888eb004639b678988f29c0f003c00980111162241c485886b05da018c48988f1004622ac63488bb11722d145898b4b174a381c4328f61115e39b408381db0ece0d4c34c869b05b60b4c1ab82b3128d39b618b8030901f203c1ba4e078026004400788ab09b6303c43e8b330a9e3d426cac063122618d401882ed0026004400787d70fb6230438c891f062621ec06a82d091ff018c48980130022003c43586350b7a00c41768313115631a463981db11763ac45568b4b11fd32f631a83fd079e3b42483c0130022003c435803105da00cc0168cbd123e0c4c7ae887b120e068406a82d10f6621d45ec887d0a8e36bc79c4cbd80c6244c0098011001e21ac0ed86350b7a00c4176870f18d231cc18b88bb11823d6c5a28aed16961f6c4838eb11c0e23fe168848907923a740308e6c85a3018c48981db168a2d2c3b38eb105b60b5c134835105a122d61a082af116923a65228c6885a3018c48988f10046122411fc3c900c2309a0cbcd950415060e08182f6821b076c7398701155902b6031891303b6004c008800f0bf23ac42df891701171afc453406191d6008c15982b114b900c603088ff0022003c0098341055e043445580631226))) (q (ReplayFast.packedGroup 6 0x1cbc35e8987174625cc29580d3131e260c318868d19b514ae04e80970baa1974301845108ae14ac6e046bd80ba017c2ec85d10d792ffe31b8cda9747034c4c786370e2222ec5898c4b07470e8c069898f0ea718bc390c5f10e2118a60af86059cfe131a288c84b098d0e8e04e809b0ea61bf2069c09d012e01f465580d3130617442e985d50a2225cc2a386610832114430183a28a23034c4c185d10ba6196c1d1868d1a96264c655851112f6150c2a5897712ce1cc446888cb11162b9c3a489970ebe1c9417c8bca8a23034c4c185d1130e0ff42e9865b074618143468d4b132632ac2dd8a4d11a2338430a861f0c7607c439043a3813a026c03d807d1c921bf2069ccab085216ec02f85e50c522ffc4c380d30a861534743897b12e62c041fe86c10c2a358c4cb40d397fe1794655809d012e017c4bb8e7301a625cc2a3866718c9034e3148cab0b76034c4c58c6b188a2ab44bd887f15ce0e8c45989930d1e300a1d1c5e500ba017c35e84491881034e288866912d632ac38d83cf17fe261c31484290b7624ac04688ef0d821b844cb873f1326300c34d874919aa2e8c46f897b1116152c28183a301a6259a288cbff130e18a42dd851112f632962698d788a2332ac2a589670a221b04652451197fe18a42dd807b00fa262c2888c031326112436f4bff8c5232ac2dd85d90c9e262c63586c70a2232d44cb46298bca32ac02f8bff0a9a25cc70386330c52261a5ffc62f0bca32ac04e809700be39cc31489870c6625cc2a38c648c53179465585dd0c52189c5ff8dcf12d5319663283b908a13a7619f82da9d0f1c1c2a68e070a351c86390896a9c1b154c2a680e69957383403d807d0ebe32ac4c18e518ba2174c36f4cab9c1a1d7c4cb876113261c1c2148e5112ee14541d9851700be17941f586670e520be47438a951aba32aa743c05f0e0e10a472889770a2a0ecc2f283eb0cce1ca417c8e0d0ebe265c3b089930a2e01ec03e8d071d0e32ac42685e10dbd32ae4c9805d00b602dc06d896706c606841a98a4d19563a2e62f83929d0f1c1c03c807d0d1e262c34185e1109a02dc05a857d0b5a14e2728ce0d0e0e16ec04e809700fa017c27c8e51130639cc3b0875f1e72264c4cb89731d0e261c3198cd5180625ec347898b0bc2177c4268417020214ea743c99313061764327898b0a223472739c3b307dd39462e985d11c1a01ec03e8e498ebe1b7a708c14d0af93836391865b130638344cb87230c5e10a438385bb00be19a4333896b12e6381c28a8977079e2e8c67e4e0d8e4618bc21487070b76017c585865b0cce261c4c189731c0e14544bb83cf1c1a264c39f84490d1a25ec2fa84d310fe2e946074e0d8b76300c696c68f1a59381e1d983ea8f131b1c4c3844912f6352c3c48982893b0ecc24e4dcf80ba07b43904dc989b63716706874c9b87026c04b8203061e08aa567c64b159d367e38684eb109936561588ec299eb35c467a4a7589a629d26b0c3c10c1133d66ca898719ea03a46458099012e367a67acdc312e636544c3809b012e358464487110e2a190c17c8cf49ac336544c386470c5e36544c3871111722e942918e6b09a21bfc4bb8d611b2a1c443b488bb168a14544c183c119f9370e6ca89870ca236544c3809d012e115422b83ad1916026c04c809705f232544b3812d025e02d44268207045636b6181896a9b3f0be40968c9512cd365628f809d012e35146cf88b9174a36546d789731b5a25dc269852107e6197422a4daf87fa2ff26d6c6130a3e19746b94d9f8a3e1c446a2c613013a025c03e862f0c6e357c4b945b7898e16da342c97709a614846a286849b2b260c6c5cc8918d135a62fc870105ad357e22a8f2f08ad35061e086849a6b19040ed8bf911d934c639a88d111162cdc3e284ff058e1c5265ec2f3146a0bc261ec24f0d152ff65578ba51ca117ae13382cd00b2309c41188a50bd606b434e85cb14b92fd63f688e297e7127c0ba806c97a713845e94bdd86b21d025ecc7430e7e0d6c47d4bb789aa29025dac8830ffe3c9c2fc41619c8e16c42d984c302c218625bec059114a1a725a8c4e71e862fda4a7c0d71c9e2e1c65040bf817e253a5a1c967002e006400a887a9667115c79b8452965f05c40704b1b888e2faa58bc05d00b635a2390c09b012e089c3908222873b0e747664af789a21482007c00f1e652a860078f0c94d7003c58d492d801e24b2534c00f1769294e0078d5e92af003c6a04093801e024a493c00f1c91247e0078dc88303003c0c04081801e020248dc00f12ad01fe007807e8083003c0204083801e020a021c00f0085245e0078dc2808b003c0224913801e373a485c00f17f91ace00786b29207003c5fa48fb801e2d0a47bc00f14d51e0e0078aa080db003c03646ab801e1aaa37bc00f14d1013606a81a1005e044c745878300991bd60ba816b06710a1e007870b0e12010c022803f109a0a1c34688f7120621bc48589130c5a21c437b854d115618c463488bb168a23ec28d845110c21bd43a146f791ee245c3a186f70ec222aa37bc00f11ee245c3a182871206010c0228709122618b4438886f10fa18cc346803f18d222ec5a28aab039a1d9c43586f7044d245e47b89169227242c47b82870e16213448987431236111c430851a923723dc4898743122f240c143884d122d127624e83ea922f) (q (ReplayFast.packedGroup 6 0x1c1c04e809700fa146c28a80b90bb2177c2f5808b08a2067677684188117022c0db8993074608c4383851b1306145405c85e10bbe213406d80d300fa02d42ad819d18c917ae03c807b00fa022c4bf81b713260e8c11887070a36260c28a80b90bc2177c42680db12ce034c4c785d9130e31a445c8ba5118229f405a809f0c6230bc04583a3130606dc4c982310e0e146c28a80b9033b1b046e6408b836e264c1d182310e0e146c4c18515017217842ef884d01b6259c069898f060a17644c38c69118a1df445d8b4b016e1c242be86810d1206743a282af067e25bc045833c81c7160c071441f813a025c1f28450874717442e981b713260e8c04e809b00f601f435786fd0eba1b7a1d1c3a311be034c4c785d1130e16ec31785ff0e22230453e865d12e6107c5cc867e883f06dc62a899287472cdc069898f0e2217442e981b71326034c4c7807b00fa2a8c36f41b7836e107c1d1805f00b61cbc2cb441f8c2617443b443a3836e038c069898f083e01f402f89870746260c2e985d50bae2134612896f0bd625cc31b86bd9d661c422f5c1b70cfe147c03e89870746260c2ea8419013a025c1f2865d08a10e8e069898f1b1631a44cb88bb1626323a161c14d067506de0db83a30e0e017c2f589770a2a24bc4c18e070d7a034c4c78bcd00be1c1c0db85eb12ee14541d1892f1c0e260c1d983c1058616ec2fc85f50d1e262c2ec85e1109a02d429c8c4f1ae524be38385150766034c4c7807d0ba23a6c4c384171aaa351c388897b118229f449745eb8586031c0db83a301a6263c383807b00f201f402f85eb0ba2174c2ea85d7130e213423b80b50aee14e44bf8d4517463e0a2f5c1b709f20b0c06380d3131e017c4c18e73198217ac27f8ba395da2f1a2f5c2c3074613e4383807b00f201f426a897f1b3615e2161c0d3131e0b0c4b3830b0bd51a0e34785f68bd70b0c4b381b70e0e145c4bb80d3131e1a0c4bd84d30bd523a61e789728d07034c4c78afb074606dc3838537077214e416189670a2e25dc03d807900fa2bb45898683109a02ec2bc8f3112fd0b0e1d18099036e1c1c28b897701a6263c04b812f024e0be407480f5152a261c38a88bb16260b0c4bd853707722134341c5d70bc2318c4c142c381a6263c38a88bb15da134c7b28d410ef106de1d180d3131e1c1c03d807900fa017c0db85d30baa175c23b884d0aee25fc474897b0d06259c161897701b6146c59f892f15c61c52161c96709b617542eb884d0ba6262c069898f0ba2261c1618b3f0e2a0a7c45d8b13115a0b2c39a4b3f8132025c17c80f502490b0e069898f0b76031c7c1829f10a234c4161879e8d07034c4c7830500f201ec03e87070746017c0db85d30baa11dc2bb897f11d225ec26d80d3131e17444c385d7109a0174129898b0e5e1c2402d87150d0622ec4608977115a29f4497851b016e0abc4b78363067524be069898f0ba2261c2dd83e512e618dc5cc48e980fa0e8c0db85d501a6263c2e885d7109a23a44b38ea501a60c144c7468389aa034c4c785eb81aa0a7a0dbc3a301a6263c397807b00f2017403e89830d062cfc2ec85e10bbe261c4268c69013e22ec5768b13169606dc17c81ed174630e44bb8f690bd625ec474896701aa3e0c4bf892f12de0abc1a582d491d31c1c2a480f705a117ae069898f18d222ec5768ca101aa034c4c78c6911762bb458983551942035c26988c10fb624ac04688ef0bd60f3c1e481d911d238cc4b545eb81ae2d142dd892b011a23bc2fa85eb0bf130e603e807b00f2017459f85e103da2e8c069898f130617644c38c6911762c4c3978683036e0be41aa88b9174a2d2c2ef884d013e0e8c383851b018e02dc05a802f17ee25fc632897b1ed230e2632c5df0bb21c1c7ac4c399626136c290892b011a23bc2008a5d06ae309a617c7070b7624ac04688ef0c2a185c1f9853f12f60ff426d8ac3080225cc031866b1bae25aa5d1c98301a6263c59f85d9130e31a44608a7d11762d1439786830b76026c04b805f0782381c2fc844703b630bc4b5492f8e0e29e2474c0d3131e31a44608a7d11762d142dd809d012e2ab44b9866b196211420dbc98301a6263c2ec898718d2230453e88bb16962d1446285df0bc2213404f867107461c2438385bb00f601740f688e90d321a6c5d1896b04160c0c49781db0bf202b41e08c39036e0f244bb851b016a0bca0dbc8ef011a1e3449581b7189707cc3b64c3996260d5a0dbc92b011a23bc3c68c270eda1f841588241036d2e8e4c3884d0e0e16ec04d809700fa08b4111866b03e225cc20b861b07fa25ec080853e91d3034c4c785d911d2261a59fc72f0d06260c069898f0b76262c635868f0e6d1a0e4c180d3131e18bc31889870bb21b1c3b18be08747034c4c785bb00f201f402f83a30d062cfc4c18ba30bb2262c635868f0e6e18f431f897312d616bc2a08e7318712e8e069898f0746265c59f89831b16261a59fc07b00fa3942341c0d3131e1a0c4b98ba30c6e18f459f4ba38746265c64480d30e22263a341c683074601ec03e8ba31306174436f4ba38d06262c069898f0d1e336c35ec0d3131e027404b862f0c62115431389868d070e8c2ef85e1109a1c1c6e686bd0a2e02dc341857c8d7b17644c385d31306034c4c786310b7614ae04e809700be39cc388844f11820fcc69443a38746) (ReplayFast.packedGroup 6 0x16f405c89970bca08c4360875d0e7e1a340ce89730c6617d41e08b0109a213946bc897a833b02e44cb875d0bca08c439f868d0d82261c0ce8c6b0a9a263c3188aaa833b067405c89970eba1794118873f0d1a261c2de809d012e304422b8d73131e0f046bd85f4833b179411880b9132e1b04660875d0e7e1a344c385bd013a025c03e862f155617d463583c1033a113a065c5e5190608c44bb80b9132e320c3c589870b7a1e244c7830b0c621c5c4618b41118229f4360898b18a2027404b88b312e617ac55585f518d60f041e48457089e19ac1f9896b0c3622dc0e8821101962dea2f5c0b90bd6265a459c9770172265c641878b130e16f43c4898f0bd630623c4c0b9132e1b0445987890d1a23a46084c8392ee1e2c4c385bd0172265c4c98c830ebe34b45f088e98c5e199c47485f497c302e44cb85e50d822f82673c75b05f21c941838ce6999f369c27e4cc189d20f5c580c5151602146a65bc4e515ee25ea65ac73f13251e2e05c878a996700740704cad97621d2a655c05f0e19323e06a811298eb16cc68687308f9f1f3c0fc4c658aa2380a61ccb4b05b530c63ca836f0e9928e6131826907311da624385b88d0b34f438845598b7e1cda05cc5e500be1a143178a3912f630c44c7863f0c6218f467a896b130e1da44b98dc30406259c2ac86bf0c5a0c2c05c83f3086e1c5428d88b9174a2bda618c68518622f9c4b5864112e630e44bb854d0e923e1446e89931626319261cc685147225ec6188be712d619044b98cab124625dc4878c8e98631a1431785e500ba30c251cc62f0bca017451c898f18ea30c64c3863512d60c446188c3903d931d651c898f17ce33c44b5864112e528e6317805f0c7e18c431e896b130e28e44b946858d0a35bc4c74c178b7a185a342c68506d625bc15c8365182e25dc3a488df11c62ea443c8c751cd603a41788cab8626323a63acceb1951313e17e8bca982f305c15c805f0e1a01e615c807909ce13ac2748cad109a0cf40e082ef05ee0c4c0824685989e261c5e1898f18ea25ec3a788df11162ea46708e6512e625ec4c386851a0e25da342c97309f21a142a98c8f9e9a259a63acbc3131e147c65481a1171d313e627896b17ce263c5e1cbc30e95313e3a588dd1626313c4c98c659aba1cc2627c74b11be2cdc6308c4f131d318e15c8d8e98ab237c5d48e6a989f027404d864f0ec23e1435f86fd18d6262c34685bf19661d2a61cc09b012e08b40dc822a985f0ed420b4be586ca29b2283c05f0a0e0f7c5f24c1789ca2f1e02f87769747134c6a84a95879613f253cc099012e016c097812d016a039253ac3130e5128de6e1896a8c430f3c6a845e98bd20f522aac1c1067914ae279870c87ff13d453c43a386da1d2a0dbcb691f05042e0e6821881a70d14399408b88e615da03dc64d146d017e04589770746260c1ff8973079e034c4c7805f1ce6042c66081b7132608c42dd807b0e3222ec45c8b4515ce31d42fa407b821601ec4c38a9501a6263c667830b01ea259a1ffc10b00f6261c02f83a3011639cc04e809708ae1884227410b8216259c1d1807b130e176458083ff0a56260c635808b12ee034c4c787070b761c5445d8b450aaa39e44b9863d15591556069898f074601ec4c385d91602042c4b383ff0e2a22e45d2805f011639cc4bb809d012e25ec2aa84d30ca232dc290452b80f6261c54a808b12ee034c4c780e901ee3bec4bd43ff80f6261c59f8a94821701ec4c3805f0746022c73980d3013a025c08385590aba103c085407b8746260c069898f0c6214ac38888c310f201ec72783ff12e6152469343ff8746260c069898f0c62022c4bb852b0e22230c43c88bb168a06dc2dd808d11de2ab460c8e4718d6099c1ff452b80f6184c383807d0a561a2429d80fd14e914ae2dd83a31306034c4c78631011614aa53ac96701a6320a344c3b9082d17ae3468a5e80f70e8c4c180d3131e18c4045897712f61c4445d8aed00f629d44b9407b80fa184c20c83a31306034c4c78631011625dc4bd871111722e94269805f1ce6027404b8451089e01ec074852288330ee420c407b8c261c2403d82f905e60bc40e2866b146901ee4bd807b0d1217aa1ffc0590ce20ffa344c1b713260e8c118868d0e8a0cfc4c180d3131e18c404589770e2223143be88bb1696134c38485bb1256023447786890d020b6c1e883c91e3a035c067876d05ee1e341b2892f84c60e42344c3a31306034c4c78631011625dc38888bb15da17cc3bc45eb8746260c069898f0c621c44462877d11762bb45a287090b7617d455582f70746260c63585e10bbe213404f897b06ca022c4bb83a3130624ac04688ef1ace076203dc61300f60714335820a843f0bdc10f82f081171a244bd892f0746260c069898f00be022c70385eb013a025c22a840f130e18c41f98ba314fa230469d4ba38746260c069898f0c6216ec30a492f8746017c0458e0701a6263c317866b12d624bc53b88c11c8524be04583c10746260c2dd8cfc8d1317ac04583c101a6263c1d18983036e264c11885bb19ea265c5518a5f0d1a305a2f5c05f0746022c70383c101a6263c4c181b7132616ec223854f12ce17ac63586810c62261c64a871511722b9c3a48aa3132d1a063888a810bf117ae069898f0746260c2ec89870d82362c4cb408b836e264c1d182311306)))) (q (q (ReplayFast.packedGroup 6 0x115a05cc04b002e005400c8870813b27041018a228137012c42e4065802e249a02dc9f91cd6281a025c05b12e602e44c1865d00960bfc17e898f0796259a025c04b132602e44c18d2b0e2a22e4573804b1326027404d80650dfa1d74620405f8f76216a025c04b0d1a06fc4bb805f0172260c30581cd05d6259c1e58c21131d0f2e02d89730172260c1cdc31311910bae1a982fd01aa0b6c5788bca837f016c4b980b91306017c5b740e3969629ba04bcd610ef1016e02d80e311b9016e02d898f00ca220404b405b80b6019404e809b0e1e06fc3178d2f0ec61bf20dfc7111176038e58985eb00b7019402d83c10172260c6a5898f037e265c52f8d2f0cfe038c5d18976837f02e44c18d4b19f106f615f870c8133066c3cb40978172260c04e809b1a910236576877880fb1a5430c4079808e0c1c10d405b80b602e44c1805f00ca182202dc0b91306016c32d898e80b702e44c1864700b5017615c837b05dd016e05c89830cbe016c4bd89870c5e36b438c8daf1171016e05c89830cb6197c4c7896b0606019405c89830cb6191c32f862f00b625dc4c789870e2e23143be88b911762bb44b580b91306017c495808d00ba23bc30781bd03d2069c0dc8cab09a213b40df898b1d1e323427f84fd0b8a259c06b83cb07861e7c07e876d05960bdc3c6836505460e4202dc51f0cfe02e44c1805f00ba016c272860f0a2a146c0f4854500360382032c0b913061a3435789930097012c4bb8099012e019417c807905f6293417e896b11a2259c6548be711162ea453c855309a632844c38973018e0ff4211407985fe263a032c0791116019203cc0651932263c0258977175201e44bd8c1d1942259c063897b12ee026404b83131e9d01e603c804b12ee017c03e877f183501f628f8c991952263a03cc07900fa263c17f883e80fb0af403e804b12ee02e44c1805f037a0e6c4b380d5085218341e08af300fa25ac1cd8967009625dc15682eb1dc110a605c8ce487372934468888b0ffe012c03e896b12ee041c05c8983125602344778ad706260ae4654839b119225bc2698ca112e60d2c74780d7152a0bec74c407d8096016c072807c85d70d2c03c407d8172260c33182ad009625dc1a98a4d11a21ffc03e82f9062a3dc44b3407d855a026c04c8097045a08ac0e682d901aa259c175812480f30ae44b7404b8172260c03e898f085201e45ae897b0096261c533897307fa213428d85070a2d213657b841f9a2a217a03cc07d131e01e420f80b91306198c567441f80b6038400e8ad700be016c49f80e080fb2c0403e80790172260c20f81e3109a036c59f8c98883f01e418780790172260c04d80970cbe08b203ec0b91306016c00e83df09d2107c28f867f0a2a01f428d441f8172260c0258079083e19946b9854f1603259c210ca4d18da234220fc04b130e2ffc4b9407d8a8a0382025c41f00f201f458084d109d213ac2728421109a1054025898e960301e405c89830c9a2f1c4b780d317ce370c468898f18da259a567c551146f0c54394442192f625cc39888d111aa2ea459b88790e221084290441f80f202e44c1864d00be299c56783e5083e263c2a7860d0812259c0e681e3192a213461184eb11762d2c558896f01970b04386407992d6032c03c898f0c8625cc691854f12ce291475c407992d6032c51b89870c5e02e44c18b0100f237ea580c05f162e081c5808ad71b3d2c0605c898300be2c0258bc5430172260c533805f00fa18b420a801f16030f7c7254a378172260c31c863b131e299c4b940cb8196336c4c7423185722e52065c2310196261c3638d1d132d032e2a1897b0172260c5338973019628dc4b34aa3992e223251bc1a107fa2ff45c642318172260c118865b0e5108c605c89830cb601e60658c11132e259c0d082f90172260c533897312d6011c2148a4d06a6234446b87b50efa044c63e8393018e25bc1b2851716ba01e2065c0b91306154432d8a74817302e44cb82310ebe032a3f9c5bd1805032e05c899704621b1c4c385bd146e2f8433389730cd22f5c4c987f30196300c4bb40cb8462032c6f98966946f08c405c8997089225ec36389870d82032c4b38a3712d618d46228b62946f08c4065896711d30c545a347f3846210a434688e90fe632d2474c23101721d7c4cb42318172265c118875d1326263c17f835311d200b44c748e9931e032c4b3862f0c6218fc51b89868463263c05c8997046218bc5518be08463263c11888e913252b862768ae091d31fcc66d48b386a63cac4688732846308c44c7478b95da2d14667478983fa0bba118c2310f16261a118c0b9132e1b044c585bf0bca08c404e80970e2222ec5a2878912e61cfc34685f50bee0f0463584570cd61d9c4b547898172265c360871111722e9445d8b45131616fc2f282310e7e1a342fa8c19078225dc5808cb709ca0ff44bd40cb8f12264c3f98c0101951fce05c8d2d132d1e260658a7711821e2c4c38789131e18c463b47898172265c2f282310f12017402d874319ce0d7419f80b9132e1e2406588891606346458b896b03b6017c16982db055a0354386897709ca01e23c4c0cb14ee23043c589870172265c634875f131d17ae5d689928197032c4c981a118ea02e44cb80cb1a5a264a227c39307320a1415241d18fe60a920cecb131851032e065878b130e) (q (ReplayFast.packedGroup 6 0x37360c984bd0536370e00a80191151370625e81931b6b0a6c00b4db3820213c429f4daf8d921b2c58b4dad8822104c00a80449b4f006400a80170041368610480930a7d03ce05080f295431b3c3668aa09b3f17742ed804092272d542da442d9b2e10b21c7c5c512250e2e36786cd162d0e2610182f2870f0e2c39a83870e2a22e44618ae710f20e243a64387870e0e3c5c7438b91a2232c46a8b3715ce21e438a874d071616ca14fc4d5053d366e2bc8577028a11b40364d8b86260c440284d478a86351a6bdc3591b6535ce18887289ac315343338c109abb078c3064d3d9ac636fa591c8ed0b7a2c8a2f3ccfb0c5901865e788bb162613942f38a0700c22fe659289ca967706440c98d0a8bcf139469e89ff0bce1a9450185bf0d6e1a3403089cb09d613a401084d1055e2fe459d8d5d164639125fcc9cb06820bfc50185bf09a235846ae81cd17f230aa6aec70b0e0e072c6e382548bcf139469e89ff00c2272c27584e900421c2c26887071aba242c17f83410bce2824532827104ee072c59d8d61855e2ae438989b7117607fc6f84d5d89ca34f44ff80611396134452f8a090bcf0dac3a688df166e1ffc15782ff1856179c3e24d3d89ca01844e584eb09d200846ae81e303ca242c3578d3c9abb357435787070e8a142c3074d5d89ca01844e587071aba05d43578a5f0c16282432f80749abb139403089cb0e0e29ac307860b0a16197c69eca5f00a901865e788b915ce018469e497786ee005a030c4e5179e22ec41084e713fa1c2c268806106f6340c19b4061867e13944bb89ff00c22f3c4608a7d11762c4c27584e909ce1c2c3838d5d06b61cd45034d5d80421acc0368d5d03ca09c4501860b1c56072c3178e711401018627284eb09d20084273870b0e0e01a4035891f037206ec1bd82f700c20cf26aec5070dae11d26aac7070c1e0f9c2858d4b8e8a35261ad8d4586b201b26a0c7430e7e0d6c5354d3f88b618624bbc977179e22e45738d3d89ca1d24504497789ca25dc5038d3b8eba34bc4818d3186b2242a4bbcd31179e22ec58984e509d613a4010870b0d9a1b3c4bb80170e660dfc6d04d31979e22ec58984e509d613a4010824f140634c46148a069a63139467b8a0909d613a40108245121634be3ae8bd8962b16fc62b868f16292cee2728d2f140218bc27584e900421c1c0dc81ff136e18fc32189ff16762772697c62f09ca13ac27480210e0e18dc31c863113ba26dc4ff81e3167534b61fe8854925f09a44974d2b82a201b40c58359048a0cd2694c6c30d8a0052693cd270bbe17844354d278d160a543618ca89a47348c4dd8639142d348e318863f13792fce50e863f1385012e0258bf297b3012c5ec400f8096003a550c04b154129ae0258a6a925b012c4964a69809629a2529c04b14a5255e02589568753012c1d440938096024a48fc04b123d06060258180802f012c00b40158096005200cc04b0031242e025890a8d67012c3594cdd80963372430c04b10c12fa60258be89207012c48148fb809623ea47bc04b11ed1e0e025878280a3012c02840538096014a54bc04b152d01b6025806c8d57012c35546f780961bda68ec4d31e961c52686c63103ba2aac13482d29a0f16f431885f498ff0c3c63f4cfd809616142c0806c82671e3409987988d0716fc3414cf984ee07b267ac30f1c8133c617e8f1499cf17542eb88aa99cb012c00c8eaa99b7032416a4cd38096167c2d08cd2996f012c65b85a50b460052667cc3b0ed60ac44264cc18d1e1fca65bc04b0b4a168c00b8dd1115532d64c382f69957012c32a8451089a154c0284ca980960064756498b80960bcc4c5862c992b12dc276857f15c215dc646c16b1641320e0c98db488670fec261843298ef1d3c6718c1698e716042be42518d160a541284c6d8096005c00a801910d131ae02586af16ee29a262cc04b07ca3a6c304860d1286127c13c806c988b1c2438381911d9d310608082f6987b078c6e34b2183122c82302ccd509a6237c46e88e311162ea458988790ef2328429087310e6a16c41e8816308061a6c3024bcb879e2f2a617cd1b1851300e25c809a97ff09dc19a4a8587fa2a125f3cdd501a52f863478a84979718cc5424bc7892211da5c6c4d316f73d043984b47939e076c4d84b3f80ce165a590c0bb029d2c5e025801515412c064f98af7989e269a579c4d703aa295a578c3610afe15dc0b5849b0b2d2b5e0d08bc918352a2610082ee94f3035417e8c58834b068c0d2816d009e04aa533c17106c5265e188833d0382082a4c9c6cd131f012c00b8019002a22ba22ac45308aa12541f7498b831e2a5a4c3c29900c9260e081853892f721744d04065809601924bbc68f0d82280a4b9c04300820bda202c6ff080920be269882e8fe718cc3f946d386021b4a4b7c3051dfd25ae3388a8892771a4c69f4593857a24ea2c7c58f00d2164a4b3c4db164100ce014803283b300a40ec493f807a3cd2495c6a31ddd01d63a38074924f00ec6eb49138c6e35e2477c2af1e3522de1818c72916b13a46e9488185f622d242ec2fd1ee1213617d8dee8f2f1ac4782477f8c6a22da33fc3a51c09180e38389128bd718d475e45078bc230f224ec39f1e4510a615c8f248847175470943cb896630ba176c6030939071e0e382ec847f06ec11f42eb8bb23c620dfc453095a) (ReplayFast.packedGroup 6 0x3e641c28297024a246c7cc8757126f139c2bb857909823da47ae491b86c23e1414d891b1f52304a48dc361126e00642be83ef0e0e0e3e0358250824b246c0928601071e139c7d78ebc871f246c32d829712360e3c0924fc391562f0c4544fb187fe3ec42bb438f8cba0e3a7dec015096a2d221c7c601057214ac3008c6317062d244558647071d384615c852a969313d4708438f91620084453887d071e21c241bca3113d627145138a09135e0ff441b8b489dcb23d438888c1166e29f477a8a2d13d6289c6d88a08871f134c1c74b83891e0ebc1f4495f93aa0abc18f4125824a3ef47c748f59462279c5028fa7144505965c188f4824b3ef448d8601052e0d9477283df09ce3af40988f6912be1d542cf8ebb0e1a0ab4060814f010222bc01f804110d205941a282dd063e04944048b43102e36f2772c91b0cb63b947de859f0eaa1cfc1c0898f1842334a7e0c4d109e613d47dfc8b11aa222aa7dec087173e3e12762c2af1d893eee4fd89d9145a28245138a31055e0bfc7dcc5c51a393ed602a89d89e0b2b5447e4ee59236181c30082970706257c38584f309ea010c01f80411f620bcc2bd8f69029e01a40b283e91dca111c3328127062d257e38685790aee03047d8491b92be139c78282971d7a05347d88577064e1d14197862f06f6139c7da870d0766246c7dbc543122d3ed61b28fa587823e927d8cb9f075e020a542ca1b145228bc4f38a0514461a3c5424fa78ea23afe75f88de9f27166400c8015122d3c164af8f991e0a3e3e14d8384882b0eb420a4f7591a6034a782c95f09ce3af40c58f691e0a167c1c08019002a3e3c0a74f0592be3af40c58f6909ce15dc24783af1ee9257e7d3836112be3c1439f8755052e3ec42798f929f67287c51685bf1e653ec61b083ed088e3ec427684f512353ec62be814d1f5b245c48d495f852e3e9c7d6895f06c2199c1f684f3076615f47d7c32f0e19257e4af8fab86ca0f043178fa492bf0d847c283c10c5e3eac00c8015131e0fb4453886f0d1e257c53b88c10e22199c6724fad86ee3e9e14b829b06c23e141c283611f5624dc7d34fab8b3e15dc7d4c4f309ea020a7d3c7570af524de00c8015126e0fba7d2cf2b0e9a237c46e8b3716261c4450d8a29185228ba7d1c8650e893da605b8f689f4313cc27a80809f3f287c4fd89eb1466289c6ce87f2997332e45194f9d96ea3c9c17f8c0d1e5d3e6e4eb8db591da270a1c3c439075a0fb214bc387052e36d47ccc19303162fda7c7c0691eeb3d741f54297870e007c7ba8f8f0bae181c14b80170296064c2bd8b9f08da2d4214bc2bf052e3e5e12581ca9f2b0df41bf80169f271d14193857c9f2331844e24f75870e3dd432e8f8f870e0d847c28db496eb2dd45184f75803e0fb41f485d70c0e01a42478f751f0b064c0c5857a9eeb006c00b809b029e0a4c2be870b03953dc61c18381002d3da60b3814e9ec701544eb4f61946628ac69e8a249ebb111c28b402380461c42072c12b025a05b40724f5b93a237fc4d34f5793ea17144f94f5589da14da7a8c9cb09a627227a7c71114512d4632e83e8870f0e1c04480870d9a0e121c3c2bf070e139c5418387003e2d4433383eb091e139c6094f439106338479d8f3f9e4e3ce279dca1913fe285c6d889e09e7317e44b581db137d2d4625e838716a20c9c1bd84e7003e18bc2bb846908e20fac32883c10e8a0d9479acf2b17862dd65148a1b145e1d2c5ba896a9e5728c45198711150232e21c3c01f070e199c32d83ec870f12f41c34f2385fe1c626a5ca311aa227ea1c3cf350d9a007c32e83e9091e141c32386070bae0afc1b2862f1a963c8c2bd8331070e072a6adc71114450e1e0f88d5b1e7229f479583869ab728c46ad8a329e6b12f400f83610d9a18bc1e083ed0ca219ac60987070a0e3c9c1b28d4b0af60cc479d81cd1e6a1d2c46f8883166e17e43888a1a9e773c9c15f8365039607c47978f3914fa185c1c3c38714493ce6470874a9e5f3cbc5194f378d02287279aca310d02287a799ca31138a287c0ed8680870f0e1c5114f2f9462271450f8d9d116d3cae6df861d13ca0ff45014f2794c228642e28a169e4b28243bc89fa9e47175c6314f1b8bba1c3278cc5bf0d013c362ee81bc9a973c142348d4a9e0b15ec19387449dff0d6c0364495888a12541f44efb85f20bca777c8b112de2d0a776c18f03120cf2768c1db05f60862767c6311576305a6adc20703fa289c4e286390606356a045c4f301152d261828b489d9b1c1c2e8853b0a7212e43444199833216ca6e1c0171b853b0e1e78b4515da3144579caad1d1e140c57984fc9d7b139c5a88b9f0af92bf628d80c715f93aee2c184e712ae1cfc3548a6b02d205c45a8857d173e146a75cc6c30d8a2c5a756c77909fa13544fe4eab82962fda74dc2b70f3d20460f18a9e882714dc29c841301f62c5a1bac81106e921ce09a88729d0f03d418b4e7f857a0aec1434e51831a0ae419e8c8304e2094a724c2bd002a08246204e45857601fa721c7bd027538ce19e829105ed384e10082f69c0b0e041c180189c0714644a180e09bf7080417a41178a36045c28a4df18cb210245274def861e37526ebc2bb03fa060a6eac3831ba703e417a4dd1882201120c1c383030537361a983929b8337046e64dcf930e18b203dc5d100f52b4656881011b3d))) (q (ReplayFast.packedGroup 6 0x3ba47edc18d1ed13f665ba8fb707d63f5e5f1874496eb2dd46ef80bd0c5e3f5c33585589faf0f0431784c107d60fb4795806918e63404590818d01823f5c3298a850b32384c0a74fd78c5e1562542cd6f150932e650f8a2d146632e45218c289f9b15dc49b83609f971a3c69a4fc9939e274c5a385bf0bf13e861b589ce96eb3e143288ddf12c70f043178f2b12c62dd27c2c4c107d6126c2bb49638e22258c45d8b13024a3d4e1b589d696eb27541b58b749e6f0dac4e94ddf817a0f043178f5309ce13b40588aa507da297c328866b1f5e3e847938ddf05f23e1450e8a2f1e6e270a7dbc58315493ebe2cf85a11f91053e00a814e926f15dc49b8087173d3ea64418b3712d63d3a7a9c0bd016216842cf8f530cd60f0431786cf19a6005c00a8ca9114e0ba44374f3783b63cda7c2cfa91f0a3bea7d4ca29161200b27c2c68f12d63dd653b88c11eea1c444ea4f538d8e13041f583ed00d2126c6398f531f5d0ba60ed8f18824b302439a8c29161102f605e8e1105d2049424d8f549ef3139c3bb4c9189ce351c648853a9eab196c7e54f3586ee0ae47bc4efb93e23e144ff4e7784921a2a174c0bd05d238461d98e1085d3049424d82e91b1f197c33583ea9923166458b4ac58326363a53fc70d05820afc48b48379cee27fa289c6010e190ba60928a7f017a144c562864707ca18041748585025e0f043178c6312960d941bc81a3192220dc5e188f4958b049424d83eb0ca2112c1748a7f19fa160c2898585025e02f41e0862f05362b120f5c2bf03d52b161b283790572068c64883171e6a2b1451a8eb905e52c6e54b859b1ea929fe0928f9d15490e1e0c78b16865f23dc1ac895685d30dec05e42978b360e1a05ec125065e0a6c05e8297097a064c00c40bd85d2049405e84e71f3904be2878b1a817b02f419782e9024a3e742898fb6817b0ba43ab865b024a0cbc14b82e90c0202f427385850a26143c67e829b06ca0e0c0d18ac50e1a3ea415e82dd19ca31b401f812f068223ac5a1429789e60a5a05ec0bd065e0ba4300829b024a0f043178beb0cca3f3438584f50dae0e0c7b88987162e369c6728efb14fe22c27e6c29b07820e0c3868fa905760af46d38ca919ca22c41848a7e817b0cbc174860105360494276870d052e0e1c2878cfd0a72063c05e8ac500810a5e00e8473052d0e1e5f58b1b08723d52197cfd71f9a0cbc1c34fcd9f9a3f5e1c381931f1d3f360928fcd0a1e144c2c282e907ca0e1c2b586010eaa167c7eb872705ba1c327ebc1930c5e197c14d894b1e7a005c00a8ce519221a1443d4fc793f2134c5034fc381023f1a1c3c125070e00742798fc29fab1d2c4fd4fd393f2281c5d18a2e9237222c59b891a9fa327dc4ea8a29140a288c26987790b8a0abc7784fcf91a2232c59b8ae70e221d2c5184ee593f22e8c5034387870e04947e682e90c5e191c32d83e50a1e0d947e78f551dc93f3e20b80871f1d0e1e0928fcd05d2139c3008381070d3f3617481251f3b19745f54f9980aa2e5e4e48f511aa129fe53f8778870f3e647d4870c85d30ba40c9829b06620494174829b03260e1c2c1849b07d6064c333866b070a167c5cb4387954a0cc625e801885d30ba409283870662144c1eb8f9d1f992b1612380170bc22b127e6c4e71f6f3e3c76c8fab831e062c03f82bd01893e7636082e898132c944e74b9787060e044c7801518da33946548345061230221c3c49b1f9a0fc2174cfb71f3a064c17485af01120e12174c12509363b2c1c384e70a1e3eac29d86671c0e0ba45cb4fab9f6e04941c385831f553e767ce86671f9d3e761c38fcf1f6e049431783c10b06194433583651f393f3e092849b070e3f3627384c11f9a0faa4b1c74b11be220c59b8711143628a45178bf112c5156602a89d3139e275c4ea8b470d1e15627e6c01d052d14f629e8b210afd3ede3ab8fb69f97199c1f54fc9931e334c5e6c019002e0054453886f0d1e2f344ad4fc3875e0a5a7dbc38709ce04941c086cd1f313ebe65f814e9f530aec15e80829f33363c5cf8015052f0a5c2bf4d8f810e062c5cf857e870f049424d8361070e2a9473983f1003a13cc22382970afe0cbc0c984f3070a064c04485af1b1e0ba429d4f859746286a7aec88714ee2be4460891b8e2227dc3bc8a0486630d84552801d052e13cc2bf432f8b3e381214bc16b0316053a092c3650c5e0a5c092891b06620a6c7ae83df1f323ea41978fbd01063e127d4c757065f139c5fb832f17293d767ae819306620a6c7e4829706ca18bc25e80191f0b196c7d44f5d824a0cc448d8f5d1f5d0cc67e78f851f32246c7e58fcd1f7a049414b83650c5e0cc41eb8fc286633e647de84e706ca13042be84bd1b820cc400c868b10fa3ea42dd85d901721d4446f8ce117323edc6d34fcf8eae3f2a7e6c37712353f2e7c28f9909ce246c092829701160ffc2bb84c11f9222a4040808306ca18bc3338bc319c93f261bd891a9f0b246c092829706ca0d847c28b491f5e0a6c3ab84bd003218bc1f68fc38cce3f0a7d7c5770af61c1c198868a9f5300547e1491b92363e64092829b0d820e1248dc1251236180414d82971f5e064c25e80191f513e4e2768f929f8f005467280191162166c7e2cba300413ebe092891b0c020a5c0458fa98cba0e3e5c1838f07d13d7632e8b8292370a6c14b81251236) (q (ReplayFast.packedGroup 6 0x52c2bb847105d202f41e0862f123e0cd40f58572923f0ffc54682770dda17846e380168ddb22ac437887110d63c8c0ed8fd68c032d1475843ed8182003c0198d9b0492181c1f685738dda09f21f6c00f018200cc5468b94801f1804060891f0ae619ac1f687450dd2003a542c19f089d15ce48f8fed0c0218bc3a283c1067e3ecc6b78572923f00cc0608fbf10a61f9c1748fed123e0afc30080bd078218bc639866b1e5e0cd412580170b322a147954f2f98e6363c03580c100663efc429857d028a0d8a653ca1f145a3e5c5194c739fda180406080331f7e214c2be81450fce0ba448f82bf1e4e02f41e0862f0cde3cbc6538335038622fc12281c9152201b42cc83e118e63bec64490071f521c444688c291451329e7938f2f07820cfc6538f3914523e5c5174f399e4622ec5a28f27194e3ce480385f8822b071408a4ff789a638a27f6c6010c5e3efc52f83c11f871b3c7d74fbf80663f8248fc033018202f43178fb110a62d244558d291fda030401986011f62214c5a48081078218bc52f8fae8c0300cc0608601037a247a625c5770af2123c0a2806c923f181c30082e90066030405e83c10c5e3ec44298b490afa1f9c4558871114e0514694865f0cba21ac43e8fed115617144238813006a34bc2cd8031115e008438a83fd1f8623044618b3710aa247c53e88791a42137c26e82590c36391c625878c9a5301040218d289bbf19443298dde85d300cc17480c11e1b17643bb42e980663efc0608651098218bc3298b491e1a0f041744fbf818200cc14bc6010eed00ce2738033052e196c019cfff006515ce4e08a1b03b60bec5da8d6a85d322ac437886b05d2229a019cfbf09ce15cc1f683ef08fa0d8427a80c1078218bc3358ff70a0e00ca7fbc5731f7e139c1f6866b09da13441e0862f1e4e3bec63990071e7e21fc443879f15f23fdc1648f96a00f076c4e14fbf89ce15cc32883ec97732ee448245738c8e13d427384d1078218bc7df84ed09ce19745c180c1078218bc28385731ab7356c6a5457389ce19745c1870b0ae54016127833c9fdb35b44544fc1945e28945038a2b13d22b8e38885c515c53e5e4b58a4318ad329e50d88db137531ce77d8f5d0bf100ce45588b110d621c4040886f006a211c457808300fe16f43888fed11761a0426b84d915da2c4c019850302c61cd2548cf97002d236e1848d6c8ae7236c30080c1169202f41e0870d0c5e13447e080b10b3e15cc5488fec8183030432780c1194e139c0938c730cce3d542608069093640142a185770afa1f9c68085af0d8632fa802c4e71f9a145a801cfe919793ff62738fcd1d7a2e7c7cec0871ed131ce06080bd194e049c6394ee5942e23b44de4aeb83b62bac4764c7389ce199c7aa80b1098201a463985a10b3e1b3c0a74ca78182049c14bc66707d9049e32d80c1824e030414b85831f390a5e7fe80bd0182049c14b84e70c023b94058870d19a60aec6534ee58182049c14b84e70c0218bc77250019b6228aa772c7210e1a0aec15e88ae852f0f0431782971dca28bc4fb883514093b9638885f11dc92e8e4fd8ba3141139fe73f870c818303047ffc6e90e7d03060608ffd824e3a9e32f805513aa26c475389d69ff723d4518411585de045417b4ae395c62e627fcc36b138d356e6448d5b0e2228a44f389f7140a17146524ff794061de44fa4ff580ca2c5c17a4ff38972105a7f8c0bb008123d64ea836b11e9352e60f8d4a9fdf0dac4e84c1f983e27ea609c47118253fae6368d431b85030652f80c09a4b15e42be859f173d329e15e808095b31c2c17b80651fd6010a060c0c111b7168421cc0bd0161030636080c0871f333c52340c1824e0e3c1f284e71d7a3da428b84f90c0210e42cd855b020e197c323862f0e1a329c0608157055a0aec56c88db115e21c44348021108e22ac43588a71a4a0d2c181883f1dfa1a5c34a80a1128d10e62738fe0871f049c05e83c10c5e0e3c26884f508721b5c36c8fed99ca005c6a888b0887313b427a870b087202c27f5c70b040a0bda21cc3c10c5e1974323859f08723f0a528c9f313da303c4ed4439802e10e410282f705f203a45288a2f144a281c69289e894a33a947e8438f824e18047f58a51071e199438682bb057a22bc4558ea710d50e3e5c1838f1fce005a7f5c3c10c5e3fac7f0859f173e15f406082bb1f87167c7e14feb8a26049a7a5cf4b0e213bf677e87129fd302d40204fe7852a1a2a593ca0713f22c9c4d64fe583c2072a7f1c14900fd391615e8e449fc32dd42bb4937926e3af47ed851696eb12dc5cf4127824e0f043178b7509ce0fb4328866b0d823f627efc34b064134a617c82f496eb2dd41e0862f1a52126c1f58d8f0ca23f627eec07f01fe0312694c1271fba363c3358069091e3e142be87e71a523402743c2f705de3a1c0204fdd96ea049c6ef8651078218bc7ecc05513aa273c4d88b4713a20bfc3898fd795023ac27e6c5771fb615f26efc6bf0cdd2dd636081268ab3281c5128c0f13d1049e3178ddf024e139c55283ef07da19ac7eb855888973cdc3a6443985e20bbc0208205162d049e5ba8fb71f9a3f6422386511bbe19ac21c844b017a18bc7db8fdd06c215f41f780691a0202dc00d818d16423ed429d85af0112082c17a82f90e8a3cf419f8d6f024e27544d58c7d9a86122c63e4fdd9d7a) (ReplayFast.packedGroup 6 0x3c24d83ef09e600b421c8589025e3b2c1f884470a7a23dc23f8a5b04e2144a23fc3f10cd60f043178f991fa110e60608127001e126c1f784f3005a2bc2097c00f0936030409383ef09e639cc3bb4033893600ca093c00f09360304019802d017a02c4060800f087204bc09383d908fe181c47b86bd1256296c13887408d7b197c1e0862f1f3223d47dd447f801e04bc09383af08721624279802d0afe2c8423f4439805a10e435e47d18e6a3f4a35ec12f024e0ebc279802d001e03041ec83ad0c5e1af238eca311d26275235ec57f07821c747e98ffb0d7a2e5a38ec16b0a1f2c8429f412f818200b4007849b0cba2e0c1f484f30afe05ac036812f06b21ba44ab412f818219745c1800f09360fa4060800f093600b4279857f02d6165a060c02d017a02c4060800f0936196c33386691c0e160c27383c10c5e04bc060865b0cce1304007849b0cd2381c2c18cfd1cee143a2b5c5bd1731143e7b18fb5052f346c5d640c1817a030401680b08183030400740338cb6199c1f8402d805a003c2b6856b09360f04317865b0cce19a47aa8ecb1c0e0fc428785830fa200cc2ce8c911fce04be3bb8973197100ce007802d0cb6126c33383f10b0619a4703864f0ad60f0431780330eee1c72019c00f005a196c24d866707e233f43348f550c9e18bc52d82491f6a01543a489c713963afc4e8402d825e21c405e800f0ade00b447b8033052e17f449b891b075a15ac24d83c10c5e2a2c1f884470cd62a944b98a30954b35bc3428a3b135d2a2e0978871001e00b447b8033052e17f413f82590c5e0f643238a8b123a25644c68a291462288c4f387490b8a360c47188791c8e393c62e85b2951718bc6b78871005a197c05e800f0ade23dc01982970bfa3ed449bc35915150a5e438800f005a23dc48d812f006615bc24d80bd052d21c63e88032852f0f04317887107e2194414b8fd10e2222e45738749174521c631783d90c8e0a5c438402d801e126c48d859702ea15bc05e83c10c5e24dc2cd802d07e219443358b1d1fb100b649b859b00660ecc317865f18c600b249bc00f0936246c2cb8175025e00cc2b783c10c5e24dc1f886510cd63f4c77d8f5d1e7d24de49b83c10c5e191c7e98b5f0e423f4249bc3c10c5e352c7e9893707e23bec7ae865112d632247a74937878218bc1ec86471ab5246e097800f0b06246c01983df078218bc7e183df123f18bc48f491b817a003c2b78cfd052f0ae4796412f80660ecc007856d078218bc25e8fe70bfa006409782968a271ba43a042978b42352c3a4891b11bd04be019800f0ada0ecc7f384bd00321684060c5830c5e03045178d6f146503065d688d111962cdc57387110e9228c2019c00f0ade15ac05e83c10c5e03040978033052e3edc47b85830a262a9416088b11156245c7e2429789360a5c5a883ee852f15bc097856b19fa2a9479682c1078218bc14b8936954b0afc122833c926f02047d78fac8067003c05e80c1057215bc2b5833d0a26092467e8aa4801f003c27983af006615da2fec5990b3a0062198c9e913f2270c50e86d313590cae4ad85fd137d00ce1988c47001e0ebc1d9803306560cc433386690c9e196c279801d078218bc49b83f100d234046928f9f12e71d2402a88df11063f2249bc00f075e0cc41d980330656193c33486670cb60f0431789370a861c743e8c59f0b421f4249bc331001e13cc1d783b300660cac32d89368e3b1c744b98f431ad52a362cf87d092e727a45128a071ea63e9a4b1cd79142d0cc600783af09e60cc42bb47e794fa39c2198c00f075e13cc00e832b066215f43f38fa2923f0f047958fa51f423d4c79b85bf0d1e3dd42fa487190e222e43888ffa90e32b9c5d2874913d628245138c1f181d0cc6198859f001e13cc1d787e70fa31b3c00c4331801e0cac27983af0fce0ecc0198ea712c61b2c198471d93b228cc1a28ca6805b1c744ec8a31146627141a2830900591c766b7868793aa3a4c51745e383b626d2247c74507b635120fbc7d103ed0fb64fa8a7913510cce2698c0e8657384400741eb9ade04563a48a2913ce288c50288df0b8a33845cc403389e61f9c6098fe70031003e01980c1017a07ac199800f07fe15dc7d88a8d052e3e141b084470a2e1ddc08a8b2e801f0ccc0f5800f0066030405e8853169215f4195848f0e7e1d6c38d871d0e1a0fb47d6448f83d60304019800f0666214c2be81451b723d521f6c1c505dd0cce0f5800f0066030405e8333057e0cd40e487768667193c32d85e30eed07ae007803303d615dc2478f5483d702f4060868703d50ba642e88b084630ccc34541eb801e196c060866709822d24437866910d6193c43883c103b63ac443f8ae70106020401987e707d9003e11880bd0182003c0f5868700660ba2343c5070aea15ca174c2e90e121a1c5a489728d0f1c242ba8d6485d3247c2ba82b90d0e0cf2118c00f0066030405e862f05d208c46c7848f16921f9c4558081010634a438988b915ce0fb2376c70905ed0fb636087491b850ba615f8d9284630ba411881eb001e00cc06080bd0c5e0f0463983ed0dd931ce1e08c730aea0cdc16086ec98e72d243f38d271156236c4544231801e00cc11880c0923f15f4196868a8ae70afc80243ed8b420b040a68f7b1f7907ae0198577091e363c1f6800f018200cc6cd82490af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb466a189ce848f0aa435282d106b2091a3c4c6a50b063ffa353c2af1395093608a824d1ae2286c3e88a2e8d0f30bc4f2424d9ae2093434343ab85761e22126cd710c5e00b433589e714461d2446f8ba919c209347328a04849b18bc1d58d711446045450d85bd0e92237c670888312e62c44353824d17fe22aa353c02d022a0eac6b88a2f0e922374589862f1446286c2de88df19c2220c4b98b110d4e1b0c362836103263aaa353ccfd0e6a1a9c154833f048d2ffe2b9814b032d2c462738b10875719c408a802d0cd618bc2af8d71123a25644c68a231436279c51789f70b7a360c1d58e1a907b350c4ea4467840201921d5c3cf0b7a2d145898aad12660d541ab81d5184e1e3441e8e6108ce208c159876d07ee0eaa5e1c2cd0a012e5e7f7874c95e70f3c5a28aed15e52d4628184fd01ae314a123c2490586091c45541978d86065a588c5df08e632c41df424783c2091c13e4a57964a274248fcb25138d11ae592886885a311cc36186c50181065e3628016805b065c01686b711ee1bcc6b8811517b237b20cbcd71145e00b434689c1022a0b4450d402d9ae2065c00789c1022a286c01681db05f61d24588891e805b35c4511846b1452270408a866f0c5e34f43a481f511be238c4418ce110f200b44fb8a1b18a226344ac891d083624ec35ece4f0b621dac25385b5909616d2235cd71022a270450d8deb1ae2065c08a866f001e128415c846b1549065e6b881970d791f466178a288d7b270408a8a1b145e28a434782d1944630043b34197822a19bc6b889c11436065c0078de313aa0ae416886bd0d8616bc0c9814b19063cb467e836302e23d7a35ec2b908d61b0c362836102963cb435e446b86f20ddc361836085a3139c168859d0b321b141b042d1887e040c75c4197801e065a126c4ed029a0b041688b1f067a16741268014832f04546b889f71382286c0ed8a2f144616f4337841b0c5e0d4c17d8de30bd6275415c87d109da11ac63185e116a22e5c4558e87029a065a3e8c9f7145e16f44c68959123a281426987d10b7a23cc3ff8bb51e421f1416d83c90566295a5d1c2c105a11f461e8893314861f425cbc98d12b224741b2874d11be23744718ce1162621e455b835700b21dac42785b509462e261bc837706c116d652384c7033616d25a8c699180224ca2f5c5eb14860d52235c5df08e611aa5a4c8b713612cfe5bf899a94c735245314b21802a32a2314c5bd116e0c2463088bb168a2d2c169884d1d620d442448e62899b23dc27f85b30b62096431444a18d4a11b4266858709412c7626684a0954b2a946bd8efe954b0cdc19a814515492ba6461887911762d140d087690b7212146834ab783ea305a49bc8c50efa22ec5a28936954b09240364a8b807a00ec30d4a5b80aa273a4bbc46d094125ce31783c119e600ca49bc92f0efd24ce1e886990be924ae0ce88ba91472c4c61489f88d3f0c0c34f88a111461e4406b8d95182a0b5a48fc5831ebe1d140638e9c923701641ce88e190520f4a37ac101080e011221ccab71855045637a84390cbe1abc08a8fb491b724fc30a478f913e238237ac4390d5e045432f862f00aa35bc4ea40f581ea010221fc53f087e14e221cc4390cbe1bd421c865f0c5e1e3a438c3531df91e3e3908f628deb01544ea45ff81aa0c040874439822a17fc351865d08711af667e8bf6887318bc63184388c0f3ef41ff432f93d20ff45034115822a1ba4197873e8aeb0de44bb453d91ee3ffa161c2c1058511ae20383be87e315e42bb814508d601b2168c14d07fe3cb419b857f19fa05d4093c4910b2d0456007865f022a0b442e986c30d8a370c0a583790ae6049a168c1150ba61b14361865f001e0b441f883610296064c2b98193024f183c45f812703d10fc616881150cbe003c31785d30d8a1b0c4998a5b0d1615d41f8819305720cf21f8c017002a236c43542d1822a197c00782d10ba61b0c36283610c1e052c45f8a5b07e207a41bc857287e309dc0f2833b058222aa1b0c01519c90b4608a86c50d86197c007862f0ba61c4430788bf0d162ba41b282d106c2052c385833c86c311b445f82d1029615e429e86f50b2d0b4645f801703d209dc67f41eb97fe07a20b0c3cb0a7d04be00c8b1705a1045608a865d13d6197c5168a270c5e27142e28a310e22230453e80ad118621e445d8b131466258449289950e6a1cc42d986970336058208ac65d0c5e07ac31781150b3216746b78a23145234f40f882b918c6339c62083770029045631783f10cba04bc3178d71022904be32e836109ce318c2ea85d7025e15766d984468a7b2fdc19c827719f9144e0e782b103e61e3a237c46f003111fe0358b3e86c31974317836108733f040f5872114610d8632e84ed06c215dc1e58438888f02f429f44398a7e14dc07e855c86c3197c317836107e328c41f7c72114650d861b08365178628bc7e78bac86c30ae46dd8337066a05ac2cb806b052a094c0e18f88825f0f2c5c48044824f09dc19c40bd8baa175c020402d94463414514400f8066193c01680bd0162003a060c4f30032052c2bf400f8066003c097858309360304093412f806603040978ddf123d04be09784e70066003c24d80c10ca2381c3bb412f8182003c24d8033024f19441f840c18c8e00ce09380c10066003a093c02d017a02c4060812706c2) (ReplayFast.packedGroup 6 0x1c444608a7d0b42167c1c38b9a8c4334bc47b86b706b229921c3c59b070e1882375c023005a16842cf86e906061d4c58d402d8046247c016443f8d261dfa0fdcc1513c1033668a8a2a805b008c01680cd11ea1cdc20d866b087e166c317871111762d2c1818f2705fe07ec38888c310f2024445c8ba5118229f445d8b451e4e273c47e893913a2274c4e589c91ea2298c4d88e4f18a22b0434980ad0dd507ee15781fb13e234744ff41fb85fe0abc0fd8d1d169107ee15789ed03f626da5a4c8ed136910fe011802d019a1b3439b838711ea1bec47b82590cd60c0c31787111e4e02c4367836516920bfc38888c50efa22e45d288c114fa22ec57688fd127227444b689cb18da27247a889b11ace05dc56080ad17a22b4a1c3c4ed087e1b3405886cf070d1cde011862f0e22230453e86210e6e167c2d08b9a982b285c4f8833313fd304e4ed89dd17ff134c1934bf993a2272c4e38f51181d2e6e36780b9002e005400c8da710fa15ac4374737804600b406683030c5e1c4445d88f51e4e1bec47b82590e6e2d2637d88b90d9a02c43678b4909a20c9a5a4c5890b0e2aae1c1883d829e00646404737939e23f449c896d13a6271c76189c88df71b8452f462189da166c36680b10d9e1bec09743438d9a2aaa066c8f51e4e008c31787370e2222ec46088b915da2c4c53e8ba5024a24844ae8991144a28744eb8a2b13f220f4455862109a619ac3cf8ac113860ad4056834306121b34066817716371b3c4c7483d89da166c05886cd0d9e1bec4c747378c5e20f450e89d70e2222ec5a587370cd636d2555c0b1154b1b3c1c1898e8e6f23d4793883d0c5e008c39b8a070e22230453e8a25173227a241ec8f50c5e1c4445d8b1302491cde273859b0d9a02c436786fb1636150409746fb8b36063c0c58aa50afd00b6011802d0b3623d43ae8f2718ce22ec4618b1310f21bec5158a0713ae28744c8895d12422d2c5a2862f055e23b4615893b1046270c0ea84dd09be393c335876d0e6e1a443c646fb91ea0492310c9f909a6287431089e8805b008c3ae86f3001e1bec47a8f270c5e319c45d8b4516262d2c41e8aab024a24844ae8991143a275c51589f911da314401689c30cd627a2588c9d715e70d0417f82af15f92aae5fb8f5f1ed2062c0584aa5887e058241ec80916962c4c5a2835f0c5e0494490895d132228744eb8a2b068223b461582af1276270c0e6866b107a3b0c4fc8cfd04fa08bc18e83650161298e4e789d10b7a2d2239bc711117622e44618b4516962e9443c8091148a24844ae8a25143a275c4f48559140e16f439b8d0705fe0abc68684dd09be07541e68a5492ef139c2bc8f690a3525ce512833313f124de383814d18920b0a48fc37b016123d6360802291572fe4503486186fe3e5400c8015116120f648f89e8903f033c0ec47d1903e1d2a3c4c7031bed1be62de86f88f0b1aac2c486f70e851be655581d90be919be2c38d490e8112867118e1a849b153c28a417386d63bd208ac5e1039503864cd8b25135900b65a28aad03ba2bca011c02d094219ac4f58173022a28c4513862f0046139c2c18b9b067e093437986f9001e1c4445c8ba505fe2bf438182af181e27645048d4912ee0382126c5830499008e01684a10cd627ac1068115143e289c2de8a3112c224944ca862f13f60f3c64f8711117623044618b45177e21e460c8e4f1c8e099c613878d0f0a07547308023019e03547a444a1805a045451881730cde271450f8a270b7a18bc18487131176230c5a2887912e6128427385830a2a1a7e2a78eb6894300b47da802d022a28c40b9866f138a0c24317871313f6287c51385bd11762d144b98b4b0e5e258449289951e66076c45b848907920ae43c4867109421a7c1b289368f1328c44e283090f1112862508aa48f17309c7308e9b14b91e265188a2d0c5e1c4c45d8b45143e314449d88c310f2230453e85bd12c224944ca8ec313d619ac4e280ad0a791bae3b585b48a7b1af430a43ef83e23b3a0b9c02d146218bc1f741278afe05cc093450f857e0cea1f8c03311190a4e1498336864f0abc3cf43038b06240c126c82b0e7e23ec43081691d7a3d7a123cec91ebd07ee0ed8303006632720d4cc39117500ce5a28b4b1cce208a016c1150c5e00b4335824d048e3c9c6b88a2313ce06a42c181fb0e92237c4728ce10efa2e64502859d01c2275419380331d7a1bcc65f886512050c9e27385150a8a3b6c4d540e18b06139c5ec86f3001e1d1428a8f5f06b6151407080cb99ae032a0fdc24d0352160c2738d71005a19ac08a862f17ee15dc52984c107961bcc7af816703f6143c47a41fb8b062fdc7af80b70e8a139c28a857702960d646a483271d920fc42348117024222ac1b081fb05e906a63178115005a19ac1238d7113ce286c4fb83cf1452288c4c68959123a3c9c3a48d3d11be220c4458c51155a256c0d4869316a1091e126802d0cd6045431786a51ae2286c4f382470dd627547ff85830a7a27da123c02d0cd635c44f381151436288c126862f0f1227dc12389d50a7a20f446f88dd175220241998a0509da15e4098836b1d8914f61e7898d123a19c439788f704b2350c46f88dd11c6222c3c588790a06391c2d9815f1cc5091e35282470a791bae352800f0fa2298c37589768fa323dc2b6856f06b2092473b87090675)) (q (ReplayFast.packedGroup 6 0x5862768547025e062c0c781610afd32a61c18da6994f0d94468888b194e0c4c1c18c4f1685329e465880711a6227c4e48ca71d8a0c9c22c813109a215fa653c9f1153627d264fc9d713f228cc7a98f6310b20c544d64c5f89a61282355c6ab0df52fde2a58a368d571aac0b38bf718be1ca25fbc6ab0a96320a302ca6511fa25b44e589d913ae273c30287488d571aac5328167193e1ca4188805517ed327e355816714e91aae53286ab193e2fde5fb89ca993f299462985bd155532764d782af10b92aae157897b19011aae2a986ab0aa60abc5554c5f98be32744eb8bad11a2222c6278e8113353276188805498bf27241d4831518bd299653289c89907320c4e489d7192b266c648cbad191b2da46274c8398be3024157885d1d2626ba640ca071e9a26b24bdcbad11a21f14269897a955729945558c811d262872640ca651d26281c66a89e898bf27e44fd899f175a317c76d4c7380aa272c4e48bf79e9a266a555ca1f183e27ac2de83cf18b929964fc871b9d2627ea37dc9d1144a3a4c51346ab9556273a24fc49f092e1bf21d4c05513910b4631d89ba82cf008c168817309ce0ea42c1871b0a2e2fdc28a8167001e1aac7fe41738046196c0b9866900451b8665f8c8082e70b4401181730eb61d6414d86670d821b8436686fb14ca161c2c4833f18e5320600e84f5177215fa639cf27070638147b8883d162e31b400a88b10e1632f4157886f10fa21ac17c8cde82e7008c32d817298cf040465e4c6193d6271436989ae98a7273c50f89f1134a2e761b5885882e7008c3348b9d13a2289c77287ff02e52e760118b9d0cce008c740862f18a6296a62ecef109f9314e2de8055139226c44e38b4713360f3c369870311b12e760118667173a296a552c1d51549022e04584ed0aee1c341e585e10a7e36cc0204c2993ae27e4604ca3316e726b439bcf5310b118a631489ac8de701fc0418081107910fe1e789ea8687005421f42d185a22894011865b0cd2274475a8ee485a30b4401186c10cd23ed41a1802313ae0b44360866900a90d0e16880230d8219a432d834314b619a432d86670c5e015447e896d136224e44e38b4705f60d4c39b84e70aa237cc379800f0a32031c5b94c01936e0bec1578cde92d706e402143438686008c16886c10cd2199c4b58b9d80aa2aaa584c3fd15912aae4e589c9154733544e3496b8046196c16886c10cd2199c31786870a96015447e896d1272271c5a387379cda266a35ecf1311a11a1e27687370a710d0e011865b0cd2199c4f083431a6e30521a1c9bb139e008c60488d70efa37f474089a485a3008c334865b0cce3c9c16889d1137a285c51089e31f962892168c343004619a47b18343004619a47da80230cd20d0c4b5862f0046199c32d866906860b4452d8f270d7a1a1c3478be71396290e6b18b988d7b351c1f986bd12d701544e946bd8d1e2a8c68242d18046196c333862f05a2285c51089f313c6289434783cf1852290c4ad42d180460d0c3348f630046196c1a186671f3e2aac793862f024a2344465888319c22b9c5ce8a8b05a21af47fc874a8d7b25ac4e9898916123cdc35e496b879e1a3c600896a97c30abc1a08cde955727e44e489f513e227ec3478be68e6f14dc1e58c468687008c3af87590d9a1b3c370800f0686139c39b85810b0a2aaa54cc9d1142e2884512868f15362a64069434380461d7c36786cd070e1d6432d86670c5e0d0c1c18f711c0a02e46d3801510fa21bc45388b107fa0f3c5f04c4989ce160c52946b98d72161c39f4c478aee32342bf481f81ae207a47cc8f9140930e635d81e50c1d2ffe4de89bf0b8a26d45ff89b6977312dc23b4ba394d61d143078ac184ee0d72559cc2b18d92a961c88393050205e45594a6382062c5a499c5c5064d247e25d8c9492372a943ac4185830a063c096462993f230745034023804618a23c5c75d06051d4e1bf807f005b13d45d14023805a1974011862f0ea6167c2d0859b0e22230445c8a7d174a1e2a47ac6cf1fe91e2e3678da7002a02e400b80191cca21f23bfcbfd11711d4e01180b1004600b431783870cba1c444608a7d0d820e0c1c08752892312442bf47538d9a369c00a80b9002e00644538db110f91cde5fb8f5f03163da2375c8f70d6e2f7235ec5bd0e6a234444189331196201c44583cf155a1fcc27e85030d361c0c26b831f063a056c0d5878a805b00b4314c0230a7a02c42dac6cf19a514f61c18381071f1b341b040cd85720dec1c58cb4805b008c1c388f51e4e18bc375802d0e2222ec46088b911862bb45a58a7d174a21e40488737083619ac0668a17137627c44ff80ad09a639ac560852108020e3a21fc017003221ba1c7c9f11c9e25344888efb1d1e16cc2d8817b090a0e3a066cf27019a16842cf82ff0e22230c43c809111722e944608a7d11762d1421f8bb90a7a25444f980b912763144269827f0d7a148229ec2ff17721c444618879012222e45d288bb15da2d1429e8c5109a6328456085b30b62057c263884b12761daa29ec5e3136a16cc2d8893b1d62067c242891a887f28044f68909128a26dc62880ad087e14f2066c711118621e404888b9174a230453e88bb16962bb45a28f27143228844aa891913ea26fc50180cd03b6393c269872f0c523ac40568ac11bf20acc1e48ccf0b691cde3178023005a) (q (ReplayFast.packedGroup 6 0x20fe2af810513aa20fc1a641558036055256ac01b15a92eae2ce8f92956f064c55b456b8c6615aa5c9c2bd1881060675d8180809b0bf40264405807a10120aacd2b02a92cd62018baa95ab0af46334ab7810a3942548c635156d2a1615f8a90815b171405645138b92144a2aec7070ab9111e38384468f2f0abc7ef47578bae30f2049c209012514c62eb8c3889f717443cb43298eae370205fc531017d09ee1d78328809709ec0254349855e31ca0e8c36903362cd2077c6a91d05025e0cd85b2804304140b381d100421b04352834911fa25b44e889d51392272c7a889d9179e0bfc45d88b911862d145768b4b15ce2e9443c8e6b0a42393c20183a3012e0ac4159874d06de24fa04bc93912da23f4338872f01de273c2e9809681df3494686800901de2b4a1a4c10503a2008436086a502ce157c1a684fb0ce21cbc157834105fe1c5445d88b9168a2bb45a58ae718562b5416a8349039a033c7418d43144e25844ca8c1f1a4a287a27dcddb13f50d3648e8959144627dc5028a3109a60abc1a0836b1a86237c46e88e317521f1440488791cd6171c2e4895f1c9e02a47348e1c80430744082802113aa2f3c45c8ae70e9227643668a870d9e32e2010c1d1069a2e4c157834105fe1c5445d88b916962b9c61582d51a860734082871511762d2c56a8aed168a0abc0b38c6b140225e44a28a03141217143ae88230d9a134427d8d0113fe1abc5b986110baa175c5438a85004134063188d0d03aa31445a84c6b855e34747dd85bb1e4e1d745b94b93820a288c5028a2909a60abc2e2882311ba20fc6a18a30907f041429ec53d150d0d360e8810502ce27dc4f98f57179e0abc45d88b910462b9c1a689fb06d63f521a6c9ed179e22ec5a58c2b039a1344157834105fe0b544a089050eba1b341a68107107e27c43578c6b0c2217542eb8a8711622a163678ac5002920fe26f8bcf11762d2c61588c50efa2d141a082af05fe2ae468681d5041e1e843f88a8501b10d364cf88eb06ca2a1a0e8c105107e2484082883f03a2041c1a64921820a337c3388167055e0d0468082ff0e2a3a9445d8a25124225744c88a07168a2bb45a584d318560b546fb81cd019e34945c98a1c9a4b18c46fc8d0d1cc61be2680c2af02ce288c5028a2f09a62eb452c88d1078223e42dd85bd0f4e286a66fc9f719b730844fc483f93aa30844eb434d907e0d32639cf41175920fe157883f05fe3a945128a071f7228aa41fc2af144628145178a2909a634945d6434d93ee27e44f9890512ea27b44fa82ff179e20fc1a282af11761a5434b8b13169622b41a682d509be251a0e8c1d118e6337a0e8c9f713f224144ba894113da267c4fa8f5705fe308c41f834511d6068415788bb118a1a5434b836716262d2c411877d069a336c26e83990ed63a640e84c73855e31ca66fc9ab184226b2639c85d068225bc5174c619ff221644ce4a539db6267237ac5d30d521824680860a82530dac6a181291d891b8679388228af7151c29c86f50a6d09466308a1e820b337c12881670ec204144158d3d0e7a346470b8c72820b09443b081670e46125408284ed0e7a34f452944958ec2255c3578b730e7e175447b827704ea221424a86fc820b337c128876102ce1c9417c8e171a3215ec2c3858911ee23ec3a0833f04ea12c436f86e1010a0a6c14c810505ee0ab402a89c913962bbc4cd4d3d8b0e162447b88fb0e82349e13a84cf8dfa12c4267457b8ec21cfc3a188fb0d6a05a42bd84b70775337e128875b0eb20a6c0b384490d821b3439282f91c2e38141c18f711b4e2d0c00a8c6d017200c445884d301aa229c1a085c505aa327619387fa96e71ae43578a6885d31ef409e425185d209443af8c9c84a3059c17482f904a21c8c2a581610d56327c4eb8b7313f1327e3558c5b1392267c1a28c7c82c31d6436686cf02c1327664f82e904a23a0418886fb8d5601d462d89c88d571bec4fd42e984a2059c394854b0d560ba437d8c5b16e6275a62dc6fb175a23444458e93189e266a37dca33193a2762355c25102ce1ca42a589f91392267c1a281a105fa0ba44fd836b0fa10ba60b38f6c841f137c62d41e383c6174c35186090c162e0c107425184a227e4503895d1242275c35585e5055e0ba46f28a3285d309443af86cd1235094612889f314ae232c37d8a0109a6274435581670ebe1c9419382f90b76337a128c2e91a4e34a4355816704a134a65d688d117522fe2128ca65175a232c57382510b761d2460f832684a30944499ce93141109465d688cb15ce234444584d30ef20f0430486a30e9224cc51641e38ba61a8c304860b1706079c0f182509a4f0ba40b38c110ebe3892692c5c51e8134065c1823f9fce08fc34542e98d560ba4679c9c913963d341cd899a85d30ba4355816700aa2aac2a98a36850723444658ae70e92307c1418a2c9557339c6798aab0ba61a8c37f860907822962679cbad1556232c2e28ae7089628b2673c9fb133e33961b58edb09161d3266fc01114b207347424a5994b22eb2464c31511910ba60b38c110ebe1b3c36685530eb20ba465cc38318d90ba63af87590d9a1b3c7b88e0507062d0c00a82af05d132d61f984bf089932c650089bd134e278c26980138602004a653c1cd1f151aae355875f0d9a246c355875f0eb21b3436781670e4a1b047938ca70249) (ReplayFast.packedGroup 6 0x125414b8a24919b019458b82b91199236e1e18cce91933cb4129405b869a232402d88d10e1e00845d686b911b5232602d885d11be23443a48861975a28ca42ec49506991f2e18887ca8f4f34f45ec462985720bba292c3c10861016e430805b06fa0d3429287a7069a18a41be47a786a6222c42e873511962b9c3a489c50c760e6c4f5452590c20df41a6870f00421494314c4d31266125444586288a4b222c3bc885d07822324448835319c22ea4269873511962b9c3a489eb145a0ff42e285250f4e187a430c05b06fa0d3438780210d7223a443088db8d9e1d7c366898f0b42246a430c88b09a6313c3bc83c110c218bc608875f0d9a1c9449085bb0e0e1c242ea85d70f8a255c01848618d9e1d7c366882f1685016e1be88db09a60d3402d8861126712545d4893290c3222c3bc83c110c2224632d828290c333841cd889080b70df4269888b1656236c430834d10ba12545d4888b1322016c4d68b271386196c07680eb0a420e741e08403124e0a0c7b048db869a236c4b2c65b0ebe385a4abc14d19b1248630686091c9622fc3598f95057e051419e48db8e1e00841a6886111160df459586b90f6a236c4d686cf14f21b34074898f06f6052c20248db99c2222c62787791d1e25944cc83c10cb61b3c5e882830d9a26a45a185c5015a05dc46d486191d20d341be8861092a2ea4269892112670e6c2ac49218cc633844458779078223241418891975a232c573874913d636c4516486186fa23a41a6870f00421254445885d0cc62ea4445805b164e03a41e082830cde07c47b0485d989e0a5c4d7482f8b420dfc3ac437d869a1c3c1be80208eb7224452646b98eb6255c35c8d4886fb0df44fd8495052e27e23d3c1f101d219ba1bec6cf0ebe1b341be86050b421d62375c1db1106222c737466f8572326a336c66f0e7d17262a9866d146d16d623980c086fb0df4430434d8e1e00841a6852b8ec21bac5ec440585720bc44cb82f6869b0d3450e89f9144a281c6408cd506260da44f4434d869a0a5c20244af8bbe14aa202ca1f13f62eb4468888b1e4a313c1e789af13d60e9e18983698aa63b8a1a6c70f00421b3c366834d0b422a3400a80b90c0a005c6d3886f0062335442e871b10cd0d363af86cf0eb20dfc4c7875f0d9e1d643608f9506fe3c9c00a86050032369c018886f114e134c3478b7a8507174c3d340a18b92171c2de86ff068a1cd446888d511162ea443c8779165632841998e911cd616c40508d971c4d02a61878dfa804302a44ea80210abe16d41a641e3980a26ba0dacc05134902a6010855f06d21bfc38081e312a227cc48a8a0113a20a0c1a08921144e3fbc6a1894f11be23745d488091cd6148418f831d074e39a405481b51c390a0e0f18a0113e6289448a86ff175a234472e840511162ea429084a7105d078e2e285bd0506273c4e9865b19e6078a141c9330b8a16f438086ff050612543b08d1914b50a0e4bd80550cd229642578a6503c60a0c551cbad1455299650e8e93143d29666298aab181125ee4e489ed13f60154673836b095e2c244ed44058dfe2eb452c8e5d11a200ac4458ba9080a1482499c5a10b3e171436780150032005c36088a69243125443ec6c11e4d21765a1885d131d0da60108369140227cc26989d110fa1284513487d8b42167c36780b890cb32fc4324605802a006430244af8aa6013c33684af0b5e06440c38cca90cf005400c801710f9181600b88b0899b19b468f436980420da426689cb13ae27243b08495139e18144cd8de7154518164e48f4d13951336010860506d2133402a866910ce24843b08e169243281c62f8a3290cf22ac604483f8ec23462266c02106d2167c2d084cd092a2c6a266c02106d2181415784cd0e36248441f886713fe27741a08c0090cf18142cf85a1055e0d04499894d03f6278448889811376253c42f886310ce0ff431d82fb15da2d2c5df8a7d0efa0b4c426842d0c362d3c613828b042210cc3ca493397ae33544d988ed100229f45cd4921940e27a42698d2c899b16842cf8b1b0ebe0abc1a089331242155c6088669166213340fd89a510be2d2c60244cd91ea13343fd8ba5066524ce3678da692430abc3af8b3108360d0426988e9099a26ec4d28c9d1dc1133626988f50ff6200c5d28af910f214840488403124237e426649218e7e20ac346888117fd23d61a082af180a23b44cc48e98ebe3462302c36913f2181445544958ec2196c24a872291571d8468c80548c0b181432d8495182118164f689f10c0a1c6c4ed83fd0c6620fc4da88ed17fa1fea41fc76111d11c6e3338553182118163b0899f034234644da88ed1d12200a1b4c72f06d21c6c6948cf30c091c6e2cf85a10d9e31b21b4c3690e3623d449943698d820abc3978369050622ac47a872f14c90da62cf85a10ebe0da432d82af107e385c4bd48f589a60d2241fc65b1c2e344c4cf47cd89ba100442a43698ebe0abc09288d11196235c3ff8ce10f8a1df41b484d3140627fc347897b11da1fcc5ff8d7d13b90da63af834513da27c44768bff06d235f42b58c1286d3267c1888dbd06ca23d20efcc270f1a29743e680cf05aa0b6417d81de82e70da47624021820a288c41f85c5145216f44ea8173004230e43978920987b035c27f483f820a28144fb84d313aa0d24082883f145d30e651786f51435)))) (q (q (ReplayFast.packedGroup 6 0x7a403583e88b2f080c188898b1afd14ae25b83b51b9d0d360a5837f0b420214043834d09e615e41dd847f164d0bae01682ab8d8e016a016c05b005a0bac2ed85dd0bb20aac0a5819309290aae295805b05d61c2401685970b320aac306801506ee3922306c5dd0bb622c433688ae8b2f12f42d74495810a01fc16082c288d32ec43a442eb805a016c25e82eb0d962cec00b42eb80b61afc02d802d156e193c25e856d05d6010c00a829509290bae32784bd003a16bc6e88dce8587232419e402d80b614ac01687070bba1764175814d07fe12442bf847f011211a41614491829a12441ff43bb9b760eec034c0691b7100b602d86c9005a016c32783790ad90b0e2cb825302ea0b0a301c245067512462488c248bfb13cc27a80428adb2a5c6e740c18cee1e3c3a5402d8a5600b402d82eb0d920302175c5db0bba174417588a9115e30bc43740c18a56016c06082bf0d96005c35f814b1e5a0cdc1b1806902ea0eea060c52b005a016c327856d008613cc30185fd076a1b2c06040438086011431646038aee15e40a58dcf076a01122fec52b08fe016c327862d0d96261c129814b1b760ce22dac019002e0ea22bdc9fb13d627144d78013143d15b601681610daa006400b80451b9d14be25d862c895f171433c449585822de2168cbd713c20b4450b4493803e392a246cca51962285a233c2790c12124c03642798c1a09e4304416182c2052c016857300fd058604280870b69016e02d808b0b361d7c1c381610e4511561bd875885b3035416c43ed90ce18145908b430da60d0a1d4c045008214fa1c2c5471b210cc67628aa506390aae07e831312f63902149c3851fe90a3e1538201045506f652b8a24824f289450e85bd0cdd04163348bf68117022c02d828f020a0a4c0de8f63024e04945d58d1b0d5506f633481bc85270a3c045805b0ec220fc39e8e4d1f6a314c3a4805511be27244e386eb1361041602d808b020a16742cc829305563d8c0938bab0752015464a42ab8b3a1664334831108ce1ca2149c7610d4a20ac3a088f70ada09c4362868b070a019458b86ec851f016c045865b092a06f47b1812707361bea093c08b1ec6016c4a581270a962e9a0decbf71905049e62d8c9f05fa267a073c5d70379032e149833a8117016c04585470cce1ca4295812709da0ae46318d8b051e039c22a80cb0816101c022857503920cd43018dbb0a6a15dc5788477091a396a073c2b90a8e13b42ea85d7122e039c2bd428f8572016c2a384ed0c5212bc2bd8fad01cf039c55542318dfa0a3c155408b8a56049c02d808b146627ec3c289af191a2182045c52f011614ac093805b0572318c11889f3133e26d44ed89f9060e068431d83530fa20d941f68331029a0404073840487db27e41a9894112ea24144f8873503b61af2198c5d50bae22c2118c1270462016c2dd8c91175a269c4ce899911a21edc31d8ce10baa175c30a875b07e61572118c2b900b6270c4f48331135a0bec02385d50bae17f445787b1029a04040738ae7195e1012045c12700b608c41f6852f0662022c4f9890512ea25044f8899f13b6178c5ea8e6c8117016c15c84af09da18a40458c910eb716742cc82b91686039c43d408b80b60ae42578c6309da18a40458dbb126e19b6648887a866327e44d68331143a270c4f48703002514be02d81270f090fb63b0866c824f016c093854716ed049e334852f07da049c51b8f9e8cdf18cc5564629857e3b5a297c7610f4d0fb602d8c630cd20c443948997024e335c29784ed0cde14fc074883f14b20fb44f989a7144a313c02f8a7887db016c631866906221ca44cb812719ae14bc276866f0a7e03a441f8a590c52237c46e87b516260fb43ad88a313e11d6e5d68a79135919be1888a890cdd18a602d8c630cd20c443948997024e335c297883f14b213b429f80e90c5227c44fa899f13b627e4319868f033a068417e83530eb61ecc08884271f2d18a63148c910f6f26744d48cc1134918a64d68a1d13d228ac3a58a790c660d943db87e70c51296618882b914ca2962093c05b092a049a2fec9ad0342323a118c4ed0ba622443518b830d8a08c42bf857d0bfa2faa303c6b30c11049e27682b90622318c54485d50bae255c0a681010b2603141bc8a8d0c0e16640934bc598c2271a5d5c54709da03f41898ba1174e110c29d4ba781fa0c4c56acad501c92dde1888d90965727644fd82af04a1119e29684671f1e0bd2593c25306712c7e1888d86963715fc5e3857895ef0c44395466f8b32167429680650cdd14be2a3852f0d120ee433781fd0105180e30181c505ed115622983b308a92aae2cc859d002e2eaa544c2b906ee2a22073c14d09da1e140808377018a0cdc0b880e6951b0b04080837706f201941794a6581fa2f1252cc54b1d0239041bb8baa8f0b0ae474080fd062639042cc8575197919b63c2866c946f016c4cbc2b918c60c4425785e112ae164c0a6810106f22c7c4bdc09b05e5255e020804305e524ce1ee860892433bc460d485d98aa1d223a9c82f11991ae624e85fa86fb134c5d3434d8b421d4a091c6b116ed016e387802100b6048c367875f0d9a20bc6d3412380b6282442e8297140d016e1a6870f00420df402d89210d7228941a9873511a2222c57b865b18221b3c3af87250d9a047409180b90b420dfc6c64921944e) (q (ReplayFast.packedGroup 6 0x10e438a416186f61b5c0b088cc84f329743b68c270f8208d41a3813d0641067626888228043067436781e501760d7c363802105721b3413c836086bf30845e7819d0a7a1b1c50383bb09a60d7a29ec19d0176336a1ddc0bb033a1b3c0f282b90d9a233413cc14b0776052c1bf8336833b079429e86cf03ca09e40ce8a870d9a32a213cca870d9a0e0c7b88e05002a229a0cec6c70d9a09e42e280bb03ca1b3c2cf84d30b422a1c1c18c6d033a2f3a2d0c37b150d167e54386cd0706181213cc0bb13e61884269875d004609e45e7459b84de094a1c7c82f071d16162018cc68b0300f401c8d811289132e4f383cf143510863c181e700d910362df885483cb02ec15581e487ff19242e88dce83cb1b3c2cf85a10d8e02e466980170da600544238813006a166c6d380bb0c0a233463682af129e2f3c17f8341117622e446188c503a225bc5768b4b174a21e43be82d51cd6331c06784030f3603c41b387ab04c207921c3cc2114490d7e45d88b9162606f455185c5175a0d7a13cc8b91176274415783270dc216ec5b942478c7a285a0f2c76b1b2e16c20cec327117102ee36080ba829f00740ce40e19a461c4a05dc0bb01c20f841eb83e508421e2c1c384e703ca1b1c5ba86cf0d9a15dc2bf8c470b0a053c35e819d158a1bcc72281fd05ed083e02788f083cb038421084e716ea0ffc2bb40e18efe1b3c210838701761e5c27382470b0a33f42c080e10d66079413c85d50de61b340cec7d110790386206824719fa09642c085850efe1b3c210878b01760e1c27386c70d9a20f407085411305038635e820d01c224744ac8a2913aa286c5178a0506a626ac5d6819d05fa068446588170022113c10787f081c32f3c45d8b1316fe0382226ca2f1dce26aa206c2470b0233f42c2877f08420e1c05d879709ce103435981e504f219bc2ea86f2881b02ec2a782470b0216143bf86cf08420e1c3cb878b09ce3964206883d07061d6436386ef0d0e1af2206c4cb08ae1134027840d0d791e9e0c5824d849a15fa3bfc3ff048d1af63bf86bc848f108412346bd8eb61af23cbc65100451af64ea8a1b144622044e044218b3e168421086cf002910862d0859f0f1602ec1c3842107820f943678cd3131e2f341a1863108a31b1c05c42058702081415d82f6884316842cf878b01760e1c3678cd30da6263c00b88a7008a1af421083430cba114c228854f097e2d0c6118e3f1185108600b86bd008a16fc34788b710d619ac229854f08422d0a147c30f009e0a3a047c08f12d11dfe6918f230f4e22ea343c04f1abd19be2a7866e848f091c05d44c58cca3572259c3811c2511be32585d104f1093625983b51635091e273824d048d083e2df820f064d119e24285b086bf0c9c4eb4257945616fc50e40bb8d8202ea123c4e7048e15e205ec5c70f9902ee12b8387017a119c51789e70efe1b1c23786870a8a26ac05d8cfd04b206844ea8345131a256448e8bad055e0bf446a88d71ede21e43be80d10b7237fc5a784c3098a2fea05dc6c709ce15dc2bc83cb0175095e1c380bd08de1b1c2338023140a28a45178a230b8a279c3bf84e706be21ec2c28cfd175a1e5c468813119c215fc2b58a1b0d6607946d8863b13820aa40f3861104fa2e7c044825690f70e1c05e846f08ce28bc3638a051452288c2e289e70efe139c2bc81310f2f2754157898d12b224745d68c731196235426e84df100e21e43cb8097047208ec61d8e7b148d11be1ff80bd070e1dfc273857902961b3c1c744678efe1d7462440bd817a160c237877f0d8e119c3438545184220765bf89ac90331b8c3ac446f817a160c3638c21144a281c4f48a2b0c6e2b8a233c0bd07ff33f41bd82b91e5a1b3c366814b119902f63bf86c709ce15dc2bc83cb017a02ee29f80bb03122a8205ec0bd09ce1dfc7f040bd870e1e2c27386c7004602f443d877f0aee11642bc89771ebe14540638ec902422c4440e8f271baa07c454c8c690c622ca205ec6c7070e008c273877f0af215dc0a280bd09ce13047d88c4b0d6607962eb81e50c1502f6273877f0aee1b3c2bc814b08de05141ff86c7070e008c40c86b31ebe145423386111d92048438480bd12d60bca40cc78b09ce1dfc2bb86cf0af2052c23783ff0d8e2062464c6310c6e278240cc6cd1032005c1a1898f111a0674453477f8b42167c1c3877f0d9e0d823bfc6c70b42167c2cd86cf0172369c3bf8866914729145e7487b89ce3d7c28a8fcd0ab6037c06d84670baa175c579886890e331a45408d068eff0ff431b877f179d207650b89e1139e18dc15782ff10e120663678b9b068618c405c40a9870202a23f3cdff13ad1f460a48b1a8f6f176c2ee807e8f4f2d2c58981251f3628723c2c2bf050d1da62e883df01ce1c3416080428eb728a450d868f145d1d4e0cf8392870f1b1c1c346fb85763c6a376c5bf1a690e1e3af83868dd70bec4cc46d38b3e168400c46bd802a006401f416d834605b40b78516841f0754107466f81b614621c3c6c10d9a0e1c6f9866e870f0e1c704466f86061b3c68c87530cde1d642d08b431a26263a337c365070638147b880b9002a2d0c4c78da718da2c8418388a7102600d44238c7b03420d142e28819102e207415787ff0f8a2c4c43c80d319e236ac26e87691d3119b677289d085db0bb4007460d8cc22b2a1f4ca9f1c96) (ReplayFast.packedGroup 6 0xd406484db119a21a455983411d8a208c16a80a30ec903260868361002e006400a80c91162011458b8da70eff2c1c3bf473d8c9a17443164227821a0bfc1b0403f821a0d8401f8c21131d00fe00b8019002a032445886d11b8604341b085e50eae00844bf803f00ca1d74481833f19f20bfc018873d1216162c13a82270e2a18bc329866b1b1e22e44628efd0172219c5d2877d018e354c6de8da710862d0a39ec6d11b86006400b8015019222c43ae8031021a0d8417f8903067e1d5c010897f102600d4697882b10d205242df8715117623145a58809104639543be82d505a60c7c2718dbd03aa3852064c6d11b8600844bf84d5021a0d843ab820d0032005c00a8035119a21a417f803106821c5445d88c51696208c3be8ab305aa098406480cf0e791d5e3688dc3021a0d8400c8017002a1d5c4c78bcf11762c4c466846a8eff2dfc5a147578da2370c466810d06ca1b446e18361162e006400b8065002a21a417a82f7061e00c41a082871ddd1cf63b280b88de70dac53688688da304341b08bcf11722b9c3a386d084db09b411346d1962e01947f58be50e99111e26a842481d7005c00c8015008a2c5c26d84d51b4e2c1c45840c98b76005c00c8015008a0194368862d029219342df886e81670abc26d813901d6032478a80b310050a4e1578b22821b005400b8019021a111c6d382930d82008436380311ac205244bf80b910ce17141f6c4db1a590a4e3ab8b430342005400b8019021a2c5c03282fd1b860a4c18883ed115e0a1c17b848b86ca2e3a223c5430de50fb603a886905720bdc1b2874d09163732086c7571686006400b8015116204343b08c91131d043600b8019002a22c43bf829306221d5c5a180d505fa1e0c6d383ed00b61cf400b8019002a22c44bf84d516420114433810d0686196c1f485ad088d0fb65908b43002e006400a88b101aa011458b806507fe2ad44378867021a1c0c1f64783802e006400a88b10eae3d345a1477f8eae2d0c17e8019002e005401080cd006225fc43488ef068222bc2248aef1b4d1d5e00c8017002a0c4c14986c70ebe1c6c05c87251be63934433865b1162369c66a886e8527006400b801512ae0ae414946f389ca245a342c6af14bd16d61f2804500fe020c040803f0cba16d435784530c221c1c2e8854d0a9e02e41b08b430d0a1bcc28d46859216079c59086390d091bce59787448b9713742e588228ddf19a439446e19616152c4ce86bd0042277c798888b11a22eb422489e88da714d40c88dce8d7b27ac27c899d178a00b42cb89de8d5b014422b42dd85c60b744048b4b06ca30ac1a082af039a0c7416a822f018e3eac2ee81ca808701ec20882030c9a17442978b9300860aec685875714c517a6030851688ff24ac389443f88be19da005cb1315da135439a873109fa09a40b18489184e016441488a50d5a002c165843f08fe208a005c00b014a17a2356caed09aa13f41e1843f95da13f42448e8f087e297234ece3f11c50236046885e8d13068463a46878e9a2b1c6634603983e00841c7c603071e27b2337cd9d146518865058a130d1e283a302c9e9079e2872301c38f1b09173667589a087ff1b241ff405f80be044a2e0cf2d14ce0cda2d7cd490b5e0cda2dcc2bf0c050b662a184e51e122a9a05ac4e50a32380c05a801d154e3fcc29d41e5943e07945e08a3083cb106c0b389fb143e222c16c81db138a13f44fd8c1f09aa28540f2854b135e035473a42d99116287c4fd841b02ce16e43ff8883155a2f7c31989c5144e13f43818c1f09aa285417581e513b2152c4d78ce905b20be41a58c4d146516e637f84fc81cb03f407245b58d5e35322d7c2c10f0916a637784568b43073416d43fb8ffe222c4fd8c05055e27640168f3114290fde1fb83fb1491167e505859789aa2b5a221c443129514f65a588231e3a0b6c159849194ba0d44613447f8b82172c34e443f9e3a0ac434e85cd104510e62ec840d8cae165a1ddc191072d0ea62068a2c872f16a401085ae871f135426989fc86bf0a841b38396869b13a427588a88557135450a41e586223dcc02d418392061b8c3a2416793f610fc50f4161899627da0a4c019002a005c45340bb878218bc3084021804202ec15541419c8a37c42048caa80431b040b0802103ca247c1af8a2902c2008427686cf03ca0d8421c810315c214e43638a2302ce20640a08a1b0922101c21b8b1b1c8a18440a4896b0305050605d834d06be27dc517816113aa2c9446a887911a6227c1a28177131a256401084ed03ca330458a8a9b13ce08e422c83a90aee15fc4d5847f0282068403685b908fa1294356434d8d821b341af81e500421b3c1b08439150d058636681e50d9e0d7c1c7816106be008427686cf03ca02ec1a68360871f1d741c7435f8d9a1b041af43a981f632ea1afc1e50d9e008427683bb075210e43ac86c702ce1b8c0818ae10a720d7c2488407086e2c6c7228611029225ac17b435f8042079436784ed0776040c57083f308721b1c1af83a91e4e14f42038b1b1c8a0524178804505f2375c38a8d2311762b9458981bc8a7b3c9c1c388c915c912463448b850c1110e6276818f0316093457043bb802a16d21d4c02109da1b3c0f280bb09220ea41af85b5069b052c1a6801f16350ea61bf8f9500320ea21afc1e5150d00863608020868f))) (q (ReplayFast.packedGroup 6 0x23ec0b587610e4a0b7c70b822103de1c8c0b7890b0d6a155c36385a705560b3c24884090d9606d4315862704aa03fc0ca42cf8aae0d9417186e50ea2237c4718ba910f217341d4852085570abc4ec4141829e1a9435b804b11f605ac3b0872505be385c17c872302de242c47b82210d6a0b3c3638557071e07bc2d38a5b05561244204843d086e1b2c0da86270c5609540ca814101ff072c020c0ff0081124637281b51956065473982e70c590aae1b282e30dca0aac1d4c3f3195639cc31642ab85560ea450442ab85563712167c6b7121623dc11086a50d1a1d8422482ce85bf0ae419b837903690b3e2a3842518a609461288445059e0b7a222c9b113322e744da44258dc2276a167c6ff0b7e0b3c4fa42df8c82076c2fb888711122be45818031139a20b44e442cf859e26fc4cc85bf12410b3e0ed8425134626a44ce85bf0c8229ca128c25113f50aae564883684eb0aac4fd42318ea21e3c257414f829e1d8439f874102ea1c94391823100da09d437e84cf0a9a10f41678021011618b416f870d190a17f20a7c7610e7e1d040ba87070e4608c40368d4904ea12c4267854d1c1a0b3c010808b0d7e06d436587b7188a053a118c76102ea01ac2c584970462143c1ae42218ec2196c35784450e4a1cfc3a0817504ea01b424d8497110a088411844458d5e196c3b086fd0e461cfc3a0849f02ea133c036844504ee2212091c65d024511064df868f137510ee1ef860e876f00bc483849105b5006600c899e87431a746a1434d8dae1b64194c6e700290b765fa8564859f1cfc71c87408583174457f424d914a1a820f0c3f300f5067625e8396831f174c3518e3083170b0403f40d38ca61afc10180d3059e063c17c831103160bdc0ce8d9f01fe36ba0cec2cf05ee03a4518862d07e606d40818189032228247b284d109b609320c5c0d3059e063c1888a31061e0be450f86bf145a16fc101865306ca0b941d0862d0a5e1b2c2b68cdd0652062c4ec82af0682067416e834d076e30ac16a81e3039a031c4fd8fab018a072c12a81e100a6110421d8e02876f0fcc51685bf132a258449288010ff6227c403831f063a08ec11a8239076e09361268a14876f0a342708561095621cc2438676869b0d0415783650f8a1e7c40587fb063a30ac16a822f039a031c0e58faa85bb0d0415784d10f8a1e7c40587fb063a30ac0f1822f039a27ec0e5834c833b0abc17c819d05b90e861b280d3059e063c1888a31061e26bc17c8a1f0d7e28b42df87070bba0e8436483b7002a0ddc4ec834111d50ede7d583790316064c06389d916360abc1a08a1505aa1fec19384db09aa28244fd854114950e8638380d3059e063c1888a3105f2287c4f5863d0e2e22ec0da837905ba27620c7cd7f0712063c6d740d38ca6080c2ed862d082210244f581b5075a0edc365801f0d7e287c1d086530406176c0da8a1f0c5a102438c837913b227ac35f883f1a320c443948a330cde1bc40698bef11a2014c2a881e48e33194c10185db0c5a104420489eb036a0eb41db86cb003e1afc23f89af09260e86518863d074111fe1878dd28743282451685bf05fe11fc38b8a33117622e45a5871913b20abc19383410c06136c16a8a15018e0e8238cc2b919ba0bdc0c482c28bcf007c2ee85e6892720fc0d08d1114651056297862d0bce105424946f38d861b1400a42d7920e0b5c01782db05660d447a2453d85f6076c31a85bd168a2d2c3b385f9120e0b5c24483c90e0614f2369c5c719a11b4638385e3896e1a2a2e3c4f109de01fa2dac3771efd167e6a487610b162f62266c7610999163e52783888a1f0bac41f858e89eb167c4d244f381aa06845e48502898b2b5c4d1446b8b4a005206ec0dd00fd1146127850e8707171c6f4426d89d613a403f870707ca13120f0c1e104da3f921b0c71d145d0d0e29d86d30a6d0a1e2e8864b04d712f46e7408389ea13cc03f408183262eba03fc07f0106020400a42278a3a146c272855a836b1b2c3648014834b26844db89dd13da004c4ff411b8236014a0b1c4d516f500260ea8009005e0b4c0b1894682932034465412f809e395c07e8c7f030e0692021c043040601ec54b818f05e61044722410d8ce6158a075c4d51af102e618889be80cb0e0c00a40458c061e7c3fd803186820b4c01888f50bc500d64dc88ed141500c60da89f080330f3c4ce40178bce0edc31640158da2370c2288019002a005c032803506ca2c5c01886f31b8500fe23384fc806b04341b0803516420c2431c8031181a370a018cb17004225fc0868361006a2c8431c8019002e00541138717117600c426d8da709aa22c4022877e8063006400b8015007e21bc2de8031104500fe00b8019002a00fc458802112fe135401a8b21021a0d8431c8d51078202e44578711117600c445681490d52174c064860f08ea01ac0f440c98d52174c135403f807e263c05cc8cd021a0d845e788bb1626006400b801508d500fe01a8b21021a0d8431c83090e3222e45d28019002e00542da8867050e00844bf8613162e019446682f710d232f401f87551aa6369c030812e807f00d4590810d06c218e41848719117206040a485c5062e03ac1934035802e006400a804500ca00fc1a1873d01721d5c11386d11b86006400b8015006204341b08715118a1df445d8b4b04c22024010897f041a) (q (ReplayFast.packedGroup 6 0x22c022864f0c5e08840b38079139e27444e580b38b7a35e203cc0250116011432786690442053c04580ff008a193c334822100f2282c4dc8293141901e60b387611be6022c022864f0cd218bc1108231032a245450b8951137a269c772804703b60c044008b0306820abc3ed870501663b4403c85c304ba0a843e7419584420114334864f0116059c118862f032a22aa0d2c2af0f9106561fe86c11e4e35da0bec3fd1aea303a012c17d032a009422484f901160114333864f0cd218bc11081ef091a06920bec0250ec208440ca80250892022c022864f0cd208840f7817d046107be022864f044221f20bec62f03de0ff442a817d055e273a0f7ca17137a274417d8be0832b009404580450cce193c3348221032a07bc3b0821188aa0c4c15c837b05e206441c54195808a199c11089e10c9e278c2de80ff13be25c433489b3120224f4045862f133a0c1c0ed8f3101aa236442d8b0305ad059e022864f0cce022c334822103dd0096022866702ce1af408380450cce03fc0b389df13d6193c4f1822113c216f44b886691366240449e808b0c5e1d840f783191c9a076c4ee88d9166a253c1e483d1004a131c2d8887710ea222c5d48e8f12cd009617d884b109e1dac3c382a3004a086c3eb8aed16963a3c667416789f203fc110876102ce39340ca876102ce393404580ff008a193c3348251042226e400989a284a326f400989a684230114334876102ce39341e7821109e62662108c3cf03b63ac44438af91059059e27c808b008a199c32786690c5e08841088a1f138a289c0b381db0b7a2362108c0450c9e13e404580ff0cd218bc1108211122225344c089bb142e27fc60a83fd10be218c5848b35129e0df45768b4b177e0db41b780cf1d5a10b446d8a4684230f3c27e81f3990e21420becc0f10c629f45df885f168a0ff41e785bd04a22d942188aad042205f2045c0ff01161d841c78e4d03e61124651827483e7267c26a89a28117022c2a184d10ec20884022864f0cce37cc05a808f0e4e034616c82e112061c345f18e0681171d846f9808f0dfe03fc02286670c9e19a4317822104aa24244ff89fd12f225144ee89b71402272c4d082fb008e076c47681a11002200c53b87db168217e4768807902260f340f982a301a2022a12ac4db09ba137c50589df137224344d1897d139a283417d88ed008e068440088030fb62efc5a081111da210cc076892684a316f4696423193fe272c4db8293140107be4f089c713660a4c4f1414f93e227244da829313e503fe022864f0ec20c0c02d408f8ec2167c481408b97a61e32022c2210ec203fc5ec8743067e20fc392872305f2023c0458553008a1d1c02a89c9168e266c06a82db190e1fea022c83f0ec203fc392814f0e46022c2a98547011e0be45ec86a50d1a088402280210d8e3c9c1288f2703de272411889d083df0abc018880315f207bc4cc89b91e6226d20f7c2af1102076c50689a7088e27ca022ca1f145a27642df80448117023c3b087230e4a20fc07f8bd901160c4c2ab822108922caa045c08f0ec21c8c41f814f01fe1d0c19f8bd90d4a1a341108747011607bc2a5825518a6111432082cf13ea1bb44e442cf879e0cac4448b030efa36f447a899a84ab2f144ed41ef8ec21c941898761011e155c391408b811e1d84391814f11f603fc3a1816917b21ad43528e17011505f615789b081171d1c2ab817d03de022c276857d0af212d423b859d0bb614aa0bec36b02cb27242cb899a811f1d84391872505f220fc0a780ff0e860cfc5ec86a50d1a0884181854d0aa205f40478fa106d626c40b28d6a83df0dac4e6417d907e1d8407f814f0e4615342a183030d4a1a34110817d141627fc50f89e109b61b1c79382d112c505f618181ef02fa26e44e289b3136e136c36382d11af226f20bec30317b2076c0be89d9139627344e382550bee21fc5d28d530d8e27420f7cf270b7e1b1c516417d910234d44f586c713c5023e047874c82cb1ffc0ed8a6f04aa3ca2047c2f911be237447288090efa05940be808f03de09564d88641138d07be52986411db626620bece5f139d023e3ec808f0ffe220c7948b4703aa07740ed832b055e0c7c5298035126a0f341e28872828326fc4d98db1136d0316062807e81ff1d8439283110ec21c94110814f01fe0504224817d0e361adc48587470c061a9479382f911f605ac47b804b0d1a2d7c0f78251008a08c44e44251808a273a118c045136227344cd876715ea3cc2022c2af008907be7938915130a25445068a2113a219b471087fa82fb1d840a084490e461c940a786b71216173a0a0c0ff029e1a941108f270ec21c8c39282f90d6e242c47d816b11ee012c3468e170282151c0ca838f03de05f44db89991e9a26d20f7c9f3134e3d34500417d8ece18d443f888711122abc5d2880d0f3e21e43ef8a9105620acc0b285cd011e1484291893f00c605f42b289a282830504268870304ea06540f7844504a2278c44089c683df0ae419b833b0eee072479a41418af6050415c833706760d94117819503de27cc11889f483df1af45548ad7134d065627a89f08283296c02a89d1138e2aa44e440ff8ec21c8c0a788fb02d61adc48582210096385c16f81410e0603fc2a384490af6296c2128445055e2724009899a81ff050438182ad029e1a9435b88f70096) (ReplayFast.packedGroup 6 0xabc128858f0a1d0946082825105fa13ba2c7c72f0042188439a88d109b61f143638f2684a319a408284ef11de094427a457b855e136c7938c728adb1d7c02a45358d8e0152281c50306a615b2281c3130a061d7c74685348adb1cbc234866e8a07285c7938a190d2a1a5c4c0894d0e5e152c2a885530a1e13d402d84f309a60ff431081fb0a060df442f8863014a2bb44108a7d0ef20d640d8861e8a6b1d7c29a862f0e5a0b4229ac53509ea285c793856d0a96154c2878ca509e515b63af87268a6b319450b8f270aa21cbc75783a906d21d7c317866909e619bc52189ff00aa14be19581648a5701540b2426b861e14aa07bc52f0a7614dc07d80f704d514be3838a3d0b8d14ae07e858f0712104409f450f94061a3c4ff4503871e31743e483cf0fd607ea27ac9f50d1e27c2279c9e50d1e2782278c4f105f6270a278c2fb088113be4d4868f1349125e24b81890035125e7f88189003902662d885b3090e0262053c0a7180d10d64c582ee80930f3c31e86ff0d0230640ed81dd03aa39843c08c27090e140c21a80d500910b5e188804282cb13c44cd82d702ca193c53a42d785ae154c27942d782ca271c279854b139613bc4e782d7092e1d7c4658c8713b113be27789c9079e1de444588d1092d13ce4cd84f1804a275c2778c91139113be01284ef1336344c4eb4497804a125a277c16509d70c4c63243d1837207a20b2c3d109de0e6c275805b02ca27321e2c54b078913be4e384eb1392016c4e6802513ae0f4432d89d1175a02fc46880d51752266c6a983131742272a275c02513ae13bc2a884ea89df00944eb83d10cb61ca418984eb9a26266a26ec7b511e5133e08082d8894b1d2446f8ba919c2149c5d98d9887a3129447484a507a21d7c6f984a5004227341e88d61138e26c44e8899b060e068402384ab139613942a185b310ee1ed4088811301d2031c16c851889571dd46a944a5894a272c4e889d907a2273c2de84ab0a9a271c3198a4286ab23441aa88df18623762255c4dd13a200944eb89cf0c6a17ac26784ab139913a65848d5902f9133e4e883d113b200944eb84e7139e18d41068b4706a60bec6b587ff176a324c16d44a5804a27441e884a5139a150c26784dd84aa26c2267c9d7139e18d42f584ab841a275c4e7896d12722d1c1a98bad11660bec16788d111961a6438182b305621ffc5da880d06b20b6a252c9cf004a275c4ec84a5185e274a252c3d10a861b143798aab02062a9a24fc6670e490f4601289cf13ae016c4e683d11759125e5d689d6806707540198f1c87ab0f5441384c687a3272426a88d111962354445880d10f23e0c27e83cf07a215942b180a302b6025c2d8813b094a2112005caed00163e0a24ac0e91bb912461878549025d00ce37f8703006512362ed85dd1fd101fe020807f0189107620e84fc82fb16f40be405f80be13fa1acc02706b10f1614983c4876305441d8443f8b8a10fa23bc2bb14c911260a38494888f0ae42da42bd9be204fa0a8c4e9057904fe15d815080ff04fc03f4147828e01fa080c10100fd036e06d807e829b053403f40c3818601fa15ec4eb00fd02de05b807e82a30af403f409f813e01fa00ec01d02a1006e00d8150888b013c51f43e98a861f2a1d8c3e90762392a221c1a11359050e0a1807e887b134c3e38714885b062c5ca442589a610366a7871483170afc0c544098e8a184419f85a0879b1c2417981c519790f1607e831312962b521e1c0fd05b10ea62a8872887173d1c16d43598aca158c0ad839f14a90cae27280fd06260ae451d81a308862e82171c2e306b21bdc485873e85c71d0c2c6892c83470bc4096812b030a037c0d142df8626243a16bc6491c2d03de07b8d9e859f2dc41694293862603f4149870b177a171a149c3130a96395c51d82cf0b260a4a167c54b1476395c0c98a968527374429a8d0a84bb1534771425586221bba128c5431ae508862a18105016907b632b831103d904963378a4c805b049402d8021005a1b2c0da83150cae0084101816701f211fc2c78b530f4d049602d812509da195c18883850df6014c0f6cf1717de09cc0f64125804a0884010802d18a630a409288cb15ce112c2df868f04a2324467389c884a3267c4cd89a1055e2e32110c021005a1aaa10dc3111ee508460b88ac083df0dfc00a41b79a82242c35d8bdc832b196c60840e58022171c385831301ca29944a540e58a961394278831301c902fe0db8bac802302fc27285c709da13bc26887070021023e5d680d5036d00460128011133e344c4fc4011804a004456b89ac811726bc4308b691835006664889a28023023c0d384c5023200647988e8f09fa30f45c88bad0cb6022c54f89310786232c46a814f039a1db4406887900221f042b285b3033604ea00ccc1b09fa00644d24013935a27e400989e882cf1c2c383840c829f0bf437540139386004c50e40bf8b8e02fc3668f7081a326b460d89f8817f13c42778f870b4a168c05f8ad880f301e44fa408f8d7a276a045c5d7102101e64d48f31141d011622f8d3e804b023c3b080791c9a009404580450cce193c3348221029e150c272872701a202d207fc9cf134a287c1a08c7c816701544d8408f8ec201e47268449004a023c4fd8ca3133d01e6012808b008a199c327862f044201e404789f113b627cc05989ec80f3))))) (q (q (q (ReplayFast.packedGroup 6 0x287c0858a27032e199c1aa80510cce009451983530a9a1c8c17d863503b616a41e08bb507d5065e0858a1f138a11044fd8a270c6a26544928961024b076c17d8353175a22cc16788d10d360acc15887ff07162ed2085c9c5143e076c02f841b124a184c17d802514660d4c08589fb059e2eb47da870305660ac446888cb05d6022c5d4880d142a0a4c1d38a088217009451989c500be195450f81db0a9a248c04a86bf145a19bc09285bf11a2220c2fd83c101db362c2d4407d83161c3202fc9c513d6065c4d7804707860c0403e89fb0c0603540d0805e80fb065c4d789eb078628242188025146601f4007810a80fb00940cb89af13d60f0c50480ed00fa1a34085ca33138a0c04023899512c206841a98a4d11a2235446b87b510f21df47508dcd118e0a1402a81a281db10c40128a33145a27140cb89af060227ac02383c31412265449289610fae1f743ed8b13168221e440d81a106a6293425883571d42373446386950d2e03b4142861880fb10c432d8025146628b44e28197135e0c044f58047078628244ca892512c2042c46b889510760ec451385d105ca105471583c107be07c40dc81cd085e07a410a825919f60ffc1ab8177149a0a8403e43b1945a12ac504410b804a28cc4e28197135e0c044f58047078628244ca89610f762c0c3be81a106a60ec46e688c7050a042c513863b00aa0fe40d1410b860206846e68353118e0a1402385d105ca042c1e08213085e2ac40d143b190622abc58184310cb6009451989c5032e26bc18083c3096e174417284151c5606e40e683b115621da40b244b7945a27144f583c31412289c255c63b1b6110c621884408217192420a860b03e2042a218c4ab138a27ac0cb89af008e0f0c50484dd107212dc44883c1086218ec12344dd900612ac2e989c5032e26bc18086a3031e22440e688bf07be0f9c55881651ef20eca255c025095628ca25bc3fd048d12ae4e28a1f03b62f7c0cb89af13d6265449289611cd9068e1a984b11b7a03b44074197832e0f0c4f580251466002c327835303460fae468873483470f0c4f5888b03ca3c942e883c11c5a1052005c025146627ec5048995124a2584513805b142a354c005885e832f0c4c4a5855106aa009432d8a33011e3ed415c8953034603d407c81968787252c1f5854b095627ec27282930786302c72b89431e7912ae1f584f907890fae1f589af138a0c1c0d089fb13d6011c25587b3191d12ae0128a3313f62bb462743eb938a27ac4d780470a8613941f5853b01d206845c084b087d727144f589af008e0fcc25583c107d6289c16c863b01d210c441d87bb09630684183811087d712ac1d6813f07820fcc27289c513d626bc023814f19a2287c5ef83eb03b610c424d883316ba2d145a580c71ad112ae27285430a32031c4e289eb135e011c0128a33029e068426e811280d31ddc15c895302a2093c1d986d100d111060128a3287671a2c25b847480d301a41d4c33506f20ddc00a43a7998e0da633f8562811b0234663435586260ea2172c6490bd90a1e31882478d7e289a110cec90b8107be371860881f739e42a480fb050e14da061c0c318e1050650689f311de269a096c5d905721ddc36a81510a0e093c25b8575002a3bb4685412b83de1d62047c551062637cc632872906d21d7c334855106261ca4317800f149a2344670808f1432285c79d8d0501ca1dea047ca4d11a233842a883130e5218bc45989bd01660cac0a0400f8e5e003c2798c210eb6023c1d384ee811f023c27a81a1001e13cc3978c210eb635845ab866e811f1cbc610875b069613e402d808f0c41018e26d8062801f106c1a5872f001e1d6c123872080633a2c39a400f8062143c20d834b001e04ac072859f1cae3c1c51d400f8e5e003c31080310a1e150c2a584f5011e13ba095c0310a1e106c0728221020a395c18980fd129604b4095818719890886397800f0c4200c4287841b069613bc05a808f09e9003e018850f08360d2c010805b001e0d2c110854300aa14bc05a41f58a8607d2170c5430e5207d618980b4801f00c4287841b0696016c2a1868d001e1ca416c872f004213b412a82e105ca01540b287770766381c080806903920cd2018c4b106aa18cc50c81f506220ff439780310882059433782b90949110625883fd0e5e0084128862086ab07d42208d1883eb106c1a582d103ea13bc258834b1e4e1cbc0d084ab0c4200841aa444189620d2c793872f0ebe0d56521866e83eb1104258857b03ea00ec1a5841b05a21cbc27883530a3e3c9c5dd85030d1e076c4c4858f1be61d7c3378d8306aa164e3ff8ba905a61c0c607458f8696106c16884411e4e13d402d838f117915ee1a5841b05a212c41fe8f270c3614d668a888c880b0634202446b81b604aa0bdc8bb1172230c5898ba510f21cd4134817a8637168c235417b9042136c2918cc30b660244411856502f602ac613831b1c8512c61a5858e883f136c520434b8e5e1b1c14b866e84a3136c20f8520848f232412340ff89621b7a018c2510e5e164c3108441055e0d2c27882cf03b61cd446887ff0b4214d439784f1055e0c6428180ff00621d7c2bd8e090a1d16861288441055e0d2c39784f1059e076c32785030b3f344c277459384a2008402a458f942e1a3c51042518e5e0944749866e84a31cbc01086210696) (q (ReplayFast.packedGroup 6 0x17c02440998006017c04c412580be000c092404580be000c02243598006017c1ac400980be00221dbc05f00060eda1ffc00300be14f21fbc00300be0fda1fdc00300be3d1213cc05f000609e20efc00300be077a1fcc0031c4d0fae02f8e6287d3017c001881e87c7017c00186f8809b000c02643c380be000c5a843b58006017c439413380be000c09943b380062f4a0ecc00300be07621d8c05f127d0e9e0018e608717000c02f8ad286fb000c3b8400d800600321a5c0030edd0c560018c3a861b017c0018e3c851b000c02f828c8617000c3b6430580062972141c00300be291a13dc00300be1e62135c05f00061e5203bc00300be01da10cc05f0ee5063e02f879080b3017c02c412f80be1e32088c05f0ed5043e02f8c2681f7000c4b340ed80061e4a048c05f124d00f6671856a80770ff41be40398c762e62011c683143a27e412b86050bf100164ea89cb087a2722001c0ed12b20bfc00180ed12b21344002802300c1000e076895905fe000c4a2803912c200844a484db01da2564011cef91d21000e01c896101da2564011800312a200142a286dd012100e60768cf712b100de35f834a804704bc498400581da25644a0800512620c2c38a88c3168200e2002c005004624d44a0800312a2230445c8bbf174a160407b893d006e2534326826a806f03b44ac8037007a043a002c0ed0009008e0768959031e2b6c01d80ed12b2008c31f894d0c8624f43178941000625445d28581081e321407d403b81da25640c781111261008e0768959061203b44ac87170006254401d80371176230458987db0432073474a8e1f004500e601b80391ded063e076830912b103de32c840f0a9203da087c63d0fdd03b60878945007200f429380ed10bd043e012810f0a86152c498895d19222502087c95d021e25340018951007600dc5d688d111aa1f6443c8293043624c40288935186a3b4425f864119de24f2087c00312a20a4c49882d7126a00dc01c84b10f6603b6589802500472eb44ae4003821e008c0018945031e03b44a686330c6a24f457b893481db000c4a2810f0046063c076893d0c762c7c49a418f807600f413d85bd129a063c30e427b807600dc54588950fbe063c4a683151516063c4a688931072043c0118003128a00dc01e8311161a1cac4a087ef1279063e4498b41031e250408780230006251401b80391c9a2c7c49885ff1269063e087802300062fb44a2415d8d9e0c6a087c10f12b104be1858111806e00e40d08110821f043c49e8637007600f40ae8710821f000c4a2810f025e171c134818f126909a61878476825f043c00189450a92063c49a830f025d063e184818e821f24c40878935061a063e31c803b007a1c5c0aec8c114fa1872087c931060a00ec01b8039007a2cf4611894d1182230c5df8a7d16823664087895501aa197c2e986a31282353449e82830c6e1492037c5411db9008e011895900de25843ae895d05fe2eb44688b3700463aa2037c747004600f401d895905fe2cf44a6800300de2504030815d0cbe063c4aa8b9505060f7c09f418f807600f46b18d9882bb008c4ac893500aa18e449c87130eee23042dd8a7d151501be3a38023007a00ec4ac82ff167a25343b186af0006251401c8715117623044618b4b14fa2d046cc8a7912aa24c42e9806f126a18e430e406f8cbe0c3c23b860b0b8e07343bb8c2b1271008e011894d004a257401d803d00de14d45b2406f8006251431786330c6a24f449a831119d9008e0378023004a1d1c0018945007600f432d805502ca05746cc89550d460a0c0c788bf0ba61a2c36183af04f613b4216415d8a6a2572037c75f12c1008e001894507d22504012895d0cc62fdc6488930800f3a7c0f3890a8007008c4a484db007200f429487eb1186000c002cbcf12b1000e01e803b0046252426d80390a52218c53e8d9910be2084589806f000e001400188e7004a25742b1856504d21cc439a869b0d32057423242698046252426d8039007a14a44318a7d004a257401d8d9910be208458988e700be1cc439a85630aca09a4241815d16f9008e0118959007a00e466485268047184c02d802307162ea443b835519d624c21c5c039007a149a011c03b007200f43178023129a2d9444987eb0a4d008e011865b12b10c5676889348047184c38780231292136c317871f1d2109d62eb85d50509079626289ee812b009450840918636104a02fc05f1322345c048405f812a017a07dc5c7081e03ea00bc707002d05b65478d48812b0bfc04a871482232d640884095812a230a084c4e50aa23964605818702d9025643c809081170254371810880bf00944c6400b80be002c04583150ddd022e045805e8017017c00585510117124c4d7400b80be27ec00585470aa613341c5400b801623440128860801727ac02f81e508821cbc4fd83a70cc60c440058ba10086016c13a808a80172c7c4f5800b0ba201ec0b381a3076a1b8c1d68622874f1cbc2a685470aa627ec1c5c60301150d5e4ac891d149109562a8825485cb171c73e42a187ae0402142c0db0a3107a613b817100d9068e09f870c832f198435185d30c16182445f83e307b20eca085c779078216c465a8cc681db1984582405f804a28cc085805f06a603b45d688d107f60e6c4d740ed919e0f94306854d0cc203b2085c05f138a) (ReplayFast.packedGroup 6 0x4c189805312960044072854b01fa390451d8e5705e606146014011805a004401d89f913d228745038cd50d7e2892029c02d0872008e512801313d200ec4fc8011143a33540828a06802700b401d89f904e6008c02884d5002218144f48a1d135a014c00980d50a02214442b885b155e29dc3be80eb144a095409385bd0c660ab40e682c9058a30b418882ef04460d9414e411583fa0452075c439057607b2016c9e9007627e40088a1d005a270c320825704e6008c02884d5117900b601689d70572004418880eb0436059c1c48f1b023607b2075c311005a275c15c801104ae09cc011805113d200ec4fc8a1d1466289431980eb140e0a1407e8412850b27a40088a1d144a18cc1398311007627e4011805109aa18144d6805301aa140442888570cd22abc53b8c17194e049a016c03b13f209cc011801104ae014426a8605055e3172011c9e9007627e40088a1d00b60bac0b282af005a270c803864105c228ac011888916060a1414989ad060233a2142cfc705090b8601d86bf00b500b602d86bf00590a1650e8a2b04ae1e74011425584e600ec4fc8011143a289402d85bd00a21354779403b8656095418984eb03de0ae401d84e70eee0f3407e8a07144a0d542a882731466199c19782ed094a28ac4a98ed9050907be1398f62807713ac18983550aa200ec2728e57147603f472084b905e6026e0c9809a807709cc0288a250c5e004450e8a33140e136c33384e913d100461958011140e09cc32d8a331c2e0d544fc803b03de0f0416bc1f30ef100ee13980111f8e27e4503835f13d228cc512805b12e62c2459a805110be2ea41b5836f06da00ec4108877050615943df8e4f1ecd00461af82d705c200444d6834306fe150c47f81b486ff09cc519837f13f10d0e13982e1135a01441c2835f05ae0b84008865b0ba21b242a183430822068a170c29305af196c68489ad0cb60d7c16b805b09ea2c3a16bc65b06be27a416b89c304e628cc1c682e105b203a413a8c870f610e361398051070b165c4fc42d78cb604144d682d706222c3c4fc805b0033165c00c437f85d61cdc0b2435f87360cae1398a3308862d5a16fc55314e909ce1398747065626b416f85470a9a27e43018ad685bf0b7c608432b8e3609ca16fc66704e723a44e189e904e6281c010806909b61b1c51285590c76218c53e86c1200109d602384b084e71d7c36686cf0636246a12ec08506fe0b0a115c5d5075e1822114c169092d03ce06780d706ad0336023835f019a03ca0f2c4cd018e1c1c286860f0e8a073419f81a983521c4a0dfc70105620acc2fc800d11c105562c5890b0b0635240aa85b882df0f946a6812d8e0e09d2092c30f01ea0bca085c36b1b9103de06f816f1b6d03363d6827a816b013c18780b500da06fc1eb80cd03fa03d423540cd845209cc11540b587c2132422b406980d203dc4dc850f1416009450980b50c4222ca05ac6c100a1025617d838c811f1d7c18c80cd080901a628780f700a226e4505864113be1c6c4d18d610e1e0254292405181ee14ac38780951426143c505801913de03dc4dc81db06a601a45078621011e16fc62b88b300a2234431786411106277c5b085fb0e460f042d440698e1e02545098353001600644f7806904ba0c4c22a89a280d30ae44a980f713720bec2878a0b03b6284c4ef864111661a340968069141a178408589fd0a860cac26780b482170d4c2c98d6a803313e408585031426006407b83131742199c1e2410b8e1e27f408589df012a143c50583cf106a284a08cc88b17521102085c0f71372143c505890d0216283431a8503024a284a085c2df09f20e3c0f240f781ee27bc012866914262eb446a8879159e33ac4d140f78a06284c08c89a30cd20e145068bad11a223544458ba910f20f0c4ef855301ee042a1e1c50314260e145068bad11a2222c08c89a30a1e282c1e782931d590e162818a130a1e282c48685bd070a277c3f986330d361a641e78bad11a2220c4458aad03aa0f0a1c2c1190b92268a085c10b13f9046606a850f14161c3c1c289df1cea046425643858e1e12b406a8119183a13fc4fe8703070a0be41a98f6e8a1f143c293875f001504261cd854b0f96252c08483c483d722fc0f545258a4a284a293c503052e284a292cc9113dd143e38784ad0cb6385c68989a288ab0684687440588aa0592066c37b097a1b3c06681910809140e3878094895b02545094307811202141cb41f783ee09ea079c1a1060e12c40798112808b08e411a804488a704fc0808cbc88330f942298457095a10645998c5889eb13d41ef81f489eb13940fa8ed5099d13ce1b3804489e3162c485873b1a4d001e332858d14d6001a277c4e51dd5137600b8e7e899b147428c890b0a620542255c58b0d6a0f8458e401782a21394103801683ff07fc0a8438187ce12aa0ffc1ff0bcd0b9e09f82e7018907be2e881ee80cb0e0403244c58422183a25fc9c51a8626c225bc65d1d3d0c0e1818f0089270ae4249801489571ac4308449386f20b0a241ca31143e3b3c5134477945e315c50d442d81ce10b4224441385e60bc40f88412815303f40548cb6822b093c08a44659da60112174c19f03360ba4087444190f2042a218c34b0f8510be1a88752882b368c4f9441386ca31da1abc305021d017e135810e8093017c1ab40038006))) (q (ReplayFast.packedGroup 6 0x20745174135801624744ea8a29027204d406c41098a9e1062059c00b0899023e27287770572011c062814d028e00541bb82f7041216b47ac853880b728cc27289af0a8a0ae472c8c6f01fa1ddc25c83b9008e036c0628ee9028e16b2023c2b9038a15d417b403b8e2a083a012c63302f900661b58e0080230ed42b3400b80161b1c110400b804a00ec0088d610ebe002c2a1801880171d7c0088d61182219a400580199be6011a008c0250022023c0b28b2511a21ffc3878e93041e02cc0478165004a004474b885f00b60064084854b0aa60e3c52841098ebe00940088019011e05940ca8e8d169227c205cc021006902ce00c808f02ca2c9446a887919d6267a022c679008a19da04ac23503bd011e0238095134d011e02389a1012b06840128d110021011e0108035008e0ff401282510021011e0478165133a00941a081a11a1e0042005c08f004a004400c8095008e27cc2a1819500163fbc047816502123d6c74b8816808f00940088047012a023c0b28543032a0152023c0190a3e023c0b289b513b618ec59288d111aa235c3da87b910f21df41e2899f008e10cc0cc80cc812b00940088019011e059405989b5012a27c2059c08f02ca02cc2b68b0c8167023c0b2802500223a5c3d982d1062607d41e082d901d202e405989bd134e09d44f140b99376269413a89e081670094008808f06a605947cb8aeb016602e43af834c84fb06ec2cd42738532082a136c33f08d109560ba8362846307040c981c284531ef4087422389ca0ae44a986290201023e11086c7011d0886012803b8076004210dc19b06de0e4a109c16513a9083e0058a3081b3118422d835680531c5445c8ae7005207740ea81db097e083c45c8ae701b21e7c2de8b97144d0366462877d11722b9c45d8b4b09aa0ecc27084e30fea0d2c3d2874913b20d0422782d50342067c06c420f91722b9c2f2874901a507ee3748acc83e70bfc31241ef855209f20c2c1110a21049e1d882b3030900d609388b915ce1d2401a41ed85721ddc53885dd0bb611240808da105ed024e07e82b91cae14fc2088cdd1c820bdc685812105ce051c04941d788ce0f4a034c745067e2bf201ac0691426285401a81d680f3175421d405180f2118a01ac671006a27341bd875d150e014404541d7942a1b04507417985660c2a034c06902f105562c68154816302c430541cf82d2006a0bcca1102f23a9205fc665017d069606d8316832f0ae41d4819384520cf20c2c4df104505ee14d8193097a00520bcc06905fe284205ac54f0cd602d20b7c2290669059e6a1815f86820abc17f88df11ba23943ff8b3710121df461582d50e260c74762839304c20e44109815f050205e43fb412780d22f3c5084035863201a450882ff0e2a273445d88b91d2e2b9c5098d43142a27340348a110d9e050418d89fd0d8e283436086cd033a283c1dd81870b8a0abc17f8341179e347445d88c3024e27bc5a5882310f20ff416a84d113be031c67589a30a9e083c76e803482830504543412791762d2c0348a111856073474b8a1311722e944608a7d13fa049c290838f00d228443638a0d17fa059c317863113be282c1818e9e824f01a4508875d14263acc5e7408b86f6049a025c5d10116012c15e870c8117192c2e883e501160aec725408b8ba21c34025c17b04da0f94237864b17b60f446ab88bf0e1617445b7868d02de1abc04586c7030a147402580550752275445189d6830b153c18b417b84da192c2e88b6f0a120f9435986e501be1ab20b7c64b0ba210d41f2846f0c962f6c10183d082d701dc1ba41678c6e36c2086c8bb10422c4c398810d02f5053e2a7816e825704ac4ea802114220cfc485825902821b1c51186c11452171436686cf150e005465b8177140a136c157891d034a1f143f6830d1da613cc2b141418d9a0192095cd311a5d049e366819d0776063415c8ab70aaa0bda08dc51b018e102205ac0b5051e005208cc45b0ac5041624882690b8d03ae0cf8d0e81cb33ac06c40a18442145c050851881a30acc09d40bf83ce3a7a050c49b0b2a05ac53d407986162102029c3cf0c82256a028c6cf0d9a0c6c095401980321b1c01d401980761d7c01d805301a213e402885570836008403480e5062202842f28019017e135427c88d11196222c4068b9109fe13f458080790ac615940518481073e171478f83f881430c4417c803b00a6034427c802100d21354047816504620504050834881cb014c06884f900a2127c2ab40d186a601442a980d113c600ec010806909aa259404789e102ca16f439a88d1055e1f12068c0510aa6014c01d84f901a203944b28da503f5039601d808f068a0592068c03b004201a4416888b11a202fe0478b2502c9014601d808f00761d7c0b2802100d223a46088b63029e199c028405380761d7c01d86cf0d9a0ca2028c2af09aa2eb41a98ad7017e234446582cf13322674067888b101a075c0e78a9506b213f201dc297001500b632088bc8047028c0ad813a803300840cb4011802200644d6855304e628cc01d866713f200b40118a06805b00644d682930059008e0118748803300ec4fc837f003100b601d805b04e627e402884d5146607cc008866700760b7c068402391be0464471401391ba208446f888b09fe056c2b24011805a004435f80228023004415c81ee8023) (q (ReplayFast.packedGroup 6 0xc4271819f00b900c60b2845f09461d2448988dd0986208444d811d0ac6159c33e84d109b604c411780e104a23524175833b0e12062c203803080bf067c0cd805e814b024410781650d262cc45aa8098802302441078e0f0122083c1b5831902ca1a4c2df88091042004433a80a50269004659881650d221a4c44d88210b7e004209ac565026a3712052c7030ac20c8a008c67d0ac608ec2708010812317940cb868d0eba024406189030256297a048c5e5032e02440ae80e0812302e40b286930d2216fc59886cf0d8e1b34058801502ee029442f888d062636a40358ac302d6100431a80910c2d029605c84db02ca2cc4576882110460c4465084fd1e060ab410980a506b204c40d3825c86271b3c36680150172136c0b286930b7e2cc442f887500d60c4c2f7877918ba2144156880d0ac63c0c098813504ba069c72780d8826b084c15a813486271b1c05880b909b6223436786cd002a16fc30b81f11bde2b5c05f431190420c442308562811b10041e4808c862320844118f03056a0ed2172c40f190a0b920aec15d02810c362e2828b0c2d0c0e2e28ade821b136c45d810d0d2a325a180c4d51e821cd2000c2b100010bbe2af85ac85db157c2c8401b8abe006a175c55f08f10b9e2af847485c3157c23d41538abe054a01ac57d00690b7e2bc803485b33f8c01a414d829a00d20a1c14300690b462c48034857f15bc01a4145828a00d20a5c14b00690aee2b88034853b160c01a42998b0e00d2149c59d00690a3e23880348513166401a428788e600d2142c46d0069020e0418034850313b401a427989ce00d2004c2af04f10006000800880271354009427d8cbe108208cc48507a903ce26a8118804f009c0794125827e049203fc13f00fd00ae01583fa84d33e441074115857e04520ffc4e503fd095615c83a882f70c3c0bd406f89ca01ba128c58b1e1d055615f815484970a1c107424585fe02c2118c2ff041d08a65f98138844f372c107417b81fa09a42e3817a813733d404d8204844315dc01a417b84060e2417a813f082205ec29f421f8afe00d210ec2ff0271082e25d89870dbe0a6c17b420581fa07d618782f2834b1c242ee82090bb606920efc5d50bae04020d2c10105ed002e00581a48257002c09541cf8016337a0e4c00b0905071600582268153002c054404980160122002c00b0009070e0058ede8383002c1b04161801605820ccc00b0995065e005875a832b002c5c44193801623e20c4c00b12bd0276005809c82fb002c5f8416f80160c5a0b5c00b138105960058a288293002c3b14139801628ba08ec00b13cd03a6005855a81c3002c50240c3801627da05fc00b135502c60058a228143002c50d4089801628bc3608085852e083a035cddd09b602ac73487c90fda159202ec229027500860058a2f13aa00840a48b248043002c0108035140a136c2b1403187ae0efa00ec06706f60ae40108031010a017417b82050522082419a833d018605a400e405d80620084044837b052a065a018c2b906f6028419b833f0062008403581cf045e019c05f800b057200841bd803100d608c402e80a1066e0be40e781c90e1a02c426881bb048a03a403385c104aa0c5c07c80fd023a2a1427b85e90db6038445c8ba50a45028615c802106f600c4050806a816304e40588b5e82730dec1d5830f05f20ae401081cf045e019c19f80bf0272003c39c40bf801628bc5148b15143502c61bd82b90042028611881cf039206ec0c486cd150901ae16181df02dd00c603582b906f60bc418782f704060be403383190d9a00540bb80a1001e1cc44688b370e2a0d4c01840a1943a059451240318016008401a8747145e28a450d875b144626ac3998b150342234c018889f051210fc0b5406b80160ae41bd82f105f20bdc0f880670d8e082c79381c3067e01ac5148a1b1446270423b8635111e2342035cf2701c2348c4608a7d0c2e0e1a033c19305720dec17b80a1038610a4148825300d6019c15c837b05ee02fc10f84210e0e175421681c481430ae41bd819305ee02840e08291065a0b0a050c2b906f60cf40b4819302fa1acc05082b906f60bdc0588299017d02c615c837b067a0bdc01085d7037206640c680b0817f1b1c10540a1801605a43598131067e0ae41bd82f105ee00842598203043e0c3c0fe821d0c220d8c0ca81f502a202fc2ad80a083eb008401a87470c061cd4465880d0ac9065618d85c70a7214fc21b86cd1709064e1bd82b9004206540c98334832b06541bd82b900420a540efc2c304a6019c24b419586f60ae401081cf049606520e7ceed033106560ca8103038b1b3400a419582fa0ae4010837b0462017417c81a701d2065438a88bb16261cd419f8b5f0d9a062400a41958016008401a891d1452281426d8ddd10be2ea44108c970aca158c34b86731046348405780d882fb05f41bd82b9032a07140e78f0b0585073e010849700ce05a46218428838b0dec15c82f70d9a261a0cac17d06f60ae4010819503330cd40e7833c832b05f414a899283230acc06c417d86f60084043808502fa06440c481971236124c13e81c90dc637d20bec00b05720dec17882f905ee07c45178a2b02fa11240fe8d0b1386289431c8abb1b7d05f636382b9003e0dec17882f7010a082c187813882cb002c51782f105ee0be41f741398016) (ReplayFast.packedGroup 6 0x83a048c34f06a20162038c04b012101960a68034804302e400d80bf0042165c0614021817e008469d80a28043068409c8d0f068a035a00dc01101420594598868d00e2030c05d80b900ca006c09c801d0d2e084c01082b7056a0d1407580d880370ab405180b906f603c438681511aaa05540dc81bb0e8a0bdc19e835b01f2006a078c5d10baa175c07a82f105ee0c3c1394065855a13942a28c6f1cb203f425c831b00ca0abc17b82130522007421487771a920f9c09640bb8022028403880c3055a03c405d84e50a8a03f4766870c81e301c4061801101421a340a740bb81c201c4061820f0e060044050811d1c6a02c404880a3855e084a048c5d10c8e005c3bb4071802203c4051820f00e202840b2868d012204cc12c826304ce02ec0c78b2d10a1065e1408cd0831f1c0c27f874b11ca1df4163892e8177083c38182ad06ca390467a80fd05f205ac17b81f107a2321c42887d509fa02ec10b40918e06121c244809109f905fe1178d49066904ce099820f0e062cc43a6805911be222c61e4133841e2cc41b5836d06de0acc15887030e021a8402c88a1187a1f84182826b10a208f422e88990cf903c604280a381461cbc38187010692035e00e8212814701c40ae813880e3041c038813901c21c0c157821301462124045820f01ae03c43a488df11162ea429084a7083a131a078c2af0426022c1078b550b61035e24384890b622e1c3bc40a3855e084c070894f05660ac409c801116620c14051834f04c6035c107808b8116050206bcc87102a035c1b7819b0729035e3d480f110b9028e5988059090e0f1c048cb870b61016602c824c80e31cbc157821306a611a400e820e80bf1c0c017c2dd0e91009e0a682bb0baa1c32008c02f0e0604cc109801102ca024410786930d2216fc598807105620acc3a688df11ba23944458ba919c2226c3be84ff05960b1c06b80d5004e086c1c883930432063c05f87af0fd203c412d8e6b0cfa0384230845d074a024c02f80b105163662038c20f02ca1c0c59882b105660dbc1b6807104d6043c61e8aed10ea393a038c74911be2374445889b187a063c08787e9060a08f422e8a92805f04cc109801102ca024410786930d2216fc59880a3016205fc26980e100e20d9415c8197017e00bc70d419781fa33d472082f702d60be40f8863503b60fc460b4071802205fc26b84d902ca16fc048820f0266028c058815b0d262cc43a588df11ba222c3ff8ce1113601c40b5863517a2305c5b3830b0fca21040d78a93095230fa038c13304260ae4008817f09a6038405180b1032e0414038811c832f00440b286930d222cc40d2417f8122028c10781651c5202c20adc4d51c51028e099801102ca02440cb84d50b7e3bc426a820f0d261a442df8b3109fe1f144368f0302b608643e180a28277194417280d5017d028e26a87c510da237c78180a3027605fc3a8419780220594048820f0b7e065c07084d31c15065e0998213032e0d94140805c832f0044048820f02ca065c77a402f95da2d2c017419785021a4c3488b3111161ffc0cb81a5817e00be06a82fd1bee33a4017810f0be60e9c2804197910616fc73e811d02f605ac0ed8e3a81270a0404981918d9606361498289002900b60bd816b005a047432882e4826705942df86930122004434882af16620594107818d0e920154250836b068204a446f88dd11c6136426b885905d2064c4048879017e041418e811d047208ec750830b0265063626a87c51b8a21b41b8837308ca158a0a9cceb017d00c60c68152802317940cb80c301221a340088279053a1d1401880d10322146c5ba8221006a06344324191841e084c1b5874b11ca1df446e880904f204d407b851503220b7c25a81a50a8a3b6c05f41a5860e1b7a0c8c33f02620622068c29d0e8a09e4068813501ee14540b8820f0426064408f8121186e01543298bee83230cfc00c80be826b08847ed803481ef214c5cf8f9d05bd0346107829d0e8a0cfc13c851b16ea0a7413c80350262084c1b5874d11ba20240c44031853a1d1419f8279041e17946a48031017e021c07080a5023a00f405a851b098200d40a581b4816b1ddc2ee85db01b500f6058803d0e9102962a78b38810f0a7413c85e50a8a0944277851509820f6c11080db051201cc5c28c6e80e7177453f4031841e00c41b2836f06da1d2446f82b905fa041c14e82790ffe3384678807301c2021c3bb85dd0bb60534161830705bd021e0b285bf01621d242b588dd023a226c25583e108b2146c33e8ec91b1101ce13c8b3104a2047402e80b10c66305c5b38f8d07ed01763bb81ed0bba06942ed8289029a124a018ce01041d00462f2819702ca024410786930d221a34008803106da1d3c471887900e633ac107836d0e9e237441088e50efa226c46f80bf04fe0054109816516620ae40ca80f900ba0be417d8e4105ea05ac07081fd09b6340c2494073841e0db43a788dd104223943be88e310f2226c46f8ce10426030c598808719d602fc15c805d05f20bec0b581b5016201c408e854f016a0d6c07b874480e315ac31980e1182e07c4102405d8ffe16fc000842f043204bc3e183b300ba06443e2405d80e219f411b83b30ace03443e240318bca065c06180110122083c0b286930d2216fc05281650e922374410845f00e6084c59885630ace)))) (q (q (ReplayFast.packedGroup 6 0x18f426d841f1176230c15882b3104221e45c585630b66056406c401b800205542c5858d053a33dc08e80e10142136c01e82b90eee176c703801b0a3203a407a80c5026200ba00dc0b5017e006c0d0848a80373b2465985ae800300043528745067e352406e8107023a083c07080a109b604f4063851b07821afc0588d53161216f459a80250036217c1b7836d036207dc1668600827b038426d811d057229c40588d53161216f459a80250036217c1b7836d036207dc5a582fb1999041e06e82ff0e2a22e45d28cf713d628246a98f0d144d03761428035016f052c37940018002047410780e1014200f415c87770bb6177405b851701d203d40628147036902de3bb85dd0bb60ae405a848d01ba02dc05f88fb004238041b282f704120b0a000c2ff0e2a22ec45c88c3168a2e9443c8cf7124a28b450f89eb141216fc31e893b0002391c6ee84db083e0fd40558f1d0279000667b8a2d05fe1c5445d8b45143e27ac31e893b14122494461887911722e945a584f9028a052419f8d4908fa05c4063851701d2041c00083f51c9e3a8c1ab4171943e0b546668703138a034c6078a26828b05140ad851b0a2a037c074410b841e038410981c3055e042a0b4c17102d2146c260803480c3018451641918982381c345418f84f224a4110418b84f205c40b4817f82b6146a07bc27901ee145a0adc03510a60b7a0a4c8fb0e8903de13c813501ee1452099ca1f10e2289a092c4c50a3501861188a1f0b7e083c26887131176208c1598b451276230c43c88b9174a226c589867102a2069c0308925026604944e288b703b61a442fc839d027b393c1ab412585560acc50f85bf041e018413c84f9124a04940e685f70bf21a440698a27073a354c0df412582a207f450f893b04f2083c030870b0e0e072c1178125064a125417b41338cde293451941258b7e09e40a881a7124a05543a2868d0cf603640ab88fa822b083c77e82db199a0aac0e6811513890466304860f0c5e07340d4410980da242c28b81710e8902ce1b587510166237411a889b095d03fe3238a6881e716f405840ed850a0882027c1450069012e332804b009e0422073c01d13ad032e0a682de817b18cc08e40b389aa0dac3a888dd104203cc18840a982620cea005c13f0016400a02bc7450422146a020c0a91cb1006e08e83ed01c100460b2805701621714020820f0172006c00880a100b201f409c80b301c2136c63940b38082083c00880590036015c34680a100fa04e400e80b30cbe0264051813f020212cc18d8e59031502ce09c8213164a23443da834502d60bec16781cd096e01e408e813f012602fc059816f0ffa09d2049cc6f1fe6396203ec685025634e202cc16500ae02c42e28041041e02e400d801100b204e40ae80758186135405880e10326317405e887710aa16c41fe84030231016600d8041041e015c05c80c302ca02c42e283530601015e02086c7041d010602b8011014217440b2801b00b2010410980750186024c26884d500fa06445f4409380ea321c428874911be23743e288210ce6030c60d8563012602fa03ac0c31662038407687488083010403a407b8da6334464285331a15010634680110142016402b864d0ba2030c0da80a30c12080c03d83ad027e010409282f7017e0d9466e88590425015e02c80c30e8e006c00880a102ca1a3405880cb01ce015c05d81330272052407f82a704da04f207fc0c30e8e059405880bb0142039c099813902fe197c0a480ff0552094c0ad833f195a0d9415c8cf50317344c05f417f8142197c051415b86a632b41b28cfe827b197c37e80ff05360a5419c8335028a1c2424c827c82670a042e280f90cbe028c08b818d0e92237444d8133027a0b4414c873b00da079c12181ee827b00d422c822b0cfa062c117829b067904ce15f814d0e8a17544998d48822f197c05180f1028a05342ea822b0c1209f424d822081e3197c16f821f053208ac5dc40578426004400d80590196039c1068165016217143a380c31662350c1b588df11ba23945a687c510121df40e0872f0682136418e831f0472097c11d83a706161fc445087c1054a1a841ca8057033604f2073c1650162056c06140cb816201640618165003600440508075042602ec0ad828105721ddc07385d503be053406582df051206340ca8e328197009c0788dba804f0a0415c877701ce009c0658493031a157410f840b079503e66a0874101e30a646a440bb9fee0382051c5d7100902662ea83df0c110166008816500360a5c02c80a301621d24471887911ba202446f8ce11752171405f813901421a3404c82130572053c08e80bb0e8a35241f380eb01c238d41fe803909a236640b5811703e207d2075c4e51ca502ee08e829d02aa354c0a880e10a8a1ddc07e8ecc813304e4050868d06d60264485834100ea0c7400381e7045e07bc32f84f081330dac09c80a116621a343a2833f063a053c11c825f023a0e84261809881470a5c09c80110142012c2e8868d0c8e18241ef84dc8123047459880e107ea391c1da405983420a5c09c8165003600440508b3105fa339410980a3147202446de83650e920ae403888df11ba02c43ff889b0b8a02ec6198058817711f40bf8e2e81230a5c00881a11662024424389128147321c40a4021867e0d4c3a281388037006c05f80211946) (q (ReplayFast.packedGroup 6 0x4640e685d50bae0e0432f800a80370bfc0008e1f039a005c1a382ff1916276200bc0710003000405c8017003e2cc40508213055e006c05885bd0eba1b040ae890300220594070812b09b6297c3e288fb101622740ab8045005304dc0b9401f80021b040008029002e0bfc05c84f902ba007a014c01b05fe005c00086c11e4e1c5445d8b4b1e0a00a41a08ab9055e02e427c8b4b104607cc61582d509c613840ea83b306961e9401087150fea0d04462877d089d00a679380b913a218c438988bb0052208c26d815d139500a64e986310e2622ec5a2893b118a1df4461887911722e944608a7d104202e438182b105661d740ae890313960cfc6d48ddd1c9e0c3406c8e19024d00960ea83b306961fd43d2844f0043067c053401f8e2a22ec5a58f05118621e445c8ba513fe273c50c8e4f09b60abc6158341064e172c16a81ad1d460c143d080e480371b1c00040179a76000600080170036083c11882ab13b2287c01d88bb169630ac00f802904f1007e155823113b20d0401d88bb16960b54063820f1856230c43c8029053a1a7c28b401b802e006c13c84e519ee0284109810b01c20dac1578dc90b7a1afc058401b802e000467b80a104260dac00d874d11be23943ff877d11da3b6c0b58105017d006e67b801704260d041b582af0142000407080551a86380446e80bf10120624098801b021637242de80b1057a29c200dc54f053a03dc01a82df051e0e5c1dd81870889005e000841b09f2005c13c84e502a2069c0aa801b041e24941188a1f14122f3c45d88b9118623145a58ba510f21df46d48063145a092c3528745067e1afc37981150392289c0bb8ea305160ec200dc01702a209e4268870700361d2412788dd0d4a208428385e308b215d42b481310ae5006e000841b002e33dc0508b3104f205440d3870b09a21c1c27c801102ca070c00d80b10e9238a446f88dd0566220c44d87670cf219dc0b5822f08c207f40e58305039a209435c401b8002005c13c815102aa007c36482e1095635240c140178e5e0084107801b004208c450f803b118621e445c8ba51176000420d84f91412009426d8da900c628b415c8f0d144e2b0c20085bd046200ec46188791176208445c820f124a106c78e879f00c20acc00b8315135e212c0d08ae90b6d018e1078da909b6208450f89250b7e3c7441182b300c6289c5618401062a0c1442588250b62075c26386910265018e492861306d1009614e80171d6d0086000802104a215046a480250d4a0424124825504462d6a012c001004209446a4854119ee0284008816503861d2446f88dd1106226c15c877715a202c43b3867902d608bc082833b04aa3b2420585170a322af40aa82a0804333dc0508b3100020384012800909b61a943a488df11ba23945d48f2110421df415c8f0d016216f40308017004202fc0318dbd1b520db4093406185c6242c39d8565049202a2012ccf701c20284000816503861d2446f88dd1042009426d8f210f8a0acc030836d06de158c230845f009101863a488df02ca038401284db0f8a0acc79088e50efa237444d888300222cc418c841b09f219e433b846106160c143f2882504b612742fd82c9058a0e42012c8e310f20a740a980178a9e029428b8d4901be0522004c29d0d4a1d1406e8d488003000413c8009004a13942688cf7023a0384109836b00aa2c24058865303fd002600084e509a200241078a1f13d628245e7863d117201845d28c0f048d002667b800109ca038408e815102aa13445ec874911be2ea460780b10dd2005a000c0010012021c10782310556276450f803b1176230c5a58879185600a40398eb6810f00240008cf7014204740438212811f05ec05f408799ca350c02a80bf11be151451d817b19c20fcc058863316cd01ce14e84ef01d6130409a40098012083c00080478e5e006a01ec7770bba00f2004c001001233dc02d87771e1a177c04940098012000467b80730a8a1ddc72c8a3b01fa12e41dc82ef008e0654224407399ee016e65180be807b1ddc0f685db06ee0de40808dad0a7d0026000872f0012083c00dcb7f00b50026000829d00120a4c379801b01421d24471887902a60a7427780df0292021c6a4402f8856109c4ad401b80020a7400482890036145c28d852d0982013c47d848f011d006e000829d0036151407580df029235241ed80db00e6024a00dc29d00120bfc38a88b915ce1d341b2818d05123b240ad80350a2a14b415c877700ba384c02383bd001500260c782df0442151476484c10389000600080090036009610782310556276450f8bcf068222ec01480e2803700240008cf701c2028410982af06d605f46e4400980020a74012801b041e249411882ab13b228b450f89eb14122f3c1a085bf0c7a074445d88c315fa3d2c5a28b4b1012172c43c83c109be30ac2fa81d50d22393c0044025853a000441586a50e8a0cfc5f1816906ba30dc13882770322146c28a80c701d2047c09086e9045a01545a3821305fe31e200dc29d000203dc0748cf7023a0384050821306820dac6a1803d11ba034440488fb0312037c098817e8003000414e801b004a083c4f58a09179e22e45d28d53048d0096485829d19ee047407084db057229c46bd80b106ca2c2200dc0011216096414e801b041e24941188a2d143e27ac5048bcf0b7e) (ReplayFast.packedGroup 6 0x4c141827b137e1f8c030884d0482144c1c5400d8056009c2e2800d001600bc51389d11fde059a017c6ff005b1abc16083c105fe1032015c0270b8a002c00c8cf7144d006600c8e1e804f00340058cf70056007c00389d905fe0aac7da80270e2a0d0432f818d117625bc1538201169626bc615830f044900ae67b800d141200ac67b800d005a289c504892500160bfc38a88bb118222e44618aed169629f45d288790072161421e8333080227ac00989c50c7202b404b828304f60184426811108ce1092009c65d0d5e028c0098ab7033900b6504800b1c3e0064015c2ab05fe3472013c28100161abc32f80270e1204fc30483dd045609f41688220804f0a0400586af01e2007c76a870d0baa077c2ae82d90415001e1408ed505721ddc2ea81df029a009c003818d06ee38ca013c0350e76009a00fc281032e06d409f829302062c6200cc5d10c8e1ddc0418207037632140da8cdd003d004e35781170cbe028c041400d800233dc4fd400b80160004061800d041e02840e18059003213540b28b3101621d247148aa900be237c46e88e3002602bc445889b10f237e427e843f095e025c2d883c9030a06cc11980488033000406180a109aa083c598861315ae02fc01680e11a6e331c035874911be23744458f21104220b41b4400d8016083c00680b10142059400080590186006438184d9017600ac05f874911be238c44188790ece393c0b583e3020a02f2015cb3103420bf406a87491226237c46e888311161ed43ff83ff022600bc02640198016083c00680b10142070c0b2800100b2030c0158281003202fc01982890e9238a446f82ad1106026c3b3816a806703f472b853f0a920fcc5e5811c80332cc406a874911be237444587b50ffe00641ff83cf009900ae59880e1017621743a48b350156237c46e888b1752226c6fc8cc7095e19dc20081b300a1003600580010186003426884d301c200ac109803d0512065402e402b841e0dac02a8859011d003600581c302ca000402c820f001a0a0401588dd1a861d340218212805702840618b4515da2d2c4118f1d003200cc61e82b302c200ac05f813b05fa241a006c613041e028400080c31c3603844a78b31168a2bb45a5889b10463c7400c8df905660f241e781d9005600341be83050bee225c3e986450cf20bec1518233076e07e47b58215190e1f52019ce7d02f60474029816a801733dc50f800b04d231a4019400b800233dc4fd8a1f145a249445d8aed16960bfc01c800b044e18c4019c0d3144d002e5a2800b12762bb42df8033074e208c159802b0a020b3478c4023904213fc0118f0280870d9402e400b98a2002a01dc29901d900e63c48c3c806b350407c82d114d500c60ee83ea804305942e28011166202ca00ccb4515da208c5e185fa802f0c245b6400b9276043a004c4d51879001e04180ca8003001c000807d000e0004004820f0d5e053c02d4009800e083c000800b0d5206042e9800904260abc1a0836b002e350c46e8809063a08bc34585e30dd2026430483e705cd005e00480010016174c354829d04f23b1c09283df03450026000800b0ba600ec003820f0016002400b80b1023a38dc070400984f20022005c007041e00440b2800b04260abc1b580190162350c2e281290182237c3e2813108b213442b0829d00690066003800b0426083c00085d10032008417c82fb008605aa010ce1f039a006e1b58341055e37841694019800e083c005821306d60d04157816500021d3400c88df11ba238c05f8ba9101221e40c4831d026208d411d8091053a09e40ad851b01be2e8a005c007041e0594008811d00021abc00b80b10b8a002c3a488df11ba338444d867708b2006c272800701621714000816b0c7618541f982b918de108c541816f08a5006e003820f0002005c058811d0d5e1d2447188790016197c04c809302a5002e0b285c5002203843a48e3511be237426884db19c2226c14e8b99007219dc317816b08b202640518064800f001c000800b0d0a34e4357890b04ee12da005c007008e0004005802109ca1a1469c86cd121609dc03c84170d9e0c6c00a8081150d002e003801b008e02e417f80010d0a34e4357814112161634278827700f200c425e83970c5e197c00585050a160792005c13f1daa002c7ee40478002174400380210eba13ec07f40218d5e000200fc2b91dda0bda00dcd3b000f0004357801f00360f946a6814f096e1c1c02b800700aa2cfa00dc01f00021abc00d82ff09f2011c67b892513d627647da82ab144e18dc1a0820d0cbe028c6998efd0132027c45d88c1118a2d2c404838314fa1df46158029039a03bc51688ad061a0c0c13d80770f460c2c3fc802103a63e02023c01f00021abc00d82ff0bca0a7413c8745067e2f8c38a88bb118223146448b4b101229f43be89eb13b23ed41558a270c6e30ac5a7820d0cbe01a40e680ef0316056c516806d02620c341818259064209ec0d58f7c803f0004357801b05fe06dc00f83e51a9a19740a784b70e0e1c242ea85d70e2a22ec5a5811b1216001c39d826f02de07ac19d8a351fe20bca00fc2ff0036007c0318cf7008d018e38a88b9174a2b9c031874913d6354c50440638e2a22e45738749144d01861588178807713943bb401f80021abc00d82ff053a09e43a2833f1a920f9c28d80c718f2))) (q (ReplayFast.packedGroup 6 0x600486c100060004752802b0036008405c8715004e171400984d5003e23143be88c31682230453e88bb16961c0c28f801d001a00a41a08b4f18560d9c16a839904ca031c03780190c6e0c0c13580cd1eed003e32e80248003002436080b90006007407e80011d4a009c00d800d001e0d042e282af0c72005c0098efd09aa031c00f854500de00ca012c3e50049000607e80090d82007405c81050e2a22ec5898b4b1a2a0004013800d003217141a082af0c6e0b545db80c7003e1514019c8b5012500c645d8b4b1d2e3c144e9810d13950026004802e804b13942a2812d1286181a001c003004600c405c80a11662002c27c86c10022070c0038bad16f6235c27184e10efa0d4c5b582cf03b607740124031800600be0428022800300040de401d80020072016c00100cd00ae0008442805300043f34027800228aa011c0010271008600089ac803f00044fc401b8002289200cc00113d100560008a06801f00044e1400d8002275a001c001001a000400780031d4a2892001c00100321b042de86310172003c38988bb118223145a28b4b14fa1df456e8d151456004c49d870300060d440cf830d05a60e640ed81d5002a0a92001c001017218c438985bd0d82004c45d8b45145624ec462877d118229f444d88211696039c318834118560c340ea8003076610fc348812e8033003c00c8afb000234545124019800218c438988bb162621843188d6c802b0ecc3fa40138002004a007c6c7001d004e45c832701cd003e0078c8b01a5003e0078c8b143d003e0078001146627142f88f10801f004c64c800e802700dc007c001045235b2005c001001604e406180890022070c00780b9000e058a007c0010016021409c400b85fe000400581ce801b308450e400b80021c5445d8b13001202e436084d5175a095c411801d0015002675280088017000415789d7053e003c1658738801300046458a32800f000415780d6800b000410e400389c60a3406c8566800300140018d390d0a05d436080b900020574176808b17c5001600480010186000c05c86c102ca01640508007016216f40ae808b000a084a004c00301720bfc003871511762bb40058abf09aa230c43c88b90012285c04b86c114323c9c19380271159002600582ff000e1c5445c8ba51176000c57680b900122afc26a86c102ba29840458823055e0acc35389d1105a023407d400b8002000c3a3800b02ba180a005c0070002105417f87151172000c360815d01160c9c4e440078d8e000a002c2af09aa2cc40c9879f10162274428802900120112001c001000e000c00580c3041e001405087490ba6135435288df11ba222c41084fd0ac60f0422c86090cbe0322002c4d5041e2cc400282131a860abc35f88dd01e6208a002c3190e922374471801915da3a3c002400b85fe000c00386a500021c5445d8aed19ee27ec26a84fd0782002c2e986091d82197c45f8fb50192178c374816d04a9002e17f871511762bb44fd84d509fa0a7c06788c310f2025c4928b4b143e0fa4615800595da135427e83c91e3a10c40094003800e0004001800d0016015400282128017005400d800d0ba61a9432f80a30dea03bc3048083024608fc0f383d904fa0a3c16881430e8a002c0f4807f072d001600080070006003417f801500361c54461887911722e9457388bb16962bb44ec86bf012e0e8c002401b85022e5200ac00d0ba61a9409f82870d8a1a2c11f81c703f603ba002c9c90072274447e8f51139600145fc803f0b0a100432e828304f601840778111039a16aa001c0070ce2000439780031662083c06180a1001a084c1b582af10b202fc00a82fb02d61afc058874d0b7a237c4718193110621e4082811d0332391c3198e4f0bf200c42fa4015801a084c1a082af041e0dac33886bf01621d342de88df11ba239444587ff0f8a20243be803904c20b4c26c83308007001c006867100021cbc67b892513f6287c4ec824b0d7e1c4451388bb11822d145768b4b177e0bfc7da82ab03e637dc1a082d503c6033c1f183eb1bf2180c001810513d5003635280b7001a0a6414280dd0a0e020a006c4470572352422883370676020c1bc8249002a01b414782d1009d002e01d82df05a201b2003c00d02ca0004061820f1662001c26a800b01621d240108e2911ba00ac471401990f2025a005c00d0002030c00384d5041e002c3578ad7017e387c32382c1039a0f0416b80e10d9205ec0b582fb0036084c15c819500f5001e0068165041e00040618b3100161794003821306d60abc1a08859017e006405880550e9602ec46f88dd11c604143ff8b4d101221e408e831d1c9e391c11d80948033083c00f80e100aa07843434007801a0594107800100b2030c00585e5003202c400385c501c21d2426988df11ba38d459a888b113619dc54e8778801b003400586af0002008c67b89fb145a2f3c26a88bb15da13f41e082c1144e0aac4564023979e33dc0118a27001a00044fd84d5145a249418c88bb118622b4015c879012e009e41084d50ac6004c23080610f81008e006800119ee27ec26a802d0015004e26a8aed004500360068a2d00263cdc225815f13a5004e0058013003e001a009c319001a00044fa8a2d1232002c501801914420bfc38a843d129e22ec45c88c3080610041fe8b4b15ce21e44f283a3012e) (q (ReplayFast.packedGroup 3 0x24360801d0172002c17f8005048a0bec1a9800702ca084c0b582fd0b8a3a5c05f885f001a04746a980e100820c04061400d8bca041402580748017002436080b90002002c79382ff000a0bec5d6800702d60bf446880bf0082038426d87c4801300bc001c2ff00030024363800100460d4c00486c10022059400380b90162171400180e109b61e7c46587328007002400086c10022000c05f86890045000e00486c10002059405885c500460d4c00880070172000c1808b6b0186031c272800f0a8a14641ef80928003002436380090d82000c0008715001a02e400a80270036136c2e28012801b1c5405c802d0061) (ReplayFast.packedGroup 1 0x2001c309800500060bec17e86bf0d8e06d40b5809d017e0044107847f06f22f9c10940078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h46 h47 h48 h56 h58 h59 h61 h64 h90 h91 h119 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z929 91),Z4126,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1760,Z2570⟩,⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),(R u6 Z1912 6),Z2732⟩,⟨⟨(R u91 Z516 91),Z3915,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u26 Z1389 26),(R (R Z2141 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z703 7),Z4001,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1578 91),Z2360,Z3351⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,Z4153,Z988,Z988⟩,Z1805,Z2623⟩,⟨⟨(R u1 Z370 1),Z3810,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1168 32),Z1952,(R Z2779 u56 56)⟩,⟨⟨Z569,Z3935,Z569,Z569⟩,(R Z1453 u61 61),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3098⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4022,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1649 1),Z2424,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1028 u5 5),Z1834,Z2663⟩,⟨⟨(R u65 Z411 65),Z3862,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u48 Z2013 48),(R u120 (R u119 Z2834 119) 120)⟩,⟨⟨Z610,Z3957,Z610,Z610⟩,(R u32 (R u26 Z1482 26) 32),Z2251,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R u57 Z2496 57),Z3445⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3719,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1069 6),Z1869,Z2687⟩,⟨⟨(R Z468 u90 90),Z3884,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u91 Z1351 91),(R u57 Z2081 57),(R u120 (R u119 Z2886 119) 120)⟩,⟨⟨(R u6 Z647 6),Z3977,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1530 u90 90) u96 96),Z2294,(R u120 Z3301 120)⟩,⟨⟨Z872,Z4106,Z872,Z872⟩,Z1730,(R u121 Z2532 121),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z942 91),Z4131,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1775,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2745⟩,⟨⟨Z528,Z3919,Z528,Z528⟩,(R u32 Z1393 32),Z2147,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z723 71),Z4005,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1590 32),Z2365,Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3641,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4159,Z1001,Z1001⟩,Z1815,(R u119 Z2633 119)⟩,⟨⟨(R u1 Z379 1),Z3830,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1202 120),(R u7 Z1971 7),Z2784⟩,⟨⟨Z576,Z3939,Z576,Z576⟩,Z1459,(R (R Z2196 u47 47) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1659 1),(R Z2430 u112 112),Z3422⟩⟩,⟨⟨⟨Z162,Z3689,Z162,Z162⟩,Z1039,Z1840,Z2675⟩,⟨⟨(R u26 Z424 26),Z3868,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1274 26),Z2038,(R u120 (R u119 Z2838 119) 120)⟩,⟨⟨Z619,Z3961,Z619,Z619⟩,(R u26 Z1487 26),Z2258,(R (R (R (R (R Z3232 u47 47) u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4079,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1701,(R u57 Z2503 57),Z3486⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1880,(R u120 Z2691 120)⟩,⟨⟨Z474,Z3896,Z474,Z474⟩,(R u91 Z1360 91),(R u121 Z2098 121),(R u120 (R u119 Z2890 119) 120)⟩,⟨⟨(R u70 Z667 70),Z3981,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1537 32),(R (R Z2302 u47 47) u61 61),Z3319⟩,⟨⟨(R Z892 u90 90),Z4111,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1741,Z2547,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z4137,Z954,Z954⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3789,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),(R u70 Z1940 70),Z2759⟩,⟨⟨(R Z552 u44 44),Z3925,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1410 91),Z2156,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4011,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1609 32) u64 64),(R Z2377 u112 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1005,Z4166,Z1005,Z1005⟩,(R Z1823 u44 44),Z2649⟩,⟨⟨(R u1 Z386 1),Z3839,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u26 Z1225 26) 57),(R u119 (R u71 Z1994 71) 119),(R u120 Z2791 120)⟩,⟨⟨Z580,Z3943,Z580,Z580⟩,Z1468,Z2209,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4034,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1675 65),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3432⟩⟩,⟨⟨⟨Z188,Z3707,Z188,Z188⟩,(R Z1051 u69 69),Z1848,(R u120 Z2679 120)⟩,⟨⟨(R u26 Z433 26),Z3876,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1286 26),Z2064,(R u119 Z2843 119)⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u26 Z1493 26) 32),Z2265,(R (R (R (R Z3237 u47 47) u55 55) u59 59) u61 61)⟩,⟨⟨Z849,Z4084,Z849,Z849⟩,Z1710,(R u121 Z2516 121),Z3501⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3756,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1892,Z2700⟩,⟨⟨(R Z495 u27 27),Z3901,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2106 121),(R u120 (R u119 Z2894 119) 120)⟩,⟨⟨(R u70 Z676 70),Z3991,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1549,Z2309,Z3325⟩,⟨⟨Z898,Z4116,Z898,Z898⟩,Z1745,Z2557,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z4148,Z975,Z975⟩,Z1798,(R Z2617 u55 55)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3801,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u119 (R u71 Z1155 71) 119),(R u70 Z1947 70),Z2770⟩,⟨⟨Z560,Z3929,Z560,Z560⟩,Z1428,(R Z2167 u122 122),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u48 Z746 48),Z4015,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R u32 Z1613 32) u64 64),Z2419,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,Z1828,Z2656⟩,⟨⟨(R u65 Z403 65),Z3858,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2002 71),Z2796⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,(R Z1478 u125 125),(R Z2219 u123 123),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4039,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1682 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3437⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3713,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,Z1852,Z2683⟩,⟨⟨Z443,Z3880,Z443,Z443⟩,(R (R u26 Z1294 26) u58 58),(R u57 Z2074 57),(R u119 Z2847 119)⟩,⟨⟨(R u6 Z635 6),Z3973,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,(R Z2272 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z858,Z4089,Z858,Z858⟩,Z1722,(R u121 Z2525 121),Z3510⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R Z1902 u69 69),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u91 Z506 91),Z3905,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1375,Z2117,(R u120 Z2902 120)⟩,⟨⟨(R u7 Z688 7),Z3995,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1572 91),(R Z2325 u125 125),Z3335⟩,⟨⟨(R Z924 u27 27),Z4121,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1751,(R Z2565 u58 58),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z933 91),Z4127,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1763,Z2573⟩,⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),(R u6 Z1915 6),(R u119 Z2738 119)⟩,⟨⟨(R u91 Z519 91),Z3916,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u26 Z1390 26),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z4002,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1579 91),Z2361,Z3352⟩⟩,⟨⟨⟨Z35,Z3623,Z35,Z35⟩,⟨Z998,Z4155,Z998,Z998⟩,Z1806,(R u119 Z2626 119)⟩,⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1174 32),Z1958,(R u120 Z2780 120)⟩,⟨⟨Z572,Z3936,Z572,Z572⟩,(R Z1454 u61 61),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4023,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1650 1),Z2425,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z1835,Z2667⟩,⟨⟨(R u65 Z412 65),Z3863,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u26 Z1270 26),(R u48 Z2016 48),(R u120 (R u119 Z2835 119) 120)⟩,⟨⟨Z613,Z3958,Z613,Z613⟩,(R u32 Z1483 32),Z2252,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4046,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1695,(R u57 Z2497 57),Z3446⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3721,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),(R Z1874 u5 5),Z2688⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,(R u91 Z1353 91),(R u57 Z2083 57),(R u120 (R u119 Z2887 119) 120)⟩,⟨⟨(R u6 Z650 6),Z3978,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1533 u90 90) u96 96),(R (R (R Z2297 u46 46) u47 47) u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z875,Z4107,Z875,Z875⟩,Z1731,Z2537,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4133,Z947,Z947⟩,Z1777,(R Z2589 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R Z1926 u46 46),(R Z2751 u125 125)⟩,⟨⟨Z529,Z3920,Z529,Z529⟩,(R u32 Z1394 32),Z2148,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z726 71),Z4006,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1593 32),Z2372,Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3642,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z4160,Z1002,Z1002⟩,Z1818,(R u119 Z2639 119)⟩,⟨⟨(R u1 Z382 1),Z3833,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1210 u96 96),(R (R Z1979 u47 47) u55 55),Z2787⟩,⟨⟨Z577,Z3940,Z577,Z577⟩,Z1460,Z2201,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1661,(R Z2431 u112 112),Z3424⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,Z1041,Z1841,Z2676⟩,⟨⟨Z425,Z3873,Z425,Z425⟩,(R u26 Z1275 26),(R u120 Z2043 120),(R u120 (R u119 Z2839 119) 120)⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,(R u26 Z1488 26),Z2259,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨Z840,Z4080,Z840,Z840⟩,Z1704,(R u57 Z2505 57),Z3488⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1079,Z1883,(R u120 Z2692 120)⟩,⟨⟨Z478,Z3897,Z478,Z478⟩,(R u91 Z1362 91),(R u121 Z2100 121),(R u120 (R u119 Z2891 119) 120)⟩,⟨⟨(R u70 Z668 70),Z3982,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1538 32),Z2303,Z3320⟩,⟨⟨(R Z895 u90 90),Z4112,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1742,Z2548,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,Z4138,Z964,Z964⟩,Z1789,Z2594⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3791,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2760⟩,⟨⟨(R Z553 u44 44),Z3926,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1411 91),Z2161,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4012,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1610 32) u64 64),(R Z2378 u112 112),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3653,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1008,Z4167,Z1008,Z1008⟩,(R Z1824 u44 44),Z2650⟩,⟨⟨Z391,Z3840,Z391,Z391⟩,(R u57 (R u26 Z1226 26) 57),(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨Z583,Z3944,Z583,Z583⟩,Z1471,Z2211,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4036,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1676 65),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3433⟩⟩,⟨⟨⟨Z189,Z3708,Z189,Z189⟩,(R Z1053 u69 69),Z1849,(R u120 Z2680 120)⟩,⟨⟨Z434,Z3877,Z434,Z434⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2067 57),(R u119 Z2844 119)⟩,⟨⟨(R Z630 u69 69),Z3968,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 (R u26 Z1494 26) 32),Z2269,(R u119 Z3245 119)⟩,⟨⟨(R u26 Z850 26),Z4085,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1715,(R u121 Z2519 121),Z3505⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3758,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),Z1895,Z2706⟩,⟨⟨(R Z500 u27 27),Z3902,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2107 121),(R u120 Z2896 120)⟩,⟨⟨(R u70 Z677 70),Z3992,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1550,Z2315,Z3327⟩,⟨⟨Z902,Z4117,Z902,Z902⟩,Z1746,Z2560,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z4150,Z977,Z977⟩,Z1799,(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3803,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u119 (R u71 Z1156 71) 119),(R u70 Z1949 70),Z2771⟩,⟨⟨Z562,Z3930,Z562,Z562⟩,Z1434,(R Z2168 u122 122),Z3095⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4018,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1640,Z2420,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1829,Z2657⟩,⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u119 (R u71 Z2003 71) 119),Z2797⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),(R Z2220 u123 123),Z3200⟩,⟨⟨(R u65 Z824 65),Z4041,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1684 65),Z2488,Z3439⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3715,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1060 6),Z1860,(R u120 Z2684 120)⟩,⟨⟨Z451,Z3881,Z451,Z451⟩,(R (R u26 Z1295 26) u58 58),(R u57 Z2076 57),(R u119 Z2849 119)⟩,⟨⟨(R u6 Z638 6),Z3974,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,(R Z2274 u112 112),Z3291⟩,⟨⟨(R u26 Z860 26),Z4102,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1724,(R u121 Z2528 121),Z3512⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R Z1904 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,(R u32 (R u26 Z1386 26) 32),Z2126,(R u120 Z2903 120)⟩,⟨⟨(R u7 Z691 7),Z3996,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1573 91),(R Z2326 u125 125),Z3337⟩,⟨⟨Z925,Z4122,Z925,Z925⟩,Z1752,(R Z2566 u58 58),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z935 91),Z4129,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1769,Z2574⟩,⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u6 Z1918 6),(R u119 Z2739 119)⟩,⟨⟨Z522,Z3917,Z522,Z522⟩,(R u26 Z1391 26),Z2144,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4003,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1584 u96 96),Z2362,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z4156,Z999,Z999⟩,Z1811,(R u119 Z2627 119)⟩,⟨⟨(R u1 Z376 1),Z3817,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1186 u56 56),(R u7 Z1962 7),(R u120 Z2781 120)⟩,⟨⟨Z574,Z3937,Z574,Z574⟩,Z1456,(R (R Z2194 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4025,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1653 1),Z2427,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,Z1836,(R Z2672 u56 56)⟩,⟨⟨Z417,Z3864,Z417,Z417⟩,(R u26 Z1271 26),(R u48 Z2022 48),(R u120 (R u119 Z2836 119) 120)⟩,⟨⟨Z616,Z3959,Z616,Z616⟩,(R u32 Z1485 32),Z2253,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4047,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1696,(R u57 Z2499 57),Z3477⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3722,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),(R Z1875 u5 5),Z2689⟩,⟨⟨(R Z472 u90 90),Z3886,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u91 Z1354 91),(R u121 Z2093 121),(R u120 (R u119 Z2888 119) 120)⟩,⟨⟨(R u70 Z661 70),Z3979,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1534,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3317⟩,⟨⟨Z878,Z4108,Z878,Z878⟩,Z1733,Z2541,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4134,Z951,Z951⟩,Z1778,(R Z2591 u122 122)⟩,⟨⟨Z315,Z3786,Z315,Z315⟩,(R Z1132 u55 55),(R u70 Z1935 70),Z2753⟩,⟨⟨(R Z550 u44 44),Z3921,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1395,Z2150,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4009,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1595 32),Z2374,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3644,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z4161,Z1003,Z1003⟩,(R Z1820 u44 44),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3835,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1216,(R u71 Z1991 71),Z2788⟩,⟨⟨Z578,Z3941,Z578,Z578⟩,Z1462,Z2203,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z802 1),Z4030,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1670 65),(R Z2432 u112 112),Z3425⟩⟩,⟨⟨⟨Z164,Z3692,Z164,Z164⟩,Z1045,Z1846,Z2677⟩,⟨⟨Z428,Z3874,Z428,Z428⟩,(R u26 Z1277 26),(R u120 Z2049 120),(R u120 (R u119 Z2840 119) 120)⟩,⟨⟨Z625,Z3965,Z625,Z625⟩,Z1491,Z2263,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,Z1705,(R u57 Z2506 57),Z3491⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3737,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),Z1886,Z2693⟩,⟨⟨Z481,Z3898,Z481,Z481⟩,(R u91 Z1365 91),(R u121 Z2102 121),(R u120 (R u119 Z2892 119) 120)⟩,⟨⟨(R u70 Z670 70),Z3987,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1543 32),Z2304,Z3321⟩,⟨⟨(R Z896 u90 90),Z4113,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1743,Z2551,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4139,Z972,Z972⟩,Z1794,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3792,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u119 (R u71 Z1152 71) 119),(R u70 Z1944 70),Z2761⟩,⟨⟨Z556,Z3927,Z556,Z556⟩,Z1421,(R Z2164 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4013,Z735,Z735⟩,(R (R u32 Z1611 32) u64 64),(R Z2379 u112 112),Z3382⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,Z1013,(R Z1825 u44 44),Z2651⟩,⟨⟨(R u65 Z396 65),Z3841,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),(R u71 Z1999 71),(R u120 Z2793 120)⟩,⟨⟨Z590,Z3945,Z590,Z590⟩,(R Z1476 u125 125),Z2214,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4037,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1679 65),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3434⟩⟩,⟨⟨⟨Z190,Z3710,Z190,Z190⟩,(R Z1054 u69 69),Z1850,Z2681⟩,⟨⟨(R u26 Z437 26),Z3878,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R u26 Z1292 26) u58 58),(R u57 Z2070 57),(R u119 Z2845 119)⟩,⟨⟨(R Z631 u69 69),Z3969,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1499 26),(R Z2270 u112 112),Z3247⟩,⟨⟨(R u26 Z854 26),Z4087,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1716,(R u121 Z2522 121),Z3508⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3759,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2710⟩,⟨⟨(R u91 Z503 91),Z3903,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2109 121),(R u120 Z2899 120)⟩,⟨⟨(R u70 Z679 70),Z3993,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1560 u27 27),Z2317,Z3331⟩,⟨⟨Z905,Z4118,Z905,Z905⟩,Z1748,(R Z2562 u58 58),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4151,Z979,Z979⟩,Z1800,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3805,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u70 Z1950 70),(R Z2776 u56 56)⟩,⟨⟨Z563,Z3933,Z563,Z563⟩,(R Z1450 u61 61),(R Z2169 u122 122),Z3096⟩,⟨⟨(R u32 Z751 32),Z4020,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1644 1),Z2421,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1830,Z2661⟩,⟨⟨(R u65 Z408 65),Z3860,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 (R u91 Z1258 91) 121),(R u119 (R u71 Z2004 71) 119),Z2804⟩,⟨⟨(R Z602 u5 5),Z3955,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),(R Z2221 u123 123),Z3204⟩,⟨⟨(R u65 Z826 65),Z4042,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1685 65),(R u57 Z2490 57),Z3441⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3716,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1063 6),Z1864,(R u120 Z2685 120)⟩,⟨⟨Z454,Z3882,Z454,Z454⟩,(R u91 Z1349 91),(R u57 Z2078 57),(R u119 Z2850 119)⟩,⟨⟨(R u6 Z641 6),Z3975,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1528 u90 90) u96 96),(R Z2275 u112 112),(R u120 Z3292 120)⟩,⟨⟨(R u26 Z863 26),Z4103,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1725,(R u121 Z2529 121),Z3514⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3773,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,Z1905,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u91 Z510 91),Z3911,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u32 (R u26 Z1387 26) 32),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1575,(R Z2327 u125 125),Z3339⟩,⟨⟨(R u91 Z926 91),Z4123,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1754,(R Z2567 u58 58),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z939 91),Z4130,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1774,Z2583⟩,⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u6 Z1921 6),(R u119 Z2742 119)⟩,⟨⟨Z527,Z3918,Z527,Z527⟩,(R u32 Z1392 32),Z2145,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z721 71),Z4004,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1588 32),Z2363,Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3633,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4157,Z1000,Z1000⟩,Z1812,(R u119 Z2632 119)⟩,⟨⟨(R u1 Z377 1),Z3823,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u120 Z1196 120),(R u7 Z1965 7),(R u120 Z2783 120)⟩,⟨⟨Z575,Z3938,Z575,Z575⟩,Z1457,(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z792,Z4026,Z792,Z792⟩,(R u1 Z1656 1),(R Z2429 u112 112),Z3418⟩⟩,⟨⟨⟨Z161,Z3682,Z161,Z161⟩,Z1037,Z1839,(R u120 Z2674 120)⟩,⟨⟨Z421,Z3866,Z421,Z421⟩,(R u26 Z1272 26),(R Z2034 u56 56),(R u120 (R u119 Z2837 119) 120)⟩,⟨⟨Z618,Z3960,Z618,Z618⟩,(R u26 Z1486 26),Z2257,Z3211⟩,⟨⟨(R u65 Z835 65),Z4078,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1698,(R u57 Z2502 57),Z3479⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),(R Z1876 u5 5),(R u120 Z2690 120)⟩,⟨⟨(R Z473 u90 90),Z3895,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u91 Z1356 91),(R u121 Z2096 121),(R u120 (R u119 Z2889 119) 120)⟩,⟨⟨(R u70 Z664 70),Z3980,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1536 32),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3318⟩,⟨⟨Z884,Z4110,Z884,Z884⟩,Z1736,Z2545,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4135,Z952,Z952⟩,Z1780,(R Z2592 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3787,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u119 (R u71 Z1146 71) 119),(R u70 Z1938 70),Z2758⟩,⟨⟨(R Z551 u44 44),Z3922,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1409 91),Z2154,Z3052⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1599 32),(R Z2376 u112 112),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4165,Z1004,Z1004⟩,(R Z1821 u44 44),Z2647⟩,⟨⟨(R u1 Z385 1),Z3837,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u26 Z1223 26) 57),(R u71 Z1993 71),(R u120 Z2790 120)⟩,⟨⟨Z579,Z3942,Z579,Z579⟩,Z1466,Z2205,Z3158⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1673 65),(R Z2433 u112 112),Z3427⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,Z1048,Z1847,(R u120 Z2678 120)⟩,⟨⟨(R u26 Z431 26),Z3875,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u26 Z1283 26),(R Z2059 u112 112),(R u120 (R u119 Z2841 119) 120)⟩,⟨⟨(R Z627 u69 69),Z3966,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 (R u26 Z1492 26) 32),Z2264,(R (R (R (R Z3236 u47 47) u55 55) u59 59) u64 64)⟩,⟨⟨(R u26 Z847 26),Z4083,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1707,Z2511,Z3500⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3739,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1089 70),Z1889,Z2697⟩,⟨⟨Z487,Z3900,Z487,Z487⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2104 121),(R u120 (R u119 Z2893 119) 120)⟩,⟨⟨(R u70 Z674 70),Z3988,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1544 32),Z2306,Z3323⟩,⟨⟨(R Z897 u90 90),Z4114,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1744,Z2553,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z4147,Z973,Z973⟩,Z1795,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3800,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1946 70),Z2762⟩,⟨⟨Z557,Z3928,Z557,Z557⟩,(R (R Z1427 u90 90) u96 96),(R Z2166 u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z739,Z4014,Z739,Z739⟩,(R (R u32 Z1612 32) u64 64),(R Z2381 u112 112),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,Z1827,Z2655⟩,⟨⟨(R u65 Z399 65),Z3854,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),(R u119 (R u71 Z2000 71) 119),(R u120 Z2794 120)⟩,⟨⟨Z596,Z3946,Z596,Z596⟩,(R Z1477 u125 125),(R Z2217 u123 123),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z814,Z4038,Z814,Z814⟩,(R u65 Z1681 65),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3436⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3712,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1056 u69 69),Z1851,Z2682⟩,⟨⟨(R u26 Z440 26),Z3879,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R u26 Z1293 26) u58 58),(R u57 Z2072 57),(R u119 Z2846 119)⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,(R u26 Z1500 26),(R Z2271 u112 112),(R u119 Z3257 119)⟩,⟨⟨(R u26 Z856 26),Z4088,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1721,(R u121 Z2523 121),Z3509⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3760,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R Z1901 u69 69),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R (R u91 Z1374 91) u123 123),Z2112,(R u120 Z2900 120)⟩,⟨⟨Z686,Z3994,Z686,Z686⟩,(R u91 Z1571 91),(R Z2323 u125 125),Z3333⟩,⟨⟨(R Z919 u27 27),Z4120,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1749,(R Z2563 u58 58),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4152,Z986,Z986⟩,Z1803,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z368,Z3806,Z368,Z368⟩,Z1164,(R u70 Z1951 70),(R Z2777 u56 56)⟩,⟨⟨Z568,Z3934,Z568,Z568⟩,(R Z1451 u61 61),Z2170,Z3097⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4021,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1647 1),Z2422,Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1833,Z2662⟩,⟨⟨(R u65 Z409 65),Z3861,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1260 121),Z2011,(R u120 (R u119 Z2833 119) 120)⟩,⟨⟨Z607,Z3956,Z607,Z607⟩,Z1481,(R Z2222 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4043,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1687,(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3718,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1067 6),Z1866,(R u120 Z2686 120)⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,(R u91 Z1350 91),(R u57 Z2080 57),(R u119 Z2858 119)⟩,⟨⟨(R u6 Z644 6),Z3976,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1529 u90 90) u96 96),Z2276,(R u120 Z3295 120)⟩,⟨⟨Z868,Z4104,Z868,Z868⟩,Z1727,(R u121 Z2531 121),Z3515⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u6 Z1909 6),(R u119 Z2730 119)⟩,⟨⟨(R u91 Z512 91),Z3912,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u32 (R u26 Z1388 26) 32),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1576,(R Z2328 u125 125),Z3341⟩,⟨⟨Z928,Z4125,Z928,Z928⟩,Z1757,Z2568,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
