import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2457220 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127590573) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3178861) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559979) (lf 128658296356966) (lf 105016045559979) (lf 105016045559979)) (lf 46734814781461)) (node (node (lf 1433745) (lf 210015244632158) (lf 1433745) (lf 1433745)) (node (lf 89464347790445215167578120) (lf 14630821978) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 34638576148527) (lf 68725718605909)) (node (node (lf 47832447049751) (lf 3244315) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 14362001425) (lf 16040452263) (lf 16040452263)) (lf 11953868503918561476612) (lf 6913024035)) (node (node (lf 1946378261) (lf 3440961) (lf 1946378261) (lf 1946378261)) (node (lf 11437233557518980268054) (lf 119858981978166) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1053962173398221003) (lf 15638257893))) (node (node (node (lf 1597587) (lf 17114718439) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 52232641470487)) (node (node (lf 1450129) (lf 16980582593) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 1187847) (lf 129204227498147) (lf 129204227498147)) (lf 105015911309487) (lf 139103053766813)) (node (node (lf 7896026202252887867526) (lf 3309861) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 17046683665) (lf 3959857203) (lf 3959857203)) (lf 56630687883331) (lf 57731139264549)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 61030076801099))) (node (node (node (lf 1122439) (lf 1958097) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 3539325) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 95509714830349899919622172) (lf 8120967253)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 14362001415) (lf 4094009381) (lf 4094009381)) (lf 11806208975238779568176) (lf 69825364451415)) (node (node (lf 101715094446217) (lf 3522861) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 139648178307096) (lf 12550824099) (lf 12550824099)) (lf 15637995717) (lf 128108474179749)) (node (node (lf 86441664369572614550798358) (lf 3227993) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 125358553464916) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 129207851638955))) (node (node (node (lf 1679505) (lf 16712016057) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 10201636888) (lf 127005875364007) (lf 127005875364007)) (lf 7084401006900703232156) (lf 12765570287405265141786)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 17046683655) (lf 3288719399) (lf 3288719399)) (lf 5033746499) (lf 1144036915530023070)) (node (node (lf 10404369013426501148690) (lf 3473719) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (lf 58829174300739) (lf 13208364209366475784230)) (node (node (lf 53328528793625) (lf 3342691) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116998273120780468) (lf 126458467762266) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1712335) (lf 13429788191944442740780)))) (node (node (node (node (lf 548871) (lf 61030076833871) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 3162479) (lf 6644129827) (lf 6644129827)) (node (lf 103916399583387) (lf 136355146301546) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293)) (node (node (lf 1695879) (lf 1720444884026638398) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (lf 69823216705567) (lf 68725987057749)) (node (node (lf 84023517546408279781031942) (lf 3490079) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 26941189365801) (lf 786449) (lf 26941189365801) (lf 26941189365801)) (lf 14295802051) (lf 15504023779)) (node (node (lf 4093911069) (lf 3490115) (lf 4093911069) (lf 4093911069)) (node (lf 101717107957927) (lf 128655075131446) (lf 101717107957927) (lf 101717107957927)) (lf 5436448843) (lf 1908967))) (node (node (node (lf 73733) (lf 17114718383) (lf 73733) (lf 73733)) (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 122609976533143)) (node (node (lf 1812111379) (lf 3162371) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 327687) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866527) (lf 995415378645057692)) (node (node (lf 18143619768341) (lf 3326247) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 100065759117336) (lf 3691405347) (lf 3691405347)) (lf 12027736550504854511622) (lf 59930430971941)) (node (node (lf 8117414157133615939732) (lf 3211601) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136309) (lf 117660629778496) (lf 66524279136309) (lf 66524279136309)) (lf 15906480325) (lf 13355938164705535475754))) (node (node (node (lf 1122313) (lf 1908945) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 3441023) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 1549304248285167640)) (node (node (lf 15944596496403) (lf 3227913) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879686315) (lf 786439) (lf 11879686315) (lf 11879686315)) (lf 11806208974138999439392) (lf 69825364418591)) (node (node (lf 828750302635278472) (lf 3260721) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538930286643) (lf 12885426216) (lf 33538930286643) (lf 33538930286643)) (lf 15638077637) (lf 1044961022799544484)) (node (node (lf 14966595743) (lf 3490139) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 138552693194836) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 1062978719843958954))) (node (node (node (lf 1679517) (lf 208915598770268) (lf 1679517) (lf 1679517)) (node (lf 1035927981531652230) (lf 12080685108) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9298010295745849426076) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 327697) (lf 4228243499) (lf 4228243499)) (lf 97322144410151951708749891) (lf 6510338129)) (node (node (lf 120407060603027) (lf 3440955) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 119858847760436) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 127008828350631)) (node (node (lf 53330676293661) (lf 3457381) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399027) (lf 139652607492186) (lf 34638710399027) (lf 34638710399027)) (lf 5704933443) (lf 15906726061)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438291535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3342703) (lf 12013838499) (lf 12013838499)) (node (lf 102816351084699) (lf 139654620758136) (lf 102816351084699) (lf 102816351084699)) (lf 120960574849172)) (node (node (lf 927837191354318982) (lf 140203706269886) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 15704563818) (lf 58827831861283) (lf 58827831861283)) (lf 106115691405495) (lf 68725718556749)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 15435874321) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 6241624093) (lf 3162439) (lf 6241624093) (lf 6241624093)) (node (lf 105015642841255) (lf 105565599039546) (lf 105015642841255) (lf 105015642841255)) (lf 7315529805) (lf 16712016101))) (node (node (node (lf 1122437) (lf 140203773485263) (lf 1122437) (lf 1122437)) (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 122060220711062)) (node (node (lf 5570224147) (lf 3227907) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 12214255623) (lf 1417261) (lf 1417261)) (lf 9371810785588751548590) (lf 1826911)) (node (node (lf 2214797333) (lf 3457321) (lf 2214797333) (lf 2214797333)) (node (lf 92484965266054652776169490) (lf 117657945423896) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15503843527) (lf 13134550210374361710628)) (node (node (lf 4228128799) (lf 3277139) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 126456722931776) (lf 31339772715033) (lf 31339772715033)) (lf 5436465227) (lf 131407546245323))) (node (node (node (lf 368657) (lf 811059) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 57349) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021045) (lf 51133398278171)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15435874311) (lf 11879686309) (lf 11879686309)) (lf 12953575585) (lf 122610245099679)) (node (node (lf 50029859676187) (lf 3391797) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661834773) (lf 786472) (lf 33538661834773) (lf 33538661834773)) (lf 114362498449544) (lf 61029942616163)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 125358687682646) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 59930565189709))) (node (node (node (lf 385041) (lf 1711436585126035516) (lf 385041) (lf 385041)) (node (lf 57727112241189) (lf 12483338298) (lf 57727112241189) (lf 57727112241189)) (lf 35738356244527) (lf 120960977551514)) (node (node (lf 7822122132367603810436) (lf 3293461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 12986944728738600452128)) (node (node (lf 120409073901723) (lf 3277117) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 128654940913716) (lf 846776247694688404) (lf 846776247694688404)) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638576115739) (lf 16643981408) (lf 34638576115739) (lf 34638576115739)) (lf 5839151123) (lf 139104127639757)))) (node (node (node (node (lf 1204359) (lf 16040943847) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 3424627) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 120960574849172)) (node (node (lf 401425) (lf 2089209) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 16912523388) (lf 96218878664867) (lf 96218878664867)) (lf 106115691372719) (lf 121510733455565)) (node (node (lf 118209782145171) (lf 3522851) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460909) (lf 16643981329) (lf 12953460909) (lf 12953460909)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 12684861595) (lf 3162443) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552530070) (lf 12483035194) (lf 855785096552530070) (lf 855785096552530070)) (lf 100344827939109294114947140) (lf 61030211084331))) (node (node (node (lf 73735) (lf 9372022478413690945710) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 5839167513)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 12885426183) (lf 7315234859) (lf 7315234859)) (lf 9371806279240076607646) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 3244331) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 126454038577176) (lf 12148170899) (lf 12148170899)) (lf 127008023044291) (lf 128108474425509)) (node (node (lf 6375596059) (lf 3408215) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 139650862661696) (lf 35737953542169) (lf 35737953542169)) (lf 6375989323) (lf 130307900137643))) (node (node (node (lf 630829) (lf 1851570) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 1187845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557138589) (lf 12765570287955625001034)) (node (node (lf 83418980732527781374738436) (lf 3326221) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 16643981319) (lf 15906349229) (lf 15906349229)) (lf 1597507) (lf 140202699579551)) (node (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 16643981352) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 127557309071496) (lf 13208364209916567371846)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 138552827412566) (lf 136902151184565) (lf 136902151184565)) (lf 8781650092566125297862) (lf 68726792429645))) (node (node (node (lf 647199) (lf 16980353213) (lf 647199) (lf 647199)) (node (lf 57727649128485) (lf 14228168788) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211743) (lf 53332555817037)) (node (node (lf 30238247673875) (lf 3424537) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 12885426193) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 6778806339)) (node (node (lf 981886983952629915) (lf 3309887) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (lf 129207314800843) (lf 66527500755045)) (node (node (lf 864779649611399312) (lf 3391851) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 15906676909))))) (node (node (node (node (node (lf 286725) (lf 9298226494919463764140) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3195245) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559963) (lf 136354877866086) (lf 105016045559963) (lf 105016045559963)) (lf 6241820741)) (node (node (lf 1695889) (lf 210015244632126) (lf 1695889) (lf 1695889)) (node (lf 89464347826474012186542088) (lf 786437) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148511) (lf 68725718605901)) (node (node (lf 84022336846697872777953286) (lf 3277083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 14362484822) (lf 16040583343) (lf 16040583343)) (lf 11953940561512599404548) (lf 7181459523)) (node (node (lf 4093878299) (lf 3473729) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 12214599734) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053962173263995074) (lf 136904835916005))) (node (node (node (lf 1597603) (lf 16040911055) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026781) (lf 47834326425623)) (node (node (lf 1712273) (lf 2072769) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 1187975) (lf 129205167038635) (lf 129205167038635)) (lf 105015911309471) (lf 139103053717709)) (node (node (lf 7896026205551489900678) (lf 3211559) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 17046839422) (lf 3557187619) (lf 3557187619)) (lf 56630687948871) (lf 59930162520101)) (node (node (lf 12684861589) (lf 3457357) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 61030076801067))) (node (node (node (lf 1237127) (lf 1941737) (lf 1237127) (lf 1237127)) (node (lf 1026919682161262724) (lf 3359103) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 95509714816837451367415836) (lf 6510256153)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 14362402902) (lf 7315234853) (lf 7315234853)) (lf 11806208975238779568160) (lf 69825364451407)) (node (node (lf 720660063086346376) (lf 3178801) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 12080021544) (lf 12550824083) (lf 12550824083)) (lf 13356277897) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3359067) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 126458065109076) (lf 35737953443865) (lf 35737953443865)) (lf 100949364644900102929465414) (lf 1071986469458690250))) (node (node (node (lf 1286277) (lf 16712007864) (lf 1286277) (lf 1286277)) (node (lf 819750800901554310) (lf 327685) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808194401697964) (lf 122610379350219)) (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 17046757502) (lf 4228259887) (lf 4228259887)) (lf 5570617411) (lf 1144036915261587614)) (node (node (lf 102815008792731) (lf 3522871) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (lf 58829979639883) (lf 128108608643239)) (node (node (lf 53330676293663) (lf 3375461) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116998273120780440) (lf 128657491050586) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1712333) (lf 15906726117)))) (node (node (node (node (lf 286739) (lf 61030076833839) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3211631) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911276715) (lf 138554169589866) (lf 105015911276715) (lf 105015911276715)) (lf 12544200348022960848916)) (node (node (lf 1433759) (lf 17114718431) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 15435874309) (lf 58827831877675) (lf 58827831877675)) (lf 69823216672815) (lf 53332555767837)) (node (node (lf 87421443301523) (lf 3522847) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 1187936) (lf 35737416622121) (lf 35737416622121)) (lf 15369543875) (lf 15772459235)) (node (node (lf 6241394717) (lf 3178821) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (lf 5167996997) (lf 16712016103))) (node (node (node (lf 172037) (lf 140203773485287) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 14899929286)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 1105960) (lf 129205167022243) (lf 129205167022243)) (lf 140200551833775) (lf 1135028616763703452)) (node (node (lf 2214797335) (lf 3375401) (lf 2214797335) (lf 2214797335)) (node (lf 3691405331) (lf 102264782405656) (lf 3691405331) (lf 3691405331)) (lf 14430036163) (lf 59930162274341)) (node (node (lf 1302559) (lf 3244369) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 119859653066816) (lf 35737953558569) (lf 35737953558569)) (lf 15906611405) (lf 13355938164705535279146))) (node (node (node (lf 9739988966106397196292) (lf 1908913) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56627600613411) (lf 3473791) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472891) (lf 1794139)) (node (node (lf 29138736029715) (lf 3260681) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 1106016) (lf 11611234469) (lf 11611234469)) (lf 106115691421881) (lf 105784551419033653416149022)) (node (node (lf 828750302635262088) (lf 3309873) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339638579237) (lf 14227767336) (lf 31339638579237) (lf 31339638579237)) (lf 14027366537) (lf 1062975421309026468)) (node (node (lf 10671579287) (lf 3539291) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 1071985919098699946))) (node (node (node (lf 1679533) (lf 208915598770236) (lf 1679533) (lf 1679533)) (node (lf 8486322024707295297670) (lf 12214255621) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298023808193998979228) (lf 122060556427466)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1187880) (lf 7449468971) (lf 7449468971)) (lf 13356277955) (lf 6510338081)) (node (node (lf 120409073885339) (lf 3473723) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 12080382004) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 53330676293657) (lf 3539301) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064487963) (lf 15301640288) (lf 33539064487963) (lf 33539064487963)) (lf 5704933395) (lf 139104127639781)))) (node (node (node (node (lf 1204357) (lf 69826438291503) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3482023) (lf 15235063971) (lf 15235063971)) (node (lf 7010609527555859234970) (lf 139654889193596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14765695124)) (node (node (lf 1187857) (lf 17114833145) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 16643981317) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405487) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 3359011) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 15436226662) (lf 106114751783085) (lf 106114751783085)) (lf 14295867589) (lf 15504007363)) (node (node (lf 85837127663781805736280084) (lf 3211591) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (lf 6241755205) (lf 2040041))) (node (node (node (lf 1220741) (lf 140203773485231) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 3219847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977629) (lf 122060220711062)) (node (node (lf 3422773267) (lf 3252619) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 12214919222) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751548574) (lf 53332690034775)) (node (node (lf 84626873552489231146975240) (lf 3522857) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282405043) (lf 119856968712216) (lf 12282405043) (lf 12282405043)) (lf 15503909063) (lf 13134568224772871192612)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 128655746220096) (lf 66524279136297) (lf 66524279136297)) (lf 6376005711) (lf 131407546245291))) (node (node (node (lf 630801) (lf 679987) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 1105925) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021037) (lf 51133398212635)) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 15436144742) (lf 12685025453) (lf 12685025453)) (lf 12953559225) (lf 140202699612367)) (node (node (lf 32437539397651) (lf 3424565) (lf 32437539397651) (lf 32437539397651)) (node (lf 29140480991253) (lf 15301640232) (lf 29140480991253) (lf 29140480991253)) (lf 1044949476048404616) (lf 61029942616103)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 126458199326806) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 59930565189677))) (node (node (node (lf 647185) (lf 1711436585126035516) (lf 647185) (lf 647185)) (node (lf 57727649128487) (lf 12885426181) (lf 57727649128487) (lf 57727649128487)) (lf 35738356244511) (lf 122060489179290)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 12215001142) (lf 11879702699) (lf 11879702699)) (lf 15235342531) (lf 1859683)) (node (node (lf 120409073868947) (lf 3309885) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 136351522422836) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 106113677893785) (lf 3457383) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576050203) (lf 16912449632) (lf 34638576050203) (lf 34638576050203)) (lf 6107586627) (lf 139104127639725)))) (node (node (node (node (lf 1335431) (lf 17114718443) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 3473779) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 1761367)) (node (node (lf 663569) (lf 17114800321) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 17046683653) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372703) (lf 139103053766869)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 864788446912544912) (lf 16644186232) (lf 864788446912544912) (lf 864788446912544912)) (lf 8412670172895966150788) (lf 8634112179769926238370)) (node (node (lf 14832345243) (lf 3195211) (lf 14832345243) (lf 14832345243)) (node (lf 828762948696850582) (lf 125356808634426) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027432139) (lf 59930565173323))) (node (node (node (lf 188423) (lf 1958125) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 8120967255)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 12886007872) (lf 3288703013) (lf 3288703013)) (lf 1581121) (lf 69825498701911)) (node (node (lf 88520954929289) (lf 3260715) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550856883) (lf 128653061865496) (lf 12550856883) (lf 12550856883)) (lf 127008023109831) (lf 130307497681093)) (node (node (lf 4228112407) (lf 3424599) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 117661971955796) (lf 66524816023605) (lf 66524816023605)) (lf 7449731147) (lf 131407411962059))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 1089553) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472885) (lf 12765570287955625000986)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 16644104312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4765294659) (lf 1144036915530088654)) (node (node (lf 50031738707987) (lf 3359031) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 16912449576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 35736342749213) (lf 3514795) (lf 35736342749213) (lf 35736342749213)) (node (lf 136901614280857) (lf 139652339056726) (lf 136901614280857) (lf 136901614280857)) (lf 1712209) (lf 68726792429613))) (node (node (node (lf 647215) (lf 139104060407996) (lf 647215) (lf 647215)) (node (lf 57728185999397) (lf 14362001413) (lf 57728185999397) (lf 57728185999397)) (lf 69823350956087) (lf 68725987057755)) (node (node (lf 30238650343447) (lf 3490073) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 12886089792) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 6778806307)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93694038668630720082395158) (lf 105565330604086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (node (lf 11584825526706189451290) (lf 136354743648356) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933397) (lf 16980484301))))) (node (node (node (node (node (lf 155655) (lf 1957999) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 3309933) (lf 6644097059) (lf 6644097059)) (node (lf 103916399648939) (lf 138553901154406) (lf 103916399648939) (lf 103916399648939)) (lf 6241820693)) (node (node (lf 1302663) (lf 210015244501054) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678582280) (lf 1089632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 68725718605853)) (node (node (lf 84023517438318590189256710) (lf 3391773) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 11953940565910645915652) (lf 7181459491)) (node (node (lf 6241361947) (lf 3522881) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1053962173398212802) (lf 15638257893))) (node (node (node (lf 873787397950718084) (lf 16040911023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 3408249) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311931) (lf 52232641372183)) (node (node (lf 1204243) (lf 2040001) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 140200551866551) (lf 139103053717661)) (node (node (lf 7896026205551422750854) (lf 3227943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 10200875032) (lf 3557187603) (lf 3557187603)) (lf 12027664488512300269574) (lf 55531981545509)) (node (node (lf 14832345237) (lf 3490127) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 139650460008506) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 58830516477995))) (node (node (node (lf 1368199) (lf 1941713) (lf 1368199) (lf 1368199)) (node (lf 1026919682631049348) (lf 3383707) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557187765) (lf 8120868889)) (node (node (lf 801725406134829203) (lf 3178761) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315365933) (lf 14630469639) (lf 7315365933) (lf 7315365933)) (lf 11806208975238779502624) (lf 69825364451359)) (node (node (lf 828750302635278484) (lf 3211569) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6863008549520194945170) (lf 12214255656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027382921) (lf 1062977070778040516)) (node (node (lf 10805829783) (lf 3391835) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 128657088397396) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 1071986469458690218))) (node (node (node (lf 1417349) (lf 2072701) (lf 1417349) (lf 1417349)) (node (lf 1035923583015338118) (lf 1089576) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9298023808194401697948) (lf 122610379350171)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 10200743953) (lf 7449485359) (lf 7449485359)) (lf 5570650179) (lf 6510338141)) (node (node (lf 120407194837147) (lf 3359035) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (lf 58829979607107) (lf 131407143526599)) (node (node (lf 35736342732825) (lf 3391845) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116998273120764056) (lf 136354072559706) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 5839167571) (lf 16980484331)))) (node (node (node (node (lf 548883) (lf 69826438324303) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (node (lf 105015911276699) (lf 139653681234026) (lf 105015911276699) (lf 105015911276699)) (lf 121510330671253)) (node (node (lf 1695903) (lf 17114718399) (lf 1695903) (lf 1695903)) (node (lf 58827026554915) (lf 15436128358) (lf 58827026554915) (lf 58827026554915)) (lf 69823216672799) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 3178785) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 15301640209) (lf 35737416605737) (lf 35737416605737)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 4093878293) (lf 3227973) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091735) (lf 138550679928886) (lf 105015777091735) (lf 105015777091735)) (lf 6241755211) (lf 16712016101))) (node (node (node (lf 303109) (lf 131407411994831) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 14899929238)) (node (node (lf 5570207763) (lf 3195139) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 12080021511) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551833759) (lf 1135028616763637916)) (node (node (lf 1677910025) (lf 3408169) (lf 1677910025) (lf 1677910025)) (node (lf 3959840803) (lf 105563317338136) (lf 3959840803) (lf 3959840803)) (lf 15503777987) (lf 13134568226422340206660)) (node (node (lf 2214846491) (lf 3342673) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558553) (lf 12885688384) (lf 35737953558553) (lf 35737953558553)) (lf 8707854109071898132676) (lf 13355929156955920744490))) (node (node (node (lf 684626317392527492) (lf 1071986469257216176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628003282983) (lf 3506559) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 52233044189211)) (node (node (lf 29139004465171) (lf 3293449) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 12953575613) (lf 122610245099727)) (node (node (lf 1269787) (lf 3195187) (lf 1269787) (lf 1269787)) (node (lf 31339638579221) (lf 14362001448) (lf 31339638579221) (lf 31339638579221)) (lf 15637979273) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3277149) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 119861129461846) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 208915598639164) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 12214902838) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 122060556427418)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 6510321745)) (node (node (lf 102815008776339) (lf 3522875) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 125356405981236) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 87045020344130017658339344) (lf 3359079) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064422427) (lf 15435874400) (lf 33539064422427) (lf 33539064422427)) (lf 6107619411) (lf 130307900350669)))) (node (node (node (node (lf 1335429) (lf 13503516619794991923246) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 14295793812)) (node (node (lf 139273) (lf 2089213) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 16644087928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405471) (lf 105180088500219139439820828)) (node (node (lf 118209782161559) (lf 3391779) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702701) (lf 15704342545) (lf 11879702701) (lf 11879702701)) (lf 15369609413) (lf 15504007331)) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 117660227125306) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 1925227))) (node (node (node (lf 1351813) (lf 140203773452495) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 6510272597)) (node (node (lf 5570256915) (lf 3260675) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 12482723847) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751483038) (lf 53332690034767)) (node (node (lf 88520954929301) (lf 3162411) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 10201333784) (lf 12550840499) (lf 12550840499)) (lf 118211393151171) (lf 13134568226422339960868)) (node (node (lf 2080595991) (lf 3424597) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 136352327729216) (lf 66524279136281) (lf 66524279136281)) (lf 7449747535) (lf 130307900334283))) (node (node (node (lf 368669) (lf 203416228479026) (lf 368669) (lf 368669)) (node (lf 88858040197222780681601030) (lf 1089543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021021) (lf 52232909905947)) (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 15704342535) (lf 12684992677) (lf 12684992677)) (lf 12953559201) (lf 140202699612319)) (node (node (lf 50029725442067) (lf 3473717) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538930286629) (lf 15435874344) (lf 33538930286629) (lf 33538930286629)) (lf 127556637982856) (lf 61029808365607)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 16040714439) (lf 68726792478797))) (node (node (node (lf 647175) (lf 16980484317) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 12885991488) (lf 31339370061861) (lf 31339370061861)) (lf 69823350956091) (lf 1810525)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 15235375299) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3211583) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 725166411895472272) (lf 3539303) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11584834534455804051498) (lf 17046683744) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586579) (lf 16980484325)))) (node (node (node (node (lf 1597575) (lf 16040943823) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3506547) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 6376054855)) (node (node (lf 1187977) (lf 2089153) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 17046741118) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117047) (lf 121510733455517)) (node (node (lf 6715326495144419672198) (lf 3195173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 16912449553) (lf 1466419) (lf 1466419)) (lf 1630279) (lf 1876069)) (node (node (lf 10805813397) (lf 3244363) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 126456320278586) (lf 855785096552431766) (lf 855785096552431766)) (lf 13758980293) (lf 59930565173291))) (node (node (node (lf 319495) (lf 1958121) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3473789) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 6510272537)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 14227767303) (lf 4094042157) (lf 4094042157)) (lf 35738356260913) (lf 69825498701903)) (node (node (lf 101715094462601) (lf 3309867) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282388643) (lf 136349643374616) (lf 12282388643) (lf 12282388643)) (lf 8486466157489704943750) (lf 125909316706469)) (node (node (lf 6375596055) (lf 3473751) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 119860995244116) (lf 31339638497305) (lf 31339638497305)) (lf 6375989319) (lf 131407411962027))) (node (node (node (lf 1286289) (lf 8121032761) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 1187973) (lf 127005338427555) (lf 127005338427555)) (lf 139100905971885) (lf 12765570287955624935450)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 16912449543) (lf 1433647) (lf 1433647)) (lf 5033730115) (lf 1004422578034032798)) (node (node (lf 10404224882845128286226) (lf 3408183) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 17046683688) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979623499) (lf 13208337187768711561254)) (node (node (lf 53328528793629) (lf 3195235) (lf 53328528793629) (lf 53328528793629)) (node (lf 136902151184537) (lf 14630518874) (lf 136902151184537) (lf 136902151184537)) (lf 53331750412365) (lf 13429720636300764741676))) (node (node (node (lf 9961593105864873607174) (lf 2089087) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89462576903014139050622984) (lf 14362386518) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956079) (lf 53332555816989)) (node (node (lf 47832447000599) (lf 3162395) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 14227767313) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 7181492323)) (node (node (lf 1286173) (lf 3375425) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947558) (lf 116560447045686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (node (lf 11584834533905444192282) (lf 138553766936676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995625029) (lf 16980484269))))) (node (node (node (node (node (lf 286727) (lf 69826438324327) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 3342701) (lf 3422904355) (lf 3422904355)) (node (lf 103916399648923) (lf 139653412798566) (lf 103916399648923) (lf 103916399648923)) (lf 5704818709)) (node (node (lf 1433735) (lf 1720444884026638398) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705583) (lf 53332555767885)) (node (node (lf 84023517546408279848181766) (lf 3522845) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 13758931139) (lf 106993846205060452603936802)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091763) (lf 126456051843126) (lf 105015777091763) (lf 105015777091763)) (lf 1679437) (lf 16712016103))) (node (node (node (lf 1089541) (lf 17114718415) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 3424633) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504365) (lf 12617996332616565440534)) (node (node (lf 1543675923) (lf 139654890193088) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 10201653272) (lf 129204361715875) (lf 129204361715875)) (lf 140200551866543) (lf 1135028616763703500)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 98966247473176) (lf 3959873587) (lf 3959873587)) (lf 12027736550504384708614) (lf 59930430971973)) (node (node (lf 14832607389) (lf 3178833) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 116561118134336) (lf 31339772813337) (lf 31339772813337)) (lf 14832738501) (lf 13355938164705535475786))) (node (node (node (lf 1630343) (lf 1941681) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3408255) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 8120967193)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 14630838362) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11806208975238511067168) (lf 69825364418639)) (node (node (lf 828746454143238280) (lf 3244337) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 12482723880) (lf 1482805) (lf 1482805)) (lf 15637995657) (lf 1062977070778040484)) (node (node (lf 12819112095) (lf 3440987) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 1071986469458493610))) (node (node (node (lf 1417373) (lf 68726792364093) (lf 1417373) (lf 1417373)) (node (lf 1035927981061849222) (lf 12080021509) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9298023808194401632412) (lf 121510733373595)) (node (node (lf 99516339658901) (lf 3522835) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 10201735192) (lf 3154468903) (lf 3154468903)) (lf 6644392003) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 3391803) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (lf 12175256455500821782594) (lf 131407143526567)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (lf 6107603027) (lf 15906726093)))) (node (node (node (node (lf 548899) (lf 69826438324271) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (node (lf 105015911211163) (lf 138555109113976) (lf 105015911211163) (lf 105015911211163)) (lf 14765695172)) (node (node (lf 1695919) (lf 17114587327) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 15704342533) (lf 58827831894059) (lf 58827831894059)) (lf 96111964126363120197550110) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 3211553) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215841098488869093392) (lf 15302008932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 6241361941) (lf 3342661) (lf 6241361941) (lf 6241361941)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (lf 7315497035) (lf 1908965))) (node (node (node (lf 565253) (lf 131407411994799) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 14430027926)) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 12080701492) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7084410014100092207262) (lf 1135028616360984732)) (node (node (lf 3825410071) (lf 3424553) (lf 3825410071) (lf 3825410071)) (node (lf 3959840787) (lf 116558433779736) (lf 3959840787) (lf 3959840787)) (lf 14430101703) (lf 13134568226422340206628)) (node (node (lf 2214846487) (lf 3227987) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023607) (lf 125357211287616) (lf 66524816023607) (lf 66524816023607)) (lf 1695823) (lf 13355938164155175485482))) (node (node (node (lf 237585) (lf 811091) (lf 237585) (lf 237585)) (node (lf 56628540153895) (lf 3539327) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665309) (lf 51133398278219)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 12953575609) (lf 140202699612375)) (node (node (lf 32437673631771) (lf 3375413) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 14630469672) (lf 33538661834789) (lf 33538661834789)) (lf 127557309087940) (lf 1892455)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297269) (lf 14362083414) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 68726792478821))) (node (node (node (lf 253969) (lf 1711436585126035516) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 12482723845) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244535) (lf 999920078253801626)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 15235326147) (lf 6510321697)) (node (node (lf 120407194820755) (lf 3178813) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 126455917625396) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 87046200935750735069642768) (lf 3408231) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638576115755) (lf 15704342624) (lf 34638576115755) (lf 34638576115755)) (lf 5839151171) (lf 130307900350637)))) (node (node (node (node (lf 1597573) (lf 13503584176538449985582) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3391859) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 120960574849172)) (node (node (lf 270353) (lf 17114833089) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 16912449541) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200686117051) (lf 105181121531399715324264476)) (node (node (lf 118208171532435) (lf 3457315) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953460911) (lf 15704662122) (lf 12953460911) (lf 12953460911)) (lf 15369674949) (lf 15772442819)) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530086) (lf 119859250413626) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 61030211084363))) (node (node (node (lf 1613957) (lf 140203773452463) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 8120885333)) (node (node (lf 82814444134824463330082835) (lf 3326211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 12483354682) (lf 4094009387) (lf 4094009387)) (lf 9371810785588483047582) (lf 69825498701915)) (node (node (lf 84122774184073) (lf 3195179) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 125354526933016) (lf 12148170915) (lf 12148170915)) (lf 127007486173379) (lf 128108474425541)) (node (node (lf 4228112411) (lf 3359063) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 138551351017536) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 130307900334251))) (node (node (node (lf 630813) (lf 1859763) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 139269) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557138605) (lf 50033349713947)) (node (node (lf 83417800140907063963435012) (lf 3293453) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 15704580202) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 15704342568) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 127557309087880) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703129) (lf 136353804124246) (lf 106115288703129) (lf 106115288703129)) (lf 16040845519) (lf 68726792478765))) (node (node (node (lf 385055) (lf 16980484285) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 14227767301) (lf 26940786647049) (lf 26940786647049)) (lf 35738356211759) (lf 53332555817045)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 1017924579749298371) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 3277119) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 139650057355316) (lf 34638307680295) (lf 34638307680295)) (lf 129206509461699) (lf 1908841)) (node (node (lf 864779649745649808) (lf 3359083) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11584834534455804051482) (lf 126459138850916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 102157552558725185994768402) (lf 15906676941)))) (node (node (node (node (lf 1335443) (lf 16040943791) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3539315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 52232641470535)) (node (node (lf 1319057) (lf 2072825) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 139271) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117039) (lf 139103053766861)) (node (node (lf 7895918115861830975622) (lf 3227941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 16912621692) (lf 3691421747) (lf 3691421747)) (lf 56630151012419) (lf 59930430972003)) (node (node (lf 12684894365) (lf 3293515) (lf 12684894365) (lf 12684894365)) (node (lf 855784546461073558) (lf 128655343566906) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738507) (lf 59930564976683))) (node (node (node (lf 581639) (lf 16040927409) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 3506557) (lf 810742502000967812) (lf 810742502000967812)) (lf 95507501207548606221221916) (lf 8120885273)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 14228185172) (lf 7315267629) (lf 7315267629)) (lf 35738356260897) (lf 69825498701855)) (node (node (lf 88520954912905) (lf 3326251) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 138548666662936) (lf 12282388627) (lf 12282388627)) (lf 14027382981) (lf 130307766132933)) (node (node (lf 6375858207) (lf 3178841) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 14227865684) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 131407411765419))) (node (node (node (lf 1417361) (lf 206716307046456) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 10200743941) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971869) (lf 12765561280206010400794)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 16912539772) (lf 3288719403) (lf 3288719403)) (lf 5570601027) (lf 1144036915530088606)) (node (node (lf 10404368998033204142098) (lf 3424567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 100067638165556) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 50033081278531) (lf 13208364209916567142438)) (node (node (lf 35736342749209) (lf 3309923) (lf 35736342749209) (lf 35736342749209)) (node (lf 864792845495992472) (lf 125358956118106) (lf 864792845495992472) (lf 864792845495992472)) (lf 1513254010252525584) (lf 13429788191944845393964))) (node (node (node (lf 1302673) (lf 69826438225983) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582308) (lf 14630469637) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956063) (lf 51133398294605)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 14228267092) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 6913024067)) (node (node (lf 2214830107) (lf 3408193) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947542) (lf 117659958689846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 2885984291) (lf 3539307) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559987) (lf 139653278580836) (lf 105016045559987) (lf 105016045559987)) (lf 51132995624981) (lf 139104127590605))))))
set_option maxRecDepth 524288 in
private def p2457220 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x290c44c8a9b1aea11ec3108cff11062154123824f100a1bcc3b78a8a93d31aec6ba48bf952629ec6bc8d7314ce03dc4318777005a00ac3c8878b14ae2a1c54582471a62337453589e9073622fc18e895506b535e60008a5f1ae6299c07b802d00560f541ee8a6b14e60c7c1ad894f12a6230c45e8a4314762a0c31686b11aea2a6c44986cf152e29fc6bbc43519bd35d623d8884937728a44dd49b7948a26da6b9c00114be0f6c07b88630f16295c5318a8b048e093c6628a6a9ae30f6c4314d1d93da278a52bc7770f221e2c52b8d1c9adf35bc5454a579516295c5434d6f99ba2a1a4bbc07d091e238450689769adb091c3af45b58e1621622d9c5b30b6935a64608a2e9acf0cd4222836a9aa72744472c07d117223926a0c42b07ed34d62f686b30cb534be42b87c49a5b20444404cf9863e0d6a669c3cf10c500066a9800094af354466e4a5382e61072499c7f700d900060008d2c925f2304499492b8fc62132000c001114a29ca459ca29125d04be67289e28003294c5358a7b025e04ac07b802d005600045288d3508da06ec68c810914ce23d445988df12562a6c6978a83152e10d41af862d12a61b3c45e8a7f1476337a495c46d1a32299c52b8a5108fa11d403e8a6f0b5e334c1238a631256230c5218cf9110220446a0492b805a00ac014892b129e09f425e835e9a6b00b40158d69153634d46978d191ace2a5a6b4cd6914ce00b4015862d0d62221452188c3129e0d7c21a889f152d35a666283cf10c61ddc123802d0052298c141892b1186290c67c888494a729ec09780f714a611ec6b44d6b9aba21b2529ca531ad3226454d4d6794ce10d42618d4506bd294e5298a67063e00b4015862d0d62221452188c3129e0d6a529ca531a83330c5454a53824e294c52c8027009a298c1278a830c8629dc3c9862d10c61ac44428d410ef62a1c28b86150ab20d9c6b2c8450e99358e52188c31ac3278c3984cdd805e00b466e4d5f8a2e1d126a1c7fb1a85357661b89529ab71bd43ac4d598dea1d7268fc4911a3d355e19d84a5082d355635d88849aa718f45414d5193ca24b26a7c52f0c5d3536299876c9a9722046a4cce513a5351e17f80909a8b25444bf45b58b6a22024b7c96f0881347601680290eee34724a8ca3912a1279651c89e49a871ff403648fb93b623ea6a0c02d0052290c461892b1a3934fe40387609a7b144c3074d3b92b629144be4d31998634c269cc8bd144d34de3a9885e91fb28c447e4d35911e18b2699ca2714522602698ca8b049e298a697c8931a5b2a0c695c647152534a60ea84b69a4f22142e088829a4b01f40af88dd11ff28cc47f4d2391020bc42474d2188a2105a68fc33b073134761418a629a3714640364d1986660f3c1cc4d17884a21b2498c8bf1261345642a894f148a2852689c6cd1a2315e43394d0f900201b2686c8c314862202685c86d1a132894683ca39146d3416672894e9a070834266836a9a031ac44424cff805a00ac18f835b06fa33f6628894e99f71adc4424cf98d6218b267bc33307960e6266dccdb126133d6368863299e720143b74cf18af619ca677c8c112b133b65128a3912a20d6a675cc7712a933a64418ce7944633965228a4299c727b45114ce18d9e18ca66fc67b10d9337637a873099b7284c5154cd994a6009c66bc33f067a0092492ca21124933561fa896591862592669c33b073e296452984a309420242668c321199f00b4015835a999b14743174ccb8f1e332628b8558932b28844ca4c9399262542663c5e714ed331619983cf0735330e299862e9983240c49dca0d127532fe190842b06ad32f618f83a5049e0d6c65dc75d129e27b652289ec99731bd43974cb7834e1ab42cf85ab0f9132d622b806c82530c7c5218a49118622f44a7897d12be0d64261812906fd32ce16f829299632664518898a995f1d243a385a90ff201b2651c5d5194532b615587ca995720643e54ca98dee1f3c3d34ca78dee1f3c62187a7194b28d44fbca4513ed328e181809099431c540124c9f8dee1eba64ec4070cd9326e14d841899331c5442c4c978e1e216264ac9e5192728e45124c91820203fc61f4c8f966a034c5b54c8d92c2322e50989f29913103c3394c878c66305a642c35704421d2a641c4a90db22242640c0c706b531fe0d3841698fb105c0ea866c98f705cc3364c79892a105a63bc8bf13d131d607e837e98e7093c1be4c718c56305a637c71110b131b62898c1698d708fc3a54c698d3e01b2633c34106860092632c7c50f960b642d0806c98c713e430a4c61818e185262fc8dd115f016c45788d0915322a40084c5d8e2e15ec3e44c5b8e2e1c640124c5981aa315e008805b115228c44674c5586fa314e5118c51948a256a626cc4d11b5313e4cc8c4d9462269a3f9c4ed0c1d1fc63f987f100d9312e2bc8c498da619aa623c335088a105a622c4851105310e21a886a988314cc3154c3f84a2094c61ec01100fa22b451988dc9877237403e4c3990d230de45e8a3a986b13bc27687c2986714743ae4c31822a18ba617c0e50c2930b6075861498570eec5bd4c2996f6309e1e28b44984b305c611c5170c1d308660f8b7b07762d7a60fc3a9075e2d8a60ecbd10c762faa60bcc1718362eec31d8bbe9837190460cc637179d305e5e38bd70c6a2fc260ac0330176065c0ba807f00d9) (ReplayFast.packedGroup 6 0x1c3420d817300493a0651288bb146e215c58f84d30cea2a8c52e8c5b02e619cc3e08e67083539fe01081731bcd392e44c8e4a98c3142430a48bd947622f44a98c6106b1395e7348c669c97392c269806100ba2c6c44a889d163e1abc72b8e7d9036224272bcafb09a619d473d8415063a0cec19a889115e62bbc60f8da3086a28ec72b88bd018e254c1ac4e7b8102017c157821d1cf3086c42c4ca5994a1ea273bce5f160539d628484f69ce7190457f4e6f81ee0dfa734c57b18ba10443394e4b80be017443c8e4b066a39a2725c87900be01747258e69913a11aa725c8991c962bcc02e806110f21abc585844515f62c7c20f8b1b1cd203ac7234e69875e134c33a8e571121396e31d8b029caf2084589886d146e22ec512885f0ef2395c30a4e4b9616134c448885911322c6c4108e4b079a391a725c08115460e5c10c826489a738ac2698b031cd22c6c7258e5315ce18f45854e4b9ce62bcc7378e4b1cb6018402f805d15de11ac73a8af71aae19943564e759cb62c7c7378afb086a39cc5798e691636134c58186751a2e0c8451d88bd12a62c2c04f809d0c7a2b9c1ea814b018e2bac1db83589ce739bc57d8e2b1cd22c6c72d8b1f09a62c0c33a8b0b0c7a2b9c7298aef086a0c7c1d1886d147622f44a9835706b2031c30a8517161e39c61178aea9ca7027c04e83db1ca539be7258e6911362c6a6ecc3a107ba37641bf4e6d8f9a1d1a735cae701d60f5c0a54e6989a6398c5814e67883e21b2732c42b10d9398e31d8b0a9cc32c3c3bb8cc89cbf2c2c72ec63b16353326051809d1991396e2698e2b010601fc34d86dc9c97134c041807f0dc5370637a8dc09c7701fc551813901720472708c86d045e290e5208cef06ad134e7088e3b1c961ac433a808300fe1b8433284d316362c7c45288c395e62c8c040807f15f612dc6ba8a43118628d4436841f086a10945778af71c930cd420b44d39c76020c03f86e10cca198c5858e1115e6392c58f8b231c561ac433a885b114e395472484cf09a6396c42f8e5915d5396e040805f1446289446188bb148628dc440888510d2201424287cd15ee105c20c885706821f0c1574e59814602743bb877f0ab2395e28b8b0e9cab027c04e83a107520ed45778ae71ca703ac0a54e519a6221b2727cd31110138467278b1b1c76392c4538b0b1c22391a455c8ab10bd393e3108e3b1646392c58f86b10cea020c03f805f00ba0f4c1e78afb08d62bbc21a886d146a230c521888508da11d457b833b0dc2199420b4e4d813e027408a83d50291392e715808300fe1a6c3704e499c8e38ac051809f013a05240a586290c1a1542723c64715cd32b638c8cac999b03dc6664e45863e0d5a721c14d0cb5390619d84149bef14746fb4e3f818e318a71ec0e506e1382604f809d07420ebc1e38e0915e538ee02e80610d9e22543564e3981d62b9a71bc3e101d60f8a71ace0510b138ce1178cb89c57381c57f8e2b161538c611787309c5f1ef420e4e2d95ee2bcc19d84169c571904714c89f1635389e4f888bd1c4b29244404e238f9a1cb2710c6411635387e299878b0aad38763218ae69c37093c3ad4e199492385e514895e9c2b2924709ca2913e1384604f809d1c1f04541e881489c1b027c04e83a107823822705c7110f85382657381150291381e030805d0d5d381600f80210e35380e1278aea9c0313cc277855299432a8c52e8713194137fe04f809d07420f1c0a48ae69bfb1de45874dfb845e0d7a6dcc0a30142018402f8db89bf3084c42c4df7900a1d626dcc881100a36e44264df58d3619aa6f9c46d110937c620f887a9bdf32543974ded84be1dd26f5c25f0ee137a62bf866a9bcf15fc3394de588ea33ea6f1c8951645378638d88589bbf293c4c2c4c3118323044c24ddd900e1d626edc6bb1101376607e8ae69baf0c9c1bf4c37986e279a6eac3cf06660daa6e9c8070eb537461be8dcf84da13026e6c5ef1151372e07e846f06fd372633a8dc789f2185a6e2c7cd10f5370e3e7886a9b83093c3ae4dbf8bd217ac62b4dbd866e0ce40124dbb8dee1f4427f872c9b73227c4014db78f9e228c58f48ad946622b262fc1eb099124fe62f807c917324fc2b388b9134136d605180a100c2017c4108895100621326d9c2c1057613226d8c31f06fd36be3d787a90b1e159a6d6c7cf188535ee4038d7a9b57078c23c84c69b5303441ac4da78842130a6d2c3bb064210841ab48cf919e016a455cc39144d22a645588a89b4710d44364da181a60d626cfc07d102a238c4e78a0e9b3b0a2c148865b0cb2055c0ad85650aba315a4ccca3113311196276859d0a35118e232806708c5366e37a86f7180620646044d9990da28d44618a431889365e060811c9b2b209412e876e9b0314ec6c04d938a7236443b68633104a208c08d80909b23008c29c876d0ee220941314d8f8b4e146a6c6c7090e91362e35b8be498d31a846344d898a621db26c3c7890edd361612382829ad303ac0a2495992b235a442f4d83841a0daa6c0c8230ed935fe2428d549afb2a3c3e78a869af711ec4414d799a6221a26b9c3a110c534c66728a3480032a4c0008cff8742188245fc74510ea183a000ca93000222fa52bc8c314863552000c0010c431e4c43140019ae6299c0008a5f005a00ac1ea83dd10c229ac5398a63063e0d6c4a788c3142a)) (q (ReplayFast.packedGroup 6 0x1146a34ea7806600dc30a4e8f8f1a1d32729c321063e2de2715c22f1c5638ca725cadb012138ee37a86f7180138c66a8828291b728c446d4e2b99d60d5a703c4ed0afd34763ac8d1d0e59376601980370c2d36e65858387163618ec1c84a0994622822081c07d0206238450688f692bf0c841ab48bd894a0e7a1c3c391117a257c1c34cd7863e31d21c3c391070e381c30d8c678f263a3a61cc7cf10d1279e3e68868925730e44f348c386660db21c3c8bd070e1a6c715438796161e2c6dc8711117a0e442698a5d154619d458f8859063a24ac6338cd715ee3aec5798863070e2c8c35d8d7f090a230c5248e171bb124ae388857b0ce63aec2088caa9177028c050881912550e1e6dc871110b2134c040807f1056224445d889b070e12ba4daca29136936e63c5839100ba018433a8963163e229458586af15f636e45238a39146e368c5778e530c7a2b9a6dccb0b11322c8c35d88a515f635544f48db908ea2bcc3848af713e70cec42c4963872222f44afc69b161618d457f48f99452279a234ca2911f10e461c88b1b113e27cc5798b1f16060e4458d84d300be017433a862d01ee381c7578aef12c638c457b846912be2c8c725846f1c75392e72b8e3b91362bea4afcaf71cca28ec514895f15e60c7c050809f010201fc43e84850972395c1bf8afb0742135a718c675117a2bcc2698b030c5a03dc31580a1013e29745518c6709e213ac3398615080e103471d8e4b09ae2c8c57d8c5b88f6395a4b1c675117a0e4458d8b1f13e6134c581862d1c0e3abc31580a30142020403f805f00ba2974551808300c2258c08788591c62328462d81751d26200c45d88391d131e4c4264e319c6221624b1caf315de0c7c31680f7010201fc02f8a5d1546020c0308ae7023a0e9c05f80b90c2a3b0c5918ea706fe25744b18a39130e28dc5278e6510d221b44418af70f9a107c4028e7f1d7e3a22753c08300c23a9a761c62b0a82226c759c3df10c53abe45e8e0716160e4458d84d3160618b44f9808100fe2a8c04180611ca62b9c08e8d97017e3abc59188591b6a19cc3dd8891113622ec2574eaf8c5a02fc579808300c23abc753c46d090a3a9c57b4eaf8c5a02fc07b8b1f114a2bcc43e808100fe020c0308afb096e07ac1d68ea715ee109419384c31a760dfa753ce7f083a2164730c7c10ce5395e18f8da307463b0a4f9cb0307222c6c269805d00c219d4357862d0c56046445289f29c63316c2798de693e72c7c7268afb13e61884589805d14ba0f3c57780ef15d6368c30a8a3b09f228a474989e7161e289e37a877b1c6127ce29c8ca119ae21624adce93161d0e465818ea70722134c759439189a631045798eaf07222c8c58f88bd09a6017452e8aa300c219d4589895b090a2bdc58586af1cc2217c5128a2b144e28e45098a29146e27cc4eb886910da1f347638b0f1d923b1437986fd10b2395c58b4ec98102017c52e8aa3100a201c58b870b1d113b1e1628af309161234550809314b21bd43ec8ec5102221fc03e88dd11b628cc51888d1134e016c0c485df0de13b165798e030eb53ab637e88071c35256e4ad80f71d59256e5898af300ba01843578e551cc2217c5118a4512b6380c1c14ec39476385c1bf4eb1930e258a744c8590f861f142bd821b1d110e4644a83909b6b008405f8de68723134c58f8b0b00ba018435783911d86289451c8a370cea227457d8d171d610e463bb8e61162620841c887111a990e466da8709072139863bc8e6087230e446da4ec390be191c72a862d1d832b9c08a8af287232164269808100fe20843c088910ede227445d8391095d3afe33987c108353af63e0841c9d7701fc02e8eb9818605d266bca5d1546335a75bc7091d6b0ccc42c4eb38c5a04545738647161536f652e8aa31b7a2162758c8bb15ed3abe02e80611caa1aba756c4d30c593a9e45e869b1d4339cc5854e5f945227c43ac8e5b8a3a18aa45ec4d31cb6397c45e4e8d845e0d6a72fcea71cbd396e7538b1b16163a3472d4e8f8146027455180830aae1564284853c9d1b3a8444a8ea716362c4c7468b0f0ef23a845858b0709a62c8c35b887911463a3c57d4eab99ce2202747ce8f1c123aa674888849cdf39bc3164ea7913e3a82752c3a11d471e2c4314ea180ba01843564e9f814602843e687cf109a206458b4e8d80ba018474686ac9d3b345c74dcd0910bd383672a8e0d15e53a6623683969d2f0cd42da4e958f061dba749c791199138b6236847b08ea38b2748cce710bd3a3643a8e8d1636134c051809d00ba2974551806116161aa428b85511cb6145c295862d0c2a02e4012870f192e08443a54e8f88da01fc02e847b08ea2bcc57b833b082e05dc05f862c9d1b1e4402e806119921aa2745c33510b13a2663382ac9d0f0ce442c4e858f1e357a741c47511053a06210832106b139ee37b872e99230dfc648837c91bf237c03e4dfd8f021d124ecc9db13b122ee030805d11761ab245ecc41160522ee58f8e4b094a2bcc24b8afb09a619d4551806100ba297435788bb10b20c746338335081a2bbc3398435074613b445e886c9177017403086af1616392c2528af3092e2bec26980a3013a226458d83af1176217c31d8777160618ac29985591626145c6fe48bb963e215c33a8aa314ba289445d8a371d022c5c434886d0f9e107c5878e7b0e1e) (ReplayFast.packedGroup 6 0x7c19c8aa295af2fc45eb863d16792b4e5b58b670c762dca567c345008601141ce4acb80d205d2563c03500660dca561c047008a1dd255fc6f51577093c4c4875d156f188c1c04a1f8e16287c3e2874b1453083c5144ab3964e0f545af4aaf845e32fa555c5a90b561862553c6630d3a28cc0364aa381ca2a461b7836d05aa090250eca1d10d1297619083b7148b08bc1ab4a3988de0eac2604a338f860b3c3e54a3183d60f0c2644a29859608fa510c32708de0eac127837d1a76130250fcc350e1614642be87c2943b2e6433d8b96943708b465c4a198ef638aa50bc7131b2528563898d90804b29f40124a1394f22852506ca751425280e5368a0c93c32a6450149df950a27824eeca9513bd276e54e89dc939f2a444ed49c994d2273a4e2ca611391270e54689c493832a244e149b194ca27024d7ca71136125ee54089ae812329744bd404180620102026c031009900a604a80390051007600e80908037006c048401980320242012cac30049285655f802494272aec0124a0d95660092501cadf00492786565802493bf2b6c01249dd95c600924edcad70049273e557802493932a9c01249c595a600924e1cacf00492706555802493632adc01249af958e00924bdcaa30049021e0438024810b02140124047808e0092022c0450049010602080248113022401240438086009202dc97b00b500464bd8010925325ec494407d939e01f24cfc9cf133d23364e788cc91e3273c47848d5941a235245bca0d116d22d650688b4929328344a448cb941a232a483ca21120d22c651088b0934b28844e0491f9442247a47aca2111e923b651088ec91932884464470794661c1a198ca330661268e5198a02933728cc4cd4937946624da48eca33123923ae51988ea926b28c449a49179452245a4c4ca39142d241651c8904832728e40c94987947227124b3ca3912cd2456522891491c72914471496d948a270a163c987058d239e4c388e68383261c0e048d9930e236205bc987016d25364c3896c8b87276c2e144e993b613a2470c9db11c125064ed89c88b33284c2cc420b9426082a42aca1f10a9246650e8854922f286442a4915942a2152489ca1b10a91c1e4ee870692172784383490993be1c1a2fbc9b10bed241e4d785f68b8726942e1459993461662274c98909d10cc64a68330858f2504163420b922e082a482c9150415239e48c820a91c7244c10541c192160702470c9090381064e482819291b3241c0c940b791ce02da03ec8e300f92356470807c80b7236402d48d391a6016a45bc8d500b5004645b8010916b22d400848b191620042094c3a70251347637a8d1c9b2700746c94d91803a364261fc03d187d38d60618e34984b216c6124ecb8dea3b2a69fc6fd1a7d3b1e19e8ede9c670f447634d21866a34826cac77b1c6532ae38a8d94820b00ec082431181320c42294c71119550c3e04c830e83db025c0f641ef812e07ba06cc02b01b108ce0168232846b00b411a410980760422083c03b020d095e01e825684ab00f412a4259807a0962292c03f0a49149e01f85268a0b00fc2944503805e140a280c02f0a01012e0178504805300a402545df8136177a06bc02b01ad3d363c888629e970f646b348bb8f0222ea6c7c0371b1d365e0218d968a7b011c29e40ef806603ba078c03301e103ce01980f28637028418d404d808201320fcc09f03f132ce1598cb283eb027c0fa4ca3808e328a08ec0430239047e021811e8247010c091412180860482134c04504d1098e0228262824b010c09240f5806603d2122c035048907de04f81f684cf0114133426b808a09aa132c04504c9146e01b851a848300d41204243806a090a11fc035047d381e2ce8e0688cb00dc2324f4983d60ee42614f47834e1abc7a2c06b08d53d0e2bc866a9e8315e43e44f3f8a761dd279ec771048e3cee1be8e1911053ce62bc85d89e6f14bc31549fd942627f2791c35712a728a44a949f98d822ef246eca3913f12346793880d00fa237451988d11e461f5c3ea805a9e6b1ddc4314f33946e2892798c1cf082d3cbe3f387e900d93cb6151841491b7236c03e4f2b8ada1f0a794c2cf055d3c9e3478f25887a21b2791c86b10d210f421d868d00b53c8617882ef06f93c7e2468f1d8d7e221278dc0d1087a0d6246bc05b139e235a78ccd3910bd3c5e33d8bbc915b22b40084d2f9a5e105278ac05b0a02234c4c6ca2113193c4e17182e106f93c4615484149e1f085c10a84149e1b19ec4344a37947228dc4354f0b85961052784c61b182d3c1e17c841c9e0b0944380875a9e07201c4404f018bbe3136626807c9dff0aac20a4efd866a105277dc41f04420d5a77cc50b0e893bde358862a9deb14ac3154ef38d9e2242778c63d177d3bbe5978647177d3bb62f68bbc9dd714543a24ee9883a10540cc8c6492671fe4499499194622642773c72f0e6a1be428049f1945227c43ad4ee5864e12141fb4ee3988a220c770c47516f53b7e12f839e9dbb14c43b84edb83a212ce0ea862c896312cc04584b09db3123476bc6c9110937ae38a8dea9dab27c45148a4911053b4e64983569da31a94351806c9d9f151c3174ecd83aa12d2765c77910be338c3ae4ec986de0dac0d180f09d8f126c08883989d8b2e7c2128bb29d8700dc3a44ebf87563abe193846f06f9285e50b88549a8f))) (q (q (ReplayFast.packedGroup 6 0x9fa851c2eb127d42761908ad9163242744a78c5112ca0dfc850cfe5015e0fda84ec32121120d64067909c9ba3288c5178c511182374284ecad916323f9484e895c9fcb0dfc7908fe50209427e8188b8aa13b259c1fb906907e9426e84d86411769426e5248953203242241908ccf149e2304523896708ea108484784c107ee0fd44af8359061607fc067864102be2b644808903116224ec84a82949c9b2bcc5738e4d160533060af8cc1052942663c68baea12f1bdc5ea50958bd21c0c48b509381a63d246a28358a1231c6415087c4a11f10840f184c2a11b03f4592508b8bca245a844c3210852421e06a83589fab293c4608a4712ce29244a9832108ea10841fb83f506b21304054815f05be3f52842c01d00320112841c35903020fda840c7a90b1e1eba83fc8ff126e0a541fd80a902bd41f6123827ea0ef1c243f19076a0f71c2c3f7874aa0f31c2483bc7810e8d409e42f87770efe1df431d864717fa30145ec9027167d41d65128a2f12a2259c4609066a0e71bdc3e887a8a08f08bc37a8d951026411a7fcc6f7101e3fe2833c32108ea10848334959845e1dfc4ac895ea0e308bc39a506f845e2fea836c95306b241ae0638612a003293c4608a4712ce29244a9832108ea1084800506985d63492833c35907ee13047a484c3015205fc18580d911da237a7ffc0a91ffd41962e78e06a0c72d443bb877d17da1c242998d4d0fea20943b886310e8e083408a8262a0c30efc2f383210efe217c51289890de61bd437b8bed17de417e299878920bb20643b6505b929a293a343c68b0d0e22ba82cc3bf20330c8480c505786b6180642786010e61415642f87770efe1df45e08bc30e1214cc6a687f5104a1dc43a287470a16083450982631b7f0cfc42c4535844608ac6df43098c5e18b429c85350dc2022c13242c789ce291c4c38a4f1b3a1c142ae85630f3622b445488cf1876109c1158309058d414e2738d050dee1bec4568011121e26840f686f10b1216c42b450518bd217ac454504f8d62413607b862ca09717d4458504988ea0f1475450478e6230ec2ca88aea08b1f7c02d8a06a08709b47e45041852a24ec477503f8c8e2c9481ec1151985339e7e78b4510be339c7bc503b96222b4449f503986220a1a81bc22f206540d65188a3916820f545c7503393ca25443988e3f06b540a63a39029175940c608a862ca05f1c0c816c5f31311082e64583210dfa26242fa85f320561d6c40588df11620a44111820aa05709341258c3ca05308846d24eab9d56217a813c517198614cc30a81370aa9407e2108c0316aa407c1dd90259b4a09e426050239882330c6a685d703a61b82810c7490e8a0b5c11f501f98062d541df885ea03b0f4480dc11507314066213901784560d5a80ac287050a07f412c50138bea17cc0ac8c3ca02315a4807c999119d40366aa8f492017230452750099c2e3f22803c30b127d40163c68746a0071214639500186b20fdc7a484c302fe02a40d68fff82be036447689009ffb12141bf4ffb8dfa201c4c48a4711013fe63978c3b0fa222ba7fbc489090e24fa7fac85707313eee1df8fba9fe7036445a88ee9fe3056c62b4fef91da234a583cb07003a006400d897a9fdb140c008898e9fd70c844c44fe992da27dc6ce87a89fcf3f540ae4fe591ea237a7f1c33d04c93f867bc8fdf9312291a7eec1ed116e24427edc6f513113f665b486b316cd3f5e48781ec9fa71be47e94d0588ea297468288849fab23fc61d4fd38df630f27e8cfd1078a0eec5a14fd196920efc5b14fcf9f9e0ecc1df8b5e9f9f2d0c1d48b4494bb108452e4fcb9f963f345ee86c1179d3f3635b86bb17993f2e5fa8bdb0d662fa27e4c32706f93f1e14e87c69f8b2fc433d8be49f8717242e985569f833e54279862e9f7f11bc21284c09f7b0aac7744fbb90be30743bf8fb996a23ede31d8b4c9f6b03b422c836c9f673ecc5a283c916513ece1da83b316493ec627686709f5f2e243e78b849f5b2fd433d8be89f57020c03f86e09f532ffc3bf8b5c9f4f0bf4180821e9f4b09743ba4fa397162e847bc8c109f432fec6e18c089f3f0aac79787c49f3b3cbc3e14f9b811e173c7ccc7cb14660ab27cbc7890ed93e5602380430c5d3e4e0e981229f2307ac3784f8f8ba614f26e9c6fd1ba53e367708f7c9f1711d42428b7a9dc322147bc8ee09f0b3e147c4cc0d0f9e2ffa7c3c1cf02e93e166068f7b17fd3e0e71d8f818f9e1cb27bfcc0d17fe2ee42128dc29efb2e446ba8b789ef71bdc3964ec3806a3b0a7bcc485110937065ff8b5d180e37045c74f7781161b8a7bac03500660dba7b9c7190dbf0cdc42c46db8dbe023436d4f71811202143714f6f907a210c3e14f6d8e2e21627b5c1d3023d3da628985509ecf14242a84ad795be2b5a7b2c1d302493d8e389876c9ec30cdc42c821306d53d7e1b68373066e09027aec3270dee092411282910702082c4b04f5b9eb62d141d68b249eb70f0c1d58b289eb3184c30780ed1c0e3d5e0ba86709eab2a5458d806c9ea72fac3238b369ea32fac33d8bde9e9f2e145578b5e95bf2b7c76fcbcf0c7e2cd2571c023043615f43e54a1d943a2b8c4344e2b954e1ab43074d93806e14445674aa78c2a069430744d389a61a645534d9182320e62571c86b08562dac33d8b6895bf18ec3238b3095b7277c31d80249547) (ReplayFast.packedGroup 6 0x10ac5128a231a0e25444b38ce51cca3c9c1fb88850d1a1afc87450e58d621aec8188b4ca1c712145a2847508da191c5a48a6507ce2c941e8863b21562d3283fcbc717f61e9428b80c706ba088483d8c09100e300c7ebc78f1b193c066118bfb045e41ac1ae452791aa149c477800b01b1364e4038c029a5704541cc862f073a0cf419f860f09d6011268ac6b10d7640c45eb479d87a63d32383c79d052902d6243848911aa30ec4818e650d1a10ac4358f27090e122419088af11a208ac15c87db057e0fec0af80b50016003448a87070ea21d5413f490f96fa242659785c3a0622eea104c485041228ec69c85c316322bc442f863b0c8e1df45808ae5207a2c422e1c42b0642082451d895306b2031c4af822304422abc80c8ccf147e276451a8ce512ca28f44fe8d39090e1214244864b0f4a217c31d864700961df402b817d0d1e03340c3818107f6170c272c4e50de216cc78044e59a72217c3bb86470c761ac435e887f00fa237c49e88b1052a1c0c48b84e50f4e1f34484890f1a2a40c46208b389a2b2f4466cc5170e99243e5798a6d170a2e1c3848cae92132df460b9031165d1e965e386ed97f61ba628b86148bbb04540a3404b947634e4242885f0c76191c3be804b0b872a945588ac1207a2b42025c42b1476254c4af8223155e0c841ac9019199e28fc4ec8a3519ca259451e84870912012c34686e521d222bc467888107f630ec49a880d0529012e3238475090e122402588af121e30ec0f686bd0b3316cc378404b8c8e11d42438489064210ac02588810a4e177440686f120fe3f5a293c8d5187623bc83f80d9015a02a448b87a307f5012e323848709120c8421586bd0dd223544728c3b11de263c83f80d90faa003405680a90096245c1fd87a50b3108262438489064210ac7328f2710d619d4346890b0412254c69c8ccf12be40641ac8aaf044622bc46b88b7018e264c47786e50dda170c32380d9001a02b448b80050a4e30ea2e1c613178d149e42f863b0efa149c48488d10f3622042e18a4c921710ac58c8afd12b2308c5864209841234ac104890b0c8e2b62485c209149210ac7328f27090e1224093868d0cea21ac32386e515ae2f1c4408c23100a2fec7d087db115e30ec6968c030e224332104ce650cea10ac4858209167a2cbc4ac8c23166d242e494890b0c762a4a494c63b15b1242e5248ddb100a1aec30d8e650d1a19d4215886b1e4e11d4243848911a2305c31d8c0918462fec1178aaf0fb625544578931118e251461d8029062234b4143827d18061ddc12387110edd23364af90190446315a104ce650cea10ac1048bd712b230945e842099cca19d423a848508da10ac1f388cd04122b6455c8abd156225641e88115159a0e6419e833f1b26183a466ca9314ee29cc535895907a20454543839919b21c7e288860e841329244b48e650d1a10ac4358f27090e1224325832121ca1b9444088d10e3e0fec15c88d7127a281414a87dd04123454557471f910211d4243848509120c8421590e912aa253c49889150e3e08ac3ed82bf21d6057c005800d21da34b4484890b119a24a412c90e2a1db01f446f890911921d5487150eb9202240c464892511aa34b4871820504b11c7e45788d7116e248c4a28c3b140a240c696815f06221f74005822f0e3e096413f50e9864240641ac88b70152240c0af50e5949225a4732868d085621ac793848709120c84372888111a243941fd82b911ae22dc49e829521cf002c00785f6a1cb121c2428489016a057c48089031192249448388d5116e003c696822b20320afc12c89551262438e014827c9cdb0c84215880f10260bac5f78bed07ea1c443c38969129a254c520895f155e21ac1108e6d17d543861908a3b146a254c48b896507ee0fd410487a3052a0154115815f019e0d7286fc3210856235446d890321be399443586910d26233c66ad019057233544a750df864228ec51a895312ca41641fb50dd96a20c842158bf1077e25645f590db144a288c683896719ca21ac1fa88830f9a1e641448805218e1f145f750db97e22d445858a850bf2217c60b87770efa19145f68b3521b31c246618d81207a3534089810f142a209400d8042a1af1e8c14a50d581aa0d72869c6bd0d7e1ac484f864116b1427e3448e651476254c2fc864b0856305c320864315b22c6459e8c3b11fe41641d2909ea0b30c848448359019e057a2ffc3bf064210ac5128a231a0e25444b38e6510d641644af908906b2165c11180cf0bfe233c46988b1122a23f449a870302be0a541fd50d18d12399451d895308ea1214236832108560f9c1ac80d30c822e2c857cb3d176a0f4485750cf8dee2dc2866c7891a99432e31680f7022a375c5af50c98df61be445650c78e121c2c5f690c5900e2fba4e8c3b7084211d4190894f12a22594672897f07ee0fd44418885098606e417585c102fe236c472890d13a207bc31c86caa18717a42f588ac821302bc08450c18e161d1a85fc215055942f64a7895119ca35544428bd90d6218b485d8115171942ee4ae8a4706fe413c44250938842424a85cc5e517b542de5dc846f171d42d619e833f13b542ce858825f0c661b3484250b184be14ec84250af952a17e460b90ab822a42aa856c09501320a1a855c3990c5e0cf419f852b159d42a61fb90a7829a19b2852c2e505de)) (q (ReplayFast.packedGroup 6 0x2ea48188f8aa0c32dec5968909a0622ea2083c90917e62fc40838dd1910a11d489f4107977e19143588bbf1ba22f747e586c30d8a1b045a8906117d6179c59a83bf16122a0c564832120c6217c5128a23145e262462886f32292220c402914b17da204c38087550dfe30ec46f837d115a23d40ad80cf020e02da8a5c7851a99452624290311705374659a86b11ba22efa834c32106b20fdc1fa80cf037241a26e8c64b183640c45c18dd1227f228c5d64dd1890a2d441df8b0915920c8421089d11b4a29746e88beb20c6217a484c9092282221423a913f110a11d43209145a26a303a8a0c6b7177a19045f250758fd621ea7d1c597115d24261f3890920ea3de47d1909d8c822df283ad141228a1aec35e86bf213a2f2457e8abd178e2eec1df905520ea44f284ec6bb0d7a1afc3258641181e2e2c24283a5188a427421091349213451448451478fd61d2a8a2c6430c8e2f1a8a1c321085236a2849c321212545065ac913b8c822d2a484c909110a11d489d913f979244f64518ba6a277221423a90af88da0f9c85750b3822a0e641ce8ec7067e098456790b30a7233d289cc2890f89242635886bb12121ac489bc641182e40c459e50af8c8242ba89ac8a3176944ce59f88a3165944c62e9911aa25f10b443582b907e944b62448487187544ae3ed8a1aa2530c9c7fe512788ea4482855ca6921562b4a892c7770efe1df45b688cd16dd3f4e51d8a3512da196c32c815b07e216ec7e98916a24735544428b670d6240c2890c425223f07ac261511da0622d7c19390baa2372bbc00c801d0036272288ccfc916bd445e31d8bdaa227341c7324309822a0e741cc833d067e0c245674f178d123c5a887c48709120c845e38be51f8a2b6458c85e70d6e399451d8a35147e245c4b68ce513b2196432d88810b761e84273815711ca23544d089110ad207b42c486f0943b2f74190842b17e225645f5910f143a399488b894f12ca444a50eca3b146a34e4672885f110622143bb877d100a431c50e8fcaa22f10ac190911586b2031c8808e64a22733941fb864d1109443e5f88321177e1a042f38e65147628d469c891719ca305c42f86f311061ddc3be8805143b35345f6470797ba10ac1f38bf112b22fac887870719de29045178a1d10be1f343bb877d17da23363848d5e8e0f10ac5f8895917d62f74887895f04421c1c51d8d3910be1ddc3be8bed0a2e3632383c42b12be088c110832106b240645f8895917d62f74243848916122a0c56483e7143a39943e685970d0a22bc46b8c3b127a281436191130e0e233481787dca2272894523885f11021ddc888d0c70e8d1c1e4b38706a21f2fc42428b83064210ac5df86811cca28ec4a98d3906b2305c42f80d30efa2cd481e8beca21b10ac4ac885f17be18ec3bb877d179a2f84540c7092045139642f863b0c8e1df437480cd966e2e145e8903d17ed012e2438485091217e4190842b14fe2b145828be512b22a0451d8a3d146a28fc4a98d3913fa259467289d912be40641ac885f0442088c025877d00ae05f43478187019a060427283fa950311d45d5848517022a042368e650cea18ec3238bcd16660f44695510b8cf61adc73291099a6222126c5c6891cca28d467286411b16221254fc5691342016c54f8010a20f10ac8838bbd178e19ec35b89591cca2f0451d8a351a72339442f8881182e1ddc3be880517861c246a65107890e1224190842b0d1239943208a3b146a2f945498ad91632254c4b68ce50d6e179c4af83591102196448b8223019e16ec2738c3ca20b0c8487f51018cea184a87cc6f50ef61cc2692cbcb064210ac4ac8bff220210ac4ac8bff21f22f2a383c0a9015a0fec4c482e90e0d33565848a8315920c8421590fb17e2335451d8a3512a62594672835907ee220c4428d27030202a473681b91a493356190842b1cca21ac2cb8cd50d2a06140c783f722070d644a989688d2b1a5445b89cca1f72efc190842b12b22fac87d91019476254c87fc35921fb031c37450fb977e10ac4ac8beb21f3399487bc675184543d61d08b4b14ca2bac7e88fcf07822c9431d8b4d206234ac36886cd0932007400c90a3803626c2841cfcf078243945924d1586422894511895112ce33944af83f511060b0c851493b80362772485cb8b1a2a2cf2483c3210856399433a90f5110a41b452447a5864210ac84147a38c960c8421587a5147628d44a9896519ca333c4af901906b20fdc1fa8d551106221411180a905d61afc0af8901120623b449d80d9052a1e8c48b8907001243c43238b188f4b0c842158e6510d619d43468cd5121643d44428a49148e254c4b38ccf06b22abc1fb88b7018e02a447780d90c8e1e9287ac6e51cc9420e7938a3b146a254c4b29082a1db2bf453b864b064210ac87688851492291c4a98e171a0e259c1bf8e6507ee06d434690e8a1db2af457e8a770c960c8435d90ed177643ce68390ba9e373c9c6ae8f1aa1e31af435f8321085643b451d8a3512a62594672835907ee0fd444190ef819641a2876c6bd0d7e0c842158e6510d61a3466a88af11ae30ec50290ed11062924523895312ce43a41fb50ed864210ac40782eb07ea1f744b48953155d33561908cd49fdf3fbc06c50d995fa29dc53c8aff0c9610ac5e383bf12b22f04875885f0c8e305c3bb877d165e43645e150eb8642) (ReplayFast.packedGroup 6 0x12c5248a4712a634e46838cbf10be21ac11087290eee1f341048b4b19b22d4a104c0cd0096291c6838e650c82082408390d91e2d0826066804b148e341c732867b149234e4105910c809703340258aa914c62ba48718d55110622146938b4d0d621afc104864710be1b945929031188239945a28b5514761d4c80442098f4a10ac5128d071cca21ac3468d1480970334320804b020e442c86c8bbc820f441c86882088097033408386b70416012c8868a7f160a43aa105c5f904121e942fc82090f45041e2fc842b12b20c847bc88850412012c33d8e651476254c69c8359018e1392066c1071492254c69c80cd17e62d445f883bf10be1ddc3bf877d17d62fb438487f5114640a2066c107019a082c5ac8c0f20060334083820b178e2c6456c8a93181e2d6452689d9148e261c524895306424224746914117ca179c33b86431312196432d86f30ab6056c0ac82c720a630245fd87eb0f921f0c514883d0e8d3a3608380cd0416303c5ac8bc70c96228c84d48bf8a161d2a105c20b0c822f22105ca491a7244ec1df864120aa305a066c1071492254c19083e704161ac435b80cd16b2303c5f2915322ae0ef48a6420b820e082c0668b59181e2f947dd88bf18063a34801c3b722693a3658c8ad9181e17e452788c1148e259c5248e1312a60c8480c88a3176a11d4210908f20ce0fdc1fa84c112be0d6403d815702b6088c13c826d01b2374c8204d378a3a30c2540c7810e121fd43a348bf9f762cf45ac8a491c2e0c8445f8bd715022d641d2903d17152a06661903d150122fe5f28ad9152629344ec8a47130e0c842f689890de634dc74683a517162a6433a865b117e1962746cbe50bda3a3269bc67d1a6d3ff660486f717f53a36523832113121bcc56c8a93149a27644c38a4912a63a3433a865b0cb2055c45fc15b02b2414c5fd8785117d3eee52788c111e244d2540c0f71ffa2e2a478c47508423d22066c20b020e292469c80cd16b60efc42f863b0eee1dfc3be8bd917fa2a0460240cd820e082c32385f9019a2d3c52788c1148e259c52489530642228c5a48fd108ea10846d283f707ea13041ac82bb02ae056c16f830f01b223c44a54ce799ce18ec81f8b4c819b041c5248d390c8e293c4608953077e217c31d87770efe1df48018fbb019a2e1c24288a3203e2ec2066c77d0efe1ddc1df8e170642228c0668f8b143e0dfa7ddcea7149234e47dd8a4f1182254c1f383752062045431785d30dc2075418483d1019a2ec423a901ea0070efc36d916120c6108481240cd819a1c2445fc517117d3eee59283bf10be2b7c3bb877f0efa3d4c5408b388417041c5248d3904162d6c60783bf204d082e083820b0bf2192c5ac8dd122693a363098c23018e3a345fd4dd1876e400250fc0f71985082e32585f907ce191c1058b250c762d3450f8fcf200245ca50fc69b0c26037c074860f1bb240c436681150c5e13ac8b580468417292469c86470d36376432585f906420efc800906d10be107c309887b226603a472c8d42820f041c50f8bf316a22fc41df8dd10d62082c59a8fbb1f9640c45c1914922f93eee5a88bf30c963eec30d914e9f772fcc5a8869b0c960efc61290031f75082e3588bf1077e45dc7e5820b170612148becc4122a22fb2105c6b122ee2f7436286c317e20efc5428b0915062b246208bed0efa217c5128a2b04162fbc315862d0a5604647ca917b867a45e638c8858a2ef049c34d91758cda45168b186129b8b107c6e24d3782ae196a50fcd37110a11d450f914495332164307833f067a14244ee4a1f9a6e3de40838a1f114e2e343238b3f07a22a6481891718c762f6254ccb3f1ef22e3454c888508da0f9c8b88b3f1ef22e3458f8a9911022014442846d07ce18ec5ec81151a5642cc1cc869d0cc6301442b8f9d100e302a50fcd37110a11d450f917391462d228b8c3090db545b60e78670a2bf074c3174a1f820e34dc8af8647077e2204402888508ea11b47bc832107ce44cc8aa916d0db60454753862f0612174c1e8903d17621df4403885f176628943f28a1f175e08bc37a9032a2df07b4488c8d5122145b67bc888508ea45541f3869b1bb218ec307861322c2142407480df0d9a3e548b5cf87067a19c442c87191c0d457e69b915ea2d340c459c51678ab61f0a8b2c25b072d457e323915ea2c7065c05d80eea2c3228c5d4515f910a18ec8314d37820e0c841f386b10d6e34dc5ac8c0f17ca1a6c336814d22a6455c8ad9134a2bb065c30b515b864210847a483f722b3259c4bf51578d6e2f9435d8bd70d62242c1d2914d12a242ea8a9c6b10d6e2f9434d866d0d762f5c242890b1716049c31691530c2534de3238d36a2ab228c5bd51538232065c0774d378d761ac40838d3716b62cfc5ec83bf206231045c68c05090a45463be824f10be314c7e44d378d761adc358832107ce453c5a79083169a2c948a690311882253c6778b4516aa31445178485188a34dc1be514f8d620efc801885f0efa418c8a78fcb18822f828a7c32107ce1a6c8a68dd90cda19ac3078613129e05342ce819712ca0fdc60a841f00be350c43d506388ea418a801c6b106420f9c5128a2312a231448a68fcb166640c46208b8120062f828a6c69b1bb2183c309866d0cd6031c0cb80bb02ea13b42ce8359011a01fc20f857f0fe221ea831d1331146)))) (q (q (q (ReplayFast.packedGroup 6 0x254c4b28ce50f46442c1fb83f5110a3554693888303720bac3588b4d187623fc82c88a51692257c1d18b2520622d123d2c0b5020e10ac432804b06420f9c3d2910b169e22942318b49147222146aa86b1169a18b407b8a65164a43945a283a306fe395c62886e712fa130a532c127077244848ba897f0cea444a51cc8a516922d3c2fc8a6515d610ac1908a49148e40044a98d0712ce0e841dc8e6510d60fdc1fa8b250cea1f340a682890c26183c43180c701d2212c1ae822105b601b42ce8670921f341c4ae47a5809602d43d1c475114a2d2205ac1070856012c19080b51ba2442c45287a30f4a1a247328a3b146a290470b896519ca23041fb88851aaa349c44181b90d62400c7ea809915f228e47e947a58f46442c5d38bbd076e40043d288851aaa43b4358890e8f4710ac1908fff077a442c5d387a320022212801c03b007a2a94560838520622ac27eac321146a25941fa82eb07ee28ec4a98fd500fa235461d893d120643842f590c302be088c86a4fff8d12368478dcd5d1cc91e8e1de87a306423c6c8858a77157a43c26e8c42b064211d44528ba71f161a247328a3b12a6400c6d0c3bd1b41241e6ae83588f47190c57e40b5820e10ac02583210bf21e8c05a86b10d6e1afc35d8dd1201240643d28907147628d44a9896506b23ffc1fb5019876e0e948305009877a241c19083bd1e361adc2158a3b1482254c4608fd522422be455c90f09ba311d47c58a7515f62eac5d490310c5618b4596917502320ef433a869d1cca03bc51d861512a613ac5578cbf141a2ebc110870f0f1a32ba05ac5f908560c8405a9009221622145248a471ba2254c6838e650cea241c30983a1018e0d74117909910c5402623a8f8b20072cb4686c3d50c4102d61de80b5110a291c6838906816b0c841de842b08ea02d45d5867b1cca28ec4a98359155e031c3748bae816b0ef42158321016a34347d088809a1b0c841de8f1b10c611d455c8af914e610ac190878721322ec450c87db10221f647fb40b588ea2bec53a842b0642218405a8359197e2abc0638221175e184c33a869d1cca32bc51a87090e1633945d88f03176502d64a78d0d100a192c23a8ab915f229cc7c58487091225544a78cef126225946728a4111a202d45d98d2d04122ec27eac02b005a0d727e9cae515e23eee8188b009f6f213c3984fa19492291c4a98d0722293d560639100820f012c083889f16b5257e1dc90928613051c0a4819d03ed041e0258321020e227c56e8b1d179222945db847508420edc8498b3f12be1adc35f86bd0d762f6485e830921122e347ea8c452176259c834495f876e11d48498b3f084234144428bfd1492293c3c689531c2e23044af84c104da3f24780cb8d1d1b0f544314d8b87ba3a8a68ac63517b1339e1ea8ea2953318d45d44a1d867e0cf450647078c862e9a376cba918822ec2083c3210bf2041c3768add152e2f9c35b87a3176e11d421083b7110a29245238a4f12a6259c460895f06b240641fa83f711e21304111815702b60c2c38347a3914a012a383c0d911d224d4454902f05290e2623a888484131c44430876f07122162083c04b0bf2192c08386ed0e0e37441044707963a2b742fc8321110a355469386b10d7e2f6431680f70e0e2cfc8188b8d074a0dfc85d90bd18a2259c4be906704111c1e44286bf1a4e220c58e8add0c960c841de88a5176e1084478915b130225fc4a9896722860d6487783f48ddb227c02545ff9f0e19c2184c6b10d760c22083c1070095149e8188b3e861340c45ec410788ea041a104c8a5176d041e452889f176d03368b6866a8097033443288a70976012c5ac8bf1020e0ef41d28b8b04122f1c1848be5221e442a184cbf10d12399451a8ce512ca10ac1908309110a220c1fb83f51a4e1ac435f82eb213d0c268578bf08413012c5ac80cd020e0e945c583bd167a0e8458c8ad9152a2a4c5f8832107ce242c1048be51f8a442c732846d0912121c51a830912da33945eb88810bda245432c8fd30de61e845fd8c0909cb145c3c782c78fc61d12104c04b019a2d641048a471a0e399433a842b1492254c1908f00841723b406c42098c96012c5ac80cd10ca229c08383a517e20ef448585f907422c6456c842b064222144408489090e08247328a3b146a28fc4a9896513b23c0434c869d1eaa0ac483f822f06ba082c46d8527134e015c0c385df0de1082e18c8881100a22142368b1b152a16cc696880d0de2300c60481d90e223cbc26b82cd0f8908260258b59019a041c1d28bf1077a242c4428b8b08560c8433a868d0d1e082451d89531e0108266118bfb16322b64549886b1f421f6c457912d1a5a300c3888a98820f2fc45ac842b064208240838bc71b161a247328a3512ca33941fb83f511060b1c442420997e22d64215832104163f147328a3b12a60d6455780c70dd9012e066842b00962b245418b0916a20efc4ac8beb09ca192c1048bbf21b6437424484870bfd13963838a1c841317e41df90fa8097012c1df820922750b1e17590d28413012c1e083bf164a29947e783a1019a0f9c1048b4f221611b41848fb6841317e41df8209148e341c732867521e908261df908307822c945328aeb1f9e0e84442888108da201431d885d169a339c08a90311a562d541cc869d0cc6201c42b8f9d16ad012e066842b0c82) (ReplayFast.packedGroup 6 0xd5a870c3cf079a2b5a86fc4a5082943762c58500a0232c2c00d801913bd1e6e4c389890cb6197c273879b0d86163c80850db8df60c8c48b50d9848e3a6282ec71120b9435621d87db10d5434e37d8323131143461e78396a19700fc45790aaa17b19d43074d6787ae359a859c1cb023942be3898715139d42ae2de81bf1875427e1bf82ed0701426e065832506b1346e3098615034e346a65acfb519693e6642b8f98a1331dfc42f50938036007402150898d8634b24acc3bf12b1420e40c876ea0ff13e4307506d8a3237f2834c6c31101419e2f3865aa0c702e40774c9399260d6215ac1ff056a0a52830c6371695416651a896d0cb1415631b8abca0a725345204d5382b6055c06c46cb9aa61b2a821c22f0505343e3ff8d0ea08342b41178b0ca07f1bdc48a5035918e2514814c029204f0a1c14182e10621409637e8988a03f0c8421490d4a033164c62b50158e12452a804d00b110936861df83b7176935b631b8ba6982b29745ef42098f4a2ddc5a18b6b1b4235b480486b10d6e1afc35e86bb16d22d9c4528b6308ea2bb45568209110618ac2998b6f100e204c5b88c3b182a290468388c104ea2c9c891911d07562d7a60acaed14ce0f9c68b8fff0cea1a34344866b0cda22bc5b28573056230543095009914a2d8c23a8b6b1686082444250018dde130a13ac3c3224d08264528b63148e341c68b868916ca1a3433a842510d63ffc52788c11492384c70b88f908ea2bb4533879318462db43078dc30fb613e45b888af04ea08245b7877b0dea43e43ad826d04de1302104c7931032082213ac47515da2ab4402820916de204440990f91876078c26182750989082675187110ede0e84104824722313ffe3478fa1885e21b26e8c33d22c935b66d088650f4a2ddc5b588a71ada3e8435886bb16ce2dcc5a183e7200237445118c5119ca220c8048b5f1f9e3f241278ffea01320148048b6f100e2dc4315862d0a5614bc08c811b1392446c12d831709320a9c182500196861df47ffcc4116dd3e866b683e7110a292469c8fa11ba32dcc6e88b429adb2dcc5b58b4307ce11b42428b5f1ffe1ac435b86bb16d22d9c80a90011456322c6b68647164d40265778789201140565778b430eee1df45b790098a66285c6f58633023227227ffc48516be11b45a183e71f4240045118ce51ffe2202800cb732002217a7ffc48516be11b45b983e71ffe40061d083c921562c9a7ffc48516be121c244846d09762dcc5768aad16d6217c5128a2b1a0e24c43238b2707a23ffc40888db118a250c014900120070a1414182bb062140065938b5f048e0e7408a8ad29fff2c9c2428b5f090e122425d8aed155a299c5b7900111b6237c4628943124a00a480a831100aa01647ff50018f1220145778a690b5e20345b887110ede3e5c12f82610a5a2b0c842833f1c653ffe243848911ca3fdc508842d102a1f5c4354fa196e62dac5a18fff107644947d04fff96862dcc3be8b6f0efe2db438487771a9a2b4a6d0c7a516ea227c6d04df18cea37c27eac7830e8d3f4e1e181eb098d36863d28b7516d62dcc6d08fa18c822d926b6c6b115de29a41f3846d090a21fc5af83d1022a42cc319839d16de14746b64f7f849e3f22736c70104961d6a6e8c85f074237426d0c7a516e62d0c6d08b6d0efe228c3d28b7716d62d0c5b18fd108ea412442f86b10d6e1aec5118b6916ce314434d866d03de432c8b14dd19f9e0f245938ad3215640c408a849b093244c43174da18f4a2ddc5a18b7316d6308c34d887516d2449435b904911462d8a51cc64716d5274623a911e919b1e1446647a580962d743d28a39182227441db8d25914a2ee24e8cb5d147230442158bf513a22ffc1178aaf12aa33bc4a888a518ee29044bf8bb91cca21ac7bf86750d121f345e58d25168244842378b8f0c1e13e428490f9216a31bc6034d2597ea1a245e58675153a440430780df09f243e460388190e22216461a87c504362b0a4e8cbf513a233bc5208e650cea1a246118bca93a32d7451c8c1108562fd41908cbf1a4a2f2c3448da11cca2d0451d8a411c2e23047a683dd07aa27445dc4d25885644124e8cb8f13a211bc8214cd5915e078c1858c3a94cb27643784a3997ea0efc3208d248f4b012c609889f0f4927465ae90351e9924460f580d88f4b012c5fa8c110f4a19045e547a580962d7460883bf1826228c5dc842112b22ffc3fa8911144a25443d2491190be1ddc3be88cd180d1e965ae8c11077e2ee42108959220a2ffa3d1c0c70c2d1936053810483df1a6c30940b581d2184a025c321009602d45648a8316122d4444f8bf3085622945d68475076e19345df87a5110a349c4418e6d0f46274451d8a351482254c4b288c121120fdc26181b9122207ba4e8c47515062c243d28883076e10ac5648e6510d61a043e689d114ba32fc5f582210f1a44423d2c3b708560c845248a47149e254c68389671182422473283f709861a0434881ad21d119361db847508560c842fc87a50d6233543258fcb0c5a193407b8e651cae28ec5208b8312a623048188359098604c459a47a5876e11d421583211f4222123d1c42b06420ef46d0894f19de259452083f71cca06e434090de8c9b0c8433a864d0c260fdc0639102820f254c1ac40b580960c84083842b016a2ba455487a516961a247328a3b146a)) (q (ReplayFast.packedGroup 6 0x4c321863514c200941ea85dc9e373c6c65f51a58e2220bc6f751a38d8241228d0c1cb023d467e2998554a33b10c4118835ea3370c34116827ea33310841908a18a32f1b14442519582360e7a8c9c43d01a20d7a8c8c6c71a59463e42584d6a31b201c441518b88fe24fa8a3c6c1110917762ee8026a24b19ac2eb87c2a23f20c43698890a22b06c40d988849e6720f44484dd987a22a7608a8d1e952b44944ee4a8d85fe0992544c86b14eb341c4bf4a6d9e66217a534c247073d0b861928988825706fc4bb406385da018a05bc20303fa0d5a031c2e1098100d6385914680670cac2f589888063029c62b40278026005400b812b14d229b40188327135e447c4f08a89004e29d40318033006a2a3454e847b150a0dbc1b88dd9083e21b451d8a411a72230405b84c3152a07ac88a4a8d8026005400b812b14d229b40188327135e447c4f08dd91519447e0318033006a3dd62288370951b2a24546812b14d2018c019803510da107c1b84031825629a40138a7514da018c0198017002a004c01a803108de26bc1b8841f08a227846ec886d14da009c53a803108f62a745448a8d947634e405b8899152900c60188a89825629a403183a11ee900c60958a69004e29d40318033002e005400980350062385c7588981145e02dc88f4031802e00540098031130234e454689dd016f005c00a80131362217c3bf80b715112a36536837d06fe03dc0958a6900c600cc00b8015002600d41b783db1362271412780fd151a330c01251898d0221b288fca9506de0dc454283db083e447c4e2403194da0dfc0958a69004e29d40318033006a0dc420f8030a02f10c480b42bb88620d5c15d84c0a30f107c20b4dcf8d1239920ecc143220e18b2095c017002a004c0958013002a005c0ec89e1150a227c8c341d9804e29d453681d9153a11ec21a8dd910da395c52088c11b9d461e32089dca30b0aa420e51838b7a1d626e7c02714ea29b41d1803083b32a1400b8015002622640ec437b863e0e8c51d8a4112a6385c46083571b9e0dea8c0c2a90f9545fe18184b6a2fb0aa4253841ca2ef10d423d831f0746292452789531c2e23041ab837d22e709b48b5516d8d021b048848da2a2d710d4260514d855e106a843c433210d369e1d1846f1b4d3f5e0e281248f4b221469386ca804f009c4528a94806f241c43540278f4a018c0198035004e29a42228370804f1e94536889d153a005c00a80131362009c01b8a8894b7203446d4037806e00d452d8fd71519296e1d480b710be28ac6458037002e00540098035049e374c4e7870b0fc61d2a05bc037006a1ddc3be914c804f009c05b46058b76198205bc013002a005c45189e0804f08bc3bf83a9063e0f9c52d802710be28945118a2f13ca341c4a88ce518a243541ad8357087a295446788d311fa26348b0860501a6032c0ae80b7109e1cc48b2c4df0a014586246837f1d4f06f44424a558fb241c43cdc59310d118161d4822f063e1dfc42f8a2512a20d5c21e835b07ce23f4302879b12f702a40ae479b8752217c5128d0721aa009c18f895106ae10f452d88690fb2234c4768a2319ca28ac6458017002a004c3e789cf1d4e1f3420f835b18a2018c01b8033150a190450980d9015a029c4c4879b06fe1bcc4bd846d0f86105c33386108c0b0ea4117831f0efe217c51289510c0a0d6a05bc31f14aa009c4c490d30df222a407c80cb016d456e24680fb06fd37666ec8a84a2931adc442865b08da053420b4ac7888222dc4b84a71802a004c00b812a8c0b005c00a80130cea181456347a5913a29c400b801500262a148a487a5139145260318033002e0054009803522920dbc4ee83d722af191c4e244cb86de132c1b8515389ba159a733ce67082d453e45b8971087d45366c68a8ca293018c01980352291452e56d89dca2930f641b75141888a1052847c473211d44ce2448f1c806300c42615131898e062426051258c822a12031c0631509448e118843106ad44762458f211105018e00b80150026018a753ca5b002e00540138013100a206444188811386122c86587791ab537be15487c49bb3005c00a80130cea1a24563cdd91425018e03181d993ba1904095cea7142500c60ec80f7006600c4095814314c129f623d837c94f31dfc1178def10bd01960ea81cf0831018e53e8a69066a29e4563806500c6227c45284669237414448d8232a2331db4761c771104a098a53ccea714f229f45348017002a004c1ed89c50c862a1253ec017002a004c53e8d73913e278265dc6f90df622a253ec79314f9177601980310bb929f66b988571d862a2453e8ea714f20c7401b8031002e0054009855510c6147429989c30dea44640698a6107ba0f544d88a7514da08bc3bd8435049e32ec1ab51198dea3a9c53c831d002e005400989b1045e1dec1ad8cbd12a6280c51d833b14e239943448a84a22b0f6c53051138fca1f0a53eca7d1d4e2a1431a8a78a2230354887c4ff09fa315a886c9151469442e2e78670a20f07240fb4e7b846239ea3f6c7ef0fda01b2882c3db220703ac1b650fb80d2019c40145238f261562290c5210a4630f287ac45d08be01b242aceb110a943c60b58670a1df105c166841c85cf0b9c1008292a1db392420d82fb1e5143ae21a83b7045e43a283fc6f320fe1cb2874c8f912a6439639790e390a2) (ReplayFast.packedGroup 6 0x62c26152198872485e349886ca42b45dc6ba5213813e027402e814b029202e4079507f87b63a8a7f1c3af07053eae1cc8fe307393d6624588829d83034c1af4ea184760dc2738c813110539763da866d10b20cd475d4e5581863aec1a080909c7310944354e2d886e1302704c47b18e937fe2bd866a9bc70ebc6ff83c71d822c0a633c36f01723b223dacc6716361ed4750453d89e614f26dbc2bf09811ed67168b0f0106020403f87b5163e258c3098e5d09de36dc38c809101ca446c3798c6716361c44589877909f2037c57383c110be28944f28e710e6136de58b8e55160638e47168b0f18ce2c6c72e80a3013a155c2998b130ef2147427c86f31bc627bc64589e514561cb442f8db71c122bea6f1ce2d161e319c58d87790f6a2c7c3798de29c73395458187b5163e258c3098e5d18ce2c6c3bb85410c5e18ac05c8aeb1eb231dc515885f077e0f2471c8aee9eb3397427c8e2d161e1ed458f89630de601fc041872d0e621f34117887b112a2bbc37084511eb13a7e64a87309cbb1ed458f89630c1d38b67168b0b18ce332458d4e559616319c72e4de39bba378a716c73718ce2c6c6dc8e9e8f6b36e43da4e0382e6106a3dacc6716361ed4585863b0c82191c5818aff15ce308c620862b20622c3c589851d15e639547018eca91171f3c39747b58f6a222c05180a10102020c7168b0f0e121e3c90b92129c5b2c2c3da8b1718ce2c6c432805f00c21c743e788031c5a41fc6338b1b11162c8c7318b030d62278c63b8ce514562214320885f08da2bfc32383a11caa2b9c6958af29c5b319c58d80a3014202743bb8779109a155c3b28b128f7719643cb88808f6b222c38b87190122319c58d8e631606028c0508b0b1f5638b43078613017602e4338862f0f6a1eec2a0884c9c5b319c7398b1a9117319c58d886500be018444587cd242a2c4c90b8b0f10061de438c87170f6a024458592191c5a21a451d88f920ff41fc73952198146027403f808300c214f436e85510ce2482c05d8612a42f028c04e878f0e76156290ac05f00c21c443848802a41338b4581488b91164822907c9a90bbd48266338b1b1d3f183c7504e778c822c2a716c08100fe020c3678b070cf62c2a664ccc91ce5222e7168b0b00fe020404186cf160e19ec27784f900c2222c3bb8737161e482c2a087890c2618bc05c80910e322c5c3e7892b1f0538b66338e769117028c050888b1099328620f835e98cf0e1c9048aff0c1e028c0508081010622646338b0f0e121c2c39b873b2425319e58588991646227c58f88a5070e482457f86130f26218c1d08c6719423a7c7164c6780c20e1c9048aff0c1e13bc38e879310c60e8458588991646227c58f88a50c26028c050808100be020c633920f1c5a024438c8803242720e44264e2d963e2bec040807f00be017404180bb01be0394573911b08d607ac21a8c431c5a484653a84c2a41f028c050807f01061f343e7884d162e1eec38c8091017602e4338920d8dc218b2904c0a3013a01842fc92090a46482e277851aa4131c2c38480a301420274040808311321e3441c884d0e76148a903c1730ce1481640d8b16a40726244ae8c74a40317b47ef9146a3ff027c04e83cd029147f60a58149017204928fdc0eb0c2547e6398885106b547de27887c2a3eb12448f98197188d47ce1e5836ca3e3114477e4ab790a62ada8f7cb79174a3ab45cf51ed87362a341cc51eb804203c28f4d15907e9479e15587c8a3bf0dbc1b581a323bd479619a836b23c71134227806ca3c30cdc387836f06d61d1c3a481a30b52477e16c806ca3bb0d041a18a02a3b70f6c02651d9928229328ebc70f0e9547562d581a700d9412e2f9904aa3a714cc66190cd0ee63d8c08787150089474617a884c9fcf198432c81b7030a3f9a8e7c8f912a6438c39851cd8a5a1dc28e5caf30036006400e8a02a393310466181d30239471e8e386e510d9471e52088c10dd6130a8e2c33706723e528e1c8831a4e44541728c3aa38300bc0168734a37f297c57288d6a37b016c50387dc8e471c8c871510ba21619b28ddcae70036007400c89c4a3730c7c1d1837ca36f32d41be837f049e03f459c4cb597a63dfc5ca4013802632d287ac01321e9424e00990929a1f004c68747ed80261fb268dc0131a3534ae0098d2aa163004c8585085802642127cfc0131f3d3ef60098fbc810f004c0434f7180263dc27cec0131f39134e00984d2810b004c04240438026010a567c013159d02260098088808b004c02240478026011a561c01315853f060098fc09da3004c7684933802624ca774c0131dd13cbe0098f2e9d93004c7644d438026350a634c01318d132be0098cae98d7004c635406d802601b2632c01318c91fc600987f0a36b069c0cd84189e2b341c4c488691e4e137c34686891e2946ce31f89c49f2b004c7ca51b18b3a15f28d7c19902e92a1644f8a8513b946b616582ac9da70ea418f8ed310bd46ae50991a98c82277a8d3c24106e12a564e2864314252a160098f9515b529c6388877494371b2423f888690e710d443945dd8dea17740138a6114e1009e65c8a1b004d29c68158c3b04fe0afc4574a61849a42943ad45dd845a009e1128c56802f004c0228043063a0c7c1908a03117a26ba00ac22906460d6a009c017002a004c5388a9514e22a140138017002a))) (q (q (ReplayFast.packedGroup 6 0x2c3c58587b500ba10d43e68c670e8e2bfc110868915ce2bcc6b58aea95cf01743e68c6715fe48745738b0b1c42017c5878b0387aa3d3257dc05f161e2c0c58d8e9315fe2bec5858db907ba38726dccb031636017c7a68b0e98cf017c58787b51abd2c0e58583919cc62c0c1c88e7296470f2c24e83968723186c1c8805f18462c3a58bc4851f912c1e02f8b0f16162c1c58d8e9315fe190c5738b1387b63d32583cb0b0c8e383a57bc01f04763b22577c43515d70e8c7224ab786822162550c32501b129b6065835a90e30cec252839686f70ccc08a83cd0735028e08a83d11f55027e00f80ee813b0ccc7648c67003e47b2030c02102e9017690f806115fe2c2c02e8e20812310ac01b405d863a018457f8b0b0d12020403f808300ba02f41a180c106720cfc57b911b15e610ac4388a3b12a6024457380d3074e0d62048c09f013a050a02ec05f161e1e4402e88a515f648e46b88ae680bb2c2c0308aff1c3a018402e80f30106020403f911b15d62bfc5858689013e0274536921307ba2bec21a887302862bcc02f8b0f0146027403f80f7024a0dec2378af706820244285852b0aa129b60938b0b06ea18d47264a598d7a34b24adc42b10d50186575806112b6396458d409388f646e2030c95b163601845898b0b15d6296457983b310be288c6288a2b19162894683824f0f6a020403f808310d621a442c86750cf60c74583837d08da024c58b86fd1ba640943ad875d16462adc40292091121024e3da88590126017c587834306821c7c0484a598f6a2164040807f01060cec1998af722360efc2158a6c80c3256c0308b1b1b72017c5879229184922ee19d85b480c30184591882101021ed402f8b0f10b2028410bc7850edd028610b826281272bdc75d842b0ce236f4577406192b62c6c5758af30766217c5128d0710d221ac03f808101062c2c33d8b07083e19d458d8aeb15e60ecc42f8a2319ca3c7c5128d0700be2c3c3c088bb162e01840498e4680c3017c58788bb0f022c2c04180611bb6220458186b1142a37a2049c87d1616219402f8b0f1542028c050809314b2201440788d1109a2bbc45380eb240a0f5c3a1837292b7256c02fcde300be2264591524b841e0902923c45110f5378e02f8b23112a378a913c8c500520a1228fc8b10a3e1d62707d24715cd378e58d8e0f15ce491c6f15205961619d43448aff23ff03ac30b4de3963e481402f8b231bc61f3c44e8afb010201fc041911b086a017c591889d15f62c6c1dd883d244e383c5738b0b0f6a18ec58190cd15d62c4c1178ed323fe2bca924c2ab0f8948169028de380be2c8c44e8afb244e2c6c7078ae7010201fc0418de3144a341c9238c432235481602f8b23014602843e687cf240a2132923cb0b0c8236e48fd8afea48b03ac1b85243886a43ac920ca3b10d548fe63b923d9456217a91dc46f1bad43964f2895121c948e658581eb066a0ccc57b8af3084a0eb4237921110d536f63da857b1b7948de26184c905c60c3a707c05f16462c2c44c8e0ea463008c28d4e77863e0e02735ca3b1c2e0e02707c6471635361e4108d8680bf48c458d8b0b00be391a706c81311060bb4912405f9cee28944a88083010201fc735911b24622c6c02f8afb1616027c04e86410c7636e457f8b031c1e3834579831f15d608bc835835a9cef020c040807f1cd6446c9188b1b161639dc320885f0c762bfc7068b029cef48c49134e6ba4622c6c02f8afb1cee2bfc585809f013a191c7354e77a46239dc58d523593ca1cb2919c02101dd48c602f88a515f548be7288882a45b1a2443451ff822a47fa915c2bf058a13228ffc7791bc628944a889e50dea027c04e8093010201fc52c8083028647fc063911b233a2bac1178a7921f20d7c2ca8433086a4112914cb0b0c8e40f45734963857a0c3a02fc05f10fa258c90f522796361dfc57552258dea1d6a90fc7b510b1401e19990d09bc72c2c42f863b1bc539761e78ea29cab1f3c37b8dc30e5e107c110836a9c5319ec61c4dc5841a09024f8c3c52131258e19d833304122bda1c3c47b0dea1dec1278ed50eb5017e02f8af315d60eac1c38a491a724264714438780be258c579808100fe2c2c3da808324422c1c1c386f71aea2c5c358866b0cda15ec72a8858870f017c44f8b1b15e62bac1d5877f00be258c040807f01060e1c88d822f14f2371476946e78fca21ea1c3c07f0102020c58592211cba2c1a02fcaf315d611ec25d887d0146028458f805f0dce1f3c1c38b168dcf017c58f8aeb15e611ec040887d00fe12ec25b922515de1b9c58b86f713e2220c5238d0711ba21ac3d4841f084a0a2477e8af693e321f405180a1100a201c4268b130f0e229a373caf315d6017c23d84bb10fa028c050838793e221343c988a680bf2c7c5798aeb075611ec585871d1542024c02f8a5900c21f3440189f1070e2c6c90f8a25144628bc6838ce5118221a44358f1f1aea349c0c8868d0dce10dc80384c6870f2bcc57587cd244a0e1c5775225875608bc18f84351486310a1c3c07f0102020c58587cd24460e1c5834e5d9aea1ac472e49f1900a20644418b1314921bd43bd824f13e10e1e41d9225070e1ed402e80210af619ac3e586711f0e104442c52258f6a36f2911c67b1af2488635b8d74a43f2c2c3da885f0ef218ec58990cd160548763218b0aa437) (ReplayFast.packedGroup 6 0x42fa991c823104a42fa48fc91f11a51dae36c811b0ed618ca990c57b25194c7e92c8414a63b14e429d8019008d4c6e00e801900360092858c261216218ca853cd1707ee19d485352fb884a448497d897ea633146430753178e2a1c4c02153159a0e3c32989c76f04c22b9a988c23b06dd4c3e6848d16a61b20d441b90bea61708f48ef874aa61314bc3185307894a22426a5cd4b0de1296e4078a5aa60b0f4468f530381ce0db2980c64117d54bfe425884305b5470e22c845700d945ae309860f034616a40364fa38cda19ac0b5857300d900c623d87550dfe00c215fc435130228ec524916b0986310c6d182bf2386062c7d14d459a8a0d5a97ec3d500990ed62298f2c816f02dc59683af165102de1e383b516f500c621a83a3063e220c5248a47149e254c70b8d0711820df41bf8da318860aec1ac80b7031e165c0184e27900e389c6e952fb9a0e337a97cc2a700354bde512885e912f225c5d452f5883607340bb52f38892111c03652f18f0a2b9a977c87b25db1154975c45300d94ba62ae893ea5cf0dac71b8370994b1bdc6e187cf19494b962488396a5c72d341e28ba89b3f220c6938d9e9b6f0b146db52e187560ca41248a7ca5bf259c77252dd82ee01b40e68453053e105296dc40f250d4b6640e881f00314b5e96b87170e3226c296bc7c30f920bf440e90a2a5ab037c30952d3a5a62d4c3be8bf6a5a71de43bf8b54a3ab2ff43bf8b5a80bb01748ea51db80ba476a8efc05d23bd479602e91e4a3c301748f0401380ba004a87ac05d21e9424e02e90929a1f017468747ed80ba1fb268dc05d1a3542c602e90b09f3f01747cf4fbd80ba3ef27cec05d1f39006e02e801a8033017400c401d80ba0072768c05d1da124ce02e89329dd301747744f2f80ba3cba50bc05d142d350e02e8d4298d301746344caf80ba32ba026c05d0099328e02e8ca280db01740364c6580ba31923f8c05d0fe14b46162914ea59f17a42f58c3ea59b1df41278c5598aa217a965c779046232e41628356a5931e2441192c78a621dca962c05d00fe006400e801b008e1dca961c8211b0e1db42988080a5831bd43bc872ca57f1f943e352bd80ba1a7434c806ca577068430952b9879a4ade07592a6829f234c0a788de91171bdc44552b58772426a959c2d706e124ee02e801d1275392e02e86d30daa392a958c8ad115e0c8c6f452af8c523e4a956c85107014aae5c1824f17d94aa6387870904cd478e02e91e2a54f0174881836f00260b54952c1a708cd4a8e16c82d706e54a86893929f94ea38e294ec0e707ae3d7a94dc68918714a6602e87f10f89428e02e801d21454a5e02e90f50fea3baa7cdc05d07361dc47cd876ea52b066c86f4f318c5a38c605c811c92df075479844bd9c6243e215ec3a5049e1dec37a822f0e62278c4f589ed18a224bc67792250eba0df41c08a6104fe0d5c1ad85bf03760af425e818d11b625ba949c8570ee23d8c1808262a5233854912528f8d3219c2946c7c90f860bf4156528b80ba006c00c801d135d4a263e187c70e324a1e17d82aca50b017428b8c230e8a1d2455385ab05ae01b2941c5cd09e215f2940c0230aee0aba93fc119073d49f641b8890a1bf072c86f527b83aa49da93cc68110d149de0e6866ca4eb05ac20d4a3994722c9a939c1d10c5949c64038b70a4df2d94936c64116d549ae1278251046525ee32f8659037225ea934c1170109499e0e880c4a4cb291c6225263890a0c9c1c24e4f9c9e21a2930c20916c1497e4348d311ae94976059815ca4b749345b2525985121ea292bce831a6238e292ac2610edd494e402924ea4a326245238888a49f393c61c524d8c6a2daa91cc2d5082948a646789350525487e71c921d9a620e22909c807070d4826672896d110a220432c82f10b76367a7c0c6f71f0148165b0832716bd479e2cf857ea35b443443451a1973608bc5a34f4f9e9e2d128ccc1d1095d45be339866b033605d289bc0670d5d44ae3218b26a1bf02fc0ba50dd875a11bc89047078e0e2cb285fc05d0032424a859c64316713c5e78b8bbf0d022f72857c5430a8a16b2855c4650ce619ac0cd85a70d5d421627c8a26a0db044c316503b8c862cfa815c1a308d5405e20e821504c93e9602e801b003a00644f045a38aaa155c2d1851a9f3707446514f8389f21552764c30100fd3aee08d862c9d27190c5944e7b8c862cc203fc05d00fd2afe3bd8abe80970d1c0254e478bf2391a704c3ad1c1139ce3ca8f8299af0e9c66b4e638fa639ea6c8c33f1b211aae02e819700d91a9e35380690d55396643e82088a4300fc2904e4d868e082229ac02d0a69012e43e804a9c8f190c89b4e45807a40aa53cc3bf14f1388604b916e95c7215c5714e1d951640ea707c3b7233137a61db90169bc71fdc8364ddd8bae3e6a6dec6fd1bb936e63bd912a9b1300fc8554d478e2a3e92664c71923cd319e26e90dc963f0cec86f4109836a042258dc2f9217d2c3e10791ac961702fc8594b078e2242ba57fc5550b8e156257dc05d0036006400e89c295e7017400d8019003a2832573cd8907211ed605f91a08723017400c801d00362b0a041c0df0189020602e8d4680ff006c842405f9a2a2f2202ecb0b00be2c3c02e879107222c6a02ecb0b00ba2c6c02f8cc9161d017602e889f163d017657d8083010201fc583911b00be)) (q (ReplayFast.packedGroup 6 0x11b4a1984f90eee3bc4358938f003224ec8e593bd0766428aa19d43108ca19bc236849109f21ddc77886b1271e0064579893b277a0f14851543188ca19bc2a08c49003a006485f8a1319c24c6c31b8793127550be56584650bfe19c40b9840d1857504c0434c1f983e2e2c1d18bb4983f307c615542d979650ae5fa94298c823042a09c4ef10b14f861d78b7ca77b4f84a008885149234e442f93bc9597504c5655425914612d2565c4650cde5094565866b284f1e4c9c7542588ca19c2a11cacb0ce1508650980250c6a4042565c01d00322b2c28d541f84122e4aa0ecbc717f63024607929b17e1506e8d7887aa827022c2328671282619ac447808f0a821b8c31790df033221eaa09c4650ce2504c335541981764f62a0bd3bf17f5504e045854d011e15044478793282a126426784d10dc618bc05f94131615505644788a6a8274f640a554118412503e5c98b99281b190c59554099792500e3208bf2a8033e1460953f997462dd45db8a5d16b54fde9808bc09c6f01a403584668bff38dc93d801b0bfe4fdc9fc9400a7ef1c3c3a093f6a80317fc71b927b0036129c9ba840310f6381c33586b106820f9c250849308da13e4a008c9928061ddca04540b975e10d45b65409a74e501c44293ed149223e49da540797fe2ddc5c78b5d180e2ee47c4831f074a10d450c5405846e0b6aa01c8611ec150062ff9375080621ec71b927b0036129c24988a6a7f70ebc74845ff9c6e49ec00d93f90bfe022c9fd53ff97ea4ff63238b40a7f7007c9fd500ba01609d29fdc61327b24dd29fcc71927d117fe3c785fea7ef0d0417f93f5854a087a9f9c4a70952006a2ffc5ff1c6e1194335879303aa006c253849327de229a9f8c0b710bd4fbe43d84030ce14ece6098bff2766321a9f6cb5317ee2fe45c28f57a31a38547564e59969a27c45d44c8796ba27c45dc45ff8046007c64387370a36119403485ff0cd5321e71b85410eee3d5c3a087850f22396470393e9003607549f4801b03a2321a9f5c209277e2e829f4c30305f61f1272cc46d0cd61ac40ea801b01020bec10f831d066e0cf49f293e7110a292469c93bf1cb22e829f3cb5d18222ddc1df8b5d180e30449668b8ea7cb1b3c60b4f578046146c232866f00d23d5a9f1c8850907120c5e5412f825e30429f0c9e318ee3394515888510be3042337c1d5039a19ba7abc01f1ead4f7e25684ab00354f760258ba3168e2e6c9db8b9ea7b70cf49e780ed046e01b29ecc19702e94f0638793c0a7af08245d153d584122e829e0c33d10b138de9e08e37011a007c8858175032e184a079c1470292067407953d38dfa1d6a9e8cbc50dfa2f0a955d2ab16a14f3e8e193cd87960daa9e5c5410c554f063c793c0a793304c6058e2718094f1e60793c597e64f0e3238b3ea7831e4c9e0538da71a2f029e0ce37011a119400f80230a3601a40ba938f0cdd38de3c98e36a76b4e849c8c7311ce62dc41178b569c6f4e4488584031c6e05ac20793b4a77f3f3c42f53bd98122fec7c08c0ea76b144c9da53bb8e2a2ada9dcc3d722054ede3e78a78a76b01b443d8341114e0c646fc82da825f30245fd8c03181e46340978e72a76732547c253b1a75e220a6c9cd9318114ebe5fc880717ed38de885816b011a1b4c624856b0b9a153431584a500da125c0fb8e36a75b050c56b4e378c2638dc8fe9163046e47929c8c7930f1e4e429d5cc1318222d745ff8f8914f22dda9d4c24f1c4d4e9e5fe8add163a30145ad8b8d16ea0af618f82bca74b304c5ec86bb17e54e4e9c98bd0a7472fb435d8bd2a74338ec5fc86fd17ed4e7e5ed8bf50c6a2f2a9cec70f156d4e6e5eb86bb17e14e6637b8a78983b30745fd511797ea445c6085397910a04bc39653958c862cda9c8c46527214e4e35d8beaa72319ac9c7c6cd182d4e363448bea9de311943354e7b9cf64e2c7788b2ea71718d431c8b349cf72f3c73d8bbaa7130c7c9665387988621a45d393858d122eb222ac45500d94e0e03685731f394e0619a87c50fce3cbc93ad1e324e94dfe0e881cb08394df617f84b6a6f7072c05f8124850708bc1db828299c71de49128ce310bd120e3208bf4890312042418c3aa6f309349bbc80b0eb54cbe00d932e9eeb0cd47ba5375a216381c3385373903a207c85f45538a0e154c2cd84f6a6e301b48e19302a6df169c8e1536d865e24529b5c63b16fd4da64158890a6cf216419b8339008d4d9642b836ea6c71c444158d4ca6c3044c85f4ff182ae3fc29afc2ff04c54d6636c9358a3a71e248e9535d8e2a1c4c501535b821e03129acc6d700fd4bc638492f0a6af04341f253558e121e149425353839e0cec20e896f059a0aba9a8c6d90dae49fc130935110ae0cf49a18774a6a309841cf930d0c52351a93fc33f0032098493f534f808a0e7a9a6c42b12b6414e82983f6a6934d2420e534b822a0f441ce534985f20e7a9a3c1eb086a48da077c615154e03ba963c835258d4d162bd87c2a68714e4023530da32a0e7c93f930d26834c5c99c8042a32b12b48ca533f9d921dc299ec11b09360e7a993c53b09361264993533ba066289299cc5390ee94cde2488416a66b330c08c9316a66731042e48f66a663156c32c532f803200744ed532d8bae0754181801aa657046431953298936020419983cb093242fc1cd532780364c72992c82f105a) (ReplayFast.packedGroup 6 0x377400e44af8bfe0e4c1a285410a9a1524a38860d0a1212bc4614f418542006c38c8f4091874af434d8793118650f425848c39186207c40e88a709364a2c00d82091eff0ccca2448c39e7242447bf88a70932133c94584cd118608227bfc1d1039a021419f80c48cdf10ac2128b62895f0d141c985490a9a17fc2d385410cea13e440d8c350a361a74306869b257a3ce444e88990cde3dfc2579199038e4eb2a12cfd11eb62ed27bfc78908da1ddc17d93e90de6215c38c808727de2a8c1d08f7f147650948a8cba3171a3014607915116b55096436841f06e208849d8873118ee28ac42f8ba11a2e2ed29d8cb9b1a2e2eba7bfce171a72217c5d08b5918063dfc5c5466f895a12ac9ef81f70032404449d945722ad17fe1c983450a824f2c0ea86630d9a2b2c85f862e87271e4c2ff81d50cde0d141c9860d27621b8c0478ad7096a12e42a684d128ad4ec62ff834507261a6c33786b1257a18342d3867508da13e43bb88a70f124ef41d085092762470c5518373046e3e522ffc7930bfd4ec61048b9f17362e8c3e793b08bff0e4c284866f068a1504315877709f21a6c88b85ff0c1a11b43c493a1025e4f744538ad3284a38d425c54258b4e470ca12942723e552169dc8ad6a90747f456b466f911e19baa40ce4b28ff0074a3ac01b00322b6a337c3931c6a0d14306869d0a9a15042ff87930cdd509e19e833f011119be315889d0cdd45c68b88bf28cdf19bc25754259c6a381c00c945a9c6b02340e68e070ce519be256849d03ee515c56b45ff868a0e4c34e808f0116381c33981750f1238d21c9c3450b4e11942a08d8f241600842ff866f0ce6223c0ea942503aa023c37188a3096221641c9862e8cdf0d142d3854d2416363c2a0846509f219bca3a81d528fe509c00e547f8f2651f617f83030d6211b43bb87750d5e06940d0812f277a0e840a588a709323ecaa3ac34528e311946c7802128b717fc33953b1a7424ec2a18cbc917b218dc60753b190d228ec51a88f919ca500439693b08cdf00842ff888f0ce517fe0cd81cd02e90d163378517068a19bc39b93e9286217fca3881d528ca1e44285947f28b551c61a294710cdd46ce8f183708cdf51f4337927b286246cca3a94650bfe142404486e328ff51947ca547d911e46caa3ad1b30d6219bc93d943107ce0d142ff846d09f20c0c24984a705f612849f491a528ea51e442b81730ae6106c2a092d523c6184c71880e30c5e01b422987930eee4e9ca3e8c1116e62d645da9215171551f69f88a2319ca22145ed863f168146ce337927b28620d142ff8dff18f63e8c33680870112010c02382a3080618c4012879312764bfc12191fb236551ee1d7885e8cdf50c41a285ff08ca19bc903866b28ea51e42eb801d142602243c9893b0c824042a3cc7c7081e19c2a3ac303186a021aa18d4310a2e51d2a3bca47110551d61a294310e6e4fa42ff94751bba1e440ea8019003a511ca2d5475868a50c4a38c73727d217fc6ff85410f2249dc7a1804328db18c4a2d4f439e860062a18d46d0bfe0d14a18927b28de51c400c943f221551c6a3685ff068a50c493d94710a12511c7b8547395b624eaa38c5ff068a50c493d888f28df50fc336546d8bfe0d14a18927b011e0c0c61a80870a82184ca0c80b90cda18bc44786e2a86311943378acb284619ac6ee85d7241601ac944542388ca508a565c3031f8e4a221a2cacb068a1cdca189374a8d738548c65469a3562772a33cc7b289e19aaa32c0190b9e481aa2dc9dd142618dc01243459596145c1a253978c2602e43174e3d867238f2009c3330796004c1b5434595961e441a24c2b98162e346028ead16b50d161a29465159617fc2368c2b272e1ac43bb93d5277e288c1048ce5110a2e929cbc34528b6519425c808f1c0e4e5c5658741099a133c1b994190ce130ae39b8c2aa3df2e748f78b46a8cb2b2c3c8939728b617fca108c170932511aa10d3cb182d0d169cb8acb0bfe508428c937528b650649cb849d15961d0439b85ff10b2030c1a291c3099e0dcaa10c49f0e6e508265acb7f196a2d32a2fd1c306e15086a2d8c2b0da61b3c00e801928414e5ea2d8acb0e6e4e5c25884b5011e381ca2f887b0ce206646df8174a8c73f4442f546197422dcc19083f6a8bf2b2c3c69397114d517670a8dbca72f223c9cb545b811a381c3375459864210841fb545782860e340a5545384122e92668ccd114dd51465d9918d1761504e04784aea72f2b2c39b85ff18572164336866b0186513a565c5ff08da13e43bb927b15964dd40b98403081a21eca27866b1856124c24b939728263dc29cbc6b10d9a4e5a615cacb0bfe4dd40b9944f0cd6103493d945128a630ac25b5455900e2222a29c66b094e3124367801d10b21c6c56d87871c9551462529450a72f4cbc00e8fa5139e4e5c4e0545190b213bca1a544f9c0e13b4044515987ee45644e8544d86660dbaa25d1a116c149c69388b6ea72f1bdc3e79396a8930f2c54854478d9a007400c8f94a88b184ca0c9374a017402c1c45443981651064038c0495972b2c9ba81cd287f5064309543d899e1344a1dc14b15ad4fbe425889d1de3090c23182da9597119456593ef1de150e69c7801ca86f090c16d54359f2a3dc2a19ca47110950be02191ec9de317fc565942f0f263bc2a18c40d10b13bc6a1884650cde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2495c8541292a153442c871927ba441c71b83e1290538dea63851b08ca01ac71b8671048250641b853dd80d2146c30980e901da038ca128e53277b270c50689b1135e2774501934f88de4b3295cc89d143a4ae2849c01921260e7a50ec333067a0cfc50e89c913c226c44e089af084a25644ee52b9868a051c79986d5103622742a094951896216438c92b9277a144c309806d283219c49a787c127dd4d3e8fd80e51ed64d3a9dec46528461f1c33882f921be0e7a95cc0690a36184c07480ed01c60f9485a520588de2e32729ce53240942d61cc83970086096c85f4fd7890a2df20a3c147294e3f5c2a094a7216a4dd40f792a7839e506285ad4a70a361194034867121be18bc60b4fd78cd652a42324dd19ba20e841b98fd09ba34ef442f94b12972289451189e519ca39cca20888090970064849807f073d051e7eb86b110960d1427c87770a9a15043c493a11ba2533c85a8513257252b4a5f93eb10be47ec07583a1254e2a8c0a3833700854ae6a00867529a142d627c86b1299e4e846c7851b08ca53440348671295a52fc7c390df10be02ec1d081469ba34e8435884f92996144c85a93dd1ba2534ca4e94bd257247ea9eed3dd174252cca66c3cb04114f769d093dd2999534e85a8dd1293a52f45518f711ed60e74106836f0c1a03b47c393749ba31b34368862f1b2242fc6e88f94a99b0e849de885f144a288c4f28ce511024ebc93883cb299a52c285ac4f91822445c85a940127564ecc366862f0cea0f2c7da8e0721be19c2a65d3a11b1e146c232867100d23e1c86f81cf003e18bc371808f04ca229c1ce83cb2995534660893ab23f6120aa67d4cf27fe3042a67d4ad297e3ecc42f54cd900e39cc60254c997e22cf43218bc6a97f289451189e519ca5314a5f8884a9832e8c2428b8ca97f52fc24294c0a95f0e5c1068a909faf212ca5787892742153427c877721565324a5486750c1a50049e594bd15ae0f5c0a58aa31fae051aa00cbff181a304ca008c371871532ea5e93aaa99342ac28985410c56445ca4e94bd23860f2ca54860d06d9531e8fd8ad6a98b2e8c6028c0b171a201c62254c1a9822e6aa5fd4bf1709530e19384851dca31148949161225e349c2178f21007624faa60cf81173d52fe5c48faf1ef552f6569820927ba2e82a5dcb9b173e512c37b8730a9732e6c23a8baea96f2e8c23a8bb6a96b201c74154b397422ed423a812ea9632e7c23a8bb2a95f212c45354ad97422e2c242812ea95708bc5ba484b912a212aa53c69b1b1d212ea538541292a0d1444e884aa88b1b4c36a9480a82f00640ba484b8f121ddc79986d50da6212c8a884f9182e511433a8ec510b228ec47c8d3929564ed4a0b54ab9d0e0cdc8a551519746303c5ad8b8d176e0ecc2379150a95319aca37808d1c0d529e1a287891e661b5436994a710971c6c10e801b043220a44258304a94f1504a4a8859293b509c19e833f13ba021c042947ea8fb30249e7cbc50c822fba762d3b110da30e4762514d87b20db21ffc49707fd0d163c98344892f0cd4a4e4345892e142c1a242f785f60bdc16d45ff89420cec8a6439389de13b43e493e9186a103c33981d50bfd0d1624b8509092e13bc2768393068a51f463493cf288f0a8c3e453cfa8fa0e4c1a28c690f12152424b84eb09da13e4451845329261ddc9e79447182d4f3e23682fb05ee128416d8221279e2fec6088c0916b2300c5c5921317694f3e9d0848327da1cc44f18c7719ca28ac9e7945113e2527e3208b50a8fb42ac1c9849709da13ac2a49493068a169c2a684ef09f20754a3e93e9186a207400e547d83aa4e3ca3e801ca927129c254801d0da6209c2ec53e7896e38d60ea8e34a12f21647abc34306823e527a0d09717a1377639b8858892f0d14a49869b092e4af4158860d0726169c33a846d0eee3d043a0878123663774248844706320b6c15193e7293e30245ac8c031eae2e2aa4fcfcf277e28945158a231a0e322c6728c2b11062214693886910da49c421e94a3231a527ca52c6bf17d9528e6008b5727122e22a4fd18d0faa203c70e53e7971e2ddc18f93e69e830d14a49869b092e4af430683930b4e11b427c87770a821e246ee8493092a124422383191e820cd4a4f94849e830f9c9d394a305463d04a1b54a3a74204bc9d593bf27da2894a50c9e52769527e95e8447066a46cc9dc82cb0836199458586309bbb0d1424b8ddd292552761a08242a93742fc9b985790f8d511ea2384b7292f07440ea8630a88f128c31586cd2877006ca234497868a524c1c984970d3a12a40fb84a5257a18342d385410a9a5254a4b82d5059650ec19a836d08360f8c9bd8142a92f52548d99496a9331b4c4188f38a92f125c252943b87c250eaa4ac6cf0c5546ce19a91b2a9270d143c78d8ea923524460b43ff88160ffc16d54918d9e4f2aa47c3b32599523642c8f7306720212a2dc0210af6516aa45cbf529132f2ca43c64316810e4e3c78392a8e32f242f28bd8a79f2f149e78bcaa87b0dc41b583cd01e14f3e8c68bc2a41706940d383709bbb1a6c45348c3972a03f459544b986664f3a257c3cd28990e4e1a28393095e07543318acb097230d42ffc5d7003912e61c98345095e198c56581d511864af430686650bfe07547a08793111e1b8c25c8f71284e03140868ad69187169c6c7920b0046) (ReplayFast.packedGroup 6 0x55369f78147139e0d041a2954b053e1054229954caaa7518c51289e5274254d49c89551a9561cc2a75c5e51ff54e3e289938ea7df051c4e78741068a1504a4a93ef112a53ac0b58341288a20a41528415113a11ac18a8305043221629f7c34527dd31b6636806caa9f3024607953717f5553622388a6aa9719ac336859d02d601b2aa4cb8908f62ecaa9dcfd11d551cde0a38737156e273e3c481470e820d143bb94670d62419490389dd1392270c4e795492a76276c4038eaaaa93010c02283a107520e74501554782e21072aa2c34310b1550e1df8eaaaa8330245fc8b7116ae2e241178ed2aa7f48fc398553d8ba6175c3ba553b8d9e021ca22553996422b845ff8b5d16ee0af45c74e25845e368440391cf1c4952aea558b5aa2af2ec423d8b869e1723743d44ddd855610723a0c147068a0cd43a08ddd0b4e183495e91e31e1646ca6eed1570f161d043098147068a37729f6cb85175e11ec9f64ddd81da377419a851323c601b420a8859053e0a8c38d4ddd866a3772a92c335088a4ee2a48cbaf0f9e2ecaa36c8051d554ece28c91b2a2af051c3a0834523f6184c07680e50a260cd48f1806d082a0a7c4ee915713bd1d060a38335068a4ecc2d38d8f23c61d042a08791082a39241b8836b241605cc33286ab01e204e414f946ca8fb28ac6458dbca7671e4c9d954698d122f129d9c7890f1e051c92383452a4a481c19a84f90eee51a46649491182e19ac06686b10d9a006c1528415083e11149d9953528fa54a4a9bce73186e370aa94cc0f16b630145db88072a5154d65fd8b53175e4ebca94553398122ecc4f88b56aa632f4c5a68ba917aa484c5bf552f97862d2c5d38bc524262df29d9d3b3182154b65e1863717a554ae5e0863717a14fd69fa801aaa530f14755552790364e0aa92c3350b3a11948f18741082a39248d981730d560a8c14f944e9eef023c7bb552384c20e5aa90d4db23d90e1670c83849097212c9ba8e072a3f0234a0c551d9d7e243e4878d16a89b0ccc1e7944d10b2084c54841478f26051aa8dcb991726546631a8b94aa2f53545e154dda9ba2f62a6ad4d5180954561ea8398aa270dc41b583db01e1487690e8d16aa2318ac28e8dbcaa1f345c6988e82a61f4c3ca825503aa062e4aa82c85f078a5412a86c89d17693afe1278ebeaa1721b43378b611b462e429dec3392779542633794e516c1541e08890beaa0b41845a655038c6e2e52a80c0fd225153fe7568e15188952d65f68b99296a2eb2a7ecb9f18162fbc5d98b5704ea2cea04ec33320360272a7dc39702720e7aa7ccbc30c822fb2a58c8852962201ca784d6d9ada2ea2a7bc0bf008553d61048b98a16f42dc5d254f397462e643448b92a9e32e7423a8bb0a9df11ec5c8539ba736304285cd0b91795051e3c78146a24b15e489254ed86260b6aa61cb9929862e0aa75c66d0ce21b4c70354e987f60fdc1748294a9cf520c03654e5886a2e42a71d2b118754ef61d0831d07c20cdc9de54e1972a2dfc5d4846f1969537e0338169010e0ab2a6ecbcf0d122eea48fc91f04655366a6c8b7c9a8f0c9c5c543918722351c5614c939926217aa6dc0b9008553662378ba6a9af0f8c54854d58d122fb2a69c7c305fa1f22a68cb9b188a2e12a65cb9d1ef22e1aa3ad4751c9552a600d8adaa94f20cc7e35485970a2db41d48358a90720cc14e87c4a84730dc4ad53ef91223b84335534f96fa19045c152cd866e326282dd4a91f334dd495386129dc3174470345499f163b8482d83f8828f051c2a08549294e2254451887b107a3e6428981ef21ea4d3c0d18461212252b47b880df15ad4ae65c8847b16f13e66a53851b08ca01a4035866b0ce20334a414549828e13e43bb854927de4ae42d38d8f0c1a4af43c493eb1f3220f49f591c3284a42440428339018a4ee408b8ad69f331e240a3883d0b4e470c6c792bd0c1a42447cc85790cc64b343e2885727965212966d1c3053a0b2c00c932f15f64a2ca2f8373097227744d8831d07424b345014f999f8e1f1c7cc8b0f28bd4ae69f78549028e13e43bb9423019a15cc2328789257220fc3df93eb0c2603b407291c300da501404252b9828e508c06687890ae611942a484f90eee184c9f580ed01ca4ae29f5c20917422e6c5a3944b16c22e741df93eaa97f212c3095499a0b60fd2a37c42b07f5508e2a48147068a1ddca4c8805103e4b6440e8ec926e6006c99789b113ba508ca3786b11d560e841d9839d239552660a385410a925264a378613109615e4a4e86e3295b18bc05c8f94a59b1214966549d8e324be43e254998a361194034806b0cd619c4a41c7c30f8e3e1c05f8719055a18bc04786e2a8831c6415087c8a84b05940b792b9a57201b29abc39f072e4d5c02153ef8a92229a9f5c85f192b325487c53dd943a3e9271bc62f10b2046438c8042909719ac95386708a9322740a38e370a821524a4c83450f12206c6c792bd21221834425915127ba1b54269866310ae1f1c7e382cb059a0dc450e53dd868a3cca50ec01921464a2c49d911b138219bc4ac484b9036287479986d50cc63f1c4254e37913a38da7a7cf4f06fe11bc5d78b49155e2d8a9a7c66d28de1aac05d92b9a122021271bd2b9028e1e2440d8e3710ae0c747b787c508ca086c30980bd138628344d889af13ba280c1d7934e9c6f0d140a38f330daa)) (q (ReplayFast.packedGroup 6 0x2dc26bccd79110555ae95e8616a8db0cd40b9946d18f555a65f7863b17a9559e29584f6aacb536c30a55638cea156c335556182e631ec87784170ce64af40d3859f0d5d557e20f931eaabb0a2420a555ba57a183aa18ca29286208faaacc3d726e1555e00c893aaaab0cec8ee4def903e37baaa9d3e91e2148e691c823eaaa315e440e87c2aa9f10ec43654739026236a995d32b28e5553687792bcaa6b236c4a18310aa07088c191824b11c515d62ba8088a94315d400e513780d644daa1ed20b287951cea108632a8733f44a318a231a723394a1c546d8ce6167c8f194459c92106c17d82aea87351444419271287246345888ad115160afc6025439962a2b5454782bf1815068678781a094070b5423549c39392280c4e189dd13624e261d99388a8630b5420c54218e1a1c3c02153f5980636f460453eb803a05c433953cb8f120272513d17713d102763c9809c857b2b6458c8c0316b20af45fd414798062d645fd8a2716e502760a3809d28414c3e5da843516e506860d08264a40b3e2c85b515590da50c26b6d4312a064c3c6b6514b9696093c5be4fa796e2368c5d941478f26051a612d1b3066a0b2ca1c4345a40a2e8a0a3c147068a027479947418dfa1d720a3c09d2796051a225c7cf175d101602380430c61051e2848fa708961a6c28b92bd013a19d41a284f90eee051c3a08405274250048a58173184a0d0414f8415083e553caa99463272628944f293b52aa1452e33994cf21de0d0ca274405a57a0a8c20288570e3243bc0b98c249f4f142428b844b257a1a742d38345028e4bcc7d38417082a05cc14f914a9f4f125c1a083431f4e022404294729f0f4bcc1518c6d04860b6a202d2bd0f92199ca6790ef08320d0c202802513be1aec4ed42db86324bcc16d4dd1a5e6106264dc3db1cf502763c9809c8a9b2fcc5cc921d1759068617c946c813b55342a68345089619940d08c69288a555ca5d8c9b2aaa13bc35884f90eee55643c488a3013a30246088c0317f62d645da8f87100e0e1c75a8b8a813b1ac424193a109f24fd4a9a94b1149223e469c873110be08841d08eff013a45545a2904916f1326e2298c9a8a9b22540d042bd857a2e2a0d0c44b0b4e555435781a703420694033954d288a13ac01180210cca1ac433a834509f21ddcaab86cf0da25564a00854d0f120904a5093eb1ba1528633a83e71c92105c317833b023a4e9c0a583a1294230246018bfb100e493aa50d3bf1d562894a5093aeaab3142ca225557982e55562849444aa9b5114225866309de3dbaa22c44b068a051c2d394450f1e146aa22c665257a533c87783432889533e1a0829f083951167ca8087288a50d2a5dc6cd0da20072a59cbc928d340ec5f9541d97061a245be541ba8d22fba892d1251ef62dc2892cf7b20e22d5a7d3d2f3283a01b27c3d4b10412292447c94ba88971e4c2258f8709da19aa7c0d4b91f0252da7c3c44b09da00847d38f870ce20334a0d4f879f0e44942254dd19ba252ca7c3c4f9068a112c7d384ed019a13bc64e8671004246bc7c381950a16229c9f5c6b10eee463c3c493eb07960f5ca6754b1a96222027d3c44b09da19c47d384ef10f6101c42c554396ca08bc5a552eb90f6143497554ed90be288c6728eab110a201c8ab4fa788963e9c892c6cf224951b617a82daa873478c20a541d853653b27d3c44b09da03347d38670a7df2e2c23d8bb4a5af2ebc6ba8b849f4f05ac7d388a70a0e4bca7d3c3451f4e0cd420a850700da0a6c00e86cd224b142460b4fa78a16008c12185070a1201b497f829b287130a66148eff875e0ecc5a44ebd976635d45c44c9d819a4494a69801c8e6f087442c446588221f22225c79308ca0d140a3844b0e6e3af43c787890e821ddc64e4ebd999219a464a4c9d883e327442b8e25240e27744e48045008626c44e0839f045e3b4c5014e2590ae19a475e4c9d89f232742ce92ed1c4a206c41f87c5184a0a8c224806c9c4b327433486b1080a1074151806d0892229a232c44b028e0d142328c6d86823bfa232c44b028e0d142328857082a105c151817302d63e5463644658f121e3c2a087370896051c3a083450eee13e4232883f113a3092232c6b11c4a19a423284170c260d0ca568f709c4b481c06687c325ae27744e489db100a550a6eec1a3018910161a1833b080a27744ed8fcf28da1f1264ec67108121f2264ac3411bb920fe36a834302e645f4a3247378e6e1d0422581471f460a8c33681710cd615e43c4834509f21ddc64a84151a5e125c41f82da992b31ec64e844705aa309438c8fbd1f4e006a612c9dd139227044e189b128c608bc64a49cf93ca43e239bc14708963e8c1518c7b068a1cdc20a8341008e2774021863318491cde2258147193a16d2225c9cf028e5534832867102d61e249f787370e821ddc43d86b109f2107c229844b00da144ca1693f516e630245ac8bfb1c4a300a9fad463144a27949d0953b2a6a49c4398822f271f2d544038b56939f4fbc39b8741028e5534832867102d603343c489cf06820d143bb941d082a3c3c514829f043a4fd49c7806ca83b4e849d586b109f2107ca0e95352aa63024a9b8c0ea83b4194338840927424eac0b580cd0682111c03685130d62007c42c8219182e1b3400d8317060a20144408a471a0e50744408a491a724efc75583a12169) (ReplayFast.packedGroup 6 0x33948c68a2b191636f451289e519ba341c4038ce30496093c1268eab068e0fa425d93b7140b06fc2de88dd049e093401e807d11be25e44ca848f0c3e28144c443e98d62192c1f4860916390fa60df85bd11ba341c01e8d8911be24dc4ca861f13120fa402cc00d00b20a4c839461f8b7a187ca51c4e30a494ede5788b1d06660f2c72a4a05865e0fbc72284e1193d0fa61f383e91b8652da006c99b126e0032198c78f16a6201c0fe93a10eee4fdc19883c507660f245d78b85166e0ccc500d3b9185a1d6e8e185a901390cc642f8eab1456322c9db939283fb1e3c9d0877703fa21941988b1515aa2a3c5fc8c0116e22d5c53c822f077e1f3442f93cb144a25446508bc50bba228c5d945dd845e0efc42f8a2513ca1cc427e8a790b2a28ac645893114c228bc4608a2319ca25443ad88110bba11fc50245dd877e236c50087df00aa4b2c19285dc940b36dc3ef8a01140a236c46b91151ff310cc261475b845e0efc42f8a2513ca1cc427e8a2b191624c453083bf10be28ac6458e6d0eb21d6c5118ce5144a3aac44185bd037e362472290c305c10cc63c781fd27421ddc1988b5516de2fdc53c822f077e1f343e9885f279628944a88ca11786228c5b78b55077e2fdc1178ff899431a6c30b887b018e32827fccbb110be288c6728a2512a227945458ad1162254ac40694a3110a11fc7fc80d508660d7aa51c80d101e192ca528637294554ae5d8885f144633947558883037e11f49d1864b0c36528c35e8beca9472b445889528866307f445181fd0f1e1ddc1988f818d3636ee4218dada796183a198d4631456322c6e98a2319ca463417688072a7636f42de803d1262289446e895113ca3f449d0864b1f0233746d68aed16862d8c5b28d891d5a39b423a8dbb126e266c8618989001b0cc400685670f4e1ebc3e982e69b5b0bb40df85bd007a398c6d68ae916922d2c46d807d08f636ec467892701aa005412a4dad9cc60bb42de90411c9a29e41178dac9f03518c5158c8b1b7a1474403953b0d6218aca9541fd8f1e1ddc0fe84bb1f022b7458e8c0517fa302c5ad944316ea0efc42f8eab19c628ac511824d049e322c672955d1b793e060fe84bb0f1e4e843bb94a31f022fe46008b712abe2d5aad1c98f0a01557e11783bf10be28ac645893114c228946838a790fb21f6c5478b1509762fbc793828791ae234c4a588c906220a1c3238028a76f3aac77b87589f034e849db8f8106ea17e49d0864b100e557c3e795a313de291ca5e8dbd110218745a68a7916cd568e4f28d0711ba4e444458cdd1872370c654859305820644633898b131e266402d807322a552f640394bcaac71f3c4f28d071cc64e444458c391b86164c0c8834f1e2a1a52aafc807161a2b345a98b6d077e217c7558a2b1446322c6728dbd26f255768c685bd037e39344bb54a3a9464f3aa94c6410d95411e4089046a9474e84a5193b796aa2dbc9db8bf69d3327bc5128a471ba6217c8c6824707423a62a51cf812742305c40394a3297b27bc5238dbd11023bde28e8ef6a947201c4f28d0711ba08249fb888b1b861f3ca25841f0f520cec248955c9f034efc51289e51f022d545b78bf7287308bc4454f81a77e28ac6458a251f9e4e844038eab0d6218245a98e1b170907f63c793a10eee192ca1c9463144a28ac4f288dd191607f458e8c0517fa302ca5b8bb716b654a4a218b751ba636f4a5583e708fa398c53c85bd1b5b362439887d1126e266c26d82e70ace327a0fec7770f1e518c51289511a0e27947e893a103fa36b45fc8bb316e22d5c7d39391086a08bc33a84f90f460d7a6d6c7770f1e518c5158c8b144a341c45c88071b7a54ec28e86b10c561ac49c9860991ba341c61c9563195107f63bb878f28c6288c6728a2512a2341c4f28fd10c1222e440381fd1d0619bc5d78b4912b22d8a0fec78f0eee518c5128d071fa227944a886091172192c0fe94391b5a341c4f2831d067640947628f810bfa2e4a6d6c7770f1e3f44a318a2513ca341c4a886091456322c45c8dd3048e201ca9d864b03fa2374a1c846d27420e5c1cf83e5022a52f49c98dc30f9e557a304d3a117f22ecc5b88b57178a3e9c9c88435045e18241af48b996de2ec46d68bf683fb518c5118ce51456322c51288dd1a0e2794a1c93a127da528c7c5954922ae30ac9c88e0d111621fc3e78dd31b7a30e46e184db0b260b040fe8ca90f5216f445c8292ab430464acfc52b008d56769948398a61701ac985559b878a0f1c5925599974e565e3208bacab2b2e744038b9eab27039430b5591ab2208f46349074ab230b543f5870b047643d42b9928cab1f2e4c7418ba6ab1b1a6c307558b9dfe217aac4c9fd1495561e339819b0fd956160868042ab07305c6168ad6a93f527c5a555818c6e1b2a4f3c67513cd55fe3858eb4aad703b4ab5557d98ba2772abdc3bf07922c9a0f2c1e5127d55e65b78e4d173955de9799336aaeb4bcc33887b90af6374420d8e0308da0d044e1533786764cda9f7d3ef182155ce95e866c927712a425284a7003224eaa32c24f07054e262bf9206989305ac2354afba8ca31ea49dc46d094e12a449d45758aea312249dd1cb15f624ec8519389223555c620b86651e6553b625184a10035528e7e894ed2a92528aab7c341083a0c140b8801a9c070d0c701556da48e08f463454a3a946))) (q (q (ReplayFast.packedGroup 6 0x41cc51289e519ba341c6dc886d0c82107c20b8b99085e3fda85aca2319ca221423686f5144a27946c48777287a2f6436686d11f4a42d45ba93d71b2a4bcc15487cd1a5d42d6368846d122653041e58333216a406c02688490aa10b863bb878f066252dcacb885f14463394442846d0dea28944f28d891d56201402c952d00d201ac3f385730bc64e0c2d688570e321c5c33a867304820b844f0956101764f5ca2494c085c31bd442f8a251456322c8398eab102218dc68382e110da190420f8b6b13be54ce05d8370aa5b1ddc19894b72b2e217c75588110c6e0164a01943d94463394442846d0dea28ac6459073144a279466e8d070f3636e4170864116d6244c5cc8ff71f431a4c7d04913a3860cd44898c469f032bf431b8b0092e3105c489c41502d646fa2e1cc5d14250cc602c8f81066253e4a4f87771226170c42f4913878a0ecc1e488a30eb5170e3bb8971227a1ac42e1846d08ea11ec5c98b7d06760ed474c45c3977e1aec5dd86f50d62191c48985c292e350f44b8513f8c8244fa852c641214a2daa4b8c7e50c8244fc3bb86411456322c37a9073144a279466e88650f2a17745b58641214a288c6728d2712e14296236847517320cd492383b518d125c63bb86411456322c12686f520e6288c6288ce50c96220c4b888051706305c358864b0c361b2c0d5950486630cc4a7c42e3a14a220c17182ed04fd54ae21f88ae86630cc4a4f55298fb610dc43543318d621ddc198885f182e0ecc1e489090c82170a198cf8106620ecc1e495290b871ac45df8b7d165e1aec2e155298d62190460c8909970640c459a475b8d622eb45bd8b2d0d762422198d4b72812529451289e51b721ddc5158c8b049a1bd483989310d620cc45df86bb0d7a1afc5dd88db118a250c188864700522cbc142903122950cc63bb8a2b1916093437a90731446314467286b10c9619045d6875b1a4e0cc431b958117062f3c17081ab16d618ac85ac3cb066614bc29593291b2242d2a82c62b0c5a14bc2958119293a1012a5bc4bb114d529657e943d8c822c229dbc6bd0d7e30ec457868f087221b2126c24d1026489290dc46d296e0cd48f1841518da105c15182410d560dc290bc5970e5946fe151806ca31728bc4608a251a0e10e490d886c8f37341c4f287d90f364b02839c03f007a1d72170c6f5144a279421f8db919ba28ac6458d07045e07f439888af119e234c27e89930c06414417088b08eb71bd45118ce51456322c706887f037e48943ac803d0eb5403e57683bf20813e063c793f69d3331a47d14e2d8ae616b2711c30d1c591d6e2de958083fb10f490b40598f1e4e840fe805917f24f3c7118b570eee54cc42f83a107660f245c48b3b066630b43ad91029c4728944f28d89185a2cec3238bee9b131ddc27c8e23013930ae45785df0d1e07a43784a058596492a500d219231525c61e283309227288c6288a2b1916093c3ae83830a3a03dc3184603801e092c292875c887f13fc3ec872c8663093c3ae83830c4a06f4a94405983fa1e3c3bb805916aa2fdc1988603087e301448988a3110a2ec45248d3913e1180e3bb8a25148e27c442f888517620e841d983c908da2e1c59c833320362804a96443f95162b44588834713ca341c4458e731872370c11684f90b26064421f8a491a72217c30183c9178630b459c443f916e25c44678881110a203452d8ff708fe10fa198cbf70eee192c2938a25066230147c094f89227228c236915729e20ccc22891f11a4205cc0b58d43248e31a434d82cb2879149e358885f07660f245c38b3920624e8a198ca8b15a22c444f28d0711ba222c7398c391b860b042c9819100b6233c4d0826f1952529452d426f8b72454a02cc1fd0f1e4e843bb864b100e0cc402c8a6315d209bc4408eab1c4e29241238e131a7236f42218b5b11462d2477f83c7168a2c941bd89128887220452388dd1a0e292447c924f111639cc6e18ca90b260b040c885b7201e454a137cae915521ac413788a31692110c77f83c7168a2c9429390311227541434d91fa8a4f28ac6458dd3048e0dec5a686bb16a1110e403885f19c628945158a23191633946de918d1af616f423e81bf00fa237c493899504aa187c101898884df1ac44038b5b0c1227bc6de851d0c3a18ac5a64059900e4e8402c83c507660f2422188a316f62cb429388811c4e2924123826f11f20dec3988ba909f218dc6168ba68a4f1ac48188ba90d762eb2221c3b307424e84293844315e22c7419983e91d31149e1e488071102389c524826f11f2222c3988b3f09f230b4a04444387660f1440393a10c96244c4f78a471b7a463422189e318ee27dc293491387661ac41e4864b13ca341c66e8913171a2cfc81893a4922739cc6dc8c391b86164c372860303221a52293c5bd0c3a149c1748c9f2102138429285671336264a293c5bd007e06fc03e88df12f22654247861f0a4a244c27083ef0f5d110e35883c91ba636f4137861d11162f642938c2a87d327946838e5480b3201c1a3864b10be338c7558a251456288c517824f13ca24c46458ce5118233746de83e910ca228c02c8051009e025c029809915e22be485684c906663a0c110841f08860dac4b983cd1612191c8df4059a31a06fc2de88dd0496093c126803d100e362446f8a05126e2654741861f00b226221f4c85f1446) (ReplayFast.packedGroup 6 0x1f946d640139086004a640c16b08924cdcaba4c2ba57a149e07686128027149c3c7805901461ddc9e5801316aa30ac1048b6f173a0efc42f8a2319ca0ffc4534c2b97da4f2c61682878c8e2ce2009c7770f1e016405189c50a4e4f2c143801316a230ac1048b4725e60ffc5248d39277e124419d897087ff220440283fe985730b4489c6471649004e3bb878f00b2028c4e2852727960a1c00982091226217c9df83bf2af62b4c6ec8b60922708244e28287097628945158a2312a224c4672900f11022214402846d12260ffca258b6127ae0efc5158c8b049a1bd48398a2513ca33744988d070f3636e46158f27024e235c81c88d287ff27141ff860e92272dac5cc822f077e4bcc4b883ff063a320430b40138eee4f2c1438c2d0026217cac183a11f661854551833327b63db47ca40138dea1ddc5128a2b13ca322c66e9073278a288c672888508da244c6968a2513ca1e6c6dc80132b4a30ae8c39596802711b44898b0917323de47fb8b8302fa0f2c009806d15460b2c11b8c5d13bd0a1e1438a6315522ba45ad8b511692191c5928c2d28c63f44a9d8b43144a34e44088813057e341c3cd847f2a523c9c49f42878dea17e4824820928c63f44a9d8a251456288c5168a2f1022204c4f28d071262322c67289d911823374807907318562eb45b18bb7045e3c9c52a90d5050d40e64a588c9005240e2615c88508da25444f286f50f2a35d423f8c3b11b623ac4d189a718562fcc5d18b7529562e3453c90f9227a0cec2ca832512e21f7c20f8055061a467451880d89857254468389e50f3636e44578c2b08722dac436822f031e0d7a824cc2d209227c49e1cbad2437191c59650498dea28945158a2313ca341c6458ce519ba41cc696888508da486c3ad879b1b7241245d68af9287a2e42824d04923bb565c5cc5047985a4f0a3adc33523c625c2293c0590146271435885270fd24af4ab986ab0c25149e3bb878f00b2028c4e2875b16aa149c5118c5119ca28ac4988a251a0e2fb435f86bd180a2a2c5688b112796229c8238b9d04123ffc6168aa70c1e2ce4036867507920ac443487d91c3a3fdc171888304420bbc0098fc9170d411e9e591dd138b1f9c2b985e30a261a642d6475b90864f2c3c7805901461ac43bb875b16b62d4435d8b4d208e4f6442f8647164a271481893bea7b32d6c5a890470d7e1af45748aa914c628945158a231a0e1e6c6458ce51c1a30ec03e88df12f226549ec8b471ffe22bc55382b100d94f6667284bb0dea0f9ca1b8805244a220c3ac848f0c3e0ddc48a504795d22aa45318b49208e191ca318c2d1649411e5128a2b1446341c3cd8c8b19ca54a470693b68eb74f2c3c780a30d621ddc8238a491a7227c442f83b3077e0f243ad89c5277e55ec8188ad2a08f4f2c3c7805901461ac43bb904713e2217c1d983bf07921d6c9ec9261138b0e846168aa32b0618547d993db0c5614ac4e253d9a796477641e9436a08f4f2c37a878f00b2028c35887770c9628945158a2313ca341c6458cdd20e6093445384bb23ba411c43f8e6d0eb2386c28e94031b721e6c9ec8b090d7618ac58053d98b7a06fc03e88df12f22654247861f287a2454365832f0a41411e37a8a2b191641cc51289e519ba24c4683888327b208249eb900f16c22e646dc8f270d7e411a9ecc883100a28ac645824d0dea41cc51289e519ba288c62886b1185a4f6433a92bd05624244acf94c32b4f2c24ad2c64715c9567e9d2861528060394acf54c39106201469389671a0e1e6c43695a5166a0f24a6155a58d7e30ec4578fff2b2f191c59554c38d622e6421788af187606ac36481b9179e5414a6151dd8d624bcca1b88051106386c2368971067639a48ee5437a5e61ac42ee83ff1f460c641519091286d0ffe97992bd06623e1c18c83feab03025c04c84c6a7b319b46ff95930c2e50949ec54038d6218ac9d245dda3c60cd43078331a57a0a8ca0187c6814753e4198878f00b2028c2ee93f6aabf4bb4373555d84122e6a2eec5dd293d44fe00c90a28bbb1f949e587770bb944f637a8a79078a27c451289e512a20d5c6f490f90866165482245dda14a177489f913ca807199c20d513f93e241245118b9319ca22146ba846d28062df22eed13f0dea27c45128a2b144627946458ce519ba41cca5285dca14b1f942b985e30d3e16b22eec8850dea1f9443287950bba4292a96c5732893178c2d65403867611564b883b508a90b8687a887a81471e3c9fb949f294a52dc198805905c22f245d380a307420ecc1df83c916fa2d945978333182e406ca019030a30f289451189e51a0e1e6c6728db91ffe34b47fb888481472efc53b8abd0dea1ddc42f8eab144a288c402881113ca341c3cd8ce51b1236e4442846d287a2e4c051806900d61f9c2b985e3270616b466488570e2e19d4509886d02e6461a051cabd14ee2efc755881110be2894683879b13ca36e45118ce5110a50f45c9846d100a4bcc4898b651b2a3c9c3e690471a5e123460b864705522df40518b2ea87b3ffc7fb42e1a96e0b841d083b3077e0f243208c17175a2dac5c18b3512120ccc80d94038d9a4ca285ac9a70bbd0b86a5b86f5066201643bb885f1d562894402881113ca362431b959705c242d4034806b0b0e1f9c2b985e3270616b442b86750cca500c5118ce5110a11b437a8a2b1916)) (q (ReplayFast.packedGroup 6 0x1aec5ac8b1915b21ddc5da8027174204ac3008b8a82571bd41278ebf070e0c9c4ae89611026262464588df0bd235644ca8524804f3a6422982a31c06277463683412122322420d817122fd00369e580130f1e2fec60187770c96303c0a38027001a30243bb939b0c1e19d461c8d072979009e6018c09100e2c645498443110238549fa400d978e1e3c5fd8c0f18121f3c5ac8c030eee00345da812b1742009c5b994231b29009e3588a9315b22c646018c09004e2e2c40383cb066618244f78a471ba643648c6412b8d622a4c56c8b1918062d646048bc7004e201c37a83e70c1230246018b1915b227bc52393f526f246342de812a804f1f3c37a8ead13de279468380331ce610fc61c84fd0d26009a006c78f17f6303c60487cf1806201c92b8ba1001a0a566ca8c37188500363c78bfb181e1ac43bb864b07ce003414a8bd6825f391c5f8400d98062fec6048807070e303c02c86f516322b6454986c70d921794006847d187624dc09782931cda081c81289ee825f1f3c3d48ca513f610e447c952a801b300c604880717f61bd458c8ad9025e463427f8a49148e384c48b88dd1ba64de4736800d18750a566018c09100e182431589ef0a3a4fd20a3c013052a4f54453878f00260a545ac8bfb16e608bc28f8331138a17e460793cb18061bd458c8a930eee4bcc5f883ff1492291c47c8d07028e36e47938a5500b6263c28084df122e0c7418f897109222e2a783ca0113ba1c5c9a24c8989461284aab8579103a32243e34331938a2dcc60793cb16b21ac4104939b17423ce43008b8b074a0cc4979918718da3c1a198cb73261e0cc2300c62d02364dcca82451f80260a543c793cb1806180428f820917424f648aa8c171e0f36b44ee8c5982e60d0cab08d13083a1b44154801894031c641a08fbc8a3f1e3c0098bc716b22fec5b9822f181e300c37a8777176a4c3c6d08d0500b20cc45d0833b0a3e36b44f98bf10e321f7489e89dd26ae05cc78382648a3f2f1c60786f516322b645498bd70bca280437a8c59149234b428f4c5992a6473c86d891706be13f41928c588c032f1c60793cb17f61bd45ac87770d622fc4104939b0fba028c35e86bf174236b479c8601230e180c4ee9155999231b42b992f28c070d0cab0460196e608bc58c8ad915262ed49878da10a3e180c47c89530c020d7a500c691087e30dc8aa460380b208bc37a851f12a6384c8e7891706be093427e832501aa538a28fca3b057e11f45004331976a2c6456c8a9317164fbc5758953057d0a560098c0f0f1e4f2c5fd8c0316b20a546168b3d17e20cc45d0851f20162ed456b89c5238636b43078615257a039418c900f13b9147e358939b1b5a18540728f7308090cc64e2833523c61d6c236851f110a293c4608603176a461c2bc881d066251e2301cbf1185a2cf47e9830715ae36b43078615257a0394151940513b9147e4e2875b0bba4efc402881d103e2ed41c3955709462e2a14ac013181e1e3c9e58bfb18062d643bb8bc7114e2fc49ed8ba1052a50dc60b80a30dea1f74344834716322b64549861b1b5a1b443669557103e52744ee80a52986292452389b51c26341c7ff805b116e234c467899711de180c4088e6d0a3d180e37a86031162414427e864301ae182aa61c8851ef211b45c583cb1b2150de5f894370c6a2f5aa1bcbf101461bd43ee861b1e72530ca1b88111a5a29247098e1b244a2e2c123833307960e5aa1bcbf101461bd43ee8b19152655745248a471a0e3ffc02d88cf132e50daaaecbf11ef254ee7238b8aa987186c5f88b19152611b44428a49148e384c6838fff00b6233c4cb94371022386c9948b8aa86f384c5f88ad91526180c82889171c8e351a14ac01318061e3c5fd8b59181e2f1c37a88a717e2028c9ed8ba10eee1f7458c8ad915261ac49cd86bb0d7a1afca1b829500d215cc33990df0c5950de35e8b1915b22a4c236887f287a121451d8b8b1c260ccc1e592252807091c1cb42958dea0a544098ed504990a5661d88df132a0a52051cdb90fb6028a14ac9370f2a22bc0be8fff085e1abc51d8a350cda384c4b2814d0c060a541fc53db866a11149ec875b188e10542b98aa102e20aa438b955100394f665f88bc7230e15e440e8635199251e43e38bd7226e4b6c68953bf8d624e6c6d68f39230e1d6c62385731541461e24984952aad3ce640e85e10a5e3ce289ec68916322b64549846d110a29245238a4d1c26341c4ec824d2432016c45789ad1f0e16bc4088387171640e625184a12aad3e1e61d85df03c61bc2640ce0313b92a86664817313b91f763ec843f014730dc91640599b7230dca9440138f1e1ddc02c80a3138a004c5a987dd0f9a1f943f48f2f17fa4af46158b6d077e217c5128d071886256c5d78c8117351f76009878f00b2028c4e287dd0d360b84aaf955c8fbb4f2c3c7801316a62fdc5668b0d014617e402c87950eee2ff45f5903916da08241df8b9b10be28945118a2f1a0e254467288c11e4e3e1c75583ff1a5a22144098baf08fe30ec62184351b4623ac4d1868d0fba08ac1868de906be28c45504f878f1e1ddc0098b5320722db41df885f1446339402c80a304122e6c9e589c50d62229ca1b8805110611b47c39049a57a3e8a81cc0130f1e028c9e58c2d1ea5403e15094049b5b1c5c2bd95668027016405180130d36) (ReplayFast.packedGroup 6 0x9e421800d113a009a086d24b17b1009e0868067001a206c2e187c5004e3414034812b26b64ef664486d5284a19b29add4df0a3d492ea6e8ba92353345c5ca45c3804e04340338d050e323bbc2e1800c821b0434777451fa7ca19b2086c02702564f2c006881b0eee54b403690910a3e2f045e18ba717262d2c37a89f11456288c6458c511d7e2df419983cd23da04346408a128a3f003440d93cb025654b40369091024e009c44a87771212289468391a92aa21f143e19483059a0b2c2bd851f235727841ff89ae8a3f147c00c86d50cd926be4d78d17141946a600687170b87567c60b40278256003440d83350b8601a4033816b0eb6009c8be84a928f20aac57d857b2355391e9e58e4700d9170e09593cb001a206ca96806d23c6424415195610b86003440d909105461134ab08c5d235104ae0068895113a04aa156cbcf17b22e548908ba88363043c021412ba26e003440d82ad02563e3c0d281a72b5255443e287c32496198c1b983e31e664f7c943412ba26e00340d88f8f00d2066c0d3812b1aae0f8a7c7c849009a44dc9e5800d1036549c35787190e2e15cc3e392db1e663bcc7c78550855b00349ad82ac9ebf2eb468b8b98855b44dc682881b055a06940d38f5f079a56a43e2924b277a0dc2ad4c8570e32090490542ada26e341440d95270d5e119c42b87190ae609043e38371055a0374043490990be190460b8eff0d9e24229add13703620cd49e5800d2416549c38c871726b54b6e44792db0ce5567e367958d880a043c316535b866a560c7ca80dd02e64d6aabecddf2319559e309860f22c64dd2777ceef0c8a559aabac6470c8a2efaab3c641166955861518e02aabf0be410a826aaabb05cc044555b9c26374aaa2c57325d954ce199903106f6406c36686d1010154ae51990489e2b341c435834f1e29541695192bca86f2fb431d8bd2a85b0a1c5f65423985a4dbc28491c4a6df30b48fd936f27714eae1d48db0a27b0aac10f419f833a067c1b64d899dea471224bcb2b165a345c59f400d801a228ca82409d815a0362006c00d1822125c5d28d8917ea082404e942c892f1e3c0068b5d092e2ffc60386f518221ddc6c495452a562ddc9d583bf14f2271442f87cd25e628ac9e58c8b227a445c36686d1284536263c7800d16ba304c5ff8c070dea30445dc9437190e0f1451d8a2513ca25446c48bf50906191c5a08c2d16ee10d4117835f018e51ce6d193fd8cea184224bd505114600345fa9545092e2e94a828c110412027604e91fb27f902760068209257a2fd46088647168230b407583d7254602729b6d05126da22a2a20c51d1ab1125e00695050f1e2ffc60386f52a66125c9d58c7b28e637fc97989db28571f9c22a4497aa660034a82878f17fe301c37a942b17964af434c93ab088e1fa4151814705b6510424b841aa8570034a155533801a541460895452a5754949ff41b18482084c10781b0aa0b00343c78bff2a5654cc5d2841f182254145bb895916b9541600688a72a56541487a87fb2796183caa2c00d285954ce006942d114e54ac22992ed0ff64f2caad552b914e54ac421887aaa570034a82cc110d36120aa71c29f046e4bfaa20c66702e651044ed54c383fe48a2a39cc7b1bfe276c155834118da106c0e6816b287b3cbc64454378f1e00345ff8c111a72321aa11cc89265e276c1548e02a80b0d0420d4ceb8e6233ac57553f5863e1bd411783a51d5a4f6e82b89eea7b30bec20b53bf864224529b9c9f51d620e0a9a2c95d06f9404600e9010a6433cbc40f8fc6a0af27944a89057131149d67029544a26b11d489a526788420eec260518797320c845b5515596121b2a0c5c18b246d3c1e5008f0713ba1fa4797857b257a43c289ec57b190205ac34e86709c8f15cc72350d9845253a2852ce9928793ef67318c3721a93e1e34687d910d13ce635e86bf1ffe50f4467947311052a8655086729d331f6c216886a9c8f21242d64df7811215fa644c7192aa2322400d4d0580461c5c9904ca5941a2bcc644c81f2939320638b857b09ee37dc7ce4c69973239945b546c98e2e15ec51946c7973a345c5d8451f867254ca22ac5731991110e0d2806c87ff284c34489de86630d0cab09267003106c601385730f91051e38b857b2aa237bc9f5412b80da478c0d28372804f0cd493a806c801b210c006401383621bc2006c00d279656340098c03004e30244038b590eee04ac7138881049e29245c58e1327ea14745e38bf1182e190c6188b3c825f26a47c3412b801a228c358878f00262f1c60180271812201c5fd8b59176a0e1c0978b8a804f00349e5801316b21e3c5fd8c03214a009c095869b114621ec1708bb50c2e2dcc0d18d0500da114c5d0412b801a228c0098bc70f1e300c0068027279642945ac8bfb176a04ac5d08d0507122dcc52490f505c2385c5f88c69107a3afc8488b8b028e0af63218b3c828f0ccc1e6836d06d60374165957c82571e3c009800d2796429443283e702562dcc15e8147067611540ea84a12aae15e440e92bf28f20a8c63442bd802600343c793cb214a04ac5b983e710ca051c19d8c8908a9051e5ac8da117f608bc5da8bc718062e2c9f782bd049e0c7c8dc895d12a2181c1ad412ba1ea0b84634883d0546424462e8c80804f4f2cac68bfb178e228c358939b279636b45f886bf0d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc0d78c7b0cda19ac2ba816b080615ac03694e316e64c3c5ac8c1f143106be3e78b8b0dea2c6456c8a930cea1a6461c91ad147629042f788f912a6385c4608c91035e222c1d0822123c906be5da8b8b16322a4c5b9930f183e395c8dc84c306b2029c0d78c3e828f15e40a38aa088c7003444a800d113a005c601800d08c620f44d789c99de6305a4d7cc0f178e2e845da842517e21a244368a3b1c2e223c5ac8ebf2a75184675f8b8a88c7118c3bb8017181e2fec5d08bb5084a370c51d89532a6e13e4006883d0c223bcc5ac8a5d2b062dca308c4630eee005c6078bfb17422ed42128dc31476290446089532a6e13e45f8846d16b229745b98c2d167a0f0c89045dd884a341c4b38e3907ea1f3489c4463801a005c6048c0317f61bd43bb884327962aec4f789af0daa392c64489c508c6170c2ee8c81294e021c331959288c7210c36a8c892796206c2318243143a147c30849af801a005c6048e7d002e2ed46048843001a2aec4ae93cb1092206c5d08c0313924af4a2d909113ba2d644d78ebf171612b425595569393147c71689c895772e846078bb51a0e345c33a8dba802f003444e801695470efc55749098202148245cc2d7236502de2528f32802f02dc0068aa30d9e005c334cc17066a003444788432796183c0d0c6652a99005e0068aa30d9e305c0068aa3111e1b3c44a88432796212405b801727421ddc32585f9121228945158a2313ca341c6458c511fa255a40d08abb2ad23f446b68d0713ca4e8445c888b19ba2b4cab1822f15d106863678c1d0d9e45c419d86d50da6370c4458c39083e088433a8417163e19a40b585ad00da068414d90929547003441e80b715be2a8c634cc1719063bcc31684a71e6e42fa551c83d260e210c9e58c2d07c62a8c6349582994b185c548836f046e4af2634d307190604743164adf801a005c05b8895107a1ddc9838d1128c6288c6288a2b191628947e883e72742329456f8abb97ee2d4c5e88b6d170a0c7c55d4adf95be518c5118c511456322c5128fd11ada19d4335855b28c6289446e8d0713ca4e849c888b91b861f3c445860918d200bc2c981910f5a0b044058aed29852b7ea318a2318a228ac6458a251a0e3f4456f8d07187235b66028b7517b22e345ad831f157d34466058b71196b2ecc21a9540994b3bcc79b893a86f31d741bc8914993b506c6054c699cc622e47398dc30f9e32a44458cdd0b2610f421a87ad101608a457c922895bf2ff45d78da316d919bea0b801d1bcd02de00680b70d9e305c00680b70d9e225442193cb12122894683866f22e124263bb8adf185a518a337c01710864f2c85e8ec4816f005c0068895016e19bc5128d0728123b14a79938d28361f3c71c8ba725362eb205bcdbb002e003444a8675016e19bc5128d071d8a5022337c77710be3bbcaba8c17121240c477f8b7c816f005c00688950cea19bc05b8a251a0e3b145f988432796411a05cc0b9023d02de42193cb0eee217cac18c2d292a185431680b70a5e14ac79993df29b519be006889510864f2c00b866f144a341c634860f28123b14a79938d021a1f3c5b88bef1b9e2f12634c9511a0e19d4615cec527f22ff2337c77728c5005e42180168257129c5008086821b19bc4354017801a227400b402780324a2c88d90a3138210ac4ac4017801a2254013801708c604349e5881b02561b4c36a8c890486287428f93dd0c2327140438c2b00da038c3084c2b853a4bfa50ec6d50da64af433184d3294e1c5c9ee412b821a271400b93cb001a206c0958dff139319b4a1294190c2d04ae0068f33021a4af40068895004e005c231881b2122090c97f829d0cea1ddca318a2318a228946838fd108da516c09589af003212b40e891510c5a31a44d8c63b196926be9e585790ce602ec30a4017801a225400b49718c764c6a00bc10d004e00343bb94631fa226bc51292bd1f46254441f851f18961b546528c89139227044d889e1086a005a28fc7170af6327222ac1731cc2380a086c00d113a003444a8777001a009c22a810d28c628946838a1d279654b40368d051036147c9de91aa8a3f05a428f410d801a206c08687191cf21f12086c777001a009c22a867528c628946838951143a34145118c511fa2206c095897103360694615911f1e663bcc36a8663021a00647b787c705f2215c062935701ee454472986371e9e2e4a615c6751a0a518c5128d070256206c94387c510ae03140e8949b0956542c8a849718cea009c3bb9463144a341c50e84551a0a00347c7959f1ad911560068895004e1ddca318a251a0e287422a8e4702d625c200bc017148925c600693e5185511567a3800d103625c4034857308aa549c3e3885725b655c24b8c00d00da05ac615888f0cc625c442b8f6e985700347998d11127528760068895001a44dc4d784631036424412192ff053a30ac36986d51f4a007450e4c2b9bfe3ccc8d592771e8526be006881b21220a8c62e87c50f8e15e4300846d094e12942548019138518067128f32804f210c01345c380ce55aa013c027001a27142ee889d0b851776615806c8b87003401393cb185a18045128d07138a206c2ee85c30c1d18063bb93f115be1b3c30045c38cea003440d9091279622542e1911f1e661b5426986630e2e529c00c812a8b8719d4006888f28b630bc095c9af13c1) (ReplayFast.packedGroup 6 0x39929adc09701321322860c7eb21814a56405825327a5411e35d8f028c031f8c3004f8b815253a2640cf391759316e31a92128d9718b4ad0862a8183227c060454da52a2fb2060c8a526b6316c1e793730a9a414c44c80c10d962e8c5db8c13298a3864a2646cba0a615349b9935b0182226431680f718b60f6c1e783a11f161b2a060cc8101811b2e365935a9f17326c7c58b91174a2e7c5bc8b4708f6093c7eb918c9f17396c7c5904717de505c70c94b4a08f1a2453a93f89f173e2c5bd94511c3244a253acd1714ea449a64dcc9b177d396e5dc8bf5168242dc5c78b5d208e448262dd3730c5614ac2a690531132030462d93d6818318b438587e310b21d1c06082110809316e9ad93731cb618b407b8c5b2062522c930804b1726516c5cc4c5ba8a6498410494f31722316c5bc545b8d12190c9fc8b2aa89b3014a0dcb8d1d7e2d6aa0bcbed28272e0c75f8b50a7f32cb459d88072a1d4fd61ec88629b9b17c46e651e1847647829eec807204a51da9ded1a1075a2c9a9d7d4d3161e1f229b9d05326e635c473d5373aa364d8644c8208a69b0f3c7a652ff9e9a0f5473d52df99ba224296dcb2d08de2ca265ec77b1979372e19383ad1b9546861d183a7165944e652088c121b93fae5d394d925fe2df22a6c8990a9937e61938b7b22422ca26a0cbc119522f12365ce5b1bf1005e1d083cf07b63fac00b454d8a9a22949ad86cb1cb635045f98b99175a10941048bf5175a0f3c5c18b511d7e257489c866c9cb70e846028c072a2e53c436382751a0e40c41ed8e5321762e1a6a0c6cb26b622946a08bfd176e4f5c37a8ba3079e2e345ad877b1d7e093c4b08c8b1cb61d726a0c6cb26b622942a692db1a82514c344950b1482230451d8e17074218b407b91a116c62d848939129156535066a08bcaa5b70f3c1ed866d21532c2c3164feb8d123fac5dc8b8f2a3a2d727f5c6891e72345c51d8a411c2e23048938b291d7e2c9279cc6431659326e00b8b928d974d6c1d088a50a9a37e43658bf315062b245848beb177e2e645fa8bad179e1bd423a85e519362dac8c38e09922e0afa64dc3cf07b62e0c7048b348d971b2c5d18bc917fa304c5ec93a5176e1bd42f283891492291c48b8feb064e2dd41e78b8c8d97326c365868904124b7a083c107057d3826193898912ba38226a0cb9314ee2bf455e8bc1174e2d9419084750cda05346a0934d12ce25343ec87db148e290479c83889bf3545c96d46cb8d962e4c5dd8ba716ca0c8421284751aaa291c4b390a88d972e945e58bb917fe42e45bb83210d12368c37a910c81e302ec0cb80f08a9b229433a90530c964d846fc8bf315922c245f58bbf17322fd45d6854d1ebe1bd421284752a1e170451d8a35102625943659187064e334c5c146cb87ee245c0dc85e50d954d8682995790cea218c1d083db04e937e69b088a50cea414c316862b10c603dc28e8df9174a2e6c5c8937323422d829b9c3a1079e2d1c5bc877b08f6093c9b98d589bf308249b0905310c618ac89b88a5254a476c6c4852b1b1e148c2d286af034a482c6fc91a6a7231dec44552dfaa324b7a9b0ce7b114a19d496f951926b60f6c104535ba0a6218a8d0c3a1283e08245d18b912a1610d451d89530c862cac8188e5323420d5a96fd2df172509d65ce8c05180e2fb45d894f116721b1c53a9120802f2f245e594d916962cbc5d380171a7609d297fc3ad22414b7e5e48bcb17762e9c35d921ca4272fac5fa8b51175a2fbc9098b82a5b72e746028c07274648745d8529597d62efc5fa8b6b16a22fbc5c1928b8ef64fd2682c0211a0a19ca943c11923d949de31a8beaa4972ea45d392298c6a2eb290bc63517d946ae11481aca273053496f4cfd99fa2972875c22f076e3c6a868c70f0dbd428e0428089010e19ba849d4d117fd2bde19b8af6998b010c662508b85a20b4c1b8507b9a2a2fca02fc05f17e5414e3c9800ca08f34ec75f4fd79c320e0a7c7c20d00893dbe1e78f730666513442c91ed0e2e536a7a7c807066618244f78a471ba64634123846d21a13c1e7eb8b929cc32f6c4038bd49caf49c45bb4e47a75e2ffa716cbc5100e2f2a6f3c3a516e5373e33592950ce536ee19384251c7211bc8294db5a1162f5a6b6c80104721d2a688c23d0e9534162e8857e99bb0234a094cc1895622420d6c4c109860b7c0d68cc09923164c90b40bf817e36d4339859f0cd932066ff91370af637fcac38d0498d314bca4a4adf8d3a4af43f6907b05961f12519c5791465119e63282cd08cd2aee9b0862c95432e643208b92943b42fc31648498b5619aa006c78f001918463088c02907f12a430180848cd31fe4499816b2ae518063859550832b070c0ca94168b871a245e14463a9b2005a05bc59f0ce5005e5c9914b1f922df2006c00d112a003444e8017001a118c05b8e4b0b861b3c3348bb5181e2fec60487cf0eee2dcc6218a3b21d62d622e1c843055220a42538def0c021f1a201ce4b1052129c783883f035f0d0c0d040b7801a227400680b71e65051e2bc952a816f003400b8463094e12a4aab882718d2210c9e5800d1092005c23184a70952555c05b8b8b181e2fec60181471e6e2f5c0d7831d063e2dcc2e1885908061c6c4d792bd00da15ac33549af889a538a201c4f509e6524a0d7c4a70952555c421814718121f3c2d7846d016e)) (q (ReplayFast.packedGroup 6 0x545c9d18fa38f9e497a744c32b1161295e9b98129198a226452b4cc5866a1c64155946d2702207400d8171083650ac8f14a5782524dcc19a8cc514ae11547bb937302520cd46f78cc51ede295c7d192d908aa05cc25b801915f643bc20b85c900ba0c6c7444fa382e60cd4a8e445582e611547d18672a9a330145db8bfd18262d6c1c38b8c998b4dcc094946d066a3314a68817329d254760858e7aa9d305cc25b801915f6105c02e9550888705cc19a808d02160cc41b48e0312de110a198c173018a3e4c198410b81ba042c06254d1a6e604a419a8a56a8df107c728546d903e0aa49c04a579eda295c043808528dd20fe095801b27e620faa17ca0504820b547014fa38ae6478a221c173066a3e8c3018673080215cc221836c998b36fc7b6804519891fde3fb8eea9bdf37bc73d52ff866a51b40b98f9326a20d94062522980ce08f465751e5a3c601b40b593509bdf2c4c0944ddd8fee14547474ddb866a478c8f2836d047a039c0364a1b8e160f3c6df8f6d0f1a4784a1743ff8e161facab6874b27961d1a094c89907fe2eec5b38ba9179e2f4c0948bdb113e53745ec8da3086a28ec4a986431662286c730870b0f1a1f8c3a3822116062bac5bf4a1b97b253746d18a3519ca220c23d92ff16fd0ffe1ff921702524dcc50d889f29d25464402878d100e431c5f787e30c021d1c6f787c30f8a4044165817129a24e0c1a194d312de074c6ee48bd80fe007485f91cb2aaa22f250dc3ff2452376c5248a3b07fe04a4a748b6b1436546644c8bf494372c245648a8326e6286c441919108f611f45c18c3b0676227c5f98da3188648642cb88af0fae16d45f75515a1de0aba6edc3ff1bb648a2926cb03171d376e1ff924d1132376aa74c63507fd38263c682c69bb704a470b83ff0bca39ec31a8a8315922c245fa889f17e600c45818b8280630c7c1d180311c110ffe094937317862d945d38bbf113e2f2444c8bcb0d7653a451d8a491b46310c4f48ddb0cea1f345be8e2d0a3e1c2ca818dbf07fd53a644c889f179210d43c6895329d238b438587e30e8e088457589f316f953a65df88991796227c5e48ddb169645dc97f8b7ca9c738146df54c3895220fa095c12b068605cc8be483f82e2325441f525b94764e1a41fc08b0daa20fc884c57b27d504ae41982a902561c5c31cc57b0f9504a644f925b00be22649cf812914f62c0456094dd2a3a2eea094c899273e18e40944a578af220747b68cad011104a644c939f22124dcc5e18bbf174e2f0437a94e9025215e440e833b195a3db4044920702e619d47a38da3082e28d42368a56a213496c9b9889922123ddc37181cf03a6075435894c300bd53161a1896f21de40ac06250178676405c1cf54c3a73e530ca6e8bbb179e2ea46d18a3519ca190c6ba8b3116fe0ceca8a54c3a98649dc90b85e50dea538c64a863515062b245848bad1c1253145c154c397862f0437a94c3192a04a4a62c33b04ca0e7a094cba7086a2efc55e8afd14ee2df4a62831f13d211ec70481290d1e29242f785f112a63fca884d25b00be22649cf91092a3229ec5808ac129ba54765e98bcf17522f446d186f5147628d470b8ce50c862cc4a8e8d0d16fd547618f847b0746382478f837f1106349c0588fe4aa33442444c939f0c7349dc90b85e50dea18d45418ac916122eb470486391705540e442888108da201450046398c72343459a4e09863e11ec1d18e08a21322649cf937317762f0c5df8ba7178253a4884833b1eda540c5238d07270e368c3e6867518f60ffc64482ab0946551aa81cd551bb611b440286031402284a884cbbb177e1aec5d38b7d298a11ec33a910918f637fc3e683ff19120d04a695109a2124e1aa61d4c329d2538e91484350c6a2fbca718f02a9d32efc5d38e2d178a10d46ed94e39a62370aa6fcbcb17ea42e46098b8f1f121a2418f91aca9872ebc9c9938d17f2530c7814df38d7637caa37d46f202218d498d54d3811605c433686730b3e3d1c89b86af0836069419894d10afe008c15754d18af60aac04254c597762efc5d38bc916fa2f2c4f494c39a62368a9b9d373182d3f861938fe0858f1c2c163549b962639ea92dd25b16cd524eabf8f6ea9070f3c31053859c724e144345479848e401a018c03114f951be00c801d28dd51de1dc8b28a8df006c5094ff387462bac1ac82291fe5516e38587e327d13c560168f1491a3203c468417b803e05ea943c01f250d20de2558836a6a707549a952978f1e4a5a94ec459253945ae02e916aa3eb113c8fa534787724d1a198c173066100c601e8030a5bb1dfc9214ee7a3823b9a0bdd2dd02f54ed638e93b4897b1dec25e5287867e4a1a8aacac922a9511604c9534923700b448d5351866a511241bc83726a14d4e0459352a53b019c94e54518ef23832876c33521d92b7e3858ade849b1dec12642db80d60b6a612c06b1849212e306884aa66714bc99953798dfa4de2949c02325254b0e3c492c281230c8404840b58d3a02d2a26c3cd2a654c860339320825720cc09554178e02540a9fcc32128dd45ae16c916a9bdb1c546f642178e12085a8fac33323e93e7e38c8f9ea40b0f9c90253bd89764ef26b6c70f1ad909be2c5826e983f0d1c60f5311866e4c42940c08f2501454e2c591529bc71c246f151b189da46c202ec2d900b939961908689221a) (ReplayFast.packedGroup 6 0x30345ff86f729bd544e3c3883b0e89534e35782af034e380aa5dcd8b1cf551de2e885cd1bd939fe14f841a816f02dc73f546b96f62e34a0e946aa8d33a2ca695253a8220204651876e87231e9cac48882824303cc3c3889f0c06048499f8d81277622941c84121913e180c0798787008a0484046808f10462b9a022c7130e2a1c2458389db13be284c0228025008e27844e086890d76494c3b94121914a227c30180f30f0e0e441a08cab003605c48778417083a085409081a70cd9048623590070c420f6c09081f903ad0e4644f860301e61e1c1c8946f28d2508427893eb0ce620940b5876f0d5e0bd42d585a5109951be02280470ee151a6335866d02e25044678c4f1008d0e46301839110323cbc561816b19e1508644f913701e61e1c3b8876d104a3b2415781711d163d1c20c533f8e261c542024e5b96da0c7c5c243918c06396c8d2801d0036011c99f8390a83714b494954138ede097410a9547258932066408ba6a8231dc4764876ca80f17442e6876ca7b34ef4a3b53c98b9a153a624c3412ade105420e82d318914abe37e87a8a53732f47018341010d3f7e18f8fdea4eb1c34387808694a70d0c529521585120c128c0c8851a6221aa225cfaf2a9211ec225510986360b241698414a1a30b3c50d841aa1573e9c3a285a100d93f0688a84c29f4f1d2416b87449eaf0c7c1d184429cb738b40b88603192a0212716c08b011a4422079c89901e537a63868eb49bbb30145ad8b8d049e4f22300ce2d178504a65478ad5162a24fa07aca87159a2c3449f40f3914a005a060c11507aa180480d401781ea030435880f3113e04a400b4c9b849e2d2262ccc1304ea042e70c8f8c802f1e4c6b8810b10c60e8464d9469002e153672d8ba4802f042c1d08c9b28d23e345248e17002e13fe5cc94131759005e00b940c84eb2e8ca0d8bb68253520c079410b97622d5459c9517078609d2079c0f501821ac4079889f27ae514c104926128762d1c5bc91771f1903ce08580f501e6504207ac7930216227c43180f502520cd48ed83db10b213fc9b9852f0a56115452b9275242e1c6c35886d10036084c2a6841f23c6178c2ac84f92536301c5ae8c0d17fe1deca9b454d866a544c0b58cbc88ab0cd442c9179008e05cc22a86d1255e00640628365197913fe1ed83350e1643443868a57286a1b343688173003232f48f183631bb904a607a810b0f26218c44f83df09fe316490b854d280e04a435893a9148e341c6d6952f178136b63448fa682531e4c431889f215618b4315813d0a5e14ac2ac85e30afe04a262cc89f0f26316436686d11b5a4e747ca870d0a1640826d6c34302e6043c00c80c501b624cc65e8f471406481c7038e8e997b4f6420d4c598c5a2ade315810f0a56508455b8f9489ff042c3c9886301ea0f7c44f83a11eae45e46d686b10d9a1b447e08f95068605cc08788590c5e0314379851d018e13fc6038b5d16ee2e3c5ff822f197913fe62c846d0f2a0f9c27f92151bd21a24a0e8885174e2d2c8bb8b649f831c5c2bd94bb103e46026f4cc59003211b4154888528de380a6d6d0ab0c5a36b40d844ff9792301454b8b75176e2d6c58e8b8d274e2ff418f824f09fe29f44ae89e512a236548438de9208903d6085879310c6227c19d89f3079e4bf4a8e80f526e649d4297852b008e53b410e84151f823d1c314866b215615fc2cd855881eb0cec386870f1f2a03d4365551d8676042c8bc8f6d0d9650d407ac0f525b153be7ca810f0c5d48565d68b8316a248545b554dd8f9e2dc281dd03b17914a6e64e8a3519ca4ea264ec86d10d632743e7938c9f4f3e9c94d94dd175d45e61a09178a9d330dc39954dd90d2368c7d387cf16d94ea6a3691571109295e315862d14ae14bc9d44f579c1216d42858f56a9a30be417f8414a8db3c0c75e546b971a368c5af544d86fe44a4a7745fb8bf60d62943cba7165e0eb45be4ecf974e26145b240f3822a0f544318ecf289a04541ea928701e550ee1048b90a8570abc20c53a99616479e33991e70cd93f067e0938184320e7a9b9c55509de168a96cc6cd0da250ea93bd46b1b793d3e600838716ad36c61d183ab168526161d18db081eb05cc4c281190942031420b81a301e939865d88b4927522eca6f7d02118b721847a64a578c5618b42788b0b0ce5286e16c846a930b0cec818811507aa406c36694ed23d91806040839a8a1f010c022839a821722940854443920e21b21c9c5790ce10d9e1ee8f4c825319ac339816b0d5d042e44c8a5717522f3c5e98bbb02522f6c0858bd51cc2227c5ec8def17a24a6c51a8ce5110611eca418b7e8217295c5ed8ba9179e2f4c5dd8ac1160229ec094889f29ba2f640858bd10dea3dbc5bf8b4d0ef601641c383ab0fba20444098331148e293468389d924324edc457812e866311ec78f8d7518764edc4578a4103d210e44c2410b94ae4dcc094889f066a1c2c50d878d0c0238243f18cc528da48a43a3931b02e20e4c012844302160d9c19843938a1e0e4c3ad4a57a6e604a419a8def14ae227c62d8bc3177e2f045e28bc9169622643bd8bcb2a5e411c1e783e9148d316e44c8def113e295c7a7921718b62ec45fb8c0718024b645c352179826510ca684f4f8252227c52b8def26e60cd490b83cf24ee18d45fa8bef17e62d443bd8f4f07d21ac45238f02a5b3))) (q (q (ReplayFast.packedGroup 6 0x22741f15547ab06097293ac23d0e9947f641087890ee515164998e8487c3129cad0425d8daa1b4c36788992902097428488990d9e20a404383e10d3a4af430683150532096c44e91070a8a2b5a12dc4ab04b60c121f0c89d11321b3c1f08ad6989312ac12d833d073d0f8612e93750a12021c83283e1297d15167b294ce87c320a436a86d30d9e225444c84a72a8e05ac1528a1b08d6441c62493cb062a096c42683e10a9647f212ec6d50da61b3c44c825d2b3e392a12ec25d0f1e49d4942425d913a183c331825d11321a7444a91070a8a5624707cb7317422feca998bb51806383c5ac558984ba19d4abcd2d328c630ac51254cf87c2051212ed57904b9151630792bd062a198c332867510521b3c44a8899094e56b414d81a1299e3d9420c830510ae0c74ac484f7083e0174123800d0a3a21342a280ef0c2a052406383a12b8e57145b98c0f2a6600daae3cb6d08862ff2ae2cecb286d570e5129462a90b396ca42504195da4104574425daafe361c12e80869b6336c45da4c5f97322cac62f8b90ab832ff487c8b5a89a71b543698719003620cc26952b380ba4acaadfcbfd1ab63012adec221236556ee9ae8ad6ab73051ca618018ab6f02342bc916eab6b307c6108b72a8df3a1ca3755b38b9a13c48f351d78476475aad8d4a91c0d33b6676885eab5f12a40b890eea9533cdc56b53eb8cce05c49f594a8ab5b1294a8a55ab8e122162658cc671962454aad4d1e32a8d568619a81a0a99f199495e94cf035d560e44c86cf2b05567ea6f94a8ab2718ec5a85589aaf255faac3cc0b0dee2ff2abfc52d09ed531e44c86cf298d55e63898715010d55c6284860eaadb29745ac556ba986555aab4cdff0cd619b42b981651e5e5092ab1c70b1f4d051e4188579195a051aab0ca690eb955763e382c9109955563088b58917b129445e4e038d324af434e86751d8a21b4914823d0e1e1c3420f8e3d214534160b980b71a0a19cc2e2884d05920b4c70148bd86ea0cec98390ef1052209c0b888bcaaa31c3c11c8746aa9b03ac1b955478682006c15293f3082955065fe8b7514f22d6a0b7c16f23cd51de04694768e7f1cfc9e555379b862e7a615c9511a0e30aa65accb518722dc20d7c4a7035e021a542c341150954d63848511273a54d442c4cb5987232d2a9ac34328dd15d6a0387150ae954ce6048bfb0f9e303aa42cbfd281652126d8cb8b181e2dcc6d8930f006d54b69c18ba8a5b74b6c595552ba6ea183aa93cdcf0afe479c03490deaa3b07a42615517866a46cc22682cb083551de44881cd23ce19cc2788f62a8270c7c21a94129bef45bca5094771bed545619d81a0aa270edc592550590ae13daa6fc6d30daa00727abc63d167d241e21a8f5690e710d4439831f0746241aa62cbeb28d72cdc31e8bd0a8d32c9431e8b4ca8572cec31e8bd4828f1b4c4188579028e19cc38b955ca843006400e8040a57707dc0ce92baa827241c43953898e164a129c1c63d16594d7606f8614a4ff47ec07583db2a0a0f6c61693cb10c549f65f98fa3967e3dc631e8bd8994f18f45bf4afb979e2e0c5cc8b351b9628de2128a3712b92a565ca8a538c7a2caa509d40709e25042417c82f0f9528360b884a90daa022c99f83350cda545c89b942a808b226402249dba0fe39ea4e0c52d1ec517fe253927c808b03cc0228ca70e261c5438885ff02e2075472845ff914a270444f80f30f0e329c38887150e26215c02285ff0d9a03044ed8019094249fa4edc7150e262a544ef45ff8dc63ddc7b885c90bae05cc57d933f226e0c6c2ff805d10992706452889f01e61e1c65387110e2a1c4c42b80450d6227040b99097011e20947bb8cbd13b628343b9808114a5283631480c506ca218a4edcf451e8e4e2209ec7090a664dcc3178863027a01324e0c7090e2a1c4c583935d13be276c50989c1141a27843448fa2a527385c4c25097896e4cfa529c2f914a53946045808506864cfa655ccab003536b67288880994f01146d680f3194e1b44a5d4dad81e601143c594d328221b8c29c9096994f011435880f30f0e227ca698ca7068232ac00d86d102e207544b7841d192a504c20f820f100a4e7c4408a471a0e017c64e886b19af1f3483c4ca781e601143c394d3113e3a2c653881920ba04849c1816b19ae51a4296946e9a832edc23d8b8c99af494c94992c4994f03cc3c38e8b113e011466b808b02e251a4a378ca709e2033489b8f47055e0192653c0f3008a335c0b881d50da24d4c44f87871d16534c358876d0ee2508440282470ce2156c832951329be22045248a471c2e341c46e946b298a350464e8dad28162eb45b58ca717dd53165ba8093176d335e3c394d324a65314a37801919ae294aa62c78729a60084a6254d38ba6175c3b654c58dc64d0ca08546983a60754a62533faa2a1072949c82f05521f2c529857b008d335e17c82fd0edd15ae5ed8b77171e335c5a0412185461fa43e2404581e61e1c44f81210e2a1c44022817318f602dc3399137011e15aca694045a67e011205bc173016e31ea090c0f30f0e04849498cab28d2023476e825f114a12daa34c0f30f0e4a4c1a0889f0242494c24a9468aa2f3d1c3364f4580d23d12949c0f30f0e4a4c41194070eda19cc29b955ca527227c09080f30f0e494c24a84a302e251a43398343010a13c494954df96ee) (ReplayFast.packedGroup 6 0x224205fc12b257a020c40d869d1e5e424436480bf004e22647b2814702ea02140ca81170c59065644881c7095a466456b80df299d05d604188991eca009c05f812b10364af434e8f2f02ea4244364955700321014a3f41758bc215e4aae41479036225444c814729864b1449d88908257020c6258899017e009c40d95692aae3d0c6ff801b202242fc0238ce112e102fe01388991eca020c4e2881b112a022c095889d198202dc0ba86750d3a4af479780bf0d924c8414e83151912215c3858667109a021c448846d035e3bc407280c502464adc8a883a1032a2e845da81f7921e55520cac195144a288c6838c5113623d7a0d7c62b0c5a14fcab24195a1d6217a0bac0270cda020c095808b287d02de045808f26d21c4492940278daa1b4c36788992902020c09294c70106009c05b8125a57a198c9904027804e142444c86d50da61b3ca3a40bf9e5e539a05bc0270a121b54367808311322b5c96a80b5287a021a013c6d50da62264041881b112a02dc30792bd09a62b7c33186c92642392c0138fa4816f1b4c367889901062254201812b107e56e4a6f8ada8107227404181af11323d9405b869d257a1a6405f85170a121834092817506663ad4959908b032a208477088270e36373c9ef9380832b3304448884d1c6a17843374175835e226461581af010602dc34e92bd0d3202fc284860d024a226444a85171eca05d44108ee11052209c3398dcf032a35a41d091511c0628ec70b8d3903ee08e6969885e83ef2e84aaa8bb482eb06bc04180b70d3a4af434c80bf0a12183409292df035e020c05b869d257a1a6405f85090c1a049444c8f6502ea38d444841758a12549c8f3860d0d324af434e81f71d7219bc0a192b3062a152c426412591320cd48f188bd2366545cad7836d046e05cc0fb83e30082010c0a140bf816e4af434e808311323d9405f893324e902fe05f8083016e1a6434e81af11323d940928eb502ea208441488270cde21042a78ebb0a7905d619986990d3a330444884ad0cde05d4a7180e5258e0e2c652417582ea45ba092c899010630b433440bf810630b405b92bd035e226465a40b79132020c8fd81af0cd656c43074083913a02fc28b81af112a226405b808310423b8433586750531020e05b80bf0a2622640d781250d3a020c4e18cc1112238d47b44083817e049434e8675016e212c28985090a2e06bc44c8f65112a224471a81f7047212aca2b866f0a86152ca1385d90532199c9638df7072a020a11cccdd2a4e0f82092c0bf20b602de05f81af113204947708829104e19ac33980b702e239aa092c0bf0a2622640d78f65260e08e434e92bd0c1a383c7029307112a096c25390bf1e6e4dec092834321a2341212dd3070c063bcc0924239835e4c1c1f380bf0a2e13e444c88951eca19ac3368c7b1c0e15d40b8816b1e6e4dec56b83e1018e4e9c11c8b732a662e2c18f8db084733084969885f144a27944a893b5290902fe44e825b0c1e1a6434e8239017e06bc44c89c31ed62244413866f1d762b5a7b5c2390c1e096c4e186990d3a02fc44c81af095a3da6a54866e93872264334c1af1855096e3078699257a1a7411c81af11323d9412d89332aa23e9c9ae870d2145096e30786750472226444a825b10420a6212dc60f0d321a7433a8239017e06bc44c8f65112a096ca3b829884bb56cc339425b8cde05d49ae916e847306bc11c889d04b508e644c8f650cd2183c466874d1abe4af434c82cb05aa08e442b870d117a341420a846d1385096e0d7889904b6097495e8cb5917a30aa12ec0bf035e22647b2825c84b706bc44c8f65196a096c0b88e0f0ce656cc420854e996b02dc0b981750ce5096e0d788991eca02fc12e92bd117a1a7433a88951cd6178479b854f024a2b4c60e853107c2307c063825b22e24b4c42f8d09196939ae00e95570036479c20293ea9c1f12a4448425d8cd619b463d8171294205d400d857f008e50842f18f6882eb17849e440bf913206bc047808b10522274307869d04ba33040ba8021017e479ca0c8e0587c230ae52b8ad687c307dca67417584ba183c34c869d0116023c0d788991eca45bc2bf84f5215622647b28829011e183c34c808b035e09748b7857f0d3a05d4ad98f630cea227444a8299aaf2383a12ec1af1052129c448425b96e6303ca998bb51716307ca0941af913a22643678ad704b606bc07283391132225414c85170a261b4c36a801910521b3c7b291fb0cea4af433283e104ba0c5495980c5256e213407b83a10a7e3a1c70291fd048e30746158c091742303c5c58c39064e39aa615d1711d8a28ec69c8f6a835f22740d7425da57a0c5428b88290956538c1308773060a14fc167884c835f097444a825b003e1b4c36a8019004206bc14c86750a2e1b3c44c8c2aa1d730743bc9436985730ac5ac8b7317422fec60790eb176930ae7e88c2b18393e6629f884c985730ac5128f6ba132564c72c4f658f12003212ec6d30daa096c00c829904ba3e6214cc25b0d9e2264add425d804222540b992070686129c20b857f113a3d1212dc6d50da61b3c44c94812a8e144c284825d0daa1b4c36788991052021c19b95a910963dac34e92bd062a08dc14c92b328be096c9e5884d220e3d942a593ac9ed71b4c36a85130a12021cad4884b066e1b3c44c937523f63dac62491af06da)) (q (ReplayFast.packedGroup 6 0x52243c38d71114a1c1c67087650f0e35c424b8b29165e2cdc59986b72442179c9118a470f9a1f3c4c38eeb1675125e3b284970c862df224bc7870c862f045de92230f9e2f14299905c837b1b4c3c388a50eca276c6b88a15008a177413881bd1476125c7628ef0837b40ec50f81bd281909c63c3905d0e223dcc7438046837b06f45dc8b8f107e2d020deca1f1c2e186c79c8ec31eb6109468b827114ea366451a832722522a945728ce512ca48740de8d272141287e5d38b2f17964a1c53a8b928bbb1e1c45280451d861b4c3b28d7129e63bcc344941d143e2e9c193897f084a341c64e871110321772779c6d30f0e35c481d4ef18c862f2250fc6891fd62cba369c787114a1d944ed8d710c362a0c5648b09175a2fd45a88b3517062efc5f58bf3075a11ec778864b008a2e6419384251de61a443698969130229241fb8e231f1a349c0dc81e48da72e0c5cc8327166a2eb41d68e17143e1b4a779cb83064e2eb41d68eed243a543c51d85c11c2e456c79091549de31e1c4528bad170611ec5f9876517d633847768a3519ca220c402813d21993bb67af886918721f345f78711103246943b7866f0f893bae32c87111032459a770d0b9004e2702767c41b082a07348bf4c2788da105476149c19382309c5dd4ec3a16e481495c4eb9973654dc5d14e7f9f5e2e32461cfc911860e0a63acf891825277e5ef8be70f9e2f8a401cb8108f62eaa3b2c765047641e43c391e107b61c24657883b202a2b7c73d47658f0e334c3b28787100527066138eec900714b440148b9954e01b2437d2051f91200e3848ec311791d963c3870928dd168e212886e84e32e0c5bd8b8f171a2ca453a8b78828f09c44e0814684e3227c5f98cd31706218c1ed8b35179e03f444c8bf507b22eb423d8b5116122b2454183a1100a20ec40c888317de29245238a4f1c2e341c46092e118ea388c19585a317d6051c1388c391b8613640c890188b471c243a285171cf5051e44f886307b22eb466991db07b639ec73f871513be039430a85a30a7e144c73f87110e2a1d9402387cd1006039445c81469cff3a1c42c833713bd09c6402881911062fbc52487cf0dee23e470b8f7b0e6609c41c1476597d62fcc42b87110e2a1d945f78047109a1f3c072908b028e09048d945a397d62fcc82e85a30aae15545f7851310821f3c3b68773028e215c38a826323c65342048c09129ca00da737d0ef2056105a735c86910da163c0c192d09c9735d423d92931491383e5c186b7170138164be8ce51302385c7c6904f2899380e65e9096950b4bb454284169bef32f425b4dcf83a638c26d8cee32572220a6b4c3411cfd344e31e8bda9a0b08f40364a8586862a12674cbcb0c862fd2670cf1717ce2fcc33b8bc8998325444c490d306be0c944548433119d1c163828988820f10d40834cb58a3a3e0a652c5130c3131a6502836a83cb1304261830b03c9312e0e986dc8dc701b46878eea8dbb1b7401386e2985714bc36b862a984f179c2f28bcc98433c5c4364afb861611c47e94a6d87820c945364ae393ca222c1148e631a0e1bdc61c8dc319220d3c21e898911a6412c34a4adf81da1ba2550c5e717d128760879340941b086c42b8ae30f8a16843e549dd9f1a34c4a8549c995422e824e1c43508f6368c15f8a4112a6385c460835722e629f24d8ce17057d25c65d0809116e5212635b8b988dab11ec674947a8d9f08f43a342bd906633020b4d025268904ae14492ae822f1f543eb88d2816f2d241e48b2c804f22640958117112a0af436780b7004e447c41885791a26312cadb8169226e1abc4249288857b1b540138bc717e2045ca9d812b022e0af4315483fa272345a15ec6d50d9e2e84193811717e2009c5e38895181e1a2444e8bb51a2e10942378a3512ca0fdc0a6825c816f1b5408b812b016e555c5f88027178e41b415e476b8ed64652367c8950daa04ac05b86cf2ad620c42bc8d13223e32b40b58173081e20fc4ee46cf912a04ac08b889d1e6e1b5405b8117004e1b3caab493b82e2479a45ec7090f021db241fcf2f18b91b5636a8c690255209e7678b7c8dab045c05b812b143a009c8368eee89ff13fc5f646d397060e541bf46cf82e2283401191e68cdf08541314669849e0a1214cc2a30f8d096e38a8a90838f0b2c15740b79132227408b82990956096c5da8027112a2f1c5f88c0f0d12045c0e38299094e2e8468b8a3512ca28ec70b842517ae11b45c5832707ee05342ba80b72aa9180e4228c888aeb19ccad9862a853320a4448425b822e009c14c88331982227460b8ef3016e516c12d84d3880a19045f68b83175a100c5f5440597862e9c5be8bc108071de4a3d425b804e096c55082991066225408b8cc1113a305c779846d144a341c4b3840309a619045c184051759134e0138ba716fa101619383e08807288c62888331de611b444e8cc1171a2edc19383af1cdd02de38880b710864fa21f0c425214d0a6612d808f022e0a64095439597322e0c2378bac85335254316852b2a4d096e01384a7105227220e3c0271e1106be1d78c26820700ec08141958fd6430439f874a822f226408b4175884225620a3cafb17e504ae0138c16822f009c9f240bf860e4852041c9910a49009e44e812b257a020c40d869d1e5e42443648027138a02fc0ba8085284a0ce407280c503a2) (ReplayFast.packedGroup 6 0x2ec7b6862d22f250d2259c33509660dac1b68a05082a106c0e69217003112ce90a8335079e494c50282ab06e2216438b808529b602ec20b924109660062920c08d248212da929c415083647240e68b0b0032490636b862ca42f02ec0cb81770d9a3dbc7985215866a3d2c2228a05082a428c20d8491092600645858d4e9fbf3f7c6ba4ec1886a3b02903d1e306ca387a8fec5a70c2946162509184a3bf0f7443151cb8cee2fa2689cb411a262fd28e4c41b082a073425b51c58c862cca8ddc4a9094e00628d7c6b71c9d466634e80f281c7038c0424dffa5e6105a63dcdff18f602128cacc0717722e3c5ae8ebf174945ce288874883eb1c246c687470b52477a0cfc19f03e945be1559404890f204c2438882a2bf19ec82c8f0ca05b1bfc816513f8a12153a617cc2f0109104e035829f23c6104a88fc62f1bf218aa88dd3551ddf3bbca6450eb8e121e1485f50d185ae090285fd4d328211ec638885a125061ec285cc6b71ef142de4348c12a1571adc5df50a7aa0a0daa851c4950829428624a8018a1234d0c3ba94970101420e2d485ab0c1d1ec63d8876c946f28dc437416582ca19c282dc8251046006281dcb5f16863f3c80cc24f1d9540462988f969fdf1c448414feb879a406a79ec8051e791eee5118ce5144a261c3dd4faf904243327d6c78f25093e9610682629f47179c8d64f958b4e069c3564c8d9d5a32342874f8f8452002c00a8357031a3fba7c4cbb9004e2eaa7c1c96d14693df60ea906c9ee3044c6614f6b8db21b5c00c4f69807600f473b8ab09e8722041788884895b12b400c4c15975630545a74f09811e12da044c60f0c2616a435540878e1a2162042c089010e021400c4eed866a11447764ef38c6a2f32776d2f523e135ce672896d22912bce3bf9438958f1f544344a2786b60d5c0c682c5158d143e1d9824f162d0e7669688110b7a1d7a184c853109e1df470d887f291d01fe67b8208808f08a482589888083197c2c78868803b0eec15f401b8fe221ea00cd0bf003a006c03f801915b6011c8dd804107aa143c1ce8899114a0cec25a404195b60c240208899265d0c264528ada8083006400d801d15b63e5498d91cb008e46ec579804107b6446c89f9011144e2b6c00e801b003235ca020c047008246ea083c47b07460c7c08340478036007400c8047217e18bc808863d2635010600e801b0032010485f830895b7555c00d801d0032011c85f862f15b5352603382a3253133c628e863084eb52cc13a8ea31a923bb43094c598c5618bc36886cd161642fc6cb8cbc84eb09d44f0c3df0c4109d65f98fa304ea1e3462c4275980a2ff490b8275066a45e47b68cf113c2039470fc6150b4e184a62cd2850e1a1c3c28b8c2f13c109d65ad877b171a093c62c82750d6225843158c8b288133c68f1917919e227826a4cbf31f462cfc33a8c13176e2e340268c411c3e1ac42ed8d491f213bb677980e51dd93bce5f991c91f453bb645283de9dd72f2c3448c128087044c0878cab008537e631481d32821342ea69915f2821326620f9188966311b4a3c4b079d460f3c24b4b059492385c7098383199a1d82561d29f1f7d230e66190cd02264c8a404c5a706e2482c30686a88edf158c40487a68ddb342c42f42ad8a22185c02e874a84e32c140138b20837b1aec3598b8f004e2e020a3d0e9248100960129519004a3a8c1ed8899168218f40a386b1004a31045ed4147804a3a8c8ed85dd0eca22940a381bd11322ee45ff8bdb03d609c44ea8d071a2e30e45d28e3d181909c637885db1c3d051e0128ea307b618f40a341bd9d460f6c012814791322d02012c8651d460f6c1e785dd0eca229443e81bd028e009413882ad28d500961ed83cf07421d3c35886b70d7631043768bcd166229d45ca83351d1632643888713004a37e422692fe855b051c75183cf07b609c41568ca716510ab643e8ea3079e09c40a38865037a0f6c1d085dd0f0e2294156886d1872107c5618a491c2e50ac38888190ede091c5838ec311852c1e75191db07b61d943c38b0719e30cd400f80e51bf2185430991a70b4e327603386ac960f0cd4583876f193a14b47c7837101da33c4a154ac3910a22047c68ebd08da201419a871114023db47438ac2855b28d46728d752a5909c60a38ea3079e219443e81bd23b60f6c1d08787114a387c6208533198647242f088410ee6074c9cb80810dc256841388a35055a33947be41479d460f3c2ee87650f0e22945d68beb1706051c7768c41146a1ac46728d749c7b1c447454df9a85e38f2138c5dd0eca1e1c45288691d8a1f3482e8711103247dc13842ad90fa3b0c51a8a411a0e33944608d551bf20ab459890bb16510ab643e8ec310ca448415690bb16f5372e60986b717cd33c682e88191f3e33c47ce4d499a9235d26cccbad17062cd46e58b988bbb1e1c66985dc907f3eb46094707979e2f6433d8bcc8da750745c645dd913219d42ee889f1d460f6c383883f167e1b4c7b84a1f99ca488241fc6750bba1c1c33d883f143d32763b688410aad287e3838ea307b61e1c4ed86130c1e4b3407284eb04e250d4a33884a89d71c4c27549db979a18f4599483f8cea17743c38a15238a184c0728c991f291c1e75183db0f0e1d940a386d38c2603948e444eb89d644622eec899092f227c0dec78713b635c436981bd2076)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e645d286b717222e6c3bd805918af520c5d18b990cf62e445cd8af5156a2d84a2595092a16490c1db8d6b147628d43ec8853064a0c8c4a991cf12da315c1af484997362e745a3877b024a2e5c5d28849173a2de41278ba517363e7407b862f0a3a35646458a4b264322947c64f9d914a3aee5ce8b79049e2e945c88ec31f1a0eac7eb412597362e945ce812516f22d1c3bd824f0f26218c1d088a51d86397c6ac851d0c5618bc35880f71fae3e3272fc9f519163ac45258383209e3e32092d42f1736227c5d18b9d174a1bd45a3877b024a2e7caca87cf1cbe183c27c872d1a3a278c672851d0c561ac47814e5f8f9e1bd433a8869249e28ec3588e5e824b50bc09287170af652fc8cc92bd1f3a4c8492092d91d750496a178f6f16c245ec5ce8b9b168e1dec44f8ba31c6e039408c862d23da1b4496c83d324822e4492189c50f9a04943c9860f0c2614fc071884d062a01b2a17d40f01e622645d28b93172e179c5ce8b9b0dea22945c8942f17321adc7ef8b6128b71e4c6b8542f9a1a2de277dc229285e434a0cac70b032a3bec83a42e58b820b9446d545786720dc2a2acb990d6e22645d2544f818e0312a1fc813286d50f63cd9451127d3b5e23f8ed6a86f11f44415435864a033c1ad542f909e214c82b542ba1921cbc396822921a15016389871529b54e16036955101bd4d5e0e9932498af00ac62b41e587860792702c3751c0926c61d189b094870d1c52152b790ca4e128c2c0e526ad38de0728e3690df0dd443744eb804613aa89ac89f226932363be8c8c9d830ee4760476f8dfa1dba728c16d1ca13fae19b940488270d042094e6986664ada00bc027002d382e7348342867f0cec8c2433d86663faa0bbc82b1c15039619e8176810b0394042416782ce02120b6c16d0109046608c808481b7036c04240df81be021206ec0dd010905ce0b980848187030c04240bd817a021205dc0bb010905de19f8084814b02940424021804205da00fc01f02ed047600f811c823f007c08f535986663fac08a837b09564d6431642bd811e022c36e82bca84f0d0c2da4d419a82304a7b1cf6316bd50965d585e7174d50861548304a83b2fcc5db81eb167d504e31e8b269eaf3d5c5f954118f224e22a06c46f25f53d6e7ad8b2d16920ec45bd54058476087a9f5cbc9177a2e4c5978ba725f62efa743ce871eda02129f3c6c116fe11ec5d45385a9e638e49c28ba6a7cb3bac5fa4dbf9b7e45ec04253df84122de29ecc027197a45bc9f3434386820d0a9e4c019105a2b9a776c1a51da21a6c07282cb1dd917f642788690bfa1cb29dec857073608648f653b581ee39da9a1c0eb095d46be33d91aea06f0c7c37a83a50ef640da98bc77b049e24b44ae89ef148e09fc8b0824d073a5112821c24f074a1dec8214d03822a0dec80d8d0323d946e64a392369c230eac7084cd58dea093c1d5886d1476290447c8e13118236e470d8d59098613042df81e919a926c64d891b892131bd48a3920114920ca41958e171c260e0c4848d589d8f0eac18f8ec6a22344441af4c578cb619640c084dd18ad424670c8c729e7b01dc03c88149d8f08bc15f4e11886a0c7c7084d918f16330c4cf810f821e4c5a6b5cd6b06ad0afe15f84351e45328e3c585331e7a3532060c3d5206230c429d8d9103aa328c42b80c09b2336447634ca3986214ec81881d50182328c19e833f21213b1e9a186291d8d4eb627c90f8a74f04f44cf46aba57a183c30993750a261aaa862cbed218a2fd277bcf031dee36f29cbd05b0ee546868d08b2916be0ee45bd4f6396c611ec5bb41bd970606f45bf416f97722ddc63a8c4281df05bc339944f01dd267e4cf8d4c82df0084046816e9487310c21a93d91485118629c8f6286d3068c16a836908c14e0620d8cbd055d4dee17f8268a6bb0c7c4e1c3b713854d1621a8b64a6834d045969513164d4d069a083bd07722d229a0cb6307862d0a418c831106600628e5d1cb179546869de91a116c54cbe35b8f02a6471ad432c52e98ac64ba2088c0190222126c7d550aba1562ef2783cf0717954c6e86786f700962e7a062c0c50109433e8678b6c95432a845e552ff97122ecc5f7922117c54bd62429454948b2d7c5c28a451689267e3c585331882175c88f426f8b720a4c49e899f00fa1b1413747f78f1e1fda96fcb570f9e2d4a567cb4307822c947e88fcf07422d0c96f8fb9022a406c6c89305067a485456752df893a12445ae804b168d4a4e19b9292a5ab511c6a485d123613f665b38fd90d76009c5bb52c79c2a386a95cd1d90cb537f63848dfc86730cdc19c8084a56f039c1e6836ca53f202443d40e181c20212400c8010d9d4a6e682836aa5270cd419c928d09da0212802c70b0fc6401210dd29b197a086c1a1c34301094a2639e8616a4eb46c42e887c4a4a71c2c8bc85b520420d0c2888084a483207440f8018a42f46741ad801506be0c94219910e99830edc117877b0dea27944a88d950e6246741ad859509fa214c66052158a5630c282cd05910d13c260468f08a1a322b427d88ae9e7f0cd420d4855864e21547e444b3905a3cfa22ac33508aa31bc2594455866a0aa465e841509420c0c585921506e211541b645a18f8a1f2c2d0857c88ab023c19a917910b218bc12090d10e2e1154035857d1f8d485619a8cbd055210542508b0b094e) (ReplayFast.packedGroup 6 0xbbe3ae82ef0eb13f0623f8fc0a4230f348814ed7a42221b21bbc86506ee3b5a865c31f045e40dc98b43779ee24b4c432837708ae217a1bbc89d10ca31d47cd84bb28ee3dc49d08d7d290a28945158a231a0e322c672907314b251545fc8b0d0fae3c0c6e9918d1b7a1afc17690cb11ca3ffc4cb89770c3e0ddc4c454559f36219444e8c7528ee2964683947f285e3dc46be86470c823aec99494231f3a3c9ca2a91331e3e52246ec8e7ea8f31f5c781918d219636f2792c6851e4951de7b89476a8eb19d43764f7190ca3dc4a99947510ca51e473f94a9104231d4402847b1106530c7ce917725bd530e4328f71004a54caa54c8651ee254cc3c388a528f252a4431802507bd52fe0b980c4a95321947b895331f3652a463a9479114a112ca488e7f0f0e218c96f83db1f3a08248bb810113d24884442942f13be1ac4230862b277605cc12e4a1f943e28d2a54c8651ee2525e44c95329ee33e6c323863b292e3aeca178f7120b552867938f9ca92f191c31d8ebb23a650baa4ac171188d52265cf87cf173552163ec87d517f152062518e50a8f351e46f5942f19ce3e6c432863b2a6551e66f59478a8ff18ec7cd54799d7650bc31e8f9aa0a717842ab4deb8f1214cc6f58cc30236414aa3bcbf70f9e3002a3ac8a5292151be432845728d74b4c376540faa0238646bf532190b6343496f88652a662fdc73f9321049e0f741ed8f9d264e2ebc4328e7f161a2a1c566844b13614c86432953326424c9e44c8c74a6432194a9988a510ca54cc79a93eca63708240805053a0b6118408c4cab8a76046c65581188e0b0ca4382410f8c5e18ac089810f217d010e29c853b00853e6ea358bea99ef13345fc87db025113363eb87cf01e9115e1d08f9b20a64c6c96f9321281e54cc1d98e7f0666115c719905b099a33dca9183970032097cac2871320211336829931b25be503ca9983b31cfe4c847cd8333074213348818c1726363e6c96f940f2a660ecc73f905308ae0454993862e88af4c8498d92df281e54cc1d98e7f0666414c7cd83a11a06115aa35c7cf17dd115e98d942f07423e6c829931b2642503ca9992df076639fc19986370c764ca49a1910301d6107c22b91c31b8a144c1cb861908da127433a8c75218a48baa2ac7cf0fb62c54a1e8c00a85f2f543e78bd0a81f22948295321a6364b7c82993211f394ca65e287cf17814c6e8298b5b26362dd4990c3bf1dad4c6e5ad9053263639fc1d98ed6a637414c7cd83a106662294a99931b099a440ca04531b867a45c224dc499093600628c8c3332b39460e994833ca0a70e848c18b5b20a62eda8c1c3a125be460c8298baea3074b7c1d087cf1766414e1e286212a653e6e7cd92df1d760f0ca488f9b1d764b7c1e48ed69f3b53745b64f9b96b62cfc1e183c9176e3b5e45295329d772cec3e78b369cbf0c6403641cb9cbe072c00f4e5fa9ee072c01040ad815a2442696cd2d1022460a6dfcf9b072d362e114873094a70ea418f91608f4713e43d149c98d8a11fc44248cd886a4622185c9c9020304044668b2a82030c2c6c8810086170c2ca8d48cd97320c2c3218b928f07145c46688450a450c2e080830b0e121e0c942430b9b16294c45281010616317e1ef8ea286173b5c1858b97004e294ca258d8b16562d844528b9107720404677889f174654241af80c70c2a13e42848e5f0bbb1c446df430b94a6512c6c58b4716c22cac4528b9107723b5c67788c1113e2e8c75d9509232628d41ab885312da362c5958a5316c222945c883b90bba04043a78a6f15ea2ad444c8c5f17322e94185830d1e921adc23f865925d2482276bca41113e3aee4528b9114a62d842ee8da317453ae61e98ea29b1704046738101168e294c5b085dd16f2362c5c8889f1746384448390fd1735294e080889f004a2e8a425c59f0d5921267b980848bbb212c5bc8b99113e2e8c33d8b97004e2e944248b93020217745b0867514de2bd455a8613114a031c0838b9090972e6444f8ba30cf62e5c08085dd0f0e21245c9867514a6184c30780c122ea4b641308fef1095294e0808787172a2e6443183d514a5397e5cf8ba32a122e945cd931b1d72512c3e794e898af083411f48498bf2227ca79479d8f16267a080c1010f221e740798b971726227ca2a8ba30d0221245818899114a2e946b889dc9093503c3cec10110921e7462b4d5f8f22357a62bcb91173221240808b030a2e1e44595804d0ab215540f585db0b8e22647048845174a56546af870f0a7a308c3658675152b1ac46a5484991322d1c5bc884916c222945c883ab17323b0c5d281010f1a2e741278f4d0a2e476c1ed8e090aaa2a545cf851d1cbe34fa424c89f17462e745a38b79049e22945d28b7914de2bd455a8b911d8626c2290d0fd120d04963868084820322645cc8849024a2e6c5a38c57173a2de4127877b172a2e9435d8a6f15ea385c709824d114a2e4475d92e1020203fc2908d5898af2e940928b950d7621245249320909322945a38125172a2e945ce8b990d76227c5c88ba317361dec02c884918ae2e5a424cb9d285e2e940928b951732227c5d188491c7f414c669484997222e6c02c877b14de2bd455a8b612896542492183b70fb221244a991cf127f38fc1af48498d7628ec5248f2723223b5c7a1893e824b227c5ce8125172e21244528b471746)) (q (ReplayFast.packedGroup 6 0x5bc5e593e51c222e3ca4380c1273d05be2a68b77114a2ee444f8c13086a2d741db8bff045e41746068c7502de1bdc49f505d8f1641742968711251215362a6889f004a304a619c33328360ce22a6c8a51772301c5ae9483171e0eaca2d8c330a9a344e44f8c1298674f645ff8c070dea520c5c78b5d049e344ca2d804d0ef6227c6098621240e09cc6198c4d0cea20fc4f786130eba0d9462c5207a40e1152619cc1317fe1bd413994010f26313427c89ef186615529ecd45b2915344ea2d8d128b4b16942a852eb8c26183c07487f125d54e0607582aca65b037c3095329839a007a993c3350e32481c0428370a4071f143e485d10af940563608dac9dd7105425184a10031382645288991772480c44c8bf5113e0e8c21a90151c12401428b82211dd635aa80ac43507462fd444f8791181a1484775886d1ad628ec11089170de61bf43a38c07107640549cf4521a1ee1482990c31f1ff54b7e18f8914a53f023c04586dd0bfd4a26a29927b86862162901cb1316ed017e9aa805ea343037406243a7979e2e0c5ee8b6b074e2cd28a2c08506d943ce42b87150e26021412d4c598a3a3162834c7130e2a02121d3c5ed074e0c7c9014f8b975619ec5db4b31879e1dec5984e2586763db47124d018eb633142368d0118f52c465d88ad116222a2c5c391571d8d38964f9917b18f605cc19f86712216006493d8e249f130cec08a901b23da4ef415594ed26124cb42e787ca9d2b20643e24d1b92ce341c2128d170ca20fea63ec4fd0e611ce639c8cbd0cda19c42e780188e7305c463e436f9392236c52d9068859f458c737409196f62d8c18f836f176a1c3c386860f0c2a2a9c06380df0176468439c8e8f10ae1f3402e85ab1a1e01b45db82cf0836024239cc36f176a1c34387861501be1ce4759436f8e1e1c3428b861501be4f0a156c2ad047a346c30a836d0a220ce2156c36f055a0dca613c6b30d763e223b9c0d900163e2a1c7ccc30a66155c1c788410ee503f607e948316f503f60798bb1004e2ee41ba8c271492385c70980fd175249fc7ad8b49049e21bc080879310c6481c62c851d1a7e2ecc9c48454984f009c5dc90f301e503f607980fd175a30b49c140fd91f20dd45d88027177203cc27c80fd0cea183434d8bad176e1aec28b8509175e0ce48798a471a0e21b420f83711692088487c40fd976203cc8fd8e1706ea009c5dc8b2d0a12184c04280fd17223d6ca8040fd866a0dd4013851323c603f40b593d9082d03f619a837523c601b4882829f165a2d247ad8c2701fa51923adc75b198a3a52879d3a91f1a2214a81846d0eb63a562b987e70d3219c428f81728e9340843a48745041a20ec74a42ad90ae0ab419c50eba1d635b6768845d1ad943ae8758d0f01da117c30b87430a22515a875d0eb0c1d04963878124a1d714641704d6d8d4a3b44687823d1ada0dc442b8339217b14443a54d6d9da208f43528d0f0c1a35b2804c33520123b4434d8875047a4a7c1b88d6d8e9635b40925009866a491c68787ff01da46cc94488589faf19ecaa74d0b8a66310438487851a153e76661811321d618aa7b8ca1506853cd67eb922092131dec127824d12111fe63a4874d0e1e1c3449987f90892059c9c04ef7a466027ca564ebb863e11ec8798c429cff0b3c20c4d7d8e2227ca67bc71302311e8633d85ed22be1e848d64b3186660fa44f78a471ba62cc48c649a9914a2e145c486f7062a09cc4d4862107be2e0c0128b8711322e3c6268a4713de3bdc8238b7e989b2794683872d10d213e485e49a99e6a0c545c283df168a1dec0128b86862b09cc0938d0d170a2e2437b88a516f60c544d483a107b62d145598435188608bc49fca3b11f2254c49f873293533a8c5c3877b16890c564528b7b062a1882225ca47208d0c5609383db168a490c559427390ca3b14a9982731d760c544328ec52a6651bc63a8f7104e63aec99087cf162a2b541bb94911afa11ec2258f9d1d8e4b7a225c8651d8a54cc139945b1d750c563c98e8d1cfd09ce4328ec52a664c9c4328377292251dc1398e7f08960eb47cd81eb0c7a50bc96f824f062a31341628439135246345248e171c260e0c6668d3e935335f4a429455115e26a41bb949128ee3dc456a8bf91e9e204c40883310252177c52686bf14c931361bb949128ee35f4a42957d15aa2c545fc877b19a90c5643386e52012130a139c2732652190c7cd427386ee52444328ec52a661e4c6698f9d077210d4a3b887d024e3dc49d094850f9a4b7c7cd820903d618f4080942f04e6277c33d86b71b4636b467b8a35100e204c4088f9119ca2b5458a85df1e3a3132139c33b0f26334c355827325b2128414d841d2a2a4512139c067086a1e4c669862b0c5a3cdc36591750a3a046c04f8675003218546d183150a7e28ec520884d1c26230440284c90eb209cc3b04cf786ee5244a3b88651d8a54cc3c98f71290a27544e98d0719ca3d0c9d48f1d14b233dc66994a0a8df2194a4b8ec59d8a191c7cd4ec59d8a3aeaa2ad48500de01c40398cf69d8b51fc7cd88651ee20ddca489489144a341ca2a8c75004e277c33d863b1b4651bc762942f1f3a107c19a8abb23f630b465e85a703361ab255dcf6b1e6e2aea78ec47f1e3952a621c868f0dd9522622b8238a8ff4ca43208f9aa8ab21f442d837710ca229a89fc52b227d) (ReplayFast.packedGroup 6 0x3e061df805100e6014c038804f00de2a0407a822f0efe1faa66dccdb1e33227c58e4cdb85ae07d4576805100e6014c038804f00de04a44c18ac319af229457c4ac3886a0edc544ca8926b5260e039807100de014c02787cd099a1c247ea41f583ea2c644c181f5113e2c620fac1f5078a336c57c41f583ea51dc58080c719b62be456180eb29492b0e42d809500e601c40378053012e013c0288ae5223603d466189f101ee28b447d813283eb216c04c8cd70eee1dfc5868709223607d43a387f707ae0f343e687f523662be45788b1d15862bd266bc2d719ae2c741b88dcf883e116c57c8f1926b5335e028807300a601c4027806f0252217c5128d0706e2107c6e1886b19ae2c3231bcb0107ff18ec58442d78c6e0b5c1ff93f51632336e58486410c8e18ec57e8dcf15c90ffe38883ff1632336c58687e3268e3a147c04cdb81322be41ff8b19078a02543bf863728f227c21ffc3ff05ae260e0128b1c85af0b5c4c190771619260e57683ff163a18dc7f782472526336c57c84351305336e31b8fef048e4a4c4988a2b28fe336a4c1c93113060edc9ad547f877e4262949c22f0132025413e83b7077e2be466dc8a516310b5e3888a2919b6091416b8e9499b728a43f193e69003228c57c47eb90be336c85643ffa8fe2c3438886370fd61d14a428801252656aa0b7d0c102de0ffcac854858c6e51fc58687110fd643045148e94a8ff227c58c877f11462be41e286370132025442f9479945624c41428775848e3fba31bc6370eea4c9658483c507920efc57c8ae515da190431d8afd1b9f508c58046378c6e1dd63c58b188c6f1e143bb8099012a373c515893120820a148568637048e08845788775160218fca3b84af15c91dd638885330eea18bc08d93249b9f0144029806f00e201cc0278785213203d231bc7850eee026404a9041050a091c6e78c6f067251e4580863718c22bf2a3cc71126af14e43ba862b26ae18ba6e7c3750eee1e148209477160252940758cc31b9e3102a3bc6370c7e2bf40758ae4a8df304ca2195bea8cf012488b46cf8e161b3a97bcaa3077e4bdaa32c0850c2547ce19991f2849739b41258d590b7e14929a3c71120bd3d567aa86850d06235a7aac86d10d210e43ec88d68e731ce42bd83429a67191c5ee4d2b8c8a2cd268dd4f70c6532fe3858e84987b04640624aa3808e393241fcbc10d022f7a3b9c6f517a10f0656c8a93187909c6385881b0f89011e0138d07085621b40238f5112b6165c3e6827112a20c841e08cdf0d0a2b245418773197e088416188d3237a41e444e8bed175a409468d829120951dce2158d0710da009c41f8fc5093b0d1c1df8ace878321940138d07085621b4670883f1f8a19d45ee877307420ea41dd83c117023e2c599849d1a5618ec3834773804e341c215886d12a20c847aa8358808f009c41f827112ce2544683842b10ca0c840238be514fe2f745518f2712b621b486a8dc30b2e1a2445788d711a6251449e88ed113a3e2c1dd8da506b21ca43b9885f1a664d1a023c027107e09c4683842b12b621b486a8cdf0b2e3f143428ac91506234c0239455913a2eb2023c95108560c841dd8da50e46011a41fc89928aa012c683842b10ca20fa610cc2128ab012c93c542f91320122a14c0f319c13d564328f5519c1506e4528bac9843341c2158c20a80346c430753e78e223a529eccd5516113c6678c898084e34f640258270a7b3341c2158cdf16114f3634286eca73f0ccc1bd8a8d20354a2628492330c2949e60138048a4eb0d0c20d524d80923042156c60d055947fe5e58bf5009250a28e5d46720ca19c263cc17118f14446429865aa08715442ac8533001904766208cc303a60472770c33327991696616860f0c2a2a9c026808500da14ac2d24ed583620312747d311036138263c2800c9abf35b48ff4d318df634961968914990b215c18e8c84907f20fc4368c1282cb069c0d181650af60312689d5232a0e0e62685c0df0c2933ae0118719240533a63ea9478961f0b540d1806c95bf05cc33895450e71255e4408957110524ae126881308fa3b5221fc7d9125610fa2a6c7e30a9927e669892788a9b1c2c2a64957a7ce200a3c1c9f91775150e2a181428a9b1d1c514874524ea1f22290c33910b105be38590c10fd64ebc3a291b10a2a142c0478b0f24050126024879102de2ddc29085171e9a2b7c8ed89330ab23a3c2f18d048a4301240b78b770f2235c4a45416f9a4a227c609804916ba0edc0b78ce91682493418f8e091dc22a8468580f282df227c6098bf502de14845c7416f9e9a145c44f8c13086a1e4458192fd16821e0c2aa86150ab2031c2ed85e1108a357c747870f0a7a088461186cb06be19d4358895713b23e42024cb5d17fe15345bb816f180e1dec68988a51772227c3c98c1300923a34026904319d6514a821cc1317fe31d49214ceb8f263a345bb8bb9113e304c21a83b70ef608bc4aa84f9239e28ec43686751c4a20fa4aac33b0c2a15648b185e11cde0cfc2518018809310d45ff8c070dea2d743bd822f171e2bbc675895509f224c464590431b82012428e85549a272d745ff854d16ee05bc6898ae115362c84603877b17962fd407991cb1a4a417611783b7086a368c9218d6b14761f6c192832312a644448e7416f96ba2ffc2a68b7717ea22945dc889f1826))) (q (q (ReplayFast.packedGroup 6 0x1acc56442d785ae227c56c4385870a18de16b8ad8870b009c570863715920e144dd8a490c7e19a631e8aa48c7f3a3455888a513d22ae21c2c02715c22b2435d8637007600fc31388530c7a2a947468ab1114a2b8401e803b157235d423d83848c6f0b5c3c98ad88b971c3c3868d0a85030a04265cac105af18ec56442818f0a1c242998d4d0a9e172c88f421f86523a220facb93174646245cb41639fb22daa094c2ab054605b40b1857100d9026e045808d1dd6472204cc9151ac1025e44f8be4812b18f45e640738a663e72038c7151a1501be6b686170a32144487a945680a7059c036404f809e2ba2028d57101c9013e0948b19264a260c037807100a201cc027805303ea38740948b190efa026404a809701362c7442f8a2b145e24c44608285048e093c578821f100a201c58a828115f24d6c26382d7083e10942368aed15ea0ccc7248a01073e53dc38b8e8a85030a0457281291632132c31f8b008997260c037807100a201cc027805303ea387410f8807162a201404c809502522c643be809b163a217c5158931050a093c578824709960f2c576904125ee1f8c3858af5067612445008ee90f864cf41cf8119055215dc00c44cb85022b94037807100a201cc027805303ea387404c809502522c643be809b163a217c5158931050a093c5788247145a23ec3f58221012e0ffc57a92f715da0ccc1cb839b01ee04cc06384ca87ff0cec972428180de01c40288073009e014c0fa8e1d013202540948b190efa026c58e885f145624c4142824f15e2091c51788c1012e0a042638af907a20ffc580837b153a2bb497b8af487ff260c0948b1900de01c40288073009e014c0fa8e1d0efa217c5118ce527b20a06037807100a201cc027805303ea387404c809502522c643be809b163a217c5158931050a093c5788247145e230423682810c6d087e0948b1907fe087a140c37b269619a4576421f960201bc038805100e6013c02981f51c3a026404a812916321df44c1885f145624c4142824f15e23aac358824719161fac110862b0c5a1474295852f02361d646de80e502322b6c3798b15054e087a04dcb0900de01c40288073009e014c0fa8e1d02522c643be809b126248f204dc1291632026c576806f00e20144039804f00a607d470e877d1b9e01bc038805100e6013c02981f51c3a026404a812916321df4142824f15e20ccc85682211001026e037807100a201cc027805303ea38740948b190efa025c04d8347158628ac5168a2f12622764460904105021fd457888a315f22c249ad841f10f619d437886470c761ac47dd8ae4958704a458c806f00e20144039804f00a607d470e8a898efa217a4c1cb211306225458e498382522c64590806f00e20144039804f00a607d470e877d13062a2442f4983964204a458c898315130f149fa498393062bb451788c1145624c4590806f00e20144039804f00a607d470e812916321df404c8095012e0a14123824f15e20ccc5448af9098e11b41cb83cd2b4d2a261998b22930728bc4608b2102522c641df82d727e920061b583cd2b4904a60948f188cd32be416bc43526b504a60948cd6850301bc038805100e6013c02981f51c3a026404a83a50cd104a667f828115da07d4094935b2b02107c212846d15ea0b5c578847b11322c8216bc3351baa401c1068265011e0be4775412985022bb4037807100a201cc027805303ea387404c8095130225f44598ce505ae1ddc3bd8b0d11322c840948cd304422bc4127827c825301bc038805100e6013c02981f51c3a40140948cd31af62bc216bc8b315da01bc038805100e6013c02981f51c3a026404a8285049e520c578428180de01c40288073009e014c0fa8e1d068e0edc21a935b130222cc14080f50ef64102140c435076e4d6c4bf8d0710ca07d4121cda30cea308ca1441f580e601c40378053009e014416b812903ea0c74140880115da2bf457c82431632227c58e843515864d6c4c1898104423c8a121c80115da2bf457c82810486336c7c09079163a1f3421a8a8899b720045768afd15f20a040fa831d0442336c58e84351a8a4d6a66dc80103ea090c3c08857112a2c24104863b15ea2c044f98f708487200457681f500a201cc0298071009e01bc16b824302512bf64008aed03ea0144039805300e2013c03782d70252229458c8afd048703d49498b1d1f0208441214afd90022bb44528b1903ea215c3c08d8d04224084285834315ea22740258b20900307d4266c78918650a060fa82811d4a2c62140c3bf07662bb41998af083eb0a0458e8afd099a2c640fa822100a2014c037807100e6013c07a877f0fd60f14400428180a2014c037807100e6013c57e80f5099a2c643bf81f504420b5c0948099012a222c4f5892f0502091c9648fd4899b0b5c028805300de01c4039804f15fa04a444f8b1d099a227c58e88a5004a2be45618aec95fb07d466d8afd16321e143848f970ee2416c4128fa50c6e046c3174afd8f0a1c249aa8afd133e2c0431a8b089fab026404a90ad05020e841d983c5048e2bc457c849b072d336e2998b0116124d5431a8afc83eb0144039805300e2013c03782d7025207d45768cdb16323f5458e929320ee2c329fac89d15f14a4e1df822f0efe2bcc6a890aca0ef336c58c87811b1b363428b94a49fab336c58c81f515da) (ReplayFast.packedGroup 6 0x1214894911d22c217047f2807d016202bc49e89891dca0ff415b90d68073228c42d8027000e0a0401e83d703e607c47b285530d5e1474299852b0a5e0ce400c831709aa04fc06e91e125a6217c5158a23191633946e0875b0bc6410c2d48c89109a00e48f7475ba38601b411b836a89ab001c295833907ae13541b646af9eca154c35785e30aae04ee09d862e8d5f07cca1183d723861abc03686d306e608dc317813b21be06c47d885548da704d431746699b1218c409a836c8aa707c431f855325b218aa2a9c335088a0f5c2498cbd1dfa0a6c15482a523ca0db40b985e3027e38042a9463f866a1114295852f0032124c65e8efd054a05ca31bc21301ba1c3412044cb81ba0db2233c85b21323072003c85b182e03ac003838488b7124c77e82f309ad0e1601f93b88503116c140867523f61b4a140cb8308b62e3401e83850dda107c2338280870b2d143bb877d0efe0e1222dcb8308b6119e01f909c88b7116c140cb832772427201ec281007a0ecc9a74385970a06545c34281807a0ecc5c1942326d500f601e8b51227600fe19c80eb18c100f69b7949e80771c542998d830ee100e64028c44800f387c8e1400580722b642658ac9007e001c01d8ab900722b640028ad10c8e2a94a11903d1f9d001e01c8ad900762ae401f800515a200f45118c511592119c5608647154a508c81e8006807b2aa4140803915b21dfc01e8acc850300e442f8ad8807b00fc002935515a100ee01c8ad90c6e2ac41408ac9007a00ec3238aa51fc611ec570800515a20e14560882123a50a0601c8ad9155200fc0028ad11d6228bc4f88acd0a2e0a0231bcac900722b642338ac1000a2b44323903d1549119e01c8636870b00e449442d79c66416c98941958e1230cc3fb92292ab100fe55e8385007306544db8039158200ec01f82d715c2009c56285ed0c7e189a16bc00515a23a8c1d08ac9032a26dc628878b00722b0401e803b007e1aec313863d10a62a941c08e8d156106560ca8ab900722b04564800515a21e2c8ef8668832b28d401c8ac1000a2b4401e803b032a2ac4564863d154a41fc556831f07460e0470b8a4905ae27a457042d7804e224c5628d7715b906560028ad10f1600e45608e8d154a18f45644039913e2b74452800515a200943c3853310c61e746c8862f0e261c5408c83de80131c244cf4005832a00e4556800915b200145608ac90c82191c55e9423154906560048ad9032a2ae40048ad905ae2ac41d7875e85af119c56e88951592002456c8039155a119c56e87eb159a1fd416b8ab5248e35b43ad42d780122b8456c8aa90efa1fac5668039155a0ccc55c803f08ea49dc16b47eb9572002456c803d007e3b2c1e28aa88eb7190455e446788ce1d6c55e475f80122b6401e803b10be28ac5118c8b18a24ab4839475b80120e12233c00915b2219455c8039155a0014560803d007600fc3ad8ecb159a119c5118c510ebe2ac491d8ab504863a2a3afc00915b200fc01e8ecb159a119c5158c8b00722ab4554877d20e61bcc75a475b95722b641e383af154a2ac419e94152061119e01c8aad00122b6442f877707b34a14121c517024a185201cc00915b200e45708027158a227444a8ac915722b7433d83bb1b4628ec69c8242870b2b643208ac88073002456c8039077e2aa201cc0391572002456c803d007e3b2c56688a315ba090c5128a2b14462a8c6458c51156a34fc7b4833b05af16d456a424380122b6442f81958efa2aa201ccac9007e00f40048ad907763b2c56684bb10fa229c01c8ab11ed20c7c4ae89611c2e25446458a491a7e48843208ad5158a2af434d8194807321f40048ad90776002456c8347155208243be8ab510be27cc51586f3191641ca004c24300122b344528ab9007a00e401f83851ab227d449782831551090e44c8ae100122b3401e803f155a229455c8ac90486201c56a82d71ab20e163bd8aa885af2b843a7803d007627d46458eb114960b5c55a8de524c62b1471f8ab085af0cd40028ac10e9e45e442c871705ae2b1435b9221110a2ac423681191a310b5e0798d0102e6021434c95172579090e44f8add0dea1d3c01e803f0ec227bc6458a4b1d06220c440810108da1ac435b8ac501e618243ad8ad480eb31941558466801301d4004889f114a21f401e803f0f1a082408082431a7e2b543f182c7200a28a438587c909da509a121caad15722b743a789ef1a0e090a004c009113e2b72004c00900eb2264570400995921d3c0048ac501e649fc5528c5b007a00ec01f886319a60e841ec8ab1157211ec1c189611c2e322c4c08d3f224e2b5474b8100801300f401d878d10c6334c1d083d915622ae423d8f34800b001457088990c6d001e7b48aac800b0b5c1c28ac50bda00f401d803f0d82189c4de8c8b1a7e2b540028ad90ef22b3438587e31d0a4152002c03f007a0e1456285ed00761b0431389bd191634fc4dc89871a0e01d40048007000a2944564889f15ba19ec32c865b0ebe3c3443687db0fb2060c54f475f870a2b142f6803b007e1b0431389bd19162b2444f8add007a34fc4dc89871a0e294440042d7870a2b142f6803d007600fc16b8add0c7e189c4dc89bd130e322c6ac875d0ebe2b3437986fd100a2b543f187ea9003013c33d8f0d10da196432d82c50b1e060c8de47eb95921f0c33d93308c7f)) (q (ReplayFast.packedGroup 6 0x303c7e2844316e52bb67e78b591bce2e2a574c23b1acd2b9631e8bdc95c70a840364ae1a06e257256eca050f892b6e31f85ac95b310cca8e47738ee62f4a513c9c71476292432d86591ef2289a56ac629093d292e4f78c8b1a0e292c90c89c915a3154c24f483f907e07d20d4c1a917ed087e53d8bd9020e2d9a002c005043d013e0278f548783013c1e04acd809e46f2564c04f1fb92b160278ce88f4b001402787a49213013c484436f800a013c1b74ac3809e001482e4ac1800a432a55ec04f000a4ba255cc04f000a50aa172c04f000a0b9255ac005262d25de002804f12ed2ac6027800528792ab602780051d8d26c6002804f13610afe0278005057d2aa6002804f26b92a96027800519a909be002804f04dd2a86027800521a12a7e0278f8e953b00140278cc094b7013c0029216803b013c002801c94a30014027910e820f0014027810683cb001402781e4944f013c7354a15809e001457149c3809e289a48fc04f123d045e02781168207013c08149bd800a37324dcc0051fe526de0028fec935f013c8224331800a013c1984031800a013c018499f800a4db24c1c04f000a42924b0c04f229d24be0278f1492530014a22491b800a246a097c005009e04ba47dc04f000a4eda472c04f000a367a240c04f000a120246fc005009e3fc246dc0051975235e002804f14b5053e0278005029d235602792d091a7013c96748d1800a013c90448cf809e001495848c3800a013c7f348b7800a013c7f448b5800a412a458c005218522be00290508d0f013c34348ad800a4322454c005009e44b229ac005009e14d23f5c04f000a3fda34ac04f0d291dc60028e208ebf00140278fe480230014008475b800a22d2369c005115919a6002804f202518fe00288b08c5300144544603800a013c61d45ad800a013c46f4553809e001446d4551800a013c4724547800a013c46a407d800a013c03e451b809e22da26ac04f11ad016e027805a89a3013c46944cb809e22ba24fc04f119d116e0278e4488b3013c00288d086e700140278d9c8627013c61f40fd81fa0bde5d68c2717510a06027800514f62d9c5a68ba917b24d745bf41f5809e00145b68b851cb62a1c5d78b5313862ff20d4cb6f16aa2c44602414b888a428a0a2d2b710d104ee0d78e9c826b351c5d04061a996301a01ecc111742300c5fd8b8b0dea3f8201cc7cb0b9e1682006d1eb29b5001e0039423007a228c0068039083e04d401c91c3007a0a04003942311460034222845900c2145435387770bc624cc16387f70a9e16b4386852f0b09018620f8060826b3384376940880c301843c485a880c33384969885f144a341c43681f517ce2f246028bfd064e179c7ed4039800e0f5c03080390a5604ea01cc3d700c20dcc01c80070c5e04dc09a813b86720daa09ac5070aa2166c8534061807201ac1eb8061048204d438687f6826b0ce4265406187ae3d8201cc00d000e00e444e8135028a01840f886e102763f0a030c135000e18bc0a28135000e003401c889d1146508c35383d702261b847e185c90bae04dc2a78373029601b403081a923c2142ca7b414b87ae0dcc16892a31099051609a862b000d04d6003800d00722274140803d07ae1474299852b0a5e05140a581f300da18b409a81b1046e0dca0a5c61b07ae049c35791e109aa18b4089801909260c5c26b414587ae1b8431481f103aa051426b80e71cbd01869188240807300e40f9806d113a0c643c78789007a001ca11877710be288c6728a2b1916289400681f103e60a041eb81271086134441e80610cd21ac437085cf05ee0b2c3e393a10626052c8f74313864e3de4550898885ef1b4c1b9414b883205260e5862e80c320f43c787890c36147429784d5003226bc14d803b84ce0c1201cc00707ae00e4295852f0a8e1abc0a4814b0226039c00c806d062608dc26b884305ed00e63bb8007284600f442f8a2319ca18ac1eb86b100723dac24f918e8073463c23693e2801b216c7b28007004e00e42a991c3001a1dc4a118281007a0f5c28d801900760c746c4862f0d6203dc18b84d708da0dfc70b8a49110a47fa01dc3d70072154c8e18007114600343b8803b0d5e146c00c845b284600f431586b10b520c5c26b846d06060184981806c80c3009c03391370d9201843388e0709ea4c2c969885f144a288c6838ce5110a1d6a28dc6cd0c5500ee00388a3004e00e42a991c3001a1dc4a11861b050200f41eb8127004607ec19b91e10076146c2a7863f0c061d7a3b8c11319e91d7e969885f144631446728a2b1916289468391ef027e1d6e63a93e5216d18fe63c845b0bc20062006c027000e186c140803d07ae049c42d851d0a6614ac00683390d5e478426a8c790c7d154e01c85528d5f03740d881448aa701ac00383d710b63d942f18553088a0cd463c845b0c7e4b642a785a72a95154e003885b1eca154c2d4c8c30a66285431787150361154e2f1885b1eca009c003861b050200f41eb81270aa605142d4854f0a3a14ac74784d48b5301a486f859d0b4e19c22a9c5e310b63d94013861b024e154c26a851d0aae04dc317455380d601a449987f70a2a18dc3a644d5809e0014969885f144a28ac5118c8b19ca31446e084d5064e31147bc8485027e45842e0800b1fc913565ce8b9b20322d1a09fc04f000a259c1938c451ef2) (ReplayFast.packedGroup 6 0x10d41af90e3018e1cc427c9472895f47ec8709381007e03ac88184af152218540d382370a2601b24edc6b70d623f345999031170124fe3208bdc80eb1c6403a47dd9132025239dc199067d0cc6117831f074a0d5c50c89510fb62ad204bc33506da0dac5028f3f013603c40cb801f0042037204acbdd012a0404104809728b62cca04bc0490e762f7c42d809717ce00945f0809502022d3c53f88a51756402c02c892b0786035e53a86bd0d7e1a343478ad0812b2294024885b012e2f9c39d8bdf01ae2ef45a78bab06622da411783b7086a1f7404a8be313be1bdc49f8dc28fbb2eac39d8bdf169e29fc5c088031559025631083d51666025424bc33b1eda4d1c71b917b0a5e1b2c08c86e10116128c66243318092035c5de885b012e2f9c5d5873b004a2f841988be30c420f6c90389da86632d3c39d8bdf100e2cc41c38b8081af216c04b8ef300922f9c2fc8ce115ca2e0439d8bdf169e29fc4528bab10062aa41d58b69092e2f8437a877b014624ac1c387dd100e20445528be30662107c21284391492291c08084d1136a385c019845511da31cc9708a51024e035c429860a99ab1dec82b8ab495cb34348e248bba522220a39dc73b114a2eaa39dd42f06c312ec53f889f17ce2d3c1b0878d0e7622ec3b28b69042e3a345c04217a2ee26c44418247100a085a45dc78d06c22d3c44f8be717c235c47468ae516d11cee746880286c3335c9aa8cd7113e21f43c68b3317ba07ac5a783c317ce2f841b08b69086a08240808ae5067622ec5f1957d08da3354387873b19b2336e51492388e771c3438789330e76038c0b3861700ba105a66ac78d25092b9625d8a7f1702200c12789b086c32f8425d878d19a62e044018ae5179a218c66a885706720d848b94cd5969e093c1e18cd51c2e384c1c180f70b6a18bc5f1851d1a7d3356524918d19a9335e5998bbd0c862f7266ac5b517c533160e79016998354141a14cbb866a450236ec08f01161b7222fc1a508be0db264ec5ad124a095263cc3b118e53186172849e98b743346208cc30f12208c6fc4c3f980a2fb459c8b5520162ec261dcb2d166a2ca459c8b231665171e072811923d914f628b85550ab2171c29e9284911b12b4446888f0bb1309e1ed9380983b266424f406580ca1b82608c0e5073d2c8e1278748953701ac64e4a8f86664842050c08f10b2028476e4a7d8a220d0a439d41316cd1ff6389957e8ff71a8c3fd8513289116c65f886b10d6e37d45f245899f2216242d884cb025d1d269108e1914f909d644c82748e7f1c243a4456f9a0a12e2256c4ab095913d607681251a2201b21b4c3690e950dde5ae8de5168d0b663c78cd884bb074c6cb422b96d247c45cb41f182e6472a0e4c70d0e1e03720b2c33b03920062077c22b08763b4a066ca9b1516201c547408d811605c40b2802303e2023419a933f03aa19cc27a8858811b07c40b2802302e2023434d80cd0cda472c2b78b2325da1ff443d408d83e203bc0b280230e7e05c4045802705b20f7404686b103aa4d4c99f8857063a09745238d0706ee19d449d85090ae90976013804927522204131878719e50236045817103e20b641ee802701de1cfc0b28023011a19b4339825d0cea381c27a89f310b20c742ba8027127628d46728273009218540638c11037a0bdc10f89e910e62daa608c02700924ea43c391188aeb01249d28b751a822edc5c68bfd110a0e8c524861512a6031ca55835a87bb4b642ba42d9804e03bc45341f182ca38b42bd8717019a4af4151944705b201920e4c4a3267d03be0b2802302e21254a4a8c1d03920f740f880ee87bb1254a4a8171039219b434c8dd12ae60b2460e808d0ce6381c22381650046075c26b80ef027218520e4cc1d02ca008c0b881c906ef472c30741c982ca008c60e9353092a05c4045933f10ae525439f86750d364af434e86990562111c6e882c90142072426b86b106ee1e248e6437787420ddc1ee928886ef009c25d8c2706ee30cc6088b8b17f6300c5b98ac116b130ce96988aa984f303c8ea8ddc983b12540b281710af6033494792bd0546374249dc27310d105960b881650cda1a6cab98027068643bc24a893b114d2c866088bff19c6301a49dc17102ca19b434d9573004e0d0c877849512760a8c04d844d083e128c0e8846d0cea012476d9179018a031c06f827510da28d46728885037a0bdc10f890713d22daa0b2c93b068607540e981a102ca033249dc343011a24ec0ea81a102e254aa58ecc0f1b862fea39fcb1d0e7e2c8460e416582e2105c8778573192a05940364b2196421f8c62e851f05464af2590c5110e1a008c58e873f02e2022c99f8335164255cc591c02301164af415780cd0c2e01942b792ed03464bcc2354b1d82e2022c9ce8b1d257a55cc06681d51646185c60e856f0af601b415781a300c930769ce94271ca12c8e288942726e92c760b88b1d0a220d0ca138e3521dd2c769ce8171163a43bc42b8335164350c43a582d91cfd2c760ea879116391cfe590861502e20754ab981d10e7e38d428887e3068655440624b2182e2075433695730c1a382458ec08d1f4e558c386893a963305cc3384b1581ca08dc586c3cd2b0a47b2584ccc523c60a8c0b98f3e960304d448a4afd8fae1f5424f4af997e22f5c9cd86b3004e2f9257ac6610cba22d433e84d095e3)))) (q (q (q (ReplayFast.packedGroup 6 0x404091ce5d0096058a05cc045024627cc046829510c2210c9e587870c2a4ef468680b8852b009c17b8049008a252409188970d623a340268863079e058c355806725120a549dd8ca102e6479a14ad3a30a7a4e4c139829482470bdc0138049008a25240de8123274600940b1878700920bdc44b86092a6a1cfa304c3a3063e10d423d939304e62ab401580368247009c02482f7037a11ec02289490e7202343588807231a291c3049393273a261461383351d16048c3868125297d26160de82f702c645dc44b4949811a1ac4824924122f201ac3f482a30d9231ec70587c7161205cc33a857902c643bc6d1801908da28ec19f8e17037a261448380f7289d232e5f686b317a5225e5a886b316991ce65f78bd50d671aec3598049004e1f72233c3d72a9906ee34d801b02d61ce48784137988214cc36890be81330b2c768405190b606ec5698fb9026e18ec5418ad71836305c02884d90a1202642a28beb0c2a031c233461d90a20c8c19287310022568a233c22f0efe0efc2338773144a2144191832513ca29e439886290b2a262c280409990b6305c0288509154e1f347dc885b03762b4c09b863b12663cbc5f5939917dd014642d8c1700a2026444b86750c3a145c5538932912f1a946a1409980a219d442d81bb15a63ee41df81370c762b5c60b8099063a21448c3854517d61dfc117861d0d4a05ec685846709f23a7a30ecfb910b606ec56981370c762fac117877f077e2a0c56b812722e21bb44558467087a10ec21a87d91456135426589311296231c814417b8d463b4434d92ed02f635a22a2c5170b963a1204cc0511f72216c0dd8ad3026e18ec5418ad7024e306c60b85450c3a2fbc04c9171112e1ba45f548978dee2bcc4f189eb122a33bc2f888ca81331a6c5ee85ed0c2a13e428b8beb0efe08bc37b80988c3b01447dc885b03762b4c09b863b15ae305c30e8ed10d36228c2578bdd175a17b468584f90a2e2fac3bf822f112e1bcc04c489797ba4b545cc91a3112a2fd230ec0511f72216c0dd8ad3026e18ec56b8c1b182e45c444b861d0f762faa30ec0a5077e2a0c093861d119708bc3bf83bf06b60d5c0c6843b086a036447488ef11b62524465851b00521f648138d510e5d225e1df87191d0a2fac117861d06ae2abc20f8b9922de31b4664819b0cce4ca230ec951144a42622a2c85b03762b4c7dc81370c762b5c60b80c701d2151406f44af8d463b4434d82a119d5014642d8ad7182e12bc06f885b15ae305c07480c71f7206ec56981370c7601445c1831f0a8b18743b9854517d51dce1df8a7a8c3b0efc379870f0e2a2fac969822f1989014642d81bb15a63ee41df81370c762b5c60b80510ee62fb43be885f144a279430e870f0c1e42145f5461d90b606ec5698fb9077e04dc31d8ad7182e01443b98bed0efa217c51280e9018e18740138bdd0bda225c8c38b99204a324c2158bef083e006c8b84897826e18ec42d8c1700a2187401381bb15a63ee41df8ad70ee62fb43be885f144a254468380c7094a2254a7d91711e1e107c1af886b10da08bc3e68e851ea1187642d81bb15a63ee41df81370c762b5c3b98bed0efa217c5118ce51456322c60b80e9222e08245cc889708da53ec1238dd317de3cbc7cf95031d0a201430e8d5b17d5225e8c6888317de20147cf47738e2a097ca7d92c91b0e53b4a7a44af90b6184c60b426b84d6557c40f87c4837704dc31d8b5110b6305c56b84af10b6305c56b91fb10b62b5c60b80eb0c2a19d409b863b10b62b5c0038c29182e03ac01f84f90a2e144c2848beb0efe06ec8b890f503de3b441b892b305960884a9f86f30dee480c5f741bb97d61dfc23386ed1156289420f87cd1f3627941b88221140a1cc487c86f31d2a2fb209bc85b15ae305c09b81bb15a647ec01f800701d6185433a8ba909f2145c289850917a2225c5ec8b4d1cb21dcc51282211a0e46cc8d4477397a22dfc5d483af0efe119c51289e50e621dcc6378f40912f2f44075861509f247ec87a81ef1da20dc4959822105962d3472c877f144a279439886f324063d020ddcb7f068e0c7c1d487bb17a22d34572877f045e031c76981bb17b207bc5988613198a3b4435286f31e821fc496a8b950412108444b41bb824e2dfc5e7831f07521eec5a68bd115ca06ec2338a2319ca28944c389e50efe08bc769841f018e4bdc5798435172a2f545d48711103222745988613198a04845ed85090cea4af44278343154906ee5e88bd30ee6093c0dd4cd789aa252a0ddc3a90ef2217c5118c511456322c18f875d19c60df473b8f210b7e06ec32688f50b59331699d885e994314c48294b3196fe0c7c1d487bb17a218540638ae5969a29ee3bf822f19d91eee28b85cb1f5904de42d8c1715ae049c2578ad30f76145c9aa878f0c2a4a1429e88570e1e050409b91ec8f772d345e88a7b11462ea472c8a2512a229745ca88950676288c6728a25130e25444f28bd1045e1dfc1df8bcf17b61eec3f28c6f17a61dcc87c903309f2214c3078ca10cea21e4552d14917991eee5ed8a2512a227945e8822f0efe0efc5ea8f4114f21cc481987cd09f2214c3078ca10cea2f347e587ba94f72f44117877f077e29ec5e78bd925ee217c5ca8a2514560cec4f28d0712a224c4a1c8a7517aa31bc5e987731b7243e48198323064a3c9c550903494eb) (ReplayFast.packedGroup 6 0x455c2dd81b70dea180c48b88ff0166057402b817f0eeb27ac3784275914a067409e80c103f201242fc80f30fba21943449189083e09d431a82810a470f6c04b42758bf204f473d419d914a04f406085f91cf6012443286891626067209ec0c103f21e4c02485f901e61f7435b813d0e3a22947a683a104ea35c4291854d2751148e35b85e70d1229245238e171a0e261c43491890cb2196c162858f03061d942918bb114e62d8c99088008a471adc21a847b14ce2d0c5b78c731002148c268476596be368c5bd427581823a4c432813d114a3d341ef80c103f20e8402485f901e61f7435b868904ea04047c68ec3187e48741938a49165a2d2470b8c7884eb1c7435b85e70d120cd413a8a471a0e261c43491890cb2196c32182c50b1e060c52f8b25159a134461d85238aca001213ac5b5275104f606081f904ea4e5406081f904ea42cc06081f904ea01242fc80f30fba1adc2f386f5027a22942918fe102023ce49109223148e09cc6838c9908a9148e06081f904ea3a4a09ec0c103f201242fc80f30fba229409e912a84eb1e4c02485f901e61f7435b85e710ca1a244528d71035220fc4ee86f504ea204c4088523005629cc535890714cd148e37a86890d6e27742f38523110a3d8c3b291891476245c18f8b4516f61dec56147658dea10d421d8b7b16920c7c1d2822f13122ad2291c6b70bce1a245248a47122e341c4c3831d10d246247c3865b058a107c0a68183082e32f426584b70356180a13ac6b71b5a220420f8a49148e245c4c3831d0cb6053420b8cbd1efa12da0fcc8a50f1617e49d380c1009221942fc8689160e067631a8280827b04f479c4009801203cc3b28872827b1a246d18a1f1d2503062fc879301822294431813d25fa067400480f30f3a14cc9b9419d8f26229409e8b5110c60f3c5b583d5191e2cd497e8bad0bf21f7478b85e7119a28ec4da89530c163b0427c8221045e148c6b28bea827b1e4c06088630742226402488a5175a2a0c2fc8b8308f604f45b58b0723b603cc5f68b5125561f7478b819d10a207e413a8beb218e2c1444142758bf21c743bd892b070e01649b9843f102214745258d5883f32e0c0ce8327020204f47458b6a833b17e43c98899027a2dac58380f30fba179c78b8b5117da35c459a8049114a2eb45c1847b18f2257468389891ebe1bcc745413d8f26030444c8049114a2eb45c1847b10c60e8454185f9063e26c4955813d19450306a8c85f9018203cc78b8793150606744528e8d0c422eb45c183db16a22aa45b5419d8bf239ea060cbcf01821f749c5907f114a2dac5d68899009245b423d8ce7170503062fc8163004e01140248b0702022dac6108a47114a02561c48bac80bf06740fc401784ea2cfc02f8017012a22643588c412749017e04a805f1b2251c200bcbf300be2f2468a8275167e229444c8c13176e017c04a8b0716ea005c9a380c12b0e3f7c5c6427597e6017c778409580be2f2483d8275068e017c079889917e6372c5e480950bce005c5fe8c050dea304c9eb8775122e190c7fd8a49167e302c44288a51a820f547c447758eea09d63c98b7519a622946b882748eeb1e4c02f94b3063e3c02303d0f90c0e2a722bac16d082d0e3e4e48f430c05017e2ba8bf31132304c1c78c0500be2cfc00b8bfd0c7a2f645ad804d0f261dd43bd8cd327ae52ac4e78c0b28863c0c52488f91c26570465a8d5a94f70cec712808d1eda466495e924122f63cbc15181730f8e0cfc2bc8018939f0cec3c98cd3114a013424b89551eda38948bd860d023252fa3bac01717fa22643c98cd329560e3c6028b5b0ef6017c3588dcb0c5618b436591750a3a46648bd906328de18544f784f9139d0e6e46b849e871f1e1c02f804d0eea2e341cd838f10c527ae2d98948930b236c39849498aa642d23bac3750aeb229402f827487372f6402f8f5686c3140439840818ba60e6c0ea808080bf34343c98b8d16b6005c5fe889923be218c6a083a107b62dd402f8bd906c236446024361863e0d8202fcb8d10c60f6c5ba831f002e0e8444c91df1a822d6c5fe805f180a0d865708c7280bf218c1ed889918262e3400b91df074208245d18b5b176e35045ba831f17e6017c5f3861b274a4eec2ba8e4b09d603dc1a180df297d017e59192010e9230143ba9586802f2fcc1b08b03167e017c77840098f22002400b405f9132017c452879106c22c0ca0e886325fa2fcc60993550a2e308c9c493c10ab219d4a2186cb0bb62a521b0c791113222945c68d4104ea0d8444bc51706cf172c942436196262dd418f8b5b1132304c5f9805f114a2edc3c8886307422f241048ba3008a0d846e58b230bce3f7c60286f31945017e02f8367160649f21b3cc051132304c5c6927d16260d9c7a68b5b16ea2edc1d0824f063e2fcc3a48be7002e212e05a89330a891cfe35686128e73369c69d923a8cdf0be43374609841a09921f0c027094e0aa48da884b0f8d0cde3868e8a852b1c342768744837b0cdc7504163914a02e605c88991f95048e0cc81ca819f033c06a8ad4817302e40808123037a0c9c01382f70092225c104802527463afc4ae8d0712ce11d435883e08247009c02480b90202058c39c8123004e524c104416385ee009c02480b9020211d42128295274646345238d071546370c0b1934d27250a5601380490172)) (q (ReplayFast.packedGroup 6 0x2b7e3ee8be50c762f72559c7dd00a22f924a7c943061d20a63ee8be5105218ec5e648298fba2f945cb8421077612ec559864710be19045998777177a2b7c4a78ce507122fa455d882923a62f843bc889717bd2b7e1908359018e1ba460a4ab3972e28945118aa319ca2f9c1c48a7d912a2fa2392c4fd0e4a001448a493f8fba24fc5f24a6b980e009c5f049c597be009c5ff49a9868244f22b5ca3b146a385c67288850ad51d968b18b0f08351c7e30786130a26038c03641bb8d3606ec1a18ade8aab0ce4743451f94fa321206bc6f51ab20bbc64e40418d06010205ac0b511322e3a05ac71f0aaa1d9428f8b8713522e145a280b5165229ac5c18793114a218c5bd8f5b07be016449580d70202481c65348778cea212430940d781ae402a2aac0b50a3e1d94121c04d0f223d3428b88a50a7a15541ef852b04864d9a28fc0b5113e1e1c5c68025114a3aca0ddc69b037621dc28f484ba1fa110a05ac7930eca02d4431476596fa030438fc89f171902d644f8b8d0eca02d433a884b156502d605a86130c1e227c5c689c50e3e24cc28c9384938b009c1ed8315138a4f7a572c5170b9527d66d18d5d15c91d9644f8b8d168a2e0453588a510c622645bd83a107b62e3c5af8b831c1e19ec3b28a3b146a254c672896d15ca27d41178b8493eb088c110889f171a2dec535900517124ea43849079195e1f340be8435243e36b440689f495cb10d46b58f1b06be214c191865b0cb236b40c085bb13e92ace44c886501822df44528b7b168a049c5c28b8f0c420e841ed8ab30eca10d41178a3b1ad623e44a9831d062a0d7c0638ae518de06a2572c22f18c643e2570c33318dd2b1e28c8d5e958733f430840b7ab3602da020c9c714760102560ccc711692afe129847706f918965118ce508f6349c6ba8a2b19161df4a1f820b291e0c242d68851065623d41bc86250209082e1e2877d049e217c6298fe2814f0ebc18f8a2512a20d6451788c11446314415d93ab1e921344053820a95530ebc23d8aa50dca35d2552ca4f118240023d1c7a31552300a3d1c34709764b4c3d189512b851e8e9698aa50f9a2fdc11783b70cea426455f8a25180a2794a7c887b083e438c1af87a30e612afe1db9099144a25444f2822f0cea2a2c21a87db06ae438c1af8323064a1cc4063818f14a213e430c8bc295530edc5fb867509762a2c44f8bed180a19ec346868f0fba009c6038b111552253c4a8895312ca25fc51d8c4321aa1f34139851b0a3e38948bd8903173a53c40529459211e057a554cbf7113e3014a6a8bc3086a08bc1db867520d60d7a552c67517ee08bc1db834709762a948748a3b157e2544512886b28c62aa255fc22f076e438c53c92431553300c44f8c04954b2fdc20f8435180a227c6018a790dce4e824e2c08d01d23cbc4e28c89248201b436480de9533039c0e48cae8cff157433f86589497288c6288ce5144a2c5c124813e948b211c26b4a1f96aa3c0c5ab4a03812201246d18a3b12a621944408d75068e08240809341086a1f7450f8a032189287e442846d2682273c18e833b14962912501c0491b4628fc4ec8881110a11fc7a180c1019a280c113805703d21dd2113c38f11d623fc6d18a3f13b228d44b68a3b12a6221423f8f43086a27d4005832302ba0d641ab865d01b2089c2c44a0394b2203460049f59b4628d44b6888508fe3d0c21a838f0b5a23fc45a865b02fe27d24e7c2cf0c26273c30a49f588861b2e192815c8d670064370862d1c622c2c30986151f2a32f2048c34701822e9c3c986b317522ec43658091175e2dec44c8b490ef627d24e7c5a70d5a066c63f40918a2e024494246cb81822e9c44c804910ca18845d6834707aa4bf45a482090202273c5d98a1f140628d46838ce5297a3c0c3bd86b1175e1b2c54ac70f13e5280e19d8793068e219449d88690a2e1f3430a8aa715fe4e7466c916302ca280c65e4a1f8cea559c7c549e78d1a2b1a359c621175a1acc1ea93828d6703045d38899176201245d686b31c9a040431083a10f260d1c5bd831f16920f7c4f3946d24a627d43bd8bae93cf03045d38bb11492291c70b8e131a0e2afc5d78c2313ce15124facbb10092012c0808b4901822e9c1a389f514962ebc198843b143d292e3c6925293eb2d245d8824f074a01245d98e611d5a1ac40b189f50c5a3ac49da4a1f874a2b024eec1df08fe55f2083d06b020d26c623d89b0919b27248448552907f00144d548378e2a1c4c06e825a84d3099c134937b060228023cecb25281a2d22281c8f30d6a1ae43018105213d09d641b8f6a827b37a42e340c19132229409e9483018204f413a86431a1a2c9a13ac13d01821a2402485030f3a1f7435b921d02020cec13a479d8bf203cc0228b072635140e2fc813d1a1a32020cecce512da22140ce888084eb1adc2f3868910ca368c21a8a3b146a36b44da8ce512da22147a189c90cb2196c8a4846d0b7605347a285530c0643bc4c588ff133601b40bf817d0c16057426e858b064a140c81f856883f31adc672896d110a3d0c52c865b036e25da0cecf430cb2196c0db85bb12ed05fe054818102b904f606080490d1217e40fc80f30fba1adc09e88a502fe487454c417f914a067406081f9009217e407987dd0d6e179c344810104ea28ec51a8a3f19ca25b44ec8881110a3d0c96b86590cb6) (ReplayFast.packedGroup 6 0x1f745f281c517562c145f1884b144a341c7938a7f1b461a345ef90d509aa252c1dd8a2f118225444f2843517aa24fc377923694eb0c9431f493f97be1f745f281c517560eec53a484b8fba2f945ee863b0ed62f343bb936327122c2213acb05038a2eac21a87dd17ca2f7413a8be110962f7c49f876b0c8e1ddc44b8b32927f07145d58a251a0e368c582843504ea2f8442590f717bd212e3ee8be50ef2370c684876a84eb1e540e28bab10ca1f745f2827517be277c96e8b4e84eb4d5458241c584ea2f840e288348baf168435e86028b971afc79e888085e308bc17141c58fba2f940e282f110fa1b6c0e281d304ea330c5f045a1944a288c6838ce508b22202178cbe90db201420e2c6b10fba2f9444e8be90dc216bc2e58bdf038a1dfc5a741c58fba228c5f383b317ca07145b48bdd14fe1dac5898eab144a288c1788d071546339486a8f871e4e2e5c26585a10c05172e44e86e10bae09d45f0808f25e112ce388882d0a7612cc3b682470eee315213ac27511462f9a13ac1c516d22f743ee8be5076609d45cb8321154610ac3208a25177a1dac2e587790cea212c5ef42758fba2f940e28b6917ba29fc49f8bbd113a2fa413a85cb144a28ac5118d07191633947938a59156e2f7c86a8ab10b433c7c2d04ab7927e2ef413a8c228b971f745f2876b0ef2308c5ef4275913a1f745ee8be50cea09d43588fcb0b96191c3b58b330ef218b455b8bde95673bd40d845cb913a2fa45ee867504ea1af435f893f177a1f745f281c516d229fc5128a2b1446341c6458ce51e4e21a443687cd08762ac45ef85cb170230542a98afd197e2f8a2e5c7dd17ca2f7444e8be90cea09d435f81c516d228946838f271456322c35e8a7f14463394436843b15622f7c1f384bb067616d45f181bf169d09d644e893f177a07145b485a117d21f741d98bdd17ca0c7c559848d1e3e2c4c52487791c2e34e45ef915b04ea145c2e58b3295671f745ee8be50c8e2ccc559876b04ea1de45728bde95671f745f28bdd14fe28945158a231a0e322c6728f2710d221b452c87cd087615145588bde8a3f1c2c28f88588b432e042d08ab2982b122c7384b95888a0cd48d34a0d9e7e1f1c0b38f2e8b9b1c6438b87c10b9e173468d8f3e838b1f745f281c500a11fb633a860f19c107160e2837517ba1f745f2800715e51dae3ee8be50766217a0e2cb810ed6071459990310ba6460a3b5cb81038a30c459946df8a764e5a2dcc1c5166516865ee87dd17ca376457942a7963e4c1c1548f6a82f71a940bd4035806a1c640118bdd0fba2f943238051166630ac55d8833054e168213ac3b30fba2f9442f87770ef22e5201ac023006a1c6493d403584ea2f842dc846d17d22e5c01a8bdf0dbe28345f346df8fba2f943bc8bdd14fe0ecc589885f0d7e1af45128a2b1446341c6458ce51ffe30522dcc76b1cfa16e45ef827517c21b7c5f38be90fda3dcc5b447ed8fba2f943bc83b310be288c6728bdd14b228ac6458a251a0e29fc86a8aa31e4e2e5c55886bf2a051b7e36f87190fca12bc3e487c50ba2500236fc7191cf116e638c85b90fda2e5c60d86df16d1306e39c889d17551fb62dc881b140116e638c8023006a2e5c5008c6d192a06643f685b90a3220f4163403597d2306c5f387e3041212bc11d82e10a3200d260dc7dd17ca0ecc60d8a2517aa217a60dc3b30fba2f9413a8be10e322a8c5b48bd510be288c6288b4f0a1e3ad45c04c159a0e3a645584bd589ae2d3a5cad28517bd1dae3b58c6d192a073c5c4c199003d1dae3b58b97100a1ac438c80232482206c5f48881148e28345f38aa3291a2da2506c8a31ee62e245d5476b8e32008c73c803884eb09d43b588358fba2f9462080508ed71b6c38c80230ed61b842eb85d32a7a00e46f6866e8ed7074c66142758e321f745f28023105609d49b48039054e3dac02842758ed609d4415889d19ba2834637476b90561c645008cad05564fcc3e28843280d17fe3ee8be517be2f8c7628f7a84eb1f745f285ff04ea01422ffc3b3112a2d3c5ee87dd17ca17fc512885f0c82135c5de45ff97ce17fc5cb8d07008e2da4199889d17ce2eac68b8e3919c231bc9aa89de8bff1f745f285ff06764c1c41a80190ed601425c4c73916d12dfe3fb91e28e3f55c438f4b4d81be02141f24a75845e29d2598d57128c902fe51788c114463144512896708de0c9c2128eaf1f7e0fd412380be96530cec775812382461072589c7dd1d522f92381c3d10676344a2dcd1bf240515b618181d50bae0062189d12922b603e418942e9863e44720dfc77d26f21bf46968ead231a3c0c0df89768253220c17485b880a70aa41518129003215b494080528b731ea43d587030b1a16e460e85669623124c8504b0997be1de45f044d78fba2f943be877f17c24d545ef43bf8fb2132a0e2c7dd1a662f920cfc3cb0666126c26b819f038a46421d9c3bf0fba2f945ee8b4f07920f141d98b81161220a43ee8be517562ccc07593431efe0834587c37b00a12c263ee8be5169e0f245998bdd077e0e84320938117792c1e37a8d2d15610efe3ee8be516d20efc5a743558e5e0d544354b05927e2ef2581c4790c052bce3238b3295bf048c20a48298c822ef239cc73907ce2f7437588288e732b7c5e683e70fba2f941dd8bdd10521ac43238b330c5a40c407b87391701))) (q (q (ReplayFast.packedGroup 6 0x188497e83d507a60f3c05c889f0676088c42c86ab00ce4a240d0870f0e121ba43c88173059e14f425083dc834318840d08861092d068605c889f002e009c3108223079e0f54355806708d6027c19d88590c2619d449d8a3d13fa185427c821d04324eec0fd827305621bcc024808d07ce10740d0839f082a1ed4315841f05a63cdc1db851d2ade006440282dd1b5a1afc35e8603126e0a4c3d48c0117f22d5c3bd8d1c892f02e444f8017004e188411183cf07aa1aac033846b013e184c33a893b146a339497e804908da53b41c68fc30c5a058c442446b8c420f3c1ea822301721aac033928925fa0cec42c808d0e3605cc3c590ef09420e3400c80c52216183457f4315834e11aa05cc8990172067214cc7191351067644f80168173229405c415586763db48bc8118817306740248155006a088c1ba8299062a02e41db86b7006a01241399315148e19ec4408a03290649c21dbd3a104e62fac5f78bed16a20e2e3bd8782817309cc01a80b9148e341ca4186de817302e40248881218a520c01a867b009222045018e568533088c14c8513290621941c5438f8bb200621c5c2230c421e4c1ea92fd12a90a66111948310ca0e2c19d87930c423a3497e89cf0946128492080190bc2155c426928305320c6a1c5d483006a1f3479786df146a339424b833b1eda012405c9503110a21640b3846d0f6e10720cec86504461e3428b8f4d25fa15642f18e2a82ab05549aa822282ab3ae419d8c6f006a01241db8e5d10ca1b7c51a896d19ca28ec4a988f904461e1c74693410bf20dd41f3838b017222040aa8b6b15062fac5a88bad166a2f3c5f78435045e426c2f69147101a1bdc40789f50e66464c1c788c30d061374467415592da33949a0867b02aa2ea42f6819c82ab21cc33d84350ed627d43ee8b5317a22fe42f681548fbb08bca3446df9e1a21ac5b5843517590e2e11187871d1a0cec4e7878710c6128c250838b0dbe00623c1cc4d29790ede6be8272844f22649264223913e005c0608223113e005c44c8049044e03045a58a77008a00d467090ab29062d941db8da3146a33944b689f50442550c8028bc0844f226444f80450f06089c024801701823384855804901821f743c9860119a64d146d64227913e089c00b478387ce011444f8017018201243c189c1178a2d2c53b803519c22efc113815529062d92113c0c1044722945d341559b4610d41db8a351b5a33944b6880d044e196c32c89f5071e05542b282230da520d6795806c90531c5c3db81670835200e844838e8fbb1e2c9d347ab83c611fc261476b805600b41af474382022e8239cc12500dd18962b2855d15a90dde1bb8b488ba33b4438f45b9aaa61f243e291c90ba23baa1ddc3bb2245135e49a89990526454c3d5406f8c2e01bc28c874305c109d6265920e84571c6492441c581621d7a04bc77d07ca500c6e94065867627cc63787150e26394408c90b1073d00d60328b690456288c67280350fba2f945ee81c50c8e0144599809717c220d481e86b11006221204bc0970fba2f945ee8647166601440e28bab006a01945b4822b1446339478e8a2b191609d45cb8b4f0c4a2e044ed833b186204544f988850a3a1bcc2369560812f2f743ee8be50c82025a115c7dd17ca07145d583bb17ba190442f809797aa2ef2032c7dd17ca2f745798275172e0cd41a3803510fa1f745f28bdd038a2eac09380971702135c2288b0520124b9c5ef8a05169e27c41158ecf0136288c784937d19ca019478e8d750c4a3f2c5f092cd143a18b226bc7dd17ca2f7441487dd17ca2f740e28bab006a025c4018be717020ebc0938275172e29fc07591fb185a19d42d391b304422d3c26b876b16261bb45128a2b14461afc21b8d071262339431282e317c223ec4f38e3d17c5025e13a8b97066a1f745f281c517560f345a783c5012e376c2dc8be7160a484407584d70a32107ca3a86168b730f3413a8b97012e16e46ed4097879a09d45cb8335006a21f40e2873908a2484404b4739969e07145d587dd17ca2f745ef89f1144633945128d0713ca1dfc1e68375024e09d45cb8335006a2f9c58280eb13b63954548950317c509d63ee8be5038a2eac572827517ce07145d587dd17ca2f7439c8b69006a1904323863b177a2ccc01f91fb169e35b43518bdf21ea27c49088a4b170129f61e6833321ea39a494d413f9a4e0c9c09f800b0ebd0ece23a8aa50dca0e2213ac1c5175600d423a8bdd076610948e38885154a487201acb05006a2f7c13a8b690fba2f945ee8647166603ac374473d824a1cf49d945ff8e1e1c2458645b98fba2f945ee8ac7105100d63ee8be517ba20a43ee8be50e3a09d45b481c5175629f45f383b3006a2d3c84c877f144a279468385b901d62adc20f8425172e0cd42ff837117c2088412090f91536371a55bc27516d216e43ee8be514fa2f9c1d98b4f0efe1bb433a91fa93bf0bbc40b8d5a8bff29f45f3827516d21c7419a8e3d10b224ec2ff90691b9100d65ea871d14fa00d44ef8be304ea2da45f383b30fba2f943b588ab144a19d44f28f7b09f22adc30b4ae5878a2d3a55bcbdd0fba2f940758af2927f1c3485e451f90ea147a425c87b0a3f34bc1518ed084eb09d453e8be684eb2fa413a8b0517c607145d584350fba2f9439c8b970776212c5128d0712a2310c3e6851f17ba) (ReplayFast.packedGroup 6 0x2e4452802507be03fc04680010f0e22649dd80a10032416c0b991e723a63dda050c08f0142215c3898173212d07d645280b9004a317c0008025113e005c10b8869146a33943258787017202d48ef889900924bfc0fa821f175a2d8c35b91af063e20143d091d30501087e23d922115062dac5568b50842f192c44f80170f0e009405c80b51ea219ec5418b6b16a20c7c11783a5042e477c44c8bad009211ec15f42178c96227c00b8f51004a19ec5b58b51045e02e405a831f1486506a012c89f004a005a0e6d35501ff03fc0cbc0c1033903fe0ce8b4b01fe00945b240ff914a2e9c0008bc5017202d41a380ff0f9e550c577895324b503fe4528ba7017202d453b885b1782089c23d8216800300040228035017202d444f8017018229dc5df80ff09762d2c0e6821f1782065c5b29543063e0e9444e8049066210f421d8ab513ca341c81690f91f0e016cad1421f8f1a000474b80450a9907360008045113e005c06080ff1786226c02490ab177e00d440c81cd0456540c3e69315148d0736000889f002e03045e180b901fe0734045826329761c449ab927a84371f342ad9058839b1c4400080450f164f240d3c711055246943d8882e832f000407f8045066a11147a5914d140a3cfc20a814b01e2065c010932901b90686550860281ff226444f8017018200045d38bbf14ee011401a8ce10f2a02e405a83e7009242ac9118d751492291c4dd8d07130e21b46d1841f086e10e45b28335034227047b98bbb0cb6196431e814d0b1e2cbc20b8cbd093e0f6c25b88fd13320db40d580dd02ba136407f85690b6e189a0d0c89f002e0304000804519c22e9c05c80b5009242ac6ba8a471a0e368c5b2886d083e3a5c00080450a4611520a4c66f26be1062044c85900bb215c414400181120684402805d22f200040a4834324f6059c0b9816d0f7a20c420a81a70cea107c0248fcb039a1a8c6d68016839b4bb435641a7a2f2000418a8149800201747b68717082205243e484ed034e46d48ae41a780023db4208871702921f2427685710ab645e4111814d0c1e00d404481a1100a19d4356889300923f2c32e91d91101052602e80011eda1044ab891b50fe216ac3e680890342201400b867502c61ab472792788003068441d805d03420f4c7b681490002185428681cd00d900068bc805d03420f4c111803502923db419a831d0e2e136404480b9018e48cc10f801702c6086c17d82a30f7e01b42c3850d1982183c63586751036147440281a7009202d42f6801710b622045248a471c9e36b44dd8917130e0b14a0586270cb61bec00080ff03062b5217dc71708321f2465b87f284470bec62e421b81123db419a8b6700ba087c00b81a1017202d4383821b1056226c111421fa5d621e476882a30831086e024808901723db419a81a1016a087c5d481a7907a477a0a4c05d03420e9c1e94089834201748bc8089074e059c1e94089811245e40d0805d029201b470f821b034e0f4e1a18e2f24f5069e0a4806d1eda14342b881a6843702ec7b687170ae211920a4c08922f2017415181490c1e184c10d81cd90ae0d0c276944682930174044814908a60a8c03581cd21de0d0c62e86ac839b0174044814908a60a8c0359179080e073435641498546105420c88570686511c62e84f1029102260d0805d0f6645ac20c80891e5d069e2958cc08113019c8da80888343068415181a710ae0d0c1c9908300da0e9e2848aa687271f0c61a85711171069e02e8a0103420a8c38f805d0726105c0d082a3034e01b42d38615034201741518ed107263db442488a51cdd0e4e0d0805d14023db41518167017601b48fe805d14023db418ac0bb0c250bee15482a3011a412495e80190b9e442c58c84111ed9068602e8a010342073442b8639068507367b681730839068602e8a010342073410dcf6d017610720e6c1cd10ae0d0c3f987ca839b068402e91b5037607343f886ac839b280469787c523c64bb497988570e2e02ec73741a18c2606840ddc5ab0b3e1f1a0d0c05d0c2646d4036812100ba01b442b83b50e7d01760d080b900ba103c2068f6d22f205cc05d8167039a06ec79787c704360b4e2be91b10b3e185a10dc8991e11068602e840d22f23db40b98167017622843098e1f0d5901768bc805d0172229410d8f6d0e2e102c0d08edb03761f2c27885770c5646ec37041a1913e0682167c0670ba1068610d8f6d08161c5c45281a100ba00d405c8017059e1f2c3e4880503761f34254804912ae291c68386de859f086c02e857109da38aa10dc89f1132086a111c9070121086e45280b91e1249ec38886f30686068402e846d002e086c1118edb0d65088e01a8163074e15ac33d88731b46024210dc3430172037c99680c51536074418a8df683430cd47b681a1088a21248a641a1866a3db405c91791d163a5c42480c503a206840dd821b054610048d3421b9e7e1f1c55591e2837720c48bf41a18f823cfc8f1859f0b3a185a02ec0b9004e02340d084b700ba0bec79f91e30ae64a3a0d0cb11072615e434c92bd0ce64bcc151856d0836215c519405da2f20234013846d017212dc8bf805d0ce215ec99680b913c10176013804922f206ec00b80b90cea4af4364821b083e01744368fc7146a198c672888502c618b40d889e081730cec11180b903423db42ee8a7a8343)) (q (ReplayFast.packedGroup 6 0x1144075817b0d361a8c76886a509f220247d48c87140a545c6128221144a3b3c04d8f0913ca00848d88731141a1bcc8668e3a80631fd42a24001914a0002012c4752019005e46f80fc80032264048945b000100260138034800300049a68001004a0d1c046889f0486002405c4001818200940468001020200c45d88b39290602d41d6889f002e09cc950940d14d500c601880f3006900c6060802500020404013889f0092005c310827307420f3c05a8ec300620c9c70290bb29fa341c4038f3b1c72326a079d4830c96009444f889902150306012945b020e03cc0b1889f0173005c05c80c1250d058e0129492820f041c012945b032e227c018c0171132058c0184197a8b600940008101020e02d47ad80cd064e227c44c801700923b0c85d8d0702163db47b99465109221dc95e86150fd2422c0ce8a491c2e065c363419d8f2600040808f8d1dc61ac44028f990c55065e1938c731a2e2d22085c0011d86012400b8101016a0c9c7ad808d006a1adc61f8f8d21221e72083d411004a3dba066c3391b1214ac0664031809200047618f5b021600c207ecaf50cf21972066c25d0c5d02e600b80c100020404a6c93ea8143215c41b4095a0d22162046c621011a2eb45a883c3024e2a0c0008101113e005c0608425177e025444c804908ea02845f68209079e02d412192ab064e28847028beb1e760c342618a371022077c3ec81e4814300040808bad113e005c04a8899009211d4310808d16a2049c3c38025230e2dac1ef8aa3148e028444386b1142e18ac655862c81431e1c0008101100a118407280a112a62974ad58bea814300040808475113e005c212896914760fd462182890f321f349f38bee812b227c00b81630142292444c8001012a0402050c89f002e03045df808d175a2d441e18953000204043108127179e385c6cc83cf16d629745f59187084a43fa04ac09500910246000931a811b227c59a808d17da41fc00093610201023659a80170e9e0004046895d1a1a13fa046cb3500020404551945b16d500c60008101016a0c9c8db9129211a5382000c8a5000200c404680910339000645280a1006202345b180fd00622d8c01a889f002e03040188ba7175a02345d880011766028444c87930092188440391af23b614f41394045841e071a018c899008a00040468031097602e402481972a5d011601884bb0142023400080b910b60114a988226808b028444f801702c60004018871d04e601140468e3b097602e405a88990092484c23d89e924be488c8c08a490cea1a343478035086a10dc47c860f09f214240f887330e5a07ec016877b123d0116000808d180200c444f80170f9e02845e980b9016a232c5f68899009211ec91191810c7a00d421a8b3924fe2dba018c85b044e067405c80b5097606845248a4712a6385c68380cd006201140d4831f1b460e8c6678675020d06a600082730f9a02845b5854510e5011625d80b90342292470b80cd00620004139808d184e090a018c00104e6030405c80b5014202340228a77178627040188b650142526a066c4bb019a068604680b9014200040b193a8819b291c68380c1017202d423d887d011a0284000886910d6064421b80cd008a18045de8a77178a2eec9e883910d061594900800509a103365238d0710d621a420f86751886033433a8c2316d9033619a910518465314050c08d000202e405a80a12742227c44c8017009209cc0fa88a5019a2ebc72393ed16a62fdc23d83ab0eee093c6bc88831d76218c33a8a4916da0f6c7a886131c260d9462c8760819b22940fa80010142227c00b82731132012404680b9016a085c10f8c01176206a48ab880f101a0cd406687771ae20edc59c922303d600d43558a570562113435892d91aea497c65e8a4d0d1e1a340a68e1d01f62382066c001113201240468217271e02e405a88a5043e2ec41d58c01101a203c8ab889f014206a4066801703ea09cc9d08c4d12ba25fc52390bb25c2388c9d4832b0d6218b407b8383034231dc51e88690cea184c30791fb01da3cc4585851316623b6c209806c83431cbc396826d098e44c488a81a0843f000444c8049011a085c9c788a503ea028444f801704e602e49d080b5100e093c3bd8bb32a9231341d5895d148e0e0c8278ebc842f22940fa80010142227c00b82731132012404693a1042e087c5d9838b1691087e10b889f002e07d400080a104e6023405c889900924e8405a847b070e3d3c6bc88830722298c33a8a49148e1634307810711f2341c46e84f910d654a43d48733032207fc48f4217913e005c45281f500020284139808d0172226402493a1176206a45aa91571af2220c33a8a49148e293c30791fb11f2313446084f916721ccc13c8fd3076d07d600080a1113e005c13980c1011a226402480450c022ef48d78bbe839b24f417340a1914a3d341d080a1008a00d40468001017202d444f801719c2030453b8bc517862d2c5df8ba71132012430091af21564cbc59187d71b5a291c4298329065610e407fc9870c4a1962050c0a100461c3428880ff184e37ba07fc0a10a221854553870d1d1648ca050d39d0142536c37440a181420d0c04680b9018a037c12140a1a73a02ec374408d800202340e68273033902360e681f5006a1e1c43180b901fe02343c380a10e2613ac509957e8143) (ReplayFast.packedGroup 6 0x303c01380350f9a2fc47868a3512da3f143f38f2f103646b418e81f1108a084c5c5831f16e6478c10c8891237601743dc852f0bb1017620d814d0cbe156c656805d0f9508667b5888f1e21084e98382a70e763daa0f8c001112a303c08187cd038e009c7e291ad063a00d45f88f0d146a25b451d88f917f61fa43f3881b15f2085c32d814d03e212946ab841d23c61edc5b9816d180636545ac416d897605b20f8c001112a303c08187cd038e009c7e291ad006a2fc47868a3512da2be432d814d1036085c18e8a3b11f22fec79787e717160c7c5b991e3082e017425481f12586300a0f8c00103e2000425d8cb904424b9c60b41c780022254a868103004e1e540e39455113a2ebc5db8f8b04260d1c10c8bb10ef2087c028881b054e107c7e886ec843f00043bc86f514e6009c01a887d16f6307c18f86ed1156217c21e843b0fb228945158a23093e13444c48c8b18a2282445a82511e0a35642df8f21102d08660008213113a071c40d82190d620bdc983936916f6307c23691bb063e12ca10cc711004e227401a82190bda417c5d4421b8ab6197210cc81b038e1c440908213068e009ca2a889d1f162edc01a821702db316c80887891f2e4a7c8dd92c50a5a22440b681d3020e0d0c81580c48427009ca2a889d1f162edc0818baf038e206c01a8b63066a084c5d88711268e0bdc5d485ed1d0e085e656821b0455084e5b180510426129419e921a8427009c5db8f8b0ef2084c61488aa842701445b187cd045619043238ba7165a2cc41f08aba838f22740e3420f8c822e9a0e3c103038e2ec40fad34700a1071e0138bad1f162e445db8baf14e600d43bc81c7041e17b42fa85f303ea217c37688ab145610bc21687d91916127c4c8862904962d22107c7790dea2e445398027006a21f43ca81f510be1bb44558a251456288c217842d0fb2261c4c48c8b1a62127c19783eb141218a432f84e10abe277a0fac74f07422dec5d6921b00a2045461890310a563dac62485c6838f2ebc3bc86f51722009c19381c713122894ac541c7975e1de41ba8bad1f162edca128647165a3bfc376841f2a123dcc01f91fb016a2a6c12041038e16206c3f187c302061e3c013889d038e166c2e282950af9071e42682f305920c6a0d4c001004e00d45eb85ed15f2303c7e2865882071f8c13840398002206c0138103022a22543178b59181e14bc2958fc5095a0394448833d073e406c7b58b7305f20e8401c8f1b0e1641ba081c001024e009c01a881b113a2ed45f8837517ae2be460b85ed038e2fec0d488951122303c2568fc5084a337c2d785e1147628d44dd8e1312da196432d855b02b2056c446851d0a62300c37a862702060bbc0f8c77b16b106a60008027113a2ed40f880c701d62dcc21083210352225457841f18002071c44e8bb517e200045ac8bfb004e00d444a888f181e109466f8a3b12a629745b9803f079a52bc9a141c78fc615120d4c001113a36845ac408d80022dcc190889510362274607930f004e3f144368a3512da28ec4a981c713aa25fc5da8bf1152600d459e81a9011a0ee40f58643256a450c35884711ad6110c2648db3178e162406386590be61ba45fd8aaf045207be187863f128d071e00080271a0e3f1443641a980022274013803511224c1c236808d1741065e13986de8247048c252833b004e065c04581a9073e312417c8261082a10746f08199004106a60cb808f0246129419d802716520be41528871074206a408c930d022a27cc27781c70fda4f140f2c2731865071e0008197004e023c2528b29054a0cec0d489f3023213bc08a829b167a2fc444e8643178e16944e741a9832e009c04784a516520bf40f741978676009c2528197038e1cdc0d441c7a67e071c56f4197867612941cf802703ca07c410a8197083a073c41d930683e3048c0f290fb067612941cc839f04ca3ca4410889d082a4c1c50d8f6b21c1079619d84a5073e216410c82650ec61c4c3b38e51260e4b142e481cb913a44244264123894a0cec091839f03963c3c58f82f92b5609920efc001182d072e19d84a502460e7c0e5821505f2102499f41cb8676129420e8199024624cc0ef81cb02460664499833b094a0e641cf8c4906020bd40f2878f109a1d3429f862e83cb0d8c66d41df867612941cf81e503be0c040f7c6dd260d079619d84a5083a0e7c013870f041a065c0e78f330e8d077e1328821117a1e0498385d326a64b120e5cf6b0c59048e252833b004e072c091841483972a54252833b004e071c17e93070dba046438689f2838f4cfc1578067039506a69bf819683430004777419d80024f1a0cbc415171210720b1c3250c49042e27c9234820f0d0c2ba40538f8a014c3e140db81b60312080c551142103ce0008a93174230240ad81570c490306000861506da0dc42778213036204641f140b9889a0a6c79f40b580024b9a046c00117e22ed459e8b73181e0ee497d404993e60cec02480c502e605b4906403198262d040188b8f067640c4618811513e6174c279804901be03140f7816d0dc1012619d821929da0e7a018cc13168249340188bff00922ddc18f808d018e1dcc5ae4091990e4932046c615011a14241a1408d8c2a14246098b410c2605ec30a84f9009200c41ba83e70362330ca9c8c06809300c45ff83751146493419a91fb185a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc210cc0011525085e0008bb48427000460441f780022e2a0f8c001114d071e0008c0e837300045eb417780022f1a09dc00116e5040e0008b3c811b0004601407f80022fea02ec49900fd00ee00094b7004f00040468027182d00e632c865f03724972013c03b011a00e444a81c70206206c09d805100021c5c3e185770ab6008c0138035181e2fec6018bd7035201747e286f50bda271c4a080532376245c51f831d1ccd04ee000808d007600e444a81c70976040c40d8027027601446078bfb16b22dcc7e28e1103e22e2c11582bd094a09948c2414596ea19ec5b5413b820622540e3808d0072206c0008339004e12ec0288c0f1f8a2b5c075813b083e21b451a896d0352156c3e187c70e32184c50282cd15224c9c952413b8672484405a8a050f8a1c641208a9b23f502fe1288f051d9616fc40b40bb97da301433d86c6811b000401d8039112a071c25d81031036009c01a8145011e022ca4e817711221ac404682a91a5e1f143e3841f10ae1c5c2ad857d22fa01ac7a2814d01760904169936519c20e8432e89c7128234e451f823910da303a046c001103605dc44886b1028a00ec0e388950206009c01a80bf027607c419e808d166a2fc45f98b99078e4b4c74e408d800205dc01380351036040c44a81c70076051444886b1017e04ec0f8833d011e00e4045949d03ee303c5d08b59167a345c2128a3f148227644608eef011a3e445188b310e2e176c1838e37153621342a085a483ef4b4c323959b167e3a7459541f1800212ec0f88b7316ea2d849698fd11d3907c600084bb02ea542c51d89531a72072c5fd956d1741072e969946282eb00046078ba317fa05d45ad413b8002009c01a881b020622540e3803b028a05dc44886b1017e04ec0e5867b181e2e8c5fe8b5b02ea2dd20e5c00117e22fcc5cc8b5116d64b4c97b413b912a009c6708675028a023c01c881b011652741998f6d28c902fe00082dd0976454409d8fc50cf630a411c8b99017e2e0a09dc13b000207dc5d0413b89764b4c09d8c29047230cc5378b9917362e745a38b790dda28b43ed87d9049e10e44ec84cb1d96338c2df812e82ef00040a2808f0072206c045949d004e129c9f48acb0e2e46c42be859f111e18b430781b11ddd051640d8f6b112205142979273003105167b5862a807700e401d91a5103605dc388802720221e247cb852d23764a0c1a1859b039500ee01c817710361c443e2802700762c6c03592831f2d011e6838027006a542466f8b99008e2daa02ec001004e303c5d08fc503523e0c68b403b8e22361a01cc0270fd2017401c88430f623fbc58d85288073000401d8ad70002009c01a8103112a1f3402e803b028a014401c414580a200046078bfb18063f145eb81350dea03862f691ac8077000402e87e90fce1f3444a81c70206206c0138035007603840a28c0f1742069c51d8e172aaa000402e803980722e820a2c027028a045431792830f962c6c297852b095a30420a2c4bb03e2084c5128d07028a5022109c4bb080a19045f58b8308062fb20f8c027006a07c40d38a3b1a72084c01f88588427000425d95b5047107c600084bb22a103860008895278e00040138035020622540e387cd00ba07c4070803b034e28ec69c8213011a2e82109c647166e27c459241f180022fc45f98beb17da2cd40d38779078e3a6a046ceb50119038600084bb004e00d4070839525b60d1498a864712fe2e8486e8b8a81c312ec7ad80e11ea64f140d38a3b1a72217c0ccc779285903860008bf1181e2e8497d8b3c8077206c0e384bb00ba1c6438b80e100761b5c4488cdd01c7046431640e1a4d21b64316403b8002211c3db87170e32215c379805d0fd23cbc3e68895038e040c40d8027006a006401d8c0f17462ff4602877901c22e34193947b144a27944c492c10bce13e45e480e30c2903860008c0f095604641828dc501c2550201dc0010032211c3db87170e32215c02e87e91e5e1f340e381031036009c01a81a7147634e401d84ab02323fd41828dc5074208e45fd8c0316b21dec9218b7301c303841b88199018900ee0008027006a1f340d38a41118228ec4a98a350e2e1c6442b86f302fa00ec5f88bfb17422c047e28b8b03e236ec86e80e1029a3b5459e403b897600ea0d3ce391e1a2e6201dc00100321c5c38c87cd0076223c31681b11c623d6c777861302db19d4619403b8f6e1c6401d405d9e5e206c013805d1906084c421884702da30ac40d8c83237600641548269060905b638881a682bb0ebc3bc885f144a279496086f50e5e28bc4608a2318a2261c18f8a79045208c44c4902d157e17d445a86d31202251c268830f0cf2191c2c58dab0a0602260ae865c80bb01440008f2f0fd21f9c3e68895038e040c40d8027006a2fc46078bfb1e1a3f1451d8a4112a62304044805d0de61bd460182190002009c01a881b112a303c0e38fc515f2085c0b683351d0d0866000810317f6206c44a81c71e5e1f9c5f88c0f004e3f1401a87cd1e1a28ec4a98a411182022402e86f518061bcc6418843034f069c6c08018811300040be8027006a17b45eb8213043207c419a8f73011107c60008b8b0be617d42f38853152612ec98781f0843300045c585f30bea179c4298a930976107c8f181f196e656d47088aef137208a411881eb116a46e202ec001112a) (ReplayFast.packedGroup 6 0x78e0f481e315a1173e35b8f03148e261c5248e13149e08646a582750bbe269c4c8855308fe05440e0865d0cb603dc2b285ed0a4a29a469f44c5842e086433a867d10f6491c26a84cb083e04ec4a5860308fe078c3d584c504f20c3a1fcc71d05de005c3a1821f0b8a493435b821704261f4c3e887cd07f2173c0f485d508fe15444d685dd043d178699a89f28bbb49342ef8d4a8bab085c10f81e9249a1adc4438a47149a293c4c389d90de2252410f924d0d6e06ac0a881c10cb603dc2f681b90c5a175431745cf8f9a0fe435b82170432132c301847f110e29344ec812e87f31adc10b82190cea19f443d92470996107c301847f03c6221c1f68dde81e71c741778177002e1d0c10f85c5249a1adc10b82130fa61f4410c87cd101a203c3cb80f307f2173c32e86750cfa221443d92470996293c20f83ed0c0623043d545cf843e1adc4c3943287f31e5c926880f043e1adc10b821908fe235c24f867d03d219744c389d5148e1dd2079c2130f2e1714926880f0746203438e82ef02ee005c3a1821f0d6e085c3e987d104320534079846d08fe0afc69088d70b5a04ec1f68943093e19f40f4843303020fe432c89c71396254c4608dfb246d0fe619d82190bda22d44f981b903f60e9c99f40f3829a087c92686b702ee1f344428a49148e29345278953130e276446080f3248e19d47688659082217b48348c5b037103ce35b8217043204ec1f68ad901e6132c7a4841f10f619d409743ed82760dce13c822281e71adc0018ad90996134430188b50f5637c432c4017843e171492682170b9e1714926821708ea0f9c10f86b70e3a0bbc10987d30fa21bdc10c87cd12ce261c2ee80170f3e17fc07986750ca621ec20f83f8802f1714926821708ea087c35b821904261f443e985dd11ba261c1f3871d05de1bdc3e687af0bc20a3c14886750cfa005c07e887b099613640ac83ed0c060dcc2d790f50ada1fea2eec98712ce1adc406880f0f321e5c2ee867d0996180c0ac866110a60ff2079c65b01e649422ffc8530cae0ff22f0c7af0cb20a442f980168bbb203440787970cba05640ab8ad08bb31314147830e86e7493410b874308ea1f4c3e886f7043e086409d832106e617644b383f528b21e6432892508bb3493410b87430b9e087a2eac53b0af50dce23a83730b9f291c6f243738642259c4c383f528b20dcc14885f311bd171638e889505dd03ce3a1832d01e512ae4c384ab0aca1962255c9871312419c19688de811f12ac045808f06660024419949d10b21c5c08c85c7073e0be48f887c70ae201a42cf817910f60d9406245b19ed60ccc8bd88590b571c5c07140a1879a02822cdc3cd034111ce1398e3887bb191c593903d00a1076e0ed882104da474c1ee41db804e04ec5b7859b16da1de400481db112a2dd4139858c83b722747e8813a836711cc0ac83f907ee130426182b30522214c19781db0366189433045a98dfa018c9bb459b827649bc3dd83dc8b1b051445543c196d604ec1ee864107810eae2f3910d231106be0d781f70756088a2a7c7890b01141e28385e30a9d028638480a08b0b1c5412f8dbe85ff0dec17f833c87271c5c1c9424b8ef6092a001c323000500e642980388b071c5c9934581a07a16a20cac7850329014e115805280e31c4c038425b90ae096a205c70d081515f632586ac8af7192c37045798c961aa200fc64b003d008632580208aef192c35345758c96160a2b9c64b0b0115c6325857c8adb192c2c241798c9605e22b5c64b0db500d633880348abf19ac01a45578cda00d20b9c1730069153633180348a7b1a6401a45318d3a00d2291c6a10069144e33380348a1b199401a416b82d600d20b8c1710069140e34d803489e31a7c01a44ef8da200d2276c579006912ce3668034895b15ec01a43a98ae600d2125c00f0495000e0018a9e86f327b41bc42e987520ba2163c2c70ff112a68e08ab8894f00bc52d44999f0e260a066c03f01990eb61d6940c826f04dc811449787562c8a16bc78905ad04461e8811088e340ec09d4405880a05da235d541038d11961ea8dc080df35b403744618bce19fa067c02b019d11561e6939e8137428c04d444d88a2402221bc02f1541104e0178a5084b71c2412d441180d6545a207c02f136d1036a0481c688170ce42ff440989361c0a203c7132671052e19a814a88070cec77544018e1243ca1f2c711105d0d063518d3c82f70d040bd43e38fde1b3a1f0c70f1fd50f7e8b881c687bb28e409d43dba3aa071a1eacfa924990f4e7a9807e879f2b3c11143c78ce600d21e0c54516c90c0e2ea8ec910720c0c1cf43a790ae1c541308713074d0ede386870f023106b610081ac874f04641cf40db8362036a1d2c4212931025ea6683968003000404b43a38002364a1cac00115850e2e0008b4c87070004ada436380022bb21a2c00116410cc60008af8863700042d8431580022c72182c00116010c0600094d6826b000409a42fd80020f0201ec00100790bee0008ffc85ef000463842f58002446a179c00112e10bbe000953285a7000481c42cd80021842164c0011b690afe00093ee857b000498742af80025182153c00122a10a6e0009184850300049ea427980023682138c001121509b60008ad284d3000456b425d8002366a121c00107c5089e00083e4844700045ac421f8002)) (q (ReplayFast.packedGroup 6 0x58c04683a3040217940dc839b08da228c15f833b0342045419e901b073e088c09d83a1048e1dec11793db24490e6e00182010bd217ac10986f70b8a49340088163011a0e8c1cd87d3043246345248a471c262374111877b1cda48946ad863f127226741738c9f0b6e36ba1fec77b044508062e2924d02c6023438e82ef0022000c10987d30dee245c524918d249a087c109808d07463fec35e86bf0d761bdc4c489ef122e27ec1cd88a3042e11ec23e86030b5a24dc4ca83a70526080400785251a7d0e9e301899b0dee327c6d7800f09c236f469f877b19390e6e10f82638d6e179c7fd4163800617e40b181de8173491c19a92cd10b2148c278871300da05cc20880b9280a0fe431641638226000a0afc217027608644418d2702a6203c0f1849f07da3fe20a9cf1d11ae220a0a7d03107f2128441283a724a9044e2fc85ce80231c7400182130b8a493417787d30fa21bdc10f8219098a053c35883310d6e1afc35e81130276098c89a815312a60e6c1fe8603051e245c37b85eb0bd2004402d851b1342240c6d7815f02c627fa008c5e90bd61bdc214901f07ea08a44b5801113fa26846d743fd92a61a1c2658549203e08a4458439b92a61bdc4078917212a17ac25a41538276084c10c896913f6054c1fa83fd08520e6a0a9c13b07ce17e41098219051e0a4430184cb08520abc0a681530aae0f1c17e84f109b215fc29d82f684c704ec10f924d0d7a1afc10986f70746228c13143fd87fa1ebc0a6855b078d12d610c860305fa132c114901e84c7085c7418475084229245238917212a259c2f584b507e9044e926821f0d7a1afc35b84c504261bdc10c88a3042e11d4089808d074646345248a47122e42544b388dd0bd6098c25ac28f051b0a4417e426387ea36bc2118c1c8227493410b84750662087c35e86bf0d621c74966828d03ee12d419c85390c6603dc131880520b6220c0898a491eb6385c91d426389b207dc37b8407048e098c11181af10aa0b747ae85eb05f912d631688590e264b340d8940506010a36199828c829f084c38e82ef0b8a000c262814f09690fe627784b30031053e0a783f9043e40f42ce454981aa26d44a9860b0e56407a0a7c14f24990e960fb848507ce085c1d28f8c829f07dc3e987d10dee053c4518f79042e292470b92e10445053e0fb84850baa203440787991fc208642f585e9115e18fc24f88a3029e085c21185488bab17e492885e50372173e2a781a0896b084c3e887d30e3a0bbc2e28003098a493437b821f043202341d184b503ee4bd42428a49148e293c9288e1312ce23042e783471146085c1c385d50b5e22c44578945093e108c0f485d907e916be14885ae8bab1ca4782891a8b9f07dc09d928b044516be12888e6896b1c7417782130b8a000c262808d04120f9c926821f1ff617940dc88a3096a16763218102898b228c190813b07ce131409a45738bf20682262c5f907ce0fe40d084b5867a0bfc25a8ecd20d90fe62fc81de870704540e0428d8d620cc442c92cd01c71c4c07141c18c6a06e2001c71d05de228c0014163929a0ff2079c1cf02f1000e38e82ef02ee1f34001850301e603ee309816301f6183a0b1c55f254e00d207dd0651c0e547c2ab40f38a0621ec06fcd3d25d901ee38a871301bd005e2818213013201ec04680171e05026619d821f042606e4823808d13e61c543898173267e1b742ab407b93e6019438a83a70e2612cc0b98164802f1ac418d85570b3a458c30c4003842e1c7417781770426171492687d30fa2087c10c87cd0d6e005c3a180f301f60b7403d847d110e29245238a4d149e385c4c389d911820a3404c80190006049c0f58f9104d209d41a092ed10f605ec0b1811b26a618b20b1c3f9042d000e16e8019249a1adc10b847d110e291c4c38177149e230446e8a4912a61d0c10986f70206000c1c1924708a20cd49228ed10596026a001c1030e86085c0bb82130432000a04cc21f249a1adc10b847d110e291c4c38a4f118229344ec88dd1492385c4a9874302ee1bdc10c84c502060264001c57302760dcc4a986f700062b6428d84d1120622d40b181c08ae70cec22892108133040c0bb924d1e120e0c9238451066a491404c91f0870707dc35b8217043204ec1c18fdf00062b6445a84d0898b01ec10b821f0432049c0f58f910bb609a41a082750a5e4bb443d817b06ba0fe60fb8f5b0986131c0c191111e250d763178119009a3d9a146d24d0d6e11f44438a4711ba261c52487430426086433a867d248e146c268813b120619f437b81c10c9e436c0b1c163122d070603b87af051a22d407e86cb122d03ee079871d05de05dc00b8743043e171492686b7042e084c3e987d10dee08643e680fb0ac622045248a4712a623743d781c10cea19f443d92470a36135420f813b11de24f4149800b064607fc1ab835d077203620e0c7430426158c2d786b71102291c4c388dd0cb219743d785ed029a0a240dc834125da15cc20d8857068614ac73a40fb81e605dc00b8743043e171492686b7042e1c7417782130fa61f4410c87cd07f202347818a47149e261c46084c503c6352c13a85df134e26ac2a989a502a2196c2f686490b9e11fc0e080fb03ed173e35b8f03148e261c10c81e31a9609d42ef89a70aa6054432d85ed0372293c19d85cf08da0b4c0e080f71a9d) (ReplayFast.packedGroup 6 0x19d410f81eb024e084c43e817d030a21ec14f92ed0a32378c30b808d22c648cc04f80bd2afa11b415f841d267e0be414d429f82761d0c478847512fe259c15742958b2e071c10b807f043e11343a18475044e0a540c2819122b10a5610c8295058a053a14ac21708ea0864113814f13a20ae48f4416390fa058a113c2170786088a0ecc2170dd23a14063812502760af41dc8442808b000c03f87cd03b2011437481251d0903fe9aa808c808b000c03f80ff008a19d4043413d883e10d443d81c6808b011407f813d03b204ec18f81f7009a000c03f82270bb6332a149c4310866053a113c2090e86089c0818217043e07ac926821f26aa0e8c6a58331053e27ca09ec003052a07dc18f813b01fe04f4004807f0f9a0a4c0d0429f876e4ef214ac13d01fe011418e800300fe0a5409d83210e8627cc25283b7044e0e6214ac13d03b2000c03f80090f9a0a4e28b860f23ae2a9c6b685a500d615f20ecc0ff034104f613480ff81fe04f40bb415f81d6216439e861481ff011418e800300fe1f342fc81df01fe00240af81f7026a0c7c09d8895066e15dc3c7816104ce059c09c81b1037a1c3c5bf41678c5a0cdc004888f1ed61b5c2b68167054a0f820b3d4ef01ba3094062816700da42bc0ec4267a3c2376c357826500d2441a0afc21f0bf2077c0af93590275057e0af820d912a071a07fd24d0f9a000c03f85f903be01cc1d1808d10a20c7410980ff04ca1ac44408a491c26083413381b129de14742978d3f052607dc127822285270dec1cf820905a61d0a133c073011a1c34285852b0e8a30c411187771c3607da106c1df00e6091c1068d3f0a3a53bc386850b052a13da132cab30c59083612387771c4e099c0fdc6b1096903fe92687cd000601fc2fc81df00e60234109870f01fe091c10687470e961ddc2a08e270d620bda07fc00300fe1f342fc81df00e6099404682130f1e1c3c0fd924d10a60c7410f82192aa21d143a38515047601b409d820902fa0c7c192874303ee04541cf846d29da463498484b3148e1ac433b80fe84cb49342fc81df008a0c74001807f04261f3415882652b56085c046918d149e23046db83a1035e045464b91ec84cb1e3c92681df042e11b423a82bf0e86045419e903d073e315c3a684b518624f049a983030a7e4744132419582e610720c9c28925da10520b1c86503e105869548e8a82bf219442988511cca054e18f8743024607da0a7c05b140e1f82022c00300fe01140a781530e8604d4190813b07a2077c19e837b0f1e06548f08a8c82a7054c0fb831f0276000c03f80451ace08f41eb8445063a0db431b87f71bb5054e0a780451bb2077a0a7c045027b000c031c07f0f9a1512022c31d000601fc3e6806303ee04d418f813b088a06840a7867502a6057c09e804482bf1f34001807f00c604d40fb831f027606840a78d6d02a60c74905893f0afa1f34001807f00c607dc18f813b0342053c2d391d7185d04f60a6813c82a714f4298806d047a0b6c14f91b3127e02120a7c003010e01fa0a0c7770f02131209ec31d043e2274ad5924d0746007a031c00300fe1f340318087034203c61e582ad23ae09a4069ceb70279033e1e58fb5263215ba043cc230341018e001807f034204ec190874309220c743e68e8505b21c3c66d401f90a61adc95c88808023021c0b940038e3a0bbc451816300221d0c00182130b8a493438e82ef0fa61f4437b821f0432085c149801f063e0c8c19281f701e229245238a4f1c262374460814106a20d4c1a680d501a6033c3d584c10986135424f84130206235c49e91cf19661ddc31a87af037215942b084e1029e078c04680631a7d050610b85f90432077c089808d153a088a078c347042e08644418f1d1a4e22140a98241101e078c35b849f11fe1a1c0af80d5086605840c9897e803f1f3410987d10fa61c7417785c5000600440b18293042e17e43a1924d0276491c078801f03423dd406387cd248e19d442985f90e3a087c1e6814103ee088c194832b0736008c6c7845f149246346aa9221011a02e40dc445f8bf226d4709860b03be1c9c756808d0f12467a1cdc0c70bf2087c10c80dd09b21b4c1208a49136a384c30581df0e4e044c26242419106203c25e401f8e8604ec228831d07360114120819b003e08dc278806c8483066c38e85f9048201ac2bc850d02e63bd40ef40f180221d0c38e82ef0f9a491c33a845104261f443e985c50006058c14985f9063a0dac1b6845f0736011407884a709de01b42788021003e0372022cf3f197a0112277c1f706560ca418e836d018e0dac10b85f910a6493410f8219059608dc11191c901ba0b7426c86d3097a29244da8e130c16077c393854f098b3ab404644bd9e3a349c30144a7863a117c228836b0bf2129c278806d05963cfc28684b5a062077a253c31d06d617e42bc806b03be37141bd439b8116011404d4293863a1d0c926871d042611b415f8573052604ec22883cd18d247c2149c21708fe11f423685f910a60c7410f821906460c940ef811520360e7c11183a1048e08bc1cd880d0d7a22045248a47136a254c46e82930d160354253860a873708bc093855305fa231427e8029207a12f4046429389aa127c49e86290526158464f420188a247c469080f1140a0dc20b1c71d05de00443a180030bf2084c2e2924d0dee))) (q (q (ReplayFast.packedGroup 6 0x293c70b88c1098e4d1c0468511026a00f43a4902d1e26125c2fa825103dd14463f284af10f20cd405a8eed060114360fb924705c221ec09a8743083e27444bf897d12ce33941fb9221029a0ea401a444d889a225492640c18182330a283c34121e911360fb821708f601bc17d821f089a19d42818ed124421adc52389870a0e06e431e85ed2402040c32d813501d60534208450783ee085c2268ed108ba01bc03f85071986316c06680c1a0d20302283c08d074613de1c38222889b087c22681b90c7a47ec08144ef81d63294170444d89de085c16a91fb043e07dc23d844d244242a42ab44ef83ee085c23d86b1110a087c16a844d949e23048fd810303d6130c20f836990f6149c6a1406f9ada01bc39c844d01da343c170887b0a320da216ac34105a913ae92092be85ab0b540d790f5151e02da16ac217035e088c1e18103268603ac54782d521ea3b4465241af835e30a410b44e198ea310c60944c58d6e3aaa255c6b90c0511de23b8b02894f01b47688613034621ea22dc2190b5a116c4ca85250ec1129642983f10cb5098e23a888904c6291c14588dd255d123628487fc872f146c4e6411f89da157a011c0230686124412f8397073e0f4408f445f8b3e15d2224c6f304ba1f121f2c7ad0f5220342b343e190ae1c6438b914487730ea43e4439b86d6215c45f833887331a047d1438b80a6311a1b2c16b06aa3e7c0b94355895a1c5c3e143538916204c12988ba869b0944482431b95464992181c8570e2e05cc20d42d3858a0ea494680350abe073c16942f989da2c4217bd1a50e2208ac3e184ed095a0ea4588801925e6041a162c711105a0b12087c10f0f850bbe7cf82db0e2e563216dc7c30242043e1d4806c81c303840dc4043821e010c31642d380324be41f2426f845209ba164c9e51a0e0d520f9c93303e6112452242c589da1f0a15cc7091b010abe1d4855e855b44543b842a582d600d214fcb8d02462e8a14ac41f1ad50a4e588841684fb39bc062427b82e6155a131c5e708ea2224523898708c212aa106c14d08350766692899e8393122c2a941418282088a0c9c0e5071654820b1cc310a56342a022c643043d005e3fb922926e1000e0018017113a4932001c017249a000c03180450f9a058a0c2cc2d0a220ce461691fb0b4e15f4905819b0476036a0b1c07f0a8a002410f8895038e19ec0ec8102829f090c1b64063802e493410681df0006011400b924d00c6053c03f878f0276084c00b924d0012018c022800300fe058c0b4c1a102cb0f348f0845482c71f5c10f81770bce085c04686fd043224644c483ab1282257421c8afd03ee05dc33b85e70432088c0d7824f02d22afc23c8553157a4c8a0a7c00902ee085c109808d0dfa10d41d54063800601fc9aa8116802f000c03f8017022e018a09ec7090f0213ac3a24117834201cc0ef40ff8e8e1d1451485a710f215e4033819b047e084420d40f18a3a0bda031c3a3011a005c0bb8213008a000c03f821f00c61d0c07880ff010e098c19d89f3273a1c341db85c702e6045c2ab84b307f20b4c9a44117a73a27cc386817306760edc062801106ca045c7a34087844621f40fb82bf049e021a008c33b13e64e740088cbd02ca0fe4297932a822f13c497640f180c61d0c109808d002e05dc02280f101fe37640d040ff83720cc4a7540f1800601fc0318743011a088c07f81f7008a02f4245848d049e12ec00b81770426087c10c80f10276228c0e386890c86045c06a843d0885045e3ea87d715fa045c26a85531192252c35e8a5900520c447fd8a490a6a22cc13e40f1802e05dc10f80f107ae1672078c743066a111400b8177000601fc10f836d0b3a03c46ed40ff83ee088c1d083b106c6040c22283351bb60db4078c1c90fed02f6111808d03ee093c1d18213231a3cec52483a107620d8c7098103088a0cd47568d3f15d2376c1b687770a3a141c06e40638446084c04686fd0746005c0bb8045043e086403181f7090a093c04388a3038e1a249ee922f188a53fc79d842f149e09ec57e85af115d021e0fb8217035e3cea031c213008a005c0bb887d000601fc104859b011a0ccc37e808714923c0c0318330810f0ccc1648063992e034a00bc045000601fc3e6801700c61d0c9aa83a31d0a023443e82230412021c0fb8485049e3cec1d885450205021e42b840b01e2033a031c017000601fc3e685450a2e1e3c74282d90dd2013457f88570e1e0494012cb1119b5005e001801700c6040a00bc163038e000c03f8127002e04ec6b68086802f085c10f81eb024e058c0e3821310fa0114001807f04321f341a383b9004a1d0c07f922b017a3d2423682bf002e0cec9aa8a49148e02341d1895311ba1bf409e8da9029d04f62c38193210102f60b181c7004a1d0c001807f017a085c10f81eb04321f34149813d0b223b4428186b71a960e8c38487812a6a3e9a07fc0250e86084c001807f02c6071c1a381270f9a25f46728017231a03fa00bc87d043e084c23682bf26aa02349978503002e4bba012c213000601fc0b181c7042e0ee410f81eb008a1f344788475084200944bf897d2afa06e44b38ce5011a0fd43848de30f021e643a28d81110e14442bf831a817b085c001804502c60a5409d83b90b2e087c0f581c700fe08643e68293017a053c1618d45245502f610b813b0772) (ReplayFast.packedGroup 6 0x3104299903d023637b42bd8119009a4cca037cfd1230e2fac5cc8b6b007e10841c48a49149e254c69c88c106b2217c261877902622fb42a78b3480933f4435886b71882461c5d68beb17322dac01f8bed0ef21bd442f8a2512ce262432a94588063012402885030c26008400d80311492254c69c943b00423f4442f80c70a06006c07d806f1d0201c65cd9099168d01be5b68779268e2dba018c6b10a06183c284861301f63e34018917b0325012602885030c26006c0108557283241b48b1403198de0394256848c8037006c9268bf510ca012432380308093519c00dc021003601fc10f806f06824bb402481270d6e4d1c3f2808d094e0a8c0388a4700f6100c0aa8d4e80f704ec0fb9037044501c6442888108da2014425404980de006c10f807f004204ec10b800304260bec02486b700e2292452788f912a6385c460807b13e64cd4049c08d1b2a088a03dc6b70426000c09d821704320d8c15f81f715b20c7c72580931fbe0aec07b85f5198602341d182510c4a0e42038cd751e0607dc2f0808c80930084281804880df006c03f80210276085c0dc833100de049c2f68071148e261c04d81f7067601ec33a8ed110f2196c151820c81371f947ef86f304ba352411585d080e32214a81846d057e0cec1da85d080df006c19881b900fe008409d821707ce000c10982fb00e22924523898711ba026c2f690db122e0c94037847d08fe037c2b2856305f9037e461880d0f4d01be010813b00e2292410981b9013617b448b8325063a0cc410b8fdf03ee436c52788c1148e237447c800304320f9c2fc806f07461ea43d385650c7e18a449c898b1966319c399834f06961302037c0710372026c2f68a47130e0cc44f987130e2a09a4074806f2b0a19d472180c48137140c03dc0e904d101c61988885110211b415f880507460cec4f987130e2a037c728856b04d24aec074806f2b0a01c422f81430a9601ea00dc0211fa201441a092ed0036292469c885f0eee05e409b871503861c4404d41798042072a04dc13719863104389871510ae074c0d88b0b1c05006e0bc809b0d6e01441a092ed004233ec440846d100a066428f80e9003506661a092ed0042066419d89f3082a08742e8806703861c6c90a9288838733dc661419986824ea462d8cc323a61c4c5858a84813701440bc8bad17d6026c0cc8a491a72068e4f88b5083331ac41a092ed110a03cc236833b13e610544b7821d0af614bc2e48c3106b9026e5f5805106824bb40bc80211fa231045f6877910be28ac64581990fca129c15181a3248220f4420809b227e0d0a0d1c2a30682352495f87171e6e15c20cccbeb17da1de4a888bee82f300842818127009303a430780490c2503a669e861325da03a421140df8a06037c281842302d6105a093c5030fca21ec04f92ec80cb27cc38a89f300ca1c4c25084a302324c74319403f807e2eb2079cbad1aea2e0a04fc3a9006a02461b28171248101ee19d89f30e2a3944ac2839f04c21da41c7406f80f627ca00dc61322c6006c0d18453013e174200dc01b22de0b3a024d163033100fe5fa847517310086283806f0122012407580210012073c76886a310ea1854284805118562aec2b894a68043012401f809101d60dc4547806f039e140c76886a50d4608dc30a80210a1201440d880c501e605e431881c30a85012644a81cf0122049c43a8048824f073c6b68ed1024e02440e78875095e021438b8269019a21620e7c6e7012105ee91f873481232254048412784360334134409180de21940bd812701d62a3c01f924521d6281411081cf0a063b4411b861509f2142416a80510362330c96980c1071a2ffc018919518a602421c6d2d3274233ec6b193ec85ab11b48f88ec2839f47ec0bdc17b21d60b542818ed104d21854284833906e2086c11b81190c5e18b4062852f039e15ea16ac17b0c25066601a90650aad05ee16a806f21d60e340cc845d099a08e45118ce50666140c42c817b089a4ffa0ccd0eb071a1174281806f05aa125c9ff84cd089a292469c885f03320f4a266d06918b5125e19a8eed016911760768422889b023ca5a8bee8847350c43d438d80a201ba1b4c8530cbd008619a83b50546104404d8f09004215c4275417b86661a94281817b1dda02141b584f30c5618bc9a9838d0042392210dc371046e0c02060cbf5175a431436a8b82811f1adca58406f8a0e01bc54780c10666086c1b4887518de09a404785b086d3149c00d421b80de2a3c06087e510f6012625785030d4a09a41998f6d109238dc08c852f00920314079862c8183086c0378ed108ba2a3c13482d500de0ccc10d86750a063b4422e8d6d00fe0bec5478223043e085c081889505620da43a184230182316a211d24d08ea1adc0f582130006086404683a3265e24acabe8391149a108c4ec858886d301bc199821b0cea140c768845d1ada2a3c10f8217020607ac44a924d0d6e27cc0bd80c10e360e8c2958d4b0bb60d7210dc50706d107be7b6884906e101be22681f7042e22543f2821f249a01bc07584ef0cea140c76886a510f2488435b82231492291c70b898703de1d0c166871110324a6416584cd016907be19a82a308223b3c0a6821b257d01be44a82bf249a113410f87e500de07dc10b821905aa040c31e81eb037214342818ed124421adc1588a49148e)) (q (ReplayFast.packedGroup 6 0xc7c4f2895119ca31444608abf06fe31cc9658087110e2014408835504560d0c05280db0ebe0bbc3d583f9083e32f2043ca2f11821ac435e86bb0d7e021c2a385870c8e23dc9768105078e45bc25680a4811f1f944418885100a1ac41aa822b04f6148c278806d05b64bb41518302810f1af435f817880ef33946288065a2c21e92031cbbf174e2df45e1840508f60ebc5128a23145e339462888c11726563c7bc8ebf1afe121c89985c1027e154c061405f8fca024422892471e7e148c27891be802300043f288190e220b1488983550f8a0ea419c90f505c2148c2a68513011e0b6c15082cb053a12c41b8801901ba536c02f81d68003006c000871d0262086410b821f249a05dc0318213022e06840ef808d07461bf400886b70cee179c997806504c63fec5248a47149a007c4da898711ba276408380b30cb211843b787a9027615941038049081e1b4c480860b025e01dc0bf40118262006c000811703be06840438011020e0a02043c1310002006c08b808d249a0e8c0fb80b902760c7c04340b98262006c9268001022e0e8c04680b9026a021a05cc0010262084c0fb924d017229247098141003605dc10f80e30b3902e609881f7249a087c10b800102aa27a46ba83a303721ac405c41318002006c09e81310342077c24193cf022a01cc0838fd1032619045d68b51218a2fb409b877d14563aac64586b119e236f20c9cbbf169618045e1877d0989058e5df8ba724422df209ec001003606840ef878f00e604c40b2801104120c2a098c01b0906000400d81a103be01cc0988641175a2e0c8628bed0daa1df45a841318002006c0d081df00e62e9c3008bc316fa1b54078c77d1695038e3fa92470a4613c4036823d15323dd2061c1eb1286037a05cc7f50f0237f4ad582b91c0e02e2008d3c1067627cc38683b702e6004413d83f909424d22008c8790021030642b8ef9068502e654082110fea0f1c09e80c280cb087c00d81770cee179c92686b7042e086415f81f7110a3f847ef8a47149a1d0c09d898711ba00cc38289d908a211848338659029a15942b18f3f0da60a24097880f0f510006000924d042601fc00d8065011a0e8c05c81df034212d461886b10a3a088c781877b28b902e6926807f042e13dc0fb406580360004021c1770226077a000c01b0002120a01fc0b9005f0bfc1fc40218dee1f4c01740018036566400d93f70002006c01086410002058a010c9f11695000600d95990002006c9e78a2319ca3c0c01f864117da288c6728d75003600845c1403f944633947818d7500362f0c0108b7c805f08b4397402181c60142000c01b005e1adc36186c10d8a2eb45f78bbf17d62f3c2f3803f17da43143bc80c10daa058c5128a2b144640946458ce5063a4f4c8c6844d287e091c101846d193a0e7c0108000807f00bc35b86c1179e006c5df8bef175a1ac401f804301c62e0a021c47b075e220c5248d39008500fe35b8beb0d822f3c5d686c50d86203c2a885ad132e038c5c1874f177e2a0c0d185e70dee28945168989000a13f42b2850509d100be00d803f041e00bc028803f0d7e1af4358801b00ca19047e88bc517822f0c300813116ca338c3bc83e70daa217c5be8a25145603c44f288dd191611f4731807d039a0e9a032c03f005e006c35880510c820192078c0f10c8e45a20bcc07d03c6252c06f40b986f6045412394410c6501965e28bc1178618043bc86d516fa03c4236847500422e4a017c03f0036083c028803f0d62019401786410171038e81e81a081733f4400d817914463394441847b16fa40c40d0402f803600bc05c8db1149234e432093e102f10196028803f0d62006c43f80e30c823f440bc941f00ca288c628904d104d038e00d802f017219045c98b7d075e038c0bcc64710be2cbc3bb858081c7288c628904d225100fe358801b175a2fbc5f580510c36038c5f68779018203c4236803f08fe11f401091551fa216f4a3e885e81e31de4078927681c7014400d80e28087191442f8b350eee010a071cbbf0a9e34aa05cd2cd0666038c42c402fa59a02e42288d4302d643b2016c4f1055d00ae017802b005a47e4533416397d6068c5d64155857e220a0a1c9510bf62622000c115000104de1e28a8882632f045e186010ef23f44748958e824f3394628811b1b62349c4e4943f289a0df42d682510eae1d543a98ac106f1046e6728c511392043e88e88e4820f29f422a87ff0a2a475a080d2e324960f1483040fba4aa1db4573852d290103de36185b70cb103a6117860681bf131c4b184c2815b08644f2895121a650d44568c7d05f9008619a8020813708bc83e408f8fe2043a03dc2ab020d01be080881480430cf4100401b912a006c010806f0501006e44a801a80e324d424f401b803600843fa806f0a8a08248ee406f80361fd40108e850a8a0b6442b86e9068228a43b24049864629d200dc895003500c60f480ac8037006c018802128a500c6010803100360a02018c01b004250ec010801b00a200c402492611fa217e4037807b1492291c52789531a72259c4608cd10c8e01c4190847508423694a2c926706b20fd40ff815b05be354c47489350c5240bc15a407b8042006c0288031009201bc7e8888511023e341c494b9100a01ec0478b9d0ef245ec42f8a2513ca191c595816306ee512c9d6407b9986) (ReplayFast.packedGroup 6 0x288c6838aa31916339462890d51e4e0c2c52c8ab114a63c745be8dd9174d03fe2e781de81b74c04000926d0c822fcc54180db16a103ce40c82f681d30c8418f87431bb207da072c0010642054a071c691087d035621e869301aa110a06ec43d0dda063c649409182d63cbc04840db8efe08bca3f8a2513ca341c4a88efb21aa07f452a9435093e104c4c240c585d20bc45a240c38ef6316c04640c1800e068205cc6bd101a3aaa008c5f30bea1b4c3348625002203f2040c1a1096a30c408a83d101024072000c8a3000102ce0478b60815b0bfc304837a811f3764028408787f2018a034c5e70cee35ca031c11f0aae05c400c40459f260312016d57b079d006ea0286128003225400040118d6a12aa002cb0b29b610449a84001803600043f28011000a00b40318217043e49340bb813b0d6e190c08181df022a4d1c046820904461d0c13c833b00d2011403f4069843208bc0348a49148e23e430340698ef608bc49585e7139222148448803119a11b405688c5073e24b40148d8480c700b4002801100021f9400d81df09064d1c104830b0676018c022c70b0f1e03fc02240638342077c08a95992aea3f4496981cb144a28ac51189e5126233946b789c900c61adc67d8641098a3d0c2368b6517822d2c5e188110b5a0e7c464824700520a0a031c9e5177e2dac5f58b5101d22fb2022d0750e161fdc976402f989e177a016c0050666006c0d081df079a045481e93bd10b10016008801b005a0d8c0028219042e087c926817703ee04ec35b86772442179c18f86431c963f7c52386350e9208144c3865920ce139c05781b50eb623dc08240058036120c00d9599005a0d8c000800500221f9400d81a103be4d3c1e0807308f60c7c017864117da523c5a8402f863e2efc5e1914b0e9100b60178001000a0f9c016402f8002001438587e5003606840ef830b0f1e4a5c06092470b720f8c3a286e30556142c0cd80da800b004400087e5003600bc0028063042e087c926817700fe07dc35b86771bca179c7f08045148d018e902848300c64d3c1d7959880c70f9c3ca81df269e56649a3832700c601a40938a22805f00bc10b821f249a05dc03f81f70276488435b86770bce291c7ef8045930e1bcc12e91670cb100be241802f03be4d3cacc93471aea292469c8069080900be1b187950d6e1b045d68bbf17d62e0c5b58bcf0bce0c7c017934700d100be23d8a251446262437a811a800b0044000801b000a085c10f924d02ee07dc3a186b70cee179c9108451066a291c4c3865b008a05340818d2122de32f469484b703a2077c318852b2341001600d830b0036120c00280010022006c71e802f149201de69c84d280d351ec3208beb0ef22fb2017c1630c8203ca002c01b090600041a3801100361adc36186c10d8a2a0c5d68bbf17d62e0c2f383af08f638f45f687790dea217c1a98a25144628bc30185ad13ca00cc4c48c511182247447a800509fa55d49608731020a36dc9358fe280230004008802f0b6a02cc38587e501ca0d5425693af107a430202fc04b0e8500be0008011010e00b4104801b061500b63c7816e8023000400d8077042e05dc03f8011005a04ec02f837301661d0c2108321249a11d4017808d110a1bd40a18a4680bf01dc10f924d042e000400880b30e8611d400d8177005a04ec4af81fb020500be05980c30e8500b6000801101661f9400d8333005e0e84047806909e20ea40ef802d006a21641fc90df15963fd2017c07700020044926821701661d0c23a821f0fca006c02f8885149e230404784f110f6107c4e8810301c600bc0ef408f80ee00040088ae101660ccc00d8177043e1f9487a82e10a460114036810307060f349de836b162a12b49d7405f86661ac419888591ee616aa008c07700fe006c0bb924d042e00043f28795057e07dc008813b06c60c7c02f80870e86108444283a51492291c527828912a6259c460844915d6421c15d8ee5006646aa043c0010fca02e400087e501224bb48b7808f010e34a4154830327d1021e97684190546021c43d405f80ee07dc008813b063e0d8c15f807f003605dc926821f042e086400086b106621af435f805f020e023437a808f0e860e5421080dd12d2260452483f509823a0c17582b305ca253a047c7e501224bb404783c7054612b493a4107a68e0002008c1af0021017e358802c802301dc926800100be1d0c008808d03ee0afc10b8107110a292470b8ebf0445041e03b821f003605dc0ef81a1249a000402f874300fe004404686f5026a07dc15f821704321f9435886eb0d7a1afc01680dd21ea0b844c08523098e01b4183900f04c9037670b891711a621ba03bc0dd0c8201da071c4f10fca038a03bc00100ee02cc00d8b990342077c104802f0969038e01682e081bb000403b80b300362e4c06181a103be08247b9845481872b8410440b38fca024405980b989e2027a059c33f06764bb420b841b09460a8c00c806d09da148c152408f805a155c043c52300d901de000801b03be120c30d9347269e56641d7847b010e0c2c03183270c822fac5f6877928f60d4c03b8a22810f006c9a7848308f6000400d81df268e120c043864117d62e0c5f6808f0ef24fea043c00100be3f443f280910036077c9a3861b090655d40d08a77177e2f045be8bc3080a2d945128a23145e)))) (q (q (q (ReplayFast.packedGroup 6 0x8400480ab17fa2fac33d827311561ddc028858107a5043600083de81e7000408640ab804203cc3bf882101562d42079c0f30042217c5128d070012009c44e8196821b28945118989277e0c7c14f40f38002008401381db16b652ac1ed80f3021a2e8c44e8123176e2e342198ed2821b10a44ac40f380020f6c0ed80272b0e52ac5ad9099144a27943988c0b08d61f4c3e88a970012010c2fc84d1131a04340918b8d063e03ca086c001152e009c605958708d61f443e984d1131a0f6c0ed94ab16b6426451289e50e62002402185f917460c84079d02f0a01036e00081f0804300040f8802100a2153c1e940b980022ff442f8a251a0e21ac21d8a2319ca2374455868f0d1a2a1c05c85a108b204a407a402b8f9a03cc139402180860144010802b0efe2d442a789128057217c5128d0700dd00860008209008600ac01083db16b652ac5d1885f144a279406d846b20e22144ac384f90ee603cc0638f2f0a62185a06dc00110be28944a88ba3152e12ec3e680f318161f444e1831f01b62e32062c2290e4202a61a789bd131101be9a38c5b198624eca0291008037316c00d8cc2805700ac5ff806f00022ff45f591af100a01448e983d280df00040878bfc8057008401583d50002304c5ae9099144a2794a1c8c0d268e2f6c31d8bf480570084021802b00de02a43bf8b51235e2014055c64700a2474c59240a98e9e17e4455867b16a222ac342885f144a27948e086831a0e4354268898d09aa252c493849f0996310c5118c5119ca28ac498898712a208bc53c800f05c6213c46d8a5319f2180c05486c30c0a3aaa037c0010056008402185f9152e0f6c5ad94ab08d6217c0bd884f10a2561c37b8a2509f21dcc4f28951130e43940c680c500de2edc1dd84d1131a3b9a037c0c7097602ac03740c58002164c2c586590d824d1c5ec40ab80020f6c42f8a2318a233943a78043084e2e8c5f986b71afa2e3452993fd11a101be000818d152e13544b9804b088100ae08780010056008402185f9152e0f6c5ad94ab176e217c0ba8a251456288c5168a2f07ce27944a88987126233944ec88c11392043405580c500de07a405186b7024d02ae0008bb71b6e02ac6a0410d80ae16542cb858f0e6247e442786fb0df225ec32f8901015218fa055c001176e2d6c1ed87cd05621f4c6db919b048a302c236824705321c4440c8a7123ee0a6a037c00110be288c67289c9145e2304512898712a2279454b806f018a10cc3918dfb06ae1cc40558181030e214c19183690986196c26e847d0d862b6a062c00113922a5c4d7849f11ae50dc1b7406f80022a5c051806e805700843a780430bf212ec08d885f021a28945158a23145a279468389511262339462889d90056047c3ed87d91e4a03142658131168a294c30185b30d862d4433d86f10c8e2b22098c7db10be28946838f250fb213544a5831109a2263449384cb0f9e288c6288ce5145624c44f2822f001e09fc7698a530492219c30188b50d86234208fc00110be28944f289510056288c6288ce509761d3ca558b8d063e294c1048bf313861adc3e885950b2e3edc468411b80020f6c087c1f504e504361ba84bb00421d3c02185f910be28945158a2313ca341c4a8893119ca00ac0868f250f9e1f6c3ec8aa309aa1344493894b12f2283c4c6800f16a21adc67d85cb1a45003e11782e3062209fc12c800f0df60d82086c00104122e8c1ef80db9bb20672051c18f03220d7a037c3970d2d018e62287a9056e2582010c00116da2d0c84c8a2318a233945128d0713ca1dfc08d8b5f16ee299c5ba80430bf201bc0108b631ec654a46ba92e11106349c8c586b1100a018c455886b021a19d4a84855702d6043c64880a3099612f47ec80db05ba021a087c6f3219e3cbc0294063900a010c6288ce50e9e1f3413987cf0fb21c4424f8a09102a0b7488e8e5305b614c40314021800201bc5b68b432132288c6728a2b1262289468389e50efe046c5af8b7714ce2dd43a784bb021e22ac4358675083e06441048b6b16c21a3478f8961058200841718b7111ca206423682f71e5e05ac15287b90831043e0008c5119ca2d7c5b68b750e9e1f3413987cf10320bdc5b08e53090a4584087406f96da2d0c3bf8b770e9e047c0378b62823f00045b68b430efe2dd42c6800109762db45a19099145a27645118ce50efe046c5af8b7714ce2dd43ec811f0dda08245b588d50d6e3c7c0c481279e861dd208fc0010289046e1ee8b6a81b700045ba885f144a341ca948f8714ce22ac347849f0996288c6728f1d11ba27945b891250172090446b847d09ad01be000885f144633945b58f1d145a27645128d0716ea051435b84c519f638a43768f4300de12fc2cc40a383221cbc64882c10d29024e21d823121d1017e000840c8087010c44e80db249a024c1b1805f0275024e05180438002036c10b821f038e04ec0bb86891b4628ec47c803b000601fc04980db0085045e6ec81028147227400080db027605dc0d081df01d212ec0e3821f00fe4934089808d00be07dc11186f5014608bc66a405f83be06846ec805e820f2cd46ec8b9881b7036c083849d16c9041e06d849d24d9036e00080db177e2d945e08bc90342077c0838bcb0012009c2a7867b04e62f0c3bc88aa820f00040ef81a117922efc53b80ff17861de442f8a251456) (ReplayFast.packedGroup 6 0x22d43b787d109a1007644e800a801f341c1398f0d142a2fba005c021001e002c5b792d3000230145d884350dda1e8c5aa400b8002003c01080430bf21de442f8a2513ca341c6b7800b18262ddc5fa8bb915463c9c06e8da309c22e9433a867b012200d42ab84ad09da0d0c00e83f90032312c0ea8c9504f900760008a2518262a8c5d28435067e0aa45c7841d08da029a005c0010ef2217c5118ce51456322c5128d0713ca1bd40058b7516d62d8c0938f1d29522c1a005c001003a2fcc5db804900160142024c77910be288c6728a2b1916383437a8d2d1e3a154c4a18603134616b451788c1144a25444f2805500ae10cc0f49237045e365487c83570fbe012426d8dbc80171de442f8a2319ca28ac6458e0d0dea34b478e860311d628bc4608a2512a227942fc800b086208c4965919d21ca0c94488922a80171de442f8a2319ca28ac6458e0d0dea34b478e860311d628944a885f90c8e026c00580d90029026e0008b3f0c361de442f8a2319ca28ac6458e0d0dea34b430188eb0b5a31445168a250bf2026c429809d0ee6028c23d8883038a4eaa051c001171a34dc06b409b8002132c4f28989063e0c940248b8d095210dc618858f0a3a13a200ec051013617e400e409b8ef2217c51289511a0e3c9c21e8bad0dda037c11780a2803b1de442f8a251a0e1bd44f28127144633945158c8b1a722c1c04d8bad08fe007204dc77910be289468386f513ca049c3cd84d5127a13444768a2318a233945158c8b160e294c24f8aa31c1a254435f8f1d110a3c0c5d98b9108da0a5ca81809b02322d2204dc00115462e445bd833b131204f4024809109b239bc61e400f8042010c055800f0162026c5fa94670ef2217c5128aa3174a27946b78a2b191624c40b1816b02de2d720b8cf2104a60d120b7c6f5045e29820b5c6f50ef2217c512898913ca341c0938f2701ba135449e84d1131a127c55185f902d645947c2416b8dea1de442f8a25131223b4511895113ca17e43ca829702322d720b1c31f171e191c6ec8b4081bb1f6434688aa81371de442f8a2515461bd44f28d07024e00846b78a2319ca28ac645898712a2010c2fc879b1a5a514404d8f27160e134426a805b0a36127c35f8f1f11da24944ca893d134222147818297036e014430d80dd02320534873825529463b2a0a6c5f30cf615a432e411990a61dcc08c809c81bb010c3bc885f004228944f28d6f0dea341c0938aa3144633945158c8b01363c9c58386bf1e3e014425d8989027a0c74021888508da03740a680911bfe055629e87e7013d05361398a79143d04f633d81f881bb0c74729901d2b2d026e3bc885f1456322c5118ce528a228943cd8aa30dea2794683812718a225442fc8a1517de014404d80dd13122c1c26a849f14a624f45c18297020e2d4408cc22f282e43e453684df0c51026e3bc885f144a2a8c5cc86f513ca341c0938a2319ca28ac6458931063e2e0c04d843d1e4a1bb40488675067e021a04dc31f17062a8c5cc8491063a51443cd877909762c1c26884d5035601244a5924109b20c445008119073e026c5a840b18156003c3bc86f510be28944f28d07004235bc51689d9144631446728a2b1916261c25d80430bf22ddc5b5879b1a5a51440a6885304da186c09e8fff0d1e2d8461c893b10da107c0c18189005e024499b8b5f22c2151c0584153895a1ac41e340b196be214c5a18471049e0e0427180b10bed00be34786b70be61974378802f0ad105365b58b77001e1de4010885f144a27946b78a231a0e1bd405584bb13120c74136813d1ffe1a3c5b0893b10da107c6b981458122105c65e8b1102870fe40a0c4ed078d04f65b58b770ef21bd442f8a2513ca341c0938a2319ca28ac6458b070d7e44cc7558b611cae00043cd8b6b0ef22c1c4b08f1f0dda2d7c33a81450113021c048833e801f02ac0108c07001e289411c400f801e010c2fc802116de01445f692d315462e7430d84bb10be288c6728c5101120ba45c38dd9050d022668390d515163e1c79384cb1416217c5118ce513ca213c04485cb0f9e39cc497888a8113341c86a8a8b1f0e3c9c28d89871546132c505849f11fa0224873892309a223b409e825710be288c6288ce512ea23cc42985d711ca123c1c080b10c8e0412044c85f1446339435b84c51c5217d433d8f43102a16ec79e8088827b214c0948772801f010c2fc802116de2fb49698a8b0976003c5aa41319d56540c40280a5095a1f2c1e382a907f1003e42f8a251a0e3e1c86a8f2709a2263426589451246231c24f8a2319ca28ac498895113ca08bc007902719f20c7c4c488db019600a2094c647013902ae0008c13004230143bc885f1456322c5118ce51c1a1bd46968a25130e25444f28bf316ea2a5c25d80430bf22d6ca55846b04124f5cae087cd0b2a270c18f8b8d015604a404895770a7a027a094c001152e12ec2ca89c3064a214c35b8cfb1186137430e40df8ef2217c5118ce51456322c7068a250f361bd44f28d07024e28bc4608129222a11fc8c58cd701bd04a63bc86f51a5a3834583807d0872252c0c586ec824f1f6c43582c10e5d047e3bc885f144633945158c8b144a046c21793cc8237341c74c87790dea34b43cd8ab10fd6465a087c8b5128d02ae0008c0b180a36543e890f9152e322ca3784db0c39008601080270002)) (q (ReplayFast.packedGroup 6 0x1fc7c3813b008606e43a7802b006a084c7de82191e4e127c4cc8f0d0262107c17d8885110205bc236845903ee06ac19d93370046088c20a817328720a2426c89e313ee0f9201ac795006a28d4672888508da015433d85ed02a500ae06c87cd000600ac38888190cf617b409080530f86156c32c89871282291c51f888510da11b420f841707260d0a007c13b01b208642fc808d0dea003c1f3803900fa084c1d19047148e341c04d407d87ce12ec01a8a3519ca221423680550cf617b48d6831f03f100d64348f0d0cea00d201cc3e70dea12ec06c8219000600e451a8ce5110a11b403e80550d1e17b496f81f8807303643ec87db0f9e000c1f386f504323c9c24f8935007207dc18f8353052e02245248a47122e26f4114834c8113296476c855280733c9c01087d90fb60f9c2fc801d0cf600e4436407d8f9e0f9c25d808900a9003e09d80d90e86003c3e7880700f90126005813b00fe036402180490eee0ff4046815d02c61d0c111822f01861c543899335198614cc00d81f724d253dc9cb8675063e0a540a4417591ae3d642a9416f9e3e116444088830d7a07220b1c00b027601fc06c895b1476254c557822282bb4d1c001407980f2078413a86f08113008435b867b0fb21f6c52c8f4304ea022430189d302b9004e4eb8a4914b23d0c009415da22a1bc2024c00b00fe010c024808d02ba084c005813b00fe03640b1816b947623e4a1c822282c7002c03f80d9008630e433a801a82bb002c021807f00924d1c046415392da23440db865a800300040c24151800215f20a6c0010aed00ee000803a8177000405d4147800206720a0c0010351048e000812280eb000403a413180020c52096c00108ad04a600093e482330004153411780025302087c0011e8d03f60008c0a81eb00045c640d98002071a06bc001176d03460008b3e819700045e440b980023012058c00117e502ae0008c12814f00045fe40a580022d6a051c00117450126000924d043e04ec0e382190e9e1bd4024800304260e8c7de807d013628ec51e8a3511f2384c4fe8ce51ce61cbc65492af1c1a09bc440409ba35e3ef437a8f8718723c9c33a84d5099624f404986b10d7a1afc2af86030ab60e4465482ed2ab627ea049cf031c4e291c1738f0a80fb1bd41908aa308560c6c50c89ef148e051c6968dd31c1a44cc1148c9c8093000492686f50c3612ec10f813b038e17e43ca800f07ce012435b807d262a3c348d789d5148e28ec51a8a411022204c44288f901261cbc3968229014a026c05140a58002071c7868a3512da08642c584fb22be03f42fa81b705f9028e00081c70432134426588b50c063c7c09e407d8002087c92683e70f2a1bd430d84bb038e08643ec807d147628d451f8a411c2633944ec8d2d1c1a022404dc09b0aa626fc00086b7038e19ec4f586f103ce192204dc001038e10f433d81dd02a23c7c46c81f701a2045a044c6b719ca22144b687d90fb619ec02d80211342180c78f81b7029a07e203ec001038e1f643ed821f0cf60f9c92682191e4e21b401080398a36240c26886b70dea00e44ea89ef148e34b47068013910a09d400986028073263437a89e5007240b44c485011b1622d201cc98712a2279401c8351069e319c8fc404980aa024458884b30281003e00086f50276071c10c874306422a8c21589ef148e34b470691330b5a01f430188ed127a003c024886b05e6051c51d8a35056a245c4b293f903020272024c42b06421f6c0108f270d1e28d42218d6b12ca060486c400f8002071c09d874308560864007802110d60bcc0a38a3b019608c447c84a880431f6c1df400f88560c8434780d10885002e010800b001e0124000802716da2ff41398baf188628ec69c81ca80af00045fe8f0d17d5012644e800e806b024402a82f90069003e000800b17fa00845f5800f2816012433d946a809300040058bfd001e502c0108b6d00a22ebc5f592d300022ff45ff86ed009219d41d98aa9173602245c2400f801e014202ac15501224bcc6e8841705460d0c03684ad0a6200d2007c00b17d6008496980010976002c5fe8bff00422fdc5b68a8710be28945118a2d1a0e33944ec8f2714b2003c26286b70cf63c347eb932f10262b342c886f10c8e0ab2007c00100162ffc5fe802117ee217c5118ce514b22db45128aa317363144021861b09762a1c024815501220074979916f170a396c0078c1522c21bcc37f87010c061b4c0528153026101260008bfd17fe391c5fc82731d561afc05c401d82aa0244abb400f8002002c5fe885f144a341c0108bf716da010c2fc8b851cb6003c21d886b05863b4a007c00117fa217c51289891446339452c8c1518a245842a390e70aa62434301891d11d6341c7938a2d13b228ac645893112a203d4494868d10d216440078235025233e2007c309049e0a143788381025a07b2005c0010042002c004800f180a2fb433d802703c9003e000800b004e1bd43bc81db0012008402185f910be28945158a2f13ca254464588c11ade003c5f98c0b01e6398c429801d176e012421981e90b520d5c264822f0452043c1874049800200243bc885f0dea009c07985ed10a628944f28c0b1cc628bc4608a2b191623744c38951144601245d18123171a05743e884d1116a08a41288f050f32238a024c779084236942d482290022) (ReplayFast.packedGroup 6 0xe84021807f04e208bc10487431bb210241ff93050372208c12f958500561c4c29b80350eda084c3bb888b186e00e200ec00b093a076c0058363093a00b410480b2802b00540ed800b003a3f441b9401d913a0056012826901b60054012803700160d8c1d082090e8612440f9854503bd00560128037011a0cc40dc813b00160dcc03f86f50086087c926813b043203640058363079e08243bd8743002a04b410982c90895005625d86f506ea007403e867b0bda04f43ec87db146a3c9c00a886d00260d2448b403780a20096012813b00160d8c01b8103077a088a01bc3a1022a40c461885d3006e15ec04581d51f5500de81883f906e604546ec805d0e8500a66838fff22662c1a012c025005a002a012c00b1fa20d8c08a90311bb230c42e981111fa20d8c02e849d16c1002e0058029017a002c01487091f5e0092014c025004e00a4109808d0dfa030c00181db01ca002400580d9057a0eac01b90fd02ed00a6028800b004a00a43848fae8053014401481a100520094004800b008f01343c786e90a2e308c0d285590bc60542014c0250186076c0138029008e035c07a80fd0172029418f877d049e04dc5158a231916314404f8740808f00a4061802503b6009c0048047279e4d3cacc831f086a53e4057c6fd07562efc5a5867b0efa1bb2023c7bb001500a601280c303b6009c004800b024600a406b80fd0172028c05284210dfa0c843be813701e6324c2f380c70dd2032a014c025004e048c0ed80090016011c512802910be1ddc057889729f102be3bb877d16a2225c05740c3913a009205ed35503bd02be215867b0c8203c437640a985220fec32b87ac813f33341c0405593f22202029c7cd115501065a58bc50efa0152014cb91173a04dc5a34025804a03fc0059355004b002c01282090152036410c813b249a087c046817704461d0c3448029042e0af4029803b1b4607dc1098003074628f419d86fd1af246bc6d689fd08da1ac495787a70512156c20a810f0abd00a63a18177043e086406c81df0c86068431a80e91bb21e3c0148a471a0e030c001922c805307dc3c780d90d12088c046821914b23c7c014821300060e8c05e86fd245a122c8d68a3b0bd217ac709845a80533c7c52c824f01aa12ec34480c3125a25746398e770916154c2a388c5128623dc01481050c9a400c2f580af0886107c21d809f093e1adc02088810ea2245a061c7950d121c74683898710da107c04f85e70d6e200204fc09f013a0c5c1fc40a9804a120c0618209004a002c38e80c501de2fb45b580b115062e645d68b51086a04dc029877d0dda28945158a2317061a4c3408d07191633949c3943f158a2fbc0548c1881df002c38e80250186190406240a981220cfc0a180a8818b2d940658a77177e2f0c5d38b4b086a04dc3be8a25144628bc3768d0719ca2304347868d0dca1bbc9c38f0324562b32061c0250906082401280c501f62fb45b58b510efa217c5158a231262322c6728c5117da2d443be80b10976077c322810717064aac60a8a5301de0e7406140fb804a082432080c481a306fc59240c596ca2f0c5c98b4b0efa217c5158a23126233946288bbf14b22d2c3be80cb0976077c0d086471bb22df48a58c1514a603bc061c5531252489a04fc7e30e16030c20f92f31ad6027c11085a70e99030e048809d22de12cc1fc826b1622207ca1040a986760cfc0438019021e128c20b409d81220f1c25684ed06860a4a04dc7eb2319026632080ca804b009406d4053849e26c2012c025001608243a1821f249a03640248003074646bc029402581b6009402840898a6201b2029c78f0a2e4e7481088570e1a0b1c0b98a29047e111c20d40258016014c012945280a7082425d800b004a014a02ac85f1456288c6458ce5037d009628b878f0dd20d9c9428aa7273a3bdc42b852f004a0b1a029cb9d168e1df442f8a2b1446322c67281bf173e012638584e48063191c0684023824220d2007c4911c81002e005821f01b2003c004867b027601fc10c80430bf2009c00182fb01ca24ec8d68a410bea17cc460889d042e0af401b8d6b045e08c411488b50c52251c4748031246d003e00780da802b43547c38f270995003e007800b009206e4198924d043e04ec03f80d90432010c2fc80530e9e08243a1802b006a084c17d80151492291c47c89531a0e237409890d51f0e3c9c20f805b0a36127c4c788ef018a1ccc01181f7063e2624044835a8047010c2fc8491067610541448c670f590056005804301b2087c9268049066206e409d800f00a61d3c1048743005600d417d821300fe08642fc88851e862204402880d00aa28ec51e8a3511f2254c4fe896d004607dc18f8ed9122e05d42d685ef0be223a431f8229002a0d5c21e80898c7a0272011c46d05f6084c3a18777037212ec09d807f01b2010c2fc837512ee088c0d581b7045e008c39980890cf634d2044c33b196203ec3d687130512065202ad24d0662220402180d9043e06e43a782090e8604ec015803504262214236807f043230e478684590cea3b6404c81f680a701fc1fe808c801f002c02481b90662493410f813b00fe0364021800f0e9e08243a1802b006a084c0b5803980fe04ec06c804303721d3c015803504263ef417d821902623e1c793849f0072292452388f9111608a4054403981b2))) (q (q (ReplayFast.packedGroup 6 0x4c7708e13044228141258731116a13e448b860f07d6007c0a888050375009635b867b0dea33944f6896d28a242240128cfb0aa216b42528997122a092c45a40b38792191c5a8408180160ccc0409423006e3ed48e184b900da0b440cf80a189663cda014c0a10052051c2a7810c8147002c38880a30f8a0d54502833928be03b45718084815f002c40c8711015e3dcc2aa8407095a19bc29440af95c2002a051c71100d614f416940a1805202842e780508143002c05080af014600a40288faf0a9e090c20040af811600a2055c1a71e1a2eb2051c0db0143002c01480a1018201340d040a1805201be045801b80a2002c003935518b64d1c266801b00de033437982730c2a169c51d84f928be23e4110873307a5022e6f58050809b002c19980a105ad00fe3bb807c805301340a3803f009a00a408c809b02190136051808b007e0134014802700a2002c01480090002026ca7c877d168e2d245ab8b45084a0c9c057408b8116028e026878f013f01f40d0409ba6b2002a045c04d0f1e00fc028800b0052002442f8a251a0e02ec5118c510002059427f864108c60c2a00bc00b002e001a026c029004e00fc014800925a609cc42f88ab144a19ec6838bad08e62e6201fc89d005100ce00587e30e160d54290402981b600cc01f8033014a022c05580a3017202c435b802901ea143c70c8f78805300cc014804d0219022e01480330146022c02f40978e1600e2045c0b9014a02ac02180f5191a012407e40338066014200bc00b07961e3c199840b002d010e00583cb0666010a019c0330eee00a403e808b001600cc3bb802900fa05a2045c0c1001501f61ec800a806700cc00580c10342019600583cb0666340a030c4ad2519014e00591c300da08f41cd800a808f002c1998080806700cc0148035008d0136005833307963ed42b789330a32475c0694033806600a2021cfb50ade14f4067403180620c2a01cceb5001500d600583d7270100ce005851718461ba401b84f50cea014a018c00b1732191ca118b2a805f2cc4005402980a200bc9fb8039009a01f4761802f0052301c5e58ba517722e3c37a8779084a0c9c1d5885f144a288c517918b13ca341c4b3803318a223040938dc307ea0fdc0d68fc8805300bca7c8039009a01f401a8ec3005e186c3bc885f144a28ac51189e51a0e322c6728c511ade3a64a28803100520194030804316f500d67618b9d14de2e445bc8779006a217c02c820b144a28ac511918b191633947538b06809b00e430d804c80c312141938ce518a23de488e8d2700c101965be8f07064e019203ec00b007200bc0604061a2c24552021c42510be3a745128a23145e462c3488d0719ca230474c83891d063f0463084c0807300bc01c803f813202c201cc02f25a608e451289e51a0e35bc021803900c201f40058a2b19160c2c08f803f0341010e01793f7005e120c9698239144a27946b78a231456322c017830b29f2341c74c8ce513ca1e6c37a80430052047c40290c5177e022c3e68f2f258217f40be84fd03b2127a045c00b07960ccc1aa85c70e321f0c3e284ed042a126c04b407d974a04a474e8bb880c34e349d8403997da170c3634031804a047c8448b8521260c9c2428b17027e40b4189402f805a186c018804d04724b4c5128a2b144628b469c89e51a0e261c6458ce513b235bc0308039173a2de45d28b4717322e6c844879b1d5a36e478f8cdf244219ec35b8ab10312060c0174061a5a608e451289e51ade288c6288a2b1916341c03e8061180e2e3c5fa89c516ba119437a832701ba3ffc6dc8e1b18e6132c2df848080c34b4c11c8a2513ca35bc5118c5119ca28ac645806117ee2d4c2878b8480c3341c74c808b17da2e1c03080dd1ffe44cc193911d0d7a2b42045cd071d3200a45a8850f170501f600592d3047228944f28d6f144633945158c8b173a2de45d28b4717322e6c8f7824f1b723c7c52c8ce3156220140be868f1e5e1bb41aa841f08720ce45c893b92b2d013605c80a30156029c05880f5022e1de442f8a251446339462888832266191c09f403990be288c672803917fe2fac85c8b848073217c51289e51ade288c6288ce51456322c6838039085a10bc0268c07171e2fd437a832701ba38a40b8898909a2135445a8a0f017d013608f8bed0d6e018201bc53d1a7900be0178a26806300dc058805d0061010e005877910be288c672833319c6220c123846d012d00de02192d300ba00dc8ee404380ba08e45128a2319ca28ac64593c30086013202ec00b015a4d0a021c00b25a627946b78d0706660f2c0258273274224ec021886b17ee2ffc5f58bf9085e10b4696868d0135012e005833300950136005833317222e745d28b47037e2e7c025d17b1eda02147bf40438016341c4f283e9180230345f78127005100e642f86ed144a28ac511867b0d0a322c6728bed15062fd408d8bea806f002c212885f0dda289433a8d070c26183c71c8509109209ca01acb9d14de2e9406f8b9a805b0d1c00540158cf60052015c4471e5900962449196803b3c3443480158d022efa005c00b002a3f441f64015913a0074005801506c60f3c09d83bd02060e84012878100561d0c19d8409260a161441195850a6e22f2015c01d0276012c9264025803a4934005801506c60f3c09d83bd0206087c06c874f06ea) (ReplayFast.packedGroup 6 0x3403f8f87006d00fe0068007002a01fc37a80e306a612148998a59110a154c2a88997006e28ec709891711a6187c6ac4037800e003400a807f1f423a6424f401f800e005c09a81f70e86087c03f924d011a088c3bd824f0036040c08381b9066235fc01e8a491c2e384c93186231ab1006e003800d002a01fc3bd8353049e12141d88c791e76257470b881113ca341c5248db91f0e3ffc8998ad0802f005c0ef8047002f001c926808d000e01fc111877b0186033c10f80170372006c025821280370034080844a802f030c00b80cf01aa00dc079806d063202840b0401781de03f429e80f2802b001c10c400d81b2001e00d80070342001c0068015002e090c08d8c5b00a1005e045800c802b01bc006c00d013d004e386801e801b004c01f800c80274b4c006c01b000e0684009800d0082048c00b80071eb6004c00a80bb10b205a40928617029e19d402b4017913a003600a8007002e01cc7d9800d016d01ce00b83a1002a001c00980bb1f6602dc06e80a7126602f40928e84802f005400382f5002d003600980a7000e033c06e814901d6003468f4017802e036a035c119273a1c3413d4057883e1bb200bc85f0976005c020864500ad01060208014802f005c00a4065823205a409280730c2d005e25d8041002e1e3c03e4057944633945158c8b000e004c1f38b411672034459d4041800e01240d0402b844a22d448a4015802a006e0038146802b00540048007002602ec013889d04e6048c9f88f5b144a22ac683867b00ae2fbc1218100802b036c00381a100a200546f5801a804704840b7822b1622058c0668022802b00ac00480070026009c13981231f6630cc00a802b004e09cc003801302463ecc11c8a251a0e21ac20f89e500124e8405d889d016a08843978056805700ac04f4017800e004c1f38017179601045e1402b80564e84139800700d602dc032406b802600ac9d08273000e003c7d98065800e02641e940638176029c08c8171140a018a010c0210c0500ae04f802b01b5011605d81550122039465e810f010e0a8c044402b800e004c0078fb3017601ac7b6807b2482011461987cd045602140698163099e00aa022c013001e011433d806480f7029c09c849500f501960038ede808b004c05d8f6d014e001c0488065013a0594022406b802600a4003800f1f6608e451289e51ade12ec1f380ad0cea30cc37687cd07a601ac3ec817d01cd01ae009815100d6167c2d38cc90285003e053800f140a04ea056c0130c2603340178f9f055604e492040a589260aa40a6409f800e068204cc8ab10be19d4512810b0c1d023e39285ac80e714f429880fb014a01b2031c719060500760ae80fa800f001c0588013017600740af8098800f014400e80730026007405d815f000e027c320808e801702b40054005800a002a016c02d00c5025604a800a82bf057c005417183de002a0b7c38b001505b61f0800a829f053c00540018002002a0b5ce3d001505a639e800a82cf173400541659092002a0b1cb95001505860cf800a82bb2a640054153a59a002a0a6ccbb0015052e180800a829347cc005414588ce002a0a1c5a5001504fe1c2800a827b1154005413b9dc2002a09cc14b001504de623800a825b0f8c0054125824a002a094c5830015049e8c1800a823f2a3c005411b8802002a08cce8b00150216042800a822f4d0c00541118672002a087cf3f0015043612d800a820f508c0054105805a2582080c3e9001503fea92800a81fb47ec00540fba366002a05ac0b5001503d6988800a81e7470c00540f1985a002a077d3b9001503b6aac800a81d72bdc00540e986f6002a073c02d11a903968f1800a81bf4a7400540dda3ea002a06bd103001503567da800a81a72a4400540cf8796002a066c0ed0015032e075800a818b039c00540c38666002a060c36b001502fe0168232817b0db400540bb866a002a05cc44f0015029e222800a814b08f400540778476002a02fc3cd001500c61eb800a800f002c02f80090026007419a815f002a001c0138123185222ac37687cd083e002c0098335003a017c013812302c200240af814d066e001c3c7826702ce04e40de81b0803b0074086801d0162017c01380130246001c01880a700ee153c05c40778ef2217c51289e50132002c00980eb0c26185405284f90b4e56f487c401d80a2153c02f802704e6001c00981230012007400580eb000e184c614816c803b09cc00e8077147502ce74b800a813f2d2c3be8bc2811f2d443be8bec8103002c07591fb0c2a14c429e850900da46cc11b8173082101960058091055645bc38c91e30fce0ee202fc0db000f002c009808f000d00a60058445066a0512009c02900ca02dc0328013005230a404f800b0052017c0328013005230a4040809f81360402040c00b005201946148333074203ac9a18a91046e37145874065913a004a02fc3a12701005e5a583c9165d004e06d800b0052005c0288deb002500c606b83af01e9004e06d8013028e004c02f800b000e0174086401380260142012c00b2ab2019c029401f8f1e3be2009c00b0052004c00bc0071f65004e01880130f1e005c04f4013801600a405983a101020ccc42e861b00ca0f4c0d08fb516722d0452f8b35164a1bd433d86b7004a278c51a8db912763ffc66f8f87093e132c268841f1322)) (q (ReplayFast.packedGroup 6 0x2d426d80f1083e040c00c81eb0bea3b5c23c82fc80330034003821f00120044046867b10d228f44fe876f14761bf448b800d000e040c05d81f7001219ec4348a3d13fa30ac8dd80190d6218b44488b0b100a496420e4019801a005433d8869147e27648af8f910aba159441f85de8023001c006801503ee023433d8869147a27f43b78a3512da259437e8743026a0c14212846f1b760fd40ab828b05220a3c0084017801a0054003800b004e000c004808d0426087c33d8869147a27f43b78a3512da01fc37e81230e86005c0dc8331028217b469a88b70aca34c40ac815b10160bf200bc007001a005400982170016009c0918743084a0dd42fc800300120234109821f0cf621a451e89fd0ede29044608a3512da259451d846911f201fc30d822300321dec9c881031ce608941e181eb15f628c427c81b30b5a09dc47a898d116a185463380c70cbe04240994013913a002e003800d0016085c00f8177002e493410f803b0d6e000c1d180548017001c006924d002e006c00f80130015007e0068007002e493400d80490015006e00183a30035004e3f1870b0f1e1fdc009812d022203b40d0401ba35e087a00bc01703be002c032801b01b5005e06d8007002e4934046801b014e00a4109800307461bf410f8007001a02ec0bb8689245a35e451e846d13fa4c7a00dc007002e493404687430036084c00183a3043e001c00a800d0dfa05dc344922d1af228f451a89fd19ca1ea452c829107de22a445891ac8037001c00680150e86005c0bb800b04461c74926808d0f2a1c2c3f1809703ee04d41278485003e311479d8a4707420ec4683896702063e84897821f245a2b342c380530036019c062811101ea018200fc00b100a00ca00dc0310049005e003800b006a087c0818007001a002c021924d011a005c059821300060e8c37e801b1af221a42368a3d029a27f492c401b801a005437e83e7097619d4347868d0036291c68388dd10d61ea415b810480373c0c358806a802f001c005822303ee0ec4046824f249a1d0c09a84851e7601241d1400b801a001c0058217002e01fc00d81b9249a008c36081770d02008200bc007001a005400d81b9249a008c36085ed002e0f9c0058217011a01fc37a85f90056084c00183a3003e3c0c7fd86850d06292452388f91a0e2374a94804f0f521e9c02d8921127a081c2b2898f012614043bd80bf0e6500ae003800d00fe493411181b90176087c33d8269005600b406b8805083e4052016c007044602ec03f80cb0056035c06980b900e900ae0038015042e49341d0805f03ee0afc4f48e151211008e011801b03bd008e00b801b010209a200dc007001a002c10b807f043e006c33d80232499006e00680070036040c005821704460f0c03f924d011a24ac02c877b043e005c1f3803b000e003400a808d00fe1bd4926821300060e8c015847f13ba1afc6bc819101261a34038402b800e003492683a30006084c046807f0dea00ac49d801f147628f435e88f913fa180c73987a71336454a015c00d002a1a3c34684d5099624f430186bd0125006e00680070016085c03f924d043e006c33d80238d6e008601d801e80370034003821f002e002c10b807f249a0234111801b02ee00ec34483a3003e0e1c358903103ed006e0038223011a017402281f707460e1a00bc0070016085c3a1803b002d0066003800d0446017407e82cd0cea243a00bc007001a493400183a324ad002e0068015000e005c25d807f249a023410f867b0d6e007c00583e70176029c00c81770bce01a44d98a3513a648b47c391890fb604140c4818d030606840ef86f10c16419c6ec8727130e07dc1a98a471e3e27aa00cc007043e1adc03f86f501fe003c0fb82230ef60084402826900360062010d2c71101006e00686b70f9a3cbc3f49315019a291ca8181628033029c05280230e2e05b4094807b140a00640b387c68017001c006807f002e087c33d924d0d6e007c00d81770bce00f40d081df019e030c0748115024e002c09e93bd103a030410a80df18c9006e0038743249a005c10f808d044600840fb81350036040c07880fd01be169c0a84021800e00341118743249a087c35b867b011a01fc37a80210206017408f81b9083e17b466f8a3b146a245c672896d094a3552010c007001a005403f877b0e861adc33d86f5005646bc4408dad0fb61f645248a47085e384c4c384d1049a39b43ac88b501ee0082015c007001a1d0c35b867b1022204c0108007001a0054409881100fe1dec35b867b0dea3c3498a8a3b146a291c47c896d2266221465c84a5005616b2010c007001a005403f87db0fb200b45238a4d1a0e27647ff8079004100b600680150fb21f6c899888513d612643f58a3f03ce299200fc007001a493410983a3249d005e003800d249a087c00b801f02ee1a240168a470c6a341c0dc8029127500b600380a7005a024401481371be606e2016c007001a02ec046821300060e8c49d918d147a11b44fe812b0829007e0038017043e12ec03f924d011a003c0fb82230ef6018c1098ead1c2629240038015001a01fc51d8f8713f6023437a821300060e8c49d81310d1e00b200bc007043e023403f86f5249a1d0c00b81f7026a007c0bb82230ef6093c01f8a49148e18d470989171a0e386c3ae85e9006e20440414037800e) (q (ReplayFast.packedGroup 5 0x1d0c05d80950295003e44e80048017002c0018268801737ac000400581b6000c134800b014e003c001800102d604640a98cc30e260012007c00b001e036a005c0db000e088c10f8743249a000c081807f001607dc09a83b100260044a0781b88027003400a83b1090a1adc7bc8a49148e385c683837d1bae3e1c74c8fff049203e424f84d1116a236c7f04011800e000c081822303ee0ec43a18485026a00040578007001a07dc08e802f217619d4683893a80170004067811b0071000e0038015001a002c10b80110012009c109800305f6004c091821f03ee19ec7868a35148225b44608223035e005c070814106560ca42b185650da611dc7118625087207a476b40178a9e0002009c00d000e004401382fb0006084c004800b0002087c055867b147623e400981350a9e0382009c007001a032c03f80c3022e017c06982210b0a1ddc445401181b6002e44e8007001a002c0fb80ff0e86087c01880cb0002493408680110cf61adc7bc8a471a0e4c54436893b0f9a107c40c8add02890046003800d001607dc07f8743249a121400881070662460420f813e8023001c00087cd00062064051400b809a000600b800104d21eec0ef400180020684003800b0012009c10980030026085c10f8001003200440fb81770c36005c046801b0f1e1ac4132870f00ee1fdc00e40198016000404d81a08003001c006800b002e002410f867b0026085c01380030002040c00c81f7003e1d0c08c81250dd1007e00691390b450066003800d002a004c10b821f03d6089c00580090cf6023401382130dfa000c09187430446168c2128a3d146a29044fe896512da23043b7912115f628c40d985ad061a006442980a91169006600a80070032007c2b28abd02ae23641fd80c90519007e32f83f30f590066003832f065a0fc417e85650cbd005e00b81df000e003400a801903ee002c0138003011a01fc10f8013002e05dc00485e7042619ec4348a3d13fa1dbc51d8e1311f228d410b861b00361ae4111877b27224a540478e728037003400a86fd07320cac19485e70cf621a451e89fd0ede28fc4ec8a3512da28ec709915f08c215943698993025e149440582530ec10066003800b043e005c0bb80190136070200cc1a1002f003400a80070016009c0018009011a084c10f867b002621a451e89fd0ede28fc4ec8a3512da28ec709807f042e1bf400b81f700320cc40a080e10aba1594194832b0da604bc111877b26f1006600680070016002401382130006004c10b821f002e004405d81f7011a19ec4348a3d13fa1dbc51d8e1311f201fc11181af0ef64e4412792951ce60884112874109f2) (ReplayFast.packedGroup 1 0x6077c003800302ee044c000400380024d540008153001a001c0058003001e085c0fb800500020024081821f075a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457220 : (runProg 6 (evenMask 217) (s2457220,get4 s2457220 0) p2457220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h58 h59 h61 h84 h100 h105 h112 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457220 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3810,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1456,Z4153,Z1456,Z1456⟩,Z2126⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z974,Z3922,Z974,Z974⟩,Z1545,Z2335⟩,⟨⟨Z493,Z3445,Z493,Z493⟩,⟨(R u71 Z1155 71),Z3995,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1715 u36 36),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3616,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1346 u59 59),Z4068,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1902 u69 69),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2837 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3854,Z845,Z845⟩,Z1482,Z2183⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3303 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3940,Z1037,Z1037⟩,Z1571,Z2365⟩,⟨⟨Z524,Z3495,Z524,Z524⟩,⟨(R u57 Z1223 57),Z4013,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1760,Z2545⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R u70 Z1941 70),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u120 Z2893 120) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z894 u84 84),Z3879,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1505,(R u44 Z2235 44)⟩,⟨⟨(R u65 Z408 65),Z3339,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z3959,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1609 u64 64),Z2394⟩,⟨⟨Z567,Z3534,Z567,Z567⟩,⟨(R u121 Z1260 121),Z4031,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1828 100),Z2583⟩,⟨⟨Z709,Z3727,Z709,Z709⟩,⟨Z1391,Z4116,Z1391,Z1391⟩,(R u7 Z1978 7),Z2745⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3096 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z3904,Z942,Z942⟩,Z1528,(R Z2302 u61 61)⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u7 Z1116 7),Z3977,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1653 1),(R Z2432 u112 112)⟩,⟨⟨(R Z606 u5 5),Z3577,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1297,Z4049,Z1297,Z1297⟩,Z1864,(R Z2620 u59 59)⟩,⟨⟨Z746,Z3774,Z746,Z746⟩,⟨(R Z1423 u84 84),Z4134,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R u120 (R u100 Z2043 100) 120),(R Z2779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3818,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1462,Z4159,Z1462,Z1462⟩,Z2135⟩,⟨⟨(R u71 Z310 71),(R (R Z3237 u59 59) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3926,Z1004,Z1004⟩,Z1550,Z2341⟩,⟨⟨Z500,Z3465,Z500,Z500⟩,⟨Z1164,(R Z3999 u112 112),Z1164,Z1164⟩,(R u100 Z1721 100),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z647 6),Z3629,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1350,Z4072,Z1350,Z1350⟩,(R u6 Z1909 6),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2841 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z854,Z3861,Z854,Z854⟩,Z1487,Z2214⟩,⟨⟨(R u1 Z373 1),Z3317,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,(R Z3945 u84 84),Z1045,Z1045⟩,Z1576,(R Z2377 u112 112)⟩,⟨⟨Z528,Z3506,Z528,Z528⟩,⟨(R u57 Z1231 57),Z4017,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1771 u36 36),Z2554⟩,⟨⟨Z682,Z3690,Z682,Z682⟩,⟨Z1379,Z4092,Z1379,Z1379⟩,(R u70 Z1950 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z141,(R u128 (R u120 Z2902 120) 128),Z141,Z141⟩,⟨Z900,Z3883,Z900,Z900⟩,Z1510,(R u44 (R Z2247 u36 36) 44)⟩,⟨⟨Z422,Z3353,Z422,Z422⟩,⟨(R u70 Z1086 70),(R Z3963 u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1613 u64 64),Z2401⟩,⟨⟨(R Z578 u108 108),Z3548,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1270,(R Z4035 u84 84),Z1270,Z1270⟩,(R u100 Z1837 100),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3739,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4121,Z1395,Z1395⟩,(R u71 Z1993 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u84 84),Z3908,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1532,Z2317⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u7 Z1124 7),(R Z3981 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1661,(R u44 Z2440 44)⟩,⟨⟨Z613,Z3593,Z613,Z613⟩,⟨Z1312,Z4054,Z1312,Z1312⟩,(R Z1875 u5 5),Z2636⟩,⟨⟨Z755,Z3780,Z755,Z755⟩,⟨Z1429,Z4139,Z1429,Z1429⟩,(R u57 Z2072 57),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3825,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1471,Z4166,Z1471,Z1471⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3930,Z1022,Z1022⟩,Z1561,Z2346⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨(R Z1187 u56 56),Z4003,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z653 6),Z3642,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1359,Z4077,Z1359,Z1359⟩,(R u6 Z1921 6),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2846,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z863,Z3866,Z863,Z863⟩,Z1492,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3321,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3949,Z1057,Z1057⟩,Z1582,Z2382⟩,⟨⟨(R u44 Z540 44),Z3512,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1237,Z4022,Z1237,Z1237⟩,(R u100 Z1778 100),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3703,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4096,Z1383,Z1383⟩,(R u7 Z1962 7),Z2729⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2927 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z3895,Z913,Z913⟩,Z1514,Z2283⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3967,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u128 Z1623 128),Z2421⟩,⟨⟨Z584,Z3564,Z584,Z584⟩,⟨Z1275,(R (R Z4040 u84 84) u112 112),Z1275,Z1275⟩,(R (R u100 Z1847 100) u108 108),Z2595⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4125,Z1407,Z1407⟩,(R u71 Z2000 71),Z2759⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3183 u58 58) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z955,Z3912,Z955,Z955⟩,Z1536,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z469,Z3418,Z469,Z469⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),(R Z2459 u64 64)⟩,⟨⟨Z622,Z3602,Z622,Z622⟩,⟨(R Z1320 u122 122),Z4058,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1884,(R Z2644 u123 123)⟩,⟨⟨Z771,Z3787,Z771,Z771⟩,⟨Z1440,(R Z4144 u112 112),Z1440,Z1440⟩,(R u57 Z2080 57),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2833 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3837,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 (R u120 Z3295 120) 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3936,Z1031,Z1031⟩,Z1565,Z2360⟩,⟨⟨Z516,Z3486,Z516,Z516⟩,⟨(R u120 Z1204 120),Z4009,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3661,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1371 u123 123),(R Z4082 u112 112),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1926,Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3875,Z878,Z878⟩,Z1497,(R u44 Z2227 44)⟩,⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3953,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1586,Z2386⟩,⟨⟨Z556,Z3521,Z556,Z556⟩,⟨(R u121 Z1252 121),Z4026,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1786,Z2571⟩,⟨⟨(R u7 Z701 7),Z3718,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4101,Z1387,Z1387⟩,(R u7 Z1973 7),Z2736⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z3900,Z924,Z924⟩,Z1519,(R Z2297 u61 61)⟩,⟨⟨Z443,Z3380,Z443,Z443⟩,⟨(R u70 Z1103 70),Z3973,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1640,Z2427⟩,⟨⟨Z596,Z3570,Z596,Z596⟩,⟨(R Z1292 u58 58),(R Z4045 u84 84),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R u100 Z1851 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,⟨Z1414,Z4130,Z1414,Z1414⟩,Z2005,Z2770⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3200 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z964,Z3918,Z964,Z964⟩,Z1540,Z2331⟩,⟨⟨Z477,Z3434,Z477,Z477⟩,⟨(R u71 Z1148 71),Z3989,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨(R Z630 u69 69),Z3611,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1336,Z4063,Z1336,Z1336⟩,Z1892,Z2649⟩,⟨⟨(R Z791 u112 112),Z3803,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨(R Z1452 u61 61),Z4148,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2117,(R u120 Z2792 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2804,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3811,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1457,Z4155,Z1457,Z1457⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z975,(R Z3923 u112 112),Z975,Z975⟩,Z1546,Z2337⟩,⟨⟨Z495,Z3446,Z495,Z495⟩,⟨(R u71 Z1156 71),Z3996,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1716 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3617,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),(R Z4069 u112 112),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1903 u69 69),Z2675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2838 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3858,Z847,Z847⟩,Z1484,Z2185⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R u120 Z3305 120) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3942,Z1039,Z1039⟩,Z1572,Z2372⟩,⟨⟨Z525,Z3500,Z525,Z525⟩,⟨(R u57 Z1225 57),Z4014,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1763,Z2548⟩,⟨⟨(R u70 Z676 70),Z3675,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1376,Z4088,Z1376,Z1376⟩,(R u70 Z1944 70),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R u120 Z2896 120) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z895 u84 84),Z3880,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1506,(R u44 Z2236 44)⟩,⟨⟨(R u65 Z411 65),Z3341,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z3960,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1610 u64 64),Z2396⟩,⟨⟨(R Z575 u108 108),Z3545,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1261 121),(R Z4032 u84 84),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1829 100),Z2586⟩,⟨⟨(R u71 Z714 71),Z3733,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4117,Z1392,Z1392⟩,Z1979,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z945 u84 84),(R Z3905 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1529,Z2304⟩,⟨⟨Z454,Z3388,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3978,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1655 1),(R Z2433 u112 112)⟩,⟨⟨Z609,Z3579,Z609,Z609⟩,⟨Z1306,Z4050,Z1306,Z1306⟩,Z1866,Z2624⟩,⟨⟨Z749,Z3775,Z749,Z749⟩,⟨(R Z1426 u84 84),Z4135,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R u120 (R u100 Z2049 100) 120),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2819,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3820,Z814,Z814⟩,⟨Z1465,Z4160,Z1465,Z1465⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z311 71),(R u128 Z3245 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3927,Z1013,Z1013⟩,Z1552,Z2342⟩,⟨⟨Z501,Z3467,Z501,Z501⟩,⟨Z1168,(R Z4000 u112 112),Z1168,Z1168⟩,(R u100 Z1722 100),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z648 6),Z3632,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1353,Z4074,Z1353,Z1353⟩,(R u6 Z1912 6),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2843,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z856,Z3862,Z856,Z856⟩,Z1488,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3318,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,(R Z3946 u84 84),Z1048,Z1048⟩,Z1578,(R Z2378 u112 112)⟩,⟨⟨(R u44 Z534 44),Z3508,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1232 57),Z4018,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1774 100),Z2560⟩,⟨⟨Z686,Z3691,Z686,Z686⟩,⟨Z1380,Z4093,Z1380,Z1380⟩,(R u70 Z1951 70),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u128 (R u120 Z2903 120) 128),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z902,Z3884,Z902,Z902⟩,Z1511,Z2276⟩,⟨⟨Z424,Z3355,Z424,Z424⟩,⟨(R u70 Z1089 70),(R Z3964 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1614,Z2404⟩,⟨⟨(R Z579 u108 108),Z3550,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1271,(R Z4037 u84 84),Z1271,Z1271⟩,(R u100 Z1838 100),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3741,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1402,Z4122,Z1402,Z1402⟩,(R u71 Z1994 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z950,Z3909,Z950,Z950⟩,Z1533,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨(R u7 Z1126 7),(R Z3982 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1670 65),(R u44 Z2442 44)⟩,⟨⟨Z616,Z3594,Z616,Z616⟩,⟨(R Z1317 u122 122),(R Z4055 u112 112),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1880,Z2639⟩,⟨⟨Z758,Z3783,Z758,Z758⟩,⟨Z1434,(R Z4140 u112 112),Z1434,Z1434⟩,(R u57 Z2074 57),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3830,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1475,Z4167,Z1475,Z1475⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨Z315,(R u128 Z3291 128),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3933,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1562,Z2348⟩,⟨⟨Z507,Z3477,Z507,Z507⟩,⟨Z1191,Z4004,Z1191,Z1191⟩,(R u100 Z1730 100),(R u121 Z2528 121)⟩,⟨⟨Z656,Z3644,Z656,Z656⟩,⟨Z1360,Z4079,Z1360,Z1360⟩,(R u6 Z1923 6),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2847,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z866,Z3868,Z866,Z866⟩,Z1493,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z385 1),Z3322,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z3950,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1583,Z2383⟩,⟨⟨Z548,Z3515,Z548,Z548⟩,⟨(R u121 Z1246 121),Z4023,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1780 100),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z4097,Z1384,Z1384⟩,(R u7 Z1967 7),Z2730⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2928 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,Z3896,Z916,Z916⟩,Z1516,Z2285⟩,⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R u70 Z1097 70),Z3968,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u128 Z1626 128),Z2422⟩,⟨⟨Z586,Z3566,Z586,Z586⟩,⟨Z1277,(R Z4041 u84 84),Z1277,Z1277⟩,(R u100 Z1848 100),Z2601⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,Z4126,Z1408,Z1408⟩,(R u71 Z2002 71),Z2760⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3184 u58 58) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z958,Z3913,Z958,Z958⟩,Z1537,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3986,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1682 65),Z2488⟩,⟨⟨Z625,Z3603,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4060,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨Z777,Z3789,Z777,Z777⟩,⟨Z1442,(R Z4145 u112 112),Z1442,Z1442⟩,(R u57 Z2081 57),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2834 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3839,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),Z2170⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3297 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3937,Z1032,Z1032⟩,Z1566,Z2361⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨(R Z1210 u84 84),Z4010,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1744,Z2537⟩,⟨⟨(R u70 Z668 70),Z3663,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1372 u123 123),Z4083,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1935 70),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u120 Z2887 120) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3876,Z880,Z880⟩,Z1499,(R u44 Z2229 44)⟩,⟨⟨(R u65 Z399 65),Z3331,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3954,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1587,Z2388⟩,⟨⟨Z558,Z3522,Z558,Z558⟩,⟨(R u121 Z1255 121),Z4027,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1789,Z2573⟩,⟨⟨(R u7 Z703 7),Z3719,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,Z4113,Z1388,Z1388⟩,(R u7 Z1974 7),Z2738⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3901,Z935,Z935⟩,Z1520,(R Z2299 u61 61)⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨Z1105,Z3974,Z1105,Z1105⟩,(R u1 Z1644 1),(R Z2429 u112 112)⟩,⟨⟨Z599,Z3572,Z599,Z599⟩,⟨(R Z1293 u58 58),(R Z4046 u84 84),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1852,(R Z2616 u59 59)⟩,⟨⟨Z742,Z3763,Z742,Z742⟩,⟨Z1417,Z4131,Z1417,Z1417⟩,Z2011,Z2771⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3209 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z966,Z3919,Z966,Z966⟩,Z1541,Z2332⟩,⟨⟨Z480,Z3437,Z480,Z480⟩,⟨(R u71 Z1150 71),Z3990,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,(R u57 Z2497 57)⟩,⟨⟨(R Z631 u69 69),Z3613,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1343,Z4064,Z1343,Z1343⟩,Z1895,Z2651⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,⟨(R Z1453 u61 61),Z4150,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2121 44),(R u120 Z2793 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),Z3816,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1459,Z4156,Z1459,Z1459⟩,(R u44 Z2130 44)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z976,(R Z3924 u112 112),Z976,Z976⟩,Z1547,Z2339⟩,⟨⟨Z496,Z3452,Z496,Z496⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,(R Z1717 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3619,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1904 u69 69),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2839 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3859,Z849,Z849⟩,Z1485,Z2188⟩,⟨⟨Z368,(R u128 (R u120 Z3308 120) 128),Z368,Z368⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,Z1573,Z2374⟩,⟨⟨Z526,Z3501,Z526,Z526⟩,⟨(R u57 Z1226 57),(R Z4015 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1768 u36 36),Z2551⟩,⟨⟨(R u70 Z677 70),Z3686,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4089,Z1377,Z1377⟩,(R u70 Z1946 70),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u120 Z2899 120) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z897 u84 84),Z3881,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1508,(R u44 Z2239 44)⟩,⟨⟨(R Z417 u105 105),Z3351,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1077 6),Z3961,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1611 u64 64),Z2398⟩,⟨⟨(R Z576 u108 108),Z3546,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1263,(R Z4033 u84 84),Z1263,Z1263⟩,(R u100 Z1832 100),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3735,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4118,Z1393,Z1393⟩,(R u71 Z1988 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3158,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z947 u84 84),(R Z3906 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1530,Z2306⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3979,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1658 1),(R u44 Z2436 44)⟩,⟨⟨Z610,Z3589,Z610,Z610⟩,⟨Z1307,Z4052,Z1307,Z1307⟩,Z1869,Z2632⟩,⟨⟨Z751,Z3776,Z751,Z751⟩,⟨(R Z1427 u84 84),Z4137,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R u57 Z2067 57),(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2820,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1466,Z4161,Z1466,Z1466⟩,Z2161⟩,⟨⟨(R u71 Z312 71),(R u128 Z3246 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1017,Z3928,Z1017,Z1017⟩,Z1553,Z2343⟩,⟨⟨Z503,Z3469,Z503,Z503⟩,⟨Z1174,Z4001,Z1174,Z1174⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z650 6),Z3635,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1354,Z4075,Z1354,Z1354⟩,(R u6 Z1914 6),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2844,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z858,Z3863,Z858,Z858⟩,Z1490,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3319,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z3947,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1579,(R Z2379 u112 112)⟩,⟨⟨(R u44 Z536 44),Z3509,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u57 Z1234 57),Z4019,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1775 100),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3696,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1381,(R Z4094 u112 112),Z1381,Z1381⟩,Z1952,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u120 Z2908 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z905,Z3885,Z905,Z905⟩,Z1512,Z2280⟩,⟨⟨Z427,Z3357,Z427,Z427⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u128 Z1617 128),Z2419⟩,⟨⟨Z580,Z3555,Z580,Z580⟩,⟨Z1272,(R Z4038 u84 84),Z1272,Z1272⟩,(R u100 Z1841 100),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3746,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,Z4123,Z1404,Z1404⟩,(R u71 Z1997 71),Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3910,Z952,Z952⟩,Z1534,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),(R u44 Z2446 44)⟩,⟨⟨Z618,Z3596,Z618,Z618⟩,⟨(R Z1318 u122 122),Z4056,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1881,(R Z2641 u123 123)⟩,⟨⟨Z760,Z3784,Z760,Z760⟩,⟨Z1436,(R Z4141 u112 112),Z1436,Z1436⟩,(R u57 Z2076 57),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2829 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 (R u120 Z3292 120) 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3934,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1563,Z2351⟩,⟨⟨Z510,Z3479,Z510,Z510⟩,⟨(R u120 Z1193 120),Z4005,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u100 Z1731 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z3645,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4080,Z1365,Z1365⟩,(R u6 Z1924 6),Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2849,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3873,Z868,Z868⟩,Z1494,(R u44 Z2224 44)⟩,⟨⟨(R u1 Z386 1),Z3323,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z3951,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1584,Z2384⟩,⟨⟨Z554,Z3517,Z554,Z554⟩,⟨(R u121 Z1249 121),(R Z4024 u112 112),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1783,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3710,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,Z4099,Z1385,Z1385⟩,(R u7 Z1968 7),Z2732⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z919,Z3897,Z919,Z919⟩,Z1517,Z2289⟩,⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R u70 Z1100 70),Z3969,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u128 Z1629 128),Z2424⟩,⟨⟨Z587,Z3568,Z587,Z587⟩,⟨Z1280,(R Z4042 u84 84),Z1280,Z1280⟩,(R (R u100 Z1849 100) u108 108),Z2607⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,(R u71 Z2003 71),Z2761⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u128 Z3198 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3914,Z962,Z962⟩,Z1538,Z2329⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1685 65),(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3608,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4061,Z1322,Z1322⟩,Z1889,(R Z2646 u123 123)⟩,⟨⟨(R Z787 u112 112),Z3792,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨(R Z1450 u61 61),(R Z4146 u112 112),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2083 57),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2835 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3840,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),(R u44 Z2175 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 (R u120 Z3299 120) 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3938,Z1034,Z1034⟩,Z1567,Z2362⟩,⟨⟨Z521,Z3489,Z521,Z521⟩,⟨Z1216,Z4011,Z1216,Z1216⟩,Z1746,Z2541⟩,⟨⟨(R u70 Z670 70),Z3665,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z4084,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1938 70),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R u120 Z2890 120) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3877,Z889,Z889⟩,Z1500,(R u44 Z2230 44)⟩,⟨⟨(R u65 Z402 65),Z3333,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3957,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1589,Z2390⟩,⟨⟨Z561,Z3524,Z561,Z561⟩,⟨(R u121 Z1257 121),Z4029,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1798,Z2577⟩,⟨⟨(R u7 Z704 7),Z3721,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4114,Z1389,Z1389⟩,(R u7 Z1976 7),Z2739⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u44 Z3072 44),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3902,Z937,Z937⟩,Z1525,(R Z2300 u61 61)⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨Z1110,Z3975,Z1110,Z1110⟩,(R u1 Z1647 1),(R Z2430 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3574,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),(R Z4047 u84 84),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1860,(R Z2618 u59 59)⟩,⟨⟨Z743,Z3767,Z743,Z743⟩,⟨Z1420,(R Z4132 u112 112),Z1420,Z1420⟩,Z2013,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3211,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z972,Z3920,Z972,Z972⟩,Z1543,Z2333⟩,⟨⟨Z484,Z3441,Z484,Z484⟩,⟨(R u71 Z1152 71),Z3993,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,(R u57 Z2499 57)⟩,⟨⟨Z633,Z3614,Z633,Z633⟩,⟨(R Z1344 u59 59),Z4066,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1454 u61 61),Z4151,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2122,(R u120 Z2794 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3817,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1460,Z4157,Z1460,Z1460⟩,(R u44 Z2132 44)⟩,⟨⟨(R u71 Z309 71),(R (R Z3236 u59 59) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1549,Z2340⟩,⟨⟨Z499,Z3458,Z499,Z499⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,(R u100 Z1720 100),Z2511⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1349,Z4071,Z1349,Z1349⟩,Z1905,(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z35,(R u120 Z2840 120),Z35,Z35⟩,⟨Z850,Z3860,Z850,Z850⟩,Z1486,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z370 1),(R u128 (R Z3313 u112 112) 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3944,Z1043,Z1043⟩,Z1575,(R Z2376 u112 112)⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,⟨(R u57 Z1229 57),Z4016,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1770 u36 36),Z2553⟩,⟨⟨(R u70 Z679 70),Z3689,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4091,Z1378,Z1378⟩,(R u70 Z1949 70),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R u120 Z2900 120) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3882,Z898,Z898⟩,Z1509,(R u44 Z2242 44)⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨Z1079,Z3962,Z1079,Z1079⟩,(R Z1612 u64 64),Z2399⟩,⟨⟨(R Z577 u108 108),Z3547,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1269,(R Z4034 u84 84),Z1269,Z1269⟩,(R u100 Z1835 100),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3737,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,Z4120,Z1394,Z1394⟩,(R u71 Z1991 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3178,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u84 84),Z3907,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1531,Z2311⟩,⟨⟨Z459,Z3410,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3980,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1659 1),Z2439⟩,⟨⟨Z612,Z3591,Z612,Z612⟩,⟨Z1309,Z4053,Z1309,Z1309⟩,(R Z1874 u5 5),Z2633⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,⟨Z1428,Z4138,Z1428,Z1428⟩,(R u57 Z2070 57),(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1468,Z4165,Z1468,Z1468⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),(R u128 Z3247 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3929,Z1019,Z1019⟩,Z1555,Z2345⟩,⟨⟨Z504,Z3470,Z504,Z504⟩,⟨(R Z1186 u56 56),Z4002,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z651 6),Z3641,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1356,Z4076,Z1356,Z1356⟩,(R u6 Z1915 6),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2845,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z860,Z3864,Z860,Z860⟩,Z1491,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3320,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3948,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1581,(R Z2381 u112 112)⟩,⟨⟨(R u44 Z537 44),Z3510,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1235 57),Z4021,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1777 100),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3701,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1382,Z4095,Z1382,Z1382⟩,Z1958,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2926 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z907,Z3886,Z907,Z907⟩,Z1513,Z2281⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u128 Z1620 128),Z2420⟩,⟨⟨Z583,Z3563,Z583,Z583⟩,⟨Z1274,(R Z4039 u84 84),Z1274,Z1274⟩,(R (R u100 Z1846 100) u108 108),Z2594⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1405,(R Z4124 u112 112),Z1405,Z1405⟩,(R u71 Z1999 71),Z2758⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3182 u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3911,Z953,Z953⟩,Z1535,(R Z2326 u125 125)⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1676 65),(R u44 Z2448 44)⟩,⟨⟨Z619,Z3598,Z619,Z619⟩,⟨(R Z1319 u122 122),Z4057,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1883,(R Z2642 u123 123)⟩,⟨⟨Z761,Z3786,Z761,Z761⟩,⟨Z1439,(R Z4142 u112 112),Z1439,Z1439⟩,(R u57 Z2078 57),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2830 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3835,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3294 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3935,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1564,Z2355⟩,⟨⟨Z513,Z3483,Z513,Z513⟩,⟨(R u120 Z1198 120),Z4006,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u100 Z1733 100),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3651,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1370 u123 123),Z4081,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2850,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3874,Z876,Z876⟩,Z1496,(R u44 Z2226 44)⟩,⟨⟨Z391,Z3327,Z391,Z391⟩,⟨(R u6 Z1065 6),Z3952,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1585,Z2385⟩,⟨⟨Z555,Z3519,Z555,Z555⟩,⟨(R u121 Z1251 121),Z4025,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1784,Z2570⟩,⟨⟨(R u7 Z700 7),Z3716,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,Z4100,Z1386,Z1386⟩,(R u7 Z1971 7),Z2733⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2943 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3899,Z921,Z921⟩,Z1518,Z2294⟩,⟨⟨Z442,Z3378,Z442,Z442⟩,⟨(R u70 Z1102 70),Z3970,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,Z2425⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨(R Z1291 u58 58),(R Z4043 u84 84),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R u100 Z1850 100) u108 108),Z2613⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,⟨Z1413,Z4129,Z1413,Z1413⟩,(R u71 Z2004 71),Z2762⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3199 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3917,Z963,Z963⟩,Z1539,Z2330⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1687 u105 105),(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z3610,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4062,Z1333,Z1333⟩,Z1890,Z2647⟩,⟨⟨(R Z789 u112 112),Z3801,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1451 u61 61),Z4147,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2086,(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2836 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3841,Z840,Z840⟩,Z1481,Z2181⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 (R u120 Z3301 120) 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3939,Z1035,Z1035⟩,Z1569,Z2363⟩,⟨⟨Z522,Z3491,Z522,Z522⟩,⟨(R u57 Z1220 57),Z4012,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1758,Z2542⟩,⟨⟨(R u70 Z673 70),Z3668,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1374 u123 123),Z4085,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1940 70),Z2710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2892 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z892 u84 84),Z3878,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1502,(R u44 Z2233 44)⟩,⟨⟨(R u65 Z405 65),Z3335,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3958,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1590,Z2392⟩,⟨⟨Z564,Z3525,Z564,Z564⟩,⟨(R u121 Z1258 121),Z4030,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1826 100),Z2579⟩,⟨⟨(R u7 Z706 7),Z3725,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,(R Z4115 u112 112),Z1390,Z1390⟩,(R u7 Z1977 7),Z2742⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z3903,Z939,Z939⟩,Z1526,(R Z2301 u61 61)⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨(R u7 Z1113 7),Z3976,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1649 1),(R Z2431 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3575,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z4048,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1863,(R Z2619 u59 59)⟩,⟨⟨Z745,Z3773,Z745,Z745⟩,⟨(R Z1422 u84 84),Z4133,(R Z1422 u84 84),(R Z1422 u84 84)⟩,(R (R Z2034 u36 36) u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3231,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z973,Z3921,Z973,Z973⟩,Z1544,Z2334⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨(R u71 Z1153 71),Z3994,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3615,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1345 u59 59),Z4067,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨(R u1 Z798 1),Z3809,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1455,Z4152,Z1455,Z1455⟩,Z2124,Z2796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457220 ok2457220)
