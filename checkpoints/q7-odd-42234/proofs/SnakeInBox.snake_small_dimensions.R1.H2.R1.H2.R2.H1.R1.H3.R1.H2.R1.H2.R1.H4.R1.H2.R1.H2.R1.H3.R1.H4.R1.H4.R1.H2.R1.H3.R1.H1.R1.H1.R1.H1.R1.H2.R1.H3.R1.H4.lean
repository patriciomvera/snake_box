import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2473544 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712007864) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 15704342533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 864795044384964764) (lf 8120885273)) (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 12986944728738600452128)) (node (node (lf 963870386419851398) (lf 3440961) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132504104607917) (lf 116560715481146) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3441009) (lf 14966841503) (lf 14966841503)) (lf 35737953542169) (lf 62127843434569) (lf 62129856929839))) (node (node (node (lf 1597603) (lf 25636487230) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 12482723847) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405487) (lf 14698504347)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 1785880) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 92484965266054652776169490) (lf 128655746220096) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206509461699) (lf 9150634525732254580904)) (node (node (lf 1008911880453062800) (lf 3187075) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115288703145) (lf 8855446076609772716176) (lf 132507192058063))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779502624) (lf 123709890928845)) (node (node (lf 1220629) (lf 3326251) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 125355600674856) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (node (lf 103366241058964) (lf 126458065109076) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 62129722712165)) (node (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 11584825526706189451290) (lf 5704818709) (lf 1657386792661942320))) (node (node (node (lf 1417361) (lf 3195149) (lf 1417361) (lf 1417361)) (node (lf 32438613270563) (lf 12482723857) (lf 32438613270563) (lf 32438613270563)) (lf 106115557105825) (lf 123710025162959)) (node (node (lf 954862087519248516) (lf 3473719) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737416622121) (lf 131953475846196) (lf 35737416622121) (lf 35737416622121)) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (node (lf 104465954168982) (lf 16644784248) (lf 104465954168982) (lf 104465954168982)) (lf 6375989323) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 12885426181) (lf 125905692598437) (lf 125905692598437)) (lf 4362575917) (lf 52232641470487) (lf 9445818464107210014928)))) (node (node (node (node (lf 286739) (lf 1925307) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 16643981317) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211759) (lf 8120868937)) (node (node (lf 1433735) (lf 3490073) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 16107044881) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 123710025113761)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 125356808634426) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1044945627757707400) (lf 132506789388489)) (node (node (lf 53330676293663) (lf 3359091) (lf 53330676293663) (lf 53330676293663)) (lf 66524279119897) (lf 62128917192777) (lf 7584210991))) (node (node (node (lf 172037) (lf 141303956250849) (lf 172037) (lf 172037)) (node (lf 31338833174565) (lf 13422362631) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309487) (lf 6510321749)) (node (node (lf 1543675923) (lf 3309863) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 15704342552) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 117661166649416) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398221003) (lf 61030211084387)) (node (node (lf 6644080675) (lf 3416479) (lf 6644080675) (lf 6644080675)) (lf 864792845495992488) (lf 5839151171) (lf 1080995317913796814))) (node (node (node (lf 79791760533807327459983364) (lf 3293443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 16107044871) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 995415378645057692)) (node (node (lf 46732801122323) (lf 3309873) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 136350717116456) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 129757943210148)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (node (lf 30239992635415) (lf 14631485526) (lf 30239992635415) (lf 30239992635415)) (lf 14832771277) (lf 7315742821)) (node (node (lf 55528894308389) (lf 1089553) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 14765695172) (lf 141303419363561))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 13422362641) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 1008928926708973774)) (node (node (lf 47832447000599) (lf 3391803) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 109963377180726) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489704943750) (lf 130857454854342)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 130307900350669)) (node (node (lf 8412490009117514285188) (lf 14227767301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95507501207548606221221916) (lf 14899929238) (lf 9445818464106941382832)))) (node (node (node (node (lf 1204357) (lf 25502253148) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 196615) (lf 127005875314855) (lf 127005875314855)) (lf 4362592287) (lf 6510157849)) (node (node (lf 1695919) (lf 3277083) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 11274616856) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 1153045214564942032)) (node (node (lf 84626873552489231146975240) (lf 3162439) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 58829040083011) (lf 128108474212521)) (node (node (lf 87045020344130017658339344) (lf 3539315) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 66524279021593) (lf 132505178595529) (lf 7449960527))) (node (node (node (lf 1220741) (lf 141303889133792) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 14362001415) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 864796144299262110) (lf 6241820749)) (node (node (lf 1812127763) (lf 3457321) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 100066832859176) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 1876069)) (node (node (lf 1286173) (lf 3277139) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 126457259802696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 13355938164705535475786)) (node (node (lf 6644129827) (lf 3539325) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 6241820755) (lf 1076488969238724782))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (node (lf 128105521225897) (lf 196625) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389089) (lf 6510338127)) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 109963242962996) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 1892455)) (node (node (lf 12684861589) (lf 3162467) (lf 12684861589) (lf 12684861589)) (node (lf 11437233557518980268054) (lf 128657222615126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906611405) (lf 7315742765)) (node (node (lf 88255274414894044026257412) (lf 11274616837) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 33539064504365) (lf 120960574849172) (lf 132507191877809))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 14362001425) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545760) (lf 1004422578034032798)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 123157516910646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5436416071) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3457387) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136309) (lf 131956697071716) (lf 66524279136309) (lf 66524279136309)) (lf 13893198023) (lf 1080994218402152652)) (node (node (lf 1368103) (lf 1785861) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 5839167561) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 208914457788476) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 12080021511) (lf 127005875364007) (lf 127005875364007)) (lf 4228309039) (lf 14967087323)) (node (node (lf 270353) (lf 3424547) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 12885426200) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 1153045214564843680)) (node (node (lf 1270031589472165906) (lf 3424585) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3691405347) (lf 14631305280) (lf 3691405347) (lf 3691405347)) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 123708011454623) (lf 3424633) (lf 123708011454623) (lf 123708011454623)) (lf 136901614297269) (lf 132506252353737) (lf 110620845065368920025317422))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 15033171975) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738222010417) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 1603336999258325028)) (node (node (lf 6241361947) (lf 3424599) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 13355938164155175485482)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 34638576115755) (lf 51132995624981) (lf 1657386792662171728))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 12913153249393488019486)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 1612349146651181094)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (node (lf 105015777091735) (lf 15302606948) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 7584194637)) (node (node (lf 99517413499043) (lf 12214255621) (lf 99517413499043) (lf 99517413499043)) (lf 4094124061) (lf 6376054855) (lf 132507057660081))) (node (node (node (lf 385055) (lf 3522835) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 15033171985) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 6510338129)) (node (node (lf 118209782145171) (lf 3309887) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 131953610063926) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (node (lf 31339772715033) (lf 136354877866086) (lf 31339772715033) (lf 31339772715033)) (lf 16040714439) (lf 1080994217999302828)) (node (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 864795044787683500) (lf 8120967255) (lf 141303956185273))))) (node (node (node (node (node (lf 548869) (lf 140754200363192) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 15704563818) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 6510256201)) (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 15436226662) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607913) (lf 117660227125306) (lf 132504104607913) (lf 132504104607913)) (lf 1044949476249747652) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3457393) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524816023605) (lf 62128917192783) (lf 7584211047))) (node (node (node (lf 873787397950718084) (lf 25636356158) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 12483354682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3162407) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 15033171992) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 9150666052579047833768)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (lf 136902151184565) (lf 5839167571) (lf 132507192058031))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 15436144742) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238511067168) (lf 123709890928797)) (node (node (lf 29138736029715) (lf 3457325) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 126455112319016) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 128657088397396) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 7584194667)) (node (node (lf 55528894275619) (lf 1089543) (lf 55528894275619) (lf 55528894275619)) (lf 11584834533905444192282) (lf 51132995510293) (lf 1657386792527724592))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 123710025162911)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (node (lf 101167352037526) (lf 125359358771296) (lf 101167352037526) (lf 101167352037526)) (lf 6375989319) (lf 132507057873125)) (node (node (lf 125906229469349) (lf 12885991488) (lf 125906229469349) (lf 125906229469349)) (lf 4362575901) (lf 12617996332616565440534) (lf 9445818464107210014896)))) (node (node (node (node (lf 548883) (lf 1794235) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211743) (lf 5704851481)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 2214797335) (lf 3195205) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827497287824) (lf 126456320278586) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1044949476249747592) (lf 132506789388457)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (lf 35737953443865) (lf 101553310987325458780586000) (lf 7449960551))) (node (node (node (lf 303109) (lf 141303956250817) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 13422878792) (lf 31339370061863) (lf 31339370061863)) (lf 105015911309471) (lf 53332555767837)) (node (node (lf 1812111379) (lf 3375401) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 16107044888) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 14631370824) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 61030211084331)) (node (node (lf 2886000675) (lf 3441021) (lf 2886000675) (lf 2886000675)) (lf 1116994424628740264) (lf 5839151123) (lf 1080995317913796782))) (node (node (node (lf 756683911430455428) (lf 3326211) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716705222821) (lf 16107233392) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 1008927826794610844)) (node (node (lf 29139004497941) (lf 3326257) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 127558718357668)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (lf 15906513101) (lf 59930565189709)) (node (node (lf 55528894341157) (lf 1187973) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 120960574849172) (lf 132507192074449))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 13422960712) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197630113) (lf 1008928926708973726)) (node (node (lf 30238650327059) (lf 3440955) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446953) (lf 116560447045686) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 130857454854310)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558581) (lf 136354475212896) (lf 35737953558581) (lf 35737953558581)) (lf 14027448519) (lf 130307900350637)) (node (node (lf 8412526037914533249156) (lf 14228168788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187765) (lf 14430027926) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335429) (lf 25502253116) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 1105944) (lf 100617059360931) (lf 100617059360931)) (lf 4228341815) (lf 8120967193)) (node (node (lf 927837191354318982) (lf 3178785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 12080021528) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 1013431976714698912)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 109964048269376) (lf 3557187619) (lf 3557187619)) (lf 58829174300739) (lf 136905372803273)) (node (node (lf 87046200935750735069642768) (lf 3252619) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 94300641436780481776779288) (lf 132506252353743) (lf 7449960495))) (node (node (node (lf 1351813) (lf 141303889133760) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145828) (lf 14362402902) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 860289795624386718) (lf 6241820701)) (node (node (lf 5570224147) (lf 3506473) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 102265856147496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 2214830107) (lf 3342675) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447589) (lf 128656283091016) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 13355938164705535475754)) (node (node (lf 87650737709102135901454371) (lf 3359103) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638710399027) (lf 5704933445) (lf 1974385))) (node (node (node (lf 630801) (lf 3482023) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 1187864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 6510338079)) (node (node (lf 99516339626131) (lf 3424565) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 116560312827956) (lf 12819226795) (lf 12819226795)) (lf 127007083520195) (lf 61029808365607)) (node (node (lf 14832345237) (lf 3195235) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835849238) (lf 131955757547606) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 7584194661)) (node (node (lf 95119098552483) (lf 11275378728) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 120960574849172) (lf 141303419347177))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 14362484822) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 84023517546408279781031942) (lf 3162431) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494649641645356941328) (lf 125356540198966) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5436416069) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3195245) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558569) (lf 136354743648356) (lf 35737953558569) (lf 35737953558569)) (lf 14966972619) (lf 1080994218402152620)) (node (node (lf 30239321546787) (lf 1785989) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665309) (lf 8120885333) (lf 203416228479026)))) (node (node (node (node (lf 1597575) (lf 208914457788476) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 12080701492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4228309023) (lf 14832853195)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 13422362648) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 1153045214430625952)) (node (node (lf 1270046982769180699) (lf 3457353) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3691405331) (lf 123158187999296) (lf 3691405331) (lf 3691405331)) (lf 120410282221763) (lf 9150666052579048063176)) (node (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (lf 106115288719529) (lf 8265082710607389065360) (lf 132507192090855))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 15033491552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35738221944865) (lf 123709890977949)) (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 117659019165736) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 13134568224772871192612)) (node (node (lf 2214830101) (lf 3178841) (lf 2214830101) (lf 2214830101)) (node (lf 103366442524836) (lf 14631469140) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 16040960235)) (node (node (lf 93469629776035) (lf 3473791) (lf 93469629776035) (lf 93469629776035)) (lf 11584834534455804051498) (lf 46734814781461) (lf 1657386792662171696))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 810733704834072708) (lf 3359031) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 1612345298024710182)) (node (node (lf 2214846491) (lf 3424613) (lf 2214846491) (lf 2214846491)) (node (lf 101717107859607) (lf 15436824678) (lf 101717107859607) (lf 101717107859607)) (lf 6376005711) (lf 7584194605)) (node (node (lf 125905692565667) (lf 12214902838) (lf 125905692565667) (lf 125905692565667)) (lf 35738221977645) (lf 6376054807) (lf 141303419314385))) (node (node (node (lf 647199) (lf 3178773) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 15033573472) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 6510338081)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 136351656640566) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136297) (lf 131957099724906) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 1957999)) (node (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 864795044787683484) (lf 6510272537) (lf 17181909224))))) (node (node (node (node (node (lf 286727) (lf 140754200363192) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 16107044869) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244535) (lf 8120967253)) (node (node (lf 1695889) (lf 3227927) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 15704342545) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 123710025212065)) (node (node (lf 13745439023113) (lf 3522881) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084346957107568115856) (lf 14631256122) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 936859236700815496) (lf 128108608430249)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (lf 31339638497305) (lf 62127843418185) (lf 62129856897103))) (node (node (node (lf 1089541) (lf 210014103650366) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 12885426183) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 1810525)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 15301640216) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 7181492323)) (node (node (lf 120407060603027) (lf 3293515) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 136352327729216) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 9150666052578913616040)) (node (node (lf 2885984291) (lf 3375485) (lf 2885984291) (lf 2885984291)) (lf 136901614280873) (lf 5704933443) (lf 131407411994831))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 15704342535) (lf 128104984289447) (lf 128104984289447)) (lf 11806208974138999439392) (lf 8265136760400524181660)) (node (node (lf 29139004465171) (lf 3178801) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3211615) (lf 10805813403) (lf 10805813403)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 62129722712141)) (node (node (lf 29140078370853) (lf 139269) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 12544200348022960848916) (lf 141303419363565))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 12885426193) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 122610245099727)) (node (node (lf 30238247673875) (lf 3211577) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416605737) (lf 102266795671606) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (node (lf 855785096552431766) (lf 126458870415456) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 132507057873101)) (node (node (lf 125906229502117) (lf 13422362629) (lf 125906229502117) (lf 125906229502117)) (lf 4094074925) (lf 122609976533143) (lf 8892402629997261095088)))) (node (node (node (node (lf 548899) (lf 15705260218) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 1187847) (lf 100617059377319) (lf 100617059377319)) (lf 4362592311) (lf 8120868889)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 16643981329) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 141302345474257)) (node (node (lf 3825410071) (lf 3227973) (lf 3825410071) (lf 3825410071)) (node (lf 8855301943827363070096) (lf 128655343566906) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1044949476249731208) (lf 136904835899593)) (node (node (lf 53330676293661) (lf 3424627) (lf 53330676293661) (lf 53330676293661)) (lf 66524816023593) (lf 101553901283135817486237712) (lf 61030076833871))) (node (node (node (lf 565253) (lf 141303956119745) (lf 565253) (lf 565253)) (node (lf 31339370061861) (lf 14227767303) (lf 31339370061861) (lf 31339370061861)) (lf 864796144299327662) (lf 6510321741)) (node (node (lf 3422724115) (lf 3408169) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 16643981336) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 123158724870216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 59930565173291)) (node (node (lf 3422871587) (lf 3473789) (lf 3422871587) (lf 3422871587)) (lf 1116998273120780456) (lf 12470386349580669698066) (lf 1080995317913600174))) (node (node (node (lf 900799099506311300) (lf 3350935) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128104984289445) (lf 16643981319) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744829) (lf 1826911)) (node (node (lf 46732801155093) (lf 3195187) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 102266661453876) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 129757741613220)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947558) (lf 125358687682646) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738501) (lf 59930565189677)) (node (node (lf 88253503491431971867082756) (lf 196613) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026781) (lf 14765695124) (lf 141303419363537))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 96218878664867) (lf 14227767313) (lf 96218878664867) (lf 96218878664867)) (lf 7121298999747529801888) (lf 1008928926708908190)) (node (node (lf 47832446984211) (lf 3522875) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 117659958689846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813353) (lf 126459138850916) (lf 31339772813353) (lf 31339772813353)) (lf 14966989007) (lf 132507057823949)) (node (node (lf 8412526040113556504708) (lf 14362001413) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 122060220711062) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 25502122044) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 11274616839) (lf 127005338427555) (lf 127005338427555)) (lf 4228341807) (lf 8120770585)) (node (node (lf 1187857) (lf 3211553) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 12214255640) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 1153045214564941984)) (node (node (lf 32437539397651) (lf 3227975) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 116561118134336) (lf 3557187603) (lf 3557187603)) (lf 1486230763086635074) (lf 136905372803241)) (node (node (lf 106113677910173) (lf 3375481) (lf 106113677910173) (lf 106113677910173)) (lf 106115288719541) (lf 123709085556937) (lf 7449927759))) (node (node (node (lf 1613957) (lf 141303889002688) (lf 1613957) (lf 1613957)) (node (lf 10920688686960707141640) (lf 1785863) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1581121) (lf 12839366271999003951132)) (node (node (lf 5570256915) (lf 3522857) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 105564391079976) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 1603340847750594628)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447573) (lf 131954818023496) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (lf 34638710399019) (lf 5704933397) (lf 62129856946257))) (node (node (node (lf 237573) (lf 3514795) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 6376054863)) (node (node (lf 117108525670547) (lf 3473717) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (lf 118211393167559) (lf 56631493189671)) (node (node (lf 14832607389) (lf 3228003) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579116744491030) (lf 136353804124246) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1695823) (lf 62129722662989)) (node (node (lf 99517145063587) (lf 12080021509) (lf 99517145063587) (lf 99517145063587)) (lf 4094124085) (lf 1761367) (lf 132507057856721))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 1785873) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933327044768) (lf 6510338141)) (node (node (lf 100615985488019) (lf 3211583) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 126456051843126) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (node (lf 35737953558553) (lf 128658296356966) (lf 35737953558553) (lf 35737953558553)) (lf 16040714443) (lf 1080994218401956012)) (node (node (lf 56627600613411) (lf 15033171973) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 5839167513) (lf 2039929)))) (node (node (node (node (lf 1335443) (lf 7449862207) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 12214255623) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96111964126363120197550110) (lf 14967070923)) (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 90673421238059478307651620) (lf 14227767320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 87421711769747) (lf 3490121) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 125357211287616) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 9150666052579048063144)) (node (node (lf 864779649745649808) (lf 3473785) (lf 864779649745649808) (lf 864779649745649808)) (lf 136902151184567) (lf 8855378520966094717072) (lf 132507192090831))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 15301640199) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568176) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 14631108648) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 1603340847750348836)) (node (node (lf 4093911069) (lf 3178845) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524820) (lf 123159530176596) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (lf 11584834534455804051482) (lf 6241820741) (lf 13577312605488510795824))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 123710025195727)) (node (node (lf 954848892909928580) (lf 3408183) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (node (lf 105015642742935) (lf 15705260138) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 7315693645)) (node (node (lf 125906229436579) (lf 12482723845) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 5839052823) (lf 141303419314353))) (node (node (node (lf 647215) (lf 3195157) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 6510321745)) (node (node (lf 819742003734659206) (lf 3375425) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766697) (lf 105565599039546) (lf 106114751766697) (lf 106114751766697)) (lf 110514274869385) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3375473) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136281) (lf 136355146301546) (lf 66524279136281) (lf 66524279136281)) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 56628540137507) (lf 15435874309) (lf 56628540137507) (lf 56628540137507)) (lf 864795044787617948) (lf 8120885321) (lf 140754200363192))))) (node (node (node (node (node (lf 548871) (lf 1925339) (lf 548871) (lf 548871)) (node (lf 96218610196643) (lf 16107217008) (lf 96218610196643) (lf 96218610196643)) (lf 4362592315) (lf 6510256153)) (node (node (lf 1302663) (lf 3424537) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 15704662122) (lf 1417261) (lf 1417261)) (lf 5570650179) (lf 141302345490641)) (node (node (lf 1677910037) (lf 3547567) (lf 1677910037) (lf 1677910037)) (node (lf 8855234388183685070992) (lf 123157785346106) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 3539313) (lf 35736342749209) (lf 35736342749209)) (lf 66524279119913) (lf 62128917192781) (lf 7584211023))) (node (node (node (lf 73733) (lf 210014103650366) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 12886007872) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372703) (lf 53332555767885)) (node (node (lf 1204243) (lf 3227943) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 15435874328) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 116561655005256) (lf 33538930286629) (lf 33538930286629)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 3422855203) (lf 3391869) (lf 3422855203) (lf 3422855203)) (lf 136902151184553) (lf 5704933395) (lf 131407411994799))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 15704580202) (lf 101716168335497) (lf 101716168335497)) (lf 106115691421881) (lf 1008927827197264028)) (node (node (lf 46731190509587) (lf 3211569) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 131952670539816) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 129757943210180)) (node (node (lf 10537361557) (lf 3277151) (lf 10537361557) (lf 10537361557)) (node (lf 34638441930791) (lf 136353669906516) (lf 34638441930791) (lf 34638441930791)) (lf 14027432133) (lf 62129722712109)) (node (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 121510330671253) (lf 132507192107217))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 12886089792) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3359035) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 105565330604086) (lf 62125695672361) (lf 62125695672361)) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (node (lf 104465886920854) (lf 128657893703776) (lf 104465886920854) (lf 104465886920854)) (lf 7449862223) (lf 132507057873069)) (node (node (lf 6641602578041397330052) (lf 13422862408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4094074909) (lf 14899929286) (lf 9445818464107209818288)))) (node (node (node (node (lf 9518817198302440767492) (lf 7315628093) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 1187975) (lf 127005338443943) (lf 127005338443943)) (lf 4362592303) (lf 8120967241)) (node (node (lf 1695903) (lf 3244315) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 16644186232) (lf 7315234859) (lf 7315234859)) (lf 111063963566275) (lf 123709890896033)) (node (node (lf 2214797333) (lf 3342661) (lf 2214797333) (lf 2214797333)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 136904835899561)) (node (node (lf 53330676293657) (lf 3473779) (lf 53330676293657) (lf 53330676293657)) (lf 66524816023577) (lf 123709085573321) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 141303419248833) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 14228185172) (lf 26940786647049) (lf 26940786647049)) (lf 864796144299327646) (lf 6510321693)) (node (node (lf 5570207763) (lf 3424553) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 98967321215016) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 106993846205060452603936802)) (node (node (lf 981886983952629915) (lf 3227987) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464594523139899412) (lf 125357748158536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 61030076801067)) (node (node (lf 3422904355) (lf 3506557) (lf 3422904355) (lf 3422904355)) (lf 1116998273120764072) (lf 1744981) (lf 1080995317645164718))) (node (node (node (lf 237585) (lf 3416479) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 16644104312) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389105) (lf 6510338135)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947542) (lf 126458199326806) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480325) (lf 7315742797)) (node (node (lf 88255274378863047984037892) (lf 1089560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362575931) (lf 14295793812) (lf 141303419363505))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 14228267092) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545776) (lf 1008928926440472734)) (node (node (lf 47832447049751) (lf 3178813) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 14631223350) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 4899528773) (lf 127558852591782)) (node (node (lf 10805829787) (lf 3441003) (lf 10805829787) (lf 10805829787)) (node (lf 31339772813337) (lf 128658162139236) (lf 31339772813337) (lf 31339772813337)) (lf 16040730831) (lf 132507057823917)) (node (node (lf 8412526040113757855876) (lf 14362386518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187741) (lf 6510272597) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 208914457788476) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 11275395112) (lf 127005875298467) (lf 127005875298467)) (lf 4228341791) (lf 12691900401952093700120)) (node (node (lf 139273) (lf 3277089) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 12482723864) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 9445746397716005126304)) (node (node (lf 32437673615379) (lf 3342663) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959873587) (lf 117660629778496) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 123705863954589) (lf 3408249) (lf 123705863954589) (lf 123705863954589)) (lf 101717107974313) (lf 132506252353741) (lf 7449927727))) (node (node (node (lf 73735) (lf 141303352131776) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 1785991) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356260913) (lf 123709890978005)) (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 1603340847750594596)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 101716973625493) (lf 136352864600136) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 13355929156955920744490)) (node (node (lf 11476967587) (lf 3408255) (lf 11476967587) (lf 11476967587)) (lf 33539064487979) (lf 51132995625029) (lf 62129856946225))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 6376054815)) (node (node (lf 117110136283283) (lf 3506485) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 14631206964) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 1612349146651181126)) (node (node (lf 8117414157133615939732) (lf 3375461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091751) (lf 15034171488) (lf 105015777091751) (lf 105015777091751)) (lf 5436465227) (lf 62129722662957)) (node (node (lf 125905424130211) (lf 12080685108) (lf 125905424130211) (lf 125905424130211)) (lf 4094124077) (lf 6376054867) (lf 141303419347153))) (node (node (node (lf 647175) (lf 3391763) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 1786001) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 53332690051153)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 128655075131446) (lf 106114751783081) (lf 106114751783081)) (lf 12101424440460528091144) (lf 128108608659657)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023607) (lf 131956831289446) (lf 66524816023607) (lf 66524816023607)) (lf 14966972615) (lf 1067481769849749676)) (node (node (lf 30239724216359) (lf 15033475168) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 6510272585) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 25636487262) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 12214919222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405495) (lf 14967070875)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 14362001432) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 7181475939)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 126456722931776) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 8855486620552901755048)) (node (node (lf 1008894837821505680) (lf 3539321) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 136901614297257) (lf 8855446076609906966672) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 15301927012) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568160) (lf 121510733455517)) (node (node (lf 84672462880915) (lf 3309867) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 123156577386536) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 130307766132933)) (node (node (lf 6241394717) (lf 3195229) (lf 6241394717) (lf 6241394717)) (node (lf 101167217803412) (lf 125358553464916) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 1941613)) (node (node (lf 29139809902627) (lf 57349) (lf 29139809902627) (lf 29139809902627)) (lf 11584834534455803985946) (lf 6241820693) (lf 13577312605488510795824))) (node (node (node (lf 1286289) (lf 3178765) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 123710025195679)) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 13208364209366475784230)) (node (node (lf 4228128799) (lf 3539301) (lf 4228128799) (lf 4228128799)) (node (lf 104465954168998) (lf 16107913328) (lf 104465954168998) (lf 104465954168998)) (lf 5302214727) (lf 7315693613)) (node (node (lf 99517413531813) (lf 12483338298) (lf 99517413531813) (lf 99517413531813)) (lf 4362575925) (lf 52232641470535) (lf 132506789224625))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 6510321697)) (node (node (lf 963857191810515078) (lf 3408193) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030833321) (lf 109963645616186) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3408241) (lf 14966579351) (lf 14966579351)) (node (lf 35737953542185) (lf 136355548954736) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 7584211051)) (node (node (lf 56628540203047) (lf 15436128358) (lf 56628540203047) (lf 56628540203047)) (lf 851282596235411612) (lf 5839069209) (lf 17181909176))))))
set_option maxRecDepth 524288 in
private def p2473544 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc2458cc0913aa22c44e88c4513fa30446764c4598122754015802718b227d43088c8513ca0c442f584d50bd2277460c864d104626cc42c88ab19c922c61cf88010e2a22c2604cbff03e200ac0138ce913a208dc62288aa869327b4652840d021a038c6538349181132964f6810d0216038c2068ca499df337c40a4ca5994a27541878c8499db27d441488b191622812642c02b005217a43268c84994b00ac0138ce913a232944fe8c1113ea20a4675ca0505d6110c4808851115e08ea652cce913a210d40fd8c5913ea20dc30889e50e2617a4652880098b3316441489b3140a216417588fd088533a6016802b18761c543878703140a27e44fe87830d3a20844d9885912ae1ae2673c02d0056308a672c1f1046d338e25986c699c31db43f54cdf972a234a66ec78319b71a7436b4cd98d3a1b6a66bc69d0f061b6266ac41f06c1334e10886ea99a3193c4114c8d81d22764071802b005218042fd85ff0bb6043450489f513ca333c4168829191a2784502840318ea27541ef836106620e7c46889d1109e0bac47f8444999f00b401580270ffe1fec1cf839d0e261c0438689d113c228144fe89f905d61a7411d86b9199b25644564c8d905a20a44f08a05104626cc42c88fd087e110c1ef82eb191a2752665c4d90dd133261088c3c998f0b5c0494cc58df61fea661c3990ffd330665c88fe997f157440f4c6d8056009c3ff83a718d932f601580270e3231b265dc3a30ffd32e64d488d0996f193465acc97103d32ce32d85e8981700ac0148c0b0ffd327664e802b005217a432687ff074632144ea495993522562658cba7115532462f584d913fa07ec4e88c91195f0e9c4004889929e2222656c7f70f0630d2603cc07104132ae308861513ea20b45044c9d993a2822654c7130ff5329e2f487ff194b1934411802b004e26cc4dc885910a222ac46f8237069a274418783a513a930463088c1099471e2c36f4ca18c8231fe25785c891b7236c4da88fc981317a43ff87fb0c9a31fc6044c9183e22fe46484c9f90a2266264ec5e90c9a326e64b8822911726844454c999042325e4d98859192b26543fb4c939332266c4804c09805600a445588cf181132464fe871903f62742622c85913663112647c85113321fda646c9d119171c6461d4c899046159c410488d93462232604cc8913a20e946044c898056009c0fd823b13fa0bac37d8a04990f1d4c5f64c85865a31fc4674c839866208a640c787103d31fe42c89b3104531ee1818474916300ac01483df0662233c4688c7b11a5214e458843d10a6240a63ec9670db531ee42c884f10a226cc47f89ab104210f43db881298f326744b386d898ef12d40374c7587320d82639c3cf102931c642988b098df12a42e44c6d846e2742635c70318d30e9c3fe4c6790b226cc40f4c65836e09fa631c99718c326a44d34c5f905a1fea62ecc31119d2f365e689b298b708441b14c59905220843c18a0498af198c2f44c558dea2002629c3a30ff931465d388ce989f1e0c4ac86d9189b213c4b14c4b8c9a17a2624c39506c1308661088b0988f199c2f64c458bd219344114c43860611da620c77b0dd5236642b88d8987f21644d98820987b0e5c1b14935935224d261dc3a5100130e64ae88d4986f17a432d89f0986b2084619c995186326d44d94c2f87420fac616c1e3067530ae5f8899498531f04613c99913362602612c4c50dad308e34e86b8984326144ce48a79326229a60fc39d0ff930761dd88e790b2239a60ccc1906cd306e4e389c1073a0d942138425012530664e389c1085610a40494c178622305601580290659304e1ce87fe98232794607c4d90bd5303638488b38966143242ac855116520fe03f883f10d9302e1d18c09865a275248ec6f50ff5215642a891c907f20fc4468118980f266c4dc4c058746300e41587fc980313643774915932624525e4cbc911a12ffe1cc836297fb1bec5fdc8290ff52fe626c87010ddd2fde44888bd92f222f25fac31107aa0ca25f9c8cf17e326d44b04bef89361ae25f6c69d0d6d2fae06b85cc97d30fd40374be7861e26cc4dc885910a2233c47e88df065610fc081834e97cb247c4d0890897c71b2c364854f0ede01ba5f0c6cb0d92153c25b4bd58af22f525efc69f0e821cca5eec20b0e061bba5edc69f0e921cc25ecc69f0e922e843988bd7934a25ae4da896a97ab0b6c0494bd38d3e1ce25e8c77d16c92f3e4b08bcd936a22aa5e5c959179326a44cb4bc78fee2daa5e2c34d0db22f0e4708967930a259a5e0c1fd03fe2e6e5cd800e977f0304196495d90a625725dec0e9069d2eee0fd834c9773179c5c04bb7909e23441954bb590da2ece02e8bb1907e21825d7c77d0db120e641c800e975b003c02e88391342217a5d5c34d175326545d3c9b511b52e96209882097471d4c5d0c3df10252e7e26c85e6973b147c2474b9b80fe20f44d1886c973321b403f4b9790222e5642889aa971308443774b8797122e1a5c9c38315cd2e265c48b9303c62b9c1c68ab097272e241bd837703c62ad25c8c0d900de294c52f837514cd2e3e5c085c909662e365c68b4b0c1e2ca25c6c5f90bfa2cb25c5cae90bfa2bb25c4c36906762e1e5c28ae707062b2a5c2c37106ee2b3a5c1cb4d0bf22d8a5c0cb8117062ce42fc8b3c970718142f98b4a97032d1c5aa85ef16d5) (ReplayFast.packedGroup 6 0x351246fc7fb06d2297c07188df14fe36bc3898da315162a0c3a987831022366c6e8cbf11349237e38386f50e1e2a2c5418a570f0607ec40f89b910a2237c4b283510fde1b626e7c081141e02e407e4dcd861e0da405180a1104632442018a6708e60e9c1e38a57102a07246e5c9b111b20ca26ddc085010236ea6e4c7b91b7f26cc6dbc9b512f9367e1be8a52909f19343128db7151e213c1b48d8714ce36fc05180a108ea11dc20183c7104632fc40a484f909e36dc6cf4dc79022371665f881e9b7f36dc547868314f636d63098a52909f36d4545864d0c4a02940518085010226544cb8859109e26cc4d3881f10221dec39f8dbb0fcd36f64cc87f69b6b36dc547864d0c4a36f43418db51b7d370e40a8dc1991e26aa6dac3691b82299c1ca8a5b0fee26544cb8859109e26cc4d388151b6a0f545314dc19b8221644d988231b6a101c5314dc186d232526dfc0a3014236fc4d98859134a205440883c70e8611dc5438a6710120f3c5314dbf814602844118db50806298c23a840714cd36f604280811b7136de04280811b6e1ffc6ddc6831b7136de3268625010a02041ce8399073e299c52d8a5707be20544d289ab10b221444d9895b103e208c3bd840714c636d45458db7105236e630c866c9b6f029405187fb0df61f9c3838a830e7e347c53f4db59aea36ce4048a869b631df435286d69b5f02045078063139603f400f80b90972173a6bdc4c11af536b60608da89b57035c1a04da98922173a68fc1c917d91916031805f1a3e18643224da789361f9c6d2c73f0d69368e052809f1b431364380850a9b3f1fdc5474d9d819a0cb26cdc70d0e3229fc52b869d1b3307ec36c4d1f9a3e3622626c1fb0fe61b64626898a9b2f0d346cac9b91b27266c46f4d919372363e4cd89649b1b07241948c3917dd362e02f89cb01f203726c4c085010218643384d87871e294a6c2c3c71029360e0e48c229b0310341a94d7f85d608e26bec2eb0f7535ee3bd86d69af331441a74d778146027c1cf8d149aeb1dfc40f4d738ef6207a6b8c3a50ff9217e02e8515123e217a692c0a3013e0da41be8d249adf2f2c35b4d6d842e1bc26b5c2170ddd35a634f86b6920b26f421f885790ae24126b3c9b310b2255c35b4d658f161b5a6b1c77f1ac3193c40f4d5f972a350a6aec40d0699356e18b834e9ab3089c3dd4b95972a256a6abc399067535562c487b89aa716243e14d518ef61b626a7c4990d6935362d488389a9703a46a4c405069d351e31488109a8b07ec36d4d438e92204a6a0c40d1a7f0d3469ecc0711bd34ee34f8d398e821ad241ec9a310792ed62c4877f0f7123065da807e909b230428a884d124d34de187834e9a6b1ce439985310a2934ce3a48ba09a631e2c6764d2f81960caa696c78b0db134ae1e4843e9a5307c436c4d2790be01725cbc64d104d26665cb89989a4b096c1088a5e9a471c141c88a569077126c35a4839907620e2690c403078e11ca68fc65b14ed34761ef88149a370334195497b8d6a2e5c4ad479980fe1e64439894912f5247e4d0891e87f7122c2a084bc87f30fec03483f89a3320544d2885913662e9268bc32d065e0da41e3847699c3165c6704d158422096a689c54b0a8e1b1a688c7a3042a1baa687c39b06bd33de2708cf69a1b15443bb4d0b8242188a684c54d096d341e26f8d050dd217b43d187a101f6024a682c02109be1ba437787a30435340e2a684bc9a030284052869914f533fe26b86e8994f329c1964cfd8cc21a4267dc7eb059e1f8267cc4650675246e4c2891a99ef1e8437448d191a2213c67ac9970fed33ce2098cd099e328043a489f899db10344104ceb83e21baa674c4b30b9d33963c18c1a999f204465fcc31134932f64d488ac9957193c6484ca7861e276264ec85913661934648c40d104524e64cd8938991b0bac11d4c7b80022732636cbf112ad312e37d87071161311603f841d10e225e447b4c4383c61c2c3644c378d4a306e26386d69833156c65f4c11874231ea605c3a1188530261e3833a938b0fac19d487580fe213443a484790e2211c4a3865893830f541de48b5990a207a458c9fd19ce27e2421c3690ffd0d2e24484e486930e64400400182163234000410d8eda01ba000c001141227b40718613186e27d2079c857116900064f6810d01c600044f080f31976275460989d9061e0d241a58c6d115a213c4688c0a8693038c08680f3197627541878c9c81e720b44158cab13ea28144f28c110bd613542f489fd098219343c1881f136626e442c88511156259407989d919221b72079c39d183620040f88cbc800327b4086810b01c6271400089bf0692276445887ff19860e7c4ea89d1183227d4622840302d2103c079888510860d9c43781f100fe30242aa8c4b10b226cc4e089fd18b31e5440f49c1938e270410c8c58988b1ffc1cf89d1188a1fec01580270df633aa457c99b115d32964118c859862255a622cc1913ea330c4e08025199e279430589e90bd217ac33084e5003e12242e785c90c86036a60cc611199e2792458c34913b227b4086810b01c600044df88b102d203cc442884310de100c63a89d5138a26fc207840700fe27742aa8c1906c207c41cf89d1181221644d98c4b188a207a62ccc57012531163ca878713fa2814608882913e930260158029004e22ac4678231086e)) (q (ReplayFast.packedGroup 6 0x39e632685e69cef0dc45694e7582de05140cf4e738e2a1ff2738c70f0ff936de3a98e6092c336dc4b04e6f905a39b638c88029cd71c644004e698cc2179a733c4db0bcd399641785990fd1398e4058b3a9cc31eec72fc8131cbb31844bf477389621b1a086c76f02191dc63b8806d0ee524464d089109cb71adc35e86a1093d3966108835e92cb266c4b286d89caf0c5c20983bc9cab2e944108e53880e2b9a728c21706cd10be0be81810bd110b6217808d0859393e20d8e4d8cae208a725cdc9174939263f78e4793962082722c6dd180f301c4b24e4393722082720c2eb080e10f271fc4e30ad615e43f24e3d97920ca271dc45f089a0d7a71cc181086138de2c4877d0e861ee271ac7f718561b6a719c33f0676054406e4e31961a0f3c5904be197c238be01a86ca9c5b152c2cd4e2b86e638a618b84050699389e38a8d709317262c3f94e2583f62f163528bc49c47075c3644e2183f6256c36b4cc78086331a70fc031006a173a70eca370125386e188830f15c9384e0e48e131a3d385634e869f16e93336666823690d726844354e1398720ca2700c48b0a4d37fe36b8c6d0d6937ee01880350ba1260e188832892b72f0c1a6405f92b62a2c53b88511306017c31b8a7b0baa37ec2fb8a6a9bf71c4c6fd4a0f8e9220424adca7713062a0c507895a9b9b0bac3e1495b94ee18944ad8e0112c5256e4c18a8310a2256c53584c71c2629da4adc62510a2260c541805f116629fc34e875312b63734248897a92b7260c541869d0dae258c4d489a712b53736052809f0982131c6e6495b8c4a37fc53b405f8c8a0294050805f00c629bc325895b0d31384e70a86d6941f1df46fe495b90a2260c54185d5014a027c50780850c4a20a45458e1314d6386c53f869d0ea6386440884c1135614144cd849112b61ad270dc70d0a1a142c25384e89c2717c44284e0f88060d9c52f498394ee201c4c14937933624da4c1ca8713061bd437d870114fe2a2c53587410d3e214453b8625102226ac4cd895b0d6a126c53786370bee29ea4c1c8510ff6260c4148a7b1c0f17ec5294983950e214453b8625130629bc31b8a7b151626ce3a1864f199e35d24c1ca8715161d0c031805f0c4a16bc3258811105a26b44d28a67130a26d43bf8983136620842068a5f1aee35f452b4dd39336256a443c99b110d272e70389ba90a3272c52f8a731c262a3c53b86450c4a17a407188511ba6296a6ebc40d1a01374e403880b150e298c1ea8d1908261dfc3c58d0115162a0c5338d8b90563312428ca771ba618dc53d8e13151e191453985e9139618946eb8a530b9e297c70785e901c6179c52f88511b1637c64158cba9b17297c533818f06ea202c53183cf062e10fc46d834e90a313045458d8b104226cc4da88fd10a20da41d183a514ce295c0c782eb08852146400833f10a21b0c53f4dd38c8a384c5478a771396297c05280a100be018c312864b0d3220a44168a8b14ce10346c58821136e26a44d38dd518e62a1c4048a629b172a2c3bf8dfc9a030c3c68e836b1c11272e5398e13151e29dc3228625139619cc31b8d0114de17a44168d8b14a6299c030805f1ba6296c1cc833d10160ff26e9c3df019a0e0468e89ab1336234c19583111c15272e5398e13151e29dc322805f00c6189453d864b0bd2179c07c8df114a629ec533818f0106020450780851ba6272c3ff8801106e1c5438984e5004208741af880b0861272e541805f1396283c0428399073e296c06d8a571a3a173c4d584910696266c459895b1b0629fa6e9ca67010602044e58a0f09be008c10b880b14c610c463983cf080e0d7c4d383691352374a6f8c39d0ffe20ac4008a5301f237c46d1861114d537c654584c11506386453f88b30e1e37c270cc75319ba385e6e888109be32a0c545805f1396283c042871f0696173c06d8df11c2b1a946fe491993362462709ca7714a6184c3068a7b0c6e29ba708c80b14ed383e2098e0a9c1b1a943c58d989c17202c5314e099356364c1a748e3920e238a703c9670dad38160f182529c07007c26f80fd0bd938064d489a71bff37546fec807150d37ee052809f141e0214285850d094a13a26fccd91103d37de05280a30e7e1d243f2879b150d37d610586ea9be71dec4104df18982020c0408a0f010a2a0c2728783003e008436b80fd12ca0e644cd880113721c3c410821d1bdf100c1af4ded8dea1baa459c70d116537ae05e85e89bd31dfc6e48d749167029404f88b29bcf26ec3e08de5930a260a6f1c1e30df21b2a6f0c4071041377e2638cda9bbb1d046b44ddb8e121faa6ecc7ef069921be437807e9a4b1bcc363494f8722349452b494d929e25326ebc081141e035c07e4dd58e8620426e9c8ff087d37362828a6a9b772f5c3994cef99de0ca265eccbd134d367e39f86c89b130f5440a48df87061fda42cc6fd0e122a0c34e8a7e909f18dc53b46459b1236ec322884f0ffe2a3a427cdbb109e297c32686251b3e2162322cdbb109e297c322864d0c4a0da446f8859151d26663fb87531331216605180a1192a21644d988231922100c53384731b5f0f1c6e148df94be1fec46f85eb098236bc53f87070dea1c3c5458a8314ae1e0c0fd881f1b221b726d7c8511922373453383a314b521464d989b910b221444d2896510221d4c54587150df6295c5418d9b8d3a) (ReplayFast.packedGroup 6 0x3bf62bb8573091d3bee02280410bd53be65558aa71c6e2a6a696c6a51a593bae7298eea9def101c2098ae69ca7208c7738e529deb3b9c779caf91aea2bda778c77d0e613bbe70a8eed8e921ad2775cafd19222b92774c69f0d693b267648b7b0e922dc2717c0331c5d3b9e20988228cd319a42bd866d011a05fc3d786e10bd53b96046866e8cd700cc018833e8cd319ac04786689dc7022c043866e9dc305fc07f4edd9dba3b7e76f860f0c2a2a8a76fcb2d0c262a6a76ecb6b155a184459b4edb895e141276cc4a50a0928be51b8a2e97a32f445b34ed79daa2ac41ba8a909dab0e2c1b98a949d931d0c3a98b6e9d0b2b245888ae314562dca527cb630c262a92525caf314362b2a523caa101d22bba51bca37169618045514a3b94762c12521c5cf02a6172251fc0f906c128ee40983d515ad28de2fc8613153d285e00e8a1694673624408875315b528be5b58b550bf62ab2515c3d50ea6289e50d8cdf1025288e035812a943f011402186f0934706dc4d14a1b83922fd250bc0d714270cfc19e82ad03d1280e380880093e70c441bf81c9065126d62028373087926a6291848e93470a840f349a1862e10141b981fb069a236c21e499b838e2fb2011ca07004526464f78990931f27ac4c7498d93c626324c5c9db131526264fb8988930b282c4c24979940625e24b9c9e712e525564eb895492a7273c4a9495193fe25424a4c9fb129124fe4e9893e9267277c49948fb93e623ea01fc02f007d264e0198e8481270b24764404b805e012a026c02f0099012604b80370091006e00d8092803300640494017802e024a011ca4b004526465198022931f28bc011498d944e008a4c5ca1f0045262651d8022930b293c0114979948e008a4b9ca2b0045255650d802292a7284c01149519486008a4a4ca3f004524fe50b80229267288c01148fb946e008a044c0890045021e0438022808b011401140438086008a01fc03f0045022e045802280830104011405d91f60172007c8fb001d232e47d88ca80ff252403f484992922122492c949124921964bc8864909725e4425484592f2211243bc99310ed21c64c988709083264c420489f9326227a442c993110921fe4c9887e90bb264c42e46af93461aba190c9a3064124c64d18972925f268c49f49219346248245cc9a3117122764d1889c90fb268c43e4879934221e2479c9a111e522de4d088b69147268445148cd933623320d9c99b0365241e4d4898a816f26a405b48e9935223a2461c9b5118521a6483886891db241c476429d930a0a723f9c9910fe523364c687f2918726243f94899931e1fca357c9530d5d21e64a886ae90ef255435745ad926216b2439c9330b5921c649785ac86432334190429d91860a720d9c899036502de43b80b690d321e405b407f90e601fa432c87100fd0176434805c90c7218c02e484b90ca0172007c84b001d2126424800e908b211400748419082003a5f3c36f17cd37fe34e8dfe9a0f006c6834d05803634125e0c03b178138fe0228e3e9c07006c7014b9180622e425c7c7f5171d38d634e8e349da71df461b4ca38d4a328a768c70f18d103c601c80f085e3026c17842ef81360bba179c09b05e5064604c8190832702640c940d180520342176c09b05d9074601581d0839b00ac0e641cf8056073a101c03b0405080601d8200840b00ec10244cd807a1332267c03d099d128601684a0893f00b424f458b813a162a024c0270091163604e858c9d9f1c344004e8585423a12766c3a313893b260518ec89c5b0294716434b808a0d2a684c0351a1135de3818d769a0700d468144e9808a13a2271c04509c5139e02284e689cb011427244bb806a12ea2d0c0a50b41166e052859a8b3f02942cf459d814a167206dc03101b5037601880dc81bf00c406f430781460c1a182c0a306090c2e051830a861b028c186419d81420672025c03f0095068605081a0809b00fc026419f8142067a5eac04517a903f602080fc81ff010407f410180820402110c0430441086e021821a896f00d425b40e180620382184c0a3061107be01981ee843f010c10f42238086088a10ec043043912f601a84bc897300d425c44bf806a12fa0f6c03303d907a601981e883d700cc0f541e78066079a73ac0a11ce938062a08e0087f700d41fd4ecb8e1e2002764c29f06113b1e0c78381087d100603684009d8b13843784ec39b7e2082760c60f164d3afe2bd856d0fd13af63f1856f0fd513b627687b89d771bbc0f88d3e9d7314d43dc4eb789aa179a75ac36f177925c64c289709d6719d440f4ea583c209724b6c32911a7266c469486d935225b2430cea70f2201fc43689a310c23a943a8874f00b93ac6253848e9d5f269c4cb4ead8eca1d9c0374eab82822052435c86b00fd3aa6152827e9d4f18bc1f388149d4b204c40883e707ca18b402e4ea3858e0b141a64ea188363a7e32988229d3b032c1f3832a9d3705041954847908e01fa433c05d1292219a74cc73f0d993a5e3a188129d2b1f8c2a587e89d2716246e48d609d2313042f34e5f9cbe1ee2747c19b08e520f641e800e9d1b0bb45d8c05d1762231a745c05d093e218c486c99312193a263c18d609d0f0304195490b9346242a742c1b703d93a0e6df87ba9d0332fc40949a79352269c4094e7f83fa1aa436c4e7d8f16207a73dc54b0a09))) (q (q (ReplayFast.packedGroup 6 0x184c33a8a2f1dba2d1c40f90390ef62dcc742875f16fe2ecc5cc8c591ffe2de281dc9b911d636243168ea7082a105c18883d513063dcc81881bf1766219c1e08b99117e19441358861103d3b7e6c4862507aa2ab454e8fb3154a3b7c81cc4b30b9140de4c18f73037e2eb281ac4ad0b9140ce3698232a0630c447b9832b109602ac816c8910231404e4038b7ca01b3a1c2e645ad801200342d64803a01a200c55f9013203a0c441ea9031104640b44dc503186220f540b383bd11d640b6469832b019a2a8a809d023157e40b480e8a7913ea0c441ea902f20262082817c31107aa1e243cb82c116d22d941dd86fb11d623b446989b11306286c40981bd1b3e2d8a816cabf14f227d451c901d204d40ae18889ab134a234c46688e7077a0eec0d8872f04d6015c0e2811920530324197502786220f548128c89202726e44db88d318c223a47e28f731b120ef431890131116349a812c31107aa21944358891204a362440986310c66349c60ecf73051e30744675025862226ac4d288d311ce404c1de5023957e0c441ea8b6b070e2f1c4cb899518c223a46188813077620843959021900e2d9a401c31107aa18a46c489ab134a234c4738c31077a0eec410882319a20b0432686530ca2406430186072042295450a8abb156e219444885e7202613641b48ac310061e0c3898ac6a04326ac1ea902106da0dfc7b750218582234c18889831ee60cac80981bf0b6a224446688bd0e5e09aa80fc0cf065d406630286071559404e1888fc50656032408c500d8826101c806901320322bc280ec3851545406e4b38898a033304c58d50178e26200a809c4070826404c55886071e61404e8098385202b101c2098f6ea02718a46c489ab11a6101c209831107aa0cac0668f6ea01b403455f86051591403620a8417201a28e44fa8a7916d640461c387f7201f0e1c18883d5132e26546308cb911d236244098fa513063f14195853d037e03242dc8d2710c62104461888b116e1aac08c826b07814036803900b870e40261c28aaca00f18a46c489ab11a60c441ea832b019a181455650058d3e2b7a801cae10f062b72800cadf0efe2b827ffc6fd19953ff635186a110793fee1bf83c9080e0c444678cb911ce30c447f83bd07762084411843f02ce0b042b3813310d621d4449894b032617d432c4ff996d21dfc5b34ff78b4a169c41e4ff59e82137c5f04f5783f63d5c4104ff3837209f27f8c8dd136e0d3c7c888229f970f247e54fef87122a427f6cfeb042e17b43328fc09fd7085c2708fc09fd3025c04d823a9fcf0aec16282329fcb0cb47f1c0cd15313f8644280b1077922161a78ea3110a03c27efcfcd04d53f7624d86bc9fb71e0c58f4fd9963a3e54383878316453f5e5b8877f16dd3f56590877f16453f4e1ce8a949fa307c46964fcf8f761ee417185829f9b169435588cc9f9703347638cc106553f260748a909f8f168c4664fc586220f4c067832a9f8705d42394fc18036005c0214fbf865604d41de45318e6614c439c4f798d961b1c0da8f789f7b223445c826b07823eee05581189f731dac3664fb78de61b223a5c69f0e961cca7dac1910d013ece0e488d113053ec60e486bc9e9726f442b89b711d226e44698311080e0f247a54faf858220fa7d6c0ab1e913eae3cd86e89f531dfc5d24fa78dea1c1c315cb650f062da2313c62b0c4e2eca7d2c3871ee70c447b94fa3865a16ee3f685bb0d713e867cf8b3a89431e0c5d24481890212827cfc60715413e7661c832c9f3716942d388389f33180c5954f978ff63cc45528a950dea3d645534f95963a1bd458f4f93819a2a427c8c64d01c617a27c7c407071a326a6f4c7410b1237a27c6ca81148223027c5c3850ffe2ab27c4c1c912b232e435c8dad06593e1e74886d69f0b07e40fa8b9a9f070f241954f818f1632d27bfc1bd0d913df65cf8c0f199615ec0bf866c9ef71b2c3638f79855e079a7bbcd130b353dd6175843c9ee70f440e283289ee308ec11c81a304093dbe7988a949edb18445544f6b8c222a9a7b4c2eb0f813d9e589839d15d13d965bd858916653d8e48f8d269ec31bd43838f4f0b122dda7afc8231dce101c5658c1f159d3d767ae8b3d0be22cb27aec5ef0bee2c9a7adc85713793d66773841306da07ec7abcd951e313d5638386c89ea71c343fd4f5185d60dfc21e4f4f8dea1c345984f4d8e0e1fea7a5c32b077a3b1c21f81330156056c7a4c11901a221fc4474f4788260d3a7a2c6a50f16241c4db881e9e8715e42714f418dea1ba279fc4ad091d3cf62b5859a9e77105c20a88c09e730e1c3fb4f3798262c6279ac6fb0ff93cce18b8f269e631ffc1ce8a98853b071c1e582e504c60a72797c81f1aea1e2c57086fb15b9387638087fa94ef29dc70e4f2d85d62682795c311120d0a763a6829c910b22144374f299dce3c9e48389b69e4b3c941c68383155d3c9655a8387159d3c8e4dc8c9f1e431fdc78fcf1f06f60e1c5654f1f955e0dc45584f1d9dce2bba4f9c3c913e53c6e5ab864f16913c6618b834c9e2f173c24485ea9e2b15b42bb850a8b07161c2c188c09e2703641fb833c9e233c44558839115293c461be837b15213c3e57b874915e53c3655f860f156d3c2e1c8804704753c260ba819e9e0f04340378f05896a1b32781c2d505b206ea780c2150de13bfe5b98d4316f9) (ReplayFast.packedGroup 6 0x2b6483786751ebe3cbc79b506f95b22a4c83789ab1362364c42b907b1dce208c565840718262b3a842c75f133541ee326864f15aa17a43ff80e306d241d4567839d15963d1e18b8f46a0eb101c83c506f94b228644ea8815102231cc1eb83d9159e41bc7738823103e3d7c5658417082a41ec83a8a3317662b845cc86fb18b22b72837cc73159e41bc5d28c131595420e000908195c641fe56c8613152541f61dd83bf063e04625d5c1fb17561fda837c81510220f5c1ec906ea0f7307c38386f5200541e61e7818f087d41de18b8ff0a0e7296c00b801b00322552837cad90ca2194c52c8a1913aa41cc83750758eba1d6456d904d15c141ce3c98f36a0e33c64565506f97322ecc3a78f37900e2b7a000c0011e6e2af2836cc611b113cde79b838500022a82831c62916753cde0008abd00022d5c0008f3714ea28d44f88fbf20c62a8482a906b904626dc6308d789e6f41a420384131e6e2bba834cb610c262a82831c31107aa418c4f88a3514ea2cec3148d89134a239c61883bb1042208c64482c10ca64092832ccbf1045418e83190651675419e5a087831689419618883d50c5236244d588d3182a260c7e28f730656286c0df80cd019218a46c489a511ce26b44b88407146a29d42888f96a0c72cec3028b608163058c0588118a0bf0ae411c480382ca40c2000c80300022afc82f901d107f29e44fa8a3906220f5482d8b6b20c226ac4d288d311ce30c419583bd1042208c6448135015640bc0b3883ea0c30c441ea8d89102614f460e905d027205041de832b11a623aa82fd01d080e2c6c2098af120b6304c5b5505d8c6a212c4a0505b9b820f5453c89f5062236244098007209f05047c5c8d10655001e29e8635128601744688f728003200c00080071f160da47f787ff15913e2e4e88a5506220f547df8f8b104626e44db88d318c223a44c1832b1b120ef41dd828b034a02ac316886310ce212c44f88bf1122073c08c8d43208701e41354f8b9f7e285452a831107aa194c32890591356269446988e718620cac1de83bb104202ac7d74007800e0da41c38f8a8e5f00644c24007a09e0c441ea8fbf1dbe35e44d589a511a6239c6188c1513063dcc1958a1b077a0eec6688821104606fc05582c10ca60464447889110fe22f4068826b0f161cbc4668871000e415453e891d150135e618883d51b12189482c88231372234c8064c7b98f630546bc89d89f7f0c441ea8fbe9dbf0c441ea8edf1356269446988e7186230544c18f7306560ef41dd8cd11042208c0df80ab0582194c08c888f112221fc45e80d104d61cbc4668871000e41543098a8c9dbf0c441ea8d89102618943168c1d1dbe416441189b9136e234c4748c150656286c1de884b018202ac44080d10c26410a82cc6751b11413e829904f06220f5482c8aeb20b63efe75389ab134a234c4738fbea0b729b44f4831107aa416c41189b9136e234c6c98c6111d20d3c6c483bd02c618b4818505b945a29b44f49055153941665168a6d13d20c4482c8823153a415c82a50599e96304c58a50579d4e337c74e50558ca2194c18883d520aa26ac4d288d311ce30c419583bd077620840618faea0ab1944329831107aa3624409862d183a2ecc4338b9912ea415441089b9136e234c47490310779415618883d50f260b043c483bb0ec223ac4698a1a983b0c4460e505394da27a45a383870fee0c441ea8997132a318465c88e91862362475383bd104618b432990308003104c203800115622ad48258c13159141464038ac4a097184c5484001900600041b487ff2095413e1c28a9ca09b1c1c60f504b9006402c000503f870e2ab281dc7531cb54056432903f1102002406848d786021faa444c78b16f121de0e2832e8003101c2098e85000229946098a5c80033a1420384150826105c18883d50002234c60a89831ee60cac50d81bf0182405474e8611021e030c82685cd0c4a36244d689a5135e25c44738c31129a1abc2888681103e30642c18b99209e1e2c7de46af944a2874514904b147919fe1ea88d3130606fc50d831106563dcc60a8415082e362475388130c5a40c442588631a4e220445b886b01a2002c05788cd20920f0447689bd103e31644308876800323ac4d589b92076362446a88cf11ae189433a867f18e22224828861100021abc01c8037145a0444013c0c10b990006014802700020442357c81f080e104c3578c590f0e413e82787ff073a3d9c6548b22a0a3273420984071422207c3578c590f0e3cc4827caf9198a2bd2288c415082e0c441ea8651103a21bc5cc884117663ef4288874f0d561cc2826caeb162a2cfc593904b873a3b3a824c72d04d5411e4038af6a067201c5a146af882a105c4328b991122362431683d510263a9c20a841706222ecc43081c5051e1d7c14a83c1023202d4004800b118640cc3575045900e2aa281dc9ab1b1218941ea8311182a0cac81d80c10b9a28b2742c3d506223a144d588d30656030450d8c9f0fee410a367c4b30d9d410e5a38b730b9e41062598edca07f21945cc88811f7a034405780ab119a1cbc1e04e8586220f546c486251dbe3a144698c9f065603043fb903d8b9a2d1a76fc3d5151a29b47d98a7d0c1e40e45344e859dbe3a143098a089d0b3b7c742861314993a1676f89b907aa36247538415082e0ec431686251026)) (q (ReplayFast.packedGroup 6 0x179c54c8f4f070a189431f8d891356234c50d8bf5163a06f43838be28c2f16bc30b89cb1046426454c49cb880e2a62357c795098a272c62c4617870a41ac2038b19070a0f5418886170d5e42bc40f46af86220e1482b8801080e289453289e107aa0c4437d8fd9163e384c3af87950eba3cea30bc40714ce278c1ea83110ff2185c1958bf5143603040de8b1d0b9a18fc5f14617919e319c2038a2514ca278420a841711b226c443084cf900e2c8202acbc7000220ac02a84cf16be2a8453a8a3513e219443298311070a415c82a881d0c2e41ec4d589ad11a6379482d8f730eb23f3a267c82b099e1abc55586510ca60f541888a51142219d46c489ab134a234c4738c31077a0eec41087890efe01fc43288bf1122429c08c8057026a09ac0df832ea14f002405583d104d541166308ff08d5f104c40e8fd3155628443578d89135a37948538743208942ee4038b50a14f193c32687b90b122a7c54d85e714063b3c2608aa71c322a9282cc2e70eb61eea81dc02900560cba45ec7590f711abe4e686770c5e18b4528881d0ca241ec79d90a72075133e329882b07aa0c441c29057099e1abc82c89ab134a234c473832b17ea3dcc1de83bb018606fc08c8891117a30c441087890efe09aa357c38514560c4482b843507aa104c33a8d89135626b44d288d31bca25c44738c1506562fd47b980c3037e42ec30886aea177207420a86530b06144485cc09b0f8142a683d8f3b20b6429e173875b11aa37943df50a59e9e179a811c0c3037e14427a7c5e90b9a02e481144cf86220e1482b864f0c9a29245028a8916a641542f385e908262be41ce80f91002408c31f80db0b9e13ec8534055978e015400084cf15413c7604e80990d01185e1d88d891d4e28ec316875b13e229d479d44cf90560f54188838516be133c857838514560c4482b8823103e1e0c85244cf87aa0c441ce90af1e3901565e38001105642a402a89b9136e26ec4698c6111d23794555861714220f5440987530eb61d0c6c4862d0c4a3a9c18884cf1af20eec2e680c1065e08b47a787830cfa1f027a7c6250b9a030419781bf005620048588f4f0f8142c63c4826b117e219c49dc8071509133e1ea88130eb636243128ea70622105c20a89cd0b9a160c060832b065e08b43e087870f06133a2c1c09d0b05185e1b48fd3082635e202aca111dce3f4c4118415082e207c41584350fea2aac6ba87870f06015426789ab134a26bc46988e7129a294420a84170b5e0f5483d886b117224ec858862f0c2e015c188813b02660cbc85ac3c1037e09aa858c86b127616bc849903b0c2f1a042c48616a077189431685cd139a03041e88bb29e9f3d8455244cf90020f546c48ea7102618b43ad8753139a3e3437a8aa480ab3b9c7e9882b1556208c6ba881f0f0e1e0c85890b51272234c6e990b10b5e200485c907b099e242c02a80590bee3d3c59781c9207542e62fb8a68899f20048588415082e16bc1ea831120f621d443e89170bee3d3c59781c90ea60cbc35b87ed099d42de4038b74a16b207c3c187871046105420b83d51356362475388130c5a1d6c3a98801216a27e437a89fca16b3e3437a85f7165d42c620a84170b5e0f5418884eb140627f4540907b10d63b3c4858b6d03921d4c85889ab134a374c46988e71cb61adc197805b00b21a8c7de50b3900e2dea858c3d51b123a9c409862d0ebe349a854c3d506220e1485490af937226dc4698c6106563624856c0c10c4a1732855cc55148142a65e38001105642a44038ef4a153207c8548783070a28ac411831120ae0e74852d0a50c2220047a78b2ea153207c773882306220e1482b8af9073a4294853c611166942965018ecf214e292485250a794561e0c5b650a587aa0c445028a8916ee2dc462c8e1320f61d743af8bb29e6f0e0479b50a38e02332a7dacfc101ea0d82313cb9910ca189c44b8fb4a14316243e0505b870a34bc7b98bb2a0a7101c7a8c3c91ea1412e203882290ef143436385090a9615ac2cf43d186220f4443b50238b9a172484580db0912188c0358807203315c42934e858ec61b1a5e3cbc7159240245b58e851dbf40645a34e8596d63b7c5644bc79d0a28e44fa8a79157e0e1c5ab904b167a2f1c8118417082a403a825c5af070e416a742ce85200f0e1c7f74e85a096181476f9053200e3a1276fc5af1d0a3efc2d78e851dbd427e5be869f16e54276203909b87923b1a6c1c5c9207212446c18b72a1330dfc7a550978b0a1d143dc44cf81a2002c05484cf0bc542560bd80be9f6b160c7da5093832242464328896a11f0864378508d84260d7a845c1470176036a844c8e911fd0f4e18883d2a1071bdc6654faf86220cac1de83bb0192059c7d743d387a63a6a837c53d17653f2e5cc88b904d534be18883d31a5d3cde1888fca9e5f2b1c6ba90508a2726744b386dc8003000456b800114b228644ea8ad9155e420c79789b9136e26f46c98c6111d221b479b862d0c5e41bc56583170826421c5d98d27111622dc5498379069e3c6407380e5016207cc0fb83bd078620e45cc880f04d61aac3c885130e61421e1eb8813051e0eea837c857152641bc3ff507b882e10545cc506f86d20e7483a8ace9e6f318479b4f5f873a2b2a79bcc73159e1fec3ff8369073a2b2c2098f1903f62b7466286f514662b82797c0012106) (ReplayFast.packedGroup 6 0x379482c902b0c5e3f3c3a9902f9d9e2b6a815cecf14653ed652d89d70ef61e0c56e87010dd61ba410b821909a6135c7da8042a053015484050258c1e2b42811c2f1052a407e1eb88129ff72b8c7ecc7f71fa70e445494fbf8e12338a6f3cde710413d3e37a86c89e970e2c0c784429e5f07ec78c4da98d5207d436c4d798b92337e245854109712f1e4858bb3038e396a5dfc6f719c520fe38684b30d9501660de8bbe80ab0c440008bc700aa28e44fa8a79157e0f5402c882b1636101c1bf883f167a35e44118c89104240bc66f8da9135626944d888d311ce215c7e283bd087e059c78ed091032536a653c837f07aa28e4409873f1ff627cc5fa8b63037a3d526bcc37f07aa0c444dc89b7137a234c63088e910ae3f146c483bd087e18c40ad9030907f0dfc203883e8cff26dc630906080b301545b480590cfe20843bf85b499bf0f5418883850322233c47383bd18cf059c812467f87aa19fa4e5c1b12091200e4018812907f16bc41f49af91a60caa4a6c13920b901660008bc700aa20dc5b48abf08262bc41ce8059167a2a8c1c28a2b16c63b3c3058b2c923307248148ffc8c2f219c45f83d50622185a340c3d5119e236461889b1103e362440987870c6218cc3ad8f3a80b300045e38055106e104c578839d16d22afc02c86811b1226ac4d688d312323794551881d07aa29e44fa8a3906220e1474e8a2b06563dcc5b180c11d9e2cb4023894d1e76161445e494d8ac6156c6d484f68d031a0455148038e864082340c38514562d8c7678b2d0c4a19345ab85ff214a2d2a02ccbc70002015441b841315e20e745b483d500b219fe4db8c6110261d0c2dacb67100e2d5a2c1ce9d20b901665518abf103e0e145158b631f4e200202ac05500b22ae43038a9080b301545e3800100b22af41e88ac710562ad42c1882319a2193455d8a910bce0e0483c8f4f11fe1894836458390562ad42d78f4b07022a421e8cabd07a220843bf90508a23318446e43d1957a0f544db8c6110261d0c828405980aa2a4402a8bc70002101c55a882b158e104c558839d082a105c50a89d314ae295402c864d0ca2193c40e8abd10d62aec46285e70bd220047a780f90c4a18f431f8d8900de036c4d682870b9e379417684fb0f82162455b4059958e101c55a841315620e741ea80591b122694618881f0c221e0c55b8a03158501665638407082a105c50a89d114aa18b43178abd1e5e26dc4dd8c611bca204c3ad8f3b0b06219c3c388c905da1f0202ac3d5178e0c44000805500b2144441583d10b6a18a46c489a511ce30c41de8823191220840b388028b6b2a741e8c3d5062216d41c28b1507a23d2c411451187aa144433f86530ca21a043148d89134a30c441088039422294418889a511ce0eec16083bd1356234c81d807f10ca2e6445f88912056169c7fb8119037e407a340c511153919fe1ea8823136e31846c488130c52418c5a287432065189e36486cd0e1a12da288c3d50622144441183d10b6b18a40c8858d99be36221e8c38507a20c4482b89e9145a4152288c38507a20c4482b83d5137226dc4698c6111d240ec0c88bf51ee6362440983bd07762d140df862d0e8609864339031117e410a02cc3d50622101c02c8b150c5236244d588d3153206461c28d1a80b3104c415805904c23f4c0c88a9d14a22844555831107aa36244d588d3134a239c4d689711bca20742c686270a221d6c17386790f7d14461888d89134a239c1ea8417019e194483d888d019204641e089ab11a640ec4d689710a2206c42da88cc8c4f0cbc11681c90cf2180c3e08c668b1b0c441ea903b17ea0cac7b98fc5037e0324288426187aa0c441c283d104c228b431480cd1b12120666f832a87a3181c536426186220e1482b83d504c236244d589ad134a234c4b888e720762fd41958f7320450986188838520ae2074328862d0c5219dc4f490a91689016620988031fa6284433f89af129a3c744d28c31103e239c4d588d3115e101c20a8413082e0f54188805900ae016c0e283d103222a740648603090241ec43a886f21262234496885d114e1a0408c80490b1a0f043c182e704c2081411a44818f0e2aaa0c8c6291539016633f89af129a3c744d28c31103e0c441ea89ab11a640ec4e58a9d03220164067832f037e072430184811af241ea240c93712163fdc46684810b89064640f831107aa234c81d8407082a105c301862703920cbc06485b5119a3ff444a907b0322157434046279af2189c63349cb8c5e272a78eca6d0c523c727d6d07b1f7a3f3441e4d798f0e319e5b88ecf1669272e31686291e761e1c5a2467f882a105c1ea8d891d4e204c316862913d229b45168b450eb61d4c2c18f3b167e1e1c40f89b91376363c33f8de510023b3c3e086f5164e08ac5a084c50db9200e20a841707aa0c441c29057100626ac4d288d311ce30c45fa832b1ee6207c0df80cd14da28b45a28d750f0e3ef483d480386220e1482b841507aa3624409862d0c5227a45368a2d168a1d0c3ad8f3b10ce1e1c45f881f137226dc46988e90c2f2fd440190b480ab0f545e38311000216bc02a88370c2e1934329864f1396319c7ec8fbf1af226ac4d288d311ce0cac7d683bc9fb30dfc54c4c67870a35e4188838520ae0f544d589b111a6215c81d907914ca289482a49cb880e278c5338b19162e)))) (q (q (q (ReplayFast.packedGroup 6 0x233408c800b10f21b746f384f10b151a0646981bf03620cbc2dc88cc8c2f01ec03e90a7023113d68498139046a0986339905c846b01c4039807514ca3dc453e882d1eb224747c6420591a60c441ea8bf5037e04e481d8260818b42c484984131ee242c4209909321ea1a0406289a51862207c3c3831107aa26ac469903b1ba6105420b8b99040a07243a989190d6d081634089a51862207c3c1861721263e5a062c9a51862207c3c38783135a379430b8385082a104c20b909307aa3e5c3a98a11018a027404d87c2818b26ac4d288e7135a37946e981c90d6e1a843518fb111a60c44197903b115e2e64437890b1ffa229c0628205202a016c173849f0f8613d411a4681a126104c1ea88130ea63dc487f90f50e861d648178d890c2e105420b8fbd0c664414340884b10ce224445f8787103e26ec6f289b711d226e46c7909306223e5c6d4826b07820464064832f045208b436e85590f813ef68498f7121fe43d4188867320ba050409c8f970f06207c4dc89b711a6363c474832f1b520f048838fca9f2f0e141b48fbd1f2d441e116822906d2424c3c3881f137226ec6c78de50f82156436e88431f7b20044168f948c2f1054209841721260f5418890f51ee2185c4d589a511a6239c6188bf506563dcc40f8d75037e1e1c5cc88b904d60f0409a8fbc9ee329948048a5c8c2f0f5440987430eb236248179093082643fc87a84151ee23cec3c3881f137226dc46988e90c2d43fe4ec900913c143d6512900914393dc620a8413082e0c441e9813911aa233c63888e718620f0440f87830f0e1edc87a826b117e22ec7b8807ea1eb06fc0d58232a1630f541888673149228145449031104626e44db8c6111d236244099087077a42c4805c37f06da402a858c1390a7a219c4ba886311a60f541888a1b17ea0cac3b081bf015621047e6905ca063104c203900b95f22c8c804c82d1825234600088d12015319e1ea831111ce30c41de90c51912319a468d0b111a240c480450ef8ea61ee2858c8d120620f5485888d91362441a858d03107aa0c4419580c116c2437c877503187aa0c441c387f7132e26744ca8c61197223a46f28c311b12204c817903b065243141e987590e8606fc87a83bb077a20840b39031216229d287ac3d306220f5481d881d2172185a878c3bb0e562082807c99718c236241ea881319720e1c1e98417082a403c00348d196fe0e1c46883d5062243d48788b44a1eb0e1c18883d521d143be5a381911559402e1ea8311000243bc87a8823137226dc4698c9f18c223a46c48813205e0eec1de87590e86402c09c831107aa40ec5fa87f7037e2a3413050f5a01610541ea831121fe30547b990f5137226dc64f8c6111d21fdc6c48813151a0f4c880c759220143d687f84150826105c40f8d750f0643d4884510f8c4a3622884c31107aa0cac0609109155a0334886cb472217437c5b051098f0e1e0c7b98311182a105420983d50fee265c4ce8c6118e2362440983d30eb21edc4318f3b1ee3229c01b8f70a20f204c3a190fca20b18cc3188f3aa2031d0c30b50f597ea06fc7b98a8d21ea1fdc102899722022292881c8ed1361440618883d5065631844748d8907a63ef287fc8cf11b230c44cf8d750fee43f65be90fb900e2d8287cc8231372327c87bc7f716c143d604b809b151a1fdc610823890ab215427b50f3811e03fa877cb7f070e43bc5a288d107aa0c44878c191155543be1c390eb87aa0c44875832b01821734876c6251b823622875c38711a143a619580c121be2d7a873c3811a3542062039080a1cb17342e7864121c713ec870c4890971379e5cc907b1bcd437e31b85cca1bb1a5434d856d0b39424e1bf9092a1b732cc5ac4ddd8392377286cc82d1239435e40f8d750f062dd286ac6630cc23f02869cac521a334ec867cc851ae943361da8820a197257444c50c99bca1ee2863c037007628f40e48236a173027485c50c5882a430e3c48820a183126c69d50bd9fd2072453e4645a17a028405286450d3542fe4bf87b8a17b02840528698a16b1dfc410485b90b60122857c6a5120d42a62c5805d125942661c38cf4a127101c8408f5b104542461c3837f164942061e48f74a0e32c7c5cf8b16a0db27cc5ac506b835609aa814c63720713d7e79287f68003000402a8aaf15b240a47af882b159e41b4326864f15ae2b548388c7320d626c2838c6250c524294569506d90562b3c2038ad9155e208c4de906b90ae3ed454950338df620027dac38b20e93d7e814805515b22abc000883715c23ed4326864f15aa3d7c8198ad09bcf1e241718de6a0b740bc82a8d2720af18b43ac8810a0ab18bc828c3d910293d7e2f385e90982136426a84d115ba1e0c82888211372363c66e86dd15b607ec7af8ecea0a3100c2098acb073a03ec07c9073211a2552824cae10efe410e56f880715ad3ed602a8aaf15b240a4000883715c23ed4819c611152540be1eb902b8eb6204a7dacad11f6a208c4dc89bb1ba6364c6c78de52066410c565904915ba07ec6ac902b205d412618b8a0306d240ac1a78a9303e203a45fc8ad4a0873ed441189b91b2640cc4dd8de51b1e374c1ce8a0315ba40bc6acccd70ea635645f650338ef61e0c56e87010dd607c4501902b86d20e748384fb594b228644ea8403082e104c565839d1f6a207c4db89bb18c2) (ReplayFast.packedGroup 6 0x3bfe108839f04b1360e0618315065531de1ef838111a6374c19883290196030c3f783130d6e1ae43ae875f09262eb2633c82b209930fe2e685cf02aa31da5f4cf1317d12ebe3528bae983b1b043618552840b18943268690837f006400d8040800f06fc1ea8d83037e0ec400383f91dfe30720dfc1bf155a06fc003820520160e1c1d883f91b823f7a102c387037e43ac54e41bf80f600041d8800707f220bc32283d50622012c102860d032223644d881bf1f65081603d8001000e0e141ea8311187e2d1c10289ab11a63eb4195420587620fe4417864500962d1c1028b371f9631ea61fc38500f600041d8800707f230fc30a8601164e2ca47e589ab193e319a7e5c3d50762362440986250e7e17342e4815101b60ffc05c82ad0bd217ac7db8661069530fe03d8001105e191402583851b8206fe1ea807b0002362440986250e7e30fa003c00707aa06fc6c18eff87aa0c44306819111b226c487d8efe837f001c7e58aad037e402e3048a9a837f101c20a8417037e27845128a65202106fe1c3840300f600047ef89ab11a62fd40de882f0c8a1c243648e2f037e043431d8aa09fbf000403d882f0c8a0f546c488130c4a1cfc0258c3e9f97001c1ea840700f60c44000860d03222a3c59288d9009626c46c488130c4a1cfc61f8fb38c162cda7b9c3871f652f263cd86ea800f0f5420380010ce62f248488a65164a27843fb899718c232e46c4881307a6001a5e4c3d5179230746c1caa5207e3ecc5564c1d800201ec1ea8407082a1ecc1c28f73183a360c1c283d50622235446788d918e2239c4d8899f1b12204c29e87f714122a3459b8b73008e07246a1875f046e08ec81188c5118e22dc5d9813920d60f026c1c38514362dcc30a8b2e983b30746c18625135636227b9cb471f662cfa6c1c38511a6327c50d87f716e530762cc8385105e0f54348864d183a235446788d912ba30c44d8899f103e204c3bd873f0fc21bf43fb8d8316f130761c28c1c97932f2454e903f155a1fdc4cb8c61197236243128c1d86220f548064bc9870a2f240188035141627ac87685d29793000403d882f0c8a012c1ea8bc911b226c46c488130c4a1cfc61f8c1d000201ec417864500962f2446c89b11b1218941ea88130e7e30fc4cf838518ce31ec2e685c921163dcc7dec61516c13eb6060910a9ee7196c7b98f978b261a4267ec59319f93dce32d8f6f900e3d6670086229bcf17ac2bb834a98f718542ff8b5498cf1fdc59b4c3f905e19142cc87090a161a6c3f587e10d9215e40cc82fb060200640f34bc9800201ec417864500960e141ea8403062219cc5fa903b065606f40608bc9183a437c61f8fb70b9a173c321864100de0c0423986850d1e1f9c63385e70af20d2a633c385165617fc5aa8a3114e2403c3fb4c3f905e19140868643037d30765a38c0d8c2a2c9a5e4c82f0c8a100c38482050d9204340df863b167523461968c3918451a0625a8d248cff165c34d41bf905e04340cd81be87a30c0423942c186021f9a102c599181906fe23987d90d3501ee0008005158e01ec1e841b1834a0a2c135407b8826101c5588ab520122b245638fef00f506a686489ac80f701ec3068a9080f737044e88a5507aa19cc6c48813205e1d6403d905c818b06a40e7407b8fee2f241e940058002234406282050362001203bcc3f13490016002837f06da1a02002c67f058230741ea831100ee06fc1608c1d000a233c03d40059b1218cc817863110ce22fc1ea88130e860c444738c3118ce0eec862800504d501ee1608d8907aa0c442df832a80ef01ec03b807d204d0b0660e867f058130761888c7b182a0d1465c90ff11fe420233fca2b07aa29f433f8a81123a1bd44168a652102240447f88d318c22fd44098879837a367a33fc7831d8642e2160c3d5062219cc1609061037f26ac4d289b111a6364c4738c3110ae2fd47b983bb077a43144109081037e059c3bf826b117e01fc01c834f21e90b0633f8c888363031410281b110f22074203841508260f5418890ff21ea3dc416089ab135a26944698de511ce30c47e28bf506563dcc0df80c9183a44043dc4c1d882a105c60c8fac8583101c20983d510261d0c160840712332c844038b18858320b41608c13208d06c60d88879880e104c340c3850d01185e4168690836303142038413040a0f541888617036226ac469832b0182437c160cb1920122bba0d8c413080e185c7b890f521fe105432683d5062219cc6c48813205e18943ac874320ba04c41e98139119e239c1e082c10caa41ec45c826b0362175c4614681953220b47b74617962a402457542c1858217342f484f58172036a160d0bb16910816062903115122814524820520160f5418884f51356269446988e718622fd41958f7307760ef44108c89037e03240b382c110de01fc42088bf1fbd13d61ea83111b12204c3188633183a219c5d9897509ea1d8450d88cf11ce30c41dd83bd104232240b382c1173113d6188823511a63f3419580c9206d08d647589b921e108161028385155508165a283d5062219cc10289ab11a643a2102ca89140a4182062c3d5062219cc8589093018a208c4dc89b711a6363c63088e920763624409902f07760ef43ac87530e8604e411a884b10ce2ecc6938205112222fc495836d21ea13d430b868104d63e6c03c8789057a)) (q (ReplayFast.packedGroup 6 0xbac1ef8e608063041c018803307320cfa8b9c2eb22e310f48b7c81300cf318447f406580ca019c4048774a25707c41b35127843a0d9a503c60d139d27be312881093cf066434949db802a004c008893592a618348a948fb872e0cfa335c2c30cd506b60d681a3065119ae15b843c8acb0c6c2d38906821f02a45d641078022004c00a810711f60054008801313b60c5c8b74107821e276c083840d13c5043e08789ef13ae0da4335410f93de275c08389e30062005400980110066279c46e88e11b26238c4ac893512ce24044cf87f714160cfc1a083a5078e24fc4a9843f087a0b8417582e5030e063c0c58a0713ee45c44148cc512a227fc4fd869d22a627244e180250db61b642b28b991766127461186b5038214f47fb810f0b8927fe01a80330e0e1b2a4f3c015002600448958901193e449c4ed834d03e20d3c4f789d700620054009801100660cfc1d2893f12a607ec07489ff13222fe470f89e70c1627aa895c9db069e038c4f789d7020e278c0188015002600440198341078e10fc4a980e9031e264489589f6a2e327bc4eb810713c6276c018801500260044019833f06820e941e3893f087a07ec17589ff17fa281a4f7c9ef139d45be4058932995726e4655516d85d642828b5c3db06520a46148843ca2d318a46c45167913e073a8b2c5630dad458e47f8c611a3944ae659912aa2c3189434a515f87be1034187836b137226f44698d9310ae0ca41a6822722bb0f7c21e515b861e0dac20580ef069d34ae1b584051a55448e01a802f0e2e448a8acc703100144a68948822a2af18dc2e849ef93b60c3c08389e306d60054009801113de27dc8a989df87be033431489dea2a7387c4c749ef8022004c00a915713de00c42fa9153131d455e70f89eb019a276c187810713c60dac1ef832b197210347f851558ffe1fec38783a893bf0cac46989ab1a39206e00a80130022182c4b9881b140e1c4c4ef481b8ea6206a8a9d0df11f543260fd90c8a02f20ac80b51518902204a8a7c77f17bd453610d86f0a2971e4443551499832162a8a3c41b069e45160b58822a2771d747d891378a722042083c107002a004c008880b11f53a661f2902a9bf7106c073834e93bf00d4017912282c71fdc4cb8c611d322042083c9df13b6041c4eb8163226e282a0b1c9db2276058a64ac6311021058e64a8413062e0054009801118622e9c773834f0c9a176c07185e91321041e20983171392270c01283d5228a041c19588cf11a630c45d388e7135620847738c89069e3a8c1de90871b12204c0b5886b0a7a04e4693410787aa104c18b89c9138637ec6c48d19135626946c98c3111ce0d3c7738c89077a02a408381630bb622126fdc0150026004431285bf1bf53ebe7d7905ca28b0dbc4e75143867e111c1a0514188fa145289fc8e306a144f642588f107d144de0188033226d31e60fd837b18f21fda89dc36906e244e633589d6a26f0e8c19f51358f7213c436b4c4d8efa1a946265133882e3a7a09ec443027a10f2898c7870ca2207a897c20d084a0d92896c4191d4620826fdcdfb131d44ae0088013002a23ea894cc89108d449e3fb8984a24b248428a51238b3214326b7c1c91ade1fda890c82d1975447e374911d8dde1e8c10d511b8d421a8c41c511984b20974165830891a3072446851179bca1eea88ac01500260044416882913c6008c2768753174227fc4d58703210224fa889c7831cc1444617589b4a217127424b8baca213230c4d25107855e0cea6b4c1cb1ad144163b5876900dd440603580690eed43fe389850ca1eb13242658b9aa1e3238c3f950ed9356204a875c5990a1513a624484e8a1d326ac6e986b4a1971dec3f150c992c61b625dbcbb711b9313e34e8d1f03f6313a858c3cf1e5942a63dc90a7984e1fda15ec2bd035609a2849c1e30d9142061ef837f0392409a704c40d061e38245d0503b8ea60bac4db89bb18c2379481d87c2a0d71a7c3bf86b520c335f4826c95912fd2f1e2c58bc7125540fe1f1818b088940ee3a9881307c20f8c40890378a6a4172818c81310220f8c1f085352151409e6e988d30d6e408e3f7832882eb05d40ce449f8a5a127a807d0cb0d6938660f1876b0ed20cec19f815100dd262653d8019002e262266bc82103e237ba48bc3e50ebe204a279c6a30626241a276c7530d3a1e0c66b881f09da1b5c6ff8e1912c6363c016853912b231844c08bed102642e43dc8143052e017460c8677125a13cc2c544ed8f06335c40f869d0ea613b42b18917130225fc6e98c610d6a204423d900f12261764266500f8a72242c2de849ea01b0e641af4d59807a403a48bc78319ae207c2b184ed007a2084806816d0d3a1d4c85c87b910d621d449489171ab21ad44ae89ad1022404629a86770b1535662b1847b0a661334327858a99af1e0c34e8753137226dc4dd8dd31b1e31846f28bed0d6a339c66b8d591022204c85c87bb052e068c29c82b702862ecc43388c711420bb45d081cc89db1e0c34e87532022207c4dc89bb1ba6379427686b4a0231e0c34e8753202242e44c08dd309de1ad2808c7830ea6404480ac4f10f71404601e87830d3a1d4c4c0897f12fa374c6308c3117da1ad467388111026208414b849902864034807cbb31f9540363c1875305860ae466b89610f753f7e0bb80fc9f97158c7d6c16d1731) (ReplayFast.packedGroup 6 0x2e445358645207229fc3bc8d8714ce46f45418a531a46253a3bcc85114de2e44535884f014202943498085010246e4338903914fe19343228779151620bc53388590982179426c8a831c6a1fdc0f8899518623244707882290b319143bc8a8b105e299c4288a6f172229ac42780a1014a1a4c81c8a7f0c9a027c282850b0922216438b87f714ae265c7c7895914c61ad43a48db28ef321445378b9114d6213c05080a50d26021404091b90ce240e453f864d013e020c03080630f6613b43fb87791506265426c8c311db235d440f8525150e1dec39e86f110123fca5c8cb91151e185452951e1827e10fa5c8d1f31c22298c1e7884f10a229bc05280a10d26193420385cd23c2297c7738317137226f46c988571722294c1a7810b087d2e4652f843501060204030808500c62e441b59072a3c3384453191f30c8a101c050884f014a1a4c326882915160f3c9088a5314ae47fc17591e0a42319144148a8b1aee0e7c5418ecb242147fe8ff837514bd48462768a7ea41f0f7c187832aa3e71914427808301020214533882d23e62a3a906c01d0255213e428884f14dd482e1f192098c662052903c37706a5481636386cd049e1c8a901c6f50ff9214642885f514a548061ba80cd07be0c3c5db91e49c170f3c70551ff8146027c1b4838b0702295c52d8d77150613b453f81e30e1e09728fec78923f7106441051f9819a0cc28fbc75b10260a4c3dd51f5873639628ebc40f0f2e2082646c04707163232428c0a50142020c040808514e621448eb51f3a37229da8f8c3cf102547be1f0843ca3db020c040808523d7201c53b51e98ab6159c3dc51e78efe37828f2c40d17792e2637c8b88a3c70bac22251e1a356208a6b9cc311ae546e605280a10d26196c8dc8a72a3af475c34951df867e02e45f151dd852a10f28edc36704920d828ecc7490d6d3aae65c8c6107ce3aac19851d78cb629da8eac75312f5474e4b389bb1ac1474671b8629239f25fc8e6cc611ba941362c4849b0f72413435a51cb8c52126c4bd51c986da384a8e3c3172035471646e8bbca38730c464051c18d721fbc19651bf8a1613a428651bd905e46ee2768a8aa37318045294c65883e0e5403491b7028e052c1e2846d10120b24632833aa36f0e5419e51b5879e2b928d9c3030fc546c638a839f0ff946be3a08730a35b2b947068b0ca35726f442b843ca3530d8c0328360a34f054c68491a5803e0372844c405062e26d484483baa33f0cfc19d8151233d468e1f883f300dd468619f833b0d921b2c0a8854f233f0ac403750c38572430a8cec7031875466e40888150eb20f646935199874a012a8cbc2db0866023c3d651958aa2055403751938c46202c0b78145025546463d086610af9463e05c85cca31b374c46990230d71462e2cc8690a3131bfc8c3c20f0dd5353e3ae8d4ea30b20ac180846e91e70f541f2841d11e6349a8c1ca5f0032005c00d898aa3032e7c607817f01f919ee33d8675102919ee4d888570cf610fa8a9c8211912057c15d8b98a2731664417869aa24700b401586bca22b2734528886692ef01744bb8760a20b1acc81150d582fa03f27f6c7f7179634ea7f5ca530032006c00b89529fcf0c3c1b5834c9f83054406d4fad8efa2b7a783cbe9069a0d3c0fd80e9154d2fa65a78f2f160500460088be89df7004486a41bf802206fa771c011220938660088e18987f004461f4ead80223faa745c0111f8139be0088fec9c7b0044783408980220222719c0111dc5021e008808680830044020408b8022022a021c0110085387e0088efa808b00440224a1f8022287a086c011021938160088eac97c700447194a0b80222f8a037c01100dd281e630890710223a9c23f862d0c523a2a4fdc54f097127de2a0852493d70aa418449e3829204aa4edc77b0de1275e14282b293a70a8413e49cf829611ca4cdc371061e38f43fb49358742381240dc55b1f59058619e8341074a07a2083c5891c9500be5f6899b005d00ce0fc8fe70db100c60e3802f83822eb2012c39b083e396200ac39b06c9004e07d83608023041c00a8013002200944eb802f073224d44c2402fa272009601289db14160da400a80130022387c4f58953006200bc1c2838112e627dc4e98e6f1319009600a80130022454c0128a07130900968a980150026004401789f7004a274c0198951006225cc8918161004500be30389ce804b009401740318c16273a017c03113f6200488a87fe804b00c44fd81c922a6041c00a801300220e744a989e30c1617d40668973132200bc4a89181184616f401288d313560f7c40d518192be23641ef8330a2a70054009801122a516362c68bf4a2571d7c1f0881299d705dc07f49c98f8e1a5a1edc6ff19a500d63bd8cea805f1c0401a802f09b21422012c03113f60f6c5f68331004a0cb21edc3db03960cc24e1c7830f8114ee89586d8804b0f7401889fb1392009429d84971386349a8bfc65518b145f62768022a2f711c423687dd106145e60f8835f080645de3c588209dff0b7c3f249c39386009418a8313107138be2c987e093ff104446049db8712273a0b0c03109da27ea019c107005e00cc3818efe82bf057c0b0882292ab0b34184406585ae0872018c013002200544ed8a0b0062255401a803313fe38bc387893f000a24cc03286cc93ff276c4ff8a0aa2eb))) (q (q (ReplayFast.packedGroup 6 0x21f4441427d85a609f293dc059096640e436386cb14861544157806ea4c70e9c8ac8add1ce62b8476592629d13259c4dd8e889ce70e9c4158e72a4f315c42468524822b1c0c37540c7976620f4063811510d130063828c00a4ef03e41b3527583ae3c0a939c01f01fd48960bb9224a4e31a543eb8692a32313842c99190a4df052c0ce526d8e862b7a935c6f30dd549a637b86eaa4cf434456f52658f162b7a931c4ed15b549861be8acaa473060491c525f905e46ca451c8a3113549761f082e90879496e38b87eaa4b303dc0435257936e2e921aac413062e0d5292ac1990d29494e0008acca4a313b4570524f80b21a240cd8e050fcd49361068d0ea4972b34924cde1197e47c2923c49b1bfd491610c86eaa487241c4db8826a4833714507523f8aee331a0d7c1af04d548f6263923b8f1637fa91cc65d20e548de8f89235997e412a919c78b012948c610c839d06bd3bb634f8eeca45f131c6ff522d959a0c5c5654d4986d63522915c5a3221344244084c4f961e2c245598b0b189e2b92914cb0903922aca525ca4b1561489e58787531611489605e812aa4472b3c5658a93159a48861ba840520f1487e02c8017037d486e90d8b40a43b1a7435a521b96ca181c5534fad95c23eb456e5219a0c62d5a90bd01b1b614856106835e976f2edc5de5213a3a22dba908c17d17a947fe16c8e8aa3cb03ec2f44e8b80b23a2a840d081158523ce1ef88f2800f0c8c0034005844a0012835c74120d5015619180549feb0dd48f24eef8dea3fd26b4c7271ddd1eae3a68d688f531ea404887aa978f02745e348f387ce23ca003c225000d00c60158030a1eb00f487a407b864601ea7c2c03b1f0938261b58e089adf0e1c6b74ff5a1063fd27c6c9fd1f1946be34f91ae93bf0e044ef46818eda1a026b2c6a51ac946263d191889037027440d4fcb807a3f2a897c39b225d127e23e849e93970a3c4e54ff385a23fca427c571109d274e0db89d29fbf02f47ef51f380b2006400b801b12a1263602c8019002e006c4c64cff99fe47b2675c0bd19d547b602c80170036006450f4cc780b2331a745c0191d1547ae2098f18a39700740ee8be2a37b37945da51bba0aa3cea3bcd0c30ef146e63f78d5ca27f007406d4a6f97c6477c00e91a894c71c1c602405980b2298c537503b87aa4542761c0cd06de0caa53fc3cf222129ee3288c5894d70f544094a5383c622ce1d0833a90a310347f3405980b22142050c2931e15016602c8a7f014229ec4598a5314d53ad636e8e11861e383e89f89689c171a748e54e0786da07247d88c39130537f60db81e89bef07a41a04dcf87be42048764db584120d7a6d9c4051ab5313e3a98c4e9b4710fc22282b905dd36763a988109b0f00740da8be29aef0c3c1a84d23919e2e9c78c4a8f8d46068c35b4a8b8f2e20841618a0c80b3214402c8a6b014229ec529c61114a52a0e1878eb494e732ec06d4a67803e036a02cc05914ce29cc5418a7723752a1e27d85ea94ef20ac6544a73814229ec6d18e0714e5298e0508a7b0c0e294a042c7151001018637d86e880b301640308850810703fc8d4408199720cc2030c0a114f6381c0508a7b010602040428a7314a618445358da315061e2c03048518142214453d4a5b85260bba52bc0f9017d016602c84071c22298a506c69d0db1016653b8a8f141a2a0c34e805914a620844dc89bd1b1e215c36c81f11c22028453d8435010602045318431213a403452d4a0d80b2283452b8d77151e29de41089b9193e361c3fb4a0d80b220844dc89b71376327c6308de501462a3c5068ba11afa296c5458a5f873240ca506c75315161bec6fb49c78e921a7c6a186b710b30f1c3abc1bd067519c61af80a5836a07a2051c38d0fed027e3ab8d26812b103434e81fb180e1b6202cc0830102021402c874900c347ac543405980c2016452b8a5f081a020c0408435010a29dc8f68a8700c62a2c04a8821136e31847058812812b028405280a30ef61e2c3f287e715061bec41a40638efe3b0c6be40618d62018403191ed0eed017e0fd896480b31ac405280a301060204030808500c619c454580590ef6017c54787150fca47ac3bb405f814229ec52f8671151601643bd83770fee2654618899712b21fd42068435141a02544e3809f15061a743ca879700be1c5c5358d4f1d423244435867b07c20f8c693484f891a139202fc0a1014a028c02f409f886a028405280a30dfe017e41a87e880b3297c02c8a8f06ee325c427405994be1034410867115161c5452f840d1372016461d8a5a80b3364c469805f0146027c1b5830f1fce21640f88a6f04ae01642e64b918e2a30ea4a7c62918e521666c988d30146027c1b5830f1fce07c412b81bd1b3a294a338c0a114f619c4428cdb5151d213e6768a5e8ce3294c358867114de02843038a7a8ef31e243e046718f66028453d867114d61de42fb8a728ef3017c03185c90b9a12e42448dcf0bd519c621a80a10e32191641b87fa814302940508095138e19cc4288a6f109e19145c88a6b0d2619343bc8a8f105a20a44598a67151629fc3388a5f192226dc81d8c6114ae2e8c6458a5a8ce3214453780a1109e02945c88a6b0d2619143bc8a8f010a02044598a7f10522a2c2768a831b4619c404f87010a1a12443a9882d14ce484452b906b1bf91de6427885114de) (ReplayFast.packedGroup 6 0x188c3d4812b00d612dc27d84ff0af94f4e010801d0c4604ac03584b727a313ec2f353cf8d86024401088070dee085c25b93cd837601b414053c190164f0c0108709096e023c00e93c0a797472c9a553c3901602440478021003a100c24884bd07f612ec035812b086610c49e193c98e261c044038c130c463854416864d278f3b2441189b9136e374c63093c58d6a20449b9d373167d4f0e405808f07f6007401084bd278301ac0958623277f19949dec65d17014ee69dc8e151ba6363c35c93b2a7774edc9dcc9b910454ede6e98d8f27664ed670a93aea7672dbc5a68b6d165e4ec62638d64a75f1ae46b48adf03922b129d6cb7d1dda2dca227c453089e1f9a9d5c7491add4ea65be8b7316f245dc6428d68a74f4e94410488991122df29d2cb6f0f162db29d1c305106a1f9a9d0c1fb25794e7e1d292b8a73b3854764939ba732435c4dc8dd31b1e1ad45b78b4d16da3b4c59753999d922ddc5bd8b7116a64e2c91d5397a72a13b49bad37516994e565b2864f169d4e4e5a9864f16d14e4636e8b33098e2d429c7ce891da54e365bb92bd16f54e2e5bb84c716694e265b792bd16d94e1e6428d629c2b38545b786a516d94e165aa864f16d54e0e34f8d6ea703265461890d6a6ff2dec5b8869f26fb208c9bdcc850d694de63bf8e92a6ef13b45b253758c9e2d8a9b9c62916c54dc659f8b4321a22d129b7cb7f0c0a2da29b6cb4d16a634ec5a8536ba6d64db454e85fb16794db62f785f515454dae5a58b390c0e2a7a9b4cad515c64d9e2fe8ad0a6cb2ba457c8af715ea38dc578536395b240945715361861e2eaa9afc6e503754d765d08811162a4d6e3148b1aa6b3151c25b5357852641729aac811206e1ee29a9c6372316166441790df26a349bc349517da2fa25229a7c59d0d26149c8c9534d8c7e17329a5c06b00da0ffa9a4c1c906fe08da9a3ca0d18561fda9a2c1e307420d0a9a1c7430efa1a9436b873310da258a3c7c1f90f1e1b6233fc82f0cfd4d062a3854d0d35485e3529216a67f0bdc2128474a67b151c2ce533b870637045d15339952a18045765337863e230a99ac0f70bd94cce0eb8be0a6631be4375532f871a3dd296bc4d925ad4cb63a19174a6571bdc93d50619bba1d04830532980ce3d42993c017043249da992c35d0de14c8e1ea8a6b2643440c1de531f8c262a9a98ec3d51d2d4c6e0268252a633063c1ef8ba31b454c5e2e78a4301b54c5634185c8a6270bdc129531189be0112805c60d20154c3e1ef843ea61b0ebc1b152fd89c2109c21292fca617137c37853098d3619842ce530584220e6c37f9304a60f03e42f45305a42247d2981c2cd0fcd4be610b8d6b0de215ec9818e5102fe487c97c8f0303ba1c92981c57b03020b6c00c429185220b9411d530185fa0a0297fc427198e0e54212921f06c54bf600c92eca5f71e9c3d2921ea5f31e843d1921ea5ef227c43152f5821a1f92979c3971cb14bc60c388c0a5df0bac73052ed89be138400b8044a5d7006c00b80191321445e3a19116a5d3086475685eca5cf0e5c90a52e5a5ca054c93f80dca5cb4b8406e92e380de12d42e452e180d6052c96e52df87fa01ac0a6815525bb167434952db97c6037403481e8a5b30a9c18352d78e0a1bb296ac56b09c54b4e1828e3e983b0cfc19e8a13183a19aa8b5c1e5233e1b328a5c2cb060d228e3c9914a8da71fdc1c48aa48cd70fdc1fa806e844f0f7c335843d065245ac11382031146073a087c40d0da61a9c087506f87be24044d589b922ba10fc5d08d1d052a454c09f906ea2c30f7c48089ab087e34740c29160a5a31c64967c39f10014b361cb919ea5974b2c54c837715294b2e1c7837d15cd4b26554838f164105d634d81750d214b1e1048042821f0f7c1b5830f104226e44db89bd11a6364c6308857069a0d3c68e8ba122d60cac0d681410a7a043a962cc3914354b0e15182809aa7354c72e91f0a58308641af52bf969e13b45a652bd8f1637e469652bb8c8638127a5c2eb1e954ae60ea833a9e871bac7a186eea56f20b43ff52b5937226dc43688cd076e1cca959c27900314ac60488f030de21bac37b84e2a55f085c10487228fb71f6c34a52ad8f162d3a1f6c3ef07da01ba955c3ad067536ee34f8d430e9236ea8eec41f06bd1e664108c890f310a6e14d91dc85230a5c1484d5d86e60c640f98d5ca32b0da419f8f1e80b301648ca519980b246628cfc059233d468602c91a0802301640084efb80b23bea0dfc059037d3b8e02c8ee29c33016470c4c3f80b230fa756c0591d5939be02c8e6e9c7b016471e401980b2006200bc059002d006e02c801a821b01640864e0580b23812683c0591a0d282e02c8a0a80970164025404d80b201325eac05917a901be02c806ea55316942d38bc0a54f1d8c39e52a580b218fc31e806ea3b31a7c8ec52a3855a07b2950c3811b054a7e15783408e5f016400d872ea53b15dc2bd8d6ca53701640f190930d96153c8cf529986ee1fda94bc40d16454a565f88ba71a8a4a4e3f78350a5232bc40fd8b64a51f1a5434c85490b394a364148ca8a34701648d1528b855a05541fe5289a0ea019c8f852878c52283a4e4c7c51391484602c83630dde484437552858bd24a0e05c80fc999b3334611528185b2086a93fc0590c82190c037527d9b222832499c0590032005c00d89329107)) (q (ReplayFast.packedGroup 6 0x25646188821276a4e92a27c4bb097e007c51147578eae513ca28842ca8af13fc2a384bea8a337dca2082d705b61bc470a82cd080612449d494510e2e0e8425f833b0a8e06f4a12941f28ab2cfca29c60516c5514670a840309221c8427f844f067606f4a0f9432a89f1d5c2168df728820b5c16d86f1011a0fec31194190e2e0e8425d833d003e4fd2a0cc2cd05b6510439084ff0bce50945c04df7859a0b6c335844d0a8e1f9a3abd44105ae0b6c37882cd011a0fec127840309221094a27806b00da151ca2287e7106a37dc31194190cb60e5c3ab94269bef04ac91280bb187a37daa27d4410de20fec24884bd097e007c27f87170fce20d4a0c944da3261a4aa0cd3a90c9a50640de88231372327c3fb83692897477c1b15429938e50a42f98b42a88b01ac03683fca88313ec24484ba849f202c127540f9d92208c4dc89b71ba6318435a881327d32c741ef8adaa53b0764159437786ee325a127d29d1ede00641698cc7049e1b0c0dd530195ce2b9457b8ab1079e4fa2931c8231866508a7b7c18102f23dba127c80705a60b5c046940f253a00742488e01288a093c93181bb037a4c0438c87130c9a38542018823137226ec6e98de50d724e945b88ac128663b243dd842528430bac58e5415884a0d6441b87fea603503c04682d705a606ec00e929d1c02498ca228491260150269d48e1528414c060de864d1c2a100c9d49301104626e46e986b927732d343008aa4a603100c9d481bd0c9a385432d9420a4c75024311424fa88a4a74700808d0042007424884b900d6151c0958623260251040de864d059a0b6c20193b9037a193470a865b282a1c540ea824f0ffe20dc9318823137226dc6e98c610d722c245b8931d16dd50560de871f0fce20aca0a8b0916da2c745b78b6315822a94a24d177288f3d6c7da54159c2a5052a20c1bd0c9a385416682db08061c6c39087e703aa4ea49dc865b106a109441189b91ba61ae45848af328822b6aa22c2db288a13ec7805445a53a380416b82db011a008400e8403092212e4035806d260204ac0de86230c9a3c04271865b0bca3b7437d870303de2ffc7648107994a1af45848b7115e62dbc5b18b2f0efe041aa21cec90d7a204c58483d515b551061ea899aa81f202ca07543f84ee06eaa1ec64d28773854a1988231372374ca1ccec90d6950de96587f6a86b41ac592543395822db45b78af3286345dca17cd911c1950b65bb8b7520d62c7aa15cb4315d62c5459f8b4516822ae43bf8094a827504438b8b8110661a42a08d3a91c2a504c35c895712ba30c45f8899d104650a4a0885d9168635945a054299576028c58b540fa53a503c3619301100e3802a11c0011e422c42a0bc82310424e4c3c19394a81f4a74a0784ff09f6008424884bd07f64f04035930100da00740958623100e505aa0ece1508061094a0e541780320b6c00e8403282e10b4a11871903de0e8c65d844d01ba0cf2a11c0191e0206f400e9423284f3854a0f9412a84b20bc3f3542381fa17aaa0fc64d2829505e16d8f010c9a0b340de8403084a507c0f7871928463854a0b54238c9a385432d93a92843329435c8a4ea83f385432681bd03aa5064389941d994a1ae45848b6f163a2dc4a0dc743246d506670a864d0e3a1f9c41a865b282f504ca0acca50d71504e59f8b4d282317cc9d4540f804212ec25b86c30a824c0698093c1830205e431153018032331c16981baa53b124440593c1260213ec25984af100e023c04884330862100c94e5409a7ea1732a03c05515662c249d58b0ca53b023c00e85cd27ea4a74a0094070cca1974a0494030e265032a03c5cd2802179ca0494070e264024a06c00128172c2458584ed161d501ea03871ca8130074104839b01fe0d8aa03c71728065016417918aa8074ea40008b030bf22c1aa00d3dd01b20764037529d9ada4a742ba8622a7eb051c0955301811e202c048843308624f049fa86c3096a4f749fc93010cca19744038b8d271f1c1c387938ea603201c047809108664fe4218801d214a4c04957870f20124e3e0008aff16062c2c5868b07271e2c3a9ffcadd15aa2b645708e8927854abe02692aea603024404784310e0e2e342c9882f0d2e464c22a85750fcd2e365c68b3716aa17dc5b552af8e464abc1cd81bb2602094a9fec5710bcd4fee84585cca7f30244047801d100e085c0dd929d050201a409586230ae215d46b653f5811e202c04884330862008400e8403092212e403585410a8e04ac31188070c9a199432e857b253a4fd49ce844f10561ffa9fbc001159a48a49dc53f5971a4ea29f9c31113814fc67648a6b15663ec45844e0787aa381a9e1cadd15aa2b7c7698ad0a783202c048808f00424f0c36193c10a2e15c42b485730c4e10c49f7c5e71702116634884590d254fb69378340a7d72de45648b2516fa4fa617593e78efa1d0c73053e58d4a1b629f1cb6516162c7c56e909b154d4f565878b2315c22da479b8aaaa79f2d142d18b52a7972d0c3528b4098f31a9463c5291a5222afa9e0d3c30d86202c048808f004210cc21893cf27821c1c313839d27aa199432e870d0e1e4f2c19d93e180024f7e57f93d7960617fc54b53c190164f0c047809108664f049df93d6a7bb19ac9edc39506754f6658185a316014f3601084b7255e4f329ebd3cf27ab023c010801d100e) (q (ReplayFast.packedGroup 6 0x1934719865d27e1523e381939c9c67345c7b794950c9a1244517839d0b9a304c226949d273a129438c948f1c65527676484030e021c0c41189b91376374c6f29497037a0ceca4dc001293348a456654978d7a2cbc5b78b63176a2dc2a4ac4252915345e68b94939ede51b4700856908b1345e2128f6f0806124468b948727060e74a3685cd1c02122c66f808b0e32523e05c91a8a70738549d494171372374c76486b51705345e7b78d1727061c0466f946ca70712449be946d092238042458cdf01161c147e08a1700014df65868b0916062c1c587864f21a13f061b483950002518a68bc4251ede521a4a4d3bb08923dbc2018491270620bc4a4843301220b6c16b82cd28e21f9c326865b09fe1a24a358fc10e2a173406091210ffe0da49db89b9104e4e949da895f11b2499470d8d1706560f549145265a4ca2b727e0c4491ede252421982db28e24e0c16693bb105e1f9c27f86890c9a3f0486f523d8e9248f27e0c2cd05b61f9c2a384b9003e100c248861706d211dc6fb8fc092934e0c9dd8f6f049e100c2488425291e193432e801b002e25244bc869f0e924df2a47c44927764e0c4178f6f2316337c31193f521bd500e1ca8a12a7074eec2248f6f049e500c219809105b60b34a38859b0fce20ac7b78433012219bc16b82db27061734a47949189f612942f580b90111523e048948d86964a0c2f553838dfe17343788489008a035c9c15403a77611247b7824f084a500ca459489145d522e332801b002e387aa01d403291320ac60954039ede100ca4485cd09224fd43118e010916337c04580d72805522621294878bd2179ca42d21f28ef03e426d8044a77711247b7824f08061244218842d01220b6c16b94710c9a4eeca3b865b290252143788e15281e17345ff80d701fd5216048948109221bc470a871b281e12942e680d70111520627d9468a8ef024441b866f28ee520438d871f29070e7c3ff548189f61294a3fc5eb01f20222a3bc8370c9a1244a3b8cc30e0651cca0780010d3e2c32a3ec77f1c6151ee587903b15c151de32684910de217941b1947586d2185a9ddcf6f086251c432682cd05b602442168403092251d432d94770e261c5437d882919864eeaa3ccb210f162c7aa3bc4491ede10c416d82cd28e2100c216809128ea196c32682d70922185c1b485cd06c602e407f546b8dfa51aaa3ac64d0922166c3f388350e261c5437d8f6da8e632946b48b331eda2d9aa39cb09163a2b045b18aa5288f511c8254f6f811e3dbaa38c44901220234a37ce0128db188c9fa85cca8d71bc4a34c48909c5519e0de931aa70700045868b0916222acc5668749270551965978b4d0bfe2a92a13cec916f62c3c5b88b23284e4762a31cb0d16122c447f68b0e8b3713fc2a3859a8893202c22454619c3e38ca0f5c1eb05654536381914ca8bf005c01154558c062d2a9f8c01b002e25e44a490d100454eb60fd8bae97272e4c57d836b16492e4e5c28b92944717cc3048b288c2f329441189b9193e1fdc9d644498c2e515ca2083fb049e124422481790c3e513c511857d27e21c4c38087a8a7e3187c2f38179086210cc9fa93f10f521b8ca2a945d8eae0d8aa2ad42317014fde3028b069447006c00b8a2309794fc62f384310866100c37e871700ca4f242be87c90d22500c1ca8c1ca793487c3d8844f06c5112630b83fb049e100c2488623030210cc21894552792185c1fd8623030210c4219824f28aa0e7432694570806124425d84bf003601b4332865d0af611249e388230e0626e44db81e91ba631849f8945b078e0cec9294449873a100c41587150df61f9c0f4844906764fdaa2ac181086210cc3269457080612449df801b002e331c90f92ff0976263c4bc894906c61a7ca118e1f1a72500e37e8717280534e641189b91ba64db42f98b7316fa34e45bf542388a651529fac0bb27e9507618b85a318991d5e05e80fe8c2f0b5c16d808d2882100c3788757284650742128616a8ab114434d46178922185c326943b074e4adc9e3ce15278d185ea2b944107f61244311944f0e32179ca1d94330c2e50e69c984ed27295076216944105ae0b6c3788e1528ae0fec201849128721c64a2a864d104626dc630940f28b650741e381bd1aad516e7648812a8ab188ca2986910d261fe48c980bd06c5514e41b8cc3281950e6248842d28820b5c16d86f11c2a02341fd84030e3e513c1cf862306c61934a0a865b194a208c4dc8d8f28724ecaa13cb9523e1508e3ab82db059a515c12787130e2a1f9c25f882b10521fe4036944503d20cec000941396022c1c9f7c607152d1d5ea2082d705b61bc41669457080612443ab871b0e3a1404a0993a927de06f4129836908a611443fb869b132a30c4a0b8e791045507e2768b7ea7df385420193a927de1934a13941f26e2196ca29541385ae0b6c378871d0e3638541668403085a504ca11864d281d508e41985e70d222e02a09d3a91c2a0e5c12981bd2826509ca0f865b149d504e2f394128eaf510416b82db0de20b340469457080612443f393a90eae516c212942528ba193441189b91ba6327ca1194550e2e5162a2acd6928a95176a2083fb0922188ca2787170bce500aa2dc49127520fec41a94510e2e513c311864d0cb6329441189b91b1e4ecc6b49459966618245a15451a7523c943fb8997132a) (ReplayFast.packedGroup 6 0x26e44db8d8f18c23c8ea218e77902a18a45a18e97168937de933843301220d2c700862327ea450c9e48c4d989a37dc56a4c4d9c3601ec58693d915ca2c2c5598c4d161d37de5708acd15962b7c5698aaf283a2b7264dc31126451166790947e889f4ef45438107049e100c22c864d089e37dc791949d0cb6326c388937f104626e464f87f71716288c73b549da4c61c449b18823137226ec64f8de5293a519e5a3946716f952763fb837126c93c8e32686f9126a51fa6fbc64d0e161bcc931865b19373dbc49acf231045113e1278107150e4ef422c92670866024416b82db0d865274227893509fe12c464d866b0cde508c19d4935859a0b5c391804d1269326e36184fb094e387c2f580b92285113e93393bd0866024416d8a87020e1b0c20187091bee0cec1b4844f0b36196c64d54a5966e52865aa85ff1559527637b86f10912138c2f28cb31db951765bf8b6b1bd71d0c5da4459a4ce10cc0488e0105ae0b6c36184030c464fd48a18deb28ba1164a4e871106964f22a4ec72309f64f22a2ece010c46044c384870b06964f244e0d37f1e42265c4ce899511d2259c618882124ca386c4e091ad961646b455953c99fbe17b26f5d4a10de237ac98853bd950e109493381070d86093c9de87070dea1c3c38694a327925174a4894ab271d52461ce8a6ea8bb196c33292ff182d4f2637a870f043a0e743868623293a51729deca87084a499c083824f08065244a4a94a527924ef4a56871126fe2e0432e801b002e4bac2f9898ea95b2e04a55c65d247201ec49953bda77a52a63d691eca793041c5439491049e499ca4a84250e121c2c379821d24ce10945c6865d00364d649e454a5a77a4bfaa48ca87084a499c08386c30806526ca4894a1294a116622c871126fe529e5118b270bfa2ce222cc723170213fc22c54a58e122e3441786910a8e164c00d84b6a9431bcc37b86f92946188c08994a1291a17f42f98b26a923499c543824f084a52449e8949da8ee5272a51c541091612daa3bc5e928ee179aa50cb1116fa2dfc57183110e864c8aa4fc10724ce2a1c12784250e121c2ca4e8edd0b2620bc34b845503361144a1291a90aea4894311549da43e0d2c2f6549ba7ba0e542a0833f27ea188aa48d26725da179aa3fcb1100f62b8a5f4caed17d22aeaa21cb6916ca2d9c57893ad157d506e3358340a7e32c44571831107792a1e9338431049e0b3416981070d862a1c25684b501123d462e68b8f81ae03541fc82b300dd2a1e5c7864d24ce10c416b842d020e1b0c2018a870e0e1bd4387870d27e251fc2eed41b1ea2208ca4689b90be217746c78b311aca2cca7a8c823137226f449c8857291a168c2f8944316262bfc5688f51156d5236581807b15a951fe5ff839901c60cec1e385b1a836208c4dc89b71272318440a88130b62510c3a19475966651c62f88b50a8872d4c9c585e2a8372d0c5808b1528362d12a0ac74316a14fc616b842d0cb650545ff8c16950f2e3c326926708620b5c16d8091020e100c54393f129021bc47b788231372327c3fb8f250e224da4511838316294fc65438b8f049e499c218842d020e4fc427d84a728fd4fc632d92670862024416682d70d86100c9f89442a8cf2cdc5b58b7923a22dfaa21c04d04a600049b18afd16220e0ca2153f1885a0d649f8544380024d8c3fb89dd1442298457e8c9f20dd4fc61d786f9069617aa543cb8f049e499c21882d7020e1b0c54393f0a81319345118b01162a3e3c55c53f1a4ce10c416d82d701225204378866f085a187c361840328960da41ac8c9b09fe1c242538833011205d49ddc0d3017d326e3268c9b26fd2a1e216865b289610b41ac8a871db92e3e93384310122380431193f50b9a2e3a9bfcb7d166e2d545bc9177098e36446b2530d962e2c4c58f8ed31645499e0478e0127812e3e21681070d86093c201843101220b6c16b8e010c46044c9fa8b8f003e02f409283630bd2520437892670e1a189c5ff938f0ff2151c348526786d21b0c8c78341288a067425b84ff0d262e028c7cf6f0fee265c4ca8c9f11d230c4410894924ca345c4ee8a2114c241ba68bc31107920ef25c7c4310122380431193f505ae0b6c3618089232604ac24484a70956052437883410bce2e3c38392dd271d2e3e218809108063dbc68b88330b3a1a5c5c74d1788620b5c216870b1a2d3dbe5a38b1116fa2d545bc8ae30622168c793c6a51e4e45da68bc7572619305e60b807b16022c3457f8b0b161e47445834c1795c22b745688ad915be47445694beb982e27724a4cb2122ee2c7a083c80b020d11263c58826820f11247b7824f08064eec4a48d170866465c04882d7059a51c4083865b29022fac41686f10ffe0e9ca1184ff0e3d2fae3268ec909224dfc8c784a501122fac933518f89221934764937f0e4a51d48c79267904626dc63089b91ba6185ca21945b064e499c56d518f8b9a013406b80d904a602240ef84a900dd041e7b78d1708660244337918f0b9a524421980910cde17342018491291a193476487031c66526c083518f9ede345c21980910cde19347b78d1708660b3416b840309224fc428084a50112463c38e947504a606f4a04518fa31e303a9f8c433059a0b5c201871b0e4a208c4dc89b71ba63184a3a8e3328ce510a719c5cd2506035c98885ea9a2f3dbc24884251a2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114606e834080cb0b4c083801f010612b425384890d86153431284030e161bcc38384510c76019421689d71b5e43542f65143968e2d542f88b369b5f4dfc78f9303285a262c6c489b9159649945d249d781ba450a032c40308a218ec037802100ca007c3128daf0042179c201937f260650b440a83c71a760c0421289d6a85b2c0457f85f1160536be2018daf0bda0d64a254dafa6fe03746d75303934a30c4a2c8a23208345dc5a04daf867e0d041b48dae88a3192ca16835782a64c0a169c0830d86041c2a6862508a218dc25985c705a6410437a8357085a10cc8a184e50bce4e3a1abc4b30d860d5c72ec70f0dea00045868b0716162c3c57f8e5d1ba90d5ea0e8356a08318dc8204433811e10caa29c6371db90b4e08384510b8e020c31b86c308061c2c3798707285a0b4c8a1842c85a7100c31b942d0a9a5074169542d80022c345858b1115662b343c5838719310b4e31b84b305a6508e2f38b8c85a71394047856b05a5507e5be8b6b166e2de45bf931d1cbb397471b5411869e4f0e58180e9152d4d169e18ae0a0e719ac9a2445181061b0c083854d1a12189c27d84ff0dee1c44384854d20e610b4a0881530c96179c2288c4d08a719ac19d445188a2114c34c5411885a179c8a18c4ca0e7153483981530c9650449ee80e0a82320cc34c817324dd41ce2f387a9170218eca088425084e41caa0ccb0100f62b4aa0ac60d0be62a7a839c61b228615f4499807b20e55046419869902e60672981c155068148e61e78b249e5f2b245bf8ae3265a2c92041c807010534ee1ea83cf159d2e0e5848c731639262e6c98c9f0fee2c445648b791e5e2bea041c1070c32020a223c66b06850b4e218883505b64c0a041c1071316171c31b854d0c4a100c24882d301061c4c38c870113220d5c1d1866b06790d5e21681eb906e330a041c2d30106041c2a690e313164a942e386370c4a100c24884b90042111c1ab8d3b050a1c0c0f59197229907ae609940308ae11340f54357886210b441b808f0ffe1eb41ab839f0de21c7a223c2850e2a1bec0328b83060220ac3ff8cbb088e07aa5c1c403086210b40be8bff132300045868b090e922642169c98b020e153487185e70c6e28ba041c1070a9a438c4c585e7254a18dc31284030922024404682db05ae0b342cd82d3003e008425286f1171a020c69d882b0581020e21680830e3e20dca4140838e2a1f9c3fc808285a7041c4c586370a9a438c2f392a5097228bc38987190e022e0c21682d319765032169c42d059a0b4c2268453056650340ec8a1701112e0e2129452886702442194a879d9220444bc89ab11fe374c35a8b0915e62c745b88a7f158125ee7648a8712f62e0a4bccec912f12a1e5b991d516fd262e083854d097e340ca2b94410c4a100c248898b03022a1c00d93bf0e261c0469dcec913212a1e3128a871a754196561942d16d934ee16682db012206043268625080634ec33786830fce3b2483288109a770b3416b82db0c9a1894201865b0de226449d486171d921c5c3f38835084a3c424c5c491020e15341fd944128ae340c25f8625131634ec543c7130e022a1a69dc5e70c4a008420192391d9220444c889ab134a1c146e98c3126da208c410864f0ef615f4378801b043605cc21388330d324e4c5b38d3b16c548e6010801f08061bf438b92390ef61ec40478433275220844dc8c9f0fee0da40415239804215f400d817d08064ea44c89239084e50cc3a493a79686499e2f98b50a473100c21691a906d21fdc4cb899518c230c440a88211c621d249d2498b820e153425f94410922189416d82d70de2262c3898a879d92100c4c8ce151321262e08382db28820b5c3788e1509221894201898b1d92264640889ab134a374c61886b5274d262e083854d05b6510416b86f1059a0b4c25f85e70922515c20187170fce50649d48625282220d40de863b00de0acc6c289ab134a374c64f8c310fee2524410838d274a35a4562497998c22042083c807020d25468d18340927f2dcca0f8b78926b2bcc1be8aa4820f202c0834023931625e4011893f12a2113e9d6824f9b2245da113c9910bfa25ca0d6c1ad044d041e5439267020e1b0c127844f095a12cc25a89350e0e1bd491c843301220224700859d09ca51b49de866f105a508c3ff53bd8b9a02e42f552398dea1094a0e9009271e522ca434935820e113c25a84b3095a2a1c93386c3049e100c49a923908660b5c16680891b564ef43268c8308b2208c4db8c61263a1fdc1b4931aa63b2c445be8b7f263a2b8a9dec107150e113c1279267126a505491cc4b3095a499c2018425247219349de9495171a208c32e89b9002e47cc9758d8f004625e47698972a77b1094a54949524c719745c65239884a12cc9339487277924d6083844f096a12cc2568a8724ce1b0c12784030e1648e4219808928de19346d592630cb624d4a524dab8cd636aaa37d267282b10cc048946ea473041c379870b089e12d425984ad150e499c361824f08061094a0a864d283a208c4dc8c9f292a100c9bf87f7171a197491c8017070e24faa0ec39500220ceaa0ac1070de6113c2598a87293e4ef6a498b8c9bef45dc585831107aa08d4535444f950e041c36193bd089e1c1c37a870f0e1a37dca0a8c170cb63132a0ac3a30676113465d53c9a79e168ca0a53239046) (ReplayFast.packedGroup 6 0x17cc5888b7316fa1a7c95a4c1d89fe53cc3118693289a20cc234801d0176307230bc71d01be1b8c3bd84bd0e4a13eca91857b0f5a023416a866f0bd6509c00e80b90c2d509e39284fb0cde17ac248864d28c206ec0de80fd04260e541b494cb284e32d45b994351591548e3e4872481bf1c9427d871d09221bc4a9180df2a4a193432f865d23da0864a3f8f1f28d5549639293d1232b51fca0a941881bf12f4036871d0e4a13ec37880a500d6124406f801d28c64f442f5864d01f251fca3595172329518e000937c81bf287c06f821728fe00048ca9462aa4712f4036871d0e4a13ec37880a507f6340c27f84912a46117422f801d0176545c311864d0cbe19749b894a904325054a81445f943e3c04a26865f0cba006222ec33f0682511422f845d0d35548e39284fb2a46549400e95171701549625e806b01b9548e38e872509f612f403583fb1a06185c00e95231702199c9e8461780da1c94764849103d2284c1a08369078e5114a018b8127a2193430b88131356374ca665523943e04ac78080190c4619945c04249900e0922a90cafd081a2b92a8fc65f29e554764c589b8aa37066489c529d81b2035c335806f253a021a5e5c00116222c245599499159a2c2c1c38bcaaa330f541e055178bd602e470f4bab88262eaaa8ac3af06bd544e7928cb4aa1f2c5c6b08b1a97971fdc5e58c22a80f4fd41a0522d9c3648b26b9c1fb15f522d65a88b6729b63342109c36106be0104109921e8ce3104c575424980ca1244124864d280e35cc27f86fd0e2e53dc248864d0ce22dcc5be8b791ad21e2c45a4671a9a2197c32e865b0c9a19c4257950f105e44e40cd806f2a260b02a87c49129ce0da47928a1701fe0d82338c49129a2197c32e864d097a01b4338882f2272543c3f395138ef647fc40f835f137254461b48c8eaa1f119c17d9505a43e0d82338d4e706d23c943388a6ea9cf539c30b4d738492501c32d864d00ca124425c806d1ae6541437f950da9aa51ac5c5950b86fa542654f95078bfa2a6aa82c64d2a035404a81cb1116e62df457d87491dce321477455019e2251ae30b87f7132e2564a664d738cb6197432f849128d61c8432691db243e0be41068d0f06be0da477093a9003a1fdc14189951ae60b72a7fc21906cd51aea358e8b802e06fc7458366a8d71e8c10c946aa9fb199433385eb147e487c8468e1ea80f0924326806509223b7427d86fd0e2e501ca7b54fb88262bdaa7bd4d529ee53e678887f6a80f1864326849129f212bc2e68a2f0cca199c2f580f9037e0104846821306d2501c58893a928020002a03ce150922501c52787f7132e26544ac8c310d72207c0de926503760364136806ea9f3124425e8a2f0c9a199433385eb01f206fc020908d29f23b7e76f8b6aa9f30da40358e15280e1fdc5278997132a256461886b9103e06f49328451072a51125c2cb8517262b2aa7bc997132a256461894cd104553d62098afaa9d7000458894d995fe183c58354cda8a2104ca66424984921534a6890e30bce28ba124c24929b220bca7594f389fe1a42a6cd4d929e34f4451754d999be536425c54ed8f162e92a6cc62300d64894a6c54cda99a2c22a28d45115e553662f48b8ca99b3bb4586545195ee3c3c77447dda802035c02047c9a7a22e02124c06529b25344248824929da13ec27f86fd0e2e1a4c34893a90f921f74a77935328a23c9477b94db299e533456654ef897a0fec0368623232615f40b7801d002e087c14182dca9db5344a75ccdf097212ec2a394e4a9d32c2458694990d3e1ae2a72c6230d2605bca3642498922092427f86fd0e2e1a4c9d494e526a6514479294e7a9b61fdc4cb89591ad2533e584840716394d4e2e680d72326533c9a954e5897a0fec035862329c705bc0ce424999be12e4311806b0a8e48941b3836104921c8472886e50dc60864021857d024e005aa70ce150d6a3c3ca638d69101e395c58654df8c4648948ed54d9a9b228baa6ec78b1bc14ea65888b25080e4ea2a6dcb0d080e2c82a6cd3d119be12e4035854d29af188c91285e8a9ab2c4457d84132751534e00b812aa9a318dc68154cf811e3802a66d3b50e9225744ce89ad0fee29ac58854cb96fa2d0ca64c60516cd531e5c18815141e38c2a62d22315b101964058064a987530c3c1877f16e9530e5bb878b16f553061d1833ca97f19742be54b38bce52cc2f554bd8e0e1c4c25c4d859b0a179aa5dc6b512ba25644d6897f0f76283c5bd54b99ba6327c35c87f7296f2bcc1b88adaa96b2d443278b66a967199490f54b196ea2b149b08af6a95f45dc3a787931f1952b60be921e889f2df45648b7916fe113c57d54ab95ee1d0c57c549f8e861df48ba4065900e0192a4ecd61160552565888d8915c5041e1bd8baa80cb041c30c8064a8df18ec0374d8583021994663801b13af0b6c37842d3a92a109433280188107196c1ab864a80cb020c361810705a6007c24484a7095a01946c286f50e1e51bc1ab89d7085a4c0e1cc8a6ea55b20544d589a5126e30c482085c50b4620849568b50a08341045a14d858d8618942018d852906179c9bf9303285a524e6c48ae11baa2b7aa41c6f928df179c86ad42d291a01ec5698daf8be22b426c2c62506ae36144eb842c9b0b100c2288d850bda0d645f14d859b0a2694618914328b2288c410877f1689)) (q (ReplayFast.packedGroup 6 0x380414084e5188e12dc2a3955f2ac62e32ab3cb072acb18a45805563905e547aaafc08d00da023c3d893a30cbe188c0b78692aaab101c592554b9616101c58f40e1900e023c700828101be019407084b509661674aaa86f909ca311caaf954b171955265868aff16165524587555f9066547c5c6428182fe0a02aaac807011e380403280df01c212cc25a86c30e465554aaf86670c46342c093817700de021c2f68cb30dca20c49fb82a30375557e259955f17195586578864f15d9557e04784b3096a1674aa5555581be019440380e10966023c70084b50b3a20cca8f8b8d0cce188c0bb85e8a6bf103457e40e1811e380407086f90e22139425b85472aaa552c9af555d9ac22c1aaaccb1129ea4dfaaaac8332a3e4d7e5c086670bda0a060bb862281c3023c70086c301c21c8c25b85470502552c76e4281811a01b414088332a3e2e043338623024e05dc043935f0bd9547e32f95550c450386070808f1c02023436184ff0dee12c4110951f2a9620c4aa6955927ed556e993881ea7ef188c685812702de01bc0438473053e06ea070c08d0d86038438893cd010e03d48ed40e1811a1b0caad93f7096e4f340358087024e03d405f8c4901c14fde36184ff0962552c9ee93f6aab7023c700808d0d86547c9e68087024e188c32f95598cce2e02aabcd75161d547e41984fb2a3e2e0433385e6aa1f37841c68c96a93b543c6f0949d160d3f6e03d8fda8cf73c940008b07159a2b9457e8eeb07be103433d555582de1a5a128d17b04a211caaa9c3d51fb72e945654bab862e0dec5d540158082010c00a498d9fb62c8a499c98d209624caaa8c5cd24de1a6aaa7c397067555362598711096219ac9fbd41900024fdca3f531b8736005c10682f72635552e32f89e6aa933b4c58155478776059408c42958f820a543dc5545a82a2d545a385f515595056a0a8b390c022a728f1cb1f23c62b0aaa1c3c1077a0afc1355541898e1b72a9fc3df15f940b6425902caa7b30544ea4245848a11b2a9dcb0315da2c5c2028be8aa7304ac0358145096e54de27f8692aa6b2d9c5d78b64939f05444e75533969618a459c4f23878e511425b87111e4554c697b81ccaa5f2c8c2028af8aa4b5494575552d8d7a1eeca10d421158154ae18b8afa9e0347b47808a1eaa5303b487a552781720102a92c405162934e669c90d1a9f6104c5848b0d21a22c3aa7dcaf315ee434457c40df900e037aa71c62916c953561b88389152952e65848ba515e54c9e8be878315f23b9c587517d96163b9c57a4e8b802e47cc00c917c840f081c0dd4bb983a606ea4bdc127010d14063a98a6a837f06fc7454249972a29aa0dfc20d0eae0d9a06fc24900ca124406f81bf0c4a1534a6890e309721c1470a94c312f625e44db8e79103d06fe5dc85af1d9212440df8673264e1c142e68e1529c6140432694c3103e26e44db89bb1ba631844bc8de50d6a204c4fc8a7d16122dc40a183d726a914063828e15095e13fc2808ec909225394a7986930a1e3804419819b08d21194235809100de542c06d94c329aa00741118253037a52e44b789b90e622084a7d8b0caa17077c19d54e78cb6179aa71d1db258e02e441994f30cb63b82993c4b900d6151c993537d9066538c34b53278e36337c24894e50c9a197c32e865b2952520410786f10ef64c9ca81881f28d626e46e9950b28a14c9e8fa883302e906fe5dc8491264e13ec38285cd26fa179c2f586670cca545c05c81bf040e4a0c32694fd1a1e0da49c1d4e727514df69c1937d0826101ca6992c72a472bd4a78caf309da2be2963d1db1a1e02e496354d3963e533ca30c4ed16454c9e5dc84910972518438d85cd264e2e32a65cc8529994c9e326806b1062199c33294a9264e540ca3583691e124b2c17b8474a64f4bcc99380daa8c312e4035871b19be2ee4311922528c1518e5358ad8a8c3188c2e6946d0bd202ec047808d2902021c3d6820b0de12ee625d87051c2a12f403594411d9212445dc94610c9a196c9b894c3103e26e46e9936d0d6a17cc5b954618e0a1ea4a2083fb28ae1244a7986930bce15f431188330332534c912912f29aa50549c0cb3f168a13b45a04bb9977219349b88cf926de53f45c0536f86d20e6c9b793a927021fda9bbd1db072e0d7c1208209008602e447d4cf98c9a4dc4a6a86050c2f2d8c9bb8b6883df2bac3028af081bf092403280df0e4a13fc27d871d0922185c0f794d121be33e4378942729ca193432d950106ce02e47704cf98e3a1c942488cf90c9a197c32e94a90432540267cc4ff29ca53cc3498e011066066c234809101b6007405c8361043507be30b80df0e4a13ec38e849128c64f442f586670cca186490f85cd0172545c7808f0303de01a406d46178e4a037c25784ff0e3a185ca6890df01b2035c0378cf90dc6509ca72865d0f5a0b54044943583b206eaa13c5751c0133e627f84fb143e117c0ec861d29e61a4c419846919f1185e06f872509f61c74a1386190b9a035ca1a86170dc615ec1b3835f0f5a010419b8f02a86b46045175427a9e21c9260ec1d903760a8c1a046179ada287a06fc4bd00da037c30b81ef232a1c74371872509f612449e885eb0cce199432694a91e06010493b95008c2f037c3bd83fb1a061c9476484910c2e3074326865b26e2207c4dc89b71ba631849b6945b0b46) (ReplayFast.packedGroup 6 0x89a29dc4b700d6528caaa8f250fee26744ca8967186214ec3268cb50b37208c128c25129b514ee3118113244a463ca6d954b0f161a9429d445d88ba4fd4311865d08d60e54a8282fb284a47fc781952706c911aea04955484a31e2caa5422181c2201c06f80650b360884235862104a12e162bb84e48c433b7422cc65b28da4ff4700425188d6088436194a3096e01ac31084590df2116c4189467170a4d2c0cf8250970b0e84459833b0c9a0f1c78089b718c2516473b8e9716d1116e32d94d688b312dc035845b170a1164000923926ae267457f8b070e8646f25c2c8b30c9a3c044dc89b71376327c6308de5170a2df4a2e8b36970b1fdc1b48f0d28b20cec1bd83c714473a5c57c48b3a946535a22dc723096e01b403594a30cb6188c9fa92252a7217b400e86e50dc24bb414182dd05be116c22c899d1bca48e49ab877f0cf71d0c3dd445b867e116c1a046218a8e01aca5186c3288a188433d86f92986519c30f8b850fee26744ca8de518623954410935f26c919eea518e6f0c3e00049b1867b15662b948af8afc8c3f0cec1b487f7132a30c4775864d280e188a235c2210d86187c51184b521aa1be4a61955917162e342e688b308d619347808cb513720dc46c7934488d722cc5c7946d1c0215a40488693033611a423580db009a094c00e8222916719ac45950d584422e341108723096a187c361914316222df45bf8afb00f61dfc3a18ae31c9636ac86a857f130a197400c8e0129023c0c22f51438ce612d42d791430cd643543268f011372544419d5143a45a116478f923926ae265c4ce877f18c232e46f2953d21724ac286ac4b51b5619aca368b8f269e15a434984690675288e1108a230df230cea0a9558944708848a18b8d0ce60884619864d1e0226dc4dd8c611bca288ca2c8f2394da27a49588b449e033bd4aab8b0c98671b0c11084b70a8e528c31193f508ba43525c3c0c10681187e110861f0df22e1c25a8b8d2ab2530c4198b8f0c9a4b2c65a4b87aab2530c41984b71702151ca2286910c9a2e1c65a461f8c3e12d47378c33171939be5888b7d15922dfc5928afb0efe37847ad8a7e986730cc3268eeb1372327ca1b4c3390662e3e3488b8f0b39187e25b85471866187c5c04c3396222df45bf8b251dee1d0c3bf807723e1187e41994090d21088636186f70e22530c227861f04421d5caa693d10c9a32d41b4833b1e3d1d5e32d93d08443187c37b8711089e20cc3ab822108b230cc33d42218c3e20cc3ab86f70e2212cc36193d10c9a08847758369137226dc19d8d8f18c23c8a3abc65b29e5113e58894f5089d187e25995448b37038440380df0d8601942cd861f0eae1c8c7378f01073628fc00a908d255d3c064198edd21be196c93786949cdf1c8ca5184b70a8e39bc1cd8a3f002a42349e64e6f80d6188476e47578d8601943ab80f900824fe470094a91e063c042f2946d27a51d5ea7f8e6f06cd188632d937d0c45187e36184fb0dee1c4425893d129fa19341b4822127ba51fca618cb484431934a618cb504422dfa2cdc0e1100e037c36180650b36187c37c86210eae4b1c2e65195961a34b45854757a98620ccaaa91db037e2e3432e91950eae188a8cac5692aa106fe700921f037e0834311835f0c9a30ae1b48cb48c43139c3d494a3096e151c31091db185652fc5c64c2b87364c6c90f908d0029188603594c3288a553c9b495550c421934a6f4621996a0e0c58b85f31629187e2cd80e1100e037c3618065185612d430f941d291a48e49ab87430efe18840008aff1d262c1a310c80701be019436180e10b3630ac25a861f283a51fc391862125f246529abcb0f00f62b82958c7431d2e37543bf87bb0f72050c29a9356a4732c3403d8adea32b1c8c700948129520864378835f0ef60da465a87571ea319343114621a9fe0d84a54865d0c422e3e2b4946c8c43197491c86908c3f037c03286c3100e03842cd8c2b096a1c8c7a885a10c3e4be4700866f2952188c10c92b1017b02f4020461f9ca253fc18594a9050a022c1b38b8f0dca1b8c05f86210c3e15f27a8c0df00ca1b0c40380e10b3630ac25a87231ea2465497cd3f92a4e1732936d26d15c146564198c2b0b3a55427a8c0df00ca1b0c40380e10b3630ac25a87231ca253fc18594a9050a3d440454c2b8e46465461590d5072a3124a4d833f0cde15dc97c9526985712dc2a3806b29461c8c61592250c46193432e948129520864378877b06be0da41ca8cb528fd30aea7f8c2b295219741b0923988d21a4a8cac4b7106651145c684b70a8e01aca51872318564894311865d290252a410c86f105aa06eca9383412a2930aea7f94a90cba1a422cdc0e101be1b0c27f84b30e2212c42cd93dd232927060008b068b3720cc5c0869b232a4fb40a6817484434fac91c8b1081c3201c06f86c300ca023c0468e010502038438486f30e161394623955f096a55a4110859b171a197c41781992ac64fdc3ef866b075611d22cdc08d01be038438586f3100e023c70082810e12139462386c32ad21ec44e086230cbe166c9d188350fce0aa495593e0938302341108113024e021c0dd92c325562704aac8ef71e4a1fdc61591aca4ab20bc92a5569811a1bcc385808f1c020a040328367043a0074384956917195556588955526fd55a632f91930fb6197ca26555f811e))) (q (q (ReplayFast.packedGroup 6 0x4ca41d18446a65318dc312883719861ffc1b4880708b218642f385e90982038ca618d091c8b2acc5858afd15ca07ec2068e449a13530c72a89b91376364c6f28f4726c91166a61949d136e3184957402388b6020c38686f500ca008c22c88070b9a4da49948d090c4f422c3138622a6a3196ca7253298b9a0304386870f0dea1c1c9c7882d21164e8c32693df298652349a883d526514e8e31186910ad238029b4c70d0dea40241ce938f06c228fc68480fb2116188c3328212a6a348b4a46881f1372234c994807b06562acc1b68ae4a6532b442ff8a9288b3008c041870f0dea1c1c403845909cf43cc03d8d3b15c22b745578acf1e5a2b2a22cc0830e0e1bd4387845b0046201c03284e708b20004879cab316162c3c5668afd293e2c32684c84f0c3a179a22cccb301f61162273c7070dea1ea4386938f09ce173425a870d0e0e422c2ee82a30c4652fc32f926f0d361fe41b080b904251776700861d011e15a49a8402388b612d404186c30046114e1d184528047116c041870d0dea1c1c36180650bba3424403870d0dea173406c80231df3535c313c6670cca4a0c27285ea80471c1c38684b505461bd438780230c4d0a8e2ce808f0ada51b2011c4b50b9a036403780d70dea1c1c386870f0d8651340ba864d0ff24f7c19d8ef71ca60f1c15194c3004626ec0dd8de503e24e3473792bd0e862b0c6be8b1e9cdf2c8457b8b751e5a2b12684c06501061b0c38386f50e1a116c2ee870f109e201c700808f0ae615a42f385cd01b206743498627906e1ffc1b494c3293a26e44dd89bd1b26363c6f288572a76510c8d6936518563bdc18b8bbd1df1177663a8399067e035c4038cc3106e1774140845901fd1776403861d109e38042f390f288b7020c386870f0dea1c1c36180650c4e3424a51806b00da151c4038e6f269617749948c1708b64d8e37a870f0e0e3132994c70f0e0e0e741af836122964894236846f0c4620b478445dd8e1a1c3c37a87070bba4ca462645dd8e0e1c3438786f50bba4ca6a6b865b182d177638386f50e1a1c3c9c78f9506be0d840f892250c4619342ee9239246b4af4aa54f958ff205d2737c54700d61c34a518d090e1e1bd438386c30d6239bc1d1833b067e52441e391211f2a535c3268f01264626e44dd8d8f1bca46b420993649f2b44841e380dd0176188c3268f0126464f7c4dd84131bca4d92737c06b288a11441a0833b01760da43fc839902ea188c3268eeb137226ec4de8d8f1bca215ca2191ad26ca30ac77c90751f2a383455a4c4f989e2b3260ecb33275a2ada5e8c0df0c522d8c55f8b1b17a20f3c50fc2eb1b6d262e7ae8b2928aa2ce2070d4e31681037e3148b68810703842a680df0d86020c37986f70df234242e392a50c6e262c5888a1f2836000250fcb7f16222b243128b25080e2e3450f949526522b8a50fc341067e0a8c40392351cdd262e06f808301c21bdc68486370b8e1be42a686c300ca262c37c862526c618dc95286f7171a0d0415482a30c3217a42f386e50dc2138416e8c1d143e03dc8f6408381c2037c041870926d148d630c85e901f20d6c0dd8984a0e748d4639498ba8360004a6c408381c2153431280df0106262c68485c70c6e1c8c5bc8b7f0f062c44312937f164a41cc403941e93172de45bf878316221b0c388947f26fe2c9433593dd15f6104c5d289b913160da419d537f98e64df665f8de08107038406f808326d3514c68440838a9a1b0c27d84b30e22505404185e70c9a196c0008ab316162c3c5668783070e32d29b1cf250fee265c630931a8107020c9e8534f960217cc5814e2b83f638aa98dc8151a762b3468e8afca5f334eca9f8acca55f20544088e310e862c3c6398b228c432aec2f98ab888bb3d6c6f04227a096263440f42219bc22b3a070c0df100e038411087090de61174113862122865562459c0e91e8d089e22e80df04421c2c3798709100e089c459918f96222df45648b7915f61e2c760ce0d175736445d248b3a94612dc035845b171619344594b8b97162c2c57a8ac322fa104c1bd951c9717251c95e92910c0a3b024a3cb0d158a2eac57b422781be08843848b8d100e037c11086f30e161174384861f096e151ca5180e100ca089c9a58b8b0c3e3c844ce8967235a3c7ca048ef70c46044c8c7461f96222df45648b79168e2bec5aa83171c1a1a942d1901a844f037c11087090e16117425b854701c2187c41786910c9a197411382fb284a1dec7888cb48c3f12dca5186c3288a187a22ec80701be088438486f30e16117403286c301c218844a351bd9f6a2a9a8afcb65160e537458d4c2b961a2d9c5908ac51f6a2aa24a3c4b7128e193432d866509ca30ac0008b111f032c345598b0b159a0e1c7c04c2b80d629bc1ca94450bd603e42284947896e01aca5193d30c4648942f6836709ca024410e445d81be0884403845d0d861c24379870b096a457c8de8c2a91ef1e2c3528d651a5a207c01e82c30ac605b4432894711ee196420e8c1b156e001c56851bd8e12450a8afd3dd2aaa450ea848c7b0c022ca286acaff080e2c4a29dc13f0889117606f82210e122e3406f82210e1212dc2a394a30de61c2c07088070d86019422e934b0a762e2e41786910c9a19745c58c2b96222b249bf8b8f800e2b8a5c5c82f044e0beca12846f0ef630aa113c019002e) (ReplayFast.packedGroup 6 0xe6ca3595028b37166c40f54dd95a6072455c50cf96fa2dcc5bf8741219d53463fb8995186232d4411878b27ed52fe16582b2a19f2df45b98b7f219e3ba2a54c82328aa35d494b549b968a17cc5a9549795f610345925495963a32445795491841a0b7291ecb39164e48f45a054818c0a182459654738e92382aa33c1c9159151762b6857b0fcd51565908c9115ed51366c78c1a9d132d345b893b31d122d8aa20cb7516662d445b38b7b29863a2460d543f96a217d455454339ebe265c4ac8e152a26111c93286b903922b0c3c58ac4a857530c40f541596fa357c5b952638cca498aa07caf7081a2c82a04cd750efe3a0a9fec27303754fe6a618dc490bf265c4ce8c6110da379442f5297a52e2be29fbcb1f081a2bd242fce971baa1d0c0a187bb0e661cd414986ab10bd037e06f8b44a7db21b439953eb87be3a5a9e9c80b01494f365798b1d081a50ca9cfcb1d0e922c829cec77d1af94e5e3148b429abf357c6b4444796e62b0458e93a5088d4dee5be8b2101462b129bbca8b11814d4659f85f316994b1e3be92eea57f50fc00c4d03966217f45a74447871a32d21fdd4cf28650296011808300ca12441fd8447014a1c0437d870319be12e42a68d030b9a201c83092bf1d92422c311864d0bb94afe1ce836106be085ca935061900e3d46000923926ae2c245598acd15fa1dfc8304d038e02337c25c806b0a9a01b437d87030922173406b88071d923d44a6b86670cca387c32694a9042a403468188598746216294ecbb516dd340e4038d029ea317344038ec901ae189c1d18ef918ea3d4442ccf01137226dc4dd8dd318c23794a2d8859292d3d4632693930c4651b48c98113011a0c1c23683c7102626ac4d28dd31862239ca2894cd1042395c3bf8b0c9df30a0407f4627906e330c68193930c4e2d8c55f8b1b20d62d9a681cec91e0251cc4dc89bd1ba6215c7748c2a8c4f4e4c3278b4d15762c5c8358b50814b111c04183fb004601942488d030e261c54a5e8cdf00d6153405285cd1df220ac609862727c13be62e68ef929ae199427293bd01b53be64038ef9195700049db8b0715fa2b946558b029df3036c845801d0172188c1b3821d1dcb024477240a58e2652f438a8df10a9a01b40358cdf092251142e680d7014a535c333866509ca17ac07e839929f9029640380a51986116a052c8070ff20cec052900d08b7116ca4e88b51dd61e2c9ca4d03888e020c1fd802300ca12446818cdf0972153477c8f510e3e173440392c70c4e42369cc939727393d4641b871f0b9a1ffc1cf862721163d4427d4ef999be12e4035854d09221c7c2e6880726ee3be470a8ec927324afc8468f0126f65192846d3950c9e13b45b14d03888e008c0418719281a340c1fd84af01061c6401183a30cd6285c84685c7254a0d0c0ec92358112022c0438e8aa11b340c1fd84af0cd6020c1d1844700ca173406c806f06760a84153846d253a067a681c0830e32111c0118d0328193e563c180949cbb13b45844d03888e020c38c88371986008c24888072986116ca4e8eeb0c9a4f4222dc9b9137a374c6c78857235a30ac6b490d0888f020c1fd802300ca1244a68845b0e021bec3818cdf097201ac2a3880729ca4d44764864d0cba197ca4094a9088e313c80485dd8bba3c02627c6fb100e3b24381845f1dd6177691c89b91ba653a477484e780f62b6a22fcf952581111e86f880729ca197432f94a90c9a3b2422380d72242117c044877b1e0606f477589b91376374c6f286bd2a5a2dc222dc08307f6008ca68849108b61c4c38a94bd1052337c03585470d221a6c9a8864d100e1ffc1b481750746402423394250ef64edc4dc8827299a255c4af8bf111b246b42098a4a88b7020c1fd90df00465344248845b19be12e438f854729ca4d44326865d0cbe3a2c27384fb105a0e9c3ff44fb900e3854a0794cf2a9613b49cc44e781ae44840449445273d116e04180230e32116c627845b01061c6427f83fb21be008ca68806509ce03540a5869b0d261fe432e865f1d1602248468a8689cf008c041871908b613fc1fd90df29a2019424888070bba139a25dd5272351116e041912101060fec86f80d701b2008ca68871909fe13ec032849102ea1fe44038ec90f523854a6185dd297e5394326865f103e084c4dc8dd31b1e46b435a90d087f7008c04184bb0e261c64380845b281a116c041802309761c0438c871307f6313e8048a87a45a365c62743fb88b6020c01184bb0e021c6438984bd00d60feca2b8d0300ca124440384e789ce3e54403835f06c238540f892250c46193491c9235281d116e041802309761c0438c8713097a019422d84910a5601b45438bd1100e3b2470a94c31cba516c408956726e6050c1eb86b512ae30c45f88ba51dea2084a2189d914ba28743288f3aa1a32bcc20994329cbb26ac4d28dd31b1e30c4a288ba523592f461d1900d014a29ba543c8371986201c70a942b150e2f44ab3445b8106008c25d87010e321c4ca20945700ca448424884bd088e01b418688070f52116c32690d12879116e68194ef0d25111e0368399201a448405294450675008e041870d0e1e1bd438386c308b612d401185c7088e39729b4cdd11ba9365e03d8ae115ba2abc5498acb03f61e0c1bc84131b2e2e92994c7830db9397631b87070c4a1c344038e5c888f)) (q (ReplayFast.packedGroup 6 0x1c3c25585dd08a64c0c78089b91376363c6f29443235a3bdc9918e31079e2c8c58f8e371625177637a870f182d16c622f8f810c9a122c010801f0922196c2d88be30e321c0432d8e150c9a17746199065298650ac4dc8c4b1b1e34a480645dd8bba29ca5f1d4571d92124425f8be30e0632125f1c06d0e3e07a40358be3288a11446274be3a46229ce89084fa8b63117c7c0801f0d86129c25585b08bbb0e7477c91a88b6302442ce870f0cb6193437a942b137226f46c788570bba3bb45398be30732403463a833b03e2038c1e39195080e16c25f1d1ad1dee0f3c71987f917c538ce34d81851dae10fa539d34500f643ca2eec65b105a114c609936288bf3e0404680910c9a1224010801f092212b4252845f0cde17ac2ee8e3314e620da719c7ff073e03f2539c08d249a03f22eec08d0e3e177410c92c10de240341ce877b1896207a2eece3309f73b242ee445f9f02024425284a90b3a12b42d7808d0c9a007c24886730cb6173453987f9105a117c381942b219e13ea22fc6730b5e19347e080d908be433e4dc89b71376374c6308de528b638c44e389f914fa4ac45b84fc18cb619346258ee106c23c02539ca730d353e063268f6d1ede3e048678cf90e32262a67ccfc1004233e44c58701043a4034a0650cf8cca199c00d4fc180421c3c37a821d094e33e4806938e9f033db432684890916008400f8491095a12947c08fc1291e3dbc38f914d1dc231d47a84fc19f02343c7c08f6f0e3e45341ce8ef906c13e3e7648001291a48e49ab8aff26f22c1a7c0c66729653dbe2bd87ac9edb197432f801a9ddb4c345904d73873e485269cd39716cd343e381908c99f31224010914d092250ac4dc89b71ba6318467c8ec91c2a4f1267cc4a71315321670a939a88bf50ac22f94a898973b244dc89b71ba631845e58c4b16e12f2e5e58ee915bd312e5b78adb27d62c72619d065287a4f34276929697973ba47d88ac4939f19ac1d1918503d20cea30fc59b000226e46e994e8894706fc403861f1016273c37d87150e261c1c32684911eda166ca6d8c850945273e37d87151056273a5c0ccbb00022c3457f8b0b160e2c24a398b00939f19343ff8c130746201c0008b0d16162acc9d08ae48c3f4f4c4038065037e202c37d865b1052197c38a87130e0e007c24889cf14e612fc035819d2242304c30f4a73803e17340a58a730339273e32d88290e0e19344e794570d35187e916861e939f20a433984910b5e173434d87df139e1bec2cd89b9136e318447487130df61c1c6c793b31ba6385438a8c4b0d6a1ae414c93b7198653846b494c70eba04e4542905c939f273c53947db8fb61f262f885f51535187e70a861f275e255c46187c90b461f6e594860b153d1f2691e8b428c3f2cbc59f860b1549091640f878b28a906fe9e98065037e187c12287c9048a1224a114245803e122c8c995370916188c405801f232609145e5808f267a1a4a122c48b100e202c311801f2326122425684ab048a1f6c361871d290509163119193048a1f6e04792dc848b278c2f3824510661a52122c72318660e6c1228d0e8c3f4f4c0df861f0fb61f2625287c88fb7122c40584891702188c3ed8bcba7ea1734a274b8b86060e6c2364b818916202c3118489003e1b0c38594eb0e3a1f6e1408c4717191c764f194068c3f4f4c00f848b037e464c22344a39dda533a223c7db0d2506fe40593d300ca124440384470c3e06fc76e84a5277e2e04333801b09461c1432693711f1e1c747e092c08e3b433ca7d946b06f6181455f44a3900e19349b88cf90e3a4dbc90a41bf8c3e201c326848b003e124432e865b0cbe006c5c584a526e206fc38284a3219e53eca35837b0c4106fe2488807219e385438e94c31a7206fc8ed4b8b8c3e196c24888070c9a450c867461f894e3b74256865b2a89128e10c846b9df20d9a223c807101619349e9849108d6187c5c586fd0e2e2f2c25193830b36111c1b489b9136e374c64f8c61138e4dea251c491100e11ac37e871717961294251802100ca19ac5c0866722f635cca01814b1e1135ce32694f69717187c76e494fa9022c9c3078b3c8c3f4f4c405880708d6193400f80650922197432d865f0036187c27f84a50dfa1c5c4a7844727524e0c2cd943306d226e44db8dd3193e3184a14494f8cbe196c32e864d105e0bec3f391ff01fe0d9ca7b461fa7a6202c403846b09120194248861f0cba197c00d865b0c9a253c39093832a1a0da490a461fa7a6202c403846b00ca197432f801b0cb6201c32684890922187c4a7c6ff2589187e390924d2a1911ae32680650d86129c25684ab0de61c2c235861f0b3626dc6308b8b16222d1c592894f16d52e2e2cd89b9193e3d7c5c587f706d229ba30fc61f16222df45bc8ac900024af49ee8d728c3f2e2c9ee80011f0111ae32d861f08d52e3e618859a8c3f498c32f801b0cb6007c17d8b8f0d12509407f91ff06ce450c30f4b8f905e498c32f801b05f6196c32694ef08ea19ac1b48b8f196a51643c58d02971f2c447b78b8f15913e3e8678605160e2afc7c78b1aa58b193432e801b0f46423ca80517b8c9a53bc8bd92c50dfa1c5c5e5839529ed4b168bd836929be1bfca798b1116fa2dcc56495030e920e5477492c515c553ce1b4946b072a53aaa77c82f0cba11cc17d801aa9bf1c84181846d06d2) (ReplayFast.packedGroup 6 0x30d42c4858108361064423505f8e4637dc1a2905f00f60004814941920c31834549505fa4724d5c3a194c313ba29845858ab3159a1a941c387f7215232d44cb899d186a31844b3816d1d2e37543c7853511e5313606c8c4c9fb32ab41c2819106562d1c06091569fa70f5418883ba9f830e1c7e94faf83f2417a7d2c657104d3e3e0c588c09e170f5c1ec83b50a623cea776c52b00dd252e490907a928f463c44dd4f90646265c4ce8995193e3184474896718622e9c8d68eed128e2a045208b3116ea2bd418b837b0826451c5d2834d210e228c0f9889b03a2252c11a881292972dd44ca8c3115ea2e945208a81062e3bb41bd8ba7228e228c4628793132e23a46308413210e267463883cf05e23c2c5534947928e38343c586a51aca45dc50e8a5d15d230dc40f878f098a105c43a894b0c1e19627c0c6bf00453bb65618ac529da2ac2313cdf7068a3bb452c8acd15be2b749328aaf000219cc7ec899d132a259c61886269ddb3bb480387f69ddb37dc1a28997133a265464f8c61197223a44b38c311f0200046c48a6b0ce614f47768f8f14aa2b143c586279bc2189a7c7c3d50622001c7d2838722ee20844118c89182a0f4c5428a451f5d3e064ce896715fe2c2c5598b0d070e1e2c6b28cb5186e13043268f518bce2c0a6fbcf21132e26744ca8c9f18c2259c61891ad1bee2b7c56e8acb1c1a2aba6fbcdf71ddb2b0c7768b749bef251c3c58df7174a001c5584eed800e37da4add22d16f22df45648ae315f62c441b68e0d03f6104c4ad4e3387aa34626e8c823103e4a5c3c193f69b8f530c4104a738c9a2dfc5be8d75137226ec6c78de514e535ce6f28e369a631a943be8dd51b8e44244d589ad134a16942d38d8f1bca30c469691e91042106c5e04d29964e18a45964d0f85f60b72667cf2529a2503ca588ade9957333c4104c4da54a17425e8d2a512f2253a539cb79166e2dfc5be8ed31c6e2d5432d8b6a93c7318474b44658d221194349472f802e1cba4bcc63928dd23de31b85c88e3b21ac46282f08c973c947af8995193e30c4228462791ee45da2eec2c100dd117e8bb945888a32524410926508a245dc5408a4113fa41ba228ca85148a2804837443782be52ba0b0c37b26c104ae5bc8d6516f90296248812b0a9a058401180a50dea1c0437d870314e6438c25c85c70c6e179c0108807101610dc7c783a3142510de40588070c4e3e3a052c1610256202c05284890bce551431b8bd081072d042f98b4e80470584041812b0a9a008c25f845127a21c644f184911016201c312843712f226dca15871d2012448462644379d923854a618979136e2084a6794d329b652ec21b8d5e88a3008c041812b0a9a058425f93d12a89019659283df15c5008e655870f0256153404189e31016008c25384890042007c361816100ca12442f388070bba192c22f90091a1e19ac2284d0f8e1e31322eec63b06ae177222fc6251a1e01bc325845f08a20f1c806839903e20cfc06092ad2986552ca6d92af1ba24f9222fc3f9189a117c1b3835f0ff203fc0478171251d117e22f821c9a1f4abca6189ab134a363c6188eed1bc246b267ccb0d16162bf46988ae49957020c405802302c2551424485e687a30f440374c8595762d3c5a88aed03f64f92619cb1126fe2c925c0cb3d0b122c9a4c8cab903f62baa30fcadf1a3a2c8222dd3e50dba131c5994083825618dc0b0854d0922020c5c090e30bce201c40580a5094a4232041c083025618dc2e381610a9a189424887070e261c54a5e90e30042179c403880b190a187c509839908b5187e619861f103a2642642cdf127c1313e56193f71e0d30ce98d8cbf2939020e09581610a9a020c5c090e30bcd2f8e3a48b1c810704ac31b880b01062f462528b8c970312b49e94a738dea1c0425f49e38e0e1c4c25f49cf958e2ddc57c81fb27192166597929d16c516365638b71161e2b8455581c9070a16322d8c4730ff211b227fcaff156e2cc45748e2b162511ae16a82d10de1117e16894be88a72cc43048b40837f2b8c58883d52829058630c812b80ca4f4c00f8021091612240df880708a6188c405845f02c211ac27f85b10e321c049e887a9281a1c74095808d19f116c6248944f011e023414087ad188e16c438191db14e61c76a1c93748b631c7c7c78c75229913fe244848b003e1b0c25385dd0e3a0a04623898a89f72c1c8e88b0088d7202c31191930d26179c27f85470b3a515c04780910d861bd4387871d043a11ac626416188be122c010880b003e464c2448491095a12942f384a90946343c27d412b82564fd44f1806902c113ee38f946d011e023414087ad229a0d8463a839d20c1128e151869288bf122c010880b0c46007c24484910e0e1c4c38a86fb08be513c25f9457011a0484140806d043a311c0f48367094613eca228451195513ee38387130e2a1bec4158b80894720a4a8f445f8df61c54383848b0042202c311801f2326122424885e70952111c22f946d011a0a0410e836708b5117e38a8707139e4fea229c80b094619349e98807037e008400f806509223e0422f85b108a613ec38c870110b250346618837073a2f4403480dd1425216642c943a89f7124425f84fb0e0635cc539d3c710b3532ca1544fb80da01ac38f81e909f651142288f5089f73b24918885909f5114e36184a70dea)))) (q (q (q (ReplayFast.packedGroup 6 0x1a945888a4d1412556457d8ba51c9626e44db85810b0a363c436812b27ca39fc39987310982130c0f8825f0a1e14542f681bb091e249c02080a7001d045e40580831622201c7c086b10f661c2c3848ac905a610dc310839510be045c78992a525ba01bc71e81dd23522614912851b1e7e188c2f28ef8822f3e04403808310162c4438587090d621ecc1698437159218841ca8b3716f22df43c586a5151a29345048b470c4e2dac314845b137226dc4de8d8f18c236a43c7812b27ca20546a39055098613140f883c707ae1d3c4318363067a2ecc693884101c603045cc8f9b063e045c434445b8f161a9440f88210ca2100c22d896318c221b478588148c4f020c7c0880710162c4438587090d621ecc1698437159218841ca885f166e20bc44d94a112f20e5432d91cb0d2e46a40cd80f900de261428d91928c432cdc5bc880716fa1e2c352880b16222a345268a09164a0f3c2038de1137226dc4de88af1b1e318442b878f02561314556804707160a4421f818703162e645d9874f102510de5648b7916fa1e2c571800107aa0c4400388211372234c7ec42d3928e256a041c0830e223e040638241a8a61722063d00b181a2a72041cf81101610dc403905f048231e41ca885f08be09044058437100e417c63c83950e4613ac06387f70c4e24ac326942b136e188463082d31baa020c5a0865b29c518869d38b430cb65322169c437100e202c82f8c7904821c8c27580c70fee189c1ca874312561934a0492bd03e208ac1af8621084e0b4a495c7f7100e202c63c892b072233e44a98a2e9257188455c85e70bd218344954cf98fee202c4038391152e485c4a9c5e70bd224ae26880f92396254a313cac707222aaa063c395298626744ca89671862371ca15840302da31241af80e303e2465420a8627018e2dd43a1892a818f26746f290b9082a05b44b3899718c2267c5d786d90dba29145008b430fda1fbc35386a91f9640bc4958759018d189e5bb8d2d16f510de403880b1f02090438587090c4e10da44dc82f072a165c3ef85930cd64bfc23746278d621ecc44d839510be189a5e8d2ff06c1253e1c88aa88c4f2f442e4894f0c4e196ca53485f80da45aa313c82f17a21a54348819b0b2e01ba22dc35f03e219344038d2d0dba116c26085e716a110de40588070c4d090640588071f02090421b885f0e22078c366873f2082530c67c89bb1bca26dc6308eaf219e3c8c58f8a6513c22c84589902f1d2e38dc30483d926a9410696694452a9d3c8e67c89b9193e4a648a64eaf961e4924591485f9016201ca61885f1e462bf455a8b1f16421d0c3528eaf0fee40561c88a989d5f530c4cb89951d5e21b46188733076a371a791c80b100e3c8ca61885f132e26744ca8c6110da259c61890d71b8e37848928ab290bf2c3c591950f158d10de1208f810e161c2442f86cd0ede0434626843690bf079421b845fa54a172221bc80710be51e440588071e463d441288997132a267c6308c3110ae4104644845f15862dd41e791f124160e343a88437087d3d46585878b1619217e42f8f51162a18245894f519bc226e464f8f238fee288e1c6838f1521217e405880716162c3457e8ab315fe0e343fb8cb5133a19344b38d65186e13047a842419016201c7c092ef0e161c44a618a23211a090439f885f1e4649245678b1f16422c4c53589ab135a363c6f290151ac93c8e591937f186b18942e4485fa9863c8c42f860915a22c4c86a8c3511bd217ea618ad316862c9c58a8a2d14da27a41c185fd10bd3c8e5918ae126fa29aa120c7110e163e04366920503c209041af84031b8e26dc4dd8c611bca2f442e4894f28b2402c3398f22a5df202c403905f0e12189a96ec0d70ba13d965bd8b671eca1ee2110c22115994b165878ba515f133e672a8cf8a56325c44dd52ad8c6618c4693529d966e2df45bc8b7f0f062c445468a4d263a507c4d589a50ce6363c618812b1da650ac41090c5098a105c423514996aa13ac5bf8b7d0e862de43528783151a2934504942b104243146b1917f270a195c8148875168e24b42d1926312c625fc6d4812b0f7243d48a4831f0c624422931cc6110da3c2c74b5231879e4bba70cc1e31c321b3290bd0290106526c3c187f7242e4e9c4dc89bb0e86363c6f287bb045634b290bd0290106371ca159231082e10543399029274e1d0c8bd923d0bb2175c9a183b9242d48f65388a31108d48c65a993930be640a45a2492b932e3184817899d1bca42e44ca8c31102620443dc91e907b214d433b9149125224ac43589bf17654496585878314c2465458681f90d4a1d0c6b28dd50e623f2c8bd84830a5e44928c7c6c10ed2467a8c2c78315e9455e35386d698f3530c63c915729f145ee8f485631302363c6b25157a986265c4ce899518c221b46f28c312856371c5d28af7143a276452e8af915ea52ac3528e9723d23c2a63ccb0b15662c3463c8ae4a29b2ba430a8a94a19f2bfc30a8a96a11b530c4ee8a2114c22bfc5878b0d159a17f442f906587122a5a42fc7430fee32d48548c350b1216142c0816d10be0afc4234a23a0ca4234a618997132a31846189553174a288c57b508d8fee433c3078609211a172431b8ad906e22bc2867cad106e22ba2846cad306e22baa832d4c31442298457f8b0f161a2b3457285fd0e860dc43fb90a9196a) (ReplayFast.packedGroup 6 0x26dc8bc8d2c805f1d2434e8e0d12c6256463085651ad2071c50784970c6600ba4adc08316e62df43a48b790f16254e924880b1621253e4d5906f076f103c1db44cb8f2a132c36b4947872a0d7a495c42b08521cba489d085172a44aa487c61314a1242604c809b088523e662c8f3b10451d2e3b280a50e9523ce1ca84d509a24bfc51f821291e319443298b99176618bc1f1881490d307e43cb8a0c909b14f435a474d8ece0b023a5c7650a3a18e42a945df933e215c4cb8c6107c6478440a45cb98c225643ae91372439170e01e803b0db5002e403800a86430b948f7403387ce4822005c0831c2a002c5b780330642265c4ac849d155223dc3098b668a6318b43ae8810893b12446d28022888f0a846fe43b7a41627fa190cac5129e1fda0fac6370642111a019c0331685071e24e875d0d6900ce3068aa8801700cc041872100162b0c5b681f5038e265c1db41c793fa2904540832312b231848ec8d69141e350c0e38539028614c44dc8c9f076d14c642588f11a4e207c411879111463cec20883e883eb2db470a83b703ea265a1dbc7f707222a9a0fac7490c9a27f45208a8112b2318443691d91ad2283c6a182970382189429c814310ce017469388bf124e016c5ed87370f26228c1348653079e2d94a028b1e80b715848a0400b8066020c390878b0016016c4e88a5503ea0b4e40f89b91b1e3594114c81f136e21b463089b91ba649048ec8d691a862f6c29c82970286157c7b1914083eb193452a89d103ea1fdc1b4811712c6359426085d90bce2aea0fac997133a26544ac8c6112ce30c48ec8d69141e350c6b28a8b22ee0a5c29c81431ab1016e70a84eb00b60dec1b4822905a607d452e42298f16207c95e89b904520ece6e991d885a70dec1c6878b1c2a13ac1db8963136e35948bb82d312ae25744b583b2876f25646308ce71ad242145078d430a7219d42de814320b90ece2b185d907660afc5e985310906133428a892112250ece2b1803d02da01fc43788f9122a10742ef84cd1132120c1dc873885a734b411491d883eb170c08bc95918c2271a02dc7f7132a30c48bb899d12ce35944cb895919ce31843c5934703ea07ec0fc8cb50646016c21a85cb02da158c43681fb03f200ec03f886f11f2245420e85df076e241a02dc3b302da158c4368c6100763f2c43788b9122a177c48382d3022e016c134874a8bbf158c2ef8485890a13322e5ca5d072a271a1dbc31f07723e142418bd2876729946f0880b14c10b4e1d98d42822f248445c81168017020c560878b00663854390800b05a61fdc65a899d0c9a259c1db93750b3218dc3498321a6a61722005c4eb00160b4e1c88aa480172cfc51e8a7d13f21e2c70a87f7196a26744ca8967186235943c78da922ee158c0b6886f122a002c87a85ca80172cfc00585f3099905be1ee843e828b05bc0a2819c822f0c8400585150e621ce43a682bc8067045c21a80830e4200cc1698b6f15be2b141c387f7132e32e450d880b16191b4e417847b8c6e462a1dbccb50c421b5a169ce15076e11ec1a285af1c2a13ac3c582d30e921b4c4b189b70c96359440f85d9157635bc56a46d392b2318443693af23b2339c5078d4317b614e414b8143093e2424487891f00ba01d48a0464b8f16258c4db8d65103e18862608e7885a71e2c53e8a3d15822b6c1c387f7196a26744ca8967186235943c791770ac605b40038c44806738541698a85148a2dbc5ba8adf158a2d0c1c38d6f03921fdc39f899d18e2259c019860516ce499c2ea864b0ef61882325c82f0b32196c16089790d2118863fb8995186226744b38cb50dae20842b1816d0b97181442342d39c2a0b4c1dbcac315ba4eac5b642d388f60d1470a878b1016170c4ac8c6110da0b4c1db93508b87258c4cb89b71a5a1fdc8bb81f106d237ba169c78b1c2a2564630886d05a60ede3a493af23b2283c6a1873329ba52641db85b7215d0b4e56d82d3161220bc2cc865b221e1a42169c78b13f22b0456d8b6326e61b4c1c3899d132a32d44b38c310ca61e3c169917688f7202c6fb444f8392476208bc0831ebe265c65c8c6112b23c9470a847b022e2dbc5908adf158a187c9d783df0392189424883310182172a08bc083022e3d7c4ce8967132e31843258403089e34b40f8951488f7020c7af89951862265c65c8c6112b23c9423d844f0f16170c6f08d3b163a2ad47b98ace8b87020c7af899718c23c944ac8cb908f6192c40594cf2932476223dce1516de2c8456f8ac51686187c9d783df0392170c198444f95ba2c7c6998b6c85a7204440a8a0f0e9e29f44798ada822f3d7c4ca8c31133a259c4cb886d18c225643258e15279a333c77b940f27ee4ebc54591d9103a1d246968d65141e350c23d8539052e068c5ed87330ac6213413440839016201c7c0808316f22df4588878b022e2dfc16987111592113c03d8ae308b62c941ca885f1136117c5be8b790f162dfc22d8b250e862d1c6a388690c422daa44dc78b135626946c78c3119ae4f92434cb7d16fe1d0c5bc878b0d4a2d548a485a30c4f26dc95a89e28c430e5432d8cb30bce472c07c84d10089116e6f082eb086f445c4dd42d38106201c5be811716fe1d0c4058f810e464a7453981e30d9a0b4c1cb954f11f64104966885f07ee01642a28623244a4fd421391da85a72cdc5bc8b7d0f16)) (q (ReplayFast.packedGroup 6 0x1c1c52587150e2631b470385e7198613043ff83691bde3854128845126aa4cf2228cb6f163a2b6ca678d651b1e4582128c9571ba630c45f8845104a21b5a703ce0716662c4c57f923b165d381e6f78e151c0e2d349d293b3299e168c26389631c92241a703cdef28e21d247038b1716064d149244e07893635a44ab8bf1276137be58a8b0116862cfc99b901a98db002c3838e150e2a1c4c63685e7098237bc1fd8e07267b2ccc5898aff24774cf480dc7492491381e1fd8e151c42126c7034e21961a2b1457b91931641381e3a4923a9bdf2c545808aeb23262ae2636d01b18d9292e00587150e0e1c4c9a98a4b16162b0c5b68b7516822cc43a491210936304c56e8e0715e9292e0058c13268e002c38393530e2a1c4c63691210bce32cc3ff84c101c60da49168e21229a292c9aa8ab716662ba46f78ad09c4338545798b0915824e942098e20a6ab126c9da4a4b92ae257c5f88ba711b246b47a38a4aa29b2c045a18aeb167e2ae45698749229931b65948b5116722d349a2849b190a31b46b45351803e03f29a3c00b26a61c4c9a89346a6a718dc2e691210b92422c9d1535180161c5438387132036304c005534796824d0e2f88b30a03738549a1901b238e306c4b1896712b2533433885a309364d1c44c46718ce22c029a1ce1520364d0c8e3cab716662c9c57f8ae90b46471c706534795e60c5c584501ba66e4cf47a8878b0b46131c562901b15ed4d163c58b50a687301c60d533d8f162cca99bc78b16854c8e6c98d8f183613fa8cacb15164e2bac8ca8ab8a6430a9c156847280230044a85530d86da2b8a80dc31720363512977c0e906f20d4296ecd8f0db948ae314922aa59b0c5c1e791f1080a4c827e3cfc716a94ad60f286cca53b35f4567526796162c3c586877d249f2c3c5598d7d15f93f9658a8fe5159d49362ba8526a42f2ddc5918af91c562b1a904cb7516422bdc7158ac491f7078c47d4bf797ee0462902c6071529213629c884c9cdf38c473751ef8af215d4247808a9c330e8470c4ef18d4a3bc28f0cb8323b7204440a92270ea60f3c5914343874207541a15137a79e44dc57c51c9961e47c459151bb98c231ca8a4d14916f1465626391939c562f0c6a251799682538c0fa516b9602264478c8aeaa29b0c5c1ea91c8a29338ac57d5137862e241a892c3871435445ea63956726e634e43a491f1162a4a1c58d510f95822c747158af2a1af066c34b50cf9a76204a846cbf5298931360348c4ca0cb2e9c1a9505f96962c0c83c8b169ebf2c6c6398b0682bb05740c94905920a45da503c6130c1a2cf23abd06515990c9615682a904a5020e6308813064a281a005c75701063d7c0058a4f127d41464038ec89ebf002c3ab80831ebe24fa7c2d50b00dd3c8e7918b688eaf3e14041800b0e3624fc9dc8757203f2cfc7ecc60d15493e16041800b1f0a1c6c49f8fd920172d3c3008aa69fb31d5c7e5cb410c1a2a9a7e1c80b16153e160058083127e1c6c7c284ed0eae39e43008aaa9f47201ca2d47578eae23da7c2c00b1d5e13b4041893f0c1a2aaa7b9c80729853d8e1b88d369ebf3d7c98f8b649ebf13b45b484ed1e47184c5554f0b8296053419e4ef9952e31cc54c4eaf89da2d1273cc4ed16a538de05780d09c2310949264dfd87ea542a6fccf9b266e20e26fbc1811f8537be187869d03920db47068d0312c5369618888c29adf0bec3cf924e9313006c4c44d3387da10842394d0392b232e47d1890699f3007406e4ccf8742077c1294015873636d451f801498f32c1c1888ad884532ca43278b2c804729e4423400b8106008c403800b04522dca005c8070046020c005871718f2333c5b693a5165e2dbc40f89b91b1e3594260860f29ce2d8a667c00b0e2e333c5988615154d333e00587170046201c5ed8615199e26e46e98d8f12b635a4277c4ef1ac9333e40f878b155131e663c93a51bf24eca63ccd0317b617f41694c0d827e368a169cb5113da29c41694bdb93ca29a459982d38f160b4a5e9cacd20962b3a4ffc1c32a85252e4e391ba8e9718cc82841bf86060e84417866b08dd04ae2cb874a8047020c0058717004629345468b7916e62cdc34e880716fa1d243c589ff15c6202c58881bf14d6126424989ab135a26946c78971186204ac39888210ac6252c28a4a738f562e5448b49ff96f21e2c3a4880b1622492459283a1022e258c4db8d2d10422e940f8840306be2bea4a9c30f1fe1008e041800b0e2e008c3bbcb2f0c2a2a92011c953100e020c4ff92a50b92008c2a7877693ff020c70a864d00161c5c03689ff0046438c24e8cdf0e7e1f544ae89ad1022189440594e5284527fe38b824093c70fc4a8549d195be0f5458649c78ebe407a4c2c3891551256e59986151551254e0058717018d1c8648b8d26849320bc60541f5961631cc58f41c795fe31cc589400b84921f4c005808316e62de4390880b1622201c114864d038e11ec9c2800127a207d2369c36d03f63842124c0a50016020c5b98b790e42201c114864d038e09244058b1103ea1b4c00041f58c9a2df40fa93850b9218945078c610c9509265be874916f21e2c4a98b2484532de45be878b151a2824114881f1b2204aa0e3cb4701062dcc5be874915922de44ad8b2510162c440e38ae30492347a0e3ca09149a2a345bc8b7d005e2bec1ca811712c6) (ReplayFast.packedGroup 6 0x391a6b9c4ed168a2cd4a6192469a13002c5d5871904a2201c6b94cd79a12002c5d58719002209444038e151d92402472e90cf135626946e98c3119ae13b435a8b4509362cd26b9ce5d1d92530c6b98b6f16e22cbc8668b4c9ae739e42768eaf166a4e2c9234d0984a2002c5d58719100e217e42f80df09da4dca636cb2f0be22d325d5c2510022285e9ab8e5d09da139a42fcec91022382c4d68b71165e2d8c6b98b6e88b31e0c5b843fb905a11ba017cd8f26463212008c02f00223e042e48a17001600443878251005e3e0447b88070e1a189495281e510be1b341b483a30e7e1164a6185e90bce432407184c1175634246d8896124cd004600583fb074a00bc12888070ee2029447b85c90ffe18f49528011106d0fee017800b04a21c7c50b88070ee2029447b85c90b9e035c1fd83a30c7a0fec33592a51c2a186c19d81bd03b248d424784c109a231b4a6186d712c6259c4ac89bb190e52e21fdc3fb298613b48644c6da726273a50bc02f0016285c7c0845f8732217c22f4a17801600bc1288399100e1dc405288f718da4b442e485cf1986285c31e8837280246a473780ff11e6179a737c08d084e34c610e900c98db201c3b880a511ee1c7c2e48cc30c7a4a9441b81df2839262e80d8b0089f70064a2f402f9316201c005802f0e1e1c341288fd1298613ec89085e7098243245d587431b62259c6c789bb130239549334bab9cde2c3227dd4c3219213ec4f28a69164e2bfc5998d2915d21d0c18b8d3089f7530c8648c6d09f61d0ca6190d123a22bc45d59442a1a32bac5c08e4aa1932dec5638af9285e4b127e8c00b131600bc387870d04a20e6498191cb03ca46a407c8fd107324484a3b92df25ca0cf27e8c251100e002c01783990e1a3f448648b331a52226c6ea50c984a2002c017870d0e1e201c1cc898b1fa2472c8d480f918da1d0c44d881310220f1c312833d01ba051c311884f0bcd31b66368b429fa32d1459a860316d1262e403800b005e1c3c38682511fa2262c8648b2916661a948e350c9a7ae530c8648673247643445a88c851b2248f2868d0cd21a148ee3a18b5121a317fc55450c9961e2dec35290c89fa3530c868923b13ca28a45348b2715fe2ca459985a30d4a1d0c313882122fe100c931900d12c63f4291dc98b21a2530c91d8673267a2c0c4f68a3116722aec5a886a5247a26e44db89bb0c4e363c4368de50b4e16946b28da91de2425c42084c51246145291ec81f104243148bd841724794cf699e85f116014cf686685f1168543363528ed312c6259c630886d13763a5c8668732a4771d0ca388b42a1a32d4c5a285f1166926ce5ff8c7503e2100c1278bae805f26cc00582511cba00bc5b88b3f0f06434438c8b2f100e3b245b7924923a22c748908b62a1a3094438f88070bd23b2486885e7249203ec4798b1ca37b549c509402f84a2002c72e802f0e32201c7648e0b224213b45918b7b22c31e2c9244e0b89da3abc59a8e0b16d100be128880722c213b45bd8a0514922a245a28ac7005e2be28b0c251100e458400549b39366094400588071d9239748de8b3f169a4e949248b1d105a48ec38c92878be22cba91dccc321a146f64038251001646f438c84ed1d5e2cd424d9398a37b094472e88071c2a26cc00591bd224242c28dec00b04a2458289bcb350bfe2aaa0d4c1a9102142c627690b0a1932b1c57c9137219142c65638af9226e2c8c46e8e2aa0372d1455c8aeb21622c524d9c251100e26ca72ece5d161d26ce80d89b2a2c30e648b049b396e22dbc5b1937313662d328b0c4ed1c422dea80dce791d5e13b42f78b6884a3201c1284e499b2a0d4a6c6c3851b19381e4ab8bee949717c42ff8a9c944f06d402147d58be22bfa109d2ff0425094600587150e0e094441588290faa2c2c5618b6d16ca2dd458f874923e226c442b91bc8fab09443e980a5001620a441587070e2a292c2e486250faa531c4d28c31116a1e2ca4e47d58bce1304a6389ab1362363c42b8d651855094600587070e2a09443ea8b0b15862db45b28b750e921ffc1b48e0715ba0f545134e0786d20e8c58f9289154d27be08b89628fab002c38987070e2a09443ea8e071c2a27bc8b08e4916ce17dc5a84e4980161c4c12887070e2a1f547038e1513de45843a4878b1c92406ca4e92491372513458b516184522f6a80dc78b00161c1c38a82510faa381c70a89ef1c921e2c00083a3022e38844b18ddf190939265818c1b12ce26ecaae4e21822e258c4db8d2d22ee07c4201900c93df179c26089ef161a00046618df11c4127be3a4878b1aca37fc4b1849118c227bc2e44e079612434466180008fab094400587070e261f545b68b6516ea2d04598874909364a1c5ca8ee88fab09443ea8a4b80161c1c3898def1316445c4d28c3119ae292c59990d522ed335e5b794cf22ed1f56005870704a21c5438987d519ae2cbc3018b6299af002c383871504a21c4c3ea843519ae2adc4f28a2914d22ccc5968aff0e92351c017800113562ba47b38dd314de06f48ec4cd780161c1c38a82510e26262c3ea8a4b949631b63018b6694971d243c58e91248d1f565808b43167e2ae499b80010746045c4b189b71c1a34b466b8aea84a3094431b86910b921f5405242519496002c383871304a22c2c5b6845196ea2d045988b1f09360f3c6af42518016))) (q (q (ReplayFast.packedGroup 6 0x101c9bd5383a5be0dd454953798bea2a62981d22d26062c04566920195ca480454b53039a764dbc9bc89d914ba2874565930315294de620285a326f2352c46e8cb9215e439c56f5379952627345088a5115523abe757906ea6df27a45368a2d15a62baca928a9d01d242c29b1d0af136d4c8e0798986a4cf364c46686a5241141460ee8be09ee70e6494d4eaf8d4a23326cdcd3b13ea28e453c8b1b26062b626b9cb3d16722c545698a9d080e2a1e84e8f5b19a11146a928aeb162a2a741ba8b3d16722c545758a9d20f2236c6a540dd81ba004462f9323281611445b68b1d08b241449244451950e179c26093230022366c403880108a23b249b78d729b374c8c7b98a870bce17a407184c126460044757937909da2c8c57c952f1b362aaa858c31706d6499a6cdca89149228149bd837515c23d1c64588e1158e259c6cd4a8781ba42c44168011183e0374858882d2646004440283a3074e2a1a858d36321622d342d18b6d16122c741e7932316e229f44fc801108b2533c410924926fe26e44db87590eb618cc474884b10ce224445f938326f22bca9c1cd93062e395c46683bb0162272c0ff8354a1634c8c858940aa6fb0e643fe50b1a64642c47b9cb77163e1d4c1e78813134a30c47b98de0a6f70f3c188916a9a970c5c1ba8d4aa1634c8c00890b126f34dbc400537189da4f3a9b7c39f0732285a858d3231cf21a749b1932300224dbc61d90b0a6df168c91688cd1356433c3a98b2315562be49008ae0a6c74c8c9c0536182e206729aac5f5154d4d4e58193478bea2a5a99ecd9320dd4c8e06e9233905248ca5e0cd8d1575132e34e88dd11c2364c4838967137216a42d584cb19b2393c5e05303880e45aa96fc36b06de2a62915c8290ff92536843894d0779471e58a9525238e2baa4efcb0b1682277c5b24e5d862e2b9c83c8a9481bb0374601922b25ca48ac30b8e5d1f6a285c1cf8fd109da3d827dac36907320e9496f8fb4a4570e8c1d3940ca1a30c449154bf79d5e2cfa06ec0dd18064b945fb89f5147229e459e8b071636101c1e790d115b231e48b58aa2a1a30e641d2880721a14b961b480e121192fde60180dd25ca37bc3148bf6a5cb0da41cc83a5253a4b7c5848afd15ca2acc04a88071ea14b7e31492c518e626ac4d88d9310ae41d454a8e2b15214b163038a98a53b3ed45805267a0de48f66c98d48a2d70e0406689af935e41ba864c317120e23747fa49df963e2b7418889df154d3cae1b58ff09a473cac4db4c038022200206ec0dd18060da41d3839d21922d8c5838ad9157e2bc49488a1b0826348a601c011180503760088c04817702ec0a380dc9bdf201c6f74bf7a2d64fbc8b5836900020e7c7b0869d17ed45ae8b58b00a4772c4c3058a98a46700443fd508d96162d9458f954b154e07d403390789f8b201c5864bf79dee48b498d8d3b135626944d888d3119a30c447388570b4e45dc899882107760ef4911908d0f2e06c47e28bf6a2d72a7458a8ad32636019c84e4fb5aa4a2ae454e8b1522d6236c7da51c786ea41e2879c5ef160543465b18abf16362d9c9198af0a193432400093eea193000458050bfa53a2aba80dd3d516893f6e07c91a89fa32d1494b93d49ec32c745848adb167e2d8c55284071e6d335e7ad909c97570004585445f8e82018a008c00b175600445858cd71f021c3c47b845f00aa2b7222fccd7001600445d58f8111ee2d947b0825116162ddc4038b7529861d0c725845f15e9335e128801117562ddc585800b16da1d4c7e88b6519ae2b7403d8a6b0e3226b45988de50b123dcc3dc42a38546539266bc01104a22ddc5b687530016335c38c83a5100e2cc45ba94c30b12045c85f4cd780222db41288b770ea6002c5d58b0b0e3e2b0c4038b7529861dc491880a5163e17242e783a30096189431e80d7022e06a44db857f1ac62e942828b4f15ea1344a008e1e975700445a08b0b04a2002c5d58add100e2dd466b8b7707aa3a5c4d58dd3218201ec38c8b3099af335c5b64bab84a200445858b770016201c5ba94c30e862eac80d870f1fb5406e0058011161609445bb880716ea530c3a18b41150229044fe8b6d1c2a406c38c83a51662045c24d897f136e357c8ea90970f72050c1eb85811e76208280dc00b00222c2c1288b77100e2dd4a618bab0e863f6e561923122422c7a5d5c74316822d940708d47035226ac4d28f610b12374c6188b6d166247645d28719037a4c0c57a47d596ca17bc5a746d386da0e1454a401197563e0400887d50da6406c2f446d380221f540058bab0e1e094486485e7100e13042f480e326ae530c7ed923900f636c455986d315c93f6e5668aaf15962b7ca178fdaa19300440058bab0e1e1c3412890c9100e4024866d0f326ae530c91c807b0e862abc9188acea193201c60b47d580162eac3868f8100221f5447b8807271d36be9168d9715991f56128801100162eac386870f283252346d787d519af1c3c03d4bab9756335c2f4801104a2201c3b880a52037173c05c931699af002c5d5801104a2335c38c940d1fa323dc744c0a51c8f201c3b84e0b814a1722684cbc31505335e5d5801104a2397440387711c2a3b2405288f71d1251049ff8a6b1356363c2768b53166a530c61b4bab99ae002c5d5871904a234242f3880709823b246b9ce151cba35cc57984590826) (ReplayFast.packedGroup 6 0xc4458a8a6d13d20f248398407246e412c29e89b718c223a44a65355969e4d545a04d739ae62c02716c7e91c5a1f8a9b7cd1f158d4cfe00b801b267d348e691822692e7005c00d801912e54d8e1c08a94a67f00644c7454b8a96167a809c0dd16f2404c99f534788ce1faa99fc80701ba2d1c588831116aa168c46689b9118626945bc8a4d151a28245be83d5102600cc8bb917f0ea21d3c79d489992e2226298ec9b71bc14c6669388631072227c064832b065e0dfc0e75301900e4c72809c6a52025020e0158082a2d70f7c8b548618f262182313c7430c4d499e37a9266a33740bc8cd445b8efe116a7edc01d1fb54b96333948aa5c319cc02a4d8589be3612632c3f318c94a561c09318978f448c5e34fcfa1723f3a818c09d2061128e31b84a2a4cf1c349c751538136454a72dd1231cb5118e1ca8462a38719548e14213872a084a011ca3900451c7604d871c9d17006c745523d82a64b828d3c1fb2529001619180049adf1a2c6b7478f8d4a1e3a81dc311207535261878d48999f0bf4667515f862254628a1c39b267d45062a887749d5b0864756452d886a4e0a02dc52d00b52e4e1918b92a19b1fd48a150af8a5a4502826c5c7234d27de24589f680b30ac402c501b8132026c2224fad8c9e39f275ac0ab2a85392686a8b2d16262b4479b8a9a929325245874e4596ca2ddc5ba87d51661366e59c8b15153a352c5754c0396362c843ea8b1292932c8c203901a8fab1d0482640dd80221f5406e85e718be13043fd88010bd220a41b480e312920e641d288072986391472a89b91b263d1c57c930115e9252600880dd10021fec4148c5f12920e7c40390cc92931f5406e85e901c600443fd88291002317c4038369245a252457e8acd161e2b9458687431c112526a6189491caa3eb492489b9247a52aa06ec7d50022300c1b480dd073a0e8c1d38bab0ff617a42f3882b01c61304929935700021e0c5728ab303f63ad206ec01101ba1f5460188070bd2038c6cd83a507320da472492e51805392694e90af15fa2c345728ab3081a07ec7249176a15f25248578b6724ce36548af50af8c524cdc85749499dee2b9c4a493459b2a3d1a99bcc7300ce41d294ed29d1679366e4038c030faa4b942f480e31b360e7c858d25300aa2c0499b8b069b3748b48589337160e366c55153378c52181c8578a96a1632c044f48a6d145a2c545698aeb0ce242c2231c1e32a9e118c12e526796ca4d8c919caf11c562afa857ca9915521e2c9bf4c53905a314a757cb39153a17fc59347d580223abc3ea8d4d8746200269ec1e32a9d16ae2d58d4c97d307748d047d59d5e00443ea839d10012ede4038e768fab3abc06e87d5245a2edc5f48b4f16722c0c5a98aed15aa2a7c1ea80cd06de0cac4678c3109412fa65db8a8317d24d1a541cb4115a62bac5a28671153a1e0c69e8a829c67104c7934be9905a48b47688d96976f20b49168807176e2ce45818aed15aa2a7c20983d5019a0dbc19588cf174e3b445f44bb7a60648b42d48e3315ba2bd455383d508262eda719c5a9245a38cc7a2c5f5152538ce2d1882d07aa38cc54a8af70d4a1fcc46c81911da22ac2719c3d50b4600444168413176e2aa485788dd100a39cc1b48f0715212ede066836f176d16a69168b4113d229b45168ad315d619c45a19337153a0f54541836f11ba364c65c88e9215e26e46c18bf51fa616a441381a504ca195432b8b9a8fab1f54403922d1c663d145854e33a46638cc5a75233a4662d042f78b64a46748cc59e8ad3168a2d0c99b8d6107aa32fc74b52338b46530c91989b718c242bc69c9492a46735848cacba515e11f5640391950faa2d028cad22d232a3d165838b0327b22c343278f449c6754cc5768ad5268a38ca8cac0dd1d5e432e000882b1da13abe0088eaf06924dac91990cb16162c0458193d915ca201c8ca4dd983f60dcc6ec8d98a32b2bf42068b0f0f0620844db8c61241621b44dc8d8f144229844ee92af161a18c43a18e97215e1a9439983e106360c644338d27117e20e415e84c91945432e9b5923321962c7c58a8b1715ce26342d18317174a26dc85784cea197004406e936b1d5e48cc40393992742313c9e793c90f064922627d3a12986378492489b90e7e52ac18b909324cd00be0178b17153217fc589402fa6fa4d8c76b90cb1b2654ec8ca85a3005e2bd418b8c4ea6c7078c1d291a0805f3b5c8658d9324ce48243f7878b005d432e20383cf120226ac4dc843d23e2208416f873f219546565a08e2723293abe9cb8eaf26072a5c2fa8b009d5f0044757939b26062b3c967807aa6074e6c4038d3b27323eb498193c929864922981c3112742530c6f089b9136e234c85790e715513abe4038eae821f2a544e68a1114a20dac8378d93119a043c7f34eafa45a4c0c4ee8a61161628849ec8afd159a2b94586840d06d63aba981d22d27364c0c58f8b15162e2b9c4c68b210b464d8c5d25303a7364e849818b53268a4dbc5a84fad95c23eb49b78adea7432dd45bb94c326dd4e665a08b4516864cdc9b7c74324914c0e981936f13fa29045409398a73748cc9b5539995ba4dec553539796722c0c4f68a7114622c5c56a937b153d4e2e9168b39160627b45388a3115da2c5c56a8d3b080a45ac54f5195a7964652981d30327062bac4ec8a5d143a2b945658a9526f7)) (q (ReplayFast.packedGroup 6 0x13042f580e31b3642ee1a78f4726bd42de5838b3d16362a8c56c83c921cd3d163388b15153a2b4c84d8b009d2b4c9c7299521104921e640580dd0c9a285c0268e95106e1c3c7998e7106d237444dc89b7137a234c630885726365314ab38bf510f24d7279bcb15153a0dd45754f338e1e0e948a64e499c922bfa60ecc1d163d3b865b18b69165a43045b34e6d962a34dc5694a17901620dc7708e6d1986277c7a98a169cdb3b8441b880b01ba193466188071cd93b8641b8e45171e3a56403885e9cf339e45ff4e6d9cda27044a494c3285626ec6f2800115fe45b45594e79998e31d2736c00115f93076aa58aa715ba3cdc58549cf983a273a722c39f1ce12e3e1cf8e6c90bf4e0470a8b8f10be530c7224e078cca199c00c92e49bdf10a490a424f849e35926d7c36b06e62aba601cb2318062c7269bc36b1a6d366e9028af0983b180c60e8b3099cb1c643fd4c4f8082010c1b14bf788ea11bc0a6819e8903120440a499193224af25e0cb6d163a2b049638b6e971f2dc45b68b6324262cba59cd4c3104924e621580f518e91dce3b6877291f301ac03487748dab01a40f28a0a8bc71b3405286c8899313248ab44598e0e3a12095c70d100903be06e865f0cba4024326812b1d164d5415a80ef05a739e45a640efa9e22fdc2d180ef17823ca2077c5a3105a13a47948ee70d3a1aa44dc8a7d13f22b0422c8d931272363c0fd85e30dba03bca94412b81ba197c32e9009074620b432682d316822d3c8f985a30256385477042d381ba197480486d501ba19741d1882d0cbe193447c8b4d25d60b4c095c2fb0f3e35bc23b866b02563a5247cc0dd0cba089c32688f90d3a4a1a47cc5a31e5217c457446d5844e402459f8b271672193457584c71dce26e46c78cd91ce62642125c02f105a2b54569824b0be22b4427490091b5d092e0178ad315aa037432e88f90f9100be0178932844f1c4c6f7402f9e8a2e3c1138b1f005e201c9d0422781ba193467286a5005e089c4db8c6104960e647678f33216e17c485d424b99ca00bc06e864d044e26dc4748c611372364c3f7865d0cbe3bdc6cd86d514e227b458b92eb18e647c41e7920b210e0ad4318824b07751b5635287ed0be2201c62745e38fda178c36a8354989f2ccc590870d189d339606e864d005e089c4dc89b71b1e318470383991d9e339485b85f1162e2d4c1e78e97217542de59a8b13079e3a5c7e2c8071665339659c8b4519ca2c9a703c02f01ba193411389b91b26366c7038b1715da48dc715873f15761c3c8494e07900e168c11389b718c23ca457394ab23e100be06e865d10521c1c6f78807005d37be4148599100a46648df4cfb874a2f6e387929a971f2e3c58f8b6d01ba193491b8749216d2e3e7a280dd0c9a2e3c58b8b4d246e1d2485d4b8f9f8a03743268b8f044e26dc6308bdb18db518458e4bdb879e3e8a5c7cdef01ba197432f864d105233ec1cc937d23621c4c4038a6f037a31b45c78e0717b533ee2d18f2915ce460c91b85f10e7e33ec5744f4595aa3d145694f29862e3ca2981c711253545360f18be92027097412c82cb04453f164038e149e67201c9e54ee196162bd4799917c9b1b1c346a64d23843a00747704c5d956a4eb45734a83a4422a7a4a6c713100116a68f8935b102116960f8900c821f404c9b585a5021e2c2c3528fc4821f197432f810f0b522d045a7894d268516a619186a5150616a25e0c69d18d92a0e403943e929b20b447c868b80f613a61d38e6c821f1fbc32e865f0ce619344a6810f13fa2a048f98b1f056a552c8399237104618c431989b718c223a48438fd30497219c45f89ca821f1934339894d0d4a043c4039474821f1934339894d06460fe43f787ed0cba197c125822700f626e44db871911a63184474810f0d161a0c3438a8306460f54867873f0d8e1b2425884e9094e06f40f081d70a160cbc037803f018204940ab4a838d521a9c34e87ef0646533c58e8a7d147a27e45b88a3307aa00cc84386312631043e38c8323100a0e7c77b938b0bea043c54c424b8d4a0c8c541824b0e7e1d8c91b8b20849720a438988050b3233ec3f586c900320a9c12581e695071a7458e8a7d147a27e49bd8aa48b4b4d542d28933a6062c0a2d2d0130b4a4daa47cc71315051696191865f0cba19342d285a912662f0447c807b0e1e1c646364bc1905a31a403d48f986224dc44618907134a26dc6c4803314d6245c31887531492281454488f892670f5419185a50b5224cc5e085f118ba1c1c3898b2e98bb2a0c3e44bc186222a7c5a68c6715da3b9c62e8ec29507166473989e5809646fa499c3d5062224cc38a87130f922a7c55d8d8d165124ce1ea831112664bac54f89e5165239cc5e049e599f639cc80b873f1a462aea499c3110b4617c44618907134a26dc6c4803314d6245c31286310e7e24cc53489e5145223e2499c82d0b3244e49a390168b534cfc59c882d0b522fdca0c870f183e2a0a2d4cb3912662cfc63388070b5124ce3588eaf05f620b43898e65100a39cc3cf839d229916961888673129a24cc53889ed14622c5c8398407079218c4319904b137226dc46988cd18c223a42d385a50b72421c1dd832f10c606944204d2386d2384a499c5a306220c8c4618907134a26dc2f890cf12661cfc9c18d2319f720a4389859919f54e0e8258b12929b) (q (ReplayFast.packedGroup 6 0x2baa503ca07153a181455152adaa4a50ca8cdd02f255a466aa19cb3d162a2b4c84d8a9ca85b07ec11c542982320f02627c017189d0a86150827ea847084499854218416043aa0fcb3709362dcaa0ecb0715e2101458d541594160784037540d913a07321e5c3cb1765501e37a8226a80b1c0c8c343ff88de11d41f6866b056205341ff53fb8c524c6a228c45116014fe67148b06a7571c149d553e996ce2d8c56c8ddd157d2e065c08b449dc33b8459e50bd94b242f452a53e785f252429f0c753158d4a7e02c929ea4c353549308a92a7b3078412a53d58dee273a5ebc73117ae516a9e9cae107aa2c3a5f2c49f17ca42ba9e8cadf1d2e2b829e5c1e51f7116ae2d58906a0b721ac82d53c98e7e1cf29e3cf770fc93a9644e8b9899db0bf475241db83b61b2247cc12b1c021b1c47c8ceca78b1afc05253bf9a862c32714caf11c522c6a9dbd463160d4ed61f3905ca75f2df43a48b72a757083c37653a9831a10fa9d3c48d0dd14e8e1bf8a90a743363caa44991a7d226429cdc77d1cbd4e665a58af1160e2a8c6a59397879e4e3e4d388dca71748b44d589b111a6215c9c594c493c70e944f148db869e236c987538b87be0ca28c3c7a7230d4e0e27182269ef72f847bd81e700da12da9bcc211073e4dc69088e58a53b043c26b858f253948065668b0124022bf2996cafd161e2acc586932d15994d8e095848d044d4d763818211073e04543778bd51cb14b6e96d8a12a6b73a0458a5355961e3c6457c47d58d3e1f529a3d42108794d0e6c98d36a67f344400c44bf8a9a12fa993c73f1f6d4c662bb857b0dd14b9616782cb0dd50b5616882d50dd5300e6018b44a5bb13842f352c7905a142c274804aa563072455b529d8a16091c4004fdda3b23f72943cb350efe2cca200c06b080149461138cc717aa1baa919c2db0f59487e3bf87410d3e486e39892b11041010e02180450ddd2e7626e8b9ca42f2ca45968b351ac62cca90acc6d15453f767ee8b32a4272b6c1878af2a4131bbc37482d90f594816381820f0ddd300e3bf8b4287f70e7c72c424b963a2c8434f8c02844f1bbc8ff86e881df1c0c2718bdd01dd04ae2ba85710dd1043e37585790ddd03be27180430ddd03762969362805f084c017865b10160372017c2130fea03bc405810f01ba00bc125865d105a0e8c113812b07f5279641684e913c93abe2768095158d27064e08eaea3e71a9439951d1822e25fa8dfcdd31dd145e61758ab0a2db07ec69f4eafa8c22c7a740d379162d087e0fd87831a7d03be10987f5043e202c087802f0496298c077942c9a673a3c0864c859d02208a5f1cf0f281e10345f147c9855e07b23d4c0211ef5087e10987f51016043c017824b2012087c1fdc0ef2815087e10987f5021e00bc12583a301ba193402691cb1e663abc40394c322da087c3d482df190a0fea3d4c7c916a62d443a19408843f3abca6187a9043e0f1c1fa82831a660b7c16e8c858806209c4dc8d8f0f923212699c7c9169e2d4c9f38b5085eb0bd4699516d8cbe197497589731d8717fc7f54ced939e1b1c2a2806e85a70b4c5a74c6d861e3b0a60bcaa7155613b45524bc198da2c7a5d5c15f087d273e36582af0d8d2706a618cec93233b245e08b708427202c06e864d01c2201c1098a7713224e0430b8ec9139d2646070936b042629dc40580dd0cca19345d54213901603841098e731be2270242fc82b1e99084e403885f1016201c06e864d01c2084c4c8861d874e3b2a109c0e1100e4dac40580dd0cce19941ce916d1fb6305c1098e790bca200430e8f81091d45b61ce8eca97573b3c386839d07460e9c9ab8bab0002012c3c1955b15662b947a589b903f6130496e49c18c062702858cadd24a22b6a7a2c0cd065d2fde17d842517ed273e31493f910212646a1589b91376363c6f2944326ca273c5a089911685277e5008a45150a230243cc9f9147a29f446044ff85f2083412d40e19016037432684ff10f2277c7a280e0a11b07ec55a4fb59b2a3baa070c0e10e263bac4dc89b71b2631848bc86032119038640080e106d24a7477589b91b263ed4846cb0724662c6a7dacfb527dd3d1627f8b9110f1277e27f887910160374326880713be42c2070cb1f15862a9c070838b2119277e1cc8707100121e640580dd0c9a277c43c8eeb136e26f46308857263618a47a249df9016037432689df100e42c68b6911693bf202c40391832162277a8c1c39f1d9545b64d28c31243639f45a18b670c0e2aa28b5c74915bd455e07d921ea21f20544098d390e924dca74ac2f904b530765ca86ba848b09149fb8822942f0f7c5f346038c062c9c3038a9a8c07180c4c5c611153921e659e89f5147229e458d8af115462b64206830f22d513fe43c8a1709fe202c06e864d1d2a26e44de8d9310ae366c4c58783183a13b488744ff90f2285c40580dd0c9a3a544dc8d931b3613fc7e8c70d0c893d2e28585090a8e167a27fc80b10f203743268a171d2a26f442b84ff13172d9458f954b15863d2c55344ff9016285c43c80dd0c9a3a544dc8d9309fe363c4039443235a48248e8898a9b37485c5874c1d95fa2acc584809515c921e650b880b01ba19349b588790e32322c9168fd11d2a26e44de88d31b26363c42b90b71b363d8460e915586d220026cdca1710f2322c41b9154983b48b47a28c1d19ba) (ReplayFast.packedGroup 6 0x378e8da8ae69abb3bdca904c4da77e2c225decd93137253ca228cf1927860d4a13fcb590e922d72091ccc51052048c0ee8fb70df6282c1ab87c508a209fc777445186ae4dac13fc0d90b99048e37d8349024609fc26f812304fe122466286fb0d8e1f1493581f10e7e378c88e8829180a40cc1b48f771016114466286fb024609fc24486c70f8a49ac4148c4d15e1114622886291a8e4f1c5de89aa84ff1beca1c8d5d04fd378e25384d31bc609fa88ec1230df61b5434084ad148601ba879c5d100b20cf27bbcb491ebb2cac2ff8aa0977b364c3b693de927317fc581476d9dee3c62091c6fb02461fea13fd11d2871048e414876d0df6010c67d86d5180a048c047808d127201ac08e93bb01c605f40bf80f504361bac377877b0f361f1492684e304fe338c9e08451101a2ef48198d0b06d218949e3949d1372364c7a390f29273048c046808f0eda1bec0218cfb0daa043403786c7096215042718fab0dde086c49c8f5d1019048e3b686fb008633ec36a8c051eee47b4091810d00de1b1c25894691c7e024418251ed8dd6043c3d180169eef50e43d0940682471bec02180d300d61db467d86e718aa0e6410d810101220b5405f8123024a1494953880c8edb1bec0218cf727324bd4113801724a247fc26c92e505aa3ddc39f810d0ec61db47c786fb17f6034c8ff8ead03e230148198369266a038c7ef85e5278220349a691ed0c4a4f1ca7d8b1b15fa2c547a385111a8d53ee206835311ba318440b8b071a8e2c0240bc3cf102d4d7ea7989b91b260d4c1aa935ea78f2bc45738a95266e2b929e0c3f307894cd605f85e9024a19b27bbc7e50fc620a47bb52f58df633dc67d86d5180a023407b8305266a315c9dd90831eee4bd29ccc6fb00861bac37787a325da03dc62b93bb021a4e629ddc11d27754e6637d93c720654cd607b86e704364cd40c08c749ebb03d40938c75017e4f04069854d00dd357671387c5212531360f88b4b0df6301458d848909a6378c3638abf021a0dcc2068c4d06a603a45514c4d9696364c4dc8c911e3631347ae4bbd8ff620a41a48af110022a8c5a580e907462c6c20683690ef61f143e788211372364c1a981f1175a1b1c37784891c7e12cc9b54bad8ff620a41a48af110022a8c5a583a31636103461d8abf14f228e44fa836916c64e643bd879b237e20845b389b9136e1d2434f8d9318c232ac90d8d5d177a44ac6a181430a7211f418d8baca7331fec414880107462c6c1a4836915e22a8c5a580e9081a1bac0f883531b2626e46488f1b16c6201c4058b670e924e628dfc77b0f3620845b389b90e9246fa9e3cfb719ee077419b8043212a089c00b84d90f464b949e3509581ee42542f454ef95a240ec57f54959bce0d2c0479282a68707ec26287850db94a5681d953f22a13e0e648840d268626e2628d22d1f0619342f480e3252a4c6c31285cd214a0304a7d94ef18a253f294ac9ab29ea26c27c1cf8301821734312948281b7036c5d8c5cd0b9e153425c801f09123c5c430c0fd02fe179a06dc8610c9a179c2f480b9262e036c244806b09712186a8188d31356233c618880106d20e9c43080c11f0620041d382252a0a5254a84891719222e8468e89d914ba2a54578875d0c5e2ec494a550390020da41d380c11f06540ca84c80b1631540e4008369018254141ef9503065554165688a930c222b62430c8fd186221845678c91159521864309503861e54065748a9529ff184457848618182240446988fd186223fc6308d931f0654f419583df14ca289454c8ae7163637ec411881f10c22024a074f83a45a53fc48094f911a62b2c5738f8315c953fe77589b911a653f691694c506560f7c1ea8afca9f72bbca7cc8fd186224046c98eeb1f2242eaa7bc06b00da036c00e81ec970b2e1494154f59b26215ca77509da13a2bc2a77d22d29dd53ce72a9521104153bea7590bb213b2b2c54a8ae7213a2b92a75cad9163653ac57854eda52e2c8c5708d3715f153ae2068d36a9d32084a72cb19081a2bbaa71cf5b2135379e6f385e8970b023c0bf834b0bcd1d562e793170172007c2f48b850bd5027e3aa809ea9c3079403754df8042534e0da8f42a9a3084460054cd83921d4c81354cb898613145cd54c98c062cb43058aa2935f0f7c4d754bf8e061ff2a5ec70326f136fe6be8dbf1ca952ee5768b03259a2c5aa59cfd7297147b63118d0b024a47b410a80429f1f04ac29342e1887a10fc1708f8e8cdf05fc33754b199a62e24a57c42717a952865ad8b59292713b45af4baf96fe2de45d78b7ca923333c037548f83aa082412c53b59cb2084490847ab92b21eac630869f141e350c42693b4a91b12cc521548b87463c4aa41ceeb197e4c6aa40c02f1609458e1ef82eb22c610f2a3cc43506464c6aa3bc381081a4cf47fa547595ca29ac5655473962240ec571547180164f142e4802ea8df09a439b546b8df24a6aa0fd41f168d50ee5738b1d15320c5ca1d5463a5be0d32a30d1f1246226ac5628ac1156e374c860545f86ea2ab278ec1e50d9113ee00d84fa82b71be4849413382b604cc78e545992fe1f0aa2bc74f0ea2218a80ad0151569514e2c587b8992b1d6464a544d8b160bb4465892ca887073c19854419a762b32a1fc7031ae150f610b8d6b0ff20d7aa1dcb1716422ef434f90f0a8731bcc3744e6d9cda))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x49428cbc47708e208f48cb86eaa7f32be41be8aaaa7df1dfc5bf53c78dfe0c0c12a4089a5fe4bca043c08701114efe0458f858a9e15442e4408b87423c4c3358f848113022c04480168ecb1e6c03687650fca14fc9df5397a72e1db29dfc809277e1cf29e0c3ed084611ca9dfcff317914ef610886ff17911e8e3d187a1002d4eee77d85ec9f4b41ec7d28b98a7332b2c566922d0bc2230a14fc29f060d3aee3bd8eba8bc330c45d38ee70bc23d1a9a6cf911e8d4cd600f9316a5eb06d410d52ebaa122bf25ead4231b7208445c48bd502fa0d8a96dc39f0e1e4ed2962c039007635dc50e42c7903e0b1c41152a78df61c0c03d528195ce378c6ae91ab29e549de4168804a4eb1c3476784b31ea64664286868d207148d6562839f15ed47b63db8444a0db2c648368abca3a7153c2e44feb87320cf27d7c4d90e022e7c78acf151e953b0e57b90c115e5387e3a883e5102526263a7881092e732545d9437b86f607ec8f5493d83f6216e62c87950ac61b720b4cc49000103b64ca8ba703f60dec4ce89670db21fbc1a8834d02d21a9c36e8da918e217f407480ed21ea20e442d8fae86130aac18444fb927a14f46938635053247e202fc38320dd011614f825680870c0c38b8e64807f07ec4108d3f13721fbc02f401b9d9e1c348f687fa80330c3ca3b40179fd6010c27d80170032006c3978e1f25d6011401f85ff0bf625cc8758988989f006c00c8c4e9d1710341b5830f135d263e0e48a0e8087010c4b9801b0032005c70f8ec325d5010e3d9898f0e5e006400d8017008a00fc8e992350ff2142425980431d1548d63d9872f0036006400b8f531c3a48d28e9c7b30e5e280c7678e8a931f006400d8017131e474c97585f51fd543ae38990eaa3db1fe4343850aa3a7006c00b80191c3d1cbe00c80170036387c39792eb0c023faa8e3c5990a09276e4ed881ea23f447c3ff5181874a40ca88fc8010e2a20da876c5cf0a9a1732324c82b0ff505560aa8648a147151c2a68696a0f317940bf8226a0e34c64113817f0bd5417e3398e4910162caa5fcd03307322fe27bbc4d91b42428c2b792089ebf3d04721d2810ddd36e65c484df04221be4087942324ee010c728927522ad334658184511b2626e4668419d8d221a640a7819c993b15e428544e9905a13a2602d3c511ed2eb68e98c1a941f409c87641c790162bba011d0330cea048c37d8c0500462eb45078c9d038e447a507c3690da219343278b9f20e22d247218a9e838f2eb48198399193a071c54a85fb15d9071e8198399193a2eb41b486750df630146dc8a0f1ebe26e46c981c70f361bac0f88f771aba11427bbc809038d3d7e775880928a936e64d28c3119222a642fd8b16993b40cc1d2839917f2008c8cc8bfd1b422e7c26c8c0f230216440bf8db927792eb68198399004619d45fe81230df6301458d8b6315e22eb47bb8b9f193a2692011cbfd0046202c5ab80231016397655083cd8c222caa0e3cb510bf62aa2011d03307320da433a8bfd02461bec60281c7004639741e68a970c222bfa72ec67502461bec6028807298d0f366ae89a513623184618885719a239741e68a9f1fe22a521e6cd5d20f2417c7f88ae680472d8c7af8b07154626ac0118d931a31071e81983990df630146ae83690cea2ff40e383cd1ebe2c1c578907798c241da1e6caa116324cdc58241c79aba3c6c77589b7137a318442b8ef9038e17fc82f43cb879a0f2a8dfc809160141ce10b8fa1a4220d7a721d33710162c0a68ccb1b15e22a8c6a58b068ceb1bec1a486749a0b284c05c92da8ceb1bec61d862517f241cc6828e430c4a2fe48398d051a321bec6028bfd0246172425284af100e3e3c4058d5d223e19d408986230c9a46fc2fd8a991f422a5a8dfcb1716063e861e78fa08ceb447c6ae91bf0cea17ec54c51bf96a21d24a5d46758cea3e8440783cf297646d62fd8a96a23f2a942fd8b4c9a3341cc37d8e430b9a172488f80d71a32010a88fd03306d22ff409186fb180a00846888f4303e251942e489fb097201b42a383050fca1dec3cd880b1aba53cc4dc89b7137a364c630885708a2447c6f18d429c872d242fd8aa09a0b18945fc86fb180a048c68285cd0b92035c06c84911c3e460468889fb19be12e467b806d0a8e4cfc18287e50ef61e6c8da8b5904fe2d747748dd329ca390a8dac80b0cce535a88fcc2b223b202c5ae50738df630145fe812316362bc45b18bad081a34142e685c901ae124470f91811a2227ec25c806d0a8e0c148df87e49fc300847a14fa1904632144de874910ae30aa79bc40d19093bbe0108d198912447a5fccbf91f422fe437d8c0517fa048c777880b223a201c68c89ab298d346679b93ef1e6e364c2ea92c51aba3b5c1e78c73278e4cdc68c89a5062e3d1c5088a511862239c839816b19123f8279bcb15153a3cdc99b8b00a23b1bec602880b17f22ff409195670c52447458a88ff079e3184887c807221d447631491c715392fe637d8c0517fa048c77785d513ea28e453c8b1b157e2a8c5788b3d16c60dd4206911d10162c1c18b83cf004618c45fc88eb120226e41de83211dd632240b382e097f32bc45518b1b06ea2cf46c993f903e22fe4a64402395e20c5c58d83751eee41cc9bf89ab0ace364c6fd8ea3004544765fe8b569eef3d7c5078ef790122d9a777cbfd26d5) (ReplayFast.packedGroup 6 0x4322926d24d274e3e3a9b1c4df0dd149362ba87ad249a02349b14d418f06350201fc6d1159e2abc801840d007d53361bf8ba307be53344d553338e1e4ccaa9ecb012a732a5ca9bc60b15fd54d604781990cc64a3aa99c8ff20a5287e5709441155e287c56d51138eb60f8488953a3aa5e2a649d18a92aa5f54bc1c28381156954be567838b155d54b603d8a9684974ab4125938b255d4c2603d8b06a5bf4c2434a505fa0be2c9a296c52d25be2b3aa94c02f167554961058c009c073dbc3d6808f1c054ab658a8ad316020f249568cc113054fee58a93fb1635548654b8611160d348e1b08d2306bd538e6ae8b0316962a7c56a8b1715da538c648551f80022c12a8ec0f50d3e015458655199632101c5825515958a2adc9d88abaa87702fc0435005a8762bf207ad00515b5010607a8040aa272ceca88caa12a1f182c595444988261122a86c45121394d0e38084d9173e15ec1364925a6862b3202dc269117e249402d5505a682438a5fbc08d17ed1dce3848772aa072b143a48ac0a9f712b43664fef9fde2aba8f3cac71566479c56254a5966a2ccc86a90b4a8ef1dfc7254e439c861ba29b8c37922d94d660088ad6a687202c56b51198c9e2b526c8cd911b31420e7ef88f912f2188a0adc3a503c6056c12e82ab03c6446278acf150bcd3d2e3868da109b2420c2b78f4aa0a3008482852e3895601ba92ec70f1ae147e6153830481a7034c04351ef89f24d628dcc4891ebd214e1c582eb079e101c4298c8c9eab1d8c7aa430788e211dc166830693a7274c39e4f599eb217228d1c2110dfe4dc28a0c6ff21af0e5c9da4a2790d623146d147a990021ffc38988368f3f043c3778f4328d21ea2371c021003a289c37186c88f3b1e743cf8016a12b05cc0b88366a0b71c149674973920226ac92e920b12e53f6e5238b191c122bba24ac83d092a2eca7dcc31721e23c627d3c821197f32fc8674ec58f4a3b12782c3df23f13c061cd8cd49d4b138498c85e69cdf023c04884309c77202c78d4dab966a2cbc2768b3081ab1b042e6903501aa021a698c65320b526a61cc91a9011a05f46984521a29611d20cfcf0b033d0b9e37a82251b1e3e9c6d583a319760b9c578852103e20d8c1af8e3b25fe0cec19e81dd0d86549c26d8efd0bcd148637a83a31fb62d947d395350dba463c2608ea503ba1b0c7378087091e26a42f385210cd93a965378f0527b90b9e5b28d8f1b520c8c3588d93115e29e451c81fb268636643f78f0105c60b9c551804706f208dc6fd8ea503a13c065b28f0106f22a8a780c1fb115e08e40238aa29b573e9c37a8b65044a363c6c987b3163607ac578929106e646e46cc4c7b8f2e10544104bb9905e435a0e9c80724f21cf2022c1d3008a2ee252bc4d313cf129428149d7955618045a94951802e085495987a705b9218633189e68def085478186ea8ae7137c294c5e70cc209b2139c06d04e6468c1e2426d8bd641e42f34241a19a5292097c0b9025e1a0437986d500de4cac5038edc825f15cc55680b926563b7459b8a0718f61b0403681e5025e09b42e786cb0d9a090406b852884db15cc55680b926562cdc63d812f1dba281c13689d71cf509b605c84ad0ae62ab49958b3718f604bc76e8a070d82079403693c504d904be05c932b1dba281c36081e500da201c4048ee31f72056c09786c88ae702e478086f70df23b748668a070d8201b40f28573100e20247dc812f895a218406b8dab212a0cfc1d6812f14ad2186043827510c11b0693f92e28ae715cc05c8f010dee433403681e50d9a0294256826d84da2544406426d80da02e476e80d70b8e021c43081b904da1b04270859d20e3005c33185e902e21a4a360c5e71ede1bc22b9c0b91e021bdc86686bf0d823b7c2e4824101ae45042a88529854a21840439311091e179c2b9852890c306ec10b86e510c217aa780c0b926563b748668a071cf63b8c4ebcedf01ae275a76fc5cd253e450273dc6c90d8e079425a806e940f036432185cc93af02e49958edd13ae021c0ee8be90d9612d450386e90dd6138410b820b042a005c2ce83ad0cc6506c0cc85c70d25281e7818f6f0f5a15e42f349d7804212b48f746898efe2aa22cfcaab0c1a2d1205cc1e91f665514a3b85eb0bce19340bf865b0cc202e400b80fd044e423c37e877b0f4e48cc9608369097b32d45b041e9940e3b7a05ccb611f6641c4382954528ee17ac07c8f110bce05fc00f80b92a0639ec00e87f7132a30c478085eb01f2012c2f3817f003e02e4a81801d29f646f41a083ad03d201b415384bd0a0a15b42cf86870d12005c23982d713ad3c0602585e70bd605fca7d864d237a0eb4199941b07d60fd478092fb0de2086c7f980910e7a14fc4fb8504a0e351dcaa290710bcd540e37e82269cf75514a3b85eb1f66179c0bf8e7b29f71bdc1134e7b9cf65514a3b85eb0bce05fc7d994fb0e0a089aa7dc0f9003a0eb46824e7b803a5514a3b85eb0bce05fc7d994fb0096089c37b94fd2a06153c73d55038172506aa7ec2af03d1089e98c8226a9f700741d094fb28d61dc2a7dd54528ee17ac2f3817f25f61ba43788705041e3bec76e5477aa8a13647d9c0c7155a3ecc5a3546587424562a03d12313f148262118016a3df4c4437491ef241109361268476a32f465ca03846f05ee08f4a2ac6eb021e1eb2a03c1730866)) (q (ReplayFast.packedGroup 6 0x342e99e8fe698d331a45874ccb90122dea64dcb71161e41dc8ed4c6990162d7a4b6d06f07be25b261ccb5f10164d5a5eec4df04d92e7668e90ad1d15254e38084d91d76332a4a4d251021e4c641ae92e8916b0fdc23647cd830249423d6c70101b91866403824689f300bc40093c5180a3b3c27c880b0eaa499a2c7c743035114b6405801089f300bc40093c50b924a943ff84f90e0e20dc1fa81e5067513f6123871e89f300bc60284bf10521c7a25fc247059f1c545fd425b848e1c5405f80670f1627f45408a4104b62d9486f88291ce603048d88805163e2bd41d28e8b24c9096e05f93a50e921e2c12387151ce62c7c12d8b4f172220049328369073e2e8457a93f718c2254a12dc0bf0f1617ec5534247817e019c3b882470e32029447b86171d92096c16985c90c4a20444d589ad134a363c6f28c311d92530c6d58f651aaa2ddc142ce7d0c42359212dcec91c2a530c6d58bad1d262dda123c0671d9202fc4008369074a0e9c1cf90b12a460c3c0d0823da1be0304405929483431fec40083a7106d049e551836f15e104563d186ec81ef14b454a8acb07022b9a06dc40d159d02fe08a877b00ce1c0c3fd9159073e0e9c1b4919d01ee20dc3d080bf01b6049c37782851e85049e0f881270c9a37144058d5d245a34fc7879474824f07c40938625101612fc98d41278b9a422c7ac40bf822a1c0c3fd9159074e03dc41b87cd017e091c373850a817f1c0c03381150ff645641d380f7106e1f3452b93430f9e1e8c1cf877b06d24674377825b10160b3c04381a1024e08f431285c7263602fc4d589b101c653d2167c01d262e509c25784fd008a4a94685806e84b71c0c03381150ff645641d388370f9e0e7c3bd8369233a186411ec5c90b9a13f4060880b04ae06f4a4e922d137226f44698857065a531207bc11500ce1c0c3fd9159073e0e9c1b4919d21be23dc31b88290182422ca1386231d92202c32693191ede197c32d8227245a083c167946909fa095c0de94a91372234c19680f6822b019c8ac839f074e0da48ce87030ff608f408a825b002e037437586e903e2082c12184d3010e049c27c86370cbe3d6227cc7fb106e068427c87e50e7e202c6ae84bf276e433c6689474897f35744d589b11b26215ca8641a1810e049c2e485cf1486549c0d0880b0c3210b40c1425b89ae1bb4123850b0b1e164441b423d80ce036c08a823c81b745641cf919d0e06036c32d8637214908f603387030ff645641cf83a7233a08f441b83690dd61ba4121825b011e138c142d4692669096e00b93190256137471f880b0e7e27ec916946d0b9e1894060931b252a269407a939915a908f686f88f70c6e422c66f86231eda4c6432f9382822b083c08a40dda686332a033c0671ce6019c01780dd050a08f45cf92d70cce1e8a11ec80b005e4654a5e8d5d00ce1c0c026825b05be08f41b48bfb222e26c442b94c522ba48ec58a425b809a0a144059195005e52f491680670e06096c12b8369037a2fec88b89ab2716234c7f24285901600bc8ca94bd1aba48b40338703050908f6405802f232a52f46ae922d00ce1c0c11e8259050b07c45fd9117135626c46c98857213a518ca62423d80ce00bc381823d022a1f3c40240dda32a019c017880b17fa0372125c6eb04861fa206ecf61222e26ac4d28c31116a1a7c3a480dd1ae6092c3038b4a8497168c466860718f1037654e8a9715462a4c8688a9e80cf4654017880b01ba019c125905b1d920a1425f922d01ee49340668fd507024a52125c0dd1d92465440580f7097e092c142c285155512fe58a8b011806101c7d342858d122a5c9248a98849703343058b13070253ba07bcacf2002492a033c0dd00ce007c00e8ec9232a00bc381880b0496196c5cf8cb325ba4c1c02680f7085a005c10782d525ca0b7412b877b03da01b4034852729ae18946ae8caa84973b24017880b106e252470e9117135626b46e98de51dc2417c2c487b91806181c34440ef905a31aa06ec3a722b200ba033c80b01de00bc125936b17ba1c0c764919500ce30e49264067a32a3b243b8802f0e0603bc85b824b26d600845ee84bf022a202c37484d3041e3db414287ad009a40045ce825d05be30e46ae8fd517420374033915c987320b46344b9da00248b438181bd25462e747ea882d232d2e765d083df01ba372a3d6c80b074e08fc12183f91aba0acc4bc8623022652ec9008fa71936400225fc02f01de092c9b58bdd101646549168ec90e061dec25f9205041e4b94269804d04b6095c1b483a7037a53cc4dc89b711a631847f2945b1742510225fc02f0e0642dc4058f6d0f5a023c5ce929d097e513c3114bdd805e1c0c9ae8cd3011e02343d6424b80421c0c9889363240a1bbc1088e0281df00bc76491950e06021ca10820b17ba1bac3d682cf24660234077824b09b24daa125c02f0e06508410586eb0f5a0b3c3bd91951016013412d825726f20da41d381bd245a4ab412589491ec230e469c40ef805e021c105870301de3004659804d01fa0e7c12d40ef805e1c0c043820b0dd61deca10880b01de03fc2748e51249b357441089b718c2433c9008b02a32b467401750b78a364932724cff9232a2c1a61cc77f1c921f548608c39216d3ca65bd8af927264f3c34f8f28a19343245914ec395f23b0c57450c9961e2d4c5558af9279e) (ReplayFast.packedGroup 6 0x2c3497c8b092a3a3134a4c87491839313e6688c4f15fa3b8455987b308b22c0431281db140640e42e685c906d20e741d18b09244e03042488acd245a52647ce8fb099a3313c57e81db074e32065018ee0989f548457f84350f66076c43bc7010c8911662d7956503b62c1c22c95388c9341ac98b462183b603e407d8217267e4de4375877b25f64cb22a5c82d1c39116658283f926a5114632a8c8087f31364a7341db83b65202163cbbb0fde36620edc2c708b2076c1ce92ac83b70b1c3108dbf03b61c3467141db95fe4f5c57f845115662bf46688acd06fe152c32492f907f20b1c3108dbf08b236b45878a970eaa12d42568de70d0a21dc07d8c4f0d92076c0de927f191a173445680c10101313e4038dad0ff21b0c185927f0d8217340a586930cc2313c4fb92b31e061cf2185c275056606ec165830a8c432c2c163854b1b5a2c3c3c18afd08a22acc1758b0d265a19ec93a89810c424e82324c54b0c920b1a6d6c70717f5334622c8399255a0b1a2a5c54b1dc121de07c8de68a9711441638f5309661c34025850d0a1215ac23d87d719c511ee2a58ce288b30b1c22c847b19a23b8476784b30e1a466443b4cd188b22c3c2288ab319a22bf4572837308f62c2c0fd82c724ea2bfc54b80471afe22ac618878329e53346163847b07464ab223dc2c71f123b84585845115662b9422c8b0f159a11ec57e82c7105a19263fd8c05160911ee3c1916c88b311445598ae508f62b34324882b15fa0dcc4148b071aba0b1c3838b0b03f636b476784b3233211642848cd1161a13049208ca29b5b19244148ee08c933d34163447b858e1c1c585845115662b940fd864915ca27745308a2115fa3574685445188a236b4581847b18a22c3a23dc47b074a2b341d392f908a22a5c5858afd15ca35743c18be7104136b6228847b074a2b341d38ae5152e2bf44ee8a61144200626a2d1b5160d11ee76582c688a3460c163c2c715ca3e1c581940b13ba29845108dad160e20a422887151ce6201457e8a97074a00645664451a81636b45838829058e2b947c38b0b16122acc0fd8d450e2638e423d88051aba26e41b48d9308a135165858b0929020b1c5728f8716061a7457f84c71a8a258c4ac8b0511ee12444038d69161911eea058dad160e20a4a4082c71f0e2c245858e3908f63baa71cc8290e2620141b4859915ca07ec58189dd14c24b1c62993c309822b3491684cb1aed36b67c392de858f502c163900914ee3b82163d40b263220a49838b05044a502c58594811f0e2c0c98c8829160e0b1c1cc834904a223067728e391a450b1e57e8b09122608944ee8a6114422b34a4c92f91b9e0dfc3ae82c711a646346d68330858f193c4d589b91d4e45fc72682c711814c6657e8b09198646c45668ab31b9e1d2498bcb0d2623201c5824f879f0e2c12983cab325d30e7c88f4c51972239cc38a80f717f63142920c96912ce238c4dd83531f223baa7c3d48116122c2c34e8807161a3d443a48f870b92124435a8dff12ae30c426085e70c9a39f27c3c7490d3a18944089241135619346c78f86a5bf2a5c2fd8b02a55b2c1494ec80709f145b61bf830f081a45b2681c1c31a0613ca2b3c567057621aa94ac1712505499e645804b24c738746d0870109b23c5434385e688f72c14326847aa4a3172c9bb4e4d88223932926c789081e2082925d2271021276e32685e513b548ee37c94b123e9481618a80c90659340e3f687f11a0512567fe86b70d6a070c24a52019dc639ea140ccb30cb618dc140946c806b26ac4d28d9318622e9401a835482cf059c0b693f0a20729ac8818fd2a1274efc84951db89b214a25eecbdd24b139a6020811d287536c61cd93b48d0b16742b58e688c4326044be8d8f186236c43108d7485eb190493f86830d0a0bd2170c38b05c1465e3bf9262a32b0d14a7c4d0b86d6342a5ebc72717ad463e1a2935e91b70c3c46d516386fe458a782c7f5000d1db61a2876c89fb13f40054bf980424cca096c3811e09035e8c08bf8810f035c043411d823a021a07cc0f9010d029e0538086803f007c096401d803a04b207ec01d01f903fe00e80fea1bb075c12982550e220132868c1850d2542de32185cd02964b7a7f2c611154136fe83b870f1b7e3b8c3b190b71fca1d548c18de70342190c2e694952506198c2f34fe5a0ee42dc6df88071dc61da43b1873f21a23f9432185cd2306030440480f71f4d43464038b57100e41dc85b8b2b0bee2d2285bc70f24f5427656b807b160941de4038dbf15ae201c3b1905f80f6416a10fcabd043e2d6a82dc80916093f9e416951e9fcb20b4321819b21b9036e06d8aca8c07180ca648b3c9f4f2b5c81d8b049f131c3493d4f6d8c8603527b2ced715322ad41bc8ae69ec307740dd4dbf901236fa082cd93115e0de411b810506a136fe40387630e7e33ec6df918f10013d665af8abd15422c1458c8853165536fe1d1839916b62d7c55e8b0516321e0c6df4e0388ee380c23845a9aace47c42d48b149dc3548457f4a3f947e36d40434e83a18a0b8c7414125824a021a75dcbe901a60cf2103c1d7040d3a4ea968a929ca3005c3d28cfe8b6f1fb440885b70d69053e2a8847108de053c155806e9c7f19cc9c94e03859a4b626e5c80716bd3716187869d06da3e226b9c1fb115a23744b189b70466451c434885b0e39))) (q (q (ReplayFast.packedGroup 6 0x351407d8a5f183a315c6d08cd700c610ac1b386e70bd53ec666a8fb1249f3514925cec908e218049d78a5f183a2ff4920cda119ae45b68b6806292f31a5c3f5830112f209fa7d8cec90dfa13646b58c0f01f63ec2913c60108e1484e3f18ebd0f61335e66b92e0a3ab2db43a48b7499af3b241d8871519ae351413f80671b9b4b3c6284cd78ce6373413f80bf1d920ec47398471273e335c2cd51b59166383e6ca8cf293cb3b244f286fb18bd279662c91211d9239cc025950312664024787847116da20ac5b7873f2426383c6a285ff19aa1c4c2cc90eb13ca15e43f04e0f83f64a343aa8de71c1a038c707518d8c82173206bc02f01ae202c03390a58002018a7c8d0a51a8a3b2462f93af0b3217f466a4e2f905e1e8c7178f90a2db202c13f50a59d9220bc85287fb275d429685284d922d733548b2c61508e1429639f8ec91f3a179a7d8c7a326c603e27cec82f0cc2198c7c8c7a3002e0bec3f14f8789be3c5627080fb267e03e2781c1d5278d3b863d187e49b4336845b14e9b9c722dbc3af89de9c731d443a488789b9b175432793751b431d245b34d858e921d7c542925116e935165a887491699338e5a18749167d33565998749165d33462128427002d3206005827e975b2eb45a64c59805e09fa499d50308e20e2c9cf950308e20e449d78ec9126652247874c1da2d62b6a499d50306f211c65548749154906e6417866b08e211bc0cd830100dd02f61f58c65072a107c66a835f003a0f1416881b90542271200ec0bd02ee007205ec0bd02ee007a41fd2af24d6531a3ebc54d097119d662c879522c90dc61b8830f228d18863ca8c248a670c3c1b883e71d36370a02fc40d00bd076e07d88f2821f0e7c5ea4063821e076c380806288b3387426c882d1e2a123c025410f83b6043c06e8063952e018ca9b8b00821f018c4994105952e076c5fe8b0700c6181c5804063907e076c0318bfd009614cc7708cc509662efc3eb90fe80c7076c2998675160e018c259903927aa49fa031c83f1566041457e8b0f03b614cc37a8675160e2a5c0318acd0702116468e89ab115e458c2018c5507522bfc0238d7f0bfe07c4581810f0ae618841b34675907e012c0ed85330ce619d241fc063159a076c0828afd152e11644ee8a61144220fa299c10515fa2a5c0318acd08b2076c4ee8a61144214cc41fd4bd15ca0064a418dd71f222c0a299c83f136214ca41fcb0500c6526454b8acd020a2bf41c088d925f20cc406090df0b9e12444038c1c8a67041457e8063159a1164a3c4105820a187429981db020a1bd462f804b0ceb3b84334c6f50966142428684d708f514ce6c581da820b076c0828d8b161d04160ed8105091f0e9c8ac41059612018c5599499091e2b949168a9700c62b341c2875308b2076c4ee8a611442204467789ab07ca0f9c6e988d30d7a1adc19680c3020a446c0f88d270a6612640d48aff0ef61c04375448f83b60e748048c80852306f441f406383b619a45fe8b0f05220e8c57e83a5156646641b4848f0cea1bd46ae89390e7e33443b5806316193346247829106d246641d283a30cd2076c5fe86750dea24e45e386cb096a4c443ba4bc7866e0794362927f0ba524e63648e7b03ca07747b648d5808e1bd46468d7f037a07c43648ded0e7e1dec655467595662bf458782eb0ce62a5c57285af08b227745308a211612489c8f089ab135a26c46e988af1b26379442b924f1b9a40fc2ae840b1aba0c8433a8bc71766011c5cc81f71afd19d62bf845903b616142998aff23aa36843f794108817102c0c384428cd30a448cc81db0cd2008c5874669952e2c1c0ed87b30bf62c0c7d78ee08523076c5018ee103b6280c57f9033161e2a5c247845913ba29845109121233a31546ae8afd1eca2acc1758047244e32ac92587870f1226ac4d689b1115e379442b82911b9a110c09e858525e1123e22c81db073240cc587848f0922315458491d50d3e4c5a323c39906be2ffc0be92728c370e6410b8674891f076c1cc8a030b92173c2478087042e3b8413ac8f724fe20340ec82750375123e0ed839918aa17241a484592066489c40889ab115e290c54b8a0315fe46745598047161e19a40f886e5091e186c2a1864720122bf41c58d7e8cd3330c1a4839920660d7c5ff817d24e6137c6c285e70de21a0c334467586be2ffc324c17d01fd116633a84591602235449c81db06921bd45848bfd161e52f4559900915fa18942e484910c9124e60ed88d5297a2acc33a88d52012076c5fe8b0f044a2c144038b0d0efe4cb246ac67508b22c044ee8a6114422b9446a882d15fa24e45668e8b0182437c58249398cea076c22c8b0117fa24e45038cd10dea480447c8281101933460ed8459160219d449c8625189e172466f82811609313e5fe92669273076c22c8b010cea467455988d5105a2bf46ae8bfd161e4f7c93a8b0908be4c5a46ac1db08b22c0433a8bfd0c4a387457f88d5152e24e4626d1210b92281c0ba85470d0923560ed8459160219d43fd870315661ffc1b4891d16122ff45878625159a48b4a4c85cd0b920304248832d11aa25743a98fb08ceb31345728c4f161e116458081db0cea2b3437d862513ba298451087fb0b9a20ac0608e8b15f931366278b0f160a076c33a86fb08b22c043128c4d214a199c70387a3248931366a28b02983b) (ReplayFast.packedGroup 6 0x2b841df8adb0ea6204c1ec8a33138e42c45718001186a08bc1fc8ad6845f2abc56884410b5e19cc3a98a5913aa265c4ce89591bca246c56b905d29ce14e42c284c10d7a1f0c11784f6986b2b8c8588ad315ae0fe450fc60915a1224e4039000877f26ac64f8aaf077e3fea220cfc10fed0efe4d8885718c20ec45708aaf077e48b45658a7f08260004567882d0ffe0da47f843bf9362215c1d88ae1155e000480492f9159e4e8c72041afa6ae018c2738753000206bc80490ce835f19cc031935700f62b545578a59143226944d88c3111ce215c862900913ca4be450f840705d639343c3843d088221ac5cc952f0266116c44988b9077a0efc0c98057035d2eb63818cd293cb01ec567447195b630ec1a493cc85e352240c741f99c2a2db49d28b2f175a2d8a0c7c10515e62bdc0c7847117fa2bd4739804b0f1607e4574859921d643fc26084911bfd07e654a84711ce62ac402384eb17fa2bd441584350f661e2c4f28aed1be21ffc565875506d20724227849112ae257c666896b01e623640fc91f30476286c14482bd05e222e446349e597fa2bd43c5922f092223dc57744719056331461a8af4831f2bcc57b869f020a11c40c783a913ca2bc40118af50db6311a61acaf1186a311e4db8963050a3eb45764c358d3e1b6a4f2cbfd15ea1a7c54a8bfb0e262ba4222894d8c961b6e4ac8c610d6a20442488c34888b17fc576418f88e20da45738a95143a276452e8af715e61ecc0828225074a2b2c0c78af1097e2bba0c7c3df0d3e063c5398ba1135626b44d88dd311a6409c4b888570d6a4a840e18ec71b46111446288c7057222dc41c849508fa34bca374471952a253457487ff105253fa082c4710db63354764883f275e1c4c4bc882904fe320441f93af1d921b6c66a8979105236844f2939f188e09fc389880106d23c3c4058105062e46549104c81a5a24592623c83f275e3b244bc88291b4217ec6a24979907e4ebc76486db19523352499cc9d0f6120fe3fa806119021b6c66a8ec912f236842cc8c47133e215c4ca8c31133a259c4cb89e5273e31f40308e150e7e20fca81893319e219d46c2841102be2084221877b1dfd33c64f2939f04fe33c4203924e907f27949cf916b107d33c66238995186227949cf8c7d22ee4b242ef4a2788223a7a41fc22518fa27949cf8c47132a30c48eb899f10ae26744b380611c2a20fc76487b30b8619d467884111d3611c402b804f07c6062c5134cf198fa27949cf8c47132a30c48eb899f10ae33c441f8ec90f6624242ef829b17663a6c463815f1f0d279e26889e6a3130c4c0e7516d8cc23ada62cc66323c9311e4f2939f22d61fda36dcc59188d0b1636d82c50dad2eae2088baaa2d70e3c2384c5998b209fa6e2c3990ea9316639f8ec900c200bc6e28c58a2cb0d247c8c00106ed37165fd8c99814a23da62ccda10c2211c260ec829198527966e28c99183a4ebc4f28ec91056018439f8c591a8a1fec3aa80a504fd31666e28c5919a9371660e93af14ee3b2264ccec9183a37c49d74c598bfe11c24f2cc1d275e018462c46e9983a4ebc0308c591d9230749d7843518fa1ecc64c8da113ca40243a4875f1e1e39cc522950312661ba4671c30f039237146b94c99983a4ebc764882b00c21cfc327827f1a8a32a43fd80a51be21d5260ecc990e7e3b24030882f22d6166466b89330fee26546188c1d0c9a1fd48b6881e99af20bc1818cd6983b3b2441787f500c21cfc8b28cd50b32338c1808c1c99c73b248b28cd508e220bc7c8860d19c545b613f877b00161f827d8c7511cfa45dc6ac8d649b0b018470a8c7d0b8633c441f8e9b1b0a1e3c5b74f91a4fe462a66bc59924b531f603091d4983b32043f54be398fa2382374d12118390dde405806280c301849d7916d06ee368403093af17fa3b221bbcec900c24ebc66b8023183901863748061273e3c3c1bb8be29f0f0bbc2214be38dd201845f188210ef63b248b28cd51ffe489c6a246e98dd232666d089798c2611c2374cec919321cfc41786e906061fac2cc916a8dd301847878c990dd23e1c4bc89330fed25e60cc8ec9105e1dec39f899518622e9440f92410c9a25e40cc882f0fa2165c9e04f8799323b2439f8f871b4220bc7c887e08dd31ba413f4f879d9217e43078d451ffe3352374c73f1d923264717880b1f6235147c38ec90f461ba42709189002d3e1e0308f0f24820c5c2098da10da224cc3fb8997132a31846188ba7225a3e1a7d8c5f91b413e1e6448823107e3b243d986531d36013c82a8fb11f0d493e4059241961a3ec63a48b089f0f29143cc4c999d921bf48b5406180c2493a41fc75d0e9e2dba15acbfd0001018615a80611f623b2441f8ead06ce3e1c37d8c4788e218549d7483f81f63b2441f8a5f18ae490460e483fa75e45947d842b580c2138415a80170302479215ac06125fa100c62382b5043210a43758ec90dfe20fc37d93ae907f24cc9cf8c470fee265c4ca899f0bbe31846188857107e3224407853d17563a6a030cc4700c2368464c85ed211e492e3308663002d32667648c4700c236846b680fb01f2423c00b91910a3e09fa030cec9188e326403093ae9933183c7d84c4799323b243d1924b1a8a03ec6234c999d924ab49d787a32496351407d877b0dce0d8c1b3836908063262623cc4704fd4ab676487a32496)) (q (ReplayFast.packedGroup 6 0x204431285c901bd15ae28485250efe530c23d8b3515561bd43b88c990c16300a292d4c30dea14243b8847b0a4a2d9c64c8c031552182c599452588f62ccc5bd86110d1114265af877f16b911ee38094c288e33264400446b87323882217c5e70bd6198c9a8442d87aa31b2214c49b1dd1102637a86c686b7201c03343358efe46ba18dc06306220c8c5918a89140a29245558369080e01ec83789af073e364c57c94ed1166040c5a991951a550c3619f81e5187e0cf2185c0d100123ad2184c4b30e1a1434284856b08f50bd6a84806284eb2abc1388ae304ea2b745658acf286e26545d38e2b12490a060f88ec484eb09c45718a930c022b5c56a827115c609d43bd8a93112618547ff8ad084e30a041388ad711262ff47c84281850200bc56b4281955e2b2c56e83a9159e36bc14082f515b620043898f9515c10bd65658aaf159e36bc1d4828115262b442ff8ad50eaa20043ff871f0fa6029456b428195ba07ec5498a5913aa28647678ad1008e17fc56a87551002379c38380e315c20bac6bf88ab18e22e9c8d3890306a60d44205840906360c64a65427581b620844dc8c9f159e4a64565427184ea0ea406d828104e22b8441089bb1bca315456d8753217d0a065658acf1b5e036c557828115b90b765e18bba85032b2c0fd8d3f101248b213ac0db155e2b2c56f827515ba50bc410427595be0ea406d8acf155e09c4570845f18aa2b6a138c3a9206509b66238b5c83db078412b4093803a09c404986830c82190c2f485e709ea43842e74093803a09c4416804d0b92173484581ed091212e4035806d29ee100489f95270bd2379c62b864d25da09b438194bd280a083c764825712aa024c1e28063197e52a2136c5c903da12242e6801d097201ac89f95271bce09c4295882d274617a43268c57196609b464e85cd01821724248828084db1984756836306ce1fe43e641ed803a173406085c9092209c441685e70bd60bd4330866300d601a40a88017250612e401081ed04ea2004136839f2162305c5e08309158226445b882eb10120b74031430987be357c1848b7b10124d5a184c4ed299a2b0a13ac0c1009a1fe413a87031bde083412990b1182e018c16f82dd86222f041e4840707020cac660843c84eb422c06093a30e3e423c23587a724660f14764827500c509c613885e70bd6198c16e82772506463216ec2710bce198c33080170bd61fec3ff801d20120e7c1ad871f05ba190c17a85cf0922423c3d38c4b13b50bd6533913f2a2d0b762e485cd24de1a6c9a0868484e31ffc1b487fb003a4394060827120120e7c62c871f24de1384372928f002e17941b3842900c60b74a8285c885bb189486d858d0ea609d2138c7ff06d21fec00e80c104e21244244904d21c652544fd806b00da14ac3818c99186a193464e82818762202476482811582434c563428196b22f2c4ab895f12ba30c446c89ad1022516c0a182dd05022b8216ec1c9065a0c3c779427181821ffc1b487fb003a1d5447b85c914861c0c27086e109be190493f913f07521494a9395350bd2005c17a8063101a09c439e873f04eb40ec117401d803a1fec3ff8c4d19860e94320927f0e3e09dc87184df0dca173c043833727fa09d213bc5e70bd6198c111d28326a212e42e7401d940e013400e85e70bd619843318683262a005c2e6928307320d24111871f04324b0451986f08447083497382cd04a6077c0ea806f095203e200ed12104460d244008369003a09dc31282dd10120d24a91912106463b242388e1513821b6c4db42ddaa46018c6ae8317178246ec7f842778b9252542e6401d844620042b984e1003a17242e684b9066e021c2a382738dee41c200ec573187620041b48349140e448431286370d06190493f85e90972038c00e85cf066a0cdc0439285085e09cc0318d5d101a0c2c39f8309061a0b7413b9178861b326c57c430995ce00d48f042dd84ee378c8b84277806a205a111ca07009a1fe413b93150b9e23dc2e485e924fe00741118c5906121c7c96e84df0dca005c16e8087085209d2184d50b064a08341049486844723dc3209279140e17a400e80e324fe1fe4890804d250a023c046842f05ba1c7c60b84e513c6077c01080630446094c18687af0612024c39e430daa46530c5e08375177a3d1a16ed27f09be1b94043827304e909de890849121c6122403686410a8e153c2e68c99010e33c432686610cc6179427280171cf21c0c37086e5061a10b44048277257e3b2416e81bd0806436c65286bc885b10b44a8880c99e3281c89085e926c21a4a66acabd163229fc5774961a9862af458c8b5b05d62bbc5ae867b12c2383262ecc5d15ce2ac457a8af72956473c9ce4c5d99aa4fdc206940f26d2317266ad4c31b8e32ac4dc87431b26363c5908b751bb22b12666c80916b932a62768b5a993b018c03d822e99030c3c2069045174100fe5678add159636bc01f4c47a93e2af261ac06f24fe1a442a385c894670b6ca56491b91c2259c9d68b5c8da71d4c8f8459d8332005a27bcd130b3911063698a9306f22b2a1dfcaa1019a2cea140cacd0b92124440487530f661ac452c89d520022b7c07a906b0db644f44bf9058845f42c456d8ae10ea60efc8678a33045e00044168e1d0ffe2a4c56883690502182c56942818c4a0ec42e485cd19be03041408fa6845f) (ReplayFast.packedGroup 6 0x363400d811d00363d4c416815796762a843038b56823b00bc405811d00c5053640490a4823b11ec70e4101a45a365a00dc70d009604049d1811d1ea620dc2bc814d01ba41dc36488091346006c031935725f2074c3bd807b08162b3a0a6c11d0202012c0a6802f15ae2d7c58c826d16b5047608093a3023a055c405819796922cec2fa8aa082af00d403186ef26ad047640381011012018c03d8ad68203012c38683491eca040401a811d005e202c0a680631aba39544dc89b7137a364c630885702aa4d6c1e78e97087a0bac562415595562c8c57c8d4b16a50476080870d0692012c08e814d05ae2d7a0a6c70d1eed0476386834916be04047e88673006a13ac08e94e5104226dc4dd8c611bca2af45a489f116ba19543a18b1905d640c43df411d82021c341a494a926b62d7455e89bb1bca00d43a18d7c8203012c2b781011e964daa080c70d069215bc7b288090202077436486f71dc639441ab81970dc61c340ee86c9100e1b2c010806323de1a4c39d864d1bda394c0f889b91b261db457741018e1a0d244048d5d00c6012c2bc856f1d9e201c7af84d309b2135c0a68155068204040f2806f023a005c3d382d51bda074c0f8873f1eca2c649cb8aee82ab0cdc0698ee30d91040602585791eca0d040f2806f2876038c0808171011a055c10d862524d21deca7989b9136e364c6308f4718e62b9a0a6c3c70666055436586c923de1cfc771814d0d26193464245798b2a12c4286456f901241dc38686c90d8e07940ee87af0962012c3db856f0e7a074c2b4850a8adf15e42b7850a8f5f00bc4fb880900c61ebc3db873d0ef60b6416d900d29e626e44de8d9310ae33546cd47b780c600bc12f8ff304fa40347b28d5d0f9a1edc5af47cd956a2b9c58f898d1ead1ede1e78abd05d642248c292808037006c2f347af8f5e274a377c9e51a76102a371cf5f0dde3d0439d86e28eb71c1c0868e7a8cd3201c78d461f874620da2c6cc550246362c1d442238bce17ac0bf82228a4b06649e044a39012018a23dc82d0001102e2038de100f626f455788571ee910264048c5c8637189481c42d7805e258203bc40d00ee4faa11fc82d1da106167a98ecf106e0e9c0258308821320dc48e4035806a300c084818520022dec11f8af90cd22aac1b7830f019a018c9e9947b085a104c4698234847f04240c28b7b29861dec33493572846096c5af418582122deca61877b030a08fc6f681f105ae3f543348aab15f20dd494b806326aa0c5c9cb83cf1b2608d216bc77b298611ec11f8ded03e204240c28af9006a2aac62983a31ff22fa494d8ac704360de404692e505ae067c23683c707d639dc03189ab062e104c6c9834c847f04240c2823f006a3f5c23d866904e72dec34f80632192314c794423f806a300c08494c324ce4a1c3058aaa830b11ec1a4403582122aac23d80351faa317c7fc81850bf62d4a0c2c47b298600d47ea8c5f1ff2042455584590b1900d608494c308f61dec21a823f200220043fd8837006a2d4c9b18c4f140e024c7a089390d8213845e38edf139e13dc2e38273010d00d6084823f200211ec1a48af9155603a4284880b086a530c23d87fb106e23dc084823f20020d2494b8af910020da45bd8063079e3d1c01a8d931a8624044dc8fd7087e394c47c9275096a061432684a2847f10d4084847b100219a418d41098efe530c11f8109233a2b12084c47b047e0d2423d877f0a4a2d9c11f8c531faa1a241c5810918062a145008a450f0e1e2457b940f0812364c20588ff18c2482c64a861f0f6e277a30fc0e716ba3d1c1bb440b88f61dfc2928b67047e314c7ea8af714fe19a4031440987160bac480897308162e6211fc10918061dfc2928b670d121e1c3c49001019a2d74405806313a208fc7ea84091d92091c81d8385158910264168ed1247108fe18880cd0702439c81d8cb911fe1022084c77f0a4a2d9c3448a851402291423d8c5f1faa20041b4823f0212400430f89b110ae1d6c91a840d1d1634043dac103261d1d6e3bf847b0a4a2d9c62f8fd50212400411f916329b619a64058508821311eca61877f0a4a2d9c62f8fd510020e9456282eb07322bdca07823f06d21a243bd86eb03e219a47648811135626c44578d9310ae35fc1a98109088519a63bf847b298614945b3880107320e945628c5f281e08fc1b48fd50d1249d449c92870e7e235465e88108ad732c46bf423f88f61dfc2928b6710020da462f8fd50b5e08fc1cc83a5281e2b14175866911fe31842b587b50eb61ede1f0902a8f6b04c41f1881328b61cfc73d475b950a280482e456b8eb215ac4094669887a15ae88e8e30847f11ec3bf852516ce20041b48c5f1faa1a243c3878920020f7c11f89b110ae10242b585088bcb10440c3930e8ad7437c060903b06ed10263db87590eb647b481f818713bd08fe3bf83df298611ec3bd8ba128b61cfc3da8f41177e10242608ded0d924a1c248823f037a2b14646804710a9149634485250c0e300a292c56b20021a243bf8525158a012c1c285e51fae28ac88e80628bcb19cca6186690b1b184494345258a4a3f5423d8cae8ad711ec2928d4d1fa914963398435106e1fec23dd4c30dea14247eb85250ee23b2423d877f15562cd42b58ee909362d1464c86111ff115ae292877f29861bd42848771014a3b244ae89ad0ad6)))) (q (q (q (ReplayFast.packedGroup 6 0xa40a0884b10ce224444088bf0616250e2dc80c9120e205c47cc415082e272ca1448179fa64fcc40b89ca91b306c47e943bd87aa0c441de915f057e06c246ac5b920b9224e237934b07fd217e5268a09173516ee38591b28a7f1c2c181839b04b90d5e14c92f70189049e1dd83c102ca3eea013c02706ae20b409387ff074e01ea1abc127048632e46308b2314d61d4c39f8b1d06ae0da4765807a86af0c8c5fa81bd0d921c3c4f24127804e090c09383571b5a2c721abc02706ae090c093882919720f54188853f156a286c1c2836d1e622b9a29fc829064646c407b832b0182437c58c4127804e0d5c65c83d50622402473981270656030486f8abd143636b45ac412786461104558836f1521009e1218cb907aa16ec0138b1b105614fc5b1885f1306407455f91b1024d217e0e48e73157d14fe2dd8243004e217c58d40278b763184535873f0a7e1c1c7bf8c6107aa2054312835719720c44013832e8a7f31841ea88150c4a29ac29e873f1d4e16ec3d983570486178c4748cb906220414393853f163a2d644fc882b12ee0a64843832f0826030457985d1014a307a29fcc6114d6041439383d5102a14f475385bb06ae090c2f18917100627c458c8867109620ac45f88811126072429f48938b5e23a465c83d50622260c197830b06de0e1457791b11579200e6308a6b0f5f201c082476586de4d1477345bb98c20f542dd86b10a02372ca2d45bb8b76015438781a08b7731841ea8fa316b1133e4038aee86af32e463083d506ae133c2dd87650f5e45a4449880316d1224e5b18c67242a2bc23d7c35718c21ac42dd83d5221d1d962dd84cf06ae31841ea8b3d0eca1ac4887476598c20f54535873f005e32e459f86f50d9206f44c18369240620ac5db45bb899e0d5c01785bb0eca436459f47658b76133c65c8c610a022d147398a9d0f5e0e1455c45bb899e0d5c0178c610eca140465c85bb105a0c441ea87fd0df61c0c5558191158d1d96267882d06ae00bc65c85bb24060c8c93b86fb0e06139a2ddc3d506220da41d3839d17ea0cac3d781bd019a2a9437a86cb0a96224a267c3570486318419183b127f62c540178cb918c20f5418885bb16463a5c26745bb90523cd41b48d1b15310d5e1218b1918c216ec3b2835691272f8401091b88f5f0f54188832b17ea0c8c50d8f9329b91d964168cb916760f541888aa1077e06441958abd06d252fa1abc243197231841ea831106ae2cec5ac8b190b7620b4550842d03222bbc7228abc8b7748646c4435796b6090c1ea831109da1a744838b1916762d7c1ab853f9ce62af21abccb912b207242dd832e848723a46308ba1080e347439f8fd304be0d5c3d786b1020a224c121952918c22e843d786b1020a201c29f45ab900217341b48e868a7f1ebc21a853f0d6232e4836453f86ae0ec438a85ab17f614fa2d5c7151b9914fe1ab8715086a3c6c5a492e9209626e46c987af18c23474474840727e604e45d0853d1fa60c4484385e319720f544008369182a2fd488292c51a4e06942d54243886a0ec437d879b17923eac39e8807091a074c095806d0eca14fc16587e1060a20a49de82432432314450184e2912732e41ea831121ce21a64038aa08f5f0d5c3d98c611a3a23a420393f302722e8429e873f0622421c2f18cb907aa1ebc60a8bf50656219c0de89750ec21c9c0828fb710d216bc2dc802f1e4e2d6a434cc6117420c444748407210e347429e85e327e604e465c87af182a219c5fa8fd3114206940e7822500ba250c41fcc611a3a23a420393f302722e8429e80550ce618d23d7c43506464e8c1c0836b152a460c552435798c23474474840727e604e45d0853d1fa60c4484385e319720f541ab80290156219c4318d27114222fc43f888b0f5e21a45d1883f13060e0406885b9023201e44e58906907f069441f81ce90d32d148738aaa907f347409c8323076208949ab93eb0362205e03c81188f5f31845d08d1d0a7a23a420393f302720c4484385e307aa32e47e990ad06af0cac197837f070200ac0d28aab10ce2e8c1ab45e38bc629943d78a6d197231841ea83111a3a18942e680c106560e0452845e38bc62a3465c883f1056205c5fa8e7314aa07247a68a7c90ab17fc528483f98c22a241ea8e97127629d240bc82b107e01548d88816907f402440bca5d06de29423e9c80714e91f3639f8a6a8bc729d42f18c6114d6201c41f45e38f5e29b465c8c6107aa0c4453a8a6b102a1cfc31285cd01820cbc0de85e28f5f32e453a87af151a1f340668a508f9b0f54188832b14a216bc0178385085a29543dbd4bd14b91ebe3068a50818b1acc0624781900e02fa3b6c73f1b791cee1e78dc2861b171c18647378de6002a377c6ff00151b8e5cf8c0f02fe03f22bccc270f8515be36389cf0ee911f618e88c286af22840e743418d3e219c43188bf108211f48d787370f0209a2139cde1179a3232136c74f1f610546156815100dd086e4038034832f047410d87010692499c0cb8b7116be202c4038272832f09b401a88070436499c0cb426d84360474933826d0e020d241a094e9163226ec6f28b590ea635f455e43419eca202c0318d5d29e626dc4de8c6110ae4d6c36983cf268d086e017821b16bd0b5e4348797081e301a10dc11d005e086a136c11d1a9a1c0401794a0843732a45ac411d8036) (ReplayFast.packedGroup 6 0xe8c890880107821c0453447658fa6008c5448765130e215c532838b203624241e38d570e6d1d963d9803521711cde2068a5c8e430e4452846ef870629c43598a69121e29e41fc8a748d67185452845b994c2160e4058a748a831e6c403873d0a8249e47d544f38fee30847f443d3901229821e0ca790c2229421c1c60114a108d686182ec83af002484c41a583321a3c3ce942483230e844e2416780de49fc63f41658d8e1b2425a81d703c23db40374127900e12fa03cc837287d0026004807918c20f54058881519720c8c9708f2500aa0f042c1400980f231841ea80b1102a32e4112800907a604661c48383153100266308a6b07aa205429e8127053200ac2f188e90622212c1ab8891001101e66308027016229ac1ea88150a7a049c14c802b04c2178c4748311149a2c942038fd327e6069409c88671096349c4ba89410232241c7cd8079044a20fa08cc2990d661cb43b04009920e01e400481a509e60eea03cc12718c229ac14c83d5102a14f42f1802b10ce22fc431889f109622444748311039e350caa180b5023201e40b288d88163098401380b116fe2aac306816681630644058823515420c2e3098b56846b0644013805518c229ac39f8127037a1bbc364880282cf318453583d5102a14f409382990056178c65c831107123a74309905c81633184013819114d60f5440a853d024e1cfc01581bd0bc60c445568b6116d61cdc8b48ea7168e08d456483570606241c0588afb0736097402686cf21f64eba058c1270056318453583d5102a14f414c85e31096224401388e906460ec472b80b5023202c40b38764846b0c8c11280008323009c3908aad046a009c1ea8cb9062206441c2832b0182443211ac0270e422ab411a85b906460ec4564830b15f60dbc3d7430b905e0e6c18547af98c20f5418885e3004e049c2dc82350e4232e45568e9d1b060cac0668b4711d22bec72b84131fa60a2c3d790ad10311ebe5648303105e06f439f91b319ae013412b91ff02b21ebc3ae86c916e51ebe015902c8e4308d42dc8673197231841ea83b1102a0f04390858387a6160a390c82f06460da4a6a830b1fdd160e18885e3024e00ac63083d5102a29ac29e8357120e0a643398cb911aa0caa1e0c12718c229ac14c83d5102a14f401582610bc632e41889125070e0cac1e9897711aa0f0211ac673024e00ac13085e3197231841ea83110e4229ac40a853d0532160c8928f05070e0f4c3fb8977193e08d22c1c0270b062a443778aa08b0718342c14721824e009c3d745b98ce6049c01387210b721ebe5b087378e6e1bbca338b728b73009c6308a6b0f5e16e22c1c12718c229ac14c83d5102a14f401585e319720c441c485828f5f1cdc3d747218b2620bc63083d514d6205439f86250fc215ec34845b9824e3184535829907aa205429e802b0bc632e41888aa1071218342c1430b8606334423a88930332335c00b804d09fd0a3e2c98ebd0fd23afc02c89c8824f32e418883d5065e00a413085e311d2318453588150a7a050418586b10b720a3c42589771122241c396812687833184535802711d20c4448380070e5a3f4a147ccb906220f546308a6b051e3d143a8839390d22aa2147ccb906220f5419788e918c229ac14783c10156421c0b288150282260c1c983891e910e4e65c831107aa0cbc4748c6114d60a3c1e080ab210e20540a08983004e2d1c20984070e42034443e88e5000e0e4a390c8bb18c229ac39f830b004e1d445be8fbf062223a48438407164a104c57d841519720f54197828f078202ac08981650b7203044c183690bc60e140268ac90a7e1c2c9de81d70d8e13fc5bc84ad120e1aa4353885f2876155402080168b7332e418883d5065e318440a814114d6260c01385e311d216e405787210ea20a3c84383c102ca0464447887f01a20e2487e4721815e16e40a086250a7a0304014884b110203441c4903c861732e418883d5065e318440a814114d600a44c18027020a0c2c2dc80af0e4203441c490fa902f363c36f472198c20f5440a8a6b0a7a178c474831110f62204445884b051e421c279c3c1082e0462185ccb906220f541978c61102a0504535853d0052260c01385e3120e0c2c1c480c3149a2dcc88d872086170c444838c6114d604143938cb907aa0cbc40a81410a7a22ec014898304c2009c2f188e906460c2c5b98a3d12ee0e1ca5b828f210e3fbc9de83c116da02ac35486a7108a212444888bf11f10c2e63083d5102a0504535853d0052178c4748311122e13cc42588671122220445f830b102e550a45dc26107aa32e44c1802716fe0ef61c48aaa84c322ec2d78c6107aa2054535853d1d32178c65c83231286254401583bd044a0e1c00083d304c10ef64a1895118c229ac3a983d5102a3a6474b88e90779250e1d8832318c2009c3d9930116c122ee63085e3004e22ec50487b3168e466c45b888b00660f5440a8a6b11d232e4188800512aa250c19748bb98c21ecc53587531d320f5474b881511d2254400283bd92aa04e48af83bd034a459c45d495580563184535875307aa205429e8e991d2e178c47483111096219c1ab8891114222fc48381cf077a02d40d29546902f318401983d5102a29ac47483110b720324483811902ca205a4a8cc6107aa2054535853d1d323a5c2f188e919720c444c1832f0712)) (q (ReplayFast.packedGroup 6 0x9c4db4071974a558440f40539b120f544d588d31e890146a74880b29e5013e365848917c1007e00f8a55012e2a3402783a514b20e7c52e830f14a20da404d8a6507be1d9448088ff11a6318419590e7018229b42e686251a39013e04d8097151a007c52a911f0486025c546807100e6014403a804f00a602647c6801f14aa20a45448ecb09da21e2121c0970ffe2a3204dc01f14aa025c54683a7013639cc544409b812e2a34038807300a201d4027805301323e3400f8a5509da3b2c53e4099803e295404b8a8d0e06026461d8a588133007c52a8097151a1edc00f8a55012e2a3404d8097151a0264206836b261e23fc12185b884630dac46d409b891e299204bc2310fee26545d38583013607c404b8a5d046247ac5304205932e26546308c311026348441041478b263afc348409d80123fc204dc279003e295404d8a81013a29e42fc8c0114e102761028a89013a1dec1188146840b007c52a809b15021c1410287a30dd5081600f8a5501362a043828383105e299462082048707166404e877b040a29940cc8a510c021a643318a70840b025c52e8231081a24247ad8820813b007c52a809b15024b5c1c1409b8136299404b8a5d081a169204dc2310136027410284f31511081611887f7003e29544cb899518c230c44878a79105e010c66b85990ef61cfc4088205103d1ace3bd80428b4b025c52e82312532324c48444f38f0630a43fb409789e6299404b8a590462169411887f68b4b267c42b876489e7007c52a839b121e29e427985a507070e0c53845a5803e29541b0835f1b6a03ec2bcc20d1df6521a279c09714b208c420f8a610817002467a43d38fee1d4c2bc4111872e4c0a04bc01f14aa0e5c118809701322944309860d0c2a180453c8a6d14d229c462c916d002e37bc973820d0806334461e8a6501c624244808887022203042e6833f25160cf2118c23114a2184c53c43c18e864e6a1d9c82f0606265c4ca8c611862208440f8403182206e42378199078e1e7440986e905a31c2c6704231846229941c78a50846308c413cc6b314d108c6528801f14aa0e243068a5914da3284045401f803e2a34390807100e6014403a804f00a608c47c6827914ea1e2c49d427994a2007c546860114e22944038807300a201d4027805304623e3404d8097003e2a343fb899d18e208e40fd8a5d196a19340f8896709e606f430a85e70bd229a426084d109aa03ec6b280f90e5e2a1413c81ba828f429c85c401f828e296400f8a8900e201cc0288075009e014c1188f8d0136025c16888af076644845328783217225f4618882114a2100c206838b14ba169411c43b385a222bc1e0801f151201c4039805100ea013c02982311f1a13b453e8ecf07650f060a38a5900e201cc0288075009e014c1188f8d0136025c1b48399047207ec52e43b3878229a2168c01f151201c4039805100ea013c02982311f1a026c04e82d0828f007c544807100e6014403a804f00a608c47c6809b013a051c168c9811385051e038807300a201d4027805304623e3400f8a89028e22bc39b8a690646089452883850c2229e47b8949f07be1e0c542840b07a5051e00f8a89028e29f438682d1037a0ecc4c08987115e215c39b8a5d1d9e0da41ce8a650ecb0f7c80d43b39512026c04e8d9f0f850b4600f8a89028e29f4386809b013a1efc45688af1176260453087c1101200d20a3c07100e6014403a804f00a608c47c6809b013a07243a983b3190d007e00f8a65028e0b4239bc07100e6014403a804f00a608c47c6809b012e0db4a1642d194ee01c4039805100ea013c02982311f1a522452e81fb14b20c3c1b6882b0136025c534823911562fc45d3835101c6215453885eb0ff613043838cd910f1051e00f8df114c9007e00f838b14a1007e3b28a59046208943d7901b12120f1c1e7840314c21cdc6ab8feb201a31d40da821d1352549c16883c51016051c00f47af8eca1ebc48047bd873246823d7c8af110e2964038807300a201d4027805304623e3404d809701323fa411c81bd03e207ec52e839917fe0cfc07180c1022229423b2c22506460dfc1ef901b120222bc85e8765150a0f7c1bf901b120222bc7aa81bd1fd11d961ef837f20362404457807100e601d402780530f5e1cfc71c87071efe3fa2377c82b1e69178e25285c8885f137c21743b392b25162118c05100a601c40398075009e08c443c83b3151a178c0de87d313be47644af80f30e423fa21d9c7d300a2014c038807300ea013c11888790bc606f41d9805100ea014c039804f00e2277c7f488ad12b247621d9c05100ea014c039804f00e21f4c4ef823110f2178c0de809b013a455437d8a89006a1d043de83b3130108c62f181bd0fa61d9454686f504622a2401a86ef0f7f45547f442318eca2a345fe8765151a200c2f181bd024629643df82309007048c52c836906fe480c4158a64846329e404d8097046207c46f6877b024629646c58a6507be406c47f88fd18c230c47598d1c8f7f22b401385b88ecb178c0de872109e51bbe99190b88bc71d9454686ef14b20e1c3fb85e3132d1d963e986ef14b2014403a805300e6013c03889df0eca1ebc5328d8b0fa6026c04e8a89006a1efc4bf85e38bc616e23d7c3df06fe45bc80d476580ea01cc0388053009e1cfc7a78e388ddf1bbc5468a510eca) (ReplayFast.packedGroup 6 0x19241af429fa4fe173213cd52b1621090e58e91d9164108de38b850284630e8494d4125882632b2087c2c9053d00f66fb86988077079418686cc806f198496e400b806e293401d8a31007a28e4508800b0c2a28a2005c00b14820fe451a403d806e120a01dc03704f100e61cd8bd4806f043c01b8ba70016290411b8a290e0200ec01c8a0317fa317c1b48a49144a00f451e8753024a2854a668a190692360450e403d846e28a401e9029146900f601e8231146100de0058a41046e28a43808037144a317c0874231945a17d4508410f807a090c5184037807a28c4121831b143a22ac0058a41046e28a401d80370ce608c450c8bfd19163b5c0878a488463007c20688cf11fa269401c89bf1a3a2e84187836b07be08c409f829b0a7a0cac2df905c863726940058a41046e28a4380831b091e0d24a5e8a19251a04745d08a490ea628f2247c31b145a00f451885ef14710c6e0058a41046e28a4380803d14624b441a48a1114320c6c2fd8a38863708dc5148a15134a4a3452494cd1a3a0c6c51e4237807a28c42ff8a10821f35fc50a403d801629040878e1d1452284411b8a11001629040878e1d145200f466280930c2228e21c1c7030ff508de3058a2c821f00f40058a41021e292451a82370f02285211bc82b144a00f451e800b1482008c50c8a351b9e201c63e410f8f66002c5208237144a09445148a35100e00f451e87530f66043c51c8a45006a2ed434f87d512fe1b6c51642518e02116211bc7b3021e058e21a8836821f00f451e800b148220a44168a49144a1d4c0928a15299a043c50c8701003a28a41c18a2c824b002c5208039297a467450e8e091431043e01e8a3d007600dc01c94cd14320d2476a8a1d1afe103483288aa807b002c52086f5007a04940878399073a285450c8a2502c608dc51c882918b214a452489491d5a1bac1b3877b25f645d43a18a44846f002c5208a110dea03743088a2882c7002c48e8a40824b28d450e803d06d2002c520803b0072058c1d181251016463a0b1c03d06d2286496288dd004e0dda092c123043500f6855800b8016094401d803d024a1a7451e81630dba1e0c7a68a48824b170c4b480f302c608dc09282370b8625a4471800b091e0da41cf92c4891f002c12887fe846f002c1288a19046e0e943ff4237801628642e1896904a2285411b8cc3143908de0058a1111c603cc01d803700720de41a88353046e0c5c0de849c82c725a447180f30016094401d80370072058c50c925d142a123c11b81bd198628741a88353062e12760318ecd081a2892247c2511086002a0b1c16312d10e0e3058a1082c7238c079800b04a200ec01b87fb0ffe1c1c3878369149228549628d7f073a2892005ca4d00162874508837d0b05002e01d803d1422002c50a83910706286430986150c1a28e45148a2d02c638d451e4163940e12cc81c86c10c4a07940b1438394220e44508860d145a1854514803b007a38d43fb8a3d132e267481c8c6112ce18946c484a28017284401d803d001628641c48e35147a18543068a2909f228b2005c383001628c401d803d0c26185451c8a29022245b451e92ff1c6a0e3c5124383872e002c518836125ce36d407d801701f2136c30985e70cc228e2128c00b146200ec01c8251149a123c50c8513070616e451e878309e612744b4896706d2238c4dd8821103e100c32686df142a30bc5108355143a31249738db501f6521a36fc391142116e627683838a2609445268a49105e0e0c51c45a5874230b438581e307ee282a289ca2504a229342898251149a00ec01e87f7133a259c6518a45100e28d22c1c03b00721fdc4ce899512ce2e9c94985c28a270e3c508448f84a229342478389142113e6388927a89e700ec01e9328894713cc510449d84a2293401d803d0f06144c3fb448f891e265c00484a31441123e12887f71499120e52683838c262842128c483147a09442768a4884a309442418a3d105620a4512803b006e00f466c896901e6238c9a48851142a4ba450e4251890628f401d803d14320e0c524882b144a123c3c58a4519b21b4401d803912d2259c47189bb1012288482583550c9a28d450e82510691123e34e803b007a1b7c4b389bb1bc213e21c1c3830907123c241849d08f613e224eca19142a28941bf849d14921c1c5fd800109f3128c03144f39946202452244a3901628d224ec03b006e00f43c186dd179e35fa247c483142a00ec01b803d091e28e4414882d149228943c186dd12d203cc6bf838b1421123e3688a35005e284424794710ff24f1495293cb09f1123e01d8039007a20041a4836907462874512840d06a623846c989671202328c83a84a31489120e2418cfb1431120e3688483005e28d2241c70f007220048c1861d06d228749628a25061e375c46e83df0c4a32e42d5400b946a002c13cca4d0c022842005c00b0da200bc121863717f6292450884ed147a40e42ff8a28848728e42fd8a1080171b4401d803d001629341218a3d0d3a33644b18959090629243898a290be228b451a849d11ee09e2241c243070713b451e4243801629343868a29048609e62fb8a388487002c526870d145217c45168c051469049650a90c7070a2842005c6d10fea002c51a409b824a50ea04cc78b049e120c90d409796362da455f92911afd01d688c8ad880e7))) (q (q (ReplayFast.packedGroup 6 0x2d7c5ae8035086e42d212cc15718aa006455e82c710522d7c175839915ae2e844d689b11bca215c829806316be20245ae80350cf5055e5508b5702ae096499583cc84b3055c550801904b22d6c000806315ae20245ae8b5705221cfc5d089ab134a363c6188fad050a2d22148c2c716ae10d441b8fbf079909665ad8435058e20dc3838b5706922bbca72894b1692006455e81fb071609646c98d8f1c560d4c03180e3101217ac5ae84c11945096600c8abd071624044dc907522ee3334031415b83c61c3c1d2825904ba0b2c0ad89eb1aae404a00cc01916760a44a884019a3060a44026801915ae4674799401995422bbc1ba843529ca27c41878019169241144514291886a27c45508cfb15ae0e0448d8aef29ca0c3c44288ab05220efa48dc39f1d9d0b1e51e891b163224745ad8a4515420dd42068783104226e46c98d8f058e2af492e8a1715ad29165778e45157a246c58c8f4d16be24746618b5b15ae527c666909c94832d745ab8b5f006a1d0c6aa491b923628f67a68b5e923732ec5208ad71da23d4c48e8abd20122bbc1b68a3d15ae3b4455e8aa1070a24745ad900915de07ec59595130bfe2d243aa8de701c6202448d8d7694832d5c5508f53079928f603183170826087a453c721114e080251cd3e5272128d6a6986c89463386425a808a945b0de45dd4a2986f222cc6ca8fa8944b159c2dc4a219ffe2e7c60786fd0f4241e2485c90b0e5d2876939808694372d945538ac3288e2c7a50ccd931165187e62a861f123928565c28de694234d3477345778aee4a124fbcea50416083c77d801713c749642f44853959e214c56849df8bd22ffc63a85eb030248fa4e9c98112fa363c618828493a303e48d449cb810e26a493942238a9a438c11149c98c9a179c9c949c3923e16e216ec2dd27592706201824e937f021c2e649af969a2c5c55d845f16a115ae7b28b69165a38a45518b1b157e011c2b5499b875220024c3c3390ba116a62d48ad492ab2a8c5a58af101d253aa494c5e9247a13d2488c3a71d9e0134768919d08c63cca0f6c2ab03d9232e1058fe08cfb1c2c2b4c3972535157ea7093dc864b082419244f181b24ad4037443999ee1e8c9228016868f1c2436741ab896a154a001c2ed0d4a1e0c0d583471aea000c4b7886d1b1e25fc89a4347937226ec6c78de522690bb6352878322f6207c4dc89b71b1e21b436b855f1de106ae3c182ed09e235d4001897110da26b44bf881120221ee2001c2b7087205b439088a70dd2249c39787831de247cc00189ab135a363c64f8de51a5a1fdc3dd8347035608ac1004003902620440a1828d0a5e16fc001851489e326dc4dd8c6110da37944088ef10f7214bc33e858a85db10e415b8783125224b42b487131196207c65a92bd281210444db822b18c221b41768813051a47ca21cc2b70d4a1e0c4108cab049e32b490d89b9136e26ec297855f1b1e31844368de51a5a204c8f987bb0f7219f41468439045613c4a2645698d4a2444389816d0cae093c04c84cc856f1a943c182b7137642d486182bf12aa19ea15bc7831bca259c3dd82b71a5911a686187ba854718dc15185270ad2023c348869308d249ba151c6370545260e403896d806a25b20e2c1c507ca266a0c8c1d5032125de14b897582861eda4b9c105102125b69f78b7c92cb350c5b9496184f2230a4afce691d591d3e3a8874f0b7125569f6897e92a3249c1ec805c929f3c7c564930d15f5252e2fd8b569293061408e43dd87ba4ea2080c10100c5250e3878daa92830e8c2749017032d24ee38985b8921f26e43f7896492132b0c2768ac086af0fb4237401f803e0d5a1a0c01f12ed002e00f800b0681017e005801f00bd23e600f903684db007c13648f18016007c89448e58016338a24ac01f001612522b3c01f0016159a46dc00b1ae52366005801f1889235600f800b24a122ee005801f1a1522ae00f800b12d9228e005801f17390f2e00f83ca813f007c04f4893803e002c7d248918016007c698488f8016007ca6540ed8016007c07648878016007c88548858016007c74548818016007c4d744fb803e13ea170c00b003e0b823d5c01f0f55006600f800b003104ce005801f026521f600f953090f7007c8cd4875803e515a265c01f099521be00f8e8c90d7002c00f937a90d3002c6fc4867803e002c4a54865803e44f2041c01f01051c76005871c90c7002c00f894e908f007c0058846876f002c00f83b690bf007c00588f090ab007c00591968f33007c00587989097007c005906e9093002c88d48458016007c4514843803e4aa2420c00b22a500c6005801f0061206e005881a907f002c00f8c76907b007c87a4839803e356240cc00b1fed20560058f9a9007002c7fe47d580163f3a3e9c00b003e41ea3dfc01f00163cea3dbc01f20b91ebe005801f1109003e005800e8f03002c41e47658016210239bc00b10711cbe005801f17311c86005801f10dd1c4e00f800b10d51ba6005801f10e91b7e005801f10c901fe005801f00fd192600f884a8bdf007c433405d803e01722e1c01f10c516fe00f8bb28b73007c69345a98bf62a4a2c1c3790a272b0c56084ed158d13ce58d864f162d128e6c785ff1bbe2a9224ec3a30001123e5578ab5004e4c72241c5a910210c6e0308dbc83a71cf42a181d2861b1bf48ed42c986c6) (ReplayFast.packedGroup 6 0x364c4aa864f2232285c54f44cb957e193c55d43cd88d61c9c01a83e100c60f3492484f288d719a4a5a43e19016002a1e6c3cd16d21d0c3348b66879b38fc3a1864f0cd22d421bfc64d06fe3c6c32783cd1c7e0f843a1875316a24dd437a880900210f8671f864f1e3613cc3268e3b00c60044381870115762ca41758d52879b3c6c32686fb0a590dfe71d84f30c9a018c78d80110df61c0c9c98abf08b64082113cb9f09b2199c11342e3a772275c7f68b510c022aa2077c77b19b500662f788c8801b135c2c8850a8017002c03180ef157a00645ac89f1079a2c64a8c800d15ae0724188837f1155003612c8b5701de0b8c5af83cd251a2c640058063157a00645ac8bfd16b61a741f08b3b183a2bbc0069193086e1304320827687c30b8c5af825916ae2a84946950e879b0b8c21a8b5f0016018c12c8b5701de2af400c8b5917fa44848048b5b15ae2bbc1ea827e85c71ecc12c8b57079a448417143cd801603bc84e42e39542002c03180ef157a00645ac8b192a320e2c1e78094858f1e24741427f83920c3c1b683291c2632e43af88da838350942c985970a4a005a005c809001502563a99172801b2d2412c8b57251a3d72005c25916ae003456b800b22422c62005c00d15ae00645ac8b5d0d3e09fc1d8825916ae03bc55e89f1012a2d6c5fe8b5f006a0bac8358d7d1b6e26044bf83e107c6374c630886d022e476440883990382213457789750aca002a006c01904fe2d740778abd16b2113c4ae89ad001a2e8458c400d80322d640778abd04b22d5c0068b5f089e255c5f88bfd16b638346968aef03e20e748ee400d80322d641d880ef157a27c43bf8ddd14e6255c4ae895912d626b44bf8bdf066a375474b867b21de14bc1f382e30aae16e445b891f04d2003428a42598ce603bc163806300022a8400c8b5904b22d7c0118b5b058e018c0778abd13e20f3458c944712260b5c1c593370ca2194c231c62d0c5e24ea1e6c2591be22d7a163c2c704b22d7c5508a7707990b1e00c8b5901de2af458c82c715ae202413f8dce858f2c6412c8b5f00462d6c666809581de2af400c8b590f1611ac04a8aee84b319cc00c8b590f6613b45ad8259106e387472e425981de1ecc12c909d04b22b5c00c8b5909da2d6c07787b3157a0b1c1288b4910122d741fdd387089d0b1e7cf8b3b16562024163425980322d642768b5b074609621c1c7870e5d0b1e00c8b590ea61ecc3398b5d14821a7c36d897e84b32a8450183cc82c72024a8c40ef84b2058c90c82c716b603bc1638b5b0706467456b438396320e0c5af801916b209640b18ba31362215c4d28c311356234c1ef82c716b62cec8318aa1070231b42f28aef07f617d4926840311e10e0e1638b5b04b2058c90c882907050b1e12c816324322cec00c8b5913e213b45af8715105235c45508ad7019a39cc4028b19073e0b1a12ccaa104b233942318b2a886f172450a85cc84b3096456b83a5086e118e30881d084b3074433981630c4a27c42e680c104b22d6c2318b5f10562c6497482c7910a2bba12cc9f1297a456457783a7110a2c620e8c01916b22d5c0e88829105a2d7c58c875309da2d6c8ce94bd15ae2bbca7283df1fb638245f380e7249a23c20e8c01916b227c467287ff0ff62cac1d3839f074a1c543818b1915de2b5c0498b5b061e2d247fa84c70995058e00c8b5904b22cec1638ad702c633945958aa103a22d7c2c7870316b6181c5ab80930ffe2d243c183a7073e377c57794e51a11181e0b18aa119ca0f322c7c1630ff507460b187150ff5058e1638ad702c620ac4148b1916ae0f7c68e89b110ae2a8476392e929c9058e5af8019058e2b5c5ac89f10ea6163c5ad8703154207444d8885702c62d5c62f8b19297a0e0457794e5110a1ed470441639542058c58c83a70c2210da0b1c67302c5163e5af8463803213b45ac44379cd62caa163cb91074a00645ac82c716bd096612c8aa0858f13b48ac8b5a84b309641638ad6877f49f441042c78c16322c595425980322d644f880cd0c16181c5958b5709d22c644428aef171e52f4414949316b5074600c8b591b3a2d7a00cc019163218740e882c700322c64416815b24322d5c4158b5f023a2cac2c4880916ba00d42c7421f87463b3c387804d08c651948a641d182b62cec1638019163220b45ab81d107463b3c7cc41d180322c6430e82c700323f9c58c415b858e006458c882b105a06145958fe516ad055e5fc804d02b5006600c8abd058e27c4550838b02ae20a45af82eb04b22d6c3c181d1249a208440f821f18e222bc4818981207e35f43e090590eb216fc40d421f9542006455e82c7086a055c12c82911656011c4148b5f16b61e0c0e8882108060e2c10f8c8d1afe06f40f8900d06be2b5c3fc8d9f22e90a46414801b9f12006a0e8c2c7086a006455e8aa10716055c4148b5f04b2087c5ad878305d627c44dc89bb137a22bc6c78de510ae36a46be90590cf640fc3ac8b5d0bde228482f82c710522d7c3588ad703a20e646468ecf1655087e5ad8783157a2bbca7281fb043e243c410425980320b1c0ab88291542096459d811d2a1d096637a82c702ae20a45af8019086a315414886c9177e24e40de83a91eb20964404874316b90a460ab8c550dea006455e82c710522d7c17584350e7e0964a7283a905220b2e50392008523)) (q (ReplayFast.packedGroup 6 0x202c659865b233a018c2f392dd100e137c01a8197035e26ac4dc945b174a0f1c6f180f91fd648f467c41af820a038c099806700a216bc6e98d931fba06f48ef836907323d1c7614197820a2c74a308b70823b04cc08e8b53045e2c5a08ec00b026606bc591804f16e204744058063100e101c0828196835f01440d7800b101617c486a41af809e06bc58e822f8016013c09980510b5e202c1ad8063100e041401a9460835f1d4c005880b023a018c403819780ce0e640998035104249244db81171641055e58b8b4d15da2aec1e78373012902a6054834e823b002c08e8607009e04cc40580631aba201c0828035097e26bc9248f650b46401208ec04f026616bc5b88b5f1016432434f90b2809f019c028811d0b621bd42d7813302ae41447af804f03ca181c0cb800b0dea201c659865b2105065e02887da823b019c1cc8c550b6103865fe82d480cf002c08e806701c2014430381970016202c03181af26ae402411793a3100e041401a903b28c23f8a0cbc0e10b5e14b2033c60700ce20b42d7819718d60b520cbc133032e01ec2b24197952601443058ad08267002c08ec5af0c0e2ff40174067899603842d78607001600bc405806700c609d41d4807b254e48aa070c00b00a216bc303802f10161bd403180e121b20474099879f042e3de47bd84891e821dec0cb8027136e378474041978b5e2b445258ad48267181c2d7802f0dea014486c80e11016018c403865b0bce2fec0279357006a01ec74981bd10a6123a08ec6070b5e00bc86c80e11016018c37a8bfb00f609c2070c6070b5e00bc37a8bfb0b5e202c303823f25f2018c403802f006a03844db92db29e50386630802727a101462d78607026636b408e80fd25a2065c005880b01c2018c10d8051137226dc6c98027159e2b545498d4b159504ce303928d0c0e16bc28585af032e0f84031871525f204cc8588adb15c22b3c380840710020da404a800b06b62aba099c5af032e0f8438a92f900c61e943da8027136e23fc30386730ff2305c5528a99297a1d4c20380f7152a43149668c8902664c3a3fcc7b5062203343fc8bc1163a52f43a980f722a11fe643585f513d91ed65028aab10d62c8a38ac5af0c0e065c1f0882d09d21c543d2c07b00c51c5670e90b0832f322c0cb470d861e1034795458fa64a17b2084c58f02111ae64d183c48acb0f8403141238aca556a06ec0dd005e048c2d446078c0e16bc35c86bf80161eb401746b98b5e4daa341d04b163519a681982d48c0f16bc30145b18b5e0b522c7c39d18a9162e1ec87be85bb2c845918ae7163e2ad418b82dc8acb094443b452d86b6002a285c0e10015064e285819283ef1e240fb8d3e8a4b212435c44a9873a012c292809313be03ec0cf852d0bce12a4212932525fe1e947b744a981f614b42f3948b073a200460992c1287a005c07c8efd09524f74335806f054e16c2296d2fd1d5a4032058c5e70bd605fc05845258a963eba285c6df112d13ce4b684cb900e002a245ce0f1e8d11ae2c5805d12590fe630c800a879b301462f42d5805e002a114cc050015087635f80a504b108566188ba71421081e3fd88010d0619843318437002e0b5410a8f61040e0ea2070c3f9005d037638680dd01c103f63868c5f14ee18744a440d7836a0872058c0fd26a246f203ac48b0d8d01c6053822900e23c6c10986f50162353403a40b184523c6c4058063042619a406b9393296a029c05889b71f525584a5e8f1b1016018c06b807a80e301c406bc2290cd2029c78d82131016008c03190cb01ad08a633494b5014e08a41d183cd1056389c3778a6309964e54178937513de38321e6c229014e193478d807106ff0e8c40083778dea14b2038c66900e1096e4c089ab0cf6425c6ea8e97052625d2114c00b00ea19a4a5a80a71f220e9c73993930e86202c03180b114d626dc7d49561297a226c9ca4071a6ea3c6c1bb939309da4e5478d80bf296a1a7c01a8753014e00041d1825b022e0b7c4bf89b723d201c485a87d3080624848068c75042e46f423c939323d2029c1d18a0324e608a40b8909708da14541e38bd684b74e4c05383a3296a00d48e887ba849722e439740a78016092c27988371016018c053956106fe1c541e6802300ea009c46e89b710a201c40f8877b17924cc412d94b4879b029cab0880b00c613cc1e68075004e237447f89550c9e2a0a1e6c37f014e202c03184f3191601347998807296a041412d924886ff202c03180a72ac20c5c2798407049620dc26583730002008c9ca81fb1c5634fc6c98901100e1e2c61540a7814e201ca5a40a786fe132c279880b00c6101c1e7864d079a00449ca86a50f1645dc4dc89b71b1e31840048d4300ea4dd41cc8ecf17d208a48d489a9183649cc1278da90f1e27b45a580a70ca6223a1e6c37f1016018c125883714be015403a437f849620dc279880b00c6101c1e788070e2a4b4402694b5079a4e548bb89b718c200246a1837e879b0e7c38a8d150f9e2eb21bfc0751ee64dd2125c46b00160dfcab0824b09960f34279840d0a1601d401194312729142e12583231f210dfe1bf937d0496135e7c8800a84970f348d8800b079a1c9c1258213123a035a125c00b09e60f840318407079a389c393837f19ca1ff426b882122ee1dec12d93950d0250e479e824a89af5584279840d1372) (q (ReplayFast.packedGroup 6 0x7457a810f0e0e2be43c180d515620dcc7c48af72956274c6be936522422b9a0bdc10f0e0e2be400e837301aa3e2421b862515ea04044048af7239a192a087c0d50ff6200408783a908f6071a087c373003a3e240878437209a05ec94f8f1c82f70dcc0a6d2a515dd043e40087550b9e0cdc365401d86e6007437a818115d205340878a95012653fa00ec14d0302043c184808f02f6013c575820715e2198c00e8c57140e24e427b817124021b0476f86930b8e273a103c18106d905ee06a817b133506060bd80d50e0220041d4802302f60354380810f1002499c1d4417b821e05ec3808a7708b105ee184810f2a02317c416854b0df654d2087c309011e0354558820717fa2be42498199224220b42a5928f1596110486c817b03021e9457987530392283c1e38df7021e0f12103c4090f662bc406a820706b62ba450183a307f5102606a8af900460fee00081c686130dcc204814d15f203540258ab1085e152c380845914062bc457683a315960c243d28af310120fec57b442f829a2ba4217836d15e2024c247442f88122ba454a90d929fd10260a680d50812013c5758489092610bc04980370dea315400b83a9140e24e49008bc71dbe1bdc043449389122ba4247c445152912260278aeb15ce2be406a8ab114060ea493a8af3001623dc248906b208d10260a6820795e221dc1b6414d81aa013c5758207031e008c5fe814c840f03542c641c7838e018a06aca95081202fc578820715da035457c91811ce62b2c005880b15ce2b946ae8a86850f086c005420781aa2be40278aeb038e314206ac0bf08121c0c3d981a0817f10243818a9517fa317c8ac919d15f22b9c1b48acb01aa2bcc5d189b110ae179410387ad08121c0c62f919d15962a54573915906d22ff457c80d515e62e8c4d888570bca26946188aed249a1144397840917fa2be48ce8acb0e06317c57380d515e62e8c4d28c31017e00d454a88091dd648b457683df1356234c95089d91006175c46640bf8e06317ca7494f3101202fa103c3df152a2be45798ba31356234c95089a51862374c3a9804f15d62764574809315da20fc92681c323861cbc3c0880309261ad206ac409009e2bac8ce870318be2ff4995804d02ca0a1c217803713ee07b493f829f01aa081c494428788121c0c0278aeb18be46745658a9515ce45641b481650e7e2e844d888570bca269461889ab11a64cac1ef8bfd15f2089457688cb249a470c397889d050e18dc93f94e90ed600d2143c6b10b5603542e68313050e0304a21440988122bc416795230c3a33ec0cb8aca88132a5420483a71cd618445744409952a18445748c8b02b62b2a1b9c04f15d50db6574835b8c222a5217aca23202905ce2c98597105e06fc3358c0b02e6066c663949085d30e443fb4291871a07ec3fb8ba9240d0a161f1853a84ff265c1308ad684eb2a84582837d1166104c18b8dfb11e109c603f88c884b31c242598599047e14340f0804a848b3f0c5ad423fa4fe40e211ec3950b2e164c66881b883a320bc38583031a6646ca0adc19702b60c8c027911f25d20da4a94823f047a193403885e70bd21d5421b848901c615343128dd709722bbc38781d1034108f6027819702b654a4191823d137226dc4698d9318c2347431284370b9a2554060920f15d217dc576423d832e08f40318809048908fe0cb87190ff620dc974815b07be08fc038823d00c63e2440481051e6e063a11fc1970e321fec41b92e9223e0da40ad8c51101249ec0828c81031d08be0f086ce82b7065c0ad821d047e2c5c191804f162a09643d48b1b075208bc628425986464ba400082f4848718b44c4423f832e2c6c3278565047b0c8c1d88001004e4ba44db8eea845f202c12c421d9626065c58d8611153107464058c5082b72c8c0278b15032e2c6c5e08837030a2c4c2fb8b170ff61c3c02a806303a2056c2e486250811056e5e0804f162a3e040ad41d18ffe1fec10e8dc4832f0b5403b819703a22f048c1822e8477460c1488f5283a3065c03b8b1f1b5a20a48d8928d163a2ad458981c903a2132c59082430f16255c6188bf1104e377c6b2864d1d222c5a0e8c8290ffe0da48d88ab51b5a2c740e48323047607443c58a0f1642202497c423b905246c49468b13156a3cc402387ff06d236b458e81c90d3a1ecc4bc875f1012018c0138415082e22b44b1823b0c421c720e8c82923624a345898ab51b5a2c7434e8d1f12ae2fc46ef86d7162e1304a73800a832f01dc58f82d515ce065c55a836d03a21ecc6d68b1d04fe0f9447241d180ee065c16a822f1781065e03b8ae7061e0b5419182cf16462f040e880f716421d0c11e815a80ef132c03b8197059e12fca504197832e01dc0828ba1134a30c44d58d8f1ba60c8c11f928d132213b49b7423f847e347c56282852a2908fe5b782852765065e03b8105174226ac5b6908100ee12fc005407785aa065c03b81d18e1e36fc0b24077832e460c6d683df00ee2aac57c9297047d01de1ef82d51b5a065c11291831d9609c401a86730e8601dc9248a9500c6202c0e84271a46a503c554823f97ce371a117c07b00c6202c0ad41af804e54ca0cbcdad00f6018c405815b05a904ce20688ba823b013c59d4067954a22cc579405185d2444a027c04f00ce4484303404f8266019c02885af0c0e013c08e800b005e) (ReplayFast.packedGroup 6 0x46ca118aef061e1fdc4cb899d132a318465c8de518622e9c74c85330f8647f464491470eb224ea13dc2cd01422b5c005827b16c109d6073857f059a002c5b080a115ae09d413dc3030b262af400b842303ae2c1213acb5905be002c5b083d316bd039e16f800b16c2028456b89f101ce2d7c13a8b590ea61fdc4cb899d132a318465c8de518622e9c51d87bb0f86107c2ae8aef13323a641b8830f0a6644b429a893a84eb039c5af8455059a115c20180a115ae046c17e800b16c232b45ad942315de09d44dc8d931ec60c64071924b0bd109d6411864d0d31046e0058b61213a1fdc4ca8c311042202428440e781ce19341818abd0806028456b800b16c2320c79c40e788aa115c34c40bd8d3e002c5b0818f0fee265c4ac8b591a9e31844f88b5d020a25cc6a1828123b1028605e8b5f105e063c0058b6101422bbc11e87f7132e26546308c3102360c0c07394250fd20dcc37f80b704922d6c201819b22ee38145ae411b81422bbc18584588143063c0058b61192e028205bc303074211ba050c0a100162d8405e8b5f031e1fdc0738abd016e2a82073c3a1076502de0058b61031e1fdc4ce8967017a2d7c050877b103e193441783fb1656166405b81990d3102de3ce87a3016d028607380bd16be002c5b0827b154202842cc82f68143002c5b0818f0fee265405e8b5f0ce6265c630837304ea0ec4550899d12ce31c441784350fd2509439f8dbd102602845ac8c2f0de61d8c55e80b796b638345ae40a18286256419189f1014206f414b886507d2213447787ed0fde1a8c350888b0e6e046c0728b87016d02860a1800b16c227c45f686bd16b614e437e86ff10ca2cac0508abc86e70f1c33588130b2e1cfca12427b84f62cac1adc00b16c20d4e30a8aa085d31d742df427b817a2d7c1818abd05f60c040058b61031e1fdc4ce8967105e166413d924b1ffe1a645ad819b03323834037801716ba146426a857c84f7002c5b0819183222a82073c00b16c202f45af841b104605ac410877b1c9e2d240ac818f0fee26545d391471e8e0d4c3f78b0503e20ba40738017084209ec68742e980162d840c787f7132e31844ac88210ef619cc4f88b5d22ee2d6c7ff926b16562d64082897323b221346a18281907625da073c0bd16be106c4118aa1012205ac0c78f47160a0fac1a988210ef620bc0738b5b03f62af418182490382066c70240e79c9e039c5a4828106a502f617480bd15de002c5b0818f0fee265433983b104e90ba61918435160a20240058b61031e1fdc4ce8de5132e31843d989f116ba14243a18e971baa19ec8548143052614d4432427da3d2211a05ec27d017a2c1213ec00b16c2063c1748b5b0fee265461887b306e62084411877b0a1209f432b8b4906b64bcc18580b886b7109466892fd1d8a35b499293ba84fb1ecc0058b6105d22d6c1b9818f0fee265461888210a121dec86284890762265c630867313e210244788b3b0baa0d6c9798089277e332404584270a3203fc036827d0e7912260c78c891372327c19b4373872a002c5b0818f13e2100c20b92f32582312418587f71676265c4ca8c61186210242aa8451002e03ec5a442e980162d840c7867313e21fdc2768cad0f06265c4ca8c9f16b232d46308c3102da0ba45778395017a2c1420a837308122cec1ad811114622cac12d8b5c86e7063c0058b610fee2654618899d12ce19541b942e980162d840c787f7132a30c42768b5909420ba4582446d90b6211a22cc207167511165cf8c0f0b9a198c941442fa4963ada1b9c18f00162d8465687830806105c40f835f108e07c442d4275960a2e9c618800b16c209d418b912c817b202405e430b86162a821aec35d16ad0c2e0058b6106b60c2a0b8c39519a211b40cf817117a10d6e1ca8f13031e002c5b08373236e0cec550804b06b650042af806f010e53f45ac82a707f62cac25285c90c4a26645af823d284a471ca5781b887f7002c7de435b8c822a84005835b16c10dce0058b6107ea19ac93f8aa106b7172425782f78c2a2caa177c13f0f6d06463008b48831f002c5b083fb00162d841b9835b05de081c59d818f16320da40458641088206440ea8209067610bc51890dd1ec20bdc961442f86b6002c5b082ef031e2c64550842f16be2d642768b5b0c0218540448b4922da2caa217c35b05de081c59d818f16320da40058b6115420df41c88aef157a022c320823d105e19fc348842f089636d4220cc6f137d10be045830308de33448e9945c88134314389887a87671dec1d943fb957a0e44550437395de0df4550436d8d3a19d446a435d8016184c5b0435b80162d8456b834d87122a82193c6b7064e204a19bc00b21ed063e005818f16c10c660058b61169217cc51b85fd167608fc5954309951e0c641a642e9985e2af4550800b16c2185430682e916562cec4cb84b32072318450386c10c4a4f2c6ea8b5c85df2d5c0059068858b2314177420780162d843068aa0838f002c5b087f7031f0e3c550418197d2021c879417b86ba48420a6c06b216d043e03d8aae81ab424c965403b8d3a336416288a6803b007457a803b29e20dcc267818e80770dcc54a8f8915d2111400e8af501aa2ac4087870715f21e0c0c0880900762b9c7b294f31bc6357417591aa80770dcc00e81811b7e05ec7c48437074600ec0a6418182f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124411686bc82af0f8403187f502ae2b049f0924913062af20abc3e100c60f3c3fa838b05d62a942798db6807f00fc0ab836914062f0411d89090716305a11dcaab07162b1a0abc03f07c2018c0ab8a0310022f04203823b1046193400894a0847700fc0ab8a0317820f8403183cf136e3184a2d88072941055e11d803f07c2018c1cc801d1aba0a241ae837302ae0f3c55a8a9914522462190c80700150a261f0806304760e6400e83171aba466401f8aab140a2b1c5b88b23079e04fc93191951fe22ddc21f832118c23abc0c391f123c21e5429e82e0827f0f840318b23079e281400e8d5d16a6055446e8d9318c223a448089b923e247844da843f1c9a14f409f828886e70f8411d83991aba007401f806306ba0d6e1ad815686bb0f84031823b0732007418b9199007e498c8ca8bc114fe24221adc35d06b62a4456088b30a221b4a1aeca99163a22cc3a9938e86b7025453f8aa51432240211dc03f07c2018c97c93570476280c1b487a504ef2abc5678adb080e025211dc197216100fe93a932b032e08ec01f41f5859e36b49468bfd07c2018c1a2831708263fc421b8c610c4a190413b84c103ea0f84031831718e62e0c77c8ab50d3a07ec5f18a2c86a70d147b283e100c60c5c2098ff118c20d1421b86251df20d4c58d861116250d4e1f08c7300c5088e3ff87fb074a10dc38782230ea90a8656c8269801223720dbc1b7054109361268e028497092c134434d81b21d6a0f6cc99001503c631f800a81a307b43ba40a9962a2b4c1b58e6d07ba02a476380d1110603c219bc5510a861cf2198c80b00150c2e70a810516c62d9c4a68b6485fb00a4015833085ef018c58840ad86c6361c8d440a9815a02a2144c407108210ec44685bf051241f2007c00f10e50b4620191f4850308447628cd123e909d636c86dd0d4e1332117c2c311b1081e2c388bc835b21145d2419183ba3d8419d89c525850456270811480172a84005835c82c716043c287b8814304148f8400b840e002a040c6dd0d52229a005c00b16c209d40c88163294206445ad800b16c2058c5af8b3b01021cfc050876b00062d72050c23f1675020611f84b301422c640058b61031e2af41c686cd01422c640058b61037a079456b8ce911be03044cb83df0101063e388822e82c706445ad8b3b02c62d6438484b31d0a2d742cc85030982063c0058b610fee26744b38d6482c7063c0058b61014206445ad8b190ce627c434e87f7132e31840d682811026370c3af875d0f6e058c2ef42818ce602840c88b5b0d3a06b458c83cf20b506b60058b61031e1fdc4cb8c6112b21ac44f88b5d12e647646a1884d12ed06460058b61035a2e7c0c841ad80162d840d6819084ff021c1d742618bc626fa0e3c7e30d0e1f920d6c18f00162d84050924b035a19343fb8cb5038e2654a729519186220245ae878b16b608644ed8366838f002c87c41ad8806028458c864d1906071a05ec3df11760c3c0d640a1814209845af80bd0e862d740c78b5f00162d844048b0504fe1fda05ec26116be02f43bd80a115ae063c0058b611b7a1fdc4cb899d132a31846f28c311d32204c1f382fc84c302f441782610f8e0a0431286910c9a02f40c7877b001612f2140c18f04c21cfc0058dbd16c10986130862506b62cac2cc882f01422b5c140899718c20024582845924fe0c0440887eb0e122024082428180162d840508ad706b62cac66b8f39157909860058b6101422b5c1ad8b2b19ae2af41c38599105e02f43bd8cb70d21074618182d0823f05b41618846817b028456b80bd066e2d7205ec0bd04c1039e2cc87090fc102f617b811f16b6039c1408b5f061602f40e88abd01422b5c21a8997133a2654004896718620c663c786a50cea38348bb8e7d02da236208fc0e705022d7c18580bd03a22af441780a115ae002c5b086f31c5e1f843f18597060201bc0eb8b05023e1ae47db42f780162d84073828116be20bc18580bd021a066c23987d90e7e063c17b8dbc817b19cc5ac831916560d3405e8b5c869b028456b833784c2265c004905a86330a045af80a115ae010c55e8319132e2564004844f199a2c1218cc0a115ae002c79c8b6086170a045af80a115ae0c2c2cb83ed160a00244cb826086170f1c1408b5f105e0c2c39f805906322d6413d810c86330a045af800b16c20c6455e804304e90c660c780a1131e2b5a185c3c705022d7c0c7882f00162d843f384611b860bde312869a85030bdc050828104c10bf60058b61031e27c440f88211d7211a417e42f780162d840c787b301422b5c4f88b5d0e8609842848997133a2654630886d1bca30c474c8e971baa42d46ba83e705ee0afc75c82fd8b7e206c85442f78e661cd4355852f0ac2270c28a428184fe416a130c18f066d039e0058b6101422b5c1a6840301422b5c339800b16c2039c1408b5f0b261664668826116562bbc5828e1b001223744db8371225a17f447840e781ce2d7c140c33700162d8420180a115ae19cc4ca827f18622e9c5828821083e1e24577830f228e0a047b140e780162d84073840301422b5c33994250e7e1fdc4cb899518c230c45d38a3b1042107c577830f228e3d8c7518281948e23c213dc19b0d3509d61a98b2a84c31084904411b84c233d2073c00b16c2039c13d8b5f04ea15fc16f840301422b5c4f88cad16b6) (ReplayFast.packedGroup 6 0x20dc01183e101c20e64005937d1182004208ec01b004602fa06ec5fb1535006e645813f064601e401f801b1f12037408e401b803604fe190802300f20f84031813f163e2a9c0b2801d06ea04149444165873200fc3d4413f8642008c01f83e100c6322c3d4810506d20e6400e8d5d01c20c5c8ca8ff1185631843c58d3f23e24232070c03f00e20f846ae8f6501c1043e1f08023007e0da41d2839900ee357403880e19f6a043a04fc3e100c6007418b825f088e30241dd40979652184454f4023804600fc0f580970dea008c1f0803f0016027c8f0862501c2201c88b40e18dea3a242e4409f87c2018c4d28c310436395204bc023007e191203cc097027e0e6400e803f013e2da41f08063163601e455f80e1169634646c9890114fd04fe01f807909ad038603c80e1007e2b6455f8b1b013e2da41f08063024f414c085c00911fd03861f08063012e0e6400e8317007e507403c8abf1636027c5b482eb01c20e2c093816503e204fc6f089b9137a364c42b834f0216110a09fcb690ef637b409f4165807e2c6c03c80e1157e0e2c04f8b69003a0f840318317024e50744a9856a824f2d949488d40813f025c070803f163601e455f838b13ea0f84031804f079e2cf404f8407024e2d9403b8001073200747c49291062e26848ca8b631a7e0b9421f93970f2a061c3ae82e0824f0f84031803f163601e404f8407012e038455f838b0df6008c63c8ad9075200244db8127104a193468385e71e2a17a2093c6fb07c2018c1e7877b26c6049c46989f306562fd45b180c1037a49aca1c8a0b042e257a093c6fb07c2018c203804f167a0f3c47589ab07762e8468e825f0e561cfc3128b670a82172204fc03f00e2027c4dc803f07c21a0c031409f807e0f8403180971696364c68c839915b200244db80710d05025e070803f012e2d2c3d485ff1659025e04f8c55007e01e455f80e1013e3b3c596804716360e2c1f0806316ca065c5b4862b024e37841398ad9137206f445782e70f7a025a04fc3e100c600fc58d840701c201e455f838b13ea2d8c0b28b6505ae065c5b4862b05d637844dc89bb137a363c6f2885719ba35f43e08443027a027c2ac81870e25065e01f87a900ed059601f8b1b00f240cc5b4813f957e2d8c1f08063080e04fa081c6f51e86191c3cf40859426272c8d4407980f200fc88f4079807e0e7c03c83e1009e2cf4628803f07c2018c1d28ad9001223fc46e839f003a0da40818b6301c22c6c5b487531a56021481d410380f200fc1f080630e1e20048c18c3b06d20074a0e8c79013a2b62042c1031a9101e6042807882af00244db4085807e2d2c1f08063073e0e941508d1880f302140ab839f00f200fc30b88371ce1055e03c803f16960f84a0e8d191b2626e4a0b4079807e2d2c1f0806300e21a0c4dc89b71b26002468c8ad914be01e209fc45f0b69049e829878308b9038601f8aa2817f2cc401f8f6b16c901de07080bf0e0e0f840318801007e01dc00040e1807e180a05fc04f007e02fc59e898b164d02fe01f80bf16ca2a9c3088b30817f00fc1f080bf11fe192c1908c2a817f0f84031803f12b2318405f94cf080e435434e8ce71636353c43380d18ca21aba05fc32107c2018c01f830b020a385436d8b1d15822a94a248b6e80ef0e641a9801c807f013c01f80d100ee2b4c8ce82d480ef0344027803f13d22c5403b8a9d07c2018c01388ff11ba0f3c2038381087e0384a5e80be81c30e047a381031109034601f804f15720f840318b15079e101c54e838b01a22d14175843d11fe318474b84cb16850346070803f87c2018c01f8bfd10520b3c3fd87ff06d2034460e801d1aba07d40878d931372394c32680110015043e1f08063003a0c5c7838f471f9254ea068c03f10521fec5fe819707c2018c97c8acf080e0344642864d26b1034601f88290ff61cfc0f6403f807e034467d810e81a300fc068810f824e002a068c03f07c2460c6ae922d01ee002c8c1801d0e1e23dc81484b5009a201c01a8d3f03e203440b2403f87c2018c116807b007e4d5c087845b208500fe0ab822d027e00fc11481af226d08a61f08063152208a4400834906d200744598d9313720b2c8f34229980a2af20d7c1af04520d220d7c3e100c60f3c00e9111120223f46c98c311a963ea41c94157827e00fc0d7800b180a055c1a48abb04762d4a0d7c22d027e00fc1f0806326ae06bc55d8aaf04b6009c386801c84b70f8455d8aaf02ae01dc62c86f50a523a9475680170dd61e9c40641af87c2018c11681af07c2018c22d84cb15bd08ee1f08063003a281c18b813f1eca08b41e787f522223cb447e9195169e30c437a8de1240225b2116c00b156a2c8c09f803f07c2018c6028157162e01ec5678a0706922a64900801d14522c820abcc05100223dc25a8637206a437c1f0865b100e0a8a09fc03f027e055c58e8753162627840278673001623dc2488807164200d47748dd304b5055e00583e100c6055c09f83cf080e00fc04990df0182201c08287712076326413b834906b6007209fc157007e024c1f08ac7027e4d5c1cc800b1c8e11c20abc15704762c8a0abc03f06d2200438f809307c2018c0ab8ab5163a27947b2861b1426021c116840318ea33ac939817f001618dc47b8cdf0c4508b63a98287104232ac4dc89bb0c4a374c6f285c90f76)) (q (ReplayFast.packedGroup 6 0x436402a882b03420002039c07100460f840318ee7136e002456a85f715b1015648e802780360f8403180271ce601546d6800080ab009c00d882b0ff6006c0058027005e39cc1f0806300aa18dc0004055801600bc01184eb0b9a172405289fb100e440453340278016201c005802f00e601dc02a802680ef00bc01184eb00360f3427e8c5e804f01cc1f0806315b201c401389b7285501ce01184eb07c2018c339808500ee50ac03993fe80ef002c017802309d601dc27e93c50ea901de00d867307c201da042c00b003619cc1f0864d002201de40081a1073a040202ac01b07c2018c02a8c132912185c30e847a80ab0f84031801d082631e456c802309d62a8c3aa836f1bce038c134834e8047008c02a804f164d015601186bf00360f8416a804f00aa13a45fe8941283101569b580238036008c02a8a7700ee021407080bf2242061402580dd01d2042c8068c7501fa07c407d88f30bce2724081938c8217038400d804b197633442268eb709aa15b4a6085eb1db63b643ee40fd803613b48068c7503e203ec47985e70c9a0c849c440e9817e0374070801b009629dc8908185010a185c4fe8b7716da2b0c0748403201a31d407d88f30bce03f470a8103900e19b4048856d01ae3b6c9ee40fd87c2018c20b87530db603f44bf895d135a14c4817905510ce1e1c3ea40e9803629dc0428b77017e44840c28b6d0ea60e8c40083e101d21b6c4db800b0022201c3268b3881fb006c070804b19761adc35a81bd09224f746ab85c90a92113428281db18e9037600d80bf14ee02148908185182e03841f08063003a0c5c20980dd16ee2db4561875306f23fc436d80e98642385206ec3e100c600742098317003629dc04280bf2242061460b80e101ba24243c1937081bb0f84031801d08260c5c00d8a77010a02fc8908185182e03845638b7103f628b44708d9312ce26e466c81230982272205fc0e1003629dc042801b01fa42c406e80be81c3006c1d38e6a81bb006c1f0847b00c502fe00d83e10d16018a042c251003501de00d83e1010a006c53b801b01fa0b4a02ac01b00aa37c403b8dab0153002c00d83a3253902563268377001501de0118b29003601541d188011be201dc1f080630c3e1c0c5978ab709522a6c00e8379062e104c04a8ff0814f1944448405580ee006c56880a7105602a440083e100c60154953894281530f840318ad1003600244db88dd00462ca421a836914223d9a053c3e100c62b4403b801b0ffe02761d3805480ef008c594801b07c2018c8049121003a48b45688a9b08260dbc04e402380360f84031802300ee2cb4804882d224200743ff8a9b245a2b4420983690012471203bc01b07c201dc042c54b14060e9c1d190a480ef006c53b8077073a0f841d1922d074e365c031407780363b3c3ff882d0c2d008e2ea8673004601dc005801b073a3b3c1f080631cd6280c6098001100200440428ee51a460b240da844d1aad01de0118077297a01dc00d8023073a1bbc33985d507c2018c03d8ad100f22cbc04a89b70642485a04ac1171f8a002a03cc01b073a3c4c37786f50206157c3de8e7b043212d496c90f30a8a060419c8f3f09ba05c203bc01b00460d1403b8dab06420bc203bc01b0046319c59a80770baa2cc41ce867307c2018c3c1807b1ac22b444dc8d8f1e26157c03684b500164a9440385d106fe2ccc51c8ee5136607c40c889ca80ef2cc400d8023073a0f840318e73166a36ac5ed8ad10f0600fe00489b71ac1008e011803f003629dc00e867300ee3e241f08063182e03a42c1848a80ef006c1f08063093a280a01fc01d00462adc54d80e906f20f8424580628047006c1d38e6b01b9006e00d80770045006e053801b07c201e403b803f29c501e6053801d00f202541f0806302ae33ca04ac01b00ee16a403c4077814e00741f080631aba01dc2ea801b245a01e402792f915a62c544f4836b0012220446e88ff136e451c054407781c200fc03b8095163e047400d8077159e0f8403180e100f50256087807700362b3c368821c80ef043c05380e1007e02543688077106e088a04ac0a7003a0f8403184050216025448e80e1007e20da04ac0e1003600fc05f8add012a047638181a0812b006c56d80e115c2029c00e8daf155e029c00e83e100c6101400d92f9012902fe087801b07c2029c916801d00c60f241b580bf027e0cac060811c827f029c00e83e100c60854467411d821e029c00e90ed0b9e12e426f8f170bce038c3268f82821f006c01f83e100c60004070803f0e320682085c01b15ba00fc1f0806302164f8a053c0a700ed025e04b80dd8bee0372070c3e100c6006c01f8001007e013c1f08063003603845698b150012101c47f943281c3043ca5e83e118a20382087c3e1003601e403b80a7003a48b407b80e1232a056c91140e1803601e401f83e100c601c42d481571ca5029e01f92e880ef00fc26b801b80362e44190801b00160e945ed8246804700fc053401b80460c8400d811d00ee00fc08780e107c201c42cd89b71372363c4de8857185604fc0318a1b0f16002c1098a39022e07c40fc8bff201a191c1a687bd19d639bc7f5866f251651142938622827f1c1c08b93b2823b0c840118079007e0f840318035106e047409f87ff19860da400e8d5d062e34fc16e919503f64884548413f807e) (ReplayFast.packedGroup 6 0x1f7c93f827b1c7908ce417870b060616ec026921305b2095a079c4b5105e1b0c07983030b760b7490982db1d1d03ce36181bd012a12d4256882f01d2040408781fb1c1a25a407982330fc6484c16d847308de066c73d80fc84670b7c180823300de0da475d822887f312d4256882f0de63edc717819907f2190c93f82dd1cf60c0407e847687f338bc0cc808d105e1a5434d8df71f3a1f4418192d525ea1bb21f6c18d03d203a439f84b50cd6027c1f682f7001226dc08083530b9a05447db80950892193423285932116380413b43e983d2063411f8346845b08b425d43e18de63bbc363418d831a01521eec21128a90f4e3858e22879b3b0407443c9882638921e0c1fb25dd092e15f824a875f12b4363418d868e063403c873f075d0ece621810e875f3efc0ad43ad800201c21d5c2f704360c4433e809e832f1bcc0cb43a7874e027a1d4c4b5130e38f21d3c31100e1065e70680948313091c2f4416f8206027c084882119120e9c3bd8793031216e40cb816e874f289c1d2c84510410e8e1c2809c831b1ac40f44189831a062449d4197813e065c0b283db021d0d1e080874301c10966352878d184908fe12c823f0ede0d1a1cfc323073b002415a43998dfa3e821c6c7bb0a6e1f0208ac6ff042204521acd24b1d6e005a179c3530b9108d611a82f281ab1be406a417b86b205ea001c7430005002e4bd800a870f147c005437f8c7a002a090c121001504a6094800a86ef146c00543758cce002a1b9c65f00150dae32e800a86bf196c005435d8c76002a1adc63900150d4e31b800a869f199400542b78a2e002a146c523001509fe28e800a83531d0c3be85890f7225fc43682b712fa30c440f865314f609fc8f983c1051a118c0d4434d8042137c721434985fa13ea0fbc41903ed0ce60108a34866f448c24a430b8a62219a06ac56901a90bc61eb858a844f089c7be40538622014a173c6850b410b96158910685bb1c2ca0a42d7805a221a16ac02b10f9003637e800c85a71c146d8401f8056007a0a7c397291d016602c814e859f402c04a40c585320312165c59f01c10ad63ab82f6854741fc04f42a1a5920402144ca4f00f10a1e786810e84ff183c08442799fde043a12dc7a307b5046608c825a84e709cc4cb42778c46002a139c00925d5026e04d800a84b72b3c1c78a9284a317b4123ce0700150906070810b214202c211dc35f072a0e6c000415782ae3b9a008c011111108b6008827e845300444a7422380224e1210fc01112c9087600889608437004413c42198022427a10ac0111865084e00882408173004405c41f980223eca097c011025d07d60088bae83db0044a3941eb8022507a0f4c011275d076e008892a836b00448a441af80223f1a0d0c011292d01960088064832f00445c94191802224fa0c3c0112a89061600892aa83030044a3f416980222e320b2c0112121001e008800682b7004476e413f80220eb2091c011075d04760088832821f0044564410b80222daa084c0111411040e0088b24820300445be40fd80220eaa074c01115f503860088b7e81bb004441840bf802220d2058c011166d02a60088b54814b00445a3409f80222b8a04ec0111559025e0088722812b00445bc409380221c6a03cc01116e501de008872480e744bc212816880e30cc417b4063802228ba030c087137e1f5c2e74055802207a2027c01125962beca2f8b24806b31844b9402f80222df45b980651abd009e2ca8506804700447978b7c803b004458f8b23164a4b2c656401b862e43c46d940118016009c01783e100ee01c4008804f003644841d1802309d6018c0398b6915462d2c403803516ce207c4db89bb1bca015455f8a29003a01e408b806080e7008c03884eb012d018600d80272242008c275807700c22162038c04f0036009c1d1802309d62004039801b004e00bc1d188010022013c01184eb07c2018c62a919d095200745d880b108263b9c06c86e109be1b944db808711d2027c0dd81d900de3e14038880d066e02166bc873c80e300bc013802309d6006c1d18c5507c2013c8ce84a91762036405884df010e20043728063003a104c0088ee7136e23a404f81bb03b201bc7c292a51c150046027802f0036009c1d183e100c6193403888010bce17a404a800b0022467426f86e50952201c8de801d006a1dc42098ba5014a26dc2e488e9254a027ca1a40718036009c890807080ab006c013804f00aa186203bc04f0036009c1d1802309d62004039c07301521c7a039c01b004e0e8c3ff804f043e0fe202ac70f1221013e00d8df1004d00be027801b004e0e8c334800b168a00bc4dd8de500aa2cf401188071bd62d0a017c02f00aa008c2758b81168a2cf400d802707460f840318807006a2d0c5d28743003a2ed40d4810912fe045c9b9405580364484013c3e100ee01540278073003620b40138c6b283101de02a802309d6180a039c07317fa009a039c055009e2b4c013801b0dde006c1f0809d00c5015603b80270036015438194bd18be01cc00e4055804e0f8403182b507c24d5c00d805506d24adc26b405587c201543d28aae80ab01541f080631456429403b8ad500360f840319009003a2a4c514904280ab01541f084e700c501de02a802309d6006c0138d8b01260f8403180010036362c08e4055804e006c1f080630dea))) (q (q (ReplayFast.packedGroup 6 0x1bcc3d183db2872491467f946909ba4b4a0aec6811f6e0ab40a8829e827b005c3d1908e81e711f443440d781ae03cc0f480a9014a189403a8103031a07cc09e8c7300e104f603a81010b46269419882f7042a1ca40088da50de61b5404f40f383d2006c03a818d0c4a316405b80110662085206bc353031902de379843881233494a34943880eb06b4052818d06a606b4052813d031a006c39f8331036602442128cd1089611542c9942503d215d40d58074812306340d98199105e06b4052813d23161cfc0f480f30122179c34890350b261392048c15d02021cfc0c681e90366066407980950d4a06b4052882f06620bdc00d80a90122005c17d846f032e0e5404f409181520574080873f031a07a40d9819901e6025435281ad014a20bc19882f7003602440cb809f072a4f6c05b91b701ae077450e836482bb063409e882f0d22040439f818d03d206cc0cc80f3012a1a9441781ad014a04f48c5859302ba40d427285e6836704f40c6882f0d2906b609e818d105e06b434a873f031a07a40cc80f3013a182c0e880b0835b073c0c6882f00361cfc0f481b3035a1bcc7178cd1033207f423941b3836607020fec30103e70d6c1ae806e83cf17c405441b383d20634417873f0b321c2407387eb05f61ec439f835d03650746384882f0b321fac17d8cd7009624cc07341cf827a0634417873f03d207042cc87090fd6118434c41c18b5e07e20daccd7009a13fc90940138026005a0d9c82f1d7a0c041ad806e835b06342c9882f0e7e1e843f086f303d105760ae818d014a06b433583f707ea07a432083a8835b029419882f70e7e0634054809f035a49fc0f48197055a3eda0d6c09f014a0cc417b873f031a006c09e80a9105e462c0f481970de634947db833928d20ab45c481e6834706643d14197802202540c681e9047e002405889631835057605485f5013904f60f4818d027a1c241af821282b30dcc1b58016827b0634080873f027a02543c5801b0e7e06344178159020204f404a86a506e6005c17d87eb0b3208f4058809f06620bdc004896318360d7c05441598b2615ec3f0413d86e638ba03ac82f00ea3e5c6684075905e04f413b8159002e149c0cc84730d2e1f7c03a4159905e164c2ba8bb90bb904f6417813d033204841e8413d905e005c2c98bb900de48949068301058211bc3d0839b224d04de41781d082630bec16c87e681e71bcc717401b8662006a023c04706f208e2055c59306d61a5a04dc5991bb5006e0f483470036086c17b80f301d20634080873f013604c43798e2f027a1aac35687290e5a1bcc2098ba5014a042439f89b9136e24dc47483c3077604dc40786c70e9e124439b80ab0b8904f60ac81090fe6233447689b9027a104c1e183bb026e06b43a7413d919a26e43958ba48263026c17b80e90826040410d8f270129026e0f4801b031a0d1c417821b05ee03cc05280e902021cfc2d180a906be04c409e80950022065c0ae870901ce509c04d41978e7e1b1c3858ec1021d05761af813d0022025410d82f701d20404a51809b0e16043c1e4813386f2027204dc09506be0bdc209882f014a0404364815d013a04cc1ad8ce104ee118423380bb01360cf404f4133882601bc16e810f026628b20aec82f214601bc18093210fc60b6c909413d905e1bcc692830d1c5e066485182dd069a12da098c18d01e602942d180a906be1fb40f4801b068e086c17b810102121cfc098835d17721d3c2cc8815027a1bcc6928e2f2946048413b413d8202099c0748413012a00440fe813d04ee044c7ef83c30bda23ac2608816827b143ca5187390d9a25bc0de81b282672374470800912ce027c0cb86d481fb0dbc04e40e3891a406204dc2f702264fcc47588d3085a027200dc01b01ee027c07482f70206101408081e90d62002447f89b7020603a4084884b22ee234c05e401b83d20bdc080873f00360d1c7db809b0765006e07482f70206101410d80f3014a063433981010212078c0878ed7003603843a3874505d625b485a8d3f137226f40f98d931f9a215c85d89b5027a110c1e585b9112a1cdc072815c8037078c08782f70202006c04dc0e90206101404a81b51b2626e48bb401b8206078c76b81dd03ca03a417b80f3014a0634080813301fa02c43b9806f01a60c3405485a30036038c04d413b86be17a2099c73f07c1006e6d9801b1b261ca44dc8ba481fb13ac0fc80f3831a1cfc0f4834701fa03cc3798fb7075e1b540ee8087053d03ce07e834701e607a40c6873f0266086c09d81e503ba49fc81a89be8277310c0c283f107e638f2099c0fd0e7e07a40798347012a040c0748c43021e3b5c0fd809501d204040d08011178903f608081e901e60d1c081809f00ca03dc074830f0ea21ac4084873f081a04cc44288ab109606f40d18d931f6e02544828bbb0276073c44f887481e70d1c0f4818d01e601ac03686c081e71cfc0f480f301d2027469280950202173c52180c109e2027c187836f0d9a0b740de810f065a2fcc70640f383d206341f4873f07da12d41fc8095105e03a4080801101e608cc08781fb1c1a25a44b388e313761b2413d83fb00de0acc0e085c72836027c114830f1776100c07e846e838320bc16f8199013a0de48f582f704de070400b87cb28ba1a421fdc19b0c860b7e239869508062e5a13dc82f0602) (ReplayFast.packedGroup 6 0xe9c1e88ad3080a1fda1d3c3a707662b6c08c840081af0edc2df86751832216c45286a901ad10063fb899718c200242188400876701641d383b3216204643fb8997133a265464f895912ce30c4458843926762f0221ccc61122e2c8c5bb85cb0d3a19d443143b380b20e9c21c860907664cec589834d26b50ece2f983b316a510e61d3811900b22b843a983a70fee265c63090cf12490e9e02c83a7087101f603e90c3060110e63068c16885b0c8408243a783f20e9c217842d0be60d345a6442f81fa0b4c803442d869a17cc02c949b0fee26644cb85bd12b20c849b643a780b242c450f834d0be62b52199c3030dfe0fb202cc05900a90abe404897281df0c844b9405983f203bc02c809f061a03bc02c809f066620bc07780fd06d21c5c66b80430606061c19683f10f920abc3ce8db51a1a051c66843338746043a077c0ef03f10cb61818043105e0e6c1f88255041a10bc8ff40ef874e166402c842d00f2025434e80a5013e0ccc24885b30b8216f448388c312c626944678d1d065a040c0e4810f008603bc11b4333874e01642168079012a029404f8187013a0334468810f06660c84017433399ae010c39f877b066637fa1d3c059074d1086066809c819f0f9c31980cf09010b5e1f281cb141d08066b28d2d22ee0b0c41e405980b22b4c1e88b3f13d219cc21041ad87ce413c6e1405980b23f62063c99700120fea02cc0c720c210b402c80fd04021fdc4cb899d132a2564630896718622e9c458891700660dc4306836d154d01661a2859904020da408c83bf071220bc66b830300862a9c39f877b0d3a06b44db8821103e100c326846f00b21192100c7f7132e26744ca8c9f12b231846818967186222c448b803305ae18345538a910d3a19d42e58a8b222a218c4548a990402354402142058b32462c34d8d6f249506564178cd70606010c39f8e050ef61e740ca8204884310843fb42d783923ce44cb895918c232e46818917006644ec90285b905ae149221bc25b021d10164cb8009080910c64048b08885b061c211c34d03f110864cb87ab001246fc5a144059cc62c02200cb1d020a2e8212dc82f06060e6c1f8825a87f70cc4584403181ca00c21fcc6510f2232d21f9c98515bd0fc60cc842708e90fb61cd804d1a290fa68d289d087c34c2456c43dd99a2004a1e8ca9d07122b4a1dac3b521690f2e2c48176866b1fdc4ca8c31132e21b455f8ac5066a3fb4898860f17c90f265848b0110762bfa1e1c705044d0efe7e0827887672d14304834d16690ea601b8b9f12510e0e44c873286df0e5ca35402d805a00a401591c113a90dae896879886cf2c2c03d8adc869b13641934161a52e2be4563816116ed09fe2ca84b104fd0cf629382768673105c423422f82da08ba199c4c1064f0d7c2f3431d961e281457c9355062e451c18e431f8886296c21f431d9086241a186c10307020272180c38d060109fe13f8552860b13649d5924b173d0c0623587c085f30c5c8a388f085bf1be4a118db905b60f72160cd75216a1dfc8f4816d05810b765748af915ee430457542d985f238b2077c4c101dd0b3605880e100f2040408582231bd10b26568861515250b061258bde857f151c173415582aa2c3a159c44100dd0ab60ea82ac82f7396462d870502f50ab61048db506c6094c0be82cd08610a7e0088ddf0129085e10b82c88527023c2bb41a586b607cc33583010ece069423b425584a6095438b804c84f74ae4043426f864200420ffc4190f2e07fc1df42338a622e546a7421580e207a6004925683c347f440f881b1041077603e865883b70c844b641d18f120e0a0e7d1fd1d420e0c40f4151a092208207ec15124c203f404f41c189c2091c2f341b78b021e1c6e484508367202417b41ad92b2318419341ab90122b320cbc29310de08d46a78499118e1a8ca0686bc831b0c840804179801201c20bbc6530ca220743e0829521860576138823482a349840744149932a30c44ce8de5132e21b44ac85af09d61dfc4108d750c9a05b45cf93750d3e1d0435a833517be47a424f82bf121504861a9903882372dec08d8b0c822702a41c48a9e8017002c1a340d79ed20802009d2c1002502360f183972895006e11f85cd18b240d42f3926f09ca164c349400b820201d4081800b012a063400d835f002202346c78e911ac902462b18d64811b26e4020cde100e1006e0058101031a01d40f48103002201c405480950d4a04246f089b9136e363c6308c1b016208fc05281af24160c7c18e874f09921cda005c1e902a21bcc39f818d003601d40ae83730e7e063400d807501ae07a4379815102ba002c36a81e10206023c6928e01021e027c0b281bd06620bdc2038bf504ee233c08988e71a2d002e39f818d003601d40f486f302a205740478041011a06dc0488d251c02035c0a48d6b06e609dc09092e3001505260478e010dce05dc2158149078905de1b98277024248940bc836681231bcc0ae808d011e0f6c18287e50b323164048415d8f460f6c92280170b2647e43f24151a64e07a20a4c17706cd01060f4873f1f6e07a400d80d700ea063439f80410247316405b40419a4a0ab40cb808f1c020104255806f02920dcc13b4041855a34940cb815d0de601043b9815100de39a40ee8e23024641ca020c08f29be12dc02094450802076c1998360832f)) (q (ReplayFast.packedGroup 6 0x374c4668ee9015e11fc00741b19cfa4af44db82bd27d904d634e831100120f540f48e1312c626dc50786751a5a2a2c89981c3114d01fe34e809f02120bdc188800907aa258c4db8675151644cc390807f0e5e21fc45f82e9048a204c0f68a0f135626940d888cd11ce457c09a8e36848b0f54188875f048a3a9c31789a5090233bc473813513fd0ba604f82f707aa04240658245102607b450789ab0186072c6e98336848b1d7c17440cb87aa0c4431780cb0901015e6308d1d174214f44ca8c3122fe39348eb872f125e24c43b080570c69057e1a9882f064e0d7c34a86912316066c2c9834b09ca299c2e940c782be1fdc0638ada82bf09140af42f38eba0ac63168dbc848b016415887f7005a265c4ac88b10012091419882af8c262a5a122c7f7132e00242d787ab1dee2c1a0afc2b115b2057c01687f7132e25644588c61048a415431782af1599091656c869d0fee265c4ac8c61052e2654618899d12ce0db43299133196a2b34404926482bf00b456e87f7132e002412240498c1e012200cc7f7132a30c44ce89671516265c2e5869d12b2318414b899f10ae0bcc0af84110bbe006418f42f38d3a19d4545836d00fe0f8c4648c0d1b850a5e3af8813052e1ada158c321056104a6708812885b316640218d7b046d0ac6082802d1c2a19cc02c85af056236f43fb899712b231844588bed109a25dc40942b1805a01642d789fd15ba2dd43fb89970ce61eaa155c05904060c0c1cd827104aa213c0de899327922fb2138c5e7249635bc8a14203905e081495d8cd683cf124417941cf905e1e743f087e30b26079a0cbc353030719348c5403d8dfa16641d3819724fe0ac415587e90f46066401e402d81ea0b6402c80f5005a080c0c182250b5e4cec3a989990fee265c4ce899512b231840048de518622e9ca038e9910260f9c19a82710a62183c2f785bf15fe2c4c4648025046a2ba43e18677039d09c674c8753267608949db8b1b11f2009487787c315e21e243c3823506e209c219ac3c3146d0b6606387f683070c843398203005a1ecc07a80590b5e060c4fc8fd70f663b243fb8dbd2152265c29a8c611d3225d4a2d41838f663b24112933b13321fdc4cb899d132a256463080091bca30c45d394071d32516c1e889750f561fbc29a8b2121de1f0c0c187890f0e08d48a38270840700b43d980f500f60fec16c820301ea00b43fb899718c23a644ac87b300f601642d787531332111c891881312ea0f9c2e1890d066a183c22643358fee265c4ac8c61088e01642d784eb1cb6202491442d9840603d401687f7132e318474c899d1bca25643d980590b5e3b249f48973280e3a9c31685c3121a0b645b7814910b10b663fb899712b20cd40e4860f1cb5080e01680f50ce60c843fb899718c23a644ac87b300b216bc764945b12e6501c1f3897511f214e48548bcb1fad060e586802515ed04a692585e6805b00b410141158dfe084409487a3022a0b6400b416b96362bc4206884a828b30c42068c91104232240b585db0f5d04ae1a98693028a09dc190812b1c021722094c12901f60dd4215909503050a1e20680bc805b00b407a833d050e0dac210ca2102b50dae51b8287850e0cf63fb8997001231a2143c05906a61bfc982882f06d60a1c1af8037087615cc09d86911fbe165c19e42878fee265c6308420805b03d40168ac103ae0fea016c0f5005a2b1c3fb899712b2113c1908b7a805b00b402c80f5089610b42d787f71b7a265c4ac8c612246245c4098a21088e0f9c14387b70b860724307890d1cb511369588e5a889700b451b44478a6244ec55f402d80b203d41a98c39105e0e9c016835f0887179c2f486910d2a137c2cb819b097213d42e9402d80b20d4c33985af074e1fdc4cb895918c232e40168917085a2044409897522762aec2fe8ab6884320443128421042510ee37f85730f363eac8c38df525da492c4f1436b8dfe1cfc082879b24bd0c1637f859914ae549421d8304832f20bc37e83a70b32235c93f40f586d6065c07a82038fee265c630844281eb089421a8acb15b6275436887f7132e318421688111026050c07a8ad90c5a080c4e389248877303c92c87a2884344e40d1804284071fdc4ca8ba71862265c4ac85bf10ca229418b841323d644b4184820286d710b421c80f595b61fdc4cb8c61102636f44ac89d500b216bc07a430b8826451c1b5419795b601642d784210ea626643fb8997133a26544ac8c611bca30c4409844708761d4c40989d5004a2b348628197014e44c41858822832f009456690c507ae10d411281430ea6275447c87c305a6065c5684447884210e402c85af13aa2b6c4cc87530fee265c630881312b203d633983d1064203d2210c7f7132e31842108443885a204c21dc33125f110865709305084210e6198925288432b842168dbd0c4a0e9c16443d182861adc42682970f6d0e9e37e951b00961e8c0068e6503cf0bec00b405980b20e9c0c883d103ce0e9c1d9c30d013d079e1d380fd00f201640708753014a027c1d989ab134a374c21881e70fda168c35a84210151079e01282f70622029416988c30162086414081e688630cc40c04401a49a2eac20043d1874e01e4052805907a20382210d4d103d510161f281cb204d100639781d1183243ba1e8c09f0ea60cc421081ec8767140403843a780aa) (q (ReplayFast.packedGroup 6 0x1b7c48a8135135623342d68485007501ce08c80fd225e01cc8038acc83fb134475841cf833220bc2cc86630d3107266308c3110ae07248f841c386e649520c9c20f1d29028e56a86011525006e051801b0426001c091d32b030d028e051801b000e1bcc1af834d024607e42b9813b0d020d4c7ef827706423e3a00dc331003503fe1ef8997133a26546308cb912ce30c45d08d1d1c3e393429e87b702820cac1898315040101d603a8b20819f015c4cb40758d4a19d405f401b8036028c33980ff013e025405282f700ea033a094c82f0e160c0c1f8812880eb029404f809d019a07b4190807482df00244db88dd0622104c0f491471d4623c2067c009136e23fc1ea83110212040c067886b080e37845d5843f19121e5c0c940ff81fe006c0c340ff803603fc0b781c283930a6c8bb834082df006c07f840b2a7903fe051859902de0d7c97c80ff15ba2b3c56684070642499456f937f120a189486840ff82de4be400d832103921fdc4cb899d132a052c6308cb901fe00244d38967186200cc5f58b0b161a475c13641c9864205bc051835f0fee4be40038709132e265400489a7186217a47a8873f0d8e0f4ca7984a701f1070e50f8ad2831f32d44108c7b067105be00380a30182006c0fc414b932e26744ca800912ce30c45858ab306322c32060c82f06be462c060835d02190306417835f231607f404d401b831e006c1988103013e0bdc00489b704de378200dc331031e028c003823f0b5e19cc35887b300361fdc0e1816f0e4e265c0048afd1616015c581401b831e028c1a980070b9a0d7c060801b245a35740e4814b07a6073c56e8aaf020e2b2a0e7d2f9245a3e2a0a5c10d029649c20e4c353206a0d7c2e695270bd1070e9b38ad4831f028c0af8007047e084a0b7c997133a00244b38b0b15fe2c0c7a88c37161904a63b181ce8147015400380a32656056a051c0a300a903fe0048b0081671efc8bb40a38146001c04f83ad021602cc081805b80b601c2059c0950216042409483b1016602a41118809020201d40088fad0d4a26dc6308e1f02de22dc0d840b382520ec404a810b021216bc2ea80ff01d22024187810100ea0044352818f137226dc6c988cd18c221b475382431c3e05bc399873100ba22dc24382bd10e602cc1a8418f8d4a0c3c53d8ea122ee0c7c20c86df02de26ac4d688d3119a25c42d6873304960a2c1f2832882df3a9c121816e8253025408582f7001226dc09480a9031b3eb40c6412985ee00244db9133012a29ec1ea83ab0b5e1754190810100ea0044352917714d607a42018415135603a404e86e911a6233400a8d8308f221ca051c1290002063c19892f915fa27745858b071566028c6e18997133a265431789a712ce30c48eb826d262d063e0948001086a0cc40c1cab316161fdc4ce8967132a30c40bdc319262d04a60bd8ad9000e04a4812417b800e0cc4094840b29b105be70f85b8825340e4a46810d031e0dfc03740ff883e0e6c3858a3f1bde36d440483af1d5204341f78b8b1cea0f1205fd1771cfa08bc6964065a3fe03fa003c0070252031c04f810301c201e43a982d700ca283c0e18ba3134a30c44d88857135a379420088b902de25c405f416fa49a101c88190b504d504a6063809f000e040c032810900f21ecc03883110012101c47f89b71046457441088ab1756159c15d81c903960b1208ac129083e091426d80148107020c02c40ff86060e6c668825506ca11bc1f880ff2545001e21a80c7005e19cc04f8079021201642d7811501520c84005810105ae1eac4bf89b7000e03844b68d7508a21eec32b90c30e26231411a82250861001e017882f00b216bc063809f021219cc03c81010f5626dc4b1800b04320d4c0b78071105e027c18883d514d6001c50789ab134a19340e488cd2316043c2f0833301d105be0808095053e39f40c180b0800f027c1ea8157190a03a40038436822b10d4063802f0ce6027c03c810900b216bc190800b02020b5c3d5897f136e0454070819112da35d485a87bb21de19342ad816d0572206c5cf87130162231484b82350b7e07241f38a0e822b0164017808382be20bc02c835306be0d34221402f818e01e4041802f0206019404f80e10ea6283c0e18ba3135610144d28c31021626b44b88de500b602fe160818c805f018c04180c700ca027c05f89b7005d02fe6308009043e0bdc03fc809020100be063810b010602fc0178103013e01e402d82f71012002c08082191b9e2e84539810f1362215c03f864d173e02c408a8233034205ba03fcc91103e03a43bd83da80b7002420388ff21360272017c0c700ca040c04f807900b216bc04a807f076220240058101002200bc5d08a0f14e62f646dd89ab134a070c6c78c311516016c73e4135922e14c475385be815f0f540ab8c8505a203a2041c0c7015e02a4085809f00f204d4070819102f62024080821912da020c6b1417b8446027c17b818102ae03a41cd817b02d104d606380af0446042c03c8059026a01c404f815700024c1407441358b5e0254198807f813e0bdc03f87490f1604d2041ca730ea626e44db89bb1ace374c6f28ee91aaa020a18fc84523f61c4a174c245002a16444f342459e0238448ab40af8baa031c190800b0202086419880c7013e01e408480590b5e0bdc0f6831107aa29ac50789ab0386) (ReplayFast.packedGroup 6 0x8940418015000219cc21a80d100a62bd45858b4f0012104c0ab88dd0bb63d8a029d22d0fee014c05a81ad132e26744ca8c61197237946188ba71d322fac8bf914701461e0c8fe815d071903463398435068a0b3c05ac7f7132e26744ca8c61197200246f2896718623a645f58b0308a21e0c6568cb50cae236486182c30db21b743f784c7035a0c02041c43501061fdc190814a81471e0c8fe80a2810708942ea8015000219cc21a808300a62bd40b78b0a80a748b400d87f7035a265c4ce899518c232e40048de518622e9c74c8beb15ca47f4aad83710f06014a041c083154e18541008b308107005400d80030642046a00ac01b16ee2b8400a90070fee2654618899d12ce02d41d88ac7086a0c64665401580362b841de80148093195c20b8822802b006c0638aab0596185427c8b348003006c0009261002a012456c89f516ca2da45788abf25222a8c3fb830f038a265c4ce8995035a31844b38ba706a203943c18d991cfe1a9c3b285c30eb2204429a90a88093005400084350c26012200ac2a300c6006c112800124c210d42ea801513ea18ac5b28b6915e232d43fb8cad061e05b44cb899d132a10640d68c611bca30c474c805381461d6413e401580024984041805280030a8c0318015022a006c00083e116ca000c77b40018baa005408a8001003610d4068833106cd03461df80d0822b006c61c4015803600541c48c1700aa041e27c815a802b018c00a87f7132e00240838b06802b045498f80c7044a006c21a87f700061e0c6568997133a265465a84030012379461881070796005408d8aff051a07f208ac01b1e45041e20f8245002a030e1a78e66809308a400d8001009227d43158b6516d22bc455f9291196a1fdc65680ed02da26744ca841912ce30c423640498452006c024900315ba2b842fc8cb51e4232b44ce80c3132901261148049022a17e4083411595ea2b0c18787f703ee06b44ca81c518623a848988f8d0eb20ac2083c22901a31fdc3c18cad133a265465a80c39bca259c61886510ca61e0c30786790ef205dc39088d903f6245413a40498452006c5bb8af9158e1fdc18781fb020e26744ca81c50836106463889671862216c390871d10ba012411c40b5961e075c56340a38b7e21bc0f087c08107031c1128435003618143078e6309f22cc459a87f70f0632b44ce8995196a3794618867902ed014e02980fd00362b745658ae1024a2b32029c01b00a618ac58381e915e1014e00d80fd018e1814307805309f2102c57f405383de504c83381e880772024a61401b803600ec1d9801b023200ee029803b003603f412d827900cb3f0403240538036014c08c83b280a7014c00d803b01fa4c14039c27900cb0e8c04f4053803600ec07e9305200e10e201dc01b01fa0da40298073013e02741c28381021e040c181882f007604a409b870b036a20bc08683ff0336334414784768077014c039809f003600ec054807900ca02c4190829f12c60cc41ce406580b2027c00d809d0702040c4178385021e0c0c021871700ca0d4c0a3406580360da441780fd06060fc403240738076028c029803b00360e24553801b0712401c08c8a9f105e0c0c07e836900e604a409b83f30f16020c1cf8963136e30dc8bb8a9b08060ffc66b4083883e0d5a039c01b0712401c08c882f00b22a942d7808300e6065c866408387122734339839f0f5620245544073936e4334359881e80a700ec029809f012a05e4054810b136e0632029ca370077006c01d8053013e0c3404f801b01fa0da4417809d070a043c18183f1016a057c02c40538076006c07e8119077e014c04180730591014e00d83690076046441780fd077e0c0c1f88053016b1c2c09b8073009a13fc676924b002e01bc2c9835d177101ce2cc8cd7045e0cb4362823680a7006c01d811901fa0da41c48aa7077e016455281150d3a0ad41cf83d512c6014c54d807307e613bc6af407380360da407e8119009a0efc08a839f12c60ad41c48aa7154a20bc18183f10f3a09c4260884f19b207c4155825312ba264c4d687cd0e79014e181882f0406010c66b916d05b21ec416d854f07fd00ee03980950076006c1b480fd013e02741c2810f0702040c18182430e16042c19882b5016a02943148053037a095412e820d009a091c11785ed01f603e400b838703f902d600489b7226629ec1ea8311013a17542d7832109f20404005804d0d4a45dc409853f080610544d581bd002a1c8446988cd065e11e40618870807701cc04a805900f2027c00d809d0702040c1c2810f0b5e042c08485d501fa0d1410080b100e21a74068831100120f544b189b7151644cc39786df117204d44d589a511a6233447385ad0076229c4478d2d018602d419781cb2a85080611785e71c22091a039c01b06d203f410083bf02320c0c121870b00e6013427f82470bce17a407d948480e7006c07e8119077e0cc41b4830304861c2c117807301f60c8407c84a703fa0e1c668801717ee08349ec86c705061f149f3424384124372039c07304a108fe3c586a51f9a34d41338764845f134426a8cd100290806100907e843f318482a913306d9080602c801b02320e245528aa3154e056c00d83bf0b5e175407e84eb0e2e080420f82e884031a741c489cd1f8203f41a282b5073e0c444b189b7151629ec89987210e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x7a4051401d803e16bc00a800101ee00fc0028673003a00944fe8af5191e017a012c3df000203dc46f8051195a370c4cb899d132a267c2068c6112ce30c442b89d900ae1d645d0401f802a000407b803f003628146478038803b0054000801b163e2c8c00e80030642503a00ac001023200541a2801f003600044ea8add159e2b848018ad30fee0144656840f132e26744ca8c611bca259c6188c952416035a00fc015000a0004012802b0fee265c4ce8995133e327c6308de51862215c74c801f13fa2c7c5a08ac310960f7c5d58c95016a0bac1db81d118321f0200fc99718c23a644cf8857132a30c44ce89671bca32e41a286730f0632b401483df1a3a2e8417e853d00ae0edc9058c190cea3da400f4029868a19cc014402b8fee009400a80051f96265c6308e99133e215c4ca8c31133a259c65c8225068a19cc656802907be34745d082fd0a7a015c1db920b0cea007e00f9022805332b4000899718c23a644ca8c31133a259c6f2800913c22c5401980b500f900963fb801b00022c8c1ef8015168a28145bb80590d6200143398997133a26544cf8c61197200244b38c3110ae482c68e8ba1161e475c5d58631155600ec0968349103e0a643898091068100560008119003600545708add00062b7c0008acf195a101c0d540158b5e0d1400286730002046400a8029004a0f7c01587f7132e26744ca899f18c232e44b38c3110ae3a6468e8ba105fa14f402b82ef23c5015e1ef8bab249a1e0c02b87b705d60a12015c0010232031c358801b16ee28145a987f701fe033a012c01b000200a403d8119004900a600a80010232031c35885af068a0014339801b044a13e43fb8997133a26544cf8c9f18c232e400489671862215c01283df1a3a2e845d582fd0a7a212c20780291d3200ac02b8b4f23861cbc7c6889d035a462475540578f6e06b43f783130db219d4453402b8f0607448f68aa7031616fa014c997133a259c5bb8b5300ae4ec459a402580021fdc4ca8c31133a259c1a28b1f064201d200ac0010232031c002801b023a31640148025002900a60028c5900020464063801b023a13e400ac14d0fee1b044cb806d18c20b9c0ba819d0c4a193468e898d19690016002810b0002040c02d809e800b0154002801b00020464015803f02c21fdc4cb8995193e318465c8c311d3200a46e8816b1d4e194c00a91fd249a2b9a01fc00100362b7406d8cad15c100e6000801b252e212c591402b80aa000408c80c7000a056c012c001207233a40a98a67227e08b2002c0010232041c0634001800a000400d8081007100161908005003600040708039005603f4032810f004a0bdc04f8009136e431405480790ea60b4c05881b700921c4c46283d5086a04044b68a73046a3982002c02b01fa00e4002836901d900e601c807f030d00e61988001012a006c070878300560194087803901620014339809f05ee00244bf89b71042431420b80e10f06207c2ea8847005e058a01cc02b01fa020c002c0af005603f400280010216027c01c80a9007e01ca01cc001015e001401580fd007201ca057c0010036038403c8753005603f4002809f0196088c032810f004a02bc17b40cb8002006c07080790ea60014085802b01fa027c06580b10b120194087802505020bdc4b683d51cbd032e01580fd0002534403940058002025400d819100aa006c00080e10f06042c04f843506620bdc0c08009000a13e44bf89b70162207c1e58820805700ac003800100360206190896d0662006c000809f03020bdc0f4923b01d1014e1ad876904fd00ae19880010056029400d809f013a033401781ec80570004015805280ff0004029c0a90662006c07080950f06064404f818105ee089427c800903d202c44b189b7098e306c02490c508a20202015c02b0662000400d819101c202543c1809f03020bdc27c800903d226dc074881f10420e6c32684030bce28fc26d84ad1252173a017c321068d00ae00d8001086201fc9b5802b005e000404f803901d2085400d8053013d01fe00d80010862000400d802f00564cac04f807f02d100fe012942305ee1dec01f407f807203a410a80538ef625b4998880903e20bdc13491ea8057006c000802b086100b640483468057015400080950036038401784f90162042c2c482250f06027c0848435013a00ac17b80cb001225fc4db8241052a081c862886e8057000400d80e10216025401784f9016206a403f4001805a03f40158053077e2b549b382d30001014e016802b00a500b601582130002048c01640ed806e0f72015c0010056108c1af801b06a60ea42e6402b805628da029c001085e0e24a8381128057014c1df802a80a7000401580fd29a2056a015c001005a056c9958054802b44c439790570b7d000600a800115ba0e2455340158056014c00a4083845e0c9a015c001002a000c1c48392805300a40158ca680fb1e0c40f816d11ea020c20e82c32a8201f2068c8f90f71028e6568783196a05b43fb899718c23a644ca8c31133a259c6f28cb9192a00cc068830f08323054423893d014503464ec80b5010500061988000816b3a6464a80330b7d020e0b688f5128a077420e40018002005456e80538006410a000c0150002020c02987f7132e32e40048beb16162acc58180b515ca1e0c07640b58ce610d41a280b480a7) (ReplayFast.packedGroup 6 0x16e004803b02b601661af801d06a640d42e685e70526139202bc001072a3c4c5f4855f13a20dfc81a403f80122c2c01f8b0f00064c5a01fc001086a16940c1403b800212cc81c8ce9004a13c4312876c806732b43fb873b132e26544cf803318c230c442b91f122ee0a6c29e83408067101c2ef400980124ee4004900b006619cc3fb899712b2172c458803f00122c0c3008a96807309840004033801228da00ac00107420d7c8c58cd705ca07ca004c039002a00cc6ae800916da2c7458489f900c9002601c80331aba0054004805913fa016c58f40099aba2c2c4ee8afd15ca00243fb89130522265c4ce89950bbe259c618914506d900ce01c85d5006619cc01d8b0915e61fdc4ca802d88260c5c6188ba7005a3b9a01dc01500763f2a020cb0b15ea104c18b8c31174e45f4016d12d191200b201dc0330ce600e400a85d50d3a13b43fb8997133a26544b38c31174e2a2c33a805700be00ec18e84132a4500ee33987f7132e256445885cb007601040fc405f95d619c417c404180020d7c082882f0b32073c10286990082119c0d24039802a00e402f8b6d163a2c244fc94cf00cb2cfc65687f70e76265c4ca899f0bbe18c40e4405f8072005402c89fd16162c7caa5805b96820f3c3fb873b132e26544cf85df0c6231846188857138e412c6f08bab144a10f202cc0330ce61fdc4cb89590b9622c401f8057802a2c043068a968073005480f8015006600e4028845280831cfc082879d0fcd00e63fb899712b222c40198673002a172c01c803f008101460008c5911e60c9a020c0010d3a0e54a058b01015a29bc02580fb037a2fbc6118aff092223cc8e340398fee265c2e58959116200cc3398015007200fe216803b8fee265c4ac869d18c20a5c4ca8dbd102648741ec8975092e16e42db80f2807300044ca8c310d3a26744b38675132e25641ca8435068a502c58080bf105e08f41818b0d07e206543ce8da715fd00ce00a805480474dcc5c1401b905e00045038c5900363344212866119fa521c61a864103b24f7200dc001047a0e545038947037201b47c28c350262492a00ac03300361fdc00a89951862265c4ac83530b921244011899d12ce0c848d64033802a00761a985cd003a1722016d147108d00ae00081df03aa49fc159401b844a00541a985cd0b92006c00e87f7132e26544ac8c3106a6172424880238642041470a94510d6a4e945d2401d86be316419393f504ee0c8470082b701c5006e00a83530b920d7ca05800915fa20bc67e832723160d2a00ac015003a006c3fb899712b222c44ca8ba7186226744b3802316da2b041bd8af2804731844e3802316ca2bd48be82f320aa44cc18b912d0ca224ea011cc61138e087c55f837b15e10076112801d00120f3c00a84351aba1fdc39d8997132a267c2ef895918c230c442b88b123e210f421f829b0a7a16fc420401d802a008c00e80068053022c012c37f18fd007600083a10fee265c4ce899512ce0c844ac88b11c2a0a24618801c80472c2c4ee8ae5160e2c2434e87f7132e26744ca895918c2259c61882970cea3a8446a862f01dd007e0f884030475005600a87f7132e006400dc2af160d005600a87f7132e2654618899d12ce001c00d800112b222c463083950642041470a8973003a204c5b68b6316de0f641eb86750c5a02ca00dcb0b02f62aca00ac2250fee265c630801b002a002200dc7f7132e2654618899d12ce006c003800112b222c46308397011614ac19081051c2a00744098b6d16de0f641eb8675016500760008c6112b2045c5ba8b67052e087a00dc001072e2c2408b93168033318400ac42d23e10026a058b0b13ba2c243d98018800f2c6c3098a98800b0c8c000c01b00020014004809f02060384003836901fa05940878e590806005403c8ba3134a30c40ed8820800f007400386b10012007c054801b01c20004081809f0212001436880e90342221442588d31b2602f48ad88ff11fa31846188ba11a3a3a64228924d0045007600380150642007200ac009000a1be4669877b0029007e00d800901c20004081809f02120014368801f01d20684003830f110a212c35888d31b260a1c47f88fd18c230c45d08d1d1d324934644914700471d640a0893a803f0024003801f021e00740d9801b001203840008103024e027a00fc0050036007a00ec0090002006c4b680228013000408c87f7132a30c44cf8857001200745578029133a379440480248053002400d8ae100022b3c5e9822125f220749974025803600245708001159e49b48008d7c803b006c00480010fee2654618800501ea007406d8150803b0004004800528461dec19882208013000408c8331003a0f7c00d87f7132e327c65c8009134e0bf4587874310960c84a6d401f86420b7a00ec001023209cc3fb4005800a006c07080950f0600560008103002a26dc02040158002040c04f801b18c200245d0802d05ed0016000801501ee0014339803f003a007c0128b150be600a2012c01f003a005400080f7007e031c35880050ce600944fe8b4115ea4fdc187805f110a18344698d9301920a1c69b814511f900961ef800101ee1e0c46f8051195a009465a8dc3132e2674206840f0c6218cc6308cb91bca259c4ec85c30b7e20e45d0889f10361b5c7b480c5204500a600080f700362c7c573898d162a)) (q (ReplayFast.packedGroup 6 0x24600a90cc811b02440004015800600540468f10802b00a404d81f9105e005204dc35f105e0d4c193918b19fa0d2c2e4408d8052006c03bc05103f101be54b837d15c900a651b800300de3c4402a815b00520002037c00306d2056c033c00100aa0094789866b27ba01bc1538171069e3ada02cc001072e0844664930b009a0ab407c403da282000201dc5b90f7e0e92019c82f007900b60008a07146d008e5298000803b000437c82308007000402c800280270dfc220400980021a04379808d00de036407885cc80070c840828023002600ec3fb8dbd0286265c4ce899512b231846f28c31280e000c7188033239252943bf85af23ee3554068400380260c8400e80230fee265c6308995186221b404f8959086a0024a5380010ce630c400185d506be00b404d839500ce01dc83980a79a0a00041ca8363189217b42138eac81370b74a59406780024bcc2018df3015d0076011801d042501060458000803b16bc0098321004600ec3fb899712b2318421a800907ae0414a038dbd0c4a000c00e8673014625d403b85730b9214ac25c401d8642041400980230b5e1fdc4cb895918c210d40049407132a2e9c618803b078e02b40338ef51c92431405340138642008c009801d19ea00ce082895918c2204c7188033079e2c4c58e8429162900ce584869f0791007601182130b5e004c19085d500821fdc4cb80b3003a04fc04d80328167008c0ad40418002000c37f85d50b5e004c19081050fee36f44cb899512b231846189407102638c486b809b1612010434f867307a1026e19081050fee265c63088131b7a1ecc059404195fa2c2458394f31dd644ac316879310bd004e04d8023294e000c0118321013610d43fb899718c2256400485d5063618943d980410ce6004c19081050fee265c630881312b22654011802d01662ba4579849b28a1004e000835f105e0e5411e869703321e8c057801303720adc8c840afa5fa163a020c1050fee265c630881307ae0f644ac9407132a30c49b98d291a721a7c41d83d1109a0fe489980410b71026e01180b50425019e19081051b7a008c00186d1013602cc0578066816b37042ea85af086a1ecc1908105004625cc40983c70fee265c4ac8009015a02ce1eb8321020a1fdc4cb8959280e26545d38c310286008c00186d1013602bc57994b9005a3a843c887930c5a21e2057c7f7132e256434f83d10ce6056a04dc09b15ed02b600093db037a256c8ec877680130414a0389731026050c5868b090d3e213400440ab80021e6c01b8a0718b2381409e84df00c24acc0e9808481470004503802b006e0e842e4804d057e218400b820f2625026e18b830a804700040118059825e000a011c0590136008c19080a3286e265c4ca8c6118622e9ca2d94f328fa0552051c3210136008c02c8003173e193464b94a88047028c02c809b0642008c9ad934f079e00ea011c0a300b2026c001834d0fee265c63091e10046120c3a980de8147016404d87f7132e31848f08625064200ec71880a3000600740a48f2281370004001809b0171020e3828082813f25cca2d941326e6037c69c83b5229d026e19080032656041402c809b013e28dc1a980a38b921244171409f80021b8c13086251b79026e000832100064cac0828059072a026c10b8dbd0c4a00e204dc001072a3c4c00e8b9f004a089c06e8f090cd609349ee408d8daa000202cc001011a000c02c809b013e028c00085990dfa0d4c50380390b92059c0ec813f025612bc0c2919f06e60aa477040a38006016404d80010b321bf41a9812b140e00e41b9802b02ce082c3d181bb05fe0a940e3409f8002026c00180590172003604f804b001a166437e8353025600e41b9933e813f000410883970731026e000800300b220bc01e80b8812f000402181a3049100f6000803d01234efc66b408d8172000a041d0d7000101660018a21146d00ee3fb8c6328b500ce0008b09022e2c32004c00516120a5c432400380763f2c19087f7132a30c44ce896700b219cc00180090d62020c019859b0bb23592041c00300121ac43fb899d132a259c618859b00661a9469691770cea047a019d4db161a2c84500803281030444000405980aa00ee01d800902420164109403b801200ec0ad4057812e015a03fc001072a472c1af805103c623ec708808d27ba477c05d93bb06b6213c13b40698642000403483951b8e100c45a914b128d000e004800300fe061c090821280d7000473d86cd03c6025a013c027000220bc1ca806b03360d740dc80ab19a1009e00085a500960c84384823d105e04342af809b01ce0d6c25882fb004e154c2b887b080ff000c51b407d80020e5402fcf130abe016e25a837f0b91010617883a4807f00041ca80650abe01b44a38c4901f6477c0cf81e30a41000e02d87f7132a30c42ea803f0012017c339802d00fa01d40208af9000601fa03ac00106be0e5402891cb00ea01ac1fb835d236e34f405d80d3012e09dc190856f070e380203ac001072a472c1af855f06b60c846e3840306c201d407c407d8fee265401f85d500be19cc016805b186226744b38009018201ec0208ae900fa01fe1908af680fb1e2c12c818e80f700042d2835f072a08f40568a6f239627440f281f31772157c03ad22500e70ddc13b406580020e5403483f71e1634f4183405f80aa) (ReplayFast.packedGroup 6 0x2a40028027013a17fc058404780060c8400880050126043c17b809500fa03a410d841303f634fc001813280870cc400180430662000c02380050126043c04a82f7064204040058011012e042c03d83cc812f000c04586a5014a18a46a38cab135a26944b88c310e6629ec13383b90fa6206488440478006026c085809d000a01f41988003000a024c08780e906f202540fd84350f660bdc10d84131e3234fc46e88e11b2600443ca879718c223a463889b90ec6421c8998fbf0e3a011c0584055811618cc04685ef117e01540d8408d811618c431985be800b0cc4002407790ae0b82037d0e923e1015632b86550e5d001600180050087040c17b802d8642000c00580112491007e6c8881e800b0cc4001801f014a001404a80790d3a0bdc02a80e90436104c016810f03f6010c05485a302663ee2021c003012a07ec2098043020200440998bc48087000c03c84130d3a027451688e112ce36643bd81f9105e1664102874d03e500b600182f700aa03a4209821b003e029404a80790d3a089419081010016004402180a9035e168c4b789b9043a0e0c921873112ae098c13382650caa224c44e8921005a42bc35d40438006022c19080110016040402a821b01d2007c0528005012a01e434e835f008602c40f5804d248e02bc8078d69098a130c2d3895717e225ac6968e7f0e6207c43b2806f124607cc28a8bb91dd9010e1af882f0086462c1ad809e80ab007c0028077030d007e1988003000a026c054809d06a620bc04a82f7003e03a410d83210202004402a84491372364c25183c10162023408740558c9a462c109401f813602b4109400586620154001801f043603a417b810b012a0014087809d0006022c03c81ff03f6104c1bc8a2d1a7e23746c9879512b231844dc90850a624154899893a800b007c0318003011608942d782f701d2104c04a80790d3a17541908101001600448bb8cab000a26da00fc00305ee000c04a8079006e0c84080801100da258c4db8a0d003e45da045c0030211019e04b806707d1018604586c0808b01b44db402b8dfe15cc04580610056082c6fa8d11008a095c925927f0f9e1f44348400598c2204c0a189590d6e0a5c42680050c9216b40d3890680030dbc00040b589e20002059cd3d000101860308000815f05cc00040a7847a0002051c55f0001025e8db800081271694000409183720002043c0870001022e5038000811302e40004083a77e0002002c00505a901be667800080db045c000406ba8060002034c66b0001019e8e5800080bf477c000405998ca0002025cc2f000101066248000806f0e54000402d800a0732014c3eb0001006e1fa8000802f078c000400787420002001c3310006005c17a801b03f200040018017009e0444003401b8002000c00b804f06d2001c0f188fb022234f482094fb01b20134043832507f9001e0008003002e013c003801b04224bcc66480831cde28cc0be805924e6138c378401b97820e3c60b40178036005c0c340218002157c0cd8068802f00a400d8003002e01dc788401b8002006c0018369002e017c788401b8002005c0018f110096001c1b48021003603b410b9403010e43340008f130072059c32083f527ba134c76c868d0d1e380a00dca370036056a010cc170722144a00dcf1106d2019a00bc001003602e400d8017000e000c1b48021219a00040518dfd24fd00860008003006e005c00393f90036035449a875306d2010401089a5186200b499c4021800220444098625078e00e41a1802104f500b60018037005a104c1be800727f220841908688808300042228641011500de000801b0172000400d8089002e000c1b480371e26022c03681670425006e035801b008207e2016c06f0005006e00d8007005a000a035c01b002e001c0018369005a00040f1833f01b21b04036808a80370004048801b00d60444a534091803601ac03f8016803700040358d3d0cd60fdc00384f9003501ae0038c1700d618349c0406b8002000c003801706d23c4c045806d0c82059c049804d029e110200bca3702b60f0c0038003002e00b40ad804180021c44118402daa460df460b4017802e056a00dc4b51f0a01aa00bc0010222001c30b8613182d001e00d802d0036000c78880010036001c37f8303002e20bc020804d02e61fa43f587a3013e15440cc867e8083000404b8cd7008619ac2a881c30f45004e00080130081005e51b801b00063c44001800706d2023c37f8091009a064c0e0801717ba0622048ca21000d023e000820b1e05006e003800306d2006c8d182f48037000400d80b9000d006e003800306d2024400a803304250056000801b002a0f7404787a109c2198405b8d6d014d024651b8421000d005637f94d106060fb2003c003002a001c027402d809e000a003c01500060bd40168187002a001c0168003015e00040fc8c59064e0c841ac84c105422704973402d802a001c001836901220d4c01640af954e0e3c58f402d8002084c016826102ce00ac10482ff04a902460008c59140e00ac19d83fd05fe09541048578800f005400382f50005001e00080150cfa000c1908105000e0a841c78aa722c22a5a00ac09100063c4400a90cd005200540c380ad80020d4c01c85c90b9a12bca004091802a00a4048808d030d027e000866b037e092421982db0b39))) (q (q (ReplayFast.packedGroup 5 0x48405280070152168c007832102021a9400980e9002a0bdc025810f1c1a258c4b38d8f18c226ec4c08c95102247f482c8054802b002435287830c4e1282009c3310006001404580090322002c090800f0642040404a808105da043c35280a5000e02a42d1867309d61e0c17b8627058e371c01080490dd22154295892d12fe514a007c005000600ba003c00302420144074800f0202004c00b800700be04ea009c00900061e0c0878ec100e1003e004800300a203a4404805305ee086c03484a10826008c4dc810f1b2628b404e400b8006042c04a800b0642002400280030f060d1c080809700e1002e001800b01d2001400181910966025427c80250b9233a408780b5148618940fd873f1dc6385c0fa400b8012001400180dd032202543c180650146002c9b58003000a042c0528629007e0c8420183471955002e001800500b60642004c00500060382002c00501120014004800a801b021c2e6400b8662000c045809d00f216bc17b800f0ce6004c087801502060f3c1c5800b01d2086c00680a91a96237463088e923e244ac6398e570eba04e43db400d800603a40818407079e00145108ff118c223a48f880a118e60eec39f879b0c4a097c042400b80060bdc00a81030026043c007809d000a0034058801901520c84001808b00f2101c1e78101001608640509249246e01bc4d689b10f22195c24c829d00ed00660018079000a003c00a800d02060bdc055800b0432079c0374015801e00140198213002a003c417835f06a604ec2e692950d290056009800f000a00dc00a821700d6021c053800506a600642128cd102b21e8426e83870af900660028037002a01040488ceb24e605fc03940138006003c17b809d0026040c01480e9005602a46a5801911b900ae0028305009a00aa009c0050dfe0c0c9828083105e497c3f58597013d003e00182f7013a042c009810f001e040c1c5802c801f000c009810f02160bdc04e803d01d20de400791b50151003e001808b0baa027408780e906f20bdc209821b00f216bc002842d0642040410c8035016208cc01889ab1ba6364c4668ee91ab60c2423f80e5001d00c61bc8413138e415401c89b91ba6364c46691d91dd2356c23f80308073022c2098c891d4200ea01ac00301d21b8c01c8ff10c4a00d201ec01300c6001401b83dd0f4213846b6806b0186021a009c00302160bdc04e8013020600a4027802d885a4a22014c03d0009004e0028007011e004a013c029006e016403340058662000c17b8005002300b408140058006010c0548047014a168c04a83210202004400582f7012e042c00280e9043638ca002c0030086) (ReplayFast.packedGroup 4 0xc8400180090116002c007896d0152168c3138451009242d420489ab135a23344b883b90e65004e003803707ba0d3c96e400d801e000c002832105ee25b40068011a492040a006c321000600240458007000a002c007821900f225b401b80110152004c05882cd036e01b41a9897f136e085c84b90b50fa60bc44908bd7001a11e428a4013800600240058011015200dc03c80ad021601146b140118642001c00180050012002c01b807912da03b41ee810b069e2e7c058858921de01b44bf400b8642000c0804007800601c4001801100060014004808b012a001c058878306420d1c08086a50352002c087801301d2007c706896312ce363c63089bb1302371c8fe9059212e1ee46ea8e97103602344ba401380060c8400380b1012a0054054801300e1005600280030012022c0c88007001600dc04a80b1064204040d4810b068e0bb4352878300ae009c052807505ee226c31385a70e9621ec4dc89b7192a40bc3f8891f10da08fc2e1400b800a000c004808b012a001c0588321020206a4085834705da1a943c1819100960bdc00980a9001603a4a3b84a1082616144db80992436318428a8e97205e2542009c00500060024045834702020bb435284c71da6093c42a8962801702cc00d806100fd001e00280030012002c04a87830322)) (q (ReplayFast.packedGroup 3 0xc1908005000e0034000896d01d20bdc2098cab0022004c08780a50c52042c1a680a914520272009c01d000d00460028321000e000c005808b0012003c4b6800101d2104c7d489b718c23a5c1ec902f13763794655800d0b5e4cac0588bb511f2392a006c00300e20c84045800f0012000c0058005043201e400080e912da3ea420989b70c4e32ac90f8c61090e14bca2d89c707b2017449385150aae392a000c3310642003c001800505ee25b4008800305ee00340008013030d00060028321000e000c004800f0002043c4b6807d2462040a006c321001e001400182f712da086400680a5002a004c0084015800a) (q (ReplayFast.packedGroup 2 0xc8400780030002040c4b6924900e1000619880050642000c004800f0016022c006800101d225b417b821b1f52104c4dc89b7137632ac6c98c611bca40bc74b83d9002202940468fcd0c6221ec2e1891f0026043c00380b11c960b1c33d85810a2a1cbc90d86ad0eca03ac1aa822b1e8d001e007800b0012) (ReplayFast.packedGroup 0 0xa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473544 : (runProg 6 (evenMask 217) (s2473544,get4 s2473544 0) p2473544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h44 h45 h52 h58 h59 h62 h63 h64 h76 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473544 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z3929,Z919,Z919⟩,(R Z1533 u126 126),(R u44 Z2233 44)⟩,⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),(R Z2459 u64 64)⟩,⟨⟨(R Z525 u76 76),Z3616,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1204,Z4079,Z1204,Z1204⟩,Z1841,Z2681⟩,⟨⟨(R u71 Z732 71),Z3828,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1387,Z2017,Z2810⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z949,Z3951,Z949,Z949⟩,Z1562,(R u125 Z2322 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),(R (R Z4023 u45 45) u76 76),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R u57 Z2496 57)⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨Z1237,Z4097,Z1237,Z1237⟩,Z1890,Z2697⟩,⟨⟨(R Z791 u76 76),Z3866,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1412,Z2063,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z981,Z3967,Z981,Z981⟩,(R Z1611 u64 64),Z2366⟩,⟨⟨Z421,Z3525,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4041,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,Z2580⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4117,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2754⟩,⟨⟨Z849,Z3896,Z849,Z849⟩,(R Z1453 u61 61),(R u44 Z2132 44),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3373,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1009,Z3987,Z1009,Z1009⟩,Z1627,Z2413⟩,⟨⟨(R Z473 u76 76),Z3577,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1168,Z4059,Z1168,Z1168⟩,Z1789,Z2626⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4137 u45 45),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2776⟩,⟨⟨Z884,Z3913,Z884,Z884⟩,(R u62 Z1496 62),Z2183,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3933,Z926,Z926⟩,Z1539,(R u44 Z2237 44)⟩,⟨⟨(R u71 Z309 71),Z3437,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4007,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2470⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,⟨Z1213,Z4083,Z1213,Z1213⟩,(R Z1849 u108 108),Z2685⟩,⟨⟨Z749,Z3833,Z749,Z749⟩,Z1391,Z2028,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3307,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z953,Z3955,Z953,Z953⟩,Z1571,(R u62 Z2341 62)⟩,⟨⟨(R u1 Z370 1),Z3505,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),(R Z4027 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4103,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1902 u69 69),Z2701⟩,⟨⟨(R u1 Z802 1),Z3875,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1422 u76 76),(R u57 Z2078 57),(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z163,Z3325,Z163,Z163⟩,⟨Z986,Z3971,Z986,Z986⟩,Z1615,(R Z2380 u126 126)⟩,⟨⟨Z431,Z3550,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4045,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1336,(R Z4123 u45 45),Z1336,Z1336⟩,(R u70 Z1946 70),(R u62 Z2758 62)⟩,⟨⟨Z860,Z3901,Z860,Z860⟩,Z1482,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2890⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3991,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,(R Z2429 u127 127)⟩,⟨⟨Z484,Z3591,Z484,Z484⟩,⟨Z1178,Z4065,Z1178,Z1178⟩,Z1798,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R u71 Z1988 71),Z2785⟩,⟨⟨Z894,Z3917,Z894,Z894⟩,Z1502,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R Z3943 u76 76),Z933,Z933⟩,(R u63 Z1544 63),(R u44 Z2241 44)⟩,⟨⟨(R u71 Z313 71),Z3446,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z4015 u76 76),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R Z2482 u108 108)⟩,⟨⟨Z548,Z3642,Z548,Z548⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1858,Z2689⟩,⟨⟨Z760,Z3841,Z760,Z760⟩,Z1395,Z2043,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3311 u126 126) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z3959,Z972,Z972⟩,(R Z1584 u127 127),(R u62 Z2346 62)⟩,⟨⟨(R u1 Z379 1),Z3512,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4033,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2541⟩,⟨⟨Z633,Z3703,Z633,Z633⟩,⟨(R Z1295 u58 58),Z4107,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3879,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,(R u44 Z2118 44),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3333,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z995,(R Z3979 u76 76),Z995,Z995⟩,Z1619,(R u63 Z2390 63)⟩,⟨⟨Z443,Z3564,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4051,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,Z2594⟩,⟨⟨(R u70 Z676 70),Z3765,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1346 u59 59),Z4127,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1951 70),(R u62 Z2762 62)⟩,⟨⟨Z870,Z3905,Z870,Z870⟩,Z1486,(R (R Z2168 u105 105) u122 122),Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z3995,Z1034,Z1034⟩,Z1636,(R Z2434 u127 127)⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,⟨Z1187,Z4069,Z1187,Z1187⟩,(R u44 Z1804 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3806,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1379,Z4149,Z1379,Z1379⟩,(R u71 Z1997 71),(R Z2800 u126 126)⟩,⟨⟨Z898,(R Z3921 u45 45),Z898,Z898⟩,Z1512,(R u44 Z2225 44),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3947,Z942,Z942⟩,(R u63 Z1552 63),(R u125 Z2305 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3481,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4019 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,(R Z2486 u108 108)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3654,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 Z1231 57),(R Z4093 u45 45),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1881,Z2693⟩,⟨⟨Z775,Z3860,Z775,Z775⟩,Z1405,Z2054,Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),Z3963,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1598,Z2357⟩,⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3719,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,(R u6 Z1923 6),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1439,Z2124,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1623,(R Z2404 u45 45)⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4055,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,⟨Z1354,(R Z4133 u45 45),Z1354,Z1354⟩,(R u7 Z1965 7),(R u62 Z2767 62)⟩,⟨⟨Z876,Z3909,Z876,Z876⟩,(R u62 Z1491 62),(R u44 Z2175 44),Z2901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3410,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z3999,Z1043,Z1043⟩,Z1640,(R u44 Z2440 44)⟩,⟨⟨Z516,Z3611,Z516,Z516⟩,⟨Z1196,Z4073,Z1196,Z1196⟩,Z1826,Z2677⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1383,Z4155,Z1383,Z1383⟩,(R u71 Z2003 71),(R Z2805 u126 126)⟩,⟨⟨Z905,Z3925,Z905,Z905⟩,(R Z1529 u126 126),(R u44 Z2229 44),Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3103 u108 108) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,Z3930,Z921,Z921⟩,Z1534,(R u44 Z2234 44)⟩,⟨⟨(R u71 Z302 71),Z3424,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4004,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),Z2464⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨Z1207,Z4080,Z1207,Z1207⟩,(R Z1846 u108 108),Z2682⟩,⟨⟨Z735,Z3829,Z735,Z735⟩,Z1388,Z2019,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z3952,Z950,Z950⟩,Z1563,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3498,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),(R Z4024 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,(R u57 Z2497 57)⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,⟨Z1269,Z4098,Z1269,Z1269⟩,Z1895,Z2698⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1414,(R u57 Z2067 57),Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z3968,Z982,Z982⟩,(R Z1612 u64 64),Z2368⟩,⟨⟨Z424,Z3531,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4042,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2583⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),Z4118,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R u62 Z2755 62)⟩,⟨⟨Z854,Z3897,Z854,Z854⟩,(R Z1454 u61 61),Z2135,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z3988,Z1013,Z1013⟩,Z1628,Z2415⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1170,Z4060,Z1170,Z1170⟩,Z1794,Z2627⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4140,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2780⟩,⟨⟨Z886,Z3914,Z886,Z886⟩,(R u62 Z1497 62),(R Z2196 u59 59),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z3934,Z928,Z928⟩,Z1540,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨(R u44 Z534 44),Z3633,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1214,Z4084,Z1214,Z1214⟩,(R Z1850 u108 108),Z2686⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,Z1392,Z2033,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3308,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,Z3956,Z956,Z956⟩,Z1572,Z2342⟩,⟨⟨(R u1 Z373 1),Z3508,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),(R Z4028 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),(R Z4104 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2704⟩,⟨⟨(R u1 Z804 1),Z3876,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1425 u76 76),(R u57 Z2080 57),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3327,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z988,Z3972,Z988,Z988⟩,Z1616,(R Z2381 u126 126)⟩,⟨⟨Z433,Z3551,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,Z4124,Z1339,Z1339⟩,(R u70 Z1947 70),Z2759⟩,⟨⟨Z863,Z3902,Z863,Z863⟩,Z1483,(R (R Z2165 u105 105) u108 108),Z2891⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3992,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1633,(R Z2431 u127 127)⟩,⟨⟨Z486,Z3593,Z486,Z486⟩,⟨Z1181,Z4066,Z1181,Z1181⟩,Z1799,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1376,Z4144,Z1376,Z1376⟩,(R u71 Z1991 71),Z2786⟩,⟨⟨Z895,Z3918,Z895,Z895⟩,Z1508,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z3944 u76 76),Z935,Z935⟩,(R u63 Z1547 63),(R u44 Z2242 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3469,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),(R Z4016 u76 76),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,(R Z2483 u108 108)⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4090,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1864,Z2690⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,Z1400,Z2045,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3312 u126 126) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z973 u52 52),Z3960,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1586 u127 127),(R u62 Z2348 62)⟩,⟨⟨(R u1 Z383 1),Z3514,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z4034,Z1105,Z1105⟩,Z1733,Z2548⟩,⟨⟨(R u6 Z635 6),Z3706,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1306,Z4108,Z1306,Z1306⟩,(R u6 Z1918 6),(R Z2722 u61 61)⟩,⟨⟨Z814,Z3880,Z814,Z814⟩,Z1429,(R u44 Z2119 44),Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3335,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,(R Z3980 u76 76),Z998,Z998⟩,Z1620,(R u63 Z2392 63)⟩,⟨⟨Z453,Z3566,Z453,Z453⟩,⟨(R u71 Z1150 71),Z4052,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1775,Z2607⟩,⟨⟨(R u70 Z677 70),Z3767,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1347 u59 59),Z4128,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,(R u62 Z2764 62)⟩,⟨⟨Z872,Z3906,Z872,Z872⟩,Z1487,(R (R Z2169 u108 108) u122 122),Z2896⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z3996,Z1035,Z1035⟩,Z1637,Z2435⟩,⟨⟨Z500,Z3606,Z500,Z500⟩,⟨Z1189,Z4070,Z1189,Z1189⟩,(R u44 Z1810 44),Z2674⟩,⟨⟨(R u71 Z720 71),Z3811,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1380,Z4150,Z1380,Z1380⟩,(R u71 Z1999 71),(R Z2801 u126 126)⟩,⟨⟨Z900,(R Z3922 u45 45),Z900,Z900⟩,Z1513,(R u44 Z2226 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z3948,Z945,Z945⟩,(R u63 Z1553 63),(R u125 Z2310 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4020 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,(R Z2487 u108 108)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3656,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u57 Z1232 57),Z4094,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1883,Z2694⟩,⟨⟨Z781,Z3861,Z781,Z781⟩,Z1406,Z2059,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),Z3964,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1601,Z2359⟩,⟨⟨(R u65 Z399 65),Z3521,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4038,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3725,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4114 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),(R u125 Z2728 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3884,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1450 u61 61),Z2126,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,Z1624,Z2409⟩,⟨⟨(R Z468 u76 76),Z3572,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3778,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1356,(R Z4134 u45 45),Z1356,Z1356⟩,(R u7 Z1967 7),(R u62 Z2768 62)⟩,⟨⟨Z878,Z3910,Z878,Z878⟩,Z1492,(R u44 Z2177 44),Z2902⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3412,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4000,Z1045,Z1045⟩,(R u1 Z1644 1),(R u44 Z2442 44)⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,⟨Z1198,Z4074,Z1198,Z1198⟩,Z1828,Z2678⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1384,Z4158,Z1384,Z1384⟩,(R u71 Z2004 71),Z2806⟩,⟨⟨Z907,Z3926,Z907,Z907⟩,(R Z1530 u126 126),(R u44 Z2230 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3104 u108 108) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z3931,Z924,Z924⟩,Z1535,(R u44 Z2235 44)⟩,⟨⟨(R u71 Z303 71),Z3425,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4005,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2465⟩,⟨⟨Z529,Z3619,Z529,Z529⟩,⟨Z1210,(R Z4081 u45 45),Z1210,Z1210⟩,(R Z1847 u108 108),Z2683⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,Z1389,Z2023,Z2812⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z35,Z35⟩,⟨Z951,Z3953,Z951,Z951⟩,Z1565,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),(R Z4025 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,(R u57 Z2499 57)⟩,⟨⟨Z613,Z3668,Z613,Z613⟩,⟨Z1274,Z4099,Z1274,Z1274⟩,(R Z1900 u69 69),Z2699⟩,⟨⟨(R u1 Z798 1),Z3873,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1416,(R u57 Z2072 57),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z3969,Z984,Z984⟩,(R Z1613 u64 64),Z2377⟩,⟨⟨Z427,Z3545,Z427,Z427⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2586⟩,⟨⟨(R u70 Z661 70),Z3752,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1322,Z4119,Z1322,Z1322⟩,(R u70 Z1941 70),Z2756⟩,⟨⟨Z856,Z3899,Z856,Z856⟩,(R Z1475 u89 89),(R Z2142 u58 58),Z2887⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3989,Z1019,Z1019⟩,Z1629,Z2419⟩,⟨⟨Z477,Z3582,Z477,Z477⟩,⟨Z1174,Z4063,Z1174,Z1174⟩,Z1795,Z2630⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1373 u123 123),Z4141,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),Z2782⟩,⟨⟨Z889,Z3915,Z889,Z889⟩,(R u62 Z1499 62),Z2214,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u125 Z3155 125) u126 126) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z3940,Z929,Z929⟩,(R u63 Z1541 63),(R u44 Z2239 44)⟩,⟨⟨(R u71 Z311 71),Z3443,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4009,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),Z2475⟩,⟨⟨(R u44 Z537 44),Z3635,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1215,Z4085,Z1215,Z1215⟩,(R Z1851 u108 108),Z2687⟩,⟨⟨Z755,Z3837,Z755,Z755⟩,Z1393,Z2034,Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3309,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z962,Z3957,Z962,Z962⟩,(R Z1582 u127 127),(R u62 Z2343 62)⟩,⟨⟨(R u1 Z376 1),Z3509,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),(R Z4029 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4105,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2707⟩,⟨⟨(R u1 Z806 1),Z3877,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1426 u76 76),(R Z2086 u45 45),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3328,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z990,Z3973,Z990,Z990⟩,Z1617,Z2382⟩,⟨⟨Z437,Z3555,Z437,Z437⟩,⟨(R u71 Z1144 71),Z4049,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1344 u59 59),Z4125,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1949 70),Z2760⟩,⟨⟨Z866,(R Z3903 u76 76),Z866,Z866⟩,Z1484,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2893⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1031,Z3993,Z1031,Z1031⟩,Z1634,(R Z2432 u127 127)⟩,⟨⟨Z490,Z3596,Z490,Z490⟩,⟨Z1184,Z4067,Z1184,Z1184⟩,Z1800,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1377,Z4147,Z1377,Z1377⟩,(R u71 Z1993 71),Z2791⟩,⟨⟨Z896,Z3919,Z896,Z896⟩,Z1509,(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3945,Z937,Z937⟩,(R u63 Z1549 63),(R u44 Z2243 44)⟩,⟨⟨Z315,Z3470,Z315,Z315⟩,⟨(R u6 Z1073 6),(R Z4017 u76 76),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,(R Z2484 u108 108)⟩,⟨⟨Z586,Z3645,Z586,Z586⟩,⟨(R u57 Z1226 57),Z4091,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1874 u5 5) u45 45),Z2691⟩,⟨⟨Z768,Z3858,Z768,Z768⟩,Z1402,Z2048,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3313 u126 126) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z974 u52 52),(R Z3961 u45 45),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1587,(R Z2351 u45 45)⟩,⟨⟨(R u1 Z386 1),Z3515,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,Z4035,Z1110,Z1110⟩,Z1736,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1307,Z4109,Z1307,Z1307⟩,(R u6 Z1920 6),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3881,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1430,(R u44 Z2121 44),Z2862⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3337,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z3981,Z999,Z999⟩,Z1621,(R u63 Z2399 63)⟩,⟨⟨Z454,Z3568,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4053,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1777,Z2610⟩,⟨⟨(R u70 Z679 70),Z3769,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1348 u59 59),Z4129,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1958,Z2765⟩,⟨⟨Z873,Z3907,Z873,Z873⟩,(R u62 Z1488 62),Z2170,Z2897⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,(R Z3997 u45 45),Z1037,Z1037⟩,Z1638,(R u44 Z2436 44)⟩,⟨⟨Z512,Z3608,Z512,Z512⟩,⟨Z1191,Z4071,Z1191,Z1191⟩,Z1812,Z2675⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1381,Z4153,Z1381,Z1381⟩,(R u71 Z2000 71),(R Z2803 u126 126)⟩,⟨⟨Z902,Z3923,Z902,Z902⟩,Z1518,(R u44 Z2227 44),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z3231 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z3949,Z947,Z947⟩,Z1555,(R u125 Z2316 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1079,(R Z4021 u76 76),Z1079,Z1079⟩,Z1710,(R u57 Z2490 57)⟩,⟨⟨Z607,Z3658,Z607,Z607⟩,⟨(R u57 Z1234 57),Z4095,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2695⟩,⟨⟨(R Z786 u76 76),Z3862,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1408,Z2060,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3965,Z978,Z978⟩,(R Z1609 u64 64),Z2360⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),(R Z4039 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3742,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4115,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),(R Z2749 u113 113)⟩,⟨⟨Z845,Z3886,Z845,Z845⟩,(R Z1451 u61 61),(R u44 Z2128 44),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,Z1625,Z2410⟩,⟨⟨(R Z469 u76 76),Z3574,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1158,Z4057,Z1158,Z1158⟩,Z1784,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1365,(R Z4135 u45 45),Z1365,Z1365⟩,(R u7 Z1968 7),(R u62 Z2770 62)⟩,⟨⟨Z880,Z3911,Z880,Z880⟩,Z1493,(R u44 Z2179 44),Z2903⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3413,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),(R u44 Z2446 44)⟩,⟨⟨(R Z521 u76 76),Z3614,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1200,Z4077,Z1200,Z1200⟩,Z1829,Z2679⟩,⟨⟨(R u71 Z729 71),Z3826,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1385,Z4159,Z1385,Z1385⟩,Z2005,Z2807⟩,⟨⟨Z913,Z3927,Z913,Z913⟩,(R Z1531 u126 126),(R u44 Z2231 44),(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,Z3932,Z925,Z925⟩,(R u63 Z1538 63),(R u44 Z2236 44)⟩,⟨⟨(R u71 Z308 71),Z3434,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4006,Z1057,Z1057⟩,(R u1 Z1658 1),Z2469⟩,⟨⟨(R u44 Z531 44),Z3620,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1212,Z4082,Z1212,Z1212⟩,Z1848,Z2684⟩,⟨⟨Z745,Z3832,Z745,Z745⟩,Z1390,Z2025,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z3954,Z952,Z952⟩,Z1566,Z2340⟩,⟨⟨Z368,Z3501,Z368,Z368⟩,⟨(R u70 Z1095 70),(R Z4026 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,(R u57 Z2502 57)⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1280,Z4102,Z1280,Z1280⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨(R u1 Z800 1),Z3874,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1419,(R u57 Z2074 57),Z2845⟩⟩,⟨⟨⟨Z161,Z3324,Z161,Z161⟩,⟨Z985,Z3970,Z985,Z985⟩,Z1614,(R Z2379 u126 126)⟩,⟨⟨Z428,Z3546,Z428,Z428⟩,⟨(R u7 Z1130 7),Z4044,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3754,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1327,Z4120,Z1327,Z1327⟩,(R u70 Z1944 70),Z2757⟩,⟨⟨Z858,Z3900,Z858,Z858⟩,Z1481,Z2161,Z2888⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z3990,Z1022,Z1022⟩,Z1630,Z2421⟩,⟨⟨Z480,Z3589,Z480,Z480⟩,⟨Z1176,Z4064,Z1176,Z1176⟩,Z1796,Z2639⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4142,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2783⟩,⟨⟨Z892,Z3916,Z892,Z892⟩,(R u62 Z1500 62),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u62 Z3178 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z3942,Z931,Z931⟩,(R u63 Z1543 63),(R u44 Z2240 44)⟩,⟨⟨(R u71 Z312 71),Z3445,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4010,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1687 u105 105) u113 113),Z2476⟩,⟨⟨(R u44 Z540 44),Z3641,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1220 57),Z4086,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,Z2688⟩,⟨⟨Z758,Z3839,Z758,Z758⟩,Z1394,Z2042,Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3310,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z3958,Z963,Z963⟩,(R Z1583 u127 127),(R u62 Z2345 62)⟩,⟨⟨(R u1 Z377 1),Z3510,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4032,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,Z2511⟩,⟨⟨(R Z630 u69 69),Z3701,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1294 u58 58),Z4106,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),Z2713⟩,⟨⟨(R u1 Z809 1),Z3878,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1427 u76 76),Z2117,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3331,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z3974,Z992,Z992⟩,Z1618,(R u63 Z2388 63)⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4050,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1345 u59 59),Z4126,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1950 70),(R u62 Z2761 62)⟩,⟨⟨Z868,(R Z3904 u76 76),Z868,Z868⟩,(R u62 Z1485 62),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2894⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z3994,Z1032,Z1032⟩,Z1635,(R Z2433 u127 127)⟩,⟨⟨Z493,Z3598,Z493,Z493⟩,⟨Z1186,(R Z4068 u45 45),Z1186,Z1186⟩,(R u44 Z1801 44),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3805,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1378,Z4148,Z1378,Z1378⟩,(R u71 Z1994 71),Z2792⟩,⟨⟨Z897,Z3920,Z897,Z897⟩,Z1510,(R u44 Z2224 44),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3946,Z939,Z939⟩,(R u63 Z1550 63),(R u44 Z2247 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3472,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4018 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2485⟩,⟨⟨Z592,Z3651,Z592,Z592⟩,⟨(R u57 Z1229 57),Z4092,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,Z2692⟩,⟨⟨Z769,Z3859,Z769,Z769⟩,Z1403,Z2051,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3314 u126 126) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),(R Z3962 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1589,Z2356⟩,⟨⟨Z391,Z3517,Z391,Z391⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1309,Z4110,Z1309,Z1309⟩,(R u6 Z1921 6),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3882,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1433,Z2122,Z2863⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1622,(R u63 Z2401 63)⟩,⟨⟨Z457,Z3569,Z457,Z457⟩,⟨(R u71 Z1153 71),(R Z4054 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z682,Z3775,Z682,Z682⟩,⟨Z1353,(R Z4132 u45 45),Z1353,Z1353⟩,(R u7 Z1962 7),Z2766⟩,⟨⟨Z875,Z3908,Z875,Z875⟩,(R u62 Z1490 62),(R u44 Z2171 44),Z2899⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3403,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1041,(R Z3998 u45 45),Z1041,Z1041⟩,Z1639,Z2437⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,⟨Z1194,Z4072,Z1194,Z1194⟩,(R Z1822 u52 52),Z2676⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1382,Z4154,Z1382,Z1382⟩,(R u71 Z2002 71),(R Z2804 u126 126)⟩,⟨⟨Z903,Z3924,Z903,Z903⟩,Z1519,(R u44 Z2228 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,Z3950,Z948,Z948⟩,Z1561,(R u125 Z2318 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4022 u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,(R u57 Z2493 57)⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨(R u57 Z1235 57),Z4096,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,Z2696⟩,⟨⟨(R Z787 u76 76),Z3864,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1410,Z2061,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3966,Z979,Z979⟩,(R Z1610 u64 64),Z2362⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3524,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z4040,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,Z2579⟩,⟨⟨(R u6 Z648 6),Z3743,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4116,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2753⟩,⟨⟨Z847,Z3895,Z847,Z847⟩,(R Z1452 u61 61),(R u44 Z2130 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3372,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,Z1626,Z2412⟩,⟨⟨Z472,Z3575,Z472,Z472⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,Z1786,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3783,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4136 u45 45),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1971 7),(R u62 Z2771 62)⟩,⟨⟨Z882,Z3912,Z882,Z882⟩,(R u62 Z1494 62),Z2181,Z2904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),(R u44 Z2448 44)⟩,⟨⟨(R Z522 u76 76),Z3615,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1202,Z4078,Z1202,Z1202⟩,Z1837,Z2680⟩,⟨⟨(R u71 Z730 71),Z3827,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1386,Z4162,Z1386,Z1386⟩,Z2011,(R u63 Z2808 63)⟩,⟨⟨Z916,Z3928,Z916,Z916⟩,(R Z1532 u126 126),(R u44 Z2232 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473544 ok2473544)
