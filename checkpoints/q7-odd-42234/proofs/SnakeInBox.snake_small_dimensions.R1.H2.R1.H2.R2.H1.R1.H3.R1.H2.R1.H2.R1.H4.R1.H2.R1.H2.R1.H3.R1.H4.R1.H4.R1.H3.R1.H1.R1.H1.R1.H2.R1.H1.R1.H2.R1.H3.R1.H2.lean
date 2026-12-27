import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2465320 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507192074417) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 12482723845) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 6510157849)) (node (node (lf 253959) (lf 141303419248833) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 13422960712) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 123710025162911)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 1908841)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 62128917192777) (lf 68727060930661))) (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 16107044869) (lf 3154452519) (lf 3154452519)) (lf 4362592287) (lf 122610245001371)) (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 123710025113761)) (node (node (lf 6789122479188201341064) (lf 3522871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 119861129461846) (lf 483379) (lf 483379)) (lf 1053962173398221003) (lf 57731139051561)) (node (node (lf 12819095703) (lf 3359083) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 8855446076609772716176) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 140754200363192) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 12483354682) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356260913) (lf 8389402717)) (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 811075)) (node (node (lf 120407060603027) (lf 3195205) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 1117024664621449384)) (node (node (lf 106113677893785) (lf 3424627) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 761877) (lf 7584211051))) (node (node (node (lf 368669) (lf 7449862207) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 16107233392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 1135030266232406172)) (node (node (lf 810733705035423876) (lf 3277089) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (lf 4362543157) (lf 14027448523) (lf 130307900137643)) (node (node (lf 11476967587) (lf 3441021) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 712777) (lf 131957436268750)))) (node (node (node (node (lf 286739) (lf 132507057856721) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 13422362629) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 1794139)) (node (node (lf 9961593105864873607174) (lf 1157563658807279808) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 14630920282) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 1008928926440472734)) (node (node (lf 3825410069) (lf 3309873) (lf 3825410069) (lf 3825410069)) (node (lf 106114751766697) (lf 128655746220096) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 7047258153)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 114912858317001) (lf 68727060930605))) (node (node (node (lf 172037) (lf 811059) (lf 172037) (lf 172037)) (node (lf 319523) (lf 16912449541) (lf 319523) (lf 319523)) (lf 516155) (lf 999920078253801626)) (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 105563317338136) (lf 15906218155) (lf 15906218155)) (lf 1026930679425286276) (lf 141302345375905)) (node (node (lf 828750302635278472) (lf 3522875) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 66527500509225)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 679955) (lf 132507057823917))) (node (node (node (lf 40134926082057) (lf 208915598770236) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 13422878792) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779502624) (lf 8389369885)) (node (node (lf 3556941843) (lf 3326223) (lf 3556941843) (lf 3556941843)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 963883583378350214) (lf 1876069)) (node (node (lf 120409073901723) (lf 3227975) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366241058964) (lf 136354743648356) (lf 103366241058964) (lf 103366241058964)) (lf 15906611405) (lf 1925227)) (node (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 1761367) (lf 7584210991))) (node (node (node (lf 1286289) (lf 7382745150) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 16912539772) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 6510338127)) (node (node (lf 5838675991) (lf 3195173) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 138550545711156) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 127558718357668)) (node (node (lf 10805813403) (lf 3490133) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 8120967255) (lf 1974385)))) (node (node (node (node (lf 1204357) (lf 132507057660081) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 52232909905947)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 53332690051153)) (node (node (lf 101715094462613) (lf 3424565) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 117661166649416) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129206375243971) (lf 8121032777)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 132506252353743) (lf 110016824881924623630434348))) (node (node (node (lf 1220741) (lf 2031830) (lf 1220741) (lf 1220741)) (node (lf 92370185240710) (lf 1187975) (lf 92370185240710) (lf 92370185240710)) (lf 516127) (lf 6510321755)) (node (node (lf 1543675923) (lf 3293449) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 123155503644696) (lf 12684992677) (lf 12684992677)) (lf 4899528771) (lf 9445746397716005126304)) (node (node (lf 50031738724379) (lf 3309885) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 6241755205) (lf 136904835899593)) (node (node (lf 53330676293657) (lf 3285391) (lf 53330676293657) (lf 53330676293657)) (lf 11584825526706189451290) (lf 6107586579) (lf 139104127590573))) (node (node (node (lf 110512261243017) (lf 141304224653501) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 14630838362) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 139103053766861)) (node (node (lf 3557007381) (lf 3277079) (lf 3557007381) (lf 3557007381)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 4899528773) (lf 13134568226422340206660)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (node (lf 4228276263) (lf 138554169589866) (lf 4228276263) (lf 4228276263)) (lf 5436465223) (lf 59930565173291)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 52232641372183) (lf 7449960527))) (node (node (node (lf 1679493) (lf 141304224751841) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 6376087583)) (node (node (lf 87421443301523) (lf 3408169) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 936859236700815496) (lf 7449944103)) (node (node (lf 10805813397) (lf 3227993) (lf 10805813397) (lf 10805813397)) (lf 8120639529) (lf 16040714439) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 1089553) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 8120885273) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335431) (lf 141303419117745) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592315) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 16107315312) (lf 4094042157) (lf 4094042157)) (lf 6778626117) (lf 123710025212113)) (node (node (lf 88520954912905) (lf 3408183) (lf 88520954912905) (lf 88520954912905)) (node (lf 434227) (lf 128656283091016) (lf 434227) (lf 434227)) (lf 129207314800843) (lf 62129454227529)) (node (node (lf 14966595743) (lf 3424615) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 132506252353737) (lf 132507057873069))) (node (node (node (lf 73735) (lf 17249018089) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 11275395112) (lf 26940786663461) (lf 26940786663461)) (lf 105565935583390) (lf 8389369947)) (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (lf 5839118407) (lf 7181475939)) (node (node (lf 10404368998033204142098) (lf 3440961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 138553095848026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 136905372803241)) (node (node (lf 123705863954589) (lf 3457393) (lf 123705863954589) (lf 123705863954589)) (lf 103916399583387) (lf 6241804357) (lf 9298240007368015970476))) (node (node (node (lf 237585) (lf 140754468831420) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 15301927012) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 1135030266232520908)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 13134568226422339960868)) (node (node (lf 6241361947) (lf 3342667) (lf 6241361947) (lf 6241361947)) (lf 1396146674166186006) (lf 7449731147) (lf 13355938164705535475754)) (node (node (lf 3422904355) (lf 3219847) (lf 3422904355) (lf 3422904355)) (lf 35738221977645) (lf 14967038103) (lf 909391))) (node (node (node (lf 918828892453732484) (lf 141304224555201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 12483436602) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 123710025195735)) (node (node (lf 711652314142883974) (lf 3162411) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 91882494649641645491191824) (lf 131953878499386) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044949476249731208) (lf 1612349146718289958)) (node (node (lf 14832345237) (lf 3162463) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 62127843434569) (lf 59930565189709)) (node (node (lf 88255274378863047984037892) (lf 11274616837) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 991305) (lf 141303419363565))))) (node (node (node (node (node (lf 155655) (lf 141303419363537) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 12483338298) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 8120967193)) (node (node (lf 647175) (lf 1157563659344281824) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 14362001425) (lf 129205167055019) (lf 129205167055019)) (lf 5570650179) (lf 122610245099727)) (node (node (lf 1677910037) (lf 3326251) (lf 1677910037) (lf 1677910037)) (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 7584161893)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 101553310987325458780586000) (lf 62129722662989))) (node (node (node (lf 873787397950718084) (lf 9445818464106941382832) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 16107217008) (lf 3154452519) (lf 3154452519)) (lf 532543) (lf 122060556427466)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 141302345490593)) (node (node (lf 720660063086346376) (lf 3359035) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 1679437) (lf 66528037642313)) (node (node (lf 14966579351) (lf 3391851) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 712787) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 12885426183) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738221944865) (lf 68725987057741)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 811043)) (node (node (lf 120409073885339) (lf 3227973) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442524836) (lf 138553498501216) (lf 103366442524836) (lf 103366442524836)) (lf 15906513101) (lf 1080992018976014504)) (node (node (lf 123705863938201) (lf 3473779) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 565269) (lf 7584211051))) (node (node (node (lf 630813) (lf 901214) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 16643981319) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 1826911)) (node (node (lf 1237015) (lf 3293473) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 129757943210180)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 14027448519) (lf 131407411765419)) (node (node (lf 11476983971) (lf 3473789) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 991319) (lf 131957436268718)))) (node (node (node (node (lf 548883) (lf 132507057856689) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 13422862408) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 52233044189259)) (node (node (lf 1302673) (lf 1157561459784024256) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 15033171985) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 84626873552489231146975240) (lf 3326257) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 8121098345)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 123709085573325) (lf 68726792429645))) (node (node (node (lf 303109) (lf 679987) (lf 303109) (lf 303109)) (node (lf 385063) (lf 16912523388) (lf 385063) (lf 385063)) (lf 4228341807) (lf 120960977551514)) (node (node (lf 1319057) (lf 3178761) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 109961363914776) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 1153045214564942032)) (node (node (lf 828750302635262088) (lf 3178813) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 3195245) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051498) (lf 6107619411) (lf 139104396091597))) (node (node (node (lf 79790579942186610048679940) (lf 208915598639164) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 14362001415) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 123709890977997)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 963883583311200390) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 61030211084387)) (node (node (lf 8264866511433774596240) (lf 3375481) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026781) (lf 6376054807) (lf 7584211023))) (node (node (node (lf 1417361) (lf 7382745150) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 10200743953) (lf 58827831877675) (lf 58827831877675)) (lf 141300197630113) (lf 6510338079)) (node (node (lf 5838659603) (lf 3227941) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446959) (lf 105565599039546) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3408215) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 14966972619) (lf 129758144315562)) (node (node (lf 55528088969251) (lf 57349) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 6510272537) (lf 62129856946225)))) (node (node (node (node (lf 1335429) (lf 141303419314385) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 15704342545) (lf 4094009387) (lf 4094009387)) (lf 6778560579) (lf 6510338129)) (node (node (lf 88520954929289) (lf 3473717) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 119860189937736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 8121032745)) (node (node (lf 10805829787) (lf 3539301) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 123709085556937) (lf 132507057873125))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 95668787273862) (lf 10200743943) (lf 95668787273862) (lf 95668787273862)) (lf 106115691405487) (lf 68725987057755)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 5302198343) (lf 1153045214564843680)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (lf 7315497029) (lf 136904835899561)) (node (node (lf 87045020344130017658339344) (lf 3375473) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834533905444192282) (lf 761939) (lf 9298240007368016167116))) (node (node (node (lf 6198790635083801870468) (lf 141304224522429) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 15033171975) (lf 128105521160357) (lf 128105521160357)) (lf 106115691389089) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3424537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 5436416071) (lf 13134568226422340206628)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (node (lf 3422871575) (lf 136355548954736) (lf 3422871575) (lf 3422871575)) (lf 6376005711) (lf 61030076801099)) (node (node (lf 2885984291) (lf 3473785) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 12617996332616565440534) (lf 7449960495))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 6376054863)) (node (node (lf 118207768879251) (lf 3424553) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 123157785346106) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 7449894951)) (node (node (lf 12684894365) (lf 3359067) (lf 12684894365) (lf 12684894365)) (lf 8120639513) (lf 16040845519) (lf 68727060930667)) (node (node (lf 55528894308389) (lf 1187973) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 794697) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014928) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 122610379350219)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 97926681079912863791333380) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3424567) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 10671579287) (lf 3457383) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 8265082710607389065360) (lf 139104127639781))) (node (node (node (lf 188423) (lf 17249018041) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 12080021511) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105565935485086) (lf 6241869853)) (node (node (lf 3422773267) (lf 3293453) (lf 3422773267) (lf 3422773267)) (node (lf 3288719403) (lf 138548666662936) (lf 3288719403) (lf 3288719403)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 125359358771296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 132506789159081)) (node (node (lf 106113677910169) (lf 3482023) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 6241804309) (lf 9298226494919463764140))) (node (node (node (lf 368657) (lf 140754468700348) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 15704342535) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744801) (lf 1008927827197264028)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (lf 4899512329) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (lf 1396149973103722518) (lf 6375989319) (lf 13355938164705535279146)) (node (node (lf 6644129827) (lf 3375485) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 14430036119) (lf 909359))) (node (node (node (lf 253969) (lf 141303956250849) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 963853893275631750) (lf 3195179) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 91882494649641645356941328) (lf 136351925076026) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1663051) (lf 1612345847780524070)) (node (node (lf 14832607389) (lf 3211615) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 62128917192783) (lf 59930565189677)) (node (node (lf 88255274414894044026257412) (lf 11275378728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021021) (lf 598041) (lf 132507192107217))))) (node (node (node (node (node (lf 286727) (lf 132507191877809) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 12885426181) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 8120770585)) (node (node (lf 385055) (lf 1157563659344281792) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 14362484822) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 122610245099679)) (node (node (lf 2214797335) (lf 3178801) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849705) (lf 123158187999296) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 8121032805)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 101553901283135817486237712) (lf 62129722662957))) (node (node (node (lf 1089541) (lf 9445818463007429755056) (lf 1089541) (lf 1089541)) (node (lf 335911) (lf 16643981317) (lf 335911) (lf 335911)) (lf 4362592303) (lf 999920078253801626)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 141302345474257)) (node (node (lf 828750302635278484) (lf 3391803) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 417811) (lf 125358687682646) (lf 417811) (lf 417811)) (lf 5167996997) (lf 66528037642281)) (node (node (lf 14966841503) (lf 3441003) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 745555) (lf 139104396091621))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 12886007872) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779568176) (lf 68725987057693)) (node (node (lf 84672462880915) (lf 3260687) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 927851487757353094) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3162439) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524820) (lf 128658162139236) (lf 103366442524820) (lf 103366442524820)) (lf 14832738501) (lf 1117020815994978472)) (node (node (lf 123708011454621) (lf 3506547) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 6241689621) (lf 925807))) (node (node (node (lf 630829) (lf 901182) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 16644104312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 6510338139)) (node (node (lf 1677910035) (lf 3457315) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 129757943210148)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 14966989007) (lf 130857723322570)) (node (node (lf 93469629776035) (lf 3506557) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 712729) (lf 131957436039342)))) (node (node (node (node (lf 548899) (lf 141303419347153) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 14362001413) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 51133398278171)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 1843297)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 7584161865)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 136902151184565) (lf 123709085573321) (lf 68726792429613))) (node (node (node (lf 565253) (lf 203416228479026) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 139271) (lf 96218610196643) (lf 96218610196643)) (lf 4228341791) (lf 122060489179290)) (node (node (lf 1450129) (lf 3211529) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 117657945423896) (lf 12685025453) (lf 12685025453)) (lf 1026932878649892996) (lf 1013431976714698912)) (node (node (lf 1269787) (lf 3195197) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 138552827412566) (lf 33538661834789) (lf 33538661834789)) (lf 6241787981) (lf 132506789388489)) (node (node (lf 35736342732825) (lf 3309933) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051482) (lf 5839151123) (lf 139104396091565))) (node (node (node (lf 79791760533807327459983364) (lf 1711436585126035516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 14362402902) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 139103322218715)) (node (node (lf 1946361877) (lf 3211543) (lf 1946361877) (lf 1946361877)) (node (lf 7449600047) (lf 128654135607336) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 59930430971941)) (node (node (lf 837756402579759250) (lf 3424585) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228325415) (lf 131957099724906) (lf 4228325415) (lf 4228325415)) (lf 1695823) (lf 61030211084363)) (node (node (lf 8265006124671624773776) (lf 3408249) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311931) (lf 52232641470535) (lf 7584210991))) (node (node (node (lf 1679505) (lf 7382745150) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 6376087639)) (node (node (lf 5838725143) (lf 3309861) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 109963645616186) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035209) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3473751) (lf 12684861595) (lf 12684861595)) (lf 8120705081) (lf 16040714443) (lf 130857655943338)) (node (node (lf 55528894275619) (lf 1105925) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 8120885321) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597573) (lf 141303419314353) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 15033171973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808193998979228) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 15704662122) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 6510338081)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497320592) (lf 123158724870216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416439491) (lf 7047028777)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 132505178579145) (lf 139104396091627))) (node (node (node (lf 1613957) (lf 8121032761) (lf 1613957) (lf 1613957)) (node (lf 95668720124038) (lf 10201653272) (lf 95668720124038) (lf 95668720124038)) (lf 106115691405471) (lf 53332555816989)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 128653061865496) (lf 15906349229) (lf 15906349229)) (lf 5839069255) (lf 1153045214430625952)) (node (node (lf 50031738707987) (lf 3375425) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 131956025983066) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 128108474212521)) (node (node (lf 87046200935750735069642768) (lf 3408241) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 680005) (lf 9298240007368016167084))) (node (node (node (lf 7379382255801213173892) (lf 139104127525053) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 15033491552) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744825) (lf 139103322218701)) (node (node (lf 86321931657363) (lf 3162395) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 7047028807) (lf 13134550210374361710628)) (node (node (lf 1946378261) (lf 3244363) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103820838) (lf 138554572243056) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 7449747535) (lf 61030076801067)) (node (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 14967038151) (lf 7449960527))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 12080783412) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 6376054815)) (node (node (lf 118208171548823) (lf 3457321) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 125356808634426) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1044945627757707400) (lf 7449665575)) (node (node (lf 14832378013) (lf 3391835) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 8781650092566125297862) (lf 62129722712109)) (node (node (lf 55528894341157) (lf 10200743941) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 991329) (lf 13577312604388730732592)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 15704342533) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 123710025212065)) (node (node (lf 101715094446217) (lf 3473719) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187619) (lf 136352864600136) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 12819095707) (lf 3506535) (lf 12819095707) (lf 12819095707)) (lf 864792845361676440) (lf 8855378520966094717072) (lf 130307900350669))) (node (node (node (lf 319495) (lf 16712016057) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 12080701492) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015844126878) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 128657893703776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 136904835670185)) (node (node (lf 123705863954585) (lf 3359091) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 5570600981) (lf 9298240007367613317292))) (node (node (node (lf 630801) (lf 139104060407996) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 15704580202) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 1135030266232520860)) (node (node (lf 702645114753925252) (lf 3522845) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (lf 7047094345) (lf 130307766132901)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (lf 1396149972701069334) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 87650737709102135901454371) (lf 3391869) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 122060220711062) (lf 132507192090831))) (node (node (node (lf 385041) (lf 141303956250817) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 12886089792) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 963857191877664902) (lf 3244331) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (lf 58829979623499) (lf 1612349146718060582)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 62127843418185) (lf 68726792478797)) (node (node (lf 95119098552483) (lf 12080021509) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 991257) (lf 141303419363561))))) (node (node (node (node (node (lf 548871) (lf 141303419347177) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 12885991488) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 12691900407449786056728)) (node (node (lf 647215) (lf 1157563659344150720) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 14630469649) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 1008928926708908190)) (node (node (lf 2214797333) (lf 3211569) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 12175328519692063703115) (lf 7047258185)) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 101553901350691461298487312) (lf 68727060930637))) (node (node (node (lf 73733) (lf 811091) (lf 73733) (lf 73733)) (node (lf 3154436131) (lf 16644087928) (lf 3154436131) (lf 3154436131)) (lf 4362592287) (lf 122060556427418)) (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 123709890896033)) (node (node (lf 828746454143238280) (lf 3440955) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840803) (lf 128657222615126) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 62129453998121)) (node (node (lf 8191210140627843104918) (lf 3457387) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 680003) (lf 132507057823949))) (node (node (node (lf 1630343) (lf 208915598770268) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 13422362631) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 8389369933)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 963880284776317062) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3211591) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167217803412) (lf 131956697071716) (lf 101167217803412) (lf 101167217803412)) (lf 15906480325) (lf 1117024664621220008)) (node (node (lf 123708011454617) (lf 3539315) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 1531274456344330260) (lf 7584211023))) (node (node (node (lf 9887797121271134814212) (lf 770110) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 16912449543) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 6510338135)) (node (node (lf 2080579607) (lf 3178789) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 136351522422836) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639541) (lf 16040730831) (lf 130857723322538)) (node (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 6510272585) (lf 131407344681134)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 52232909905995)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 6510338141)) (node (node (lf 84122774184073) (lf 3391797) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 138551351017536) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221763) (lf 7584161833)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 132505178595529) (lf 110016382146554406048989228))) (node (node (node (lf 1122437) (lf 2040023) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 1105937) (lf 783718705347707014) (lf 783718705347707014)) (lf 516143) (lf 1810525)) (node (node (lf 1712273) (lf 3227913) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 119856968712216) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 1153045214564941984)) (node (node (lf 32437673631771) (lf 3277117) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 53330676293661) (lf 3342701) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455803985946) (lf 6107586627) (lf 139104127590605))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 14630469639) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 3556974613) (lf 3227927) (lf 3556974613) (lf 3556974613)) (node (lf 11879702699) (lf 131952670539816) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 3457353) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228325399) (lf 136355146301546) (lf 4228325399) (lf 4228325399)) (lf 5436465227) (lf 61030211084331)) (node (node (lf 1335331) (lf 3424633) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 52232641470487) (lf 909419))) (node (node (node (lf 1286277) (lf 141304224751857) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 6376087631)) (node (node (lf 84023517438318590189256710) (lf 3375401) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249747652) (lf 7449944163)) (node (node (lf 14832345243) (lf 3490135) (lf 14832345243) (lf 14832345243)) (lf 3825541145) (lf 14966972615) (lf 1941613)) (node (node (lf 29140078370853) (lf 1089543) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 5839069209) (lf 13577312605488510992432)))) (node (node (node (node (lf 1204359) (lf 132506789224625) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 15033475168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 16107044881) (lf 3288703013) (lf 3288703013)) (lf 6778593349) (lf 12986944728738600452128)) (node (node (lf 101715094462601) (lf 3359031) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827363070096) (lf 125357748158536) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206509461699) (lf 66528037642341)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 132506252353741) (lf 132507057873101))) (node (node (node (lf 1105927) (lf 206716307046456) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 105565935583406) (lf 6241869901)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 131951596797976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839052867) (lf 827491)) (node (node (lf 10404224882845128286226) (lf 3408193) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 136354072559706) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 136905372803273)) (node (node (lf 87046201075363972919820304) (lf 3441009) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559963) (lf 679957) (lf 8855504637150434525356))) (node (node (node (lf 7379454313395251101828) (lf 140754468831452) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222793) (lf 15301640199) (lf 101716705222793) (lf 101716705222793)) (lf 106115691323553) (lf 139103322218653)) (node (node (lf 99516071190675) (lf 3195163) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 105565196386356) (lf 11745452199) (lf 11745452199)) (lf 5436416069) (lf 13134568224772871192612)) (node (node (lf 4093878299) (lf 3293515) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103820822) (lf 138555109113976) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6375989323) (lf 13355938164705535475786)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 122609976533143) (lf 7449960495))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 12482723857) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 105784551419033653416149022)) (node (node (lf 118208171532435) (lf 3522857) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 128655343566906) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044949476249747592) (lf 1612349146718289990)) (node (node (lf 12684861589) (lf 3440987) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 1712209) (lf 68726792478821)) (node (node (lf 88253503491431971867082756) (lf 10201636888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 794649) (lf 132507192107241)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 15704563818) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 121510733373595)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 141302345490641)) (node (node (lf 101715631349897) (lf 3506487) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 138551887888456) (lf 3557187603) (lf 3557187603)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764072) (lf 8855446076609906966672) (lf 130307900350637))) (node (node (node (lf 581639) (lf 141303956185273) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 12482723847) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1581121) (lf 68725718605853)) (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 876643)) (node (node (lf 102814874558611) (lf 3457347) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 131956428636256) (lf 101716973625493) (lf 101716973625493)) (lf 14027432133) (lf 1117024664621449416)) (node (node (lf 123708011454623) (lf 3391859) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 761925) (lf 1957999))) (node (node (node (lf 237573) (lf 1153060608667254972) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 16107044871) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171361) (lf 1135028616763637916)) (node (node (lf 810733704834072708) (lf 3178785) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040452263) (lf 123157382692916) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3244369) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 7449862223) (lf 131407546245323)) (node (node (lf 11208532131) (lf 3416479) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 794711) (lf 132507192090799))) (node (node (node (lf 647185) (lf 141303956119745) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 123710025162959)) (node (node (lf 963857191810515078) (lf 3260715) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 1612349146315407398)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 99517145063587) (lf 12080685108) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 8120967241) (lf 132507192074449))))))
set_option maxRecDepth 524288 in
private def p2465320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae43b887170da122464ec88909127224c2498ba892072e74044489d9206140c44e895899c30c641ab4cdf8eba1d64294850299bb1f3c4514cdb86f20c6c1e4833499b3198c31348b39166019a66bcb71139d335638e8cd3892e1b425c3c31f1119223e20b83bc911b223c44649a187ba212a4c6c0cf066d2286135826f0c2a184c09881350a0213f45c8489f883a21a22a7c6b90eee1b444c5898d131e22a444f88a1134226d44f08bdf0fda211c293854f170d25464eb8950881f122c29c84aa881b103c039840c98f3165c63c4c13880a304a668c5430a7e1b8a665cccb199f19543d78856999730cc6654ccd838a195c3574ccb90ae216432b8c129993152403c86570f75331e2a284a4998b1c543878709168e166458b4cc38a8a12aa660c703164932e665a87af0f6232e265fc701006600d45058721197b1ba450d4cbb996a1eb43d58cb9974a01e465bc40510b532d642b885908062e92659c7070e122b0a658c665166d2e963298ba4995f15b42b08822992f21344ed88a9134226f43ab860f105931761ca81c70251313e20083449883071c60e4915922a325c41b4c3f82ea152462e4c37904a30c616a881a984f08b4131494f9376253a4c8ca1d0eee2862487c2b100f1228e2118864869f2894451890f13220d3c4178a0d0bc2172c504873714421f14436499186be2102487cc4f1449228e5128c37186227f464389f5005600a461383190672243c489889f114623c44c888410e02300c50c87310e66282462089f8984f0e641cd8a0513f208942118c26986f289461889fd186e32bc50a887f10e221ec5028a291442108c61f4caf9956281443e8a210cce32b63e288629957199c6544c418056009c1128715048130c66188c8713ea3104627cc311956281443f85df142931061c988410bc2282439e8c4f188132ae61885cb1953108c4334c6b97e2262a620c7010e6231046358a18994f300c50c4ca5841a1cbc372492d93b224b2651c7ad1943101c42c4c9f896a1bda64ec20d0e5e326e3c986e48aab154c2aa4c998712307264bc8a713a925e64eb8978992b0fac1a14c9387120c3c2364c9193022326044889d1191323e1e983ac991b1f644314c8781d2321a645c3f710b931ae6358c029913052c1e24c87986217f45124c8587e2216a641c7a700f1320625786630bb923de45388f698ff1e4c40f48f393a223ca63ecc75109531ee2008342980700b40158c0298f31e9c4124c778f56317263acb6f122131ce3e28c718d6e1bda637c6b70df531b6333886698d7317c4784c29805600a46144c6985ba0272633c4af0ded319663089368aab15544314c6392560fa2620c02b004e1c0439e8c4098c3277c4874c5f93be263262ec7ad00f1316e5c488ee98b31f144324c57878e0efa62ac7cf0dfd245e48b89e91269314e45089ce91ab275c46a4c51939e274449c4c4f844a27e2626c1a50875312e433855f10c9230604481391182235e4ec88d69893100442d4c478f96218a622c30f08e9310e1fb83be988309044fc4c3f805600a41ee833d121e244444f88a1126e278443284450fd6212261ec9d313361be261dc3cd109523d645188f4987320b448689e9137930de6188a24986b1a0c28c862c98671ec403c4c31905e2832617c84b185b2734615c9df13b930a618d8338984f00ac014831906720d54612cb891219308e44f8996984319944334c1f8b321aca60ec30f08ed306e1c4834298330f241d54c178a3618b260ac8a71229304e201807892d322944b4496593be2592608cbb51225303e3c08a18981b2fc44e54c0b8fe630264e789d1136d301e319884a980b12cc37b4c038d6e1b52600c3ab124722a44914bff8f3621625fec7a510ad2fee4618949939225225fcc87510ad2f2e5e5890e97ef100442c4bf591b623fe4d888fe97e70c6c1e9833497e327a44ca4bef8a8a01e25f6c4970da92fae35b86d297d316944164bd18a762f4215dc2bb04e12f9e37486e50a8e1ea403c4be58dd21b942a384a497c70a143b64be18d721dc43ac4bdf8d721ddc3ab4bdd93b62f6e4f489a097b31ae43ae4bd78a7a0aa403c4bd58a7a18aa5e9c62317a314f442b4bcf84ea0f025e6c98d1797277c4e64bc981da03ac5e14bc786aa1be45e2c91d133726ec4cd4bc3845208ac5bacb75001d2f061dd862c977f04ec1df4bbd83ce1baa5ddc17b077d2ee60d28626976f052c3134bb5914626425d9c0e906ad2ec61128354975f15243b24bad913e243c19b4bab8f7e1d925d4c891001d2e9e37586e30e6608425c7c00f03ea2e3a5d2c65100f12e8e1fd8b8097431d9c3b682b50a7a01e25cfc2dd03c92e764608b9b80ce22d644988b497331f0437c4b97911e0324446c88d001d2e5628d876a972703445c8c00f171f019c44689d711652e361aa8b8b93962e264f48916970b02242c18b85117d2e1e281858312a22e164eb895a97070aa41de4b818f461e8403c4b7f87d60efa5bec42910c92dee3c08b7987ba21225bbc4bd0a2a123a5bac089112227644604b73918202225b8c84716df22844f04b6d89161d925b5c70b106d2da638b883696cf07fc1a34b658e162b925b1cb63164617fc5884b638bd217b458a4b6186be0d0c5afc36706da2b5a5aecb5d16921c0c5a94b5d8e0a1c2c5a34b5996b22d6e2fa85e316452d6659585df1681) (q (ReplayFast.packedGroup 6 0x11ca448c891001d22d617a8067116a241a4a1c9c9128536e61e383bc928327644a04db787e221626dac1c716b136ce39e88409b6303040b580de9b5f078410b4dad895e13da6d5c1e3077936a602881289b4f18cc42349dd93be27744244da5854a0ef26d1c2290d861be26d0c7cf10c5367e14283bc9b3b198c4314d9b893e1b8a4d9c4af136536660c981690395365e0df8149034d36560288c5c9b2705a41df49b38aee13c24cac9b31329364628b848e9b1f22042cc88229b1b083464a4d8b8fde36264248d87985626d26c2c4a30dc5320e1e283bd02da2e823dac7a919051ece3d980770f6925164eb89449b071adc6c0c7c50df135fe38d8d0c9afb0c8421483ac9af701d403987b68873189c31182b502da2f4403c44378872025c21b4d79886235de33a88669aeb2b2459f8af305e610742224d7385b60a226b8cbcb066935be32a865700f135b603a8077081535ae2c087c10e1a1dcc3f64d698e0a20dc60686fa9acf0d1c1a1817701b9359657b83cd16112f965f28d63806a1ba26b0c3691abf0c8420c8354937f26fc4164bc78d7e2f1a6aec2010dc931a60228c688ddb1cac3764be9892e2fa43688bb51385356e0f98d5b1a3922fe4eb88be9ab7304419a4d578916147a6a3c6f718d61b4268ac5e30115329618d833498ff2f141aa406d9a8e01b4045864d16e3177c5464aa18eee211a540c76f108d263e5b8898e811f1c0c368406d95421d4c05780ab00d201b433086b30116172405780a91462023c317887b153231fc5408ca515221adc3c08703013e211c25789e109e22744248898f0da1329639884f909ee127c2654c7f8bc2022a4b3c9d112cd273e4e8898e81172a140458d1091a72744469494d88460c644d083611ab1229635b87091149027e3c08c731a56211a046c9d11299022e5428d5701161d4c05780ab00d201b435986608117273c04f8a9900d201b40458423011929e635f87cf1a2d273e04f8a9900d201b41b6808d8cc2220453e408b9542027c54c80af015a0234045806900da19844408a7d087629e44f089d1139e20dc4328cdd0e021c143df8a9518fe2a4253ccd470c5e211c4258c3b13421dbc1e38a7914ea0efc30f8d15106e1c143898a91194a29c26acc9e11243246c1ab491f927a24822a7c7bf0ecd027e48f8d5715421c2c3f48d470c1202bc054809f011a01ac4f9808f00da176c3f287c51ab220dc1b88a710bea17e454084f109ee124439a8a9109561ef423c8b6d0a9e2a5248fcd5715421c2c3f480ab0152023404787e50f8a356441b835f06e6247a6accd470c5e27344ef89dd1a66211c425886516fa2a543b783c7082e29e43b2861f077d355e6a3864d1aab17d45464d478ea602bc055806900da196c32f86b310ea21e46a38a989aa70db441b4d51815e02b43df88210f2a1f3c54a4d4f9876353661688369a2b108c4e689df13ba211c66e88650ede34526a5c42319c135263df88649a8f29f46a2c42318b126e64dd89b89a8720e442c4d418a3a1daa69fc41d10c934f63b88d389a771cb44124d398d721b4a69bc35717920d52461c8c3011134d63df8820930f26244c34d338ee6211a698c01f029633f25eecbdd0eb134be1e3884a9a5b0f4c4254cd796d21e0466b4d2b97e2276a4d9c9e9136534a63f287649a4f335c41b4d2598562612691c7c11a431afc37b4d1f86320cd2684c4af1a1134760f98bea914b07cc36a47538ea6229454685f51a21346e3b786d097f712ec5fd80889a33033c19c4d17844a1be23a9c8a50ea634464178a9c9847089441686f9184626fa48dc9d1123526664e889989a1f07cc19a8c1117d91d4e6888a751a2e29f41b38319114a19e4544869b1a1e198c31780ad01561d4c42a847312c7105c43348a9905a26f4454890d13160ce42e186d48ea71694331875313d2258a3a9c973137a184c416886309f61d4c68ac7bf1a29345e45286791512169434d8d0f0cc618bc05780ad06f2258c45489730c2a184c4318867025a13ec3df8417083a29e41df885510422a643e18d158eca2a52688c69b1a1e198c05680ab1952219c53e8417080211ca4b1cd111396258c05780ab015220dc38085f9150213dc27c85d70922048c06385c69a2317f45364d0f914a01b403486610cf2197a48fc12914d922965428d0f01522294055891f025229b42f28a84923f229454280af015602a40478a3100d227cc48f85e514da048c06f801f1a2a132c27b8d109a2b2a1405780a9011e28c403689f31a2a12ac2f08a81099613c268ac7311a231784540491f8726179453648a5950a343c3318d11011628c407e8a7501c62a142d180af015602a40458a3100da27cc07f8319003e02fc095835f073629c4689891f114a25bc2e985e1095e2a0427b8731095613c2689c22506b1344605580a9011628c46888d13153a03f41c9812a9a27178c5424d11811628c405f80fe9a1f178c54e4d0d85e61fba685c7bf103d34263df86f69a0f30941ab4d058f86218a681cbcd0da53406326885a99ff147c3114cfd8a3e18b267dc41d184133e64178a849277111c453c8a7127533de3e786f699eb199c4314cf381d20c841ab4b6f96de263a678c7cf0df133be1aa8239088933b624a86d099d7198c3114ce981d2339e20c835699cb1ddc4244ce38b4e16a45c84ba98d721de424c86d0973b) (ReplayFast.packedGroup 6 0x396e7288e249cb3177c5904e578d6e25ba72ace5507060de455e4e5595820df456b4e5386e20d9c55e4a39879228e2728ce4f165e19b45914e4f8cca199c5904e4d86420d52725c5650ade13da724c2851905391e2bf857b120539165938b290f821d62721c37306e22a8a720c2db05be079271fce2515f538f61428ddd0ecd38ee6ee87649c73026c2b5876d145e0a1a71bc56f0ad6123a71ac1a301f938ce2b784ca99e31afc6784e319c4a38a2717c7c10ead38b60cf814c9c571adc3bb86d09c5332a45754e278d721b42532ca65169a1ddc5a34d638066358a712c42910cd388e2b987e5012e1a22710c03300620d1a6d7c09501221a226adc7fd100e1d92300c6011ab617fc3028ab09ab72c543018aaa8c032d0455c86011639332e0d180fe98e71f0459e40a98e361c945a440578152015a534c36906d62a8a532c7730f022d1252cc0e9155d17c652c8b230be22ac2530c313055e2976151876694b317a43018aac94ab01d40a64a518eca28bc3de4a4d8ece29263758a2b83c228aa522c725106d29060f98bf2947b0d1c1a282b1042528e618d837503e60cd251ac41906d21112518c51b091d28be3b282a90ed928ae152821093e70c8420c8369044a0d5448b844493db07c45f549e98e12356a4efc879199527663818c728047288c01149d7941e275a4e8ca0713a1272651589c8938f285c4e349c5944e27124e1ca1f1385270650589c0937f27fc4df49bd93ee26f24ddca1b137526c64fd89b09357280c4d54989942626224bfc9f312fd25d64f88974808300bc020403793de00da499c025126502b60198dae813b0b3c0564057805e015a029c02f00a501560178054804f0284013404b8142012a027c0a1009d009e01c8026809700e4025404f8072013a00dc01b0139006600c809c802f005c04e402394c2008a4ebca4d004527465228022939329a401149c794aa008a4e2ca650045270e52e80229383292401149bf947a008a4deca35004526ee52c8022936328e401149ab9482008a4c4ca51004525fe518802292eb28bc01140938126008a048c0910045011e0238022808b011401140418082008a01bc037004524ce4f68022812b025401140438086008a033c93300cd003e499800e921724cc485408992fe022244cc97f1131255e4bf895691c725fc47148b192fe22c245cc9b11171226e4d8889a912f26c444b4895939222524b8c9c912e123ae4e488ea919f272446748cb9392232a457c9c9115d25ce4ec89aa92a727644a948fb93b223ea474c9d911d123e64eb88f8918f2744463496f93be26fa49fc9df12e924964ef8924918b27a4462493d93d225ca0b3c93d02cd24a649e892891cb26244b744879376121a0eec9bb03b920b64e3882c91bb271441648c7938220b2462c9bd105922f64e1882c890f24fc24341dd91ca07720b3c8dd02cd02264638088917323140444067917a019a45bc8b700cd226e45c8066801f226c00748999132003a44bc897001d225644a800e9c3f152403c409f8e06027a70ec6b917d1343e3908d0e9a8f1adc6a34bc980762f225e1c03d178530fe0558c3e997721dc65d4d698d6e35a262ac6bf18a9386e1cd8db29b071c0c6c14d1d873636a2666c7091a39160e43c8ccc81df00ec07742f9814a0be217bc0a505ed0bee05282fa8367028c0d941b7814606da0dac0a303690bd605282f483f700ac0fd41f7805607da0fcc02b03f112ee01f84ba893700b424d404d814e160a013c0270099012e013804a8b0f029c2c34585814e1612027c027009d034e01480d29b5f0a946d74e1990e636da70bc38d192902b60568e169b1b0e246c64cc7806a331a661c0351985132e02384ca898f011c26344c9808e1322262c047098912a601a84a880af010402b45a1815e16822cdc0af0b35167e057859e8b3b02bc2ce40dd8062037206fc03101bd0c4e0568312862302b41884317815a0c5a0e4c0ab0391014e020805280ab010402a42bb851e0aea0e5c0ab039503e602180f881fb010c07e40fb808603ea119c045046508be022822e81ff010c07f44a5806a1292070c03101c10c560568314843300cc10c41cd81560732118c045046108d60228234895700d425544a7806a129a256c0350959085e0198216842700cc109421580660852108c033042136660558d989b6300c46d84d578a72355a207c035081d385e15183149c2b06c41bb84469c2705ec33080770829382643b8e089c2314643114e0f8b1213c2706c6830c45382e43e8739108138261f88c3f08ed381e1f88d009c0b1ccc4204e03838e1ad2700c79510b137fe0e084769bfb15cc2b288229bf720742b388249bf3014427b4df78a3215d24d3c9bb134d37d633186ac9be7050c3134df180a204aa6f7c79d0dcd37b63b0862a9bd70cd4488c9d11221268e4ef89a29bd305a42384de784ea0b8a6f2c49f091d27764ee89cc9bc705bc1df4de1833e0efa6efc5970d6130fe42c8c3f10b537763cb879900f1376e5c088589bb309f41de48bf917e02226ebc2a90511348625a8d209bab1e5c28987649ba719146e8c3e51095373e16682cb06a937362188dcb8cd6219a065c0cb07ca0cda6e4c42f1205371e0b183369177019c4bf88ba9b8b05e43564dc38ee621226e0c397108136fe40e8543104536f60cc84749b1336243f64dbb838a))) (q (q (ReplayFast.packedGroup 6 0x21944338c6d058e19ac7888edb13c218241e98363058e244418d8ca51d1a0cdc78781e90b6e236c46388ff1e2f1d541394f1581a20cea789c82f14953c46334866b1d46190469689e1122218241e985f514c62a6c5b988d706c63c3e18d8ecf066e3c3606481389e17266c45e46c586fa0c6c1e989cd139630ac63089251a5a21247578ca51d9e0cdc29a81e9019216ec45988b7112a231446a88f90d8a04e413983b080d301a4731cadf1e02398c5734f098f8a2b92731c82f1cc53c1e42d88590f622e92782c667105e2b6a780c5f515bd396e4a98b72912701ac46286d5064e224a035c6bd0d762242034ce5b00d62d0c5648a8b14a618247808b05083a0f241ba8069122a28e46528b3b03ce219475a86e50f361e9477c4ec38f9e2cf248ac3750792107418d890d18c2248c49b83ad07562194433844703160b1c2af8153117e232446f8981036a179433b406996b22b247808b05083a219c33188650f7e0f241ba8b41122a2cec5468a17074a1724034843910b22e9415685f9162a3b0c49c8d750e5a2072781cec5106d3c062148865151a285c65d8e6f1df331cc59f406b80d63be277fc5a70b52224277ec1e3050d3be62fa8b571deb20bc59686671c4901ae0358e5a9da7009c12046ed918a262c369406b8dda3a8c1b186ed00d617d47694eef814202941224ed38852219470aca9d144e32ec3e28b5285970b04165823c80d71bb470a8ed280d33bbc034806b01163bd2774c695088d385630486ed1dd219ac3348667083a219418d83c91c2a17d4776c31b14c62a6c776890d1712248c1ab8e5d016e0eb2776c31b1d9e0cdc0648eec99df272c4ea8b89114e33ba776ca631536397477689189cbb0d5c6e78e5d01dd3bb649283ad11820eaa774c867083a3b4e2fa8b0c9aa33b7c13946ed9da60d8c3764cf98dd6286a376cb7d0dda38943338ee919f23b9c7758cbb17023bdc3e18a91905e2c9a376ced316fa1bb418d83a51df23bc4331866710c23bb454889271aa2216c1e383ad1df704b43134d519dde1dbc18d86531aa20f244f44eed874a1efc18d885910ae0f1c6b68653194a102c4868c61055a0a9c4918937075a04b477687bf1df62c2c3e1876716113bee22282f31ded3bb640e88210e6e166c2b0862c9dc3125c36c4d51940e31dc5c08eec9523273c4888ca5078e0f24770885a8ddb079c0f98d511522216442b840300da2e9401a8a1b0dda1f145114d5183e60e9477886631df219ac7778d509df301a4035806d1deb102c42d4eef9de63bbc3d88ba508713bbe77984390ca631dc7774d5183e6079c1d2885910ae194c2058ef5160e35443724ef590b20ab41e388610cce07cc3df8ef918c224dc2228ee505e63bd477b4ef990b20ab41e381ef03d207cc3df831b0c123b3c19b80c91dca3bd477b82f30f861f342228937124a0eb41d58bf582722fd41394ef7905e2ca277ac72b10393bc61d28e309aa32c1c3958a958f8a2c2a548cef31de22a446a8879b15321f0c54a4ef394361e6c3d28a1f0f86288a778ceeb197232ec777cb81168e1f0c5a24eed96121f0c5854eeb8ca632da774c85910ae100c0368ba51dcf20bc5074ee5905e2c92771c82f1601391e3f787ed05d2391a770c76f0ca6281c5d28b8118ee1ec45848b0b160e1ae40f9871b0da53b7e2d386c5118d3b4e7698edd8cce3b6e4178ac49c2b033c70a8c65066d3b6613d87669da7218c7698ed79d3e2b02769c9fb14e232ec56787c31da53b562d188c69da739bc5664ed186c22b02767c31b07a23b3606883369d9706642394ec98036005c0224ebd8eb214a43ae4ebb91ae23ec13983b1016604e274ec79f0dd524560f9871f122a329274ac1f30db13a263e28b5491830b1c460443990b610e442b4e6f9cc219443298e6e9cff15ac6ab4e5b9cb639fc56f882f0bea2b9a73fce9d16862b247448b4106fa39fc60a89d51d7d39fe5648b2f1d762cec1be8a8b142a294c18d8e250cde19c473f8337078e2ffc59e8ec5106e273474a89d29cff2cbc338866f15923aec59d837d0b4a2a2c50a8a53063603247628837139a25bc75e8b3d1cfe1efc432842b1d8f1b043618b749d7b19c43378e991d793b163898ac89d872b24760cc531d7f1c4c41b4ebd8d8e22445b9842b0fae219275dc37d0b4a0c6c38f88371d73395c4e64eb78f862df275ac72b1d671f1459f4eb185ca1fca74ece5b0bea3a72757c37d1d1b0c6c7464ea7867216f641385bd0da93a7674e8ea69d5b1f145be4eab83d207bc6714ea9895e2762753c3a5105e38fa752c5a70b522232751c5f515a13a862d888949d3f10744334e9d8cca20bc59b4e9b8e522c5a74cc6c51d2f16bc4b74e9593360c6c35f896f0b6216bc74986f90fa6230c44a826f03d20772749c223043e2dd2748c6e90dc60acc1084e8f85e61112746c3cf1d1707bc19a4e89905e396a743c02900560ce2742cb431d07177c5964e7f8f361d9442b885917a239fa740c92712ee22841d54e7f82f6196a73ec5df0bc22c5273dc429176139e61cc88409197232c46c4e7788520d5a73ac72b0dc939ce216842b120539c609a8b909cdf2e04609885895132a2400d8017003226224f9c2f313e539b618d896e9cd7177c59d4e6995e6399e2ef8aee9ccb2b7c731c5df15b5398642b885b080a2e0272fcb3b0bbe2c9272ec8cf1185) (ReplayFast.packedGroup 6 0x3afa449c37d1442297c21f84cd0636317c6308eaf1f0e2d1c0f9871f067220dc06785bd0192274c4e5889311ea22b44838027048a090415e82f89f0f160c5118a9913bd3e1635f896e9f07193433c86ae9f03013403389609e2b0c6c1e88f149eff0c6c7468ecf06722e5c4594f7d89321e0c74a4f7b97fe10144ef4ef18ee21b4274ccef11d5a3ddc18d8b5314be288454b8b0b163610741e48729106e273463089251d1a336c19b83ad0756312c43281e9031602cc0aa82c7011222e45b988911202236c1398e9902713de674f8b0a9ee334947128f711e353dde1be837516193c6e21488650f8a3c6a610c939126e24444928e8d194a0eb461083aa9eeb0f247474f7394722cc278dc31b0d1a2d4c52f8a9716160df420e83c91e363dcc41b89cd13aa318449288a7066e0eb41d58c4b10ca111c0ad818b058e3b4278dcb5306fa2c2c1e4831b1ee620dc4e68c611e353dce3898b529ee321e479ccead16a93c161c08f389a4b34940348adf1e0a38927b7c7cd10c93db63228f6b87ae212a1eac3d51ed31e244244f6187aa21227abc24304820a5c17c4f239d3e2b5a78fc329075934960348f0115cd33be361821f0df12fd62458539094d2ef669286968aff15fc29987ec922b2ef419c4755816203ba362c2bf048501a618d80690d8a2fd45298a1515162b246778b4307a61d5443e8b05083a0dd44338c4b10ca1f6c78f891513c2276c4f389111246229c76783ad088e062c768cf5703692456545837507a6294c69688490c721dbc48a8a3917e62cec0f38e748eab2fd403486c519de2d0c1e98ac91516294c18d8b3f0852219c62588651e46276c49183ad03163b443aa4f238f862cf43df83d310921dbc3c08b3b0ece3ad47b04f1f87a60c6c1bd8f1b121a305449189e7075a34b40c586391e3d3c3e0ed8f209da3182479d4ea392220cda6bac1f31e4601aa677cac91516294c18d83a510e621bc5828b3f083a0f241ba8d75127224dc48889251d1a32941d683ab10ce3086625886503d2062c1638b730f863a8a5fac6c5063601a45fa83d319de29bc51b86411a5a27844ed8911124610a461083ad0756219c625886503160b1c5b988d71e1e1f14567887d1da133be5fa86c5085230841e9831b10ce19ac33486670c8234b44f0891b10ca33bc795875499df00ec01e835c8eab0c6c4ed892307560b1c1d689e1122233bc04488b916e6240446d87550b523bfc09c81e91e293d9e3208d2c9eb31b94375873109493c7663a8d2c9e370dec4c64ef598ea0cda76ec2ef0f121fba677c02900560cea5fac6c500d22fd45698edd10e63b5a5fac6c500d23bd418d887310de2fd46778f1b083a0f241ba82f3088a24e449b8911124a0cdc6528e8d075a219c4328c4b02aa07a40c586650f9a1f0c5278a871d762dca78dcb030cca3bc2788c947097533ee2ef8b0097eb182418d8cfb1de219ac3338ee3083a0f241ba82f310ca11143e687c3127224dc48889251d1a0cdc65283ad075602cc0aa81e917e933ee585841d18da3bda677cb3519f62c2a658cf590c451b1667786c519613b063c986e299632d041e9831b085232c43208d2d13b6248c1d683ab10ca3c4443346c599de17d45298a1515162b241be8ec10c123c6c78e842d08561b12788c2c71e213d963758f6394561daa7b0ca2b0dc93d6e47c82728c6b18d47ad4f5f969e1ae45a44f5d88522eca7adc1310c293d660cf862a836706cc7abc8b911c13d563898225106e2e2c7264dc78636371a781c4291c2b08947264cef9c2a2d0c5a0806919de2cbc56485a506fa0c6c7628837139a272c4b78b8908522194379835491830c6c19b83ad075603240c588c099df18245be8cef160a21dc7594cef88522b241be8a8b14a60c6c1e4891519b633bc7814e159c2a38943328f538bea2cda7a8c79b10b9371e1e88dc69ddb14d45cd4ea391f609ca70ace251d4617dc33386690cd618242fa8b5708520d8c5be8eed079238545864f4f83d20ce27a6c79b0dd53d2e7a383aa9e93274c4cd86fc9e8f09a43b34f4587aa212414a83aa9e8710b42158b729e831e344f64e77864239da79cc41d1e7101a60348e629e7f180c5524f3d87560ebc1948138971b1c4c1128b8d106d3ce61e681b1088d29d653a8017003600644df4d778ae21f92034cd771e720d8c6bb80691e732b245638429184101a66bb80691e7210a476088671e7720bc7284ec1965e2d0431c8d2d1d82278279ccd7700d20c6c1e98429184228445278a870c8234b44ed8923075621944338c4b058e19ac78f4cb18bea32c44334a2d8a0a25640338a2d001d3cde0c380b702713cd638086e89e671adc38486d49e6324444934f2f803226c2796c0191389341e1a78d071d0d3cae4178a8298030c6c6004f2996de2122790c75104e53c666528e8d03d22e426bbc06908523c6478e8f21105e35dc5914f219e423c9e3ed88649e432b243048a53142a2a2c1b18f208eab0c6c4f089db1222231c49183ad0756076c3aa827300c207bc792c1391e47032419d4f2198963c7e18d83d3117222fc46d8f1f1a5a212432386491166300674682951802243278fc31b13c2276c48889231e1e0eb278ecac906360f4c5a0837d1e362734615892510920eac432876f0e9e09a43df876716793c6e7818b409e330c6c1e986411a5a276c49183ad0756)) (q (ReplayFast.packedGroup 6 0x199c7184e1f868a0d0c42c885b01b60acc70f4d3983ea34e27fdc79f0f3a01e27fcc07500e61eea7fbc73709f13fd625b84b916e93fce203840900f12fbe42c8857080e10245f7490f90b2215c372817b121d3fc620c8fe706ad3fbe4f088489fdb166427b4feb8912132a7f4c5990d693f9e4b789189fcb1efc40e4fe3932e1be27f0c16f07852eb65d689189fbf0efc1e282a708293f761df82a70789360638186b7199a08944c58bf11b013f6e1e689f29fb31fb4604883685870b0c0eb82709faf0efc1e182d91bad3f5610686e49ab3108c18c8d5916f13f4e6bf8fd198be26d27e7c9cf12221b4c7e6c82906693f2e0cc81c89f4f3e9c3684fc9841a1e7c3ce8343068e05dc03c4a8d951a006400b89c69f8f1af418e88c6971f07b45c74fc187c61e3442444958d7a0c744b7409f8f021adc38187c510ca3f0424a86f71a8e027c4cb8999005a14c462f8c2b136e2fac4248fa30fde059414e88bb0882242449882f5199a10a41f344958e061adc3c08495136e26d44e78c2b0da216fc4234fc3807e3f0a24ac7c510c6156c24a803f10ca3f040c887030d6e1e047d187ed117e23244ad894b1f8e1b445da89e3108e1a46296869100993f1e2ad847b0a5612ec333804c892b1f1443187c50e061adc3c084951f4626dc4e784d10da13f164178a9a892b1f143818781092a134c3f64495807e1f1438186b70f0226dc4da89cf18562fac3688c03108e2124432829d092a05947e08fc397363ee27e0c7c50e061e0416482bf1b0626543f74fbf971223141ab83550d8203940738bc29f7b0e2c64a4fbb833603e27dcc55b1f6f06445b94fb586ae0b241ac4b998d7e2e627d9c6dd0dbe152a7d8c71f106d3ebe33186aa9f5b006400d80429f57071c0954fa98cde32327d2c5fb16393e8639488369f2f0ce46088f329f2719bc4314f918cda2c927bac5970d693ce618684729e33169430a4f0d939a20da777c30d10413b9e43a885a9dc701ac7568ace97972f2c19b429183a60a441394d7586763c341d84d518e2e2b2a0eac1d503f11d3e2f18ac480d701ac756874e9a7b35d45b94c0190fe34f23a7ce2508522a5c5108a5f06c60f4c18d874f13c2276c488892317e60cdc74683ab075a219462581e90192062c16388c3011222544808d508e9f0f4c18d8d2d1092191c3248c0111762e6c4d6874f0f1e2904486892307560eb44328c4b03160b1c5b9474f86361d3c4888edf066e032478c474f924e1d3a76dc7810fd91d3e1d5874f10c93b5e2f18b289d7718f431f8e729a0f178c5314a719252279a393cc53106d01ae69283a700d62b4c56787270cc621c41d28a711a0e2b1c3368eda94e321c44fd8a7118423adc5664d3d838e1aba449c37713191c9e76b887113f629c4610889280d70e9c18d8d251c4a01ac69e8a67153e2d54587841d07920dd43934d3d9a7a21c433183a51a0e3aec7908ee29d770c6c33a86730cda2c0c5278a87083a0f241ba8f75127224dc4888925194a0cdc74683ad1f3621940f4815516e61f0c75d4d3d90e2198c1d28d07166a19b477b4d078c9a1abc42b885b02e60ad4205406b80d63ce2648c4e10912129a035cf9106c601aa548c71b1a7901ae43f88331f2601ac5be87c310fe1d4c5488ee71841284e648867680d71d4c18d84291a0e10a433686730cea0c6c7cd8b7d0f863e5c0f9871b14260f1c6528913121a23d45c48eef1f420d5c5b985cf01d601ac4624a13942634045994a139842216c3268a129f2f286c6108b449f27358c43f87531f2619b475b8a909f273adc7cb4f9190fe288c54c8c21169a3e3e2148f8d8f9e21927bdc65710b53dc635786b50aca167269ec1f31a79358e43f8f930f3601b442b4b8590fe1d4c3988d6313be195c65b43a7874e2b3c5c28ac11e43107462c4b85874e2b445c28e998bf22b0a5c2c3a715a6349443c8acf15a228dc4fd8a7114de0c6c34684cd1c4a198c2c18f8d158e19bc3388e9915961c5c2d28f8f159a1f0c35c877112de23144da898b0fda3e6c5d48b849e37256c0264e998b0627ec53889de9843398432b8f8e9127368456643a791260e9c74c472798423dd21d3c8931ee23e4479c831b1a4a389478d8b1d0e4e0d8c7bd8b4903e63c845a787c30d722fb4687898b17b62f841d388649e432c7424b831b0e4e2a6c5318a9d144e28947d28b370ce216943e2866f1f52244c4868bb5124623147be8e951f36219435e878516e639cc47d83d102623c841d84fa99536298c5128fa916e63d0c7b74fa983e60c6c7468ecf06722e6c0648f7d00d63e9e5da88bc9f4b19347304f7b953a289c7bd8eb7169d3e7e4dc87ec9e37178c1be8725148a274c47a8f9f1f3227342fc8f1a9f4300e401e8a5703e6090278dc31b18c23a1c62f8a47162e07cc7be83390b7a3c6c4b74f9f8cc63e8475b8f9e9f47029c05287f29f4302ac057808b0d613e7e7c98f9d8bf22c627cdc42b1edd30ce3d78c329f333bbc0f98a8e9f2f3e4c5998a1f19713e562f08b1c9f273dec3cd8f8b806600d437547539f1602ac05787530d693e465a98f7f8bf22c6a78dc6bb0d7a3dfa449cd2511263c6c7bcccad1ef1224e6928e251d5a224a7c7ce611bb6100c6b74f8d8c9a10e27c5c0ab015e1aca7c4c5830022284c3268f830c4e06fc0a64f879156009a449c66316a62d541be8893139a) (ReplayFast.packedGroup 6 0x411c0588e5c997b0f744f889ef004a246448d8c2b18c224e45bc89a1066a40b4223886710ca312c14f853502be0b040c289028fd71fac33181031952281a3f5c103140e108c008801500261fac43a8a0398b2008a3f5c103140e108c50f89f700220054009807113ae0c641b08031005e20bc4e28cbd106e274c4e589d513362e244538cdd06ae270c07181230bba06a42578447078e21645ff879514362764011474b85061db2110c2e1087501c611080150026004450f89f71fc6172479a839b1362168c18c8103140e0d842118071139221946258d790e96280c1aa474b93e227bc5b9897307ba009448c891b185631844b7893916f2212c19a874b1a7a40b43f5829f0c8e1e3a501c0150026004450f89f70b923cd41cd8f888473244448d88a7066a0d5411c902c8c1f19b443340718206281c21180150026004450f89f71fc6172479a839b1362168c18c836100e200cc30789890cda08941aa891912de1adc4368a1b1de63d62307cfe30206281c21180150026004450f89f70b923cd41cd89b106320d845d888710c9a215c3b78a03002a004c0088919123a31844dc833503e6286c77987a50c1e008c65f8d0c844300540098011143e27dc7f185c91e6a0e6c4d883190206281c1b0841f05ce08841aa891b127240b44e49035131219345018444a06b040c503841f0cda1f6c436502d87ba11127f1c0150026004481a4ecd87b63b327c5c7c310c93cd6018802f0022049c095819501fd3a564338c4b1425287e50f9040972f0b6c1e24a1f905e17945074a03802a004c00883c707ba2724438885a8207040c513882f141e177c2f28a17205a27da495c2251fc5183e01a80330e621ba21d3c87d0e6e2102122cef51091040e0818031006609144ff83eb0691091608180150026004450189b1048a286c1d3860f13911aee3ea88be8c1f0d9c26c883713962e244e9899b139a30ac18c89f1006a00540098025002200cc112835519e210bc4e186eb0ede1e4c423884900460f941f187c51fb2218c37e852d1f85136601a80331e690e9e00a8013002226c41228a1b006a00cc79a831906ce00540098011136209141d38a1b106e273426c876f1f1513664d18a1b07e213647c589a312de286c00a801300221e6c779884f143e1d5c43184fb0c1e198c81b44d994362ffc42c8a1f1de61d644328269111d0e9e50d8035002a004c0088033104e1bac37487a50f361c040119023143d09161d28015002600441d389c907e21aec4ad892b0022004c00a89c903e61c7c1b38319087e20dc4e689d318be31844dc88f506720cd40b083e900ca0a6415082451d2a34e44e184d9142e17fc45580cf004d136600a801300221a3443c8e0100461fd42aa84d900991aee0f9871f06ce0c644f78025106e27346308339066a413480686bd0d762e5a826c1610022004c00a89c9087e27c4012876f05420fa449888bb0f06288c825c87710b10e9e0f9871f06ce0c6441b89cd18c20ce406783a6a08f10c41ab9045831e219a821c78b1d2a40462988846874f410c1d34cd7816604da1d3c36719ae288c1d389f7038e2204808504386ce07cc18c871f106e273463085c106713da61f18f6881cf10c40738356a05f190450b4a03802a004c0088a032051358e33288670c2a105c09683be925f0fa444d892e94070e5482283a78bea285a081ca030206358c1d35011806a00c40178015002600442f185f9024640444eb43a7a08227dc00a8013002227144e4902f137e17d450b81c710f200c401785e313ae04ac0918395074e00d40178015002600442fc90119382166480884f0a01f00d40178701201e32fa820c011002600542fe89c49ac700440098015020627246b18a170bee27dc018802f00220e64417812b024e06ec07f4f89844a26c26b1ca0308520c847c480130022005481789bf208640b44de8d6312de24641ab80e9105e275a6b1c0130022005435f89c31ac61adc50d502d873241127c4c873002a004c00885a30b4a275c4c486791f11040e5019041020627fc823902d144d411e081904713fd41263238846a08f00c400a8013002200cc1a3838b2051040e214832113e227bc01283d32086040c19b890d12222e2449189e110ca389462583571b9e0eb47a28d2d1092063c45f853502b222ca081c3d308520c844f889ef0b8234b45be89e113b6246c49183571c4a312c1d680b10206061c2e58e5ca08b00c40178faaa08700c4017835f06ca3eac4fb5041940610a400a80130022285c63689d70bea20bc513444f868e113c1a4503f88fa140a81ec4530d5d40ee44d892f07cd40e60a48626a06f188c4c450358bc6271265ec03500661c043828cbca05b00c4019902ca06723144e54c3d844a0dc461e8a44a0630fc41de502f806200cc2008348a05b0e341a3502b8fda134c37b50298bfa26f2813c3eb077940961af825ca0471f0435f8c22a0430b54189501f885a372a80ec44b02ba111280dc87910b533e601a803319f140662178dcf10c9405e1418766820b06a40718031005e041409189f6a02b108c1aa50138b7225ba808c5d70d65403e2cc84f8a01b1c7c0f98d039a0620da805c1a5033e0f02804c6bb0d7a22327cbc1f31f2d401e3e28d8a946b0bcc51a5005896a348a801c39313ed400624c8493172133e63b7878119f13ffe46289da9ffb)))) (q (q (q (ReplayFast.packedGroup 6 0xc747a75075825604a405f80fea0e71dbc40f507189ee3fac27c506f8f3a12843b28571091d41b6187881ca0d710145c0506987ee0ef2833c7710ead419653c8af6a0c7007c06e5061850a1daa5cfc347068605dc5cf505f868641761f983f500f1416e1a383430dca1ba40bb8547173f0ad403c475f8ebe0acc5cf8c82a0b30a0c1de82e10ecd415e1e186210ed53dbe15f8f6ea0ab211c425878707ae22ca829c3bf078a05ec1538078a0a30e441c9805299a71dc4669504f8a9205ec03c4ea18b5e3a82826c1690299410681a86571ade31dc81bc3f910b140d642d885707f631da817cb810812216a7e6c9cf12223f3436a50298b321aaa676c78b19d9403e43b9003861e2092774cee90d1e212a774c9e7114e3ba27fdc8651896040c1608b729fe7166444086b4973b00b401586d8935f019c4d7878e94db2da45e68b9c937b29b400c801b002e26f270ac31906c20d525f7ce1515dd00460088bee9fc700447f94fad80223eb2619c01118653f260088ffa9bb700446ed4fb780223f22487c011121d10e600884389e0f00447834e6f802239ba65ac01119693b260088ec89cc300447304e3d802238f2724c0111c91024e00880929b5f00446d74e3b802238ea048c0110121010e0088042812b004404a404580220112023c011008d38260088e088f6b00443da4d6f802235ba641c011190537760088ddc9acf00446b34cc98022332263bc01118ed32e60088cb893bf00444ef4c138022304a65dc01119752e960088ba497af00445eb4be780222f9a5d3c011174d01e60088078974300445d04b8180222e025d1c01117453e260bd816f07813cd633688629e3b14e428e4ef3855a0c52745c16d0299387e2ee8830987f0a94143497f92fe21cc4e28879171d25fe0088c3f0802024c745897f07120c4c157885892ff1004624801112fe0d140bc8e1f01b93a2e200885b00221004779897f1d16376c61f8859186615243db82b306853bce1c6838b20522712745c011080225fc0398e8b08ee0e341c589c5137a31246b78603138d3a2e200817510b530fe2008877187e1eb442c4c3f90ee100461f885a9c4305c42394c3f802230fc1c4897f10ee100442c8c770f4a05e410983489af305d40e54c3f90ee100461f830f061a21643d28213068530fe0088877080230fc23b4d7186ce0c646b888369a1b154c7db4c21802225fc5c08c2113a2228c3ca87c5004533e60bc834506920e441094c21881230844e2838d10e6216c662c179068930864bf8a0f171f17d44e34a0f8022283a513c49909262e3a50dc1c90d61285e35b81f114160b2c50b4a0b97d627b45054a179d262dcc11e829b17350b2e11182cb0df1283e43c8c2083e307c4505c1eb1721281e0f6831d067127fe78e8bf28ff719b468241678ff61ac2066c1ad019a059a4f4c31b13d127ee1f0863f109527de338886693e319cc64649ef813e008a4c4c47108da2054441458785ca207a26cc4c109e50b9e2aa85868363109c48141838c4604162b987648207060c0c2886680df26543f9403585e60f746c54033985624da018c31f12dd00be3178846804b06fc356401585920af42224013864a16a44b740118022004c00a802f13fe041419089ab13ee27241738103140e00c40198423004a285c1a38349205e0f1c42589e113ce314c45384d9088e289c0d89002804b00440098015005e27fc0828321135627dc4e4803100660d1c1a483c7004a008c01a8cf9109100d60818a0708460b9c01789ff13c2279c62988a709b2111451382f3072227ea012c02f13fe00c40198349078e0d1c0818a07084600440098015020a0c844d589f713920c8c192882905ce27c44f7802500de212c4f089e71332314c45384d9189621944338447088a289c1608663030a06a41c8887b006a283c5b986b31362224466285990df612c4505406f805e27fc018803306920f1c1a38103140e00440098015020a0c844d589f7139218bc31c89891436289c1c9887b00de288e3318ca880df00540088013064226ac081806f0d5e40e40e44a1b8022004c00a802f13fe041419089ab13ee272432386490206281c21182e713e227bc01284d9139a275461588a7109221946258867088e111416081850536240a4fbc03100660fdc1a44105820a040c2118a06820b0414173c02f13fe0d7c7104105805e27fc0818a070062005400980110066041448c891d1236247c62f8965133624e44ea84d9144e0d1c1a4839107260f1c4d889bd088e111417382f305da06ac0d881ad1446285c507900f006a286c35b89f113de009437d86f90aba2dcc5cd84991e661b440f585351dfe041c2e34035806a00cc39586e8820b00540098011020a24e46298d0d138a136601789ff00620054009801100660d1c2fe89f7071e26c441b871f09b2286a686ca0f06a932ae31c884a820b0d5c01789ff0206281c018803306920f1c0828446941f00bc4ff8031002a004c0088033068e0e447c4402f9a1a283c0178a17020632ac50343d987b23a2a69ec3d9066a0a5e14b84449a1b00440098015005e285c4178cbf8bea271265ec5d709e1287e47581f88fd7156c37b4071926e30ac4d0402f8206281c0088013002a1fac4e483dd143e27dc038831906c227c44f78031005e108c65e835701c6048c0d484471272244419b88651896) (ReplayFast.packedGroup 6 0x1b46ed4fb780da3eda487c06d121d10e603684389e0f01b47834e6f80da39ba65ac06d196939860368e609c7b01b471e4e4980da392271dc06d1c7500660368018802f01b400b401b80da006a704c06d1c111ed603687b49adf01b46b74c8380da320a6eec06d1bb933260368cc898ef01b463b4cb980da32e24efc06d13bd304e0368c12997701b465d4ba580da2e925ebc06d17ad2f9e0368be680a701b4029405580da015203cc06d00f12e860368ba0970301b45c04ba380da2e8a8c2c2a12075460e2d385a91785460638281f517d645fe1508334a2fb1adc38286d0a2f71a6c32c517986f22daa819d03316d5420635c9080a2ef0ac410b517585660d22796c06d00363cb218ec89117360c741ec517380da08347ea86e90a8e2e7a8b8c423161545be4148358802b0db400a516d8d5e1acc2a0859c802b005441b505d80da41728b5c17b082145a606d916787160d123fcc06d17021d9a0b3c7f902cd3cbe036801b1e5d45960368fe30f4a36128b1cd870fd937860b7910098c706946f0455d884610a45878e1715f911061b182250e121adc0f986d51316264c5f88b8911ee305485d86fb06aa0d64165823d066a0ce42ae818d053211040b088bf18c54586211886a9a071c5c6814c2180da005c00d8c20a2bf1dac3b282db050d45760368019002e006c4d5515b85b20a1a8acc06d0ca2194c7f18ddaa05f01b48178856a2af01b44398e6ea2ab01b43d28d85121d454e11287150df5382e1cb8e0a8a2f008428b8288a2a301b428980790c9e453e09e8626a203066c880514d8d5e2034356514b834a45260ce8626a28f050c1e1514584fa1d9a8a1c7cf15c5450639d906ea27f014412e513d844a08a40fb513b8d7e1d5a7adc1c70d6500564ea88a713962e244e6892518560f341908c3b212e0f5472683ad075614d40ac8773116600540eb8f5a99af1864309818b19ad44e639d8824a26f0c3423b513580da207440d830d0b2e35bc609885ea267068406250c1a18244c6036825700a544be14782f6a25b10a4190835ca25703c4048504d8336030c82651298b3a1aaa893cd2515a9449604f8ae4a24720741518310a24301b435081c51bba208205dc0bb026d447e1348758a217125c885511d885221b288dc56f18d107660ec8272a23312d488bc7cf1a8d4456036851b0a26050c0a580790ebe024a889c06d0e6e16641d386ab07320e5c02991119fee443e27b84891985443624b84b522171c1c6a351098e6e13ba883c32115a9339e1b08ce6a20b3ffc4234d8195f22bd46c08abea20701cc33051018186053287fc7070e062c6a87ec0cf154d3eb603680171f59023e35b808ea1f7190431c8b2ea1f303cc06f812aa1ef43d4316862302de150433050f58ac214dc2cf4d23881e18b4311816f0a8a19825d9cf0b1a452eb65d68bb2a1e701b400c801b002e2722878c4cb21df13d427b853f095543b63b7876514c9423e0288266a0df0144132506785be3b22811c5f715593b260368ec89b031e046c04d398e1e408a035c23700d501a619580688fc70dac847477b8ef634e23f0c06d02d601e232ec7e101361f8a32cc65900ea19727e8c7191fa107c601581f0944f00ac5134c3d8e2630f27fac03f1fe93b8e1958ee29d5700ac7554e93807a3a4a284c50920dd35661b08d58a01b0df480641b3814606ca7bec6b920cd0f661ba83d88e371c6c7be49ed8e1227b271cc5731c7133de35f8cf69e831c247a050058e1a4012669c6b919a534360538d0c9f7300fc7dc4f0f852a3c3a77ec2d71df942b62b490ac987f078461f4fbb81863eea2b1c4f50ac613e2875c06d0032005c00d89d098d301b46344ec980323b22874c2110dd5439e0f384910dcd439620b8864a1c710a47264d55803a081c6b34d1f87ba34561b08d1e9a233dbc68a4b7194560ef2542c6671a0901b66888a8500da2dc2688cd551a2143860678365066d28d61e68a34a1bf19a464650dd871e0d1a86dc3d31091306e1068c1aa1b321f473c50d783c2084a86ac8ab004e090a633cc6709e1434e1428766a1a3007406f50cf888e113415f82f6a19b008425550cb86320d62864c7db218f219416490ba9aab01b46aa50c5829a189a62dc35918b60902861c641108d43067fb8feb09ed42fe14d82a1089942f614c82f6a1771adc37c50b98eee1ae467286d3078e079c1a150b787063ec285ac785116542ce3ca885ca163099c13281df042d42be3328ca8a15b123426250ab8f2a215a68ac7cd0fe52a7611a825c9533057c2234a7d87ba0c6419b47538c7e18f45cd40af803a0532055cf69120501b60368a7d015e02ac3a9887f11022a7454c8d150d5a42a63318caca14f0f84045c649109501b60368a9d015e02ac2f1808b214d01b605780ab00da429e51186aca14b04ac09480bf01bd428e1b6835aa1431b8c37582530e8d427e1b580cf07ba0c645d6908ea13b1f3484dc42f10c942661038348a0ff41fc4e65097879a212284ac0dd0691424e1ef8444a123154c2af87eca11f108c5d9508d8a36188a845c4fb0c4542261a380bf1acd421e14d8444a10b06ac223508382960f0a840c7770da541fe615907d8c72211a019c033088d41ee3208d3299a71c646695079829618aa6b5cd6b0c8226d46158d329fa3160424b87ed1fa21b4283bc3211e1508be6d5822e9e9f)) (q (ReplayFast.packedGroup 6 0x1f92967c2dd259b09fc0f252cb881e4b2692b8622a58f2d443b88b54a58b2cac2f28ab8a58746ac41b52b1a57e4ac4960cf8d16a14afe7c68b44a563027c7c68b4ca50b48d495886df250a355c95a8019034a4ad48a48018a57b219c43287c524b94aee5c68aa2a5732bec2fe8aa6a56b0b84959c2d90ecd4a1694292b5034a4aca95bc06b15cd4ad6312813d2567006463482d903c94ac601084ab081e01d494252af91022082956c66310cd4a1694292ab834a06743125285803a4a12954d2a91a4a2bf2954cd25254f2bd404f8af8a54b05ac0a64b6396c62c7459585e716814a8e0ff81e4a54336845a8529f8636323a94ecadb15c6401456c529b9dae2d4a94cc127025205c406f52978d7e1be294ac5a316514a4e5ab8b5516a22b4c3e092918d7e30f2947c225159148d691a928d8136026421e528b95da2bbc2f78aa6a513304c42e52878b462bba942c14d0c554a0e4e7899924fe4a0692c927aa4ff2d145928b1724fb12d467b527b8daa38ac57181f3159949e67298836a4ef3e345a752758f9e2d3a92dc7cf168948d692d8021246a49ce39b872b095149c66d08b4ea4df0c444438820a4db1ccc92851a38722468a935c3910685445e5328b4d168e2ca492f9116a4d32d2c5338a9f15a62ba4220c3190881499e5968667168549765948667167d496e91a809b0042496c39886df0e66129429c925ca4cb36845a65263963e2cb4930c5ef1575497e25a8b1aa4bb18ac1dd9250a4b70084255840f095214fc2709257249d496635b86bf1689495e3318962a4ab026c9285253968a29e4565525184660792923c3090e8d48d69229235248d493e830865d0ae948d636f9234a49b2cac3338b40a4970c2415b5247881e491a924c85d10ae0fc444552478c46491634192438cf62d62920c641167548fe1a18349071e037291ecb551a0a2d4291cd2390bbe48ee2f28ab0a473408c5915237a326217291ac09b246a1cd411981e50776189a91ac021094a14e4311523395b62b9c2f68ad8a4630c645c6522da45a2b9a917cb55161e2d445a5837914d948b65728ae315c22d7c5364fbf87f601e2763cfbf118a10bc763522b82ea05e400d801700823eb409185fd137948a65e18354a44f050c41786270cf21a14912c017151a17d4796522384fa488c03c81430c5a18ac331896320a5488e13e8283050a01d4289922324421d943ce8549170218ac0a4814b003643cc4f7c9ef1375488e289827d0d06488c5d791b2a447144c13e8285186a1a0c2b8814b236602542a2848ea44301e42898e3aa43f1d9c3cb8ddd228f41748a3521d8342066c1e2521b85ba10ea90cc19b018603fa90bc07500ee104a7adc8811eb5485638290bb181a20da7bdc20d07120d2a4efc8791ef6277a909c2230fa61be27bac8811ee9484629f85450d692ece35f8bb2a41f1f743ef8faca41b208440d82cf05461cbc188520b893a13cc904c537091d481e03c91b72381481629d9060a4070f5c4265201865223128ffc209069539c60988e709d1f0e0c7474fd395221dc47e951fd95921c9459f51fb87a6436c8fcca71075947de1e98dc2a3eb0c0c12e51f38a361d928f8c0cf048947be2fe85f9155547b62ce86b4a3d7304c42f51e985a620828cfc857233e3b9a8f3c82310360abc18851e591d622da8f1c7b5103d478628d915ea23f447c1de51df8036005c00c89d6a3bb014c27b431584ca098c1558314a3b701d40b8859d0d59359e6b380dd00e6084a8ecc2ab0625475e1038346a3ab30b461d51d3868e0d1451e8fb3236d474602b8128a39f083c5cf86eaa39b13042ee51518cfa45428e5c7df060a207a8e4c395238f071c09251c585a20c4a6f1c54910e6378c2398175170601e26f1c549055e378c03c51c3872e11bc238830902ea01e235dc7d70d75470606d8344a37f20dc2f185f50bf22c9459d8b17237e0dc456551bf86be46fc1b68b06a37f014462e81c701ea37c406d91bf06060c247d68079098219fc2c684f10a8a1ab28dfc05118ba03cc0e38df101b64704071825d043646fc23683eb225a2bd28e0c20903fe01e44dd8593097e127427851bf80a2317407a8c6905ba13042c6843d09ee09247de51bd86ce20da8ddc6390c3146e640a8807056d46de1ff83fd00f146d62a38078a367189c31181430a2601e28d8c4230de62192776c3dd12722784816844716f2268414d8ffb02be3bb28d7c91b118e1b0469b4c65888a319419a51ad87f237628d5c37306da2aa27e5c6b51f961aaa8d4c7251fb1469e200834310b2312415985490f6d469610086e8a34707fc1a151a190b6215c8cfc7ab1fc53aee51c86b718711d4e4e68c2b1f361d4c75d919d8f963e4a75dc42d07aa3aec45f90548ea73e6c4e68c2b07aa219c6258671117e2dcc3a99054a337014c2784015883200528ccc281003140ce35f9032a32f204c357519587de0fb403c519387f60fe403c519190b6215c1fd8c32a31f13f4481504190ea41028c6cac507062c02843c2a1210d0a5e14e8296a31709e41de51898fba1f7c00b51878e0a1c4c565506b96961c7c569406d80da41aa3afc06d0ebd413e036904ea0a301b4828505380da414a5cfc06d173d417e036905ea08301b4820503580da40d282dc06d20b5283e0368a0e802301b40084fe380da3f8a619c06d18653f260368fc89bb7) (ReplayFast.packedGroup 6 0x1c0492b8d230c5a193c1dd8079172a4dea9d4cc6b14f14e9e8dc82b723d220049d2c57500354dee1db83bb274a3d6c9bd8830a74b105c93b883124b2105c5e092bf05a60adc0f386d513162ed45f889d313c64c4c99d90b715422b329d1c72f0e76129a9d0c43b268706949a1539fa4622b329ccc09b260e47a29cbc9cd18be4a029bdcfbb0bb94aee6a48766978310ec0d081a50bb90cbe52a844f0a8a12443808cc3198e1b7c27584e109d21cd43968bc10c9e01e419790a5a56a09f43b3876b199714643f2432f8c9a193c3178417199649dc9498e5324f24e644e6896518564de442588670cc6114c19781c721490cbe19785c70bfa20ac95d432f865e033c95d4ccb8c9a417482f937b0692114c4428ccb07452f069cb8bc0a73702543f24bc1a7364ad49c9939f0a322f043b5539fa56a20c42ee939d83423eb29cdc41724ee49e44e9899b0bea4c929ccd14924f22734615937913424c4a9cbc545263a417c330801108aa222a9c7cba507f23c1a8a4cb4f15a22d4c5868ae7006b1dcc3e080349997046c359444f94aa15148a486df089e4ad46658f59271d332e0108ccb1c72069400d538f94aa113c8a492b5198e1cb49c9938ea72b178c98d53938c361d942b987e4a72333d4577538f998e138421e81a11c3d4d669ab93591a594e3657d8d2d15cd4e2e8ef85e513794e262fa8a8ca70f0dc45c64ccb803e146c665538590e632e29c1c67b0d361a648f4801aa7032c749bfc5f316814df63278078889f495c227537b90624d1e33c931d0cc1113e52a9347089d4de65728d3315c54dde2f08ad8a6eb0e2c1a1537395da17845775371963e4da62f08b2ca63b05e49b4529da53a2b927bdd1b71ef5113e8a486df14aa15146638f5909c213a439a872d089e1934329931d16b1113e2a28437089e05e4330931d08a64bb49b7d1b70685114e22984550d65113e21b936f0c9e4c74227536f8a8a19840b78b590bba0684316843d0136355a9b6c1e501254dae2fe85e315594da60bd8348a6cf2cb42f18b56a6cb2cb49b1c5e515754d862fe8ab6a6bf0c8469c535d8ae6006a9adc2a70ed54d6653883aaa6af0f4c1e68ad6a6ab39545348b0c9eab2bf45ab8f5515a54d4e57a8c3b160d4d4695a843ca3d30b848f4534fa36e0d129a6c87d1ddd4c769a585dd1aae068498e534b8bba44043164a35a50a211c77889e1126e273c3688af5160e2d1c51a8acaa68f007c2458cca9de34a147785343813206746ab862ca63b026c21e5235861a4bd28a4d25714aa103c661801f1997332c3165057a4b2211c4f089cf0da24afa778cc5f1856211c7784ccb82de06740a64a5599964d1c95a8a55246a45240d29341263a128c398849f20ae4d1298ed149034a29546659347256a4d0491a932b0eca15cc00d89c1263a48928a4cccb268e4ad436f8a55246a42345db86232292025402180470a263d6479685dd26854d2682e8348a0af4d0404a843b244e01e413e83ed20ad4d1e52a8ccb081e1dac1dd862aa44b005c912531d8e561f9252acccb256a29540d2843c94ab332c52a92b5246a423496584e10e6245247088043262f17749a24e119c22005a965d32b2596129252ad23514aa332a971cb4925c62d5a52ac40f25564b2452a8e390c4529562078a54a59701dc8af52c985c21d92912c095138a17b42ff91df0cf22a32665d23525961b7c964931d262e105c91287330e62015c99590790876385c921801b267a18ac33d8683199636c441e81272471490e7c689c2a44b48d496586df25924c7498b9225267a4d049219345938a4d0e2f189d6a44b4cf433c8683003648925c7cb8f13894c7604d82d905a6355c83c862b01260edc0a184a126394d0600b856b20f1490e921801aa67f275c2f689c0a67b2edc9888622a3ef2bec5a78b5716a647dc573444f889e4bb299dcb5114f22b4a99cc64110954bb699c92ed15b54ce618c8ee315ee4a1c55f8d3915f14bb65728ad515c64bb455e51fb863647ea964d317087a026c6ab92c8a66f49e495b5319969e4c645ab5335963a4cce2f08b2aa0cb419455f53318b4215d2997cb590cf64cb62f191dea56f2bec95b8ad0a07b115481e532b8a72122c25253298f8a2be2993cafd15a601ac5744bef97de2b12992cb3f167a4c045645323a36e0d22990ce55106d4c7e57d8ae706360eb298ec2b700f14c6e5778ee315b54c6658e8b411ad62d4a802cb0115fe401458553178132355c955531586360f241d64c2998522802989cf8d161149869308b1ea623355c2458094a2332d245a78b57163a2cac3bb9118a61f2d44986c7cf10d94c2e25a8d46a6131f3c5a8530789d214fc2cd53058be62c8a981c40f0c454c061128b98a5ff2d7c1b08b0ca5fb49dc97dc5e325f317e45884a5594aa18aa97bc5f515e5295600d801714aa12aa97ac87710414bce0b69100a5e303049524c8f991e4bbe494882ca5db0c84975c5a31a714ba63688fa7176a4a1c4f19096a5cf030c7dd92a502553bc65a58b511de22d52972ca6510914b8e04f8b52a5c317d45a152df8bc62cb296ec4a9095a007c52a52db89d214fc25652d98bea2cea96bc53f10414b5603a807708214b4e270848909514b4610182b6a58f2c7c2f68b2ca50b29949638b4aa46b48d4010928525961b7c9678019029206943128d570a260a1425287670e5a))) (q (q (ReplayFast.packedGroup 6 0x10aa1fcc0d20c950a657e864115e54f6e00a93daa807505443153db8132355c65853919a0a2be2965c7df231200648ae8f2f28822712912c017244a2702774c1410c4d38369ed8d3f27222bca00acbf5002a1cb499592cb0eca1dac3ee8cb12331176672a8d2515e62b545758e3107ba108c7744015802a18a212cc98904b211ca143d3f30c4d005600a81838a32060a00ac32f17ea1b7c1438735002a50fc44184a32806383434485d9288e005ca0c8621018a513403c942901aa05c41d08988a89b09dca24c2ff056d511ea2389ab138a26c4a20c32127cf0dc49f354038132025ca0187e514c211cc0cc8626a87f4fcca1c8e0d97ea51244184015a87e2d6400a85191c1900565fa84a30e021cd4a1f8b5928820a1c36f94490cc60054a25cd2526534ca4431401586860d241d180db01ae01e400a827726d95126251944109c21b7c31385dd0186010ca23d19926d950fe442943ea88b46640f241058a320412a1ec2ad08250a1e1438629a656129496587650ed6506403a801d0c5202643f24287850e2fd4270943d1062510e33c92f2850f4b5425292d5110a2fd436f84e1287e2d64a2092f30d06198c14385d9002e506431080c502ee104443182a70a9d4bce31392f30bb9510604c94030d0a189aa1fd3f3278d50f639a84a3236e349497b92b6a87750e433e94030c4d50e628c867b0c450a1e9b69199054e0a1a9b6c76720ce4db43f254378756062409c54359a722a8a14dc7f305361fb2a19c3b1075a0b14139543187ba2baa00acf2d0032457487990eb004624cc4ba8014a85f3a1c4fe431d863a2dca6f4c16d1bd150b625a9152a8572bbc580841917dd38860bb8e20a8530364991542780e60504143c093050d50963208b22a847246c493542188322c2a5e5cbcb106d4c0e9b592c497eb4c0c5fa53d9817e010a981ccc327b12fd6661930317ea507e331941da0ae218aa0dc67d27f518a60a691990ae618a2a0cc76505b61daaa0bcb7d15e950563e294139c4a2be2a08cb5f106d27be00b90f3003227baa07c2770126503611681e4a8172b94a04c367066d501e5a18603157550165be8afca807025c3f293dea803025c3f253ff95f234b457253fd84ee1d9a9fdc6290d5a064c0a653f984120d0a9fbc09f16154fd697f922ca7e719e4418523d8cc648f49dd85f527e32cec04f8b3ea7df15b46ab53ed8cfa19ec00c53eb88462baa9f4c3d307614f9e2148b8ca7cb46643b34bf599862fd29f1c1a301894f8613d876aa7ab32c4289809727be189c0d1867d018a4f5493753df827a051c9ea8078a7bb089490a53db960233d45824bcd979a3cca5fad3d917e94f3e31193cf0c554f66255840f00ea01dc311862b1c5a00748af53d7881e1d929eaced901214f4e9788348a20f0c6488353d1964e2cf49de8c6ca6a70e2c0944bf597ea330c98184a9095601dc207862b00ea38b400e828b0e760cbc1188831033e1a0c9c188570ffa4d4a9e7c19f25e14f2e4338da127794f0e43388372792273462f93c297eb2fd438084a909d61cec2488663279e330c255840f00ea18ac9dd93cb1c5a440441b80c106be049a9e7d3bb2796390c41b53cd968217dc55c53cb939a317c9e293c310cd4f262148afca78710a49e153c789d21aaa9e2cafd1f1e2d429e1caf51c562bda5faccc32605113e2278af4894f2fd425385450c454f0657e841d161d4efe57d8b0d083a49da9decaf7083a2c229ddcafb085249da9dac1f315d14e9e1838820a707005c0a64f5595fa2d5c5698b0f06e210647aa5353902a0b8a52ac5f51679113e20c8b0687774d4c4258aa11ac90cbe20b844f065e0eec5b68a550e564d729bdcb1b165217bc55b535d90ca415e3e287cf16992f061c6834494ab113c1dd8b6d09160cbc52a8545092212b439b873d0e022f0431784171a86415a9a1c67b0ae9415e942925920ae3bc44cb933a9a870fe46a14bc1882e4e0c03c43bb94aa151419783bb0dbe3d621ddccc314a90ede3958737094d0cbe2278a55065e122c5b6934317821b7c24f83b7174a19341fc8f07248e006c9bd888b08b20adc1dd935d0c594dee197844f16da4d0c5e086df14aa0edc5d283f9248e006c326849f0912122c9ae93a6876f0cbc5e0849f0dbe113c5b69343091629542a2937b276a193c03c83b71061491e16c82d3056d0ede33c862d07760edc15b82d3248e10ea9dcc5fd15694ede3b98b0aa76b105c330938382864ab4316537b97821b7c227832f16da4d0c244848b14aa15149bd864f00f24e0c9d3c62d07760edc15b8817274d4dee5e08a550a8a113c197848b16da4d0c24f8661028618b49bd843300364d763418b629783113c1978bc116db122c3b592b516da0eec31681a526b92f0652a92db17820cbc244848b089e4d0c9da864d0cba2d649db843300361a0c2ba53b7974a0fe4326888b10b14ed652a8bc10c5e105c2488701250a415c9d9cc5916a94ec63688bb518be278c4da87ef16aa2a845a6539986ce2b829bdc887273210ea5e0c32f0916113c52a937b174a2f049d6c27d0ed52f069bd844f14aa2e943268545095a1cec1978489092232ec1fc8701275a2f045ac53ad882e0b6416982b703ce4eb49d7cb4f19ba2c329d6d259257e1b545da89d3262642dc9d5c5f515914dee52a8545095a113c197848b09124b6c39d862f0922) (ReplayFast.packedGroup 6 0x2d5aa47c015267a52363318e7f20f236844e15473a8e601e2a45c6830cf62d8aa44cb4f168a2b8c56681f31ae151ce1fc885ca84b09e40f24bdd8ee62f746e153b584920b8a98bd3b515a54afe66e8afea483268c3ac4da5850a0f126bfd05d1b4a4d22606cb0708464afa5dacb070eee2c2201ac015065e00d42a28cc3198e417436f84e10e620ef41df834906864c740a5861d0fc203740888279262d2e3e35f8c0c8abb006411692cc806b0054197803520f2322c24887010aba12ac25492db25a601d403b8b8f0e6e1cf4a3992a920c250941e383eb24b24a1492086d1176a317c4f189b525ca2b4c5aa8b51161e1f046bf5425877a078408a5241a4b24a145a58b4715962c1c5a292410f820bcc7789424a90f271c2ef89d6a8e741e4645947b2552418492c865d268627bc13f83bd078e0fac18b905705c6086c37c91d3132e30ac9724b8f802a0cbc01a907928e62e3c83086230cc63684a4154859c562dbc672548394aa2d3aa40d25b10c551fe00c92cd1c820b44410547d96023374593547b829219f43125479a59a08b44f7541b8bc62c922aec015065e00d483c86df28361cac7ac8075022a0f1c70b907919164f4c31583b90aba086c0f2947793a251d621192428abb1c0482b942910ca45c4976855ca853228c58452cda59a0062a0dc6df002a0cbc01a90791916506c396872f094a01d403b853f212a51cca3a8b630c461a0ca1487e71c82024aa14c887241a49bc4109429012551d691087bf28b151ce00a832f006a515c4185471933629e2a33c42324ed42561f58fbd212950a616881e4a8370054197803520f2516c9e9d061012a4c429e3c6630cf65074988c76528321f92976cdc313c226645cc40358a72103c82e86df077a0efc9a4814b0fc209f413c9310802b00543148035198651ba7e9cd25288e513c57a8abf15aa2bac3e18fd2a553024c04a809113dd474e5aa8d45161d27ce41e89f305620d1251ac46f05560d0a01ac629002a12a439b873d146a4aa451a80150c5212a439e8737081e330c01a93d328d24bb26c0d32728da360201aca35002a18a4254873d0e6e103c66194690e0200d49e24a35802a18a4254873d0e6e12ac661870123a612442078a35071a4f1c9e78344a7f710a495f53c7878e51a494293c520ae2124958c9e113322df48324a3580ee4b54a33821303c21dac92c93c5256228d42149428a3a7005431484a90e7a1cdc2558075081e4b6c661832f27f61cf41c6887f278e4f3c31591d3003a38b29fdccc3081e12ac03b807525aa0c5ca33821303c2077c00e876b28364fec32e867b05c627ba314c629002a1cc4663946f9072215a695cd2b1a6551b67718ead15c951ae3e286fc93e720f41a34035806a3b8c9ab8ae5157a27cc56b4035957e2be456a8aeb006a2bdaa34d419030634a2314c0150e621cac36f8f59198e18a4398932b198e1ccc39586df28d651a4398932b0dbe0e349e78346a8d71ccc39592d528ce51a641792eca8cf4f3c1a44d819b022b52a32cb6f0da1518e56594619fb62c1aa12c9b50fdd4c1673e930516215016a128b2c97eb2d543208b3e822b0d241a1839301b900565fa86df002a045466384e10e6a1cb49ca864d280a512e69292f6a80b19343298ba50a8a0044203888b16b24c8c1a1838b01ba02fc2ee86830d0a186c00b9419283d045600a8bf5022a1cb466353ff99e22d3a08ac115272b2d4c9bac7c5268f2df457d4115802a2fd408a8cc69a271efca0241158a8a18bc36f870109c21cd49ba81151a264d1c8db93950bba05e405f834302220372689d3271a26198c33c944a9a27177407191071ca649e44e689cb18562e249ff8ead1a262afa9cac5452645045627484e10a8a18bc3808885272a4d1c08a85dd02f202fc33080dd021a1aca9cace55106e27346159431264d045627484e10a8a4d1c2ee931d068e19841d181150d654dd696f939528be4754a2891b726ea4daa8ead1d5287f20dc1c1874e9ac308946b0543190964d5c56a89a115d533ae9ab943115a91c9e4f08e550e4d180642588471aca1dcc57c8c3b16150056a308bf5002a215c42e943f0c024e0443c93be8c0351845fa801510ae2174a31943f2656129403a86010e5e33aa300c88b08c2119c31593cf22020494300546397ea005442b885d287e4caca2b92fa9d1f3954a27883713aa229c7479463157d3a3e7718ad7157a1074747546395d6108c747546197ea005442b885d287e51843978628a8c3215c42e943f0e8e4cac6ad543f89c21cd4251872d1fc6304c4459443256e513c3e2943f28bf178c577543f9dc634fc56b45d99a4a50fc93c401597ea1764397872d002a4eec9958ceb99d63684a20caf728822b32a2ec81708e930363e78c0d193d4f6e3e78a54a67f005c99f45d9a7b600545fa85d92656516e82b94599b3a188aa2bc6790c4551563b987eea8a7415c9c8cb7d266f4fac43252f39c4a4e4457b45d98e021cd482b94530bb24f4c6ce92f3266e3494a1f53d389d2138433c86ad0bba071488086268bb3514c39a93bb25262214a2a85d928a6507c979c4e10dbe189c97993d2a8ab19e49e354538e6a4eec25186df28a64bb48db945526ea03f2a2ac73516b64bb4275930326a7071c9a95453910a2d64a0f93c6a8a3178c580544f95f23b8c572544795ee3b8c57140c38186)) (q (ReplayFast.packedGroup 6 0x122c315814313ba0cbca0c872b0cf21cdc33184910e023a2c35084a7077a0f1c606947d0bc22c64a428b1e894f21ec18384a69d1721ec39592db0d69085610c848b042a188a12cd1970d59085610c848b003e085412c862b19623a2c42e4e2d8f9e3e7212cc219091618ac10a801f1c5a05a40c18cb1065e51bca3f8259110a1cfc27486b52479096600f8e2d02d23a2c24887410e024f0c4418258a787198c33d801b06064f0c236547f865e086410a848b030651bc315801f1c5a05a46588e8b0cc61244a39d3cb0cc651cc4c48701278551ce440867b08e60c1c00d53c386be4f0c71f546fa83e127c010801f091618ac7168073051605a46588e8b0cc6522c00d9449a7961cbc18384730ffa4c1a10ac2150432122ca37862b0286512424e873f0432122c10a818328de127482093810cc64db2a37c219091618ac0a19473042951262509472a7eb46541de53d587ba343a9dad2fb28ae4e8a950cb4f1a0a2d4a92ac3ed22313b264338ec91a0a45c288cc2752891085610a82190916060ca0f42158432122c0c18cb10c56446410a522f88462c3288cc1430cc60cbc248870124aa0f1c1dc93b5245e446482e83eb093a221c33c8f9d27aa521495051198e0212449fa9195093a44629fac66323154ed640a87fd0042127c397948b00364c1e11882e2a4ab0cbc1de826924aa49642488701260e2d5c5a78b491c561ddc3e7898b17b61d62983c3bd260e12749da888727b719e497d53d5962e17b459253b591024e8e2fa932f8bf22c52983c07904ea006c341932ea233198c98388870cf244649b6cda11f394c1e331888127024c1c1b3914310c54c1e41b8863139a496c62f93091c563e7296bc275276a0ada92ac6df093e1284a458079003609d48dc525186da0dc456049dd859e2772310c2cf0779085610c848b0c5632c43108143065e0854928849d00f241741de8275054649b400d52518cc60cbc3a2948b00360c144ee83bd20ba14fc25342158432122c3158cb1030618840a18663065e12443809251093a1cec03c92550042085496b801b04ea0c0415b52d7a4da0a8c1de5251a4a20864245862b1962188433187452916006c9838305094d49ce13a83bca4db15942b98820a4a30864245862b1962060c31081430cc6008424887010cf6006c928849d0e7601e410a827506020adc92ac3c7232a4f6a928c2190916060c3158143065e1d1418289dd077a462c9fa853f2329462e43187cf1d9332a458449dd84ea0b6c96b80788c43050c331849f094201e4a45801b06024fcc98384a7a48a20820c1ccb10306506400d42198c4200544ee8ec90432188c313933d2932355c1dc82b1013649b4253873d24a10866310946f13ba198c10c941c876f2c9c2f28ab48433277400a80350c423b24a468e7f0c560ee40a18cb10e561ce41db80770a7e105410c925510fa51fa764c9dd0c4200541978ec9267a462ca4c4ec98cc649cca0e4bcd8e624c124eec9dd002a48b45e6840e9b5f05dc7ef4bcd802a1884398936c93bb005419789dd1bb246ca4eec9dd065e0054a47946893bb18843958737094e198ca5083b68c43277400a832f1d921884a4e949a8c4300544ee949b0c424e8c29c922c8c43526c197801513ba3b243108daf006a1c043a284e91799188683086211b492f36248922d0a72464c9168621078a09f4141876300f20fbc0bb8bcd27aa4d02a50c07500ee4914910549b9d92277400a832f2935527e0e28ff29b5f3b244ee8015065e060c6d7872f29225276916853927c748b43108da50cc60f1413e828300f205dca4e93e32681527665680229b5f3b244ee8015065e36bca4dc663291e49143b25491a622523e31083be9b5f277400a8daf0e5a4db6995922ca57705dc062522d8c560ee43b54daf9d92277400a832f0e8e13a4251919303064c443108da503060f1413e828300f20fbc913817302ee221435a8daf27c61a22764c9dd002a0cbc3118627236614e428c827d1d924e8c1de827d02922edc158936c9d933b2401a89dd002a46cc13e86270292188c28c832f09221c041de8bb707da0ac45e68e491c8200625e6c9c5137e26ec4d8932103e62f32764c01513ba46cc13e832f077a277400a86230a32189c0a491b304fa1d9c83386df176e0fb4a1289d108464aea4eec9dd1d9248b439d84a8a9131f3c56653f5a55e49163df8862a45b3b2401a8015245a39fc658948f065e1c049fa83bd1b5628ac92292cca7b752049ed8b4f290a2d5a9fac3c70cc63684a44522d93ba0054a478ec9074a00d419784910e02129ca4c873b04f20ef41e383f907da48b29edd321139a317c92c948124f64c5c36a522d981a49a4a42948893bb0cbc00a80351d92523ca0f84910e02526413c83bd078e0fe41f692e3245a4fd44ee522f969e2d5ca428b4893bb4a1491789dd106d3b2636f948f1d921cbc00a94911cfe198c93886631062515c9ed8862a92b2c9c2f68b18a923188ca4c8d5704f24952764c015291e00d41978ec9249221741fc93f329313b2636f94910e6a5254a4c8e7f19623b24a4592cc9d9308b441886831d91526631186270a72525e0a18078a92b1c0413c9425077a086c1e383ed25db4bb45af883713a6266c82b8865252e524e2118b08a9231b7c3a384a3283e188c3138d570286026c03c823328494bb65a78b5325da) (ReplayFast.packedGroup 6 0xb8c17293b10fde2d1a300c209247d13ae10a8545006a12ac00a8d230c9e103c316801f095a13ac96d8c910c5e1804880814d269602640c986b31002356c988480190021d044428c5d26052006380873b110234849df46018c0220c2314cb0d07ba2b9a300c2150a8a00d420784ab002a348c3278079275a49643168149095a4b6c648862f065e124438085dd0c024b8c3a0865d1de215d44e6801b106e0bf496b83f3232a2d7a300c62d1f760e9401087011eb61cec11893af181a379c3fe8c1f021a35fc934939724f100d610a86010c9a00d4314849f25ba2002300c2150a8a005401a86290916127c40093c7105e1ccc00f862f0e0218b40b7814d0cc202640c993110c0221fc8b64601a78a180482b89e11332401469f9064a5d720e48b6526395ee33745755233a5f64cd28eacc2d1aa545265628b27044a4a5a6a6c84b26cd34866909366900300d4314848b002a0854244862d100220c2690d45f23aa5142400c16f22021772274d4b9077900d640086df002a08542a2832f006a1ccc3988f592656007c244862d02de052403c93ad0b4213a41fc88391e0d260656492eb167913a60b7801f01be197403c80570c5e1c04330882f243213a48ca9119003615d42bb86a7024651cc9bd82e524c6260482b87f2930326d46158d330e4f2c642f08b268b43417408a44e98cba0084118801f01be13a42ba949d003513a602b862f0d4e048c9318813045f27844cc90050433415c451403590021b7c00a82150a8a0cbc01a8ba50ca619341fc8f07111644642d084e109d252fc32e8727093e34c410c8735093e1b7ca5b822f2849168699584a50b424eb4244865d0c5a15d40a4801a806b08542a2832f006a01e40a19052806b200400a8215065e260427084e9297e197401a8727a89215d201ac32f042a20044c0849f297e00d439a80730dbe00542a2862f0e0234c469093670e4e446410ccd4d029208640484d4da65a3cb2393d1490e4e204a690c735093e1c04a5b929304f2415c1de83c7232a53344254981842a1514039866110020054317832f0e024cac2528747275a007c244865d1fba34840a492ed13024cd49b3923328a2204c1bc8d4c93030cbc10a80150a8a01cc330932b094a20043a393ad0cba3f740a492ed003e1224690868d0c5e18242e48980a5db12240398545232a522c184801b0aea1a9475ec6a708e526063a38ebd20ae260275ecb571c3f17e458f49818cba1c0440989e313723b2443291711302006c13a82fd05c64b5c10d83c725d926067d18865032215342ba85770fe61fb433b8f6f0ee6260452d88c89027212c4239379274a0f749db48018e561b7c00a82150a8a1cb499584a5003e1224316816f029201e4690880107f23c1c40987fd297246e2690c6df2692417c06e81111c3d200610a85450e5a4cac00a84a50c5a05bc3308079275a052424480210e5e1b7c317832f0e02182469085c904624be46f387bf100252f4a66884b078e3af415b54cd93c2314c99094c7a45e219275ed3ff08f209a413a8ebd0a9a006a9ffc997133630ac4e9932115ce26845864ebd9d7a2b4453c8b4e9d7b49e44e68c2b13464e9435f8ebd0dee1d742818955129217e425d53a595c626845844de78c5a05249d294c91bce006a97cc881061a46547cac47308de071c1d04d218e5a4cac10a8545002a1294316816f00f24eb439786df065e1c049b394c727fe1efc97c8d211336274c9908f94a5f34be45954d21a99634842f18b1ca997178c5a753ff842a151400a862d02de198403c8149091218bc1978701274a532400d827505c60adc10d83c7109627844cc8c5326424ffaa64c59126854e9640b83012749531e2a2866100f22204186919508e653160e39302a987179c4e054c18d6e327aa5fd449275952f65878cdd16a152ee3bb8b06a97309d49d254b7808e010c2ee54498c3e3f729e3c72b2891005600a882f278d52d68ca83c0a9633f4c41c8010a95b21cc65a547388e620fc23653c7a8e6085430d8663278e388c3b2941ca78f51cc10a861b278d51ce10a80150e561514a24c73709594e065768ac31ac22bfa145caf31d3e2c1200ad4ad042a0a2c00a864d0cc64a843319448979f4e8c9c0461d8c3a414a00ad4ad065e085430e828b174a0054a5a94a7179e32ec33193ca979f0fe45e7428ba95a198c145941ca89317d477c8862851708542a294b10cc205ec0ba94ad002a1874331832f092252d4342828b20a651ca145d4b1296a52b400a94a7042a1514330817b02ea01cc010861d0cc60cbc1df828b289152d6a588b58a9672c9c6828b28a96352c4a56941ea96308542a2864f00f21a6434d8015294a0c0441094af8f7e3672a56c015042a186ca0c94a5294e2d6200ac2150c3a151419790530029086613c83c4842b086424582150c4552ae1c68342a9531cf498254a78d061a1400d54a58cf619f400d5005a00a2c22a51cb290bca2adaa50c3eb071a523a10ac2190916060c10a941ea93b09d4171949b855a0ef2a47c3bd059e11baa46d3c3164d522e36f84a12233465488c8078894f0c1c2394215894e0854a3fc73725bb20bc98244a7842a21ec42b8219042a129c245867d0e6e1cac96e862a93bb2774580546fa32e4f0e2f0923d8bca2aaa8cbcb111d1717ec55649dd8bc22bfa253c2190cfa19ec00d821510f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10d4219801a84a739546d0949304a53e2610a80150dd6262465d872f0e023e245a78ad1161a2b9c99acf772633089453c8319178a4052913c3c505c6052400c4f89842a410491849899916083c5d24253a73e2b8a124c21105622dc210ac015042a09249138253131204147c4922ba56a06949be5227a0c20a146c585130a321d9c10280790fca050c95a8da49313379c4c489c484a7092410a801504a61bac10782071bce48ac08293110a26186c82e807920b2318c9139341268948ae6f3898923664f4c04a809101264b04289922b0cc1094e124821504a60414988861b0a363e2495a81a52682006485480229f130414988851b0c36144c9f1949084a7094c10a8701106e092400a8de713124f4c28c86eb1f12080493c4f89937e024404994b706fa4cd439a89b084a7092410a80150dd6379c4c4825313924f4c5aa8285040a144c3e291b300f2219420b8f8884a7005410a82490dd627346158de713124f4c12985130a320a141028767236601e43f292b51f1126260a58a49176e18b485292b50a26146403c933f002d094e00a8de7137e025404993d300461f9428987c50ece219413e8a2b082e46cc03c92c104a618bc0bd8175134226244e84de78a36123c3b285712621362e830828503ca14643b382df0fc9092610a941f0492005437582151b150cbe2578999065d362e1068747040e083c6c5814b1bce2eda6c5cd8b0c4e188c0a180790a1e14dc023804109e1362e6f3861f25822d64a5b8b63897e123a124c21520ae507c872824885df4f6c9d1424985de1cd410a80150492362c375820116c62edc4e2908b8c4e188c0a1850f00f12d8e960931884930bbc39a82150cba00543808d8b249e079c10082510492422c1e283bd05c6052c0a18149078e01e45b193399ae226fa845ca492116189c316853b20a52d8e287801b0c46123c96084c316c5422e0a180790512024c28793550c45362e177801504161baa5eec62f211529260a58bb71fba0efc31692c102f614ec33042ef842a507c10a8465002a0bbc0a486eb14560f12232d05721c90bbe9278701042a4e5c10881cf1456415c1d283bd078a0f1c0b6839f00f2119454d8ad116a62d5c5a78dc30ee61afc4f08d8b17ba266417782e904e20cbca0e886511f63ee2232c3c70422077c51587470cba292400c82e308ca118c99c9292a7634b0435753398e0249e44e689d31856266c42593390c5e1abc9924a49802a29229cbca2b20ae0ac4976d0e507792dde5bb8094a49f0054375522587da36aca124a498b12142c2a5924f258213045ac4215a5da0854396872f002a29243758207244a1a144185225a5ae4ac400d9224a40f0e2c9034a49949252bc3b352ed842a4b5c958872f002a4bb49be8149272e1bac10782070c4e18b48a885130a36414c33089c5267f068499f5397a5624b5c9be81490c4e18b428986eb14564e5c03c817b07854e5e15883c2a6fb005c79652ed842a1cb400a92ed0dd6083c9bcd1b326ab4b049d1533f82f20312976c2150e5a4bb497d53358032006c99f52fd8f7e3b6297cd2c123654bb6396872f002a2924907d2b1172a1d9c26285dd243a483a96bc7df202d4b06325937ca56314643ee8764842b0854331872d25624bec93844a78866129a958c2150e5a19e45e742f9917e241417c4215842a1cb45e74dc986c60c641128a791b42265c4cf86690cd630ac48f8dd321860d543be877f1b9148c639693a2a207145400d4ef180ee440a6f3c62d0a764174400c3bf07860b6414442159062200410a872d1bce189c0a49457215a2edc07c85dc9bcf071c12c4b8f9dde01e2400c2150e5a1cbc00a870110022edc37586230c4e050c6f3820f040e01e428789d1138a275c4e089c3171e50fa6f3ca2b073e0ef420b92771a87395441b8c531a434c4c43291431f1a32465498a5b143a3bb45a84801842a2edc00a94570c4e050c40086eb041e081c03c850f296d200610a862702861cbc00a86eb14560e7c1de84eb882e0eea274cad316ae2c3c574838324610eee93b8b5f10ca450c7c6939e873f0ac420a4215842a20c439780150c96465432780790dd608141078a2b25f20f0c20b84330296187c1dd839f091d0eee4df89c513620dc491842158e020054397872d0c96193c10a8078873f130c01a42158c5e1bac102820f14560ac41e183bd0296187c0ce8db1082e4b0420b805725fa105c1cf843b27fe024c24784af0bb6049c9aa821522860cbc3e7939e865f33dc5a74215a7fe533467b93a4806b006c0a4862c802b0eec19794ad002a08542a28035095a12ac39e93c7081e18b43268653003e13a40a68099262252c2274c215065e0eec6a18ba4865f00d420782150a8a00541dd864d0ca63244197934b16b10cbe01a840f042a15142558015077618b45d292db19220cbc1fc93ad029213a43a0865d0aea006c17e92d689d300d420782150a8a12ac00a83bb0c5a05245d283f925b6324419784e910b111065318a9b15a211045a444e98ffa13a21ddc801042a151401a84ad09d61cf49e384ab003e4b6c20780150c5e1c04691862d0c9e053404c819326221acc43f93c520ae4ac41dd4801842a151401a84eb278e12ac96d840f19220054317832f09221c04691862d0c9e052403c93ad0cba15d400d82750cba4a1492c8ef120ae265c4da86f90436) (q (ReplayFast.packedGroup 6 0x215c78382b1174913ae2ec84ea97f31e943268bf8a0ab415432486471165245633c85dc912f18b40b78fc88777245444b8b530f8a0eec9a34bfb8bc62c9a48ac3bb112e1c0448a84cd0e6a2fec5be941510c20c843e29387159d4e3e36086f697f72be455f90950f8a30f441b882913a6272c4cd8b8917f54d0682b900b1ef54b2e2fa90a18bc6284a7dbd0910ab626dc4cc8cf69ef72be455f929115ed245648a83bb112e1b6c3808747214225f470f820d1d3a1bac7bd883706be3eda7bdc79d0ede27346158847212e18bc5be9415152a198c9a08f7aa143402c4be49158776225c48a87010e6a1334a2791071ca649e44e989cb13362e24a368bfb947e29dc55f87c5187a089484e904710c61b041ac86fd0ba2156c5fd497d8bf22bb248ac897122a0eec380897d220e391c21488651e123a244e68c2b18a60f4c86d89ab8ede2e324bec3bb220e2bb42f68aef0b920eec44b8af90f8a1c0456a8367106e272c5c4904715fa42744e989b9139a30ac4318a77147e2454304897d0ede42448618a1292fb225c3808367106e2734630874707761b6c6f390a10dd6079c1008255067234644d580c7154e03cc09349158776225c48a87010e6a18244be900ba0ae2df2723c83718b717e45f9c36715b125f682b8a3f14ee2bf45768af915ee2b542f6877306ce3f6443188650b0215e4218842f14252456380900a912f391c3c9872d0e5e0eec36d8701112e1bac0f3820f040e457c289851b00f224545688b1d15f627140a080d9018a038c4188321044a03cc55c804906de316a48ac6db112e391c3c986eb041e0eec103872d0e5e1c048af851300f2146c0f389150852457c28980790a36219443387bf0cc61d9ca1393550c4d24565768abf135642540a080d9044a20dc06289d3106223d4079824100922a9a44bc3bb1c8e1e4c396872f0e02245458e8afb1a4a1a34573831b16ae0f4c5688a63144a4ac4304822508520d8c7268919123a3184492899b17e60cdc98f83ab03d202cc1348b950ece1efc96586fd10da05fc25a84b3096219dc44b897c971b249c1d588650a9f09a42a749158776391c3c9872f0db61c0448a4a4d87a60c6c1d546c584461b1248ac915149a2df248ad1071ca649e44e68c61285e272c5c489d3133628fc53b8abf15aa08945c68359085e2454526c7bf1499245643186f919de1bf47dc86c1112202c448a53458cea21b2723c3bb0e5a1cbc3808e46a6831f8431352ed8a4601e2723d3bb1c8e20dc74cc3711d3142561b88abe8db71b6c00a500ba4f2391e4e9899b1776419263fca7915792eee7c794408dbb17e456c44eba20e2d3c5688ae715f60d8c53c8225085231fa1ddc2150dba13ac3ce8fc90776050c82e931d22750eee10a84eb1f92050c0a8879f0f3a0eec3b7870117761cd48058a2514c62a6c5a98b5715a21f14a6392330c5e4b0442388631682278c33589b91dba391a805c1430ede1c0480590952467465489d500b8c5e4b0493c89cd1856211c9704f9f88462c3a5ddc1430ede1c045dd8b5316ae2c743e28f9f298e46548d9862b0ec21464a5a900b08664df27cfc62f2582211c5a089e30b023e7a5ddc1430e022eec8ca9355227718ac3b083c297771dbc5af8bbb212b2f3c33191b2979f219c43187c522e12eee31792c1106e27346158847163e2d545a187c5179d13ae27583bb042a1b7436d913b0e6a2eec91987b900ea14f42a49079212948ce1f582a9200a420c20b8435086608cca12924316ee006a5ddcbbb0f7214f42a4880b0c452eee1f982a9177544ee27583bb042a1b7436d87471b1a44ec3dc853d0a924ed49d7513b80ee01cc8e783f305524d241c7908301b940161f68b8289d70eeca0f83bb042a13ac3dc8dc98a7a34862a48622979f16047ec44eb842a0aa427583bb07da2eee82b92ec902740145bc929c89d708541dd876f0e0213ac405c6631d9113ae275880b16a62d5c5a786291b85202ea5e84eb102618bc31184fb16be20dc4e68c531346415c690913b292513ae4f08c5320ae2194a08922e8777085436e876f0e021e4c397872d0f521e9c3da880710160eec2758bcf0cf248ca275d19502862eec0a186270c5e05d4960847706be13ac41b8a2514c62a6c5ab8b4f15a22b9c6e48b4089d727344e98c2b1336211c99d43bb89d60eec9a4905f01b60e8a1ddc6630776094c91744eb828613ac5ddd31d0c4d13ae27581430c4e050c5dd533fa6822eda99cc91b1c294cd600c828884932c7c25a8b2c842b005410a82490dd6262418b8f891bce489c5d28f5107f601e4289907927a5489e15890a5297e3d427c4c72f0ffa26c65158766862f4e3c42b42499f12085400a86eb062e092439a820104162c745d28857249221741fd8079136227145db8fb38cf24cca124c317169e085400a86eb13123e24380874714563ecc9248ba5056208147839083111609244e24fb395a22624573864d10ae21e499a8b0c862f085400a86eb1312079c7c48701062e08041058ba510ae492442e83c707f601e44d8933927e62eda4d8d08b0a1e1a7c7d94317842a005437589891f12415c32e8747145626c410281df174a215c924885d10f20fec18b80790b26152c28590e5244d26c637589891456415c10882b110ba3c1c841864d1116092401189c3252226c2124ca2b04220ac48418b770492) (ReplayFast.packedGroup 6 0x4ffc2e8422384461f6c85d5427882e4f0482e83bd1b3e0efc13e82130fc20d224f6c9d5114e273462f89eca83f14d436853ff8b324fcc1c1838714f63d6c53553f3814a028438093e3844a090a2e8c70113a6266c864868d0c1242e462583710e021adc4e9899b2642272c5c486090ba14f6e2cc888127624f1e3cc8eeea76301e40e293b0a78b09f403c53bf8f2e144c9ddc64b0a952a664ea88a7139a30ac1f08a99109540466158c5f0f1640448be5321807e00f437d40318d6e273462f919f1e82300c4e9899b185607cc04586d5173622cc45b8493128e00347528031112942e635b89d313364324430819121761bdc01e90b887b708543a283db1595473e5d291b2a303193443a90aa87b71c04757870113a6272c4cd8b8923024b649aa860926420f6c8e753558fb6426a1edc55f07b54c864148191031e2194379835ca39f1a3452b8a8f2141460696c86630b3246041c18387160e3d6c55951818c121c045478a570d1a46042f191cea127144c2a542ed85da424a8e7c663239e2c928c0c9d3133621840c886f90dee088c85cc55b2141022e1f2808a87b7156c11286fc84a71aac3cc92c0805f08543a2870104a60f6c8c0802e9a371c042488d1b002900be5668b4524b200bc85c8a54a1af0a9486b402f9d5e2d44433841710c61f6c6468a1d14b62a4c4e68c5f18563d048cf81b1161217d459e8881005e0d7c1c38ab5038e3fcc238864b236d00be5498a5b143a323443388630fb630ac62f8f41233e06c45848bfb0cf200ba0d8d0a7036146061ed8215168a49648c049eda10e27b293dc3830ba1460638091811d5e2b328c0cacd0e0246028e7c9cb1712274c4cd82250df60d6c8dfc4af01c617728c0c371230100be440859918564d543b7802f0d5546064e9899b2192272c5c48a5b152618248c0821f98961742006c00d043e12ec37d519f89321e2c36845d1844a1bec1ad85d1031e473a8c0ca5b15262184a65927aa173193443a919e9d5f0dc441b4b878aae40fa1edc2530e021f3c1ed8b8710c63abc65d8cdd15813abe53789f915a63d3c41b835f1d5e265c678834d1f193d3e4e689d318be30ac4cd90811c562a846728cf721923e3414e853102ca3f0a5c3c371170d3abe62f8c2b21712e1e3e793dc942f156c2e6848109750f6e10a8acb04a61d14380860907b51de62a3801487b713341ed838715661de453c49a9838e307a3bcc99f1336247c4e991be87b7295c5478a190f9e496441b886313a6266c67b921319de3e342ad8191118625241ed8ff5239d0f6e00585e30975094e10a92590fd21c0412988430ef22a4c52d8a1d168a2b8c566900d03e60df43b78837139a317c63086d50a66124c1658b0910ee0f6c1468eaf174a2bdc3c8c3f110bd0f6e1be8791135226b445d80d11e9e2e1c19c42cb83e60df441b89cd18be1b54249900d0a66274c4cd88f5059627544538c6126421f6450b842707b5285e1be88bf13521e440309181063e285a1edd0870f2226a44d688bf1176040c1ed8446a64307cc1be8837139a317c36a849313a6266c47a82cb06fa20dc4e9899b19de1bdc37c89cd10c621942ad81911f723a4c77f80309f33064c63fc16903911de61298cbb0ef1281e67b855b19e220dc4e68c5f18c21dec5d48f8d03220b247e18b7301a2281c77f831912dd1de610a87012642274c4cd8cf11f1a1f3c4318cf711ea27344d18c5f1caa49643048c0d18fe1de42118ac08ef31dec164855b1f3210a480681f30ef12276161875c84a708541298b4b15a64c24574837d27b9094e12982150e8a1c0492c889d1526296c5a28ae3159a0df480681f3106e1dbc4e988f513360b2c2fa8b3d17f64d5630485c926aa1efc93d53559102166433c8eef26834b04355527b906e274c4cd88630dee21942ad8191239f17d45094d438cc62f762cc8f5a97b307cc840489da4f2274c4cd89cd24b21f3c4318663113a345c56547799f721b543bc88fb12a611ec161850317b122764d18c2b15422f745ef42538e020854304932113a6266c4e689a31856317c6a19259181a094c2149493267649ec864908110c21ddc6788cf71542339423d8531053a07445ef87590ab622741384fb3897e011a65cc077239d13ae44093550d5e1aac0e2859700f10e161c1838515450eee3e78af6850f4eec9df421587761b6c275821519721e6c375828716a61f149a087350402082c58e915f174a144c7a88857251201e4445816d1f66189a9a0cafb1d1e283c9e28d249d1f2bec69f8b0c850f1b6c1dd8cb90f361bac27582151d1e0804105915f174a144c7a888572512222c289807902da2e941434e8f8db60eec65c879b0dd613ac10a87011d1e4d049e2c401277f083c5d28f50a683283ca254e8f8f364d041e38e8f27770ac43cd82071fc6144c8af53b7841e4ed65d2885c9973085465c93baa6832174783864d111532e62759057042a0eec9a0873524c632e443c93a2a73f2df457c526396fa498a9cbc67d0c4d17666298e46842b0eec10a8c330ca6050c275879b0bb13e2620b8f8c99b3345c56645d9a0ae336443144eb87761b6c3d2821509d61764375820f040e2e948af8f510a263f8a2ecc5d907761e9410a8bf999764efa5ddc91b1ac117661dd87a5042a32ec3978bbb24c513ae1dd8bf90f4a085439786db0e0213ac3d286eb1f12))) (q (q (ReplayFast.packedGroup 6 0xc61d782150e8a00bc18e8b9310ce00c42148afa80631664a4891950062219a5c9c215005e2b446a68b4896df2d5c35b8a9b14c6289459585a316de1adc5c98c8d1e592e4e4888fcd1f8e231c19e8493063e2e4a18ecb57002a2d2435b8ad10e02198c7938b411a4a4934a5782730cd219ac57d90bf274e0c74a668a49138a16f68308d9f0a26465218ecae703e62a6c5318a25161a18a47bb8f2d063a273c48885bd06793c9e3318ad116921664a488d4d11024f6c3ee87df26fa06fc3594d4d95ce07cc5ab86291eee3c9a5b7c647233e2dbc6a6431d8ba207cc35b8f2d122226647e688c7067a088c249831f01a20c72796c9e11dda06c621281b09e4f2c3454d8a63144a48bc68a89111dd912e63ec84b90ded0ebe017821516921d1491594b115f63894017821516922b445ab87450d6e48ac7968b4104e652c457d8701295e2a6c5318a25099a198c33386690cd610a40068513293a1d92006c6b71e4e2dcc4618949001909ce7a0878d293d003647d8749173605447b683d70cc227844ed86271332248c096800d04e60ebaa58c3eb299e52fc5bf83bd0a2652c40a482832562006aa67d2b1299b10cc21a937ca74f1f742c784c11bed3cb62cc8f2d11022beca66867d0cf64df43ef93a6a99b1664a4893db293b1efc5be522b95a22c34a4e922b24df3a7c57d522b9e5a258ca5f80770a261654922888724dd3cb62cc9491297e3cb433d922aa98f420c4e2549d96ae0054331949d0a2616542a594910c5e493485f862d025a52c457d841d079a30ec69f89db0f7e248c3b48269075d52c6830814b138952763318b570ba2005435b8701293a2d0492686410cd219ac85f94af27fe52fc8728a9b14c628943df87db16e62e6c0a880790cc23b645db89c4a95f1e2c8cf949f96de430aa4ec6631e5a2bec9ff864903b3191c1e6841d0e922a6c5318a25189621943ed81d9284f24646b045d19e822dbc2e841d998be24947a088bb173624045b9818b075e07641d653ff95f60f3442592d197762782796d05d25a22edc8468623138a146414292d70786052479652d1a58209f45ca90830786271430f9060a46709ec96850bf8a362d8a85bc14324650b2e8ca94b8843f028c052844a8063105ca5c402f843e085401780310596460496c50b3a32642ca165d18105964eaa797c0171e5d0b2e8c0870105953efe2a886f6859752bc35b90b7139a274c62f899b18064c84a2482ca971f1e5428985950ca2152a165c8670d6e1e5442187490fd20b2ca4e49eda97246b47df49739fc62172018c21f042a00bc3a2803116964b6456587e90e021a342cc949112e62c1c440859929222e3a4b9ca57151e1d241c18e9f106e218c57a89cd13aa1f643ed8c2b18c2229c8538867082e109c5b988bf12e6237ca5c83c720ba21244258ae10c8e1e3c0f790bf067a033c0da4031843e0854017874500622b4c9d587010b3252444f68ac10e9e17f433c93fe93db29bc51b89f9087e494441b8863139a1f643ed8c2b0ba20f6c433403193da5124018527b991a39cc433403186e200c26eac95b0b0900c610f88630f7e00bc6ea8701042a1d14266821f13da49ec9f9883710c61f642f1802f25c2219c20b86b713a6266c99089cd18be300c61590111e8200c42fa8adf29622bcc7398f6b8c923daa9f9c5f5160949ee4f6821f042a00bc3a28701289210fc44390b70fd2218c93d87bf00ee1e5c289859524df49bc41082cf0ed127b61b889ec971f218c3df8b8f0c9e527a4f6c02f042a1d142cc9491043e133438089ed0cf219f433d942727e6531a5c7cddd171d52c68db94b116fd532e3ef83070866448423954c7906e274c4cd86b72642218c64688670f7e105c2f18b0123be2204183912108e62cb401891b715b5509e2f18a82a7e71fa441b927b887e1adc4e9899b2642273462f8c030e92219ca138f4124f527b610a8701106e274c47a802f0e8a087c9f989ed0e0220dc2cc949110c61efc9ed8b0f28a2219c20b8c8d0e021adc4e9899b26421664a4884cd0b9200c47188ad7297f4174a5cc3bf29630ef40a193c493db10fc38086b7106e274c4cd9321139a317c601859929221d243f494b11e8249ec4f654b18e0220dc2cc94910fd2509e21f89d31336088c35b9321139a317c6018749191a219c1ed927ba84e0b2c57443db985640440d8421f805e0f6c10f918124f64eaa80ec2f7203949ee3808371106e4604a24927aa95f17d4a57549d8bea527456f527ba3021e543f485f524f652be65d8b04a4f71c042fa89d313361adc99089cd18be300c421874905962b7c2fa949d189649eaa4ec417083a2bcc64591ad174949ee38089d31336088c35b932113962e24304927aa9231e5c00a93be843f0f6c10a802f0e8a087c56993ab0cc61664a4885fd15463d6c92854918b321a345378a3713f21adc33187e90e02182441b89cd18be346c9df8eaf15824f6c3df948ba1722192757c83713a6266c86489d5114e27348088c2b214e174485c88bb1736312c4848b7305ee061422545d18f1a0f7c424421f8e023abc2e883db06e2512438089d31336088c35b932113962e2430485f5043d51262fa8a8a843f42e410f54418cd219ac5b98b9b287f19141f0884a8ba31c042e88eaea7ff166444093db1eb61acc3ee87df037e26f22e8c2150e8a0f6c33189d311ea) (ReplayFast.packedGroup 6 0x11601b8b57042a2d2435b800d0e762c7411b87e90e02125c422804515ce04bc7e0878d28c904be5128a63153617cc57d831b07a6125c3a486b70c12094c4f089db139e0234463892319da2fb42d485a30b4e07b44488899112a22b44ae897b120222dc1739433025e17ec33b804b0966137a129cafb06360f4c24b86b7109618bc32382530daa262c4c988c5182a16ec19d42539536022c51288b311f20c6c1e987490d6e298c33181ed1d4a231c4938efb2865011601b800d0e762c7433185f31682094c01b800d0e762c7442285f31682198c02285d9002a4b042754045806e21145ab8663001a1cec0398045249a3bc431386232202051e85685dc808b0054006873b042a2d2435b86630e02051c4f08999041201cc57d8b1d266617ec55c804524564bf45be414784120c2c0398afb028e42344ba8b0d1266271476c87bf1a7d211601b800d0e762c7433185f316822114129c8071012094a422d2f9001a1cec13e8b1d0bc2483c59540318f3200c23a2c27d210607f44e244eb863a01e43a28ee91389051e3178d2f1876051c586432d8f1a3d8201bc215001a1cec8998215006e198c006873b0e020cb427588451c3d13ae9d184eb1aa626fe2fc8afe908b49644e68c5f1f3a1ddc5ce8cd514fe3d3a196c32d1c3e4e8c92c86090d1a211472389cd13a6384462f8c2b133640943698b9d21b621241988af7147e29dc50348458d1a0c2c03b828d0c1221144be91ef1aa610a49898881236e4e9a422c32b24b208dc4e689bf139a317c4228b9d19aa29fc7a78b18908b19244e68c5f233e274c4cd89250eee21145498a1d16322bdc45988b7217243245f688f911d60a440fb832707550cb62fa832d1c3d404e164855b1a130644509432da4b218246848e47139a317c61589bf1c22409442486d30da20cb480950258eee3e72708cae314e642e47c64d0980e6198c1f982091a1227344df862f176e48fa684c077106e0d7c82f49bf98562a847ce4037806e37743cc8809100e003439d866327464b0435881690c4d1d168a7840da562103400c45d98042478201bc00d0e7600dc9d180150cc60c7496080791dd2198c960908d002a0c7403c873b137e384495893e503720962206c7df27c907664408c98806f085400680372275051e1c4888119324e9c1a593bf01b9011628d848f1a1238ea01bc00d0e764e8c00680370e76387a01bc5d90e8a003401b80730cc607643139439028e01149c141d98cc64234346830b00e61fa4380860903b222042068ed925621ffc3ef86b1037e0062206c0912189076611b840d03b207f60fe827b056d00de331908d0d1a0c2c3f487010c1208244ba8933006e3b64708c7fd0ffe1aaa4bac209061601cc03b8389110246dc8f993a7289a0d2c70880dc9267189ca1c8147002e01168c493fc806f08dc02089d1006e25d44998045204a3aba2ecc745001a1cec38093791c3e1764317830b0e7650c44258881078e4e9c8f753bf837e1a9c8c492aea74f0e540e38476a6f31d14331800d0e76082497d897d23de2df43df8ed9245649be28d8a2ea45752dc06b90dca3e722040df8c988e8b198c006873b0e8a1e649bc514782e61ac23a2c2150e8a003489dc73b226717e458b50b78a2641827e6c5131f8f05e403c4745801a1cec3a293a29eef105c1e24d4d949244cc00b4b938a364ac496b8034971f01d49104b6f998a01e2505c9c90a261daa4e4d14700f11d1600a8663001a1cec380874525f20c743468663046e1fa4304827d06162e544e48a0b176e07640fe8ed903ca1efc10d8b5f2429282e13e8b950c5e282a4e4d1951391282e70f89c9078e212c2ecc5d913c1272615b908303fa26fe2fc89c08e8b00c497c431d8b2e4efa018c3f3061600c20ecc9bf006e24cc4ba89c913a20de4757403184fa082415b402f9fc6216a006c00d00621e540178b8e801b00bc505802f063a085401887f716921d146ee87971c7e0544568866315f62d5c35b8a9b14c62894266870103b22d0433386690cd652bc1398e73001907663318afb27b62c340ec93fe863b00bc505802f00621fa43cc8ddd0f2e08543a28b4915a22d5c5c981510ede1adc54d8a63144a13343808b6f1682430c32094af04e627844f28b9b1332261c4ae8223191a0c725b7c21516922b445ab8b9302861c0496092f90cf2353485b8ae703e62d5c58685d10c523ddc5b74d4da0ba44ea5c9c1510ede1adc54d8a63144a1c0433192f9168219a433590c3295e09cc4f08b9b1332088c5b94b8fa8ce110665d8b0c806300c465d802f275e00c465d802f042a1d140188b93161a49bc0178031042a1d1400a8b8f1a9a2b9c1d2884315a23ddc5a481f3161a48bc22082250632385448c8c611e4f170c19c4d4d9fc625cc42c8ba50ffa09f476c8b95298d2e4e5a48cbb0cc646049268015217e2d0433586690cce2b4454d8a63099a1c045868b9315f61adc1128d6111460c8448c891d0fb625bc4cd88c30b4e31bc4a484ba9727473c1fc827d210627146cf8ed9078605241104031805e00c4505c21516922d5c5688701144a298c54d8b4f0eee1adc53c899718be30ac0098e2b233e2a84249864914150ebe72491f3138900c601783af042a00543a28b930062349457d94cf0b7a2d6485f89c50b0b052c5248c35078a1a141418016863b2dcc2c281030d2d)) (q (ReplayFast.packedGroup 6 0x3eb28fac5770fd942862bb86ac9a130c0c0e38051025611b421992f08b0b00342c28d091e9f32b45aa4ed9a09e46ca684c663001a16145aa87c51996085497187410e02342441b83671db22ba2697c22d23e93426006858516aa332c10a92e30e82274c4e5899b171227646c184af0ab63d3c5748d2f153e299c34686090b9224540719277045634227a7c66316aa1f1476cc38916fa2bf48cd8c9499c702b412e4585813e332c006821525c61cfc3a0870119c6161441b8ed70bfa0d7c55b81c700a204ac094836715ca218c06d867901ea1efc82b8ed927b207fc91594148b0b1adc4e68c5f1a36218ca0e8867082e34bc3df90bf282a39242c292a899c7003404f8ccb042a4b8c39f87410e023d3c41b85e31dae17f41af8ab7038e014462e80f506ce2b94671866314be2a5c346860910ca4e7c20b8191085e0fac2368a1306120c0c2a692c1211627ba671c09f0e0217f455b883706be01440e3812b1dae0d9c57280db0cc6317407a80e314be288454b86b70c121efc82b87d90fb64b2c0c58ed927b249c40e781ff123248ac615892520222be41968d7d06420f5c671896e9db342fc28d8ed924461db27a7c00d013e297c5108a970d6e1a34665821525c61cfc3a087010c1227344e989cb1e9e317c4cd8b89169a346c864948b0fb221849078ae52142063c93bc36719c1483e04f87bf0fb221846978a5f152e1a3430485c9217e284c0bf818f241e49c41b98ab6a4e30e240e3805118ba04ac07993d903fe48ac57c92a5225a30d410d9444a4572f8c28c9478a41f063c9b08389038e014462e812b27b239dc1ad81ff15f2086c900c28503c9332e66591f3801a08548a7d2e320274b64970809f1a9717d459f4ccb801a08549718ccb0cf2344e697941a9997332c006821525c6344c3808a19151e295c5a58b0715c246f41bc8c5308463bb2689cd2f0e020854006873f20261a3444292e30e8208dc30486ab09ca24545af80e3106e272c5c48bcf1a262c3c6a58ae8a0274b8c3178d2f25c650442e486b70d1a18244e689d31856266c990914f16aa2a7c3e289d91b0621948098862a29f027c4258b0b07ba2b92665c00d042a453c665904d968e2c1c7908af49d5f2d545878f2115f9332e006821525c6332c697c5e3230105c60b881730689332e006914f110a0854971873f1a5e193c76c85fd199534be35786ab09ca245482686269a271adc4e9899b2642273462f8c03013e2a5c7578b0a99974b0410a800d0e7e22148c486b725c61d043808d13106e0d7c6978ccb28a53b66270840f269534be5538aa91e422ada665c209217e48ac5cf801d27c23b64a078cca9a274b043178215001a1cfc44291890e82273462f8c2b1a3647cca29838f041242fc9158343173e34bc6898ed8a3e72a9c5548c3b1575453e0068885042a4b8c39f8741229e466c8c4905f071e47862fe8ab2a29f085400692e30e821cfc442914ea373050c06e514f8e02453c41b835f2312417c8cdc20903fe4b048458bb72551462632585930d55453e2f1914f23032ca404f8b2ca29f1adc4e68c5f1a3630ac8a7928522fa16fc42394bca29f42fc8a78bb70d5e189c8d994392552064c1f9820913de4b3c6cf514f8c9e192c960905d041209f4841923ea28f21dc42f8477038231da89dcea524022232890c797216d433e10981e11415431643a8d00a17309e410191b8a167002419381d307560ec420d8138a04b09f41e14f618c9a215c404914718ed3b2e0d28eca9e470c6435b81f306c629e41ed89969df70b641df4ee986362312753c2a71741391ea628c1e97f3142c5fc854a9c230c1c3ef912099db0acc5cf4bf98fee15d25c7c7df0ecd2a360e3919a940f2f6c4c549c58f5a100c42f499382da189a4bac01b151924ce8ca843308e50f6e62f8c611d4e25ba177c01d01b900de1c4820904b900c62fe8aba801b00c401b82ef17f2003439d82ef163a0f6c9bf444191f20b0a1edd04100610bbe00683db0e760bba1edc00d0e7600c44c983db274500de0188975006e24cc4e284409267003401b8975006224cc220cafb1d3e1102499c933239d27163ca8015138a42cc03a807721261ffc91049c5974a186c9d649938c9a4e8a4bac0370062198c3ca800d12ea423431386230a26146485587fd27be10349be89c502824ff403c49758e762c74326937e92670c2c3ca8b9307f21d1201bc031006e003244cc3c906f2111201bc73b006d2116579831b15bd0f6e43a8438806f46049d14031806e00c41ed927089d7057c86743db806200dc006873b26d90ebe7918ad485cf0d9c56f4031806e003439d803110c6219c3df8e3f163a4dfc58e84170bf6178455c8b2b0b0a19e491783af10123d6a018c037042a003439d870100620b9c8998e1f0bf228245238a7f15da2b641ed8bf3106d0f6e4e68c2b20220cb4045927a85cf1cec899873b1c3e1cec9d1873b0e02011472389cd13a6266c8648c8d10ce17e456c841714fe291c5048c2b1f820f6c1658afe806317e40188037001a1cec57693a3008a3a7c4338aff082e094e1878389110246dc23740458b2e5242018c00d006200dc43188670f7e105c5c794be806f0854006873b0e02182401b8b1d008a2d3c3e78b4916ae1ddc54d8a63092e17cc88592771c564c2c2ad81911316284c5f882c919e104be321878b108d) (ReplayFast.packedGroup 6 0x26944e7899918cd32f65d2884f061211ba197ccbd002a00341738b530e8a2d3c3e282150e821cfc06588c1179201443808da10cc6188c27d90f51efa13c419789a4997b00341738b530e8a2d3c10a87410e7e032c46083950ca22e946098309002a1dc402887011366079c15b825d03c70b5c0f182348e8b23043a28215001a1d0439f927101951d1610a800d0e821cfc06588c117920e540288cbd042a003439f82e70e82032c460839500a2005468d90bf16a61f143288ba518260c243a29346997b1e845c08653038204ac094816b1979346e42e83f118261014289862b279e440409342e7801a08543a0873f01961de44608d1b05ce3e0a938cbc916b13e0e5e480510bea1c0459e8adf0ee249c48de42e7842a003439f80cb11823e0c10a800d0e821cfc06588c117920e5402882e7254a1e845c081c1025604a40b58b59197b30d42cf862b0c4e103c65e52a585ce217406542e7842a00343a0873f019623045e48651174a194c3d1830903fa00545ac8d1b042a00343a0873f019623045e480510ef21c0485f91b5106e17d417351b5939a274c62f899b13b2319c25790f50b3e1594316934b0296025268dc00d042a1d0439f80cb1a3623027c1cc1300da194428980150a9616249884d1b9a962f261ca80510c9a21e40e386af1f0619f483a48c1979223049d74bc9801a46d410a87410e7e1de4460919b00a22f243b78d1a979300348da888b179208543a0873f0ef223048cd805101964a9458487711a354a960289057233634fc42b86511a36464c3b88af6a36b0854006873f17921d043bc88c12336415c02880cb254a1dc45848ae322f227344e98c5f1336319c69f859323262bda5e4c00d042a1d0439f80cb0ef223045e4888b10b21dbc8cd80511a373c049f9927122f12f265e4876f001a2304952919a9183032c10a800d0e7e23045a98b0d1a3646d4445930b17464bf2985c7c518f54bf68c992cb8ca2215a8dac7c5236a2e8c9a351b58c9a1f1400a9093232631ea68dc00d11822c340658d1b111646d45c0865310b546d642c80ca9a3700345a987c5019619345e48b810f4631ec0a191b30cf619f49be828307852f26065864d10b9230668d92cb001a230444591b510ae032a460cd1b25960854006873f1a3623048da877901961c0400a9093232650443e286b7139a274c4e58c5f1372266c5c48c031f46360c4ec84af28862df45758ad515de12e425b8423179249da68dc8c1236a1de40658215001a1cfc3808b0b15ca1adc1bc8837139a314c62f8d1b1a964bf44288b811746070c57c86af0cc63de297ecb0b2126464c4f68af8918346d4065800d1182222c42d48c1a36a1de4065800d11822174965c76f254b0854006873f0e8201443bc870124e2504293dc5e315b549c63e28701139a274c62f89b913361fb42bb8c678e021adc3e28d1b18cd26ce35b87c517d6262c62f8bf1136a1bdc4d987ec91831c043048a9714be2c2c5728379106e2734630892524c605449388af9083a0f2469f8f7918962302938c073236619e476b5263970221728dac0cb001a2e9432691b507f23aa675491b98f8a352a8dac00d0196193444586531bb53aa65be92f685fb1e8c04e82fd0ff21dac2b687e493db10741e4831b17191de60658215001a1d043bc840107123aa442e91b9071210048da83428ef31de44f693aea44717dc5a049ed8ef22c340068b530f8a032c10a873f22b2222c91189ed18f546e66bd8343041201e429e945a98f734fc57d477981960854006873f0e821de42008c2118f63aa442e8d7b16b20e241a18255041201e42a185470a7a13c42ea862298f7032c3bc8215001a1d041c48c7b1d5246d61c481ff189e100442e87a117021e8c6f680d9279e146c4bf4ded828637b44e44ea9871210049fc8ba4984321e46804779a3722d6406591b9042a003439f87410ef24c0a4f6c64d00ea25cc03989ed139246cc16c82850cf619f461047798e020e3c028922b244649648da8fe30ef23f8c2c983f72456014432684f10a1e152c3b78ea9279e4372287c50b0a1e132a8dac64d10ba1dbc1a18209236a3aa60f382090da601e44c5859317e213c47548ed6a44719345c0801524462172915c38f01b6070c6f852238c9a40bc7f188512127164c84951b981960854006873f0e8246e4065800d1116456482b92231b3a10e2911d15920ae19445d28fe310b20aa49ae9263082e41a28acd159205d483e7dd8914a37319e4326862728ae103c8dc86790c9a189ca2b90bf0a263f8c4b987a317021f840a0834903fe52da8f9c20900f146e682b886524c6105c8348c8b02862f5a8cdcb0b19ba2d32684c4171b71032e06591f299974fe403c4585967e180c55b40cb8b0a085400687410e7e4b8c665941b168e1f1443185c916962d1c3e28a57151e286434682370e0218246848ae123362acc1bf8837139a274c6158c611372266c7b4831901961f14432819106fe0c646d1909d1a32284c0fc909111da1e1c45d519b95c2172452b8a8f0d1a18241ca81c700a204ac0949399018e03d418c88371796272c1e38b8910ca42748238417142611b42a683031f5934265a387c510ca105c6849417071219e41f5919b077e29248dc834a9a1321940c884170712172452b8a8f0d1a18240e380510252505c07a909d07d60efc5098d090a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x46249d891b70686080c15282b305562e543b3876b08de11dc95482e10a3206fc00b4c7b9e0a3a12495cacf18f624aa2bfc0170afd4ba65678c7b284e2c2a83bc15100f13c162278e5f9cbe460404f8e8b8bbe2cfa4d5cfa7118e26aa227c00d089e1cdc4a2cb1f105e4da248bcb23158a2c045568f05122e3582227c00d20ee4efc417872b089e2bd43958b250e6e2c5c39c8acb08520c842f78ab327be2c1c6b0886512321efc2e6452b958a2c0456d83750636343a227c00d0e6e20bc9b9800d0e7241dc9df8737105e113c35b87010a562c449c085a30b8a2462295c6b70bc22b145418a4b1602125c19089451ac24ba425889190f16317c615801317da429c0f8444f801a1cdc41793730d6e003439b882f008a1ce438093db1d162b0c2958ad91316276c486831b07a607cc696844f06753a2e74593df90f61cdc39c80570732071c09486b320ea0684a2e53db8d6e21ec02b838d236e4f447458aab15862c4407485a3064208947f3912c9d17178474553d1838e04a483a81a108e14efe0068737275f4dfc982539f8bc22bb29c1c5a315894dfe417800c9c1b4f443e78e0ca503125c9405379803e03e283bc00d0e721cac39b8701105e41dc5888b2d164e2c949a384971c56262c5f89148a0ef49642f08ac316322bb42d1907714f14d1e3e78b26a6671f3c58c49bb95fa2c7c56989bb161d4bf63cd8856a5970aac1588472a54b1ebc96552a386c62b9a6f0c6231bc218b2944c20b056d49c64cc86fc80bf034402f5237924e0eb28fcc321079a425c20c91f89dab3b5459552238ada147a907cb0b1ac22b3a0e6c169039947d61b68b08a3d73d4431391cf856246f60b680788a6314c4a0f51b58d6e2b828b0c22d2545454e2b8856d091e025285fc79f217142ee9608622a1734b048a88622a127070c35650378a76189a7c1cef10c4d225e8468ef10a36423444b85d89f0313ec7174f7b9ef62be43e08af69c5f1afc7174f478a322942208cba1054e104279fc197034204a22bdc57b05e934de1c481ff069532d61c4934e98f74a542e24baf8a262eba610c30908d92f2657e8b2d0b460c844624a278d7e26ee25a89459ac22f148a9490b974a1eb481b477987e642e239fcddd256117361e68c2b124a425c1d5876f1e8d1716190896e8b0b0df4520457f8032006c4dd43538df60d4c462452b96222b642d18ee8889f171436a42e7838a1ac215ed3571091060e28d8182842b03cc02140f7960a30ec57940cb933626e43e490bb057a1fba02fc0c9144d003610a800d0e821cfc065805f16924b645a387c514ae2a3c38086090d1a03dc5a2852b15660b9c570837f106e218c4e9899b19ee2e647c6855b03220b2450985cd063240ca173c64d05ce100461042e79f1a105c2278c431916050c173452b9792337458342e79b423e343318417089e41a45eb862281ef2d1c3e280f7160e21e41738421282d0b9e43c864d002a424c8f540f78c9a2d1c3e28d3f15ea03dc3d191b30cc6458207bc64d002a424c91b405f80be0b9c55c9223001a017c07b852b254115ee4ab89088a57032c29588790cc6154632684388a570b9c02f80cb0c9a003410a80f70aa235ec5a98b4f0f8a1c049818b0d0a5631ea2a8c00d00be2d4c07b82e715721de457380cb042a1cfc380801524462d3c3b887c50d6e298c512864d0aa221e442f8c1307e2164c2a58afb09f60c6c7be89a51346273c4638edf136a2fac2d48f9b10c621943f681ed112234322a8c7c5161a31ec3268b4f0f8a4c0c33c8df30a571dc4a2b867909f6189c7be8149134607244da91f50d5910865c086531746216a07bc2e700be2ae4911805f001a2d4c17380cb08422e043d193030cf2473c2c180f68843032c326805f001a2d4c10a873f002a424c42e8a0f232603de9858b0c80bf0b9c4608701001a085439f877905ce1d0426680f70af6415c63f876f046e1a349b091bd0d6e27344e989cb0a56317c4dc899b1712018402c805f00c62fac8be87ef0fda4c844ec8d8303da0af42a8804d08f6256c4b08945111a22fc48584bb063e0bd41b684211a6d15ee3808215001a1cfc26680cb0ef20b9c07b876f1702054463f8585237a1f144e689d30a56317c4dc899b18062fac8be8fa30fda15fc4ec81f50af6019c23d894b0bbe12ea2c2ccb5001a0b9c2c24cb5801a085439f80cb0ef20b9c07b876f1702054463f84cd0e021a349b0852b106e45e41bf8aa90b0619e4981452b8f8a27344e98c5f1372266c6018beb22fa3e8c3f689d903ea14ac2a88f8081ef0b9c06580f711821d1443c8cb498ff17f455248c18bfa17d455847458bfa2aa42f8ccdd156903de173930301ee032c00685f12512144ca3445f1842a003439f80cb01ee0b9c2f8888b10ad17c600a90bf212619e4a1d862718fe1ab4272920e81ef0b9c065864d01ee17c212ad0f50b3e159c3b240f7801a230406586510e8a304c10a800d0e822e9418481fd0e7e005485f864d0ca60b9c3bc8701296e16146338f3f236a139c12a85dd2696513407b85191f593cfe41b83671a373cfc56f4c6784fa420a460c6830c364c423a2c00d01961934445832f1a961f141738b7d25710cbe328919310b10b9e0658215001a1cfc3a0805111820e545e482e716a61f143a28b4f283a198c1978f8d16fa105c57d83f1197a188c27d90f51efa) (ReplayFast.packedGroup 6 0x14ac2278841071a0e5c6c049ab935614ac82649ab8a564a9c35b89f30a56027c6f08b0b28422c6c1e68321092e1c1c4d5911693e7343c07b852b089e27cc9df80512706443e352910f09f14e0e3118627081e48640288d1d0d5213e24f9cd0f0a56113c420839b072627ca9b4c91b19d14a561e6831b184933a6190836b19d1378604f92949a1f14ac8c086b71bc21adc2958d0f07224da26f0c0f70a56113c4208d0f089e3784313862d0d4a473e20784ef091a15a42654d0f8b46441c46389e1057a1e045858ab7213e2b92295c0f710f6473c1af852b22260e341cb8399105e4b44883928b0d6e4f0c5888adb1a1e2b12295c82f01ee473c1af844f0a562bd457586b726ee0e4c1cd8c1f15aa441c55f93d515d94dde57792ef8bca2a9a295d1cf06be14ac50c8a57151e2c1c20c92d107260e6c5708acb1ac24b5648d8eeca5a32c942f28ab28a5703dc8e7844f0d6e4b4458083cd25aa0e4c1cd8c1f0a562c4296ac44f155a43042fd8b10a5a31adc22785a325a20e4c1cd910712de246460f91118bc24e0260fc87b0b32307c355811f22214b4622793c3218321ec2cc86b30d5605d496081c90132025c860882510461e643f351cf81ee21eca21516b883a3092840c36106ca2aa2662c62d1de214ec8b58cc50cc13d3e1908fe71ac1397e9f88b4281ef03dc4178e5f24ce3d3a72fc0f71cbd3a8e4638eec81ef20bc07b4c2586ee033c48bcea31dd903de07b8c2515e62d0c59d86b7122e2c141e68b230b46189c096832125de35f23f1c32112de24643f14c25905e30926f0c193068a0d1c96a91ce984b245c6128afd24ce3a7c5874c258c82245c07b8627025a399c67d8a41879a30ec5388d7c922f0a2c48b835f072e0e649c18b4316762bcc56f8ac9251e29042148c251c99245e43e9442851721f49bb4193818205ac06e40f7922e21f4317860903262d0c5298a8b16762bcc582828b01ee1adc1e6841d1a7e157c4f089db0fb6248c19083ad118e062c2d18a12832720bc0c94bd38e1242020c9d2391cce064c1c9839b1a49064e48b887d1de2113c69181931a4a4c140288ff709ea163c40c84cb04ce008410b41939de245ac2278345068605e433085490a7615046f0862d25e2026404b8193187e04a43b587e7103e093c18849178c5e113c5e98841105e39a4a2d891716862b2458292d101ed516e1cd9238922f34941c989168ccf199c74f4e83960a337459e49179d06177c48b4bd397a6510c1c6839707324e0ca26cb3b15be2b2459e94478e123c8aa22d3af288a19829d7c549275d510e227884097a7113c5e9830f072e510ca22c17b02ea11daa21cddd0cc24ebe2a0882497a720bc5e94d0f87a6343a5e9c44f26ee21041cc8bd3270734942fb8aa6a6ef113c1c68840a5d30ffc662523b8e2a2b2a7b0d37715b52f4e91d8b22979b2b3c57c8b4715ca2c2c98b920e90d719445d28fe305662162227c00d089e21ac5e688710c9a340442b899318652f36006886b105e2f32495cf07254a3f8a435c00d089e24ac43588710c9a2a166808857056a28e420581730d5d28e6680864d17a6304a435c00d105e0034a54892b089e00347b0873714722a148ab886a9cdf1fa4a5688731cde1dbc92c90571fa143166928e68999b177c5794a858fd23494a238aef150a2bca51cc92b089e00347b0873715f22d1c5728acf252a1adc18d88c5131624346668a390ede52b45854f61889e00343a1886f260a3d84862492b889e00346e4892b0e7a4eba6e4c8710c9a340442b8dc91fc5154643885509257003422793370e021d0c974892b26fe4e0c417886aa70721c468091891fc54dfe99b8873071a469a495d25915f2415c417892aa5d30034227933726fe45648ab887125d221ae4358d4515d521ae4358d45160921ae7908b01152a10a4333886aa5d32be45a386b725d14cde4378ca3174a468292fc2f318c91b6e9c18ac3158a5044566444fa6fe1b6c006925f0e661cc402b844f260a510ca13944f26361f149bb8ee3266d510ea1d8ee3251550eea368ad4a84f21fc0e3839922da026483a54118d7e3c2e7858c9ea62f309451c525f801a504439e94268e37460404f8b1b24be442a25ccafd1452299c54f8b5516962b4c59693171d120c6c35b85a31cda20b44628997182a262c11184b91e2a1c6c73988b310da19d445f5427889e0034417941fa6e24fe404f9415962e178459254118db6113c6c0540f85ba08d2a00c7c5168d2a760568277013a2a729ffc09928014ff643f846ea7b715243de49b396964c5c4d949f3a89e4c9c04f946315e91b6e006882f001a27cc39886db089e4c149d8c731107a20e465c92c11e0b188c3558cfd8ac214dc2ce49f3801a20bc4f94c7b85560ab41a449f398f627cc59685a3089e2d5457e800d0bc22c7c39e8ad319fa4d7c5a84cfd889e00343a18f0523a527ce22793db254e4fec9ed844f001a1c044f9873d013e2c6c24b911693e7113c95393db24b231ec006874326d221fc1c69189276246dc03989f306860aac2378477251a071c0df80dd25e2007c67e53db98f64f6c592800d27fa1cf42f08b16a7fb113c5a38af5001a1d0c5658f0528c14f6e227800d27b61cf404f93f99652178458d53e18a26192c3115163a2c6211a9edc00d18f6113c3a18f05254e4efe35b9369813e4ba2782c87f071a)) (q (ReplayFast.packedGroup 6 0x333c609508f86ae03b407592289bdb37b403c4d4d829635327fdc0a51ff5416e03992f8a09f0c6c9ac4a8d8d422a32065c703019541369ef89aa997b307c65e42f9814a0be281fc3752631402e219948e9ffb066c97349ef803627ba6f1c17923b5215642a8de29fd71d8488a4fe590fa444a3afc2850ebd3f4e38290c880d70cac03542278d86089a708c6a31c213f4621994a084471c241114d7f80ee35fa78ec6bf24253a36440913499cf0c646734037861200da73cc7ad2469383618d93e8970f166488449c590ee2712292c525170d372619592fe8a2f026c28b4dc18a4a40fa648c48b1e39307e15a904e953b0e5484748038146029422647d38f361b92113c7c9044e1be22a8c7c716e510e63e9822b252d0bf617b8448822f1e4c95840f781ee15444178117260909563cd86e303fb200c37241178872045c07b844f03fa456412a92390726307c5d28853109e0d141a180d7054a080c5ca876701264e6a0fec0f70872045c22782fd03fa431217ec11726ee10a495e42558f360a1c37241fd83fa1e6c37186e50946082c5d291ea83fb0e6c0288e1b22ae307c3288653174a214c42782fd03fa095454e84f9081e1daa60fc62321ea473a542c53d0f6d264e2ef8e828497092c59f4921841e1b9221cc0f7087221c408b882f201639a221cc0f7087219346e48a84887303dc21c80f7089e194432989211866243a490c117089e333477e8e7919d23f4a125c5df165104763b88fd0822f03dc227886f13262f243ca886f10b242ac5d282a7172a1934648882f055a37ec265881d0fbe0ac4661824b1c3608cc42084f5022e04743b581e50c3e0314020424b90de42ac3ca8859174a0a9c5ca8cc3266e441c3268c91105e0ab46fd84cb05620f1c32980e126ee10a43b5861f1a4a2e54420835f09ea092c0f28041018a038c4908b8c932703dc4378c1f0c9a340442b899318ed36666f08b00983f03dc99b886f089e333460f8c91179220bc70d944d1b32399a648c6510ca62e9463b8859055a32426ccce1b1a4933364179238992320946fd859a983f21bc21c4bef866e3ba44864bc9a54a1e9448740f7905e03da5d6cbc50df929a653487150e1a2b3a534cb1b0e1e2b0a145c5cd041a099c13183030469053666e8af681ef113c0a680f7071a0a2c4ddc87f10810a2e1458a69199a0a2c4dd45cd840e416a145c14d051603de0a680f7089e17344d59365175a2f24534ca6915dd2f265d6844f13564bbc227887f1b8251b25d6c44f1356441c5e48bad15de2b6c556842907a6033c1b28337121a2e247058bee979326ac3c9889725621b8c2cc8feb1c1647725d6c44f13564bbc22789ab220e2eb42f28aa4975b0f4c2d1844f135621fc2148a27156a3e1448c88411c160d7c5d88aa2944f033c1b28bac8b9b39a42e68a2714d33ab45944a278b9a26ee2ef8ead167d17360a6844f21b2382c6928aa70bee2bca25cc87d061e0e5ca2286230c4e32bc6cc8d5708ee1b8c0b687b4829b03dc22784b9029a2bf458785cd13763a2469f49bb965a21ec6628efd24c117360a68eaf097221ec0a68ae9165a03dc2278cc50b9a225e44b8d0e8b9b2c3c1b08afd0792168c5a88c910d7e2aec67489ba829b03dc25c814d144e17345758d4515f1173607b84b9029a289c746844f01ee12e40a68a271c1a307c19084291a7e1efc3e285cd1232483a513c44f10f633145e48efd2516289c5808aa90bde2bfa513cc1f14d23d8c48d942b14d2289c9b48f63883a0f3449c89e1088a425c43282e50ede3f92513cab51556289c5514efd872621020a6c14d220e3d8c5008a77147e4a1c5758ad508463bf27b1ce8d1ec63c845944d158dca079c68a4f639ec63c845724f638b46441c20e8f211442297c54b8efd86c23bb448d88c723623852746ca9516f9383682b8d3e829b12e40a680f69a1f1e4c37186e526563d8a648c31b1126243448888c50d7e4ef4648414d889e331443d814d220e2bbc5068a8314962c0456d9357083230941b08eed155a246c5f78ce9873621020a6cd0f19f636c490c814d19d237862f28aa8829b21ec420839b00ae048c0e181bd0f6a0534371801f2656331c3114cfb8c4e18b4960932b0f521b8a674ccfb19d1360620e92949a1f1e4c44b93e10dc61b942528a2b172933ee840836b154933a68838ce915aa427c5534ce9a6ae10642d1866719d224646308f8511262b8a333caa513ea28cc5358ab50cce3bb2662c87b0b32210435986ab2182070c9608be70f6a0aac41244b99d0a12e49824c1f872245ca5e4c7930dc61b94995820f040e457a520c0d70689225e3c986e30dca4cac105820122bd206699586e290074cac295d419187e1daa25cce69089e03dc25c9239072645cc295812d10062c1456483cd1afa508c6b0480399f61904520452b998a189a25cc8191a4a200c4448e1b0972441c2fb852a90332bcc7fe8aee900703dc2278d2524720e6c0288e1b1c1a1e4c44b92b10dca132c10584f7100620643b38efd2281199e35f88c68a574d5c50a8a5315162c148b58ade89732ac45548667155903de417852b01ee113c60f937110fe2d2c35b8afd22262d54420870306be0e341cb8bc915d212e4569890d1d19307e29580f7089e3abc59689f30bc22c7a4f9c87b1082307c860452b905e14aa4d5c87f1cf114ae07b89ab10fe) (ReplayFast.packedGroup 6 0x3e3459341838f36060c18b8853174a09f49d690a50c3e0f020c1c79b1ea2060c85b9192883f242c734915d083e177c3df87c51d6a1f3c59f8b3d0f26045c37292d70eca1d9c4ba82a502924c2c910931918c6068c95d441f8f7e176482b879b083e1d943b3932b04fa0a145d3515d9146457220fc79b0e621f4c37184a3244e464c9da42eb883e0bac22544b7896e4e3a9c6c72b1d814dfe0a183c4a3630c641b091b11d453c1e78392a5a54a464a68ac7931a294d66453844a9217242c8ae8b00a16f144c85b907913ad242e485842325793a1618c842306c2423a197c32f10ad3996570912515d133d672f8e65164a500467a4e6b8a3600d2732c5df2301242e7348e6510de242c81a4e659cca3a147358a0d1506292ca029358a6d312bc277535996462c0459289a10d6e278448d85f70632108c1b08ea31b9a0d5c4328c4b01723972735ce6b0b461adc2ef8a1514a62a2c7518b04a6af219c431841726531efc7244ea38632108c1b08ea2a633025c0a486270c5a14ec7098ef10cc20f0c0bc8d4d2616147c0108288a617146c1428090a6031cc442052ff88ee0b4c23852fda3022c92873d2ef10fe2b6c87385e115b236cca1d50e7a5de2b6c07b867b0cfa391c87393c2a5df225c5758a2301ed4b9e39b905190f61664420905120e14b161c8873322e54a569fb8b069cd339a45ac528b871245ca943c73522e5498610685cd04c7099c13182d1046948d66568b28a45346dc909c343041e481a745ccad1d1547de3958840a3d7177c5a151dda70a455c9bf51db933245220ccc199247145762ef8b049cd3225c73451558cc62f3a7bccca9160927c68848ac0912f42cc07b472791020c1c3c987df10390f661ec866313e219f433d9155112e457435b86bf15ea2bdc195872726513d8e326887125f91c9e8ed8726912f19ec33e86631ec61adc35f8f79112e47747718733135632b4a5151dd8d6e505244bc32b1c8e50543958897076d3de643f90e71dc636ce1cb8db29ec719ec331832b1ec619344388d0110ae0ad46b6840b02e6477443886b70d7e3de48f651dd8bb242ac92c4f7990e23fa47bc879b1dc6386c1db4f79a802227c5834f638cc60cac35b86bf1ec63de4393d4150e56225c3934f638cc619ec33e8f790d7e0cac43d873710823d8c12687931d3e2c22126c87b0e6e21042cc8c37104a1b9400c82ab049a08427b1c35f0d6e20a45a58b071ec6246c8d8d1b12029476e3c98c36a39f1ce4674515587b227c433d867d0cc64554577928722ba473c577939f21ce4ca28e7c32b239e1934438885710b60ad42058173273e21c47f49328a39f4e7c9948aeb15fa0cac61b876f16f227848ddd107118d45a61ce8840a2ab42cc1ec50e79c8e1cdc82750b38cc63892827c5991c163c5602990709c8f26ac0e3839914721ce402b9074986f21ec39b8599186d36f658388931565113e182844e93e30f644f88e689a3b28e491c4bc990fa0e5c1878dfd0d1206946de49f1a4720cac4f88d24971b48e49828a3987320e9a4f8d3050333014439e8e4b0d12068c0cc8d1c9383005c00d801913811766437872b1791153e2a1859e889f1ce440e43d981ee113c8aa83d90a9e4e5435b8b490d7e2d3c195888114724b122a7c3d922aa03dc2ec8b4913be03dc57d831b1656168c5ab83d3118a20b446389db121a24a42a78b8d10921dbc4f84d758612082c54e4b8d865647da51cc9a9112d27c657d83d30636298c54d8a2506561824424938d011627c45c686471ce63d0c216829f052a235c6ba454fa2aa0f6444080f70a9e2caa2ecc3d922aa03dc57d85d910f228e26d6c9a711791766364831b1656168c5ab83d3118a262c4ed85d916a62d743c086d10b7e21322eccb2b1102153e2f08e4716390f668aa83d901ee2c34595854f0bb127b60de86ae8bb34c2c5a9454f8c9a21d42f0902916390f6607b8dad0d7e2d3c35b8b490d861b0457d8b57161a455459585a3089e17849818b1d0a9e2d4c1ec85d902a2034432490a71f9227844b389110b8e439c78a43d98d6e2d2418d828d0f120bc41ea92c113c2278c48889b907b22b4402889ed0aee1ab427c81c319cf128c03c49ed8fea1bbc3f845d996ae0f2418d8a63144a18242ec8647134227844ed89111236248c82789ed19cd413e47590b3112927b646c88fd1e6e50ca2ecc3c90636298c54d8a250c1245a444d88b3121a236c47c8b89124650cc79b8ce68a9f03dc6d686bf169e1adc5a486c30d822d5c57d8b0d07920c6c5318a9b144a1e4c2ec89ed1222153c323864922d1153e20e8d3f0a9e413a8b5c55f0aa61fc22ecc79301ee2bec227915513da244454d8a2514c6360455c811706360cac14683d90bb22b4426588971bf316646fc5169916622dc44688eb2167032419b833b06ea07e26d6c0f715f62d5c58683c922aa0c6c59585a3153628942278609118a20b445e89db121a24a44cd88931572212461d90a70a6a17042f0833706762c741af837503ce0a7c568889b116e014446d88eb04c642cc10d81f90f021b345a986fb0b3236b28b2c41b2629455607b8b588f0b1e140fa8bea984b0f74612504f8656413a513c319144d44d6346806890ab215470c51178e5a455288ac72d22c90ffe1ff9168a2271c1ca6051098e1e4c02667c5a52375328e43a8ca31ade46824efc87913be))) (q (q (ReplayFast.packedGroup 6 0x4faa42ac5b7066d1cfe399839124c116f656b8ac11e462c22210c36106d22af21dac36119c10d763d7885c81c305dc07041af856a1052055c421065d00d60558b23006a06bc2f98b111472408a0d7c0ab035e2c9459180351cd22ca48c08cc110e6455ca5691dd07e232147378b2715b619445d28b11055e3c8c56283972386386c23b84351af106be05580351cd24e140d78e1707d60e34103820f06ba1cac43e8fd1076a200482f814b0f4e275c25086e2876b083c1038117271a1e4c8ef8993076a02421aec0ab006a39a40d78d8d158a4e14596940516521f143878bb9164e34cc8ed89e0835f02ac5918035270a2cb4a02843f1cd22b6c0d787e90e560c642de934706ba2b141b1873f0e2a2c4451c8aad019e20ec1e38865082e0ef41df8a2b02862f9a41dcef510951cfe562822506c62c9c35f93470632292c54191491b42265c4cf866b0cd230ac4b788f7123e430c6e983550efa1dfc755842f05f208f22dec72b022e1e4c70592d70dca343c8ef8a2b244e10d40a494b4835f2c8c9c28b2d14962a0c5068b29035e2c9c35f87731ad634cc4f089e313b626644d38e451a0a4af4162866b0cd2230c4a48319118a460c50b8c548397435c1de40ab81562e3401a40ab815600d40e591dd0e7d12e642a8c84839712e42de80ab006a39a443994ad07e232147758ba5055e177ca2685e1072e32f458a8477086a386c0e545bd806a455c25cc73f015700d4055838d097221f48fb44b9806a4e1473480ab1b1a385c103820f07d612e4400814b23d6177c50a8a5315162cfc6398b3d1592271c3b9870f130211e46d083250646225433a8fb72136230a25cc92b240e48e217ec5190c5502ae01a80ab1cd20bf41ae872b0b46177c56f8b3d15924a3c18c8f8506c6246486580e921b22ac21aec0350e564e145e490d909710bf63958117271a1e4c96b86e51c16343c5159227093e465484185df12ea271c21a85bc815700d49c282fd0bbe2b7c50a8a5315162cfc59e8b430ee61afc2d183191f1a36844639105086210bc33989e10c8e192405542fd806a39a40d7c92b232a2e9ca5c418392560b2a078c1431f9100d601a947d006a2c045918a4b150628340c18e6910762cb40788b2523021adc2ec82fd158a1c242e888a306d252bc3ec87db084637346548b7328822e6c4f381af07c224ea17ec423164a1adc5918a4b1506283411b83910e720bf42f990c319522c444f0866b0cd2273c48d88650fb6230c467835d118e0c941919239112a0144249826303ce1b5a1aec423105616a48c1835d202a0dac07742fd813e1e2c3c6842310ca312c6e68ca90fb651045b9808913ce2e6c48488a7035e0f8417e40f1806a39a40c1883b1602108c95e872b022e4e343c985d9033242dc37291df0292264c4eb83b501e20cfc5d0499389422db4a5f483ba66e107c41d841f266e2f5201ac03513252dbe19288948e7f177c72f40359cd2060c5b780350bb30a140cc921f0fba00640a483c32242417201ac18316de39a401a81991bcd00d601a8e6903062dbc0cc93370bb2521c28d873f19623bc4109931d24421efc8ae40359cd2060c5b78199006a379e0a58de701e248e26f3c14b0876005c99f83bf183e4ac21dac14b013203c45d083412106318c1da4ba18296031471a8d4c81e3035c07880c4806b39a40c18b6f033200d4a4341998fbe0a0c90f40358a36060c5b78e690e7e0264658803518c641742a28a310332132239fc01b08761cfc03a94be96df1764734818316de0a146f68d8b03ca2e8411982dd05be320a5d0ce6924d60fcc1fa8c1f1bce2e826f6ce69030617645b78bd5050a07fc10190cf13924f6c29e8be31bcf388c8d94bd5850a00741fb906923460f0c0a18b81022a42948674b6f9cd2060c41d8bd516de0d0c1a4839303260f0c1df827d050610ec6f380990122452c3f280d9175f2ebc03c4b6fa0ba0fcc2898de72552052c5b7862d020a4c425eace6917aa084c86b82b3056242941de4bd59cd20e441048de72552052c5b78a0b076a0414344931118c6144c82e4b6f8f7a4f6c5ea43b5829646cc524862d076a144c5b74de78a36379c3de93db0a8e42346588e370d11379e28d94691bce50649c98d2290770fdc8ac8ded10760d0a6f6cded04260acc85291ac9bdb08245d28c8b0f4237b2913c7a71b09345603a80730f71222610392008bb339a40c18d150bb21cac85b88890042081c5f38075263a0fd40a189c9077e09fc21d80990a3e4aaa444d0b71112417a85bc073041e2f9a82fd05d00f2050c4004eb5a0ba417c1a2820f03262002444c7a70dc6128c98245d99cd2060c2ec923911120e4c98093049a2b39a40c185d91a2a1cac08b938d0f264b5c3728207041e3ad4a5f905d00f22db421d8c63012203646a64eb58946144c250854520f2530c4e34d15830639a45dcc92b297e2e9e20b92bc93130e4c485492b8f3a144ca0c931128d24e4c284862d02964f4a485d05d20be0d1410780db00f120fe3ce89c88bb324ac1fb841f0bb2213c3288653174a262408a905f0296420c41f8c4304ea4e8437345d987ee322c61987af0f62050c4e48c431fae09fc5dc843a883f1e6c4c483178dd600543724183883e2b6c580890b0306501459689a107ba278448888a3268e1f14594872b1a29060e20f890b160239a42ec84230306) (ReplayFast.packedGroup 6 0x39ac32792c10616207415481af07851b6e01a822f0db6105c0a4887b0e7233a482090b904fa29861e183c70fca4f0c5068a8314962c0456d8b6d15591f965968ae9144e2aea36dc14910f61ce4674904105af29240dcc0fb034e06e47ef425b806a08bc43d872b04b619ec33e82d70db6457466387e504420b4c16c8c79103a1ea44e447e58fca050c0c987b51afe01e42cb8c3118f11f961df83c520ba0b3c63c473f85a6208a36dc2d7006a096c33e867b045e1cac43d8efd1a1e199c36d822105a6208c63c881d0d321ed40a1862b2656147c0108e908db7410436d814317ce0e7c5b846db9fbe0f14327827f0c564cac7484667a3be17844e042d7806a096c33e867b045e1cac820887b19d2015439f871b060a31e43f28143224208bc01a904104b619f433d887b0e5633a402a873f0e361b6c182866305ae088490d844f04ca1dbc33342d7845e00d4820825b0cc621ec3958ce900aa1cfc33e867b0e361b6c1828c790fca050c530876f078a0b5c132866786be199c18c8aa51727179456d46679726199c56d91f11559199e6f085a3084617943334b93961e108c9874a6190f62e5c22746db8f264b5a12dc22f0e5600d443d825b0db6026c2c8843b14c22e4c50d864f25821ed46fd8cb18546526a530c5910e5621ec6748a1b0c9e4b043da830b1bf5286e3588f990c4d1b6e01a822f04b61b6c8208a61172633ec8ae8a1b0c96193c9608d31219d286e43d8bb7143632c4103820f213d43665db827f04ea427e8458092943741741fa8597143533ee5c98cc78e5621ec8b44b9380ae1cac820887b1dfa33ec0a192191b621ed45f381230dc60e7c515932b077a188c110843b05a61a9c4114a61806a1cac43d8ce900aa1cfc38d830518f21f943278df28fcb0c1439587b500f2113c105906704c11c6e87590f323be26f484f8a748db721ec9c687931726331c25285970d55096e3958035029233ea117c035106608bc1ec92ef21ce096c44b91dd0d3b2bd457c809f15f9096e01a883307b24bbc873838d10fe03dc33e867b0cc6456402a8d550e7e096c9e194b287fb105c436425b84b60ff434e82d3256a11dc0e28fc88d3b11c423781c505aa0b3c7e4876687fb10f43f28a6108dd096e8db83fd0a261e748af422f806a08bc33d867d0e3621fc12d869d0c96193432792c122ae27bc00b91df13a2456486c90cf0b461b6a8abc2ff1265096e01a822f0cf619f438d887f190a455c4f7843326e24bf412d87438bca3aaa12dc87f13560e640e390750e86096c23a5157806a1c6c117867d0cc645648ab515da3be27042f789bca2b326ac1cc81c720ea1ccc02b5157995a4dea8a9c399038e41d2892c87f07324f42890c3c718d5438613e8fc90ed5420e91e8b109e0b21c4055475f8bc22b0a38dd155045d12b643892a510b508be01a832f045e21fc256875f250a4dc482b8f050c5e192c8ca884713c226649ae8417238629a438d927e9e0b00d4197875f045e30049e192fc8ebf12b401a822f10fe3c1432592c121b2015ca13875f08ca420a86cc3970e660c2410589ab00aa099a841d19510fe470c80283bd054628ac9fe883d0dc93ad673786e30a7a01e26c5c399238d1d7e1c68d551d691b6e82b8a690db62b6455285ef15b51b6e18c86db0ebe2ca45a6941116351d7e18c8d39076d12b61178035065e362c256862702921d7a256c64b232a12b421a843313de105c6a48f46895b4b046338d9f09593bae18c90e09d572adc04f8ab29b1700d4117887f125627440788519225103c68468bb727a603c431249d19256193c9608fc904fa42949d6861f296908be01a832f1dd608bc9b889d114a33bec9ae49d18ebe192c960827d1026088421d90a51d563fac5284813a972414c60f861f0ed51d7e5db8623287246cc25680190ebe41641588d8a845f3bac01a832f13a208bc00f814b14922edc316843b0c96026c28f422f806a0cbc77589d1045e188c99590831026008410393b117c9204e27d94bd26ba415c8b894930d7e1dcc3ab89a5134e26644f18812a10700d41978eeb13a208bc07f908328ed08be317822ea19f083c2d0422fa97a4d748b89493045e34ca841c6270c464cf484581430a2a39bc39992eb276220f402b81c91b62049a4e8c03513a210ec95a879f25f127464958035149252e4a5f902313a236940a18fc9073e3d624e8c0231a8a2742811c51b211a4b0460f93ac9df745c42118efa895b4aa428d908d0c9612b45288a3122a6132277dc09f160d3bd608184469dd700d419780990292189c316862f0c964b04829932b032e4bac73793711d564a1411788469d57429413e8c1f078539be37482b30dc539ae0a493969cd30c641b0883a9cbf39140a48a491b4a0242722c097013239aa680cfdd25824e5a197c8710c9a340419791930a861aaa71ad3fb15e9388e8928ae09bdb287452d8a931205379e50c8a57151e240a6bcc5490f7133861b28d18998308d413244b990e612e201ac82f006932f65798b051ac22b22658c11518e7050c635cefb07851d2e28d94a70fbe1d2a612c82510360b541884bd5a666228a5e4cb4b163e125c9344bb98eee2b8a10bc21704c52e9e6358cf09743211c4d093a50eee2b825c6c5f30bee2aaa5b6c3191849275e4328f8d274a4c224c9c4f709ea14fc2cf4981a41e2be249dc3571cee)) (q (ReplayFast.packedGroup 6 0x1b6c5d39280876f1f3c1db47f7964e44345a243b9877218aa1fac307255e165c1fa45a1860e21ec6df882307eb465449986a10d4e43641de41cb860e00d443d872b039631e416d93f4808b08bc01a904101ba0e9402287bf07ea382c02b8bc90992096c5308fdf0b2215b43ee85a10e021fdc00a93bb232a52341de82690b7b49642de850b134a1d6492c87770db72c9457085a306323c2a2d0c22f006a410402280dd07ea21ec70580570992096c5308fdf0fba49642b683a517921efc07d8dfb0ede1684a4685bd134a447a2ded259133216f46598a310a1516f65928b17285a2b2a285c50b15b1168660f862287eb00d443d872b1c16343c3f3867b0ada03ec63c8dfb232a0c166dd87b481f70c3485d4045845e00d482080dd0396382c02b8305008a132412d8a4901f6365c7ef84c71ff2286c1fa93f48a172c6458b8f2315850fd603b864b07e9131e2c8887b269a0054960908b0d62131c0e28bf900f11326826867d22a5011602282ca860b00d40e5904110f626ac12d8a49060a03ec6cb8fdf0b22208c40d830d25821eec1fad08b0a161b6a182c25b1cbe3f7c2c882591035096e33d867d1fbd072e01a887b0e56382c0e58597232a096c5b88e7484b7165c8ca87a90f6a204496081c5028638840be41cb9046206c18687b5258206660e286b481bb08bc0e580dd033212a42f0947c822b0efc1de81430296435c08a41cb81ba0c1411780352082096c1d281cb0f7e1f7c5e484a9181a2194a3e8bd52219072e0e5925707e910861418c8287eb072c33180dd045e462c180c28306021d9a18ecff9172d0c069bf8ddc83970374182822f006a410412d83a510f6072c3808301082e0b645e4831d10121d9c2548c0d146216842de89390f1a1ddc3c58421043e312c50e8a5b1e5a2b8a18ec41723d21dbc12c84a907ea3032180c1cb0e02037404d84c9060a08bc01a904104b60e945248301102e165c96d831d179212a46068a3113c216f45eb862f17412f5e04d90d905c608c40108cfe9463273c4cc928124fd0c0643d86ab258209d41808821183e0ef20e5c0dd060a015c11780352082096c1d2887b1792072c20b82d3103a1dbc12c84a90b4349646638cb307eb125c94185bd13c22de48a18864839700d40e58597012e410443d8a4901fe0fd432786a701be048c8b443f5a1b2189c0a180790602207417181af1b5608c218ece491462024a0e5c87b10460c049a041b9828606ba06ec30504b608bc01a904110f60c7406e81b907ea1ffc5eb843b14921aac325864f20ba072c2d04bd78fee00543ff809914c213243f381970bb2011451886ad20ba024463392c087eb00d4117825b060a06e418e83f50b2e16445eb843b002e43ac00d8019297e51d25ebd05d029239ac1e1864f2582435c13e8d3102290fd6820887b07ea10ec5248cb10d562084325864f2582199e15985a087eb21ec4eb814919620efc7ee83c510420fd49608bd728f506e601a822f063a037443d81b90cce1ffc21d89d7832e1aca333c1b9006a08bc18e843b032e199c1d2830504b608bc01a9041063a03745e481b90876105c38088091cd618bc96091450952303424b928313c2275a663cb25160e286452b8a8f15c2168c7514667806a21ec35941b9806a08bc820825b060a0c7406e8701074a06e43df8a611792331c3ee84a9181a4a044c58bf10bc245220dcc035045e410412d8305037232c43334bd5a926108ca5d4667806a2f542c8866697ab00d418e887b104209647fc81af14360ef2227cf2f21d6006c2274a1b9bae2f5c01080190db7131ca644259a0b637720dcc22f006a410418e8a4901ba05240dc8035029206f412c864b20a512a65ea8afe863b19ec33e866681bb0c1412d822f006a410443d86db01ba10ec04c814914361f9c72285d90952452c048831d258241746334a1ba3ce165c82e83c322460aa484f40dd806a08bc43d86db1dfa0c1412d9041149232c48338a6122ba16446fd87dd14363fe496080dd1afd419e6df881d20ba52fc3dd8ff90566045236dc305045e00d443d86db22d140fe58f85fb15753f7e4de85fb13811b6e1828057045e00d4820825b10f61b6c20b843b013205240de81a10c4e048c325864f2582037c6988c671bba0ab46f0cd4910391b6e36d8cb199620c4236dca490db61efc5308cc70b2237ec35592c1183e2e0a663c8a321d5298604c8e5f0fcd1b6e8f38dbf103a164467d814902863cbc875801b003215fc53a8ddd0e12113e81f89c2860b08bc01a887b0e7230c41178035208221ec39c8ce90db619ec33e915d060a015412d8cc7082e088490d82d9089e36fc13082b300f2050c5304cc7a08221ec1828739198e113c6df8de11fbe0f141418ff88db700d4117887b0e7233a402a90410db6025c182906707220994133921b045a082452480932582422a833c22f0db60c1404b803510f61ce4674805504b6410483382212436113c6df82610566427e96091b30f75419e11786db006a21ec39c8ce900aa41041828739198e113c6df8cfb1bc3050c03c81af24e533ee8298626998f025c04d82db20ce0f141de826102860e7a36dc035045e21ec39c86db18630e4442046db806a08bc43d873919d2410436d843b0e36164450d864f25820c2c6fd82a9172f06bc1de46db845e00d404c86db0fce052439c904110f6) (ReplayFast.packedGroup 6 0x1e49129255255206e44f740fb815600d425c80e101f6045433d89ef0506322407f83c51b62362c12c41179d562aea08ac035008a02ac43f9189059503f6029822f16aa49a424889b281c300d4055887f008a36cc39889ab00a6060c06e867b0cfa41c42c986a1232a11cc1de82cf05464cd206ec87f0e6236cc8c4919519f60e7c1de8143093e28ac03c90051eb102ae01a8045015621ec39b85991082038406e90511dfa19ec86040e1822a19f44eb40dd81ba00d402280ab0e6e21ec42090410b3203844f9867b0cfa41c407e87371c36095c38d8823104a0b6c18e40e18e6e21ec662867b0cfa09343d487b52582050c7f48173077d037601a804501561cdc43d859901c203744f9867d022b088439f843a81bb1cdc662867d01b9038601a804501561cdc43d88412082166407d80dd13e619ec83880e101fb45a408f8fe90c961872070c7371c36095c38d87df1045037608b8793049902ae05580dd08ca00d478280e101fa045482e87bd00e6319c33341158c96144ca3d822108760b643b640e1925603f43cf92c113920a0c3b0947b0875037606e80ab006a038408a83f720ba0fcc8e982d714a10c0610c93f685af192c8e9851320f23bec078866321164aa4994886481c303740558035008a1cc418080e1062a0cbc2c984a309f20b5c029432fa0ba2e0c3dc43158dca1b8c103820f0946417a16bd0570e6200d44c480750c96128c75a945884b71afc3ac40e1925652fa06ec0ab006a011439e839110824b1443880e101ba09669b2822f8e864bf20e5c193068903f695a90a508764b0433e91b281c302ac01a804501c203f49628a5081fb00d496280e1297e01dc32591b30cc603c677d886681c31cf41c8884110e22c3c211935d0e7a0e444208871165a52fc07d864b287203f49b140ab8156105c9ae80350156038420b8f0527664bf42d18bcf01e2072c4328f09152a2de418c89e11236231c35b822e83971dbc95a40f18cc6105c21d90390c5e21947848a950b962532070c0ab082e4d7401a80ab082e038495a879f1f924b040a192ad0c4d038601a80ab087619f485f90a5258239aa06ec05107363cfc21d809b01f902ae06e8035008a02ac07092fd01e21d0c0d7c219161d03c601a804501560384078828301ba36e497e81cb1d563bec5138e22815703c404b809b01ba011401a80ab01fa474c77d8bcf0cc606bc9ae422f960e286452b8a8f23622b820d7c283077a0a0c0d7864b102506be524908d012608bc7208e4881fb1cf40288ce9073641c43549074815700d4438832f0156202a078c035008a03c407080dd01fa19740d789ef0cf6163452481b9255209641df83bd1f3209e496086ac84b30f1c82b81cb1df621920e5cb0f08461f920dcc58d097a440c9a141af81c2072a07ec035008a03c407080dd01f627bc33d8519149203f49548d9f1b4a06e483040fd806a19ec84690230c9652e2078c0dd008a00d407880fd0466474c77d935d01f627bc33d8a49035e367c142822f03c906be2c6867b255212f46a48df681fb00d439e805119d20e6c887831527064fb411a40f190e20cbc0558e1b0cf619f453a8019002e15fc7978709089d0386438864d10b60fec8c985931f95037601a80450e620c0406e80e100a645a4078809b20e21a9434f8bb7076d03c607080dd006a0c04022873101e208cc12d871b0cf6292412c40f181ba00d418080f081c3037401a80450e6206bc04b80fd05ae052c06280e118d50b5e04b809b05ae024c116820125990b5e24f8e6f2582455484541af808a00d406e83010e6203c412d871b0cf6292416b83b9040234540d786e91b56128ca1280788773357416b41af9a2a06ba16bcb77093e025212dc301039719f40a482d681e303ec38d867b01e103ee33e8e5e81bb00d418080450e62037407d81cb0136096c1db801f029631ac7ee83c5082a01d4960851f07710ede1db827f077a0f141178143035e1b9212dc09b0506108416f825b19120eda12dc25b1b3d0ede748849f0125096e11792cc83971cc418080fb0466072c33d8a4904b60962180c64d0959096e7b1892b039652e433d85192872408c60f8a4927a503c628c80f10c9e4384960425984b60c041cf849f09461b8412c8094873f2dc4374430196e21b9212dc25b0dd21b8c68a839e84b7127c2518095045e1b9412cd4250f7108be515937f073d072e00d8019002e43ac6a2802281f7052468040dd8e6200d40288ce9073621c406e809720ea1a8c52480ff2531037618a8235040236ac7798266808b011444b9372808b00d411780dd008a385c1f5838d068a03ec0e581930786382c86b41cb9356449439c805681f721ec1c680fb086a0fac70b9159040e083c0c992c1100218ac995938c81f70fac5bf8471038e064a022c0dd045e00d482083a510f6011421a843301f6382c02b8bc909923f7c12d83010fba096426381ca8603142c1db83f481f700d443d872b22b24e2c33d81cb0ada03ec6fd87a90f6a4b040e281668397164433d8823061a115c96086b0808b08bc01a904101ba011404b8e470396382c81f83010f7e1f7c1fa850b996648ec58b43f5a4b2142c36d928113162fc464f9148860308bc06e8045039600d470580971c8e410481f830710f61684380830107ea1dbca4687cf0fee16f410d826905c51fde28592590fee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5409380d718ba1a242728fb300a20e5402186a50376139462e8d0f048e0942272c1ff1a5e0062128c051072a010c09380d718ba271c128873d197d094614590ee848f1a24010882f0d0e0034131920b23e50376123804300a20e5409380d71a1e324c4bf86a5037612f400d8303097e094463480dd1061094602186a500a20e5409380d71a1e324c4bf81bb097a006c18184bf080225344398830848f01441ca8043024e035c6878c9312fe100462e82470c0201e2123c49d09ea13c439d85890a9e150442e4043872a014412387350e7a003427280f31a1e15d42008c93008612fc6278343021a0824128807908da12745b1852109e12d9e2a4865a8aeb2d9c2ba8b6389ca03d407982470e7a0034687814f072a0144662830305ba097401b81ff00f2010c24e851116c533167d6843d09820fac1e1827d050a01e4021849d1c1d15d65b382470e7a139439a80f501e61cec1ca80510f66344c0218cc503fe4b6c969840f1a5e3eb4971865d0aea19fc8094d139a1e1394123873d001a1cd40288021097e1484278849d236e01e41048037248e08d2687c39501b6331e0e08df08a434b6c24785370ac214825b3c4e501ea03cc1ca805116ce331425f84f124120e546638df1038232ca663c39501b604346634cc5808607fc6978fad098213c42c4936e96cf139407a80f3072a0144662810d03822d9c7d68cb3093a010c0ff8d2e96cf026c5b38021093a08d4680c03700f12d9e5b38042998b1394123873525a61cf407a873b072a01446f880db198e12749ec81ff1a5e3eb497190130cfe331267fc73d16b11396123873d072a01442728db520e91396123873d0e6a1cec1ca8051034206ec6f880db198e01dc67f84e51a022d646b78d1325c534060d186ad16b133fe0d08cc70e7a33fc9ec849d09e2164c5ac4cff8342331c0d1873d0e6a00846628b5899f716942d18b20998b164c2788cc30d59324e0ff8401247d091e1ca8051048e026407a828b192600848784c93872a091c0dd8df101b603d4028828b013241c40d0826304120d0403c8c930b2615042a1885d19e9091e123839500a2035c06d810d19d24f6466284f5097e03fa674c02103fe1734613801901fe13048774cc5a7b212748db807906123312663d1b7184201e2662ccc1196b026c04b830304ca31a42364cb3a36e47fc03c4247872a01441a2824704ca118c6f84247872a37c41ca8347048e07fc1a28cb500a2071c0dd8467024e014411a809b05be36fc4c985db0996327e00f80fe9723159c2b986b2816b02d40b08b9099130c4416782d3077931ce200887310b1319e438885910ae2fe632a8fe280e30f741798071088908e61ee842313423bb411c89e697af2bc486d8adc97933f24375820f040e457c29d80789743198c9508bc91742352a5e4c6791dae19e43318d0517f52e9e2fa89ee9743198c6829482972f0e3c9434b8386da51421b5c36b157129763cc8a5d10392dde15782b508e52dc609c943296bf06040a98ed0951b0ef44d3826904b5270e00d80170032270a53acac1070e2aa2465c7872091166e396859a81a7232c0694a618f52207a528c13903a60ec21eac3d520a929263e490c694632a740ef8234944f0d9c56d4a1b86ce2b92501c1390761204e15282888eeb08341c7834285e30bc43ba87ee8e4b1c8c3928ac2815302a45a98813168d02a60548d5115a1113e1fa8b53168e1c7458d43f5889e0fd458e49f3963a125c5a4444f8e2e113a4f7c70b167d275e5f389d1841601e24e4c79b249e1f4a4d9c46f08ea46548db82b502e6104a4a6c473023611ba495d187106d225e0288260907b014483848138e3e2b3a405c3a108d91fde60f91748fcb31c45a547439b922d7c573473f8e6a469238dc36706e62a9236dc11909e11aa6105825e8d4b0e546d446a3854611b2333cdaf077d1186230846720e918761078e9c8b97143c38887130f263f5456145bd8e161c4458d45a186160824133457f80aa098228fc3d915d1143e3828711162d1326619807910ba0ac437244c7871e45ca25cc471287a11d2256d195077d113e3918b1687eb1c645a443d995fa4c5458743b9969e2d243bb8b56876f1c7438f8ac2873f0f74734432f9ace28f218ece4d15f109361268ae0823b1ae408e43158a82167a16bc11f00a5095e24b9082849b03dc6de422f84fa1e643b341b984f20f0a08acc6b1a9903f64398c8481f7026c04c91030c4503de18c8ae081c3128c8c940dd8e7a0e6c83740ab90f6473a022c82f002b00d44198045002a0f6407b92ef21ce19ec43f838d23ba4b9c98088970d39005601a8045015600541d38a390e6e16641c6904f0cf63f9422980dc802b00d4055887f008a36cc00a8e1707d60e347e891d9260211dc1a290d7015b071c0c983c2802b00d4055887f1c0e01146d983a5002a10d421980ad13de19ec2c686ab0d66114c96081c710821c0407e876f214a4a12056c433086a105c43f9301015a19eca528019002e280a056c433086a105c229903d0b1a274400d8019002e490a00ac035015621fc0228db30972038407d87b3015a19ec33e89ef022a060c00a883d20164654325854b0d6a143c546418390fe36cc4d58f14822b164c350919522ae31cc03c40ad815600d443f80450972038407d87b30cba29248c4919519f60ef40a48143015a) (q (ReplayFast.packedGroup 6 0x1e47f18c1323260a9c15882ad12fe441c412881d1bf61efc802864d0b3233ec420835f05a215fc4368d410d6e20b44b7891f132e4e04889942a9a833e44598457f815615fa168c2d1046a1f9c0108d40a00b00d432d4da98f4a1cac4378da885a30b7c168881c9fdb334c56c49578aae09c44808957011219c42924fe7a2da01d40ba91289fbf071c44084769fab1cb491347bb8a920acc6ee87b50f753efe566877715953a5e2a48c1f1d2d188631083129f5b3eb46b74fb3838e3fcc8e84fad880644da7d2c6551ee93d360e388770716100423b83ff061a31dc6b78f8697931e6c7a689c917913e1e2008d7b90f2217a5b3c85b16ce2162204c4091af53c5643984011cc23c546ed4f73960a34fc5794f3b8dc6128403c4ed18e623cec76884091e5d3d964388c671ec610246194c938622207a5e4cc9310b900466a8879b205e2ffc008817b17913d8e42c885b0f6235ba7acc0d901213cee3d889209e5f0e4c8e04e758f2639d2791c47108ee0b4c189439187220d1278ac38d25d13c2e5e886c58a8a1b12782c2690ed13c0e648856d0ecd3bee0b68da49de71f743ef80169da31cc41234e5990e2215a3e3c7030f8e3efc3f6409581320252726cadd10d32b5c4e18ada8e7b0c847f38e4c88771d9c2b6876a8737069400b431596362c7c04f8b16839b20bc91c80450cb23964429886f10d20734982419d87860ef40ce843a839b0e6c39e8051062a026404d843b20ea07341df4315862a41c275dc7c51e6935ee6bd88589cb34b7470d8ccc90d301144348b2f105e3962434c0450cb221cc70c854907e2470c20b83970cb605d423b830f10d22cfc3e28f3b10d921a62fb80450cb221cc70c854907e2470c20b83970cb605d423b830f1d762adc3e2866510d13aee022865910e6386c96e4e9d8cca218a74bc3bf200a05bc03c4ce1863233825dbd08d176e0242333cdb10ccd3a0614283c29cd71f6c215886485cf22041734e698d823a5a012c6810049230646093cc9cbf143400b4e478566084a722d1ef1f4a2ae2703ce071661390659d866516612e765ce8a189c4710d41de42d9a2b60b64710c435002d383e03c865b06124e9a703c717166938068ca843508e5238e7a1934516e512161128d68852b21e4609847083b7249c4bb89e1075a0eac309884d03b6121429482951ce1061e35b908119f625fc18c88c7105a249c60a891f10da3b347438db912764ddc6e783c9075a3294775818703ea2abc53588e3156a3a0435d86371165238e18c8c1507923bac346874911c537de15183129b934f745674dbf8e262b024bac05112e936f62d2910481e712fc0794bc594f22f146894db9807600f486542cd90c60b344334c45872a31126dac8fb112204d4a194daf87f230cc32b83fb10b526ee1c689ba9b571e6c6d4c8570dc615144874d9796362adc70d8ace91c724a498a81330756329476788a70522240447181b5088d362e42d86571bb5359e5818f73158d33e64178cfa812b026c21d409380e633e2048c0950126024400b49939c96264a6b1c93d1ac535461fb885910b62ffc61987b102de4c7410388009a9b1dfc1f188489a63191c3be8846925f0ce419a8161054224ba689c3711e052e8e64687d90ab61bf2362c79b1ec903a64e58b89044a0dc44e9899b0e261be4414835906aa063436086fd19de23d42f680e901d63fd44468f870d89011e02383f8951318642948846937b0de477649758b321cec27b4575861e1cec6c74047974615d2020c31b1d75006e21183610632099200bc0230032006c00b80411f5a011c8ef85df0bca25d44de8d130252071c5444d138046011c8ef85e5137a0e64544d0eb008a2a244e1c66d1951270639b8fec808f20bc011c019002e006c0238023138242a4a5b49c1a65a4df2023d37d0032006c00b80470082344c2fa85e30bf225d48ef89c1296e1cb469786630956103c03a89c310c534be2cc84f093871efc3e78e3b1385344e9be8d130bf22702689d37d0032006c00b8047008213dc2cc93888ff301cc13e87f89a1f21dc7004cff8f3e4512674c4af0bb933160bd865e998314fc2a286b081e701441c780f501e633a40234cbf88021e948254c938a8a4c7432d4c5d905e26ac0e3904d22a6026497541c9a0e2026472586ab0d6605d40e44c2f89fe1f443ab4b8d90fe36ca5b1cc2f106d122e60f817b0dd61514245935b00f12c560d18128865f2c8c5968633164102fe51e80bf065d1f8e2d187e294630f0c1de819d0441271e20b83bd12ff10a49f5494d96622ce43bb8b32922f108c58147838c722c3a363c847109614a40ab91848d13464c1df460195f2276457a45898f0642d22bac85b0f4635ba2a7c4b109662dd223dc47b0975148687d8b390c622d0a272cb8d162a17ec55844618cfe47321fcc85910ae0fe46b7428b8d8e25ba132c3dd122d098e6ba8ce6848f01e46198d8481bb0e540288a3104c9010e0218051072a049c06b82470d4a06ec23084e50a42317467f80430d4a01441ca812701ae317468780dd048e11840dd84e50a4241c4131828b041201e42ca8cf48a43177425f94b688c3091c02191cd0136010c35281bb072a0144290873d1c36118423591a319811486021805118ba2d62123c0dd0086014462e82471c961cd439d873d229d094604f8b34848f010c35281bb00a2) (ReplayFast.packedGroup 6 0x1e744c480190f2620bc0b88917179e0b663368423160105c662c94a281b30bf4962879d131241743cf8fc90f260e3470b81711aaa0d143708a0b01b21f8443f809107860efc3b082d9105e123c25e9304973f4f249d94b15871a25fc7578b150c722cd47568af0962b211c43289e112361f144c0483f98b21a3a17ec79f1f921e743c982fd173e05c4962882f107e46dc9038a0b10fe48e2505c477162a11c241fc1050d1f20bc2cec24b29450bf6417879307260e34a5181058f8a4e4201ac70f158d006600c803502090b2e20b8470820b0b2c3cd8793003204143cf879d0ede0bf400693950b3a1a3c42389e1123623042639207101717d465e468f91822fd4263920724a22daa2cec76f139a30ac42389cb1712500c460868f098e481c65e42fd8f36006417e42cb8f361e4c00c81051f921e741658d4b10662304970870b1066220c3b7880b18b2105c2ce83952895202e3e2870b19d6362443186931ee516763b781c1136611c417283c7200d0b2e3c98019020a0b2c5a9882f24ba500a165c105008a4dd200cc019008a1e4c94d8045020a4dd400c80450f3604147e4879f0f3a4b043b7859d05964b7a2cec7c50e16278c4dc87ed10c64c0c2bb866321250b2ea2f876f0f8a34fc86d85e316022b6c903936a80331e7c9608fc928ae19e400c86270a3605060a0809083cb17347ac8344803301143cf92c1020a3f243ce879b0f261dbca2b8679287245443b0862700321f840b681690d5e22142ce883f03ca081c85082ca83cb079499182dd238a202a41fc201281916763578885240e1ab42bb859d05960e546f842cba56e394ca27910705962afc3e291a885973b8c9f38abc822b3e445524105808a04540828fc902861e7c960862b0cc6282a082c1150cc61e740828867082e0b2c9174105822a198c4338fc90286105c62b8105107e1dbc42489e118a63c043c98367174e20da505c76112c60f1241fc79b05fb2d0c2fa8b56822b3f240a181151d0205ec31341159f92050c60b879f0f362edc81e8091183e05e408a41059f92050c3cf883f0ec218b47e481430f3a41746358c63002e30d408282fd25d20e34418483f907e282a082c1050f3a0254a5f503d976e1464316816f029601e428480909def071c356486b8802312442c817910d630cc1598b810a92332432d45b9904e211c2dc86d09b2f1524238846f02ea0abc03c4c5d893e024258ac2d323b1092e1258b1b0bc23bda520c82f0732071c8a98b1518b9092e81e903f073210fc266810114be290418c824b1b2e4c04420882f06c62d1c3808b290d6e07cc2d5882d12de1bb460a917f2099092e81f887f105e092a826c709044a23c448c8997047a411c1118ba305f13c5678a91a69fa30fac64a8fd123b211da520d03f105e290439889ab0495290681f8399105e2ca43368ae50086499478a8b551c4a4a9c1f583ff0c12413486b8a4107d60f0c711814ea09f077c118504d9f7a504a824d2d51c2940fe8b8882f1652183c81ec04516691bb618c81f30dd931f663e83349bd73bb41ee8dea8817108c56b434182ee0ac41a0840a9b5f21c46d75039957a34e457142dd85ba08ca81ac68d1a4a17cc576502395ae3c2445150058c722b1a11cc37504713fb688391271a4a43f441d445fa42e117c66291ec9f674a545874f919dc62a9a797caaf15562fa45594da995ca3fb45704c89966a1994932486fa86a2ad239cc6651b410e7627f918e85a319b45634187830e1cdc168882f28dd0b461ce82d1030e1cdc39c805710de20bc0e3839922a641347d681a31f6531ce32a8c129863106439e439da8fe061a168c2d1030e1cdc4178ca326090e4692c896e85a320bc1c881870e6e0b421c8cda9030e1ce40228cfb00821cdc2f0839080832c945778adb160201045624391962e2b645768ac300822bfa168d04126090a2604c80970fcd0936581841d15e107365668ac324fa2b120c3c187039a31dc437828910b605cc20291a1206a1e546d4910724b225fc4178015073a33ec416891f18e63fa48884187839a31dc437828910b605cc20290350f2a20bc4bf8015030e3fa4639418790de473c0e6879510de0a2481a91a1220e36a442d9259105e005467d882d182a31dc202897f02e60f1c1268c732786453456d8b010cc6061a062c0c501210a260e687ad1b521e54664882f05a236a40e687950f5a33245d2882f051231dc0b78c1f0f5621bc728839118624c121cecadb158a2c94a238b268723414c644845110810a260e68c7702f21eb46d487951992307c3d5882f200a0a240498f2f07224c14010805309563fda144c86f200a208c0e687ad174a20bc6d487951992394463b817502de307c3d582d1073a3e44618809b0ae20f0c1448021095613ba1cec39d0fce0b8416d8473138e31ca168c86f05a24c12802c1cd0f5a20bc6d4879519924014982439d873a11dc811439d905e39441ce839920470254829897f18e50e76417839d291a11cc20b930ca00b07343d68ba51b521e546648c7702de307c2c78f91905e394461883bf18d6105c00b843518e720bc728886d0f9e2c2459e90af166530c691c8a391c6115fe214930c85a3386c91c41cd90de215c42c82d100ee4ebc32a8541039a31cc6188c24839b21bc0e6845d108107360bd8c25039a102a168c82f10de215c42c817b1b52))) (q (q (ReplayFast.packedGroup 6 0x396a2edc48317a9085e7f28b1714ca210c2ed873b042d176e4a2892a842f120c5da85fd1fb649644c88fed106e1c1452b8a8f042e0e3c5dc8ea30b6e006a10bcfe5162e29942fa90070b3217f47ed805109f2178c7e98df9097e12ac03b80751066008c2ed812721a2085a2edc5e30bb63f4a011c4bf0982014407981270252035c0de81ff184e008a7f6c48306da2ed27f3c5710fcd3f964218fe50bf20ee277ac4271de9364e3ed8d92806700cc4254fe5a042210c7f2804512993f962418bd50c1d120e4218483077229947f290071fce1cdc2f98b169fcf210c24183b914ca21f42fb884107323f6a7f2c84309060ee45328fe71c163f927f3c84309060ee47658a649fcb210c24183b914ca21f43b78fdb00a617ec58b87370b3230dc7f2881b1c961f9a1a8c35112dd120e24185f5200d3c76440830f1351120e24190489ba31dfc6d08f8d1f8633da60ed2592642264481f8b191fce3c745a249a98b3244e22acc63f1ba1120e0e38a6511021dbc2418701230e400c622906d0ace0b843f344839352198c0e38a651102210c7f6894d20a2120c4ed89cb195620dc1e3835f183a2512241c5a50c7240fc5328843127a218c43382cd1e32184c3df81890ab215d458c894509053fb633c8fec9353299444089a920a317e458b50498bfa3f6a61cc31918723baa72dc2f7089520160df8881100a165c700474d886a05241df448380b218fc5b181570c2e185424185590e9a141452d8e5aa07f1e2c3be8b44a07b1a143418016a06b20746fd87e6a04320bc7e950038e02400c8c34ee594ca408451c8b170bc23b92810cb4517aa3e32145c3230515401e8038b3a96332c645a2878d1bd92c663bf87771bcd25164a28fbf16320dc41dc50078eee2cf27f6c5e31fa53f9e3bb878d1526240a7e9cb270eee2c9258ccfe71fa64a1451c882f00ae29049824b1796321ddc58b494595a63f9c7e9928506e20ee451c89449fcf3f9c5698369161d3f9e7df8fe706d22c1a7f3cfbf0eee0da45844bb997722b827e9cfd31f7e0dbc7edcab50eee2aca7e9cad306de2aea646c30d00f1066e646819b00393236061819b029d1b6618591388b1322cc2c481f50db11fae64687d90fd53e461b38f738632411a78ac7d91809399e21189bc9c5319c421388669c37071c4408c44988f0f746554aef8ce6311a576ce1b15de2bb43988e291356399a714ce29008a3c545784ecb9c1628e402b8a4095df2bbc70dcaa70bca3b2a577c82f15de0114578866d1c522bc42d28e1b15db2bb42f08eca9c372bd435b839914722be495387030f8a2bf44398b6d1c36441c6118abe9ccf399c5794f718e6a4982733c82f1ccd32f60f68cbd09293d762af82c1117d3c563368ecb905e2bba664c30f0b321cec2ba88250f2a1e943d68c7719920b9c0e285731d9611cc17080169df7082c6b74e918fde1fc4391804c8363429c69888b303621aec4324903a0223f4c4814e8b8f9a364e21288649aab0de45b48c2d16f50c7e18f80c9067132f6413882b07b531760c58191263d315e86d8a7194e22932617c7c104b52f161b0904896db061c78a47c78d6e1f1a05ac029016901c61ba8070956f0c847ae4a498e262f123c2c6bf185d172e2e585bc82971c0c3c2413f8e062922048c13f012105160a2809081ab035404840d781ae024206fc14b012103060608090803f007c06f414f803e053a00ec01d029d03e600e80f881ff007407f4989955e32ac55d483f8f062c0a41cc1a90d591db65b5883709cb1c4c567445f9f3e219206cc58d098213ba00cc0190f361e4c06c80b1105e117c39984e5049626ac3e2862191462c0c79a8b0089cb51bc5c68b6d0f8a228c6cc445f9ca248d47288e8a82d305cc0b48e80822b092c55b40b181621e4c41f40b1931220e4272845f1072262420b80b101b23f243c9887f105e071408a879f0f3a1e4c8ca8d9f08e63a441899021059e4cac3b6445f9072262420b80b101b200643cf8fc90f3a1e6c3c9876f08be46543108d9328e5117e20b8c5d08be315c0e294730626026c7f38bf58cc6500a22fcc5d078e33140b98bf508ea0d7c22f85211fda2e7a22fc45f0d6a15943574bf594d20b94a279007173d20e63c9898914d2105c05880d90f3e3f243ce879b0ede092c0e0839917ea20e462e89b308e20b941e39007264d317643f8c579a4a40d457948398732465441c8f2297eb02c44c489ab25b9262620b80b101b21cc44c48bf5135620bc8624bf58e62105c05880d90f2620bc4c48115822a179498d49899f921e748ca8d9f077e3a4409f8c5c820b07147b840b18f36006406c87930ede04145348b6d01621f1445184cf952a2192058c0b11f3e245c3e2842315822bfc3c1907d044a458c4f084cf24e104163c9879b01b200643b7810509222db45fa80b19f3e102c3e289170846290c5028ac113121e0c83e870f085e0c64112836310c644148b189e10d861b046868967123622442e380b121952fd63c9879b01b231645b6ca2114be2a5c5aa824b15ca2adc8b88b6c820b1e4c3cd80d91f9204143988e910dd207845fa93b318ae288452f8a9704962b9455b8b6d96da2c2a62bc79301b23f2408287311d221ba40f08c5917eb105c77d89c6820b0414a2749898b4a2c0a3f0c70f158912f614182e285fb2cb45778ac51fb62c0206cc0d905fa) (ReplayFast.packedGroup 6 0x47a01ac1af006a2cd216bc1af0c7226440e4d17110c9047e08f905703922194156c2d9122d072608f8ec882e3164c25184f8823f02c439886e50dc6083c1038171094601e424f8095023e417404883be823f00bc08f4171808a3244988411f95da0114757897f099e0f347908981166a2e4c48c40418dca1b8c51584a3093e0102017c82f0e62047c022802f0fa61e6c51586e31e061daa017c045005e39447648171005e21cc70c83f101fa20bc3d88c3302ea3c8c1cc923882e300bc08f8aed02e23332017c73110e22e1401741718e6234944d58871005d047e7b28ed1199903c63e9879b0a561b8c64884a3093e026c61f8040815b3d645e04093837e3802038c38d1c2e0fac7e890d7015a2f02023c9ab0732071c23a8471242e0ab403c817b02ee1ad47d584ed00ad01063b3876b0ada1472017cb870082164c017804707f2319c4878aed179a3b8c4a64047808a2e1c417804722e22cd43078b28808f1f145ea882f008e3cd45964047970e20bc01780410b1a164c4208047204601c497e82fd0fc21b8c82e82f3192241646944071872620bc3368ca91b31011e4178f3516020c64613402f970e00bc12588411dfa1dbc020859306be20cc4178071008e474c73292fd1f662de418c80f10846356404f89e10ce600ec1a785cf151e46ba023cee5008e464c3db82a9138e4d72038cb870162117c8118daf1dc62bb2017c76f0082164c420835f170e01c48b4882f005e024c05880450f722c540b882a9056a223a049c76f0f661ef497e807305660aa415a8349138e024c1de8a31033a0f0c9678a2f012e03047f5814e81272bb47578fb3113a425a038cc1f00a601042c68b8722d220bc03884f50996024c73780b11ec635e2049c021183e024a038c071183e008424f80938126391c831834880e301c47b28cc280e3164c66180b1008a345432f40419a562e1c1258efd0392047c317804123a60b5c00c8e651f66027c211807115950b5e22f87b2823f047c42040419082010408fc6ab0d6a0b5c658404190823bf44178b8703920d7c60f8d6f0c9a195c6ed8f63055233ec82b89c70082067404d8097186e1a2c08f86b28083496457680411cb61cf411282d0839321045c38cc51c721aac359862f05ae13e427b8489186e20bc2b485710392092c6e5890f1985372e6e591d29dcb2bb477190229c732e1c8aa4dcb8eca2642662c841170e331427c8053023e45543594cc580ea21042a292110d563f2c08f8cb19c9630de4179070970f1cdc43d8599170e30dc03b8547184930de5c38dcb0e6e21ec420859919623fa4355811f037a070c72589c1002e122461b87b5095532c65c3873710f6372c2cc8187105e0114662865f00e6070c61286b319621e4c72791e719e72e443f34cb180e630942558ff919e6008471c809b1bfa02546584cf38cc61a2c04b8c6323ce1efc72d4b87970e21ec2cc87371082372c7fb811f0d6615bc33186b5105e01143458097034a067c8f387bf0fce396c679879720a5396e4bf886c9c9f026c04b868a9b97166443d87371a57014c41781c899e7166443d8c3719622092613ca0d16422a0c5258ac50c7208e222fc45f184e1cc44d58045105e2cbc727941c984f117c82b8c26806b011401a82f2984f01145eac8a31605117e5ea85a50496309c679845f0c7234cc4ed87fb105e2b6c35f83191189117e82b8731168626ac22f4cf3984e092c3988393258a4c046798b43135606ba679c6391a6626444f0887f133244245644c27a0ae1cc459e89ab2851307648b8c5897ab415c74e4bb98fc245225dac0d701892e4e6158caa96332cd43e18b32962f07cc560460193a6266c5be8600808f21c40234a7187a63baa532cef916f927ee3e18f7c93e310045058342932b01dc3d790e8907f20fc63f8ae6907f2a944178b9285e7415c4c89005107e0bcc31c8b3328aa265453c4991a6ba108ca498d2b13e125366a28ad68f9318fc45b45518f9215424a2c2e1273922761e689e113ce246c4538981088a0bcc6798aa28bd706fc00b45db8c7230ea241ca711a59085e2418bb51086085c1dc85db1fb63b943bb8a9314b63f9458b8a650e6e49644c88045129a16947518bb9072620bc4208fd310f6177c80345db9086085c1dc882f1086085c1dc8a650bb621ec2f545db9086085c1dc8a651fca2c5c08084830ede20bc2ed85eb9fa617ac80345db8e6e16644128841089b44c40e4421789062ed44198fe5162e49645328843042e27344e98c2b13361134380800d0e761fac4a68fbf1c5227ec60e444d9fca2c5c532889d200e166410b89d5114e274c4cd89cd09062ed492c876f1086176c7df8945230e11343f58c1d084e040c432844b0f7e161a226c5db230e210c4a28fe5162e299444e90070b32085c4ea88a713a6266c4e68c2b09062ed492c876f07c2212c317863f02be253422682e5103e1efc43186f70cc612bc31193ef09dd176e7f685da913b120c5da82171b262734615903f21be2274a1f8b18913b109c6e545db89062ed410b8d9313a6266c4e689a324b2264481f85db0e0a2d14547925b0efe3e346d08d3f084e2f544598b191f8623e42ab889d18a92f562418bb5042e273461590a68bb708dc10b89d3133649643f585db09062ed410b8d9313aa229c4c8903f14ca1fa410f8a99210e2e6c58c89070206)) (q (ReplayFast.packedGroup 6 0x29405093e2885717e453f441fa59608421d8c40129550a1e1be8fb081e31f4c143879b0dc614ac078932a850f107c1434377854e35ba14fc86510c6064414f833316e62a1c79a8a828667293c79a8a4a853f19cc3378b2083f33dbc17a41d580d60df47864189837e1a9c77992ae82b30e2c7ef40bd861201e2035cc2b00d608dc04580bc80d7056461583d300d6212c630832b1caa10ac2dd40bd985601ac86d83d3109614d41bb829f00562274492831b1136075446d896f031210b420e8a430f9202f40048a50831330ac1e9884b06ee2494526929f03a6183405e415998560b5c03590db07a6212c29a8377053e00ac1ba889d124a0c6c5318b0d083a293494f81d302b222ec45989ad03f20a7c36587510f1d0206340801680d70b5c1ba806b14c623b41bb802b113a249461583d321b6212c14f8535010210a452681d3031207cc4d7875106ee00ac61590db07a6212c29a829f113a22cc18d81f99d4a25ba0c4cc2b21b60f4c425853506ee0a7c015889d116e0b5c531831b03aa224c05e896e81030b5c1ba8b53124a31841e9884306360cac1d281510c8a05646e38b41075a0d7c44081c7082e12e2035cc6118560f4c425806b06ce371a035cc2b21b60f4c425853506ee0a7c015889d124a0c6c44d88b71176236c475890100d601a411b81d512de02043e480bd0012074c1d583b1085a04e205ec3771856436c14f83d3109614d444e802b1176240445b88eb1136236c492831b03f23394a1980bd027202140c48a708103000c040800514a607e46038ce516e101ae1bb802b1856436c1e9884b0a6a0a7c44e889b11b622cc03588ed124a0c6c1958881038e10ac0ea858512de394c6228417149a4a7c0e980bd0c1a04e40408ea480d730ac1e9837706ea318418d832b00d6022c2c28333281523b616b88ed15720d941e9831b05ae23b4630898d157123b66308c2b07a6212c21583670b77371c2c2c31b113a0ddc0158c2b07a6212c86d853503aa25bc630898e88570ddc61590db053e0f4c425853500560dd444e8c61063616141be83371b8e26bc2dd842a8f930ddc61590db053e0f4c42585350056227444987c882cf071c7ef85911bf6208c6fe8c1f02cd10ae61590db124a0c6c4b784290ea229321bbcc6106360f4c19d8c2b13210dd6615889d05ae0dd451287e907aa23e446a808b06ee0f4c42590db124a318418d806b11da10ac19d437586ee0dd2476c02b1856436c3c083d3109614d47b48dc3113a249418d889b1176075446d88ed120225bc0fc8a2f017a280a1bac9bb005630ac86d878107a6212c29a8f691b8622744928c610636022c1ea88bb11aa23e44768a2f06ea0cdc1be81f90012280e0e9943686eb30ac04583d31096436c492831b0b7603244b7813903120dd24ddcc2b07a6212c86d85351ed222744928c6106360cec0148163113622ec46d8901085716ec064896f06ea10ac2168f0f14050dd6526929f06ea3c3a449cc2b07a6212c31f90db0a6a2274492831b112626ea538c291149928be1e9831b075a38341628290937707544b749918b82212a4c7c5bb066d262631c8b30929b1adc592491794c628945ba490f8e5e41b2449c60d1d42074c70641d5853e47940ea45db976208945d64375810a04e216bc04505ae3184615837506ee2cc458185db112629c4557489393561cac7568b348bb7210c2908d2c86ef30ac1e98caa86eb0c6c35b8cf912dd0b5e16b83750d9210fc6308c2b07a60c6c7b38893195601146308c2b07a6210c6b38b2f015626221bac2d70fd230ac4d08925083a4a7c0ac8b790a6a0c6c7a2889d18c20d8474388bb135a3e343c742d798562684492841d253e05645bc8535149a0c6c7a2889d18c20f4c16b8029016622ec459890111aa176c2dd8139010a3c3c4b742d7866e0cec1ba83770056074c08a88bb16f60b5a44ecc2b113a34b246cc5e51505227631c8a87113a011454d489d98c20f4c18d889d0b76502244ec89d06360f4c31c8c6111b20324a0448d9863625bc61590db00fa01ec02c8925121e236447e81391e1e3832487c31b12de016c63083d311d607541b38ca483ab1b2c0ea489d985618e486d807d00f601644928c6107a60c6c1be8429066e293494f80c90b7604e44b788db11fe3c3a438c63f16c51f861838881038e3f7c23a8c1f23d11ef603b80730cbd1e865cd85290a661af666b85c68b9f4cf473f862a81f73bc407d44cb9be630ca22fc00d09f10d3e8eb821485fb30243fa42f38d7a0b6619388c485af23b40fc42518a261e84328922c835f2b1c56e806b15e106b63be8dd0823f0ac40bb807880e301c4656868e80e300bc01a8fb3008a01c452f8a21152e2b3c5a38115166a2d5438485d10d6e0e04338866f0c7202c46c988bf116645c405640b18f16263c8cf40ad835a0f840194071805e011441792fd1a8219b404f8b38806b00bc1c68035105e21fc0228b6d00e24bf45768e25008335043368251167100d6417802f19ea0e344398b6c805f1cc401780350082117c056882f137648e2056c045005e010422f9057105e02b456e8f3515b502b62ce8cfb063221bc2f28ac51a722c9a020c045006a0104398838d0b9a02c437286e3041e128c24f91b7015a01e2020c731008100d608f8731008a00d4020c019008100d6017905705ae00d208fc045105e) (ReplayFast.packedGroup 6 0xbf40fa899f123e0dc451b8d8d225a28fa23ec00514c610ac003833310f2027c5334007800e0cca215c5f514a50cce521800514c600f401f833306da35a2199ca43000a298c1b68a57000a298c0418a3b06661c043898a370bfa131c5194333800a298c01e803b106e274c4e5899b171245bc9904083800a298c1b3808285fb00f401f870b28d5020e0418a4303ea001e52f8881000e294a0fac00514c6074601e803f0e161f147a48b6a8107001c529803f007a001453183791ad2295c6dc8919123a247c630899b13aa31546a9917914b61c0452f879310ea1b9453381e71a3d001e00285f514c5001678980039a0e00fc01e81f5149e16ac01d866d0ba625b44cd8c5512d624fc6158083000e001400189eb03a2294c6568a5f030e299c31986130c2a0bf46d3884b0f1a1e2c0ab8a2c85fb07d452785ab007600fc33685d312da266c0e88a53195a297c0c38a67007a31544b5893f185627ac1d641d183ea1724199803f007a07d452785ab007619b42e9896d1336315452d82fd03a217243df87c514be21ec2158a570e0e1c245238a370b3202ac6d9844d90821134411442b90f600649c6881b0b2232443b242fd83ea293c2d581d1007a00e401d89eb007e178c53182fd14ce19b42e9896b12da30ac49f894f133631bc37d86fd14ae1afc3df8a5b00321b8c24887c514be0eb4529887b103615dc2cc84df148d0eb602c86331b4e212c3098615054214a40ab89ae85fb178c531818714be07d475d8a4e83eb011468341d1807e00f438081f514ae31bc4ce88e50bc6298c01d804503a107d62f18a630e62178452341d1949e16ac33685d282d70c8c5b740a788fa25044a9849b0eee1412052c0590cde19c441b89cd185641f465582a10c72169449f896511862dcc4a18953014a018c0b081570b8e18642fc847d0a0a2a8424d40a580b2235c2d2893f12ca1e82051d03915c9028657e8cab15e101fe38086e316b901f6142827d028a04ec03dc51100f101be04b819c80b71e540c3887717ee2b9c03d805b00de216203dc79510ee2fdc0c38b4910ae2ffc6d58c130e5e14ec362405b830e1e5443b8b1d10b2061c43b84970d6e1e545fb8ae70fd20fc457d8cbb0636016c2d2807d00f60c3c4628ad11316229203ecc1310ee1504730407b80b2061c1f88afb0fd2304c65d805b10ee16943ca8bf715ce0c6c29183c70e0e125c35b8749144a298c97a87bf1cda23144168997131624a478a86f70df21b5425881d103ea39c46da8f43075901be60988770f2a061c2ca9117169201bc568873b201d01be0f986b7030e1fa465d805b0b4a0fc457d831b078e231448683630669017639d906c80b72cd40c38b3680b3017402c8a9b014229bc5358045150e016c54580ab00de2a5a02dc05b0bbe2a0a037c05b1d762a0a02ec8d900b73f1402cc05b00ba01ec03e807f00b201bc6f387050146086c215805b00ba01ec03e807f00b220dc4e9899b014a33c46f640a5885620dc4e58b890146086c05290e314ed02960538a7b00b6017403d807d00fe01640378de70856028c10d92150f7e078c0528a97106e272c5c480a114de0bf420b940f06aa38f418c83ef14e60f0c0b58d3685fb016c02e807b00fa01fc02c806f1bce10ac051821b242a1efc72484210469029e21580a30436078c41b89d5114e272c5c48d5f10061a9c6848a76814b10ac02d805d00f601f403f805900de379c41b89d31372029405387f50ede1dc4549805b00ba01ec03e807f00b201bc6f385e70f7e1f24051406f814610ac25c8a9705fa1c2c0378a9316d6274c4dc8fa30f7e1f260f1876680df12e454b870b0146086c05280a70f8201bc5cc42fd8ede12e454b842b014a029c38582fd16d512e6a2480a114de1cbc05185f90bfa29fc53587c914f62e5c53980a3043612e4211933912711f2618785750bdf0b7c06e44b9885612e22f3c42b0e2e2da46048fa28b771c5c3b88fd8843f0c3c2f340a3814629dc21584290b7629ec10f86a71272246c6af86f116f916ee2fc8a7f0b762a5c0508a6f061e17f42f7478f8e5e4a2a365cf1d19921eac60940a38146105c21580a114de17d42f185f90bfa2a2c5418a7f14d616ec54b873b0b3237e42ea8f5b14f6087c35389390e0a246c5478865172e1bc470a8a728d4f10ac35345ef94d6179e1ca91408147179c05180a508561b2c49c844b14f617d42fe8a8b0bde29aa365c6cb014229bc2dd8a970856028c4888c53106e1c1454785f50bfa2a2c5359041172e17bc54f8a7314f60f7453e85c1006516ee21580a5014e16ea365ca7f0d9617fc545475187e2321474b88588d9729fc215860514d61c442f78a7b0d4f354c628821e8bdf02845378e1b18b22a5a2f3c42314f610ac0508a6f014a029c2fa85fd151629ac70d8a970b771f143858c0b16d5024604880788b0b21e41f883f91d2e216a29ac5491a6a2192295c72f18f110ae215836d14f510ae21580a114de0d9c1b98a73008629aa11dcfad1fe5028611d8a9b06e20294050823b15361c4c41b89d311ea4f8a11dc82f150608ec54b87c51e6a0114543423b847629ec2958a39105e2364535452b94fe3cac2f785e714d63b2c545423b86d208ec25cc423043d08ee05280a1127223cc25c8709151e14ac0f38225047514ae03d807d00b601fc02c805d1cea33746f644b991e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec03f849b007e010c1c58833106e274c4e5899b17120bf42ee80e3068a0d0c90380db054a0acc10782ab03361d0423684770786105c3fe83570ece0c8483242fd8716198c171c11312c60b2e238881508d9044e41988830596219a07dc833001a0e2c08982e3236e126c03f834f093a10341d980fb002e10ac22f866305fa0c1c4b1846c890b470403c445f893a46dc1c58345240e4bc47c140fb8d0603ec903440d893601fc08982e3236e0d3c24e85c9007e010c1c581010042073c2e684ab09de117c23584850819127607a86850bb912162c785671e8d10362cf8017081a0c1c406847688d7461c41b89cb1712274c4cd89cd0172419222fc74d085640f400b858f21ed0d3e24d85c9007e010c1c58101106612bc25f800d0766173413f874d08d50b8e089807f1066126c2e4803f00860e2c080807705c6220c17e8f2307d60d3c25784bf04fe0ecc00685cc8767035c10a8124869f01d42ee934b220240da171c07709360e2c419800d0b2a0b8c1f5874d085611ac81e84ef0a8a5262171c5951066003424d85c9007e010c1c5810105c604941d984ef095e12fc1a7827e876701d488085390a8a18aa171c595106600342e481011faa09fc25784ef0a7215149e7427f80b2000c8c38837139a272c5c4827f06422df471284290172411c2af80091cb909fe57a8485157d02e602c8003124a0c845be8e25085239dc80c90470abe397404480b9016e24044b78d7d07660a4c78b411380fe20cc24d803f00860e2c0e081bb05c6003413f8113097e130400b8307093a046406b85cd230e20dc4e9899b0c36165422f8547081a207ca4e90648c3746dc300c07904060d0a24ec38b269e06ec24d8833001a09fc0e080430716130400b8307068a17547ea8a3d08ce02bc9d786268227003413f81bb0716044c183849d0b2a13dc27781190a8e20942338344893b07041c591b70cc201e41a2811909ea42dc20793ce821b1774086834484ff06ec235827f022740f400b858f022509fe1f5838b086631ac1de8275050609fc82f834501be0464905446b87d612fc2608017086631ac1de827f01bd044e2ee800d022613da171c38b093601fc41982e305fa07040069013068a46dc2518eb51a421b8a17ec49b207a198c03f883311060e2c17e940285c720cc1c58119021a00341718993097e035c2e6901285fb0fac80542e3801a177487b84bf08be035c2e68d2280ff126c01f8043071620cc200807f197612740e081bb189e0464086800d0c0247342ee8343002e12bc43582fd209e116c23590d7230e0ef417146018baa264a24ec38b189e32ec24d8401071620cc06d849d06860bf4300885d0972188c1598a848c0310041c583430086036c17e90d7197627c45d2884f0556080c23680d7082e2e549ae449d997610041c58ba1207a12e45c08ba50c360bfc964846c80ff100424e807f0802126c021838b1066313c1a18119021a180426091cd1c96159427886df0e81180603f838b189e0434200834303760704021849b007e1a1c00b85dd16ce12bc25f845b08d6413c06b820703c2461c83482e385c620dc3df860080ff01fc021838b13e2213c25c876f080200fc627834301b630cc0f3918724b220dc4e68c5f0da63904a0e407f8086126c200838b10662174627834301b6196c2a085450a761a9c988807f15922cfc59e8ef9252101fe200803f071620cc03f9311106e274c4dc8c89283a4d74349847c8d4f130427784f1021e47343a082071c6e035a2f3c0d70689174e1678df6897310041ff9262893b21dc1ff8b66893720cc418447d882e2184758846c885710cc1de835b859e11b2199c20301ad0bf661993b6807f0dc401f423b8b26192c35641f5838e0e2c1a18345041e081c06b9207093a12fc2c9848f0a761ab20e8c477055e3c8a041c1a50d1502063de8f22807f010c2fa8ac9038e020c7f98039071600fc3568593236e02049098aca81032b3c04f8ad2807f010c3318081008617d456481c70bc62b1433186810cfe005c4b1838b08da0b3c4b183bd007d001e0e3838b0d5e001c701867f0b26005c8db92fe8107010c1c585e3158a17d4564803d159e00e456980830c964b048db809f1596083c1a14083808617d4564803915a60e2c2f18ac5007a2b3c56380830f7a071c31788351d5a42540e8823b10ca26d420b8c2b08da34cc18982d5059e07d211dc04300722b4c1c5803d159e071c0e88865082e11b4172831305aa0b3ca2a81f599062b320e8c043071600f43e28ace81070f1c8db83eb183e32ac29d8abf13b60c842148b7d12463e2c1d587bf1e0a2b32040c3eb007f389455f403d8b323d6c3f0803b8cfe020201cc1c700860e2c43c823b13e100160e38ff28007000c525882f14c6001452f81d106ce0db41b883731476290c51b8a330086020a002c0050bfa28ca002c42b000a00f401d803f03ea00e438087110e261c145238a3714ae014417e833306b624744cd8c5514b61e4c6a4881a8667105c2118e1b14850bf61af83671ee228ea01cc005007a00ec01c891d13a644b451f883706be0d9c1b683711476290c51b83eb188100e6002803d007200fc47a899b18aa31bc37e8a5b14ae1efc3c9882110360b943978a3706e2090a0fac599010717e452340078d0227b2002c03d00760014531808314760ccc003847d14ae) (ReplayFast.packedGroup 6 0xaac61282110b2e008425240a59456079c43d872b10820d7c0c38057008a20bc00c87b50f52070c108812301fe068c90e86af15da441c4bf862f014a030e98480c2802b21ec39580151039201e39b85991382363c2b88c36900741640ce47fd813e2b2a0b5c2e5232a11ba020c04125f9000e001816a80b3016448b47c980b226ba3d0c00300b2399a0d6c0590359162602c85888ef3000c02c8e948aa3000c02c8550873b0164001839c8eef01640018f5c8ea7000c826474d80b2000c4814741800601645e2473180b2000c6f541b1800601640d846df800601644ab46db80b2000c471454f800601642a741db800601640ed40e98006016407440b58006016405a46c780b2000c4de46c580060164800401b8006016400d42658006016413246bb80b21b1a353c059125d1a8e001805916bd0f5602c83d48d370164847469980b222d2343c0591d09196602c80031d45188600180592361186e00180591b011806001913a80bf0164001805e8bab016481d42f980060be22cfc00300b23cb22c7c0590006284a2b3c05900063bb22b2c003201114e600180590d75148600180591d8d13d602c80030ea5139e02c918489c301648c1449d80063a8224dc0031ff507c6001805903e111f60018d0c88d701647dc445f80b23fd2215c0591f8510360018efe876f000c752434f800601647a1434b80b2000c73941b3800606ca199c00300b23972007c003001d0bfe001889085fb000c44a42e380062232165c00300b22dca152c00300b2230a13fc059000622fa124c00300b2232211dc00300b222e2044c00300b2022211cc0591135088e02c88ba80cf016403341f580b222da0cdc0591735046602c88b282270164749410f80060164450410d80b22f0a07dc07719d903de565809f159d03660558a39170d030e5698b1f04921c542ed40a586be27fc726401580ae29044178015105e1efc31040a180b2000c57080f714322c1c5658239169502061db8e9b159501fe5a486b715f62c347a78ad0807f0c8457d40398e7613ba003c38b093601fc01e81c7008620cc0038679001a08ec8db81f5069e24541a28343021e282c27a910f081e515a003c38b093601fc01e8039038e00fc021883301020fac00380a10c5e1ef434d81f50e824f6c0529059062611b420b843510ca005c3df93d701b102968c388330335028603f849b071600f404083eb038e02942c980a10d59029603f803909360e2c01e808107d60e940e3803f0086242c8c3883713a626e44cd80a11dee15dc06180fb10ca3a2462c8003230e28845678b35168e088c05240fba30e11f44308dc9168d030e1f5838b10ce105c24286a30779028633186810cfe507443380170506223a01ec1c7007a3fca040c49b00fe00e42e4803f0086040405091b7018603ec41b89cb171204340fa869d04fe46fc73b40078072071c021838b0102001a086c6990d3e001a07dd1b7038e010c1c58701230e17341d9849f1cde1212061c07f007202848db838b2806198c77b87bd0909028603f81c70b2602845fa86ac814300fc24d807f0072071c2c98b9f00ee20cc2e4804307160404317854501422d8c1e38f2322f607d43a0936904fd028638091870b9a13bc25f83b280ff00fc03f80fb01860f1c08680c3236e010c01f807f01f60fac0508fd5174d04362908b6325c102861e38521230e20dc4e68c2b1096028459c8b4b0642169472b40c387160d0c061807700fe126c021838b1066043410984a30bce12fc2478fd50a6e13c41a281191106282a086c1e70186126c03f803f00860e2c10381e1021a459c2ea91870cc620cc15281130e820b8c2ca86da822713d427781190b2a044a152c837139a317c24885470a721dac92c86d52901073e0dd80f5024904361c5834503c2081c0e78021018601d407d849b0b9200fc021838b02020a9400e83c3059609fc257810c859720cc2e4810108d609fc25785dd021e43bc3a082cb0f2e4d42152c5c9020203d4711842b0bb9066e94992851a4d030e07d838b05fa103406181bb0d0e392c08c83448187103424d80fb0716030c09280db068601e415582a5040611b41d981a5029e117c34340c3881a0ccc24d80fb05fa01fc32c8043071603d43438e4b0aca043c277834b033601e417f817d0b9a127c061419b87160d2c07d807305560a940cd846d08bf0f0c946440d8666126c07d82fd007e010c1c5810d0bba03d41a28343240e036c08781e7054a0acc10782ab033613d48c3846d078612442078837087a4b244e6925918be1b5471a433389360bf403f803f00860e2c25784bf098210340e08079068a0ccc1a1440d906617241c581010766173413f840d01ea005c219847108da0c1c441440d824a036c30042ffa19a084a17ec2fd038201e403f849b00860e2c41982ff110610343318867082e28d2206c10d09c232e43a042ff837603ec24d85c9007e010c1c581010e5a0c3417f846f081a1a1c00b810d086610ae257827e881b13040868343056649b217fc30d007e126c380883713a6266c07d81bb00860e2c080880708b61ff417f810d0cc61a1c2b58343054a1da471283bd20c90bfe3fe872d0b9212bc260827f002e1de413a930685fb01fc24d838b10660bf425f84c109ce0ecc094812b01ea036c00b807905fe080c2368477248e201c44142fd8e02)) (q (ReplayFast.packedGroup 6 0xb2a261c773134a2784717860b108d12364e689cb1cd22e2434d444d86da2c2a210c4c31b210fa639d859509f10f6e1ca8cc687631efc63843a7846a078c5c74223844624221cec70516490e662fa8b2e81274abc2c885970126005a1cbc70907b61d4a1c8c48d07210e4e0cd847c8723130c988438da05e2fe46ed436386de2ec21b0cc131af50d76609924a865f09b4135839c862f252415242d78132025c262802104690b460d2911a855f1dc458342ad871e47fa155d12b01890966923927284af1c545884251802a2d5a125c21502450816351844683df09fc78d41d18e262b0a022c8791891000638581830d7e1f140228d05000226944d18999136a40aa0c1c7c51f6e218a022c70b0f8a060c6828001134e268c4f189b5108e1a443f640018e16011462c81910492256416587c51c5e096c00089e11332314c678834d106d0006424884702ca0a4c293860b0336000428141838e1601143e2895b10c609fc0c88f8c808b1afc3e28f8b1ede0b140229454822b1f144e989b91ede1fba07ec1ef07c635c206cd05d18d502ae5a7836715c5028e8c38d268107085c423400d874a020c0068f0710a2214c8c982510dc6173c25080de81072bec1fb8ae7014608045688afb1e0e020c18b89c918661e9407e40a39e0e214418b408386320cac11b802f15f6079c05580a3078e464c1f88083161a48bc5a98c65001a0b946688d0b10c9028e1958afb046e02ac51580a3197648bc7c68803169d028e1128afb065608dc055885d0c9a2d0451580d904220a340f38319005e210c5a98d450e1e028c477890d04820cd419c8d1902c20fa449888b10be6009a055ca2b1e0e1ebc3d888510156084207ec84f174237ca06cc20501562e941ae40ab840a525c1e140a3846e28ac017888f17122ec2041c319065608dc01783c707e22c34917925e80e300fc46240478efe1df408c4045a48226d2017ce5325462b4200cc2071f7900564178045002a394400c8f790bbe20bc0228019160200547288ca8803300641cc8101105e00bc0238b2d002a01141978b211ca238944338da110c62bb420b8b270f7e1f1408a887d00e20f1c1f7884b1c76276c27d893d19f6184a038cc8304fa10841df84711bd206ec71d8e5f00f10066023882f155a005400c4047802a39f400a882f1a3a20bc2ce8ebb008a00542ef8b2e8083435c3b3403585fa0a92017c187105e011400a8e51179e020c439841708521d4457640198bee2c8a00ac045105e33ec00a8019030e283c4ef905724b200bc5c68035008e22f4020899b022a21bc5dc89ab0e0201c44368d1705a101c600c8015082e10a42c28aec808f00640c38015005e2e3401a8a0f20ae01144178319220e2b6c56e85850cda0ff2020c10124b220b40518c1525a233840f985e5158900be00a801913be283c92c818710fe20bc0228cfb005e18bc6b7840310b21dbc15982af27f20ec47b0831911ba25a402392d10082095c06785c6808f21fc1cc81c7274e0742020cf2f25a21c64555402f802a00644ef8a0f24b2061c82b887f105e011467d901b1cb203f462483c70ede2bb48838391085220b44368997182a198c6a0929d180243fc7758f2e803320bc0388019046e015c125802f27862ab2017c82f0bca465a00cc071046e011400a887f105e00bc08083991356071c51c9301022a01043e2801909da380c35987bd1c9e0c4c1fe8474803300540178a39038e0e640388237003221fc41791531f563cfc6d8804708ea174c1e2402f80e208dc00a882f00a602ac0178258815721fc39b8599074e270440381830ade11a43594071802a21fc4178071171a2b1456985e515460e6451c93010ffa1672038c01510fe20bc0388ac5072e381470592fc80e300542f08ac30bca2aac4d580ab0e660c5200cc01500e2036402b824b2786005403880d900ae0064125ca410029068e4bb89e10c2a184c71286ba81b34b1400a8071105e382ca0f4071871a2e341d3807081870d842b3891b0c41005600a8045105e030c21182ad1602179455480d9179d030e00a882f10ca1efc3e2868f10f61cdc2cc80d9089902861718118810720bc0c38c590b39005604180152785020e00a8019905e465a00ac82f002a02ac12587c50032228c5804019802a02ac12587c5008a178479a8b12802b20bc00a8393014221ec420882f010620bc0c3937113ba20bc0228019044a1cac3808cfb10ca1f6c3ec80c3141a2c845888b250c721adc2e880b1034631bc2588e29054a0b2c001819b118e278485341a3932e30ac8538e290149030e022860f0bc22c4a052c27f023102861258d4513b900564178015049629a481183190f8a020c6a28b0115822bfc25a83630bb5020e21189dc80331d7c5624015905e011467d8187002a142c9b880830d6e006457f8ad91412196200cc0190bc22b6a041c9890141006618c8cfb0d6e23144c58c030cb22c5c5f6401590f6061c02b8045105e1cac420835f002a2f945f38e750dca11e43b7808312fe006488380c28107070c0c38045105e029409181790cce453404a8082814b00844178c9f012e375c90e40199c9a0c645768ceb05ae2464625824528564c4c0148686802b21ec395884106be01140c3882f145600543b780190f4e029408f80c71b62271c1e19107018633ac1228e4c802b1cac43d86e3002a) (ReplayFast.packedGroup 6 0x165c4408e8d06c2205c75e405f91021cac42f82e718ed00960aa80251672161402f8025167221e40d7880f15ba005459b837d06fe2b1c55781d51c05017e14f8b33004a2ce400a8b37101e2b7402f8ac7148a27344ef8c5f15222cc202fc05f004a2ce43f48015166e1a3414a82a393be381a02fc80f15ba2bc418d829f1666009459c88790fd2055400a8b37142202f42918b1905462cc402f85bb10c60f1c1e783d10aa60d2c2ed42a3804a116202fcb330fd2005459b8b311c0e1ae43b88a6d1796017c681429f804a283c59c4295802a2cdc1af8395106e1d4c4e54025901e2b7414a89cd1856022c7b482a3035e05544078add14220a544e689d313960dd461589b917122bc4724875f0ede1d943b3828310d6009442583c701230efc03ec28304fa01f400b850d0a2e0242012ca110f0e04644bc819b002a2cdc346862f004a021c16685e30ced0096165854d0f96005c012829e90d700547c88b368ebf30ac21f868d108e208c3e587cd0c8e005459b880f15ba28443af81189047005459b887b1422218c43286470336208c4ae80871ede3a42411c1910232066c13f890708fa45ac8d481f885472ccc3b98155101e0a544e68c2b1346370c5eb83c7077a09a461741af901e2b740d782a316711ec63d88aae85470a5443d843f0f790a5643d87e906f106be00a8b37035e17f455741af8fd215dc0d7887902aa071c1ca80bd08e2150c29b83f115e21d9475b8b32835f203c56e8015166e0d9c43c8155035e0fc44ef82a31f2902f643c8c13052a11bc0e280bc82ab203c435815483ab21e432b8d6f0caa100c7074155882e203c56e868d002a2cdc0aa8b3903aa227459a85910b3222845898af1063201ac48c8f91203217b43bc41d5912a105c0ea8822912b105c440882398b22cd20eac015166e055459c81d5082e203c56e868d255e208c3b787011a4e20dc31789cb1712219443386630d620c6482392771b9e071c52c877882ab075443c8155113a2cd4957872b0e47066463b45db80ea195442f8b811f162cca0aac417002a2cdc4078add11360c644508af1112a0f1c60985970b262cd45898723179620dc4e689cb124a2e246be90471f36312c93b81550bb63cda44ac895114a2cd2458c6550a86217a452c015166e16642fc8b12914310cc7104895802a2cdc2bb88950f8616ec4ef8b30912b21e444a489b90f216442c58b351826226a1bcc015166e2dac59a41d586f2075459a889d882e31623fac78701490756169880f15ba005459b830f0b22166440b8811158e005c5898e8d086a1ca459c81d515e10a8e59882e5002a2cdc59a8e07106e274c4dc87f50fe61dbc3c08b191672217c3b382a31add226e7c588959b162cca22cc9df16710de622c82d300760de2449d0411671116622b84590d652246187838908dd223e3c5819a911b07146ee487fa122163a3a9caf11712005459b87530642406243ec60516250f567cd827f07a921ee4358015166e0db44078b0290e71adc3f5874c90d721ac56e486f8da60cc4424486b802a0d9c59b4835861e3f7a1bccb21002a178c59b40eb81d6117a126c015166e0e9421f824d1a7e0f241bc8e9f189604e422282c1088e040c41a85e30ef104e61e4831b127224dc4888925066e0eac98a82c7031602cc0aa81389083241417b4835802a3d4a419c6c305f91ef600a8b3713962e2418c90191f222c0c4e68c2b0116274c4cd88f5142217e42fe87bd158e1c4c07e8225174609fc45589050232009c4658f568f7b272c00a8b3717123e4418c90190bc617d43bc84170bfa2abc59781c70bf22c4c4e68c2b011631845088237072a365470d8df101c62cd406390cb1196027c7b4833904521ef2417c7a11222246c53e85b70c41205600a8b37102a20dc380882f158e01441c792610e0a2cc2417c0151d7e2cda40ac01506da2cda407c015166e17e42fe8b13000e2aba090c39501aa04823fec63d0ff9203698b8d60900f16947c24385870a29d23fec97713c22a223deca1f03e91ec600a85fd166d1d7e7c8827e832f16442cb888104a646dc64c8197038a31a468044f587061c4c11288371716428a1bac9cd06ea13d456e4753955e2bc41b98ab708520c8407387788e830c647da473781122422381c5d9176d1aee8c98f511df61f4a31bc4fd0c6e184a0c3c3951bfd01a682b8069030e1aec82541878d76415c3df840118260fc48a185410caa0eec97a8ec3061e44d2034c7cf0e6e415c0c392751d8621dc3df806929120c3c1ca914718261eac02e870280d3415c0c3927510ee08dc3a087ab10be10041f8914300d20eea3a0c9c510ee304c03c885f0ede1e9492d9259201a0ffc5714737a0ae061c93a87bf038e38b4399c5991fe61cae73c8d6e8e430c3c9d3471988da203c23847038bfe4cca35dd05718ee195c76181870bea49d2182c8810e5e0c3c182906c8d37108c3a046919c523ea413f468f85fa2552343c1790d69199e00b85910cfe3d6a32cc01f0429125e24b87211c4d0b766d48ae2846308c411982dd05be3922305c02d0052171a09cc1390bb7235c16545d386520ea417f886d0ce20b2a2e7c2fd11f905160a283be8adf15bc0da459d8aaa16722b2c5650da9167613f8dd48adf08ec4704067809a019c4b045278e06265c4da8c711b461f1c17f8f108a17361c42544ed91f6))) (q (q (ReplayFast.packedGroup 6 0x51442ec48a5a5ee0afa44dcd1b09e522568fa858291272fcc295488da7321122445c97d057d221e7ce8582910b47f43024883a0d6094243ecb6509e521ee729869e8c47188c01246258c4a0092316c62d004921ae97c8024907b1cec39a8e649063207c40d83070aa5031610a80c4802b005493a40ab802a02aa3a1c0150e8500be00a802e81530054054482f802a4932038c01500e100fe00a803e80b3005402c4823802a38fa40bc0151ebd008e00a8022902b005462e4813802a3a3a227c015089d204600a8e44901f005446047bd802a27ca1fac01507e90ee600a83b88f63005476a44e9802a13a23d5c015245d18a600a86288ebf00549714753802a4c7a3a5c0151ea91d1e00a93028e47005495c471d802a4ada381c01524910e8e00a83a28d430054442469f802a2b42302c0151681176e00a8a248bb3005458645bb802a222a2c1c015169d0e8600a83a08af700545a9455f802a220a2a9c015110d14ae00a8b1c8a2f005459544f3802a2b9a276c0151571132e00a8830891b00543a34449802a2d221e7c01516b90e6600a843f0fd22d045ab864107322bec7478e9f083a0f3461d855f0fb61a5433589e113b6279c13f891b1246229c482803f1ac2112489783aa873300542318b41087e0e648578024873300541e78399245e35221e7c663207a1d2c9ab88670506037c7bb4399891a132c5db83cf07323bc40bd83be8997434c71e8285045e050c76c83c287332edc1e78ef102f60e62246c7030bb23bc41e7862d0a2652fc82e8398879f050c1e780de873330d46358c170732005a231c01516b111662f18a0c8177184c30c818b017501fe00a807e88871c2437644418e7620f21b5c01523560dac5864415939a0c64246894d12dd100e00a8b57169e2d24314948487a3164c279407d80fa1d9a062c0d501890f3e9378bae873306940d0862d1f9a03121bfc01526cd0de600a8a2515f62d3c09a813101410dd61908ff0865f1d64197875683c30784409433d89da09c212bc25715890c162208c5482f705ec20a42c9863604cc4639236805700a4015833c801b199401280150cc60034265885c857f2bb457d40a18a0213f405040b9883a126c22188d703360a3c79e400998960c8405c800906650a8e37c86fd0d8212ea012c015166e00941cc429f862e285a126c3eb06920d141c4821283ab10046874025804a307459a81d515ba005459b85f91626178c0128b030bfa2abc40a89d5114e272c5c4836d0d1a108c6548d930ef2040c0c7844b09ea428c1728ac704360e3c8a041d5804a2c0c59a824d15e2224c0128b03002a2cdc1b68a11105d052e40e869f103d00960ea8663248a0092065cb6b139a317c0a589d3133626e44d1870b15221dc453687570fde1f1c065857b1b810a563c3909083ab075459c880f15ba21ec21f87bd10f60a541bc41d583aa21e442b887903aa35bc201885883ab005459b880f15ba1dbc14f8b3910f20a8c164837d06fe2b1c55781c703aa1aba151c76f053e2ce414a8b35002a2cdc01287bf101e2b7421f89cd13a60a8c62f89b9038a2e046198b331662381c5488d051f161dec3f7909103220afc39b81f885931dbc14f8b39052a005459b88371c0e160c61942a38ede0a7c59c8879052a2cd400a8b37004a1efc4e989b905921ac42bb82a30fd90b2643c8295166a195c6b78b8116ee2ccc20b8f8a853f0a5459a8015166e00943df880f15ba10fc346870b10f6005459b8d27106e27344e98c2b13723da442483e510450a563d88295162600943df8d9d17b90a5600a85f9166d06be4408ddf06c10666187852a82ab39dc07380e50219024618c901880bf0644164858e804b203c56e8015166e05540128b3500be2ce40cc81af060a2b1c14f8b330f261c4c14a89cd00d60244578429f82aa009459a8199035e0c145638015166e1c4c14f8294859b1664396881a853f05540128b35033206bc1828ac7002a2cdc4e9899b047b1c4c53c41af80be2ce400a8b37166206bc11e8b13052a273462f829f1666085c35c8cd4853f203c56e805f1672055459881af052a27340358af103320a7c048c3bd1b3e02443b2429f901e2b740aa8025166a06bc11e8b13052a27340cc8c5f11021dbc6ee81c508e60c3c56381f31dc108f60d78199004a2cd402f8b3910f622040aa880f15ba16642ba8ac703e60a7c4e689d318be01ac47a8bd915e22ccc166837508e60b94112823c80fb01f43b24375804a2cd42cc8881038a06fc6ee80171dde01e42868e3a859b220418384a7111a4aba14fc80f15ba00541438b36835f009459a8015166e1c7438f8b130aea2b1a0ccc05f1672009459a880f15ba06642cb919515e201ac4e681af052b21ec00a8837166d06be0128b35033216645898155002a2cdc3948ac71c3618145574199878e009459a8881035e1dbc60f8295166206643da4295804a2cd40aa8015166e0a545638e1b0aea21f4557429580be2ce443d8015166e203c56e871f03e63f3c7f741af878e009459a805f167221ec4408015166e206c410870108c62d8c31786b480bf05540128b3500be220414a829f035e1a844088472853f0a540128b3511021cac391885e852b009459a8881182619542cb87ab1042118c35a405f9102017c60986550b2e1eac35884631041017e440805f035e31dc4088dba835f) (ReplayFast.packedGroup 6 0x209e0a4867d0c4d1dc644081c70b9e1dc400b867d08de1ac42cb91948ee3071c44083071eea24ca2e7c5910cf61ac21d0c0a111ca10c4217841709e623e40f089570772277c128828b1102160c2ed876f078e0f94023827f0a9a0e840e384a7002e11be0a483be87432204237801712c206fc1d0847088df0c1c237833b07410f462798881005e0d94397830f09da37ec4508e1a83af209c2d485a70c4613ec3ae82c303ae173a1dcc8f90142255c0f0876f07721dc4326879084e30ae413840a18b060f4405085fb8af613be3d58f8a8143255c0508251208207821e8c957014209440f0876f07e221e442c42df894e005a050c5a512ae0e940f085830bb61dbc10b828b0efe18e416f869f11f222041e8804711aa17ec49481c5044a02844cb8cf118aa1c54257852b0b322094277830d19cd24a60f083d111f2160c2ed877f0516255c10b82df008e23543b78583074a169431c869f0bf622042ed8979044a02848ca8997094e33c438a852b19e60b322fdc5db125202844cb43d191f2005414581e111020b7c34f8583042e210c2d289570ede054435f896900f2165c1e889790e021cb4611852b0632178427985170bf60fac27684a700763d6a4bcc5971102209440d83070512005c2b98571198213bc2958f5b12db17ec27643d18b2e22040df81c700a6204439684a3059a20941e883070ae2005a4b4c151110201dc186865b12d2071c408896b8b3234ea4b4c8811266380481a8093002e1ffc93686b082b7429c1f089e10066259c0ad85c685bf005416f49618e5e220418781bf18f2380216fc28b042e1cbc4ab81e10ede24c4440830f1e3a31e481a9195094e0b7c0e289d092bb1784295494d8bca13b2479c0b30b8d1df68db85971eb51d46494869e8cbb0d942764419883223921aec41708e611bc0e383a085bf2204390872f061e243c02a903505be098219fc345069208341d14121893e091c0e0812083c3078447c433b8e5e40d440e82e105b60ef2185c30b14c107863b78751089207844a689570b061df419d83f1067e217432e86530ca201e4105925506ba1a1413c8f8920a61b94375814901be187c39a84892662005a19dc751089223cc0f0894d0b06255c6c684f3002a181412886bf0bb63e3486f8dcd085e092413f82cb12b2011c04583e501a227844f189111dbe231c4d3833b081a074c66f4957802a253e5be82be929b1ce42c141e1802a0784498c7ab10c923be8c888590ca2464a3bec82f1b4107864a382bf0d3e160c35f801511e6181411288e5082e10c421781e11846368467885a50b52169c2d18669132e267c16582a500b231844d1891f12a6233c66f826903a6409c279802f2196338407741e18ea211244a382bf0d3e1c54295870f0af6253c38088f311ca10bc21884170b0618142ed876f03c213cc19f82510c821df406883e510751df602390df04fd0cfe39c88ee83c310fc15f85830d7e23cc3a884490bb61dbc19583eb12620cfc84c8349041e409c1df8cbf03c235cc12888310efa165403c81510286139c414433f867e1b92498c2bf07d61d442248c95068a2534498494f8d3e0d7c1b7802f09da25367ea890a928f00545be433d84d2409a162c2c50679250e2bd858322121a7a481c653120525061fb8345068624c60c9890091e723cc47cc5830f563e32479c03f101e1d44224876f063213cc7de83eb0716006448585e700ea24c442e88f911e62402498c31909e61d44224880f0716242c302825105163f54497c5f30a5524a63808a789243179428b491785de426248ac4fb0c45240e328807892030f0c63581e091f3025c0f0806e91e7053c32848e59f1a160a3a8c6c9077223942c187711f1a0afc20b87ab10ee1d4239cc7390c091e4643b879091cb1b243b883b90ede23943028665002a23bc69f85d88d0b1a14341801691df21dc476c85910ae194460948e58afe160a3e8c5df0a2d1ca6099813101490abe58582af16111c963928acf0e522c6a3b8c5830af61dc4224428b8b061dcc2bd42278976251c4a582ff044e092205dc6bf0fa23012050c93f05163e1419280a10175238e37186eb0e6a28aa415c71b1c3600ba414c5a51ffe32aa1b4c36d06d21a7a092c39508ee05dc092468b86362fba297c7ef0a5e1fca17dc1c30c9e1ab20edc82903b507e60fc82fa817720ac05d407da1a601f2000c7730001197e03990e08c131824345465b8c12197a315c6090cb50076304801c829f18240a7451d8c121472012c62b0049189e313802481bf037c01241418282009228ac5150049194e32980248c3f187c012413d827a00920a1c143004905260a480248ca3194401246858d0a009233ec67d004919ee33d80248cf319e4012464f8c9e0092326c64d0049192e32580248a33146401246838d06009228dc51b0049144e28980248a831fa41e745358a8214d2061c4230185008e1c7802286a72fc41a9409186ce0242076c885264903ae07680ea82cf22040b3410580ea041222cc4590bb5237639789d68c6f169431b435d80ee0d72053c533014d01be711806e8d8b21e47d642638e6a098a016c02d0d89236660f8d968d9721e436548c98e6a35d2461c3891965230603b91568b971c042e548bfa80e0942226c44d0af522ee3cf892091734d842bd47bb98ee1eea45bc9ef0c0922d651385169167)) (q (ReplayFast.packedGroup 6 0x1ce0068367005e1c6c039874306be06ec7e481c10bf2224c39a815124f506ee432802f06ca224c39a81ba86cb17e400643038f6a07041f78718837700341b3802f08522b5438d80730e860d7c18181bb116a05440e38f008607014418787b501ba07041f78cb4837700343a1802f0e36232402883670bbe2b7c0b889df0f71054602886a50b1604ac00b865902ee32d2006c02f0e860d7c279836509da003418787b50f4e1e4c0e0898f11c90036279836509da0c64039802f0e860d7c2bd800d04a21194302855f082606ec0e080171f920c0c05590571d3a373468281510cc626cc46c853d0c45104e00684650abe1814128857b09e60c64039802f0e860d7c6e684130606005c0a888d908e211b421482bf07de46547e4853d0156415c6828e9d0cc626aa236c6051f16219c2c186630cca25a47e441518ede105c4508f8b10ce219462582bf0b0619943e6823b05960f4c86d91fb18ae3f2446d88fb13c20a440a889111e49104e302847708ea307c15a84171142219c20986630cca05b431344658af613cc1b284ed00e600bc3a1835f038e119400b8303130e227423649878af602f460f874309e60d9427681c70af60fbc8ca8fc90a86264c05544658e8615ec23289870f3a465405e4987801a119415a8c1f09e60d942768743038e15ec05589ad0f7111963a1802f00e613cc1b284ed0af6003423281c706be30844c38fc900f202ac6bc89ad8a86264e6fa8d04930f1d0c1af84f306ca13b40e3802f00e615ec2328097130e00ec2c58de3039d11be23782be930f145c4c38429177e0afa4c3c8670c1e198c3278969827a189a232c8a1017b3ab415f400d8f3611943cd80ab0e8613cc1b284ed1866070482b87af0af600bc1af80bd001a18122c5c0f50d491536028873509f1136618482b5274d01ce4b4876f005e1d0c1af80730d1a162c2bd84f306320d94276854d0a561cd426c879b186602ac82b81c1130e213c23187f180a2026c26080dd1be213dc72582e51b6215dc2b087f10c4a201c4da49878382101404d809908e210f48c8877182f237c226cc73500a22324346855f130e1ee43b885430a8e13624c3cfc90382261c4338e25082e0afc1f78470930f198c33285191be205e4311454d8b1613cc1b289690af601cc346876f0e860d7c4c98fc90f3609442af854d0cc6199428c862d02de188a2a6c58102a2153421f88630f9a26b442389e5130e37340d98696935b18bc31985190efe00949468de8932701cc4b4858b0af613cc1b2874306be02ac82b89931ad609424d5c41711b2188a4c9c57b09da30cc0e0800d90ca30cc2028417085211c415f884f001a34122c5c5f500e70d7c3a1802f00e60d9c56f871b038e162c0558fc918b6163602887350b1a37c47258dc48b1701cc1b3874315be277c38d81c712d2286c3a48d151326162c38d802f0e86232462d407392d200bc3a1835f0af613cc302836509da071c0398c331f9202ac82b89931356162e03c8d790b161ab24d5c0770612263c432499d9ed204624c9c6631a0901ce302874312d215ec3b7807500e6264c17289df0f72267428b8ebb131126763a1860513be094427983650a9a17243e28865085e10c41528971131241f44f189b90fde1c343034187880a061a4c9c9690af60d7c3a1807509e60d9427681c7131e31624c8c5190c4525a6017874306be0c3c39787b50f4e1e4c4b4899109e618141b2816709d926460178743061e0d7c38d836702ce2b7a4b4c0ab005e1cbc3a1830f0136264438d80dd12d126461af84f306ca13b40e08f8d131f105c214846d232a0afa4c6c1430c4d26260f0897d8a3225e633d862289a7134c37e47378cd619a443087f305363dbc39b81f88737144c31141af9102304c20283f118ee31cc2cb928d23d20e6c0d749698bfe224a4abc405048d19668688658925304ac6d88025081e43d427845ef843e1cec18785ee91ab1cec187809b01b921ee43c8d6f0d6920ae38d802f0e8620ac5ee897505a2087a3bfc14300491c3e387870b0d3d0df6195837d10f51dc62c1857b105e3412300c8a1077d15b6326862286f70e041bd85d91f0e13ca1dcc0df0c4d0e861de82be86bb10942c742d985b2180216ac07700e6196a0f0c64b0c9e01e20ebc4f70ae241c20ccc5e10a2d05662c88573103502864408198809307843b78957014223e41dc89df04a20a2c00a81d707d6012412088d502b10906325864f191a0e820acc4ed0092220441381590b320b3441282d5002e19ec2b6862282b3363434f82250b0614ac38a9297133e23dc3bf82e502b101266c6869f07d6160c380872d0ea214ac4cf822511ee0d743b8807500ee2354276804906de09040f3834903260bbc40048d587d622040e3838b0b9e2284238477f80920dbc121477186ba1cb44408159061a0c1c03c8827038a173c00b415987d60564408435d87d62204325864f00f20c341078159264644640c990630126488c3f3926d0c59075e47c81e112ae02841dc89df04a20a2c44080150b061dbc279831907a2075c325864f232a01e418683a10e021cbc34f822506ba2f1a1d0c8811bf620944508ebc83af13cc05088f903c2255c1dc89df04a200542c1877f05160e942ed88e5082e0e843b884ed1dd6244c4cd89a70d7e30e42d185170cf2189c0eb8fbb19d231523a8c72f0ea1) (ReplayFast.packedGroup 6 0x119e3f8815088b701b4184875f08b60c24133806d001a01cc01787430e6a23242bd805106be1f145be82bf10ca105c23386050abe20bc33284d30382098c03c856309bb144c98844d388e20fbc26f44678e6a232402881c702e2160403c8ebb0b1a054428b445b80da149a184c00d0e86119c609885d09ba1d0c2338c1300da00bc039800d04ce113c028857b06be15f432980790612134c26f85790f8a216422d9031129d134e3a1802f08ce194c03c830909ba01cc0068267089e0144036857b06be20bc26988230af2162621d83f48afb18ac0e0877089bb1d0c2338c13005e01cc006826706be232403c81c10ee22172269cd050155119e26e874309a601d4036802f00e60034133844f06be15f4233882e8afb01b426e874300e600bc133800d089e1c0c411446789be119c42e457983c6338a26fc05121f21a9226ec74300da00bc039800d04ce113c302857b08da1942269c4d30ca201d43a1802f00e60034133844f09ba137c0368743005e01cc0068267089e153e30286651045137e3a183f11bb5137603686510e7202aa269c00d10ad113e43c84d918e6380c2c98c1287eb09f49d688a10c3e52d2133c04b00da14ac3a1826710f217cc30243938a322282133c06d00961d0c13383f106630afc159cead0af5099e0068859009506ce497860482a7368c04686c105f902366d186f90dee08ac2a7404b80da15ec3e2815300da09440d9862f00961c042278639001a01b4295808d0cf20662046c8190c45012e0d9862f00e61d0c0a981c700da0944295857b09e6099c02583e30f120aca025c62f00e61d0c0e3806d04a213cc006802f06be4274431886516fa198c15f90a10c8e176c0808237087e012c1f2863f1b121604024404b8d3210ac0cd87f3115a26dc025808d0b7e137a133c1b300e61d0c0a981c700da0944295857b09e622343c082671b121fb419889b7139e3b82133c62f04cd0bd684e886308fa21920d9c15300da0944295857b09e6176c01782370e8610fc0d985790afa0e4c44683f50f02211c43289e113c610bc21889cf1372022413f87ef12120bd403087bd0b110e4e036857b0e1a218c036857b09ba15f427982510bb6104c269899718563da42ac909d0726219226ec57900da09445be82bf00e61d0c0e3800d005e08dc21f835f0b0202ac0248d331a0a21944f18663085e10c44dc89a70112242426e945505ca0bd44c7828f0c9624543ad41b380da13cc12880730e86054c295857b001a00bc1af870d16fa0afc2ed8237087e458c02487810892160484e88630ce219bc0d9458b86120fb413e92888b03071c28588a10b020fb46104581838e07842a18513232a041403c4543a832005c33e86228a17146432f89888367458c3c4878701120b2c484819b05ea0f9428587f282bf241c4bd82f5010a021c33b415380da15ec279800d00e61d0c1af860502a6057c33586690366150684e82ca895b46fc37e41b380da094430286410e86003403684f304a218140178073087e0d7c0a9815f036615ec29585810bb608dc38691630f0e1e240cd8dd310ca278c4dc8736890746540a241b38cd61994331857b0f7e415c43085510eca1d9c28c851304d206cc24182bf00fa228425641b38bb618bc32286430c4e066c096807d0f1247ec15f415f8af614ac302858104a2176c320815f0d2e218c4c287cd0f9630ac7b488471b9a1fd20afcdd30c8a2ef20a9c55f0c0a09440d481b307ca374c0af815313b6248c49e8d7d057e1a5443188670f7e415c20b84710eca465427d86170a2506ce302857b020210fc293866b0cd242740d94527995a15ea26cc879274e217c1848d6e88270d3443243678eca08bc289807886c30524779807c85673624133c5771b3a1ab202ec5ef00b901b60178367001a01cc3a1835f00da2ba42fc88930bea178c56f88b5038e36546f8865902f201d41b041ed8ca21c0a036c0730e860d9c2fa8adf038e00bc421806d06be17e44498d951be2178c45a86591cca20f407fc58d02a101b61b38f011056316a006c073005e1d0c1af800d00da0c3c0be8c5b01fe18143a1802f00e601b41af800d061e05f449740ff83da1d0c017807300da13cc18c835f001a22341878fdf183e220426c8e1b038e05f4295876f1eea453435a8079034a1644404812518d2097c8bb80ff0cf2169435b87071f4d07b61af802f00e600340368743061e05f43de4187861e31dc43b818682fb014439d90b10566099a039c71b0cba13ca036c00d00da05f4295802f0e8617cc30281c703761d7c3d1807280db00bc0be800d0e8601b40dd8a0f0ebd06ee0e381bb0f6501b60be857b09e60034446876f082601b40559057102e11942d2876f011f13342ed85a30b52169c0c1852718be268c04786d313f607b43478dc088cb0c644b788c5117a3e9c4da898b134e1fbc6828b7d0da61dec3ac89fb1ede07b436f406d8e8600bc006817d0ebe15ec1af8b8100da150432984648a831814236c665195911960e08051020a118c35289291ffa175c313441382fa15ec006854086cb317c615886e82fb00341b38e65001a0d9c017874302fa17d456f81c7037721e426c87b70a8621ea0bec3670e86283c780410582863a040be80d50a360092039cd6f10f221ec082854300f10036006836700e606ec3c98f08837701cc00683672285))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ac5c08a9527220fdc64582c385860d0a0f7c5fd1551053e0e48b07012e07bc1e7883713a6266c4e6814f063a2df4575846f0b4a219435b83511b050c7654a81c99a8a053e2268b4716160f3c0e4814f189620dc4e689cb17121adc178caf914420c74190904705e107260f7809708de0724337917110cd07260e483cf22e22d1c0f780970d1a20dc4e989d51336229c23c87db011209fc48488df092a17f427781b500c24072277c44b217a111a24ac4f5044a038c6378c81179d0bc6270896e858708246b742afa35a35ba033c52f00cd07be0f780cb126107be06581b98f8a15ea065c0cb11650456289854a8197228c3e28ed6812f514c04b8219055d025e27f8097074a13348cd84070196351458440cba0ae0f3c92c80cb160e2b843a191791fb2218c62c89cd13a6045423e89a31372266c47d875905e20b0c37c40cba0ae07bc3a18ad701962dac2d281b883df1a3482b88651d16109c0068fd914da155424c81ee812f415c04b88a3055d025e27f809720ae0f3c8cd849509de160a24ad2590b9213343468495168a15f44e689d318be26e44cd86d10fda27643e3849908f601344a4895e8afb225441b4495892a228c58344959f160fdc20b906904d2096c4d289cf18a62fac5b581e716c106e64e689d318be268c24a89b90ef606e204bc219116500861fb8d6f0c9a1fdc04b802101ae0bba2b6c57b0ac71f14498454387ee150a27fc4ff0f5613fc62c857a8a87322c6b7827d1005149e1b68d5e89ff26fc21184fe8a2b19f400b44ff98b23dfa26ac1410c4d019e03387f2898b005c0a4862689771a343bc447f8f36142c326845b0a86144c8c944799c5211be33c864d080a189c28981432326498a22dc64d10b9104e4d188071c5e13ec20244078bf6160a202c6790ad90dee619885106f506e66828f8b0f8642440c881b885df0bbc0c98fd687f324643df89251e950f460999164876312bc1d843af8e0a2bd21bdc143077d0de6289836100490da656d866d075d06e61628be0829f107457c409784f206e4037801c804300847eb814f012e375c03743098a2a25e2156c40705590b6e1b492510bb1044e2ed82a500b2044c4a48cef0dfe1c5425d42d78b4a1d2402485db117a231c43689a712ee10b43ac832f0c76043a15cd11d057d0a360b3887504ce15fc12fc66320510976376869e82cf09742ec87cf0d7e19342d28d6f051a1d24024825f118e249c4d2875704b6140482082bf083a227c137867102cd0ad63838e1c84bf35bc3d6887507f235bc15f831b194213ca12ec25d04be2042133c52b08921c1c3a480490d7e1ef47d3425f84be1d24024825d09da099c63b84051dcd099e365869f10ea3e1c42f879113be0dec27983c7057e27a4224425f84ba1b2c029869f0b3221d43e7874900921afc2ed864d1ade31cc395830d0f5a169441289df0e02112412f87e705720b8416d82b703ce2fac4c58bf117b6231467b8cef0eae096c3c2847f0ba640c415f425f88921d24024857109e212449d48e2684bb21d43e786bf04ba304c390869f04ce14ac00285991ade097c18687ad0e022092133c8750d7e097460987210d3e1f3c38a825f10be1e942248f4d288e13ca12fc1c70c9a1b142d2838b09e60c64611425d838e3e92034c07700d2071c43d88790caa22c41f882bf038e1abc331857e80d31814034866504b901a63a4806910c509762bd86511a0a198c311853d0e06073e75b82be8313215c42d82b50c46189c5e891bc82d3164471e8be3050a05a41f7856b1fc21ac20b3c2bf0b0601243ac826d0eae176c19784ff06f20f2c78f8058815701e43438344811b192c0f091b7061a1e640c48476810b097412f873b00a901f6289876a80e718e46de406d80fa2dfa006c01f08c601b43a18267005e003478e852b0332007e184802f0e86099c187806d001a01cc1af80ab00b609441e881c7106a220470d83c7003e223408f92af0b2e16448ca80850cf21abc0f0864f1d4d021629587070d6e13cc15f806b132e3c5448c84170b920c642ed810102ce073c49388c705ae02143ed808c85af16bc2e4810105ae05fc959801685af0434152912d119e03ba0e7c4f3057e01ac4cb8f151232176c3a98a4d026609a404687690fb614741528479119e0434077912c82cf16c409a8c8e823f386c41a830f1de61f744a28681086a073c2ee8f5b242e047c16b87ff04bd007e70d8881038e0c3c397890f0e4e059c77989450076073c2ee8125003e13121e8c06d0c0a01b4184892e8743146c3b240ab80da0054055894e86cb269c49187570eb220542ab826d0b1d0d3626c81af835e386a055c06d04ce1d0c017830f06be02ac7048250815701b400a82670e86012405583090a5613cc006836508920d341e88604869b21941a68641108e30ac4cb929709aa31521b2c6bf0e0e0d944cb8413252d0c26017874304ce0c3c036800d00e60d7c39d85ef043e037454e881f03c608b4a0788d50b2a05448bb8767002a2df41d041518e76232403c81c102a1099e03683090ebe01b422d9057009202ac18482510af601cc01782670e860d7c6828735119201442938517105e1fec0e381711be241d403c8f3f02ee3ab42374527899a13cc18c85db053e18140e38df108ce05e426f429f8d7e41ec320866b0cd22784432910509c22664217829f18a9) (ReplayFast.packedGroup 6 0x3bc3a0416d9cd220cc4b740f18b321102020d1a107ee059c63b931d02de240200ec38d0cae40ba008c011003a010413340d591a203ba020c01d27e603c40b6804103721e5400e880f2746118c731872d1faa108c18c86e3093e17d49c38ac91aba237406a809d02e605d47a840f1802200741338247037205b4020801d074a48c4078424782da01040dc8795003a203c9d18463114a1cb488a8c8b100622ec3718247050a127c0b780c48083004400e804104a909861b693f284ab099c12a8665160a2cec56f85a506323ae41304041802200741338041003a0952130cd530bea1c1459d42558bea3de2020c32b00220074332866f0cda19c450a8b05167616941b684230e0a1adc41b9355139a272c4ea82cb054a317c009896f1712229c47488cf0006124c2fe917d0daa03bc843913d214500460dc816d0f2a01041308011003a0a3c692872f0fa6357410582550dc6127c7ea88dd028242cc158428f803a2292008c795002203c43968d5b0a264cac4b9861d055d010615387ab0082219a130c1b902da1e54164816d03721e541b082910d124ad46264041854e01042798319001a1eac224801d0c0a17642ed816d03721fa433186690cd6098435b8291057e20341e4831d124e24e41d584451a7e0b1c147877710810a463ca8361232640941584041854e1eac0dc816d00820d7c16d829110ce0986331826085231e547f189730ca6332a020c2a70f56219c153801d0c0a203c0dc816d05220afc22486b7007e1eac2ec85db0f2a198c34a86690cd6098418e8fe312e624e4329844b1a7e01e417287bf24660e8406b82ad00820d2218ec91b118e138487142c98ca20de2158c2610c4e0abe3298078854f007423185c927e60db421182af114a0c842fa8b3b0e0a354c9aa82a713950abe211816d03721e5443288670f7e198c1d090d30772194c1b342a79712411c3bc42918f2a0d841fb8c8b0786194c32893c4851b51c44e942678c0a19943d5886682db05b447c425f81ae0d1a10cc4e106a106e60dc886304be06e400e86050bb2086433186651a7e0afc13082670ca62632133d193043200742dd8dda84c319441cd41b98372097e00e93f30bea007475988a2845740bc32986511fc6376a110c421002d08660b6840683432c1445b8d5282db00742fa8e8282cf0fdc42c40cba32223bc3298c32812b318442a896e803f0e0c75f401d803a21d400f87ab012a1e54065885703421932065cca309e60c6400687950e92176443a84490d6e410415f83c9101a1a7c0b685a5118e20b4618837518720b244938c1504561d4c1d580cb194a04d4077829111fe2342065c66d0bc221b429587bf0b321cec40d4095803e007443a858302ce2ff400f8583003a005404a82bf007e032c28b82190b4a0a32065c03f02ce21d42d182b904be099a00fc01d0196007c10c82610343328c3ca887520822ffc42b82211ada06846b74261803a032c10c801f194600343ca887504c22c1c56b85a50d6e0c642fc896f15fe24642cc904112fe2ec4560873b0db2472c6b7803b2051098600e80cb0432007c651800d0f2a21d4820897f220e092c0068935139624ac41b80e1075e226417289a90a1d092e5c4939112760d5437a86f30de216941a9422190ea42ac1bb8d8a803f007400f87a5012a25fc43a85f910ca078e3df82cd2665007e92c801d0196086404a897f003e00340f18a0516122c1c5758ad70b4a3ba43e787050e7a262c486886d0ef62ea41158ecf0cde19c405241e3a20e003492c897f0b92078c41b85fd0b4a03841d7896f118a32a41e48919121a19bc338833727220324199421990ea062632686790311078e4e693910b4a17141dd40e18e0a2b82065c01d10ea032c3ca8ca301c241045ff88571ada35bc32682a703430ac421d876b09161472070c01d0196328c006879510ea038404a801d19462734630800d220e50bc4bf8c4b02da0da42d2841482db21d432690aa81c324ac41b874725f61c042cc805103ae206a065c01d019641043d2887525f60b343df93908197007497d859910ea007c00694510196038432680951f5e4f2a070c00d231621a4336866f141a16942118414819720dc04bc5e307390256820801c803f328c00ec56d003a25fc04a801f18b2513a00fc095003a13fc04b80cb003e1e6c39a8d5d03421f4c6d586e31ada214c1a0849f099205cc04e87231d5a4d8204ec0510495025627f8097003a007c4bf80f10e021cd416d883713962e2462c8980803f514c00ec09709fe007c3cd854301c24ffc110816d08fe00741578f50803b464c1fd84a3132a00746d2401f89fe032c04b809d003e025416d409d813a032c2e484ff099a415c8cd81e3140a2c2456b8c590d7e2dac3858319086227344e990330026266c2d387eb044e1bda0f1cd452335068642e8efb0dc9027627f80cb012e025482b821916122c2c9488ac0812b0fdc39a8b97041a0cfc0c98c43078631ac04a8c4d013a078c00b826103421774271873f1fae1b9a0e4c5e3231905b63cd87351b0a1aea065c0cb0af6145c3d581c91f16160c30780970f36176427f864d08b604547f1871d0e6a13240b68a230c4d04562c984a3022907263d58097080e183c23f40e18f361fe43b38d6f11c603847a8414f9f16105c1bd40978ada13fc04b814f03921d0c1af836b24a2)) (q (ReplayFast.packedGroup 6 0x3402e81af027d016e02093b92082441c00681af18fd01060c3806900820044076805b08023d443cd8bc9040e083c40784630716481c2f3853b0a8a0aba076c1870b0603b415f810f023a3adc2bd410f81da0a440208011197e01a2076c1870b0601043028069029e15ec08780ed06a501060c3804102ce0afc008805b0565059e020806900ba00440b3822b054e072c42789030ca60e2c7de82030426313a0b3c069030e0044020860500ba059c40784b907fe3ef45c0862b240a084a0b3c0110cca313c1c58963049901060c388170b0601242248069008215ec0e7805d0152004420081b303ce3ef41a183490326310c22a840905de059a0d9c6d3140e0b0a087c6651a0901060c3860500ba1a7c2ed8069023a010431885a50cca00fc15f82b9118e22f43eb87d512ee18dc31a810f0c2618542808135026601640f8821d03b9061e008806902570c7440740418022075443b804080d301a4008812b00d206cc30284f30632017434f800d0b0606ec2bd81870e3906ee0d9806909e60c64302814f023a0afc3328188836701a400881b30257016c09541b380d21124279805d0d3e511c2c141898312160a0c3cd390b4e16a402e869f0b06053c2bd909d0092250c472870f044a060c2f98997133e10c402c82a518c223dc0f488af19c23b4a0a7c01110ee1e940a7413f95c62af45248ad480d300440658877027e1e940a7818700ba398c52a88a500d22924564413f819604742fa813e835f16940f9871f0d7222a209fc5a515be0c6459d805d159207cc38f8a15001a004421f88430d6e2314376813f131624341d286d509321a9a0c4c0150d7e0b5a0c3c01110ee01745ff90ab1e16304a0a7cdb7002104fe1be806916762b2442281f30b4a1adc462898b121a3c9c7994069a26a229202ec14f002201a402e813f0d964bea08ec01110ee04720a7c01100d221dc02e8517027e179427681c7035e1c82034c06900ba00444ef846280d3017423180cb00ba145c0a78049089215ec2c187c1221a14ac0dd8068829f01741338462827f017423140698e8e0176008806910ee053c0c3805d027e4e8c0a7801100d221dc0c3805d027e06ca0a7c80f027f01a409f8011038e061c1a6413f80d200443658810823b23b43d68c77120632da047c8a108e501a6065801100d2023c302811d0086203a08ec0cb125d023e00889df00d20f3c065801110f2007440b8449008a415c2c180490af6172401085a5057e023c266803f05723e9c0dc8bb30cde19c423d826d062d023e295803f056901a6008806913be01a40088a0f01960f3c0348583102e415c024844909e615ec2ed800d0632104c48c8997027e360c6d1808f0a5606ec27680e7023a16940dc88c71f4e30e44d2849305261e1471781550dbe0b14436411d802221e40c4408f99a60ad44c5840517b63e02034c08f019604ac82b858300921814279857b00220c642f9852b0e6a203c1ca8069119201e40e083db02f2119a047c0cb0af6112409590570b06181408e852b102e012427983cf08da023c232412b819615ec302846d055a02f2090c38b0382036c09540ed80220e2c48587af03d9032e16e8011068209546a585f50196091c0068255159229144e9899b01d9032e2fa824702420b74113825500222cf419e88c912060a3c381814f0195091e1138121068e0b7412a824706650d1e3cd8011054e240c3288350848f00449d188c90e6a0d1a090c2551a9617d400682550242285456f8ac9110a0c6484e8a45233a274c4e5899b1712411c1528949067a13349478eb301d20a8a090c5f5001a048412a8b3d15be0c641234121844e1e6c00882dd04aa0cf4464873500a235743718121093e08545ad434792060d1a1a9c011080235444a08455077e064c0a18d7f1866240c381435187ea146432f434792ae3d42109d0d701ae084c03b876b0c56146a1a0c007067b09549d143339a4a2292113c22704aa352a113c22704aa4b62113c01105ba0954113800d063b001c9d142278bea089a158c6850561089e00882dd04aa089c003932e844f09545ad825516d2272c5c48adf1f220c6450a89d31336273438b85c90bf21adc4ec896f00261fac240822685bb095440742c98b4a18c46b142c39f161f0c20b833d17c1093600883f11b3e09320e5c01107e208ac15386530ca201e413e91ad078611540e5424d80222dfc8d6819304990ac64c884c4855f0e4424742ad854e00443298651170201e413e8588854f00441f8885d24c61dfc28c8761114240c2148d2f30cca0a3e5328af2837700442278a0f0375095600889df0022283c1e7801110f2496482b8255051e0034148883713a626e44cd82a7038e336443182ad0cc631cc35742a7a4b217f461e8aa285232d1c5a68acf288e2b92147c255002221e40108f7b051e0a9c1574255a4b20f3c0088255001a20dc4e68c5f056206ec148844f078e0fc416e910701290ac61588011055e17f42c28f8915690ac600888b90bf206ec2278b1a84ab0044200838905860952157c5fd154e3adc55a42ad8f8634147c58663082e1acc23985771d610a9e1c581c713e10a4600881bb09b10a3e5a68a49159d0086008887900423212022c0110c9a0112133ca0f0021008632b8011141e21e4010816684ab01140084247967e169481941b99b5a1d620b9c8cd0596) (ReplayFast.packedGroup 6 0x12e4408ef3103620742c8804a82c71a4408c83e110e104e618d8c1881731e1c31e8d2680cb2c14211856680c300445878a2915fa4f0418d83c91a7e3a7c625813911323bd422382c10eee241417b806100ca34f479880b882bf1d9c52e881d059e0c420a3c011258d03e60a2801681c32204a65803a818f105c6dd4087838a0102025c307002d0086008802100961d7a042c2cb0aa2155476d405b8b4a05b2025c02100960044809404b80220084025805b14322d2c5708b070e860f3c41b8c530f41016e010804b00220f3c7328743106e27344e98c5318be266c653805b010a35547d9408598563f0458590110d6e1fac2cf405b8e860212025c08722660044043805b0042012c0634087802200841e7805b087e1a34266800d106e031c4e689d314322d2c5a38c2b1372266c0458f691196500462c819b10c60644043846b08fa379c2f186fd0fe63ea4112815e810f021c7b78066818f0f3c41b89cd18be329c0428837139a30ac0458fc113962e244e9899b01c1021600883cf106e273462f8ca713a6266c744921510ca1f9443186b70322156c10c405b80223994010c00d00b6004404285d900420e6447c405b810a0084302892f002202142798021101e0c6421f82510c0a190422487e90d6e031c34f873b061e17bc0b38051072a2a742bc81e70ece0124041805b13c216dc4888338818f1adc13981f3072d025600892de810b003401092d900423c0400886b70e0a17d450a8b43106e27344e989cb1856266c5c48fc101161fac7b9874c8043003401040398022094479486d68043008422486b709e600e43de8085063203e2042c52b0bc2145c40886b709e6220418c81870d3e386c3908417078e025448c8085018e36c40bb83370cb2243446285a50cf2051c3164085a392038c1ab40398042112435b84f302e600e4384869f01f23c74042876f0b6a1b3c02d40f9802213cc12885d90c5203e419b883b121a16cc46240f98b8216dc7ff89a0810b004401084490e121a7c2cc86b709e609444408f1d061e06543b7874709da033c0be81e702c616942d986790d561acc60f81e1037e0aa40d783d3057e0ef422988a10866021423080f9046906be19b8c751099058e384869f0d6e058a0bec33918221b5a01cc01102e6166401084490d6e13cc128817d092216d42e185bf12de23144cb89db121a268419c85d903e61a7c2ba83b1007105f600881730b32008422486b709e609440be81870d3e1cec0288975032a13e42578629081e122420180950956265c2a38bab0ded06560b38f1c830f1adc0f98f331f2e262c2db88c482fb00440b98021089213cc12885db0e8e13b40678f970d3e05f42ec87ab04c905f62cc86b711023c742ba876f0f7e3e9c6a385a5095e19e401c85dd0d561acc661819526f105ce010831909e5059e187839502f9058e00884f304a223144ed890d029e18a442486cd0669053e4408f1d0ede01cc88286790c5e40a2058c647016103461f2864901a220ea016c3e516c6058c5e54021805a0084899408f828637741b04021802200b45a58a19011e16640a78701230e059c2fe8ab300a225d427c84bf198612ac0028547160e008448c8621003716dc00d402180222c1c5a58c2b00d600846238af523960ac20b3c02d2835053e0088b4b1432178c59285fd1566053c41b89cd18a630ac0358af50f422c1c4408bdd038e19e401d8cab078e129a08ec6790b3240a4356862711023e62016c08f005a143c087811d001a20da08ec9cd13a6272c4cd8b891856022c7e0850f18be329c070410f8022387a016c705011e04740168167029e043a0b3c0110d6e1c1451485c9029e040441b89cd13a6272c65e899b17121fac18c896f0b5210347c88172805b023c08e814f027e1c14016414f8e860df45ee8975043e0b4470d402d8b3220dc4e689d318a6317c615899b194e3f0401686b720221fac2cf85e311662b1444081c70aea2e44220413f80220dfa08ec08f001a1c14018810f906e27344e989cb18be30ac4cd8b89194e3f0404580e19f2221ca018c0110061032e2cc90290d6a384401d408f8dba004457080e124f62ba44fe800d106e4d544e689cb18a630ac8088b8918fe023c05486390b4a32ac83e82a10196429c076c6910231032e00889fd15d22b5c6a181a2815300342cc85c90d1a19e45ee82fb0816377443287790f7e411c1b39106811f00446158c5f15d203848da8ae1042e020c02ec5bf0da1016e462898b121a3c9c36b402d8e3e07cc14389cd18be30ac6308cbd1f82022c821831f023200b42b240458c46146c1dc404187de023a010c011160e2d2c10b8b78803b05244138fdd03c10046008804113be02a40658011008221e402d801d00ba15ec02285830d3e008415f85a526bd032e0208ca300b502a6020805b1946032a02dc0110082283c02d80cb089213cc02e80a9102e032c2bd805d0d3e160c548898b17b6012402089fb09f603b42d185a5080a145a076c05d04b9016e0088041141e016c2248817023a012427985a500ba110c34f405b823a0044020887900ba016c2fc8ac30b3217f455181c7000a31cc32b8d6f0e5631dc1868b910fce47a4239405b8082016c5a28a4920822bd2034c8a1002e06fc238405b80824104020801100b6071c0348af70852221c5ee87330cc61efc4364069a20e))) (q (q (ReplayFast.packedGroup 6 0x22ca08fc50b01e21d1a089c793011e19e4313864f03c20d9c13e87bf21ca0f1206ec0210136018407c80dd023e0cd408989d31336073411e9494839b07440e6433580c2026c08f81fd8e8e22045ee81c7000a19ec33e81e11182005a07cc7930a16228407c8ef3104e192c1a881e0823f018404d80210153095c054881081bb028439780dd232a193c3da8240815319e444081c71eb61abc2cb859103c246544508f3880c3026c346802100c213cc15f8177015214ac0cc821d09e60afc035899712320f4c18d868d0042172408f85830092005435f842910da07f427680cf066e244c1b2890c863b155c2c741fd8cf222040e386af03c22ec48718751061a1a7c10d83950d51047e01084f3057e02a4010879311020874279806b12320c6c408842917621a7c397906d072a047a0bbc21d00d624dc1e9831b0bb61764068861b083a34fc77a844718961f6c2b740a9843a0f4c18d82570152145c2c180490b461afc3d8868b13c2033c426817709d9018603092fb00c2026c01085990e5a07f404a927b19d60084a2f806b126e1d1c459841d1d3e34fc22286630f7e0b9417d91e28153220439685990f26012c4b581bf0cfa0c3405441fd83fa008212dc06b28bd07f644085990e8e2f7400286630c9e078443187b50f7e3bba054c1e10d6101863f4825b00c202a40fe86dc8607421c7c687c883fb1fa404d825b00c202a42e4868d03fa0cd444541fd8fd2096c03080a9004207f418f8aeb14020c7455f4061840e018411b82348153096c1818ad715aa02a48a18d3e81532b5404d833b157a1c4c00f8d4f139618bc5c4811d1cd602a219dc0210b3219e42fe8aa50a9a0bec25188dc866b4f2c0358919063625fc62590191f22163a181c25b060620dc19a82d506732bac00f8abe866b096c18188370042026c33c82d50b3217f47ea8aa705f62372181c9cd18a631840358c290f422baa12dc09b0042095c36e80210136095c08780210136095c12d88810cf20c0c19988370e02204444581c70d5e193c0f0830d08521ed46f04333939a274c035899b157e08f457b43038136008418187b50c9e07148a64303861e0084397809b110241b481a82e11c36204212bc8810cf240a412b864f0f69096e04d80210f26095c12d8ad515b21c4441b89cb171207f4153cd13157907f639781fc84b7008404d879304ae043c010809b0f26095c0fe8701106e2734035888a83fb1e4c0fe8ec084af220433c902912d60c340f042518e2607463888ac282a317b40ee4113906e095c2f681d081bb0c3c0508881232a0cec3da81c50b9e0102025c793009502de0488f910a723e4c13f409b8042026c69280dd043a13cc30282bf0c8202dc2ec82d11342160c024801513c61afc4328e9d10c6269c20b866304b61d5c13484fb077a094431140b7857e181423185f70be6177c18c852b0e5a0874320869f0bb6437c6e680b70b06012400a88e50d7e430c217910513c2169c2d48999022502de6e690df044a034421f86410fd20a9c47889191762432c217827f047622ac48288d1004e03bc3aa8f570b5202dc41d83c707c6054408c86650ffa218c37788c6854f1d2432086c90fd230ac49f884b078e05442d28665075905460a88335060e1a1206ec0dd013617d456f81ed142a2c1418e8ac8846b0b0c15340dd81361fa42fa8adf15921c4c41b89d3139623d44cd8b8915921c4c0f6843f0bfa17e494793551f2203f45d180dc843f08f455140dd84fe0be486a409b81ba026c0efc5d905a223e204dc09b004105463c98151078e465463e837903ce15143734151811e0cd474086830d0a0e9c45087df0979026e18786050e5e118c2f9880f0a560e5410f8a9d00a2077c11a809b02a2128c1f440dd81ba17d456f8b05142a07b400dc01b0185037623183330bea0ce4761802110ca105c06e42dd876e08a462a40dd861e1cbc9d1880f072a03742f7830301360b742ca8150867300843978793067103e60478da50ece1d941b383a1050614641f780f886730c3c9d1880f01ba17bc80b4335811e18b428c8600866717d456f81ed15e60c7e03589cd05aa20da18ec2250d350c5e57194930d8e2c2218ac539213609fa16ac06b12322df437890e28023004416a411f8022047a188c0110cb50b76008883085af004434e42d180220e62167c011117d05ee008817a858b004474441178022045a161c0111f3d0b060088fb2856b004418a42b380221e0a157c01107b10ab6008851e8553004420842a7802213a214ec01124cd0a460089308851f00443af428780224cea139c0112509099e008874a84cb00449e4425d80224f0212ac011110509460088e12849b0044514424780221a82115c01116a1089e008855e844700442a9421d80220942109c011161d081e0088ae883e7004455d41f180222d520f6c011168507a60088b1e83bb004459641d5802219820e5c011169506ee0088ad28367004457e41af8f1a223a086c10d02a621841aa4195811e0efc63588a10d0a061e28c862c82fb17fc01341778c5e0012081c705106e274c4cd90c9139a404435b8c5f185605cc4ea88a702ee040c2138a99044613ba0bbc7050d6e1fac864887301120f8448484eb16c505ce3c68849053a1b4a0b3c705106e274c4cd89cd02ce0f5c438416798560cb438286b70fd640443a6834b13ed) (ReplayFast.packedGroup 6 0x3444168073123e02dc02340a18f26472a043c08725f6021c01a802b0136028421a8811018f1a040df888101ea3d6c35781a70b2e05bc18840a1810e043c0438035013600844088881038e199c18384a712660f1c63c8f750e0218bc5b14087813600d40158021010e04fc030c09d00c1021e04d8021006a00ac043809b013a10d40108961037e1cb444081d1139a30ac655907d078e1dbc23982cd061a0a246cf81450422127c373408780c21cb402584cd1102021c0e889cd13a630ac4cd907d0ede078c79a8b27047a2b12043c88101423c741878575232a1ed43df80c710c90186396888105be01840438053007a03c48ca845d275d021e16f872d0b32220427b817109820c4400b8307010d03c64408bdd038e129c01d406185be2204050830f0aea0c440e28b91010d00d601587e9006a08742ed84f3057e0c6c03583d3123224dc03085d91a7e107439887db088a0a5c34889051ac20bda030c035057e13cc030802b013603c42958199037e220410e806b12320c6c34088111eb603d40a586af0b2e0c3c092831081e30afc10e84f300d6246418d8099013a145c2f284ed01e2052a01ac14f00c205fc015816d02ee0934103821304ba0c6c0d681e90e2220dc4e68c61124a39a466d8139055e39ac7d481d3026a00d20d6c177040e05b40a7821307920c6c12e824d00c200ac04d85a50bfa025418e81f30d02111422381bd01ea0bfc38981bb00a210dc0918db1034d05de0b6814f0056026c01086c90fd233ac0bb89fd15ae10740d68ad90e2220dc6a789cd13aa2a6431e8c2b114e0c0c15e41ad883a00842cc872d195634fc4f387bf2286229c3c98587088905de18f816d829e00ac1858ad4829f018404d814f0bc62b6c36e809d837e22042cc809c829f018404d814f063e043c18f81bf1102166404e813e829f06fc440888b0b32517c04ec6810d65018604d868d00c213cc15f81770042026c01584f3043a01ac48c83d3063618e40a5872f0139052e73d869e813b012c2c18049002a062435f8c9680c301840878061029618bc04d8021013a27f456a8ad90e22349c41b8d4f035a1dbc4e58ad715c62e244408ef3121e0a9a04ec061029618bc16a888a80c3027409f809d24f6027404d80210e5a1664346814f0bfa01820a7c72d00961d1c5ee86631b422fea04ec09b00421cb40a5802b029e093410381b3063616940b6821304ba0f2418e8447088a17f40d482e503e60bfc38981bb12ea014426084bf02e2005c1888179013a08b4100889685ff169418d8837179627340648e6d1cd21b0c17f849a82db1cb4025829116f9053e04d814b0c5e00ac0b68ad50b4a053c6758ad728622d8c69f89e10dde46ea0a7c0210b4a2b544fe872d0c5e012c57186bf035a1c4c55e9107029d06b641b8d2716c6274c1eb899b1cd606b20b6c16d05ab0f4c16a8b6285bb1cb464d416d80420c2c396804b02da20dc2fe8713154e2afc1ca803c82db27341998c2b15023c720a5c14b0056008436487e905ba05b44fe820715aa2b6456b8711083a20dc6a789cd13aa2a6431e82ad9856229c181909682db0b740a5802b062e093410981b304ba07a418d8711106e273449282ad07a23ea47358e9f0c2204d40b682a4862f052c18f888a85bb052c36e814b021e026c440814b0042222c0358811139a071c41b86af0e02198c025936c82970b7493d831705ba026c01587470202008439685990d1a01840a581b280c3008412d945f19d622cc49b8061083a40b43c98ef30b0d0c5e16e809b000a1d1a16ec09b0042166401582df062e081c56a8ad719d618e420e8e9f05ba00ca18bc02101360b7c015830b062e052e18d872d0b32084c12e83c90b4a0c7444c844705ca06a435686631b4208ac3c98ef302950c7649c8c53118e20dc3778d3e862f026c015802105be0c7c185c1b314022bac182c5a501850b7e2cc88811fe61aac0e2803b0f6a0c1c4b542dd8cc620e200ec435003907f6440864f07de173c16f40a9910202848ca872080c3517c035893711662fec20e8899088e34fc3eb8c4b05ca1a8c3df907323f500ae015821d0bb613cc05485d900c2145c2d180c280c300ac10e80a90c521764279806101361a3401085c90cf2044c2c18049002a1afc5bc80dd13c624dc4d38ef510ca218c3ab8425063902a6015806101360084054851712ba02a40fe420b8e2a1afc0e6c0dd132e29e206ecc2b1346211c3ab862f122900ae015927b0056018404d802101ba044c08fd1430816219206ec09b0042095c36e402b8136008406e802b027e22cc0e681d10e8e047c97d41cd98a611643d0411f8b321cb4078897500a219ec2b8817105f60c2c03c402b823e0374015814985220b0c432409199ba084a015c11f01ba00ac2fc84a88057008404d806101ba047c01588370bfa1c4c0488cdd143a006a048c72d0b3219e45548ac105f625d4028854d098212fc0b88d5700f218b410581490aba037a015c09b00c2037408f85c9074a1a344e68c2b0116275445389d31336268c6308c53231602441ee8b791b263bd401587790b1e0c5c43085570ab61afc6a68047060a1d72048c9cb23162734615808b1712274c4cd8a0516124c4c18c80911a6235347c2842b05ba046208fc09b0042018406e8113027e4bec08f81cd03a320dc2f187131589073662984590f42)) (q (ReplayFast.packedGroup 6 0x4d5413f895b120a0b2c4a982a513a6266c6d1849d017226e44e6893f000202a40fc863f0fe62d8c026815702a618640058504820b1e243f78299109100b60378027005e00a443e8f09106e000457189fd005a008408285c901d22af40508746820b31644318191106e274c4cd868d02462af49aa82250209048e0008ae30042028463f411f81fa09f40f0406f824601ba033c2cb05d2019a037c06f004e2dac4e68c61023e00bc346843f0f8a0c64743874f01d2022a08fc11f0247009c5b589cd185615647b48c610e1602e43e2919d10c619c418c93551d0e029208fc02f004e1724346843f0117316438587c510c606445b589cd18563da44e9899b13723184465808b063210bc743858f015208945d1406f804e08dc5b589cd18563da44e989b918c210fc465808b06323a1c054406b9ed2232c045819a805b01bc016802716d6096c4e6402d804e00bc0168b6b139a272c6158c6100d62e247b48c29157e1c2c08f85590172066c8838225270e432c0c68fa90a81047e5b589cd00d61c2c55f89d31336172434687c518b2218c0c88225213a04165d1858e805b009c11b8105220e10fc3858b6b017200b44e689d3185631844dc8f69185202a638587c5213a02a2082c2370b92009c017868d087e441c014870b16d600b44e689d3139630ac63089b917123da4614909d28063e443e2858f052a02a207ec82712fa005a050c395038e16043cf8fc903c20fbc0824047872a071c0234027805222e4080802915ca02841be876d13962e244e9899b11ea2b3c389843f044a03f49aa8f9117460a9417c88af048617e401340ff8cea10b443340a180523b5c0178021005222e41ca81c71efe011e39a80ff09bd00be02382cf008e00a438d80a1005e2b7c50a8b3f116e2b249478ab116d60c6407e89cd13a6272c0168c2b13362e241ac80e50f8a345c6d186c105fa07d43c388470a5a46a2017c43f0142180c01740a1808e226c0239239005208dc023871b087e17242fa8a151d662cfc45b886316d6316418c8191139a274c217802d185626e47b480a90f0e02e443f40478142011c103837d037600a43b689d3133607c418c89cb171208941ac80e30e1e0b1443186fd0cc633a414e40a1808e10fc080802f805e00a40508adf142a3acc59f88b715924a3c431876d18b20c6407e80e90322274c217802d13361bf45d1842b0172163a050c02901423c2443e8ae50bd2218c93c8c59023e274a050c0a10bd200bc014870f0eda1f1462c89d310c6047e4dc899b0cd219ac3e285ff0d26344439b82a5044a031e4a482a2814300bc0148acf0eda1c4c18c8225270e274c07e8431085e23d44cd8ba3054a0be4457817d0485011e0068237005210fc02382c503da07c43858c59014220da023cf01087e011c0148227001a0e5411b85f5142a3acc59f88b718b220dc18c842f082e27344e9802d185626e47b480a90a4605ac29740a983361a6417a87f28143274c43189b90d261cda04dc265010f31640f8406f80522b947568ad4808f3aa4014c00d005100d66158f6d203e21ca015c4bf1bc900a6015802909e600d42ec85db060a087201ac029006a00ac04d8021008e145c4ae87470e5a166428b85ab110213cc0028bdd038e02a40438435033e02842c18049002a0a2435f881b183e01ba050c4350e5a1e4c6d2841f0dce128c24f8482810f2f74002872d0a2e16ac3368881009618242c18049002a056435f87b5183e05bc436841700df0f0413483190371011e04d802909e600d4015802100c2204418c8047100e160c3c992d70cce10d40634047932e2464030852b063202a434f8bb10e2a29e420b8583018e1e4c96b8666805300a4043802b24f604fc45985a5188e27842f1891b141a1882014c0290dba00a4043802b008e043a014c09b00421cb42cc8029010e00ac0378235024600c2037c09b00421cb42cc8029010e00d401580a1023e01bc41f411f824631fa050c09b00421cb42cc8029010e00d4015811f07ba0284037863916c6030e2fe812480df1cb42cc8681037a03d435685dd002205ec061806f09c628ac37440a18e5a166409185a50bfa0282091c681037a03d402886ad0022030a08fc681056617f455481bd01ea1ab42ee8011018601442718ac10dc61c4c3b78d26818705c47e38122805300a436e80c30052021c01582350c7226fc1ee825116c5043657f8ac116121c441468fa0818700a4043802b0136011c10981e90e2220dc4e689d313962754630899b1712229c7d48d931c521a4415288df120a030c0f982131c523ea412682c3076a219c18c80e51cd20432061c213046e1a343f48101058613bc18c8ecd0369011e2d285f91412030c57f4029810e00d41d2802b005227f41038ad70c7216940238abd0e26007c5b18d27139a0f7c1f08965127e364c7d48e29016f058c16585330a52235c35e4047813600840148087008e047a014c087005600a405b41258e262a8a05bc0310b4a17f455480a193ea030a023c72d0b321e4c16e8ef323961d9440f80170ad2093c27b40298042026c0158087005208d4010809b0056021c01485a5008e20dc3898ac113f2030a023c639139a274c615899b134241f4560876f047a4e9416e8ef3136100a6396859912ea130400b80a1029218e40238029073e2812023c5a50186169458486bf0632) (ReplayFast.packedGroup 6 0x19ec05786248013002497d800b0012001c3a3404d81ae049a004c00b001201ac005804d00121c0400d878f04a2001c029806f05be1664025817109f202e418886e102f24c8a026c00b00120134035c5bd000e016e38588b8809b002c004801b0f1e094412b812a801317240458837139a272c5c4806b009a01dca01866f0642406473b8009054a321c072805a80ef002c0358837139a30ac045801b0f1e01bc03b805320fa02943b7881101732204396859912d60b3427b83071fcd02960258810813f002c0258079041e187425290632645012e396809d009501de41b804d0b920404004406b906e272c2e4808b00de1a34035403580ee3f24289915e8013272c5c489cd085200245be402f8686002a014d0b700f1009e77a84ba8037132c013802f12fe006c5838af5143231640338b470e02461c28785f51676002c2fe8ab3004625d200dc027005e006c2e48705106e27344e989cb18be30ac4cd8b89194e0cb4014803500d5006e4bf8a0115d61c1400d88370ba213d44e689d31532266c8228872804f17240d981cb004e1adc382868d064220dc4e689cb12de1694035402f8b9201bc346802f15ea286404f89cd13962e24014806a813f002c41b85fd0a1e001c559406b88520c845c48e252032312c035402f80de1adc382809f106e27344e989cb13362e243f5808b005e10a4178402f8e0a20dc4e68c5f194e40440b3802f042e029440880a9801619e444081c70716023435740a5801619e410b88810b32027406586b300ca11a4046408b8016222c2fe8007154d01be095800a80d7411c2c7406798b220dc6a789cd13aa2a6432382ac80cb1dbc10b8ef3104100be3828837139a317c35b8c2b02e6272c424917d07ae124c08c85b905b100a602681671f52505c190842921c600247348154804f06cc0e581ed04ca1c1441b89cd13962e24432901f0c06002200dc2d714022bd43f48102801b0cac005c029001615b4032868d001a009c00d80670bc600ba033cd45003500be00587430e1600bc045401b8016009c00680291442006c58540658052002c2b6802900161d0c00680270bea28540d08c5300c9009e005802900430b0c043400d801600a4811400b801a00a4005857b004e145c75d800b004e145c4ae800b09e600a42bd8027043a008414585830d7e145c2d185db043a0c6406887b1220a36844f086470cea19cc18a899c8043133400584f3005215ec013806f057e145c2d187c5051e008434685db043a029434f870f0632089484e80d1184621943618431015226dc4f08edd00d62bbc03340a99236266486580eb0df9029605481e1014a465403c814318d603f2052c79d022901be28b85db043a0c6c1e980ff1f362bbc1ea89e112221ec419b86c10d86032402c4027801600a42bd828f004213cc03780270d3e1c3c052852b0172087431c85a50f8a176c18c8225213a308c43286c10d8610c4656866f0596016403580c913c2259c4cc85c709a21bf205cc029001615ec3e2821d0cf20284145820b0b050296014800b0af6009c387869f00de1724147802109e6133405c87c50bb60874112909d10ca10c4656866f04920b2c4a580a500d502e6014800b0af61f1410e867901420a2c2c186bf01ba265c88440a1808e02841c9865e8143011c027c3ed1bb1009e037800b005215ec147802109e6087401384ed01420a2c2c188110d7e033c11b85c90f8a1a342ed821d087e013c33c831901ba034484d82451232265c4da83e301ce218c2c7916b0ab607e434c8c55120a191c11483b72209028627680a9008e2044027c5a5019e08dc3e2868d0bb6087421f84cd06320344656866f0ce2426c11d82a505962384457806b036e013c4f089db11a61484072810a808f19e44354027846e01bc2e4800b005215ec3e2828f00421a34279821d087e011c18c852b0e1a009c33c80a10516160c35f818301ba24644cb8439208e163c4314027843a176c2d28639195a19bc338870d0f8a427404482a50596242403589e113c6259c4cc89b902a6009c06484d70b8d02a63cf858a80df002c01483308043002c30287d10b9200a400580210af61c3c34f87c50c0a13cc2ed821d213a219421885f3044a1f1486f806f054a01ac4a480a593c226641514021801618143e8880f001618144978395001600a42bd87c5044e00844648b7d057e0294291807910ca070420b84d2814b002c10e85db09e600a42bd860500420c643e28b7d057e232439a84cd01a20e54320822710c6219403784170336134c3c483e303820a7c63e807904c6160c0f38dee80df373484e90df0595013621689f6805f18e42d28837233a27344e5896518562e24305806b213a3e44165402da33a02e4052400b801600c4014800b03e2081c016837d16d6272c5c489d3133606ec385824d058a218c331802f01d20772017c225095a432a016c021005a00a400581f10e16081c126802f058a01340ee800d16d63164431831913a6064421786730cda266c15280a1096e368c17e822b0b5a40ca026c00b004200bc023810e805b002c014809a801700340054027853607e43f9400b804e00bc346843f005201bc4fe887d106e3c240008c59139a274c4318c2b127e26e44cd8191005a02e48ce93551b460b2c152849d12a60414005819b1a2e18fc3608b630a0a055c30c400b906e)))) (q (q (q (ReplayFast.packedGroup 6 0xa600585990e5a19e417d8fd500510176005805d00362e5c2fa8ec480bb002c00d8009000e017431c8223172e4944396883716c6349c4e682a10ede259461585a50bea182c9f98f791c52108c33781b110ca29543df815e80bb002c1118b97009a1e4c037808f01ce042c06b82ab1de50136005872d1faa42dc82e80790286036c84c88008037006c087801b000e072c026811503763ec44e682550426040402e82c31896219c03e8e290cda364c35b84f50476004c06a407d800e04540dd8fb110ce198c43287bf0b32274c4cd82fb001606ec003821300120a1c27a806f1bba023c1d080e31769017604c801b800e013402e808124a220dc4e9899b139a006c048863916c6349c150913318be329c003807d137d0246040800724a220dc4e68c2b001203cc0488b6281e702040039251106e273462f80090c5e009410b9133110e16fc713405d809a01742668097800e49440809187125618e404b89cd13a6272c62980a30b92317c4cd8b89194e03cc5838acb044a38a49aa8fa908464054851823b064a0352079c00724a22d8c150893f12ca1e2c06c807d9c5201f206cc00d054200241d285d50b4a4d547d481a302c2055c33885c70c32029e05382ca812f001c31c9187039222cc22c892b1a4e2d8c1f089cd13a60a844cd8e2910e6506a012c0250015017600d804d000e494400491871256273462f8c2b00ba212c048c083078e022e0478c6b023e0f0a02ec00b0c5e0174012c08f00490176606821724b2017203ec3e110e5006e003804d230e494449589cd18be329c4ea88a713962e244e9899b27e6108c6548a991896006c2fa82ed16760894851818f0e99013603e810f00160024045807d071e014439d8599245625d404885a109f201e4244822b012a103c2a3906101e60132045c09900fb01f404b850f046e1fa4003808b137e44cc41b89cd18be329c081409780fa025c39d859900a213e44ba84891986002c39d838f00a2168491580790b3213e42a389750912001c0118b83116638cc0eb88370d5a108c40f89d503520b949ac4091800e0242012c02501fa144c06c41298cf2188a04bc023012d01be005808f00dd01f60038237003501be1428e8120ba1e5c03e401b8fd24fcc2fa8261142a040c59d40078036043c005800907d604e43ba812900de001c392813d25f604fc06886390bf204ac693413f80160fac3ba805707161234093413d80160e2c00483eb02720d1400c80d7121601bc0e3864b104e0c24450801706b6409a066c0cd144104e60058129000e04e2094c1290036015c005800907d64e8c97d81c7110201ac25380f50ccd04a6005800907160fac02188352745041600583eb0329022e0948b8280130024045897f020a0db4267408b801204f40458e42827b002c0458009000e3a62095c3711585049e00581c71176173409083b31f923cea07bc1271d560e1c07b408b825604d40878811025604d497d800900de04ac09a835f00ee04147bf8001110d01de005820d038e022c3ce86eb0a7e151425086ad04be00ec1409160806b002c01a80768257002c08280090256010c09cc5f9056904de2fe8116826b002c39a928a82570dcc08b412783760e1c0f94105820a049c5c18008824f0024093812986d64944011836d137d008e00589750e76008a093c2610011045610983830375042e3b2876702be144c28c859b2419041600580090216041408a8e42824b19ec28a4123801646dc12981d9251a0b842f54115800e4bea085c00b00de2204004835f020a390c00381c700ae04a407a8667060e11dc23a91b7082e14d47ba410580de00241af80eb23de03fe44085751e3a1efc43188650cc6105c46c902881d7002c0e38e1b106a03ac0d2843d236e165c3f08f7481d7002c3be883481d348a400540e78e5a366a072ce2900590376903800a81a33dfc3b98886819f18fc90140cd981e2e72060c00b07421d942898767019201e4154827b01820d22064c3a1027a4f940a040b9922e002a057c00b0c4e188c0c9813d0a26230a04dd0b70015021e098863b07960332033c837185a4b92013c00b0e5e131a00dc00700150026004802704ba021c00580270012084c00d8267193a0a4445140278016019c004897f004e006c04d80af079a0c84655824b13b5026e005801b001225fc057809b193a0532057c00b15d60c849c38f8d15823274584409b804e00245008339157e18e42d289cd18a61c4c5b18d2712ca0f7c1f08fa91c52364c0b1823b0ffa14cc46d88f3026d009e005802700cf00244bf84cf00361b2462c8af91442019c2de8713159e2e5c9b0405f88364212013c4cb001225fc04d868d0b9202bc02f80b9126a4e447c693130fb6359401340b997124e4498986f10a4e0eea057c09b001225fc00d8793014b19e42e4868d272238c462587bf0fb60e843b387650b1e144c28c817f002e466413b81e109aa01e202fc00900361b2441b89d313364f2c05286bf19e23e343f5805e814b4ef457b8b09143a019a04dc00912fe02bc389809b014a4eaa057d3a3001220dc4e58b8910160296005801b172e203a04dc00b0e22172c99988648013002404d800b001206cc00d878f03760264524822b0bf207a4025813e813317d40f6408b801601de8db8c1a80d74d4c00540358c9601d401a851300d63f24988406b8132) (ReplayFast.packedGroup 6 0x25404540978a261e7426e90610c5a142406f4095800e35140f7408b800e22e2042c0090042028403d407d821a0efc1de814327890116003936b008a20dc010807d106e02142fe80070be102164e9899b139a281458493130d7e33c43f584310431020600381ee80fb1fa44e68c2b0d92001c004806719560f1c0b18193077e17f40f7841700f9019e3c992d702be023c01280b305621a14316853b0219011641b8021001203f402280658bfa0192022c045004101964e9899b000e087c55a4045800e002440788110e8e018407c4021800e00840184025804a034c045402f882e31b2016cc6b024a189a010c02d00120e94022821724b20194010808100ce028c4958165139a274c62f8c2b134626e44cd8ca702e61b44298819b001a04644a89057283a4d740178525084e10945ef80851699020600380f680cb02040228217005a41fc0324081808a085c0168007101e20443a3811d0c5e390c0514045800e04dc0038747008a02040168007070a18e45b180a3054224ac4e68c5f194e274c4cd81ef07c200bc048c00723c10206004808f00f6011c0699024808b00b40228065800e390c495404580120314016807b01c222040228027000e27346158847010202742cc8ef3002e0194359816908c211a405f4081800e204203dc007101d01160048639020900be7148872805b001c09b802d046e001c3f4836b2586273462f8ca7000e07bc2fe8103156500b60148007101e20442fe80ff022d009e2198283029d00865a380011689006e338843110cd001e013800700360082013c027000e00b42f18d45160100b6013801b1dad009e016801b004e16f40a98062804f002400d8121005a009c003804524a2349c41b862f139a30ac42483c70c7219e401781290c4e091c357853d0286052c03c811b01760362022c027005a001c0ac8153078e21248ea89be804f006c013804500c71c2c27240458bf20024003801b024200b43b7802f0202009c928863916c620dc2d289cd12ca182c4ea88a7127e0a8434680450f0e018c1f0823911c2024417580e4808b00b43648080804f002400d802d0ede009c04a81530296047c37584a12656035c83080d0805f19e4123802f0c960784086814b0176096408a819d022209e42ee86eb0912035a017c6790252189c41386af0d56050c29b8561021a052c03c8017023602ec13a813d056d00b6022802d00360f3c0038639016d00b6022802f099a00b404b402f80363dfc3c09132805b011400d8639001209cc3b783cf0242001c94a84231aa60db454c89cd16c6317c1e382a1019a38a443287bf21a600bc7bf909d005900be01382730272035401790ed01ae026403d40458012001c00d812102ce0f3c02280b79a4e0db41604045803604841e78007048e19e4004862f0252209c35786ab038633f429b8561021a01e400b8275077a271c90d82d3099e354c4e9899b02d601141809252808b011405b920082d7009c04c913e82cf1dbc139804704fa034c4014121800e006c9f9842323722192005c121001502ae055800a811b0234005406d80da002a0b1c33f0015057e64e800a82b31dd400541559122002a0a9cb97001505460cb800a80330064005414fa04e002a0a6c4850015052e485800a8293079400541478f1e002a0a2c5e70015050645d800a81af035c00540438086002a09fc8c3001502fe05f800a81f703ec005413d98f6002a09dc889001504e6915800a801b00342ea4037806e002a095c1d90015047e86e800a822b4d240054113a36e002a087c00d09cd043682e800a8217422400540fd9b1a002a079cb7f001503be00681fa81b700340fb40d98692002a06ac3450015034e1f9800a818b0fac00540bb841e002a05bc20300150266104800a812b0834005404d83fe002a014c3890015009e1c7800a803f0e2c005401b809a007c0a3804d0052006c01381bb000e084c08085c91c52364c7d4823b11a20b0c27a9387064a03ba00fc0090036009c02681bb0e26026400382130b32025400f89d313360a1c3c9805c8053026402680090036009c0dd800704261c4c00f89d3133600a40f48151004e044c14340298052132a04cc04d013102ce111808f25ae042c40186850ec618b2026c04d0036009c12880b30036009c36487e9000e4944040c5f9010102ce02692fb0012013400d8027000e02cc05b88650f7e38b41178046816f1a34928883713a6266c2e48009082e02dca49918b021a4afc05d819106b902de0478fdd008d02ce02693a2812306d40c281811e310176005872d172e22ec118809b1faa039c4448ef300f204ec062404d8016006c5cb8009009a001c048805d0b321cb443287bf01361c4ca44409b80161e4c96b88bb192501f600686390b4a00241d289cd18a62594615893f0c1641f465590a71c520a8403e4091884636fa026c00b000e006c5cb9251009a133436487e90103003441b89cd127e30ac4b28c53020200241d285a50c72182c83e8cab0542018c71490a700de01f662581b10f921ff429985290b8e335c05980d280df20dc4e68c2b214e38a483e8cab0542169431c89650c1624fc00483a5084a3ea405b4063801a2734615907d19560a842d2863912ca182c49f8c5300120e9406c81a326aa3ea40318671059624b41f3404d80ba002400d872d01360134012c1e10049)) (q (ReplayFast.packedGroup 6 0x176415f841d0022145c30780010022004c34f800500421122008c001000e004c34f80050bb2007427683811b26004434682bf083a0f342e48d6100fe246448d8c2b124a24e461d8d7d00be18343bc401d8002004c008868d057e0014080801c8043001c00480010a2e168c38486b7016217646c982bf001a1d2401088131d3e30ec3ec867513c2278c4ed82490f620bcc4ac832908be01642838493090d0086000800700121c2435b80b10a2e364c2e8864903363a7c33a86730595007600380010bb21a7c6c9841d079a0b6c6b088a31232246c3ec8925127208146be401380020afc00285d908921adc00984ed003a1f8c28b401d8002001c002801306d6176415f8449046e13b400e80110d1a10741e685c91c624d54010862f102600cc3ec81ab0b1d008600080070cf2176415f800d083a189c09691f90ede029200ec007001200042ec82bf083a0f3435b88290c7216946558329064e204c74f89e113ce1f643ed867112ce229c04382a50596016447581af092600e42e380db02120a5a009c001000e002400285d9057e10741e684490d6e004c28b85a3007e01c441187b113b619d43398927212e429c1d59391035e0b1c16540138002001c008868d000a176415f800d079a112435b85c9007e20a433c801326aa38c400e862f102630ec3ec89db0b1e248c0c58d7c803b00040038679057e17644be81290c4e42b428d812d0bba08548fc80f5009a1dbc77980c08027166439d897500a213e4244840f1986188a008c001000a176415f82d1001b000420c40058002001400688810026007428b866d002200544a680c5003e071c1fe84708023000428b85e10a561d1c0138599018a220400f8e0317ba01a400885730ad638ec03a814c803b00040028449001a004c00e869f0e120084295802d0b0601249d48496805b204406280e1004e220400f8f5b0b2201a2010c001000e00242d284490d3e1c2406283a50d6e166404e80f100a600842c18049002a29e461189970646317c4d18f411c561d64248849309e2000c26088fd04e2005a010c09d0b320314440802701c2032c00b86b3002213040e280790a8a34ba00ec001018a2204095872102aa071427688a11022248433f802911023c7423090290f76042a009c001000e002400284490d6e0afc31c85a500261a7c384801d0a2e19b401f807105721ec44c587d90fb625dc7a0919f0e523c6200ec00100261a7c00285a5057e003422486b7007e10a4112896f0e7a24641af836f225a13b4071803d00ae01aa009c005001a00a444080eb0026198c40885751e3a40a42a481228027000400380090b4a112435b803f118e25dc31c82bf05723c643df87d90fb604c40998575059614ac0d7870717d1003600380090002001421f84490fd21814319866500260e9406285f30592276c4c190c3025e32ac3c6800d02ba1a5c9aa8dcd0b39004e000854f0009003e00a8862800b0004003800908921adc00e8005004a160c024801500421a7c3848a79132e317c4d1801317a638ac3ab875903d6124c134800f029e256420b852510d900860008025002a01242c180c511021124014830f02561c840aa900b038a228409280210a2e4434295873b1e3a32bc17786230c9604fa010c001000e112435b80210a561ef402a87071c56262c5f88bdb19e21d5c10d84fb006e078409440218052220478e802120510016000801d1102112435b82bf007e10a4016869f0e12089401785170b4625bc611873d132e00541af836f0df6023427684b5000a14aa017c001044a11243848429005e160c024801514f22f1c4cb835f06de317c2768497007a14aa017c00108921c2421486b7015213b41b1891d1336345c3df88111102166406593c703c100b600082bf085200fc22486b7046e00b42c18049002a00bc28b87b10b46269403881b910da1d5c4c5826b04de09b433986db11d2254c06d8dc10dad00be0008007001200b400a80490b0600a401f801d08921adc0758679005e14ac3de80550e0e442c0a88fa71c5612cc25885a913162fc45ed8cf11b461d5c10d82fd006e25540f0850305ce4bb2017c679110215d4814864b024500b6000801d005a145c3a3800100862572016c8810052023407586790c4e0e6c05792f102260352010c0fb03c1007600080070c0a00743208001018a0084047810501e600bc28b40218002001c2c18049002a020c7c689e3082e2a3200ec0010c0a112415f803f005a1334010869f0e120072016c001125d0086021880e803b001c000800908921adc05893550852407c86f886704fe09244a5801d13c2266446384e1142e31ba00ec001000e00242248f6b065a0462004c0010bb5001e10e800180120004003805a80130024000800701850026010815f0012001c3a24009800e0004010800901fa0944031807b003a01843a3401d801203140008701000e007401887b50172039c12080df005900c60e281fc8043000438280908003001c01880010042001c1b58007001203f4721400180de011441b802100124d7400080fd00c90006a49800122e1011e050804701a609f45188cfe80df132c0228085012a022c040806f18b102560428045106e273449f8c2b12ca00241d2843f0c721694655907d0c16022c465919d021e05840ab85f90b8e333c62c909d0862029a042c045010a) (ReplayFast.packedGroup 5 0x2c3c9815f001a000c39685991faa039c0a0805d021a01e41d18148801b00040ef80038002000c28b895d0006001400687a70f520092006c0010022003400a8e9d0c0a00140018881059a25ac1448307002e15cc5ee87468007000400480070022003402480151d3a18142c186bf000a051c34f86390b4a002c1d286c900c214ac38a8225184629e41918325132e267c4b28c2b134623dc42687590eae0a4c27e8501016a000c17185c711fa239c26d82bb01de08fa006c00b018a00140118881001a3bcc0df880518c61aca006c881004e1e4c0628765045e01b404988a108ae11442c8850d0155002e00080070022001415f8639001617640068c3b02be27845dd869e8017000415f80110016145c336802d007e0622016c0010016145c4ae800500161cb47ea8141004b03743a3400b8002001c00480110b4a0afc00585830092005435f803f00e20ae446389db0ce22694067832e8017000400281470d3e004415f8023009600fc02b82251022001c44086390b4a071c00580250cc61abc7ad85970621008e0008022804b001c00484291102007c0e3806b01c603d489686671232246c183896f08ee0f1c0ed40238c0a24bc3968fd50282037440740118996000400280110046019c47c4023800200442ec82bf001a001c00080110bb20afc20e83cd000a1e4c0af869f007e35841fc88648023001c0008005028e1a7c00880c5020a160c02480150d7e0084302867904ae082c2954021800e430c43289e3082e269c88f401180020afc00889468027002400386bf0c82430c43289e3134e1d6486f826f07520d3c20691048023000415f8b7d000a1e4c3df87650a32144c00886790152027c32780c90c4d0046407801f01d1001600080050bb2004c00880011386145a00ec0070012191c324819a802700040038009000a176422486b7002613b400880210d3e1c242e88d93070218e40588423003a03b2010c011002600143f48001046e13b42ec84490d6e0dac3d58ca90ce219bc9aa8007001218e400e85a5054a02241658909035e01cc83e800313c2279c2498967114e171c08384ee803b02b400340138002002400380050bb2112435b80130d1a008434f87090ba2364c05880110b4a18e416d87ab11461f6400e87bd195219c4165815b0335007600081010b9213346548671054a25c430340118002004c00880050f560072010c0010026004400285d9046e1eac00e8ca90ce219bc0118001000e112435b852b0f7a1c1c9aa82a5059623ac010946520f9008600480070f1a06bc85383e113c220a44e7832301b62fb200ec001004a2392009c001000a077a008c001000a))) (q (q (ReplayFast.packedGroup 4 0x9c113868505620c4c04b81d502ea05bc0c38040801b0004001828f01fa002429585f3006a1812004c0030002001400387c5051e003400485830d7e004434f870f002729e44318999098500460018001000e0a2c07e803f00e500260008005001a1f14004800f9e6a145a004c00500060004003828f026a1a7c112870f001a13343e285c9001241f4431886513c219bc338842f1332031c1524009800e00140008003001e0a3c09a800d0f8a1dbc3c487870016009c008805310ca002420b84a30b2601b46bb84f08013001400487c5213a3ea4432801b082e0b2c027907703350046062801f0032052c0a28511005500360018001051e003c26580010cf200340088583026a001400080070d7e1f1434f870f039900460028001008e02f2006c0050006001c00087c50516011c006400f800a00043e286051d3a0004302800f000a000c00380010f8a0a2c2c186bf00260afc0628020801f001400080030f8a0a3c43188650cc6105c21482bf012e01f2006c001129d002e00080bd000b000c000857a8007000400280110016000c00680150a2e19b4007800112ba057c396859901361efc79a40158002000c47c8001001a000c00580050f26057c96b82330f5604ec00a80171a921d9200bd0ad2656204401d85dd01ea088410a4015800a) (ReplayFast.packedGroup 2 0x3424680570be61814408801f024d003600080290be61784302851700ee25b2005c0010006001c00280090a561c343e2800b0516160c006869f10c629e44cb8999185626dc9ae909d1dba1fb4699801d08f900360018001000a002c2c1828f01fa073a005c4cb0002000c006828f001212340a0800b0142)) (q (ReplayFast.packedGroup 1 0x158c0018001000a001c14787c5001214ac386800b001a160c00780fd00261a7a007c0011f1e0afa006c0050002002c3e2800f0006000414780090a56) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465320 : (runProg 6 (evenMask 217) (s2465320,get4 s2465320 0) p2465320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h42 h44 h51 h58 h61 h63 h64 h106 h123 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465320 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2892,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z3911,Z875,Z875⟩,Z1520,(R u44 Z2241 44)⟩,⟨⟨(R u7 Z292 7),Z3310,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z3992,Z1043,Z1043⟩,(R u1 Z1655 1),Z2415⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,⟨Z1193,Z4092,Z1193,Z1193⟩,Z1869,Z2647⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,Z2028,Z2764⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z903 27),Z3931,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1540 27),Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3333,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,Z2470⟩,⟨⟨Z574,Z3579,Z574,Z574⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4123,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1902 u69 69),Z2663⟩,⟨⟨(R u71 Z729 71),Z3801,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u91 91),Z2063,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z3952,Z975,Z975⟩,Z1589,(R u42 Z2341 42)⟩,⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z613,Z3633,Z613,Z613⟩,⟨Z1312,Z4144,Z1312,Z1312⟩,(R u70 Z1946 70),(R Z2695 u115 115)⟩,⟨⟨Z777,Z3837,Z777,Z777⟩,(R Z1478 u125 125),(R u44 (R u42 Z2130 42) 44),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u63 Z3231 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3972,Z1000,Z1000⟩,Z1626,(R Z2381 u106 106)⟩,⟨⟨(R Z473 u106 106),Z3472,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2586⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1376 27),(R u71 Z1988 71),Z2736⟩,⟨⟨(R u65 Z824 65),Z3876,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R u44 (R u42 Z2225 42) 44),(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2897,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3915,Z882,Z882⟩,Z1526,Z2276⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3314 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z3998,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R Z2433 u127 127)⟩,⟨⟨(R u44 Z543 44),Z3550,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1200,Z4097,Z1200,Z1200⟩,Z1879,(R u51 Z2651 51)⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,Z2038,Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3935,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u63 (R u27 Z1547 27) 63),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3341,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4019,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u106 106),Z2481⟩,⟨⟨(R Z578 u108 108),Z3596,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1235 57),Z4128,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2667⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,Z1439,(R u57 (R u42 Z2074 42) 57),Z2792⟩⟩,⟨⟨⟨Z161,(R (R (R Z3180 u58 58) u61 61) u64 64),Z161,Z161⟩,⟨Z981,Z3956,Z981,Z981⟩,(R Z1611 u64 64),(R u42 Z2348 42)⟩,⟨⟨(R u42 Z431 42),Z3390,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1797 u115 115),Z2541⟩,⟨⟨Z622,Z3645,Z622,Z622⟩,⟨(R (R Z1320 u89 89) u122 122),Z4150,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨Z786,Z3854,Z786,Z786⟩,Z1482,Z2170,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3976,Z1004,Z1004⟩,Z1630,(R u63 Z2390 63)⟩,⟨⟨(R u27 Z484 27),Z3489,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1170,Z4061,Z1170,Z1170⟩,Z1837,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3713,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1380 27),(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1505,(R u44 Z2229 44),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1531,Z2289⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2437⟩,⟨⟨Z556,Z3566,Z556,Z556⟩,⟨Z1210,Z4103,Z1210,Z1210⟩,Z1884,(R u51 Z2655 51)⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2045,Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u123 (R (R Z3050 u91 91) u115 115) 123) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z948 u91 91) u115 115),Z3942,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u63 (R u27 Z1553 27) 63),(R u42 Z2330 42)⟩,⟨⟨(R u1 Z370 1),Z3357,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4024,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1749 51),Z2485⟩,⟨⟨Z590,Z3603,Z590,Z590⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R u6 Z1923 6),Z2687⟩,⟨⟨Z758,Z3823,Z758,Z758⟩,(R Z1453 u61 61),(R u57 Z2083 57),Z2797⟩⟩,⟨⟨⟨Z187,Z3199,Z187,Z187⟩,⟨Z990,Z3962,Z990,Z990⟩,Z1618,Z2363⟩,⟨⟨(R u42 Z440 42),Z3427,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1801 44),(R Z2562 u58 58)⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,⟨(R u27 Z1333 27),Z4160,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1965 7),Z2707⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2188,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3302,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R u63 Z2398 63)⟩,⟨⟨Z501,Z3509,Z501,Z501⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,(R Z1847 u108 108),(R u51 Z2601 51)⟩,⟨⟨(R u70 Z670 70),Z3727,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1384 27),(R u71 Z2003 71),Z2754⟩,⟨⟨Z858,Z3901,Z858,Z858⟩,Z1511,(R u44 Z2233 44),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2905,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3925,Z897,Z897⟩,(R u27 Z1535 27),(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4008,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1710 42),Z2463⟩,⟨⟨Z564,Z3574,Z564,Z564⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4108,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1892,Z2659⟩,⟨⟨(R u71 Z721 71),Z3787,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,Z2054,Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 Z3083 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3946,Z952,Z952⟩,(R (R Z1583 u91 91) u127 127),(R u42 Z2335 42)⟩,⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4029,Z1110,Z1110⟩,(R u51 Z1763 51),(R u57 Z2493 57)⟩,⟨⟨(R Z602 u5 5),Z3616,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4138,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),Z2691⟩,⟨⟨Z769,Z3829,Z769,Z769⟩,Z1462,(R u42 Z2122 42),Z2803⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3206 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z3966,Z995,Z995⟩,Z1622,(R Z2376 u106 106)⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u71 Z1150 71),Z4051,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3670,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1974 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3868,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1492,(R u123 Z2215 123),(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3306,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3988,Z1035,Z1035⟩,Z1640,Z2409⟩,⟨⟨(R Z521 u91 91),Z3517,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1187,Z4086,Z1187,Z1187⟩,(R Z1851 u108 108),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3750,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,Z2017,Z2759⟩,⟨⟨Z868,Z3905,Z868,Z868⟩,Z1516,(R u44 (R u42 Z2237 42) 44),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2893,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,Z3912,Z876,Z876⟩,Z1522,(R u44 Z2242 44)⟩,⟨⟨(R u7 Z294 7),(R Z3311 u127 127),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z3995,Z1045,Z1045⟩,(R u1 Z1658 1),Z2419⟩,⟨⟨(R u44 Z531 44),Z3525,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1194,Z4093,Z1194,Z1194⟩,(R Z1874 u5 5),(R u51 Z2648 51)⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,Z2033,Z2765⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z905 51),Z3932,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 (R u27 Z1541 27) 63),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3335,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2471⟩,⟨⟨(R Z575 u108 108),Z3589,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4124,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1905,Z2664⟩,⟨⟨(R u71 Z730 71),Z3803,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u91 91),(R u57 (R u42 Z2067 42) 57),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z3953,Z976,Z976⟩,Z1601,Z2343⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z616,Z3635,Z616,Z616⟩,⟨(R (R Z1317 u89 89) u122 122),Z4145,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1947 70),(R Z2696 u115 115)⟩,⟨⟨Z778,Z3839,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u42 Z2132 42) 44),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3973,Z1001,Z1001⟩,Z1627,Z2382⟩,⟨⟨Z474,Z3473,Z474,Z474⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,Z1829,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1377 27),(R u71 Z1991 71),Z2742⟩,⟨⟨(R u65 Z830 65),Z3877,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R u44 (R u42 Z2226 42) 44),(R (R Z2854 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2898,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3916,Z884,Z884⟩,Z1528,Z2278⟩,⟨⟨(R u71 Z301 71),(R Z3315 u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1055 u69 69),Z3999,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R Z2434 u127 127)⟩,⟨⟨Z548,Z3551,Z548,Z548⟩,⟨Z1202,Z4098,Z1202,Z1202⟩,Z1880,(R u51 Z2652 51)⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,Z2039,Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3936,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u63 Z1549 63),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3351,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4020,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u106 106),(R Z2482 u108 108)⟩,⟨⟨(R Z579 u108 108),Z3598,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u6 Z1918 6),Z2684⟩,⟨⟨Z745,Z3811,Z745,Z745⟩,(R Z1450 u61 61),(R u57 Z2076 57),Z2793⟩⟩,⟨⟨⟨Z162,(R (R (R Z3181 u58 58) u61 61) u64 64),Z162,Z162⟩,⟨Z985,Z3959,Z985,Z985⟩,(R Z1612 u64 64),Z2357⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1798 u115 115),Z2548⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2701⟩,⟨⟨Z787,Z3858,Z787,Z787⟩,Z1484,(R u44 Z2177 44),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3979,Z1013,Z1013⟩,Z1633,(R u63 Z2392 63)⟩,⟨⟨(R u27 Z490 27),Z3491,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1172,Z4077,Z1172,Z1172⟩,Z1841,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3718,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1381 27),(R u71 Z1999 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z849,Z3895,Z849,Z849⟩,Z1508,(R u44 Z2230 44),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2902,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3922,Z894,Z894⟩,Z1532,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z4005,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1701 42),(R u44 Z2440 44)⟩,⟨⟨Z558,Z3568,Z558,Z558⟩,⟨Z1212,Z4104,Z1212,Z1212⟩,Z1886,(R u51 Z2656 51)⟩,⟨⟨(R u71 Z714 71),Z3783,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2048,Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z949 u91 91) u115 115),Z3943,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1562,Z2332⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1752 51),(R Z2486 u108 108)⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨Z1283,Z4135,Z1283,Z1283⟩,(R u6 Z1924 6),Z2688⟩,⟨⟨Z760,Z3826,Z760,Z760⟩,(R Z1454 u61 61),(R u44 (R u42 Z2118 42) 44),Z2800⟩⟩,⟨⟨⟨Z188,Z3200,Z188,Z188⟩,⟨Z992,Z3963,Z992,Z992⟩,Z1619,Z2365⟩,⟨⟨Z442,Z3434,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1804 44),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1336 27),Z4162,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1967 7),Z2712⟩,⟨⟨(R u1 Z798 1),Z3862,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R Z2196 u59 59),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R u63 Z2399 63)⟩,⟨⟨Z504,Z3510,Z504,Z504⟩,⟨Z1181,Z4082,Z1181,Z1181⟩,Z1848,(R u51 Z2607 51)⟩,⟨⟨(R u70 Z673 70),Z3733,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1385 27),(R u71 Z2004 71),Z2755⟩,⟨⟨Z860,Z3902,Z860,Z860⟩,Z1512,(R u44 (R u42 Z2234 42) 44),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2906,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3926,Z898,Z898⟩,Z1537,Z2304⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1716,Z2464⟩,⟨⟨Z565,Z3575,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1895,Z2660⟩,⟨⟨(R u71 Z723 71),Z3789,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2059,Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 Z3085 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3947,Z972,Z972⟩,(R (R Z1585 u91 91) u127 127),(R u42 Z2336 42)⟩,⟨⟨(R u1 Z385 1),Z3378,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1113 7),Z4030,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4140,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),Z2692⟩,⟨⟨Z771,Z3830,Z771,Z771⟩,Z1468,(R u42 Z2124 42),Z2804⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3207 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z3969,Z996,Z996⟩,Z1623,(R Z2377 u106 106)⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4053,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1814 44),Z2579⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1976 7),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3873,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R u123 Z2216 123),(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3307,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R Z524 u91 91),Z3519,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1189,Z4087,Z1189,Z1189⟩,Z1852,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3752,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,Z2019,Z2760⟩,⟨⟨Z870,Z3906,Z870,Z870⟩,Z1517,(R u44 (R u42 Z2238 42) 44),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2895,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z3913,Z878,Z878⟩,Z1523,(R u44 Z2243 44)⟩,⟨⟨(R u7 Z295 7),(R Z3312 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z3996,Z1048,Z1048⟩,(R u1 Z1659 1),Z2421⟩,⟨⟨(R u44 Z534 44),Z3545,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1196,Z4094,Z1196,Z1196⟩,(R Z1875 u5 5),(R u51 Z2649 51)⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,Z2034,Z2766⟩⟩,⟨⟨⟨Z35,Z2911,Z35,Z35⟩,⟨(R u51 (R u27 Z907 27) 51),Z3933,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u63 Z1543 63),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3337,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u106 106),Z2475⟩,⟨⟨(R Z576 u108 108),Z3591,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4125,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1912 6),Z2665⟩,⟨⟨(R u71 Z732 71),Z3805,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R u57 (R u42 Z2070 42) 57),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3954,Z977,Z977⟩,(R Z1609 u64 64),Z2345⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3386,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1795 u115 115),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3642,Z618,Z618⟩,⟨(R (R Z1318 u89 89) u122 122),Z4148,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1949 70),(R Z2697 u115 115)⟩,⟨⟨Z781,Z3840,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2135 42),(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3974,Z1002,Z1002⟩,Z1628,(R u63 Z2385 63)⟩,⟨⟨(R u27 Z477 27),Z3483,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1831,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1378 27),(R u71 Z1993 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3878,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R u44 (R u42 Z2227 42) 44),(R (R Z2857 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2899,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3919,Z886,Z886⟩,Z1529,Z2283⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,⟨Z1204,Z4099,Z1204,Z1204⟩,Z1881,(R u51 Z2653 51)⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1414,Z2042,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z3939,Z925,Z925⟩,(R u63 Z1550 63),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3352,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4022,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u106 106),(R Z2483 u108 108)⟩,⟨⟨Z580,Z3599,Z580,Z580⟩,⟨Z1274,Z4130,Z1274,Z1274⟩,(R u6 Z1920 6),Z2685⟩,⟨⟨Z751,Z3816,Z751,Z751⟩,(R Z1451 u61 61),(R u57 Z2080 57),Z2794⟩⟩,⟨⟨⟨Z163,(R (R Z3183 u58 58) u61 61),Z163,Z163⟩,⟨Z988,Z3960,Z988,Z988⟩,(R Z1613 u64 64),Z2358⟩,⟨⟨(R u42 Z434 42),Z3424,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1130 7),Z4043,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2554⟩,⟨⟨(R Z627 u69 69),Z3654,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1327 27),Z4158,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z1958,Z2703⟩,⟨⟨Z789,Z3859,Z789,Z789⟩,Z1485,Z2181,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1634,(R u63 Z2394 63)⟩,⟨⟨(R u27 Z493 27),Z3495,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1174,Z4078,Z1174,Z1174⟩,Z1844,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3721,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1382 27),(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z854,Z3896,Z854,Z854⟩,Z1509,(R u44 Z2231 44),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3923,Z895,Z895⟩,Z1533,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z4006,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,(R u44 Z2442 44)⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨Z1213,Z4105,Z1213,Z1213⟩,Z1889,(R u51 Z2657 51)⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,Z2049,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u44 Z3072 44),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z3944,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1563,Z2333⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z4027,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 Z1754 51),(R Z2487 u108 108)⟩,⟨⟨Z599,Z3614,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4136,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2689⟩,⟨⟨Z761,Z3827,Z761,Z761⟩,Z1456,(R u44 (R u42 Z2119 42) 44),Z2801⟩⟩,⟨⟨⟨Z189,Z3204,Z189,Z189⟩,⟨Z993,Z3964,Z993,Z993⟩,Z1620,Z2369⟩,⟨⟨Z448,Z3441,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1807 44),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3665,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4163,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1968 7),Z2713⟩,⟨⟨(R u1 Z802 1),Z3864,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u123 Z2213 123),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3984,Z1032,Z1032⟩,Z1638,(R u63 Z2401 63)⟩,⟨⟨Z507,Z3512,Z507,Z507⟩,⟨Z1184,Z4083,Z1184,Z1184⟩,(R Z1849 u108 108),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z674 70),Z3735,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,Z2005,Z2757⟩,⟨⟨Z863,Z3903,Z863,Z863⟩,Z1513,(R u44 (R u42 Z2235 42) 44),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),Z3929,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1538 63),Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2465⟩,⟨⟨Z567,Z3577,Z567,Z567⟩,⟨(R u57 Z1225 57),Z4110,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),Z2661⟩,⟨⟨(R u71 Z726 71),Z3791,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u91 91),Z2060,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3087 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3948,Z973,Z973⟩,(R (R Z1586 u91 91) u127 127),Z2337⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4142,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),Z2693⟩,⟨⟨Z772,Z3833,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2126 42),Z2805⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3209 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z3970,Z998,Z998⟩,Z1624,(R Z2378 u106 106)⟩,⟨⟨(R Z469 u106 106),Z3458,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1153 71),Z4054,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1816 44),Z2580⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨Z814,Z3874,Z814,Z814⟩,Z1494,(R (R Z2218 u105 105) u108 108),Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3308,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3990,Z1039,Z1039⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨(R Z525 u91 91),Z3521,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1190,Z4088,Z1190,Z1190⟩,Z1860,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,Z1390,Z2023,Z2761⟩,⟨⟨Z872,Z3907,Z872,Z872⟩,Z1518,(R u44 (R u42 Z2239 42) 44),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2896,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z880,Z3914,Z880,Z880⟩,Z1525,(R u44 Z2248 44)⟩,⟨⟨(R u7 Z297 7),(R Z3313 u127 127),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z3997,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,(R Z2432 u127 127)⟩,⟨⟨(R u44 Z540 44),Z3546,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,(R Z1876 u5 5),(R u51 Z2650 51)⟩,⟨⟨(R u7 Z697 7),Z3762,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z2035,Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z911 51),Z3934,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 Z1544 63),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,Z2476⟩,⟨⟨(R Z577 u108 108),Z3593,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1234 57),Z4127,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2666⟩,⟨⟨Z735,Z3806,Z735,Z735⟩,Z1430,(R u57 (R u42 Z2072 42) 57),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3955,Z978,Z978⟩,(R Z1610 u64 64),(R u42 Z2346 42)⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1796 u115 115),(R u57 Z2506 57)⟩,⟨⟨Z619,Z3644,Z619,Z619⟩,⟨(R (R Z1319 u89 89) u122 122),Z4149,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1950 70),(R Z2698 u115 115)⟩,⟨⟨Z784,Z3841,Z784,Z784⟩,Z1481,(R (R u42 Z2142 42) u58 58),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3975,Z1003,Z1003⟩,Z1629,(R u63 Z2388 63)⟩,⟨⟨(R u27 Z480 27),Z3488,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1168,Z4060,Z1168,Z1168⟩,Z1835,(R Z2590 u113 113)⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,(R u27 Z1379 27),(R u71 Z1994 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z845,Z3879,Z845,Z845⟩,Z1502,(R u44 Z2228 44),(R (R Z2858 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3920,Z889,Z889⟩,Z1530,Z2287⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),(R u44 Z2436 44)⟩,⟨⟨Z555,Z3564,Z555,Z555⟩,⟨Z1207,Z4100,Z1207,Z1207⟩,Z1883,(R u51 Z2654 51)⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2043,Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 (R u121 Z3028 121) 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z3941,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u63 (R u27 Z1552 27) 63),Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3353,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4023,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R Z2484 u108 108)⟩,⟨⟨Z583,Z3602,Z583,Z583⟩,⟨Z1275,Z4132,Z1275,Z1275⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨Z755,Z3817,Z755,Z755⟩,(R Z1452 u61 61),(R u57 Z2081 57),Z2796⟩⟩,⟨⟨⟨Z164,Z3198,Z164,Z164⟩,⟨Z989,Z3961,Z989,Z989⟩,Z1614,Z2359⟩,⟨⟨(R u42 Z437 42),Z3425,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1139 71),Z4044,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2557⟩,⟨⟨(R Z628 u69 69),Z3656,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1328 27),Z4159,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1962 7),Z2704⟩,⟨⟨Z792,Z3860,Z792,Z792⟩,Z1486,Z2183,(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3301,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,Z1635,(R u63 Z2396 63)⟩,⟨⟨Z496,Z3508,Z496,Z496⟩,⟨Z1176,Z4080,Z1176,Z1176⟩,(R Z1846 u108 108),(R u51 Z2595 51)⟩,⟨⟨(R u70 Z668 70),Z3722,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1383 27),(R u71 Z2002 71),Z2753⟩,⟨⟨Z856,Z3897,Z856,Z856⟩,Z1510,(R u44 Z2232 44),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2904,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3924,Z896,Z896⟩,Z1534,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4007,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1707 42),(R Z2459 u64 64)⟩,⟨⟨Z561,Z3572,Z561,Z561⟩,⟨Z1215,Z4106,Z1215,Z1215⟩,Z1890,Z2658⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,Z2051,Z2782⟩⟩,⟨⟨⟨Z88,(R (R (R Z3074 u58 58) u59 59) u64 64),Z88,Z88⟩,⟨Z951,Z3945,Z951,Z951⟩,(R (R Z1582 u91 91) u127 127),(R u42 Z2334 42)⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z4028,Z1105,Z1105⟩,(R u51 Z1760 51),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z601 u5 5),Z3615,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4137,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),Z2690⟩,⟨⟨Z763,Z3828,Z763,Z763⟩,Z1457,(R u44 (R u42 Z2121 42) 44),Z2802⟩⟩,⟨⟨⟨Z190,(R (R Z3205 u122 122) u125 125),Z190,Z190⟩,⟨Z994,Z3965,Z994,Z994⟩,Z1621,Z2371⟩,⟨⟨Z450,Z3443,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4050,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1810 44),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3668,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4165,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1973 7),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2214,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3987,Z1034,Z1034⟩,Z1639,Z2404⟩,⟨⟨Z513,Z3515,Z513,Z513⟩,⟨Z1186,Z4085,Z1186,Z1186⟩,(R Z1850 u108 108),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3737,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,Z2011,Z2758⟩,⟨⟨Z866,Z3904,Z866,Z866⟩,Z1514,(R u44 (R u42 Z2236 42) 44),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z3930,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u27 Z1539 27),Z2311⟩,⟨⟨Z315,Z3331,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,Z2469⟩,⟨⟨Z570,Z3578,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4111,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u91 91),Z2061,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z3951,Z974,Z974⟩,Z1587,Z2339⟩,⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z612,Z3627,Z612,Z612⟩,⟨Z1309,Z4143,Z1309,Z1309⟩,(R u70 Z1944 70),(R Z2694 u115 115)⟩,⟨⟨Z775,Z3835,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),(R u44 (R u42 Z2128 42) 44),Z2806⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3210 u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z3971,Z999,Z999⟩,Z1625,(R Z2380 u106 106)⟩,⟨⟨(R Z472 u106 106),Z3469,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1155 71),Z4055,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,Z2583⟩,⟨⟨(R u6 Z648 6),Z3691,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u7 Z1978 7),Z2729⟩,⟨⟨(R u65 Z821 65),Z3875,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R u44 (R u42 Z2224 42) 44),Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3309,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,(R u1 Z1653 1),Z2413⟩,⟨⟨(R Z526 u91 91),Z3522,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1191,Z4090,Z1191,Z1191⟩,Z1866,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1391,Z2025,Z2762⟩,⟨⟨Z873,Z3908,Z873,Z873⟩,Z1519,(R u44 Z2240 44),Z2891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465320 ok2465320)
