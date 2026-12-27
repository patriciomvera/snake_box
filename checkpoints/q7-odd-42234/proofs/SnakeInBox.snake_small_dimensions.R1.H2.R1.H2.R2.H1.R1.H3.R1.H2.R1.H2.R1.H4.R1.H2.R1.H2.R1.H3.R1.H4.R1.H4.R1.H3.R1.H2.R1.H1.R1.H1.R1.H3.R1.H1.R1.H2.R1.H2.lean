import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114800369) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 11275477032) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 1135028616763703500)) (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 105565196386356) (lf 129205167022243) (lf 129205167022243)) (lf 106115691389105) (lf 1062975421309026468)) (node (node (lf 7896026205551422750854) (lf 3473761) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 136353804124246) (lf 12282405043) (lf 12282405043)) (lf 127557309087940) (lf 1071986469458690250)) (node (node (lf 6375596055) (lf 12482723845) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 12396644407632502292496) (lf 140203773485263))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 1187936) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808193998979228) (lf 122610245099727)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 119858981978166) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 8781695141208057757862)) (node (node (lf 828750302635278484) (lf 3359083) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1387141674136010772) (lf 16912449632) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 120410416439491) (lf 110016824868412175078228012)) (node (node (lf 53330676293661) (lf 15704563818) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184565) (lf 52232641372183) (lf 13577312605488510992432))) (node (node (node (lf 9739988966106397196292) (lf 3260685) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678582280) (lf 98966247473176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405495) (lf 53332555735073)) (node (node (lf 117108525670547) (lf 3375425) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 128655343566906) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973103861782) (lf 139653681234026) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738507) (lf 139104127590573)) (node (node (lf 12013838499) (lf 12080701492) (lf 12013838499) (lf 12013838499)) (lf 105016045559963) (lf 8120868889) (lf 206716307046456))) (node (node (node (lf 1679533) (lf 3277079) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 1603340847951945764)) (node (node (lf 47832447049751) (lf 3195211) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 117661971955796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15503843527) (lf 136905372803241)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 35737953558581) (lf 7449862223) (lf 61030076833839)) (node (node (lf 88255274414894044026257412) (lf 15301927012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311931) (lf 122060489179290) (lf 8389369917)))) (node (node (node (node (lf 1335429) (lf 16980582593) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 12215001142) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 1135028616360984732)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 12080382004) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12953575585) (lf 1612349146718330918)) (node (node (lf 2214797335) (lf 3375461) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (lf 127557309087880) (lf 1062978719843958954)) (node (node (lf 10805829783) (lf 14228168788) (lf 10805829783) (lf 10805829783)) (lf 106115288719541) (lf 1080978823360118928) (lf 9372026984762366017742))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 15436226662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244511) (lf 140202699612319)) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 128655075131446) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 1908841)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 131956697071716) (lf 99517816152213) (lf 99517816152213)) (lf 981897982156300482) (lf 132507057873069)) (node (node (lf 106113677910169) (lf 16912449541) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 14899929238) (lf 16175194345))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372719) (lf 15772459235)) (node (node (lf 117110136316053) (lf 3522881) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 139650460008506) (lf 12819226795) (lf 12819226795)) (lf 15369674949) (lf 16175145191)) (node (node (lf 981886983952629915) (lf 3473785) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 15235080355) (lf 12483354682) (lf 15235080355) (lf 15235080355)) (lf 105015911276715) (lf 6241869899) (lf 1024107))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 128108474425541)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 126458065109076) (lf 106114751783081) (lf 106114751783081)) (lf 127008023044291) (lf 1925227)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 14966989007) (lf 132507192090855)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977629) (lf 53332555816989) (lf 16980353213)))) (node (node (node (node (lf 1597575) (lf 1144052860462170304) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 12886089792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472877) (lf 69825498701915)) (node (node (lf 1712273) (lf 3211569) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 12953526449) (lf 1612349146650951718)) (node (node (lf 84122774184073) (lf 3506533) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (lf 50033081278531) (lf 68727060930667)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 121510330671253) (lf 9372026984762097385646))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 16107315312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956087) (lf 1004422578034032798)) (node (node (lf 29139004497941) (lf 3178813) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 139650191573046) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 66528037642343)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571364) (lf 128658296356966) (lf 846777897163571364) (lf 846777897163571364)) (lf 5167996997) (lf 139104127639757)) (node (node (lf 864779649745617040) (lf 1187847) (lf 864779649745617040) (lf 864779649745617040)) (lf 7084382990303170461848) (lf 6510272597) (lf 16175177937))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 125354526933016) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117023) (lf 15504007363)) (node (node (lf 7822230218758660702340) (lf 3178821) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 12885688384) (lf 16040583343) (lf 16040583343)) (lf 56630151012419) (lf 15638257833)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 105015642841239) (lf 8707854109071898132676) (lf 62129856929895)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 122610379350219) (lf 1040475))) (node (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 35738356260897) (lf 125909316706469)) (node (node (lf 100615985488019) (lf 3490133) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 138552693194836) (lf 132503030833321) (lf 132503030833321)) (lf 15637995717) (lf 131407546245291)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 66524279136297) (lf 16040714443) (lf 140203907735783)) (node (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 68725987057693) (lf 17114718431)))) (node (node (node (node (lf 873787397950718084) (lf 138555110064320) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 7084401006900703232156) (lf 69825498701855)) (node (node (lf 1234000593027235859) (lf 3391797) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 127008828350631)) (node (node (lf 88520954912905) (lf 3424615) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661720085) (lf 15435874400) (lf 33538661720085) (lf 33538661720085)) (lf 129206509478091) (lf 62129722662989)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 14295793812) (lf 62129856946225))) (node (node (node (lf 1237127) (lf 3326217) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 16912621692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 34638576148511) (lf 6510338129)) (node (node (lf 86321931657363) (lf 3277119) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (lf 13758931139) (lf 62129454227497)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 139653412798566) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 132507057823917)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 9150449853405299277976) (lf 6510272537) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 3195157) (lf 1417349) (lf 1417349)) (node (lf 128104984289417) (lf 136349643374616) (lf 128104984289417) (lf 128104984289417)) (lf 140200551866543) (lf 8634112179769926238370)) (node (node (lf 30238650343447) (lf 3211591) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605737) (lf 131954281152576) (lf 35737416605737) (lf 35737416605737)) (lf 13893165251) (lf 16712016101)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 828762948696850582) (lf 7449747535) (lf 62129856897103)) (node (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 122060556427466) (lf 745531))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 130307497435301)) (node (node (lf 6715326495144419672198) (lf 3391835) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 125358687682646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15637995657) (lf 131407411962059)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 66524816023605) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187765) (lf 139103053766861) (lf 140203706269886))))) (node (node (node (node (node (lf 286739) (lf 17114800321) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 12080021521) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 995415378645057692)) (node (node (lf 139273) (lf 3522857) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575609) (lf 1062977070777794724)) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (lf 114362498449544) (lf 1071986469458690218)) (node (node (lf 6375858207) (lf 12483338298) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 14027448525) (lf 140203773485231))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 15301640209) (lf 127005338427555) (lf 127005338427555)) (lf 1564735) (lf 140202699612375)) (node (node (lf 12013723795) (lf 3359031) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 12214599734) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 1044962122311188646)) (node (node (lf 828746454143238280) (lf 3391851) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363464596172608667668) (lf 17046683744) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 132507057873125)) (node (node (lf 53330676293657) (lf 16107217008) (lf 53330676293657) (lf 53330676293657)) (lf 101716973658265) (lf 1540282755446259734) (lf 111225344864161882050265136))) (node (node (node (lf 11342651529) (lf 3293453) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678565896) (lf 100065759117336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405487) (lf 6510223393)) (node (node (lf 117110136283283) (lf 3408193) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 131953878499386) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 15638257893)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396146674501730326) (lf 136355548954736) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 15235063971) (lf 12214255623) (lf 15235063971) (lf 15235063971)) (lf 103916399648939) (lf 8120967193) (lf 16712016057))) (node (node (node (lf 918828892453732484) (lf 3490073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548590) (lf 1603338648727093284)) (node (node (lf 84023517438318590189256710) (lf 3440973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 119860995244116) (lf 97318524526761) (lf 97318524526761)) (lf 15503909063) (lf 16175145129)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 31339772813353) (lf 100949364644900102929465414) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 1810525) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 16980517057) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 12482723857) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 1826911)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 12953559225) (lf 13208364209916567142438)) (node (node (lf 2214797333) (lf 3391845) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 126458467762266) (lf 12282388643) (lf 12282388643)) (lf 127557309071496) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 101717107974313) (lf 1744981) (lf 9372026984762366017710))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 15704342545) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956091) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 131953610063926) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 62129454243941)) (node (node (lf 50029725442067) (lf 3342701) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 106113677893785) (lf 16912523388) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 14430027926) (lf 132507192074417))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 117657945423896) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 15369789635)) (node (node (lf 117110136348821) (lf 3547567) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 116561118134336) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 132506789404841)) (node (node (lf 981886983818403986) (lf 3506553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107957911) (lf 139654620758136) (lf 101717107957911) (lf 101717107957911)) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 12013887651) (lf 12885426183) (lf 12013887651) (lf 12013887651)) (lf 105015911276699) (lf 6241869851) (lf 1024091))) (node (node (node (lf 9961593105864873607174) (lf 3490077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 119858042454056) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 128108474425509)) (node (node (lf 100615985504407) (lf 3244369) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 128657088397396) (lf 132503030849705) (lf 132503030849705)) (lf 127008023109831) (lf 7449976939)) (node (node (lf 14832378013) (lf 1105925) (lf 14832378013) (lf 14832378013)) (lf 35737953558553) (lf 16040730831) (lf 140203907735787)) (node (node (lf 125905692565667) (lf 16107044871) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311925) (lf 68725718605909) (lf 139104060407996)))) (node (node (node (node (lf 1335443) (lf 139654890193088) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 14227767313) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 53332690034719)) (node (node (lf 1204243) (lf 3244337) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 12953460897) (lf 131407277777123)) (node (node (lf 101715094462613) (lf 3539301) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 138553095848026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12175256455500821782594) (lf 62129722712109)) (node (node (lf 14966579355) (lf 786437) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 14765695172) (lf 9372022478413690945710))) (node (node (node (lf 319495) (lf 3178761) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 16643981329) (lf 1384489) (lf 1384489)) (lf 69823350956079) (lf 1144036915530088606)) (node (node (lf 46732801155093) (lf 3195197) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571348) (lf 131956831289446) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 139104127639725)) (node (node (lf 864779649611399312) (lf 1105937) (lf 864779649611399312) (lf 864779649611399312)) (lf 9150449853405433594024) (lf 8120885333) (lf 16175177905))) (node (node (node (lf 1417361) (lf 3358995) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 126454038577176) (lf 128104447385737) (lf 128104447385737)) (lf 105015911309487) (lf 15504007331)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 125357211287616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 136905372803301)) (node (node (lf 2214830101) (lf 3195259) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 1695823) (lf 69826572574827)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221082) (lf 122610379350171) (lf 1040443))) (node (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 128654135607336) (lf 129204361732267) (lf 129204361732267)) (lf 35738356162593) (lf 130307766132933)) (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607917) (lf 139652204838996) (lf 132504104607917) (lf 132504104607917)) (lf 13356277897) (lf 130307900334283)) (node (node (lf 8117414157133615939732) (lf 1089553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136281) (lf 14966972615) (lf 132507192058063)) (node (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 121510733455565) (lf 17114718399)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 14630469649) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697964) (lf 52232909938767)) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 131407143297191)) (node (node (lf 101715094446217) (lf 3457383) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387141674337476644) (lf 15704342624) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410282221763) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 120960574849172) (lf 62129856716849))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582308) (lf 17046683665) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705591) (lf 53332689952801)) (node (node (lf 99516071190675) (lf 3309887) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 12483035194) (lf 7449468967) (lf 7449468967)) (lf 14295802051) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (lf 100344827939109294114947140) (lf 139104396091597)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 1531963) (lf 8120885273) (lf 1859763))) (node (node (node (lf 1679493) (lf 3227925) (lf 1679493) (lf 1679493)) (node (lf 128105521160329) (lf 138548666662936) (lf 128105521160329) (lf 128105521160329)) (lf 140200551866527) (lf 1876069)) (node (node (lf 47832447000599) (lf 3227975) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (lf 14430036163) (lf 136904835899561)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 6375989323) (lf 62129856897071)) (node (node (lf 55528894308389) (lf 786439) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 122060556427418) (lf 13946306041454304903226))) (node (node (node (lf 1695903) (lf 3375401) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 139649252048936) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 1062977070778040516)) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 126458199326806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15638077637) (lf 131407411962027)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 1712209) (lf 140203773485287)) (node (node (lf 8412526037914533249156) (lf 10200743953) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187757) (lf 139103053766813) (lf 17114833145))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17114734785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 12080783412) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 1135028616763703452)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691323553) (lf 1892455)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (lf 1044949476048404616) (lf 8781713157805590528170)) (node (node (lf 86441664369572614550798358) (lf 12885991488) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524816023577) (lf 16174948559) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 15302008932) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244535) (lf 122610245099679)) (node (node (lf 12013756563) (lf 3408183) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 125356540198966) (lf 15906250925) (lf 15906250925)) (lf 15235326147) (lf 1071984270166769830)) (node (node (lf 828750302635278472) (lf 3178861) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973740181) (lf 126459138850916) (lf 101716973740181) (lf 101716973740181)) (lf 129207314800843) (lf 139104396091627)) (node (node (lf 87046200935750735069642768) (lf 16643981317) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136901614280873) (lf 122609976533143) (lf 13577312605488242360368))) (node (node (node (lf 6198790635083801870468) (lf 3326221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 102264782405656) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 12986944728738600452128)) (node (node (lf 99516339658901) (lf 3440961) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (lf 14295867589) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835849238) (lf 138554572243056) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (lf 103916399648923) (lf 1794139) (lf 16712007864))) (node (node (node (lf 253969) (lf 3162395) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548574) (lf 13134568226422339960868)) (node (node (lf 87421443301523) (lf 3359055) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 14227865684) (lf 106114751783085) (lf 106114751783085)) (lf 118211393151171) (lf 16712016041)) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (lf 31339772813337) (lf 14027448523) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 53332555817045) (lf 16980484317)))) (node (node (node (node (lf 1204359) (lf 16712081601) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 53332690034775)) (node (node (lf 1319057) (lf 3326251) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 126455917625396) (lf 3020251173) (lf 3020251173)) (lf 12953559217) (lf 1612345848116068390)) (node (node (lf 84626873552489231146975240) (lf 3424613) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 1941613)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 101717107974297) (lf 5704818709) (lf 8855513644349823500462))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 15704662122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356211759) (lf 140202699579551)) (node (node (lf 29139004465171) (lf 3522871) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1017924579749298371) (lf 66527500755045)) (node (node (lf 50029859659795) (lf 3285391) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916265447573) (lf 138553766936676) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398221003) (lf 130307900350669)) (node (node (lf 725166411895472272) (lf 17046683653) (lf 725166411895472272) (lf 725166411895472272)) (lf 136902151184537) (lf 122060220711062) (lf 16175194321))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117047) (lf 15369789603)) (node (node (lf 6641530511650192507012) (lf 3359043) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 117660629778496) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 16712016103)) (node (node (lf 981886983952621714) (lf 3539321) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (lf 15906480325) (lf 9298240007367613317292)) (node (node (lf 15235113123) (lf 12886007872) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 6376087579) (lf 1024059))) (node (node (node (lf 1302673) (lf 3490079) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 11275075624) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 130307497681093)) (node (node (lf 118208171548823) (lf 3342673) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 131955623329876) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489704943750) (lf 13355938164705535279146)) (node (node (lf 12684861589) (lf 1089543) (lf 12684861589) (lf 12684861589)) (lf 66524816023607) (lf 13893198023) (lf 132507192090831)) (node (node (lf 125906229436579) (lf 16107233392) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 68725987057749) (lf 2089087)))) (node (node (node (node (lf 1597587) (lf 139654890127552) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 69825498701911)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 128108608643271)) (node (node (lf 88520954929289) (lf 3359079) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 68726792478821)) (node (node (lf 12819095703) (lf 1089632) (lf 12819095703) (lf 12819095703)) (lf 136902151184567) (lf 120960574849172) (lf 1974385))) (node (node (node (lf 581639) (lf 3211529) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 16644186232) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956063) (lf 1144036915530023070)) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 3408241) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 136354877866086) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241755205) (lf 139104396091621)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 9150449853405433594008) (lf 5839167513) (lf 16175145169))) (node (node (node (lf 1679505) (lf 3391763) (lf 1679505) (lf 1679505)) (node (lf 101716705222793) (lf 128653061865496) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 15772442819)) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 16175145189)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 855785096552530086) (lf 5436465223) (lf 62129856929839)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 121510733373595) (lf 876635))) (node (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 131952670539816) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 130307766132901)) (node (node (lf 118209782145171) (lf 3490135) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 119861129461846) (lf 132504104607913) (lf 132504104607913)) (lf 15638077639) (lf 130307900334251)) (node (node (lf 1302559) (lf 1187973) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 16040714439) (lf 132507192058031)) (node (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919622172) (lf 139103053766869) (lf 17114587327)))) (node (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697948) (lf 69825364451415)) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 116560447045686) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 1071984270166999238)) (node (node (lf 6789122479188201341064) (lf 3506535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674337476628) (lf 16107044960) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 120960574849172) (lf 62129722499121))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 89464347790445215167578120) (lf 17046839422) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96114251527134608856825886) (lf 6510321745)) (node (node (lf 117108257235091) (lf 3326271) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 3539313) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 136355146301546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 139104396091565)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 11584834534455803985946) (lf 8120967253) (lf 1851570))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 59930162274341)) (node (node (lf 30238650327059) (lf 3342663) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446953) (lf 138551351017536) (lf 62126769446953) (lf 62126769446953)) (lf 15503777987) (lf 15638241449)) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855784546461073558) (lf 6375989319) (lf 69826572574799)) (node (node (lf 55528894341157) (lf 1106016) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026805) (lf 999920078253801626) (lf 2072701))) (node (node (node (lf 1695919) (lf 3408169) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 100067638165556) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 1062977070778040484)) (node (node (lf 7896026202252887867526) (lf 3408225) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827497287824) (lf 128657222615126) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027366537) (lf 131407411765419)) (node (node (lf 2080595991) (lf 12080685108) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 8412526040113556504708) (lf 10201735192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187741) (lf 139103053717709) (lf 17114833137))))) (node (node (node (node (node (lf 1204357) (lf 16980582641) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 12214255633) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 1135028616763637916)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 119858847760436) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12953575601) (lf 1612349146718330950)) (node (node (lf 1677910037) (lf 3539297) (lf 1677910037) (lf 1677910037)) (node (lf 12148170899) (lf 14630518874) (lf 12148170899) (lf 12148170899)) (lf 127556637982856) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 14227767301) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 16174948557) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 15435874321) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244527) (lf 140202699612367)) (node (node (lf 801725406134829203) (lf 3424567) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 126456051843126) (lf 12684992677) (lf 12684992677)) (lf 13624729795) (lf 1071983720075411622)) (node (node (lf 828750302635262088) (lf 3244397) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103915996995733) (lf 128658162139236) (lf 103915996995733) (lf 103915996995733)) (lf 129207314768067) (lf 132507057873101)) (node (node (lf 106113677910173) (lf 16644087928) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280857) (lf 14899929286) (lf 13577312604388730732592))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 105563317338136) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117051) (lf 15504023779)) (node (node (lf 117108525703317) (lf 3473729) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 138550948364346) (lf 11745452199) (lf 11745452199)) (lf 15369609413) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396149973036613654) (lf 139654083887216) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 103916399583387) (lf 6376104027) (lf 1040509))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 116559507521576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 130307766132963)) (node (node (lf 100615582834835) (lf 3490127) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 125358553464916) (lf 132503030849709) (lf 132503030849709)) (lf 127007486173379) (lf 9150666052579048063144)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 66524279136309) (lf 14027448519) (lf 110621361578709332567638062)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 35738221977645) (lf 68725987057755) (lf 16980484285)))) (node (node (node (node (lf 1335431) (lf 139654890193136) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 12885426193) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 53332690034767)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 12953559201) (lf 13208364209916567142438)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (lf 50032947060803) (lf 62129722712165)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 136901614297269) (lf 1531274456545656852) (lf 9372026984762365821102))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 16107044881) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356211743) (lf 1144036915530088654)) (node (node (lf 46732801122323) (lf 3391803) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 57731273498665)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 139653278580836) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 130307900350637)) (node (node (lf 864779649745649808) (lf 17046741118) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614182553) (lf 122060220711062) (lf 16175177961))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 10201333784) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117039) (lf 15772475619)) (node (node (lf 7822122132367603810436) (lf 3391811) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 136904835915945)) (node (node (lf 1286173) (lf 3162491) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 15906611405) (lf 1957999)) (node (node (lf 8338730055520019054755) (lf 14227767303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 12765570287955624935450) (lf 1040491))) (node (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 125355600674856) (lf 96218878664867) (lf 96218878664867)) (lf 35738356260913) (lf 130307497681061)) (node (node (lf 118209782161559) (lf 3391829) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 136353669906516) (lf 106114751766697) (lf 106114751766697)) (lf 14027382981) (lf 131407546245323)) (node (node (lf 14832345237) (lf 1106053) (lf 14832345237) (lf 14832345237)) (lf 31339772715033) (lf 14966972619) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 68725987057741) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 139654621692096) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 14362001425) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 69825498701903)) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 131407277777095)) (node (node (lf 101715094462601) (lf 3408231) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286629) (lf 15301640288) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 14765695124) (lf 62129856946257))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 16912449553) (lf 57727649128487) (lf 57727649128487)) (lf 34638576148527) (lf 1144036915261587614)) (node (node (lf 83418980732527781374738436) (lf 3162431) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 117660227125306) (lf 3154468903) (lf 3154468903)) (lf 11953868503918561476612) (lf 66528037642341)) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497029) (lf 132507057823949)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 9150449853405433495704) (lf 8120967255) (lf 16175145137))) (node (node (node (lf 1286277) (lf 3522835) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 131951596797976) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866551) (lf 15772442787)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 128655746220096) (lf 62126769446959) (lf 62126769446959)) (lf 12027664488512300269574) (lf 132506789388457)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 855785096552530070) (lf 6376005711) (lf 69826572574823)) (node (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 122610245001371) (lf 876603))) (node (node (node (lf 1695879) (lf 3227943) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 128108474179749)) (node (node (lf 118209782210711) (lf 3359067) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 14362083414) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027382921) (lf 130307900137643)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 35737953542169) (lf 16040845519) (lf 140203907735759)) (node (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714816837451367415836) (lf 121510733455517) (lf 140203773386943)))) (node (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 127005875314855) (lf 786449) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401632412) (lf 69825364418591)) (node (node (lf 12013707411) (lf 3506485) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 117659958689846) (lf 15906218155) (lf 15906218155)) (lf 1450199766641705027) (lf 1071984270166999206)) (node (node (lf 720660063086346376) (lf 3539303) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1387139475112755220) (lf 16643981408) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129207314784459) (lf 110016824881924623630434348)) (node (node (lf 53330676293663) (lf 15704342533) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 1761367) (lf 13577312605488510992464))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 92369177608216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96114251522628260181950494) (lf 6510321697)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 126456320278586) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103861798) (lf 138554169589866) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13758980293) (lf 139104127590605)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 105016045559979) (lf 6510256153) (lf 2039929))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 1603340847951945796)) (node (node (lf 47832446984211) (lf 3162443) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 139650862661696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14430101703) (lf 16712081641)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 7449731143) (lf 69826438324327)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026797) (lf 120960977551514) (lf 8389500989))) (node (node (node (lf 927837191354318982) (lf 3424553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (lf 12953575613) (lf 1044961022799544484)) (node (node (lf 7896026205551489900678) (lf 3440993) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827363070096) (lf 131955757547606) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15637979273) (lf 129207851638955)) (node (node (lf 4228112407) (lf 12214902838) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 62128917192781) (lf 131407411994799)) (node (node (lf 8412526040113757855876) (lf 11274616849) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472891) (lf 139103053717661) (lf 17114833089))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec451083d103222e7c381870b0a862f2400c8bcb02761494031807f05522f3616681ce97972c1c3e887cb16461fec5904bc9944227742938523160e01fc3e88bc788b22c8a5cfc191144227744ca82d100fe1e042b88b2317561f1c3e88b21160e04ec5ce41a5960e1f2c59087d116462eac51089dd132a0f6c1e08163078a0ffc203840515a2018c544851d0a32069409e80190cae1c0c3a7876b0ef62c7458c8b9f06f21ac43e08941128620c4413891511321a2418d8bc5840207440e741a5960e1f2c59087d1164628844ee807f0f061c0c324864f162e1ff43fd8b1d16a62c7c1bc8b711282250c4a28831104e20a445189151132231418d831d03b607740d28a6c978728844ca87c70fa22c8458384070a3e018a5d5ca2113ba265438487070caa195c00c8143027a2c1c3e8886f907a2c8a0d2c99514422c1c3e58b210faa2c6c5ce87d1164627740a380a117560694383883d8f061e0403f41a5815214bc51089dd143e264c2a085190a7e01fc3c182d305aa166c1ae847708fa2b94551842f02a602cc02781a5107a25544374bab815214bc51089dd143e276c4c982011756150428c853f00fe0abc10e821b16322a8c344833f0b361d642178ae500d602d45e0c849177f013c5dec82110792eae38487070c9e1d3c3448b1891d30f1c0b183c1144226540a0814311d22eac59187cf0f8e2c6c5ddcb9d164123a61ed86b7144227744ca88e900322ecc58d87c90f9e1c3c5908b2307fe101c2028ad100c62a242fc851b06f217645b886271286251403f88271052226448589370636197c0ed84af14da15442bd879f0f4e1d3c3a882d51632087416948e99442277447481cf17762c6c38187090ae20b3c03f4bbb84020f6c35b87c916420ffc2028ad115120de45b88941128620c4413891511320c6c0ed8a6d04322ee658c8bb78ea21a22474c1b507b61adc5108995143e276c4c986530cae2c6458d87510f921c3c59083ff080e10145688063151214bc2fc837916e225044a189451062209c41489151132242c49b8687063a197c3cf8499015212bc2aa85810b3623a4572881d015e2ed640d80049767195429387089757050c0a083c702c6196c3ca8a2113ba265415580630a9e150c2ec862700fe2eac3a287830e162ec632a865700312eae0b18a21132a0aac03185430a9a153c35b83ff080a2b4454483790f82250c4138baa975f00145d6c04f1036254441d4bab932a288409d8b9d16361f3c59187bf113222342ec83db07fe10143118ad115120de45d4c31d0152166c5a74ba7867e2e964a08ba392c6228a5c6c6b70cc122365c68ae50f9e2c8c09d814302821c3451089dd132a223403f85530c4e17642b685210a2e0064031830f04ea1d04154873d07a22c5c58e842308ae111c5518ad1173e287c4ed86b706da2dc44a08943128a20c441388291146242c49b833f0682197c10080d7096a073c32985af16322bdc3a8820f01c21e7c0358581174a211a446cb8d15ca1f3c591813b07761c345108995143e0abc22c8ba30a1a150c2eb806305160a7c3a0873d07a22c5c58e83090ff22a8c3ff87fb0e9e1e1c5688b1f16322d4c1b68b711282250c4a28831104e20a448a8921121624dc34486870dda198432f879f036e09ac25a855511192e8e3e78b23171a17643118ba18ff62d3a5cfc7fb163d2e363e78b230276050c0a086e9144227744ca8b8d00fe11643ff87fd0ff62b4458e8b1f173e176431187f115ee2db44a089431062209c48a890b174209c413d8063174600625d2c95111d12e8651089dd132a0f443dd830f060600645448ba100c62e8e25f859297431c343a082a5162e0b4c35b86610cbe08040ed84af14da12b410e84cf0d1a2c625cfc5430a56128c2c94b8d944227744ca8a1f0aa62e7c28685250ade148428b8b1b0bb61f243e787d716422c8c55d81430276006403181b5061e09d4145840707a21fac21184570ffa1fec386874105522a8c3de8b1d163e2c5c5c6865316d22dc458c8941128625143a88831104e20a44518921121624dc19f86ed0cbe1e7c107826b0a6622364468581104a23b25cfca21132a177c2ec86270aee2c8c3e987cf0f8e2aec58d8b2102762e743f583c70e0d2e76399873100c52e6e2928b998c4e17625cbc30307f20f4a5cac7bb16e52e4e27185a6972313645c7c52109592e361af836706622a225c5c62b169d2e26106820f170f0014035881f12aa21225c2c84900d52e0e414895a97032c7c5728a2113ba2d3c2e08a4f01d216ac2d484df0c4618b4583807f04fe2dfe3ec8aba96fb1294251870096f70e5c0924b758ffa2c745bb8b190ff61ffc5688b6d16ea2bda5bcc0ef0b552dde35887c096eb1f043548b6909c6169c3f8869c96e7087c3514b718d6e1f025b7c0c30b312db62cf8b6d06be0db41c283791546293c5448301169e03242cb87e906652db62cf87c10d521adc5b48b17169e2d6c26487e50cf52dae064859896d31ac435b8b190c8e2c5a5b3c0c906692d9654686b115212d8e1bc8a9a96c32a6c5afc38314c12d7657486b115d92d6e5a78b598992164a5abcb5515360de453e4b5586ce0db45404b5396a62cac59a86ab16852d4e5a98b250d622ca25a9c6ad0d6e2cca5a8caf90b6e2c5a5a7cb4f16a22b842db8ae496a316f42d98af6969f2bbc58085b1163d) (q (ReplayFast.packedGroup 6 0x27742e885d507ae0f4c1388423088e116c22b8ad100fe2a8c2b687bd0ff61ff458f8b1d16d20db43e089411062228c1a080d7174316bc5a74821863616860e88680834b2f4c5908bdd10422c8c0d285a117421bf437f827f050228844ee899517be01fc2b685230ade16bc00c8be181461ef25efc45b0c5a1fe25eecbd3164216840d28279144226545ee85410bfe018a5eecbd3164206942d086ff0dee2f6e3f583c30f7920865e98b210b42069413f828104f228844ee89950fa2208458385270a4a147c00c807f00c6050c18885fb17ad2f66054831e97a716840d2827f050209e451089dd132a1f1c3e58b23160e149c292851f003201fc0318bd302860c4422d817107a52f5e1e98bd58332176a5e9c5a1034a09fc1408a2113ba26543e387cb16462c1c2938bad00322f2e0a185da979311141e94bc39292197c487c82b121d2e0606d834090df082419f45a1834a09fc13c8a2113ba26542d0886f16461f1c3e88b21160e05040a1813b00fe2ec45ce80630e0217e42bb85d890df16840d2827f04f228844ee899510de2c843e58b070282050c09d8bad107a2ec403185d91327153c380486f834a16841e7886f132606942d083cf17021bec3de4b81834a09e4510899502ca018c2fe83cd173a09fc4ee870117621fe409e87fb171601fa2d0c1a510de16842f08b070fa22c8c3e58b2117861f945e489dd1442069443785a10bc22c1c3e88b230f962c845e18279132a1c043dd864f17621ffc3fe87fb0ff22c645688b1d163e108c22b8aa306da2ddc4a0883111460d0406b80a702de018c2fe8b809793277451081a510de16842f08b070fa22c8c3e58b2117860a0413c89950e9e1bec41e876b0ef6116c58e8b1907a60c24181831115462a2400c87ff0ff62b4458f83610d622ddc4a08831122a1a1c26784ad0a96018c2ff8bc78b4e2d3a5e1cbc30fd61bc43fc4bc38792264e3f586f50f7916860d2827f04f2168458387d116461fd40d28279050209fc2d08b070f962c8443787d116462f0c3f887010e4a2c743958b170e1a264c51089dd132a0f4c184830306221ffc3fd8aa3151200645688b1f06c21adc5b88943104e242c32f84af095a15cc03f862d178b164c5a74bc38f761fd41e949938fca1c022d0ca2113ba26542ef8bad16461f1c59085a10bf6018a437c1a504fe28844ee83c710de2c8c4c98b210f962c1c2f08bad8c52189c03f499390de2c8c0d283bf078e0f0c13f82791442265420483ff080a264c0318ad115121ff458e8bbb16321fec5d64bbb8c9e1ef25d6cb1f06f20f6c35887c11286209c44c831d015228844ee89950f7a1bec5d887f9014e1fa40cb807f0ad218ac2a88bab898a2d3a466c00503ba2eb2437c1a5078e09e451089950f8e1f445908b0708122eaa2d0c5f90bbd06965108995034a16843dd83d710de233459187c70fa22c845838409080e2eae2ef8b9f8bf2018a466c86f034a16843dd83d707b228844ee899508b6116441e807f0e0e264c59087cb160e189c2f0486f834a16843dd83d707b228844ee899510422c8c22d845900fe1464292886e8b43069451089dd132a16845918b9f107a1c2c46683d707aa0c3c1888bc9003123364ee8a210b422c8c5cf883d0e161c0c0d289951326233459087cb160e149403f845910920f625cfc5a11646069451089dd132a116c1ea83d9061e0c4400c88cd0e12264c59087cb160e18a42f0499388122e72466ca21132a149c28e886f960e1f2c5908409080e018a2d0c1a5144227744ca87c70fa22c8458385a10a4e20841eb8849861e0c4400c48218f8e2c842048bc28b431c245ce85fb0bbd069651089dd132a16840b181a50282050c5d8861b107a2c8c3e38bc316422e745d5461b8e061c2c155854300c506962d081631442265458381a50f962eea2d0c129144227744ca8a1f13b6264c30d8093028602841888137013a04f458383d10fa21f2c2118b9f16462c8422b8459088e2e74551807f15a22eac38185530a3215b42b7850d0c9e16bc3f58b1915ee178c30187fd0ff62c7458f836d16da250441888a3119a23dc19f83410b9e083410780e10b4201ac4248821103e001424f881b895e166230dca2113ba26545d8861b028204ec4378019061e0f445cf87030e162e742928b2100fe1f1c5e3461b97962c7c4ca89dd17622c1c3e887cb16462c8430d8019061e0f442118b9f08ae111c3818aa315a21c34392872b06da2c7458b86b716e225044a18831104e228c485833f178a198230dc61b028e05940b0814f160e1f2c5908bcb163e26544ee8bb10252206c1e88b9f17921c2a40dc497143e276c4c9830906061fac5518a890e1a1c943958367163a2c5c35b8b711282250c418882710a6242c330865f03aa0774257859b15ca12d4027883b103a206c00280af0132035c06f8af717a3136c2d5461b960e1f2c59087d116462f2c58f899513ba2ec40948a21143e276c4c981750266116c0c9818f173a0f445d5870306120c3c181850d0e9e1dac3bd87eb154600645448b1d1632178c2a084970946129c1b386b10c0616bc3e08af7128220c442988f7122a173c34486870c361684106820f00d62124410881f000a02645e7c0a90b312f2e4ca89dd17622f3c1878019179621be51089dd132a050409d8bb30a4e2e743858b210f8e21ba5e7c99513ba) (ReplayFast.packedGroup 6 0x1dcc34e4ca984020cfa653c64f0d3932961af87c49947256443e4ca198420c8a64fc3a70f893276153833499372eb44844c998dc2205245cc84d125a22e264bc1f30dae19f2459c9551165325632487bc992720bc4a6485186060fe4198482580d620944284c918f761c0a647c1430bc132361c787c49917050c1ec4c898e6e018a441c82f110521fe4a3887e990f0e64642c6e50f89320e30b87ee9903008c010866298ff132433d4c658e76319263ecb83113531ee3ab868698f31d5c3558688989711046254c77843e1a7a63ac30908ae0f4a639cc6710f931c626f85aa98df138c34e4c6d859a01fa635cc69118522c645883f498d3256444c4c6792b2242a632c73d00c5318e1d587c490c724144314c618ebe1a4262fc4c50b25317645189631181316e414894490cb25444324c59928a251c4624c578dca309262ac19908d1314e18483ff07a5314638b86ab0cc1313e29385de989b10141e94c4b86120d5a624c949188f2f8c3444c458996018a440c301071e0d5a415c82b1101310e3108c418a4a178261fc74100c530f64ac895698772e8c44b4c39888e2e5a61bc30107120d5a608cc11110130d631285ae98671d3c34f4c318a4e1782617c82f114130b620880629857250c614c95911320c7a478c30107160d62416c82d11e1309e413890b0cc523be4ac88ee984b0e943e24c238cc63086487889c983f153c3034c1d8ea21c824b0c96312c1306e3438c19975a250260bc7a5182b25144a389369827188c2d74c1192762522607c30d0616006243bc93f10ed3036010801f063d302e26785aa981313242854c0789c61a8a46dc93f11b53016267868697d72fac44c4c0386020e3c1ac4c0189c616aa5ffc3e506352fde1b18209063e2f4e3468897175b258c48a4ba98816018a5bac67f0cfa153439c806291d315d44744b6d8f0e15d403f4b6985021c2a490c77300fd23a6168807e911b194c00c42698a860a7c03141a5834a2c6c3ea87c9160e2c845b488e9111a069458d826916d21f542ed8b0691d309a45e98b69034a2c6c3e78b230f922c843ea8b07144227744ca8409080e018c47485dd0a2e2dd43fc48e9834a2c6c1348bd30f9e2c8c1e087f884d309a447483c5124123a60d28b1b0f922c84490840515120f6c3ea8b0704d2050c3e78b230c462bdc4ee89950ffe1fec3fe8ad1163e2c743de8b6d1286209c44c8379063607444748b170c962fda490c1a516361f54583826916d21f24590888d911a1faa134c1a516361f2459087cf1646265451087d5160e2da43fe8b1d0ff61ffc568862315ee2c7c5b68943104e22642ef82690fd60f6c2048405080e2a2403183790a7e2ea2134c50d034a2c6c3e48b210f9e2c8c3fe8b1d0ff61ffc56887d5160e188c57b8b1f16da2504418892113ba28845d684590c4e2f4c38687e70a860f541e9852b04d20b1c3dd84a70dda1a9c3a88b1897a7069458d87cf16461fc45e94bfd86c21aac16e820903b61a245fdc23b17eb24544b1887a97a72da40d28b1b0faa2c1c5e985710bb12f4e5b481a516361f545838bd317ea2fe61e285da97eb069458d87cf16461f2459087ff15a21fec58f8bd30ffa2c745fa8a21132a10240318b690faa2c1c2ed81a516361f24590840515120de41ed87cf16461f545838a2113ba050403f878716322ddc4a1882711320c6c0e881a516361f54583814316d227744ca85d90f7a23a428d8b1717ef193400c4bf5834a2c6c3e48b21080e2f4e5b481a516361f2459087d5160e1fac44685da96d3069458d87cf16461f2459087d5160e28844ee89950bf217ec031840717a62dd45fa8b690ff12fd65d685d317df09c41ea4b7588b6116403f4b69834a2c6c3ea8b070f922c845b487cf16461fec58f830915460c0c54487ff15a20d845ba8941106224843fe8b1d0fca0c444ee8995061e00643dd85f9144217ec03184070e9e1fcc3f88bef07aa1784134829b0a1a128c37686810e1e2c5a5f7c74f034a2c6c3ea8b070f922c845b487cf16461fec58f830915460c0c54487ff15a20d845ba8943104e242c4a08831122a1ff458e87e517a60c444ee8995061e00643dd85f9144217ec0318407079e17540a0807f058a1e1c1568b1903a21ac43438689099e08242568a6d095e07c43318b1697a72da418889dd132a0c3c00c81a516361f5458387c9164217d43e78b230c4e14842f083cb17a52da60d28b1b0f922c843ea8b070bf228844ca85fb00c6101c2fa87cf164627745b483d107a609c40a085d300fe2f4e3fd87f90aea2f1a5b4cbd3034a2c6c3e48b210faa2c1c2fc8a21132a17ec03184070f9e2c8c4ee844708b6115c22c8ad100fe2a8c5d68bdd07ae050c4ee899516d200645f78b1917e7194c3de4bef8f922c845f88b170f9e2c8c3fe8b1d0d562fba5f8c64d0f792fbe3e48b210f9e2c8c3fe8b1d0e1e1f2459087d5160e17e451089950bf6018c3e78b230fca1fec3fe8b1f163a1ef41b68b710ea2070c4a282ad10520b5449b87a096d31f2459087cf16d22c8a5f6c90b17d725644a14be981c2037c5c44be7867e1a245f2c8a917c724ec48d4b698fe61fec3fe8b1f163a1ef45b4836d0952192c32887c10af22c5c58c89450af61c3c3a88829126e1e7a5eec3cd0bc12f4e0d28b1b0f922c843ea8b070bf228844ca85fb00c6101c2fa87cf1646))) (q (q (ReplayFast.packedGroup 6 0x28526c5c0d7068136262938bb3079e17826c3c303140a0c245048367136a25d442487bb0e9e28c45fe805500a6014430486071b0e1dec2938a290bc21ac45bb83cf12822ecc418874d122a130c60284ac9b0f34ac51c4d7d97fa26d402a805112ea1fa451c8d7d10920f143038d838bc2149c6954d7d8fd22ff4038805500a601446be8421100a360c3034d858e2e197a6bec7e917fa01c402a80510c0e35f44008d838ff21ef46bf8015028617841ec86fd0a5535fe038806f136a25d44468bb10f1935f63f483f9147220645fe8d499a921fe26bcc5b7143135263b58d2b8f9228b25fecbfd1a5628646bc8a351a9235544fe85b91441359e37d82849a9335fc5048d7d1a92359c02a805300a210846c18a0d18ea174c3034d839ace36063e68a389aff35f45088bfd1af228d46b38a391a9234ac50c85e3011a022c038806d00a601443fa87f1144218c42e885d30b7227f46aa8a0508420fac1b08d7f12b620a444d831b063a02a42cc812709920ebc51281db14013556046808b074e35526bfc7cd0fc628343e4870d07a628b43dd87009afb35246bc8803146935ee4fe80c9073e049a6bccd2b1aef35d450c4d7396e235ca6bac5b7144135ce3e08a251ae31aa46044d6f944235b62db8a349ad71f345064c098122022c6044d6984120d0a6b3cd2b17fa01c403685f50c6135964b189329ac71e443804d6186060f4a6afca391abb1f1c51e4d5b8122022c35486bb0a1613245124d5988460f6c24a4d57811a022c1af836706e628144fe8d558192049a695cd2b1a9328f46a48d538f8e28e26a7c08d01163536077839b024935265fe807100da17d431a4d2b80a20154311860714421fec51a8d2b1a962ff4048808d0116049409385a51a8716442814d2b97fa28846a1805100aa188c30387fb146a0244045835f1a9a1aa46a487c1128220c448a8d4f1a5616ac28180f5069613243de888d0dcd34ae3548a3100e2015426784db09c614a451486e71a5628b46a8c7510d0d353e1cb8d4a9a9b28845fe805100aa188c30387fb146a0244046808b0a1614242c885a5023e352a6a4ca2100a2015431186070ff628d46a48d4b8b8627f26a4cd4314622ff402880550c46181c3fd8a3506be1aa43e08943104e242c048808b00e226d44ba8d490b56140c07484af099212ec00c8a250a52335451686570f7a072c3f287089a9328d41af86a90f82250c4138899128220c448a8623011a022c03889b500aa25d426785a509b6138c08f85290152032405e8a0500320c746a486dd0ffe34fa6a4ca290d5228c437383a90d0e28443a7875107ba28b45068b698cae2da267ec4cf19f9206e054881a9a8f035c2d54d4581860cda68dc08d01160d7c1b683851a3628226a1c05100aa188c3fe86069a8303244fe4d3f876603241db4d399a261ef2684c1db0cc12ff602a80511a122ff4311860297fb345c50a8a2117fa34e45184d3d83b6198a69dc6fb07b134e62de880714692ff602a80510c0617446848a211a2e28545fe8a091a6628f43ca860b0122022c038806f136a01544ba8d3114521e443ab87cf145a34ac51286ab1a72133428184cf0b4a1a1c48c882912ca1fbc3e98423141a0c243de835706ba195c1cc822a9a7301bc02980170caa1c2c3de8309050534ae03780530e56192438487bd06120c2c1414bfd942a16f451a8a3d0fa628343e78a2d0f2a2854046808b00e201bc4da89751a6228a43c887570b7e27f469585a509b6049442483ad074e0ebc3de8a11140a28043248bfd144934ae048808b00aa25d42818509095e1aa469586d9122a2894266883116fa242469bc70d0cbd34d62718a289a6716f451a4d318122022c27186cd0a1134be2df89fc9a5b02cc18f4d2b8d521b945008d2984121a22453c947114d349e4b28d25928e2462691c0ef07260492690c08d01160d7c1bf8d1a9a3f193c3804d1d8152163a68dc9fd1a3303bc0924d1780aa01443044d158ffe2842689c013002a1962688c2091401343e25484a50a0922364da89750ca22232686c08d01160d7c1c2812513f9342e3568a249a13285450c8d090b6628d2684c07100da015402886370ff61822683c2dd0481341626785029a070f745064d0185ba1e8267fc1c30f7933f63a7868699f70f6c3f54cf997da198267bc7fb146933d611286a699e714ac2f04cf18ffa28f2677c08f01161aa435d82671401232632c87bc905f20bc4644ced8ebe1a1a5c1cb83121933ae1c78301066133a611a847699cf036c672c4250681338e257859a99c31c343f54cdf84121a3266ec305060e006266dc807146133661ed833099af1c544058a3899ab1c3c35b865e903f255440f4bc1978201aa3a5c091011e015402987710ffa1d2c3dc4cd3833e10bc23d4cd181620c72667c3dd08f13336100868899970de41ee831a99931b4434e483b9076013a5dac60b0c22176450e481d903a2ed2663c0b30639237e4a888de883b128c29f84cc8837107402e841a998b028c07c4cc3843e0992616c413185933063ba8cbf84461a7a65ec39106a932ae2758caa9977005c274869d0d461dd41144cb98a96133265bc99d133232d6323867e996717842ec85af014217ec0a24b9f8bf62e7a658c40f0665328e270869c9927328c44c49218eea2482450c8a119261f02657c21504c532b610b83589957) (ReplayFast.packedGroup 6 0x273c354823514ce1b4436e8ae915ce1c5c330865f0d0e1e7c3d084990aaa0a3c16f84d7111e254446b42358d521d3c1048ae90d862b9c38b87a1046a198270ac7570d11384e10f83549b6336c45754e118d723402707c22506b9383602f805d0e8d382e27086a29c130654232c1990b51118e232807908c5381e16582849c0b17fc2fe80629c070944127850a9c03122c23f83549bff017c03084189bfb04946fdc4f90b5537e635687c118321a326fbc335066205b40674df5805619fa6f9c3691be3109419f4def83ce19f26f6c3691bd708246ebcdd70d0d31b601d8c6c9aab115c6aa4de9804e00ac2cc4de78da61a0a6f2c1db1bbe34226f1c9f100fd36ae00a80171b553786639823e908f25444234ddf98420c6a6eec4a30a55326e3438c9b0cbd376e013802b0b3537663fc8dd3888e2062486c45706b920c63788831121a374a6ebcbe5067d375616e87a69ba728e46dbc7c71b6e28f26e8c091011634126e1c6ab0cbd360e18083329aab0c241ae4cdd92ea26d466e4d2b8f9228e268bca0d18370c243de4c0f8de220c4486c5f5144216c450a4827928e2432378cc1b146a1bc43fd8a19183628d441888270de228842fa8a151a9e34ba413cbfd1062286460d8a350de201bc036880908d21f944038a3d00de014c4ba89b500e2370c69887911b061f3c51646f19472209c6b5883117fa28642d38975136a212425385e107961bc46ae48279062306c51a8a39181e2ff450c85a91a2e209c4ba89b51aaa03a46954d558b52023c045806f00da014c4ba89b500e2015407c809b0b3235742d480130b4e1ef46e686490c9e07f411884f104c2200c1d887c4904f20c468b8c1b146a2ff450c85a9181e01bc03689b500e201546aa80f9198a02846a98a3d0f7a37342f086f90ff2200c41384609b9f1bfc2f04c0f9472286460d8a3517fa01444ba89b500aa18242d485a71a9e03d46a98a3d1b9e03342cc84a1181e34ae3de8bb11a55373e4188a1917fa169c036805112ea26d403880550602209c3de8145176212a46794da78f8a1b7c40a4d5f9b36289260dca191b4e306c6af4dcb8ebe34a2456c8cb1159360e3de87010e06149c0e58d829837306c51887fd1b95373600a80a119e5372e51c8db78f9a36da6e4c64f18dd371e4fe80ef141137163df880e9b871eec4ba89b50fa61f3c5068a2d1762050c2f08dc18dfe0f626dfc7570ea628a43278a2c9a2b10ec2128d15147936f603680511b7702940a24c0f92ea26d46074db98c8e36d618087bc98372ff460d85a901de36b64fe8d0b8b86288260dcbfd1836342a69ac975136a33743de4c1b941236b406b8da7147234d45fe85a70f8e28f46da87c11282306c4b1874f11461fe421183409b6f209c5064db580a201546ab86089837133c60d4db3875212526d6cbfd0b51369e41885f51b4336345104d9781420f4a418c05100aa180c5108da7146a35e45fe88311a172e4c514483197fa28746cb8a251b4228846d38a351b5a28c43e88a3d0b4e133c2d48d0b0d6e25d44da8b77129224ec48d86870e9e1d443fc8a2d0ffe2844418835101ea36c65d887bc9b5f1a1c26785a69b5b36843fe8a3d0fa228726d5c3130f7936a650086e50a11369e6d08a1d0ff61f4451e4da586be368e36687c49b43014402a86069b2f014402a8d970c0d34866ab8d211411367e1818c949b3b1b0434f4d9b8db2302269ac09101161aa43588d350a11365e3f28d97146a2ff4048808b00a225d44da80551442180c26485031af2132426d85a90b32026c00c864d17e207043404d978db2365a6ccc93b1271365e02880551812180a6c5c3030f79360e42482829aff0c1c3de4d7d8daa31fa6b9c70f0cc12fa61a08be9067d212e425806a9a9302a406b811c9a17346c68a4903920a240a418ca0906da108c5fe8d73128220c445185b71432255e6c585a8904f0154028860714721bc45fe89b512ea209c3de88490796360a413c05100aa182451086f108ae28242238a1108462ff4048808b104e200451a836d12ae1f042db86a91432169c271850b145213246854957947228441b6805100aa182469589411062228c3dd8bfd136a014c02889751762050c2f086ff07ae10840618d8b014d209e3dd805100aa18245108a3914222ff42f189b500a625d451888191a562ec43248143144a178438b86ff07ae0f6c21087e31aaa255c4fe882706d6068c4618478905300540a18cf28de32ff402a80511afa35243fd8801100628e451887f91422181c30486f110521eec6bf83d2905328b438885e3136a25d43de830910920c0c5048a0506c20fac3f1895b1052226c18e80a91acf12ec2cc46f194722ff42f189b500aa014c4ba86f107a20c2442483031412362450283610e1a1d341f584c30fc6256c414889b179e0c72378c9b512ea1bec37887bd1b1221226a4cbfd1ace1ff46a48a389b2720a4054889b0639363e0e587bc9b0f17d45a74d6f9ade28626b3cd7d17fa01bc036805300a21fe46c383d107a635fc0a380131ace1ef26bfc1431afe1ef26c3ca35060628141848a0906ce0c4418789b512ea21243dd8bfd0ff21d3c5188d7d00de01b402a805300a228846c38d8f0c06051c1ea82850dfa1dec5148b77128220c448a8d929b2b2f3c18f4d93946a28c451486b10d0e133c6c8c4bb0959363e2fa8d8d8b7a)) (q (ReplayFast.packedGroup 6 0x1bdc2ef48498cf619f425e81e71092386400c46a198c62bbc11a86a9142a262473786a107fe0ff41fd80631c423944407489b928e226a728c5870f72153473f8b4e9c431aa450a898915d22d74356858715ce1d143dc46a198c62bbc7108e5115ca08d435489d1142a262473d8e3b07a20f4c24a8e7d0d42057c10e82190f72399472f4e519c42318c57782350d522bb435b8ae70c8e39441d48e81149139a634f821d1ce939466318aef046a2bb435b8ae71c4226244e882350d5238ec1e88a151cd2242c73e8043043a086413381f1050938866318aef15ca39ec710823515d21ab4573849515ca2d7435489d1142a262474387b90b0e3a1472881f10f76018c0d5890a9d0f28544c48745035639e2491c9591245394624a87b91d0a07c403181ab1ca213f433d4e8584ce13f43414e6f900a39bc5764e83875638ca740c69d09c616ec5704e3b8f7638ea73fc4e30a0139f6132804312161eec34f46a185ea161424a86a10f760f4c4858187008601fc10e82648d4339d410e86a109ee099273dc3a91cf3170c5244e77897a12b273ac69f0d3a391472bc4e109ba395a739c7c715e539c639687010a7e19ea737c795046a1aa44018aef16ba1adc57386470d3a39b62718b4e9cd3193c7348795046a1aa44e88a151312318c577880f0d6e2b9c39587eb19221c0433d854104f212f4031884902ca0f4a631c2350d52318a735c4e109ba01fc424818707a539a63ca82350d52274450a898910062bbc5ae86b715ce1fe4323869f0d3a087427084dd00fe2124733c19307a53996393872900c5398e38687a09cc309e41e84847908e01aa72fc29f0509397615e82bb067d395e03f88491cad396e0df83d09caf395c1e94843809e23ec4214e5998b61f0272bc13d003139562f38ae29ca721243de4e5192161254132830f035a08c416383d49c87193c3298e42903f207c0024bbd85be013c5de8890992332441e848d3927e234a159c2b305620cfa11ac23507562bbc1d48e1e9c9f09fc1e84e4d87b60f42725c09d02c2034a724c1bf03f9391e021811c9c8b071c0e283d09c870a141e84e418086049271fc043149138ce36e87c4846b08d42cf8b4f1c661f1271ec6e5169d38ee42484dd0d3938e614d83d09c671b9411a8ca78b3e2d3a49dc74f0ea6329a11acae1046a2ba4271893b0b55329e6538aea927724ec24682e915c208d457486d109c6388454e89d101ae22645778e3314920dcc3e0894112c6228c38280f9031e0f4c3dd86a31c6f08041a14e3393a2285402180ed0a1201fc716c5690b4d24ee570823515d21b444e88a15107a1f1449d49158da2138c24a890b0f761a8c65585af043a063403f48998da21f1241ec6d109c6010c1328509043a16ac2d380ed0ad201fa11ac235113220f245cc20d0d11226636e89151506388454e87c515de0d9c3e0894312b222647168e1e887b1d643ad806b117210f2716c043024604940548493063e0744133483d907a321449dce1f15dd24e614083d092170f4c0d68494907b2b9c11a8ae1008604947108a9d0d0a2744249848f190a2bbc41e86e304ca099c10081bd04620744163890b06ce2a0c48dc30307a1242e3e08df91286133c4ac8507121612bc331483d9312010c091812502ce123c6428aef092606a47108a9d08da27445098987142a2bb441e8af3101e224c5b8836715060c0c5cb80bb07a2051c42881bf05362e7c00c80630fd6136c25c85490a05224e3ab823312862524716895912761c6438d890b1272246c70a8c7b0402083c267825d03a2198c2578499096e140c469857b127e1e9444982de907b04940d487ff107a2bc211ace33046938d61ed81d1063538ce36e87c515de388454e80d71c3e245454186dd00861f1457783670f82250c4a0895912c62264451834304020994131849303a22f665ec81269b2f12f433d491583e6214211acc8515de08d470f47058622365a11acae7046a2bcc710868515c227444c4804301d238cc57682f50dc6099c13281d1040206f400c823109b60b1c16785070a1212bc20e84a50f62198c382890915d6258c3af89150d1138ce573823515e62b846428aef01d2010c0768ae71c422ec454e4e3189b6169a715c1ab024d2ec63ab89d1142a26243e787d115d62b8c5d887bd0606212454184db06ce169c3e086211c5a01fc386827f176536c63ee880e846b388454e8c8515de2b8423688050ffe2bb457887171b6229241b987c1128625244ac893b121624e448d866103a238ac3a787a10d120b541588201046a097a715c7ff15e22f7c41e4db18ffe2bc47108a9d008603a47158db09c5b250c4a489591276242c49c891b0cc21e8434481d11c5920f64e88a150f921f2c5758ae3107a38be31187f89b63201457687ff15e21c5c6d8866103a2214454183670f82252449d893912361e843448e2d85aa080412e4db1921625644a18b7106ce2a0c18189d113121f246d84e2b8e9e1fe43118e298f962b8a711c4af099e388a0d6c18702be06b2711c57b0a0538867108e2315dd389e3cf8d659aca2452712c5b915c9388e1c88c849c430e4462587bf169e03bc70fca490b862b9270ec4e50b4d386e29184ac9c3304dc1e94e17898e19ea644c3d907a2058c30d48d78e1a1e9a3a2c73919111d0e3a180610e8908d656587ff15e22014576874f1426) (ReplayFast.packedGroup 6 0x12b24dac701053e1c2a4d9c1a3070211f24d5c29b03ed2646212836904120cfc4bccc5d08ed25d61b48209048216e400e497383b219824b7c6af1bc925b63288cba92d71aac63d4019934600624acc98d12b125564c4895492a726144a9495192fe25424a7c9ab129d24fe4ca893e925b269c4964905935e241247dc9a111f523e64be88f891ef25dc47b48f5933a23d2473c99911cd23964bc88e491c7260c47148e193222382467c44118a501fe4ba807e919725d446748bf92e6232a01bc025006d00b64b6802c8037006c45f4963805237724a2c2bf128901160128044803b020c017801c80ff25bc03f4011802201fa007c00f00fd0036006807e803327b400c495993aa00624aac9d10031254e4e6801892a3271400c494f93ea006249fc9dd003124b64f88018920b27e400c48fb93d2006247cc9c1003123de4dc801891eb279400c48e793c20062472c9bd0031238e4e4801891c3276400c48cf936a0062465c9b3003101d603a801880e701cc00c403d807a006201dc03b003100de01b8018805b00b400c48bf92d6006203bc077003100e601c8018809f22fc02748bd917e22f241cc8bf107101ae47d806a908324b44204823925a208a002c93f000921d649f887490bf24fc42f485b927e216a41bc93f106d1f6e4aa87da916f2554470488792aa221a439c95510e521664aa885890a7254442948af92a222da442c951110921764a8885c893f256424f409992b20262436c95911f121ae4ac88ae909f258c427484592c6211242bc96311ed2136465884c8ac724142b14185920a06120aec90502b9215648288f48fb7254c3ed4853929e1f6a2b1c8e70ac5213e47285628a77238c29d449f919e127a0c2c86d03090576435815c8133215404c484d90ae0262422c853013101ae427806a90832134035404f908a013a41fc83f009d208e420804e800b208c002443d8eae10f265dc01119752e260198b889a73029469c4b5b8f7e2d6a70ac6491ce1383e1858e0e9a130ebc7204c4d86063132660c6af1a112db63298cc08b0300f45b640e38062038a170c08705c102de00f80b685bf021c16f41e1804207820efc02103bd084e0198212842300cc10844d7806a135a25bc023096d01060448580803b00740204e078db21f126eec29b1c9133161d08850928b023c4a24cb9805632e2631c039198913b601e84ec8b1302442c440cd804e0332068c02701a1033e01380ce81a7009c06942f9811e0be217bc08f05ed0bf604782fc85ff023c17f41b1811a06c2022c037008906ce04681b291d300f447440f9807203e207dc03901f503fe01c80fe81fb00e407e422f807608ba114c03b0451040601c810081ab009c06a42fb811e0bea0ffc02903fd06be04681ae845b00ec1164231807608c2115c03b0455133601584cc83fb00a40fe41f9805207e20fdc02903f507de01481f6835b02340d64bb1804e392a4a3c53f1bb91076015841c928b0a6417d493b8612384a490c1a306ee11e248cc1710c1224560308420921714942ec48a38a4a1c2241ec5830a05123627586a6848b14943804235846a20f4572848d0d9628544e8844509060914577848908fe121c221807f114632ac5a748a3846a1b2c50a89d1088a24844c487bb0c9e194c3288019046a274450a8443088a01fc2c287b91cbe0f5c04e80a11c0d20f611a848d088e2bcc4e88a150886111403f883d0d8a191c270869d0efa224e3e78aea907b2b9c572824515da08d4241848d090e110454e844715e6274450a8443088a01fc211883c90931494327877d0e0120f657789d1142a1384368893b109225944a3894516e20dcc5a7883d149121263f787cf0c2a2bac570864f0efa31ba246c23508fe111c57989d1142a110c222807f091a2b9c50a89890f9e1f1c3e88aeb15e22b8c324872b0a4a1c243f58279173d123611a824513a22854221844500fe12345728aef0dc616145a785c309be292402185088d4314942bc448d95d208d42238af315da1d5c241824515de121c2208a9d13a22854221844500fe108c572848d1092251c4b286a090931ab448c89451c2a2ddc10083731c7e0992350c7ef0c161854570849189be169a246cae515d208d42238af30eae091457786ad0906121c2208a9d084611b45098987091a2a0c1b387c1128a2504449894712c613e44b288a30fde0d04305861501ae16b4570448d95d2091457786ad046a120c23f848708822a742238af3088a11b4509898706062144199825311262ddc1b98b4f149202ec5d84245846a111c57988091c4108d63508235091612346318aef13a228545728b4f107a39e211acc6315de08d45728e7b142a2744350849112420bd424a81a9031224545a7423598c62bbc11a8aed0d6e2b9c35084910d52274450a8989121621241748647048a32d425e8e529c0f391c73c42458c8e079c1228e570d45242e5728c631cf62bba424c647092a394440788490e561cfc3a080630356057c48583d5061e381a728c6470f0a1dec3c3807f1cd6061c35183d50432397c4244e438086049a350c2350d422bbc5ae8805101638ee5798e218f8e2bc2424c67b0cfa212426381f100c51a865748235101a2bb43558e8315cd12464c489d1046a1aa42488e3b0d42123417782e9142a390c73444918d420bd424882350d522d743e28aee9c33)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c41b883e86f729ec4048adf100e2d1c16e83dd1dfe3d4c5798a7b10122b7c4038b4705ba0dd41ee837b14ba16c47ec8b05118a381c453839b156210941a0899101ae300459c4f5394f6202456f8807168e0b741ee8f531dff31a44618efe9ea729ec4048adf06ea0f747a94fd994f63bfe77f8e069faf20bc4834ce38fa62c8c5a58ce31f9f16f45794f878afe14dc3cf4ce38fa629ec5a5837d169a338c4058adf07ba3c5c59787351f9e250c6348f869f9f1f0435486b51eb62ce27c3ca7b16960df456f83dd1f9d338e3e98b4b14f60df45a386bd0f82250c6348c67169a3e1c7eb8b2f03b60c7c0548ce31dc93f5e3e98a5d14f60df45a386bd0f82250c6348b23135e2d643f284c90b6e2c142cc80a9017a0c7c0e886810c9619347554fd5818e3f327e9c0a90b353f4604a80e29f0f1f4c7e38b4a99c717d46718f869f9f3c5c18e8f51165d3f362fa85969f9717d45ac4fc9818e165a7e3c5c316453f1636c867c86f70dec6634c7d98fa0c727e1c5bf14253f0636f87c49f7f3bf450b4ecd81123b327dec6c10f893cce1bb8f329f77048c0928167035d3ee61cd87c49f6f0eb46d14fb5840231e27d9c5b116053ec63668c6e9f5f0e6c6d148d991b2135a7d6c30d0616254a7d5c5bf15953ea65668b9315a93bce1ee8ef29f4f16e45664fa58ace16227d1c4cf09593e8674d85de9f3f15b42954f819f0217627cec7230cf5216e42d80b69f371a044d587089f3326ac33e4f97899e2de27cac6bf0c8e1cd433e4f9388563e461ee89209f1f0c2c7c6c6570f793e2e2ed8f899ef2165a7c3c37d1e2e1aec78a8ce187b633827c2c5b716053e0e7bc85de9f03064c2ef4f7f844e1a9a7bec22106a93dee4058b0e9ef3058404e80cc9eef16dc50b4f758d6a08247b9cba70f813dc63618c6e9edf1cac3f54f6d8b7a2a727b5c72b0d013da62de8a669ecf25245f1868e9ecb10ac7b1c3e11ec3068c23c4f5f940a0034008800f11f13d762db8b049cab17b472a4f5b8c8e31fa7acc16b024d3d5e574875715d93d5635786629ea70c747a8c0a91e893d3e00788e49e9b003c4964ee99dd202da7a5c6490d013d2607783570b560d6c185830d0b26128401d4f4789921a0a7a2c4c90b313d0e07781229e83170c4f74f3f8b6e27ba79ec4c30b253cee3648c6e9e73192433e4f37838a0a0a79ac87d04753cce1ee8f289e632b7c2128ab09e5f0c2c18689049e5b020c043824285770ad415d823a9dc70d0472e8ee301c5353e50489fd1a9e2862795c75715a93ca605989211e4f31ac18e4f258cae09dc3814f2387c63c8605a831c9e3f0044006803a9e37191c3918f1a9e3b192439786809e371afc33e4f198e3215fc3cf4f1783b61aec450c8a106353c560ed86649e2702a42cb4f118ade251a787c4e30d923c363b4869c9e170c343de4f0998420c7a783c71f009e24aa782c0ef18013c0e51389e317813c060ed881a9dff26cc4e08a5d07362ac240dcc6718d2198c40d831e9dfb03bc2d44efb8cfe19ec15481f69df30b7423b4ef781de0d5a0ebc1d706353bd616e89b29de70b741ba84769de310ec1a04eef8c8e1b0434e4eed818e1672775c4c309593ba642d883e943b2874008800d001e2382773c2dd13213b963e987d916293b8e42f884a9dc33b841c1837914bd3b86532837d15013b7e76f837106fa29f276fca5f06ce29824e4c3dd13913b763e9861d8fa22ae2306c60d1dba2c1c30e8af69dbb184430a8af48c1b2c8c582860d16293b6e13987069db318ac31680109daf15a42b985089dab3aac25485aa9da7299435c8ad89da30a046444ecf94da16dc5344ecd8afe15f45e04ecb819610341994ec99d9229841c38a429d930dcc1b88a3e9d8f128c2ef4ec595521c545524ec38326051a760cb2f0d7629ea75fc74500c6132c3404ebd85960b3c0e74ebb84461a9a75cc2811cca1c0a75bce650e013ad603e856f1d671c2c4da82829d631b2434e4eaf8f9a1f245604ead8ae615bc2564eab807a00e42d54ea9832e03fa753c1a30c893a962b984ec9d471f2c750c7c916193a7e215843b15353a765a08715165d3a6e0c981449d331c5432f4e978cbe239a72bce5716761c545944df5805237d274aca7b1672337c5584e938aee1e44748c0790c6d3a3e014802706693a3632b8633860a1ef2317c63300f618ba745c07700e618da744c7a90f5e1c02743c7cd1d0b1f1c5644e818caa1ef273fc19701f539f626285029cf712ec28149f998a627e273cc197020139d6328869c9ce31ae435e8b2a9cdf0c143de81c3066139ae1998339060a07e2734ce6914c20dac51f4e6987020da45214e578e221c5c5934e538b2e164c06589471ca305142ef4e4b962e170c5284e49954a276453e4c5398a62bdc2dd8a4e9c7f005c0e585290e15388632a8657003137966ee86070b2537762cc816f0b2527565fe85f313a932ee07a835698f71f2c3e68ab898a716dc2e18a4a97ff24fc2db8958897f128c25f89e093a3004c18389d093f32c7c58085b914b127d65448a850b6e2a4a4f8c313007200ec1ad49ed80be05124f4c029004e0ce24f2c03d00761a9a4f0c701136a1d324d5c1bf1355277635e87c093b3076c5ff49d58ba217dc4da806293a3030c4e6c33506660a9c0fc49c986ea27160ed831a938310941b48476937b192426189b98a4e) (ReplayFast.packedGroup 6 0x201c4d149a19bea0166003800b0012016431188e10c5601fc02b8ec300b61f64471908b134141ee2de892ca0ab09fc1ec49a18faa2682674c5a50a05016602c907b0ff6269a02cccb700ae06bc18a805900160024003894f0842421465b8995209625dc0138025001600240039053023e035c82a8cb7130a0fac825897712fe0d840058009000e0ebc4728341114e20044628ef900310cf61b0895b12be226c453882f063633a419e5085996e26144bf805b00b2002c00480070846109447183d1210a1fe2848c2c70e05423e13f870aa11b0b44234508b84fe11641ec5089850a0f5a843c361085e03841a04f2187d23c82667c361084a333a842c2cb00fe1e04142418983120402841c8011345420638b87e2931b26342d88994a0ff08a43535077805600a435486b520ed376e6ed8994a0fb0fd441188b4996f32dc0058009000e24b483dd05f20f30024003800b1bd141ce2e18994996f001c004800b196e20244a74c3b868230ec18e4cb7996e37d2827c5c311ed32de82787f5196d41ae3118bfe8937126c2894cb7a09e001c004800b0ffe253c4bf8803125a41ac4ca880500321f344718cb70f82250c61e805b001600240038ddb0f9223ec64a89990e2e1f2c3f188e107b618a431383d104fe01fa833c8ad0685413e83387f90016002400387ff129e111c827507197460d0a833c00b0012001c833845120e2256431687ff129e41e483987cb11c141ce02d800b0012001c3e688e3028241cc2f050798f92268265bc6a9005600a435b86b1196d41de65a899ca0eb18a42ec50738dfa0f62838c00b0012001c401892d0b3e002c004800717fd41b65ff892ca0d32f8c4a48b76a0cf41a43c19066989308241b88c4913b92f9e104906d17cd41be1ff83d0a0d7016c1af836720d541b602d835f06c641ae747897ca0d301fc3c090679342002c00480070ffe41963e4894ea0c70fe41e8506186be0972641c2c505f11d763ae8c82a093412423c415588f6055423b505f8b7a265282ec2d71cba1e8282dc21b08920d6a02dc05b132941664a8842b0612238a02dc00b0012001c02d505784fe1c0a6edc00b0012001c2f185ed1bb6255202dc05b20ab24b42de8de99bd22552824c19d01ae009c0128109023e25da67cc431067d2f4e35d89e983b6262667c87c0930706640c983d480b7016c4be83031306001c004800b131227a45e98953081e1f344a74bd380b625f44c489e90606015c02c846d083e1fec4d787d3130526266f4898900b625f40058009000e0e9c47b85bf1329016e824800b0012001c5e9894f100e2024825897720a61f0c02d505380ae009c0128127024603b40d7504b932a37a42df8988a0870b7411d4bd3801600240038bd320861b6437286cd0dbe266447288f500321f1c38b89af12de0fac825505198c616aa821c35f2092002c004800720a225dc7a1897f06c2410a7a1c027004a3d0a828c00b0012001c1bb904392a6200c6fac7c7135d2f4e65287bb1bea26648248de9131200ac012800b0012001c28387c5099e138c47a9043016625dc1d783ad073623944c2897f03b61abc1f5820917a60c6a821c00b0012001c82188e503b61abc5fb89510612413e3e68982a08737a44c483ab130a0fac18e889b12b6410c2f6899493830b744e0504d824e048c0c481aea09326346f490491329016e015802500b63e962838fa50a15412e4018952a09316c44c450478e2e0062822c4b509662eba821c7bb0056002c004800700521f34471830311f20fac3e387e3135e1c34400868100321c5c4cc5041835e061c81c85daa07f15bc2ef503d8322118281dc30311c540e60c681ae8e3b1c741f687e2a06f077433050358e5e1cb4031503381920cca818c6df0a152e1e26984d5170d40be20a841700c540b609d85dea05712842765029853e0f5a813c3d3053a0f62812c6ab198225bc104890907d62eb45d1868906860cfc0bf843ca0470f8477342b78f3e30543e041bb856e06ec13550219ac20f5c1648e5ea03f07cc33e501d85ba1af43d24fe383b63f8a7f9cff30cbd406e708901998ce24d280bc3411ffe10bc4235015871e0e344fc501388ae0f425bfc1a516fd40463e6900f834a2aea806ca21001e003449f48cd83aa2332805c45f01f53c363278f0ca0130e3c1aa5007873e2142802c62b0f0a1fe2801c18f01f14006328865311f515762ae818317093ffe1a082b906853ff6055831c988b165c2cc817118892ea67658ba89ff7010c2834eb38f763aca7fcc6bb0f813fde007801100713c5e1be8f169feb1da434f4ff3895e164a5f5c09b01990a364058aca84db2fac18e41b983720a341364ff18d6e29ba7f7c0af00093fb635e89dd18220902663c377198d3fae35c8d7383b635ca7f4c1db047d3f9e04480870f4930fe39f8c3e9fcb3cb40ed8a229fc7209c3304fe1908e3f7e419801c91db010402788ec9e2b12d438c8f149ee3191c7b84fdd86fa0dd456d4fdb93922c227b2c3811ec93df61858f7c86f70dec7ecc7d3152d3e661c081a308f53d6e2de8a829ea7080c3444eff8c9e1cac3618f990e05338e2e18a88932310ac7b046438d863d6a1bdc3bb1d0e1f4c5918b4d19c629ec4048adf100e2d1c16e837507ba28ec4d6837b165e076c4e486b9113a31a46cc882b1186090c4d9847d0342190c3d3801d0e32)) (q (ReplayFast.packedGroup 6 0x2ea616d8bc0800f001c5d4502f800e40ba7fbc0071fed30fe0038c3ea06b001c81a4c45800e31127a4c0071e913c7e0038f1e9d7f001c75f4eb9800e3ae2768c0071da101d600380749d17001c7454eb7800e3ada4eac00713a901ce00380728073001c01c49f1800e27c203bc00700ed00ee003803a807b001c01e49e5800e279276ac0071da938160038e048e8b001c3a24c89800e3222732c0071cc937de0038df698cb001c6324c2d800e30b25cfc007173d09a6003826896eb001c5ba4063800e018a30dc0070c352e760038b9c97fb177c5fe85e0a04b05c40b283d49d570d8c8124995800e4264848803d006e165c2c9854d1d56428c2848995000e01cc01c803710121fec3e181af120a04943e9903b01993aae00390912132164c2a690a1095e3aac4ac859711ce1c3401e8037018e23dc85185090f5e00648528913105e16ec49688090ff61b944a98905127e239416e90591f314296354865ea147001c84880770f621622850c007213242444658c3f212a25642cb80c711ee16e449f509f8a8614aa84cc7e52123265484a909112b142560038eaaa123001c84885ff00e617f440481af127e01dc84a85890bea00e401e80371a86047c2dc88f6a1231fac84887fb000e241446585970b2605b42628063080e1f4c47150918fd642644a9909500324244496509d8a7e14a284dc2a305f5424600387bb007600f42cb8327213623e4634837912862ddc84887c0a1370f6c054832711f20de418e5099800e103c23f848b07fe27c284bc163028941662189058a12b201c4cac995125941ae38b8660975f001c3ff8809125a24fc207807300ee2ebc3f5906b0c6a24b483bc007007200f483b4d4382de350c301509385360a0a06cc00701b1424635486a311e94216177825ca0ef16bc5ff4baf8ffe2ebc482506b8bea16f44aa4cb782ca051a450c36711412ebe00d87cf11f5006e003801b0e56239c65b892d11962e7420b872500322ebc4a9907720d62dc2841c95520f716f449f506b929a20bc00d872500322ebc4a9893f20f641ac4a8507b800e00ec01c88f106ba0d644728423071a41e616e8f9911ed41de1af83850666031447b506b800e006c65b892d0e4a006439588e711962e74386836d16e2250c63384170d6e24fc33081d1066e0314827401b800e32dc49688cb173a1c9400c872b11ce1cc4386830311c6006c3e9890481b31d3c3ab89e511e9006e003830112a20c0c47186b700e601d403b87ff127e254c230842506da2dc44a489411b322e8c82e834100361d3c75987f920d614a200dc00706da2dc44a48d990d6e053c01c8037005a006c15b87a11c220b6c4728ecd01b223dc1d180c50245412e1998337074a07e265bc0070076232c5ce84170e4a1cc4399872b00ea00dc5d782fb209641dc1988cb703f141de0038417007a00dc03b83a503f20cdc06584cd20e71624281504b975e254c8258325000e1f9449f8eab0b2e25642d88954a097001c392873300ea11b417d88cb173a105c395893f20960314065905f91ee414e2df8954a097001c01d80371cd632de3728264975f2654404892c932b001c7558bfe92ef193c353461f8c3e10d43f7497387d61f8a466c4b509662332470c66112e6238215dc20705761a22470c1d3175d00961c884411275002e0ea831e80130e441ad400780160024003907911c241e44ca80250016002400385bf0b6225dc4ac839b196d1566327877f20ad010616e8e111baa26cc2ac8040a093063c07d4f6b8d9631da7b0c807129d3d2e1f381dd06450b6616c81d904753d0e3e1850a9d1f0f744b74df581ee0d726f4c22b059e42426edc4cf1bf132de7a18024935f17644d3c5770e01268e3c086270ff126761a985ae93330b0c17d49858f521fe24bfc39312fb03bc62548e1a0be24b215cc2cd045506de6b287a480ff0b3c115402b857200aa02dc1b7063500ae1588476805319247b54027880a0cda012c02512fa32dc4c2897f00b600ac013800b0012001c014899d0846109421888e3135e0cdc1ed8405129e376c47087e300fe1f2438689991e9623ea470c02512fa001c005800912fe32dc4c2899d00b6009c0148337132a0f6c19a8431135e37a44ad895f18b620bc7b089a7074a0e9c47288f713660b74841407f87b6016c0058009000e1f8c84087c90f961c344d188fb11c21dac3fc86290c4e01fc845827f0bae1c1a4cec99d1bd300944be805b06be3a3a4cec02512fa32dc4c2805b004e002c00480070052267445388ad118a25347b08df4933b002c00480071bd2231462d899d125a3d86012897d00b6009c0058009000e00a419a907312ee0e8c47287c10d7641dc4cc499d92fe0cfc1a080d7004a25f402d8027001600240038029066a0e941d388e511ee082406d899d180225626fac9a7066a0cdc4ca83a707b63d8447b4de992fe0d04012897d196e261402d802700520cdc1ed904883af0f9c0eb4be788b20f424d0c3e706362636147847680b302bc4264025800e002c0048de9004a263202bc76b1031009665b904b12ee01640768057004e009408f90390b5101660058009000e37a465b898512fe01644d78431209625dc02d800b0012001c4d0894f0f9e23ec83d87bd192a414c3278999075e23d447286af17ce1d5c6fa507b932a002c004800720f53b0e365869e9beb) (ReplayFast.packedGroup 6 0x40c63708c249b8f1e5423687ed102e371c81889fd075e315c6d450319b8e2854794c5bf1441394e367823104b9371e418804100a2315c37287c5075e165c066809f0f79055e0ab84789b7f02a418e80c9140912fe26184be9b7b1e443814da9811a022c0288127024a026c0694d73874e368a6a0c36d06892ea616b8ba89a57300c2344d0d8722384a2b0c0a51b7a0c3c46545578aae15843cf4cf18a4e17625b9c6c516e533b616e847c99af0db468683851b8e2862446c335013637da020c041146a22346d048eb895213b2149c29308ed22360208a3511d628e46078d73094a165c44686571196026c66b85ab1aed09361ae824d06ad335e6958a2500e201bc03688eb1472303c2cb8d73094a223432b88cb01863d7c0208a350c9e28a435684af017a27f41bf87c11286319c33181db1402014c0fe808f0116133c2788df904020982446ca2d1a5635cc2578041146a2894048808b19e228644468509099e138c51486ad19ae28c43a8870f1935335e6958a25008228d46b98091011614242718a290d5a133c2578ced122e2f8c63389490cbe1f0466b8d1b142133b66958a25008228d435688eb19da28e2446ccf1143228b44758a39181e165c6b984a5095e010451a86a909e216ac2d3809b111a232c0e181c91b521b8c5008dbf121e25243e0837d070e35045024dbf9ae612bc6958a2511d628e4607806d00e2197c331870d03b61fac3fe8a050c6a10147294da99a5628940208a35011e022c51886e720c242926b9c8eb1472303c2c94d6d884624826abc64108f934ae6958a2100822ed451a4cf1944201046b64ced99da33c2695c669008228d44188d2a91d720c44754d1182860f5a475c041146a023c04588eb144235cc2db85bd0b86286450a89fd16b22e4c2d385a90b263bf405e8a251452133c25484f1022628244658d57038637e41338d109ae728840208a350b2e36326aec7150cc123ae4758d5c9adf0fac18e4d2b8b26368267dc5bd14412ed66048d8c91d723ac036806f00e2188c3e58a1c91d701046b74793905e3bd234cc3db064501064188091011e022c037806d00a601c40208a150b2e02a44758a3119f628943c9864f0ca622343668da3145a030c284835f1ebe07f434c90ed04c2280435c8d7303b632823c9c831008228542c984a519f628944758a310b2e02a42578091011601bc036807114521aac6958657119602f406189fd1ebe36fc51e8bb50f2625944138d250cc625ac0ed8da89b7f200c3fd8a1114720ddc38b83eb0cbe244c617831c9a5728b43e78a3d0ff634aa6d4c4cf1b5133ee418804116b22852475c801147a23864038d528cdb18d42d440418122022c02a858b0cda374402090311461010667d80550b1619b46e88a2510621eec048808b00a6142c28186a90f861b9434a84cf095228045148dbf147a200c3fd8a11147228842f690e31186245c49a8f291baa1d442bf8a2d0cae232c0fc8041121e25743f1897321e101060498a01144a1eec4d8808112e2198432f8cc103a612cc502800511c2273447583ef017601044fe50e38f76319c61e866119821f8c0e890f09b7f2ed46df8be312ce1e4a6e8c4a5099936fe048808b0a16140c34a84cf12d628a23c9cdbf0f9e28b43e9879314192ed6037806d00e2015430590e3143228842d385a90c222ed42548a1d0a56176c32b80a1119533ee3368a250b1620c4037806d00e2015438b870f147228b43fd864f0cae19545108a3d1452232c2668dbf1ba225ac5f189670fa628343c9860b0c222f2c50e47938cae195446587bb00de01b403887ef0fa2108c50e81431b82177a336c6490c8e0244047808b00de01c467d8a3110021b4c3c987b90cda40c2879c1430bbd33ee3248a2d19f634aa794c6b30d0d33ee36c87c506be192451686471452192c4188091011601c440487fb1422288451e8cfb14021acc16e850b0a1219b426784ed0fd633b42cf83db123e20bc23b89b30862353a67dc35f0c9a191c418808f011601bc036807107320e941d78a0904623d7c4fe843104c23ca43378cfaa1e3336450250ef8ed628b2876c0530ca6191c18a81fd0c9e01bc1428831144a28b43dd83db011e022c03680550f9228e43f5870d0e8e201c40587fd0f5e28d4508837907ba2f4c5068a0107a2098410f8468a1d7391411450e9811a022c1c68124a1cf0ea409250e5824e049404d8100a1c7185451050e18192165a86fc5092056142a86ec4ed0952129c38050db8e5a130438085750959436622090d902c22e5a86cc3890665435e2098b9ca1ab101448d50d395322b246e58ac0a1a30d6415c8356a19f005406750cd85021c22862c335066205b486250cb86060cc4864c4010806018a863c3050c9a0cd4198867d0cfe05b42a690c58556018a5e6c6570dde0aa45e68c88a1870c3c1888950a18311643c187f8a17f0e941d38044a17b04ec0b950bb8c9a1a0285cc54f02e2018a85bc303206542d62718c011e761a9473a80e90ca600ea859c21d0d3d42c626e86a2a15f2824007800d00222542856c64b0c9a2542855cb931802065c07c50a9860a0c1c84a50a795ba2b1c6f88aae8047008c0108664a14b2dc45f68cd4a07f40fc2ed50a393fa003c008800d11ed42861b0833ea13305b406650918ea22a3a82cca5f151a29f45488a811dce29fa81dc86f15f5))) (q (q (ReplayFast.packedGroup 6 0x34566078a0103b228f404087ff142228d41b68cef0e9623844a08ba3128631a44b889fd011a022c037806d00e2346c7af81db0682352418f4c0f83b228f404087ff1422303c1008a3506da33bc3a588e112822e8c4b889fd011a022c1a180d70249303e68a8a0d19de28d43a5865b011e022c037806d00a601c412e81d11b42108c6078f5f03fa258c450830f1c99303e0e88a350e96076451e80810ffe2844470894318ce303c6bc4f49880a1faa6d0c08b011e33bc12e81d11a2a28340ec8a3d01021ffc5088a3506da1d2c47089411746250c6348c67181e25c44fe808d0682035c08e80a9063e28146bcc4051af134560ec8a3d01021ffc5088a3506da33bc3a588e112822e8c4a18c6918ce303c4b889fd011e02340458d15067e0d0410080d704ba04740e88ccb140a0cbc6bcc7eb0e1a1982677ca3519de36826accc050a0533be0ec8a3d01021ffc1af8a350e962844470894318d2303c4b889fd19de0f6c6df859699df02040ec8a3d0ffe28d43a58a1111c2250c6338cee9a433b343d34cef8102303c3f580810e1a303c3a58ff2810328d44b889fd00de01b40388a3901021e5438b88191a363d7c677835f07522f4c5004cef80e201bc0368d1b1ebe02043ca881914721c5c51a81d9147a2884047808d21c6111c24a83db19de250c4a08c3d18d22e8c3f185e30bda28546bc897113fa3d245048d211ab133be038806f00da346c7af8081146a28845b885bd19dd438e6b58a389a3728d44b889e9a1ee27f2040ca3512e227f487b8a311472438c0ec8a3d13d21c544028a1100de01b40388f5f07d6076451e8a31100a284451a83790f521d2c4b889fd144201042db8a190dc63cec5008a2903b622840408a0893d3438c0ec8a3d100a28443a58a3512e227f4510806f00da01c42db90f714323d7c68d86e313d22802877c2810e05438e87781d9147a2014508874b146a024404588e11286319c871850aa1df076451e8091011e1c3438a90ef0f711d2e51a81d9147a196c35486ad0d6e28a4518874b1e1a138c6bb50f7944216f441890e1142943d60648336a1e3243c835c9490f8135ee10b83549a6b004c0694d0b87460324721497183b228f451089710ff635ea4b8c971122630bc0ec8a3d144201bc03680711472170c51a8831100628446858f5f06ee0fac2df831d1e262852685c04119ae1ef267bc7f30e05335e1818d6a92e325c451881d9147a28844008d7a92e3288466b8a290d5633dc51c871720d6197c3ca8d0b103225c425780410122022c281850b09b61b9450081db1a6a2812685ca2103b228f44018d7a99ef076451e8d0b19ed43a600b84cca0c30f6c63a4cbd889a32f26bdc5c31469335e5108d0b146a34c44b8c5b9143107664b88a351442352c66b89411746250c634807100de01b46bd8f5f12e228d40ec8a111442023404585bd0b6e20c450a8a191a4634845048d59075228040ed8f13063d3566047808d0116049409380d71b7e35641a04cd780e201bc0368d7b1ebe25c451a8a210b8627f466b85bd0f8233be2db8a151a42286266bcd7b12e228d40ec8a110cb6014c35486bb14020ea466b8cee9af725c451a81d9142241846bd8a14a1c712bc32f4d7b9442023404585c31af541864b88cfb14693d2e633865e9aa70054066497183b228443e388091471020607786ad11c2250c6348c67011a022c040806f00da25c4038811f024a43a405483971ebe3d2c50081db17a63d54191853707d20fac7834d179442170c78289fc85c30a441704cd7a1c607f25edc0410f7926c6180900891c328843e085b719ad08160de81f883b308140ec456187063fe2102c0410fa6345a0ecca21136202044b88a0908622384500836917b624cc51481d9146a1aec7fc8949128225346cc8961174620bc2b087ef19f228c430b8619040a0b747088f19108e055466dc71b107524ce1b486af1167082434483f7923e22b467c41d99aa6238450081d90d72336a0eccd53100e28c45ed8a09086228840ec88c112c21fbc30a8d31143107664708a0105ba2f6c6a98c0f0fba28241b48431144226c4040815508f611dc0cf83db0fd61c343d0893712661f4c41388a712c2198467c875d03b2076c10283f711662e12670c75719b52f6e8308a291aa61d3c0208ce1100e28c43a98a2d17b61f4c6c58a0c97b7354c60788e100de1fb4036846d08d201041bd8a0d21e22f6c38150f1808201bc3f390eb0d9a1a7a670c46d0fda28d440b8a0911c228041b486bb1aa6303c037806d00e243c47af81db17a6338445050f18fa61f3c5068a2d080a43b639287eaa0c328246a9874f11c228041b484310eae08245188807146a2e9c8304dc797460cfa666c3cf0f7923866e38a31199a238451a50e3811e022c13381bd04c933365048dc7146233343a7836d20c225045d187bf08da1fb48718a290ebe28b43718091011e1ee43928812a1c70104365869f040233e2830ca2100821f0435685b714523cec50c4ccd9b8e28c45048a210122022c8308a3506da15844b28c5b0f821aa435685b7145214242718a188ac328241b6843100de1fb4036846d08d2010403887c70fde1f3c3e987d11472182c5168a0d143a303c39285d90bb6149c0a1856111960a0486a870307a23d7c3b483db14521ab43e088a1129207445f18ccd039d41866e388e11461) (ReplayFast.packedGroup 6 0x11da0abc94d105e250c61e83ef02ae1f8a82dc5a913e941260798072a0270654053425580820954022434788760d1a801c0e500e53c7e78f8a82a003067c7664f378432098a794c2270d3d3c7e2d88a88979b0104293851f0276050c0318bcd00e93c563af89329e0715042954eeb86c2339275dcac3157a298c55f8a0b1532271c6514eb5957a076c5314e499c922982755ca8114fe0f8482c4e8f832a118272ac5e10bb205940a24e5380ba1822726cac30e2e2af271fc0a1028937de5408a7d148229fc6ebc36b084a3d8a6dfc041001a3fda6dbcae91b5b2c642df8a529b532c746d0c5bf14ad366e5489091151936363438d818d5e1aac53a45eb9caa2b942f58b069af309ec1e84d779aea17842ec81650a8e18226bac5650a7a16226b8c41d0bc217640b2854b0c1135ae07685a89abf16fc52d4d5b84360d526a7c1af0362059c02181229a9705b42104d3387320f640e2822a9a630b443c64d2f8082003c008800d129d346e28385090a8a133268bc19511d1345602182669a07010c1324cfb859e01b2677c0f70b5133865518a9d19bf16fc5214cdd8b7e292a036c04100d932ee020862d1db2003c00690af007600e41ae4ca38e2e3aaa466c3151199145632a851497030d945c0478b861a32ea3c4c04102c2018a302c78900fa1e2a300c60100be1812466c23306f5008601088cc98931ad46244b87806a2e1a28ac51521b531b61be8bd2897f129425f4c098f7638fa4cdc99b1e052ed61ba8e8e83af0dd40eb4a3d8d723c5251cc5771d69157601a855c946b194c75d4a318cae4332514c77b12ed28961c8905a94430c248094a198c963baa50ac2c71e6d28460df9092941302848014a018c9e40024fec5070ace142a4f4c041001e003400888f48de30104007800d0022254a048cca30101022e0509048810301040068011001e2792038c0bd014d01be0208c6c80db003c78f40539f662bc2020ca210102289402086d90de228d2028c1f70d0101060208081144a28840288a351b36337c6978a1480a302046048a24808328840208a3501022ed45124041941228845088081144a010451c88071462366c50a807100de01b44f48f5f06c2024404585b10b7e142450c89fd099e138c7038a29075e1fec5008a3d0d6608242188ce11bad0106508807100de01b44f48f5f01022894510804100a20fac3868cdd0cfa19ec50a81d1095e17b47948cef14120d844658897113e2e8c41685bd146a163c054805299df01443868cdd142a3ca44fe8a211a66337e0408a2519af0e6c7034a118102289466b8a351b3628545088a2119be0eb46974cdf99ae28d40408e071449302667d8c09142933760408a25008231fa66bca210de335d450c86f11b1930ce1c4844d06a91bc62cf86f101022d645124bfd88760cfa4f4c081144a28844f48a351b3628542df89fd17b70e9c70349e99442170c4f44a2d802607b46fb4a0d87d6232e1b0831a911b10c410490a090630c3c3de433d8612115c1aa408f860203bc1c68358811b004c0664055860237dc446801321a101460288bda80a727f4510808d011616c408f81271432353c06b83af1a620d0c5008209145101460298a15144234cc02883111ad5014666b8a2100a62854697805300a2034c02a807100de01b47af8a01142a28842f6808d0116023c6d483ad14220fac4b9811f141202045128091011601b406b8101067a1094506830f119612f426d8502811f040c510833b0b62353a02ac05300aa01443ee86090102289436d808f119601c4037806d00821f1c3e487cb0f9a28f45168a1d141a149c5fe85d9079e1fc43854053810228940298830811f0204512808f0116079c0e38260981f1b6c3a540539442352c61980530102289466e81e7119602f46074cdd80e201bc0368cdd1ebe014c0408a25011e022c6078cdf0dba099a66fc081144a0d7c1d48d7114221f041f5894318d236fa607cc0f0b2d33766198053010228940f98cdd1b5a03241d183349867020451284c31aee167c3788592981f1f746db4bd98b2e026c2d4474b875e1f12029ca0100a61d2c6ad8a34937b10c485048319b3628d2029c74b146a014c5148a0117b228241b887c112922f8c0408a25008201bc03680710f921f2c3e68cdf0f7a28b450e8a0d099e0c4418789bd1195014e3a58053146a20c40408a251a2e2d6a5ecc081144a1f243e68a2d141a0c2464a40538fba1f1c51e8bd90102289402980550ef61dc43a4864297b301bc0208081144a1ef450286c30d3d28160e3822892e3080461948e18d1e419c48f474b8102357a0ecc3af190902065ed808106061d2a040c1d9147a02043fd808103b228f451c8801100628c4508871700e201bc0368f5f11c2282404081d9147a196c029836107d61f34506830f03fa25c450081db06362274400890f14621ae43304971810225c44fe808f011601bc1d78e5304cd2386184874b941a02040ec8a3d0ff63602040ccef12e227f4046808b024e076451e80810ffe284451a807100de01b468d8f5f06f22814504874b11c2250c634804101521ef41848d030639281667781d9147a02043ff8a110cb6014c6078d15084610945068bd9140a101486a8303066235260df81f897b3076451e80810ffe28446078a01146a0db4677874b11c2250c634897113fa023404581db17b1)) (q (ReplayFast.packedGroup 6 0x12e4282853d0959464e031840b23253cde0f28f36a433152c20552178b6e2a7a90ac77b0ff1484e3dd8334a39f191c10c91cea423191c34e86a70d8a08a2907c64f0ef631ba906cb6b0192165c2a58e05205e482e0f78338a41303b46df48bb917610fa800d00108f5481e32386c50d3d48161c18ef8a343138c8d05203883a14128fec62d23f948065c98c010c5a18ac6df50b58d9242d28ffc0e9014d47f6315806ca2d3191c8b451fb81ce0ee28fcc30d061626528fbc6470d8644328facfeb0e1e406a8f9c19306120f646f0829d050946b68d6862d0c561fd43f891d519761eec04051d58c5a18ac8f8822723aa1eec18591db0d4d4756113835d23aa169451a51f1861a00341139104a35b46b400991c523e2117422f91b4a3e3471418687f90d3644128d6d1ad0ff2476470791db0b5d46ce01d835ca35b117422f87f3236646d48d680770ca2478c1a986a6a35b3fdc8d651ef861601ca8f6c3e908f947ae077839306b547a622e845f0021479e2cc8ddd01992e5636884dd17294796174825c9cbf073472f51d7a38a18b48eb51e3802213948ce51578f0a455a8f0c45f23bf03ac1ad4ec38ee23b0a8eec5270e01476e274803ca3b303dc8cf51d7a38a18ac00651d59bea0d74882919f234a472c01c4df588be37d28e9c3eb08f1474667d86a296e7191c5b951cf8d8a1a8a8e0c4eb089611248e051cd9036250a8e5c4e90d4d472600680111209471e2bb819905a2003a8e2c0f50b5d470e225806f06020e242248dbf06b1470600791b4a37f469435351bd8efe1df46df51bb8c5a03dc34d85aea373149c88a51b786020e2c70951b589d213ac006803ca3670894329800f0f0a12328d8c011001a003c4ac51af86020e2c8c851ada2aa020434a85aea35736fc22e8cfb0ff146a63c087f89ab70c041c58d5aa34f132c2c951a58ca6194401c51a3819e01740fc51a18da21a928cfc7850f0e36fa862c1f5218a1a028ceced90b5d466e26f85aca333115c3fc5197838e07041305195860e0c1448242f985820be2625c3931895464e0628332a323087c1ac518f8b7a2c5a8c6c07d00f6018c0a3852523160bf43a182aca3171edc3d782ac881710342058062a313176c2ec813b0a3e018a8c3c477230b31ac18d518387360e640224e61880e39828c0c3990f8945fe8bf8a4706da290a8bfc38506e62a6a8bec7d70faa2ae28bdc70f15f945e616e8f98a2ef0f6c8bac1e5066145ce13e800ea2e31ffc1bd516f8ffa2c128b6c3d70322051a8b5c3fd07f6018a8b4c6c30121459e3f5905b8812101c031498d866234fc19b4297808627e2149c29705250a5614a898c9fb3165c8ae80c714fe38fc74d905b15261fec7ec505b8f7e416a8b2c14700c60644203916384ea0f428b0c3cd221d457e3b6876f0019457605e8596a1af435c53786b51649435e35686bb14e1010602090d6a173010485c50bf808242fa862c0412189432e02090caa18f0104863502f808240ba7fbc0411fed30fe0208c3ea06b010481a4c458082311275fc0411d7d3ae60208eb89da301047684eb780823ada007c041001d0036020800c802301040084ed980823b62702c0411c091d160208744991301046444e6580823992632c04118c930b60208c2c973f01045cf458180821602134c04104d12dd60208b74808b010402248e9808223a2031c04100c5186e020861a973b01045ce4cb787ae0f440c88cb6a2b70c6c18f866302b214dc41f51598d5a077433082970635455e27086a4a2ab0104036800d0022003c01e86a4a2a71ab432f4d19872e34628a8c7250e0d453e02085f70be6018a8a6c33503ca00e28a5c16b0b2d45261bc8b76800f03240035147854e07f28a2c3971ded450e325864d1259450615483369e9b01040088f4c9bc7010431386291bc544fe0208e050e91407e02081f3203e19fc2a690c4a27b2d1c2188ad8a2771694754513988620d02864c0412191001e0209033066a001c1538171083d44de15582a9067144d6062839f1cd544ce3668500a263108c3fc512f80822e743814f4f808200447a74d1780820d643518d170d3d44b62b8912b8bc2304c2ec912982ca38fa893caa30b7a2ab2892c5a92247026c07c4e6788b20f4416587f89bc3066473348b19bc23d52148c36304121abc0ed86631212244c5d68ba3110630bc344868d067e0d0c15d823b06360c7c2af817f052211bc0ac8847116144863dd86a31cea371e167822887bf0b747cc8a5b074e1ae423b83db146e27cc4d4820907be2b1c181833103a208ec6e3887a87bf334c23b8155067e0f7c4548d9917c61a34344855f0eb63b345c287a70e322efa693c7ef1a4e1a2288fc5f30bbd447621887eea23744645a687cb162944663e387d11625445e5a287c7168d262635b8988a22b1c2438082cb0505444e020800f001a004447151118e0244443834be986da2fa2888c657221f0b24141510d808213245ac867b0cfe37742a782a900c5442e33d86830a16193402181f6a21315b42538528a20f005c2918284980f1b44603510581ea0d72881c311061e23e2880c7870ff138fe0c78e3ea1ff066487ec1910bb543ee09d83d699c7338c52050f9832a16a287bc6e31a05438e02190e4a1b7353c09250cd86e629f2849c57d0f3d424654190678b7a2a220efc209041a077a1f6c3ed05b6) (ReplayFast.packedGroup 6 0x4bae84a8e8a9d2f4bac4f684811d2e49f283fc6cf20fd4bc60068018a5df0f2c3de4e97883a4a9427884af0d52115c5cc90af002200346df8d2f12aa23ec4738c130e2a46c474b8909175a16cc7a686df0d9a1b9400c8f4f13d24bb61048bb6a5d727b420e84810bbe050c1e592d9a5b201d2974cb63155a0d8456d4b6396aa2d8a973caf325cb2c8c971c5bd16954b6625287bc93db4b644f692daa5530c0465849ed883a4a945cc89ed25514b862ef89ed802200344f684cca5bf0dec55a52d980f210742ef92d70bb21fd403e84f125b14b6e96d92dd8fa61f3c56052db95921f5c5a052d98c6e16ac71f81630fd54a5e04e9296a37f16ac05091bea5af3abc56387d7167d4b563fa8812a5a72ad455d92d18b7e2912967caf10b7a2c828c7cac7152a2b744e48a789743463c57345dd80be018420f4481890243fc0078ba10bba120487f800f08b248841e087eb24f94b3656983eb15154b2e0f482aca5931f0c73745dd890243fc0078ba10bb94b1e16e8ad2a56f112440a45dd8bba01e495b52c5965e2d045a38ab125870d9c85252c196464afe2e18a5ca56f004c2cb929724414ad672b92b516592e8632b92a68bbb12045d092b70c9a19dc95c92bd001e05040cc85dd128e0a0438186c30daa1e4295ec30f059a4aee13d81cea573116422d800ea56f2e84240841d146217640cc800f08b24ac493e52b5967e1c3c5a252b3a2fe1f02958c7eb0782177a93ed26924a53e8653485611599394653d856115bd2e8600b8013174219a4266841d00be3e842ec4ba1890213c472886d924fa251c953800f03324a9c007819517414abe74387d3158d4a9e16882c90e0549f695385d9238e1c042ef81630fd649f4956c623169d394600b84cd083a4a9402f8e50887310e457952aba4ea2d2a954c7f50bb94a9e72892a5833206442ee4e5180263942951c45f08ba003a950d295253f0dec742529d956e16dc55d529b86164a1c065929983d2018a94bc161028949fe326927ea52b0dec563529386f62b1293fc30b0f792f1e0f281ce89032f1c240807b002640fc0a281610b2d33fe35381c70f792f1e67f864d0cee49fc2b6856f1f8a2f1a948c123024a059c069528f9e662a4a946cac315b22a4458e8f3314ad4a2e3a88c48a507113440c527f99fe19dc3268fc509022e6493f925925054a2661687eaa50f102c942c38906614a0e03d80130bba05140b187eb101d4a0627885a6a4ff1b5467f525b8b86296a67fc48100fa01ec00b8013099a107402f8061028a496c2338cff0bba15dc888880924fb3a1c9294cff890201ec20e8013002e133402f814519fd49be23f87eaa4b7189c2ee4cffa4b21772240c4810dbe33fa74cc6631d322a3c0ed8a7299ff496c81f83c1090249bc09d83cd19fd49ee76f87c099ff131467f52798ca620c293bc39f206533fe03187eb061e204c1798cff055949d63e78b3ca4df40fc09d807b0c4e2e6428b856d09fe1b8c2d3845700c6111c0d7926ea4e7047c4fc526f8b2e34fc8728f7903d2432a92dc4810dbe120436a925a9ba7374c5a652478b7a2ba26e9cb4b14f62cbc74e8c6d152d120618792471ba640fc1e0813b079a004c937862109fe1b9426285970902018a8bac3a522e949c61d28330a4df0c3c9238dd3207e0f0409d83cd0026176428b856d00c6169c27f86e50b2e120667f8480a4d72cb44f98a37166e29e455782911529349e1048d26890b28ec4fb8a7b165e2ce454b8ca31561120603e807b055a0bf424084850882331487280cc9ba7491c36c8dd2a4c3049c7124dd3a48e374c00b84cd083a017c2a284ff09e21b349359260a4db1f3c593526b8c420c3c2ef83c119fe004c3f58e2500fa01ec93584691cf233141d680d3024549ae2208814a4cb499458252698f8e1f245a05267a4aa2bb2923d25f248d499659185b115e5498651886050af1497e3268830a48f374c81f83cd078249842b685d70a2e04ec03185a709fe15c429287eb061e12bc93286e7248e078c15682ef2482497c9228a94a4cb1b4432989f924ca06f435352658ca601f403d82ad039e0bf42408485044a4392931c2ef0559498681f83c10fd6374c51885d90c42494c92fc7c71eb92d465a88b2a9ebb2c8c7ae8b4aa4bb1fac1ff8816a4b710742ec92598c422d3a92bc331066e0e8c067525595fe16c458e5253969a49463e78b3ea49f224c579524b8b7a2c728c6cfeb14cd33565808af915fe335457e4dd38c4e492c6e986d90c4e492c6e98447061e004c81f83cd078204ec2ec87bd0a2e070c372918c9c4b493c9288e25149149462d885b5149d493e57b8cdd15c149368bc882f1225492e925851722cd492e2ee83c10fd549261bc8f74a487490c549524783ca35c481f84c5079a04ec865806304ae0ab2922cb4515ba2cfc59683792149490e53e8a91151e2a2c5aa90a4a4832cf491fc7c9169148f6204806281b303643ab8753140223d291dc13b02da0f5a91ccb89067d48de2e190a2a46b1f1c697523380c6147c75b523186061c0c3938e6521f7432487d522f832a063c1ec522d831e0284080522b8bee165a914c1db06ea08fa913c6ad0d12489660c87c0887316f45914437886e10e45c24761840e1d8434451c9801e4722911c2f50d960992013c303004d488681f89470bbd487e8ca8336a43b1db43b78dbea437))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc334854b1f8a13c43fa92d7173e4dd499c8b4ea6eb118c2358c2d090e0b24156536d8f922a3a9b5c33706620e34067536982de05c419b535f90224bde26492f6a6ab01ec9aa535d87164c1a990c5f510254bde40886770cd23f1498d528786024a1a96cc1cf00e94a7e1c693069b071fcc2bc4811890220446c181990ba24cbc94f8b7d256f15dc008529f902212046c185d1265e066494f914f114617d42c885d326ba152c27f92b70c6e11ac2338e8b0aee4d1438380a714220a641a783532642097495052b78bea06643139368a53f152c65c8dd1002e28e40084d83a6ba204424084f109fe13ec96c85f70b2217d48a784bb26be360c94f92b70dca4bdc03d8079032a06449a08f2500e6029c18392a0a5ef118c8a7846b05a23c949b683ad0912439295bc5f525ee3a1c7c2529fa6d6203c37286cd253e0b449a08467114614949a283950572178471f8358a53f1a8495b84671a5e470c94f536b9f1e4daa97bd2af1695228e13b800f0cae228a6c1d14f0bea1b7c3718d8325ee118a9b6d37508d5360e6c1876f0eda204c2259113001e0dec981c3012605360e3508f2526d6204c2248483222611fc6c1837aa6d706540c88073061a029a9afc48110224b6425d85f50b2213ec27f935d09e24d7c9b68451089e4daa9bbd3770f02003c9b953778d423c949b9c00d20d94db62fa936d26e61b9436687f3229e17d42fb8f250f864ddc03989d126f22b1c56e8a9526f70f749a853799d561f3475d5377835e11840939375a54e4cbc03a80ff0f76175405353738bea20629b8c3e507c22a029b7c0a700e54db622f845d26d74dac3c09368a6d71a849b4cd2f26cb1f34889535f8902204427d84ff26ba152c278876b16fa13342fb85910bea453c350880510024d7c9b284611d1e062c93953679dc239a456d53658dc61b2421182c9254e195c03a8e9713a20d7c9b187cd15322afc5628f7514c54d8e5578b3716923dd453c53618f9a2af29afc45f08ba4a8c0d7800d201a3d34988904ea6bb204424084f1250206642e88621265e36fc2d5535b88160cca9acd27713f14d5e87289f8a6ab01f423553539c7e17829a8cac7155e2b7459b8b451dce29e29a7cde3269b00449a5c00f269300345ff4811902212049a3c5f525ad4d16185830d00ed3e167c28b20a67b01ec0c889470bc12046240841d1972005440885e10fea4b6a99cc7bd06a216aa96cc41d19720054888c8110bc127b65788b030b662d22408c16503220512240c811099227b44088669254e4444240933903324c9c36c84bd267a4b6299cc9ed26722042952c70320f30f2464a4cf7a1920cda408d079254a43fc8888cf710224c9c24084bb00ee18dc99ed327212941e63fa8cf690234a9487f9111077627b424084af05a2110c22c82c908a64a9c2ac933d267e1eec0a1851f07ae13c48ae90c90b2e448c06085ab00c6101c40886df0dca3fce93587c7090a2d1a408c8110dc649ac7f987c716953fce3e38b050b76297267bd2a521fe44444f6848119e22f2c2ed807511ce01dc1e087eb1a5e33dc3e3890499ef12044f69111179633c403a807721fe176c1e087eb1a5e00f401c85ad231209e402e8037084612bc3548457088e42bc4a98cf71fe6244c487882f12924d0c49688010dca1f0c71088e5201a06bc8729078a6870db43e04ff38d523fcc331871703a2462c00c52a5a22227b4240841d254a43cc2ec933d267e1fdc2bb801112aa01dc9a08f4d0b7a40329a0c6df0d9a1e4299fc707079a177a99ec2d116fa01d2888d111099227b48888669254e120499e8a390db20664006801126024b6299ec9ed22224ce633492a7090233c427886d921fa242c01c93358b5a4b62485c90b0019444699a848113da444487f93372672003497c903ea6734cd424089ed222243fc99c84bb26023a2a99dcbff1e994ce624089ed222243fc3fa9337a5f2176a99ac48113da444487f807d05a22df403a84f10b2e4a5c04d85db0b561fd431b533396964cc63e38b48a2231074952932f25c2176451c85771ba2018488852e1883a4b82997c2d11db64442937c4070812131c03149ed93da49bc33492ef24414cb60918e24a657420c496532997964c242ec5327801a15bc87952d9925a25542d98958a4df4b6493792d6a64b2b14991c7cd16914c862058d45860e3512869cabf21a6298a98fd1b10b66255298ec78f01014c6e9408b4ea0772a7c81d8a68a62f2c7458c8b1b15464bb4536531388160cda96cd31313da19a496c846308ce01f44a393170fd6177c0b18f0b02894c6677087c0a62f4b644f693170da6205298bc81325b31fd496c531592aa24fc2d88958a62701ec4a392a4a623047c1a78126a61f0dec564530d8f9e2b5a985c07d08c14b664f6866909021ef42ed85d9014a4c224f6c9ed24420f043f592d9088e49f296cc9ed090248840a193090bb20f043f583cb21fe4c2c98692d908d14c3622c8b99002234bc3e488faa617115c3de84a525d54c264a384a300ed4c1e18083349d6b3ad453f530595620d9c54b530387122732980c6210022003484a52ff814203ea97ecac1157a2b148528ac2a5f70e8c19949ed93da48840c892f9a52e165a97bc48309124ac609389f89d2f1edc371880503f6106c15649ed883a27b49588e96a4b3496400852f583f60ab2979c5df0286) (q (ReplayFast.packedGroup 6 0x23d44a988e511c624b44a8836d23654d5e24093a5130a18a437186c91d2e13c49c584ff0f7a195c9b39039276e0ecc9ab53b7a73a133420e80610bba177c0fc93b5a52e0cda9b3c05f099a165c06380cb01824d9c970c8f512a62394471892d12a246ce2128f749d2f1b8c4028e971f5b0c04185830d1f5a23e44a788e511ce238c1f08f1712593a5e24093a5130a18a43b5880509e24e2c3718b9b0f7a195c9da92e1098a165c03192970bbe46cc37f8e96a36743840618e7f23654b8620e92e10e0e177c1638e3f06b94ed602f84cd0b2e031c06580c107724ece1ab8355007208846df53b188762a729d5d2f5274e13c497a93ab275f48847e693ad83264a5a9d5d2f5099a107402f85df1c7e16ac5a753a9813a3f329d3c5d91bee10727fbc00d1fee01b41ae53a5a6c64b6a9d1c6210c4a16ac3c58dbf1efa42529d0cb1f14b216fc5774b5596aa4ba453e539f958e10ec5574189824e27440c48122a73b43844fc4ec5954a3b1432f538f958e10ac56e537383b62a529b1c7fd25ad4bd62fa8cb8a5df189c314934ea56f00340a2524d958e2d2453c8aaf15ba0dc421293629bef176499b807b128d323e7c28b4896fb2cf4451caeb0b7a2c6a3fbcdf71511120645184bd09011d7e3af87570ea62cc23afcb330ebe2cea349c3a1066512063fb88a316fa4cf425284a30d2612043728c8f249a49f460d8809080e11a48448d830f7949365cf927c991f4bd497748a38d264dcc95b84810a961a4c36f87f7077612bc35484f1099a17dc2c885f5229e13fc27d86e50d9a09e445193890f76195c64785250baa0f5c8648ff308aa114c91ad2352391323e38382d1268215dc64780769147108c22c844708b61a840d788a3001a40346df8d2f0de23d3c00c88e7023e1c5c32f924d21454ade34992b726e719a433b8fc4a56f12042a586930dbe1fdc1dd85e3095e1aa426685910bea453c37286cd256a4adc93e8457088e49ac9b9936d0f9225cc56b537392b6209c32f935f8f922c9a95bc30319ee07a44644d8386064e3a349c693097a360a844c2c905860ab278ac453061242226c1c7f70d262df425d8d8296fb12942518709254e2df41e685e103324ada6c1c4fb1e2a1a4c25284a109461fdc99e935f1b0618145a788170886004431085789b07116400886271b054d7e5a7935f0b4d4bd622c862700213c5634984bb1e294bbe97785e0a5632a941b38a8a9e2b1a4c25284a30fee120497a8b9f1e2a4a9613c87089e2b4bd43fb8481173e1b8c36484fb0d26128425184af1016101c95286a91e2a4ac45a74f1585920b0c22982ad03a24dcc5958b4b167a29dc59a8aad1e2a2b6a9b9c43924da198c4878949249e4c342b093218b7a29b297acd710fee1a4c25184a109f64a94252819924fa4a9c5be876d00214a9622c845b0022189c3bb85788d27120495285f50d264bd4371880ea5eb4a9426486930fee4c8424092a5229e111422192f50bea1b9c9ce927d1092228c9b9539d972630043108dbea6434a942649320a73711a499ec19926794e663de939786220c3c84a532189021fdc95286930bea4bd499086e724fa193c2ac84690f7a0c441878072a6430c2499093958cd21ef2990c3090dce1ef4327927ca5eb120495285f50d26453c3fb92f50cee4c841fd82f3055a09e493e5393966229cc7ba8aa8a5eb120495285f50d26453c2c887f70a9612bc35484f10d924c84221844508820fec17992f506064e4c9ac52f5877649ac9ca827911464bd29cad2ab1ba649ec936894318ce3a629c9d14f07f60c0c67b927705360f5c2e98a090b594c86240869326424a929c7c30f03f54dbe3dd865726dd48766df921d0a4a1c1a958d2b108d24ace0ca81990b594ac622a85a70c42491600793008d274a9426486929b0b2c0c54a8aaf1702296a349c481254a1fdc22385f708b606bc22b8459229e17d42c8854b095e13c427f84fb27163614153829b25664914349825125611a4e349883103f5491614d82a7060607bc92252b38dc64e3c181924586660f5c1db922d023d361622b938b08b6111c22c86a919ee4e549c786930da24e4c13c88a304621a840068dbf1a5e047c6c2892c8d43189c3c086a09b0b1eec1da92b304ba250c84d8c6707ae050c4738d851c411a4e3dd86a90dce0ecc5dd8693024e490c6ec9367248a378a9cac45b088e115c22c86a9271e4e4c13c88a30e061e049b95393a4864ba49c8d241248b4ad492287c11e971f244a18f4b164d4e3e37183b325614e2e31185a699ef0c0c67b52a589021fdc3548cb90cd219dc36186dd0daa20449525389a54e09e438187090a4a1e42952ccb927124e2c95392f7254a14945ee8708a54b4a9c3c892a4a71b06546df538ba6724aac93d894917c64c5c2de924ea713152c86593838906205a99cc441102d20465a7862325011fde40886d909021fdc99c88110cd24a9c9c4914f270606644ea88a30aee4c0431b538989021fdc99c88110cd24a9c36186d526364bde2e887010aee1e423fbd339102219a424087f725ed3aae7558a948fef17443fb8700a70f1f34562538586620ce418380cea7072044264931aa7030c4c6dd8c4100194dfe1b88f74a6fb1ef4746830700e5444600a852722214de65918af326eb16fc52e535f83321884037801105a21a9a99cc81109924d7c0cc84811022) (ReplayFast.packedGroup 6 0x8246f952e1860e4b82a1ec0eb1b7d50ee3e68a63157e2b0c6248a98a3f347e43de54399c924f3ca0a87eb098e1b546168816a86f16cc55b54358fa62aeaa19c35502260d72a18cae90b7a2c62a17c06d1b7e0d6aa16cb4716962d0459c8a7b25162ac2a15c7d3158150a60508038a84f0dec55d4f319e622b22a12cabf08562b52a11c431156550861bd9412a82b392436a9414935f14944d7541f84e6507617282aca2e745cc96c49a78a4a269aa0dcabb0c2a2adaa0cca9706f22b7a795cf2b15b1505e180838b066150569e7880ea81f2b1453b8b35281e2d0aa09c5bd15754b663818cfb25b21e42a08c5db0bbe189c4a3540f95b63b9c556540d9492299c77a8acaa81704d403154078f9a2adaa01c00d02724f469ec806292f730344bd53cf9c92132440852e186be0ecc18292e097732ee458d4d6995d22a746b48a66a757017409c807505054d5e56c842515554b1e9e88a9ca1cf4b1c5374a35810228d44f24e49a1ce4bd472493ab00f63e044a3851f0fd630b440b90e725ea4eac7c0841d1f9a02a403d89470a3e1fac1ed84ff185a40bc27881751c921204354862927aa4e2c2ed93570dce061c0c7813f1ef21d3c0398fd9024a06d41af839704da26945198ac5166a2c045568adb063a227444b8be317461a243438eeb041e037c5c3426d84da1f029d5d3ab21ce4bd47248481279e1b9c27894030fd613147e6933707b64a2481780a9252e05b440b8419207e188c3f8829d278a44bc3dd9405049a501ca04892ca80f501ca04d15d13f1501e710895311ea254447c914906da09b2a02c09b0071500e97a841d0bb24ab49f353d1884a2b2a9e7d3ab21ce4bd42408849279e4cdc27893d127aa18daa00c3b713994eae9d590e6a7ff38fc2d553fd8f9e2aa29fdc70105961c229fcc36706fe290a9fbc7d31579439e72490e7101d4fd69f8875727e71f4c56153f18fa62afa9f7c1e304b94f9e65c84cd083a017c03085df1f0238fc74d80130b563a4c31b93d38e0e01f41415349a696378a873d2d709e24e2c873862909f61a845a7932527a61eec9f3914f0ba24f649df9348a7cf4b5c87384f109f61a849c58b4f264a4f4c3dd84c50c52165c9f3809f00c64f649f6c00f17fd4f4e96b90e709e213ec350938b169e18a49e9914f0f7a174432b934927d71e0c76d53d3a5ae4f4c27884fb0d424e2c8738629169e13142cb93e700c627e48ae8bff0cae45cc0f1800f042a073a9f4caa515160d9c18e53e5801a4f929f3c0c713f14f9669789e9001e239c00c871722a5439e72490e7101d4f8e0f181cea7c3047c09183a9035d4dde2ec85250b2e4cdc9ab80790f21439e72492d727a635c427d84f109fe12049c590e70bee4ddc8a753df8fc64f763e68e4ca7b71f3456153d98f0609cc38153778d421fe43c193770cae1be42f092b7270304fc039537790321fe43c186a10f7a4ddc9eb938100e6028c052819b035227e29ebc2ef0396078c0e382ad091609728f7c30d23dd4e066df8cfb001e00249c05377a6fa4dda873d2d70bb617649e98e491ae2131427f8597266e4d5c37c818f030e4df47bc90e710314f4e96b8e49090212bc37384f127a24f4c9ead3d524294f4e373864f0d524f4c9e08d7f20d94f5632788490c521fc45148703058e02029e9d29506f64a4c55e8a631d6a29fc5618e4d0cca0df45f689dca7a3193c42485a7180218946df91bd0e061a9c1398a14a79f193c4248cb9099a107403087091f0245cc88a4ff79fee086c1aa835d072e4bfa9e6c7f9277217629e3c1ef06614f0e54e85bd15454f061828bf29bef37dc9ddd221275a165a9dcc571128d4e9614e8336a3674e2c5a74e49a74a13c472492f50ffa202c3f587a9236613147e6902f26ae05b420c8f2527923a2c05e89f8a5972acc2188a98a3674bd4266841d00be01842ec85df1f024f02724d3a5095e1aa472493bb2366152c65c8591229e1b8c36493b925961ea49dc840b277a3c940398307014e49dc9acc0f313f14b2e36486e3274a1ea42a5840b1972453c2c88f25259614942e893c30e061eec9409358a787102c139829b001a47244f4911306724a1c49688e506be4f1c4a852cb9db61c1c7598a11262546ce9dd8e49274a12bc35493c31f02147c20e86e30d9246cc3d586fd2772165c06580c30816018c9658072a3674e949e18f810d92147c371841d1c9212bc35485972772032c06191b2a7730dec5628abd14c63ad453f8abf06fa4ee29e5ce970b2d4f0e72493a527861dbc3b692af23914f0e9d284f11c924f0c99b85971d2e14949e28637279316ac04d9094a78f10ec7ba53c58cae45cc38153c3899a107402f80610bb2177c9e0c7010e0e3a6c0508657050616ac03e8636a77f195c13b8708a77b04d409f91b3a366018a8fdc35d06aa47ec01c53bb9c92204a9dcc7c1276f2fb47aa53719f5a34ba9b3c5ab0f7a03d432b80389d2f17649d685de9c9320149d28e4909e213ec35084810d921dac65c914f1e4a1b8c2c88e97249a4d9c31489d50ba21eec3838edb05360a7419b8faca6cf12044c24fad801a3d3c8898f4d1ebe239c9b88f169d2f1dac7d689850c52174476d8ff69c93201474b49d99c920d042128ad314ca276454053578bb64cdc3c4809d23673c940394e979d2e1b8c9d286c90ed64d5c3dd8e890e0610740e58597013e))) (q (q (ReplayFast.packedGroup 6 0x4f945f68b768f57490c71c8bab1bfe462413c85db0282176429290f1090212bc35486e728e20f446488d830f560ab2a38cbcb17f20fec15393b70cae3b4475e800ea76f24b447c88e711ea239498c81db276d490e6ff8bab231209e45e5848124860f44187803d125a00e42d78b5aa4872eac6ff8bf919292eae92186e31755504610a82d2975751c46ff94111e22177c09d8bab28e638e435487eb095e101c1ff8063098a4b9c93a93191286319c3e78b27151e34f45395471975649f2a08cbab1bfe51c41878481290a09d41e88407290d4e4659b8e991649490e6ff8bab24ba49f25d5cbab1bfe51c471c848109e24e2c92187fd282204ec18792ef0ef209ec1e8880508420b9c16981c90f79490e24093cc975737fca08813b028251c4187947321e238e424086a90dce13fc278938b279a189c007827b07a2490c2038bab00c5490e187941102824f34313800f04f60f4410a813b095e2d3c262806303c60b8c1fd825d1fee0d7c9c89242a90f0fec40954858bb2176c29f813b00c5520e554843115ad51ce6ff8669106251c66ff93291e2243cc47d947328e151d601c803b06be0d9c1ad8950a1e337fc240947510921564878830f0502003ca40c14107b143c6a3a86c30c9e37fc71c86a90da212bca3d892d11f2239447381db06fa43c2613cc27128551fe6ff946f231151f6a31947b86221ef29eac48109e24f52a3ac6c928e951e659e8b27151e29cc55481db114143c68788662a8eb37fc24092210282050ca3a925d101d51de2b985770d4d51d69e6862709e251cc329800f0f0e28d2a39c62300ea4bba95dc6532576088c00754718f9e2412a37c4070fd551b613a81cea8d71ef4a34c30f2829519e51d89f7165e29ec54b829115614dce9b98a78a82b01d403b8073263944f689e8aaaa66b5054576504f96762b5c6768a729c930a041ec4e399bfe12041818e49209e152c2c8914f219238e467b504fa09e1b3472485971bfe1204065933506061314864806307a21ef413a82790cb14cd61819394a3670c0c1fc9276a09f37fc724848121c2165c06580c3098a0c0c864806307a209d4496904f127d39266ff8303090239242a58cb9219219dc27886d907a2358419b833126d2050c2e98789019e044c13a93349d270bec12e4e499bfe120472490f31e9212bc3548e93099a13c402f91b30dbe1b94366946728c64e2c98a54679462519c1ed83f928cb4ad49af865f121e319c4ae893528ca29e459b8b45167e2b743a88e10a8cf0c0c1e881bf279d51963e487e3034a51862f68aeaa6bf4d7c59651b39bfe3d2427884811c9243cca2d8a31236649f2a2dc92d007201d403b807328c6304c9a55451967a2b5c2b08a729d271b643618e92a5774aec0074e938daa3a4a9e9c76b24653a4e6ff84811c9243cc7495377946201dc82cc70127f61e42749c67706061b7426390c919ee0f446b0813b0f124dac13c8275125a239447d88f500324a2c4a84e49860614fc20e90c90cee0f446b08cf702861e2413c8275261137fe24084af1c922e0ca1c93d30fba4bd43f587c3100e20241ed94511bfe13c42668fcd1bee1b943668e9702da4ddc2b780631d2641641bd89c714162af45318abf05222a62749d3a31d2618dc79291ef032e4342a28d3d328724bd472487eb082e40bc29f8dbb0f861b943de8e9728a2484a9f3c5b115f54f4e72486cd27a51d4e1bd942b27e62af45318a7f15661d4c8fa53d39c921b7c9f34e9180fa3a4274dc5d90bbe3e047498e9b0c6e004c9e98d38a7cf2e0c72486e5254251849f384c51c921b94a1c8b830742102c4e8945b0b22453c19c81e928c701d403b80732469516e9f3859728b6408aa30cb831029517e59b8b2d168a29e456e8aaf28bb1d5c499545ba7ce13142cb80cb00c6030c2788b8326ee516c74693c8a8b73a2c7498f24994332845a64227844e0d52a2bd40521a14f9e72494390d9a1b7c266805f09e2107465c8b830bb2177c9f38d391d35513e7438b4ca8972b2459c8b4714f62b7c7738ab0a0473a5c91089471d7701ec94b4d63a7f626bc6b14ca195922ce45a38a7b15be408c5584b839c9232843668b8299431fec7244b839c92200c5c14c239d7629fa5c1d4391c92512c400944f095e1aa43728b8318462b1a5c1ce490dca512ca1c8801289e32842f187cd157a3ad455f8ac31c9a29fc5598c51170625ca650c6e51002513c2cb80a90f9a2af45318eb5157e2b0c53f8ab318a20fac1ba8ca0a89f1b94a278ac7165a2c8459b8b4514f22b74a2b859128a62abc6f99459884a0da445388c507bd515e6fb85971d1a030c4a7544f8dca12bc3e6944ea8ab29bc56990231549514e180838f260e1ef4a28c1c31399513e3548abd14c62afc5618e4d1566197c63389351c221d4456087c31d1a2744471544d85fa0ab2a25c4f127165126a1f944795762ad4a22c5b1156d50fea1f87cd15e150fea1f87cd1f65308e5968a7915ba2a540ed8c23139150fe3e68b20a8731b64724537ba6f62b72a0acb450bda2c729e7c33706620e9c0674dbb8bbe3e046dd4e499c9219a433b9439282a13c436e86d5279e50fca21cb4b28831f4c562543f8bea50fca10d42125bd50fe2fd8b9f0bea152c20a8817169e42a4a1f8331073e033c04d85ad0c4218942e8800d27f64b6aa1fd0a9262550dea1b8ab49be7) (ReplayFast.packedGroup 6 0x17442a584af0d520a243048171272a374426686e50d9a004440193fb289249861dd83d306060c24a32926b26da0fac5c1c7c915ad0a264d386cd16c2034c9ca8321229e269c24085d305121d4e25d8b8285130eec813830306124bbc18884bb0dca440c4a8802d117e239400c894f11ce328c47a40d396c2269c19085d30a9612049e68b9f0bf617d49798e91002a005c252939509fe1b9436692f701a60a24404903905fa1d4c81787c30f7a0ab419492608ea71d4c98740d3a04e313418480d31cf21f0c99653cd96c2269c190854b272a3a449e68dd10d9a4bdc93e53cd8642453c25d92f2a76b1f0c24a52f38642174c24092f2a72b1b644d352f39bfe4bbc81383111d152d8636f89a7934e4bcc3118b60a7231f3c58d531585960b1c3534b6189020c842e99315173e2d84979924325b62fbe2038beea6570a445565315934e4bcc311927ca5e72d3c25d8b60934f2d8425283210ba24fec9218b4f16c20c842e884a527f6269c00886290bea203c5b083210ba212947444b618642174c2408dff16c24bd45cf85f5272a4bbc188932a96c3152c5b084cd272a0c4418792ad28c52d862e9914f25de409c1888b60a5df0c3c13a83d896c3425403a92ef25d50c8619080150946129492c8b610bb149663f585df1f021ef41e2909696c30c8425184a50f562d8496b52438c42189400851638aee1e3a5b0c3210946177c09d8f8122c612943d58b610902496481c92430c4e188c00884bb0dca12f400a84af0d5213fc25c86cd00c6519413883db07a22884181922d01a6047c71252d995e24aee6af8b20a4b32d8440192438642128c25287ab24f945cea308b1a9d2745ac7498062a2c71b7c5b0c32116c2128c2ec5053a12e4ed25b0cb6120a60c825b0c32116c2128c25287ab25b52d8619084a30bbe2d8425287eb078a1ef2878ca8303b6299a5b0c32116c2414e3118baa96c32d844075041a1920f427fbc3fb1d2709c4a0e4b618642128c7c08b610bbd35e6556843115b52d8609d8b61102612e48b54bed84360b4a5b0c48116c20c0c1e884b900c609c40088621175712ec5a74b618dc612f400b81fb097212ec031918b04e249624d7cb6106da0dc453247ab9f0226bc9fd8010864337fc240832117da1eaca428407279a49f23d5cbed06421eac6ff8e3909023c4487985df1f0204ec1e283c71756202420387fb0f86201c3de92eb17e6072430283551af2188400782d30dca0bfa6bcc40700c6040426280d309fe4cb25d5cdff17da0c8478885df078a04ec87987ab077638e42408bab17e635e440093950f7a072474984af0dca165c84c943324d61f245478a2b13ce2cc45938a731552328c59d4e939d261332762d3911d8a34a45374e9380c2200c2104d79864249f25d5cf1121e62eaa5f6c3211bfe12043f58bed26525214187916297db3c448798f8124fa189c5d5830f1af2003a5d5d06511f50c863d58dff09022fb41908bcb0bb2176c8c4947f17f205041538bab0ff21be43de4bab8dbe14946ff94630cae4aec8b9432197da1eac6ff848128e60c84204840700c61fec29f92f2864312046ff947317562fb41ed87ab1c7212bc3548e930c462d8c00c88f9129e1b6498a88e70e2e197c4898c2f0dca165c47280a903b60c82749c4811bfe51cc92184811bfe51cc3d5856f1b821b341e187bc97db1eac6ff8e39090224e43f58bed1796176c8c4803900ea01cc01b8077007a04ec13c83d119220c242d79341100624fc82087c321ca033447b859720a52fb65d584811bfe24e43d583bb1c722fb49ea8b6311ea006447c803b007200b445f8075006e253c36c88e71fee177c66687bb07a20d744b1827912a2328c3e188031d2623927fbc8e7117e00b41dd85d707a631d437290c31b7b328c4724bed890237fc49c8bed24853336666870897db175c9f283d297571b7c3d5cbab21e237fc24087ab28e636f42788ff717da370487985df00ea01dc1e387070fe21e425f6d2d90a7e416ca398bed16c6516a7fbc4f1090237fc5d587ab28e63fdc6e087eb21e6516a7fbd0f11b7a2eac3d589af1fee41643f887009fef2eac27884811bfe1eaca3985d70fd60f4c188945a9b7b1b8c6de84811bfe2eac3d594731fee43c471c86a928e151ce51885d71c9151c61ed94710f763704879892d11f200ec01c88e511ce0d740ed88a112a137063dd85d71b8151c625792d90a7e416ca38876b16c61c0c9db827907fa018aa38d2d90bae4f941ec827900c60ff44094dbd975637fc24089390dc636f249cc30f127136f68788ff709e21eac5d58dff1c72120435487eb095e36f45b18805276d36f692185d7083a0f4c2cb831127923a2a5f6d2d90bae39244d783c307b209e413f806302da518c5f6932687870c441e180751b793fde36a8ff6a48743cca314ff79756490c7b78669135e1eac8788dff090213247fb52438daa490a9f2c31128c54b662ef83c70e11490e33487ab175643c46ff84810992131c82d89af1fef4ab482c85d728fa39261878e4897db065c0534b638c520c440a1908b264d1eae5d590f11bfe38e424084af179617642ed918928fe14940a08279248613c43d586e316c60f441879103125a01d447a801928ea2fb25b1c27902822f2c5fc83fb054e2d8c96c865728c52d8e0a090c12716003c7a689e91ebe3fdc00c8b6317db)) (q (ReplayFast.packedGroup 6 0x1aa493a875f2922233c77087c1129236643e7930d1676340453954918ebe49ec4a48be30f9e29cc5548d29166152263e68ac8a76f4edca44944ea91f17840b29034a91b039c01c548b969e2dac4fc545786021a0419a864b0c9a515a990d32114cd52269db92aea90f2a0c1b38a9ca8ff19246da5437819650daa3ec37d070e29022d0c5a1063d51d6339802c919b29c454688cd157d4ede9db880ea8e72a54a38c367155d51861fd829f07a14ede3d784809af335e45a55393a29e176a7a6c45b08ae11640068f4ca67314ac8795327827610828a1d32717953d36211845908b63d32860d0c117313d3685789e91e9a4dfc7a74dcb9b960f4a729c3cb0a4217826e5c5d31309120606993b709021924340931f1b9650e41e18b9f1ede1024031851f21e64dda1e1c649054e4e241e18f6e9b97192436b87a916c326ac38144818dba2d8432684810c9624140a186d5276e205c467942c96c31b7424093b701a61a0498f86d5135650b4184925d173e0a9c99c83d089034aac36e84810cd6193432587bb0daa4edc92e8b9f080e205c6e58baf16c221426e5c75f1b96108c2208edf0f9e4e4a6e5c7bb1ca6450a240c6d5276e034c34094611b964edc0698681263e1b5430289ab24ba2e7c15381eb1a22205c240892ca8cb1154229800e9b974edc06986810daa372ca30c1f128c1372e9db80d30d021b546e581eb28c32e7c92e4dcb8d024c7c4d5875f0c0a07dc1538d11102e120400c88f511ca312460d8950890326ac0fb82a71a222e442408445088600421fbc20907ee372aa2dc30f07b20b4ca26c141001d34461888d10a63f3d240fa8b9e890307dc15382a113560f44240830902824c7aa1cc527095a1c042ba9058a86f453c2cd4dff8606050c6ff8bcaa83b2c6c2db8afca7cb136c25653d5a80a16629e6c5db0bb204ec28d8062a76f1b54407536b967e35445a25143a6d6450a9dac1431796409c1e985e1229e05c42a08608a6d7193432587bb079e006447a803b11ca0d7462490aca657453c2c9531f845a0b4c0084b91972201da240c9ab090207da8c9c39f23254c6e0068f4ca5ff409430450c38612430a82bc76f20ad4986292876d0e0149261c38a5aa207409c8a750c18a4201da836c5210021394e0a183d29c4301847294dff8bc215048648dd19ac20f5c1648284999b2cdc53c8b4915ba2abc9248a9497570a9c2104b618286120c813469792a223d4496937f11c9120615383d4879f192c326803886430e844e640d3805a1b34240802d01a60f3c90a87f927721e1434b910106422d846ff912b17552d862a588290b4e17840a093b693db00440a085e0879f0c841e785f516c10f3e01686c9101d00b64f68ccd0ff627b466680d3005a0c842a583cf099a1b7c20e85e10bf600546e88e21028a01ec82c92da9d8b49b45974e2181a600b4190854b079e333494089ed101210742f085fb09fe37440a08c1b035e48b43e181251c4936f64f78a33166a29dc9958b2a999b00b45b0c0d3263527b601683cf01a635c21e7c3cf097a50e245fd02f26d5204674f8f308ea72b043e78ac88d4327b43e69436879f1b641e7802d10210f3e36c83ce8cd3432418193ce879f1b5433b8669005a034c190854b09020f3c5cf85fb102e3a4c27884fb097a0f0c30288bf097a20a49408752879f00b406983210a9612041e78063027605c481283d3061e0c442f093090a4e149413f909500e61a8245fc5790baa49823a9c6a102824bbc03946a19e9a003c98f43cf805a0c842a58e52878b299c1048a9c805b41b43a98b6101a60c842a593cd09e2169c83684810ff21d3c40187c3130a17d48a785910bee178c25786a90776410427f84fb09761b946de81430baa05040d78127005a4bfc95a83c50f7a196413a83d107b60d5c93587e312b6209c6928e991d890f166c1830f078a0f3c03a944c805b05040a183bb21821a8466693bf285e3d3c69789e91ebe3884473802d117e328c4a84dbd87764bbc813910306120c44861926b11ce006447a802d117e36f2836d06d097637fa836c321276a17d4240927d229e41b413c8bb2a79b1b645b053b58dbe2d82820ccf706060a6c8204b61864217d48a780d30a9612042788b61097637fc9da92610286516c187827507a245ac40c53b58bea453c9da87bb0cae409c0a1945a96c32d8424080d313094ede9a68f4ca76b17d48a78279254a1754996c28910312d8619085f509022d8425d8dff24fa41b62fa914f07861eec32b90270286518a1e1d2a504f2175429292ef204e0f0c1ea4b6181a64a045b04e39807a00e42d64b61897641b419085f50992120425786a91bfe38e43718b6124f949862f092ef204e0c449844b61a29e09e45b087bb0cae409c0a193b6a0db12ec2648321229e17dc2a584811bfe1b8c8b5926107a60f440a1827520d949866c1830f06223a4c03b807326752d862fa914f0e12175497793e5204d269e179916b0559034e4d383210ba617442a58481095e2d8406986230c42189499684f10db21b9436685ab1ba236fc82c92db24c22fbc5cf52618d5218240b58171204a498415f93b4a72b2ce453d8b4115be2ac456492ed17ca37ca996c0d30c460c842e98481229e12ec6ff902725de0c4497552f3a7b62d12144d16b07a9034e4d380d30ff6034c31486270902269c5b083210ba6) (ReplayFast.packedGroup 6 0x5424579914f0be6269ca81c6e31ba5269e1fd872904f236f468889a72a0624140f18d8307ad542614692e4aa0f0a3439d8b4b2a1a4b068d992c0a1f707e40e181bf21f51cee1468481165e54241ed8b4b0e762a5c78b86e314f51cee14688132a12541c817873b01a6164ca86c28d25cd542e2fa8fceaa13204ca8487af0fd554261469507969617d421c55058402489aa36c30f28d9540e2ea8143277e2412a80cbcb19e22414140830f12720f5c0c8813b29ff3994a6c54fda9b24724482827f1a2153ee18783d6a9f3198c61088caa1db04ec2ef856f21da0f4aa7bc2c907a553d613883d0a01b004480654f39cca1dbc76d54f1873a07bc12e54ef9a2651eaa76cb9f0ba2174ca75c40704f24a943dd83d69af70c2c6bd51dd9da2477449687291cca149c8a7902ca9af149ca6b813b0bee177aa6fc51f29bd4c065129300a9d30c2422094e7a2d652aa146c6e30519539605e91fea9c709e468894d3125914de29b85e0a9c310040f783030661537e3da8550a9bb01dc29554d98cae4984a6c800ea373005c32a91b8a9b7254c37894d98ede4f12a6bc6550a4e12b467e8eb6a9ab1f3455d54d383c609dc15654d18caa149c4da54af8f9a2afaa56c30729594ed628f8a30a663147c0b78062a0270c449da9013001943ee34c851f0e1136f632a852724c2415c4f64d7980c643240b783388d330c0c87d8062851b1ebc14692752662034c14694af0d3217d43f5859b02da1f4c031840715891a66998880b051a1a64a204bdd8b7e296234cc481051a4cc406994af0fba0eec34c8a9317ba35e4184923d0332114c98d85250eda454499f8279173d2f7614693310902034ca57869915260eec3ee8d7906122f7491e4d7994ee3f7459581db15b62bbc59a8aad1af236f410490a1114a533e634858d063d1a668178fef173e1ea413c8f2517661a62a66c7c916794776768892d0caa47725eec45508a64c6c292876d17ba1c1aa65c14306224ed462183d92993189413f800c9da3195c1878ed0a98f0c449da54c58ec6135434354c19d1a38e2998c28d266143b6221844526351a66688892c8a6f28c40a1892c851b120434c8537051a1c94a60428d8a6e120434c828d297e53142fa8fef21da52e2a62c4810a6e53063e38b2ca7cb453c8c4525b8caa149c9f245378d320a3429b85f50e4a527229bc7af0a6d49268a7907d8196165a29bc53729813dd62e18a528a6f1a6414680d3297e1e54354925b08da4abc3e987c7135228dc53c8f75152a4dcc1be8c6d0f82250c6338c691eaa456418f831b0a6e056483e4f7596d649247ba54b7a9622aea92dc6e90f8e403c4d48a3714f22b7492d8a9526e652da92dcb6b24b5530e18190c9295553063e38b36a97f1c9c28f8587098a17cc2a84c0597c63012a5eca1f2977170c4fd54b18b862912a28c085010e11ea5d0d0c90606164c8a7827929621c1a146d43109021a64a28828d174143b682d90eca9730dec55e428d851a4c82a5ac00d1e9d0a3639280d3295e1f7437487950fa652945098987156a52d454190f1051a52de63683830ac2250c6338c690636075c7aa83e90a6e3c1aa5ac725205e3fbc1818b9f0f5209e4a589150a967155434354b18baa0f5aa57c7250a3e161c2fc8550a953147c2c38550a47b52ac730923c9fdf40bc3f54f75a9523fbc2118f75155d52b604e8336a953102c18194a9172d52ae1e994a987a204ec7a954a797662552a52c5bd201f1f4c80754a395463bf452754518f8e4b3a9d9c5a707120c0426f84db23861e2c9d949b98caa26e28adca130b7a287a29cc5390cbd3fbe2058301088243641e88f5384f2018a69bc03500661a3238fcb9f23111a6624086990f9e2c9c4518d3714e61aa4a2887c106be0dc41c38aa914aa0c045b5871f206534de4a18c67124a2dac494ca550b862c6a492c6a9095e34dc016455b8536352224dc55b0935144e24e85128e3f102c2a6802c8d3312043ca86a924fa1f743e78a2b13ce267c5938b31151e29cc63681db06fa1c343e080d3128631a434c8aeb0e3e202c56b471f83b60df43e0894318ce198c636853712922f8c41582bb129a20bc6348f530ec6249421a82930e3e24a47908842924b0df4423892522b21c7a7a9c1db06fa1f044a18c670cc612cc4a48be318d231b47a981d722b63fbc18f46998bea166c3f580a90d31527e05a83e9064552760698592a937076c6ae549381ea50b626d803ca76f492c57650c580c243129c1c383070a28fa33acacb0b7a2b42240d383276e51d4a4986750c921cac240868128424c3c0f881e7173e445428f92888ceb1b749c193b72926526c33a880b2859526e9c1949b0dba4c3aa4dd383276e524c4058481187e04ec46786dd28595246061859aa843526ca4e5383a76e51d436a93832922192439586812842528c5628817293e0deaa10d475276e524439586490d021b549c194212947079c0f89115173e147ca50d289102d5086a3a93b729221cac32486810daa4e0c40b9421293f103ca4ec1f5173e3dbaa10c72b0c9226ac384851f251217d4a10549b854e1cac32481ed205e147c88a467586020e2420783310cea52660fa9497973e1faaa4ac5f50b25524e36a8816a9234e0c3e98752a7071b549db8481187e1cfc33a813b2922432c9c18c4ca9231b749db8481187e04ec36a872b0e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x153481192c50e8e0c2422094609d2f094ca818b2325c62bcc2fa949c9c57540c1298481005a1b9c59195171c322d2c94392be9c33094c5918b4b2a0638645ce85fb0b7a2bcc7e492be85632f8c6cc875b0d120ac43d04e19aa2e540c01680d31d2e094c973455584f2348c5d98904882302bc01042538902094c936825309022cac7258253090200b4373950316562c5c5928b290eae1aa40218411102e15547158b9d035638644b28c5b0f822d4468c92b09c332e7439987311eea1fbc3e98423157a04ec70c82889eeb182c38f93f69c571204a81825316562c5c2aa80d30b7a164c57345558bea16f45734411aa06120401686e71c56205a129c25324ea094c016841114b2540c58f8555173a1ccc40b80410b7e2bbca2085fb231204eca8990ed0bbe0c3c29389948aab540c01680d32a2e155474bc5f50b364974944851f1d2d23b633080210cbd155620893a104a7094c2088f7484a7540c12984111f6a155470f859711da164a640c5c314a923b67bc92208aab1aa4a8182530822491c7da870d173a053c67188ed0aaa1f04629835f27f2387c2c984bb09e24a049d185ab06a24d9a2aac757128625242aa8c671b322f8c640866122a63f9c3cf8f8712d607742be804f0932235446e84b70b62135a476c02d082215422aac757128625246338d9917c6320433091531fce1e7c4b581dd0a66155447652478822034c92385931c3d491e20895031f6b17d470fce1f0b823ed2893c5c30b822b927dac5bd149d3a6e2ed85a90142425a6accd750b1215ac3804d2384f234422a8ca570b862c72208c4110aa249d2674c2c7038a08c22a8d5172a0615446ac8b9d0356120401686e70752010c09380c7169d1546240802d0dce540ca8b83a9008633a4240802d08221b9ca8195170752010c06985511a461faa2a8d25b0bf22e7c61682ef29c65102208c481005a1b9ca81951708221544716c7cf16611546a8383a900861544674c731173a17ec0d58127024a031c0b08ce88aa32c6406985510b26491a691c3ff185a104c28f85df1d2e38fc09145518bea491a208c481005a1b9ca8195172a36104469183a900864e442a885bd1126164c26289250e8e242417782a9175a3ed412e4d23aa0610446914d5981a62f146c395029a47034c9c885510b2613d22a8c5f509eb16f44494411890200b4a8195171a460ffc6168411082601042fc851f01a6154427a8e9b27fe177a691c481005a1b9ca8195170752010c6918d590e622e740d58127024a031c0b08b4f19d3310c2c485df0bb610746744d599a461faca814d23890200b437395032a2e17d42fc8b9f0e660bbca6980d3169e546c240802d0dce545c02182530d52496c6ac87c1224e521c69180ef1c5a3bf2893c3a90086040c2de893f151203a41b38125224e528c716c1a9260135664a1894918ce2f8c4b58d59099e38b42c4551f828601daa8dc02d09021b9ca8195172a3654763e78b3aaa370ea4a8d83ff185a17e428f8e97091e390aa8dcb1d0752010ca8d87eb173a06ac09380c72a31546e2fa95198b7a2bb29c2c2a705460972984c6152239414628f905a9ab31aa43ab89251ab1094ea818481005a1b9c12990512a2e4e1493a840f0fd61ccc5ce8731283e5102828c253005a540c24086e72a2e38ac93a4253aa06120401686e72a2e103c8289287270a1fac7068c53073a094c428833106720c1c6dd8305019e4c242c9425384a65462943c40f073a010c94387eb1c1a5474a8f900706620ce41838dbb060a0324a8d8baeaa3f07bc031854d291554767068043073a4384a8c9007066236ec854951b9aea10742538502aa3307bc0f280630a9215342a185030bbe176426d8d3925d54a1e1ce840f0bf22e7c0f782ef29e24a1c198830504620b1c3f282aca0a3540ca8b840f090200b43738e2b270a1fac5ce873324922d3c7159385073a4144207833106720c14a8c5051a70a0e740f2951919624aa4854873b09b618948285519881e1fac3988b9d0e66507c05f8e970a4e2ebaa0fc13b1c321a629c2c39d081e17d45cf85fb03de4e12715c39d081e010ca0f87eb173a0314715541f881e17e45cf87e503de0bbca78941f250e534c1185517805a205aa8ac3011dfa023c77b86210c4a01baa89c311028634441e982c904f211148a79142aa23496c48281432996310c22284432391543e4da93e4a9cb050c18894e4aa1b44dc8a75507963216dc57d5503805a203a7bacf7516315406a70914ea9fb2dac90c84bb215148665b590e1243249daa6bc4c52655479610a91e4a583258c12e4dd386ce0d024e2c281039d05a60b3816906651cee71890a8851b1f1c581402d8dc600b4405828d09022d2c0168a7b165e1aa456f83830f82250c6338925292a5432016c6e3051a2d2c39d8ac9138a2c8c1bd802d25cd1cee240828d14f61cec5978b3916961aa44e2950d25822a5c6e9837d18da52fc3e0870d22d625240698be329ae3d74310862529f92716240828d14f62d345978b4b15be39441c1894318ce31a44928b230872170c52e8b6b152e269e1f589c48e771cec40586e3051a2c8ca8689a715921cec5a5837b005b00b487092be805b0a341bd914f16462d2c2e18a5d16d603241cf91370059269e146873b0902541c4d3950317965404678916b120a542639393b4934f541c146873b0902) (ReplayFast.packedGroup 6 0x48763c687f898a7314c96b4cf38b524e2c71f84db19e547764a4914898a700b412986e7050620648ee90e318a541d6177849498a747743fc8783269a314c83a86ef2939314e3fc8783269a453c2f982ef0b12314c1d480430352049c24a859105560a742818bb309d9438e40c84512506120c24490e2a3bb16a4940938b24b613e48c58e2f0f0636fc079818f1c7217849c986570dde4f5c3de518b889e269c6df4d0580863412141c25305061d0c06986e7005a462c24887f90ad615d4281804318a5462e03d88192506120c244849121c7438c629428384a600b4292918b050647ec8ee874ca3ff094c40c51fb8a9e1762141c25323161494016878100fa1c043838657050647767108b9aa3171494016878100fa01ec3738b9b0bc217dc8a79297028a206400982ef0ff24a0c241823123160aa412e84ff0b31462e069859884a71b541294f759eea2cd28b9c45b298e01ca8b0c7390e8a04ec9c951138c9249820afc18702be4ada887c5410bc1440e1e2833f153943b652f820915193d3e2ed859b03224a5a5d0cba10bb514de32492a70e0628443404253805a1ff4129802d1e9e14dc6f192410f5e09fc3bc845920ae43b438350839bc61de422c91dd16c6261618886ea8a6f00b429b89849b7b1494a874537805a094c7a78b4908b2116c98d87af299a14946de85369e9f00b43fe8f4ea07739949304fad9c5e2d3a7bacdf315593d3e9928253805a20141294dcf8f922c0a471c00f0022239a375c5d32205094e01686eb0c461ff4129941d0c461f247c246eb805a1ea447186eb1b9e2d3c5ef8e2f0b5211642488dbe9b9f1b8c3d491990f5e034c5b583b713a2373ca454f178b36273419a81e9229d373e8cc8bdf01f216a2375c02d04a6238c3fe87a90dc61aa48cc8f17263225245f18dcf0f922cdc54a8aaf14f234a43758c6c9e2f2cfc5478e9795ae0faca3c4e89a2e62cfa6e7c7c91659372e95b801119e5269e31190f891c7094c9b1802c84a71ebc12946a188b23b4403a4253805a20141294595801a444c7af8f4f11ce0f9478b4253805a1ff412989a708361a84069876b0dc6238c313862929b207ec6e587ab26e252fc03a8dcf00c603042ca4dcf84e6462a6e5c6290c4e453c2e889d527d619549b848e38d4252fc4d380d3005a1dac4718cf10bb64ef45d0d2970b35238e01689850d42453c01687fd04a6269c20d86e30ed63c940fd918b04e61aa498c894117463b84211911111c62e84006845f032a49342d48d8fa9aa16dc81d4ba181a614942f0809d0b31269e01687fd0dc6269a4ecc5b72361269e3508253005a1aa498c8ee122c2250c8a7918918d22d8c3d58b9b0c52536ca6c88f911ce23944d3894e8f57195429387aa8d431b8c35047b58286373c68846a1805a201401687fd005a094c6e586a11f5a034ca54806323721dac3da91ff11c51ed609c90828d4300b43b586a10cae363c38146a18d5200b41298dcb2632250c6348fad237225045d18ee10ed6238c350816502de1ed44d189851c5e18a42e88e97001a3a2438382c70f76029c8fd80d7249a16cc4ec8ab48f6b46e498c88e31dc21dac211910f0e061eec05380d7032a487422e8ba124991a861298fad1b9646e401687b51c321a826e5c02d0ffa094c7d68dcb1eea04ec01692ad248d372e48c802d0ed6492402f851f276a4f4c38387bb1c56372a924c02d00c604ec92387f50ba252ac3dd8e88a48f00b44c28c411e993eb601687fd005a38848b0841b0ed63c940fd918b04e6491c31386291a5e00447d6524799e2261447190fd12154586016876b1e4a09e45d987030e0e1494876842308b2115c22d800d0d2d43b66e0898484a71ebc129507b80ba50da5d0c94117461f341a08a9884a7094ca5f8ba12492018a5d0c02d04a6034ca5f876b1742164c016876b1e4a034c3fe907b1346261431489d50ba219549f5800d11c541ee01687f522222dbc47142538f5e094a74bd4071605094e83d805d005a1dac87687031d2e46e402f825322c247fea6c8629277a176a8b0d3ab210543b674b907b00ba46e432b8e1f1f6a00b283dd07b1c3d420e95685daa0f700b43b580d304a652a40318f251d2e1ff483d92610e061c049ec829d0536149c84188e391c6253a841d4ad001a18a42ed48e38f9a238a83dc02d0caa3ed670c8b4e9d2f094c016876b06063a5c02f805d0276530c34c908b08b64cfc14091430a4e420a7bac0d329be018a74bc25301a600b43b594a900c6432479282791a46529c016876b1e4a09e42008d23176641ea129c02d0ffa20141294d7988b64ae4008800d12a93526074803884a73884016876b0dc6094c6bc87b502de05c47ba92610e061c046a485d106720edc4c292a3221d35e63718e21005a43ec3da805f02ca05c46bc8c75076d1ed63da86e3008a3884069802d0ed64f4c30486570caa147c3838e2b130a38bc752850284a71b8c01682531c4246e43b58e9702de05c4735838d1eea1c0c6a492e1066d3dd63dd865703f24da274bce2123721dac9e98609083e1eec32b851f03f21c1c19b8283017601d2129c6e31c4243ec18180d3005a4da49e986570caa094a715c7f522c2178270cc623090338e407485a884a70c0ca4590950176050c8ff402d805a094c2408b4b2a062c8ca8b8e1925c62bcc2fa8e2b152e3a5c2cb8593095e)) (q (ReplayFast.packedGroup 6 0x34c38c871b0f061e0498d81750e9e28cc4f789a50d52361c67885db0bb243fc09f818f0a1a24b40da824d155a4ba4212859315de269c7da8b870d0e245c63488cb1e46197441f849f00093ed616b820f08ee1a2474dcbad118109368f7824c9c33029456292890b5203b42fa80f714b22c7c5778aad187710947994ba1967a2d563eb8ac4882302d420848f1814a2b1447887d7167923c60168b5b0ffe23c24d3c0df015e30ea478c02d11e2176428f8b5b0bb62e6c67882530dce02945d08e19173a1f9c09c892d134e058418281e5066d269e052802d11e22e6c5ad85db15b62b145aa8aad084a33c49ad8aef163e2cac51989ef15264ba41ee8f3314b2269c5a74e19a77a4a0c98d49a78d52269c2d48e19278a035c71f870d0682053c4528c6718d22f1632f866108220c725d0c02d16b64d6c37987f921fa1fac74d8b4e96ab2d549b1931a91e32d6c5cf8733014a00b49ad88f1250e4f645e2931a91e32d6c5cf87331e4a17ec0528adb005a4d6c5778b1f04a61b9c56286550ff224b421188f117422a4c7998fb514b12e8601686e727a64372478cadb163e2b144788b5526c62a4c98d81af1e66149452c85e1072e039c94b8e4696b7029499242838e8207ac3404259973e1f940fa8680814b094c0528b5b225a4eac141825928ea2e849d38b4ea86f2b0c5318d0115654e9e2ec8571274e176a9d5c253005a0a0c052825928ea2d6c8968ba12755500e5658a811a5a291a9ffc5710a554cde5998ad9155637cc53a4cf396622b5c5548df314e52d6e99b8283014a09646798b5aa7ef2c6c0d18a54a6bb07cc9ae53378506029412c8d8719e700b43ff8e2f134e33cc2ed85d90b524cdc98593a699e700b44d38e2f0ffe17e42fd85a91c7e178499b930b19e54cde717936301ea0d448368bf100712e862fa8ba084b3094c0528259225a4fdc2ed85d90ae24e9c99b8b4ea7ef029412c8283005a17d49d5c5f90bf62d3c6e68cf2a74f16a471f805f0b4e136c295425984a60294141802d04b24e9c2c98b4f0bb616a44d38e3f1d3638343f5425985061f9412c530b80f64c2a12cc283005a1ffc14185fb0bf217d4052802d04b201f46798b4ea6c711743fc4259850617ec2fc85f5014a00b412c8dcb178b2d3c4d3c9a71c5d2d5622f87f884b30a0c2fd85f5005a01ec29c825908c23eb229cc07b002a14840a285e084b3094c05286e705061fa403d80d30bf62e7c9a287bd1a2619640a281cd038617841568d750ada096428140a58506094c05286e70e561924a3a8681284226ac384851f0a72058e7b785db054e058c03145398506094c05286e7005a1924395824528ea1a04a1089ab0e061e0c2fa8b9f03d64d8a052c6dd050600b43ff853905062d542ed85d90df21bbc3de80d30fd6029484b928917892d5601685390f061e0414185f5173e1ccc0698b551d1a4d8e5a793538b524d4c5e3c0f31b7d2d5614185f50a722f1c5aa9275169e1aa43e08941174616a406b867526c6339453e53639dd64f0a5e3c283005a1fcc5cf873301a617ec2fa8bc70f7a0c2c1868b4f26a7496c71c4bc78f761be49a9824c8a730a0c01687ff178d14d629a8538978f00b4141825326c62f1c478d3a30ff22e6c22e845f00de36fc4785363805a0a0c9fb89411746250c6348c6726b64d8c5aa8b4f0b5238bc9d580d7084629fc6e98a98a7ef4d6c35487c11c3e2d3c77e93d316a92f1e9e990dd0bb633c45cd85d90a3e3fbc5ce86f30dee04d409c801b001e08545e350dd805a2e7c2fc87e50fd207bc0698f2527ee01ec2c490dd137201cc183833104b6140a9fbc1ef0ff2422423053d3a502496c2d48e2f1d1a3a3c01c830701421ef42ed85e10de62e7c3f481ef21114eae354928124b616a471789a701ae3a3c211807d06822a8c5528a9d1386281c53e8a9b1e663c841ee8a4304da386405793c50e1a23b29b1c02d05064d6c3fc845d08be4d8c5a753a3973e1fa49b8c1ef282d4d9656c83dd15214d8e940925b0b5203d46df83511f1a01da9adc5f50bb64cdc67885d9026a147c5ce93bc8bbb1774295533f8aea15c42568076a25b01ec03c878c848b1e041224dcd8aea44b229bc0a11b9a17842a085da85074b5c99f82830a6e00b43c1878128ea4d6c5a7530199e23884980535b8c92496c2d487bd1b7e063c07980390bc207043778680a67f0a0c29b802d0f061e043249475267e3e14016828328ea14dc36e82530f021e0c9b2935b0c921d3c3de91ef28754d6e980872f1e3a0a6c5d9533fa4b616a43de85991bba42a46df80ed01460332980c52719e2523c8dc52e183e23c728c5cc4914f114de129853725c2462c5a752e1805a14dc95f8b4ea58b1eec3358330a57f137c9c55283a78a500c03a518b805a462c40c453784a620649418283005a51d429b87f89e9f17dc8a790351e3a0a6c38145379e9e114422785f70be614dc6e5518b9c5e462c2d45283805a0a0ca3a807b174217dc94187f8a50f14944da5283a5ae14de81a8536a1c74a0c3fc49e18a4a278220fc61b053a107a629c18b032a0492141d2d70506314c01690e30f064a1a944c5db031e16a2943ce1f169e482690485a8a08f0034007904711cd2f1e1828bc6a4eb2aec2de8ab4a4930e749ad50e384a60a0c87149938a3e264a871c8190dce00b43fc844f08a2438c923cdbf0b51) (ReplayFast.packedGroup 6 0x192c33d52c7a58e2a745658a4906d62b945708acb153a2924673cf6318ba339a9adc6af17ed339e1b58ce6a6af0d841b28a4699db3d94401935726b62b1c59b8af116422b745a2926719da2a541c783a5074e2abc53c8a5b084a4d464d3917899db2d1456e8b21158e0f746768a5b075e0e6c9a84ced87ba0d7c0d18f330166109418e8aaf18d20e644618ced14f14d6e9ab935b24ce42fc0528d711aee142a9add35726b6499a9bdca510b7e2c5a9add01126b64dec1d7839b12a116d62da8a46a7031f3453f537b8b7e4d863e68a44a6b71f3455a535790023d929a9c3a107564a82983c7c724c94bc659087c716454b8679983af14b54b2650485a881b7036c55a528da55e2d32944c09d02c2033a933c0a50f89440e9578ac89ecb4abca2740db95e22bcc9638a6714922b2c8818c5d1ec9029606d80a50bea165c2ed859302c2034c5ce9022845b2adc5708af7159a3ccc52540a5814a036c3fd822ca3ff2be45428acd14d247d457e4d399a7247828f4d28d15d9478600a93ff0bc144f61c78054845b029436c822ca25303d48684667a8ea199a116c0a50dca08b27d9caed227a4a32116c0a51f6608b406d86df101252e4987837b14c62a6455988cd20e351743194fb3814a1b947d9501995a62af45458b2f15ce2c5c528842b1e653ece11680db1bda16a407a81b50b4e129c2b6803d06161ef432b90189bdb4b7c1bd871d8e3a2ada116cded1f6608b280cc52b00be17e471f85da845b08b496d500995fa16c458d4f2b8b622b4274fcb410e1e384480c8660845b029406d8807045a2024933850d1d3e2b2455e8a63153251745594e9f9d3e3c8e58b8b2314da2a8ca2e8ad09d3f1aa474f8f230fa629ea791cf2b1e462c14a2e8a9e9e571f4c5974f239e4608246f988a917c631e49324f238b622a7274fcadf159a2a6c5328f2b1d3e185469346678db60e3c3338db49bdb4fc459c40db81b637ae55f87cd166d2d6e9f38b1892f325e485040db814a1b6405280db16b61b949508deb158e2cb453c8a9526e637b440189b89bdb2c845968b450d52200c56e89c906ea2ed416e83dd230e227463492b5084620ac46189a30ff208ec4d987c30f06080452d91e11a5d37ae9b080a516b6036c37292a127b61c5c40187cd14c629fc559837518470fac4b749b9a6f62b1a4a8c7cd184523de00688e68c674fcc5a345dd859a08c21a3cb450eae2d32192c54f0e99036e06d86d901490626326863281b7029437280da81f701cc03b80751b95036e07d8347014a2d6c19285dd25ae1aa474689b9095e034c26284bb09fe1c343a682ab055206246a2895911ce239447b89510cbe0dbc06d820920e224224dcce8d16d6164c2cc80450be6030c335911113721fe4267874f100637b47918ac714f2296c56e8aaf06de10946f54f23a012363438b8d250f9a3c8a804d455157937b65618a7515562b649ab8dec8cd700f403b9072864b0d1c19292d6864f1d7c3a88b40864b2d6c19280d3098a12ec3a682ab055235147469462864b2d6c5b585990186164c8a78e8d28c6195474091110a4e50e419283270bc20a940d68495102903ee1a380a5071e0c0407d94750db6199c862932a8ccf19ac333945681f70c04052838f068e2d6c8ff85dd0f7a44a43a18d1301a641ec44086590392070c6019009260e117c06480fa91030c043de8539095647a40da8880a3ff0c041c791290e86034c6438b6b0b2616644e885f3102a4a6c86891ff276603ea8ffc30100f2112c1159008a2531b9428650fd801e4bc2791c937286d0d1e05286d9068d28b61828a2c893f00e46014347814a1b947918b2d16b62d14a2485dd169a1d5c56380a50d5229e411685a9256a169c06b84cf1b1a245c48f8c67115a19840e8849f068e2aba24fc38f093d3c8ea248f230bbb029437280a50b52169c39d81b509be136c3de88030f863ed432b85dd25913ed6a0289cc9e4702943728f229f671b940524f2396b65124934822d814a169c26d84df0e7616a4940850d1d1a1ef40da9353045a501437c86ff0642118c16982ff05420a8c19b4e199f662c82029c0531641238e00688e29b0f1f34a23471d8b622aea1f7c36905ba231449b895b19a638446ea90810e3a1d6c1f78ecc97432c5c2d88af896b71b7c05249a798ba37ca0c4c0c9074e0622478c1bd00750d1e10483468a1b0e3c746830128a61ef486886552809127e77e8054849b4ec455a41e786c62a4a0dac5d9225217820b1c1f1055902960528ba1036a51d40528ac504a62d0c59a802d0c922d6c39587ff048a1a0456d942115260f740b18a7713563b9c5d98703155a1e0c98d91ef0f79058e324872b0d024b840f38b9f222a147c0b141b5836a00b43ff8b5a836b02945d091ff014a23c401687830f024c6c0da8e8d21ba1f9428641b5893e47fc05288f1005a1e0c3c0931b15b62cd459582530dce2b145a18a931c322c046c38adb15260f743c18781263605d43a78a3313de26943548cf10bb6176487f90dd026a063c28f86ef036a093403180d3155a4ba41458593084a3ed457789a7170e326c34384b3096a245c0028c691e4620fa24fc8f10e1a143424f50dd99e24e042ed450d805a034c3c087831d1a4d4ca45449fa3fe0294478802d0f061e0498d8adb166a094c3738b43152638645808ac515b62a4c1ee8b2b0e1a))) (q (q (ReplayFast.packedGroup 6 0x48f45cf89598a3e4ed44ac4a3d95ee076466e4959a1e62562468caff15f61aac50b898b104e21fc44d9037276629a41ba81db05ba28f4121949f177e20d4696801c8c3f361c0d285b108674c1ca9085ed1b0e2b8457489871426273c5728acb15ce2bcc57686ab0c2a1d5c8c08a6721e20dd416e901b0e360aec462893712ca1e9430f84331d9a06848f642bb8eae406c38d871905ba0dd4355882710fe349433182bb12d6531424c84b711a22354423804f086a0fa48c3501ba03633028c0caed0eae18543558acb1426261c37287cf15d635ec4b288a71a4a25aca6284d32a46460454e552388620d8491c4d7ba23a1fbc54e842306120e64730923d1d020d5c6bd8b9f0a3e43cc01c55218ff617b2a8dcd131e1549565398375209d2d6e16b87a08bdb3c7c98388150bda014a4aac45b149517b698389550bda2e8247bc8f71496238c350c6a10622050c8454a4b82823924a8a48f788b24ae422d801111ed17b698389551b0e2d6c92a87171496256c80887c90bda1f8c4b983db15ae0c9484089392a2a1bc413f8d110d41545603c862916c645ca840c45908b61bc2795cf2b1599292e0d28717104e33042df85b114d207645254b638a4e27b24aacd8715962b9c57683eb0f922bac1928d792a2a256c84085e316c61a849338629028233c44aa46a18f0609fc35086552a2f149c385551595d21aac38b8fe32766299a192c627134614943c08b990bc2388419283cd0e0d25567248954a7671b949d94d7988b235e2a89ce2106494c1e403805310024c1aa87c5250eda3a045b48076aa070c446f090271a96029a699c30906ae34cc1ae54f3a4ce40342d891b0a9e301e40a085db0bc2150448c8e210c120f5c0b7901329e214ac00b8284a9e3149c1408072a9d71f1c55754db83e6431ca6d54758e565084a2494750d01538e6ba9300a9bf2e7c2ed54db84ce098c16082309f3b19247ce54d597b63892a61c3a51c653c7e78f8a84a95f1c3ca5354ad94ca4bb454d547fa8fe1432a54c38f1f8152763e6949ca94f1aac7088d651a51361e6c38b4ea9472cbc3958b40a92704e40b95267801a0044a494d87a88e528c6c387d324cd38662d88b209b0f361ca5187fb1c31528ea5187d315e5528e6c3949d8ff62bc2a49c00f12a9523e3a88aea98d72b2c1ee8a67281a31ac4e454798c921c8c9535469802a005c18954578a921622a1dc2ef03e23ce281bc71b206d0f7e1b483de87df1c5c1f753e180864f828d5c0f723552f4e1ba8bd2917f0c0445f414b8026052a894c01322514ebe188943aa3e717d49d751d588ba475289ac19923e510362069134a8ab1ccca7552ed8d664bb29b7c65526dd48361d1920c864f1e541935105861a441286cc40321b148e61a080e101be48e21f7c6b907dd507e6fb8592a2cb507c03150138286404a4bcc36112f119ae01b866a829745940a54fd9a1c23f62458c6af116144a6186912885631aac15843f786ea0fdaa1dc7bb28d137461818dd0a75f4ebca4a51d58f0e475267fc65319fd47ce03c91f2979b1bdc5e64cbb8c5632ea89ac05d226940861819020a08f00448234f4f8c923d3a820c0612081408e2c89022a243005c890512b8c4644aa9ffc5f71f914f4e1c69514a5d30174a7946a18f061a82957c2ef29e10c9e342832696c72d8c5e55111a22233c28bac30522e933d63298cf4a27f153c89f50d98602436275cc6571d7120461dd88108a6311b49ff42838c9a0a0a24dc53109354aa618a92e8a2270e24954510780fa441a85cc7ed255d4276251909c9f8b0aac85c420b977e20ec5c2820b10393ce61d48d148c7718ec23d4ded810a021c23e4ced8e563ce2105c75b04161a22015c75b00561a223b2c759170910ce21987650fdd2e0610786888ea71c8c8894255814a1d4c676943b17020954a2485a90f8a06d485f8d75083a142a12ac0a50ea633b4a1d8b81101216a42d387c5036a136c6ba8ded083a142c8c181170762282412a8e030bb62e7c3f487e529a60ab471c86ff17c137b6324872b1f8a1ef4051834b03820c4a5c0c0a527a62e040528e250e9637b28f4d1e915855126324872b284219f29cacb39272a1acc53d543b97024b6a9c7c5430e8d4c062b68508a5c316a4a4985a6a3d32b6421591e8a4cf2c142d88b229ec7297454b8f3315bd33b6403875297031fec3a9422d845a2a12470cf9118ba2e023a9d44924ce0d7c3a9839507420eac40188cd0b52169c40680d7099e18cc987837b0eae2a6453182090d6623823a9d267289233b405292e1217e16a42d387531aee06d4285873b09be32544a3475390024a340528ced28923d8c40087529ec74c04a2a47538f9a1d4a06dc0db15c9269e56f8b2314ba3cc45588a7b134e3d8a970d26706be512467680a50b52169c26f84db25c220540da938f0c921ef41a580a31c7207040e3867f0cfa13cc39786ef0ff2108c4cc82611d5626e475594af0f9a2acc5618a9914c60fac10482dd12f14e3e29b89470a560f3ca1d52e1a4ce20047438ac715e22c8456e8a95169a4a549c792e0a8ab16a432487230f7a19f405181c11c71513e5518df314d951069ba8b22a877150c33d50c783da431aa1bc1f3203e19fc25e9194a7ff4d5c1b58a40a7cf220c49e53dba7f6284438453d3993e38929d9c74b1c494ec6703839b1c494eae98587f8a74f) (ReplayFast.packedGroup 6 0x17b206cc0d90fba205247ac2ab0841239e0778cac81b31454122926701b24bc48b98d5f11cb0c2477e80ef07363bdc310946521a1036606c87b58f7623940a1927118860f5ca6487b491cb195c32a909481b34bdc3de8c1b1e4636849ba8dcf06220c3c86188e512a623d447380d912654bde70c87bd1d02195c84a80e9028649c42d48c4329923442933c8152463091491892670f76195432b9095028649c468887b507a609fc3128468a4e31fa482d851f21e5499e70c87bca4630c2460d83991d02195c856878b028603d422a8c43215f01bc1ac50ad807200ec1ac4e19861e0c4484a8dcf8a4e373c5ce87e52059373e3d594ed1b11145640a85150c921cac82d90af0fd5127e84392a4848b0914401849f048a2c14404828c893f09144018245101238ec93287c7093d361e1d68e06893f09144048e18848b361c24f90ad048a48c457e87fb1b9d48c640086a10ff60c948f6951523610916a6a8244a15b127c58290ad221543ee0f99270a15b127c58282451b0e0a348568d8b0caa348a856c433100e195c87d4cdda7222c8a24fc49f215a1fec66e8aeb0f922bc28ffcadd167e2abc53c8751294d413e56b93f7209d457e19394a6a15b127c92785b127224992791cb191e462c7251ec75f0fdd19a61818dd107ae018402e855b0cd1127e6c38245215a28f4400849e947b0c0c32b828124ce48c43b6800f02820f5ca8490c8893f09148568d870606127c8ff91651d2242b46c38245060628f424f92f70a1a47fc98f915f22ca050c234800d2286409c1e985691f8a0bdc36f87b8a63f050c181931ea2cb050c3da91650bc14bde12290312159498637087c4893f361c12290ad24ce0c0c24f92f70286498498fd3091c4949860a18469001a450c1e98fc524c14c2605d80e5014d4bde6c38245215a0c0c8ff52678ede09fc91851ff9d02543c03a807329e542b651e8d87215a1a843fd832523da545480685b124cd47b6350800f2572292a856cd87048a4c7c32a86571a462052695c55b03f20a9c6884d23860610148568d231cc200ec03a8073007234aa8b9d45f169943ee14080130606101486a917507ae04ec5ce93cf271243ea8b2c51f2191358e2938d6328724fec97b8d70a15b2e7c7a4873122c9127e7858e810076127a51ed1ed100228f26ffc62922e51cde39b8e16947b361c1228d9f27624c7c51e86d91bfd28f69d88d87048a47b46cf869903e633745748acb15da2bac54e8a3d14ce1d448ff4dff8c9a192c6c382450d3242b43e283a71bfe018471090f3179615bc29550ad8c9a192c01b803b215a0e941314cdd99ba361a856c64d0c9642b400c88fb129e23944a9930911e94c7e6c38d8b04894c263a8871123fd47b68f68e249bff0c0c6ff81431d52374419680a6a60f01740fa8b74a47b4324031813b1ba124168798904a3db47b412286d3193d379e39b84c71bcd47fe3598d65a5da359468051ed848a361c34c8814a3030e9c4ac45158c921cb428f93fb20b2358c97b85150bc2050c9bb495986064324865833303ea03140314699860610143fd843312b21a643f285f90bf62e7c98f93cf2196050c68887c3189a09c49cd86828d3310147a48c3f0e7e1d0409d8699189a408413d8bd597aa11a24acc433080a0c0c1c78667218e0cc498f8c3f02764082219c6490e564c7c1e2c68101a619f2122cd8708660f144ac87fb16060914715c7c915f9091632486a12302116c8d882450a4a1e043978e2aa3031a844d18a4b236125661e28b05051a0f1458284331b0e201c4ac910b8f9e2bf24acc6490e5625643f490af973e09e49529389210f17541ea49598e563dbc3d5895920b5243603680111b7e42bc861890c9fc30f9c76643c3900e1fec7f08b4707861d7a7f0c7fb100e0f0c1934e2b96d238ac3854f2b8d42268c52586f087871cac32487fb0db233b433d84bd098e0f0c82d94969e3f409c1424e7387d63bd26bdd10b0cf61a0c28582a705360a0c3258d11006d35e621682d708f5355e1848354878b361c1e28cdd8b6206925d0c4d30d0d23461cc8e328c771b4c7ce461f8f8e2c821e2c4331b0e2ba45728acb1506187c1e288c5126e256c4b2863b0ea21d643ab8aeb15e619243fd88d115e20fac4b985f10bde33743598ba114cd337657285ef0be20fac5d08a6706ea0b746ab8dd49743303c4e78a13130e292460d83770346248454e847d085e2ea231dcacb15ca187c31d8a670d6634047128cd7153a23449848af291a31fec51e463b95ca2a0c31d8af30ff62bc41f587c915d61a846078a491242108c4d188d08c771f1c6bc8af0878b10cc574861f150621fc4538ba119ba2ba43ac875b159618ec53382dd1c4a040c5338375139e284c66b8a9d078a421c7f082409af318543e78d7b15d52e862198d8715d22e8457988a715962a0c9d993b114ce0dd454e83c519f134b63ca88149743187c5418ba119bb1acc31d8a6697431fec51e8acb15e20fac6928ae50c76299c680893d105e1a24a068cd7078928f6578870d0e222bac32486a1048a35e4468ca4b24cd18ee6078e248c3f2bb44038af1100239ca2f6cc1b153910ce78f8433174210cc79593070c3e2bfc57d9521160a1d5c3558af7086617b46c388d1118a24dc4b28a3d23fe29a41ba82dd1266406c3d28a9f0e1a0c247408cdd084618ec3f74cdd9cc2)) (q (ReplayFast.packedGroup 6 0x294e184824507ee3a0497092eb01ab03543344967a12a145607485aa88cf14545918af300aa1b84233461f900e49f228ac0550dc21d2c403861f0f8e1452466d09501f22f4228acd5f15e1119e3a5937487ef0c3c7c642ff87324982126c5a70b52145426f82fe81a318ec64a84bd272d01560688055049a23341fb8f2308ce2b247988b3915be2d1c5588a7b26a22972233c24d00aa0fdc46680d104aa182c333896512d2229c4178cdf198e259a1fbc24d00aa03441fb8ca1261e2d1c233939487ef0934466805501a20954305866712ca229c1fb86d9102a512496987cf19e5264628485070a8a16224b3cb1915aa5094538917914a52336126805501a209144668ac9261e2ce456f8b47156229eca259395074e2f6c6f983690d660b7410483db1d1a1f1459788a51152319c4158be3124a1a3411d925b099e07449e4921e919b0914126805501a20954305866712ca229c4b388cd074e1f144c88cdfa66e2b0a4c8c66712d220bc4b288a71322331e3ab87d31265264656a942514e22a9c55f836905ba3bc423d80d7033a37f2499cab314c62af44998a98919b3a7ca5c837b119a298c8388a9892cf034412a860b00aa199c4b28d25049a091436c8bdb0c6620544b3837b2856233453192ed1531259e31086490e5633b43de9059038207dc2e8896688cf1924a3a424d80aa034412a860b048a1b9462b81d91f66331c333896512d2226c4538d25105e29242339019194a0932233c0d100aa315c0ec8cc70dca09543058e0706be264440a424d849a119c4b584cf0b56035c66f8da986823bc4a114cc795923cc45798f6316452646333896511362644524cabb15ca2b445278a8907ba331a4c8c66712d220bc4c88da9049b09345658a4915063e4455a4da98b7e31ae3e78a549323192467685ed03a23dbc1ed89908ccf4fd4333499192ca25a444d882f28060c6c53f89911481199e3e992cb0fdd119e6d48ad480ab2054068824508ce321c6358e1106020e3c02a86670f7a44a4a2981c32345384698794271c5a224a635c0ef07361f146fd8c6a8ccf0e3c33387c498d74f4c077839b22524a42233c24501a209543108c871c2214349878245190e034412a86211c221434a1380d1048a321c12a86211c221434312866908ce47a480c8e9b18d53a7e1bd8ab298d72a0c6358ab49d37091406882550c4a19a464384670c4238442868e2d86f64b42233c0ef073616ac233912909b6088401d4e118c921cac3de8f0b20b20c2c293909488cf0d641ad87bb06160c3423382c905a2545c03a4da9a84a294c5468f33157d259e1538f6e81a3034440a48e596421f2458d4345850a0f5217fca0901b3178478185da81a3036406894ef01b20344122834505fe2394305862501f216ac2678da892a71d7c4a9896512ce34946cc8d8d15aa36b66bd8b309b534de44a989651a4a36a45748ae712d62bb26d4d37b1b5a25ac6d448e58b52145450480f90bc2176c03d8f0285ff0d1406880d90c0a09141848c1b190e0bfc33484531b9e16944728b3915be2cbc5a38a7b16820c9c35591f51d3e2a5c0e8913c91cb09143348045183623943e18d649b9f3b540e4835c9acb141c2528d1a91cb114c18487c51aae1aa410082c721aa0f441ed930d0f9e1d7c5988a8f27ee1a2474d925485ff306c18485a7095242540e481cd09be5194a2d83d105460bfa334c6210c4a49121a2c0d901a209140ec88e51d8a0d143348b3915be2d1c5588a7b16820c9ca57466991ca38446b28303080a373c198866903f2174c1548f489c230e9c6b2cd65261935ee5998a710e1e38426b2cec50ebe29843e78b31126629ca1a2c5a709b642546bd8dcf068a35926e7c4051cdd0d163af834514c24c346d0c36106d2297a6bdc35f074e0d146b2ca9716722b7c5a38a7b16820c9c8fa43458ebe29841a2930c94c329f45548a9b155647d453043458862169c2d484cf01ae359434c90ed068935963af88a917c636347164cad88461a661b0834081a30364068924e878707c434140d181a2193432587bb0d320364122909502860f0c3108625001a32b406a83f70c96193484a814307861884312800d0f7603a40538e070db2046c6b290f3128e35d428540d58286239407a8453014e0f4c0b680d4995b091406c80d10c96193484a814307861884312800d0c161eec34c86db1c660d7c1cc83af1aca43cc84f8cac9acb2e7c3f482711a2132b60a190f30fd6251c204868301aa074405380d72882254c656896499bf337c5514cada7fa226c45391392805254e51e87cf29050f0e2d385a90a6e15b42f040d181a2306c34c83c307ef0ec470343c3848a036406886990f7a0c3c18889530c1618841e185fb187e17e42c490950db212f46bd43c38f7a0c44187909518361a6432d8cad0e1a30fc09d85df128e129c77d85ab0d52035c1fb8b3915be2d1c5588a7b29460f0c6b243f78ebe4ff49868da116662a4453a83f71675368688e843112ca259c4538d99068234041b08a5e995b49643f5851b20b5254e84a85a709421ed677d87c31c0d0346122869901a117b62fd8b9f187e07c433e40d18db61ef4188830f183638cc84a83af01a2145431281b101f216ac250867b187e1f9c3f290bc8a2b169c2d484a71412178206cc2450a2a03645748acb15ce2bb471d8af30eae48c453387b51266) (ReplayFast.packedGroup 6 0x2e3c6b886cd1c1535c600b8cb91c8a45ac2a384e122652e3e6bb8055282a35c42738b8e88cf01f471086c11c16360c233867d0cf606f42a5828525fd360e3be8ed11dde139c4f24d7780aa194432986471aed340e5f7805512762024a638d831fee1b341878055101238842338e5b215e088c34d878f058a3af416583d107f2340c0ff4ff79b06015449d8809298e50543668f8d89ba42ba72dc6c10cfa19ec85784a10a964ebc01e916b1cb5360e5f78055127620246c195130d9a427a6c1c8090d82427c81a813b204a1bdc2f04bef927601545e5901917de423c85e94150bb201f42b88fb30a2e15b467a86cf22d643ac3534bef92762f2c02a85d90bb605045f7931d28d637f440493cd094e0fec85790ad07a21b046c187431fed2fbe49d8bcb00aa33c48c483fb127200ec01e89e500ea4d04351493b80aa24ec5f784eb0b4d25be32886531c7124ee02a8bef12761eec328865300ee050ca638bcb204e2e7a49dcbef00fa01ec4b780550d9a1384048856b21da24eca638f8d002e32e48994f8d9ae22e4249dd0ed00aa2fbc03e807b0d9a382c7d985fb1f1a06bc49d85e1245a342471250ed97de01543668fb30bb125e616e8978a187212424f9512a17b01f403d906d0bb1423e5e5877d19e23b4403b4d779ae235dc847509fa98e09542ac8011001e00f484f4bef97de2052857c6a30d3a0b3c3c750ad8d9e0874351509fa3a228d25f7c96f00aa2fbc32886530c9e40642fc92f50b1220a4847c03d2265406602a864f0ca619445e585d9265200f46ba913297df2fbc02a9019093e306c3de93af0d9a421e26e9120a0ff1e3c83f501980aa2fe4366901884471a7c11181c5290245525f7c96f00aa1b3c5f786510ca6193c82b85f925ea41c62c48829007a00dc282505797961764994803d006e35d42824bef80aa1b3c82b87bd093e4ebc26e8bef0d4608744f6449f8bf2416c5cf85fb173a09e424f505780aa1b3c5fc90189a07340c71250198f7a17642ed9019275d2fe63de871f17f21ccc3f5493b873224ea5f7cb9f094e175434e8bef0f1d36265ce8d88a033129c0a090138d4633ec34e4ff3a3b6169a4b7c96f10293ece2b8856d0d393e362fc905b183643aa4b7c0550d82191c7d98f8d086625ba7c6c6c10c8e3e345cf8d27097a4ebc3de496f8e5633b44b787e91356421c3844fb38c8e17b47c6c96f0bb604ec61f867b24be4ca24b7c72b1ede49bc33d48e392de52d200cc45b08b24ae4840890d0022238c00689e91a5e52d400c8717294d3d8e2b8925f0bc2050c74d933e9a071b941d78d029e4715b42804f0780860ebc9484f03861e516c1e883d905464c9a623c6b31a01223659b8b4d168a2abc4468a79068e22a43598209188d3bc65e88d11061e01d276acb37165a2d1456e8a95203629e274fc64b0c9a01d274dc64b0c9a01da645c31119153a261ae808b07b138b614f88f507ad3846391864920ad37f65e5827b04e24f3403a4de78c9209e481a87089b9f349c33d854300c5349e33f82a90cf531aea758ab084ab09140a094c71c9201ca122c07900f62d8a02ac24500aa188c12a8803271616a426784df09b61fec4008d77149636fc22c86a11c5e531c3a78cfb1c720c3c92f8e671ae24ad41ed8c6b01f207649af8d27166e358e3e48b309a4f363448b8c3d1a4e1f8c3e48e889a4f47fc5a24c6b81aa321c19e80451e85292e03d8bdf08b6292c896405580aa31aa06dc64b1b69015612280db04aa1894310860b00aa20244068dcf26a632146b187c50d523a1c6934dcfa6a6381a693cb37169a29e45578347273e349a6ddca970f8e2a526b1d23508921e2c7be94631d0219542938d632a2636ec6abc05f00ba1d3206dc0db18d731ac93e4bc189162f424cfc99f13ce28ac5e04749932e277c5118bc088cf153c3a440db80aa2034122805518d6119c6e78d570c4a036c1dd83f725d62334740925b1b0e0c0c2578ff29b9f169c2d484df09b60fdc71c94052996110c8094d578c4a1884a658443001931ae404805488cf01541cac3ab19090cae118826481b70154220880906120e541228ef71aae1e2c60d81c9215a3a049788e3b0b7e31ac52e40d581de0e6c8578ef681a3086c132405581a2015406a88070656119c36f8c9f01b61f124d3c9a71591036e6f5835f01b63a1c95d4d5f9576513c568432b80aa52a406ac0d100aa201c06a92a10dc21d2a06ad0b926f1034602a86df048a201c3e280d501a20c0c85f83a70f7a0cac6b284df09b649f4679c3030f7a0fdc01e814322ca189489d800d014e0cb45e8432b874e0c0c32481890c96093497586210c4a050c0068bd121920cac6f340d180aa201c068927c998f12f477d4bd1a9ee0f5a446cb37152a2b7453c888d155d294e2d485a701d2136c1e788312129034612280550dbe1f1406a84670762201c1af879501a20fdc5e88cc7212a0c440a180e90b56029c26780a914a62ce453d8a9715622cbc0ed935a94a71ba41dd87c714a5331e32a852724861dbc8474bd19ae216a492d8d4894a72bc459b89a9152a2b7453c8a37155e49ac5968209096a33e44528c6718d2330479081d71e0d035612280550dbe1f1440384670612306c1c7918314a603546b294ef09be136c01e9465039a0f446e789190b4a17646b8852b0a7a142a06ac3090c96193484a80d525c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db480887c506be16a406b8bc118ae3a2c4ad89e1104e02a42cc84af0f9a2afc5618e4d1b862af2745d3dd127d2f063e2835f07621cec3de86f90ff2108c5e087cd1302271c55f8a99157a298c1a088a707dd396e6c180a51002200c5ac84c9195644342f9859900f64c2c3248e9b252e47843fc4d399ca601848968d391caa4ee48f34e53a726453c7c44313802a005c1898e809b0720043fd88030c46189c6c18e531bae2a540ec89b89ca7375c0ec89510db232aa722c0bd0b31375e87080c9074e54341d38b6b01a61f126c1c62319731fec65c4d77948e3e9c5684cb9997235c65908cdf94b616e45814cb9a0221f345f94cab96b2132488685f311d616242804c418ff64b5a5f9cab70b722912414d2b510522cda5e0ca5715562c745618cdf18ba375a470cac715ba2c845578a5b152a23845814b6d8f9a2aca4f0c95b12be226c4178d6f0fed24fe3e6897314fd24661d294e090532d148ff8b2c8eff0d0462e91d28e53189c620461f8efe42ca29cc77d13c10d162938e5485ef1dfc38541658bc217640b285388447015407e82230c52116c40192150ff649e40a0845b0c5201e44b783030bb635c47108344844703f44008223100603f2111c0550d9a03f417b86270c460154111861f002a0c440a1800d17a21a843fd89191ae63892111c653061e003c95c87870445187e07e82f70c4e015427387f122a9139e3c3807509ba39d217bc0fd00aa11fc27386cd05ed05a60b481ae89cf015407e847f0026050c5e5800d0bc2149428b87fb1b0511fe22c910085ef0bdc00780550ca603f43c2809085ef03f402a82f70ca2193c323803d006e01dc82b8cb90a0a151c2c442f79a060bdc1e5910100210bde3c284e70d3903f602a80fd0c3e1944329864f05ee05040cc882885ef11fc406872908fe201c02a86c70c3e193c32986510f7603f417b862101aa24fc006845323e124fe329865120be24fa17bc6371d223a2c2b985690aee050c8a186a512de388410f82f71e2a3f143dc472988fe203423f880700aa1b1c30f864f0ca619443dd80fd0e52050c6bb807d0eea3a445e8891916da1a940378bf296db1694053832d0f89246648a891926711ca6329865128c511fe02a86cd1956015430f864f0ca619443dd80fd08fe18845b6803d236a050c5e087c488ff32ac02a861f0c9e194c32887bb01fa3a447458143228625bc404847f1c421ca2655c0550d9a32aa6bbc46912dd32ae02a80fd195615cc27186369957015430f864f0ca619443dd80fd16da01f42bb8077028625bc655846896db2db403783c90d492db65b691550d4a01d45f9c2c719152db68b182cb191601d2414c07900e60c444b7461f81fa20a402a861f0c4a2fca414c05501fa1b3462790130c6e13a49cc478f8bae146c144461f81fa01543c786c7100e313c30f8b6d001e05040cc8e4924f9187e02a80fd0f1e1b1c62788071b16187c3b48f0d036648cc09d88291aee13746814e0b95ba10c45574829879620a48aa461f8c3e1e3a6c4ca95137a2b72627c5730aee1a723c7c05524f2015440a947b0f1e03f46c48141033201cc62786cd1c15313e24f8c4e9c171e3c6c4805528f63e340394d8980aa03f4a3d84670c6e476c8094d77832e0664a81496f9e3e0f62414c77f04fe1c2c645852700791e3e07e805500fa51dc2b985770d3a1b3c3de8c1b14091ca61428d1085832b4c769865e836709e4394870281fb0154160880701fa194c32781b302862f2c11285e11c4201f428b8d76844b050c4148bca81fb015416086c701fa25bc5b6878f00f6382c112880d08d11e3e02a82c10d8e25bc187880701fa0f2c222878e8d371a6c3dc4d719232176a48ac05f122925be02a82c10d8e25bc3b98fb30d3a1784273951e92df0b0440380fd00aa1b1c1e58445032a11540a08d8b0f1e17841888073094e448461a8f071c490b0602a82c100fa25bc32886530c9e01dc0a18bcb0bc215046b88d839c4235de304828502e234426b8c2c112de0154329865100ee050c2f0856d0ae201f403d80fd101211a43668cab8d4a0d343e24bf39f6e38924b7c96f061e2fcc02a4bef8ae215b467a4b8f84ea0f5a4b7c0fd058251ec3de8e5300ed0b0602a82c112de193c6bb9019028620a6887882892df015436680fd058201541e58445102924ee56f8ef914f51e3e6c594f088cf1b3402a43cba02601bc474869e8583015436680550582191c32786530ca240642fc8cb920e10b0607e805524f20b021e4c2d10f1d0b06a3d82c10f7a306c1e585db0bc217ec1e49415094e41fc16882cd0d4d0f261e488091b1244bc039908c8583340c3de8bef079617ec2f08d89094e42ba07ec05508ce1b1c40394c701fa25bc6559279101a0b0207ec467100e531c02a86c7036603f403d807d0ee602420d9c6510ca6419450040fd901a201ca6380550d8e0b041878b6d001e050481383d307b2071407e81710bb503f621089b11f820e9c07e81b303350b0640394c700aa1b1c5c78d0317de24ec25389ed0bc21dd409d869f0c120b042a785470f71340e01d803d0d452fbe2ec85db0282404c253803c971f531c84f87691cca279409d8c309277201c71080550d8e1a8c34e877519f60a140a08d8b12320f52233c05524f2015449d880908ce531c7f9446780aa24ec40494c71aee2fbc68184672186) (q (ReplayFast.packedGroup 6 0x1fac82d840729ad3c763a186290c4e3c7478f852b20b63cae8798db300e93c7e26294949e3b12eca4a4f1592aa4c6a759c1b327c90596792807d0a4a059403b87071d66030c50893a49e0f33c42ec85db0a3e04d473293bc9df307d478e4ed39c5e114440c4ebd827e17826ffc7810a4a2da46ff4ea58bea1ccca374e978e0e0a643dc4e91871a0d5a745c3db1b65396e22b8e5a9d13050c11291e10bc215943dc82990546344272dc33b0612466481387790eee05044864e4d8c9a07ac33e4e01987e018c3f582a70cf90f1e1e382690fd536f61848e01144136ce187800f04f64ae41e84dad8746407a394c62300fa13ac39491c5039936865968a9518da29e26c0c13f01b135ee53785a89a731dec90a864f0076453c2fa92871a7220642288080905301ec414424785de125412382ac9aef3b841364d638ce6034a69cd1011a27113c40c4cb998d23abc8c78b2c97a71f345598abd14c62f4c53f4cab8c4e18a40404ca38186238a5f7cbef26d9261622c898500e92656187899498fb453c2f985f50ba609c49964bef8f923a5a5c1c64724be19ec69387bd227e4f341888d0296db3ecc32990c08fef06a46d94715967a2cac38a8b4889cf2cb496693e880ff0fac136403b80fe00ec3118b92807701fc36687fb23ee368c400880309ce2db4327877b17761a7434f84dd09c20d240e3803b013e35fc05185990b2e13cc2f189d5242a108c037818b023e23846bb90111d16257c41787f707d624849b04b6d8ff6139c96b4a61939230847f544e780fe1b344008da324f22984273847f16c601ec3c284e122ae02448cc8e7504521eec82b807703b2092c0a180ff0a0e16440534b63844a2d8c25d8037007a26425b1c5930be619ac2c484dd0a01139e530807f24f21b3431386290fea1fc48aa84e70622050c3758aaba442164a537c1b50a56036402f8e3e94c301fc5dd877b0c9e0fdc35083111bfe27944728b629497087435249b18de62a2247cc1a108f1238e1818cf708020a6c1eb48298ff2064406c85e1094e39d2394c78527551bce1f588f88583059c87241cd9caa41b45f794dc80ff200c3fd88010e5201fc3118efd0b5203d407b849125c2321c95191ab1b7e49fc7c78e2f13623df416592b50e9e34e47c591e706be288476a85e3095e0f6c9af87e312b625744af88271b3220bc1608e99209e36046bd407f8e5220043fd8803190e20a40e688e30a1a01fc1af839b0f86460c37989511736268c2f1842325e6292c528cadd14f22cb45638a9505ba076c1ee918694974e045b683eb27be257c41787cd08f22aec0d18a4492a340ac4c846f38e5201fc8c187c3073620044148c87039a14347c781fb23ce254428380151d4901fe3fd88010e5220a464381cd0a1a3e3c47188030f8a01fc31386290fea1fc40b3942f14c22aac25d80d300ea1c3478586f32796178c9798a4b27022db4069870d07d625cc4ad895f104e20bc4928b1721ce29444d98a6e955716648f3830d01360d5a530c9e9097613fc03a80bd024d27a62c985990be6275405e86550cd520a670386d90992460c4fe8caa839b1ca43fd89e9073620a425d81cd25ad292e59b8add14f22cb45638bb51529073622b8c1b061219640e681c91d11022e045835c93d320043fd87430e52321c3e280d30b2601fc3fa89e125ad20a6394951b1052479a4f0c3090dd501fe052919918360cf40e4807e92a3394c40187fb0e52238c20d88010b32479c7bc8f0b0bc21be437986ff0ff20ab422e82fc91c70cec22b86a107ee268c65c48818f7612b2414c72906020e3c3de8d131052072401d84ab11c6086c252907b11ca2204a8085d891cb189c314801091c708ac16782b921a239fc3fc4829871e0c04601900b06a91ca640087fb1006254439488e511c6188c12681d914a620a2471c7fb12a21ca447288011006238c5818b211052076447bc5b914b5239635083f718fa37fc697472992a220043fd88030e52167c31185a90b4e292c26788e5049a124452984db1bae0764a728dbf256a38e49af845904f60c3c71783d10e9e0f6c48a852b0bb2178c3f1895b12ba34946cc8d8d1b5a3ea2472c6a107ee37fc6df472992a2200439488e38db213248868cab0c4e3a6c0a185e11aea3c8a394c9510ff6200c3948dbd17051ca64a888010ff6200c47286a107ee31f44f0872907d637fc47b890d13d2003482380111b0600f44c886e51b42238a4f0c7fb12a2200c40088e507ee31f435083031bae1ef474089e1201a46c42dc90a291cb0eec95a88e51bae07649af8d6314c22aac3e489e7145629cc6518a8e955736845948a91184629d2530caab154a29843a88aa891cb23943e48a550b722bf26dec3f71e561fd43f98dbd210137fe31387811b7b14946de85e10caa547a394cc7d0d421ca47af86550c4e1e046de4d83801a004401b4167835e059c8a54c7d80f6545247ccc7d12e51ca63508dff11f23d7c0a187289973545448649e18c4e459403b495190021fec4018d83014a27846eb87c5075e3aac4dc8cb90b52044c2cc84c912a132e64f08d83014a1f141d7880310021fec6eb8eab1372396c4a849e19b06029440087fb100632e42d487c501ae28240da824d06be176c2f18bc113c22b1c5a28add16422abc52d842503460d0445388c522f2333c53c8c2515292f06324910c93c3) (ReplayFast.packedGroup 6 0x541c007821522a60974487835f20d52dbe31386230d4247b45ff8de293d300ec311835b13f20b3c25d89e50c52189c31193ff173a034c3f88951278a00da4f2c6290c4e193c3bd8a35195627942788cbe86b70d6c5b789e89d373f148a049e986b627a41678e9b24b6530274dc35b0076522a5e3c687166d0d6e4f485931d360d6c7c68491178e16a27c6c03b06b63d8e72289f89e9737fc4aa800c86b70d6c8f34dfd92922f8c3438dea8cd72af43e68b2c86b727a42c98e9b059e34e42fa85f3229e00ec2cc866b014a2f046c6858906b635ac6fe4d8d80f6149472a435b96a602942c490df0a020444021811b099e13b447580170a4e444411589b506b61d3c992927b1292541c5a88be31b1919ae1678dff23da25543354e9b859e17d4749c03b1d171e0c689cd130ff139061da825e9bfb02942cc85010a1602f408883450b5213b24f4c59313d234c601d862313f130ae9548b57152527a62f982cf0b3202f4847878313aa195c4f44be7a7f2433452042cf859e4b5c5f382cf20463f325f3c2cf268e164a5c1c56d094e036250cc3a91c811e3e0f690ba859f0b3c3c7803b14322cf45c1923f007617d42ec90e1172341a44a34b838076417c50cc2cf0f1e286425d84c517062e448a7859111c633dc0a181e920ed2e4626284bb0076176429585711bb12e0e1678a19098a12ec3c7803b0bea176487090690a55286616783030b26453c2008831132e00ec3c78b6b14321244a454a19a46e4032418c45929e90f1e6fe8be6859f1e3c01d82cf0992164c2fa83c7106249021e3c3c7099200ec871830908ae1ef47b1878d298e3a7a418c78f059e13242cc8a191062050c05e85e11aea15b428085030dba01125b1c6810d5207445aacc2b0f8119ae008866a94331e3c11282cf0992164c01d85f516aa0f1c2f9914f24be3764335874f0f1a34c432582711a4e206435486dd051249ec2ea894914322f8c26787c90d0e2cc2418c4c91d3620c45c84b55878e17d48a784c9167e2d1459b875116aa29e46248aaf0612115c93f87bd298e192c4a74b5583e21b7469386830c9a192c7e2829f1a22253a1e3c4c90d862e0a167c78f00760b3c59e923f00762cac5498b3d16861c3c51989a50bea176c3ff94950bb22f2c62f813b095e12ec994894727720f1c82d89950aa612442b6919907a22c0467f8aad2552108c5a98b350cbe1d444848c9b1746134c91c499788b6050481342cf932e17d495a87430be6453c2fb85e30f1e00ec16784af0976034c5aa8b531e962d8c7498e8b1f1a41a624889f89f1b00ec8344f4b86121ef432c81c9103209d46de4e9380761e3c4cb85f5059e1d0c0698b5516a6164425d84af256a17cc2fb85e316c63a2c838807b09223a4c02193e1245a538c2f04e939e9649ea745c07d00f23a4c112895b00ea3a2c3f14b63967e2d145968a9525862aba5aac03b08fe37649dc87850bc251345b142cf859e2d54a7791e696ab1e3c01d8b9313f10b3e4cb878f0b322d54167803b0f1e265c2fa90711bb215d42b58f8ca0e300ec4cb85f50f1e41a63c68dd8a0cb17540a089ed27d90b3e3c7899716aa02f42fa803b08b241948718309059e50ca832c9970bc617dc2f985f500762d4c03e8589229e09c422c8079256a1d0c8328e9312b61f8c1ed81a50f9236cc1e883d50b6e23ec2ea8afd09b62202749c82718b61f049588b571d261982832cb45152a2abc59b906506ce41a2749c1d11d25419695a8da1166e34149b54b558bea17cc8a7803b1bb21e142c48b5508b605042f080d91032129c73d828922d606a408d82990929335654a88a1155d2d5623f8581001e360c28149978f1e176401d85932772376401d85d90b264ee499489470ada33fc5a9830f233212442a9948504ea12bc62f87ff20b62d5c1e887eb0f82108c3868943129225046338be31746197c66a8b271652265c51189df154a2c945698be90ea22e823c7c03b21022cf45aa803b2102378c3c784c920e2427c181949120c941c601d90811bc611643c784c920e2453c2f985d320fe1bac1388311051241ec8f3509f8ba617cc8a78303194610045e8908ea10342049a39070a11f18a431388e5001e19aa840d0710ba617cc8a7878f0992420422382890dd60a6c14f87bb0d01420601d862313f241c483f878f0c52189c311907b269941fe22b89e0a0f713242cc80bd0ba218a4311803b08b23a7c815910d14321b7427c8d3f058141c65ac878ea0cb3a7c3de50578c8e1ef23c7c03b0f1e2cf482b90651e22131425d803b0f1e2cf45aa86290c4e43cc4968db320b648fa832c03b0f1e417e59e859320af17d491f478f8fe21e3a827d0c91b65411e18186eaa057174c8a792ef1309406622e8d5b2606206263ec03b0c46522a3c7c78f0bea189c3148c7d00260054006898525ad31f631486270c4631f4805c8e527d931f63c785f518fa4b5a65fcf1d197d3fde2db8a6c9fe73c747d34c7d8076116463e4fa99fde40bc8a04fa789ba12b27c6c5010a06010c373478fa83e18a431386230f1e23949a54f5f8076188c9ce4f1d8ca2194c03a478f9e3a1e3c7af94ef0c4e18a48b58db300ea3df625d85929ebf0184a6b4f2b8916123c8724f1d80763c7440c478f9e3a11643148627007620643c78c5f0a5645ac795478f8976137432886a7095a0b1c3c74f1d9e3a))) (q (q (ReplayFast.packedGroup 6 0x360c2c38e7c89ff161479141458076006c0b2807d00f21de440285930bee13fc9b18145002a14dc06c9297049b06c4110c24d13f106c60d781b0828b13fc2c985f30bee01e403e81650076006c1298e550a5612ac6e7803b0036094c3bc807d0b2617cc03c816509fe395429585f7028a2e0c73a9363100a1ff40e38ffb01f2304c4fc41c7838e088227fc01b02ca1de422c87f8852f2a4c5a4871515b64aa437942218e2a19aa0b2c03b0c4627e40b282210076006c3fe86270c52003431190e1052e490427bceaf1f09088600d88050076188c4fc82210bee40e400d87fd02ca004c3138629001a00544c2914f09ee164426487790c4600ec12989d50cb22f8427f4b6f96a21ab4a8349d593aa4c947708b6f16a12756173821d13aa1a9415484ef0f712dbe65c89431ff23fdc7d049d5843a243e021826084a71b2412944ff898a018c17384c9023e04849f084ff09e613f41d98f7f0f721c343358bd31b4119ae5498ac516562b6c59a8bb514ed0886313862902ca003427b8221277513de0b2862300763d8a110c01500361ff40a190f3062211641e9852b100a24520b2c6290c4e188c01d934f09ee131425d81650c52189c311801b00761de403a8305209e408c33585f7229e0b9c0f4826f1d364c4c11080d30f7240e473c84fd24e519ae3138629098a12ec03a904f20460c14311801b007648848708e7f076a425c829833303ca20141db44f798fa05921adc1f50d050a5e22c904682cb18a4313862300764d3c0b284bb0076006c311877900ea0a5c2fb914f0b220b9c1378221100a40e41ad89f888a31164977422188ba088416942978036201401d8623052e27e21dac45d04420c2c1ae429782ca488425d80751e220a5c9e5435b9cf20b3e090811f00860eca14bc01b0ef218a431386230ffa00ec22c8db3027609ec47a842120723c0c06982e7044208543dc83b309fa43920b2c6290c4e188c01d81652016378a0b2c01b02ca1b5474f910c82cb006c402801b0b2617dc3fe903902ca4b5a0e3d0d7263232e44a141b1a7c20ecc09041658036164c8a782e70ba2174c3bc86230ffa00ec22c907f04e21bac8158e7907aa0b4c3dd8ff3095a3f141008253099e1ee427b91e7024a0d7c9af92411bf2541a09fca031fca27fa09cc2eb17d9006e167803b06b6132426281c70272006c18380c3036232ac14b83b502ca04fc9849359014d0596006890b0f0205948a743b586b613140e3801b059e04e40d88e92852f19ac3a641b1802617d486e81b080370d6c0e384bb059e006c746807280370d6c0e38139003600ec16784bb076a36fc98d800f007a304c5ff401b859e12ec262801b076a132403c86a10f0601d49e283050e9a0aac1549053066e16442ed401b807617d43ff8fef205e43845ce801b01960c147c78337066607941db4139838e0d6c26284c9059e00ec31186270c520a5c0098307018600343c181b1203211448ae8ea9014e175c09c80631db619ae15582a91a8911468a785d11d363b6a0d8c0c30bea1ffc7f7902f22ba06c4a498b9c852f18a4313862306b612ec01d829727da378a14bc2cf06b612ec0e38e8d00e9071e48781c7059e00ec5b78297092216a40798e8b00190a5e5b7890f038e0b3c01d8cbf052e438c78587810df23af4006429780760d6c48789d5095e13245b782cf038e32ac99280a516a611443c08951052e19aa228ccbf16de00ec48781c713f20b3c655803b017a1fe440c84510906122400681210a4a06d265fc2cf0f062dbc01d890f1a2532ae3508f4a93ab0b3c69c92150c9e1dec5cd90ff13a92dbe48781c70bea4ea42ed4a358086437a4f4c6bb14e9275603783cb09e21a9a487c623007627e401d835b0992243c1678627038e18a400687830d42188c26284af27fe457403185d30ba2275413993eb0f76193c38682a500e22d4c99280d701ce206422782d304024a744f489f50f9a51c24f4c7c1128625046338ba30cbe0d0c552490f8076188c0e385f52811071e167890f038e0ed66ff8d8c838f00ec1ad84c9121e27a45a984c509760b3c51a8b6f12aa01cc05286571f1e32fc9928cab13f2169c76987bd099e13cc3a781c7076a37f493d4cab859e0d6c25d8b6f00e63e3c51a8955121e27a401d8d6b19550ed60f1826104c60bbc1da4cbfa8164e4a655c0a509922d4c257895100864c94335d27b1286319c33586631d6a1f349b94b6f921e0d6c25d82cf16de32ac71c85a91f1e03e2655cb6f007627e25b7ca35121e0d6c25d82cf00762dbc71c8e8b001d2dbe1ad84c527fe018c01d84c9146a243c4f48b53097612bc1678b6f014a32aa5b7c6a123da4cea51ac03b06b6243c4f484bb059e17d42ed87ff146a050409a8073031e2e747c787eb07b63e2405285f50bb613245a985971fb216a405492a912a209b4021940e946b243c2fa85db06b613141678a3500ba4ffc7294a3580c63a940a249e989760b3c69c92150c9e1dec5cd90ff079613c451a490f921e34c24f2c6290c4e195c007878313a9243e01d82cf06b612bc26484bb13ca27a45b78b530c52189c31184c527fe018c4878cab92a200dc0218657001e3e3c99293d924f61c344a18c671bd6454c335490f86b613149ff806300760b3c25784c9097627944f48b6f0c52189c31180d309fe1b9c38682a9054a4c945a98b5117fe) (ReplayFast.packedGroup 6 0x14ae0038acb153a0db49a189411746255a1a2c079068a01d227fc0fb09fa1e0c00391010c9e0b3473686a689fb0f1c03e80fb01fe4e2c2d484db14dd0f1e0038459078e1de47d643c7878e116403c807d000e2d3c7178cfb059620646de8007034a54640d283c708b2001c27e8b4f103238bc3a785bd153a08d46248a6689fb03ec003847f28610f1e1e385bd034913de22c8e2f0e9e03ec23f8b531b5d139e5cf93cc878f001c07d814508fe1ff43ff86a106b62b845748aeb15062b2c5768b5d22921d444a48be31b5d0d6e0038ca685cf0db45af42cf80f201f43c186490e5638549ec91b92506537a0a2c303080a05120b2cd75240505161e38831173d03ee00386230c4e18a4a798623000e059435080fb0ff60514a1f871c828b001c07d81650d42051214bc64f0d9e187a126c72b19da358c3404221956a4b1c578416582ca188c8048165000e03ec11186230fae1c720f5cfeb15a5059600380fb04460516a4e8ab481ff001c5a740fb800e4ab2038c6d11495006e58d8b1715123fac536400780362014038914f003603ec3b585f71cca3c94a688145297e001c0b28073277a0c1c06180a7007706543fc400780e2453c00d80fb0ed617dc7328f2529a2001c0a2803b04a603fc0b2807303d603cc2d441eb8ff2062c22f8e8f13f202f4167416581f600ec00d8253028a001c038876b229e17dc73281651e4a534498d800d1c724d320b2c5850a4a3a5a07fd14f00361dac2fb8e651e4a1ff401d8dff1d66255413c91550f7601b46c187070ff217547a683d705e22eac130407181f62e6c01d8007028a006c3b58f072636242c678800f201a36fc01e8c1313b1001e0a2803b0036094c07d94bf0ed61ff403c86a1100a4d8c0af81eb0bee453c73281af02ca5344974827305ce53643dd86490baa1ee403a87f90846088403880c3014e03fc6858007249a0d7c9c3824d12822e8c6c7407188360ab403881fa8443169c2d484ef27a901c64fc80bd00e2390c06b835f04424c94126cb6f0f8108864a08ba306822abc3e68a9883d705142ed80fb0d4201e497c415f80f201f490a864f0795051631486270c4600ec9a780fb003607ac7af80fb003605140af81eba29e06c62e892e8828b051425d803b0c52189c311934882cb39949e8415f8036051425d86290c4603ec01d89f922ba4ffca7f8074828b18a4313803b0036094c07d876b0ffa05142c985f7229e27947a785d11cca534497487071bc601b46978d8314220a641308594828b189c311803b003603ec3fe90830d4247b47a588e517fd03ee00d880502ca03ec0a285f7229e17cc0af84bb0b2206c49a341c7a1ae1f020d8c01b00760c0c8648e5b19ee238c4cb833303de07a40a181af076e00dc01c811e82bf05148a785f701f600ec00d825302be1d141ad415f82be03ec0a285f30bee059401d801b04a606c46da81c70ee21de43bb8dcb0f5a140467788ea838f0c042f985f700364d8c3fc845f1b96071ca8d80c322ae14ac1a68f16838f13fc72a41b1807603ec5b5822082bf03ec5b58145229e059401d89850035051601d80fb21c205942ec8b910b2503ee00d8805028a131425d84c902ca006c3fe803b049a408c0d8877127721de43bb85d90bc206d40af85f7256e071c0f5933d01f6073427b91ef042e0d720e6c043023d06c61268145098a00ec0b282970bee06c427b93630ff24cf434b41b1828a0a5c2fb824d2046131425d84c902ca00ec00d82530ffa1fe499e81af036211749888dcb09e613f402193450af2071c2ea9157039a0d4c03841b1a61629bc0d84297828a37dc126c14502ca006c01d824d27721de43bb85d90bc208940a0866a849b0514262803b003605941299199052e17dc8a785910a6e09348cc801b0ffa139c22c8dbf092248b408083111c5a3a22273d199298e38bc080429782ca46641dd8145099212bc01d801b0ffa094c2ec85db1796251c2b68b6d028204ec2c28491245a27e40d885090152010c935924116ae435c3e0894318ce31a474c84e6828b006c402814483d736046e54145852e164c2f985f703d605140b2801b007613dc37987f90eee372c67789f88de707ac2c9829709ee17cc2fb81450076059422f8697a0d2372a295c21f22ad13de01d822182ca088214bc5930be6453c2fb81eb02ca00ec00d8253052e1d147268d271c8a192c07d42978b2617cc2fb81eb028a059401d801b04a61ff414b8efd09ee372c22f87f90ee21eb451a81c689ef16142858501008613840e3429783d600ec00d82530ffa0a5c3b881c700861eb428542978b2617cc2fb81eb028a059401d801b04a61ff42958829038e3fec14b81911706178214bc01b0b2600ec3fe85e303d638bc2cc80a909ee0a5a295c01b1b9613fc7228e5483d7059400d81eb100a14aa0f5c03b0036094c8b085930c861a0c63f914f0be60a6c0f882a703d61eec3258e5b1d120f4421186968a57059401d801b0de614ac8a789859cb60882295c14502ca00ec00d82530a551bce0b2803b0036094c4c286f3028214dc2f08b830f5a14024c2c225028613fc2f046f382ca006c01d8253028a14ac8a78e5b0bee178c3fe866b0b0a124428585010202010c27081b101520a5c7c290d717dd19ae008931b001e036471c90648a6f116c3fc452b8bb2176c5e5814120da13fc007852b007a)) (q (ReplayFast.packedGroup 6 0x127e93a8ac488c3169c2d5862b0c5a028c01c8dbf0f063022193c46114f62ce41938c4888c31d7c3e98abf1892298a1b9c1110b59020600392ab01020d4427a900e864b05ec0bc83408103001c93e8fcb01022cf400387cf169502060039253064a118427b8007010254745a3408186e649b41b9875f000e18143e78b1b15522cc46248a730b6e2bf4312862101020ba427f8315073a127a27fc5f5000e2a3c1b3922704024b6c221925d05a60a7c78f874688c3118427bc3510f9e2df2230c4611676001c3e78b4688c311841b9449f8bea001ca4a8fcd23e6488492e854d0f120aa442887cf151d118623092dd0f9e2c6c64094e51402525425d939888c31f3ca0e43738bea001c5588b41165e1184982837321c22972230d0a5095e52521a8c00708710c96003881684bf0dac52c422d83ea19f2112c01121f908863c1936281ff347419a40fb926a1e9a052c1f116e90206008800d001e23ea02cca65070e291a010c68718324d0a003c00701f6008405280550446016490a877b10060894777822101023a3c2d480fe8443001c270805481ff0294112800700aa1b0402c877b0c9e1a7c01080ff140a2eea07fc007014a015402c877b044a088c07d92152222008440184610c9e1b0434f8201084603fc0ec8219044201cc87f8d7f0bc638841168a150e061c342da88e119c214c419f88a5187a24fa112c007014a088c01080fb00aa016490a877b100603fc4008225207a193c366869f0bb63884a898a150e05089632780810a4a21248fd853880b30294003805882cb4da49e740ff8ff6029627b8225158a4c8c11280ff014a059429284df22550596052822509ee2c7c07f802101f64c6c677931b158a001c5778aad02ca304c89580ed032a149c52c8e2f0ffe127c56d8c3b152505965568ac50ffe2b6c212931b000e2bbc0b28d6b09b6296424f928e82cb4c6c87c8e2e814b13dc1128ac5000e2bbc58f80ff004203ec192807b0ffa373471784230ffe2b6c27f8517014a137c6098cb323ae0d440778521125a29645f88f3302ca2a4c12f8044864b13dc07d80ff00424c6c58f800715de35ac5ee42c9a37637d2112c4f7004203ec1128325059214dc78a4325844a13dc07f8021000e0b2478a87810a4a310c4d1832516d204ec0a183cd0a5624b2164c4f7167a13dc91f822589ee03fc01080fb0ffa169c164857909be08922bcc4eb09d24c6c06cc14101b114de3c087531bb114ae7328bb28a2f01ec27587290a2e32ca27fcdcd261638ba27ec5750b4d13de27b92bf01fd13de07d802101fe491c0038d6b1c3d139e10c8ec2893f4df474686f91d7a38e21dacd5f16310d6e19d91ac868b015c3fc42db8eb62e02167c1c50451020690a877b0c9e117c04042cb84120902164c2c92636091422d82cb0a6d0b263c082c88597050472482cb00e61bec64542cb893e2fe2164c52517321c7c3f282790e0d0b1632989cc84bf0e2c9d190c103ca085ca0b909b04bd0abe0aa9000844b1e3429b931a836b0b6c38987a082bf0c040af4163843e481a0afc0eb1d2105160a28b4313d22ca20a2ce711fe229da010c0fb000e008402a81450d9a057a0a2c007004201661118c40804303ec15780211692016422787f90f06533202cc2af00422d2407d805908b24e1a02cc7f90ef22062010c7ff055e008407d835b160201e403e805926c611743c18cfb220a395416484a70b4d01661ad82af160201643c18e2f028a192439592a6828b0d6c1578b0101f6169c07d87fd055e2c7c1ad8b0100422b6c5628059028a2d4c052800715de133c2d481b51aea1074285816314ee010c5ee4163966a2ab47ba820911522f8c34641458f0638bc16684e314510166157802101f60d6c580807d1c6235ea010c2af01f60d6c580800715de2c7c03c807d08b21fe467d802106120d740778bdc8043001c1578aef01f60514549835b0ffe2b6c3508b0100fa08943fe92a902c62274790802124be38c4496402188fe2ab40038aef16862cd43508b3d0ea201f41128a3313de01e45958b530e1e38c42d380d900ea133c0948db31aa2326c2d483db123e035c46580590041058e07d847f055e2ab41ad84590ff20b141658b350d422cf4580807d044a1ff45a18be309ee4bb453b925f125a139c203874102c50abe07d800709fa1e0c9b182cf100a2d3c717834528f20abc1e385bd16322a8c56883b5162d0f1e5748acb153a2b9c1dac6ad26850abe00383c724ea13f416782af01f62d3c3e6894117461e0c7178423100a4d8c5578add06da255a1a2c64f02be1ebc95342cf81f613f43c182af1a250b2603e8a6f076a01d2157c3c701f61ff427e87830ffe4d8c27f80a5059e2d4c07f8e2f084614ac925857901f60f1c3fe84fd0ffe1e0c9b184ff014a0b3c5a980ff1c5e108c29582af068a17042de85a901d2293a157c0fb0f0638bc16482c30846029416793630ffe01e403e80070cae4f14897870d029e1ef47468b570f82250c4a08c69174616541578d5f1492010c8cb42af96ae1f044a18c6912f625045d189491b32319c15786231396283c54d8ad315020d049bf8dc3206e23b425a8bbd01ba3482311c7c1128631a44a6882f12822e8c633945112ae270c53e8aa507ba2f122cac957154d15e607d83c70ffa13f43ff878326c613fc05282cf16a603fc71784232826) (ReplayFast.packedGroup 6 0x3e42d384f3019a01742ff859717b24264a02912300f20bec8cb85ff0fd61ef432b8e0c819b131407c85a72212124450484bb10121fec03180cd17b203cc051800d0d2e1fa45e88462819b28243fd9095019a165c3f487e5277e18dc96d469781ae1fec40480a3204e3b7434d40f981ae1fec404860b032e448c07c86350b2e01f43f484690e0a1a6c333896512d2229c41786971b5229f45218a9b1f262a6234dcb4715be2c8c54b8ab115923cc47758c5d0a891a5e5448ad1154610c434c466b8f9e1f445864637861e2e3a318d3c700c5189e7e685f51f05188e2dc8b048bd742ac6008b93013603cc7e686351dae15dc12591a08b6b1c6466d410583ea018a05bc4bb0f7a465454b8f2f15622b242648b2f095e162c2da86a90dca1b3453d8b3903b60d8c1048f551162041440d8913003a2294617883506860c6c18f8859012a0f8c05b45b589761ef48ca8a971e5e2b243e28809100e2c8c1af8adf1e622d1c1ee8545118a226c18e80a91f9a3b922a2cadf07ba3e4449d81d914b914e618889948a0b141c28585670b12151c5ac44ed90122d32082c90912262e8c4418c2f068608fc082831e89272dfc58344878bd62c4c59085e515e111ae817832b898a1672143c64718ee2dcc22588e880db010c1d48629090e0994629806c848f018c61f8e1683fb010c1d4862905ea488c79c806d035207f4154829b054e314c12341fd8086039417a83a924463ce410c828700c607f419588f109ba12f428287b10a6d0cae1d480b90a710a1e02f80610b0e07f426387450d361412073c0bb175d03960728a1900860ea409180bb0192039c143832b035211ac27685ad09b638e2195c28701ca466c195862700861b4427085090b06018c0f782ef1e710cae03e80e5143206a41d480430a8a1b946438f2b092645d4195454581ca010c1d4812301922d3a143c0e701ca010c1d4812301920a1c76b86e51716188a143c0e5143206a402183a9024602ec27d846b285a039450c81a9050d11ae0f291e5001d0a1e2d584fa81cf039450c81a900860ea409180bb0192189c2078545175e0a1c2bc80e700c607bc1778f39117e1b44372846b005a1ffc31a457989b6136427dc631000e18da143c28701ca010c1d48123017603243138545175e136c4048b4e850f010c1d480e5024602ec06486270a8a2ebc20785ad01ce018c0f782ef1c7a3ce2073c4b90a0e140c371858328ae151c3f540e58af253f40748627050e151401c84db0b4e039407386e5005a15e4a7e8627050e03a42a2803909b61ffc07680ef008618d4235c07d0ad208c428192af0972018a143c28709f615e407680e901ca039c372802d0c4e051c07783a9008619ac23582e9059a097495781e500c600e425c851d09b616d4256446b9b7e11ac26f83f906060f5c13c828100c600e425c883c8cd7113c6df859589be165227dc28701ce1b942bc86dd29fa03b407486e30752010c3a184fb00721a5c0f284f123ca36fc2ca862289f7189c2bc80ef01ca039c372802d0086005c26d85b509f6140c25c840b00c607bc95790890461189e1d480c50c0b06ac72144fb89f612b429e85650a5916d62bc84db01da039407386e5005a010c2528e310a0615a46df844f0c690a1e07386e501ca15e436e94fd01da03a401686e30d520ea402186050d2e005c26d85030af616d402f80610b0614f40a38dbf095a0ba432a8e31172e4ad4143860b0cd6390c24a83db065e097410086a10c4e256c69286c10de616f45dc8b1c8de72d0c59a8bb716791b063e48aea8d434b3c5a4466b8f761aa40ce810f24260ccc0e8824907b60b4c3a7866b18ce30f43308627165919ae47e89350f3e4cd43228b1c8b6b0ea43358e43035616d2335c3a9018a043c3354697a15200e40f291e51b7e137c281858308160cc2302c57901da03bc07480e50752010c302810f03561a5c6df85b5097200e40f291e48d2f01f434b8017097208c495780628d2f42a48a646239c764ccc2de92f08c0b15e407384f10dca03b437183a90086390c062866b097250140f291e51b7e203c2cac62b0b4d15e62ca83010af203242cc92490a9643822cac5791a1603240d4859921c204042a58307249100b6003802c8af338f4073454583ca0c14207925689db2d3c4018e3b25e216c42ca40e781ce06a40768d0b18ae2d3a073c0e50752010c2a28e430c0a13b46df84df09b215e400980e70462124c13244ed8c0a03941d4804305d23ce413281e5043613b407484db0b4a38e22a2c0e50752010c06480bb018a043c31194050a8a141c26c84db1b7e0404068c2e901a1188e00b81e5218e32bc007857909be346a2a2d4050972102c03182ef0c4503961d480430da23cdc31480e51b7e138430285090a0e032405d94050ad612f46b28c7718de0402072c6d10752010c79b80e5032a06a40398e4309ba031428485070a8a19ae205907500c518a610e82e904c9189e2f593de8c47188c132849506a608c2311c07d00f20ba4132806f092918161d480431c86142428381ab0a8a16d6205920b00c513b6118807d00f213b22cac28d160915e601c810103ca085c13144ed89da0054080453981ca06a472345378c8e1b0c33d452b86d208245fd8d288a43145c44c80548a2f0ebc9bc44ff8dca0e94a1b44f78b72297227ac3030666432c06582a900c5)))) (q (q (q (ReplayFast.packedGroup 6 0x10140b280cf09ef13dc59140fd80ea005400987fb101203f445f8bcb21e652446918f1082cb01d40098303080a313404e90412095033e712801500260c0c0618d450666412c1c7806105520a6c47186f3027a11a403e85290e0e4e443e7872880eb201c3fd880900ee0c0c20280751e9205942a4859d0666033c9448e0d07ae2f446b086f5183611a46f081950b5238922cec54902ca088c03a8f49100e1fec4048303080a0e941c7859d279e017c02e88590f7919be3e88757161d167618184050552156c0fc90d507ae1bcc4aa80170386064402f8e0d08d21c2c03e85288a93152403a8f490e821cac202830302ca01dc9448bf11ba1152618180751e92009c33787bc82cb01d47a48165187e032c01386790b3905960b280751e92201c18184050f221524031874701960a04825454980ee15342a49495129e01147a189568f23059403a8f49080a0c0c1eb84f58b26165c2a6878882cb01d47a4870d100e1fec404807706061014030805d0e660a7c3a0891909ea43541eb8955121601141c787c302822824a4a84690f7a01f478e895113223b142d484cf0c16254c5588b4714f6457c59c4075900e1fec4048077060610143f288bf196e059470285ff123217f414d8275008a0cc44288073071e01d43de807b095241ca0b2c165037e0a6c03989690f22192c3de496980e6033c03183332096152c3e193a6917f17d407e479180ba05bc8254077860610141d38333018a42dc11180bb12aa0cc40df829b10121fec45f807500f20a145ce80730caa018c03d88070a3a1c043c888991f7a156a03ac303028e2f442348d6080e701dc03a807300192556181840512a922fe3fd8809080a0e9c85b88bf24ca403c1d38405216e088c40488bf0fa22b8c4a2c5b115e922fe64f88bf01de37ea485c7fb1012101456f890b074e42dc11187d1159d242e404894512162b3a4abc303080a0cc419989d10ab6032c4aad16d21a9253e1818405074a45d49e3833309ea030c06587312042051c03c8191050a43524a2c80915a2291c7d585f51e9220243fd8adf0b2e032c5ce930c921720243fd87d115bd241627186cd17261bc676b8990844b1aeca4d403d8e5619247cd403785320982007cb9d0fd5003601b8225120a003440091c8801b1f1c01b8225120a0044007800d1ec100de3ca8905001e0044006803d006e242c48289450de2200c4049234928b2514851800f0022003401e8dbf0b5640342dc91b0928b11b4008800f001a00dc6df8fba927f229c462847a92171f0c4c84905a636003c008800d007a36fc2d58bfe911b017413c912e8da7164c2e884ac8d8f334c6bc8fe108f9199e96c86d30cce2054363890a8da71b4c81888148da7223440a927d0da62f02446c88d166e22641d7890510292236446893b875e24b664c87c4911b2b745908b4d14b6337c0d1928d125a080488d927d07ee2cb43428aaf152a2b741b08431127622341ed8915228e11e446288271136229c18e86990152035c2cc922b0b56249427980630546098249dce090c4a0952446c88d09be0fdc697827f1a222332496cadd155e2a545908cdf251a296c5a684311b12229c46289210fa21f3c1ed8b13167e0fdc44684db129e3444a65827f1c1211a2446c5a70b5618943108a091b7e318c5e846678cce0ec47e0888c8ccf2cdc5578a7904122c8456e8a5b03460dac333471f8b32152c2cb4667969a10c493e90b90cce0cfc18188a7192a3a04462894f08f20f6c38f490b9642337c2718f0d24f924166b889051002165c47d928c920b24143de809f215524163288653280a30046b848fba23649f48a7864f0ed206ca478c963128a0972472c301203d23862d28197202522fe1d383011a9a3bdc0c581689163371c35148598f76432467b878907ae2f4437a8e5e90a3152c19b93690b22180a424c4c30b363f14340483d8f562412414c805161d204650d800714751ec63e58ab1000e2a823bbc7c710021f343e48ac90e862d0238fc3030026030c38f85990b2e412c2a5874580ba181a3a1c64f1b151ca62dc8a548e3f34ac6a2471d8d822c8c56f8ab1169a2c1452e8ac91cd2339a389caf50b722932382caf30fa22b8a37dc5bf15e11bce1eb83d103224232360cf3110224b2a34dce9d16991a5e5508431159d199e85c83f724f917ae10d8cbc8a8b409c6a583d2878743242628b6a81f32b7c54b8d6f169902de3fd86e50f8a1d2c1cc85eb016e132437285931c0a1f941e140b78dca1f141cc835f184a1d2c40487fb100e02dc2c98599292a479c2fe8e0501523de400980150136027c9e485a90f7a133c884860b0cb251543338adf1646297454b8ab11592068c066c3dd1e4e333a05bc6e50e9630943e283990ff60d7c40384bb098a03342d585a9099e137c07c86351c12064c05b853925b502de2d584df0ff616a426780f90c6a064c70484c50976202405b8539a0b614e41e940b78b52182c2d584cf0cce16a40c98b4715be2c8c54b8ac91e6202dc1ee854526de364c46240f98c16131440487fb1f9a189c31280a91ef23c4407c8667168e2b7c5918a9715923cc41ee8f270a89199e33389651a4a118e3e982fb95862af44b58abe81f3386482d94ab17a211a2066c6e50f8a0e64612874b019a3f342fa8f8b01e7065c89140cd8dca1d2c61287c5073212ec1af8809100e) (ReplayFast.packedGroup 6 0x328e05b8ca2998b03248264cbf83c6099a65ec9470aca010c9804ca38f8a2a6e1d588148a6314c45218a7d06ee2a6a64ccc9918dd03c618280f08a43001c2904b3b8ca2194c0394b2789d239d245fc16d054e0cbc20c41019946001c93e92db117e202465e80750446201c2c98fcd095e4884054813b028605047bc81af197e2c9c05b8d09190e0402593ccb9198a2cec5938a7303b61ae433183751e11331665c87cf14f62d1c59783750e1e076c35c8f090cbd32fe2658c3f22cd32f656b87cf15bd32e654787cf152d328e33587fb167f3a8c6518b3e8cd719ac5a087d5162908be166822e996f201c58e4cb38862461a657c7d3148932ae5268ca78b7e2b8a651c7d516252e0e3c0878300192c6e37d8b20919b2c5c58d870f16391c1600b8015190a136c1cc85a70b56065c46641a5834a1c12298c53126ae2a02382cca3016e329c02a8edc834b02dc65180550db61d2c3fd81a50e0a02dc02a8b8316ad329e3fd8b8a9947191c2718c991ddd03c6180830723b622c2053c0a700e500e60788038993f45f456087d91619326e266850099331b342718b930aee238264bc6cd09c620543f887c50b5a47648cf80ed076128fe1818405004e0f5c04e816112a91cde36a873693e3297c1bf8a3f1dc23b7c1af8c971d9e03bc77b878b18960c2c5f089f0992f11342208a7b0fa6298a645c72b0c9200a41268c08916322c434e4b61860a2d8263ed2a5111a15c484e4c77808a3132638c0c51eb1313637885a698834f6c7d9909c987719340fb4c29860a0c1c0394c13818a304a60cc2dd0a55304e1c68332981321443f540bf817e01ca116c7410459300e9448332820b04141984b6186060c1c88a84a300e52d7e60186490446416c2948f6f0ae22d7c5b04c038c921c249ed89ab20b62d7c7b74bff9de22f440e58311862201ca5fdc19700192fe61cb91de8ce319c42cd4bf18c9219ec33e93db13562fbe84e85710e051dbe32483f7192a3bec18884c300e51db63b6876f00192fb61ba81db18512f8626d8b7897bb1aac3ac94b30f3d026e03d809a97b3207c2588bbe97a70c0c1eb4bc597ca34a25dcc7030ae21c22246c77d091911961818bb9177611925dcc30304fe2f441e8845305a228245dc8337178a0cca5e5c7030e16150c2944bc580fa0c0c1fb87bd0b5607e451a865519e601842948eda97730c0c5e8827f07a2114c5048459013a3a042d483f725d51196181846506620ccc2ad83d107ae06445e2800c88cb2ee4181838f17a6156c14083370f7a19540399405013a0f4c5e5846500192f2e03d8bcb08d12f4e1e883d716fa0644504800d179718ac2d44bc5813a05840a386210a1a44925dcc303198a0fe42ad83d114020f5c2208443001a28246384bb5a1920cb438f4baf88a641525cdc2dd0d7208ea5ccc3ad0f892e462648ddc897f12fca68932a97171b943e28b8b15e602dc1d7862394ba188c5914b8f90122b7a5c5c58b1703145c6424b5f8446124c5c0822303b22d7c1118601170207645c1c7fb0fa24dd25c0c22315c618043fd87d115e52df61eb83d1032211a25b7c3af11312db62a0910896bf2c1c5abc5bf14992cc622d845900192ca6060807295c333c45e5807295a72ce456f8ab114f637cc5644acb850253ea01bc1e3006e4f8a552c4bb0a0123862d588e10b4d29be8fb8a4b9c3e4e82524c6470d86285251ac2a903f1285662790128deb193c3bd86f514512766327854322122762502c8810661280622283d093d3111400649e5a3b61a9c959806e81cf1eec328865301ce32c2318c54d13c90e761ce8ecb081618c24f2c54f0b252766377869c93ab193c3b48f3b1eb925ee3b4805f0e4e1ee429e897a826b04d42ef496392c609824e8c21f0d9626523b9c7750ee600324d1c5bb1605265e58185bb14b526563278ff4930b1f4c3ec8b05000e2bd24bdc64f1d6d25ae58187cb15e925a658486b914d5255e315862d09c601c4006495395ce1adc576494f921e390248cc38d1ded242e00a91e690b31b5488647918e6a325a394c1bd0451002e8a790e080070754001800b0636056477446f5942a1c2a379c3a300861b740f98dad218e536c65a8307097a340a2cec0431dfa03bc68c818d1a9d1526316862b0019059601880330686270a07ec6dd18fd033e22f800c81432b3c7ed8a6a80ef523c5764075880a0c0c40487fb100e01d400980cf0d0a16740b2807701860284199904b071e42fc3e180610b32328c09e8951013701f423440778b3a059403a87fb101201dc18184050a924a2404d8bd11c4a03f42348de10b5103f6202807700ea03f4067859d0a92026c00992890de60c0c342838f180614341988249184919be33787ee8b3b01dc202830321f601142ce80fd00ea004c3de8c950de604dc04e8c3f0666009c7a487c30ce2180c2a3850a8de70c0c20283d71ba2017437940cf80ee0c0c3de80cf0b3a191c6db40cf819e0c0c03a87bd01fa004c03b84050142152494480bf07ae1bcc6e8864f1b6d1bce030829f0c063d222a4c0fd00ea004c18184052096018402e86031f5102860b2807501fa1fec4048303080a030c6a280b71c12514c2ad846907ae01f4050866c819f01d43fd80cf160a2bec6bf864f2215033e06785490b3b01d420280c31a8a07d470285968a9301dc71240cf8ff603f403a880900ee)) (q (ReplayFast.packedGroup 6 0x49a238ac1010e2933d60a180a6995f201472b435399ea03d41a986510d4d28562c2850881d316ac2d380ed01d22852225c4af1d591126224844b00192ace8e183ce85e70bcc0314a5794ae063c0094a57a852063c00a4a4583d20cda4f2c7391af9199641d85b503ba1992396c6d10059127e069849e8c4f1b3406a84e31f62011452b40d381a61cb452240d38c4e1a5406946278c4e511a396cabb0c4e16fc55a46279a9a189c3968a45016e357c55b46278e5a279468f80d30c4e0ec46d146278e5a27940698ab3157235340808caf0a4e189a657c64f195d2ace6a687fb1a291cb60698faf1a9a034c7db8ab30ff62b2466f8a9901a62dbc531880715860b744f28a7f1d6a1cb45bd49e581a635cc6a790bf01a6279456188070eee2b1a4f2ca451576034c3ca89e49a9f368c0694d2f8a82181a5f9ce8d00e527964828d4e8e5b0f6c4f28edc88331b3464c40d388321cb45f980d319ae132436c8045191a142c283856705f630ee26494570b1231fc341806118751cb606982fb0e5a381c26486d9217e1412396cabf17e6298c17d8ac30d662a640698a7f1a5e2b243ab88b31566359402284c90db21cb4404850b1582434c563857b0e22389a6b2cd8701a522ce3ab86b311652fce5f98ab7016e35325f9cbf3075e29146afc5b915752fce71980d2930323949ae90c71267192c03940d39a5e034a496c3991259034e06982fb900e3532069cac908322afc55e8ac31d0a1aac3ab8ac71a2a2ae408085f501a624cc55b80b70b2634849e584af1d6a149c3318aa71212133c5d682fa92672afc3ab80d3083204047c78abb10122acc2fa858b157a260450589c7190e52547e68a631a4212ec59482dd14fe3ad405e800f057629141ed88c51365034e20c8abb10122afc49980d3016e2fca6a7c5b9156d34563e88ac8883301546978cc681a70ebc00380551a9e357c49693ff075e04044f294951f9a2e7445f841901a60a8c68a4d5f800e20248814d4f9bae0152459c3751165331e76e8ac8993f331c64f4d4d958e3d940038c7a849b19241268e351edd35163e98abb1dba42e43e987ed1a8a4b6a6a5c5f5294135162fa87bf0b864f2c7e68a450a3e031c5ce94a09a73087c0a3835c9a6330a419b4d2f8ff62b1c00387cb157134ae62b8d23808a2412690c50d0201347e40488032205347638d81dd17190a1e1438d0c998f001c96d4cb3872e1672609c6610cbe07545ec41558d720b746698155055e211c2da8dd4975f19443299404972b065c8de420b9a6e082a193c795064d118600384609723001ca884b7b86c232ca41ec00710792b4618a8d768aab001c2aa4aa781864d9a066c361019923ee6148fb48deb1dec37a48e791f63d92185c30b11cd28b6355903692330c0460942db8d560b6a3c5c309175d0f3e1808918861b1dec68f4147972a030e185814680e7030c0394137826e01ca09ec13d00e503d607a8072817302e403940bd817a01ca05dc0bb00e5050e0a18072813f027c03940a3814601ca04ec09d00e5051e18680728127024c0394015802a051a0a6c0150299004e009814680df0c04516862d0c5601bc1ab878b079e36d2538c381208528b65168a71060246ac1ab4a7188be01ba516c74b145a16a407a8e1d00e51d2e180891901de023c22e91fd0b511a865bb87c10d6a29d2059c0b3172240d2059c72b01661a82110c07d00f213ec110453180862dea183ce2915e102ce4e0834b0db61cac3a592d911a21cac39789c1090e0d2c36d874b060e1c8c3868a7110062a9c29880b30b7e1f2c5264aa78e5e27047144a719d0620524e0c34b0db62f02245c7d315710d2e3968307069627047038d8709061b6439586491c0e122c1bd8a7112722a6e6638c9494e32a6c55d4a4f9c162d324e0c7230e5620541a5c3070e5e1cac391834b1a3a200c7558c7b137126c65538a7115aa270455f40b39512293c56880b31361347636c86490f7a0c1c324830f198f331c1884d1b9db2169a68cc27f05a50d2e396834b27611ed65908add0346296a1a5c3070c921ef47c7830d00e61ed433984a10f8a0d2c2d54d1191ee2c82396c6d917810c1ea618bdb192a0c14183807306060c04688872d0e4601144018d190db212f42854d198b1215a498591a89a2735fc74080729a231cac397911a9a170e847de4d0984021a9a060c0730182165a657cf0b1f1e01ca54dd29529124b7c2df8cae91332a6c44c461f800e3d92048c61f0121295e3be89908e5f001c3958f6514ae1cbc1114a57800e1cac391880e8e5f40d409d872f229e177c29386f706220f5c91d8c4486230c3c1884959873e2562048c00d0efa02424dac5c314ad25560b78e050bea030c14d89548deb193c4da86f49a07473c90843598f760d640e490d099e70f6c0074cf1968a1f2c88b8007161d33be064929e99cf0d8c3578f0099c308241b186af1fd10f0e18183c32065324e1ba81d719260b6265bcce115da16c465b4ce18ff62d1c3e88b0f292a2794262905b27e5337e32184c90fca3bb461f4c979f6e205259dc4171cd5279608085f51f9a031c00746958d9a300464c80e981d2469228acb3b0d2a1452474c6cd18de1fec64b40d587363bf45bc84eb13ca066447487bb01a927963c58cde91d32de42758efd03320354474830b061a279266fd1db0b4a383a66dc1990795) (ReplayFast.packedGroup 6 0xd2424281010c4f1924676872b09db26ac33d8bef0e1112166c3834980ea373400540c18c9233b439593db0cf6427426384bd00fa28446e8400b9646002c060810105f62bcc1a48bdb26e90d2653d80c1168e002c36c8101090a202456f82dd0c920d2433e81d10cf612f426382fb152e2d7c3bb80d317e20f748c380550d823ebc9bc448580161b6406081010c920d2433e867b097a131c17d8b4d090a26ac3e680d304463742242c00b0182040432486d9069219ec25e84c70cfa30a40fa848519ae35cc8c091931941121600580c102020bec9bc43498016030408082fb15e62c8c1a5872b192e4dd217dc6490db20eb43958c7e8183201c5a682fb001729ec597800b152e0d2459c8627090a2b7c06088070dbe2d342768fb9008a040498786df1f722a5c56f8807169a0fac1ba81db116212bc6ef8f5491630c242cc850b1ef216142a2878b08aa0032276c3eb165e2ce453d86af03b62ac450694f9113a12bc4158be319c23a5401f84cf0a0d03062428adf0c4e2cbc1a48b3914f61abc0058a9703b62d1c0808c2305ba03044898f55095e13b406983231be62ac2191c5931c0a101c19144ed80160dea191c30904f23a0460d83d70cae02742cc40c194f62cbc0058a9706922ce4313848515be04046118b4705ba0dd435781db1646220c617882f1736090c4e48209007e034c55883091d02030470287e904f2398460d83d70846115432b942922f2330c52e40c181820f6c82d8323098a3f4a060c3091d02003c7c780c0890b13b40058627101a04045a383490f962c543e680d3090a1c76a7485f31889189e1a4805516462bcc59c8a7b00162a5c3138b4d100e2d1c08087771dca4c3c9ba880915be22c41cd871c916329ec16e8b2f0d5e2a5c0ed8ab128ce082411d887d107316345f6477786ea2e3a38ec46724c9189e3ee8dce8693040436683491e1a1374327800b1b590d26366800b0202193c3bb86271b461ef41a4837b01a60fdc18884dd11610d268fc83492161189e080864f168e002c54b8a7b0e3a2b7c1ba86cd165e076c93284e30c4e31bc35188b10efa4de41008cfb173603b443e85ad18d2336c0c989c91c92034a3bbc8150e3b1b3438e84e3101a202464b8c768e3b1b345cc862285b31374188400b80160b646b98d2b100e1ddc5a642d9801635cc31140f18602421c614400b965e2c8c53d8a3b135a27dc59c86af01e22b7c005830106062ac456986c104120da445488a71b3220ac5f188c505b21a34694855f10722c1446e8a5d124a1c7246ec369074e369c7e08cb705b6055241cc4cf06022ac41b48c29092e167c39d85ab09ae065c46e8c631072040c1d3801d1f82341c5a3400b81e22b7c59c8b2314f6348455883690016297447d8ad3134e1b044538b4d118a24964039179168d23ee49280f111f6002c03a8da702022ed4232492581e2002c9bc48fb81e2188c005c00b11f601d477280d291f70e9c6d3400b874e015400580c9193a40ca078cdfd01e112fe2a3850281e329ec5978dfb101220345a6810107421f1459c86af223603c474684bf122e319c4928b911d0d12fe746868d0d12133c3a785ab097e23ea6fecb3914f608246fe4dfb8c4620246fd8b4c9bfb34845584dfb9d0e46cc6e74df7907a4a948a74dcf9b9e3a1a15ac0c9056937ce104836303b6339c79a46938c9e4e6205fc0bf0d2503c602a80f1020137ae67389169bc706440094dd98606195c5da8073066d344e1818d130502186c5654c2394f62b7c1ba8b47165e2d3438b8c229ba31c0c38485710a5118ee1e8845508a6003217dc801100e040431d84c90f9a0bec6e7c223223537363e980d2875b0eb41d5ce07102a0e841d58dcb808a30ea1d6c6d90759371e36c84c90f8a046c2cc4dbf87b63bd26ded25f045136de03e807909f611fa6d7c7fb162536b69878da986221ef26c9c0bb014d19fe33f81bd1df5363e039833287971a7427585a90ff206541e543ad8f8a0eb440a4d8d8ca2194c0394cc382ce02f408f4c4586123a046224347868e2cda231c94917c6118c74a4c4598363e3c57081430f16177c81f800d21fe3702233c30901de3bdc8688359050251948cd91c70ade1c2a078c64f0f7a119c0784bd78ed21c0a4eac7bf0d5a275459c484990922f442ed85df0ade0032424c14117ad1e7e3688cc2856b0ad40fa8c450b320ccc2618c28856b0cd44248338851f1e7c3d3828f056a2ef261dc4c90db2142c283856718753026188905690931eec4248c288e7f381420a873e92671934499473f8bfe381461f81f50e7e0cdc3dd8c2909861a0239fce0503ea17fc61f85910e7d19c618186711c0a17d43f281f518120cdc39fc681050624ca338c3031e9230fc39f80cb19ee19c43de405180c21cfc0284d89980203b452485a692db25b41884d839b06338c5494d8786f6088c0694d838762368c52f8a7d151a0ec45408e0715161f1436f8a9128ba2a5c00387fb150e1f2c54a4d81a32e086401b4d7f9d0202ea3b2c75b0ec935ee5858b0f294e2b3a5e2cadd155e2cdc53c8bc51be535de168938c9acb193c60d469b8fba1a6c38a4d5f85d601e402190f7042a352486d4caf8a921244904469b8fba32bc34d8007167d33161d18cc4995f1fb43df8caf0fba204a552c4db1549353e1c690329a3f02f40914d1589b612ec7fd4caf995e))) (q (q (ReplayFast.packedGroup 6 0x16ee11980f30856288c2dd864f0e5633b431389ab000e1c0c3b488168b771cac676864f100e1fec2dd862713562ecc47d83488b77193c395867b19da01d4a248c40885703cc4688a33194a23445198809141e1d4c51786b9010e02144b880751416287c308847b1bda10ac1ed85bb10211846079864f010e020c46288c710fe366441e45bb80ea282c04380850112184438687a7126e24f443f882f1e5a11ec0e884250b75184603a8a0b010a02243f585e30ff6002c308842b0c8a3f5ca28497181e623445198809141e1d4c51786b90cb6193c11980870112280c09f887d105621fc63488c7126e27246f687a71fce282c1ed870d0e9e22343f5869d0e022e7c5b648d18c9e23441b8837d140e36d4501493b8a821c22468c753145e1ae4079864f010e020c3e089491b3220ac41ecfe712e209023a9c80714661aec4058a0f070603cc04380830f8225244158241040226522fbc3751012283a079c0f30bee1ce650f8383070e0df450789fb140616f42db8a130dc353f450b40f381e617de3668a328b7733ac50340f38d861aa41198087010617dc4a4882b027e090479680f30402074450386e1142e16ec2aa929f13f51b8632784e30d4e16ac07b91bc8bef0124025806500ce01a402386c31ff21d22079c6c30d5208cc0438083027e090410080f30bee2eea311cb7118b237b22fbcc290bee285c2d98d67142517de32784e90d4e169c5ca85aa81e70cec35486c3046604fc2aa8a1722b6032460080f3172515562d985bb142603244fd451780163d7220dc9d50d6e2d1a1fec0730b2d0f163278f0e86d7453c1a842ff8eda203a07cc0f915e6002c97240f98fba446c9348e87001603e44078e650bee04ec1fe873881f30bfc32a865702860dac07c911f229e45ac2aa436b8caa195c0a187bb0dfe147c8b583d685ff0bfc5da836b0a3e14948b58bc900190dae5188df685ff0c4418785271bed06c6324872f142231fa07cca311079002e0058b8b223603e41b582ff001606c42c985970976131431193ff078a018c1778814878b1b941d793ff008602f465f806286d70bfc07c800b0dca328a17fcb81001503e607c800b0dc2145c3e240f9900e49f4403911b0016203456f8b230362165c05480f915924f2c28f852706d629740d182ff078a2a5a17fc00b05fe033455843c5874a0f121b5c80d100e375c9ff80bd0836399403182f129a503e6005880d100e03e449d8a5c81f306c462285971562002c4068adf06d6040c05481b1100e2d34591903107ee2a5c7bc8ae107d6177c07c852718d236a44618d6d1b811ce62ef86839092149c18845ed8b862c1a290d4290b5d13de3278bd68573396446242598602023c15c8ef68363001c00581b104b217d412ac395102906c6003800b0a42001c59185f7100e2d3412a8ab10016203456f83c506be0ebc1d28a5d152e068c27f84f7160a3d94003914f062217b42118e0908d21dfc06b8101036216a22f6d14f0dd64b2481344f7800e002c1e283af09ed13fe25d8d530b310f16003926100150eae740807284b3001c290800a84ab001c643800a80ab001c02a825511a2002a12ac259000e2d2c5a68055101e3a1c9348e110ea6472422a825513c20d4212cc055000e09641d586471b721b1460d930e84b331dc5cf82830bf6001c3418c2303ea07c414d82a70f76192c98780a582860f5a02ac0071562029459c83ab04b22d342fa8b9f0bf631dc1418683184601540fa81f10f76192c5a58a7b26fe4c3c2118143204d0eae003802d192e002a12cc2590c92040400382590c9a192c5a58b230b7a170c5798a5d0992283212cc259014a0eac27f80550202453c39781f1078913fe0038db08757001c3ee800b101d096600380a504b22bcc02a92e484b327948a740a5800e191c12c80a516962c8c40b86bf184616f44738af2814b001c00586470db60eac290914f0bee02921d5c0070016191c36d85ed1029096632380070756096439c84ff0015096663b82588e73001c5a58b230c8e203c35f9307229e3f3a1d5c007075620345a58bef14ba449c1d586bf0c8e453c2fb8b7503e21ce21d5c00717de32742fa83ab101d3276003937917df001c64e800b16962fbc591950b101d2fbe64e8739800e002c5f78b4b0c8e2c8c9878fcf229e17dc693873907f62dd42618e4d0536050c650c31107ad327632380070d8a32742fa914f0bee2dbc0f88b75101d32760038fb725cd0a1e3628147050d325e36d802c8d0731dc61f868298ef001c2fa8b2315e631dc323805525c531de6b18c23800e17d45798b230bda002c9714bf1a6523c442ef4bef8d7e00b25e4c14117912fb6365802c9787140c28584e3005917c61f985f10fc512fe5b585930b323774022807300c6136c25f4bb588864fec28f94e6972337840cd4b8f9f0213ec2ec4b5f982a1e9a54dc6b717862dc2508c6c3005920863dd8820826b05c40b681350a4e029a113c227287a0d5a506c0bd0b3126b600b86571ba1269e2fa87ea924b0a9c0b6806291f7001c3de81c1013e3f3440a48dd8286177c82888488743446c1118f64817f04041a488dd0c921b641d090c71a160d2c33e867b03ea131c25e8b61081602fc03148dd8c921b641bd80d324be2a6a3bbc34b090b1924242434986922052360cc5d1be113b6279811e890b13b433e43498db2) (ReplayFast.packedGroup 6 0x1ffc507423d859628cc3ee806500ce01240348047009603cc4cd86b5010e020c1c182fb0aaa0904226823c8aab0b2c51983830f2a0194033804900d2011c02580f3133608cc41589490d41113650182cb14660e0c50f87dd00ca019c0248069008e012c079899b0d6a021c041808904823cb410181d1089a078443a89270aaa1d4c4638d990f4a30746ea4555943e0c04165842b1465113618082cb14660e0c31183db08570cc41c694ba85f70b2c519838300ca019c0248069008e012c079899b0d6a021c0428089229225244a686271b3220ac41781db0f4a37541128ded08f61d441ee8721087e22f449542cb847228dc46b8239146e201c11987ed0596288c05f82fb02010b2e0328067009201a4023804b01e6266c11c8a37100e28bc3ab86b31fce24dc43f82330cb60b2c50185f7027d0b2e03a8610847308e43e38a3a84731fb411c423d8412281a116c3eb1bd903ee0328067009201a4023804b01e6266c35980870112076c38b80fb18a108960328067009201a4023804b01e6266c043808306c60b2a079c0f311a208b450786a31406113411e87bb009201a40258067008e0194079899f0466021c0418089044a28bc35e893d263210ac4a4894d03a23664415882f0f4e1e941208ded0e1a1d3c10083dd0d021a9c50584a1181108963518a03009201a40258067008e0194079899f044a1afc2aa88fb0e231f2451b45558d46280c1168a0f089a07442aa8a3707d646146f645558d4608cc11e82250d7e1eec3fe8a1f06f616dc5058a17183625b2112c6a3140608f402480690096019c023806501e6267c1198224845b1a8c501823d009201a40258067008e0194079899f04662754519822d145e1554112c749044a28dc4b881c103f515561168a2f0d462754519823d0f7608cc35f871103823bec25e8311141620142aa422d8d46280c4ea8a33089a08f43dd804900d2012c033804700ca03cc4cf86bd127a1b0c11649d5900620243d1ca3b0eeb1f1c51b46a381e608f41818c9e8aab1f4c51d444d847a11346d28a32889b0df41b88a030602281a11ec04900d2012c033804700ca03cc4cf8087011215540e886a30e921e8c51986bb047a28bc3878b8d01f7319c07d423d847a28dc35187a3146615540e88049009601940338069008e1d2435d86270706202c507423d8092012c032806700d2011c35187490f4628cc35d855503a203cc4cf80870106357448988831e5a08f41af8371070608045038a0f06aa11343e78a3a8d4708cc2aa89d51422278451986c30c8e3ac435187730eea1ca437080f70b552786361864713c12846361864703a2284451989e1a3ee284c64c89e0942328bc36186470d7a021c04186a30d3a08043a7823d27ce3f9a4f0ca170b62287a4eac4e3142e287c8fb85b11425155602480690096019c023806501e6267c2aa8a030f4628cc4ea8a37044a278451149e5900a283a112c37d03b61aec1128c731e59278602480690096019c023806501e6267c3d18a330aaa280c1be89d5146e07fc51786bf0e2332d4264915a83ff021c04486bd0e2207fa4eac7a314661554501837d11f61aa44b88a2f009201a40258067008e0194079899f0d8624f247dc8fb145e25c61be804900d2012c033804700ca3e543a481db0d76189a47dc37d009201a40258067008e0194079899f0d7a23ec49ec06900ce0194025804700921d247f28c731fd523ee323822c91af1fec51d48d1820228ca2aac55514661e8e07981008ea70f6c2078ded141d15562aa83830cfb1ae450745558cfa155450b80a90d72283c3a980c922b51d4e3df808300d2019c032804b010a011c02489fb14de1d24600856101ae252c431810c8cfb1d4c35486bd0d7628bc51186470cfa1cdc39a8cf7146e1f34505475381e61d4c51b833705730f6c2078a0f057237b23a9c04900d2012c033804700ca1f244cf46e1942e16dc50f46b9943e19fe2de85c30b6e284c37089fa845b021c04486bd085627740e889490cfa366446b40f3845a03cc51b864f0f9a362c50542398f962042079c22d146e021c034806700ca012c0238089009208e451780f30e921c5c35c87a7045a28dc5018239145e0124025806500ce01a402380f30e921ae438b867e83ff2d7c4ee40f383fe08b451b80f30c9e19f439787cb143516ee043808306fa3fb211cc1ff04723c6c5114239940608b451b80f3132a080411c85bb141e0fac3d145bb81e626541008239105625243a985ba8f4720ac46383751bd91d4e1be8ff88473076c043808304720dd41be8a0f0b77203451941ff9406193c119806900ce01940258047009226ac2dd874903f607fc0de82a90ea62f5c5174753845a28dc079864f010e022438b86b90d3e1d3c3d1867f9fc624da2ddc1d1045a28dc5018087010a16ec50783eb06ea461423e45bb846626ac07987530b763e7451745bb940608cc4d5875303a208b451b80f30c9e16ec519867f0d3e1dec41ec7c700151d4e33c822d146e193c3a9800701f22ecc6d486108ea7193c38187090efa4272308c7d3141516ee1be842b8d7a18444ee422d81e610ac5118ced03a208b45078809101628cc51786bd0b76280c1be86278f8218466088f2c8b77287c2078f6f0e7e10ce2de8a12845b10ac511864f01e61cac33d846d0b7608b45b09056818333b406084332841)) (q (ReplayFast.packedGroup 6 0x1940338069008e267c17582010572281c11e8a0b1be2283c40587108113022450780870cfa28ba044c049009601940338069008e02143a4823d05d60804044899b244e1d3c15c8ce9010e28bc3e0894d105e25045d18a071be237b42268a0b07b6108c1e88c9106061c940d3ca03045a28da044c087145e08f43e0894d105e25045d187690112283c31181b71475022617582010572281c11e808914162ff4079c8051475022604189ff0d960bd44bd8f0d0ed2193c1758219043a06cc8b58063143e16dc50b8b27236a0c4409b8445034e41245c84087847a0124025806500ce01a402380850e921f044a6882f12822e8c4a48be31b32021c044843f0f4e1d3c386870f0e2e28ac51b80f3144e06dc51d8623141e08f415c8a0705d6080451d8bfd14160ffc3a7864f0bce1c0a0dbc2eb010627fc10e82010572281c11e81b708460cfa0dbc2eb0ff247f437040f38092012c032806700d2011c04287490f2a0bac1008c7914761ffc2fb408585d60ae411e806900ce0194025804700920214517843301e6266c35881b7145619245bb89491b323f9c3a78ce90e0506de0428a2f00ca019c0248069008e012c079899b0d620bac100808701121d440db8bb681e710cc3218a130b3a03ca219c67f144e10cc4fd859d8b3a1a862718d888cff1c340428a2f047a021c04486b116be2dda219c08313fe1b743868085145e08f4034806700ca012c0238089009217045098bc123ee267c4cd82b78d621d4415b4085943e10cc50f867d141e020c4ff86d70572281c2db8a17010a1094505925f010627fc2e189fb09923454506408585d6080415c8a07047a021c042847b118a229c19f467d900a202c3d146278ca62832311c2b9140e08f40438085086211ea2ddc73f0b36132c261902f1a610bae04189ff00d2019c032804b008e01241758a27143e16ec3a485b7142e301c8d086530ca21d3c21f8a2f0ee6412460045bb943e0bac513808313fe191c6038f768b3b285c2d991f7142510fe11e86b716e230547f342eb810627fc21f859d0dc6287c311843f141e287c2dd8a3b010627fc2ce86e30572281c11e8087010a2534417847b1bda108c21283db141616f450986270b8616dc4fd8a17008634546578d5f05d61de416983a312c5189e92f84c9221a16643dd864b013a0f4a311c23d010627fc2de87c11426170c2db86ad13f6285c51186119a2a4434264864d141916ee15c8a070f7e01a403380650096011c02484310b7a1f443e78a13143628ac0d885ba8b3b167451b85f7945e1ac450782b9140e08f40438089089a2ddc2118425129225345058d99105e1e943d38ded0e9e1d4438683db145632442f3c27922b638143f5459d8f7e1f7440c443f847a021c0428089087e282c2ce8a2f0d622ddc4a4894b1b32240c3d2874f0eae28ec40884470ff21ffc3058a37143e179c322455585ea155221fc43f0f9a28da21fc80b0ffe28bc21f8a3a8b771d24356844d8572281c11e844c8b3b287c04189ff05ea170c4fd8555875243da21fc23d010e022421f444da6863164a28443f8eae1ac460b8b76885704dc03143e1853e13d215cc2b9010627fc50f85c30b6e27ec6598a1685730f8406182b90856287c2db8be1142d10ae4fd85c1142612ec48543e1943e020c4ff85b7142e52ec17dc0ef228a16ac77e857308910b2e1c586dd13010ae6a5e86e1010627fc1c58a1f0cfe167211ec08313fe0d7c50f823d141e0e141b689fb140e16dc2ce8a16848307cc0f0423d943e0d7c04189ff0d72280c1bf836713f6281c2db85bd142e284c077830b16f2010c26d8d1e844b0bbc9f7420385de085c9f7413f9efa030a041c2cb14661ce404140fb8caa362a079c5c113f5020e07d80f301061dd2079c0fb00ca019c0248069008e012c079899b059628cc35a8233145e1d5c7f3893718b61a82041ca1f00ca019c0248069008e012c079899b059628cc35a8083105641aa041c2cb146604fc501806500ce01240348047009603cc4cd86b505720194033804900d2011c02580f31336021c04182cb14661ad41208209140e0c0479681d108550786180840f250904fe0328067009201a4023804b01e6266c1658a330d6a08cc0428089062a07844a4894b129a20ac481882f027e089439a8a071016283c50f8ded07b61fac2f186450b8616dc3058fbf13f507861658a3300ca019c0248069008e012c079899b0d6a1f0207dca3b01f628bc0f087fd146d07861658a3301f628bc51d806500ce01240348047009603cc4cd86b503c2080c3e041e181f628bc51d82cb14660784101c38313c907860f08a03129a20bc4a4882b14760194033804900d2011c02580f313360b2c51986b5010e020c042824104020824503830103fe283c23d842306aa0e34a5e41ff860230ca0f0c94d105e03ec5178a3b059628cc1be822d13c903ee51d806500ce01240348047009603cc4cd82cb14661ad40438089047a28dc0f08a0306fa03ec2dd87cd03fe2ddc51182010412282c51589490c92281c22b83091b321e943d3835d0e9e1c343818701233209fc2b78bfa83c30b2c51983150cfa0b2c519823d146e0194033804900d2011c02580f313361ad40438083010a02241c18b770c4e25244a68d99105620bc6ea82411bda11ec38b820304120f840f0843f115e21c211eca3b047a) (ReplayFast.packedGroup 6 0x3db2037c40f00de2a8a0b2cc3f293101be93b8f6c806701bc0198371278501be0198371154653f490b403381ca00cc53680351ed1012661487bb0d5203c46cb90d6806b30a40648d668067039490c932080631c7c205402f806a27bc11e89db049a00cc01789cb006a27bc02489e30b8626dca7e80311e0a3b7a019c03513de01244f1803312822e8c4ed823913a6170c4db8f0502c900ce4ed806f137600d401989ee80df0a5c01a89ef0d7601bc4ef4297806a1f044f7406f849a01248fb89e2806701bc018c03513de01244f185b7075d00be01a89ef05d6270c14b89db006600c42e189b71a8210c44fb804913c600bc16589eb13a61dc485a4297806a27bc185824d0092278c456894d0ac2277c2648296805f00d44f7830b05d6270c1b689dd18220c2c01a89ef05d6270c1b68033005e1af4683430b937600d44f7830b136e170c4ed43af81b6274a185c04913c6036c01a823d13dd0bae4ed803513de08e44e9804913c6170c78289b6847300d411c42cb806a3cfa126c9cf006a167206dc6d109c603a201ac0351396036c4e989db0092278c3668b99087d00d606d89d30092278c0198031006a09344e189db0b7226dc6b989bf06c20d0c4558855079627dc30a85a2849b01244f186cd01b6274c7dc89b70b72276a06dc04913c60404327841880df170c4db404980de09344df804913de0bac4e989db0b7a170c4e794fd136d01be12689bf009227bc019803513960b2c4f9806f13860db46fc89df01b61aa435886b513d626ec39a81f31e8e0eba06dc9cb009227bc03789c306da1132037c2cb13e6272c12689bf009227bc17589d3006600bc21989df00de036c4dd86b506161ff44f585e79a0e20ac4a489dc861727dc21989df049a26fc18087cf0bcd036e4ed82eb13a609344df843313be036c4db80491e81036e9ae838b0616036c05d406f939627bc1af8385070626dc4dd808f061648349ae806f0176205c325879088670b2c4f989cb049a26fc02489ef006600d46fc8385070626dc4dd920d075d0b2e1658433139d1136024844d13dd10ce024859c859701244f787dd139609344df82eb13a600cc01880350c2237e44ef85f712822e8c16589c319ca271c2198d8a859701244f78035006637e44ef85f712922f8c12689bf059626ec35a8d368c23272c4f7838506da26dc4e183cf25aa3bf22fbc24d137e01244f787c10d524434219c4c912661662126c04913de09344fb800713ae17dc35889eb0ffa10ca2fbc04913de17dc4e58379089917de12689f7000e275c3ff8432875f0ebc4e7459d93de0ebe2de89da849b01244f7824d13960ebc1bf836706fa26dc4e189bb05d6274c17dcb7905f6136c06143af849a272c02489ef006600d46fc83af13be27ac40589db13e616744a489410f9a2f8c5d189c718c2059418485e7992a279a2cec035006601244f78df913be0bac4e985c30f8216f44db86a90d6a273c30889ba849b09344ed43af809227bc01980350d621d5c7b38b76849b00d4019804913de0de46fc89df08da1fb440983af02ca22944548c6917c631843e885bd13ce275c4e785f504990ebe23687ed0092205c01a803313de0de46fc89df075e273c2ce86d70f9e279c64a8f9d0986030a2cec04913de26ec35a844d8f8225245f18d36875f01242de89ee809300cc01783af13be0f2c4fb844d009227ac3e386ab18f227cc48f8809110622b44e59229137a26ec64389c2809311341e583af13be201c40689db139627cc4fb8033005e00d4024868d123e220c4569229137a26ec49689c2809300c435486af13761f140ec8399136e270c0d18431009111364df83cb13ee1f1c4f980750b39107e30d8281083d0ebe1d789f70797001c3fd843313ad0ebe1e5844d137e0ebc4dd8033005e00d4403880913d6272c3ab86b306ea1a3c5fa8d06889b11344f987fb00ea27dc2cec7d3138d11361d789bb006600bc3e389f71002200c4f589cb0d662f6c4db83811a0e21ec5d68d36875f0bac4e983af13ee06941e543af85d6274c0d289f3000e1f2c4eb42eb85d6275c1d789f704721fec219c7cb13e507c67a381f11c090ebe17587d113ad0bae1758239847227ba175c00713ee0bac4798be3075e10cc4f5443f8b7226da219c80707971f1c4f943af806600d43ab869085d7001c4fb89db0c2a00c401a85a2857319343258a0c852f08b411ec9d3047316dc4ed422d8d86191c2718c6f0a0215ac47041b78602087c8db838b235e345c5d78332834f31ec3ec8b1281e7116c1e989391d0204f2044c6a90cf62d4a043c28104f204f4099851d00c5021603c807b0c762df2041cb0f100e2c42034c1a920062862025cb6f009501962dc8af480971b3c14b804b0ff6001c0328a4d0f96296a032c06500cf2c0c2dc8b2080cb1f2c38990108097193c3bd85490795011e02589fb008e28cc04181d913fd012e0258a170b72287a025c0471466020c4ff804b075e27ec11c8a37016e3f0c50f404b808e28cc0418c8513fd01261b0877e808f0124025806500ce01a402380850e92021c3568a27143e16dc50b84e30d5203a4a5d40878092012c032806700d2011c044899f0f9e08f43e089411746021c5178089045a25344178a3b01e6283c2268423034e1dc40db41a785d608f46f683db057233a41e883030ffa069a116c0490096))))) (q (q (q (ReplayFast.packedGroup 6 0x1992017c02f008e1d9221ec047005e304a0aac047005e055221bc0470b6910ce023802f17b1000e0238002883300bc3634411805e011c82242af805e0aba105c047041510360238bbc8577011c01782ba881700bc0238ba887df00bc1f743cb808e00bc20843c9808e00bc47643af805e011c5f44339808e00bc21b4291808e00bc1484327808e00bc80b430b808e1572182c047170d0be60178ecc85e700bc0238ee285db00bc40f4005805e0012175c02f10390b96017804717090afe017804710950a5e023802f108d09ee0178047104908f60178047108101ae017804700d508160238822837f011c421404f808e013a0d3c047107d06260238bbe82cb011c41d4127805e011c21e4119808e2e2208ac73309e9043e0e181bf127626b2073ca310a8226b2048cba3076901be0379315059d01be385856f0c6a2f2c03c8017045100ce368864f012100b601680e700660fe4024c1a71a9900ce14b839f0066012426d810e80930e7c019833900920a5c2d5811100de043e614833080df12e4281853d140900ce0248061052e53f401980e5073e1efc03781f90d42131c08784db0c9612b439b85430a3a02243e0894912822f8c5d193170b56035c2de8d68821f30a4175406f873e39ba024c0e7052e049c08a810f023201240d4863506163b5a024c10f052e16ac08c810f052e039c0938115005a53f430080e5073e03b431a8ed70ad215dc088850106720124031818902e6431c25e942880930e7c19c80e7052e01bc01980e500ba0a8489b829b14ae12543dc804907ae4d5208cc10f0b4e0a5a087c29701ce049c08a802d073e1efc26d84df023205940d580630b52043c6a481e9067105963df839f1eca16a4076800d08861254176880e82330e7c31a85a5035206640908495018a0bcc4074115a9fa0e7c0b2862b0a9218b410281ab00c620142c4811509b616946148831029208f408c80bb0a16431c266423d98520ce40f480a6822b16ac08a86f0840b1524227862b29fa03941cf8495100a0b942c48063018a048419c85a50a02062486384bd04a5062687481f882cb53f4072839f0b4e35ac71885a909be352400690c7100a113c26685890a16045424a82e519061fe2093c29700de00cc072839f0f7e049c0d5806303120594402823c82cb06ac03186a901ca0e7c3df8549089e20143f887c112822e8c0b284e309b613c43738c2904090596172839f02ca16ac14d80d71c6e0b4a11ec73b04f6138c27886e7040b4b148624189805a039c88d4165857e0ce20a6ca570b55049e0168297073e1efc0a684db09be13e41298125024e03b4062800d00c60b940f484952112113c3d7880e829b039c016829729fa03942d38601073e1efc88d85490c5a113c24a81650fe20b9417c8063018a05cc8df86e712b206240a6825282cb1edc24a40e7852e00b400380e7040a102c0b28305073e0c9c006823d1ec90c9e31085a6860b03b461a4165800e0a5c26d8c291eca2f240b2420581ce00b43df8007040a203a129c0bb1a920482102c061052e0e7c3df82530b0e187c1fc8303179208f40b286690a02152ca4240e7805a1efc0038297006603941cf81ab0352039c1298205060a133c27184db18520c9c08c80bb218e435c3e0894917c63a541d7858717861534a6c87d321a50ebe205806303d20cc2193c29709b630a41cf848f06650c161298205060a161c284830b822a16aa182c1ab29fa0e7c205860900c60afc19c81e90b56045471f8d491d8e141a15fc10f0b5509ee39d85ad021e0cca102c1a902ca081433485a6840b0c0c1fc839f08862f4448d827104fe09ec91e83330286161c08c8d0f2435059618183f909b6137c006844317a2246c13d814281cf001c6e2802d852e00cc072839f0f7e103c0738007101608140d582bf0232043c600802d060a1cec2d68331099e0594244855b21ae246c18543058de2136c73780ba857f202c20787dd067232c40b28e6f18521cec2ad8a3517660202102c80b0fba0a5c072839f0f7e0c14658873b010208142fd82be860b202c14b840f01ca0e7c3df80c5040a1cec1988165060a1fac15f85d905524e3a182c40f073e1cec1988b9f03d238c405d42059016103c3ee839f010219a415f8b9d047a2e7c2e882e5265e1252073c80b01ca0a5c3ff840f00de00cc1cf82050356039c1828c290092136c61f85ab146a043c19c40e7840a103c14b80e5073e1efc65883310232043c193807d09be466c3948ed70ad215dc28186770dce039c3534327840a0e7c658810f081e0cc40d480e5052e1ffc01986350b5a133c27184db091202ec0f681bf21ae4354185c4630f81081610280e50fca0afc116c7ff0cd50816072829729fa1ffc207806f00660e7c3df87eb009232c419880c50c0601842a3854b0a820c2c102822d038602ec32581f8845b41643354205881e03941cf80e7045a138c102855b0d4e1c2464183c909290c2e03e84df0e5214042818111233615dc18581f90dce070c353430b83da4b1475680ba80931eec181830518521cec02484db0f8216ac4a080d701da2e8c1a18635040228e4a3b83270c650bae05d833285971efc7fc8b50857f103c0078f6f08190a5e3df8b4f006303240188238849b29a435e8afe847b110c48d82bf092908e601a927680df01bc55787c70f6101be551806f006a) (q (ReplayFast.packedGroup 6 0x29340418e7313663e6454383db08460c0c1e983d11272156c19b83ab2511020e00c8a4d160e329c1a58b0f009629ac5678b07010602fc5848717118e36646ea8d010e9e23144138fe3150e230c61e87dd0092040405b863d0fc5006600c88c50106012c5358acf06962c3c05f8b090e2e006449b8dd5160e0b740d286410fc2040423e835f06d20dd46d18aa10a1a2a1a00cc0190fba01241a58b0f017e2c2438b8083009629ac4138fe30cc22a1c0e88303074e2d9a00cc7dd00920d2c587804b14d6040405f8b090e2e020c03a8487034a039c7f1874f0f061dec3c08a871af60064006815f1541039e3ee848701ce06963ee8049159e0d2c58780bf16121c5c03a8b07009629ac4c7895b12e61f8c54383db06060e9c6b983311616156c1f78a211541039e3ee804902020d2c58780bf16121c5c041804b14d6209c7f18661150e074418183a721960cd4198805f1afe035632b841e816f0c0c74083db0cc2074419883371bb2032c0398d131bc624e2041c0bf009625a41a58b0e80eb2c1c005804b14d602fc58487bf016e2b8c080911b1dba2024041880700ea2b3c4b48a8703b60354585945d0eae2a8480d83090e1a069419184af098a198c82d89090fd62584702866f0846398206acedd00ea201c0808809009602fc6b280d51c0a1f943f482790ab2039c17e81fb0bed0d261848e81078a2a9c7c784df25c203d431a807908aa0eba0d2c60b0c1a306c9708657020103563df8083017e012c4b48aa114d62c244c78edd00ea20245438acf0d2e076c1b182dd16f60f6c1f387eb0e1a1984484891318ce25845d1882f126a1d7482e8154816f002c3df80d5010602fc02580b715422c245358809159e51742df8b0b149a16c434a8af481ab2c4c2c58dce816f25145ab800b009603541cd848b0f9e119c586404b960e012c57181d916ad012e02581a480cb20dc15f404b87da2c1c03283490bc602dc2c98597162612bc054804b16160e54587880110790e5605f8b090e2e1f1c6e1800b1226200c6178acf06ee35ba025c7c70016012c080434986920d2e4038801107a2c4a1a4c34915c60d2c58980b7160e2bd42dc81a486970d2c1ca8ace86970d2c58587dd08da20540258ea086972c3c05f8b090e2e315c543898f0d561f1c0058803160e2b3c1f5897312b625744af8827113634946cc882f145a31446e184f903aa32140ec8c8706be29345508d6f1ffa24840588433085e2f741724349869206960ec8a4c817f06945678e8306960694567880d100602fa0efc4a703bd0d2e0d28acf1012200c40683ac834b0694005880106962a1c36c8bdb090a011426184c90a09130e583834b150e2f6c655448586960fb662b8a8686972c1c1f68ae316ae303c0d2800b0ff611b458383ed15c62d5c080864900920c5440086d919ae12141a588e90ef636dc6de8d9c87db069400587fb0092040426183ed0b45130e32486db0096270433d84c31b51168e18a81a5001620046e543ed8202069400587fb00920c5460786d90edd06963f681a522350d262df8b06834b069403a8edc834b1fb423683ed034a201c2d1834887db2bd41f6869116161fb4403846d069230ec66f80448d231fb454388070f7e020c236869114d622cc550834919ae372a348caf507db2c1c2dc8c0f14990ebe0c98d3283bf139482c415786da1ab49a18943129225044a68c6717c62e8c4178341067e0ebc06f80e1041e2e84172827b10e624c43b3871713120fb40ab843d03bd112e63d87dd167e33c43e5911b0d22358463a83d307aa2a1c55087bb062209fc1b3800d1536112c8d446918fba33c43df87cb18f60f6c3f1895b18b62dc41af9011103216dc2e183f915ea2934543897d06ce2a82347c881062119fe1819062882f05bc20b833284230afc43b82108cfb30b4931467791b60afa332c0c301ea43422b3c4c90a0e142c2b388eb22190a4e14982ae8c87260c31a45a3816e201c61d85a3008918ee061835c83e31b740f846338dba07c45ac4611819238143f4861086b3192ca4683588c4701843a2461f8602353a308c3a32415022e22b808b18e918263be870a8c031f947e48b9c8bef1fac1568e0483e31f940f845d1a11253d22dac4c30621168e6e38c3a8b3b19447d345878992153c2a38e031e8d15e640086668ad3352408f40cf88ba033a2aec217270914f636280508a3722fc34044ab8daa3d1a222c19718c50a1632b8708848b192c32680ba81b315e4369408180f2050406c8017048a0204181896f0332178425587bc8103091406c8017028211143ee85f502023e042ed8bf10a3644d4040828520b61cf43f544458496091606c82450a4e19547c0914f04f24a94155898287672cf454783671551092e003927c826b048408f824b076503660a081350bb617d49c980070622409c22280d9102514065a58b2f244e2ce206cc141026a176c2fa9393000e0c44813844501b211540ca800b07ee029c05e87c70ccd04d606c83110332065c37581351f010366188807b01b206643758141155504d60a083d3204e147c724813500c50a1600b8079229e0a147c0859b1306146c82d816d22d6108227cc75b16b513c60a185de83cf3b7c53b81e715590c1645c83050d0d133667388a489730eb405f446387d223e2226c2eb02c90a3e14b8164808f011c147443f808e) (ReplayFast.packedGroup 6 0x13dc57e80e70ee21f3c58240e78f7213bc352407f959a12ec54f836716e225044a68ba3105e039c0e680d7245a1a64775842300fd039e566805d033a06bc0c58187199e01fe55b8311204d01a602184bb095e0d9c05f8af90402086403f8aff214a2dc457e8941174601a203fc21d043208043688043036207f40068acd2006047c0ce8187014e0c4455b86c1199d00de02184bb098a12bc57b8a9f06ce02fc57c8103021e039c57d803715fe1adc8528b7102d609b457e89431282018c3278c671746198c0e881a90b2201fc100821900d30cfc1a1842301ae4f8408f8069031a2b3490a8cf9160901fe0218263121e0ea41528acd00fe0f745818ab725ea31f20d4c64f07b6165c00780bd160608641f2946d156d00de54f80e715f6040c57b8367017e043c02184bb098a05ac03182f10352165c05e91970432194c01b41a9898a2a7c1b3816b00c6039c57d80bf097606a497a8af50ffa1f4458241b189c228520d4c623000e239a0b5d3ff018e2bd42cb85ff0449039e0818af706ce02fc08784c515f21ab407381b100c6031c2cb85ff02d62c0c721807f07522b32073caf706ce02fc57c86ad0d0a040c0878043098a12bc4c58aff12a201ec2a987c104da250c4a083db18ce31a440d8ba322b2454c0e8870d0e321c5c58189a70fd62bd42ff85911c0a4f8407380d7087e06241028341064e22d419c83f4821f12ec26284af15f20d9c4c587bf0d521b8c368872d15fe2bec57a90a516ee09b457e89431282252c4a683db18ce31a440d8ba3120620bc8ac91530f960744386871916061fac2f18e0501ce10fc0878c7d130a2ada087c98b0e32081445a885d0f960f6c3dd86570126261455b83f50352038c0878cad07a106a630983250c8a1e7420c40e787d20f8c5668ab7021e19f200eca9f06ce02fc57c87bf0b3202a40d4801d0f7607ec3968af501ce3a0432b8a0c83f7010c7fd89fd0952189c475401d953e0d9c05f8af90b3202a40d480430b26377400e8ffb0a1627f42a380630b120bc40d886ad15f613746c08a0c83630bc402183670f8209b44a1894118d22e8c18f81d11e720984566820107d626f48b78b02835329a40d2c6bb03b62d5200ec59901522a7c1b380bf15f2040c35481a50dc61b245348afb0412076c6738df317ee21f44528917056608fc43783431a5200740bf855f00c9069635485990152164c54f8367017e2be43df87c104da250c4a48c691b320c7c0e881db14d21cb457a87cb160638140d2873301cd06963968af500860f6c57f83150f7a0694188809f156e4f5c1ee8acc834b010c3549469021e0ab412b821b0236314c1ea411b830e063c092410f84f2039e3ea8afc817f13242cc8ddd01520ae488686dd0daa29a457f89dd128631a40d285a080631efc5a789f9017e06a44fa803101ce13248fb86d50b3244342b387bb0c9a046c08890d081cf29a457c81db0d760df4068d1cd0f8100c657f80bf14d200c456683830f7e2d3c4fc81a913ea27744a18c69036216646ee85930152034457c81a5021e039c70241b195fe02fc5348031159a0e0c3df8b4f13f206a44fa89dd1286319c12684af099234f457c41a9a1c2405415a8035019240cc94f89cd0b3205c40f484c500c500c63df8b4f13f206a401889f4835306a457c87bf15fe02fc5a78a6906fa3fe44a18c671fd62bf463481db1b2a12bc25d8f5501862eec57d41a98f7e27e41c98aff017e29a45a784c923ee2d6415a85991bba27d4054837d13ba250c63481a5021e381414183590b41043e2648b030f922bf40d886490c461a0408781f6834b30fc81a8e2b1605039e14180bd0c961682068c561128631a41c187bf13f22d3c05480c913ea076c18f40bf8f7e27e45a783970086034437186d10dba2bfc57d8af9017e05d462980eb17f204940918201042e06a406480bd159a27d424b8379244e37e43ac875b0cee135a05fc0e70f7e2d3c2cc80e701a21b7437181a5017e2bd43df8b4f13f207ec10182258f962c0a101c043072e164c702822504062832112caf5002a233c3ec8ab683f7032457a8043035e14c452b87cb1606164c2fe8e0503f652343ea8afd0e6619546ac850309b244249fd800c84370b5417182a5001a136473d857b0aca15ac3d3870722f507ee1cb821703c609749c288f1054a26b431b8c9e81cf03443718aff0dba2be40d280bf0f7e27e40218397169e12bc26284bb00c6039c06480bd13ea085c0f1825d044a0a641528acd135a0de48528afc81cf0e5c091904d04065232068c1a50f7e2d3c4fc80d101cd06963df89f9169e031c8a580b681cf010c1cb80e7001a086c09f8063098a142c2a3859281a31efc4fc8043072e2d3c62980eb1a722fe4092812315f6159c10082170352032457c80bd159a27d425d83791bb6141a05fc7bf13f2010c1cb8b4f27fe1cb406880e7017e0034075853081cf010c1cb80e700c627f425d813f042e523468f413f84c60a8413240e7898a160c28540d18436099417182c3229e04fc1aa40bf8f7e1cb45a789f927fe010c1cb80bf001a03440d740bf8f7e27e40038b05169e06a41468043072e17d47e694951faa205c26284bb18ca018c05e855d0fd502de1cb8e4281072b8c03ac5bd160d012e017901c803301d46d78075100604041a587dd161e2c1c0258a6b017e2b3c16e80490032))) (q (q (ReplayFast.packedGroup 6 0x349449b88631e3202c408642538b4e16ac2a48a09211508be6678c5d19c9043659b8b2d0d5626a45e38917123a247c6338903115a28b47ff869902ca10bc19382f90ac6172475340b187d202c4086831d007e22746028c4c84432cdc59686ab1352182c30786390b4e133c5e38917123e34946338c69115a24dc5168699064e3c643d2816508de33420e7c0651642073c0e9cb031f7223da0e7c06500e2200c56e8b2d166e2d1435581010f8a0e641c78a7926e60b743e2918306be16547c780cf13224b8426784db0b4a030c1ae820104762fd434540ff8d56245c49a868711722f7417688d880e301c40328faf03b20404003864f0ef61a7c34e84e109ba2f2c07dc2c7059d01c66b884e31002169c90089050fe201c402240658db21b7c03292b50d9a2cdc59686e5168a088440191fe80cb03ec6b88007003203ec58187c30dca29e41108aaf10062b741b486df168a0b743668b3704121b6459686a9164226a41058169060603fc3ac875b00ca1a3426981cf118a230443f8b9b12ea07440e98833106a0cd41768297015203740968844839f1b3459b86df168a2c8435486d9165a1b9453c8221155e200c56e80fb0416073c0b483030f860f7c2118ed1139a0324029406586d2247c441882f12ea334c03240ff86d20b74694891f1a4a220c417893712ea0f7c66980fe839f03ec58186e514f21b7c5a2880315ba0b741108aaf0d9a2cdc36c8b2d0d522c843a787830f0234a4006891f1a4a05d4441882f126e25d41ef80ff8f4a20cc216857d052d03ee3e186e514f21b7c5a2880315ba0b741108aaf0d9a2cdc36c8b2d0d522c840038261041605a418183c301f6121c578874f1a52529c29589170cba074447780fe82d32abc56e83690412034ca2c90a681f7001c5ef830302d203ec00b865705023b445b48bcb0e0608bc28c8d572532073a07dc0fb04a5082e53c8aaf15ba0da45a282dd166e08245968b2113522a549b989b90a562e6c1dd8c930eb221f443d882b24d6319c6348bad1746231c66088cb063e1a341a18cd30e320fa424c8095041509863e186e514f20884557880315ba0da436f8b4505ba1b3459b82090db22cb43548b2114b61ed4112874f04c6098454a937314e216fc43e8ce715e1098e56e8aaf01a6429c212893e84c311941818bdf07b6100c23e80d5118a2734692912318161a32112ca5b14f22b7416e8aaf166e2cb46948bc50a56247c5639373105e36fc2324221900604043668225000e1f0c372804904420cf47c7822a849b06f4115422582021b3437286d90a1a0892121c4571da108963e186df168a1b3459b86e50db21aa459082250e9e1d643ad823f158e115c1848ed11d02199211fcadd14f22a541ba8b2d26e60b741dd83dd1392294444e8c69085220ac461829704863bd47ef422595ba1b9453c8a9506ea1b6459693730f861b7c5a282dd0d9a2cdc3548b2113523b5438d822501a629441ee89c90852109c44e8c691b32230c3d2847d03420be2112c2dd08ce0cf40228201173621f443d887f18ce2eb449b86630d16388c3d2421d800e116413f90251a5e1c1a10dc54b0a7e176210cc64f1b52149c30482f713d9085e05780b50899080e20787ff1012202c18181fd0406497470282791cc228fc24189551961080e181872b173a1cc476580cb073a120c013855b21a907f62fa800f02761a0c81641b19dca331a0d4c6010ffe20240d4925d07fe38142fe85f501a209e40d88311017a35241e88489090604820d8c4bb09b619540fd85991ab2190c1b98502835306c43ff8ac9035218720fdc4e51c3506c61dd81a922e20ea4021807f173a07ec06881b10caa048e05e8d49024507ee0078c5f185906c62fe80d11ab206bc2cc8123097635220d7c0bd09b6350a03fc0c700fd06a62fa93ff2796003c28f8c2c834b2cbc5a090a5168d06362ff8c6482d717fc506814b8bfa38142fa905b029618da087c4c9057235f2073c4c905722162068c5fd1c0a17d413b89ac817f0df40d2401d803a16dc05f8007092502fe3df801d0b6e403c7ae407f87521812034c7bf169e01fc2c987bf13f22d3c03484c500c6031c0684069803a16dc53680bf00d1034603f8596817f1efc5a7807f13f2010c05f872d292a3f3425d80bd01a232f45c78ed70bb10346003805d00c22e7432b82771e4a352c81d8bd70f5a437a05fc01d0b6e124a03fc01d0b6e1efc5a7807f0bea124a03fc01d0b6e01a68088f84806f1ab4136403180860e8c072807f21c100763df89f9169e00c400e89f521c200d401680c90b3212bc26484c5006e2c0c05f8a6900d2074467b9406817f010c1d1807f98e23312034caf9153e2b341b686bb184e0b2a01bcaf901921664257902f066e4bec0e88a691f421aec613401d953e0d9c05f801d14d22be435d81db01a1007600e8a9f06ce02fc57c810f01ce2bfc5b8894318ce1adc2578043020600dc2cb806915f6454c331816b0e2e07441008b031c0a01fc1d49084821f02a401b40e78dc612bc54f8367017e2be4081810f15f61ab43e0894318ce198c0e880370b2e05ac100890f05e2039a0b5c3670d5a1f044a08ba312922f8c3469227067e0d0c72e855f02fe3f4442f82be821f165c034c06901cf38148a7896a80d31b440218a9f06ce02fc57c805d00d204fc1d4807f15fe0bc413082a90536) (ReplayFast.packedGroup 6 0x1aec58591f7161106e62208c3721b2295c5cb4179803217b4588417782ee00645888b0702f229ac1c3838306e22a840dc80ab00322c445678a4d019233bc98181bd037f023c00e41b980322c440bc8a6b070e2934583817706be16f415a8ae2834709640778ab3079e470475685ae82f300645838b11015605dc00c8b07162200c4094417780322c44543837906fa0d9c1bf8a6b149a00645508acf16221f1c58a801d01de2894657415380ea2b8a098c6dd03e6082c47286f2816f006458887dd160e16f42e18ae3149a13245ac8b6b0c460ae46ee8a8700c644341f2854f0a821b7455c868103ee28c459f40a181420fac54384af160e006458880750b862b8c5b58a4c81432c1c1ed8acf01422a1c00c8b110b7a170c5718239149902865678b0700322c441f28ab90142262400e85c306ce29344bf8aa081431f1c58a8acf07ca2ae4223801916222c1c2de8c6d14d60fc41f983db0d621e544c7831706322ddc4a18949129625346cc8be30562240c5ee80a10ea22c3449c80b70f4e14cc17c81a702ea1f84469844b096e125ca148137013a4f84094c5c3149902de6338c6d0f2a0b7c206879b111e224429a8297087a05d42258129109a05e40c0864481431e847c3840c812f0d6c00e409588da02542128aa105520064588837907ba25344178283012e11f416e8a6b160e0064588801d0b8632cc526409780322c44154894318d21f3458983bb08da327c5838ccb03a2025c0508029099202ae2de8ae2812f0aa44a18095084a2a8458381a3149a067400c8b1106f20f74634831d015202da04ac01916220aa44a18c69199607443e68b1306f20f7418e894d105e25045d1886b18ce0a0c1dd89a108f211dc7798a6b05ae1f5c64f809516121b746764095833a054c1ee80191622263c0ea86b7012a06e41de8177012e04c4433886910ca001410284370962197a04ac01916221adc0548379131e222c4448885037e10dc32f84b1000a02540558ce5149a02dc55042a985060064588837916e245244ee8b09161629ac8fb8ae30b66170457a82a181b6293214cd1f715c50a0e1418b0e851b006400e8b1085071f3458987d30ffa2c5213bc7fd161d01d600c8075162104761d480b90239099618789c484c7164c2cb84c51652018a0fec5f503fa0c4446e426180d622ea12ac5b5104107f62fa81fd0fce1eaa129cf3d0b2e164c05e80c709961934700423f86022eea02cd38300b108be107842d067d08963cc802f02f711dc0bd847c844312f4614420b848a484a0ecc36d128631a418e894d105e25045d189a11ba624840d3809510b5074e3c18548821b043438341cf8ca6194405d82c482d3138c2d387f112ad05468ea8548825f13ac1a985ae80cf025c0a8812e80cb019403383a0819b20e47aa40a5827a0f4a038d0cf1191019e0528b2100ca2d34033807114b616e4406892d16061b7c6469295019a4942086c5250019033618486df191a20344968045069222c47408c451f1e164407a8cf4814b029403380710af10296406806780ca019c44c80a500ce01c469140a5960601c4688406780ca446c0328255164201940338b2d168a2cdc355834714f2033454a9373252a041c55781010612020459b806500e2296c2c58067165a2d344d483f7188a306c8a785f30caa09e4a748143014a2b743c583db001a3bd462188c505762c0a083cdeb1a51033653c8065169a019c5968b45166e1aac1a3807114b60334a3f8e8d155e199c1b782091a52247c4568bfd158e0c0c740807306410336032927c80e3076403280cd00e20e6c6d340cd80e201947b28065169a1f4493e871d162501c653c8067165a01945a68aaf019a2cdc1048071101a2d1463c89172236375c6738a9480e30334038806700ca2d3436f945e819b1b34038caaf0f8a0e9c54a806706be01945cc8a4f14f22cb40388b37099a21ba038c7c5074e01945a68b9900e22d141bd8ac70fa22c4c9ff9279020226547328559045101c60328d2c80cf01940338815164201c466b8a5b0df61b645e0810080e31b6403280670af201c426482b9221901c603283a080cf203474184b880cb03340338065000e1f144018071099244345ac8de50b320ae42c38933076101c603881d925b101c6033807100ca001c96c8bdb0eee0402066c06700ca2c8466b8a5b10021f141cc9183071e30ec37d40b1a6ba4342033c80102022cb40388b3700ca2c840038b450d56019c3a787590eb602c419d8803019a1f141cc9183071e08fc56384570612090c8cc8cbb1dae1bc413f908b09b6288409b891511ea14a438340cd964201940e980b18162296c033874f020201940038803019a309458d8d710092001c382859517be0c441fb800d08b209fc086908a819b01c4032880315ba1f140588a5b166e2abc5968b450d5604045908a79008a35c41d88209189a05a426784650d1a0f6c3c9891e81632cb40388b37168a1aac03280b080cf2cb40388b37168a1aac03281cf00ce296c058c1d90f8a200c1d3820a80cf073c5578b2d00e22cdc5a286ab0202019459080070032040c03387c5100608941af83a515ba1ed43828a95163602c406b81070b5203342a487f10fea2b1c13f8ed106220f64086c3d1013a04dc48a86070b2d02c65578103166e2cb45a286ab164208841178ac70622094c2678bc7123a)) (q (ReplayFast.packedGroup 6 0x36644a18c6900122b3c00c8b11160e025455c8379131e075c16e807b0fd6012c1f481650afe40743a7888d0231012e16e86b1005611f40bd81a105f2012a03dc3db20b611f429781a102c9011e02b8b13161a011c585807b010602ac535827700322c4402b8b13004e2a1c105894917c61ad43b0894318d2002456781d70fda25344178d99160e025455c8379131e4bb43a88bb705ba2a8480e8201055e0c2422b857d04c20d740bd8a5720c102ae5868047161600645888b07015601ec02b8b1300122b3c0138a87012a2ae409487eb234e416a094c05703e22c4a041c0571626009c5438009159e00645888b07012a2ae402e840902321faa03dc0571626009c543820b12922f8c6cc8943124600645888009159e0de45838095131e1c3461f8735029e2c3c3588d510ea20ad415b8bb7036a15fc0b2888511be06ec28986ec804f0064588808300322c44583822d00ae2c4c03d8e050bfa40bc2ff80191622002401381b10cd641044718279173a205c0c880151ba21db48a88529059e0072013c057162601ec39f8b091c0a006458880090ffa2c3c0948b0d193e1c3c013825503a207bc4d7898882530064588801d00ae2c4c03d85ff173a381458380191622170c2cc8a4d195e165484e93ea80f700645888b0721c204a203ac59b0b76132c33c8fee80af1f7488d8ea30032002402b8c7b0fba446c00c8b1102a61f7400c8009103231ec03d8a870fba446c7518b0700322c4403a8ae302ae287422c87f909f6170c10e82ca82af31ec03d8a8706063a8c740827d00e61f7488d8019162201f40df855300322c440048acf05862c2c03d8a871d4631ec6cf8b090d5a0b144a08ba306061f7488d87c90f8e05dc4c7919923522a84211834102ae035c57a85af014e15b41e083cd05ad0b0e751864f00f62a1c6c58c7a856b1ac43ac909280f7002456783eb0fba446c7518c7b02ee2c1c00c8b110b7a170c00e8ae3149a01ec657894308b21e0c6348345063a087478942458cae43ba102cb0700322c442e18a4d0b7a2b8c102801c841700645888009159e0de458385bd0b6e170c3e08ae315ea2934102c20514d6036c319820a820b0e34180902f12320412058c64d0c8e0914a46838d01610a6606492fa851b194c2734255960e00645888301080a353c094422d819204a20cbc6470ef60c342ac8703050248442b69109213a14f470a41798fd6324413c8e0482a72f7c00e41199c0a02aa03dc01916222c1c2db82c515ea1aa49078bc10415011e8fb81528013011c5858009056901be223921480130064588800900de1fb43178009032e011c6008b0a80df2c54316801c8013002488d804716160a342a487871ee2002458987cd008e2c2c1468549089e00245898ab9100a3a84019c64f04fe15646d482f71aae00542a182888013011c585825505862bd40048299008e2c2c12a82c315ea1ffc31a84eb149100267bd8b09008e2c2c12a82c315ea1ffc58a8019162205e4543800914d6122c1be89dd1286319c7f58b0d0c9e00cc31a84eb0aee51dc60d806e8067011c585825505860a6457a4009808e2c2c3ff8b150f9e2c3401982c315ea011c58582550ffe00645888b1502f22a1c3e78b0d00122a841b381b107fe046403d8197045a13a42d542c384aa167c3ff862e84ab011c15a8b0a8013193c10f848d0892343400480c301ee46f48e5422d92720c441e983d1027a09fc50e41198c9e108c141877d09d6123434e82010d523dca023c01916222c1c0558047162604644058019162205e4583828d035204a208cc047045a2c4a023c7dd00921f74023911a816f38c46a440a182320d0a023c82900322c4458380ab008e1f7c05080b7161102860bb801916222ddc4a18c670141011e0bc8a8700322c44358817716ee250c61e82c304663a8c16f89491b3231a42368b07131e0c6c12a87e30bde18f4023425580322c440bb8b77128631a438687171612192412a87bc85bf2c1c2f8870d0e2e2c2432480fc85870eec53582df15420b0c14642df80322c440bb8b7712822e8c2368209067e0d0c0bf8127189102860508dc285af2f4c38381371cc90b3e32b86550dfe15bc2b6852117a505e600c8b1102f20072165d0e1149905e60bc833b160e0064588802d02510b1600c8b1102ee1f020bccaa1058a05e45268efd0ae62aca162caa102f22de452642c3960e0064588897f025108763fa854904fe08748128c1e857728848cc827f0a91052e2ff814a84fb0aec32b8017160e006458885c3003a29342ca8caf0f0609f45e542bb802e06c432b8da8856b006458882b39726007214cc197180106fe2a4801c82bf0064588815f02a200720afc019162206fc10f8a6b02be05dc1c18b130ffe2b3a0afc1bf043e29ac10082b31572006458882b50ffe1ff45678b0f012a1af416e8a8706020a644a4894d02be20ac41787f90476108c1a681d119b2481215ac2b3056a2ae20dfc2b3157206fc56787ff056b1f345894299960e00645888b710b7a0a6458441bf85662ae400c8b11012a2a1c0bc81bf1499057e58380191622025454387850f0e033c006815f02510ace00c8b1108fe0c248cc8785001a0b2400e42639efa098a158cf7d07f90aa616881990aee0032043c27f04f2021c0068519220e10aa141c44313d1082e58486ad1615081600c8b110d6a) (ReplayFast.packedGroup 6 0x20408480a702da151447a83bf08aa0432084c00b000e3d9402980811692523407a899681032da4724852528c901560058add122a2a545a483db00a6001c7b28311149e2abc02a808101aa091402e81710e1a1cbc3a68da1165a2fb408481d1037a22843568995166d04260038f651c92195c95e8bd48103002c0408b49000e3d9418880a701ae1a6445388c508f2042c52d8d491f0902060058b49000e3d94188826d063a225c6348ba311860cfc6e9847708f2080406b8237033a042453c8a5b0242047c1278129014d01560058915152a2d241ed80a902da24942a2826d00c623d406a83bf0d520a8c381864f0bba253c66640538016001c7b283110e9e06d428f85250df21bf437783d907ae4a9c1418d7705520f6c864800d0102062c22a8c2b0bb605c40a98bab026a029c05480550f8e16a40294055800e013c02a8a97165e106c1364135801630ac0038f651a6a51b410081350f8e015410c8500826b002c5a48af10b8204d452d41b58bc2002c0038f6506220aa41ec827f0cd2007499941b1800e3d942938c310bbe06bc008c01129a106be0058b49229e4b3a008c5770caa09e495282ab07aa260c168801083231f0418494728307002c0038b4d294a2d2209cc27f08a604e20c0c00b0b320ccc19b84a5038607bc6a480f5076d02fe60d8309017e029c0a1813d0cd9009e5a68a5d004e2ac41848efd16f203bc60d8573095202fc05e80a71f9a04f431a40bf86120724a32835c804f2d340c08b4710162b7c52e804f06da060c5978191152e012c4a18c69035e02a406380bf063e0c746328a7b03a20f6c4d387eb1c0a009c335404b9646013c3e08e510d5a012c59c41af8b3206bc25d8310835f166425d8b4d14ba165c0a58599095e17fc0c08b470322060c19d83bb1a92029c600813d16724f84a33419183062cbc405804f060643845b58405053217d425788511d8239440e88c2683071cd40874181801629745a6804f0f2a060c0c88a97260a0604597881707fe3d140cbc0a9018e30fc3f5859105722d8c33d4191801646cc40b4183801603bc62588168303002c54b804f0d6e196c3ca8a5d169a06042fa8817035219aa0c0c04f0b2e164c05480c7095e09b467981a4808f001c023411998521cec26d811882b70ca41d540c580ba031459d41578b4e046622285aa81a71eec0e74065800e1f64023400b80ca034c08c87d300150466003815b008d040653281eb15ad01960808119044600240ab806482f710cc17241578232088c0ab41778fd2381413c83d482d70c4469d8da882cb1eec18884a32549053613c83d107aa1eec18892a51766129c0a6415f8a5242742a0859a82b3017400c411982b2002408c815b8ff601963e58064823304640acc00700160fdc0fe87c700c9055e3fd811882a705c421041298cae099208cc0090fa2002a055c6550cc902560cf843508f1020e205836108fa35e41f3828e80f7034c5624057926601d2027c00b1695012e00e85c301b62972013c40704f2012a00cce0504c5002600c8b11160e002456780571626009c543809506f2082c55c8943008e19ac2de85c3003a08145718a4d04fa205c300810f1612206c0ed8a6b0dc6345418880bd1a920734053818702cd012e17882ac808f015c5898277008e2c2402b8b13004e2a1c105894318ce00645888009159e0de44c78d1d00964294257807b010602ac02788d5095e0024567801916222c1c0138a87012a2ae402b8b130b7a170c57184b7149a164c24b831102d502ae0138a8700ae2c4c105894318ce3fac5358019162200245678b070d6e252c48189491b323c642bf85350ea23a9c00e82a11615020e02b8b13004e2a1c105894318d200645888009159e0de41f48f21063a2f3c571407b80122b3c00c8b1100ae2c4c0138a87041625246cc804716121adc025870f0156250c6338b8d03aa0de48528d1d1246025408c808300f61d3c44288df04d6126c3764119808e2c2400c8b110d6e002456780571626009c543820b12923664025870f0aae182c055894318ce2e340ea8feb06f2429468e89411746248c04a8ab905ca01ac44388b710f209ac24d86ed0e9e1d448cc8213154244c485040ab8eaa2d6a03dc0471612006458886b700122b3c0138a8706f2015c589820b1286319c68e894d105e25246cc8b07131e060c04184630e9e3c640b2404b808e2c2400c8b110d6e1fb402b8b13004e2a1c105894d105e252c481894917c6250c6348009159e0de45838095131e214c3ed804b161601ec21b83e908c6068418e802b08fa08940ad879d0d0e0c2c322407b80962c2c4c7801916222c1c0048acf004e2a1c1bc80571626082c4a18c69008e2c243f6809510a601ec5358b0d18ce1e546e184af0b7a170c00e8ae3149a09f42c985950b32010c2fe8589035d020e02b8b13004e2a1c10589411746002456780951572182c0c0818323321a64550404b931e00645888009159e009c543837900ae2c4c105894318d2011c58487ed012a214c03d804b14d501ee0ed8c6d017e0c6c0ac843680972c3400c8b110da2483c00e40478fda00245678027150e025455c80571626011c37487fd0e56214c3ed8b0f00962c2c0af81968097015c589872b0c92012c535805716262c1c00c8b110b7a18cc571404b80ae2c4c0138a8704162534417894917c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac0038049223600445c1845b1c92024c06f81d30b5d037e005800700121f2c88d80110ef62cdc5a4876b19e21ac45c181750e9e26a4581922501bd03ae005800700920c4400487cb223600445a48b83245e0a048019049132d037e16d8304805700ac3de40d9800e00243e5911b00221dec59b80491706116c55780870016001c88d80090f962abc0088b4901b22e0a04ec00b000e00243e5911b00222d240248b8308b60d7c04e8aaf06ae036607580f7132d0276005810b1691021e005874f16920d5c1ae835f2a0900ae015800700920154347406fa44a2f1a02dc007223600440e985a680ab002c00380090f962d2425d8307006716f45bf402b800e446c00880491706116c37e802b07aa260c0c785af00a900ae005851d00221bf400b865b000e00243e5911b0ef62cdc5a4876b19e21ac45c181750f061d3c02483db22d6432456e909b152a451c1bc9149244e250c4a4894d040231a45f1882f0636016c5e3802b26e6076c019922f233a2c0c26a894f06760842019c00b0612253a008c00b000e446c024806f0066004432a870304fe152406f401180160044037800700121f2c5a4804922360c4484581be8023002c037800700121f2c01980111692012488d80870caa0274070862b0a9209fc383815f259d021e38180870e0101be00380090f9600cc024911b0ff2116422d800d00de0f34383856d0b4e0424581406f8016001c00487cb223601248cc8aaf01f21fe42118b49088e2b741b6806f165a193c59b86ad268625045d1834101ae19543dd8011014e04342d48b031b0a02f406c410d8016001c00487cb01f22d2432a801101762fcc52d85c1060d042e1b6836715ba30e454a40f9800e446c07c87f88213002c00487cb169216dc5bf40f9800e00cc38080490e0609fc88d845b001a15b42d3805480df001c019864900921c0c83c806e811702e4053406f800e446c3fc80072236012401986490e0609fc2a480558016037a019c007223600243e580330166012402a806f01163dc46db408b801606fc5a4405580661c8c04040338e1a001c024911b00aa00cc8cc80810016001c88d8049061200243e58b49037236842f581be8067001c00487cb00aa1c3455780f901c2002c0458cf1000e00243e58b2d16921f64024911b17be003413f88190cfe11b40198a951b422cdc1b382e916ee0b4c4a082011746489c1a1833f02fe049a07cc055000e022c88d807d01c215243fc40e18016001c06fc0090f96323a06cc5b3060d022e00380492236111c040c00b1031015600587271cca001c00487cb0e1a00445a480492236015419d830908ae46643d78081011604e465d801c8117002c1848b491b42432463a8a210576058413f833304560e3404540818016001c88d804923320c2419d80090f962d243278f291ed6313c6d0890d2192378202ac00b000e00243e58b4900aa193c79d8f8480ab002c00380090f962abc3ca8b2d169244643748b3700aa020411983710412071c6fc92271282157c15e8767174624bc1a1817f00d50206005800700121f2c5a4879522364464374880515ba0db4216842f010237e4913855f0ece09ec4984081800e012488d842300121f2c10080d901a90156005800700121f2c5a48b370d5a2abc732814f0e1a00444d4804922364dfc02a880515ba0db49a18053128625044a6820f041a319c5d1882f0cc2197c1a0829501ae020422c845b001a154c07c8b0301c2037c0bd40f9829e26a48f18311012604dc053841116522bc2040c0070092446c04080d98ff21ecc68c85488103002c00487cb01010356005808180d22d2202ac00b000e00243e58aaf1692446c100880515ba014e1b68ba726850046005800700121f2c5a4804922360a0432b824316d209147688aaf0e1a150c211844715ba0db40088acb07b6186c8648a9500a62cb46ab8da1051a2cdc3569343114225040e88ba3195204a2029c007002e0124140865717962da488d8ed1088e004456580090f9609142a190c9152a0f6c56e856d08b2108c1218aaf0e4602cc6788d03145229e410089788023002c00380090f96012488d8243155e2d24768844715ba0db45b480170502195c5e5856d08b2108c12280110e4602cc6788d03145229e41008ba713b900460058007223601242238de300121f2c5a48add06da108c3868b2d1aae1ebc4ec8b370d5a4d0c4a1894118ce2e8c330833f03a208040944007800e3d94008814100a60c440a182810cae01543858c89048a2f34292828328ca11a202ac00b000e3d94008814105fd014e00580071eca00440a0805305fe5342029c00b0a4e19540038f650022050409d806300a617649f2821b0a9e264c5a784ad0eda13a40ef40538016001c7b280110276018c32a81410ba61eac2a6933300a61f1c0c180d915e1014e32a80630f56153406c83508023001c7b280530a4e06c42ef87c7009e0dac61885270021014e00580071eca0c440298bff07a60f5c56582791092453c02a800d18862d3a02ac199032a178499880a680a7002c00380530f8e204c00380f880a7002c02980071eca0c445a4810d15ba01541c2837906da296c54a8aaf010204246c94055800e04340298f6500aa100486484030a3e0354085410d80a6001c7b283fb22d6147c5b4810b835e13c202ac053000e3d9418880550f16) (ReplayFast.packedGroup 6 0x2cc400c87330416416c2d381d302f1068e2ca820b07ee2cc482d80190e6605e20c1c0470b2a082c06780190ff21ccc2a493eb04e6095432a870281cf068c54a40b3851a060c084403f807e042484880e703f900fe01f8a8880a319ec34086dd135500fe084801d00a2075c084828d15022a44059804514be00fc0a38a8d0bce08041048a7d01de070604e85aa8167010c0fe405183ae04241468295028e0a840e187c11522075c5468047129236644158be3055215ec28184cf09be136c6a88a8f00a21f2c0594051851a2a045488a5f05ba04240a380810c92297c0238029007a07444d5825504761c0c028820104122e0c0e08df514f90aa652f8109051a2a0454881d71baa4074386874f1b36192438189ab00520202150c1090dba3e94285854716b23d6a14ac10909923d6a146c7ff000d0a0602387d5151d070e0e1810884fb0b9c099836902c1034e32380d284f7023c16683ce8007005c001427780c23ea2058c64b016109ae02e8de684cb171430342638b8a18d212fc5c50c05004e2e28012802b171400a42598b8a14b212ac5c50a5105262e281488013177c00442518bb20022127c5db0011050e0a18008849717ec00442498baa0022121c5d7001104ee09d80088283050400442378bea0022118c5f9001108b631280088457149400442258c420022111c5270011087628f800883471f74003415586d20552083c6af020d000e1c681a2800300040014023804610f2036c6d100d9046601a8118842f0f1c08540d981b200aa03ac73f00e9007e00f821684370e3412c40859402021210cc4050ce1084e2de807a8423018447140b1985202c20fdc65503f5083e36e943a82630e8c098420b8bfa317a0a5c30f029508164a9810a83fb338c08441f7a90e042a0f9d305009d07aea0c804e83cf392c07541df96ba042a0ebcb650211073e4f88160827f010c368813e828f060c1bc837f148e3b840a381b8838f178400441479966007209fc21f028e1e7c09f89991c25070e2db8a8483072a041c28a411dc206e46598182837f1f3c09a41bb8d621a22045cd490115002e00583b28373002c61541b58016079a0a2c00b028906c60059400835f002ca214089801602220cdc00b2551066600592fc832b002c4c6419180164a4a0c7c00b24b9062e0058fdc8307002c4fa417f801627e20bdc00b1a7d05c600583b682d7002c1dc4161801629da0afc00b163d054e00589a4827b002c56d41398016205a09ac00b167904ce0058aac824f002c5a1412180162d22086c00b1601042e0058aee8213002c54940f98016296207bc00b166903ae0058b2a81c3002c37340df80162d4a06cc00b1966292a06ac491019d02962a4899d0ff1027626f84db019e18ea043c0f50b5101be26f8e311935016e2a487f51c9d01563fe80068093002c8bf8aad04be2b6a015c00b169d00460058a4a800f001c1258b3e800f002c0038009223601243e58b4900221d3c5c187830ef61dac22d8b3719e21ac402d806f002e01541848db5152a00ac1ae8357040208ac1c8868915ba2f8c8ee402b800e00243e5911b009200445c1845b00b600ac596806f00aa0c240c783d3097a001c00487cb223601240088b830ef6116c02d802b165a02cc340800700121f2c88d804900222e0c3bd845b00b600ac59680b300de01546da8017054e07dc33d824904a20cf202ac00b00de001c00487cb223600443bd80491706116c02d802b165a02cc3b58cf1166e1d3c5a48aaf00aa021c1818d6107a204cc13c806309821a040f9918a810f001c00487cb00de446c00880491706116c02d802b165a12f40058055000e00243e58b49155e2a541b3806f223600443bd8049166e1dac67886b101c22e0c22d805b0f061d3c3e0894917c61a1c26784ad233a1bf40c783d480ab002c003804900121f2c55783db223600443c1806f002e1dec1188b8308b6016c0158b2d166e2d243b58cf10d621d3c0438a9500aa02748b5909b1892228453c81d10dba253a04ec00b00de001c024801122362e0c22d805b00121f2c5a4851d095a136c7c2405580aa01ba043c00b00de001c00487cb0092004488d8b8308b6016c0158b2d0ef62cdc5a4876b19e21ac43a783f921922b74260851d1f460082037c00700121f2c88d801100922e0c22d805b00562cb4188806f1c920f4c07580e103a6066c6cf80a7091e1512037c00700920c4488d80111706063c09e800b000e446c0088781009200243e5877b1706116c02d802b165a02cc518909d12720f6c59b8b490ed633c4358868103a206f40f6835d19a9016e32b8655027a05aa015c00b000e446c008876b0ef6196c037802b0dce08cc00487cb00b60352037c00b000e00243e5911b00221dec59b8b490ed633c435880491706116c3a784cf178e2f8c4a480d9014a01bc04e818f010d01be005800700121f2c88d80110ef62cdc5a4876b19e21ac43a784cf00dd0366005800700121f2c88d80110ef62cdc5a4876b19e21ac4024830303210296003911b009200445c1845b1bc20f4c0c785a901c100ae003911b009200445c1845b00560c4406c893901490366005802b01d6001c024831100121f2c88d80110ef62cdc5c1845b16920364043c087155e0db41b38add07f22a5206cc02b01d6001c0248311223600445c180d901be064c2d680e081bf)) (q (ReplayFast.packedGroup 6 0x5a203ec121007e02a406f862d0b2a011c6d9816324f604044a18abd14c62afc6738a98807701cc8178e6e8063082c08981f7205e07bc08c8aa509b639ec12d83308027082c2ca87fd0b122e4c2d485a709b65014009811303c600c48179417224a44b401d4013808e058c5c987fd01c216a42d384db280a133c06f820b0b2a16243ff8013062a1cec064902f03d239bc022819506be0d3c285807d0ff212bc3a787c1128625246338be30cbe1a1c5924013972603842d485a709b6501402e80a9008e00fc0a38beb020203b40888caf0026142c22884af0331044e02e822503ee16a45f59405008632bc08981e3042a0b8c12e422589b613fc0218e7a8203051498c826d12860f749b28c67020107de3f8854905c6255c0fb826f013d05a610587ff16b21ff42cb87eb1fde02a41ed803f044a051c13680df02d20512112c20b03e6165c2c984bb008e165412a82430fd60a8c153829d20b63fbc3fe8b5900ba1ffc09e8127044a01ea121d3bf03a650142d4422581d600fc25d813514c205840fb85a90b4e4a045f584f30226099a0fbc5490fea1fc4a088957013f027c46441f380c638142cb816d0fd5074e31685490b2a4fac0e993c5003106e63ff804e822b06e408a83ff1a8904563e881b9046e1fac08a81f31a8a07dc51e91f71c1a090c14182250039090e11b87eb04a2090c1f0906f062209a625d859c84a3002413483d483ef08dc3f5800f0e6204ec157856f04460a0c29c41158fa2182c30a82370fd6093c12881150a860a3c3e785a715f907ce3e88237049e1fbc6a2813b001e0acc3af41b98fda04e20dac7bb0cae19546c74069827605bc75c8142801706e400580690f9609ca0b7c2230caa1c02090c1b9001601a4402880b03e61f1c09040418fa601ea005c007037201041468c2d0fd606e400587ff03e601b63e88236801706e43ff81f303720a340da81f706be05bc0dc81b5051a092c03182ef0fda0aec61681f70082010c034835f0016534c03681af052a0af60d58bb9051106ae3dd865502860f5a036c0430da218a40d9800d00da1fda0b7c25f035605ba15dc1b9051a30b40da81f700820d7c107806303561fac0b7c16f1c850a36034828d037201043ff818f035d0a5667492c0851b06e43ff81f30fa208c2144c279254a0a0c1248288846709fc3c187028367193c3be82ba82e706a400e41239d72048c32a848082471c040d9821d00c501a60b9812306ce00fc6dd81b9101606d411982bd00d105ce091836702e5010602081f782462f9c14a8108808306e414681b903ee07cc00387cf0fa61f4409a807b173a010405cc1ab049602e20fbc12306ce00fc6dd812306ce00fc65c81b502460d9c0dc8b9d00fe05ce83381f6817304ec56581730172088c00442bb84561c0215cc21d04a1091e2098246856f1f5411b412382460adc0998be7057606e40f98c6b057206a49fe42b982660ae455142bd856e07cc5f381b90352002e3e7800a8577007409942b98b7a07da091c1b9036a04cc5f3835f0dc6155402182f504ce06f45518043026600742de8a9d1a2a048a15bc0070ffe06e2157c13b00110ab618a837d039d0aa63198006854314242ba90de852b0d9407c428f894e3e7a114c4c9024e03dc07e8681011205840e88c1882d71324023822924fe3774147816b09fe1992147cb7909b62832140c7eb117e166a10fc135037e013c3ea80468387011c0b1c7d5026904be09781c28073191c362822d02c6087c5b9867b0f0a12842c080cf018600e41ae411d897a091c0d5811c84e7202c09042658c9639da116c64d1bdd075e12581d6845313242c9878f1bba1cfc25f806104c902de05b85a883ff2d6400841d78462018a0d1cefd005505461168225001903a62df80f881ab064c0a440b38b2e034c059859281a709449d6800881673c444a38ebb049d02ae3e7804e814b1eec18884db1b2102060d0819f051d01f605280550e1a00fc069827b010201e40d188cd136a068c05981e680f311746ad807900fa0c040238783278a1ef432a80f50cca0d7416390d50e0e095402f854102921fac19680a6810311746ad807900fa1c3495a8783278a02040ff8389015637a2069c055014a00fc2a4808701a613f43c640d38a92034a038c38b06021faca0b8333082e07940f78e0500e1034e06a87f881671c3c49440878a920c047c787bd0caa021a052c0b3014a034c074801d025f033c3c28151025d03a63fe8135024e033c3c2845f08ba1c3c8b480ea81a7029405980d30ffa03a40d1c135024e1c3c07540e9807e0c040e1801c81a736e401f40a5816600fc0d187f301a60294074845f0fe611748b440a588ba033c27580a50d4d034e3f987f5019e191c069812f0d36296c4d1871481a7194c3288301071a52348c880d2834702cc01f83010386068c32380e88387054480287f922020b2400641a39b6a00fa074c01d0e2902ce11f803f821200fc00e401781f608a4381870b002e1cc42b78254807f00fc059828d0212051c35487c112822e8c36884e306b629f46c1851501cf300406b80ed0686467c68440b38212007401f84e301d207f201fc0470fb229fc544828100aa2a4401f8a8b021202cc5b8894917c6039c54686ad0b6e2a140e186870e9e068c7ad41c3808e1f6453f84cf1512039c1408109150a16f4541859507ee) (ReplayFast.packedGroup 6 0x1640c184db0f06346a00bc00b0026012c0a38037003a005c02a831301be1f044a48be3008e1f6455f8059808e082c2ca805904aa006439981d327d616a4824800c80b31654023820b04aa195c3de81cb08c233f4385404b806e025c00b8013001600dc189864f003a1ef402580a31801012e5dd864f0ef6011c0e58cff225e1c2c02f856d04a9005e64f800b806e002c1058595002e416c59883f700320174399814c80770b6c5f2822e802f082c82d85950ffa011c01d8259014a05ea005c0370ffa004c01f801d01d6002c0bf801701ee037c0e1860100da1fa470285fd029609e451080850266012c452891700b205e41e8874f02ca34a43438d0502c1016609e84231662116c43786991772059c0b080d70caa02f40e6404b802600fc03687e91c0a09e451085fd0ffa1804042881b1e0207440b085f70086012c0bc817717060a8412b811a8097010c598845b17720b0403e804a802f00dc00e80170385002e023835f00160cf418484570f7a072402c81c2802f005c16c8bba8097095c28440179b6e011c0258d650ef6193c5148cc9002d012e5dd9215062209a42918b30806f00c401b8b2f002607ac54b8ac915be0f74025894318d20c7405485970fb208da01bc03100821f4400e8013028e00c411b80b30b2e02a46a287d30e4a0f1453f8abd0fd62afc1ed8036806300c40278b230fba01d42e1802680eb00c428b40599cc20062018c7d1002608dc03a80590b2600c42cb405998be165c82d80c700b101d611b81390e4a1fac004905a80e73de46a9853880130874004806980d205043b64045872e04fa01ac5930976131401a8f79008901b662f860122cd01262c98253099619cc8b34045a0b60c4401d90290fd500d67bc803502da101c0468018806b003c565815880633de4065401382d2004a00ac5fd0166034c2cb401380da004c02280c9002a011c0248e050bfa1f942cc84bb003a1654657825527d5005602280350026032419b861f00da00c411b8e050bfe17f409c81e90b32005425d801d1a92029c06a81490b5a061c27640458026012470285fd0e7e1f94039830126e22eec02280790ffa01d43de80e103320a6c042850900fb23ac2b6807c810b16246ba807d8f021c1a03cc049002601cc3f280be80e7012439f8e05010a004c02487e501a201cc32a817f02321ef202bc30301e62e0c446404982aa004a018c0130fd61c9409c401380da01243fe80570026032401a90f5006238140f48599097600743de81130cb100c601a80c900f21fac13b87468027012402b87fd00620c040098e050bfa033a018c0310092015c3fe807d1c0a0216043811902fd01f63f5859b098a12ec3a38c29010d00c602480570ffa004c70285fd0b22021403e803102fd02163fe830126e21ef40228d8d022101f60238d8d27821ef40398303010a09a2009c04900ae1ff43f5817f002601f2042c2590ade15c49d5404980da01243ee80850206032430f8035053243d404d8101046e38140f48599097600746a48c010fa22cbc0138ad3174a012a042c0850136040411b8e0502fe166425d8c29066e021c0f480f50b5616a405384df0326098a080c0850b2d032e0048f11049d021604280cb02020c043de812f193d04460708fa4819702140808139193e0634065820b00c60c0c0a589550ba2065403986e309b62a942c2800d1bc2169a080c0cb00b301643f5409b822204e2042c01d00d900561818e6104f20844042809b002a0954080412f860217fc11b814b12aa01cc19884a90b4e16ac89a834f002a3582043c33703d20cdc0f781b080db05a4036407981920caa03ac301177601e2036c06d0c3e01d4180812f02aa1f945dd817f00f301e40434155a0fa003a097c06d0c3e01d409c87250fd602fe06882370bfe05fc1808e8117e62a9c07a84df017e029c06a85a8819f1ef40bf861f26e201141808595025e16240708fa51a1e16445228658815702ac09a407580ea058c11b407580da01d4064846b0c3d01d60b4807500da04e402b87eb02fe004e180820b0b2a1ef43a380cf0b2e0ac414f82a5002607243f882d30a9101d60b4807481a70874069406d80da049c10f805701d604cc09e81530092057c09c804702e203248708e050bfa1fa43f28611051605840a282dd006a43d45dd859903a20a6c07b84bb0a5608243a7875b0eb208ec383882b10fe095446389370ade46a4211815482e3087c0af80f9030238143f485b9021a04643de8199036a07bc0b841999d022fcc19b4181843e3a34158406d8ffa013c10f872500da3d240204113822630020bdc59510622cc42a49201243905a6105902e80fb0ac403e81711cdd01f63fe82b1278201f2089cd8d030101d63f5907d18c9015e39f807500ae08640658c3f1fde1fac265851a82231cd439f8fef00ea015c3f5805f00c20cbc75f404984160122080c76d22a10166632813880930404024830106be40bc30f83330662032c03181ef00b1040609e8049020205841c080f919de032430f82a7205e3814195410186be01240808e0506020444065820b00c504462358332820310549b840498092483413e89af027903b630982e4813f0de44a6882f08c6076203ec20b023200ec81781ef066e00c6018801280771d1c0f940318b2a082c2c487ff006203840bd8aa50076027c03e82ab0fd2))) (q (q (ReplayFast.packedGroup 6 0x1c343cb879d048a334c05b88c50a92349411986870caa133c4b3402398ce19846e183c90796037409680988043049c075813d0062036c2718161028a076c16e801710fa08ec1008a29043d005e0ed8c6718d20c7c2c68662800b28b4610804a80030024009803f0016051c0008011005619d406c87fd01de0d6c86b87c112862524634882b008a16f457390f114ce2bb46658b9b093e08046aa400180260024023800b00d64f0c019867500aa08149a189411746051c01f801100560194574822f128631a45768ae718ce34744a5890315ca261c8938047002e00140108023009a053c0d083e90002228418e81d121e202b4017860f0afa1912017c0a90b3e0b9415f82ed10be125c7e88343040204a405b903900b900869a1894d105e252c48189411746011c309819f085e334c32286990f36035c605802080474d0c4a08ba3045e250c5768c671a3a25245f18d9915ca261c2cf80530a5e1c6478c898917ba454c01781d121e20afc25784b10046010c46d84d70d1a0804094809309b607ec839405385f2252c48189491b32062402b802f0c8a016c3d24005a686250c6348c671a3a2534417894917c636644a58941008e14d42e585c90b8e18fc31e85e90312069c000800502ea10bc66981851706014c16a80d7040216ac26f8b311a320032002c8d3010600bc15a884f0d121c3426784d1040212dc002866303a204a404986550466346a032c64f09c6039a02dc47308ea027a02cc069008d012e0ee83e71195005e3ec8ab48027002402380130096016c3248d8b002d012e0058009009600443a5802a8097004c0048047002e016400580090096016a02cc00b0012016c015801100aa1d0c3bd864f09c6036c02c86f50b5603ec6ba841d225e140c08b80c480b7004c0e1800880af183c07640138012002c00980650e960042009c00b00d6004433a93c3002604c403a86491b16127c06084250d5201e49a185bd01222502009c00b001219d49e1836d00aa00ac008801301be4d0c4a0894d174620bc02b849f084a339406b805b076a16f403c405b8746010c7dd81250c5a067405b873b22ee11e202bc0130012002c035804b8056004402a8405060603cc5c1805b1cce02dc006865715962da428c80570f1235d497d80e100dd004e004806b00aa002c9e1867500561dec3a180590096127c1009343174a004a03ccae926fe299a03bcae914ce2bb403b8c4880eb04c436180f120ad01ae0048047001601a63ea88a280cb002c015404598ce2b945448b1714da014458c40098012011402fc7d1009d011600584390fa2002609c8065008a002464a80790c921c94061816f04464f6c3d48cec801300240d7800b0012017c3e9843880bf002c24f404580ca04e4022804f00be01e4020405f808a013c020800982720194392800900ca04e4392806920b62b2c02f806b18aa09fc0d592a680d7416c1ea827900ea1faa02fc72500d2416c02f81c704f2088c650404580fa16f409c8065008a01e40058abb002200ac06c837b00d6068a03ec13900ca011403c800b156a01f4008802b01b20dec746821a80fb274411f837a80f31c940348079001308c400440798f160c2482d83d307ae115413c800d00c608ac12582ae80bf017c12780758496018a022c00b087219d402280738fa6127a022c00b278610e4218800b0872529409c806500e6051c3928069001600ac1e2859f0872449c0088795130e2b945738a9d15d2085c5418943128225346338c6912c22e8c417822f068221bc8ac80450fde1d3c3b1816f048a0c44049808b05e6048c04a815107b62f42022c94d105e182c30b86150c32011411e852f0b86218482d80e3038e2b2c1118092808b185c30c804480e71c9403484051e922f4c12582311ea501b61bd849e80cb02ac0058065087101ae13d8150808b01ac04088950089019666e85bd0016224a02fc23105710176021856880b3138c4bb405183b60332025c6a91b92037a022c47b05c211e2018c13d06ee066c0c5803101f100de1728297031210dc25a8dc2806301140b0401386da37c2005c037008e00c4005813d00261ff410f872b0c9213240288703170603f48fb80290f0609343f9874f00b204cc025801680b347dc1144037801600dc39586491afa04e201bc0ab0063002c0098147006200fc01b84c923ee1ff456a8ad916ee017401481d100b101760098147006e002c01887fd15b247dc56a8b7712922f8c3588ad705523544a5684cf003a49fc5ac85ab16f203d42ff84fe806f004c018803f0fda051c0058037099247dc3fe805d0e56192401480fd00a202240e887030f821d3c5c18943129225340ba8c691b3220ac4178c0d19962afc55d8ac314c60b74623901d047615f4103820904c20a4a02ec00b00621ff48fb8037002600fc0a382a900ba00747a28b59015238143a0816b00be0f7418e826d18d21ac446189b080bf2afc5608a6325162a6202ec2a923ee2b0c5998a7507ba1ad47a88ad080b3250c6348f51063d012e184922f06b900de00580310026051c01b85ff0bfa1fa400e803f1e8a1654598819700e500de5ac800a8063002c00981390e6a00c4264810f09560a040f8837b296d005e3ec807a801700dc00b800b00ca01ea00bc037008e1f6400980370016051c0258017193e015406f87c112922f8c55f801d1f1e) (ReplayFast.packedGroup 6 0xe0008005006a002c00680b10482444c0f0810503da02ec26080030039003601a80370017002c9db801300161f44002800d00da001401a87d10016004c01f801b12ca00b400082870b7a34945748aeb03be35447cb802a805b1cac324803d005a4b7c1bd8212803700fc009800b0fa200d40028001001a00e41bd92df14fe298c15689dd12922f8c00d87cf008a50ac9f8872b008501163ab87ef084606ec10091eb2889010e1c981b30a6e112411384bd0185004e01f800b0072004c01a800500564f0c2de86a100ed00e600992dd000200fc0058038807f4e44009c0050fa200f40058035002601b201ec72b000200840eb8231007d004e3248001041e1b74009400b8fa208dc002800b006a02cc11b8048801708dc000800b1ede30b4265821d007900b6000820f0dba010c116867b023a12f4a46400d8002233c184802d0276050461f818f03ae09241388275001a050c26c82648027075c0094035806a004201fc649051208ac135403b8042092c01d4035800a1f4411b81fe8027091c7b7400b8c921cac07e40058002002c002803500264fca01ac551001700040058005006a0784072801d1e0a011201ac001000a002c0f08035007e0c042ad802d193d00fe01a8001000a002c207803f000207840f2840f26e2444c18080710f7a38343a386590c62433a01fc6d1036d00d60058035000a00040f091130602103c48c861f173a003c01f855b008e07a414285412325011e2ad80bb03f21954030870904be088a022c27b049a023a01fc0e5000100d6002800b002200040f0911304164a6c0ad402d80021104837402585f60072005c0250016327a00dc60b1dfa506a005c00b00360012012c00b000a0004012802d06f60bec015402d804a0014005801b093d0096019800a80370004009c97f0039002e008800b03cd00264678f790011002e6a2800500020ffc22088cf1ef206b4004801306be002c83a8e05031e0cac3a34013800a00044678f790012403c0d686b716e2250c4a48c671b32004c01a81fd0b863fac52a4013800211041ff8391004a41d424a875f1c0a0b54731818e80130c2400088cf08820ffc49c8e611c0a003c2cd84bb026d00160098001005a001496e800500e600cc0094005800a54740098001005a00140098b1d000200740d49518800b001493680050026000401f802d0d6e000493d894318ce006c02285bd0011011600083ff006a1f4411b87eb0f9e1c346368a8e807f004c000802d000a04845b8894112c2403c00087d1007200041ff8237022a1fac2118e0d04a2164c27a84bb0622518201cc5bd04690016009900f00021f440148039007616f4002403b973a0004327818f036608c41448062807300041ff80b8806f00b4000403382e60002009c55103ce004c55185c31485004e00880131d922dc44a08961006650d408a843b296100ce019900f0f9e320201ac7cf14e500ce0178010806300041ff83030042092c118806304f239845e98483180500be3e88029846e0082009c0130021008e010800107fe092c1188b9d00c609e417794d30579008600083ff0fd6003c157822304561bdc188828320dd007e32786930f7a13a40ab4013803a005c3e882370026351200bc001041604641ce4013806a165a005d47d039d00265738aeb150608d48c64005953a2ba47ab87d318922ad411a8a66800300243fe80010012011c0058005002200ac1ad80ef1966005c39586490025005e10f800500020024023800b00d61cac3248017002200ac06c80ef002716ac26d809d09be37a40e281bd050a00a429f8254800b00040048013007e011c0058021027a049c099802b003e01ec1ee81c30e56192400280f71dce058436e8ced0cf64f6c6d584c70b2a095200fc00b001200ac0088001008e007c0b140218012011c00580210fb2127a010c0010012002c008802b00b2007e39586490466152452940178002004c004872b0ef600e477f4005800200243bd8f7080030024009800b00021ff40af810b0b6216fc015801101d604f401f81270042037c00b887d000a32cc07781610316076c16e823b04020702002c8fd118603dc02385e502a600fc0998121000a068405a83e91e4211f444f882d02ba163c2e6812b096619143ce879b01fd0016002803b126a245c47e88a5008e17940a9802305f2007c30787590c8a1a1c3d28473099e351c1a04023922e23f446188a50bca184c0cf842f19a619141a0879b0f3a05f406e868701fe0f2424e890910ae173a00fc5e5006e0be41728297057e24444138189086e217c41684b50a76163c28780af1fa2028200bc0f702be042c0158011027a00fc6338017196601440b0401781ee00fc6338a2d18d223bc08580470bca054c09981210faa00ec09a80171e421f640b0807b008600bc47f8901120e229c6928d99105e008c01b875917ba1a1c45c8f1909a2007c2c7865d063d008e6348f2110da1794309842f0046334c1a0833f086e1e640be80dd041a0bac343849d0b9d00be023803f0fb231a4790803b18ce28b443685e5005e00dc17c85530c1e1d643228b3100660c7405783c90e3210dc43280308067067401f83db08ea11c449c87a5016e24dc2a488a704fe1a641ea80d71762047a018c8cb063a0754033801f0a22173a017cc691e42011c2f281750c26067c5c186450046)) (q (ReplayFast.packedGroup 4 0x2400580010606004401080310fca075c125839f200e07a40238cb08023003400087ff00bd003e002800e801300043ff800d009e0024005800f005e0642004c0010ffe00ac000800f10160022007c0ab001b0004405800280170004405800300160014027400b800606fc001800103720004006800b00fe1f4411b8029002a003a005c00b02fd0036001815f001604342d8810a8017000440580010016103c00680170416444c9b8929b00310036000800b01ca0042005c0010ffe000c02781bf00130024001800b009e06443e8803c8013002c001815f001a00240858003000206444bf80e8801300340058003000206a40048190801b000c084800b02c203ac0ed804f024e1f74090813303220dec006810b002603dc104829118f2533c48b40138006013c00581910fa200ea006c003026603ac0b08109024e00040d4801f01ee1d5c083400b8006013c3e880230081000e00087ff000500163ff80008007000c21c80030002002c207800504722972005c00b0206000c3ee8439001a4c3c013801c801b0aa40018439001600340018b47165e2a5c000801316821c3c636802514f5004e0008173001500260048000801b000c090800d034a10e45a084af056e164a006c003001a002a007cc2d001d003601984388017000c52e80059f8e) (ReplayFast.packedGroup 1 0x3800900160014000800f1016000c02782030081002e0008009081e002c0078f6f0022075c77c81f50442322a005c00d00021ffc0278041001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h58 h59 h61 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3295 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3982,Z898,Z898⟩,Z1512,(R Z2376 u112 112)⟩,⟨⟨Z315,Z3512,Z315,Z315⟩,⟨Z1048,Z4050,Z1048,Z1048⟩,Z1618,(R Z2592 u122 122)⟩,⟨⟨Z526,Z3761,Z526,Z526⟩,⟨(R u121 Z1246 121),Z4129,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R u100 Z1846 100) u108 108),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3911,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R Z2033 u36 36),Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,(R Z4000 u112 112),Z935,Z935⟩,Z1533,Z2419⟩,⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4068,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2643⟩,⟨⟨(R Z576 u108 108),Z3801,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4145 u112 112),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1889,Z2778⟩,⟨⟨Z755,Z3930,Z755,Z755⟩,Z1414,Z2188,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3376,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z976,Z4016,Z976,Z976⟩,Z1561,Z2450⟩,⟨⟨Z454,Z3614,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4085,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2675⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,⟨(R (R Z1345 u25 25) u59 59),Z4161,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1940 70),Z2797⟩,⟨⟨(R u65 Z826 65),Z3948,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1457,(R u44 Z2239 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3427,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,Z1581,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z493,Z3663,Z493,Z493⟩,⟨Z1186,Z4113,Z1186,Z1186⟩,(R u100 Z1778 100),Z2691⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1376,(R u7 Z1978 7),Z2819⟩,⟨⟨Z870,Z3966,Z870,Z870⟩,Z1485,(R (R Z2328 u105 105) u125 125),(R u61 Z3168 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3303 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3986,Z907,Z907⟩,Z1517,(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4055 u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 Z1623 128),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u44 Z534 44),Z3775,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u121 Z1255 121),Z4133,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R u100 Z1850 100) u108 108),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3918,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1402,(R Z2061 u112 112),Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3333,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z4004,Z945,Z945⟩,Z1537,Z2424⟩,⟨⟨Z421,Z3577,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4072,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),Z2647⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,⟨Z1303,Z4149,Z1303,Z1303⟩,(R Z1900 u69 69),Z2783⟩,⟨⟨Z771,Z3935,Z771,Z771⟩,Z1418,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z4021,Z981,Z981⟩,Z1565,(R u121 Z2519 121)⟩,⟨⟨Z463,Z3619,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4089,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1733 100),(R u100 Z2679 100)⟩,⟨⟨(R Z630 u69 69),Z3862,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1350,Z4165,Z1350,Z1350⟩,(R u70 Z1947 70),Z2803⟩,⟨⟨(R u65 Z834 65),Z3952,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1465,(R u61 Z2284 61),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4038,Z1004,Z1004⟩,Z1585,Z2570⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨Z1194,Z4117,Z1194,Z1194⟩,Z1786,Z2700⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u71 Z1993 71),Z2833⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1493,Z2333,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3312 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z919,Z3990,Z919,Z919⟩,Z1522,Z2385⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3546,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1631 128),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z555,Z3782,Z555,Z555⟩,⟨(R u121 Z1261 121),Z4137,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1863,Z2755⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1406,Z2161,Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3341,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z4008,Z950,Z950⟩,Z1541,(R Z2430 u112 112)⟩,⟨⟨Z433,Z3598,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4076,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,Z2652⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1317 u122 122),Z4153,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1912 6),Z2787⟩,⟨⟨(R Z790 u112 112),Z3940,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1422,(R u44 Z2224 44),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4025,Z992,Z992⟩,Z1570,(R u121 Z2528 121)⟩,⟨⟨Z471,Z3632,Z471,Z471⟩,⟨(R u71 Z1156 71),(R Z4094 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1758,(R u100 Z2683 100)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1360,Z1952,Z2807⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R Z1476 u125 125),Z2304,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,Z1590,Z2577⟩,⟨⟨Z512,Z3713,Z512,Z512⟩,⟨Z1202,Z4121,Z1202,Z1202⟩,(R u100 Z1828 100),Z2730⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1384,(R u71 Z2000 71),Z2837⟩,⟨⟨Z884,Z3974,Z884,Z884⟩,Z1499,Z2345,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 (R Z3316 u112 112) 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3996,Z928,Z928⟩,Z1528,Z2392⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3564,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),Z2636⟩,⟨⟨Z564,Z3787,Z564,Z564⟩,⟨Z1286,(R Z4141 u112 112),Z1286,Z1286⟩,Z1881,Z2765⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3359,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z4012,Z972,Z972⟩,Z1546,(R u44 Z2440 44)⟩,⟨⟨Z448,Z3610,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4081,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1720 100),Z2660⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,⟨(R Z1321 u122 122),Z4157,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1925 6),Z2792⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1427,(R u44 Z2230 44),Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3413,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z996,Z4029,Z996,Z996⟩,Z1575,Z2537⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,⟨Z1174,Z4098,Z1174,Z1174⟩,(R u100 Z1773 100),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1372 u123 123),(R u7 Z1968 7),Z2812⟩,⟨⟨Z858,Z3962,Z858,Z858⟩,(R Z1480 u125 125),(R (R Z2323 u105 105) u125 125),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4046,Z1039,Z1039⟩,(R Z1610 u64 64),Z2586⟩,⟨⟨Z521,Z3735,Z521,Z521⟩,⟨Z1212,Z4125,Z1212,Z1212⟩,(R u100 Z1835 100),Z2738⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1388,Z2005,Z2841⟩,⟨⟨Z894,Z3978,Z894,Z894⟩,Z1508,Z2363,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3297 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z3983,Z902,Z902⟩,Z1513,(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3515,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1620 128),(R Z2593 u122 122)⟩,⟨⟨Z527,Z3762,Z527,Z527⟩,⟨(R u121 Z1249 121),Z4130,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R u100 Z1847 100) u108 108),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3912,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u100 Z2038 100),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4001,Z937,Z937⟩,Z1534,Z2420⟩,⟨⟨(R u65 Z408 65),Z3572,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),(R Z4069 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R Z2644 u123 123)⟩,⟨⟨(R Z577 u108 108),Z3803,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1295 u58 58),(R Z4146 u112 112),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,Z2780⟩,⟨⟨Z758,Z3932,Z758,Z758⟩,Z1415,(R (R Z2196 u41 41) u59 59),Z2882⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3378,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z977,Z4017,Z977,Z977⟩,Z1562,(R u44 Z2453 44)⟩,⟨⟨Z457,Z3615,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4086,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,(R u100 Z2676 100)⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,⟨(R (R Z1346 u25 25) u59 59),Z4162,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1941 70),Z2800⟩,⟨⟨(R u65 Z828 65),Z3949,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1459,(R u44 Z2242 44),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3437,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,Z1582,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z496,Z3674,Z496,Z496⟩,⟨Z1190,Z4114,Z1190,Z1190⟩,(R u100 Z1780 100),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1377,Z1979,Z2823⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,Z1487,Z2329,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3305 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z3987,Z911,Z911⟩,Z1518,Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,(R u128 Z1626 128),(R Z2617 u49 49)⟩,⟨⟨(R u44 Z540 44),Z3776,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1257 121),Z4134,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R u100 Z1851 100) u108 108),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1403,Z2117,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3335,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z4005,Z947,Z947⟩,Z1538,Z2425⟩,⟨⟨Z424,Z3578,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4073,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2648⟩,⟨⟨Z587,Z3817,Z587,Z587⟩,⟨Z1306,Z4150,Z1306,Z1306⟩,(R Z1901 u69 69),Z2784⟩,⟨⟨Z777,Z3936,Z777,Z777⟩,Z1419,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2892⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z4022,Z985,Z985⟩,Z1566,(R u121 Z2522 121)⟩,⟨⟨Z466,Z3620,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4091,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2680⟩,⟨⟨(R Z631 u69 69),Z3863,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1351,Z4166,Z1351,Z1351⟩,(R u70 Z1949 70),Z2804⟩,⟨⟨(R u65 Z835 65),Z3953,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1466,(R u61 Z2286 61),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3456,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),Z4039,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2571⟩,⟨⟨Z506,Z3691,Z506,Z506⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,Z1789,(R u61 Z2702 61)⟩,⟨⟨(R u70 Z674 70),Z3896,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1381,(R u71 Z1994 71),Z2834⟩,⟨⟨Z878,Z3971,Z878,Z878⟩,Z1494,Z2335,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3313 u112 112) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3993,Z921,Z921⟩,Z1523,Z2386⟩,⟨⟨Z368,Z3547,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1633 128),Z2621⟩,⟨⟨Z556,Z3783,Z556,Z556⟩,⟨Z1263,Z4138,Z1263,Z1263⟩,(R Z1874 u5 5),Z2757⟩,⟨⟨(R u71 Z727 71),(R Z3923 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1407,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4009,Z951,Z951⟩,Z1543,(R Z2431 u112 112)⟩,⟨⟨Z437,Z3599,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4077,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,Z2654⟩,⟨⟨Z609,Z3826,Z609,Z609⟩,⟨(R Z1318 u122 122),Z4154,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2788⟩,⟨⟨(R Z791 u112 112),Z3941,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1423,(R u44 Z2226 44),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3401,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z4026,Z993,Z993⟩,Z1571,(R u121 Z2529 121)⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨Z1158,Z4095,Z1158,Z1158⟩,Z1760,Z2684⟩,⟨⟨(R u6 Z644 6),Z3867,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,Z1958,Z2808⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,(R Z1477 u125 125),Z2306,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4043,Z1034,Z1034⟩,Z1595,Z2579⟩,⟨⟨Z513,Z3721,Z513,Z513⟩,⟨Z1204,Z4122,Z1204,Z1204⟩,(R u100 Z1829 100),Z2732⟩,⟨⟨Z682,Z3901,Z682,Z682⟩,Z1385,(R u71 Z2002 71),Z2838⟩,⟨⟨Z886,Z3975,Z886,Z886⟩,Z1500,Z2360,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z929,Z3997,Z929,Z929⟩,Z1529,Z2393⟩,⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4064,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2639⟩,⟨⟨Z567,Z3789,Z567,Z567⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4142 u112 112),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1883,Z2766⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,Z1411,(R (R Z2168 u105 105) u122 122),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z4013,Z973,Z973⟩,Z1547,Z2444⟩,⟨⟨Z450,Z3611,Z450,Z450⟩,⟨(R u7 Z1129 7),(R Z4082 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1721 100),Z2662⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,⟨Z1322,Z4158,Z1322,Z1322⟩,Z1926,Z2793⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1428,(R u44 Z2233 44),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3415,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z997,Z4030,Z997,Z997⟩,Z1576,Z2541⟩,⟨⟨Z484,Z3645,Z484,Z484⟩,⟨Z1178,Z4099,Z1178,Z1178⟩,(R u100 Z1774 100),Z2688⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1373 u123 123),(R u7 Z1973 7),Z2813⟩,⟨⟨Z860,(R Z3963 u112 112),Z860,Z860⟩,Z1481,(R (R Z2325 u105 105) u125 125),(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3508,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4047,Z1041,Z1041⟩,(R Z1612 u64 64),(R Z2588 u122 122)⟩,⟨⟨Z522,Z3756,Z522,Z522⟩,⟨Z1213,Z4126,Z1213,Z1213⟩,(R u100 Z1837 100),Z2739⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,Z2011,Z2843⟩,⟨⟨Z895,Z3979,Z895,Z895⟩,Z1509,Z2365,(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3299 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3984,Z903,Z903⟩,Z1514,(R Z2378 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1621,Z2594⟩,⟨⟨Z529,Z3763,Z529,Z529⟩,⟨(R u121 Z1251 121),Z4131,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1848 100),Z2749⟩,⟨⟨Z709,Z3914,Z709,Z709⟩,Z1394,(R u100 Z2043 100),Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z939,Z4002,Z939,Z939⟩,Z1535,Z2421⟩,⟨⟨(R u65 Z411 65),Z3574,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4070,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1676 65),(R Z2645 u123 123)⟩,⟨⟨(R Z578 u108 108),Z3810,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1298,Z4147,Z1298,Z1298⟩,Z1892,Z2781⟩,⟨⟨Z761,Z3933,Z761,Z761⟩,Z1416,Z2214,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z188,Z3380,Z188,Z188⟩,⟨Z978,Z4018,Z978,Z978⟩,Z1563,(R Z2459 u64 64)⟩,⟨⟨Z459,Z3616,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4087,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1730 100),Z2677⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1347 u59 59),Z4163,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2801⟩,⟨⟨(R u65 Z830 65),Z3950,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1460,Z2276,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3441,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,Z1583,(R Z2567 u58 58)⟩,⟨⟨Z501,Z3680,Z501,Z501⟩,⟨Z1191,(R Z4115 u112 112),Z1191,Z1191⟩,Z1783,(R u100 Z2693 100)⟩,⟨⟨(R u70 Z668 70),Z3883,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1378,(R u71 Z1988 71),Z2824⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,Z1488,Z2330,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3308 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z3988,Z913,Z913⟩,Z1519,Z2383⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3525,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4057,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1628 128),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z548,Z3778,Z548,Z548⟩,⟨(R u121 Z1258 121),Z4135,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,Z2753⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1404,(R u44 Z2132 44),Z2855⟩⟩,⟨⟨⟨Z88,Z3337,Z88,Z88⟩,⟨Z948,Z4006,Z948,Z948⟩,Z1539,Z2427⟩,⟨⟨Z427,Z3579,Z427,Z427⟩,⟨Z1105,Z4074,Z1105,Z1105⟩,(R Z1687 u105 105),Z2649⟩,⟨⟨Z593,Z3823,Z593,Z593⟩,⟨Z1307,Z4151,Z1307,Z1307⟩,(R Z1902 u69 69),Z2785⟩,⟨⟨(R Z787 u112 112),Z3937,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1420,(R (R Z2221 u108 108) u123 123),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4023,Z986,Z986⟩,Z1567,(R u121 Z2523 121)⟩,⟨⟨Z468,Z3621,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4092,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,(R u100 Z2681 100)⟩,⟨⟨(R Z632 u69 69),Z3864,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1353,Z4167,Z1353,Z1353⟩,(R u70 Z1950 70),Z2805⟩,⟨⟨(R u65 Z837 65),Z3954,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,(R u61 Z2292 61),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3465,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),(R Z4040 u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2573⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,⟨Z1198,Z4119,Z1198,Z1198⟩,Z1798,(R Z2723 u49 49)⟩,⟨⟨(R u70 Z676 70),Z3897,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1382,(R u71 Z1997 71),Z2835⟩,⟨⟨Z880,Z3972,Z880,Z880⟩,Z1496,Z2341,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3314 u112 112) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3994,Z925,Z925⟩,Z1525,Z2388⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,Z2623⟩,⟨⟨Z558,Z3784,Z558,Z558⟩,⟨Z1269,Z4139,Z1269,Z1269⟩,Z1879,Z2758⟩,⟨⟨(R u71 Z729 71),(R Z3924 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1408,(R (R Z2165 u105 105) u108 108),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4010,Z952,Z952⟩,Z1544,(R Z2432 u112 112)⟩,⟨⟨Z440,Z3602,Z440,Z440⟩,⟨(R u7 Z1120 7),Z4079,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,Z2656⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,⟨(R Z1319 u122 122),Z4155,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1923 6),Z2790⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1424,(R u44 Z2227 44),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3403,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z994,Z4027,Z994,Z994⟩,Z1572,(R u121 Z2531 121)⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,⟨Z1163,Z4096,Z1163,Z1163⟩,Z1763,(R u100 Z2685 100)⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1370 u123 123),(R u7 Z1965 7),Z2810⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,(R Z1478 u125 125),Z2311,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4044,Z1035,Z1035⟩,Z1601,Z2580⟩,⟨⟨Z516,Z3722,Z516,Z516⟩,⟨Z1207,Z4123,Z1207,Z1207⟩,(R u100 Z1831 100),Z2733⟩,⟨⟨Z686,Z3902,Z686,Z686⟩,Z1386,(R u71 Z2003 71),Z2839⟩,⟨⟨Z889,Z3976,Z889,Z889⟩,Z1505,Z2361,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3998,Z931,Z931⟩,Z1530,Z2394⟩,⟨⟨(R u65 Z399 65),Z3568,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4066,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),(R Z2641 u123 123)⟩,⟨⟨Z574,Z3791,Z574,Z574⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4143 u112 112),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1884,Z2771⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1412,(R (R Z2169 u108 108) u122 122),Z2875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,Z4014,Z974,Z974⟩,Z1558,(R u44 Z2446 44)⟩,⟨⟨Z451,Z3612,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4083,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1722 100),Z2665⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,⟨(R Z1343 u25 25),Z4159,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1935 70),Z2794⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1449 u25 25),(R u44 Z2235 44),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4031,Z998,Z998⟩,Z1578,Z2560⟩,⟨⟨Z486,Z3651,Z486,Z486⟩,⟨Z1181,Z4100,Z1181,Z1181⟩,(R u100 Z1775 100),(R u100 Z2689 100)⟩,⟨⟨Z656,Z3877,Z656,Z656⟩,(R Z1374 u123 123),(R u7 Z1976 7),Z2814⟩,⟨⟨Z863,(R Z3964 u112 112),Z863,Z863⟩,Z1482,(R Z2326 u125 125),Z3158⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3509,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4048,Z1043,Z1043⟩,(R Z1613 u64 64),(R Z2589 u122 122)⟩,⟨⟨Z524,Z3759,Z524,Z524⟩,⟨Z1214,Z4127,Z1214,Z1214⟩,(R u100 Z1838 100),Z2742⟩,⟨⟨(R u7 Z697 7),Z3908,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,Z2019,Z2844⟩,⟨⟨Z896,Z3980,Z896,Z896⟩,Z1510,Z2372,(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3301 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3985,Z905,Z905⟩,Z1516,(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),Z4054,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 Z1622 128),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u44 Z531 44),Z3764,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1252 121),(R Z4132 u112 112),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R u100 Z1849 100) u108 108),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3917,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u100 Z2049 100),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3331,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z942,Z4003,Z942,Z942⟩,Z1536,Z2422⟩,⟨⟨(R Z417 u105 105),Z3575,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),Z4071,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1679 65),(R Z2646 u123 123)⟩,⟨⟨(R Z579 u108 108),Z3813,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1301,Z4148,Z1301,Z1301⟩,Z1895,Z2782⟩,⟨⟨Z768,Z3934,Z768,Z768⟩,Z1417,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4019,Z979,Z979⟩,Z1564,(R u121 Z2516 121)⟩,⟨⟨Z460,Z3617,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4088,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1731 100),Z2678⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4164,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1946 70),Z2802⟩,⟨⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1462,(R u61 Z2279 61),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4037,Z1003,Z1003⟩,Z1584,Z2568⟩,⟨⟨Z503,Z3686,Z503,Z503⟩,⟨Z1193,Z4116,Z1193,Z1193⟩,Z1784,Z2695⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1379,(R u71 Z1991 71),Z2830⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,Z1492,Z2332,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R Z3311 u112 112) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z3989,Z916,Z916⟩,Z1520,Z2384⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1629 128),(R Z2619 u59 59)⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,⟨(R u121 Z1260 121),Z4136,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1857,Z2754⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1405,(R (R Z2142 u41 41) u58 58),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z4007,Z949,Z949⟩,Z1540,(R Z2429 u112 112)⟩,⟨⟨Z431,Z3591,Z431,Z431⟩,⟨Z1110,Z4075,Z1110,Z1110⟩,Z1693,Z2651⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4152,Z1312,Z1312⟩,Z1905,Z2786⟩,⟨⟨(R Z789 u112 112),Z3938,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1421,(R (R Z2222 u105 105) u123 123),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,(R Z4024 u112 112),Z991,Z991⟩,Z1569,(R u121 Z2525 121)⟩,⟨⟨Z469,Z3623,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4093,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2682⟩,⟨⟨Z633,Z3865,Z633,Z633⟩,Z1354,(R u70 Z1951 70),Z2806⟩,⟨⟨Z840,Z3957,Z840,Z840⟩,Z1471,(R Z2298 u41 41),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z4041,Z1031,Z1031⟩,Z1589,Z2574⟩,⟨⟨Z510,Z3708,Z510,Z510⟩,⟨Z1200,Z4120,Z1200,Z1200⟩,(R u100 Z1826 100),Z2729⟩,⟨⟨(R u70 Z677 70),Z3898,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1383,(R u71 Z1999 71),Z2836⟩,⟨⟨Z882,Z3973,Z882,Z882⟩,Z1497,Z2343,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 (R Z3315 u112 112) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3995,Z926,Z926⟩,Z1526,Z2390⟩,⟨⟨(R u1 Z373 1),Z3563,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,Z2626⟩,⟨⟨Z561,Z3786,Z561,Z561⟩,⟨Z1280,(R Z4140 u112 112),Z1280,Z1280⟩,Z1880,Z2764⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4011,Z958,Z958⟩,Z1545,(R Z2433 u112 112)⟩,⟨⟨Z443,Z3606,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4080,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1715 u36 36),Z2658⟩,⟨⟨Z612,Z3828,Z612,Z612⟩,⟨(R Z1320 u122 122),Z4156,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1924 6),Z2791⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1426,(R u44 Z2229 44),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3410,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z4028,Z995,Z995⟩,Z1573,(R u121 Z2532 121)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨Z1172,Z4097,Z1172,Z1172⟩,(R Z1768 u36 36),Z2686⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1371 u123 123),(R u7 Z1967 7),Z2811⟩,⟨⟨Z856,Z3961,Z856,Z856⟩,(R Z1479 u125 125),Z2317,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3501,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,(R Z1609 u64 64),Z2583⟩,⟨⟨Z519,Z3733,Z519,Z519⟩,⟨Z1210,(R Z4124 u112 112),Z1210,Z1210⟩,(R u100 Z1832 100),Z2736⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1387,(R u71 Z2004 71),Z2840⟩,⟨⟨Z892,Z3977,Z892,Z892⟩,Z1506,Z2362,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z933,(R Z3999 u112 112),Z933,Z933⟩,Z1531,Z2401⟩,⟨⟨(R u65 Z402 65),Z3569,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4067,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1661 u41 41) u49 49),(R Z2642 u123 123)⟩,⟨⟨(R Z575 u108 108),Z3792,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4144 u112 112),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1886,Z2777⟩,⟨⟨Z749,Z3929,Z749,Z749⟩,Z1413,Z2170,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z975,Z4015,Z975,Z975⟩,Z1560,(R u44 Z2448 44)⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4084,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2674⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨(R (R Z1344 u25 25) u59 59),Z4160,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2796⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1456,(R u44 Z2236 44),Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4032,Z999,Z999⟩,Z1579,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z490,Z3661,Z490,Z490⟩,⟨Z1184,Z4101,Z1184,Z1184⟩,(R u100 Z1777 100),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u7 Z1977 7),Z2817⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1483,(R (R Z2327 u105 105) u125 125),(R u61 Z3167 61)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3510,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4049,Z1045,Z1045⟩,(R u128 Z1617 128),(R Z2591 u122 122)⟩,⟨⟨Z525,Z3760,Z525,Z525⟩,⟨Z1215,Z4128,Z1215,Z1215⟩,(R u100 Z1841 100),Z2745⟩,⟨⟨(R u7 Z703 7),Z3910,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,Z2025,Z2845⟩,⟨⟨Z897,Z3981,Z897,Z897⟩,Z1511,Z2374,(R u128 Z3294 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
