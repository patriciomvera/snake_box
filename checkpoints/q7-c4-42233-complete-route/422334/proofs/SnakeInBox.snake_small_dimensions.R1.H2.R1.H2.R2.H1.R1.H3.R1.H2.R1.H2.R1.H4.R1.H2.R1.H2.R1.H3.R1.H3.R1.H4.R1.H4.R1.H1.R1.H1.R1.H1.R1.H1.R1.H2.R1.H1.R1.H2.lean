import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1825122 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (lf 15906349229) (lf 5839151171) (lf 62129856897071)) (node (node (lf 47830836387863) (lf 128655746220096) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 12765570287405265141786) (lf 16980484285)) (node (lf 6375612447) (lf 12953575583) (lf 123710025195679) (lf 3244315)) (node (lf 56627600613411) (lf 12175256455500821782594) (lf 128108608413863) (lf 3539285))) (node (node (node (lf 1679533) (lf 138548666662936) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 120960776315076) (lf 140203773485231)) (node (node (lf 119307280507029) (lf 123159530176596) (lf 119307280507029) (lf 119307280507029)) (lf 103366643761306) (lf 68725718605901) (lf 2089185)) (node (lf 14966841503) (lf 11806208974138999439392) (lf 53332690051153) (lf 3260715)) (node (lf 31339370061861) (lf 7315529805) (lf 1925227) (lf 3375457))) (node (node (node (lf 3422740499) (lf 102266661453876) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 119311441649815) (lf 13577312604388730732592)) (node (node (lf 102814874558611) (lf 125358956118106) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311901) (lf 121510733455517) (lf 3326211)) (node (lf 2886000675) (lf 1663171) (lf 1925349) (lf 3506491)) (node (lf 1400875) (lf 5436465223) (lf 68726792478821) (lf 3359083))) (node (node (node (lf 10182981046451145187346) (lf 117660227125306) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 93091568007182266614972436) (lf 15101272279) (lf 7852564565)) (node (node (lf 4093878293) (lf 139653278580836) (lf 4093878293) (lf 4093878293)) (lf 7084401006900703232156) (lf 53332690034719) (lf 3162383)) (node (lf 55528894308389) (lf 56630687883331) (lf 15638241445) (lf 3211591)) (node (lf 1417261) (lf 16040845519) (lf 139104127639725) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 102157552558725185994768402) (lf 61030076833871)) (node (node (lf 10268893331) (lf 1736788) (lf 10268893331) (lf 10268893331)) (lf 34638710399003) (lf 122610245001371) (lf 69826438225983)) (node (lf 4228112407) (lf 17114325179) (lf 140202699612375) (lf 3178785)) (node (lf 1324114368627269666) (lf 120410282221763) (lf 1908841) (lf 3473751))) (node (node (node (lf 647215) (lf 105564391079976) (lf 647215) (lf 647215)) (lf 12819226791) (lf 990910679573102740) (lf 9372026984762366017710)) (node (node (lf 972865490711134356) (lf 131955623329876) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738222026797) (lf 53332555767837) (lf 2072769)) (node (lf 35736342732825) (lf 12953559201) (lf 12986944728738600517712) (lf 3211569)) (node (lf 57727112224777) (lf 14027432139) (lf 1630363545496281130) (lf 3490145))) (node (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 122060220711062) (lf 16175145137)) (node (node (lf 120409073901723) (lf 138553095848026) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 123709890928797) (lf 3482023)) (node (lf 11476967587) (lf 55531042086981) (lf 1892547) (lf 3277119)) (node (lf 58827831861283) (lf 6375989323) (lf 68727060930661) (lf 3506539))) (node (node (node (lf 117108525670547) (lf 126456320278586) (lf 117108525670547) (lf 117108525670547)) (lf 12617949348) (lf 14564368537) (lf 8523800663)) (node (node (lf 10537361557) (lf 139653412798566) (lf 10537361557) (lf 10537361557)) (lf 9298023808193998979228) (lf 69825498701903) (lf 3326223)) (node (lf 99517145063587) (lf 118211393151171) (lf 130307497435301) (lf 3195211)) (node (lf 7315267629) (lf 62128917192781) (lf 139104127590573) (lf 3219847)))) (node (node (node (node (lf 17717067785) (lf 116558433779736) (lf 17717067785) (lf 17717067785)) (lf 4228243499) (lf 102762974726248130400632900) (lf 69826438291535)) (node (node (lf 14429642899) (lf 1867876) (lf 14429642899) (lf 14429642899)) (lf 11584834533905444192282) (lf 120960977551514) (lf 1720444884026638398)) (node (lf 10805829783) (lf 17114325151) (lf 140202699579599) (lf 3309861)) (node (lf 15503532199) (lf 129207314768067) (lf 62129454227497) (lf 3359067))) (node (node (node (lf 1695919) (lf 119858042454056) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 52232641470487) (lf 62129856946281)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 68725718556701) (lf 1144052859925168320)) (node (lf 10625612834976808796184) (lf 5570601027) (lf 12986944727638820388896) (lf 3391797)) (node (lf 97318121824421) (lf 14027432133) (lf 16040943819) (lf 3391845))) (node (node (node (lf 29138736029715) (lf 126455917625396) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 53332287348761) (lf 958515)) (node (node (lf 981886983818403986) (lf 128657893703776) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3211529)) (node (lf 1400995) (lf 125908377182403) (lf 1053968771944300706) (lf 3440961)) (node (lf 129204361732267) (lf 7449862223) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 52233044189259) (lf 2072701)) (node (node (lf 12684894365) (lf 138554572243056) (lf 12684894365) (lf 12684894365)) (lf 69823350956091) (lf 69825364451407) (lf 3227925)) (node (lf 125905692598437) (lf 126457663250626) (lf 13208400242012188368966) (lf 3211601)) (node (lf 11611234469) (lf 1080987069898670284) (lf 9298240007367613317292) (lf 3441021)))) (node (node (node (node (lf 630829) (lf 125354526933016) (lf 630829) (lf 630829)) (lf 91277957943850287122169894) (lf 121510599237829) (lf 132507192058063)) (node (node (lf 18143619768341) (lf 2064508) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 68725987057755) (lf 17114587327)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 9371954918371161194654) (lf 3457321)) (node (lf 1035923583082487970) (lf 5167996997) (lf 16175145189) (lf 3277149))) (node (node (node (lf 1812111379) (lf 128654135607336) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 103367511432038939215052822) (lf 13577312605488510992464)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 35738221977645) (lf 139103322218715) (lf 3219847)) (node (lf 1008911880453079196) (lf 13624713411) (lf 15101305049) (lf 3522869)) (node (lf 792726454291169416) (lf 15906611405) (lf 1941613) (lf 3359079))) (node (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 1549291054346977304) (lf 1666396741098422322)) (node (node (lf 6241361947) (lf 126459138850916) (lf 6241361947) (lf 6241361947)) (lf 106115557138605) (lf 1826911) (lf 3244301)) (node (lf 29140078338083) (lf 125358554259650) (lf 13134568226422339960868) (lf 3178821)) (node (lf 129205167022243) (lf 14966972619) (lf 132507057873101) (lf 3482023))) (node (node (node (lf 954862087519248530) (lf 119859653066816) (lf 954862087519248530) (lf 954862087519248530)) (lf 1360022) (lf 52232909840411) (lf 1711436585126035516)) (node (lf 14832607389) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3424537)) (node (lf 1026915284316102818) (lf 58829040083011) (lf 13208400242012120989734) (lf 3391829)) (node (lf 12685025453) (lf 6107603027) (lf 62129856929871) (lf 3359103))))) (node (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 5839151123) (lf 69826572574799)) (node (node (lf 47830836371475) (lf 131954281152576) (lf 47830836371475) (lf 47830836371475)) (lf 31339638497305) (lf 122610379350219) (lf 16980353213)) (node (lf 2080595991) (lf 17114341567) (lf 123710025162959) (lf 3277083)) (node (lf 56628003282983) (lf 12175328513094859710530) (lf 15503777959) (lf 3359063))) (node (node (node (lf 13691617436) (lf 139648178307096) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 120960776315028) (lf 140203773452495)) (node (node (lf 119307280507017) (lf 125358553464916) (lf 119307280507017) (lf 119307280507017)) (lf 104466155389082) (lf 68725718605853) (lf 2089153)) (node (lf 1318945) (lf 12953575613) (lf 53332690018385) (lf 3309867)) (node (lf 26940786647049) (lf 6241755205) (lf 61030211084363) (lf 3408225))) (node (node (node (lf 3422773267) (lf 105565196386356) (lf 3422773267) (lf 3422773267)) (lf 864788446912544936) (lf 122060287959238) (lf 16175194289)) (node (node (lf 120407060603027) (lf 126458467762266) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810925) (lf 139103053766861) (lf 3350935)) (node (lf 3422871587) (lf 1613893) (lf 1876163) (lf 3522875)) (node (lf 32438613270563) (lf 6376005711) (lf 59930565189709) (lf 3391851))) (node (node (node (lf 99516071190675) (lf 119859250413626) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025196665124454420) (lf 123709622509721) (lf 7852564533)) (node (node (lf 6241361941) (lf 128658296356966) (lf 6241361941) (lf 6241361941)) (lf 9298023808194401697964) (lf 53332690001999) (lf 3211535)) (node (lf 55528894341157) (lf 56630687948871) (lf 15906676933) (lf 3227975)) (node (lf 3288703019) (lf 8781650092566125297862) (lf 132507057823949) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 102264782405656) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 1744981) (lf 61030076833839)) (node (node (lf 10671562903) (lf 1753174) (lf 10671562903) (lf 10671562903)) (lf 11584834534455804051498) (lf 122060556427466) (lf 1720444884563640414)) (node (lf 6375858207) (lf 140200551866543) (lf 122610245099679) (lf 3211553)) (node (lf 11342766243) (lf 129207314784459) (lf 62129454243941) (lf 3490135))) (node (node (node (lf 148439304618014) (lf 1376296) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 972861642219094152) (lf 138552693194836) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222026781) (lf 68725987057741) (lf 1974497)) (node (lf 53328528777241) (lf 869299194305052832) (lf 12986944728738600517664) (lf 3227955)) (node (lf 57728186064937) (lf 13758980293) (lf 1630363545428901930) (lf 3514795))) (node (node (node (lf 10403111059) (lf 119858847760436) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 1777753) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 139652607492186) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187757) (lf 139103053717709) (lf 3514795)) (node (lf 1351843) (lf 1459212463857246274) (lf 1892515) (lf 3350935)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 62129722662989) (lf 3539307))) (node (node (node (lf 117110136283283) (lf 128655343566906) (lf 117110136283283) (lf 117110136283283)) (lf 12617949332) (lf 15101272217) (lf 7986798679)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 69825498701855) (lf 3490067)) (node (lf 99517413499043) (lf 127008023044291) (lf 1062977070777794724) (lf 3244363)) (node (lf 4094009381) (lf 1513262256791076940) (lf 9298240007368016167116) (lf 3375485)))) (node (node (node (node (lf 1245321) (lf 117657945423896) (lf 1245321) (lf 1245321)) (lf 7449468971) (lf 102762974726248130400632852) (lf 69826438291503)) (node (node (lf 14429708439) (lf 1884262) (lf 14429708439) (lf 14429708439)) (lf 105016045559979) (lf 122060489179290) (lf 14093884494345342271550)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 140202699579551) (lf 3211559)) (node (lf 11745419427) (lf 1053955576194228418) (lf 15638257893) (lf 3391835))) (node (node (node (lf 13825851550) (lf 123156577386536) (lf 13825851550) (lf 13825851550)) (lf 62126769446959) (lf 103367511432038939215151174) (lf 62129856946257)) (node (node (lf 50029725442067) (lf 125358687682646) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 10625756950164884652056) (lf 5033746499) (lf 15101321437) (lf 3424565)) (node (lf 128104447402149) (lf 14832771277) (lf 16040943787) (lf 3424613))) (node (node (node (lf 46730922074131) (lf 128654940913716) (lf 46730922074131) (lf 46730922074131)) (lf 11289668610479358230546) (lf 53332287332377) (lf 974931)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3227913)) (node (lf 1351717) (lf 125908377247941) (lf 1876069) (lf 3473729)) (node (lf 102815948431523) (lf 14027448523) (lf 68726792429645) (lf 3408241))) (node (node (node (lf 117110136348821) (lf 1572928) (lf 117110136348821) (lf 117110136348821)) (lf 12819161239) (lf 52233044189211) (lf 1711436585663037532)) (node (node (lf 14832378013) (lf 139654083887216) (lf 14832378013) (lf 14832378013)) (lf 69823350956079) (lf 69825364451359) (lf 3277077)) (node (lf 125906229469349) (lf 126458200121538) (lf 13208400242012188368934) (lf 3342673)) (node (lf 12684992683) (lf 131956429430990) (lf 1957999) (lf 3473789)))) (node (node (node (node (lf 147339658756124) (lf 126454038577176) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 121510599237781) (lf 132507192058031)) (node (node (lf 84628054252200188107210772) (lf 2080894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 104466222637226) (lf 53332555816989) (lf 140203706269886)) (node (lf 14966579355) (lf 11806208975238779568160) (lf 9371954918371161129118) (lf 3162411)) (node (lf 1384489) (lf 7315497035) (lf 15638241449) (lf 3342685))) (node (node (node (lf 3422724115) (lf 131952670539816) (lf 3422724115) (lf 3422724115)) (lf 11215908654132681343016) (lf 103367511432038389123694614) (lf 13577312605488510992432)) (node (node (lf 10404224882845128286226) (lf 138552827412566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 123709890977949) (lf 3227907)) (node (lf 1335331) (lf 1614019) (lf 15101305041) (lf 3359035)) (node (lf 1044928033423917192) (lf 8707854109071898132676) (lf 62129722712165) (lf 3408231))) (node (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (lf 93089501971846011145191444) (lf 123709622509781) (lf 8389566565)) (node (node (lf 2214830101) (lf 128658162139236) (lf 2214830101) (lf 2214830101)) (lf 106115557138589) (lf 53332690034775) (lf 3260685)) (node (lf 55528894275619) (lf 1026937276964839618) (lf 13134604255219358924836) (lf 3195205)) (node (lf 837765199746654370) (lf 16040714443) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 954862087519273109) (lf 123158187999296) (lf 954862087519273109) (lf 954862087519273109)) (lf 12752044182) (lf 12765570287955625001034) (lf 14020088509751603462204)) (node (lf 2214846491) (lf 11732417495893935505438) (lf 123710025195735) (lf 3490073)) (node (lf 1026919682362613922) (lf 58829979623499) (lf 16040927463) (lf 3424597)) (node (lf 15906250925) (lf 5704933443) (lf 62129856929839) (lf 3383707))))) (node (node (node (node (node (lf 141841429446674) (lf 3539327) (lf 141841429446674) (lf 141841429446674)) (lf 1433647) (lf 6107586627) (lf 69826572574767)) (node (node (lf 1252017190694215698) (lf 138551351017536) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 35737953443865) (lf 122610379350171) (lf 139104060407996)) (node (lf 4228112411) (lf 12819325103) (lf 123710025162911) (lf 3490077)) (node (lf 56628003266595) (lf 120410416455883) (lf 131407143297191) (lf 3408215))) (node (node (node (lf 385055) (lf 98967321215016) (lf 385055) (lf 385055)) (lf 12819226795) (lf 118761551593620) (lf 140203773452463)) (node (node (lf 119307280490633) (lf 126458065109076) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 53332555767885) (lf 2072817)) (node (lf 53328528793625) (lf 12953575601) (lf 53332689952801) (lf 3457327)) (node (lf 57727649128485) (lf 7315497029) (lf 61030211084331) (lf 3440993))) (node (node (node (lf 82814444134824463330082835) (lf 1474612) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1080969475564880044) (lf 122060287959190) (lf 16175177961)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 139103053766813) (lf 3416479)) (node (lf 3422904355) (lf 46734412128323) (lf 1876131) (lf 3277117)) (node (lf 58827831877675) (lf 7449747535) (lf 59930565189677) (lf 3441003))) (node (node (node (lf 117108257235091) (lf 123157785346106) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593222676) (lf 14564384921) (lf 7852433461)) (node (node (lf 6241624093) (lf 131956831289446) (lf 6241624093) (lf 6241624093)) (lf 9298023808194401697948) (lf 69825498701911) (lf 3244303)) (node (lf 10773132750418941878306) (lf 1468220762757849154) (lf 15369543845) (lf 3342663)) (node (lf 3020251173) (lf 1712209) (lf 132507057823917) (lf 3449251)))) (node (node (node (node (lf 13020446866) (lf 105563317338136) (lf 13020446866) (lf 13020446866)) (lf 7449485359) (lf 48933972369429) (lf 69826438324303)) (node (node (lf 14429659287) (lf 1785946) (lf 14429659287) (lf 14429659287)) (lf 11584834534455804051482) (lf 122060556427418) (lf 1720444884563640382)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 140202699612367) (lf 3277089)) (node (lf 127004935774371) (lf 120410416439491) (lf 57731273498665) (lf 3178841))) (node (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 52232775721043) (lf 9372026984762365821102)) (node (node (lf 972865490711134344) (lf 139652204838996) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723839311931) (lf 68725987057693) (lf 1974465)) (node (lf 53330676293661) (lf 4765294659) (lf 12986944728738600452128) (lf 3277107)) (node (lf 89464347826477860678582308) (lf 14832738507) (lf 15906726059) (lf 3539297))) (node (node (node (lf 84672462880915) (lf 123157382692916) (lf 84672462880915) (lf 84672462880915)) (lf 3557187603) (lf 53332287348821) (lf 974965)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187741) (lf 139103053717661) (lf 3547567)) (node (lf 11476983971) (lf 1459221259950268482) (lf 1925315) (lf 3375425)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 62129722662957) (lf 3309933))) (node (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 12148048020) (lf 1008925627905638552) (lf 1908953)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 35738356244527) (lf 69825364451415) (lf 3178773)) (node (lf 125906229436579) (lf 127008023109831) (lf 1892455) (lf 3260747)) (node (lf 7315365933) (lf 1513271052884099148) (lf 9298240007368016167084) (lf 3391869)))) (node (node (node (node (lf 1376393) (lf 119856968712216) (lf 1376393) (lf 1376393)) (lf 4228243495) (lf 102762974708232082422267924) (lf 132507192090831)) (node (node (lf 963857191877664914) (lf 1917034) (lf 963857191877664914) (lf 963857191877664914)) (lf 105016045559963) (lf 1810525) (lf 17114718431)) (node (lf 14966595743) (lf 1581121) (lf 9371954918371161194702) (lf 3227943)) (node (lf 15503515811) (lf 1679437) (lf 16175145191) (lf 3440987))) (node (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 103367511432038939215151126) (lf 62129856946225)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860077) (lf 123709890978005) (lf 3187075)) (node (lf 10625756967207516225564) (lf 5570617411) (lf 15101321433) (lf 3473717)) (node (lf 128104447402121) (lf 14832738501) (lf 15772246187) (lf 3457381))) (node (node (node (lf 46731190509587) (lf 131953475846196) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 1549291054346977364) (lf 974899)) (node (node (lf 2214830107) (lf 138553498501216) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3178765)) (node (lf 29139809902627) (lf 116561924366530) (lf 13134604257418583777348) (lf 3522881)) (node (lf 129205167038635) (lf 14966989007) (lf 68726792429613) (lf 3441009))) (node (node (node (lf 810733705035423890) (lf 116561118134336) (lf 810733705035423890) (lf 810733705035423890)) (lf 1556646) (lf 51133398278171) (lf 1711436585663037500)) (node (node (lf 12684861589) (lf 139654889193596) (lf 12684861589) (lf 12684861589)) (lf 69823350956063) (lf 69825364418639) (lf 3211543)) (node (lf 125906229502117) (lf 1663051) (lf 13208400238713586106406) (lf 3342675)) (node (lf 15906218155) (lf 131956429430988) (lf 62129856929895) (lf 3506557)))) (node (node (node (node (lf 1417373) (lf 128653061865496) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 84628054252200188107210760) (lf 117661971955796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104466222637210) (lf 68725718605909) (lf 2089213)) (node (lf 12819095703) (lf 11806208975238779502624) (lf 9371954918370892693662) (lf 3195179)) (node (lf 26940786663461) (lf 5436448837) (lf 16175145129) (lf 3318163))) (node (node (node (lf 5570207763) (lf 138549740404776) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 122610110881991) (lf 13577312605488510795824)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311925) (lf 121510733455565) (lf 3260675)) (node (lf 2617548835) (lf 13624729795) (lf 8302034753247350751392) (lf 3391803)) (node (lf 1044931881915957384) (lf 1695823) (lf 68727060930667) (lf 3424615))) (node (node (node (lf 46732801187861) (lf 1523770) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593337380) (lf 14564384981) (lf 8389566549)) (node (node (lf 4093911069) (lf 131956697071716) (lf 4093911069) (lf 4093911069)) (lf 139100905971885) (lf 53332690034767) (lf 3293453)) (node (lf 29140078370853) (lf 125358554316997) (lf 13134604257418382180388) (lf 3227973)) (node (lf 1053937981860438178) (lf 14966972615) (lf 139104127639781) (lf 3391859))) (node (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 12752044182) (lf 12765570287955625000986) (lf 14020088509751603462204)) (node (lf 2214846487) (lf 12953575611) (lf 123710025195727) (lf 3162395)) (node (lf 1026919682631049378) (lf 58829979639883) (lf 15638257863) (lf 3473749)) (node (lf 12684992677) (lf 5704933395) (lf 69826572574823) (lf 3408255))))) (node (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 6107586579) (lf 69826438324327)) (node (node (lf 1252047977422446610) (lf 139650862661696) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1531963) (lf 121510733373595) (lf 2089087)) (node (lf 6375596059) (lf 12819325087) (lf 122610245099727) (lf 3522847)) (node (lf 1324083581899038754) (lf 129206509478091) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 647199) (lf 102265856147496) (lf 647199) (lf 647199)) (lf 16040452267) (lf 120960574849172) (lf 9372026984762366017742)) (node (node (lf 720660063086346376) (lf 128657088397396) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026805) (lf 68725987057749) (lf 2072801)) (node (lf 53330676293663) (lf 12953559217) (lf 53332555800657) (lf 3178801)) (node (lf 57728185999397) (lf 7315628109) (lf 1630363545496281162) (lf 3473761))) (node (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 1080969475564880040) (lf 118761685827734) (lf 16175145169)) (node (node (lf 102815008776339) (lf 131956025983066) (lf 102815008776339) (lf 102815008776339)) (lf 95507501207548606221221916) (lf 123709890928845) (lf 3449251)) (node (lf 11208532131) (lf 55531042021443) (lf 1925351) (lf 3162431)) (node (lf 58827831894059) (lf 5302214727) (lf 68726792478797) (lf 3457387))) (node (node (node (lf 99516339626131) (lf 125356808634426) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 15101272277) (lf 8523800679)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401632412) (lf 53332690001951) (lf 3260687)) (node (lf 10773348923201055662114) (lf 1468229558850871362) (lf 130307766132933) (lf 3162443)) (node (lf 7315234859) (lf 62128917192783) (lf 139104127590605) (lf 3187075)))) (node (node (node (node (lf 17716936713) (lf 1245208) (lf 17716936713) (lf 17716936713)) (lf 3154468903) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 10671546515) (lf 1835104) (lf 10671546515) (lf 10671546515)) (lf 11584825526706189451290) (lf 999920078253801626) (lf 1720444884563509310)) (node (lf 10805829787) (lf 17114325167) (lf 140202699612319) (lf 3178789)) (node (lf 11745435815) (lf 129207314800843) (lf 62129454243881) (lf 3277145))) (node (node (node (lf 1695903) (lf 117659019165736) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 48934106488855) (lf 1974385)) (node (node (lf 972865490711117960) (lf 119861129461846) (lf 972865490711117960) (lf 972865490711117960)) (lf 33539064504365) (lf 68725718556749) (lf 1843393)) (node (lf 53330676293657) (lf 5033730115) (lf 12986944728738332016672) (lf 3375413)) (node (lf 89464347790445215167578120) (lf 15906480331) (lf 130307900137643) (lf 3375461))) (node (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 48934106603545) (lf 958547)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 9298167940976811344076) (lf 3383707)) (node (lf 1368227) (lf 117111747289283) (lf 1925283) (lf 3408193)) (node (lf 102816082665643) (lf 7449731143) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 1794139) (lf 1900760)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 35738356244511) (lf 52232909938719) (lf 3195157)) (node (lf 99517413531813) (lf 117661570228418) (lf 61029942616135) (lf 3178833)) (node (lf 11879686315) (lf 132505178595533) (lf 8855504637150434525356) (lf 3416479)))) (node (node (node (node (lf 368669) (lf 123155503644696) (lf 368669) (lf 368669)) (lf 7449600047) (lf 102762974726246480931749908) (lf 132507192090799)) (node (node (lf 1253401) (lf 1966192) (lf 1253401) (lf 1253401)) (lf 103916399583387) (lf 53332555817045) (lf 17114718399)) (node (lf 10671579287) (lf 35738356260897) (lf 8265145767599913156766) (lf 3424553)) (node (lf 15503581351) (lf 5436448843) (lf 15638257833) (lf 3490139))) (node (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 103367511405016791359471638) (lf 62129856913489)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860061) (lf 123709890977997) (lf 3195139)) (node (lf 864779649745649816) (lf 13356277955) (lf 15101321377) (lf 3506485)) (node (lf 128104447385737) (lf 15906480325) (lf 1071986469458493610) (lf 3506533))) (node (node (node (lf 46732801122323) (lf 138550545711156) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 1549287205854937112) (lf 679987)) (node (node (lf 1946378261) (lf 139653010145376) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3195149)) (node (lf 55528088969251) (lf 125358017388738) (lf 13134604257418583777316) (lf 3547567)) (node (lf 129205167055019) (lf 13893198023) (lf 110016382146554406048989228) (lf 3457393))) (node (node (node (lf 954848893111279762) (lf 117660629778496) (lf 954848893111279762) (lf 954848893111279762)) (lf 1556630) (lf 51133398212635) (lf 1711436585662906428)) (node (lf 14832345237) (lf 69823216705583) (lf 69825364418591) (lf 3277079)) (node (lf 810742502202319010) (lf 50032947060803) (lf 108203214782563847118569510) (lf 3375445)) (node (lf 11879686309) (lf 5839167571) (lf 69826572574827) (lf 3539325)))) (node (node (node (node (lf 1679517) (lf 131951596797976) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 121510330671253) (lf 140203773485263)) (node (node (lf 84628054252200188107194376) (lf 119860995244116) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855787295844155546) (lf 51133398294557) (lf 2089201)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 1843297) (lf 3244331)) (node (lf 31338833174565) (lf 6241787981) (lf 1080992019110461608) (lf 3342687))) (node (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 122610110881943) (lf 13577312605488242360368)) (node (node (lf 120407194837147) (lf 123159932829786) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311917) (lf 139103053766869) (lf 3293443)) (node (lf 2885984291) (lf 1630403) (lf 1892581) (lf 3440955)) (node (lf 1044931881915941000) (lf 5436465227) (lf 62129722712109) (lf 3457383))) (node (node (node (lf 10182836931263069331474) (lf 116560715481146) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 93091568025198314593337364) (lf 119311441764505) (lf 8389566517)) (node (node (lf 6241394717) (lf 138553766936676) (lf 6241394717) (lf 6241394717)) (lf 139100905971869) (lf 69825498701915) (lf 3326221)) (node (lf 55528357437477) (lf 1630279) (lf 15638241477) (lf 3342661)) (node (lf 1053944579064422562) (lf 16040714439) (lf 139104127639757) (lf 3424627))) (node (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 35737953542185) (lf 12765570287955624935450) (lf 16980484317)) (node (lf 4228128799) (lf 12953575599) (lf 140202833862875) (lf 3195163)) (node (lf 1368103) (lf 58829979607107) (lf 15638257831) (lf 3490133)) (node (lf 15906218149) (lf 6107619411) (lf 62129856897103) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p1825122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x241632d890494df197c5374a718cbe29c2526c6691385260e3338982923f196c48f49f18b1629324efc65f13e1251e2c689de922f198448b493f8cbe251a0f1c1e3127d288e1d58a22950f166c3374a8582d205bc0ee41ef83de0912541c12f05020c6a540c0f909ae29fe01082e894fb1fe43464a7b871e0f8a3e3c7d90f8d29e64a989ca8b5f16bc24847338fca1cca3e1c7ef0f8529de08d829c8bb717642ed802294eb075414d46e18dc200aa539c1f503b929c625682c50ced29be02c82c504bd29b6071825e8dbb006c3ce86dc94d716f433a47d78932227a3d3c7d70fb21e9a534c7ed0f09299e4e58a65934627e235bc6b700091d763f1875c8eb71fa43ad47878fca1e1c21a4a638b76229a530c14d0535297e0ee829a94bb1fe431d4a5b893219ca52cc9a30ce9295e0f8829a94ab181c345490b87da242c0154a5383b20a6a528c5bd114d051e0a3817c93d7142434d47b993d61ee2527c3ff113d17b631d86750bcb1fb43e945e38bca178a2f5c5eb004217b2526c667149717f42b94a49832209d2523c591139d291647486691169290e00f801d0bdd290608e8121128128fe3f887a5095a19dc06e852a947b089c0ee4a3b899a132c0114a3989c614bc1e08432946f0c8c13a4a35803e00841704a3382420c4a518c44d139928be136826901ea01da516c08b04ed28ae43582ad11011f763ee86589453144c2888032944f16642b54a258cca198c451495582c225544ef46e18fce1b824aac95504b9288e19c8392933b15c44ce8554944311742114a1f8056021437387cf0ded2876124825c941319ac5044a1b8b8219ca320c2390c8128662c58554942f19cc4c284108ef71f943bd4a1588a22762509c6c70aad1ece3f287b28df31f9437c4a118b6a124a507c5990cdd27b62e4898313da19ca4e3c0090096271a506c5b50545282e025829c941310cc2b88a078f7e1e22502c9d70d15280e175827494030af432f867692b31f643eb477f8efe256412f49ff85e21a324fec5bb0aad1b96372802a93f725e429547a98f561ea24fcc5bd0ce527de00480cb138d24c649885a893eb17242aa49f3854a19da4f8c2b30ced27be2fe868a93db25143f547f98ff227ae3fd87d093d301c405749e7934619da4f2c9a30d15278e295867713c31fb43d149df8cc627760b08556833b067431d49db88a62766097852a93af1ffc3dec7e50f79275600380090aa1274e0b0825a93a319944dc49cf847218ea4e6c3f70821272e2fb868a93930fdc20949c78726124a4b1c2f112c51d56402831b0d9b1b343aa49c58c0e15c24e1c4e50d1527061fb84a7082619ee4c2867a8d8f1b1c3d949bf8c0e15ca4dec4010d65247e2e08674922f170c1a485548d6f1fa435b46b98d720d1c48f45ab922e00aa1cdc5ab0b520e6c1c049bb80b2097a20ac05b08291b5636a801a93730fdc35ac05b08251ace35a86b2936f016c12f49b5838a072423e847b016a02e41bf837b121d1d9e178869086b71f9c3b342e586720eac1ad42e385ca007417149b3828e09b24d8c191037926be1da8354935b223c230888a9357225c4158591112126a6459858b1169269e449858d1055246e262891a8c33186c30c49a583fe008a4d1c9530fd51b3e36787f912f926864a78432933f1f943c347838ff61e0a48ec91d0d1526764a287ae8e9300ac17d86e70f9e1d221e2c3c30789266e16482688dd31e7c361c02b0d861ba24ccc2b30519265e17582768ef31de43f787a2932b0cdc1b849938cce1844345499181960a8a2f1c5e300451c5e3f28716931f254c3d7498d84520c4a4c5c9870ced26261818276930f1b1c39949858d8e1dea4c1c5fd0ae1260617e827692ff0c2414e497d89ca25ee334868e92f3254c3d04977845200ca48ec91d0ff125d6398874e878b0f1434547318fde1cc24b9c4fb08891ec63f787b08df71eac37d46fd8fce1bf24b8c68f07a21a32371c02b017a1b8c37fc7e90dfd25be21983cf0d1525b6169829c92d70d4c011441587ee105238cc2ad0ced1b26364871892d3141c1c7849292cf17a401147ed8fde1fb2362c6c50fda19da4b2c45d0cdd258e26f868e92c312d424647398d9a1ce2365c6cb0efd257e1af844692bb09844adc77f12b31eac39b49578fde1de24aac7b50e69254e3fd87f88e2b126433b42658fc61c5212dc25b0ca209924a8c28b0e771b3c39d494f8f0e1f943ff47638fc61d8a4a6c31112970c3c01949498e061c863e78720928f0924159825c928b1fec3dc494385b2008a4a0c45d088924fe10381ca927b0cbc1cc8381069a24ee3b387e70eb124e61ef892e926f16ec2d446198c3200ca49ac5c10b4d24ce2e089030b4e24c63f587c18ff61f02497c22d0065240e32f8902925b0c3418580328f7f1f643df48ff91fe0012495c04f082524a607c829c924f0a74090848c924b032c246492387b200ca3dac6c90f692486287850d0065247e35b8004923b1b3c3bb490d800a058c486491b8986008a48cc2d705aa008a48bc6e30daf006c35c86d6922b17d42b946b38d660012489c54d1223153c006490f800a243600d86b30fce1b52485c6e10fce1dba484c5e10bbe008a483c2c9053924162e48903857a19d2480c66b0ae123fe01586b70fd21b8a47ec6e300551b1e36387f091f7023422348f982d209b247bc0710849) (q (ReplayFast.packedGroup 6 0xab4097831a81330264295437786ee11ea3ebc4a70fad2de64ef8b77893222325bac4df164e14a447e86d70d6e0e5c202847a8263126426f89df13461a3a081c1310dc21c2201fc103007e02f25b9c10516ad00f601e873c92a3092415989df0cea0e9c4a8879901b2038c146825f0e661cfa3ccc4b30d821e625b8c02503990cd62258b610db21b04378870306692dbe58282490566277c33a8495095625445b5868f0ffe1ff440187330e561ea450e825f051a0a2c0aa804f0846112c36b86dd16ae1dc43918025004e03ec0e685bd16dd2dae5b58b0584920acc5824b6f87da14ba19acb5b00c202f4131810302aa10e421a83350d752c1653887f10fd61ccc39d8b0496db29c44c38a6e8dc713a4275824905662dac3f887eb0e661cec4a9825f051a0a2c34680510dc52dae27484eb04920acc4ef86750956254436b86dd11fa1f345b5868d0ffe1ff4399872b16ae0a325b5c2490566183c10986050516175c39f87330fb12546124895096cb1fd43d4852a8e171bd438588fd02622d925b4c6c70ce92d9e01b840308692d962978a390782100c042843896c717242ab45c782ba098a1bcc2f705f2092415984e90d121b9447e86bb0dae2c0c1bc85c70b4d2d8622e846910252d7e4088b4711392d7650e8b1502aa243a5adc403007e10d25acc35108412d5e1248b1504be1b0401c870301792d5607f852a96a709245a8c6e70fe12d3e12482b3169625c43ff87fd0e661fb43958b07162a277c14684af168a2d3637e86d496970924159802b0dc21c0c5a589df0cea12bc25886d512a32c540f389510e5d2d2e12487f10fd61ccc39d8b4505192d2602e8262968f11945714b4584922c1c12f805701792d0e1fe805708252d060068193006525be27a896e934313d44d08992964f13a459343458dc20d1447e4b3f90aa17f44284b3d90a617dc42a43458daa0d1435b4b3b89ca2c3259ccaf50d6a2cde1fd83fd0d6d2a9617c8aa4966b141c599c2ff00652c3e1538b0e96630fdc45e477f8efe2722597cb2b08922cb6283803296570db40194b29816212321a2c3fb068a1042593c3c50a512c9658b868e964722e4590c5f7116d2c7e2fe887e929302f44a481cc963b21f457785990bfa220a58dc8dd0bee236a58cc8810bee220a58bc2f110e52c56157815d1439069631c81a50c792c4e38086bb16230fec3734b0f80b62a0c4ba825e961b0fdc21a4b0b854e049c18d4b0987ee1b9a583c2490562017412f4b0584be035c1464b038dfe1c740e6828f007202f2580c5cb07d218e257fc1310a592bf60b085589583201436687fd0e561ffc399824905e20a9c56046e384261b8a55fc039157d2bee1ec8a2295f30a3457bc70710092bd625484a50dad257602d895d0d692bce1fd83fd0d652bc6141880e95df21f42c9887e95db0fe444446b588a61ad2575cae10e7a2ba620386ba95cf137c4464ae588be2b8e046844495c3101439e4adf826214c256ec23906312b6e046827695b308e43c84ad7880e101456ac0b711fd2b4e1c1835b0da92b461fb8aa2959f1ea42944acd911e11344444acb929e1a2a564c97d15062b1e3668804958b08e413f83189587164c4494ac184be0a34541831b01aa00e407d8abf817a01843788700957b181c39e8abb8ffa1a2a55cc2f905ee16aa55bc0b9121d2ad61a680050ebd2ace124873c95631c943e089b50b512a7654e80ba955f10d4081873d0176092c35d8700955b03f401f80d501752aae456866911392aa6470866911652a9e445866911352a9617b8a1e95471cf43fe4aa1800a1d9254fc4a50692104254ec6ff11f91e5e153879695332a6454d88bf09da22c254dc4df09ca22ba54cc8d7117a136c4654a9783a216da54ac8290b22220a549c3e907ce16aa548c8d70932232a547c12f0a5926fe33389be951b234424c88c4951723bc2e088e0951317d42d349c18b8215523fdc7fb11d6170446e4519805a147228ac519005e14524c1c11f012925560a582688ff716f42e488da8fdf233424c88c08fc322bc24c88b08eeb1dd43f086728fd31f9426a84208fcf0d4400647e5884a03dc21047e3812209da3f0c6750566213424c884a8f57001c3d547df93be19cc2e4884e8fbb0acc2e487d9130e19d23edc01f01991e2e0a4878a8fb3058449f47cf8b1620da3d5c06b0f3b09b413581fd02f1120e1c8838b09060d5c21047758eea19ca3cbc2490f2709fc0b0825c8f2304bc14283208f1707c40bb477590ca1264431476d8b1a25523b4c44d13811d2e2c5898283df086c0f7401b8e96006a002c74b00091afe3ce86be80571f3c01546c18f9e1b0235ec7cf0d791d5e3e7876c8db71f8c36d46bb8fc61aea378c7e30de11b4e3f186d28e8f1fa43b4471d8fd21c72377c7e90ddd1d0e3f387468e371f9c38d46e78fca1b9a39ec7ef0fb91cb63f787928e571fbc39e46df8ff61b7a392c7fb0f2104363ab810c8e0f1d5c3a140e78f56039a022c7ab00891c163d587968dd71eac3c542198fb2086232cc7e10cb11b9e3ef86588dbf1f6c32c44098eea1022129c72d04a51b6e395825284331c9410c410d8e0e0432073c70501cd0116375804480571b9c015401b8dbe006a36cc6d900351b0636d801a800b1b0400246bf8d7e001235ec6bd00091aee35d800493db162c4f649558cc625524e0c65d1381) (ReplayFast.packedGroup 6 0xa0c5b68a4b0fe21fac3fa87330e761c944a987a90fb224fc12f8b150d16055402d80511152228c4e586030bfa2dfc55c88a5160612842c98b75089619ba525c24905062db417b82b313be19d425584a7093222a42de85d115721b7430187230d161ffc3fe87330e561e3e49f8b73176d0cd62e382b30ce2092420583350d621e3c26c84df09d6139452586e314e22c145b787f10fd61ccc39d825f157e0a32538c27f170d1b8e124828316da137c3714a4b85e221e443b845d15ca110c4a0880d1736024414184950982277c03a87f1084a1ccc19b87d9001a151443e478f88160acc124878f162e04c434787ff0ffa2e4439987ed101a277c23484950846013c13181610cde166443e478f85062c5c098868f0ffa1fb45b74721880210ca19ac5c7066a1c843c749e1916e1504459478f89ca13644078ae511151dd611a85d10c751d062c4866e8e4313ac26f86ad056609241418b6d112e1d045b587f10fd61ccc39d825f127e2c54146828b00a2055405e87030e42254c34686050bee07323a0c28304922db4159874113be1fc43f987eb0e661f1c39d825f127e2c54028815509be0de23a0c68904920a0c5b684e909561484385cb7f157226ec11a85d10e6a256431e445780a205541bc43358b8e0cd422b87fd0fda2de222bc7410d16180c34782f705f2272c2e383350e160c5420582b304921dd43f887eb0fea1ccc39d87a916ee223406dc02b16fe1e3c38e845701b6040a22bc52b08ae0ffc3734775850e277c538877509561f862e88ab88e831ab444b470b8d5a0acc124828316da225c38587ff0ffa1ccc3f6825f13be013c0288495095628843f08b5d08021b9a385c2830fba1a3c34589cb0c0617f45d682f705f209241418b6d173e1ccc58a8a930e8212644ef89e10a510cd635683150b8e0acc5d38bb30ffe1ff440088030f661ccc4cf87bd0fda1cac4ac87a913be29c433a849509562ee415986750b9217444ef84ab092a29c4237840b04921c2c5b7828d066a108c0278263034e067c5258ba88e170acc33a85d113be12542558a7104920be417b870b16c2108c549804f04be098c0d381a10c7e180c587470b85ee0be415982490e16108c027825f04c6068454981a70c7e17f45da470b88961b5c3854bb98492207c2348423009e0abc12f82630dba069c0cf81610f9a23742eb89bf0cde164c47240db802e092406d80d504c62ede147815503992c3e1598b0e97671ab444b89cb0d1617f45d987b3176a11a440e854710352ed63378589158622440b08b6297671a2c301868f05ee0be415987f1161f277c5388b0e974f11bc35685c7056609241418b6d174e1ffc3fe87330fda1cac49f825f162a277c5b7867502aa013c028849509560be417b8a2116ae1b54147871b039a1cf42de88b908022d725d3c5c70d5a11bc34588970bfa180c4e582830fba1a3c5d68ba6976311745d7c5930cdd2eb62258ba98cde2b0c4484ba7973e1ccc3a0c283127e055458a82b30492097c17b82f916da2dfc54989bb160612ac5678740973f0bdc17c824905062db415987f113be2c3e33a86e10956174436a494985022c3a2e3c82b0b8e252444c4b1387ee10ca570c08f04ed252612486a90d4a2524570887305e20a9c13f823906321d443a7874d0e661cac4a9825f143a2c54146868f0d1a25c406b8155020e137c30285f7160623f2570c2491152231c5d383f9154525262378ae112921ffc3fe88050e561b345898bab10e52d16046846501592bfe47e802b15ea1c3457f4b138e660924454888305e20a9c13f8b0b04be2874146803902aa2c4c5a2494988de09245cf8b2509d621cc17882a704fe08e434683190c0a17dc3a8874f0e661cac58a825f143a0a34145803901ae05544a44b9f9106207c178868f12fa13645cccb4711712b861418ae1173e0a0c58b868d0bfa2e643998873161e1e5c452853f11452e663a88b9895c322a444182f1161d171e2e38ae111312e2639287a093770a0c4dd8b150dad2b8620586a90d4a2e245d487ff0ffa201439986cd15c22e745d5c2f1158b0a9c5624ae18e560924463888305e20a9c13f831b04be2874146812d0072055403086ed15c21aca5d4cb89173a0bc434784d909be2a645728814974f231c4b1888297430bc43474b898d522e245cfc8050d9a2e665cb887297130a0c35286a9173e0924347868d12e2137c2758879118e0a9c5cb8b890c0a1d4401587330e0626ec12f80510179171e44c8ba108de102c35485c70d1a2e4443945c78d4a1aa45cc846f08160a1c5d38b910b8d2e9e25f868f12fa13645b0848d08462e2c0378065174b033408c8ba3822e09da5ccc6a910e612fc237840b17222e2434780b109b212322e3cb9911050abe12482af0b8d2e8644c8b9f85e22e763548872973317dc5cc4b9b94422e2c2464b998bfa22042a3887e971b2e34245443b893610ea5cbc2f1172b0a9c5414b9387ba146a5c8c27f158110ee05a847c806f0184001803706ce10ea5c7cb8b09212e3608d849095ff2a4c57f452f8a5e0e7c2954193832609d25c5c0e9009201d25c4c249054e2a0c146872b0e9d29b61248a6c970f2034572887694db0ac45364b85874e1b5a5c1c8fd17031c740e649bb84920ac44dd4b0f84922c3a56fca9315bd079e15a867503ce0a2a5bfc2f905ee23f25bec2f116f7))) (q (q (ReplayFast.packedGroup 6 0x1ffc2d2403d8566092401e844b08d6119c2308897033e1a3c3ff87fd0e66267c3f6872b13be19d415a828b051a173c2de80d90d821c0c0e182831022204c24e803e83870acc06c86dd0e4624fc0aa81cd004a2d5c24e8888833f2bc412482b314e2067c3f887eb0e66254c0d38017055e204a0d3c6af10e9067e44489df093a1b2201ec2b304922bac01e868f0ffe1ff43f6872b13be19d415a828d0b9e036436a819f034e2bcc37341a78e660554131840f0dcd067e06c82490a3e067c3cc403d95d600f43f589530d1617f453883770b921fc43d9859113b900f617b8a71056609244ef8675056a173c2e485bd007a128c5ae86dd0c061c8c345874106ee1ffc3fe87bd0e5606040e6828f033f11d4373403d856619d42e485bd0b9e0ad44ef803d05ee0be40d384b116d6070c36086dd0e061c8c301868b100225643fe872b0ffe1ef453882490e820ddc0c081cd051e02f402b8263033e06842bb83c10c7d069e53882490a3e1e6407180d90e820ddc2fe868b0ffe1ff439987bd0e56098c0c0828f170606840cf81a714e2180c34587ff10021ef44ac863f078215dc1bbc66f0d5e2bba01ec2f705f20acc124803d0fe21fac399873b0e4a254c49f825f162a1a2c4e581550c0623f438e81cd051e035c01c86d716061adc2508ad706ed00f615986750b7a173c4ef82b505ee09243188ab90db2180c34587ff0ffa1ccc395893f04be084c0aa803d0d76101437346c98566277c33a82b50b7a18c42e782f716d6070c301821315ee1a2a318c2f705f2092453680d90e6a1cbc364873b12a60a3c34586030c6a18c45c18155028206b2575c2b30492147c5a5868f0ffe1ff43f6872b13be19d40f3828d15d609fc57c4aeb81b20e9c36c87330566092449f825f02aa00e435d8aeb16221e625a5c2f115f31abc4414aa589e613c4159824913be0ad423984a109460a3436b870711fa20145604787856609245a78b5715f22b0231ec2b304921cec4a9828d158225c40838b4a835718e40d5863c8b4b0a2c2d2868c807f00fc58642af83860fdc3458603055e2dbc02b87f1154a1e1a5b7c9df056a2daa157c249055e2dac5b6cb5113bd2dae25884af15712d7625084a315712d263f5872508f52c3e38387f6826304c44154afd8d9619624dbc281136d04c6124852315fa1abc35388f1110a0bc4153827f02612c1619b835695ff12d42114adf8b222b7a374c6e909f12bf62918afd0d4e23c44428a7184fe29c257ec6af0a452b7e0b089fc94971a2c4e585fd11c504c60988a4a95830bdc302868c92cf179c4b3477380361dca158c24905622d222e5c3490b962bf255fc7fd139529c61788a4b158e1a3a098c7510e9e1d34399872b12a62c5450e828d02620a2a525c2a715b91f862ca866e8fb30a145be478f895a0adc33b42b5856a174433a419d93e217240ce855681331dec4cf87a91392026458645238a462112385c285025e0c7a371c5cd0c7506060c085728da70ce41d583568b8f2e2c2134523801e226a22bc6cd0f59103625f842286f31ccc12f433585f20bdc370876f095e12c455c85d1046a0fac31e42138dba1c8c15982490f1d070e159872f0e72254c3fb868b13be19d430184af09621f820c4c5cf0c71003e007888e826325c43468155020e084c06dc8fd0bee2e02007c82b0b8e0acc1248335001e04c406d86ad0312129c4ef87eb0e76254c146868f12e21a34083826483130624098887504fe2b0434781af92fa070a0c4c2b304920624141813110ea1b8c560868e81b704c415981af09d613a406d84a713be1fac4a9868d04cb09243f5873b0516084c14687f10e6600ac47e870316a60ff459b80bd02aa2d2206dc0db035e13940e1c4d916bd06be159868f0ffa1fb44ef8675094e22a42de85c9114e150445140db8262036c371868e8313129c00b8103930e277a06dc28304922db415987ff0ffa1ccc3f6872b002e24fc58a89df0cea0a3414588a902aa12ac2de86dd16ae1c8c5b8400f85e2003c4394017850626da007c6ad001e1364272801701b62d7c26c84df09ca06bc12482b313be1fc439987eb0e761fcc3e389590ef61a2427482f916fe1bfc081818900ae017405e828f04ca070c57f42658492277c17c805d09d20bdc015870d0fe21fd43d482f115be103437341af9732207a0c4c263034e06840aa8b370826148c31f88968207092415984df127e097c58a8b0702aa015c1bc40db894e2d7a01bc98704bd005e124828316da137c159801713be1fc43f987eb0e661f1c39d893f04be2c5422b401784920a0c5b6868909d212ac25385210e1622a2007c2b30fb2292c00784990fd6254c12487f10fea1ea439d801700330fe437340178d161ccc17882f705f2092445489cb0c06036a007ca4b0fea1ea43f589530d161cec3f8899f0e661c5c17882f705f20acc1248abf002e00640ae82af160a00dc02b8a7116fe1b0c37281030dfe1dcc36982650a5a02f400783ed051e17f411a8637038606240d7403785ee0be41758036960b0bdc17c82eb094e00de45488110c0617f45bf86c30dde1d9456d8061113a100c01b4abf94961fd43d487eb12a61a2c12482b30fe21ccc4448abf00ba098c0aa8aff14e22dfa57fcb370dcd2afe34582f105ee0be45388aff112d29c630188969497277c25388888fb30bdc17c82b30492) (ReplayFast.packedGroup 6 0x27e19687208023016c09782610572027c59c86d100212d763ac834c96af0edc1ab4b5589da1a2a5a7c1f904892d2e07580cc865703bc1954b3b81da033a27bc4f705ea1a4a58ec4e50a51084e15e867c82bf0d241a3821282af057c0ab890e962b0bf4524426182b6092c1304103820624fa588c11701292c2e27689ca85730ae40b1825a821b02dc177810c8edb0a9c124876c9613024c13e4b07858a016412d4b0387fe13b421a4af9894e1f9c32b86b4932f01f44cb4af185ea16aa577c4ed0d1d2bae1ff84db08692b0625389cc954b19a459d41a18b2e0682080c61f0a1a1a6a07fc0ff02021a3a539c21f048929c6046898094df0234231897294db199c2914a07845206624f6c65f04720af42f649e1863219d44ddc7ed0e9d26e6169826e933b197424e867693270fe424e841282bb0ae40ae825c92d7129c4ef495b83ae0a8a4a8c1d706160a8a486c2bd063124060ee82a091ff165c33747e7857a197c02d84a704be1ccc3dcc7f114011e7e32f80370ce91e362fb89368f0f088c0ee474589be1a3c23e873f85d602c414e4739895e19ca39ac32f070106ae1fc81aa8e53139c5aa42c78d821d1416341ab80b606aa387c2ef1615037618f80dd06311c260c782ff04f51bee579870f02c91bde0dd81bf043a0912364c5fd0bd91b0e336853c8d1305842c8823901c61d4418c463d815e02ac08881388c63113409789b90b971de429545a587b212422bbc115027114862fa890089f3116c21144f582c6155a22cc07104d510de3358437140e15d222ac36106c623fa218c2dd05be008a216c161107d0f1614e81f30545072e107814103950e7e14e82a1044a29ca1bbc65b02c2038a04ec09d0aa90d2e2c885f70aaa0d1652383358f621f4a17cc2c102520c8215ac27904ea011c183809485630c2414d42af87320d2a132c0f50045085612586e68427056c48641eb862202520d1c65b0586175433a419d84961cf2072c5c90cb6162c33385fd033a1a34345810b0426068c2b8899d13da1eec3de83a30f621fb43ea85570cea18e407281eb0daa0f1437041a38bfa199c0ce868d04261a2c2c585c90cb608543ea87d30f661fb42ab85550ce619d41d180e503d6068a10ac5fd0cce067434583cd0d1a084c085858b0b92196c31c86e10d861dbc3b282150aaa1ed43f98673073e14841f54215879a0cb41ce836509ca0faa0cec5fd0b16172432d87ff0ffa20043d987bd0fda25642ab855513e2067433986750c7607ac09e83a30412039436b86dd0e521c4411d890302c9068e36b81a2842717f42c585c9042a082c4f887b90c7506ae33282b3093a06a612f895b0825069e2a481a58a9600320d1c3cd021623f20d0c1910375067e028824d04bd04d6211842501f225aa098c4f11325041e22383dd132902761a18420813713b4459403d87f211f2015c04700e9009e00b882a803304fc0f281cc802f04c4291851f007a225c015801908d6119c2308af104920acc444809b004e1fc43f587330e76254c00b828d0d1a204c08384ed04c9009e159824913be068424e84af09621cbc00b881309ee1e1a00cc02704fe02741598249026a1fc43f5873b12a60a343468971020e00641324135804e09fc141809d09b209244ef82b5095e12c436b81a309ee13d41fb88fd15462b0204ec2b30a3e04d43fe868d033e027209ac2b304921fb439589df0cea0ad4552828d0b9e036e06c8798813b1abc58e866e804f02741598249004e036c04e81a10e5e04d20d0c9df093a18f209ac09d13be12c425782b3093a092412f840f0f0e041c14686e70e7d009e013802909e22d3a04ec2b30492147c04e813501b71fc43f587330e76254c49f8b1505160a34560868d02aa041c06d4135954a254204ec4f112e2268c4a8402b912e00f428f802b08d6119c578844b1112026c04e87390fee2dba04ec2f705f20acc1248b07127e097c58a815500ae2dac5b789850689026e27a89ac805700f434488970a3e00ac04e81350fe21fcc3f587b30e6625644a9809b02c216442e482b10b961dd40d586d7078a1dc41f5409b826a1fc43f589530fe6256404e851f013606820d1c3770d5e2b8c43b41a18ef60a0c34482f705f206ac1e283350dc21dbc3c681a109da0fe41f5839d08b210420d0c2f905ee1b0c3cf8249161213e209ac2b30cea172409a409d8d120bdc15982490fba04d43f887f30fd61ccc4ac873b12a62c1c49f825f162a055402b809d034a173c2de8ab909e2084a04ec3c516fe2c4435b402b912e00f401582b3013a067e0b085910b92284c33a40e38f66155a04ec2f105061a2426c82b30492069c3a081350fe21ccc04e84ed01c62bfc02782630342026c2f64135856619d404dc5bd0d5e0bc443e80878a822202015c03d0d120bc417b82f9112e136415982490a3e1f740d3809b0fe21ccc49f825f009e2bfc07184f109da2dfc370802b0e121e3437b809d137629bc2e78135033e021a04ec6af170d021e37c8051010e115404e419f8352068c2f640e38d5e21e204dc2f1034e0bdc26c82b30492147c4ef8675056a12542e785bd033e034c53680e301be036439787370e761bec14782af09ea2dfc38e81cd02761b7c21684310846108404d837700ca1abc3f3887c86ef1abc40642af93c2070e5108941008e2b9403a419f8f3213c455c403f8e7e)) (q (ReplayFast.packedGroup 6 0x31fe0cb8c7e991f00cc0cb8c2a961f0acc5ee8b0f0519323624b86b49917023413d4c8986761082643c4250fca01d2642ca29031e09ea641c42701421082640c5350a661082324c03306d2192235ec6550b7a1af23cfc05b0f3d31fe61581a696130c445844c7d860a0c1c0194c7b85fa0a7263cc091034d172e2e58412925f0f84090892e96670244224430186022cca2c2c5130126161422442b7856e0a6a2f6c2390bd931de0cb8b2b089131d638c828d18e712545944715855a2dec3a787ed0e2931c60de81bb03ee09125c2c61f0d35250e5178077003a05e23a8c197061e09d2324ca2908910c6e184869a85b7064413c420d8c92191410141e985b6250a06fc2bd0ea21fc43ff890d0636240c50081e9041a037c5c24c6f863225d412e4c6d88ba110a53ac2d514e931ae0c5800c98d30c3c6134a058c0e28144df4c6784721c2a632c16904d1318e1508119019d3186039826e85970b34165802298bf24643424c5d86f616aa62dc91f0b8224c262cc2fd04e9315e067802302320b540e9829a8c2f196c32f884e8c2b185430b8032858f07b41634b3b85420a6c08c8b3a98ab0a6c14e81d5018a008a629c8c915de23d2628c4c1097a008a627c45f0849313607884588f271954326879298970a040cf40518cbe014412f415d8d6e1b5c125815c9893197c0134c4783fa311607c82e6988708040ff82709883129c50d4c3f824e139c5b24c3d85d61a6a5e7c65d179d30ee2f28638987303b43eb4a77824229da61bc4c70992008a61ac00704f2011c3ce4c338d26275c2b94bd38cce17f45e989f0986312f424846e3846e1b8a617c5b70a9e076e11281da985b03dc1354c2b812209f2614c0090129309e312869a8faf045c3eb4c258b7a214a610c1211841308e24e8672984304642464c1f818a0a8260ec60710a52c7615f82370631273608e804c8ee7129c272844d07ee199c3ff87fd10061dec4cf87ed0f5227344e484330ce619dc58e834901c20d8c2ea87729837039442a4381824e2a4a15bc1c10b51081e4ff89a307a106360c681ba83cb118422140e793ca286a02ac4a714361fcc3e38937126a1fac39289590fe21ecc3fa85c1173e245c2ab86390c760d1c09f81e507ce081c54988fd0e3a1d1c59b86b703c60e0405c805508760adc29280e6983313f40194c1787a230564d18ba09827065c13a4c11875a0e4a607c44d09b614a2606c3f716a219ca605c86702c2209a604c493091603b40664c07803a135a602c86d0b92219a3ebc04b01990fc62c588968573215415c885087a71f5c450849d117d0ea61d48493091603b41d984d687530f4c1d483f09807114c09785cb0d6930060c7827497ff03d41744bc182a62aba5b1c22b00652d6e049844495f31f5c33942c5857a0b12344c6630d11005e0cd8016869716ec1a540278d0e009a007c255001d2af63338abc95bf199457c4aaf8b162d8a4e2c5c5178118a63318ade8c4f199c4e244d38c4e00c431444cf899e007c26942fb96b62aba162c2c505f52ff6330873c8d1309fc34440178d0e005a5b7c5c916dd2e7e32d8b9e8c631994318402784aa009a4aec66512b9003e343800e92df19a44b741ab849206aa071c66301c5252633289489383196c4e04bef8cd22fba3b6c27f0ed91f9e14087e68427197c1094b638cb62d8a0aec27f02b9085633182149783198c27a419d8cc6067235ac6650d69286e32d8a1a96ef181c5bb4aef8cd22bba4c9c65d13252c0e3348b02968719945a147978cc61e5a157c32f055d2e661eb8bc08ac7158c5cc4bfb8cd6224a5fcc62300652c460258b1097ef22ac47a8aa511752fd6152804f04d52fce003816d145d2fc626f84990a512fbe27289ca97db0c2413a4beb88722fa64a7897c97cf023413c4be5800e01d25f1ca2f176e001c5bc40998fe202643fa4be185661e7a5efc07104d92f7632f82b30ce92f6e0a4817897b30b4c3424bd7831609d209ec13d0aad2f56004807497a7275c3494bd193ce1a325e7c4a70ce52f3623487e094d319a427283f7094e10cc534867295f30a0457c4bcb892e14aa552c44d15492f2632d85c1123e155c5e3c2a5178b054c1344bc38ffe267c5864a7d8bee29f45234147837e051c0de4bc1867a0dc2160c65d058212c433b4261846609824b7c78312a625ba1e8c2ad0ce90f0e1e183d10c712efe0a98556977b0e442454bbb84720c825dcc9530d1d2ede1368047145d0496092852a976b0cfc1b846358c6a0c725d9c0cb05412eb62e085568ee71dcc1f64b9f8b922e7c2aa4a178b7a197450b49fb825e27ea5d4c4a713f12e9e0658490973f1ed43f9867297370cec1ab4b9986762d5a5c8c3ff15462bba35ec2bd0f3d094e35e8252970f01c42114b8385fa09ac074890697030b4c14d4b7f8b76169a5bcc279140e09da5bbc6670d192dc6136826901ea2dc25bac26916e70b3c168802296e3080401149d1889e27425b7c65b0bd92ba622e8420953b0ee407c8022880b101457447dd8cb61f723a1c48108f6041406c8a9c85f70acc16182fb0e861b525b5c54312e31514006420d8d1a25c407f820d11f92ce60358073019d16962d2848c8ef31134332805d0e421de44e4475787061d5c38144a587d2129458e4721825a12a429546d184ea09e408e8094865b03d403a42b98bea214a130c2370b55) (ReplayFast.packedGroup 6 0x360e4ff88429b0321ac47688d1110220e43ec881c962f2c5c42e4d7f8d1e35043038d6e9afb11146bdc3dd06e135e62de863a9aef21b401388549aeb21ac01388529ae7012c0064c25984a21526b8c86f10ca129c42f4d6f90d20bc443f4d5190e223d44438c0b07a12cc659888ac9a4f35444ff8d2710c92c7e58f8882851f1234248850d14450846147828d042207326b6c8611ace277a6b5c2bd10b535a64688915119d359e45884a71139337666e88349acb153c6a94d63894e233a6acc8a31ab222aa6b0c86d13be21526afcc010065355e34d8d57091535760b782689ab703944414d59915203944524d5787b6288a60cc501183135562238d53808e00326a8c88710ee270c43d4d4f80d200326a6c4471a970244488411b8916046c2484d49916e23446a0897c96832d0413a411b8236332a6a3c86705e221f26a2c6d306ae0ed42454d4390de0bc44424d4190d60bc44404d3f82c2215a69ecd130cee286c5154d3b9a7617f42fb88e29a77239430388ea9a7313f41f14b2d965a31b269bc225043e080a69ac5bd1105240618289009a670f8c01949f591c223cc4fa88f49a6322dc27288d09a5f00cc30a838f0b6d29ee286861f14f534b628484429a5717d44f64d299a3a148a693ca4d10c13496444885d0a4619944224a4b90e222b452588589a43235c4568859110e300c41144bb8976008a66bcd2119ae19ca691c8890cba2262690c9df1a3f21544fc88529a3b226468dc65f108934663338ac285cb157c1724d1785660ab44214d15809a0032689c8670e3221f2172c2e5152f0ed45cd49c181da046406642e58abe0b92497cb7304dd0b9654b89c105ca1b4c49749c1952e0b944e08ceb977a30be492800c925f24bc2db829909212a5e2af8a9705ca30846758d13001200cc1f08c2e9a2730843698491019a344600f8b9a985f1b4c6178356952f0b943698a96985f00846174a97845a2a5c6174d0f974e0032686c9d716ed1076492841d0915342e01983d9174d33f665f83f719f9342633b84a7114e29ac4544d079a0e22ac33288569a0f197c32e8846967b0fd41f143ab967a216219cc3ab06720d5267ac44519ea110a682c8690bfa21b2172c55f05c9340e31388949a032114562882a99ff16f444a4cfd8b7a22da67dc949104133c65db827899df275c3134cd790d616f44364c0b91de16f44794b3584920a9c146494b929621bc455885714971994291494b92962114624885c929722b4438865d0a45156e47a866711cd123e4408b7710fd0b9617289c1091e325220ec33900190b961728c21083a3254665866d08191076172894b19de33ec3578ceb09b2308417583430b122cd4678841d1816165c6548899149609b444d81530ab5302e6698aa711361a3c3ff87b319ae054c1368c0a99e330846784c0b981633e62918cf78c2e33e2605cc0b1081116e22d8cf6983b30744284cfb8d5a33ba67cc8df0cc6215a67bc445088600cc67ac09119e70da40064cef85ca30844a5831319de00c4679853519e333c42114cf38a3a2884678cccb1929336666c8ba099df00c4511848a99db23b430388e69297325408c8ceb0a1a252a344c2bd0d1133ae369848a99d305ec1014ce78cd2222a1aec0cb00190b961ae82e513821244247c0cb067600321aec2e5091e0d741728490999701246654ce58ff619d23edc66711250d761ac835d00121f6a66ac01f00420b9a4e0ccd513823084671c3050065338643e82bd109d33564e08c210066151466a4cdf887a0dba66ec23910f9336e5bb8cd9958e1f62669c7fb19a6237a66bc55911212eb632d8bac99ab153c016800b000e3254066801f06ad334e47685bb11e13346347868d196217f46594ca39946237c33088aa999f1b34633448f824204642474ccd8c2e148c438886710d203944364ccb81d203324e0c54513813326654859b1132211432f8cbc938300bc4e0800b000e0d5c00f80cd0b49331e47a88ed140a239a662c249133101e605580ad01de01e2661c8cf10d221fc4288b9510353306436888310aa234c4a4881e997f22a41fb88b8997b148c42e4cb790c20fdc42f4ca5994a228a4e0c5450b4a0a543428cb700160bac1a185890b2a0d5c1d58cb9091613642838ca91382054c44d88990ab732f43d988910cb6156a4e0c48b0a0e13642a785a5052a1a144e04cbd8ffe1a3a4e0c59519521674175858904d2226c34787ff0f66224444c86170ab627044298161107132a66548a45117932ee46d860711b132e6286848a996f15142a585a5052a1a141848343196e1364283854f0b12167c44c8c6514971fec44b889b148a292c3ff87b30c2e15544484cb78016122c1c28356996b23d445d84e511a9329e65388b29967233c27288b4996323cc45c84e511a532be5638c66995b01f413c4a458cce2912655c8d7115a113445e4ca98cd629124c7c98f0aa9329e27288cc994b129c4664ca38cb619744514ca19942328c40884511141328e226844f102d3286458889d08a6204a64fc9030ce621d464ec4a710f5307e5b98c1e9937047408b82a29933239c24e88c2992f02bc5438014992b16945118490831b05a40c6461d8c3a1a6a649c5bd0b4d313e0b78270870301c4627431f87020c7a55bc0b5156d277632689dc94ef18a42dd834483e7046c1518a7703e60772648c9bb1589)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c44d88990a7a1bac08786670d3e16742cc885d0c8a33e2677c45d12c11bae3558cee8cb31bac32c4cef8cda1ab44b085991946199c42e8b4190e634c44e28c1486030c045a049619cb21112322c54f1b1e2de42a68d528a7b224c44c864505ca1aac356866d0d3e16642c489610842125444d86670a7a224432d8d3d0fd6254c5bbcd490c0e349a29ecc6d06be14f432d8d3d0fe21ef4681453d91b633bc29e49bf9c061eec3fe89bf16ee05fc5014c41968e2f8a4b0c5990d3e226c6518c410fd6254c44a8b1716ed14f646d8d4716ed043e25a896108ce14f4087842292e711844b98e5988862e6461c4e57917a181c45b4e55912a181c44d4cbb99762382729c8a70c0e22b261cc48b1872124a2f2c2ad139e179433c40578826017402b4c0d894e3032728c2330c022dba727c3db07253936468812f1039392e0b9826c9c93290c342438d805e00241c680cd0925391e0fe80eb0045391648d8e438d063572720c5f50b7a27b442d4c7384921fb43958cd718e6266271fc86910da21ac2de8a888c5700bc016862a9b2b1f0c3f68cd71b1712546c58d631b2a122c2de8e3e938f012c4e38493075a12326b6cd6d109138fe1ba8a88945b28b40194e3d822604740564d139a2630163398677180a172415688829c770c346f4800c821f043c6654e3981d60b9a71bc3ad09250836167820c9bbf12146ef4e3580120e4a6cacd9511d935c6444888b108a0fdc70c4c419a7a35c46528d950b820f4443a8c4110f538ce68b86749423032c5088bb29bf700746fd4af3913236dc70942098a560822550c8bb1b1a21dc38c8860841321ec38c886482bf1efc4ac86010ae6082431d405780ae057a3aacaa106c91c9e3aa8b76847716ec5028a5514ba1ffc104823b0f661dec393813d15e61ad2718c55702be155255dc3f7157538be0ea8bb29c5b16ec6d58a0514ba1ffc0bf82310f662efc0dc4abb95662aea715c9d70e95307e0fe81f9037116be06285af183d38a6342826b00da2422713cae317ce2b6c283850b12ed310e6218c509c4b385c6284e2381ca234a078c0ef01e209aa710c80b101a1c644104e1f915203944554e1d9172039445d420d83a605ac1064de7892603dc6f34e1b844a0a7270cc2490dbd073e0e7829a92bf02344af4e0b8fc600326f1c8610492212262ac865049221324e2c88b09ca223a3c7c2fd05970b2c62a46c7831e00ca0d1c9c50d8e068a274c4e909d61e3c70586d51bc61a3270bc2cf1ab93856434871910fd384e42e871910e527366f489cd0065307e60f80229c231c8429486d707820fb63b883ec8a5b032c6f489690546075e28581d700650b0617982c087db23f41f681270a59383e1e085709c1b10c43424e0b8f1e2ae2704c5d5057e19d2703c38b07752f6e0f88bda85830b045784e058692174c2aa4e038f621fb45e44a6f94de20ca700c06b084d360e6c188409bff1f1c40045ed855a17b2204c08900190f0e1e183cd0faa1ef43134005800a10226fecddd18a2171a6fdc0731bd937e615982490515365e2a185450ac2365c13645678ace0b926fbc2cb18f537d64398df3920621126f8cc510b493776628848c9b6f2264698cdb7111132ce6ee8cb89773254c5dc8cb316ee34c26f7cbd902ea246a6f6cc51084d37ae246848b018a0e240114de9819624941e2829d0926314425d80f91bcf0eb426b44bb896e12ea6f2cb990891378e30986e09bc32ccc5b54ddf878a31426eec38d0019376e1c68032980f00846034dd992020a726ebc1fd05d1375624980cb03a6073c00683691ba700cc06484929b5b36b40cc4d358cee19cc68f8dd1057a34d26e8c85314022202172c2e5076a157c5cd4ca7994e226a6e7c82d114e228c43a8a77108d37266e488449b9b1ed43f98dcb8ce622626baca4b1aea289651288470cc2213a6e4c6651111005e41e886f10ae2a9c00b4dad844636b26e3c3770fe12d2e6658b4b04d537162348b868a7b119c29e4dc19a1237044684dc38fce203a6e0cd8914d6362a6dfc2ad10e536f6283850b006536ee0cc82749b730f843164db7894e223a6d8cca91b55350667f863a9457113c40742e586760b92323c8ed1102234440e885314563504541453d8c8e14f26bfcd7f0d1536b610e82029a7f34fc46f42e585ca157c6a24c318b76225a172cdad05ca30c46d88db5829e09d26d9c5c1112936c657d8d0e9b5f24944884dad9862153c6878a0d8a821b4a244c489141936ae69d868a94bb272c2fb8a5c9b5334ec4f24da7812a09da498c5bd126229aa6d2c2bd10e534fe69f883c9b17362c4544da3857a29aa5ddc8eb11022eec41c4da183b20a8a52bcb7314ae24ba6cac88f094e229a6bbc5f50bd930c62af8d9506ae1b4c00f82e504ee1f5c61847dd85061f726bac5231aea35dc43388271082216c2fb8a769b3f196c4484519806214626cec11b0845366e369811a9b33039444b4d979aa62de26cac55f06b1364e68d85229447046c64a8a23005e332a6c8c8d9106e21fc3cb88509b1f09b40a5879c959b2b344454d639ac622926c6cd671175362e47884a711a5358e6b188e6982b305438c442f87ee10bc2084d2d8e32268c4ff49eb8cee345c4208a0110b50f7e69689eb07be0dc26b5cd171ad621026c4c6770ce628ac2de886d0e32220a6c3cac713fd36165d08b1f0d15) (ReplayFast.packedGroup 6 0x1ecc00286e7033e32fa198c005161e328c42f88a510ea22a415685c90cea1fc43d9819f955e054c134826d145e335403384d71d3d00165878ca316822584232879f000a195444b8889033e2334432833110f51e7e43488a5119e21fc4288e93103500165a0896108ca328c002819f111d0cc642688171a2e1724140879e833f129c0cf87f11c25067e3bd884510e62b7c4074005968210ac5878ca308de217c4518875108e22a468b85c90b16241412487070fe220443d987330dce0a040cf8aaf0aaa0cc40024cfb9d06224a5a0c8931ae22c3e34f8370926b228c49a88a69333235446688cf1c46235a1b8c37111251f9e4798e5b11c11c1e0878e9886e30dc473b44e994ca35221bcce1f1145037e140805b06f2037a1b8c88f0d5a3a8c5a0837110d2239c452887f10a209243f38b4710350dc65a08ea30d5a0dc432a855b0cce2d1c45688871d2221621b8cb411d461ab4087837110de22ac47a88851a86215c4a48e9910410dc65a08ea30d5a0dc443888ad110e216412487e7168e208a1b8cb411d461ab41b8810f09d219bc65184a708ca33ea274cca310be228c43a884704920bc424680b113322c3c39587070ba617543fe87f709d22e82753c3f71d4b2e84559cab30ff93a8e35683711d422d02723ce9d04d609b466a8e469d43043c33784651d3f123474e826d04d6363c0b78e389d3b0124074807686e30dc44474e9b8cde112c74b4e9988ca19ba1b8cb4112c22d0423286ad092a328c1b88cfb99f621121b8c6ad180e31145a0846506e13a5e32b892b925609aa1b8c26b01ee01dc0048b3301221f8c1b88279045200bc1894e9588aa10ca5a0c6ad16813a4e12487e696832d0442e4e918fce208a67dccfb10be21bc42d880b13d63a3e4c28ade99f73a3c6e188f5110a350c67d4dc38492370c4394e158fb6226a5bdc86911ce23a4467887f1ade206c70a89bb16f53a3e45588ad102221d442389eb13762e5a5a0cca916813a36430885f10ca216c745c80b09ca18c25a0cca311322d0444d49a7934e22421acca4d1135043e0878359097e19b4211848d084203a4172890914453a26430889d116221dc4a488129d0f22cc4248877105e29dc45b4e61909e16ec4294e4f909e20945238842998333044544e418012393c249435986b21a740874359821e1a9c1ac8e611c813a162a18e69801a39660488b789c83166c6548e671a49381e6e4852286b3043c3538e6106b12efe43e8867109e238445188cd10320bc44a44b5f914a2144467881b10fe35bc4a44afd911e21744228b17101e2524439440190be211c450887516be27fc5638b9686b322442008359112632a444d86fb8df617f44228abb9112294642e888b138a2aea200c4010b3a225a4a5cafd08211db641588450eda21ca37dc6630cc2211a1acc8930802066c08786a50b121aa4730894b06b21a9c1f9cd03195209544488895113621cc731807d10ba16ec56689ff0ffe1ff43d9899f0f7a1f0c4448573126e198409e81c50aae271444586fb08690d664a584011cc2043c7228bbd06b2224408785891136217472286a719521aa435285fd10e627fc3ff87b30f7a22242b9866102fe09e413a811d062600c41f98a510b72177c5df8b7094a3381c706494b821e1c4e35288968a7b07fc1344401821e0f3e352859e866b16ec53e41cd915a23bc33085bb148e0cd42ab410f912622640e685670802043c1e786a30b3614f42c48541108a1c4c43688271c8221aa389c84510560acc124865f0cda10842128495009e27ac3f8873304be09fc43945f194a23962200c899021e07342cd83cf0d461624734854103990f3e1e78cef0a7a0f3c0e6859b021e25cc44d866712950f3e44c810f0a7a0734422859b19522174624889a839b398444c81cd112100160ad8004839b3a142f8810f0b3e14f467b888b0d46162442e81878cd617240cd8e330fe21fcc3f587b30f7a057c39d8aaf108a09240ad81630dce100420186bb0d6e1c7c38981870aea15cc48a83cf039a21cc37282ef1bf13a1608788969d0719ac4454d71912233dc445866b112e21742e48e331ae21faa740cbbd09162e642a78b33001939fe624884e9cfb23c42fe88f49cf723742fe88e09cf32354410888510ae350c4a445f1821e39da1dcc3b90be139de44c8e7594ca226a739c17504d939c6315869a9a0734ec2fa88ee8a7b399c681810f0a7a398473885eb13aa0b946fd838d0aa2053c0a5827904ea09b4188807101290e361c68341129a30e413b4e718a9e15346a2866d084a39b6035800c8a7b39b42c4853d113139be25a8467084114f629e88909cdb153c322854d1a8a0034735ce0100d631440b7826c9cd3225c44a85f50b7a222442e882b10e619742f64d039a06399e2cd8d969ccb226c69d8897112a16f44478889111629344d18bce9cc709e413b817f05d6343448a4d039a06398633689609cbf354c3ce453d9cb614f44794d039132224468186a1021e397644b8e5b81ca226a61dcc3b0ce5396641685ed10e9340e44c8891021e340c6a486a31116328c44488971a7a223a6a4cca31a92238269ec4a7089a30143f887b30ef62abc69e89c89a9323cc4568b3111ae32ac2e484a70ce61fc43d9877b155e104c69ec1531a4f013c1364d03821e29966cc88908dd729945f7453d81ca26fc475410f9126)) (q (ReplayFast.packedGroup 6 0xfce654889710e60bc444a88910b1616ec53e83f28d7b00142278415108a1aa444d8d3b195208ec439885d16520bc44ff8af716690ce624583390ad6179c5b8467f9512225217bc23b05ee19fc246848b1bca012c5b5467f800a1a9c323c10f06e311b433742f785ee08ec246848b1d3a0d042a8814b04d90bde00286a90476113c246848b13aa0bdc00e8ba485ef0bdc34280eb05c10bde1d785ee84770014087823b05ee0d56341891b1c8a19bc134826b02d602845bc42f78476001433f891b0986043c17b817506a90bde11d80050d061314177c26b13aa01da11dc0050cfe246c26186a7082a043c11d82ef168e1c9c6548d2485df08ec002867f1236125435386a9089e105408782ef0856191c0a9817105ee34ec42e872f10d610042918665109a20244218d83104a0bc465742f7915a21c44118859110e235c52582490502194c4ae42ef995232841778d3b0f3e3a3465082ef0f3e0dc465086650492148c0b8856b06860bdc4a583f710ed0bbe456887110b21994177423b800a1a9c20a844f144a08ec5a38ca9108a226c69d8aba8477001435386a9089e105435e8415000a1a9c354891b03c21254227810f033619bc225823b0856226c42e8d3b10c221ae3338b5e90c328942008873108a092415389ff0ffe1ccc4db880e847708ec42f886510c2216c4388e8b108108ee6548bbf144a0dc41778d3b0e5e08ec3cfc849109a20244218d8309ca27ea11dca2504920bdc43d880d110221dc272887f0b1608ea17bc2f113fe2b4417b472f91060bc466042ef917a208c42c888711ae0bbc479472782e20d562b5854306a91af670a8d748c8f15ac2a189ae889f1a9400244158d3a001217bce891091037e33388a510fe2144472881b11c6016c35e400581be25cc00240598e3226ec5be400581be001408782f700b21514337846500260c9c5bc84411bc10c9e0b98269064e06fa198c8970b1e20aa17bc10f01be19bc23280591c8e24c202cc89901be001408780590d5a1a8c393866f08ca10ac44489ad10ba129c68380131136211469d8cd7056609243f887eb0ef61ccc4a9880f00b61ad4131865302a6009c34681bb05d6062c2a18e0a80b3037c002810f0cde1194225846f00b210542a0844f05ee39e443742f7889e341c3cf866705ee2194198881685ef113c33384a713d61fc43f987eb0fea1fdc3bd87c712a61ea43668b271afe191c27586071b060bdc42d8adf10150bde4a9868d1c320bdc1fd88fd0e8e2cdc0e4839a889f221c42c88f510e2235c7498822882b226406f810f0d3e016433784650e4e21744228d071a2e370412487f1089e1ccc20a47278a820012227cdc31089105643d89b7102d016606f8005021e19bc23288ab10be22944508875108e204468b812f05020164456854105e21c9c45340599156217c06f8005021e19bc2328811114a112c34f805881bf037c35788991116043c00280df082a113c44486a319521cbc4de886b111d26f62a08d3a90d70fdc32e84a7149a1ffc3fe877b0dce1fb44f98e9a8e6f0c8c0b982688807100c4de472f81be1c3e351889a889f1ab406f4415908a037c00286af0d461ab4683889b111215046548d3b14a104de303873d0ffa1a3206fc899026e043c06f877f0cde391c29c848c81bf04dc0028553021e11bc683870f0e5e32a43bf80df0e6e202c42f8cb710b621c442082bd0a82113c436886b14d61fc43f987eb0ef61f1c4b78415127a38fa39bc8730e5e001438785410e6d1dfe235866e8e6f32a4683877f15261cdc51c8cbf166233f468182069473092451c8d3b154627fa39bc85510b20ae439b8852952723a447188e51a761cda51ccb531aa11dfe45288ad1152229c72987378b7a081a397c6a1026d1c3e355813681bf22744308877109222f440982f101bd0bbe153824907ee1134097805b050225244db877f05de0bb439787370e621e0c3d4874f14720c8447e823715e904de44c889310ba043c0028a930a8204dc337846d1112223c32e8ca9094e1c3c43b88bd1cae34b2387c4a70cba32a456685430a8a24c4387867716820032387c4a70cba1fc4387877b1d2e272466a80eb009e39cc0114b41854a2c3e031826a826f001434f8a930a8204dc4988ccb04da09ac0ba8e389527217444788890cba129c4f587f11116211433583f7145f09243734931945e1232387c7f10fd6254c5bb8b310dcd0cc662a8d1710f6213419888d686e3228444e8875115a211c40882f1033f2e5c563897c80b3150442388750502228409782491a0e0ab445488a71b2a37042de85f51262071c0e2874f0f461fcc5f0870f0f8e01646c58a930a6104de017862b0d3604642468493075a150c1c940059132224c0cf80050d4239d206fc2ad0492037a088c111026d0cc617880de833f1aac00240db83ce036c146400586e21a8c44c8891111e0014087866f161e067c23288891126328c4458d3d112d067e4498331094e0014087866f08962c3c651819f0ca630143f887b30ef6104c0278b411d42301c622826a968319ac45c8bc104d928be2498c07075a311461684d6833f0cc42538005161e328c60287f10f66067c7508c07188a225c5e28aae833f2c3c6518331094e30143f8877b000a043c337844b033e195c74b8e470826013c13681fd188a12320cfcb0f19460cc42538c050fe2) (ReplayFast.packedGroup 6 0x1dcc4be82eb139b37a448949158a9a0032292c4e5089a129c1fb8a010fe21fac3fa877b133e08544a987a916860fcc29485250a55244634f889b040a227445288a110ea228c52a854d12221ff43f68a01092a36ba488c97d05d637a448848bd917a0af448a88d1139a258248ac4a714021fac48a895307e5295645088751ca6229c15e8a4d139b268c48f48bd917a21ea48ac3f7094e113427289a1122a092c12686b9117b22f444046b989ca113425383f714021fc43fa877b0f52295452286b907d9245636f8abd0fd6374245ec77305ed076601680c9091a124c1d68a81180e135c15080f7139a07641c9800b03b907661c881d9001913fe4d18a0089d33874459437986f222b21e7c85d079e1a9c274800509fe32a426c86ab1b0a1ff43f68889112e2264439865d055a1cde5358541112913a600284ff11350f3e1e7887f09d21a9c47344e9914a2364330800509fe23a465484d9182e172435588e4879f2114353800509fe0f3c45e88b30d5638721e7c8891946001427f8ca909fa140426c86ab09d222646c287fd0fda1ffc4cf83cf1ab621f21e7c033055a33941e7854d045209e42a7807d001a2c340448a2a89d3001427f87e711e90f3e60082770326153472f420581b6081444988450d521a8c3568ca9000a13641e788d511ea23c473e868b0ffe267c3de8bf700fa09dc13c82eb02fe2f4c2b988df0b1e1cdc41e43cf8d520f3c35484e8895f048408f8276879f15047328898840b224c42e80db1112222c00282050a3228cc2578ca9122a381c13a82770332001c4d98983014219bc3588e67079d27ce3668c67101124562578205000a146451989151952136413a827702fe01f44f988d710f60bc45d08bd30ffe23344cf8a8708962c324f9c07d07ee32a426c844d086a267c3ff8d851135245644188d311e609dc178897d00fa1ffc3c4c99f15490f46031800c840b1a74002850f0a1a12bc26c82051176235442b803311e219ac1fb844d061e300413a8277107a05fc03e858f086a1e243df891515ee23b2102c4af11160014287850d09b219ac10289f310f600cc469830f04ea05fc1e887f10f7a3004419858f1ad22bde2a0864487a30ab432e83d10e3237042e48541194927ce1fb865d094e1134019830f04ee01f421a87850b9b255c3f6873d13e62bda102c3f70cd6197442688430066345c253844d040a19dc11d87f10fea0944127899f0f5210cc35e8454896304bc5b244af800a1a7c35285191466136413b807d095e22ec46a88f51a862fa45fb44af84ee01f4654865d16e20fdc56684350f0a0ff63f68af287a30f4464e867287f7300432240db90ba173435380050b9a13fc26c86af04aa341c1248ca90a3e11bc06d8b77117a21dc45d8c1505e20a9c25784b117421ffc3fe87330dce1fb439583fd07f6103c0f3828b04c61b6409f86ba96ef0fdc1248ca90e7a1ff44398ba11135036e12a8d07049221d445688ab054e30541788c1717420e9c3fe87ed0e56036a2e6c5cd11252ace3fe8ba08b9b001426c825515661ab43518ca90b9a22f445c85fd0d161ff43f68d6d0d5222ea2e6c85d11121a8c65486a90b9a2262559ce8310ba00145be888909b22ddc445866507ee226c5598d8496ef2ddc5c8c69d11312e0e2fa88a692eb25d43cb4b7d90ba00144448b7709b21a7c3528665110a22ec75388f496ef2174444888b0492197c33883f70dbe1fac5794b718ce2363445e8c1510ed17361fb8707111d12a655a841080bb199402e84a9082513d62e684f48023199400845258cd614923b9c65b0ee52db62c98cc896531a1c59440d1800e0342534c65d14d1268633589a096bf001c72c4b53861e31fa0f9c12103e529162268a4492bb18bc4ae4b5185a22e0a17dc66305f50046140801095a319945684a518cca294202ac65d00a92d063318e30966f199c7314b358cba30322d7c5af0045273606589cc965f1cbc5dc4b299952334209bc667026d2bde3288e9695eb14fc7334ac18d0e36c2068cc5701a12aee32f8c9e954719a45c849a186c6268254fc58b1ca12a7629f8d9682bf162c0af4a938cd615ca0f9c02d03e528163338a048ef312a43bc44a5889a12923efc6170fbd0fce33383f285ef19a417b4a7d8cb6382252bc65b1c0929563308a9e9447008452b441f883e288a525c40b19f9291632e8ac09473197461149fb892e303a028c24d00a126de1248be089ef19a427b4973832e2cba4b0c66714a925762b68d029297342c492493187f23232438c197165521ae25f842090c30f7466f473587321cd2397c687148908061008a9c88031b5c36a88fd08021aca383c2490cca129c5b646fb97ae062c1878c708a4b049c2928e948d7b139c227c1270a5510063008185830a15ca1f9c2f30c261a4a17bc4e514a908ee5a889ea800b001411d86a705ee15041f986451c8a3a0217bc85d05ee001435383f312c211943548b5f089e001435486a707e6258423282f7067210ac33385fd08022c5c4478873108a25244074647900a1b3420ac88f10e621145cb880e87e7113c002823b082a0bdc087854107e6191c1aa8e2908620e2c24543f39952225c44986fb11210ce6397886c85ef105444d423b85ee1c1c17b823b000a1a9c354844f082a043c44d86bd0672224c1f9885c8673151419c879f82e62de4393c08916d5))) (q (q (ReplayFast.packedGroup 6 0x5e64478029036204b40bc869d112236dc44b88930b16113444c8873112a380c2fa87a30d7a01520bcc12d0c6a05e4014820505a625520bcc12d02f218d20ffc267054105e609681b119521be4102802905a60fec062826917b62e04175876902f207fc5ec8485092a054c0648551067e0d042698b791b1e0bbc182807d0066013c1aa83e30b120f94394476990ea228c45488ad114e0cd4416472999521da43948cb10f1219846534789995227243bb877d0f6a1e2447089fd11dd1e264a987879a761a323b4c44d195621ec46688d311a20cd4419472987ee2c343c2899f12ae1e9420985290cc2233237cc1b1025a1544102802905a609a40a9816f12362f646f585b90a322a1444d8b8105d62cbc3d78891111219842ab88970b16224a349cd3b0d250fee6ec82a100422f6c5ba41b18a9e00a40968645005204b437c854d040a00340d8830507f506c639486150a9a00cc4a5838f036209a413682011aa616dc149827683631ca401980cb071e124c1ea86150b3a15343b48bb304d616b46a9864b036209e23b4c7290066032c1c7849307aa252c30a859d040234bc3258293036209d2394c30715c11be637c8205025a1a7435c46f9825a0814014854d0a9e16bc31a46cf97b605e40fe8bb28c6b2264318c89b0c27299444945af85a616bc717800c8b5f246c5ec85df0b5d0de61bc88a4825b0814014812d0a820c245f682770a8615145b58d530196288c3c382a28573273c415412d80520ae4096461196e6008c0628dd88c0f2dcc5ba826b02ea3a746ec46018ffa173632e85cc85731664337846d0a8a150c3cf854507a209b2096c20500520424358412796e62dd4135817500da008a084c54105a615141348def12ce03141cf4029911600a4449408796862b4404f85248053223c01482b90212021c34f8541110617d44404087910e181c043410980520ae436788890c22226410a85f5040a04242a088528213129c22683f7025a1dec56f8b430cd604b44cf85ff0c0217cc084843509b20c6a084c2bd143e049c35e81090f461eb43f686cd0c6a084a096c5ff0c021e943f886bd042618cc2e885cf0a6204b42d54611911200a415c86f91136184430986310a823072318c4e5094e113450086310fe21fd43bd899f0f522d0c55286bd143d1be601482b90d9e23d42a08cec8d9f1a9434e86cf137a23ca367c69d0a82257215cc8730572223a27bc3c503b912a615e8ad885730ae442243458a86003215cc88905721fc43ff8665068a19ac4e1889a868b1a7444c8db7057a19da15cc873108a223c15c83450b1e20ac44483f70cd6267c226877b0cca0ae427b80290aa6081444d84e5154a10cc03e836104f209dc0c7818b05d60c1c2a08b2f0a8622543d0800d157a129401a894b049612542544345911e222427b87bd133e226c5528345152513de014888909ee223a292c24b156913de102866b089a1a744cf830904ee01f45b58b0d09b237a2257c66b06c215c21acc30904ed0ae642282151112223c3898899094e28043f5895306b1085634f88968053085401482b910a22124423884d1086213c42a8859089a2cfc27284af0f4a1c8427b42b991220ae4439412b825614aa15cc88b11260ae444744af8f7a27c40bf899f195a2a9215cc889057200a4257889b09ca17f43bc84f6895f267c3de889b154a27c41a2c07d02fe09e215cc215112d08ce1a2894680531a7401440118ef61be4399801080af08cc31d4029842a2894102802910a22124423884d1086213c42b885501ca216435c885110aa162c253844d10a6347c15c8c3f00a900a610a8a25040a0a1c0148899133232a402b8d590a4a129c46c88b310fa39ec50089a3149900a644c8215144a08142378889095e22cc43e88cd194a23741fb844d057a1ae43fd88db0426285c3f880290ed11ae61dc86b88053237446d8da30fe61fd43e387a90d7a00a235cc92d0d9e00cc22ac91301962542014c99f11b219ac35c86e70052138c1258454895f085444484af11251b8e1bb8836895f225c2e484af0fe22aea30fc02d0a1e187c71d44af911e222c253877b0f660fdc226805d168612ba367c02d0a1e03246f48da1001a187e1c88dd287731434080838f0c3e32e42498c0707720a642db44558cd610cc5b3845489ef11341fb858b14120d8c3d287d50ffe12941f984f70dc21b8c36a4525912603942928e1c80af266447488ad166232ac44388e111e6129c15e85c90b1619f43f887b30ef627d402b8aae8d73237446d87fb127a2a22257c5c90b162d0210ac6a50c5e081434f84af042a21444248847109a213c42b88590ee625f452682eb183a0e3c4898ba701962a0414e42159132222c34f889b095e1b3c44883bd195218bc1028287111e0fdc253844d0a4a21fc50087f10fd61dec10a89530d71149622684a70a4a1dcc4be872902121e243d246cf8d3e226c2578205114a228443a88a314aa0e3c2a7854d001a2e9c06584951502280414e87eb05d61b3a257c69f117a12bc28e452587ee113429289a10ee625f452682170e9122f634f862f040a22f44288849108e2134427885710b21dcc4be8a4d05d6273460e48bd9132222c488869f1136289444883f7195218bc10288bd119e21fc6b1844d14021fc43f5877b042a254c4b786b9968625f417986b8917b18bc44784e5117a) (ReplayFast.packedGroup 6 0x252c2838de686730ff43fe407b8d6200a403d80050a16141c2e28339098a01ec00284d90052389c261852d87e6399c33744c3913614b426188a1109a19942b7452d90ea210c332852c8987222426186671b562014366841510b90ce6014807b000a142c28383390b8b10fc2e1c27912ee09da19cc07b098a00a4002850b09b236f4543866f031e226c2c48d3b1126199c6d587ff0f7a15c41af84470122023419c8e4519e205a42a88b4b0682124219cc0131136224c3338a25177e0ce471688948adf219453688ce8a5b216c536887e898b01ec2a084c50c8a226c51287db1979139e21f86c704f11316014807b000a36f40c7854f04f215340eb44c39ade206c428894910d101ee03d86b08663124c608848c858723b442b888511e229dc41e41d78122003203dc1d700f600a44ea8331113634ec449866708ca134c26189ab09ce131426c843f112a28140bf82c304f913164d58891098a21ca273c8a90ed2373c17582d31b1e3a7414e44c59a7600a444a88970cc216ec262882b0faa29dc3d988450aae054c62044c58b76291c41544c386f211046de84c28883110419f8c6b04f1130e1bc846500261124049803309860d04006818b0cda31c2261c48b07c6130c1fa433180f60cc41f944ad9b9e22a20e6c8e9110e2384479883f11de25742c58a77039a21640a98be28957238c42988eb046620e221bc8d9140a236a15bc5b90d020ada1f9c59f0cdd0cc601481d70cde16241bc8dbd0662226a1bcc30518010cc6221835f067e00345eb82eb112a224c6868626859704b401441099cc2215203dc1d7005204242a18545059615142a1810903ae00a4232800d00f6130c262891b135e24644b38bb30cda07c42b5407b819624945d38507087e0e4c026801f00f50bde0b8856a8597003406582cb0a0e142c01980cb058a0244182804d053a03d403d42cb888611144e383d709250816198889283af00a40eb86710a9a153c00682050a590b1e2218b990915088611081bc83af00a40eb8898858b2d1c56d82c38a0e31f20ebc91301960b0c4b482a103ae2842161c68312320e2c5d342598a9a153c00687e3040b032c048830712d225dc13c412d88ca2d1c0468507176a111a014c029111500de01b867681ff2a145ed402981fe1ab401440ff80521a8c07f8029040a0b24135804f025a1aa412c83791332113465188d911ca239c6b185c9139226145e74259825a00a407f86a906f226642268205059209ac0278ca31336054c12a8315050e096425389c90eee1df43bd89530f6a1fc41618aaf0ce6174c65887f1094e19dc339844d147e0b1a161c8e11cf6293212cc02904a71aa444c40ff80521a8c09680ff144a32a41298cd305ee26641bc8899166a12ac25386730fe21fac3d9895307e6216447088f304b2162c2ab42538d5200a207fc12d0052081435486b9025a00a43548379113232a451282050d52266425383f7089a0c5414382fd130209d42a682cb00fa05fc1ca80ff10b223a447088f30b16172421b836106c6094c41f89470f5e1edc3da89450f061b2c3f98b0d00ba2d0c33e84e705861002129c98105fa2f5c00680891416208c152867b13a103fe253844d09ca2a943c2899f0fda1e943ff8a3f179e19dc2958a4d12fa0b1c07f8217058904b601486ad00521a8c44480290d52081409682c904d6150444c8ca9009e197417b82530957197422684a713921ddc3bd89530fe219cc60583f389ca36aa096c0290d5a00a4351812c87db2d8c5f6439b86c22ad2096c54100521aa468382f7025a222217bc8cf11ca23a447188e71ac61baa096c0290d521504654812d04a7235c01486a911a2081417e8acd130201f40bc84d9036337a45b5417997862582096c89b089a341c69d84e50d161ffc3fe877b0fda22642538d091a3e272412b8ad081cf187c01940298052222a020c6d707d900a6014812d036205e435280e70082229445088a3114e22ac416869f0b1a22b417b8e030ff901060bc869f005205e435281b119520fdc073812d194618bc10282870082233c47488e71ac611342b7404199520fcc237804111ae234446a88330b1a26fa020cca907e60954226839b0082129c59a86730fe21dec52289c9068e013c01d879d0276094a1f9c8cd089a1802073c12d005205e43528ca303621a7c65483f3114a228443a88a3115a394c45388ab09ca29342e080e70ffe1ff425584ad0f661fb43e1867514fa24d415286d904d21d740a982af0ab90fce1fb81790b3a00a4352866f0d3e112c65483f3119e23a44738d630adf17343c287fd154a265c4be43f3911e11bc1028287005204b40d881790c5e1a94651869f0b3a19bc225839b195218041fb82550082129c2e686730ffa1fc43d9877b1392013c13681530aae226c534856f1499010665483f711ea32d44768ced157a0bdc3ff87fd133e1f0c55284330b5201041b0814504a50e6e6548601073623442e088d4873732a430083f704aa0e6c54585c10ba6175425384e5110217343b987850f460fcc7088432873732a41fb888511ea32d44768ced13421a2c55e85c50b861ffc3fe8803133e1f0c3d48aa508661c8402083610db21b5436d835b028a0e6a300c3f7119a238446f8cbb094e180452643fb910239345dd435591b221f441a88df11b6163c6bb417982f22222177c30917ad)) (q (ReplayFast.packedGroup 6 0x156e274855b0cd22c8a2adccd31a0e0fb433987f10fd61ecc4a9853b02c220aa085c10b0ab6221a085c68d0cd2042a2adc8f3107e291c470453b8d1a13a429bcbad112913a658d88e0879f00141e786a50a96151c0d380cb124a13142498c0700620e1427444c58196131449244bb803e29fa1e7c005097600c42a4854b0a8e0034065892509260eb41e78531980e13a626b81dd01f22eca1e7c4bb000a152c2a4800d0196124c1eb83db06ea14fc49283ad092a151c1e782eb123624645d981f10d522ccc28085970afe30d413c8089113614c433484e9117114c6566848f09ce14c41d58b1b00b6203440f881d066a201a298c891112a30c425b450185d6161c1398191009a09a4337804f0896226c247c4e7091e32fc1fb84e996423a1a247ca2509ce104c247877689cf2aac3b442c7858e22520e9c1d30541131671b89f6897731f41e7422d845a18b225bc5a71bfe1a32255c1a70009123e4a9888b111e225c5f78894879f00142a4854b001a032c6f48925078a246a1cac89506ef226c163c5f7112d09662dd88948467334c33e8a130051001600886a1000907661bb882a839b0de4019412d9caa224a06fcb1104ed001600886af002202b427d81e50d56037c19f801109f600140f28461058e2e6425b84bb09262dcc065826902d6003206fc011015a13ec00286a71a0e12ac2208461058e125412c8cd3025a073417588990ce61fac4a9823311360764247828101bd08ce1e78394839b02b400884fb000a1a9c0f28d0709561184163849504b204b46698b990926032c25d8dd50882131414d81cd040a0a9469d8029046619cc3f88e5d0dc513165eb833f0019096600880ad09f6096400244ab89f607945cc849301962daa242ce9d05410ff62c789ce87db23d446f88f1110a20f419a88ec879f1e1c3fe87ed1a690ee66ad887e8467239c46f88f1110a215c119883c852f12ec1c9829686ab2d3c0df40ad80221aac0564297852e1242180ca590d1d06c658882a2824f0af4422410b916e21dc42488b3126622ea06dcb6b0a86032c0858ba6815b004405680db0d5e0f3a056c0110d5e004409384fd015a121425d8c7d078902b60568011024e140427e84d919520c0444d8355006631f466988991b5606c43ff87fd18021ecc3f68205112a2f2444843558d4e0042180c011024e13f42a68c7d0912153c68742b990e622542de82b8836336ac3fe87ed1be902b60088127036202b429a830117c6158433743018022049c3538541036202b428084fd0a8a2de42a18b110066124418282c502170e4c1e2810a836314d454340ad8022049c2358a87002a11ac29b87270159049e00881270d4e18d2093c12705fa06c2174c4e91169076640d881f01ca20620a5c14b0545049e18080110d4e049c44d8d3b19a6328c44c81d919520d54175830505d21a343fe87ed19ca19cc152849512aa122c6ed855086ab0c0409389d500221a9c44d84d3113207641aa8db500190d5669d8cd31946004419f83410916125444b86730fe625644398355040a273c4488d99106d0d566af853b1a710c0600882598d4e15342a7800d019637a4249838f18f9049e0d882eb0022096425b84950d4e15046548545024e0c043c3889a86031ff43f6887307fa2262093c1270c0d06c600886a703610ba669d868d0ffa1fb44398df3113109664928b6a83b3004435380c9060e0a8c1e28de9097637ac006814b829a09d2085c01f05d100a6669835511b9004600886a30d3e00a40088509000a1a74180831b0be6042c0a5889903b209641dc83db19a62244422848b10e62a0425582bd0562070462d42598a120fb418d41d9805e0762085c02900221424002812d00261a741848de90602328c085825917ae0de4049803319a6224c6598cf5092a301c3368245037e054c44883f11b9a155a180c0290022142400285450d3a14241848de906890b2e3ef8d6080230044356801105961aa431a42cb802200a416580050a16141c2628b5f0a860c02262ca87087e1c24019444190a2216442b8c1b109d0e563f388e8867336a433942cb80220bf435480290fc62dac3568634847f156c6634209847e063c0de407b894e38840978208802301ec16586a500520044002850b0a0e136422084c509ce328c1ca83390a62226c3338d7e8a6321fc41b881b1ac60a145bd433999460ce2273c5990a8a19bc21f8b78898b00a403d8011000a141c2858af708831674273866e872b119471342c59c360a820ffc2a50d89004601480110596052e1628b5f17c6052c00685431b1e2f6c74e81fe85970b2c03d86a5111221cc44c8845111e203c253839487fb280442240118022226a1cace8f1401042e26282790892379413b818b09260c1c4bb80cb19e500461fe807b0d4a00a416283790b3a18bc21582590cde27542258441098a11240498033077a00445db816f02d21844006801f072a0e141f78deb00ee0f8c24a826b0be60a944498ca308de199c44c86770fda1ff4345868d0a62042c43d82f30dd114c6333868b09d61a3444c880f0cee1fd43d4887305e604bc48585308023004444744c586f236f2008c02900f6167433783fd08961a94162819b111221cc44c880f094e211444880110f710ff603d80290d4a0ff2261c88908a6203a1fec3790a86151400680cb01221f8c026830718fa) (ReplayFast.packedGroup 6 0x36c0ec8013034a084c286850f0d32304c01942138052152c3518c690cda1a7434f85eb0456091c1098dfb0f560e34006421385c6077c6fe41a5805219bc21281a50426143428789830b85036e0148469175e036a0efc1df19d107460e88c088457064463841a5805219bc3f2842504260e340d24213808e15fc13c41d98612152c13b875102032c441d540db80521a8c234843d0fc223fc337869d19a617ac1728421084a12540278101113226ac439882b108a09fc06d41d19bb60692080c0290612377c2bd869a805300a42848c6d08ba33bc184833f07bd039e67b8885107a237c437885704720584153824918dd0336588827c80531a7444c80cd0a8200a206dc9b70426219c6e38826819b00a406d854f0d3a033434f86a301ce19bc080869903b219140e886d3083212445888b7883a30b8c67b817b0a9a00345bc8275008e109c24a8c511b5a16e40e88e3307c2216a0e8c7f110ba1ccc6c8876d1121040634f869d0052033406d80e70cde153c35081d1020219146fe802107ea15341b98a7b001a2de461c808f0b6200cc0f5c30f0d35040634f869d019a039c33781d10a9e0404735891483a3351420c8bbc82031a8c34f869d019a036c07380130df61a846fe802107ea15341b98a7b129a08bc570800c81cf167c0ec810e81b71a74066869f08d219bc2cf810f0a1a143c34c8695090600cc6ce818f03a23142066c30908aa153c08080e680531a74351802901b615140668543001a01ac136826b02ea15946fd82e6819b1a7c01481eb0456036c0ec82050d32211432f854516d62de413a8b11008e05fc147849519ae1fc43de8895112e224c2fa80cc87b709fc403422b8d461a8434f8873108a0af432f80290a8a036c0f58013021e08ac6fe84c50042150c5bc800d162230e42468e4106ea125434d8cd705d61fdc366889507b6234c541881e87b716f41ed422b8d461a8434f802903d6036c11588450cbe21cc20c8d5709160bac1ba84e711a621b440f8c730e9e2e52273c84510e633fc1ed44c59bfa05c40df81fb0ad50f6e48187f30fee1f1c36688950b4e2a242f98c3d198508ae087866e81b71a74351830916d6032c6f4897f0a1a377c06d8c951c0107ae234866f0ace10940328b6a80531a8c34f88730d3a334c2f5802908d210f433788450b12167c1728421092a084c3f887bd03b2043c18d8bed0be605fc44980cd9526222a014c6a30d3e21cc34e81eb108a00a40ec80cd06360c244ea862b1b4d0336351869d0d3e21cc0f588450052076466980cd06ea224c48187f30f8e19fc44b40cd8d3e122c24984c113aa270473880cc83b3143428786991abd00a66698029120608140ec87f083d727540f5814f001a0d04115818f067637ec490838d1c4a122a115c1990456281c5bc89830d3507ae13c81eb04e908f62348a86805333dc670802881e71ecc557409d8f621fb404e8495143503be09c80ef01e6108a117c69b021e088408083db13aa3022110c03316c608820e8c1d1047a08ba247c00d00ca109221ec469170e01c4621846911ee0b9433741878cb6061a216c6d30ac616da1f0ce33042621021eacd9110d10c362b182e4851f0a3c21340378cbe00da185c5eb05c908064a1879c8297001408582010a1e0c34064861d0296032418683ec8403042c00282010a1a1d4401942438a920032078c0f1027108060028201034e00140858243000e032c492803309260e3c1c2869d0a61090e1858c26845b337418c42278ce61fdc44788731056333c40742018d42042e002810b0a96151c10080c902420fb2100c2270d5a08b411386a5000a16542a3854b0a92042c1008507034e00cc1828c8e8403147428c800d07ba0f541f080cb1296161c1d58c070322090c48082010c9508b600282270b2a152408584fb09fa30641b7861b032e161a113c0050a8e152c2a4822705fa304c00680cb0755089e002810b044e15fc0d3822d0a0e338c615422d800a089c11681a7021614644a580050a8e14fc0d380cb0a96042c28c83ab05d612542cb857f186a09e4044889b09ce2b342478297901e016c422422d800a089c2bf85970a7e151c2a4810b09fa069c0658033058a032c0198c350d4e0c1425d8991078a0a5a113c10b045a089c1ee851d087a19ba113c22d000a14fc2a3854b0a92042c11380310a0e0f8400685870196252c1d5849503221b3c35886830a0108b600285470a96152408584fb09fa0dbc113c22712ee08b42c34227844e00cc2c3800d04462642113cdb9044e264400643ed805a0eaa1e7c9e70d150eae27b82a282170f3c355810a85871314006410b879e00142a5854902161a9c2b0410b800a151c08584c5034d042e1e786a7000a151c29f8cd31946152c2a4856f001a032c6f4892509260bac24a837507da16242cb857f186a0b0c1d5810b0ce634fa1d5c2c3075613a42ad842c82171fac4a987f312b2334c08543ed8a7219ba161c2c3117623d433483ec8587328c16184e90756334c29d88f3110e1a2441f453b99460b0c1d58cd30baa2c6448187f10f66171429d42c38c02181c16188de8c0f334c30388f3110e21644f6883e8c0f19a434687ff0ffa1ecc3f68ce519c217545d688528c033a1c45c45d599a61ff43f6890310e5174e3f8877b1116274440745c58aae2aa22b7c36d03c9158600682fd1bd1))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc2ca87e10896028435586ad041201ec45088751156227474c8811025e14ac3d187ed0a8e160a03dc2090fc226b434f889b0b2a1ab429f86ab01421f8435280ff04122264651844b03fe255c3bd87a30fe214ac294867307420b045508e9900f621ca160c5950d5a14fc35580a10fc21a9407f82091132328c3bd87f10cee07b4152844b0eee1c944a9814b04d60cf474c85470ab60f5c1fc847b06fa286c2d1887d05821a421ebce4d11010cf64ab87a3067a145a0ffc20911161654356853f0d5602843f086a501fe22642258e9919460f5c0a58873101e223409789930a56013c3d181ff04d50f5e6518873101e12c457942098d4a226434f889b0a7e1aac3f08209111e0f5c3f5895312fa0bac13b8a4909cd0f5e050853f0d4a03fc6518677054a0824135833d80c6069a104c42b01fe1f84355846c831b01ac48a40ff890e2f3400987e108ba165422586a50d3e0284355853f0d5a29240c882db0412068417585470a9206f403e8b11023a03fc32183130542161c152835f10c20cf454c843907ae117c2ea8517116e1e8c3f6818c88bf221c47088231196158432d812f08bd17563348bea87af235c45888bf11a20f5c57745c3890614aa243c53f034906364598a1b1175028629f80a1031a0692167c8b111761264457418d81422f3400985950cde1174352869f08961254355853f0d5a29240c882db04120b3c0c682eb023a151c0d3807d00960c4c0ee861912960a842c38a990a2a0a941af8439151a0f5c243897b1521121e2e188b087af1ffc3fe899f0fda247c55483d6887323d445d8c530cd2253c21c40a18d4a1a7c2ca866f092a1aac29f86ad09f6121c05082db07b2012c0d340a189f6052c3378d8f014209e413b85d5032e046418945d589f6052c24a827904ee065c519848c890f1aac35284fb02961a7c2ca866f092a14fc3568e4707b21754243843f0a1625cc13c45d58d56125435284fb02961ab42e3ce47091917163ce80470401121e28c8a3304ea09dc0ca8e5f0012260a1ecc2db091a124421f83d9090d170e24a88bb093222bc6f58c2e8b631aac44745839146286c453457b9166198444e457789ca25f44a78b128adf13b45894531966200a41efc53107be22722b0ca8b11e9156e46088c90b82231229dc993113114c61ef8a4e8a2f204c45889d910ed0b0e07882c28a1f0ab433c450d8a0a118422242e38b3a19ba13dc3c517fe0a72048c45d0cde1a9c354869d08ba165c048808d15ca0b8c08383dd0fca21ac2bb851b168a29040da827a85cb125457440918b2e11740488ae905ca1402048c50d01220b967218a3a8123117434e86a90b36165c08380910126143c22186a7144201cc17284311aba008a172c3b7069e0b945ec800d0a362f5c0188a328a1f2c1419b8995001a132c1db803117ae2f64189450d88ba166c2cb81070a1a108c2658b9a8a1b024468880748a13103425f8b8e820f117408389408a0310946438047001225046bd84468937054c12d40e382c216442e480e28257126c09544fd9146230424b88cc89f70f4c46488d5092e22aa27bc4c3111d135e34c8c84815f1164038846917be19bc0d981b704ea28dc26b80ae89d323fc0c882db0b2e028c63844e7814209d44d9879c89af38f40784487823e0fda22fcb6514b50fde28b80290a390ea61ef83a908250f7e1fc83f7115d0f5e46088cd15d622ca1d4c3d3092e23221d1c169031606ea1c2c07308d23134057436f84d62dd403989a485c7117c47d422f88ba2ba43698d9c844f16ec4c789ca80531a8401441eb90e617b441540f781ee22a20efc62103d5055e2de891702ae1552026c5cf0e7100a601480050a8e00a4002853f0099074629f800481ef17c4455404d81ee1a5c01483df009a00bc0028ba30a920cc207bc04d07be0c4434d404d8052052c00283a3009a0744019404d80520e8c27386a30d2e1a7c34e800507be152402684950a96077a026c029000a0e8c34e83df0a921a7c1d48cd30296139c351869705d6328c1b7854b03be301c622803307c600341c2848709ae03dc135804d04e602242c38cc10b2e089c44c41df8bd600a40a5848d0916332c019800d070a030c011822f1b1e0b8c0ef422f805200142cb822e83bf091c0ef436f8052052c00283df0a920dbc1eb8c39005200142c1827889cf00a400283a307be2fe434d44e381920cc20e8c02f03a1124e4508875108e2e54408431f8a961e72117c69b062208bc65c40dd81ba0c7a1b1c3630925131611b85bf0c7508d62df82350c75124e2718b12890704bc4074455855a31d21f0c2a90dad0f7e1d1892082af0d1c2c8815717590e8e014875100090e7646888cd109a18a4419433d867a124a1c9c1dd05610e3646e88cd103220d466e879110f90cf61eb833d06610a3e147886886d70abc49d873486170e8c1ce852885cf171c24642cf848205bc0df42c3802a029a147c8510566239a0e8c50900620db459981d0845f1a6c187819100660f5c2c340db897e109a014c02901b614244a08c6d06da0dac117854718720e4c198801f0fad08be014850918da0dac1b6854b0586151c0144213925e0b3c0f882a083b322444158629108906963d581a681b700a42a380290a7e00a406d81d9034a1b4c20f8213083232542458b110d3209da109c7e10cde103418541a58052) (q (ReplayFast.packedGroup 6 0xfe43fe872d08f61ffc3de86651122224c3a5819d0dce0f1c199824d0ea9027e0a584cf0d061a7435285cb006a125454c83df02f232846908609013e21d4450889f1556204409784e8813f2a642f5888f013e21dc6018812813f199414386690c221ffc3fe88030ef6267c39687a913a22d0c02e8a31086600f440f880d013e0c2c0a482fb0be2149455e46118cd22d5457782eb0c22292458f46119806207c52485fd1035182665083df101221344258843109204bc33484e98a561e8c3d0872d12a61d120bcc14b099e00d4422860902960f7c267869d0d4a172c24a837909d22b344448ca91532222c44b888f11261994446889b161605e455e87ff100601f4126824b0ef6267c3d4827904ee28c4252817f05d6027c5e98ab48c13052c1ef84cf0d3a1a942e5849506f2222427486110c1221ca308c14b0e26133a304ca99050e32a4449888b111a223c44d85f10c0f17f45aa45f1889a1de433287ff0ffa200c3bd899f0e5a1ea45188b43013e00f423d84a50d7a14a405d83bf0ead17be60188728bd7212c43c88bf180620522f3c3f91119177e35a880e8bbb24c442245cb82961aa426745b1898200122d7c047190d15ee3f1891487531dec566888f0752222229ec985132513465bc802d023a36ea254c54504da14fc5bc8485808e2daa1e0c4991692296a1dbc0730992108a1b7c4df11410826104888e8647238446684df11810b3e1918a48856b14f42f740bf817e124210bc8bb059e204c424882f140226ec25441f58ea2162429f89ab0d46064447f822b04f2028c00941f195de253c58141ad910e00a443c40778d16085c347406d8b2a165c013406b90f220c43cb88c080cf2e0c454403585a601dc0f882d300da1a9c34e86a500ee0d9c01a81ad173a0ad4175836f008e001c74e806b00ce24245ec84950ada07d421582790c8a09a40bf81b30cde112c4d6889b15ce0e7c40187a90b86234c5e988cc873f199c34741f58ada09e4322826903660dc20d6c36700ee001c35383b7035a150403541ad85a606b403b406b85a60a846ec801d03e900d61b386a50d3a1aa4353806d05a600d41db853f0a8221fc40d88e9114a233c4618d3b025e114c24b84df0a561e8c3d0872d12a600f439f8690806b00d403b8367000e1a74353806d05a62e74035836f009e3a7403382a103ea3764484854717b2206c47488a5119e23644618495025e114c1fc866109be172a0fac02103ea13445ec406b80ee01ac0488d8e806b0d9c03b869d0d521a9c03682d3006a22d429f81f1115e22c454c8ca107be22742bd8497073e145a01ac035076f01dc16981f0806b0b4c0368077006a001c134826b02ea3a742a08dd8806b1a9c34e8367153201dc352806d05a62e7415a82eb006a235c465882311c20ffc097845103e222b424b86610a560e7e3d2877b12550d9e03b8009000e1a7408585eb124a2e9c70085af15f50ad603b82d312da06b6024826a806b2a6401a81f104d60ad40bf81ac83e301ac13541ad8cd232841ef81f1117e205c46988cd119e2bbc3ff8717133e10d403e82db04d220cc0a982390b220a140d641f187be0a1c0f888c304e60b6c134826b17b612120f8c66915de1ffc3fe8803100a267c39687a90d9a10cc21a807d0292204445488a518ce0b6c41641498e42125c4fd86bd08fa11ec1e080bb06661c043b1836680ef1a9403682d303e22f640a4839f04d601dc74e8a430b5a0a821cfc36f03e22f642f485dd05a605240368e9d17e637621b7c2d304d505260f88bd905a605242f3836e829317c40f88bd90c0e05245ec86a50bbe17bc1db886b073e16c22efc90900e6108a0a4c6a50d5207bc03682d30cda09a41b7801302922f6c2ef81dd044606f2303c1f117b21a9434e806d05a62e0415082eb023209ac1b78b390bbe0ebc1db848b15d213644aa800d056a15240bf8ca9113634ec34987ff0f7a224c44883f10ae517c60f88bd905a600841b741f18d3a01b416985eb167617c451d81f104d117c6616807704d517ae25f810a82db1a7444d406d85a609ac036826908b2052c03185a303e20524006816d17b60de42a681dc8b470b4c2d1416d85a609ac031826902da0d122eac497111116c6169826904d61eac5ed80730b47318c5c0439f85a631946ae826b06de01ac03985df073e033c016811903ba2e022c3c65b0b92296a0dace9901e22f9c0da80148b070964448456194c6228a0fdc1fb0489156e4b385e90bba0b5c52f44e792121a12258c669160613b4565445f8cde1674358443990e62114205851f101e0f84014869d111a22646db8931130a28021f0c89b108a21cc205851f101e2bf4085888d07f2125c26f8c02874b06542e240f1968a2b6c08980f084af31e416d40e186fa18242d3403b8fda255c1fc899d0ce610440f680e1074a1b0400d86f30ebe00ec02f82570e7900ee001803b17fa0d321ebcacf10050e062b38e6e867b11a41c2843d07022e1c18ec3b509a90aae2338afe81ff007426a407b8d3e226c352807b1131028615583e080f71ab4439833d10ba165403d8e99101e14fc35280ff1946165405087190fee1b3415682f10d56223c74c8013025e1f6418e8231136220aa03dc69f0d5601ec4e2889a874310ac4d6433d80f603fc34f814b0b620b06446820989be226a0ffc8f509be232203dc53f0d4a) (ReplayFast.packedGroup 6 0x20344038ac510150ebe24b844e83bf00c401683f703bd0e2644784db11190e06140880e86e31a2c6c28d0486cf28a42214331939e21ca196c8e510d2230c41b881b10fe233c11c857a864b32644524017802e23d217fc6850ad60a9424d42e784f2053c5bc4079811a00545af80f100f10b8601486a1118e126446942cf88fa11ec06b832f121d0ad64c5825c84cf126411fc2bd1402261c3c9422988ca2a1c00285470215078e3ac875f0e361b84359801b03c61384203843a821f00a444d80050cde159c2108495084a012c01483810b321ac4114858904ce043c5b684d91b7a140417f8c8b02fe0ad411f8d1b19ad0ad62cc87eb12a634646d54267890a2602114c0050cde159c2108c51009600a411485990d620b640ba82688487042c2cf4229800a0e040fc86ab0b3d0806038863c83f31aac08541a788ba0b8a0bec96102fa189a085c04b0216052430d417d89b20d7c636410b808e012c0148597011223fc2338013021601ec08d86b082d7156432d8b68823726c41928a488217011c065c089018501a62cb8068811311a447f4047808e00140d3808905b5011e02380050187165c0098069834226c42a581f702f9011e00281a7000a23fc014810b0096011c29a85390d5e171a023c00500d209ac02382da80d3012c014800500f60b3c358404b8096246c08d82dd1aba01a4061811b019600140b5854b040215fc61a416b819601a402584b906e205ac03480c302361aa406580050052042c6c7854b04021f8c74e8009033a0cc20b5c0690186046c06580050a16141c0198197186a152c100411b8c361aa402584b9019600a4034810b0791032e3548069000a012c48d80cb05ba09a4587816b0485032e02584b90d4a01a4014810b0196222444a889b00c6339c08d888310da32c465f8ea510a9046e2fb8a511089012e0258069000a00a40858029034e022413b8279184208a435483128197001403ac46511f615f474c404b80d2001403a86a90d4e030c06580070052042c08d85c50096165c1ec866e823700a413b827918422632065c6a70d5201a401483e0818701a40e84075895601a63528029097e01d4061886b15d2036c234811b06ea032c34285b903f2259c2f4807300d237f426c81a7113634ec56087fd0f86169c44a41f9897e01d406180db0236032c34283af10d611a43528267171607e430c42678d4a030c03a84bf01961a1406d811b075e0ad2065c0c310d611a425f807501b6046c3368ae90d521a9434080cb0ad6099c7008e0d071200340a786d084cf12fc08d8b8b0c3228d40fcc5a51c69032e07a81fd04ce0b82061c0750d5212fc20f8c95081a2884234866d1622004c06583530a7e030c21880eb05c207f40fc8545037e2de2061c4bf192a0d443428967018625c2065c4bf00ea107c20686d309161a9c5108b8d07ee1aa4014819d192a11a406f4075912a1c4c3538367097e1a94014862108ba11a406580db05ce2e2c28c85a50a3a308429e8075065a186400e829f0a8a077229ec4bf000e14f230cc075065a3922065c62108ba186c25f83670d4a0d0c64a80c501961864369848b09b2069c56087ff0f66187c4224621897e1874210461f9122198c2dd8a1911251876186866e8c3700a444d461986a6259c62f453d8052032c49285a50a32147461083aa81c7241407187f087a70f4c29e8a008c2304b434540e781ce23c2050c8531086215442580a1109d17463a78baa87b7174415f86c885070a0c40683db10110a0e3088283050220a2308c843050a20922e1c845111a2224498880e87c3223c1f088888327150c29f869d1c2a1a7444d8193031600343f182eb0a821a9429f86a91a761a3440188730f52024429f8005111a2a1c22586090b363a6404884df1112125c2e141938d52166c74c86a5002606f4638821f032630ac00646098d4e223a2ffc81b1186233c64688508be30df462e45eb910e19a443b45dd904a209c41f866314d9172e40785dd11190dbe1b7889e8b47198c42244798e9e1052238caed11190f2657e8888869721e41788862866b20cc4be882e85a7300c40d408f811e003204dc09b118102862dd8591139e0cd432687d30f862dfc1a583990caa1f444a98691079224dc39587ed08de13cc23884df08f2286c16981c7051a028447e42d38b7616444e787d50f660cd4326855702a61f4c3e18937038216fc44c82d30d4e2192169c2d313720a8402480e90b4516fe53b88448af70bc44b18ac70e15018e444866100c622421ebc3d71741018e0318dc8868b19bc23086b080c7348c57a80630af618bc74c80130d5216fc0b9826905ba0d122dfc53f00c6120e5af8b6a868b05cc37b42c38a56120c439406395ea018c353837080c71a9c35485450586018c1a242c39c9600543938277014e044c161457b912e1a9469145258b7e07142d444e9969219ca219c58b0bfe383c31c439f8932223a160c30512b501be03780f9084506760178031062505e61a383490f7a0fe433389f10bfa1d2c373868b02861ff439687c3007a11ec02183c70d761c7c3b583830b76297449b89b503c5052644b889911220394449409f8296133c01a8845111e052c26780350b96222421c8889013e052c267869d0d4a12542328a8711fe0b040a5889b111a10ac0a488930cce0e7c6d582eb0a9e15ea0a4c8970fb6))) (q (q (ReplayFast.packedGroup 6 0x15341ab40f58e22059a05fc0f901ea02fc1c88d1484cb304c51641fd83fa0992191c0e50b92326433941ff93320c8c19b84df03fe03944614337918e137c469401791360b1c42e8017112e15641788d17066e19a4424882f0aee22da043c8030f521ffc4cf877b146211342528086874328ec16a81d50a9a0a842a78049084903ce2c380f30fe10476038811c872b26745fa899286ef019421141198232001a19bc2f113fe009c40288250d9a2b7215fcc7d0535087e1bb8157872a1a74112821f066e0db415f8385058e14c41ca8029112e223c0ab8872870b23fc0c881a108da028c13c415789f62b3403188951112222c415888d113217ec2fc8a1709b616f41ec84e90fe21fac3fa837f06f61ecc3bd87250f52272423e89fb0e420ebc01c86370dc2055c5ae42bf872a00a41b68337043e225c11284eb0026068434e888f112a21cc407888b1056223444c85fb08a204bc11c828509b60ffc2de84990a561e8c3d687ed0e5a1b3433c847d08f61c2c17c82bf020a17c20d0c1a1032226c413a81f714e50dde163857a86db0b1c3874337843e14fc112821f12ca3a643378461072a00a434e8cd3066e211422584fb00c6222416e854b0bce104c02782570f390cde27d8cd300c60b7444788890bce177a16ec77b0fe2372a164c45d144209ee54b8424844b0b1c112426f97962222112c89b0d3a0892086c0810219089611282c70c35089644a82250d460dda112c897044a22542fb857a844b225410f859319a6165c2c48897044a12ac44c4225843e164c2cb8589111e20ac669889910e608e4112880f111a22442c387f10fee1ecc3668bad178e1e42112c015040210343f887b30ef622244468891175a054c1128d270a75089603a8acc840311a41c28200843f225c44985f5112907b627a81e98abe10920f2c54d0a9e33ac1ae82c1092216940198c210911000e44683a1037211742308465089619c42678063112e082444d882b08e22224407800303ca1e943d1877b0fda24c44c9867717ea2112001c88908e2225c50b800283cb14ac09788730a520f941a181ed0ef624c44c98845009e09ac13682a5059207a40a9899d10ba1fac392847b06ea0eec2dc81e50bee2ac20f2c1ed0f6607942c8855683db1e543f889f90b0e0792001c063112e082444d84711112203c208877712ae1dec4a987250f461fc451f803d08f614a409286770ce601341df863303da1b5434886fd06b62ae41c180030175079626f847b17e20c2c19783bf069a24ec1c141b988ba118469841ad86da31e4224417582ea0b142468923092105d60648926826b2e2c13d411d84da05d409a826a8223136c27281ac81cf101c4eb89f0805728ec16e8a3b02ea13d4137401f888a1184088801f0a66131c264894118da00ac5828424803f0444222846115d213e408e833706ae007c5f28d53020e23fc574811d066e13e4222811106ae007c5f28d53020e14345958b570da6211435782830a1a13e402786af0d4e21c413e82eb060a24e411280e710ba16dc28e89b6823b111408884f915d211846888bd517ca3552088c461076e1114009811103ca111c28185050a66320401984f90cde0474242859e823b063c600821f037205bc0b48023069e075a088c4610cde11842228013022232042128421186e14e4227811d0b3d113e6ae8c1f031e062c22d4111888a2c1426383b1089e11841db86af1282044436144458efe118c222844f8a06113a2bfcd3b0d2103a607481168af71a8444d441f8b7a107a2bbcc91018115be24e87188357223442288890356203a2b5ccf7112e217434380170ace21142e4802717ba19a43f8882f0f6616444ee45678d0e2aa473f45598d0e210c2f580268a7b273c3fc80ce85cb196c3d887ed0aaa19cc1a182e48a3311a427986ad0cde16242ce80150a3212ae448882b10e612ac42244ef87fe13bc04084348077127401d45398a0a2d6a29acb531451147635587fa8a3301c423483850d5618f2279cdb31121045e2798117000d13ce6b981170011118e23188fa87a713cc17a868e86530af44ce40ab80b60f4a045c08908d201c45ef8459002a02ac0fe838513d2022c011832902721a9c66a411d8a961524736409584ea09e408e80948a27153c736451188d22f5203cc46500f10d4628083510a17075c08345079c9613d62a285431cd905e626f849707f2162c20387ff0ef605e4208409989b6127404c858689d711a433744e188d2012c25f886b141a367225cc43d000912ae6e3890289371814179868c824b13ac092403b92ae00ec4c944858a92152c6a9444f8afa2ed2222c46315c508ce338823282af196c0ab407980ea01e21d4c0630751027632d809c856b197c15a4431889a15da20fc58f1a5510360318af8880f199c30343ed8cd215ba1b1c44d06c5013632e804c87b319745d440c7818e0fb207bc58b09e9033e3348b54815b00a405640c18cbe368a006c0c10019031e063800c80cb0194006404980920032004c009019d001e00380ce812b001c04a406780c6229442f806701ed0d561aa85130a2225dc203435586aa0f64203c7e316d50f66188897686ab00c41ec8bf306aa2edc0b9853f03310f86418849d10590d561ec8013006200bc5f98989088a31dc5bc817304d21a7c336835487b32b6c046830f1452119422243c9903e) (ReplayFast.packedGroup 6 0x203c277807e805715041a881850d3a0e7c3538a9900560a7c03986a5108a087c2cd82a5113619343548ac10ffe20143de86cd10e6225c4498573105605fc13f823914060c621a8c1850d3a0e7c03186a71532226c01586a5053e1aa43418541158221144028a8709d61b34439888f064a24641a98420830b00ac14f80630a8a11743548091002a1a9c0358350816b0dec1bf80730c9a02dc55b80b50be2182c0c242b380e228ec3418c4e81ff008407f429f85660a7a1f0c66310850f66429866311b5033618480cd12fd0f56736842285670acc2cb80630b260692159c2b30a7e0f366cf8898879320f432f8824878721543318136876f20d433188248723393c31d866319b90e2e425866311810b7e25f8390856714fc352806309d61aa414f81a50343004c0d0429f8a7e05e2148c8cd0cc621320c5cab708f900ae015806280e70b7c1488063031600ae01580730565062e0c5885d00c60a4435382df053e1aa41c5889b173a08f4048864d073e2a641c0c6471741062e03182910b121a9c16f829f0d520e2c44d8b9d047a004c04886a50c9a0e7c54c8541043e1a2c1bc8a870ffe31c439988450316150c1d382f70d0a0bfe48c8353084e013c1c082fe874f259c2f486810ab6003448041cf9a6e073a1cfc54100950e2e34e829085ef28ec20c82f6853f0a44352829f05bd0c9642e82f1172e0f2216fc2df05210c7618e85910f9d0c7641d858d11c90b7e2c486a900c61a94448874108d20fc44d580130342224a148c8991b3e018c14882bf8a0e3472020ca8f072e0efc020429185221ab414f42918522226c34f829f8a7e0812148c74110e6018c225846708ba11a4445888f0a7e15145bc8b110a7e2de403e864f0c9a139421a899f0ffe25f45d082eb10ba09d40cc8223054501ce031802b12ce0b7c039408386f6193c29289b508ee020a039c96700c601cc14f40838ca21b5455c8291038e072437080830d650ace0318e0d06a6018c01584f5084d0a7e6308569084d03262fe866707861a2c3ff87fd0f7a1f0c2b883c71511031e1ae83b6817f0a7c019400b856602fc00581f30192031a159c54d017d0a7e18383aa824313cc33940bf819202fc063cddd060e0f1205fc0c70242047c6ef80bf1719031e064802f09c604841518151018d02fe064829d078a0e2c6d080bf00450a062a08c9483cf150c2a283cc82cf199c13c827702fe059a00dc7650ec203dc0ad801b01661ada0bcc5a31121059e1758c32826f237435288de822b166c0a4411190f6044443b40f5889a05e2077c29f022e111a06cc59b1d3205cc283835519e102f6197875b0e8e0d342e08382815b00bc15f406f802a1aa4100406b88d22b945a2811501dd00fe0388459170e10f4212806f063900961a184288033228c24e88c0802f005c30d888d002e226c350839f0fda277a00bc019002e1ab443940198032184c44b82b30cbe1fb439b40198fda197c159853f0a8e339200bc72b0fda197c124890305e2280466280170032154c27980250a8e00fc45280050cce0f6444f403f8492197c3f68a0112061cac17880170032154c2798547004a1cc43cb8cc501b20e9c0f383150d0e0954143803f08de01ac1ea87990a3e1772035c2f10e56197c3f689030032154c279803f0492115426c80170a8e0c5412a859d034e1cbc5d088050d9a19bc2338469082900fe3f68a0112061cac17880190aa613cc2a38cc5062a00fc2a987310cbe092412a828700d60f5423a86670e7900fe00b81a70d56005c2ce87ed120600642a984f30a8e0c5434382550e5e2a645d088050d9a13ac20a40258fda0acc205896b133a00942a38004804b1aac45f4019802e18bc3f68a010e560bc466280d912060e9c32f824903ce1cc415986710032097c36e87cd0bae1684279853f004a102c2078005026e0c92012c7ed1206005c317865f04921cac17881e714020e9c66280d90e62006436e87cd0bae1684279893f0a7e37e4388813f02ce066c00d879b0566097c02784950d0e00943338ca914422292012c7ed14021cac1788cc501b2240c1d3865f0492003c39e851f08ea12ca00cc0170fda280418a825504fe0064012882d050620d42348a0e804b1fb45008903002e0064140862f0e560bc466280d9074e37e432f824903ce0acc338859d004a1aac74c84eb114613ec29f80ac804b1b744088819150e1f3436a8b610bae19a40e4803f08061b9a00cc7ed0ce2102c4b586ab09f6074446640178fda280439582f1198a036448183a71bf2197c12481e7062a1a1c39882b304aa03d401c86dd0db21b5438887230de21bf400b8897120a006450e827f050201842b7896b081e1cf4334802507c20a0c537882e804b00946b38aa9102611ac543402583722a1c40c82291181006609f816714020364178889701822b1400c874d004a18144a980bd08e61d9a00bc7ed120628041d3872b05e2331406c865f0492079c15987311bf203d436c86f10dba1c4401c804f092a0c54343867104aa0a1c2058a2100c20a0449f813f081a066c3cb80170a82159a206c16704c7172444b40f58cbe097c131827f027e225c36e890501e9084638f821087b311d439e416f82de063413643cd86ba0a821dbc41d15f612421d7c3e709ba14a203fc12b00fe10021c8cb8d07ee122a1b2c365078e0f3423d4337884a)) (q (ReplayFast.packedGroup 6 0xc296405380ea102c27b8257111e226c253865d0a8e087c029812113561fd444b87a91122203c44a812500a9013644784a70cba102c114804d0fe21dec147807509ee172c0a5885d0a46194c1c4c29708250a3e02687eb12a61fc43bd87b30452223c44d840b0cba0014446889707f2137c14785ff0cce27ba147c89b0ce23a642c486b114e221742918667106e214456188d90b922772026c229111e226c33884a70cba19dc1c4804d0d6229c442e8a6d051d0e26114888f0816129c32e80530647151c09040538ce2014c358404d88160014446888f1136013444b4229911e226c338840b071208a412b8005111a137c4498897108a203c33385fd123a24c2114c6710816226c32e8075112e11941148323150e22421c4c89b071201d42328a8702910e263f8877b0816095c00285ca86fb00e406b80ba859f087c4f28120807714ac097803a80a71a8c5d781d1000501363178205081613dc44984df093a0fe420580630bfa199c345880f10561ffc3fe88010ef61ef43f6872d12b210442098181009a1dd402982ce86f71a9c44c43518f821b7c2d385a9049e0dfc1bd81c5121d0d2e3fe872d0ffe1dec24f841301ae11f2198c3d300ee23f2196c0050a8e011a193c5db03aa0d742db82c1071e00ca08dc59702350c6657188fb09b20d7c715868a820f041c66942d98d42055c083c45d020e0b641da8501084a0b7e2a7818c85b31a840148b9b04390afe164854d0a9e019205bc2bf104a210c42680b70bd90afe00b87d303a500c6018869a857713d4135826d05b215946f641019952152c17e89811826152420481008553167c275429f81d6045a074c0e904d50a4615282ad04d62174074c30912fe03a413b422b8b2e1a7c63488ff0456004c2348384851b139426d889b00522232145c88f0516226c272888a8517222c014838883a70cc441540d1899628ec25f891901a2074a0fbc40904f101260048048837b17d454485a9160218ec0f182ae837706ec0fb81bc84f7196c2e4823913c109665fa8676820f2ba451081070676359210ec45d15d21f9426a41738b363a640098326814b05cc543820f00260294136421988ca2a1c00a806b00f1083e0b9859b037606fc10e8b4f04d1051609789e2806300c401683f68287050c0a2821883d310ec5c4812a8363071c0e285f08283225c084c5fd112501be0848820805700ac44c806f1b3d04463ea87d10f7a254c0be406f8a8a01ba03fc1b104ed01be031802b057e150c14f8b791aa601bc2b2826d022101be0378063053e047c5bc8b111aa601f42a08373028200ac1ba8427022212a41358e7301f2314401183b300fe226c225888b025a12c4446407f8d4601fc6238275030b0a8c11183aa8283018c337855f16f207b42d781e8823f11745438e84823b39b42688c288223346c01588988213196c40c40b9908614f442440b78cbe126461285e5108501fe4a686970d320f8a037c02b00de018c68e807388d20472037ccf700c601c4234804584f6108a015c02b008a05e403184690d4e01bc1598b86808b1a9444b829f00560114353807300fe05e205ac3e110f9020e42e8d4705e20f8203fc2eb00c61aa4326803510ba1a7444d8d6f1a8e0bc42fe827502fe27c43df88010d1602dc08840738d4e223c326804500fe1a7444d8375053e1aa444985fd00e61a343ff87bd0ae605fc01580b9010602d443c8877101a11440844083806a018c353808305bd02d614f802b008a01fc34e889b0c9a224c2fe868d0ffe01cc3de857101720ccc1e3880112b21ff4396803510ba1a9c2d0864f1532047c40a8819016a10ec58082a915a5047e022807f0d3a0a7c015889b0c9a224c2fe868d0ffe01cc3de80b90ae605fc4458451111a042665684b08173018c05bc0910c8902d603986510c9a1ffc3fe87bd0e5615cc2b8828b051a0f1c199820f028202e456a407f805605e2022c69d0d4e018c022809100fe01bc35286a700c6011403f86a9006a0244025829f00e6217444d821f0c9a02d43df88010d161a344ff834b09be21ea05ac89b0c9a0cb4031845d043e15c42b9835f02fe110c223811f0a36020e0ce827480ff018c01586a7008a024444d804b0d4a087c338829f00e619341e183d907160a441be837b09be36ac3ff88010f7a256403f86a905220f641db864d1b5620044ac8235100a1b341c881090b76236443e843710320e340c18c6705762bc203fc3d90ce21a941e1806308ba024410f864d0d520e442dd88d912be15c2022c6a90096226c352821f00560a7c44888730cc6225c422803510ba09640398a9915821ffc448888f1002256458087fd0f861cb4395899f10061944327864d111a225431d863906fe0df421d84c50b521b5413089b51116072435980b70a4e020c5b3804480571a9414f8073073e1a7444d81850d4e2a643548541043e01fc560880112b200ac2dc889706622a1c415402b8d3a00ac3528185073e018c35385410d0a12542658a3b03c2151444d829f15322b043fe872d0ffe1ef4269851500e60dd432783f5112e222c4468893112a148423e835f016202d41f1885d058a02fa015c1850d3a0e7c35386a500561aa42a0807f80c611a42258a9911360a7c039864d043e225c56087ff1002200c4cf87bd12b21ea4439888f111a224c445889506fe0df41bd8b03098a) (ReplayFast.packedGroup 6 0x74a00dc1d30b922242001c00300761a6400d40398b2e0e1200dc01b0072000c0428bed04ee06542a48408810b006c2a3885d003600e403a80030d3e225c351828b005222341fc888f094e197410f8d890fd622542de8ab08077006c01c80030076188c4a68264808707ac44b403b800600ec181831b003600e403a888f094e197434f822b112e010c3f989590a8e14fc0fa821f09e6074a01dc69b000500e600d8003007214d4351840b0006006c01c805504ae00a4447805d06362174261803a80bb188c31280330b0a2c2202ac7511452014c12b827704ea0d541d24053835a2532021cd890a82344a01cc01b000600a4446888f094e19743518039133a0a9434f804301d2151c6c44043911e129c00186a3007200a4021888c8073000c351888f094e1fd43d4840b19420a2c161401b8816014c00d803908d9010e32e899d13d60a9418480df12fd00e6001803900aa00a414881268073014c00d888b1126025c01c844b0516000c014888d07f2223c253865d081619c4021899d13c61fc43f987eb0ef6267c1d4872508222c341b18b6708f60e6419780fd010a287c37a875b017a057c1a64043842a000a01cc05319f5006e029803919f6006a01cc053054a000c351828b005222341fc888f094e00e43bb872508fa02c44bf8dbf10b900e6152888f094e19746d2888b089a2724027826b1089006e338800300a61a8c1458029111a223c253865d081626743f887f50f52006c56683a910e6278c02789db0246325c407401b8156225c0018029111a014c14583f9111e129c05586a3133a1fac392847d0cba1b7c021801b0816017456683f9094e26743f5872508fa010c23d87f50f521fc43bd87f30cba278c2098411075e0c2c06a80fb009e0cbc1368153012600e413086ed0dfa0d6c37086b306fa0e0c2fd82ed028501764ce87f50f521fc44cf84a70cba2124421884f10a2113458680990d7a2a7c1b18a1e8037000c014888d00a60a2c1fc888f0156225c383885d06120fe4253899d0fd61c9423e847b0fe21ef43d9865d04ee09d403e817f00ba113445a88b3135215d452b80f30666006c1b2405d87f2129c32e899d13c61fc43f587f50f661dec4cf87bd0e4a1ea42088b4300ba2bac23d847d075e0c2c19788b5116626a407d80f7080102ae34f800280a7000c34f80528127220c43e80f310fd014e00180930d4602ac014888d07f2223c253840b098621cc02980d9108a177c4c2832881b319bc0018029111a0fe444784a70cba0a444ce87f10ef6104c027826d11f206cc13c827503ae2534187836906cd014e049805307e5024e0558053000600a444784a70cba102c34f86a3012626ac06c8be302a621cc1488645046503664228003005222341fc888f094e177c06c88970f0217243668ce10719024e001869f0d4602ac009866d0df6112c0298029111a0fe444784a70cba102c338809306120c3c1888d1318e21fc4139877b0c92177c2098845009e391c68a409380061a7c0558053111e129c32e840b04ee09d4049843f031e00cc5c284f3024203643f888450f662edc0a9889111260fc429b403b850600ea06cc003005222341fc888f094e197433882dd0bbd02ae00184650d460234205807900bf135c57140538006014c351821880a7014c00180558d4621ca029c00300a6015406c880f050a20aa02ac88f062a10e2029c40b00aa13dc0294055911e000c014888d0cba102c1aa8bed04ea21741758715101d014e0018029111a102c42280ab101d00ee20581aa8007223c253840b1136000c01d86530cce1ab4029805500be0014397887f1186214441b84df180608fc40d821911b1017e29f805f00ea014c44784a70076194c205865d09860c8c3f8877b0711017e001805500a6223c253889b00761ab433485eb109220bc11f853f15510156029888f094e226c001803b0d5a19a42ce805504ae222a02ac6670ca6102c002872f10fe230c4288e9909be0b4a029c89b0076199c001807b112500ee00186ad0ce2102c44d888f10e6015444680530076112c229845f101e01e4566403b84aa137c253865d00761a3c03b83d300be1e8c2958b27062e1b944ce86f10071017e1fc84a70b9900ee253865d0ffa200c3d4803a80730fe43f887eb0fea1dec39287a9082611f44ed87210072017a029c845111e129c44d865d10e6015444684df182a014c42e4055800619742058005029601ec42e85230a7e0cb2026c9530e4a1a3c026868a80a7137c1fc84a70cba19c450082bd0fd60f3c4a987250d1e01dc1e9847b08fa1d1417583cb016212ec47e83c50dfe008c06980bb049a1b7a026c07708f611f408283cb0e91000e447889b094e1974001828b00a6015439786310aa60134092c109112d0136001828b00aa013444d41099116021c42241018962222a02ac6710d62223c253889b00060a2c02980550ce219742a3853f059e04042b54055913619c40c886b104ea2c5442e82eb0a7e0b2c2a387eb043e254c348405380a6000c447840b094e197456680550ffe1ff43bd87ed0ce619dc152826b009e104c2a38a4a80ab000c029828b11362a9c3458547058d014e001828b1136014c026c04d112d014e2058005111e19c4253865d0ffe1ff41d487ed04b1013639781090d15000e44d8671081601340298003029205cc0524003800a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9444683f9112e0dec10f8873081602b427e849701fb225453b8832815b000c1bd85ef111d021600188990d4a087c01a828706f6102c031888d07f22a64566888b096219a406787ff0ffa0d2c3bd899f0e5a223c44b83ed092e0424217847d068e0bec42240498d4a087c02586850b7201240e085a911290126042829a80770cec2108511084d0026025867106f61a7454c8ca90d4a226c6d587fd0f861cb428a84d3043e125434184cd099603442a8833f068200241628b3d017d002644680b1001211f405683ff038222e445b893711650096352889708de1a94354867106f600d4024868505ae00940e18104804b1a1416b891905aa1a9410f889b0ce20dec35480350ffa200401d87c312b202441bc88950c722a645a783e5004a02246548891108a169c331822706ea0d0c1dd40259136004c0618147195203f444888450cda198c012822680931a9410f889b0ce20dec354846f006a290c0938a99020a1ff401d87c3112a01240618ca91122211433182270686040a024c67106f6049c54c86810d4a290c10f889b006a02242348ca9112221142d482b70cc6089c0e0830706860a842148119009104162378a99043e226c0678ac11d0e0224082412795d22e6c1a78b56820b087c44d8a991582030c7434103843e00ec06180fd084d00ee01d880081fb2f945ea855080af17ec02b40fb84c218ea074c3e90311034626680d081c30a7c15140df85fa09dc5a88117120d03665c581fd0541035e41788250cd23122069cc6705122b62060ca01130e030205ec2bd182e0f3c30680bc81830af415a810304b6195c32a824b08fa11ec1e780d7079602f205dca8901c201de1bf81bc804f009c1bd40618a8a1e2c0bb81e701fd0106002851908d2043a000c3310dde1bfc50087f50f521fac39287f10e661a3c17a8077057a197c05e8001049602ec12f825d08fe01840ac8040817b28043f587250d1e0bd403b82bd06621b9437f840508fa0df405e40a5826a108c0528424817b00dc12680ba814b0ed426a80ed1251026e3dd87fd02f90266005854f0c2a07942a685b1064e314202dc873004f1aac0134047802e2aca013c6a11136009c3094043896a39bc15581e51b35009e00c8467150e006435582bd0d42226c28f865f04aa016c333802710ba011c4468541058e010c04b809b107209fc11c858f01f61b242e780a50ffa200440287ed0e5a256436680990c7e2eec48684a305ea0bcc36086d90b561c0c38684f1077e04cc3ff87330f7a06042028481189602ea052c66707a604c4067849b0d1616ac45b84d901a6070a04dc0c1083e1fc43f587bd12a6033c04d882e812f1aac44b40438d42226c35582c70cbe199c013885d008e223415e8467092a30dc5008bd1079e07843f887f30fd61fdc17a82f309b213b427887bd12b21f1c4a986cd008623f438e8097117223ac04dc20502f9025e04b882f1072110c2de85a906be072c2bc4097857a09fc11c841f07fa0c8445b85cf15ca1b54094881c80b71aac350889b11ca20dc2a0805a80d3005c2e8405b858e238c2de820513d9011e23384b51cde0a045ac854506b9010e33383d302621b8200cc8890007000c02d8069008611ac33780470032153c2a6854707a2167c13681b303ed011e001804308d6016c3378069014a2a7200cc0030d42226c03482c700b6010c2058019008e00140fc854b0a920f4418f40478006010c03484450d42226c074888c803313cc00186a1113601a41638043088a1abc205865d155221f4103885d0296006404d82ce8087000c04b80d9111a102c0a5885d0a8e02f40fc80470d42226c03482c709e6197406f804281b302f444880030d42226c05e80970a8e13cc51c8069058e1fac4a980cf0fee1b343f989590a3e26b435780d8808f000c350889b00d2025c2a382c7017a13cc2058589135619bc0238461111a28e407487eb11ba236c04d8aa914f1025e05e8069012d03ee11b83da817b000c02d8069014a02f429f85430a8a03ea052c6af014903ee734888a817b102c29f8005111a000c350889b00d2150416380cf145602f43fe40e981d2098c51c40e98fd6254c067888a81bf1abc00140d990e601a400186a11136184c47f89ab0a3e203c44b882b0b9208e41428a470c820be4302860301b20d241f5876f0ee21b8436b82f51639036624e8b9e817b016c4ab87ed0729016e02d80698d56000a02dc05b00d226ac00188971122172435784aa812f000c350863080d3025c009805b00061a8444d867100d2052204bc05b0ce2000c350889b08d61aac04b80ab91fe052204bc0030d56111444b86af0efe016c350889b0ce2167c04b856a813327e46e8405b908a000c35080ab00b6166404c888d1136225c357887306521fac4a9888b080e2b0a02dc0ab0b36026444680030d5e1114141884510e6166444b83290fe625642cd85990b26162400186a111361504112805b0472350202dc807106e199c02d40ab8156000c35586af0ce21a841a2405b893a0fe432e805b10e60af4194803717a20f3c3f887f3049a092c17982f509e21dec3e388fd082e1adc197889719262252055c0030d5e1dfc04c888d108a21cc24e85d30651026620581d0812f000c350889b0816052c446849d0cba024c27686690a8e0b3a049c849116620bc0718876810b0464150403b92b2) (ReplayFast.packedGroup 6 0x13cc01187fd0c21008e3f6872d0045027644684991136286c3f5895312c2224a03fc4f3119a234446788330b1a0272010c4f3111a0a2c01087fd0fda1cb444780238932296c327802b08f500861458ca90c22226a006c0510002016c338802f0a9a01fc2a780230976003436983b10a1614541b98021053a35cc13b4021860e0c14056400d804600bc03f86710a9e1534000805b001a123c21080a50a020ecc1d68307060a14541b980ac801b19c402d807f004612ec017800d0a9e1534028800108ba11a428a8373002600842138b8b026a0b041508307006616d42d980b8804300bc234845d004215341d983ad083602f468a8b7904ee16740a382990c8616da05ecb11011e0b04056c6151a65008e017807f0ce2153c2a6805b1136000444680bd19520a2c06087e9089611a40098023084e125426a80ed01f2345414e807d05d607c434780ad1161008e017854d1a9e354c0118b7903aa09042ce80d9037d03062a6805106ad02f6017854d0002016c338850b04390036028807f0c2e00bc2a6867100b6000444685b90bb2176c07387eb12a600345ab821c801b153444d8ca90516153c347800d05d616b4151407f80a200bc2a6800100b6153c2898645059209ac28a837316e601fc04781cd0c2a0e1c05cc3ef07c501fe13b82951a2901462a0867100b61ac402d888f1136223426f84990b320004017807f0a0e2594654805080ff00bc03f809788ba283a03fc89b111a137c24c802f0b3213ac02d80011952025c337854508962de403e811d162209ac1688b730bc60d4c21383b3015a1a2c34785f305d6192c03f821b075502b63ff8803133e1ea45758516812f0004654889b111a137c24c8051908a21cc27f8610800314fc02d888d113600bc04b80ad0c2e000458a82fd18b21ab44c0807d1356151c1b680510b0202e446988cd11a20e743d787b50f62254c3e087f30fa6033c3c6867319ca18ec45881c1092a06e4152823101de0cac21140b98c2e296c3f888970f66076444a4051911a226c4b2866f08960402000c547111a226c02d8097015a185c07387f50f521fac39289530fe21ccc3d9802f0172165427580c30506102c14380e505160414000884d119a20cc43d88171162234415e816100a20ffc3348aef0c1a183c060855d160e0cc43a184a1065e0572000c72512a60a0c24c800110ee17ac1ff804c8003126430b80011012285442440018932030408480bd106a22cc46d83ff000102f624c816102b620e4403882f017a114409541098cd22aa411f882e820b033c34588b110ee22cc4248267105d039e52d8675109a0af443d40e58b2a259401740b98ce2016c35840ad80b619c403d80df0d610216080888c80b700bc23386af010a016c47f86ab015a069447f887d012e213c48187f312b2151c46e883510fa08e446d821f135635e2056c02f08ce2eba02dc02f0d5e119c44d888d00b602b454386ab040a03944218851167e2154412854104723094429863b022202e2072c02f08ce2a1c05fca9d0cdd02b633886ab0c690276172809a812f151c2794085812e226c017846701ca021447f8892810b226c317809d010a154c017846707e617242a9802f0d5e0694317888d012602b4059c547043d02b606787fd10021fb44ac89031c9d02762a9802f0d56007a042c553005e1abc233889b111a1aac44183b911fe2a5400f802f08ce1abc44d88770bd613b42e485471102027455f402f805e040a000ca6714020af413f87eb079e254c392860d000211f423d80c1066202cc1bf81550d6d00be338837b111e222404280e70e261a94338837b02ae00d40a5888d00c6125c056869d11362a64654868b1126222c07a8108805b00bc01680be815b039c0a5869d015a226a073c0850a82151c08286a50ce20dec0a5869d11360504446888b159a12c403e827d02fe224444b80e711250416338837b0d4a052c44680630612226c44588971122223c444809f81ea224a042c09f010a14fc24140a387f2137c42285ef101d027e04f80850ce20dec3548079006a1a940a5888d02ae028c34e889b0fb603f426f8dab0ffe1dec2e140a38d4a19c41bd81570d5200d4042814b0145027e0428547013d028e34e889b015a12b204fc54f0a9a39a2042c14b06f2040c33886a5006a1aa41bd809f020a1a7404281290cda028c0c98e99002604942738685003a07ec0a3412585aa2d3c0a340a3820619c41bd81050d3a052c54c8085025219b444d86a9006a1a941bc846d0146150409240a3814631c41398a75048a1c9c0a34129820619c41bd81050d3a052c042889b0d4a2a1c08c8a99159a049403e86a5111a224c44b81278bfa0402092c27904ee05fc1758891112e2f4c44941198a9e15340eb8d7d1a9904160a5888d0a8e095c47f819114920b6c2258bed05d601f444d81f1015a2272081c01911310216031889b0ce21a9401a837b010a154c0c98a9919522b043048889111a125c09240858ce20dec44786a50d52018c446889b09be021445188751152229c45285610b1625843338a0514ba089c3ff87fd1002057c11b87b30e5a1f0c4ac813d0175021644d888d09be1a9410f80351126199c34587ff0ef6225c04285cb1122119418c40fd91a621ec46680fd109902b600188990a7e1aa401a837b111a021412b8075108a203c10480031132)) (q (ReplayFast.packedGroup 6 0x259400984670d62003416d8b2f0fd6007424a8c511c2e09046e881bf143605c4448401d800e0bac01780010012259433784670052226c00581cd09d6004c00682db165e1ebc13c814f1952012c44c83bd08de102c2d280c506ba0a542a1803b09e609a40a983cd025a224444a84b706d61572006c273162206ec6f840098b3616742cb8242800f0de4000804b113200bc0058a4917ae09dc1d5835d0a860cfc0858b2d00822c42000c0010612001c1bc82ef04ee00241d58117003a03ac1c94009911a002444c80010d3e1a8c184800704ee01f401782ef14921a842a68541009a35cc2048d5305160a8c4bf801303de0a94010842708460d0c225866d037e054c1e6800d09320b843f788cf0b92162c0b5400d801a19da010c2a5111a125407c84d5076a1094225800d079a19da006c7f10fea267c3d4851707fe2fec21a40098d3a0002003c0010d3a001c004800106121a8407f800d01f209d413b81170546088c0cc85470755003618482b112fe03b408b827d044606642a381dc801300242a7802f000200242a6869d06121a8c350802d0a8e150432281351442109c0ef8b9b033212ec066400980020c24350802f000e002400681d706762ba2006c00d1ae62c4419d8c82801b0a8c1e283ab147a00c2004c3590001001e000830904ee00041848bed029a0384530400180022264006802f0012152400380350196008444686a50a8e087c44d86a900a218040168057096201f402d804f0092033c40286cd0ffe1ccc1bd80fd0a2a211401a802f01961a944d586a90506151c44d827705d600942dc8685054a0e3456489d31051016e01784271a2a158c342829504ed00b623483768043000444c802f099a12541bd805115321a9400380090a8e087c00685490d5200d4446889b0c020ffc06787fd0e5a11f4058802d02720084204806508d202a2010c00111321a9401a86a9000e00bc0048547043e0144300837b01fa28ec0f0849511362234143805700410146000802f001a00242a4854706f6117402840578002226435280350d52001c01780090a8e087c061804906f603f4006854908961144300805183ae250422381f3172501264068807112e20742df88188043137c1ff80cf10061c1423d847d0f5212c4295852901aa2ab41cb8b4c8013001c006800111321aa4352837b111a226c0178021089611742348a990012012424a86831476075453a82a105d602c459487fd10061cb43d4847d07fe145a024c02f00022264006800700421174004854d0092139c3428d4f0ac6109a024c02f00421174000889906f6003400380090a9a0dcc336846900261454225889b123201245bc807d1622023c6a98085058200cc21385f3070e0ec41f140498d5200d435283790249002601780350d4a1544004803b05ae3922010c00700022264017800d00420244024855100123222024c02f0042000444c809119520dec006800711361534028842300ca0122028c4cb17360e82024c02f0a9a19bc2c480910d5200d435284230842353c6a984e704ee09e415282eb052605fc594842d0ffe17cc3de888f0ae6211443f88b51592206a010c00111320dec0068007005e1aa401a86a5113605ec2cf84eb050601242a68021023228ec211804f1a9e354c2738277054a0bac59487ff100a1ccc366888f108a0e344e98829105e2b244034049805e00d42a8833b0a020024210402185aa17840ea8203039e091a003c00111321a94017800d0a82150c29f86a9006a0dec44d811f153221140038ac106f208f4543859b0ffe0e9c17b87330d0a0bfc43940078002226429f86a50a82087c354803506f6226c54c8ac10ffe1ef4003817f004100362a2800c80432264352837b043e2114352889b15821ffc3de8873100a1b344008959040a225c4478007112620ac13f8239030609d444a863f05d608d406e400d8a96053c017800111320344352837b111a00340488515012a13ac44b85890a9e226401785830049003600088990d5200d4352837b113622342a7821f01fa137c006887f11b220dc44c86a511ca087c2df88e2801b000444c86a9006a1a9444d866700a21ff43d8854f001a21f44148883108618a4440400d829e000444c803511362234352866700a200842a7805b0ffa1ec440089590f861cb4006813b06f600bc2058049104a20ec1db8835106617f407b88390b762dfc064805700ee089a010c7fd0f86153c010405b85ae0a5408b827c80a3153c6d540498a9e000444c86a9006a1a9444d821f1b561ff440287c30d9a0084152815105460bac050827f15ba225a010c02f01a21a943428a430091003644c86a5063a04dc46c858f1069001e65482050ae6224a000c00d000215044c08c5905fa001c2a18d730309001e0a68a610546326c166800680030034356800d01be185c62c817f1302000402d8671111a226c017840b03fe26642208499004225942c4804d09e6055c19c8121112e10dc0118c3b0ca6199c3f887f30fd62e7c3e987fd07ce0fa41e088e30f661f1c392832f055e18ec2bf878d03462eb4105813f03c501362a68d4a8043260417e83150ce2226c1438ca905d20b3c1ff854d009a1fac33b82a514a635cc63d400d80b619c435880510ce2016c44d8001111a00bc006802108ba117c03f84df1136029433388d9013a238a052c88d1136) (ReplayFast.packedGroup 6 0x261ff8009049e094435f83510e221ebc3e88557098a0592004c3ff00121b9c04087c500ad00be017869f007a001c019802f003e226c0068ca900020a2c0388d7e805f00cc00686b10052223444b80331132014401e8205000e087c017888b006a1d4c4ac82b8805f00cc44c8051085601840174033807a224c02880070096223434e889b09be00f4352800110ba199c4398d85100a225c36680331055001e0038025007a001c0358041001700144468051001a000442e889b00e6137c26184970016229440882f10cce04bc13789790d1d01ce0288005111a226c26f84c30002224c333837100e6200a022c063001a000c000885d10ea1c643fa87a900a220440978ca1051614aa003c03d008a001c0488af6800f00f44498051007a011403d806b0d4a1a74000889b1952141c2a6807f06e21c4c40187a9002617f44078b17111622442288bd307e2059c161817f092a025413a83d502de39b4047819d03b619b4110800680ff136454d8d450a26036a017c051093200341458897101e21cc41582c308ae00ba022c03d001a0114358807f00b6007a03fc8730002217444c8045113600f4654800d05161ac4035801300f6141c03f87fd0fda16741d183cd0e3212542a68e6d084e09ac66a835680ff0004592885c80f700f457b40719132014444d800110ba2014366882b101e1f6443940458d3e00f4038804508ba01ea022c66f0a82167c0b4818d008901ee34f8029111a01ac2258541113200341458051093200041e68d130fea01ce3d482c280e30b7c136406b801a0004035807b040213ac234807100e61a7400a81b704e2335419b407b808201ae2a0805500d501de1598dc480df01bc446405580a2226c01e84b9111a137c006800110ba06d40578ca900c601bc352889909f6000c02a406f80c6014444d88971116222404f889080d700f43224055982a21d201ec055007a1a94059403d8a7e0154352889700aa151c01e806a80d301a43d382c280d7012c44686a500a2000442e869d10e6226c17884df0d221fe4034403d84ae00f2034c9ab0b06074a02bc5a90362169a01ec03d1115015601e888b001a015c2cb8593002a03c403481a500a9015e74c807b001a259402a86b0807b015c08186a5112e10ac02b800d00de3284000885d00d62234028828d08da23fc444849705861e8c3d6872d0d9a00f4407882b01a621ca037c69d0d4a151c44d8057001a10ac566800100d6223410f84b100fa09e413b82db032a065c18980150226029c2a483d080d700a4032806980f6003435840658a8e012a02bc0010116015a030c451101d015e243807b00ad016e006809108ba117a02bc597034100c6333803117550146006888e809b0034447888b0052223426d800110ba1a7444c82ad0932203c68e8451028901261418873003e006c44b4043803e00341418219055201e200dc015001a0104035869d00362112020c69d0205006e000885d11320ab4014888d003e081400b874f0fa601042a082d900350106000885d001a087c05b85bd07f500ee14b81a8806b007c44b88731056005400680f10067203c017c23900022174633879105e20ab45c8889a804f330c00b874e803f007c3528899012e006200fc6a51132000c44488930d4a0054006801f067a269c000869f1136009c3a7809b15ee3602013c89b00022c5c44d8015001a0cf44d388990c8a000442e800d00fe13cc172887d106a206466d88da803f21143528899002a0034000885d10e6005c3a7869f113633e4178866700d6330a006c00d0d560dec33886a11136119c00f8a870155007e0178873003e225c01988250a7e009a019c00110ba0dec43986a1113601a4422402f805e007a018c5fd1b0d00be23380be803f21cc44b802f003e000442e837b0ce21a8444d82f1055a00c44468035079a00ca01ac82f04f622ca019c2ad05e219a42768aef182e20142e486cd045900c6000846715fe12d46cd8e6e805f225c43984670cde167c00f837b0d42226c000885d005e069406b402f800221741bd82ad0d42226c17884670cde167c4d5801f0ce20a1411c856b0116206403788130b922dbc3348301043e13b4021888c805b08f415f4021912e000442e8017004630942de8020804b1a94081402191b601cc40e401d8f460b0a006c01906f5002e43a849710f500261ff86590869001e2168426800300bc0008029000e07942a384bf096a12f404c878f0d61001e0038001005e002422e8965061a2ba421287e518a20034005833f0afa2ed41ee8e6904862d1c1068be4801700bc000800b165a31b41828dde801b151429f811e801300bc000800d000e00242a2853f0a860b9c0878d53003a1064063401d800200bc2a2854306ba001c0258029084e12f42608c511bee084c35885e3144e375c030400d88ce187473740098002012c44c828b000e00bc014889b001600242a58549034a0d7430b800d05d60c1417e80330b4a125409087eb12a60cd434786690bd62aa411f8848801b304c1d54009800e00040258899005e002c173800905d609d40a78551185213ac28c82428013000402588990052001c4d388910cb632a414584f3005e226c59783010f5e1fac15285570aaa04840a98343092a09a42138c83171605d2003c00100962264014889b005e002c0e6800705d60bf400484eb0cde))) (q (q (ReplayFast.packedGroup 6 0x14424b83f9000e0a0c000885d10e6092420584c300c60a9c01d40159112004400a80190a6a0174029869a8033006444940158032224c00680090d6200440048075002a117400380210a8e087c42280511136223426f887311360024028800110ba0c9456387668043001c0258509141a21aa00fc009112d0076046846500bd00662b680190cce226c00f80190cce226c014888d0ada0044004800700a2000442e8845111221cc44b82a708ba02444b28a87113216244488499002e241454f80f30b922e7c3e987f30fd6056c0b183430f8e1c9405d8501005a225200cc56d002200240038051001a000442e888908ba006444c8d6b003a33dc010845f12ca21144398897112200a444685890492005c4828a9f01e6172424c823b0f761f4c3f987eb173e056c0b18433080a1f1c39d872515ae02ec1084021800e00642b6801d00022264004800d199a007e0088009000e21cc44b804300350076008845d000e0034000885d150e08640248d28803315b40088009000e0034000885d0122006410c8049108a21cc44b882b0062226a00cc011012219c422e869d002200240038051001a000442e889b0a460f0c05a83b7010617f4018868d109e201418c89f280230044444801919f60064449888b000622640088019000a22340288009112e000442e802700c60a340b684971b0a03d4043401980222224008800d00c6002401180391136001c006800110ba339c2914011800e211400488970002217412480110012001c0068019047a007444d86b109c222344458b1702f22a8a00ec011003213ac2c4823d003e001c000885d0d3a226444881871115006600c889b00022174028880f10e6222c58b819e8033014400c800d00022174014888d0d3a22641458499002e007200fc011002a224a008c011003e11a443980210052223434e889300a2226424c8007000235ac42e8009112e009438c87f70d9a00ac6f18849105e024c11c827f064200dc091804f192d00ae02884990002217438c87f107fe19ac5178027800e2112012c899000e346a010c01110e6002444b8007001a000442e889b05e22ca440286cd1a01007e4398007108a014400f828d000e0044026800900a2000442e889b195236145638324803f004400480070002217445a884910ee20bc45c8031009a226a008c011003e164c275888b113621cc3348051051a001c00680010702217200fc00110ba004444d800d0012001c44b801f0cd205e4291401f909221dc41788b312ea2eaa008c009000e00442c988970d3a22644488873108a038c415401980c2222a008c0290012001c028800d09d61a7444b8547002221cc03082168023002410f8029111a001c028800d0002217444c88971ad60a2c24c887300d20b0c2a987a30f5a008400b86cd15b22092004c69f0d4a2264000885d000e00340088d93001a226c00486a51132000c003800110ba006442388751556005c17880750e9e124a00cc89b0c9a004400485950d4a2264003805100022174275828300322ec400f884310120bc438a8059111a1254117401f800e002444d800110ba1a9444c859509d6003400b8478803319a42f58849105e204c00b874f0fb1004644d80090d4a22640018007003219a412b80111139006644d86a51132000c000885d000e014400c884710ea005c178874f0ffa2e5c0d78ba08033002400ac007002314fc06540098d4a009434f80090022003444d80071132117c22e828b108a000442e804710e5004644d805b0e5d0026006869f113600943528899000e000442e80090022199c6b7885109d6009a008c009001a1a7c01286a51132001c000885d0a46197c1e48011003e0a2a008c0071086226c028800110ba336427588088013003434f889b0d4a001c000885d0b3233e400f872e800f001c352889900220062003c03d00a20044002888d0baa00f40088005111a018c003821f0012225c028800d0002217400a8e9911122b341ef800311321a7444d806f153232a4345887311260bc41eb81270aa61ffc3fe83e911161dec39e8431085e093c128839a802b0044003803d0002162400a802b1132000c033402b807a00542c48011000a22340038009112e0034449889500f22b340b68b3700fa049a00ac59b0022040c34e805500110046004800d040211a400a8077007d0026003803d00a2000442e802f0012004410f8035021622340058033081602444b28899020e162443984990a1e1fc43f987eb0f6625643e38725112a169c2d4802b038a07240e38893112e224405d8a18806722240178011007a0024005802380062e42005c05b00150046004802f007a0034000885d0d4a1a7c17181a71132226c0dc8063000a000c452887506de199c60a4009805e001c01e800d00022174011889b195200cc00486a505c62264236850709e60f3460b88728013001c01e80231952000444d802f006635fc40089590ffe1ef4028800d043e21cc008888d006a224c40788971122222c0a4858307e210cc2288008806b00bc009820e80230044283810a806700341454023805e001c028800d0052223434f88730d3a22641458499008a141c66980230f46203c097852b08a2222a004c19b04aa000442e828d07fe19ac504871306c2203c44a8891025e07a4004802b16fe1f243e587c30f5204343e9852f01f5) (ReplayFast.packedGroup 3 0x121c4224007800a00243568006801300143518899000a1ab444b8009040a20ac2158cfb1126000442e889b0bfa312452688450ffe1ff440087bd0e5a2564257818101d21dd400582bb1119002e146800110ba0ffc24c818a8013224c44c8005000221743568897000e1a8c283889b108a17f400b87fd1499001e00281490e1d001600a805108160064002888d092e0044003800d001201e4021801f0146226c00d88728013004400a80190006226400481930016119444b801d1136224c33385fd06322242005c01500062264008801900121a740054019800e211400a800311320064032888c80330054008807504ae)) (q (ReplayFast.packedGroup 2 0x222c002800110ba211435486ad1132347444b89650016199c4498ac300ea095c448880f0fba20aa005c89900022174005806d0229002e32f800e80131abc0024007800a001c357888e800f001435480070016226c00686690011003600280890026046a005c6a3000900260038899000a1ab4000885d1892) (ReplayFast.packedGroup 1 0x1400088890006094a000c0050d46001c44580051136000435686a90012052422e81ed12c90026003888b113600044b28bb10b2e0692000c009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825122 : (runProg 6 (evenMask 217) (s1825122,get4 s1825122 0) p1825122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h60 h61 h64 h89 h91 h92 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s1825122 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),(R u57 Z2078 57),Z2813⟩,⟨⟨Z481,Z4097,Z481,Z481⟩,Z1387,(R Z2302 u61 61),(R u128 Z3199 128)⟩,⟨(R u7 Z695 7),(R u91 Z1566 91),Z2412,Z3445⟩,⟨Z902,(R Z1874 u5 5),Z2630,Z3715⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4030,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),Z2847⟩,⟨⟨Z557,Z4115,Z557,Z557⟩,(R (R Z1479 u89 89) u125 125),Z2337,(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u71 Z732 71),(R Z1613 u64 64),Z2437,Z3522⟩,⟨Z962,(R u6 Z1921 6),Z2700,Z3758⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4049,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1202,Z2205,(R Z2885 u64 64)⟩,⟨⟨Z612,Z4133,Z612,Z612⟩,Z1497,Z2362,Z3327⟩,⟨(R u1 Z804 1),(R u113 (R u65 Z1685 65) 113),(R u121 (R u113 Z2519 113) 121),Z3595⟩,⟨Z1004,(R u7 Z1965 7),Z2758,Z3801⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4080,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1293,(R u124 Z2255 124),(R u57 Z2954 57)⟩,⟨⟨(R u6 Z650 6),Z4152,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1528,Z2386,Z3382⟩,⟨Z860,Z1760,(R u113 Z2571 113),Z3644⟩,⟨Z1057,(R u71 Z2004 71),Z2788,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1116 7),Z2086,Z2818⟩,⟨⟨(R u91 Z503 91),(R (R Z4102 u36 36) u100 100),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1431,Z2317,Z3231⟩,⟨(R u7 Z703 7),(R u91 Z1573 91),Z2420,Z3469⟩,⟨(R (R Z924 u3 3) u27 27),Z1883,Z2647,Z3721⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4035,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R Z2169 u122 122),Z2854⟩,⟨⟨(R Z576 u92 92),Z4119,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1483,Z2342,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z751,(R u128 Z1629 128),(R Z2456 u64 64),Z3546⟩,⟨Z967,(R u70 Z1935 70),(R (R Z2722 u49 49) u61 61),Z3762⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4053,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),(R (R Z2222 u105 105) u123 123),(R u128 Z2903 128)⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,Z1508,Z2368,Z3335⟩,⟨(R u65 Z824 65),Z1710,(R u121 (R u113 Z2528 113) 121),Z3610⟩,⟨Z1022,(R u7 Z1973 7),Z2764,Z3808⟩⟩,⟨⟨⟨Z454,Z4084,Z454,Z454⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u124 Z2265 124),(R u57 Z3011 57)⟩,⟨⟨(R u70 Z664 70),Z4157,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1533,Z2390,Z3390⟩,⟨Z873,Z1783,Z2586,Z3663⟩,⟨(R u6 Z1073 6),Z2025,Z2797,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4021,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1124 7),Z2138,Z2823⟩,⟨⟨(R u91 Z516 91),(R (R Z4106 u36 36) u100 100),(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1454 u61 61),(R (R Z2327 u105 105) u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R u91 Z1579 91),Z2425,Z3495⟩,⟨(R u91 Z933 91),Z1895,Z2660,Z3733⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4039,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z2183,Z2860⟩,⟨⟨Z580,Z4124,Z580,Z580⟩,Z1487,Z2348,(R u128 Z3314 128)⟩,⟨(R Z760 u8 8),(R u1 Z1649 1),(R Z2461 u64 64),Z3564⟩,⟨Z978,(R u70 Z1944 70),(R u113 Z2738 113),Z3776⟩⟩,⟨⟨⟨Z424,Z4057,Z424,Z424⟩,(R u57 Z1235 57),Z2230,(R u57 Z2918 57)⟩,⟨⟨(R Z631 u69 69),Z4142,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1513,Z2377,Z3352⟩,⟨(R u113 (R u65 Z837 65) 113),Z1727,(R u113 Z2537 113),Z3616⟩,⟨Z1034,(R u7 Z1978 7),Z2768,Z3826⟩⟩,⟨⟨⟨Z463,Z4089,Z463,Z463⟩,(R (R Z1321 u92 92) u122 122),Z2278,Z3158⟩,⟨⟨(R u70 Z673 70),Z4163,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1538,Z2396,Z3415⟩,⟨Z884,(R (R Z1795 u67 67) u100 100),(R Z2615 u49 49),Z3690⟩,⟨(R u70 Z1089 70),(R Z2061 u72 72),Z2805,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4025,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1132,Z2154,Z2838⟩,⟨⟨Z528,(R (R Z4111 u36 36) u100 100),Z528,Z528⟩,Z1468,Z2332,(R u128 Z3247 128)⟩,⟨(R u71 Z726 71),(R Z1609 u64 64),Z2431,Z3512⟩,⟨(R Z947 u67 67),(R u6 Z1912 6),(R u124 Z2684 124),Z3746⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4043,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1181,Z2195,(R Z2880 u64 64)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1492,Z2358,Z3320⟩,⟨(R Z789 u72 72),(R u65 Z1673 65),(R u128 Z2473 128),Z3570⟩,⟨(R Z998 u92 92),(R u70 Z1951 70),Z2753,Z3784⟩⟩,⟨⟨⟨Z433,Z4062,Z433,Z433⟩,Z1277,(R (R Z2248 u36 36) u60 60),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩,⟨⟨(R u6 Z642 6),Z4147,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1518,Z2382,Z3375⟩,⟨Z850,(R (R Z1743 u66 66) u100 100),(R Z2564 u49 49),Z3632⟩,⟨Z1048,(R u71 Z1999 71),Z2782,Z3830⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4093,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R (R u91 (R Z1372 u89 89) 91) u92 92) u123 123),Z2291,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z679 70),Z1550,Z2404,Z3434⟩,⟨(R Z894 u66 66),Z1858,(R Z2620 u49 49),Z3708⟩,⟨(R u70 Z1097 70),(R u57 Z2070 57),Z2809,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u57 Z2080 57),Z2814⟩,⟨⟨Z487,Z4098,Z487,Z487⟩,Z1389,Z2304,(R u128 Z3200 128)⟩,⟨(R u7 Z697 7),(R u91 Z1567 91),Z2413,Z3446⟩,⟨Z905,(R Z1875 u5 5),(R u113 Z2636 113),Z3716⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4031,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R (R Z2166 u105 105) u122 122),Z2849⟩,⟨⟨Z562,Z4116,Z562,Z562⟩,(R (R Z1480 u89 89) u125 125),Z2339,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z739,(R u128 Z1617 128),Z2440,Z3524⟩,⟨Z963,(R u6 Z1923 6),Z2703,Z3759⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4050,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1210 u72 72),(R (R Z2217 u105 105) u123 123),(R u128 Z2894 128)⟩,⟨⟨Z613,Z4134,Z613,Z613⟩,Z1499,Z2363,Z3328⟩,⟨(R u1 Z806 1),Z1693,(R u121 (R u113 Z2522 113) 121),Z3596⟩,⟨Z1009,(R u7 Z1967 7),Z2759,Z3803⟩⟩,⟨⟨⟨Z450,Z4081,Z450,Z450⟩,Z1294,Z2256,(R u57 Z2955 57)⟩,⟨⟨(R u6 Z651 6),Z4153,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1529,Z2387,Z3384⟩,⟨Z863,Z1763,(R u113 Z2573 113),Z3645⟩,⟨(R u6 Z1060 6),Z2005,Z2791,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1118 7),Z2117,Z2819⟩,⟨⟨(R u91 Z506 91),(R (R Z4103 u36 36) u100 100),(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1450 u61 61),(R (R Z2323 u105 105) u125 125),(R (R Z3232 u61 61) u64 64)⟩,⟨(R u7 Z706 7),Z1575,Z2421,Z3470⟩,⟨(R u91 Z926 91),Z1886,Z2648,Z3722⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4036 u36 36) u100 100),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),Z2170,Z2855⟩,⟨⟨(R Z577 u92 92),Z4121,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1484,Z2343,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z752,(R Z1634 u92 92),(R Z2458 u64 64),Z3557⟩,⟨Z969,(R u70 Z1938 70),(R (R Z2726 u49 49) u61 61),Z3763⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4054,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),Z2223,Z2908⟩,⟨⟨Z625,Z4139,Z625,Z625⟩,Z1509,Z2372,Z3337⟩,⟨(R u113 (R u65 Z828 65) 113),(R (R Z1715 u2 2) u36 36),(R u121 (R u113 Z2529 113) 121),Z3613⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),Z2765,Z3809⟩⟩,⟨⟨⟨Z457,Z4085,Z457,Z457⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R u124 Z2268 124),(R u57 Z3013 57)⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,Z2392,Z3408⟩,⟨Z876,Z1786,(R Z2593 u122 122),Z3665⟩,⟨(R u6 Z1074 6),(R (R Z2033 u8 8) u36 36),Z2800,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4022,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1126 7),Z2140,Z2824⟩,⟨⟨(R u91 Z519 91),(R (R Z4107 u36 36) u100 100),(R u91 Z519 91),(R u91 Z519 91)⟩,Z1456,(R (R Z2328 u105 105) u125 125),(R Z3236 u64 64)⟩,⟨(R u71 Z720 71),Z1584,Z2427,Z3500⟩,⟨(R u91 Z935 91),(R Z1901 u69 69),(R u124 Z2675 124),Z3735⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4040,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1172,Z2191,Z2862⟩,⟨⟨Z587,Z4125,Z587,Z587⟩,Z1488,Z2351,Z3317⟩,⟨(R Z761 u8 8),(R u1 Z1653 1),(R u128 Z2464 128),Z3566⟩,⟨Z981,(R u70 Z1946 70),(R u113 Z2739 113),Z3778⟩⟩,⟨⟨⟨Z425,Z4058,Z425,Z425⟩,(R Z1237 u27 27),Z2236,(R u57 Z2921 57)⟩,⟨⟨Z633,Z4143,Z633,Z633⟩,Z1514,Z2378,Z3353⟩,⟨Z845,Z1736,Z2541,Z3617⟩,⟨Z1035,(R u71 Z1988 71),Z2770,Z3827⟩⟩,⟨⟨⟨Z466,(R (R Z4090 u36 36) u100 100),Z466,Z466⟩,(R u91 Z1365 91),Z2280,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4164,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1543,Z2398,Z3417⟩,⟨Z886,(R (R Z1796 u67 67) u100 100),(R Z2616 u49 49),Z3696⟩,⟨(R u70 Z1091 70),(R (R Z2062 u72 72) u100 100),Z2806,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4026,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),Z2156,Z2839⟩,⟨⟨Z550,(R (R Z4112 u36 36) u100 100),Z550,Z550⟩,(R (R Z1476 u89 89) u125 125),Z2333,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z727 71),(R Z1610 u64 64),Z2432,Z3517⟩,⟨Z951,(R u6 Z1915 6),(R u124 Z2688 124),Z3749⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4044,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1184 u8 8),Z2196,(R Z2881 u64 64)⟩,⟨⟨(R Z601 u5 5),Z4130,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1493,Z2359,Z3321⟩,⟨Z792,(R u113 (R u65 Z1676 65) 113),(R u128 Z2475 128),Z3589⟩,⟨(R Z1001 u92 92),Z1952,Z2754,Z3786⟩⟩,⟨⟨⟨Z437,Z4077,Z437,Z437⟩,Z1290,Z2250,(R u57 Z2951 57)⟩,⟨⟨(R u6 Z644 6),Z4148,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1519,Z2383,Z3376⟩,⟨Z854,(R Z1744 u66 66),(R Z2565 u49 49),Z3633⟩,⟨(R Z1051 u69 69),(R u71 Z2000 71),Z2783,Z3833⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4094,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R (R u91 Z1373 91) u92 92) u123 123),(R Z2297 u61 61),(R Z3183 u61 61)⟩,⟨(R u7 Z688 7),(R Z1555 u27 27),Z2409,Z3437⟩,⟨(R Z895 u66 66),Z1860,(R u113 Z2621 113),Z3710⟩,⟨(R u70 Z1099 70),(R u57 Z2072 57),Z2810,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3886,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1110,(R u57 Z2081 57),Z2815⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4100,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1392,Z2306,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z700 7),(R u91 Z1571 91),Z2415,Z3456⟩,⟨Z911,Z1880,Z2639,Z3718⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4032,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R (R Z2167 u105 105) u122 122),Z2850⟩,⟨⟨Z568,Z4117,Z568,Z568⟩,Z1481,Z2340,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z746,(R u128 Z1622 128),Z2444,Z3540⟩,⟨Z964,(R u6 Z1924 6),Z2704,Z3760⟩⟩,⟨⟨⟨Z391,(R (R Z4051 u36 36) u100 100),Z391,Z391⟩,(R Z1213 u72 72),(R (R Z2219 u105 105) u123 123),(R u128 Z2896 128)⟩,⟨⟨Z616,Z4135,Z616,Z616⟩,Z1500,Z2365,Z3331⟩,⟨(R u1 Z809 1),Z1698,(R u121 (R u113 Z2523 113) 121),Z3602⟩,⟨Z1013,(R u7 Z1968 7),Z2760,Z3805⟩⟩,⟨⟨⟨Z451,Z4082,Z451,Z451⟩,Z1295,(R u124 Z2259 124),(R u57 Z2956 57)⟩,⟨⟨(R u6 Z653 6),Z4154,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1530,Z2388,Z3385⟩,⟨(R Z866 u2 2),(R (R Z1768 u3 3) u36 36),(R u113 Z2577 113),Z3651⟩,⟨(R u6 Z1063 6),Z2011,Z2792,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4019,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1120 7),Z2121,Z2820⟩,⟨⟨(R u91 Z510 91),(R (R Z4104 u36 36) u100 100),(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1451 u61 61),(R (R Z2325 u105 105) u125 125),(R (R Z3233 u61 61) u64 64)⟩,⟨Z709,Z1576,Z2422,Z3472⟩,⟨Z928,Z1889,Z2651,Z3725⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4037,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z2171,Z2856⟩,⟨⟨(R Z578 u92 92),Z4122,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1485,Z2345,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z755,(R u1 Z1644 1),(R Z2459 u64 64),Z3559⟩,⟨Z973,(R u70 Z1940 70),(R u113 Z2733 113),Z3764⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4055,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1226 57),Z2224,(R u57 Z2914 57)⟩,⟨⟨(R Z627 u69 69),Z4140,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1510,Z2374,Z3339⟩,⟨(R u65 Z830 65),(R (R Z1716 u2 2) u36 36),(R u121 (R u113 Z2531 113) 121),Z3614⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),Z2766,Z3816⟩⟩,⟨⟨⟨Z459,Z4086,Z459,Z459⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2271 u100 100),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1536,Z2394,Z3412⟩,⟨Z880,Z1789,Z2594,Z3666⟩,⟨(R u6 Z1077 6),(R (R Z2034 u8 8) u36 36),Z2801,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4023,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1127 7),Z2141,Z2835⟩,⟨⟨(R Z522 u67 67),(R (R Z4108 u36 36) u100 100),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1457,Z2329,(R u128 Z3245 128)⟩,⟨(R u71 Z721 71),Z1587,Z2429,Z3501⟩,⟨(R u91 Z939 91),Z1905,(R u124 Z2678 124),Z3737⟩⟩,⟨⟨⟨Z368,Z4041,Z368,Z368⟩,Z1176,Z2193,Z2863⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,Z1490,Z2356,Z3318⟩,⟨(R Z763 u8 8),(R u1 Z1655 1),(R u128 Z2467 128),Z3568⟩,⟨Z987,(R u70 Z1949 70),(R u113 Z2745 113),Z3780⟩⟩,⟨⟨⟨Z428,Z4059,Z428,Z428⟩,Z1269,(R (R Z2244 u36 36) u60 60),(R u57 Z2922 57)⟩,⟨⟨(R u6 Z635 6),Z4145,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,Z2379,Z3372⟩,⟨Z847,(R (R Z1741 u66 66) u100 100),(R Z2562 u49 49),Z3619⟩,⟨Z1039,(R u71 Z1993 71),Z2771,Z3828⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4091,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u92 92) u123 123),Z2283,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4167,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1544,Z2399,Z3424⟩,⟨Z889,Z1852,(R Z2618 u49 49),Z3706⟩,⟨(R u70 Z1093 70),(R (R Z2063 u72 72) u100 100),Z2807,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4027,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z2158,Z2843⟩,⟨⟨Z552,Z4113,Z552,Z552⟩,(R (R Z1477 u89 89) u125 125),Z2335,(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u71 Z729 71),(R Z1611 u64 64),Z2433,Z3519⟩,⟨Z952,(R u6 Z1918 6),(R u124 Z2691 124),Z3756⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4046,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1190,Z2201,(R Z2883 u64 64)⟩,⟨⟨(R Z602 u5 5),Z4131,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1494,Z2360,Z3323⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),Z2483,Z3591⟩,⟨(R Z1002 u92 92),Z1958,Z2755,Z3787⟩⟩,⟨⟨⟨Z440,(R (R Z4078 u36 36) u100 100),Z440,Z440⟩,Z1291,(R u124 Z2252 124),(R u57 Z2952 57)⟩,⟨⟨(R u6 Z647 6),Z4149,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1525,Z2384,Z3378⟩,⟨Z856,(R (R Z1745 u66 66) u100 100),(R Z2566 u49 49),Z3635⟩,⟨(R Z1053 u69 69),(R u71 Z2002 71),Z2784,Z3835⟩⟩,⟨⟨⟨Z474,Z4095,Z474,Z474⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2299 u61 61),(R Z3184 u64 64)⟩,⟨(R u7 Z691 7),(R u91 Z1561 91),Z2410,Z3441⟩,⟨(R Z896 u66 66),Z1866,(R u113 Z2623 113),Z3712⟩,⟨(R u70 Z1100 70),(R u57 Z2074 57),Z2811,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1113 7),(R u57 Z2083 57),Z2817⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z4101,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1428,Z2311,Z3211⟩,⟨(R u7 Z701 7),(R u91 Z1572 91),Z2419,Z3467⟩,⟨(R (R Z919 u3 3) u27 27),Z1881,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4034,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R (R Z2168 u105 105) u122 122),Z2853⟩,⟨⟨(R Z574 u92 92),Z4118,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1482,Z2341,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z749,(R u128 Z1628 128),Z2446,Z3545⟩,⟨Z966,(R u6 Z1925 6),(R (R Z2721 u49 49) u61 61),Z3761⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4052,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1214 u72 72),(R (R Z2220 u105 105) u123 123),(R u128 Z2902 128)⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,Z1502,Z2366,Z3333⟩,⟨(R u65 Z821 65),Z1701,(R u121 (R u113 Z2525 113) 121),Z3606⟩,⟨Z1019,(R u7 Z1971 7),Z2761,Z3806⟩⟩,⟨⟨⟨Z453,Z4083,Z453,Z453⟩,Z1312,(R u124 Z2261 124),(R u57 Z3010 57)⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,Z1531,Z2389,Z3386⟩,⟨(R Z868 u2 2),(R (R Z1769 u3 3) u36 36),Z2579,Z3661⟩,⟨(R u6 Z1067 6),Z2019,Z2796,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z4020 u36 36) u100 100),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1122 7),Z2124,Z2821⟩,⟨⟨(R u91 Z512 91),(R (R Z4105 u36 36) u100 100),(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1453 u61 61),(R Z2326 u125 125),(R (R Z3234 u61 61) u64 64)⟩,⟨(R u71 Z714 71),(R u91 Z1578 91),Z2424,Z3488⟩,⟨(R u91 Z929 91),Z1892,Z2654,Z3729⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4038,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,Z2179,Z2859⟩,⟨⟨(R Z579 u92 92),Z4123,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1486,Z2346,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z758,(R u1 Z1647 1),(R Z2460 u64 64),Z3563⟩,⟨Z974,(R u70 Z1941 70),Z2736,Z3775⟩⟩,⟨⟨⟨Z421,Z4056,Z421,Z421⟩,(R u57 Z1234 57),Z2227,(R u57 Z2917 57)⟩,⟨⟨(R Z628 u69 69),Z4141,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2376,Z3341⟩,⟨(R u113 (R u65 Z834 65) 113),Z1724,(R u121 (R u113 Z2532 113) 121),Z3615⟩,⟨Z1032,(R u7 Z1977 7),Z2767,Z3823⟩⟩,⟨⟨⟨Z460,Z4088,Z460,Z460⟩,(R (R Z1320 u89 89) u122 122),Z2276,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1537,Z2395,Z3413⟩,⟨Z882,(R (R Z1794 u67 67) u100 100),Z2600,Z3689⟩,⟨(R u70 Z1086 70),Z2040,Z2802,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4024,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),Z2142,Z2836⟩,⟨⟨Z527,(R (R Z4109 u36 36) u100 100),Z527,Z527⟩,Z1462,Z2330,(R u128 Z3246 128)⟩,⟨(R u71 Z723 71),Z1590,Z2430,Z3510⟩,⟨(R u91 Z942 91),(R u6 Z1909 6),(R u124 Z2682 124),Z3739⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4042,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1178,Z2194,Z2865⟩,⟨⟨Z596,Z4127,Z596,Z596⟩,Z1491,Z2357,Z3319⟩,⟨(R Z786 u72 72),(R u65 Z1670 65),(R u128 Z2471 128),Z3569⟩,⟨Z993,(R u70 Z1950 70),(R Z2750 u125 125),Z3782⟩⟩,⟨⟨⟨Z431,Z4061,Z431,Z431⟩,Z1275,(R (R Z2247 u36 36) u60 60),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z638 6),Z4146,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,Z2381,Z3373⟩,⟨Z849,(R (R Z1742 u66 66) u100 100),(R Z2563 u49 49),Z3620⟩,⟨Z1045,(R u71 Z1997 71),Z2776,Z3829⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4092,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u92 92) u123 123),Z2285,(R (R Z3181 u61 61) u64 64)⟩,⟨(R u70 Z677 70),Z1549,Z2401,Z3427⟩,⟨(R Z892 u66 66),Z1857,Z2619,Z3707⟩,⟨(R u70 Z1095 70),(R u57 Z2067 57),Z2808,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4028,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z2161,Z2846⟩,⟨⟨Z553,Z4114,Z553,Z553⟩,(R Z1478 u125 125),Z2336,(R u128 (R u124 Z3295 124) 128)⟩,⟨(R u71 Z730 71),(R Z1612 u64 64),Z2435,Z3521⟩,⟨Z953,(R u6 Z1920 6),(R Z2696 u100 100),Z3757⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4047,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,Z2203,(R Z2884 u64 64)⟩,⟨⟨Z610,Z4132,Z610,Z610⟩,Z1496,Z2361,Z3325⟩,⟨(R u1 Z798 1),(R u113 (R u65 Z1682 65) 113),(R u121 (R u113 Z2516 113) 121),Z3593⟩,⟨(R Z1003 u92 92),(R u7 Z1962 7),Z2757,Z3789⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4079,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1292,Z2253,(R u57 Z2953 57)⟩,⟨⟨(R u6 Z648 6),Z4151,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1526,Z2385,Z3380⟩,⟨Z858,Z1746,(R u113 Z2570 113),Z3641⟩,⟨(R Z1056 u69 69),(R u71 Z2003 71),Z2787,Z3837⟩⟩,⟨⟨⟨Z478,Z4096,Z478,Z478⟩,Z1386,(R Z2300 u61 61),(R u128 Z3198 128)⟩,⟨(R u7 Z694 7),(R u91 Z1565 91),Z2411,Z3443⟩,⟨Z898,Z1869,(R u113 Z2624 113),Z3713⟩,⟨(R u70 Z1102 70),(R u57 Z2076 57),Z2812,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825122 ok1825122)
