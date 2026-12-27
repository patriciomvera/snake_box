import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2471386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 17046683665) (lf 55528357437477) (lf 55528357437477)) (lf 14161600707) (lf 69825364418591)) (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 139652204838996) (lf 12550791339) (lf 12550791339)) (lf 7315497035) (lf 62129454243881)) (node (node (lf 47830836371475) (lf 3408241) (lf 47830836371475) (lf 47830836371475)) (lf 3959840787) (lf 14698586323) (lf 139104127590605)) (node (node (lf 6241361947) (lf 16643981317) (lf 6241361947) (lf 6241361947)) (lf 855787295844221082) (lf 104576584825608357357961290) (lf 25233924200))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 102265856147496) (lf 56628540153895) (lf 56628540153895)) (lf 125908377182403) (lf 193520355475488)) (node (node (lf 1187857) (lf 3260747) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 118209782210711) (lf 3506553) (lf 118209782210711) (lf 118209782210711)) (lf 11946721428) (lf 1531274456545656852) (lf 16175194287)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 999920078253867210) (lf 1711436586065690716))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 125356540198966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 5570224147) (lf 3539287) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 14966989007) (lf 15906463915)) (node (node (lf 119307280490633) (lf 3506559) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 990910679573102740) (lf 62129454063665)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 8389369933) (lf 1720444884832075870))) (node (node (node (lf 368669) (lf 3178801) (lf 368669) (lf 368669)) (node (lf 1044931881915957412) (lf 14227767368) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12101532530700077006856) (lf 131407277777095)) (node (node (lf 10182728842672787832836) (lf 3424613) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7583703087) (lf 7583965257) (lf 13429788193594314162220)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665770) (lf 122609976533143) (lf 9445818464107210014928)) (node (node (lf 1335331) (lf 14227767313) (lf 1335331) (lf 1335331)) (lf 4228259873) (lf 1135028616360984732) (lf 141304358969585)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 102264782405656) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 647215) (lf 3162439) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 131955757547606) (lf 3020251173) (lf 3020251173)) (lf 6241755205) (lf 66528037642341)) (node (node (lf 84023517438318590189256710) (lf 3506545) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1466515) (lf 14430134467) (lf 69826572574823)) (node (node (lf 4093878293) (lf 17046683653) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 104576584816600607743361050) (lf 17181909208))) (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 119858042454056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1026937276495052932) (lf 6913040483)) (node (node (lf 663569) (lf 3211601) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 136354877866086) (lf 12684992677) (lf 12684992677)) (lf 5436465227) (lf 136905372803301)) (node (node (lf 7896026205551422750854) (lf 3375485) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405335) (lf 121510330785989) (lf 140203907735759)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 999919527894007962) (lf 1711436585126035516))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 138550679928886) (lf 1384489) (lf 1384489)) (lf 127008023109831) (lf 129757943210180)) (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 16040714443) (lf 130857723052202)) (node (node (lf 972865490711134356) (lf 1089543) (lf 972865490711134356) (lf 972865490711134356)) (lf 991287) (lf 1540282755446358086) (lf 13577312604388730732592)) (node (node (lf 14966841503) (lf 17046683655) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 1044931881915941000) (lf 15435874376) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 13893214411) (lf 130857454854342)) (node (node (lf 10537312403) (lf 3408231) (lf 10537312403) (lf 10537312403)) (lf 97318524526761) (lf 131955422757008) (lf 16175177933)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124557991190806554) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 3422871587) (lf 14630469649) (lf 3422871587) (lf 3422871587)) (lf 401441) (lf 8523604059) (lf 141304291852528)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218085) (lf 119856968712216) (lf 11611218085) (lf 11611218085)) (lf 55530505183301) (lf 1144036915530088654)) (node (node (lf 1695889) (lf 3375433) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 125358956118106) (lf 4094042157) (lf 4094042157)) (lf 14027432139) (lf 66527500738601)) (node (node (lf 100615582834835) (lf 3473779) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 8043744303020015894674) (lf 69826572574767)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 122610379350171) (lf 8389615675))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 136350717116456) (lf 100617059377319) (lf 100617059377319)) (lf 47833655337027) (lf 6913024035)) (node (node (lf 1712273) (lf 3424597) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (lf 5302214727) (lf 1117024664621465828)) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (lf 34638307680279) (lf 121510599237781) (lf 16040911023)) (node (node (lf 6375596059) (lf 14630469639) (lf 6375596059) (lf 6375596059)) (lf 8523341879) (lf 8389369947) (lf 139104127525053))) (node (node (node (lf 684626317392527492) (lf 3227943) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 117660227125306) (lf 26940786647049) (lf 26940786647049)) (lf 1035945575865442438) (lf 1892455)) (node (node (lf 14161207443) (lf 3408225) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 335897) (lf 1540282755446259734) (lf 132507192074449)) (node (node (lf 270367) (lf 11274616849) (lf 270367) (lf 270367)) (lf 1144019321196298414) (lf 139103053766861) (lf 141304358756543))) (node (node (node (lf 1417349) (lf 3440955) (lf 1417349) (lf 1417349)) (node (lf 1342104577880981547) (lf 17046683720) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 5704933443) (lf 15906676909)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648939) (lf 136903762043033) (lf 1007667)) (node (node (lf 11476967587) (lf 15435874321) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 6376054815) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 136349643374616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681079912863791333380) (lf 1144036915261587614)) (node (node (lf 1433759) (lf 3490121) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 14027432133) (lf 62129453998121)) (node (node (lf 118209782161559) (lf 3408249) (lf 118209782161559) (lf 118209782161559)) (lf 12013838485) (lf 1531274456545771588) (lf 13503584176538181550126)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 122610245066955) (lf 13946306041455445753914))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 12214403126) (lf 127005338427555) (lf 127005338427555)) (lf 56630687883331) (lf 13134568226422340206628)) (node (node (lf 3422724115) (lf 3408215) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 139654889193596) (lf 3154468903) (lf 3154468903)) (lf 7449731143) (lf 1117024664621465768)) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (lf 105015642742935) (lf 8117540287063797563540) (lf 140203773452463)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 51133398294557) (lf 139104060407996))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 131953878499386) (lf 128104447402121) (lf 128104447402121)) (lf 12101532530700077023300) (lf 108202919607636519910162470)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 7583965263) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 11274616837) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1405189058061467672) (lf 119311441748119) (lf 141303419347153)) (node (node (lf 88521357631641) (lf 12482723857) (lf 88521357631641) (lf 88521357631641)) (lf 516157) (lf 1135028616763703500) (lf 140754602934462))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 11611234467) (lf 126458065109076) (lf 11611234467) (lf 11611234467)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 5839151123) (lf 132507057823949)) (node (node (lf 1286173) (lf 15435874309) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 136354006220952) (lf 1666398938913718322)) (node (node (lf 12013887651) (lf 16643981329) (lf 12013887651) (lf 12013887651)) (lf 13356277955) (lf 69825364451415) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 17046839422) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14161633475) (lf 122610245099727)) (node (node (lf 647175) (lf 3195205) (lf 647175) (lf 647175)) (node (lf 12550758563) (lf 119861129461846) (lf 12550758563) (lf 12550758563)) (lf 5436448837) (lf 66527500755017)) (node (node (lf 47832446984211) (lf 3441009) (lf 47832446984211) (lf 47832446984211)) (lf 1499315) (lf 14295916739) (lf 139104127590573)) (node (node (lf 2214830101) (lf 16644087928) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 104575551798932480008470554) (lf 141303956185305))) (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 11274879016) (lf 56628003266595) (lf 56628003266595)) (lf 125908377247941) (lf 1585318752055590944)) (node (node (lf 139273) (lf 3342667) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 15906611405) (lf 136905372803303)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366039732372) (lf 121510599237843) (lf 140203907735783)) (node (node (lf 8117414157133615939732) (lf 12483354682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091053) (lf 999920078253867162) (lf 1711436586065690684))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 126456051843126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 118211393151171) (lf 130307766132901)) (node (node (lf 3422773267) (lf 3359067) (lf 3422773267) (lf 3422773267)) (lf 91277957943850287122169894) (lf 16040730831) (lf 16040681643)) (node (node (lf 119307817394313) (lf 3539327) (lf 119307817394313) (lf 119307817394313)) (lf 855784546461073558) (lf 1761367) (lf 13577312605488510992464)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 105015911309471) (lf 8389369885) (lf 1720444884832075838))) (node (node (node (lf 630813) (lf 3211569) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 14362001480) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1663051) (lf 131407277777063)) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (lf 7583703085) (lf 101553901283135817486237712) (lf 13429788191944442740780)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665754) (lf 999917878962176198) (lf 9445818464107210014896)) (node (node (lf 2617548835) (lf 14228267092) (lf 2617548835) (lf 2617548835)) (lf 499761) (lf 1826911) (lf 141304224751857)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 10201137176) (lf 11611185315) (lf 11611185315)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 136353804124246) (lf 4094009387) (lf 4094009387)) (lf 7315497029) (lf 62129454227529)) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12550856883) (lf 14430134419) (lf 62129856897103)) (node (node (lf 6241361941) (lf 17046741118) (lf 6241361941) (lf 6241361941)) (lf 4094124077) (lf 104576584825607806998102042) (lf 16712007896))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 125355600674856) (lf 96218610196643) (lf 96218610196643)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 138553901154406) (lf 15906218149) (lf 15906218149)) (lf 5436465223) (lf 132506789388457)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 4228309015) (lf 121510330785941) (lf 140203907735727)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (lf 4228341815) (lf 1810525) (lf 141304224653533))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 139650191573046) (lf 26940786663461) (lf 26940786663461)) (lf 963883583311200390) (lf 129757943210148)) (node (node (lf 14161191059) (lf 3342685) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 14966972615) (lf 15839346858)) (node (node (lf 972861642219094152) (lf 1106053) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691323417) (lf 12617996332616565440534) (lf 132507192107241)) (node (node (lf 8191210140627843104918) (lf 17046757502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833775) (lf 121510733455565) (lf 14093884496544365527102))) (node (node (node (lf 1417361) (lf 3178809) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 16107044936) (lf 1400875) (lf 1400875)) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 1728595) (lf 16175177901)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559987) (lf 999917328870719638) (lf 9445818463007429755056)) (node (node (lf 6644129827) (lf 14630920282) (lf 6644129827) (lf 6644129827)) (lf 1441185969645944864) (lf 6376087583) (lf 141304157634800)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 125354526933016) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 1004422578034032798)) (node (node (lf 1302663) (lf 3408201) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 126458467762266) (lf 7315267629) (lf 7315267629)) (lf 13758980293) (lf 57731139051561)) (node (node (lf 118207768879251) (lf 3506547) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 1744981) (lf 69826438291535)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 121510733439179) (lf 8523833435))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 138549740404776) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 1876069)) (node (node (lf 1204243) (lf 3473749) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 139654083887216) (lf 3288719399) (lf 3288719399)) (lf 6375989323) (lf 9150666052579048063144)) (node (node (lf 18143619768329) (lf 3506557) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 119311307415701) (lf 17114718415)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 8523341871) (lf 6241869853) (lf 140754468831452))) (node (node (node (lf 756683911430455428) (lf 3309863) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347790445215167578120) (lf 119859250413626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 44535120453701) (lf 61029942616135)) (node (node (lf 12013756563) (lf 3440993) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 1712209) (lf 62129722662989)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 991273) (lf 12617996332616565440534) (lf 132507192074417)) (node (node (lf 2214830105) (lf 11275477032) (lf 2214830105) (lf 2214830105)) (lf 1144019321196298398) (lf 139103053766813) (lf 140203773386943))) (node (node (node (lf 1679493) (lf 3506491) (lf 1679493) (lf 1679493)) (node (lf 1342104577746755618) (lf 117661971955796) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 13893198019) (lf 1908841)) (node (node (lf 14295441557) (lf 3309933) (lf 14295441557) (lf 14295441557)) (lf 1080961229026328720) (lf 5704933395) (lf 16980484301)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399648923) (lf 136903762026649) (lf 811091)) (node (node (lf 12013838499) (lf 15436226662) (lf 12013838499) (lf 12013838499)) (lf 5033746499) (lf 8523604047) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 97926681115943859833552900) (lf 6376104017)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 14832771277) (lf 66527500509225)) (node (node (lf 100615985488019) (lf 3424633) (lf 100615985488019) (lf 100615985488019)) (lf 12684927125) (lf 1531274456545771540) (lf 16175194343)) (node (node (lf 14832378013) (lf 11275395112) (lf 14832378013) (lf 14832378013)) (lf 12685107357) (lf 122610245066907) (lf 2072701))) (node (node (node (lf 73735) (lf 3326231) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (lf 56630687948871) (lf 13134550210374361710628)) (node (node (lf 5570207763) (lf 3424599) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 7449862223) (lf 1117024664621449384)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 104465887019174) (lf 990910679573217428) (lf 9372026984762097385646)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 6241820749) (lf 2089087))) (node (node (node (lf 237573) (lf 3260715) (lf 237573) (lf 237573)) (node (lf 128104984289445) (lf 136351925076026) (lf 128104984289445) (lf 128104984289445)) (lf 12101424440460528091144) (lf 13208337187768711561254)) (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 5436448841) (lf 68726792429645)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 122610110881991) (lf 141303419347121)) (node (node (lf 88521290514576) (lf 12483436602) (lf 88521290514576) (lf 88521290514576)) (lf 4228358193) (lf 995415378645057692) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3473729) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12550774955) (lf 131955623329876) (lf 12550774955) (lf 12550774955)) (lf 1679437) (lf 57731273498665)) (node (node (lf 47830433718291) (lf 3309935) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 6107586627) (lf 132507057823917)) (node (node (lf 2214830107) (lf 15436128358) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 136354006204568) (lf 1728691)) (node (node (lf 801734203301724323) (lf 16644186232) (lf 801734203301724323) (lf 801734203301724323)) (lf 13624713411) (lf 69825364451407) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 92369177608216) (lf 95119098552483) (lf 95119098552483)) (lf 945866985711370435) (lf 140202699612375)) (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 125358687682646) (lf 837765199746654370) (lf 837765199746654370)) (lf 6241787981) (lf 66527500754985)) (node (node (lf 47832447049751) (lf 3457393) (lf 47832447049751) (lf 47832447049751)) (lf 1532083) (lf 14295916691) (lf 9298240007367613317292)) (node (node (lf 4093911069) (lf 16912449541) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 104576584825608357357961242) (lf 140754200363224))) (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 116559507521576) (lf 56628540137507) (lf 56628540137507)) (lf 954875284410613892) (lf 193520355377184)) (node (node (lf 270353) (lf 3440973) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 139653278580836) (lf 12685025453) (lf 12685025453)) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 7895918115861830975622) (lf 3195259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617810068) (lf 119311307530437) (lf 132507192058063)) (node (node (lf 1302559) (lf 589831) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 999920078253801626) (lf 1711436586065559612))) (node (node (node (lf 1237127) (lf 3424547) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 131953610063926) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 13893198023) (lf 15973843146)) (node (node (lf 720660063086346376) (lf 57349) (lf 720660063086346376) (lf 720660063086346376)) (lf 450601) (lf 52232641470535) (lf 13577312605488510992432)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 68725718556749) (lf 1720444884831944766))) (node (node (node (lf 630829) (lf 3309873) (lf 630829) (lf 630829)) (node (lf 1044928033423917192) (lf 14630469704) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1486230763086635074) (lf 128108608413863)) (node (node (lf 10268876947) (lf 3506533) (lf 10268876947) (lf 10268876947)) (lf 7583703081) (lf 114912791199888) (lf 16175177957)) (node (node (lf 120407060603027) (lf 589829) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550600218) (lf 999917878962176150) (lf 8892402629997261095088)) (node (node (lf 2885984291) (lf 14362001425) (lf 2885984291) (lf 2885984291)) (lf 499745) (lf 6376087639) (lf 141304291885304)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 140202699579599)) (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 138552827412566) (lf 7315234859) (lf 7315234859)) (lf 7315628109) (lf 62129454227497)) (node (node (lf 84023517546408279781031942) (lf 3391859) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388643) (lf 14698569923) (lf 62129856897071)) (node (node (lf 6241624093) (lf 139271) (lf 6241624093) (lf 6241624093)) (lf 4094124061) (lf 122610379350227) (lf 8523849851))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 126455112319016) (lf 100616656707747) (lf 100616656707747)) (lf 1026937276964839556) (lf 6778806307)) (node (node (lf 1319057) (lf 3375445) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 139653412798566) (lf 15906349229) (lf 15906349229)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 3691307031) (lf 117112149942421) (lf 17114718439)) (node (node (lf 2080595991) (lf 14362001415) (lf 2080595991) (lf 2080595991)) (lf 4228341791) (lf 6241869909) (lf 141304224653501))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 12482838586) (lf 26940786663433) (lf 26940786663433)) (lf 1035941177349128326) (lf 127558718357668)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 16040714439) (lf 15973564586)) (node (node (lf 972865490711134344) (lf 139269) (lf 972865490711134344) (lf 972865490711134344)) (lf 8120623145) (lf 1540282755446358038) (lf 141303419363565)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 139103053766869) (lf 141304358887647))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 16643981384) (lf 32438747504683) (lf 32438747504683)) (lf 13758980291) (lf 1071984270166769830)) (node (node (lf 14295408787) (lf 3457383) (lf 14295408787) (lf 14295408787)) (lf 132503030849705) (lf 5839167571) (lf 16980484325)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 136903762043093) (lf 1007715)) (node (node (lf 87650737709102135901454371) (lf 15301640209) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1597507) (lf 6376054863) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 15369314469) (lf 126454038577176) (lf 15369314469) (lf 15369314469)) (lf 55531042086981) (lf 1144036915530088606)) (node (node (lf 1433735) (lf 3424585) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 14832738507) (lf 66528037642313)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 12685041829) (lf 51132995625029) (lf 69826438291503)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 8389107757) (lf 121510733439131) (lf 8523833403))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 139649252048936) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 59930162520133)) (node (node (lf 1543675923) (lf 3490133) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 138555109113976) (lf 4228259887) (lf 4228259887)) (lf 7449731147) (lf 1080992019110461608)) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (lf 11437260579116744491030) (lf 121510330671253) (lf 17114718383)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 8523341855) (lf 51133398294605) (lf 140754468831420))) (node (node (node (lf 237585) (lf 3408169) (lf 237585) (lf 237585)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 57729796874311) (lf 13208364209916567371846)) (node (node (lf 14161240211) (lf 3473761) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 5436465225) (lf 62129722662957)) (node (node (lf 50031738740763) (lf 10200743941) (lf 50031738740763) (lf 50031738740763)) (lf 991257) (lf 122610110882003) (lf 141303419347177)) (node (node (lf 270365) (lf 12214255633) (lf 270365) (lf 270365)) (lf 1144019321196232862) (lf 139103053717709) (lf 140754603065566))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 11745468587) (lf 119860995244116) (lf 11745468587) (lf 11745468587)) (lf 14698537163) (lf 62129454243941)) (node (node (lf 14295474325) (lf 3342701) (lf 14295474325) (lf 14295474325)) (lf 1080961229026295952) (lf 6107619411) (lf 16980484269)) (node (node (lf 981886983952629915) (lf 15301640197) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399583387) (lf 136354006221012) (lf 811059)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 5570617411) (lf 8523603999) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 139648178307096) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 6376005665)) (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 126459138850916) (lf 11611234469) (lf 11611234469)) (lf 15906513101) (lf 132506789404901)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 12617924772) (lf 1531270608053633044) (lf 17114734831)) (node (node (lf 12684861589) (lf 12214255623) (lf 12684861589) (lf 12684861589)) (lf 16980091067) (lf 122610245001371) (lf 68727732019293))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 3473751) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 14027448523) (lf 16040960203)) (node (node (lf 119307280507017) (lf 3441023) (lf 119307280507017) (lf 119307280507017)) (lf 104465887019158) (lf 972894631594852500) (lf 1974385)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 69823216672815) (lf 8389369941) (lf 69827243663455))) (node (node (node (lf 368645) (lf 3309867) (lf 368645) (lf 368645)) (node (lf 128104447385737) (lf 138550948364346) (lf 128104447385737) (lf 128104447385737)) (lf 12101532526851584983048) (lf 13208364209916567142438)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (lf 3288719405) (lf 62127843418185) (lf 68726792429613)) (node (node (lf 87421711769747) (lf 12214255621) (lf 87421711769747) (lf 87421711769747)) (lf 33539064487963) (lf 122610110881943) (lf 141303419314385)) (node (node (lf 88521290481808) (lf 589841) (lf 88521290481808) (lf 88521290481808)) (lf 4228358177) (lf 1135028616763703452) (lf 141304359002361))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 5436448843) (lf 66528037642343)) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 6107586579) (lf 139104396091597)) (node (node (lf 1946378261) (lf 16107044869) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 1794139) (lf 1720498)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 14161584323) (lf 69825364451359) (lf 3350935))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 11342749859) (lf 100065759117336) (lf 11342749859) (lf 11342749859)) (lf 1613893) (lf 122610245099679)) (node (node (lf 647199) (lf 3342661) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 7315529805) (lf 57731273269289)) (node (node (lf 84022336846697872777953286) (lf 3482023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466531) (lf 14698602707) (lf 1957999)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 855786745484361882) (lf 104576584825608357357895706) (lf 17181909224))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (lf 1026932878448541828) (lf 193520221159456)) (node (node (lf 401425) (lf 3178833) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 131956831289446) (lf 15906250925) (lf 15906250925)) (lf 1695823) (lf 136904835915945)) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 119311307530389) (lf 132507192058031)) (node (node (lf 2214846487) (lf 1105992) (lf 2214846487) (lf 2214846487)) (lf 1135011022429847708) (lf 990912328639266970) (lf 14020088513050138345532))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023044291) (lf 130307497435301)) (node (node (lf 10403094675) (lf 3440987) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14966972619) (lf 15973843114)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 450585) (lf 52232641372183) (lf 13577312605488242360368)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044931881915957384) (lf 15301640264) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 131955422773392) (lf 16980517101)) (node (node (lf 120409073885339) (lf 1089608) (lf 120409073885339) (lf 120409073885339)) (lf 94905178115550791936065562) (lf 972895731106496662) (lf 9445818464107209818288)) (node (node (lf 3422855203) (lf 14362484822) (lf 3422855203) (lf 3422855203)) (lf 4094042145) (lf 6376087631) (lf 141304291885296)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 117657945423896) (lf 15369281699) (lf 15369281699)) (lf 46734412161093) (lf 140202699579551)) (node (node (lf 1433745) (lf 3342663) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 139652339056726) (lf 3288703013) (lf 3288703013)) (lf 100344827939109294114947140) (lf 66527500738633)) (node (node (lf 87421443301523) (lf 3424627) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 14698569875) (lf 69826572574799)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 8389107771) (lf 122610379350219) (lf 8389615707))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 131952670539816) (lf 127004935774371) (lf 127004935774371)) (lf 1630279) (lf 6913024067)) (node (node (lf 1450129) (lf 3391829) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 136355548954736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680295) (lf 121510599237829) (lf 16040911055)) (node (node (lf 4228112411) (lf 14362402902) (lf 4228112411) (lf 4228112411)) (lf 8523341883) (lf 6241869901) (lf 141304224522429))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 116560715481146) (lf 2751782921) (lf 2751782921)) (lf 1035945575395639430) (lf 129757741613220)) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 16040845519) (lf 1941613)) (node (node (lf 972865490711117960) (lf 1187845) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120623129) (lf 1540278906820018198) (lf 141303419363561)) (node (node (lf 2214846489) (lf 10201735192) (lf 2214846489) (lf 2214846489)) (lf 860289795624386718) (lf 121510733455517) (lf 141304358887615))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 1342097980676988962) (lf 16912449608) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14698520779) (lf 127558852591782)) (node (node (lf 10537345173) (lf 3506535) (lf 10537345173) (lf 10537345173)) (lf 132503030833321) (lf 6107603027) (lf 15906676941)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 119311441764505) (lf 1007699)) (node (node (lf 11208532131) (lf 15302008932) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 8523604055) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 131951596797976) (lf 15369347237) (lf 15369347237)) (lf 97926090784102505085681668) (lf 1144036915530023070)) (node (node (lf 1695879) (lf 3457353) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 15906480331) (lf 66528037642281)) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (lf 12685041813) (lf 46734814781461) (lf 13503521126143398363182)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 8389107741) (lf 121510733373595) (lf 8255135803))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (lf 56630687899719) (lf 13134568226422340206660)) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 139654620758136) (lf 7449485359) (lf 7449485359)) (lf 6375989319) (lf 1117020816129425576)) (node (node (lf 18143619751945) (lf 3359103) (lf 18143619751945) (lf 18143619751945)) (lf 105015642841239) (lf 990910679573217476) (lf 140203773452495)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 68725718605909) (lf 140754468700348))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 57729796874309) (lf 13208364209916567371814)) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 10201636888) (lf 50031738707987) (lf 50031738707987)) (lf 8120508441) (lf 119311441748167) (lf 132507057856721)) (node (node (lf 270361) (lf 12215001142) (lf 270361) (lf 270361)) (lf 1144019320927797406) (lf 139103053717661) (lf 140754603065534))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 14698504387) (lf 66527500755045)) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 5839151171) (lf 139104396091621)) (node (node (lf 981886983818403986) (lf 15301910628) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911276715) (lf 119311374647448) (lf 679987)) (node (node (lf 12013854883) (lf 16107315312) (lf 12013854883) (lf 12013854883)) (lf 6644359235) (lf 52232909938767) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 100066832859176) (lf 56628003282983) (lf 56628003282983)) (lf 125907840311491) (lf 193520355475536)) (node (node (lf 927837191354318982) (lf 3244363) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (lf 12617924756) (lf 12544200348022960848916) (lf 16175194319)) (node (node (lf 14832345237) (lf 12214919222) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 120410684874907) (lf 68727731888189))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217785703672605851654) (lf 13134568226422339960868)) (node (node (lf 3422740499) (lf 3490135) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 14027448519) (lf 16040960171)) (node (node (lf 119307817394325) (lf 3473791) (lf 119307817394325) (lf 119307817394325)) (lf 100617260679318) (lf 990909030104334484) (lf 62129856946257)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 69823216672799) (lf 6241820701) (lf 69826438225983))) (node (node (node (lf 630789) (lf 3457327) (lf 630789) (lf 630789)) (node (lf 792726454291169416) (lf 139650460008506) (lf 792726454291169416) (lf 792726454291169416)) (lf 12101532530700077023240) (lf 13208364209366475784230)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 7583965261) (lf 13429734148748914294828)) (node (node (lf 102815008792731) (lf 12214902838) (lf 102815008792731) (lf 102815008792731)) (lf 94902964506261946789871642) (lf 118211661586583) (lf 141303419314353)) (node (node (lf 88521156264080) (lf 1187912) (lf 88521156264080) (lf 88521156264080)) (lf 516129) (lf 1135028616763637916) (lf 141304359002353))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 138552693194836) (lf 11745452195) (lf 11745452195)) (lf 5167996997) (lf 62129454243913)) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 14430150867) (lf 139104396091565)) (node (node (lf 4093878299) (lf 16107217008) (lf 4093878299) (lf 4093878299)) (lf 855787295844221098) (lf 52232909905947) (lf 2039929)) (node (node (lf 55528088969251) (lf 16912621692) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 69825364418639) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2471386 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0018b7186aa26024a6c02f005a2e0245ac6fd17f5000e45a80ff12ba03e4608800280b70c2c1c04003916a03fc4ae8135035a03e4001898900b6216e017802906a225645ae82350f0e25e433989650587216c21b8b7111dd016e4a78947004e1f743f0898512fa0d444ac830316ba2f4410d8235045a08c41e683c512f2027c4b084a7071e016c40488b711ce0b0c4b284370cb61dcc3be8549162617944b8481f95d222c2161c67f12c9016e02d894d0002251443c88cf07d60b84045881f0fe620fc0ad85e51805000e07c81ad026a22d407f895d00060b0a5b1c70910bf18a432a485b8ce6086c11a86ad12f225944ba87f9886e1d06314865a858700bc014835112b22d7411a878712f219cc357896512fa10dc3848b9108b9000e1a8895916ba2f4460b823512f2086c181805d129a000c4a28937127624f440487ff100221e4467886f11d6017c3fc83eb058626143f1897d0bde0b84384862509b21d040458657103e1dd43f98b6306c10b0e11a897904360b0a41ecbd312d10b0e49e880111d622ec49b8809119e016c00085ef0c4216c40ad883f12ca1fcc21b881f05851fe61c4838f063a261410a87e312ea25f4139c6290e1219d432b405f927a200447588bb126e2024467887900be016c4a68001128a25840ac8b75107a20fc42184a70fde1fcc3fc88a7103e216c045871504e60fac17085ef0c4a138c21b82c38a921dcc5d24273927e200c42f805d00060f8c13982c2983708d43354c1986160f141c04c178bde1f1245ac355116930563068c138e6e1f525f9c23516b922d65f980f9116a30461d48bd0981f1f04604cb8b119d2e8e3eb8ba30fb122d64c0805b035a00044a28bf3064e043441a87f3107e056c0ac896d026a03e445a8c08981b12a42324c0b85a6027a604c02f00560d444ac87890f0e15b4357896912ca25f42d6852109c2301e4588c058c4e2fe640088d2916b00bc0158bd117f226243ee87d1130a2d4c1c785b112d2148445a87a5100a24ca5fcc02f00562fe44b485e90b5a1f142908b17962e24da601c5b10c41300625787c097ff13844be4bfd925a237a5fdc6ff00f52fe601780290ada13fc5a9878b0ace178c339842f0f8a25945b88940974b25344a28ba50cbd2fde400891a97eb248c41e4bf3868e25725f8c1c907ad2fbe3e284bb0f852fb630285a297d70c141c04be9924e20fa5bcc05b00022de25f3c6d10cea2d525f2c54909721f025f1c70f0f812f8640489370f892f7e3c8878d12c20f144c44bdd873a0e025edc30b06792f6618d864e97a700bc0158bd297af1ccc3ea4bd5884601ea5e9c4ed0a392f46181833c979f0e3c3d24bcd8c062f2e23a85a89793107429b4bc78e0601ea5e2c5bd0a412f0e39187d69783111c2b54bbf8f4a2ef648c8bbb925a24aa5dcc7ff12561e925dbc56d0f152ed62b68788974b1c4c5d24b61805e00ac5b04bb38bc61f125d8c4ff0acd2e7e3148b9e975f17a43e24bad8c0e15aa5d5c21506392ea638e87d4974f11dc2d44ba58e2a022a5d1c60f0e56027a5d0c80511692e7e017802d005218ec46e88df10121ffc48588930ef21174275842f0acd2e7628e8b9b91c62e6648388b2972f224c5cac92d115d2e4e384846117231f0c5c58890971f1f0c5c6c917171724e449b4b8996b6245a5c3c6050ad52e162d887a4970710d432a4b818c5218ea5bfc9610f2226125bec30f061a0092428c91510a12dee38d866a96f305643cb815a96ef20244364b75929e251c1e183c1013d2dce34f878496e311745b7c80511312db637687b496d710ec2a484bb0ca92da645d891d1279223648a888c96cf10dc22e4b6589ea17dc21d854896c721641374b6189de14725afc7230ed12d76181833e96b724e44734b59893e01ea5abc4130c752d563148638968312545a04b5389fe15b42b24b518c9a192c25086fb00f52d3e326864b094210925a3c4cd168d2d3614186cc969708bc353866e96931c6c3664b4785ae027a5a2c7e10fa92d0e24b85a69683125c3d94b3f8ef60dcc2d14b3d8e522cee3ef87d49673237c4968918966f04140818af0966b241c4764b3381b2146a598c0cf0ef92cbe1e4860f0fb52cb6282877c96570e040e485a2965305bc2d14b279006238a592c76f1647104c28c4b21962e22da58fc4a30d892c761bb877c96371c743eb4b198ffe22bc28d4b17901222b258ac809116e1522589c50f0a1a0092588c5d100f52c3e1d08af8961b0c44189802496171b1c36682ad092e01ea584c2d303f52c1e3ee87d8960b207c409c0670fe6204a3f6c7ed00212c0e23b86ca9603004403387ed1246204257ecafd10392bfe44d8afd9246229a57dc8e70ca92be637a86f300f52bde23a86090b412bd61db87c295e711c42024af1844a089c577c01101161fc4493881e95db207c0454aeb8f422ba6400892e95cf0fec3624ae5829a273a571c42f0cb52b86284850b00492b7e117866e95bb04642b34adb846a19ba56cc0ed0a792b5e107830906320094210853c95ab081c1904ad381e614f2567cacf15a30d245224acf8692290c566c67d0f012b2e0798320959308543264ac7863a0d2410a8ac586a6287a561c9cf15830d1c4eb4abf957e2a845548675155d2afe55f8a9d0cfa2a7a55fc6770d122a9a55ec171002601ea55dc033018e06440b8808d00f5) (ReplayFast.packedGroup 6 0x1532669c091011e01ac3eb87b50d8e0db414281f918e731cc3624cd1816202bc38e8ccf8dce1d9a666c2e50e89332e1d48bd113ad33262768518998f1c1c32a4cc5815e02ac6314cc38a1e05c2660c7070fa932fe276851a997b30dc31c4c7f815e02ac1a78c7e997708ec3384cb780da01a465b4cb983ae21e265bc5310bb532d63ef87b490fb1f7c3d94807900e21f2659c5ef0f8132c627685bd0a36207c3d34ae995d22382657c303063932b62708742995713843a44ca9815e02ac1344ca78cee1e02652c4370cb5328e05780ab046a097a650c65713e5327e2088636993b102c218845c993713dc3f64c99815a02ac046899301e60c840a28309060604a264bc3070612009264ac6a319271f8c3c34c9181b20c82647c56d13be104c4f14c8d8e0e19a23f8c9270fe1322e0ea8b05960a022a644c42f0a9d321e07f854e9843308422c4c85886e138457dc74311fe24e457d4c838a9a279a5afc0b1015e1f7c5af4c819022019a575caeb123531fe133823513ad31f634787ef882618da3f6c7ef0fd931ee21b854898ef31dc4904c79926631de5d0851a98eb104c31b8b9b0a312f362838bcc91f7022c38b8825119a23ea639c77d080631742c987b28f8f0ebc3e34c719246226a637c3fb092610aa636c1ef064131ae28085a298d31edc3da85d71169319e314871b15513196067812298c708d41334c61893a12643244c5f847219ba62ecb4108f12dc62248b7098b7127c2124c59893e10aa627cc4f18ae288c3468a6698af1a643458a2a98ab2a1433a8a8698a71c8c4f94c4f989e2a7a628ca8f0ada2a02627ca6b0d2628ba626c5070b5216842b580cd0ba605c2588c5d316212ec62b78bb098971c6c3344c498f261f1261bcb390f0130ce3c98c42986324643c04c2f845a0cfa5ccc897173214725ffc93d178b2fdc3c04b9f920e225a5b8c7250cd12d9e367864892b314045c948e384760cfa401c5e50c41151e1db8c16865300bc014868316cd0b0e5ca891880070aa403d4001800625544c088e31302000c4aa80f9129e251c01385470f0600044b6832912ba2f445ae82c3173d00064c080010a8e2594339876f005e00ac014895912d2200c28e495980022604001895501f2253c5b884ff178a26222a3c98100021dbc001895501f200bc015878b0ae615c44b4896512da14744568809116e24dc2a38989186217bc2a487c9085e10dc383866912f1151e000876f005e00ac0018955130215cc4b4851d115e1ffc449857112da259401487dd0fc226144be8c3709c2151c22d400193020004001895511c71e1c3c48673005e00a42b9857112d225944b6880317a521563d0883d971624a2129c5710f1500064c0800111c61e0c339800312aa03e44a78947005a00a4013832912ba2f445ae821b17fe25f4161895905ca094c42a87ff115e014c0a580f310792ffe3578bfe865319cc196834512b21ab4353897512f225943148437129a042e617865a800325b44c088e30f06000c07c8001128a0ca44ae810b17a220cc3f7886b06b209245ffc7830006255407c894f128e009c5cfc053029a052c0cb81bb03b50ca633980f906520d144ac86ad0d4e25d44bc8b9f12c9238e00189550f1615c4619896c900722bc45987ff1006224c4718bff08c1311e38e8b44988b24bc3d04c2d8bde310a5ffcc2d17fd310e1d887c4988317bc60b8c3f96d2152261ec91d117530ee5908548987324e445b4c378ae625a44b28bd30b7a30d627088b117f2187a619c00312aa00bc0148c3313121f743f0898512fa1e2c2b9896912ca2f4c2de84e1115e1ffc44988d108b6151c30f4c338006255407c8c310f1615cc4b48bd3162e305a618c3a907622f444ae4c2f96b62372616c6730d461aa4615cc2b12f12dc62b880f309fe2d4c0a4853b0c1e066c0ed400380062dc2615c94d12e930a610d865c984f0854355864a98471b9c3d94c01886e19525efc26b0d8d2f163ca896117270c143be4ae1842a1aac436c6e50c95216e2568c00904f00bc014869516fd1ff6017802b178904d604587fd104d000e07c8ae101fe2574001885b128e009c5e88b5d06062f7c4c287dd13121e543c9896112e20e7418e81ef16261df2001cae101fe257400180f9026a21b442d487989c21892436cc2317a22d7410d812b06a2256411a8979075221b44c287e30fba25f44c48b9312c921b61d483030f06253c4a38027184e25841c7805112ca10dc43c880910da239c49b8363182e1dd44c4865b0fc219fc4be4879805e00a443c889107d6117416d867904d208544ba4c2787520f144c485ef182e24dc40488ad119e2f4c31089690b6225c4612c5010ef9308e3c58b5d05860d444ac42c38ce600bc01486a712ca0b0c4bc4c2191ce307e49c8890983b13d42f2858495c303e44b6834712ba251c013835112b22d74181822d15c21df2608c16f0b51301e6038520980722bc5fdc92d11a12e4e017802909c219fc5c94ba597f222525cec3f908992dfe270846096f30e743dc483f8df201ea3f9c6e50ec9043638987c080bf2e2c46e400381f206b409a8003021a03fc4ae8b7106a2216c4ac8b5d17a208d410d897900be26241e287dd16fd017e1d487950f1a017c4c287e312fa1c242f787c8821b06b40018b79107e1fcc41a894500020d1c0864b91973a2d5a5bac5f30f91)) (q (ReplayFast.packedGroup 6 0x233c2b989df13f6346c1a989f713a61f7c64c82150faa27bc3918ca713e536be46c88d69b5b02344c980f301da048a6d5c06d00d2177c46f87ff132601b403489530bc214043be8b0d06f22e9a6d0c34913f5367e6d48d95868e273a6bbc30506fd237e46f8305070235dc2ca877c9af32ef43d44d6d8ef611dc581837d0b5134b632486610809237e18288de9a430a0c1c348df8f5e01b403485e1184a177a404c71d0fb5200638e87ea8fff16ac046899300d601a42f188df1a5a35b46bc880113ee36544fd880913ae0c0c6d48da10fa22f44690812511a203b43ff831f1256367c1d34da19012275c1818d9513f6237c3c485230ef935de66d877c9013237c6ca89fb100227dc6bc8d6d1a5a279c2f185ab012202346d087d10c2616444ff8d21119e234440487ff116e24ac6d489cf19b21dbc6bb4da9815a02ac2b98d729b4703e42a84da19b2a27ec3c385ab0bc6237c69689e71af227fc6ca89fb100227dc6d1838f13b60c146d08c2513d5368627a8da09b47368c6c64da789d61df26d2c76f0a99368e339898f129e028435686a713de27cc4ef86d1086e18a43d48929101222dc47385490aa2196c32a84f70e162cda6d0c7890ae633cc4e74d9f8712237c6bc89ff0b561e943d4878f0d9e27ac2c78c2506e21b2a6cec0f90a99366e03680690bbd365e281877c900335b440087e113f636566ca8d06979f1e445e74d959a5a0234048861311be363e2808cf69b131e444ed48019af227fc6b685ab016202bc03580691b1e275c6ca89fb1b0619cc35186a913e627bc3148d971b1224bc40088e10e3a1f5c3b383c50d9e0e9c31c8d9983fa32ba6cbc8df07121e241818531063d360e05880af1b0536564ff871d016202bc3b48d8b12321ffc4958d89071e276c6c9c3c50fad363e2d588df1ada35e44ff80b1015e363c4fd871d0ed21d9c6c586cf12321ffc4958d890f420e3c3c789db12b227aa6c7c71d1b1d364661c88ce9b1f02c405787690d5e36361a289d29b1719cc3c04d89816202bc3d48d878d9e1c743b34d858ffe24ac3d04d838e3a1da26bccd2d11be024404685cd0c2535b66968091011a18626b1c78d016202bc6b64d5796b624a2696cd631a5a355c2f185ab0122023430b85911af136063a18d7f926e35f649c88fe9af335e44ff4d7b8e761b126bcc9d714061e34047808d07ae310c49b8809125235de3d28389071e2fac4ed4d75815a02ac1a789cf0ade35ce079814e9ac7237c6b18d719ab227ea6b7c83d0f4935b63b587690d9e1c1c6b5c7a1107a1f026b4c68f13bd359e384867d1acb2ffc3e04d639a5a355c46f856d1a12273c3c587890fce1abc67d4d618c421e946afcbbb11a135763f387849a1302b40558d089aaf237c048808d0b9a185a696cd5713ee01a403686050bbe237c2f185ab1a5a1f745da4cc7885e331a402c80511ad334e3ee87490e8e1b3c3838cd29ab703b41914d59815a02ac1a4835513ae273c08c856f0299355e034806d0c0a177c6a9c7df19a1353608c8bb099bf0f7431048df80da01a466f88df0c0a176a46fcd0519be178c03680691406176c283858f0b22237c4fb8d4d015e02c437387670e0e352c2d58d53101224dc3e483af1aab0ec44ed8d3313ad354e33988cf122e1e044fd862103ae273c6a8c5710f11353e40489170f0135366a586e70e9e1b126a5c6e7016202bc0558d430e0e1c6c3b589f30f5e1f8c4fd8d45126e202448b8781194e1a144f78d4993a6351e10a82689a8b1f043e4879507520ec402dc9db00b6275a6a1c0b1015e1da43d587649a8302c405787e31a4f1a8c3b448df9406337c682806d00d2176c283858f0b56349c4eb85e313c6237c4ef4d3f8e0e1f0269ecbdb13b534e6047806b00461b343be830b050934d6125874491bf346c46788d110121ffc49b88af11be34d469c89ef08261a2c28c87730f8218dc3838d3b8d9e1b1269cc08f00d61bb4365877d061634de18682849a6b1e544ed8d3386161df2693ca030e7a278c2f18091011e349c3b78d2b13f6277c68d88d10ffe22bc28c8407082627bc37686490d8a34c634f873a9a5f1b3c31b4d2d93f634ae4ef8d298d2a346c5fc87809a4f277c68d8d259a1a233a691c9371012233c690cd1b13bd347e67589ce9a3b088432b4d1b89c2187a433c91d10cd346649e8d17923a23aa68ac94117421462689c793118624dc688c5810f82118c687c7070d89342e6858d069a1b202449b8c429a1702b40558355139e342608c814c9a0b01b403485e099bf0244046861900da01a42f0808d0122184c2c785e319be34144fd83031a0f0d244eb4d0593c60c1c3ee878713ce13b42d58d0513de341c3968cfd13e5341e047806b0fae1b341bb82849a0b279c2d5869f0d5227cc4ef89f71a0710dc2708549116e2024467861e900b32ac4028908962b10bc58a4cdf99be1df2680c8b9125a243267fc9f313c6279c4f78cfd99f2277a67dc35113a533e627684371643104c2a48b210a3133de181877c97f32fe448d4cf587121e9261dcc3b197d33ce07f8cf183ae1534677c8b71012233c3104ced915e1ffc4688ceb83ae1882674c7dd0f11339e39687d699cb30e448b4ce393f633861aa89ce99bf163403680690bb533761aa89fa99b7023403480d581aa05ca66cc0ff0a99335e046899301a2049266ac809116e) (ReplayFast.packedGroup 6 0x24744584d858eda1e826acc69f13de1a8c4fb8d5913fe1b44035806d0e0a277c339805b011e01a44a989930b5613842f085011bbe1c1c3968743140624043c68d849ab3277c34f89ef0d46237c02d87ff0b5617344f184ed08261464457892d11a2307c626c7dd196d307e4fb8a030bde346a602cb9b0c6d2c360f78b129587247447048df80b61ffc04689531326279c2838d5913f62b0c711857111be15ac3be8c4d18c9237e561805b13ce141c3ff808f12a6264c048877d180a16a4707837906fa2c3446f84470d9a2c0c373873a980b1ffc02d89e70a0e2b0c6ac89fb0efa387c4eb842f1c46277c2b889cf0b9a023c03589531326024403685ab07fe113458684251b36276c4fb84e1183e377c37689ef191e1a2c22c8c051129307e4ef89f709c2264c04883ff089a10bc38386610e5a1af450186490f2a27bc57a8c8f0d1624dc60f84589c47016c4f385070ffe158c711877d1c3f34ac70f8b7c9c471ffc02d89e70a0e158c2b280ad015602340358953132601b4711877c9c27384c49f4e23819e31940a78305060e2aec0128e1f87fe16a2561cd051ab227ec70f8da9158538866d583ce9c3f016c70d89e69c3b247444a4e1b8a0e33da70cc1850c41385e36787071bbd35666ac8d0690d321fc4344e158c9227ba6efc77d0d8a1b1c23b81f91bbd366e02d8507011e01ac4a98993088e1df458686e70e361b1c0fc82849ab3016c4f385070ffe38542b58d5900b6141c3ff89930122366c2264e1593ce04646704e13966a19526a1c71b1a85148e5e785229c23099c4e948df8ffe237c3ec4e0f811a01a4706c0d302e1366e1ff85a91a561df26acc4470efa2df64a9899316f934ae046806906160c3c0b84c4d8a0e15ac08f830b061a313423b80249a3f141c3be47ef8c521b443f74d138e0e1b1a5afc4130a4114a64a98993192e1df2291cdab13b5016e034806d0bb627ac2d5805b13f6148c4fb8d5913ce179469545238a5227bc02d89fb1b36148c4f587ff1a26382c5018b5f0bd2279c27f85651ad21e0448d891d1a3e273c08c8d759aea275a5afc05b13f627ac29180ad015613d42f28b5f0ce61e0448d8917123a24e468f88b7139e153407c80f3028d382e3ef87230fa935963c98d6496bf016c4fd8d9b13d61794689852913de350c5af870714061e4c3e0893d123a246c6b487809a27016c4fd8d9b0a5227bc4f589f30cee18a46898d430e0e35644f384f50bca277c704c4371b17152432a8d71966a22f26acc05b1ae1344e704805b13f6366c4f585ab0f561f7c5018d5913ce344c6c54e0980b627ec4f9852913de19dc6cd89eb1c1233445014e098f2617a444b8d649c0f0e741e7405b80b6148c3c44897816202bc44b4dd78cea2d8c68c87c480b7366c4f587dd140617a43c987e313ee1eac3d7852913de148c3ff85ab1bae279c27a89df09c2187c46888d7125a236446289410b0a305c0a8805a9baf13fc6eb85630f1619cc21789eb0bd21e4c048806d0f8a24f448e88eb16c627cc22386611c0b11e43624e0393a60d446d489ce9c031b443d0892f123a246c6ffc6890f0137f65e2892e9bf7051c4e74df9816202bc367871b0ec937de117866a8a5301a403685290bbd37d634f866a9be71a7c3c54df1923a22ec2a4405b87520ec41d7805a9bdf1aac6ec4ded89ea31ea689c5f909ea245c49c8d129baf0ea4046806907620ebc4eb89db06160e040b98cdb019a1592294c5291bad37ae3a38de9920e24126f3c40713be379633f8de3886e378627084589baf023c035809100da1bb436386c508f2008c2018dcd97260a12294c523011e01ac0348953132602440368dcd1bae27ec3768ce90e761a7c324864b1ba6176c210852908f21df43658ddf961a0a126eec6951bb71e0416185189bb30d4c4e94dd780d201b42ed8dcd13d616ac4ef89f71a5217946ac89e69bab0c243be4dd3812201b401181f108f21b2a6e6c70713d61c7438d8a0313e637446e689fa9ba31bdc05880af0fc6373e354876a9b9b17a43c987c1127a247448d8dcb8f02372634189de9b8f13fc2b14dc5842a1a843264dc3875e1f0a6e0c709086e36de61f87c09a7f0e745b64d39803e008c28848219042022a575caeb0f01338e21b854e9137248c44d8464996f1cb43ea452393d602b4055806900da176c2ef8cb719c605142914d3788aa187a44bc707199d148e29187ff0b56273c6db89fb0ada277c4f384f50bca225c50187931a6e34e43f180b1015e27cc21b8549117e23644a08ccf1a7e280a69cc71b1a8134de50187930bca13d4047806b12a6264c4fb84e10c3e234c46888d7123a24b446c88bb118a250466c85810f82275c23187071a721df43668b0d1a6d225e2b689e713be1f743ea87070e3a27dc2708dbf0f0e1cb44f984370a9222f4483889711da117c32a804d0c52274c35689ee9b7f19cc3c34dbd89c236ee0eb86269b731f7c5d44db78efe35642bc4db58d56274a68fc5ab11a633aa671c0f91a3e280c67187930bd216ac2b789e709ea153445b88bf12722364467894119e318841ef8c1699c7347c50185e901f216ac4e78ce313ce13d46784ce38ada338a6d9cc090c41347e3ff85ab1a3e15b46b84c0583ae301263fc35718fe274a6d8c6730d061a544f98b5f13ed347e4f384f50bca279c07c854d116e24e44678d1f122e))) (q (q (ReplayFast.packedGroup 6 0x64c2d3481d9246207247bc7791a021522408c033006e14fa291c9f31022280c45d81330ffe148c39688eb8fd61f52291c8eb13e6204450188bb13fe04cc4fd87ff0b561c8c3ea8781123224b4495852291d727cc4088a03117627bc09989fb0ffe02c4057808f011a19cc344869113ee274c39187690fb619ac11a8e20902322ec4ff878d026627ec4f788df0142253c2d585ef11d61e0448c891b125a247449588d3127a1e943d0861f0c422b5c60b818505321b4436d885b0582019c38b8811124623da475c9ff13f61eec339868913ee1f946b148bb826627ec4f788eb13e622ec33986891a8627da45dc13313f6016c46f85cd13c613b42d588ba9627022c083882311f220e2586cd4f116d23ae2d588df0266016c2e688eb13f524de28c8b9b0c7523ae4f789e30cee13b445dc8951bb522be1e2834291330de40b845958cea104c22c8b970a3104ce099893700b622644fb85ab11be17344f184ed0b2a23a4475892d123a22bc58989ef0a32225620989de8b2b22644fb805b026624dc3ee87ff0b2a27cc58688df0b9a278c2768c73123a22ec44a8ccb9c2a1522639cb1313de18a433a8e150ca92c4e48187dd0f0e19cc35689df13a613841728cd2912b016c09987ff11be16544f985cd13c622644fb89370fba2c342f689df11762254276898f0142253c27084370cfe11642a7865d081203e410d8b3716ba275a49bc5ab11be1654099889913ee023c0488a030e7617bc49b87af0f56348c2ca89f3113227dc384805b11be17bc6a285970d8924de46f859513e616ac44c8a030bde27dc38489370f822c4c3ca89da926f24dc49c88cf1c492c4e46f859513e604cc44c8a030122023c39d85ef13ee1c243e483b113ae0c2c6398a030b2a016c09988df0bde16ac2e685430dda33fa46bc7dd0fa9226609987e319a2016c09985cd13c637444f788df0b2a27cc2d58a030bde33f2099c13313ee341446f859513e61ffc2d588990ae6273c4ef843713fe311c501878d0bde075c31088d311ae247446c88bb1282154460b8c4301f2332a44cc13313ee016c682859511be1ffc2d588990d522c4c5018cb38fc21e12589c13313ee16ac3ff805b11be165468288990d5227cc4ef843713fe02c405780ad015617bc37287650e0e2b5c49e89370c92247449c85351176233c2a8862101f2075c6fd489993fe27bc48289f30c52277c21b88990caa23ac48e893d15ae311c5014ad78f1a32ca483c78d0f4122664f78899120b27cc33c89de91331c1c5a28a030bde1e344f789f30c5202c405788990eca277c36784370f4224bc494891d127222ec47589370aa2196c6168c1701f2086c58989d691331c1c280808f00d6254c4c98ddf0eaa1e22099c05b1a0a14042ca808f00d6254c4c9806d0e7a04cc70f88990e0e2b5c4988907120a1e2c6ac87051bbd3566280808f00d6254c4c986ad13be377c4e984e10d9e2fee172874895af27fc3ff859513e622645868dab13b616ac5e7489991be165468281331c3e016c28089f312a6264c4ef84e1086e35644f7889911ce24e447f88910e86379c56b48998b2a27cc46f89df086e35644f785ab13fe341402d81331c3e14044a989930caa1db45fd892d12561e8444c8ad78d9e1df456b864e97f722e45fd4d5993fe1b442ca89f30c5216ac70f865511d224b44958d590f4236ac6c44e1f93e619fc4ef4bfb815a02ac32a877313be13845fd854f139e385e07c814c9c2b10dc4ef4e118cea18da6acc1330f1122663d28de713be226444a84e10cfe236448e890911a61d1c60fc3e70c4d23b61728746826727fc68288df0b2a27cc3ff85ab0a5e15cc4e789df09c210dc33f81330ede1dcc4768b0d0caa239c49c88cf1b7523b633f80af01561e0c476892f123a2254475845f0cb6013410d8e1091db1e8436786d11c2904ce2ca89f31a0a277c33f88df086e016c2708573139e14c429789ff0a021ffc047808d00d601a42d58bfb125a24ac0998c1f0f0623b432a87070e12280c6d587db079e0e9c6a5c303063d23b63b686290f422d9c4f7413391ce23b449c8907119e224445e8132983f023c046806b12a6264c70b877d14060c1418183cf0fb12fee44988b911a204ce22f854f0266189a589c3a906812c3638387090faa280a470c91d080e238431b45958ffe387c626805b1c3e2c343bd895313262c4c2c9859517f6276c46f8d590b56280c2f78d4b13ee1e5469185470f8a275c1d4823b06752fee14186cb0f620e12586c05b1c3e17345868d5911be1ffc2d5877d17f611dc2d48e0f1ada1eac3c34bfb93de278c2768543132602444ef844b082619a428c871b0e5a22bc5fd8c1e992f254c4c98c969c3f2c346ac805b11be1ffc034806d0b5627fc2f085010efa387c2a1808f00d6254c4c9809113be112c334871b0e5a27dc70b8a029c3f01ac03684770b52383c1be8d6d16921c12586cd590fe6016c46f808f00d6254c4c985ab1c3e27fc2e686ed13c6192432584ed080e1464457892d11a22c343968e25983e277a586c66b161a377a70fcd590fe627dc02d88df0ffe023c046806b00d2254c4c9806d0b561e6c2f085010efa277c70b8a030e5a1f543ed86691b56387c1e747f3816202bc38d87f29c2f1e342f78d1b11a2235c49688d9125625043d08e170f81388e36884130f42366e40f85189163) (ReplayFast.packedGroup 6 0x14da4e5c53d033e14da4e3c3091659270e048808d0c25265e3ff85cb132d26fe08f833c93771e3c3c88a52936f0a6c36349b38b6223324d7c3fb083a268a4c9c01f0612264a4d5c03500660c924d3c049008e19c24d1c6c505421c124cfc1f50675266e36282a10e0a12842518540932f163c2e782a100f5264e076899186420c7c1548218930f28e4186830f1221260e280842112e711dc20242a18d8a0a84366494b95ce108c702494784022d5249cc67516c500964bf8024924f25bc493492592d62492491c95f124524764c3891c922b260c48a49139316244a488c9671221243e4ab890e921b25ec486490b92ee242a47cc95b11f123664b188d8919b25cc466409f92a6027a464c953119123164a888c4808700c40214039929200e243bc02710ed24b61628ea280a700c4029405180620142027c0a30076013a04fc94b013d007600e809e8037006c04f40198032027a012c9bf0049249e4d78024924b26ac0124923933e009248ec9c7004924564e180249227272c0124911934e0092487c997004924364dd8024921726dc01248f99336009246cc9a3004923364d980249193264c01248c59322009204ac0950049024e0498024809301240124047808e0092021c043004900e601c802490ef251c0124097812e0092022c0450049019e43b8066802321dc008484f90ee213a41dc877107520c643b883081172334045481791f2205a3fdc8f90ff51fde47c87f6914323e445047f5922a1fd2425c915109520de48a8836905b2454416480f922a203a3ccc9270f312276493889c90b3249c42c4849924e2122415c9271055215e49188569067248c4194825923a20920f6c91d03d9230e496890c917f24b4462486f925a21ba411c939104521fe49c88c290eb21fc43a48a591b22322422c8d9117d1e6649287988ef3244c3bc4825921e1de2411c90b0ef1206e4888778891f229424741ed908a07b2045c8250115205e411808a80cf206c0334815902a019a3fdc81700cd00463fd80108fef1fdc00847f58fea004263ac67918e92cde01e8b3695e300fc57847ef8cfe1fba755c30d18d91f1e3ca87c68a8f1e542a34e21861a38825eec30517b9042601e810885cf029c1734af58f2a2bd2101c02d0405041e01e8106845300fc114443d808210f2220c041088110fe020843e883300bc20c4417805e105a20dc02f0835013e014804e89c702a427140e180560382754c78d0f853a8e0578ea2893b02c424e4d098ae234223f9c69d0fe52e760248b9c98b700dc62d4cc58d4e331262cc03718b131960228c6489cf02c4273444b8092112a227c049089d11460248450889b01242264429806e10a2029c04300a513a605884e889cb02c427240f7806603da178c0af05e10bd605782f483bb02b40ee41df815a077a028c04300a12d1e0248b46824701140914125808a0492093c045024d09160238244847f011c11f4129808a04a2212c03708490bce05782f283b702b40ed4243808e090a123c047048d09060238240885700dc2154427806e109a216c0370859086601a821898df00dc6374ea78d5a1e2a752c77505f6080c31c4ea385360bca750c30b1c513a7e377864a9d3b11d42d04e9b88ea1b2a74cc4490ce13a5e23a86c489871d8c261876a9d2b114c3a14e9388ea1cbc362491b923a246c6534e9188ea1342747c5070ac53a3660486249d171b042d34e898bf229d2743c2130c953a1637786c509261922741c1c307013a0627a8a729cff1ba4375807a9cfb2be43da4e7b84f60dfa40ec81d011539e623486c49cef10dc6d24e75893e193a739c1cd0c4d39c61df8e6f8bea1f1240cc067119a2062736c5f91cd713d42a44e698ee618da733c6cf0c9d39962d88a749cc7101c22c4e6189c2360456b4e5f973e117a72ec7a51cb72eec45c4e598f1a1e8a72bc62914ed1fc63f88010910b24544424e5585020dfa441c9271105394e396866a9ca31c1c21786689c9f35fc3a24e4d8f1e16c43d04e4b81fe2832724c72d0fb5391e45b87809c8b0894318865695fb138c57e808a9acb17a46b24e4385060dfa720c5e30ac538fe30287da9c7b0b6c71dc21b04bd38e65c487809b4b369432a4e378d5a1e1a71ac6d11c5d35f63a188e79afa239a719c473080938c627a8a749b4b1dcc2a748b7922e24e445b891b123a24f46d287c09c5f1d143d18e2d97762402715c38706fe064c585483f8116207440546fb8df620fa444c923111138a611a833a9c4f1a346664e2585f20edc1b14e2184760d0a1e9c5010b9a1edc63585a1055a064c5a0807a87a30f4c04c83d09c3f1a0c21b878119ca154270cc92f11a6170c70c87a49bf70efc6f3c6010f89358e6c08af481ab0c2c3be837f070a0f0c06a4d4f8bae175403d4d2383920f52680c321063a067407b4b4f969e334601b864c893b12742724c758c5231d25d1cba3008a011c049809516ba334470386e7196933463f08b1a999f1abc3c34ba39a9e33443f08ba31ac60b2439587e119a2353c6918d01199d243648687789bbf114c30f4d89882629926b1ccd11a9e027c3078c469817011c6054d598e560f1c3eb4d4f8c1a2cf26a2c033006e14f26a1c4ef1645348e3b187690dfa1392682c4ff0ada14ea680c75709ca126c3d94cd18fc2334267fc3cd0c1e1f62669c9c3013d31ce0e2856a9257)) (q (ReplayFast.packedGroup 6 0x1a8c3c55065a0ba418c64085c10dae1e82831c5c307261e92803c30d200d40862708d1b051218942e19020a0c3106c4428814a0bf234c70c8289190141761c886d90f45416e61e88b11f3a04b465f4d3584e61b4469a8b548e2f23f438b50598c62087432b505787f641562498426a0a710dc22c5051901e2052818d03108b1413e30f81ab0c4d39d673a864f0c961d3c5738424a09b13bc28c504b84d605441b34431886240ea824c1d503161882823c56f0a75411628085cd0a75410e2468742a08301ec24985a6a07f1094327503d89fe140477b4e138e2610d4709810ca07713dc2a450399ee6279281bcc3d0aa540d668d8a649ddb02a4776503391e61b7a818cc39112140be0a5814d032e076a816c21b04e540ae07c8f9ca05313b42a45027823215c40a650258d8a1eac2d0502390fe233a810c1cf1609407e76685a6a02340442d0501d8dca192280dc0bd06c54066287830f0ef9404e2709012a02f16cc80b418789c2346c0c38624a02f054c2c25015917e162a809c6991f211176026845ca023070c2d3500f861a1df2806c625090a1882805c23d0ce1402623186c4a00f08dc19d50058cd22a1a7bdc04d08be3dec2304f29808200ec79489a4a0071bb43dc50019f162bb2126c24d0cb93ffe027845e9ffb1e54767428d87221e8c14683609e731c4479c4ffb87760ee457649478dba251a7fcc7c507720eec3d287a10c3e3eac1c8848716093fde24884e49feb16f45e74ff392323fc65dd8bce9ccb16f47324df1927a10dc6f84fef89fe14f27f6ca790e1229ea4c6c4651146019c4c680109fd711f430f40bd835a02f40ad4fe98c5219ec31d4fe7803623e27f2c01b12293f6e5238fdb14313da634f8f78851317047b4426f83ca0a241374fe38aa2152406081069fc32ba43d14fdf816a13e42a64fdd89aa18927edc5e30bde3dcc5454fd98ada15cc5074fd789f202f42a64fd5884214da7e9c84302b53f460d486209f9f2fd46404fcd8a0e15c47b84be58bfe2f927e5c5ff187e04327d5c5f31f553f263db87b50e062c427e3c42f08b13f1606e87f09f87104c22e4fc18c5a18ac3f84fbf8bde3e727dec4f109e61fc27ddc4070c993ee60fa82849f6f1bb43254fb589da2a3a7d9c5071f6208ec2b586031f2d3ec611d84491f2d3ebe0a885a29f5b20745768c811f1610542904fab90b6187a7d4c8d11a3534264eb89cf1a12279a7d3c4130c7d3e9637689769f471bb43d94fa18d521e1a7cfc2790d8d3e76276854c9f3316fc7cc4f9b89da20927ccc1d50c413e5e00e8019008d3e563728f8e9f271bc43274f91809a11827c7c69d0c9524ae36984df0e850f4e2e687b30dda17343db87b3055a140440883d31256067403d8b410b4e031c766492b855a14042e688110a7e1284213807b07f624aa2dac5b51e213e36376864e9f1716fc2dd88128a2f1dcc28b863a91db13844764f898b56346a7c3c4f109e61fb27c2c5bb1ed13e0e68d8a16964713bc2d68b229f0313f43fa4f7f8bae2be27bec6e100ce23d27bdc3ef08813de62b687849eef27c44dc8b049eeb1a6c5334f7389fe15bc7b8c1190ac93dbe10f821d15dd3db62b785369ed716bc7b4c4db0c3d3d9e0e386169ecb1bdc3b04f6398c213927b0c11906793d6e3768f5b1a9e1eca7afc4e1127e37a44764f5d89fa13ec0aa8aee9eb71c0c3da82a9053e193c36386cb0842132462e4f598d3e1aa47a384e1154d3d5e60185189eab36bc30f4f538e12303e6078d1a9ea306842ed4f4f9b22346a7a6c4ed1b813d2e5b487c09e9337045374f478d3e29a27a2c82d10813d0e461893b0f813d06266844a9e7f33645224f3d8d3e19a279dc2e519553ce616f87469e6f0eec1dc8b049e6b04b43104f338d461e1a798c2f91e313cbe23e84649e5b03e419e4f2b8ae61e22794c4e108bd3c9e1d58a4a9e4b02a405286249143210c45084649e472a142f28a909e430d1451f49eb93d6007400c801b11993c7e20c8011110d3c5e78b893a82f7069c05e817b02b1227e44f84649e3b1e543cb8a9a9e373b2478cc8c312753c5e5ca85191e2b104c5314f138b763c4620a85189e1f11943fa889e9e1b17945284f0b94ea17945394f098b0218ac2324f0795da20ac0704f0595da3c0e44e84649e0313d42a64eff9d963bf63ca879314a53bee3ca8eca9def3bdc77cc5e90bde2a0a77bca8f0bca2a6a77ac2750d913bce2d88a969de31834307801c9ddf0a0c7154eed89be13645824eeb81fe15421a7c34f143e0d5c503434f869e0d345024ee98b622a6a773caa50d2228d2772c4230c9d3b8e16882d503f53b8611c86709dbf0a0c73f86c69dbb39fc3624edb813a3b662638ed78d9a0a841424ed58996131c2024ed3809201142b34ed18982139a765cecb1d9f0ebc3e24ecd838605c2765cc43146d334601a8cd09d5b005c4cb8eac9d930edc3e24ec789c2013422f4ec58c22133c30b8099038e1cec33085669d87133c39d8ec18132186230ac03500660c82308c6150136184275fc0970126186275ec74f0eaa1b1275dc7910f1a297a75cc1c702493ade0e381289d6b0c1c3be4eb3863e0c94183821880a702ac0294eb19d5e287c1a38a049d5f0d441a28a069d5b140421084770a7e1b1415085a70dde2aea751c5b11521381650880ff147d2d8e01181f908f21b32596c9cb0bbe) (ReplayFast.packedGroup 6 0x1e1c33487e30e0e303c0124abd9812346a4a9c013002e0054487844b013a131426690b906163b5a408c4ed002e00540098cf9082625ec28c86a3172a3ea40124073802e01cc01a86331f4a40fa04fc3050026005400b8037123a1f7404f87d70e5a004c00a8017006e24743ee809f0fae1c1c4b7803312a622643bd806f00e62434408860b038e23342ed84f51a8a15cc48790b912ce31ec45e8b35086e1e1c1a08673185120464b78017002600540198037123a254c3ee809f0fae133c408409f92de00cc0098015002e00dc48e895303922af404f83cb21692af63e980151db5254e46b872d157a235c44c85ab002e0054009890d12a6233427a896718f630f44698d1b0e3a25fa55ec7dd0fb2235c16b83c90e66027a44cc77b002e005400985e30bde17944c588cd0fba235c3ec82d712a60f241bc8899013d254e46b87dd0fb20b5c3bd895300e201bc03990b5079a027c55e8899899216a201bc0330b5625bc3bd806f002e005403980130f3617846a2857312ce243c01b89771132178c2f7898b15f6311c01286d109c21e84863c9331b5e36ea57dc017002a004c868489992de00cc2d5806f00e61e6c2ef877b0bc2351400b8013002a15cc4878afb12ce00dc4bb8899121a10dc33c90c6a1a31e4418288d8a19f24cc6d78ceaa18f18a401880350606257c77588bd166a196c10d822104ca256a44cc96712de22644c590c70e0e2b5c4a08daf1a361c6c4bf50c78ef601bc00b80130cd2112c04d84cb098a16a4182817091331dec037801700261cb4334844b0136182426287db113216a257dc967006e25dc3cd8071002e005403980130ce61e0c57d86a3004a1c1436884e1218e346c46888d5177637a43d087430f1a1e4438386c7131623641bb87d6a18f178c2f78cb713152bee339897712ce005c00a8013121a10dc31490c70d5e009436884e1056a262c86685e30faa1c1c57d50cd9a36234c4688c3d177615243b787a0a18f25dc00b8013002a24343148967086e19cc3cd82f711f21ad4863898b0f1a17bc47b84f709f217bc3c68629086e25444a480271c264334469892f127a386431082890f421f043e281cf0dba0b0458250cd92a225240138c3d1a2e154432d80fd1edd431e038806f188e1824305809f1ab2431a01bc037002e005400980350c9a193c34f86ad0ce61aa43c186cf121a23e40128437009a138422f8b9f1c3a23544818d1b0e86178c2f787070faa262a865c6d1004943262098910806700cc038806f060a431e1d389aaa18310542068b00a16f0b9447c4957904624a2408c735013d00ce18190c1131625bc3bd881112d6257c2f7834712ae01bc0198031002e0054009830512c63bec49e8941187a36bc7ce80f9028a073485b86210b5a233285bc77b03b606dc85b85a2a18b073431050c38e5e3b5a860c303060a42d60378017002a004c85a90b9121d42fe0e083cea17b1cd43eb50bb8ef615b46a250b9868e257a85ac7dd0f1200cc0188013216a15c475b8145216f06f40ed50b591ae1f6416b83cf038a06ec0a250b38bde3bea858c9ab0f6e04cc58850af8dba0e543d450ad8de21bbc03d50ab81e60c7a854c54f1ae335c432d50a7887210ec57750a587460e9403d4b598f6a1ecc1d183a516b1000e3da87b30c96068400150a382ce169a850c5ed1dd5427e1c0829f070d427610a864aa0ef2ff44804e958f8e35fc7134d3596ba0cec06283c30249220e1e2837e87b7104c27790770c6d0cbe10a86f10dde0c74190819d00f50ad63c686d10c5219d43848d350f860ad432a88e91a2e2eec48187a307b61d1215ac7090f1a34d43e182b507521f0433a86290da2010474a84b7213a240c4808ac31a2e2eec5aa8637129a09cc3d087a307de086c244818d052a4264441888b087a151419748838912086c0f183a911061fc420b84f3065f209417b832f0676275284cc041213142763c687091a6a1f0425b8e9500821f0c15a81b50cea18a436890750e8604d4447909d0c6e2c9c498861b0f41427625b83ef0bde10f269ac7090cea18a43c686d1127a24ec49f8ac31a2e2eec6f48b550c6e25341398d350f421e8c83a829503c612240c6884d903221341014e958e1219d4314878d0da242743e0893d127e2b0c6f48e950c6d427621b842f0e1219d42f1909d20ea279448185e915862fdc4f487ef0a0e27843c089f90ada158a84ec7090cea1e34368909f0e8a42744a688dd164e2e2c49887c307b61e8a84fc0410e1219d4314878d0da2240c48088ff15862eec5c58b550c6e25343d087a30f860a54208818d056a42664099098a13b010438486750c521e3436887430e8a1374229863711ba2c9c5c589310f861e843d182b5213206341488812856b1c2433a86d1057a0ad413988e70e89426e0df8122a13312dc0da8aec97ab14ec29e81a117a9425e00d801d008942562fd810ca127159c2658b9ca123101c29b508f8152028c23089dca11b13bc2c24db78e1e10cc6db508b8d2a1e02844c6d10e8540ce40c9032a10f24a443f858090eb21d449a508597421de2841c4ed144942061fc8426a0ff2bb47e08822a0fb0ffc262844aa0f7345c61e906aa0f310dc5305077964e206a83ac0a9014e1d1a839c795077241c638887c2978f1c045e3506f808200f42a7506d80ce22aa835c43720d319543b98548a0cf)))) (q (q (q (ReplayFast.packedGroup 6 0x5401283730b5642dc48a8bb10f0224846d79157124e15ac2f19150a2af42dc48a8015004a2ec41b98781124236bc2e688cd0b5617948a8cd1b122142de03890b7124d01c6009877b00e142de488801306e6173446685e509ea16ac00a8025008e01242708d1b11a6235461e8de918f6243433786710ce61a9c38390b70e8d0dce00980950f720dc41b9877b012e0c5c29f86cb2083124c23c4371853e0dc280fc2a505e52ec60098047009219cc33e915086e7004c04987b922ae1dec46483170a7e0dcc85283a50926407a1b9c0130ef60e7c1b983a1208101c62b68ed2802b004c04980450092025c00a87b30f7221f43f1891500e2455c30c8bb106aa243a8abc77b0b462cfc4bdc19302e101c600988c9122601c402380490086025c46687930bd21f1449e8bf70f0219cc1819157062a09944bd890b0cee2432038c3b100e1456614f86ca802b004c4648d4f06060e8c4918c690fc600528abc0130dee455c6a785cd0baa175c1d1821708f22d4475e8c68a2af004c3bd87b9214a0c5c211853ea2ab1b445aa5153853a0a1262ec01318b94546337890ca29f104c6ed50b1832a05ca43dc19f063d00de00988c915f20e9401b891510f60d5418f80ef121d21ee01b887b122931763838709134e243243dc30307b70d2449140378026232457c83a50dce0094376890b0dea1b3c04a8097006e1f743db85d71622067c49288cd18ba0c7c17b83051dae23643968797121a18a433a83db122100de0098045008e2d7449188c915f20e9437380250dea1bb43678093012a010c48983d705e600dc18f831d032208645ee826711b219cc3538795121a244438484e11ac52046408887a806f004c489830511b21e5417b877b008a011c5ae89230dce1bd404a82f311922be41d286ed01260124021809721621eac01b80ef068e243a01bc013008a011c5ae89231216010c75982670f061a9c769853b029624344888927124a243c2768036a1631dec1d287b721621e242eb819b033e185c0a2856b0aed45362f7861ea2971c6c3365149840207fc5805147858614728a2c1210679450e398806ea2831f7c3eb513f8f4644f63b68638a27706fc0925139886e44de27a85e50a9144d63038564a26711342b551318cf610dc209845ca25f04841a1512d8bfe0432895c2b5004944a661e8fbea24f13d42fc854ca24b202c027512383a22c12890c7e10e3a364a88fc3b5160944763c985f90f89446e3ef87d8a23313d42f2854ca22f16f466451158d221e02889c4ed0a9d44462d0910f899e1b120d5c7330c121f6a0d4c1a903561f12886c72d0ce1442e19c856aa2130b2417950e584820b5487251078fb61d3c3ec510585a60902881c8e70e8d44063f08fa0a1ff0a1436650fd85fa13cc46144ad8c4e12b427150fb88122c0244cc413113231f287cc43709c543de07f8f9c8c2b0e7419140138026185287ac5b721e71e3c3d250f189de16dc28d50ef89c21d1a876c38907013fbe2b78feea1d71a9433550e9a0a2013a873c4b70ca9439616686c6a1c70b5c1eb50e185020f1c1c350df82523adc0e287d8a1bb17fc219854899cb339463d50db8e0e43662f187d4a1af06e409450d58d4e1e2a869c40d0fe943461408386a177179466c50b98bda3f7285ac6d10f5141967de8aec9fa308fc3384fa5816e0562782cce50a9d370e2e68db78a0214fa6a2c5e90f261f142c283a902a20e02681c5c50f41334667a8380993b17c47e84b75820a153257dc79120c926ae411891693171e541dd8e6e92ef1c3c5ba448589061214664496b831a062465f4967924236bc48f8de90e8e0f8431349638e1e17cc3e0437186e20a124afc5ff1b6d256e1c787a29293179468d4635857e0a5c582407192460ebc18588d880df0a0436340338f2a370a018cbbb0f422e5446186350a31009e0e481c30705005e07c81cd028900561a489148027005c00a8013004e2454181834912bd009e18289ab004e00c4038806f0fc60e9a018c0270606257c0198017002a004c3c48ccf0ae223e41a5890e804f0c0c4af89ab060a01bc03883a7216a262c4b18795002e00540098025006642ec4b582f71292009c57d895b00621a9c33986ad121a25dc4b386290e1230a620984e115ea358c49e86d51586345c412863b1c8a211e7c3884704052bee181834512bd25ee334896f8cde1c9c11f4953829e052c08b81da806b18ac31687ec806301c4018803512a3099413482c705e522663b9851c902337a465540738cd219bc398823e806f18a421b8779108a321a019c017002a004c0198037123a01cc3c487af1355027e0a7814b0372076a039c96f013e262c0098015002e00dc48e8899006616ac4a8896b09da254c0128c2912f6259c68d88d3116230f42a4842f15f601cc408897695f7334457d8b2512ed30a600b8015002600944b58899122225fe2768d0292a725ac44c87e30f0e01cc4bb881112cd254604f898b12de004c00a8017006e247444c80330b5617342b988cd12ce243c3c984f512a625444868c7b117230f445f88d3127a16042318d1b0f8225fc3838c0f8dce1b124a8c4f50f2622644a88949002e00540098afb0ce61a7c35186a712ee009447c84e11a3636dc02688d311a2233c70e8c3d117e2e2c7c88c9d0a9a160460b87c1082203f41608f0495f7226400b80150026) (ReplayFast.packedGroup 6 0x4e43104f198da23c6431b51cd9a2e19528e5cb35127e2b5a704c4ed1c11472649e8c3d1a2e41ac4ef51c78f0609a28e2c7b313fd470e0eb8db2a38305bc2d3507789c2104c3a190770c6d46fe2de91bc9b0f02c40578d86a37b104c63a86370ede3c6659389310f4131fe5fe88b8966313d478c911c95cb03445984abb815a02ac04691b4916f10bc6254131957627cc45b80f918fe04c43508ae513a546ee28288c895cb02b40558ae4a37330e45c590dd0e1e46ce3b787c0826331fc33988b713be2aec4f785230bde1e0448c891717fa2e545c5813113c646cc62189d7157631fc33989ef0f02245c5c585230bde24645fe89df116e2e5409889e323661f148dbc3a901f22f42098c0f9015a02ac27684130a3a03640a38131139d31fe55d89f3116e03e463f51b393de023c046809100da1db43c9878d0f2a27ac4ff89db0a0214dc20384270c6e0fec36785a70d960dd43dc4e1795da0e544094dcb889619a26dac4070c91335610d866e98ff02b40558db4916f277c55d89f30a8602bc05680ab011a385c45b87810d3631fc4e989cf04ce053c0a68235236522de66a85ef116d33566e589e31c2e277c55d89f30a8602b4055808d0e0e33543c0869b18fe274c4e78c1b236b053c0a691b3818a04a266ac4ed19a946c62038b670f4146be36787649b97385c55d8dcb13e546b63f989f6a1231bb44ff4cd5922e17bc66a4e179c2e19cc2f78b0d0a993dbe2d585ef1a51385e2f78abb13e619cc3c089211b5e385c27689e309d61a744fb86a113be3dbc7c4853a9edf274c0798357139d385e3398abb00da27bc29185ef0f0222dc48c89170e0e2ff461c854d1f3a13ac3b989e30a6e101c2138d2f15cd2b961ab8ae49b9702b40558c7f1ae6273a6dac14d18fe273a55dcdc90bde372c48f8917166a2aec4ef8c391716263c05880af0142253c21b8c7b0aa241a43b7877309f213dc38387090e261f1432d89f703661b947b78db50ec92aee4f78abb0b5622ec8d689fe957717bc4f780ad01562aec4e78e17194e245c61c8e150aa12aee4f78ca7122e30e43dd8543011a024430c91b3235e46c48488abaa25b31ac4f54abb994e24846d78917171624645fe8bf70cee18a44c780a1011e02344a780910c6e18ec3678297236a27ac55d89ff0f1a2b5c15a8e190db644b460b871500ce204c4558aed036606a470f84e30c492aee035806d0f7231ac1ce8abaa36b329c48b8c391716246433b8629131e02844a7879309ea44748938d651186152416080fd01f6079c85351b393c613b466551b193de14ec8d7cca7122e30e45c58677131e0284047808d129e024427585050a02140c852854d119227ac07e80fb03c244746b282c1214d46b62f7878d131e02844a78ca71232245c4908bf717762e2c6d78e19120e2b5c8968c170dba1b6c38a8c9d160946ae079853a84c708bc13148538116214c11451a98dde107c36284cd0809469e1c78a369aef0e746bb505595ce41528d2c33f220a0cf28d1c02101ed468614186caa3330c8418e819d2331467e182831d233b0e641cd807aa3370c1c190831d0c9619340ce84a123330ab403d51978ce6192c3729195954e1a545345193826a23f2584c6bd05562c24715519186220c4c491518f878e1cd43ed518d8f421e9436b8393190141a65ad8c3920d1462e4528940a30f13fc8c351898a1e181c0b585a2a30f15b429b51858a1e143449151838946068403d4f8189f63e028c0c305215545fe45f87930b0242343e284b5035e02dc0be82c1102e208457688430fea3f040ac82ff11852bf63c985e90f02246448b89211aca376c45f8b8b1b5e1054209908d0f8a3eac30f81af05822bf28bec39f0f6945ee3db87b3074222d28bccaf9074a1eda8bbc6a522eb08cc3354c9f8db6327a8b9c2890c3e188426a8185160945c64eb801b00320074491516f838e048a8b6c309060e269c18183051dae125c1fd83ff0cd219c411f8dc50d4a1c128b5c02f005a18fa8b4d0fd05f61fd28b3c5050a06243a8b2c9cf0036007400c890ea2c7137c2dd914ca2c316fc310515f8ef60cec19f81c50249456e10d86ad13de1a9c4f989df0d5e27dc339915b02661e0c357806b00da1ab438287b704ae235c3eb808f011a01ac1ce8e07045a0c0c14283210d9a1df420180cb0a4e16642aa8510a2b71b3c314870722b5457619080cb18d1456e32b91579a2e240c65650ad85c62c1281dc3ef20754296047808d012213ac28085490bca27aa5acc72d0cd1004e0098b58a12f004c8524fc98026425a5e3c013178d3ece00990ac9cfb004c73e432f80260cba001c01300052f560098bd49f63004c7e44f9780263ec27bfc0131f2d3d6e0098fb29ddf004c7ad4edf80263b7a76ec0131ddd025600980949d7f004c75f4ed380263b724cbc013132d024e0098092808b004c02240978026025a023c013008d39fe0098ed28093004c02449a78026269a6a7c0131a9d1bee00986fa9c57004c7154d01802639fa634c0131a012d460098c68916b004c45a4b1180262c42587c01316a101ee009807a9617004c5854af980262be23ffc013161d0dce3bd85a70ffe16a200ac3730ef600547bf91510a7e03d4009801511922be28a8c4a1084d42de213853e9eff1bb400a4bb18f2617e43e04373802600544648f7e802b004c3bd80450092)) (q (ReplayFast.packedGroup 6 0x332a87cc98f0142208409a8837115643e47f14fad931e02847d651e78cee1e044908daf122e30e44c780a1201a3eb60eb81d1104220dc70a8fe29b3f10546ed4d0b811e023404885e30bd227ac92285a299c327ec6858ce09a7b123424386269a1727ec685880d023227ec4cf89f30cee1e044908daf12322ff448287150e2618a4050894f0ade277c4f191e318fa3eb414b87bf24063e647c28812933f27ec8f389e71a16479c4f389fb101a2414383899f13be33744e781190ade278c6cf8fad07520ebc69e4fad88261e0448b8b8b12322e545fe898f0142253c90788990a4214742df876f0ee61f145f78b570bea0a5c7d6520f815a02ac9074d9f93f6241438387bb0e2227dc6cf86a51bb13f762f98fdca3cf27ec0988543101a0c0c2ba85ef101a2414383899f0f02245c5c592431d9e276c912877c933f19cc34891e6920b20344cf8673120a27ec34886770d12274c4f989f70e36306a482c80d133e241466289d30d26277a482c905133d37e633980af015637e44fd86910cee274c63189f29bf3277c33c869313e633144e94ca184320c724cfc80d1bf20ea41d789db0616267c4fd8781123e2cd448b8b8b194234ca922c4772469391e31486569943023c0468091248a023c04680910bde391c3e08d6501f21db44f583432476086c7108ca0933f37e41d789db101a0c2c1d48327133e278c3be9247127a250461e8daf249e3cb47df524786161df4047808d0122494c922c9e7248a141c9235253811e023404885ef15ae1f044ff879313d648ec1418d76a49f279c68481d7249d491e4f58cdb8bd21f024cfc80d06161df418585010a0a140c66d88c9133e0e1a921c08f011a02443c9877d239314044f54df99bf227cc92189e70bde47243e45243a48627ec6fc89f30c52203419385431a12075c923893d1282345c6d786570436493c69987bb011e02341ea925186060cea927c08f011a024428384ff13d6278c2f485ad0c414916047808d01221e549225247811e023404887c3006649163c989db248227aa921c80d011e023404892429bf32034047808d012237e44e98cc513f6490e3c089171716490a88acbff1d5137e6406863300d60924922893d127624fc5fb8bbb1bd20c0c88a89fb248e27fc3c68df9120e389c3d185bd13ee0e241c789e320ce0c7418f89db1b5215b410c81ef1a6937e636889f70d4637e206ac77d00d601a418e821903de0a0c19f80d501f2140428389e31f7e279a926c6390712492e0fe831ca49307bc10c52478c662034922893d17ee44544fd8303127e37a432885230efa491c4ed839d0f6e1ee43f186cf1c4e27da923c80d011a023c3dd835b07aa13ac922893d187a0c9c5e880f906a234242f7854ca48b023c046809124871f0c3e480330f2617bc4ed89eb13ce49061858d1e901b275c4068d8ca47f1b5464048978e1227dc3f18896a46f1b9c3dc4abb87120e3c72189da901b275c05880af0156023c046806b012220344fb8abb0e0e341c4fd86af0ed21d943f186cf13fe099c91b824722da48e44f5923d8efa48ee287850d119148e62d88c33107a241a91bc0af015609a40f78266a46b02340349235003e0a0c0b85235811e01ac464816f050930ce2f48c32a4670ffc2264d9f816202bc3b487650dce1f9255dc9d71b4220344fb89d7076204cc55d87c30f1a27fc3f18c22957720344fb86af13ae02bc055808f127a25046d7923504d2099c10382471576279c6cf923313c548d6047808d0122178c2f785e913ce27ac28381331c1d48ce61e86af1b5b13b46cac8b70a912aee35786331b5a278c667878b0fc615c44ff89cf0b7a33aa406c9d71b421cf43dd8633015e02b4055808f00d602440998abb13c6203456089cf0ae2053c3c4878b0fce19cc35389df13e61cec384862920ee1b3c36387b906360e747dc825e901b275c4068d94a46330f449e8c2c901b18cc55d89e313ce13b42f7824913ae0ec4050894f0256277c270868b082648c445688cf11fe224428c862508c2479402786d51f162032918c5ef171630e43e48c7b0a921c1c4f9842f0d4e19a255dc9d71b5a0d1c4e78573157548be46786249b5b04cc036918709fe15b4682842707f236b42b3522d8d4e48ae123825ea45303243be522789ea17e463d5225812201b428085050a0611e45a688c8935f10844d752238f8a06cc2a6522189da376a90fc3970b8e1e9290ec5c5081e146290dc4070a3d48660a88beaa42f263c050894f215b0b8485652158db20b8c3a2521388c634ea908c6e513dd483e06c81449a4f02c405787231a4d48360188418a4171a8c625520987ae07d41c352078a1a1df2902c0fd0c0215325f2cc3917162f92594c50f1651480e4c780a107660ed45764db58dca36d2900c93d127622c45dd91b10a312d9e2038b66a3ff207c87851fd9c46277a8fdc9d30f0208543398268a3f3141c707c5a30b4211dc3be80d31c1e0c44464495b8f22256a8fbc305064547d60fe8b54a3e711dc2d051f18e222bb28f7c6a115b547b634f8786a3d70ff43be51e9880611e428788c8a3cf306c4e951e587d232aa8f1c68f082647628f0c2971ef9477e19080c518d147760e78620a3b716b44f551d98f022ce431d405b8b9a016a8ebc16f0709475636889f6a3a71e044fd4ce599ca1e02836d06d09c5474645484e2a39f) (ReplayFast.packedGroup 6 0xc1c4e18319120a38544e949c38a46273c3ce8309060602b4055808d028a053c2b88128920b1e7405780ab011e48b413448bb96fa34ac23b8372912b03e488c479d9b42275c4fd89050f0224645ca8523139e0c0c3be84eb0f3a0c8406c80f313c6225428e479d8f3a36844eb83030efa148c4e789fb120a1e0448b8c39015a02ac047808d01220c6c0a2814f01f204644f3911913d614042ba479d8f3a36844eb83030a46273c4fd89050f0224645ca8bfd0c6622ec18f87b92156036436789e31132277a3cfc1f104311e763cf879d0e7a1faa3cec90513f60d4c4e98c3117762e545fe8523139e1e7c4ff89f713863af43a78755120a18cc35289f313be4154314879d19461e945e7838913b646044f18b57082607f42908cd781b20c92651c5ab0b7a323c4f18c8381e614fa3cec9ff13ee320c319879f13861d3c75e875520aa277c29189cf0f3a1e4459289db13c648940798dab0a7d320e3cf89fb120a1e0448c8bbb12b6276c48b8c3913861d3c6418d0699330a0c3634c83860a03545018523139e0f143ed8ca3067a178c3b780f90232320a4e1c9c301aa280c05880af0d9e1c743b249c393f624143c089191776256c4ed8da113ae0c2c6ec8bbb17fa241405780ab04d2328c0fe913c920b35a44fd479f93f6241433986890f3d24164fd89c313fe24146ec4b878a0e2e1a482cd870692275c18187811232247c5dd8b3512b6328c4ed876d120a3262651c523139e1e8c3d083890b7a42ac4f14c99815602bc12f821b01aa280c65183c513e61f5c3838e469387270c4ef4ac1972a2ff47344abb845a0cea4e1c9fb1bb227ec4e189e301aa280c31988bb0f661b3c29189cf015a02ac079814f028a15bc07c89e7193207f43c08cbd122e1dcc3148c390a9a27cc39690d8938730dc06a8a030c6622ec3d986cf0f6e023c0468c7d1f4e18a40fe89f319ce328c703479f9b0627da291cabb19ae27fc6c389c3164e24c46fc85230f42323c66e45238712335c4ff80d51406148c4f989c3164e247c65389fb026623946d78633011e0234035809100da1e3c3c8879f13d6276c0eb86210bc62b046238e0f0e0a48ec14191a10b3e0e126fccabb19ae27fc6c389c3164e24c43d487a3191e1e445c989da9b0f035450186d11b0e27da55dc9c3164e247c29180d5140618cc55d87df0fba2afc8e94abb93862c9c498891f0a4627cc06a8a030c6601ac03689ff194e27ec3f089f70e0a1b444ad89db011e02340488ac10efa323c3d087a90f1e27ac91d828315761f3c3634c8f811e023404885bd0b6247244f149c381aa280c64789f71bf2270c66ecac10ef9270e27f85011386311c66e4ac186062b026fcc9e3191e27dc29189f30c5203545018cdd0fc2361c6c18673112a18da6c1c0d51b06280a647c52313e618a466b89ff0da219d431b840722aa07f439e8c8f0fd604cc6fc877d2486274c8e3853722ad471e05780ab238d490e1818e15868a275a6fcc52313e619d466b89ff0da245543148637191e1cf43f5924313ce07f43bd812b015e02ac1a889d304be0c8410d80cb1c2a196c63488ef108a37e2921c133080e148c4f98629230e455e4f191bf13bd323e66e852313e618a466b89ff0da219d431b915503fa075c647873d0a4618cc87cc6b50f0d323e06a8a030cea18a405780ab04be1e2410d8c8f13be279c27084370cb623bc8ab8daf21f1335e1aa8cd713f5456e05780ab0f0e1e248ad825e99af0354501863311761f7466b87b2a407007c9014cd78fba04ac3c3878906a20d1c4e989d722b62d74181877d0ab2335a907c08f00d6024403687b90d8e1b141ce828500463ad42838478a40707bc63451db8a1614244644fad8b7a1b44734ce690a312fb645f85808a4718cc328852301aa280c035806d1f5a0d544fd835113a61a9c8ed870517d947f620991e78b7a3c625f6c08f00d60244036872d0d8e1b14335866907fe08bc7dc844b119211e4283816f17d9476e1aa89fb06a2274c35380d51406464e3ee8786a247476c4f150f9a1b618927d6c0d514063374693c7e11a4d37e627f90a513cd350631681e30c7133ee8c987189997008c2254cc581b232a61c4831e933f1c5475482bd1c8d24160fe8cbc912f34643e4480d9ade1f0a06ac0b1015e20344828707133e03544f38df9199633144f987090c52225c4fb89ff0d5e1d9465486cf03fa18e43c58b270ada24c44f18ce18b7a241a665c9d3101a0c9c4cf80d502170d4468440d581aa273c67d89df133e2414383880d016202bc0558cc513e61c243148679086e27dc3578ca90eca099c0fe86cf0436042c31c40d5920a267c3838ccb13e633844fb8da913c613b406a89ff0f1a16f48fe40d58f7620344cf8ccb13e633141818da913c613b42f78633011e02344ef8d410a9a03e45e883d5073a03526a0c9050e0e267c4068ccb13e633844fb84e1198a36a44f189d305ca1c44387868d0bde263c050894f117a30f46f488d3195618947cc91630daa448a670c0b1015e1a8c6a087650cd227fc367842f19c2278c67ec57320cd33862f784ed0b7a152472d89069997267c2f78905112e27fc6d489e30b7a33f24cfc9fb19c2279c098899f025615e24cfcce113ce17bc4fd899f13e619dc3c089211b5e203419389050e261c5438489171872479c7d68625171643e41da8c170ede))) (q (q (ReplayFast.packedGroup 6 0x11644488c39214a14a26e7cdab09fe36326d5ccdd1b56042c047806d084a008c1fe83fb0d960dc43be4dab99ba042c0368dab004610946e485289b9b10d45764dc98ef614042968dd3064536ae085806d1b560ff48dd84249b573374085808f00d601b46c684251b430fec6e686ca9b1b042c06a89ef1b0f10842944d758216023c035809100da1cb457386c50d8e109423c85011aea1df2645c1d11915360e09987dd0f6535d60fc88c906260a126b4cc092299354e06a89ef016202bc6e74d4989fe1df269bc5e90b62187a693cb9519911fce34187f313e5342e047809114061cec3638d0b0d89093604885050a06112c46481ef0cdd042e08580d513de3374324410b81aa27bc339810b13ce349c4fd81330d521ab434f89f713a627cc21b8cdd0c9e083c69b824d0a9213ac27689e30a7e0c643be424d826634dc21b84e1011e02340358091117a30f461c8b9f166a234c22f824d1a36013414289cf060a1df46d4923b224534de047808d0122178c2f289eb2476383a126c43709c2224422f88ff0d8e1c1c12687469a4f042c4f380d513de1dfc693869d13ee34dc3218d49140604c42ba85791ede03544f7820f01e614fc282850311913526047806b012201b439686c70d8a07c4142830523d21df26a3c40308f134de06a8d3713dd349e06a89ef1a4e34de3278cdd81aa33744f74d279a4e1dfc35c80d5042a27ba695c30b078a0cea693c0d51bde27ba4ebc55106af2da460b410b81aa27bc08589f70d521aac34e89fb13a6341c1ab834d139e275c18181191a1a193c0f791a49a1b0c0c08c833e9a0f03549084cdd8d9e02ac8484ba18e1a4002085cba113f603544f786ad13a60d144e985430215323e1818c6923be007c8d24ba18ce62f143bf84e10e7a150c46f8ba10d9e323c50187e90f6627fc36b86d91a0d323e5d086cf0a86237c06a89ef191e1ee43278cdd041e476a66ec3150ef9323e2708ba11206234c3bf873d0a86237c4ff87eb0dae337468d86250b7a323c0eb89e31eda273a66ec54311be19cc047808d0122178c3ea87070e8e33742d885e70bd6189c0ea92169a0f150c46f808f011a02444c785e30bd233768fc89ea931f24f43c6896311a6263c050894f1c3218943e08813035247c25d0c90309c219cc055874313fe03544f787070a86237c376920e84c715c40a740ad8f1a30b2055cba104c6278c2de879b01aa27bc047808d012202ac72687a913d60e2418e820f247902ae06a89ef015e02ac4978bf7015a27ec1a991fa815b24cc6d7892f187a22c406a89ef015a02ac047808d00d601a40488aeb13a60d441a289cf1a12275c65f80d9028a0c8418f89df01f2083c1d38fbf14060f143be833b247609044f58d270bca346c4fb4ca39a721df25d0cba113f6098c4f185bd01aa27bc05780ab060a0c0c4ed89d70f221e844978bf70f020d343398d4897430c0c4eb879d95d63632131c79d04c62bac4fd4b598d5a2df2575c0d513de1ab405780ab1a8d22ee2f9810c84c72bac13189f31b9222ec2944aeb84c61e7406a89ef015e02ac04780230a06085467b922a95bf03cc2bc42638f3a03544f78263084203546e289ee84c72bac3ce80d513de1a84048826308962d62131c79d04c6232456f854311be328c5d089fa994748a46824ba18f3a2bac5d082351ae92e8606a89ef0d42394a131c0d513de1a8405780ab0412098a56fc0d513de1a84048850509fe23242258ade95d71e740488a03174213ac64785030a0a13fc57588c908962d2c4fd4ba18f3a2e843be4c979a1a24a2618c08f011a02442f185ef0bd2237c8964ba181aa27bc64b84211b892df62b9878a95d7279c2f789df0f1a1e844978933187a2fdc6d787811a6e15224e1c3130ef91e764e9879d138627cc06a89ef13be1a648d649c38d0e277a45dc08f011a02442808aeb0f1e27aa3cece0313f61e744e18aeb16fa22ec3be4aeb991e2baa5bec08f011a02444f585b115d5270e047808d01221e3c3c889eb13b624162808d328f3b380c4fd89d3069a275a0fbc1f7047d148e0fb877c81ab148c4e7879d1b520354501879d16fa1f744ff87e113ee2e844e189e30f1619cc48289d30d4e277c4f98c058c5246fa482c79d01aa280c5be87dd13fe278c2de863300d601b43f0870513ee270c482808f011a02446028b2717fa24c448087a1216a389c3c783890e0e1df44f5831d0d8e07c491d4c058f3a03545018b7d0fba27fc3f089f717421e2c33989e30b7a270c4828c0512022eec3d090b50eda4932602c79d01aa280c5be87e113ee0b943ee89ff17421e2c33989c31956277a5d0c9c30f3a148c4e785730ae2278c4f389df0b7a13b434584131c4614643b68c0496fb2df44ff89c301aa280c3ce8523139e36a43c3878913c619cc2b885bd13ce277c2768c75082627cc56085191a4e1a9c4498901116627dc4e98b27195613847d3825108c12df606a8a031aa627dc482879d0efa13ac4e18523139e02844a78da90f0e278c33989df082613845be832103fa3e9c4728bfd17422dbc480851908c22fec65585bb0b7e013c171905096fb1e7429189cf01aa280c4ef84e11b52278c20981330f0e19cc482877d09d61ecc3db89c301b20c6c28e915b1166274c6f48bfa93871e7409986cf1386361c8e249c38f3a035450187dd0fc247544ff49058606) (ReplayFast.packedGroup 6 0x2a4c1ad876f0eda1c1c38e87350e6644b44f58acd0cfa246448f89171242376c5ca8b35187236bc28d86570caa0fbc3ec81a512e227a43b785e30c1e0d54824861f150613642a68fdf15e2041c070882b1069455602d911522460d6c78e8797227a0e8c0d087b1212e12546a78a750b56454c89691550fb2339c3eb85e3099e2a4c39a89eb0c1e2a0c4bf8a64a2ab016c1ad91090d961b1416883710a5245243998373003e006c1e68a3f068a28a412f83210f120504634515380b61c747695149859e0a1289ec05b0f2e44548918e7d0bae29d41ad87b50dce44b40cf8b6d15221b3c2d5876f0eda44f454b83250f0e07f43398d89126d44f63b68689197a44ee0fe8324a25b29643cb8a94a247016c2e885d3212e39f288ac05b22f21eca86cc05b073a39f443d87b6a17b2cd449f88ef108a1c242f791b318f5429e11086870cb5429626283ff08f1426e08f8342a133082477150958132027422590918042049283bc7390fb52bf633b8d650b5a13bc3848afc9b1b06fc6c6506386f61b2a82ec62918f9414616b82cf0d8d405e34e866aa00316dc4834fc982ce0e120a4c0e7022605227dccc09182d3dfe110822504053dde16d82669edf16242c081b11f493db639487d49ed3086c7234efb823a024a76dc92f11623322767c1c501ad3b262de85ef19f213b43c6893d127625044588c3d177636bc6648cbf0a92241c3d2914d082a062421d86dd20d939d625e8ff69cd30edc17c83349ca713b4711410f821e024a6b5c78d1ad5325e3c68c97120d389614d82f09c2b030c0ac4e1195822342707c033107a256a703c22f04c92c2602d847708de059c0b7807b16120252701c95b1bf320f47fe4def9776256a6f0cb8b10fe1f143e08581058212d447d4dd988ee112a6e9c5e50c3d374631485bd0da2373e2768dc992ae1e826d8c1c5079d36ae2d485a1032a05c26d4c0750bc1368652c86d114a9363606681709b0f1a2c6c1c4131bc135d633c867514d5355602d80191f91354e3148e109a6b13343624d0b98de16a42d08195093e1782684c2310675341e1e590bc97af18345eb4cdd89da19d421b841309c240c463d4c5380b6006c00e8019123930c61648266981707145a34c0583fa2f9a575c2d50143016c0504a039cca1e824fbc67913ed27fe33c8c04937f0c3c4df45dd80b6064403d45d98bb201dc2ee49fb8eea45a24fbc629237927ce345907693df1a2c8fe49e7805a45224f1c041214d0a363c8828c93bf1b9473a446788ce46a24edc30b1a69274e4bc8f76939f0d6c77d498f8f22418a4b3c79120b9253e3cb90169297133c76d49478cf6251a46fc72722ed23263c9909491071e5476447f38f2a38923cec30b110514a61668fb886fb1314919437183f20dc21b9c1f122a50936066909a8267016c00d8019003a2432098ce231471042e066913a81ab016c00c801d0036269a058c0e701ad02be02d8c0a8143006c7bf409194fe2ae47df8a8c811f1db43e0408d87521f0a036c0d9063d016e02d89de80d3007c1078c6880b701b44fd8aeb13a60d4406a89ef00da27ec04680690d52016c4ff8d071aa61f84501878d015e02c43b28707139e34246d48ad713c616f42769200811b01b43ce89fa80db016c0348d07016202bc3bf806d0ce602343f2876a80db01a468380d513de02c40578091011e02844f3805b13fe1e0448b8b8b00da042c099877f00d2341c05880af14061f943c687670e0e1f0c0198d548143016c4ff877f00d2341c05880af0142280c3f287670ed61c1c3398bff15ad028606a89ef00d202bc68380b1011e02466f78764811f1c74034408d80d2341c05880af0ce61a0c629876480b701a4683810b080e03544f78dd113f60234501887d1b6216ac46f805b2442278a046c0d513de01a46e889fb1a0e042c047808d012201b40508781122e2e2c09887b9073a276c1d787951d9e00cc60b85e30bd21c1c4f389eb026616842d183fb246a1b1a098c9fb11be016c2a1813082670ff427f8424814303544f780691ba21fcc4fd406b97ee422a034c0d513de042c035842100d23374050805b0f661fa4099869f0c9614a427f824c826701ac0348a0313ee1384085840713e619fc384837309fe04cc4f34373821603544f78d8700d504ce2f7843708b241a444840ab86221df2050c9ff00d21f9c06a89ef021601ac2108cdd011e024403680ab08f2252c687873b014204cc4fd852516e502ae4fb89ff01561b6436b80690fce03544f7810b00d610845018cdd09c2140409987070e121b1c4f9923518620dcc4fd908b17ee263a1b9c0d513de024434f8f3d1ef2112a099c069140601ac4fb89ff0fce337427080a113f604cc3c687c1128236bc31281d71e56273a099c13301aa27bc50185ef1a163da44f340a193ee02ac36c86d700d2280c270810b080e02844a786952116445448f8bf70766259c5cf898f0b86426422c406b811a023c048810b080e27dc27080691406278c66e806d084a0fec46489eb07fa008c03586cb050a1df41be8372826315d409848c98bd213bc2d68f570c3d01a666e810b011e01ac0368069084a008c1fe8da080d333746ba89fb1b0603544f7810b00d601a4048806d08423634280850508f223248d083a71b9135d666e8d7513e627dc270810b080e03544f786951b5610846e789e7086e)) (q (ReplayFast.packedGroup 6 0xd8a97ec30d01254bee0b68132a5f32fd40ac51418e56450297bc23106854bd61e583cd00394bce778823106814bc629f813b0a6d4a8600e844325414bbe26587daa5db0f34975c115068143ae39190eaa5d311dc36252e7888e0122972c12125494b8e897834321364a9496e8044a25f0f3489752d7a5a64b5a970caeb0cdd4b7e350866ea5bb111c33852db85921d9a96cc4630b014b5e0e484cf05ae4b5600c801d12254b2e0e392caa5a7133c0e482d700354b4608f850b0ad54b3e19f92cb0ce14b36285850912254b2e398872f1aa94b263b48761054e0bc2333c60f02420f3404c8e210cce4a842b5850b01254b1e1c48b84a58b11dc8b452c3860638a2960c2e51c5d4afe22384490032012295ec01d0032006c49352bb847a3e5c2b552b98d2e28b295bc7eb0fb13ebe5e783630b563eba95ac26704ca0a8c17952b38e661f6a958c3031a114abe63480f7255b01d410c52ab97763932954c20f06414a9e11e83cb06754a9639b87391aa94a8e029814ca5433bc4284856aa53f014c2ba814aa53b0f143ed529b8e420bb43b2529986120c1c489529789da23da782c4ed1e0a1e02948cd590fae1ca46aa47b18f624a4294ac0ef063d4a4e1ce8b7925230c7c07788b4a51f08d419f4cf18f1a16f467887a50bde0f641f28db3182d33c62de878d0bde24a44998b8b1b5e33c2946c3df0c414a2e2db8588a5131d7c3aa82aea50f34148c3819d094201ea941d2830b454a162808c6b250716840b3928188de01ea93fc6cd054214a293ec50d0a1e243293dc56d1b8d39ee1cf8e7aa4f30c0c8cc527786aa0d2450346fd96a21bf493ac7b50f66175484b4f578b5a104c7ab8dd2a4e732ac716895aa4e30f2c83b4b0186d20d9417f830107260e44580526f8dde1a7c79e866b214a07d4366526d89261b2a935c20706391bf637e90969e8319ac7a0866ea4d31b3c65652679a36298a13fc27f0035499630987daa4c71ce43eb525f847608b435c5259a4be0e8c1d29258a4bf1dec191925f0a562f1c3dc5261870a07040b9525f8ef603d4191525d8742496e1cf807aa4b301ec772cbc71dc9495e1d88a3ca4ab2d3436387ff055a494e24b8704a49f0a0c0fd520f89fe483c926c3491479483e27f85050a06249c3bd924d067e457c079920f248d4936116924786a6289a47dc7c317de23ea922c86f0fe5490e57c87b8a47b2e34019523b86f6452291ac71f0e4200625c2c57d13762e12919d23314561a1454e52338cee1a44516518395461a44519405b80b6460a8ccc05b2331467e02d919ea2f7016c8bd519b80b6466a009c05b0025425e02d9096978f016c5e34fb380b63eca73ec05b1cf90cbe02d832e8007016c0014bd580b62f527d8c05b1f610f4e02d83d29f2f016c7cb4f5b80b63d6a777c05b1ddd3b7e02d8ede9dbb016c76e4ed380b63b4a00dc05b0035006602d8018803b016c00e4ef180b63bc26a7c05b1a9d1bee02d86fa9c57016c7154d0180b634025a8c05b16a122d602d88b49623016c5884b0f80b62c3a028c05b00a12d1e02d8b4680f7016c03d4b0b80b62c2a57cc05b15f11ffe02d87fea45b0e141bf90b1838242c2915c4f109e62bc2914c05b0142006400e801b009219b2912c6290cee18da90bc6e70d91484602d85cf0b9601ea907c77b0a0614141908207008947f60798199033642ac3bd853a9fcb016c00e8fe499a7016c304860b19a547ee02d8215213a19342509198a3f30ec4559519d80b646728f8c2a923d306841d351db855a0aac192506d8c3e412483651d580b62be436351d380b60e841cf836f00f62c4423785a49fcf016c00e8fe69817016c19f866f181619aa8cbc215232d47267168742a38f13248e2c5070b522e1c2d091bf832a36328dec0c5024546ee1e3837f05a21f6a741c1c91d0546ce21a84d508bd40c6818854e93f71dc44fd51ad8f9246a668c8e46912f1c2444b8272a2f3172c2d3517787621f228add12d0a1e143448e878d122544b686c8ab90f1e2a6a86cc78d0f262a6276ccab10f1a2aca1f7c3ef19230c1486c43ef80b60fbc88a91231dfa297c64886e7225a1bb452a8af90bae067c3d884a30d9e1db476c8023060e3ad41918d3903fa07c41038bd7144211e434686cd0c721c1c39a872d11ba44f452b8b5b22b60f3432b8221146d3b6602d83ef222a324457c91231dfa297c76c87350fae0b4c37a91490946175c52786ed14aa1b3c2d5876f0d9a429488691769db30fbc88a91231dfa297c8bc87d70faa072476c913ca2f3016c1f7911519222be42eb8a4f22463bf452f86ed14aa1b3c2d5876f0e5a45de52b8c751499324602d91150f6a0e8c84b839d092a32448b4c6cb0d8a0b441424c9180b632441f787b5073a44548918efd14be425c24a83a31a9e1b2c36282d10e6644f48adc7d91d6a183c69c4c9180b60fbc3da839d222a448c77e8a5f0746353c5279097092a068400985ab0d8a454c38382d70e661cb43e9912d14ae44f40e2915b003e0c1c75a86cb1a720dcc3278a550cea45a43b78c910a3545a63b688ad172a2d6c48c8655159a10bc52d85690ae231a28add1490d9545561a38a08a27b016c00d8019003a23621f7c05b222a448c2d58f1d0f2e44f41d190970f62353c24a8a7522aa2a5c1f786c505ae1ccc4f583cd22af0d2451f43ef9e3a1f5c3cb8f1d19ce) (q (ReplayFast.packedGroup 6 0x4fc60e28d54a7df1fa400953ed96220e7c7d8436b86ee0dac15753df807241449ef93eb80460a2c4a581c900394fa62c786c5099e1cea9f3c52f18b54f9656b8a50a7c70c74192830901ed2efe5df878097972f2c00c53e19fca010c0a7835522c94f7e9ed850119ee41449eed3d7079d0a2e286828aa7b7316c01c53d9829a3ac29ebc77d1d6a0c24049428b804211dc14553d594fe13b454653d3860e0c2473f53d1925e24a45fb8b8b0f021f0c55b53cf833e068419153cd85ae1f529e5ce0d0b514f2652793671bb54f1e1aa8a0ca78b133c00e53bb80724ee624f84269d3709e474d801aa76707140e08093061e035a9bcc7911c014d0e58e8ab4a5b72f3c52a52d79fca0d4c7f3526d85ae4b6a74eca49068a28ca698c30d061e025a58ec35514350a2e14585a885731e0453e8cc915150a2e0ca81c102e100e61d48673268600e474e905105720a2c210850126f24b5c93693af012e2474489878d1a621aa434f873b16394b5e280926d0fa62c7658e86c6a4db140463583790ef90ae6801839f07420db4936807a85170a2c0e48e9d20a24ecc9a183a90ce64ea436284cf25ae0074629878d057234c29d9c03905161f4c36286c70b322c72145c0391d3a19148f9828b08de40fa831d19d06453a7674e80390a02415c83185a69d3b00e49a18c6f26de47041458e9d0d8a133c00e84289d3b0b5c57380948517418c2d24039a686101c9dc9051278a10849bc828b27764ee49e2842126864de482884070516252c00c891d00720f52698c019276500e69e29379277241449a1840708420a2c4a5913d0f22006448880490072231443b80af0bc614041d486730fa21f4c302910d0d8e249c3be9393026609ac142843705ee0a1c14d8767004a138422c889311222e7c4378c3920d223541b485510e161c341448187035a2c12145c50120a219cc6358e9d02a205c446c817900ea064c8a487b90d8e247414583d485731aa4698428b8f221c1c74e8911008a011c0248039118a21dc2d0847507522e1c886871d124e04cc012877d086e0bdc27084591126224470e886f16b641a4481836906c619742f685f10e860ae4145881d0dae32029e2d05126864f140e4894b003a4f029ddd3bb0f654eb600c8fe5003a249430293ad124d4f169a191f327813a762878e9d00314f0e0e080930a1e168a9e0d3a9276e10929dfd3a90b414eee3e883d4a7734eec9a193b926f20f549a193b9277a1f4c82ad0550d894ef628090570b414eee16b905527694dfe5508ab7156a4dfc55453b998de4dbc9da93b92712252c2d053b998de007421593b780f245a29dac2d70d894ece48985e3268e24529d8c915268e244a9d7c019098e470628791c0a75b13b49a64d5b8612356a126c56b0ac615c412653ab89d213429d4c49307f610929d3ca570e1229629d2c30323be0cfa9d1c4eb0a1a143c48e8925269a24529d0cbff26e14e7e04e83cea73b1f943b386b0a7370c0c190539994560d44509539787f2112a9cad3930ece1e0c3f25393893213927e8c6a71fa14e4600c8024a71f01148d2538d869228ea9c5c6090b424e26286850f012d4e1e0639368a70b24c44ad53838a1a143c04a538195d2256a9bfc2b5155d4df603b8079074d4d2e10582aea6874d2c9a1937920a2006a9bdc55b08954de60e481c118d54db63f38788a6874d2c011936d268619149bc801b02da07242d2846f08494de618882d326ef09f40fd5375878e0f2400d5343a6864db69a5936ca6e73aec3ca8a5ca6e31f143e193530e124d529b6c02308521094322807709264db49b7c1c9038216929b6c01f003602bc0b882cf0b4e1dec0fd536b879a0f2c00d534ba696140423a86c525a616829b4c19102e1443e263910e994b2a3c5568ca514e1148e2918670a69711d49a55147a28e1e029b2ca7b09da2a229a5d34b013602749b283d4a6cf29442768a4ea6cb4d2c04d8023003e4d840b8807708494d8e2de8a76a6c318242d2535f8b7a14629aecab715724d34540535b94f233c45435359957217bc54653578bde2a129aac5ef150d4d4e55985ef15114d46553843714d54d3e547911715014d362de8ddaa69711d48d053498bde2a2a9a3cbff0f894d1624991a0a68731bc8d05341874201ea99fc6cf0f4144ae895890aa67b01ec2378ed2a6770c1436386e91a023f268ce8fc8a67307140df8386a66f06fc0668128a66b2aac2db8a92a667053c7538052a3e714348f952d580364b52998c6d119794cbe1d186ff0f6918561828614a65b4a641914fa38b9a3e8a995c7670ec20b1414d86ab05e14ca6664851909de2a0a703c2071c0d4c9e0b68c6aa64b1aac8fd53238602208a990c77d060e0c24024531f81b2053a96fc22f25bd4c7633486710d4208fa08ec50b023a15aa98dc209169d4c662038dc496cf37a45cf874316ce11628c4c5070892111c8b891891d6a248a98bd20f262b15bc8d553138ade3fbc079853b093e353c84b931184220c92987c5630aca112408b8d54a1d307540eb90e8a427484c2c04fef81e63fba986c6a10cd54c2e0c98174a6130b4c11f53058c1e4c12983c7df0df94c1630680a09b37104c6cd46e380ce23d43715303861e0c3400a530194363b1c55852e38c1e1834980823d25c60c349738670a5c708f41a192e30ac23b82980c30f003208f484d52ff90ea) (ReplayFast.packedGroup 6 0x4546aa547194fe48845465465979e296296bc09328c92b3ea3890550d3a2b3c96b87e90f654c0e981877ca93f0d4c5105471a0aa2b3c96b87b328e21aac3f4549d8e0e00caa38c7b30f721ae4a388ebca9370ebc5265499a8f22adaa4bc38901b20c8aa4ac0cd0089524e5b789089e4f3c9c52f4bad8a0e2eb2a48ca5d0b7a293aa47cfb526b952261d78a56a783071c9e05475a6922ada9e0c1bf0b493ed67da8a80a72751243e052d7a72641549e0850122222b3ca3a86ab25ad4e4ea479055278214048888acf28ea19149c986ab0d3a02641228501202219cc3f2948b0e0e1b0ca488c6b0bc6181ca44549182d6024c18381faa91f41549e0850122222b3ca3a86ab291e4b5e9c992d70fca522aa47d3c10a02523697e877ca9174cac3635489a90a4f9449e8c3d1a2e2fdc3c08a6d155241ac5455485956e51fe1a98a34a7cb00cc9f28a5ca783415432293a9084a4f0436581f9285551d682a864528ea51fca4286a11d2652242809482a9134ea49e086cb03f22b1ca305487806650bc3e15485959e51fca26850122221404a3b877ca22311d48885483a8ee0c72a40c27f03f551fea3a90550c8a32ba9d0d3a1075e51f62f78a50a89b4ea421293c10d8a1b2ca258077003e513404d873aa8f73aec7659478a8ef0c1c18493d728ed51d69be9475084a1404612830706124f5c04b9476a8f30d245255477812a5192a3ad37d19ee1404212534d962e445a567d34d0f721ecc56787cd28e21b12a39c36706c206bc0ad4acf959e4d343dc85a128e3124c84b4b7f80a2097a567cacf16fd516e5438cd914292dfe28080390356516a567d055269a141c280850f0ef613ac3dc838910fa191401c84070ce602643058093203e392435c93a90d96169413581f502a250a45678a5b14da2aa45458aaf148e0be42708437075611641af8b7711212b3e567891f173e0c8406c825f228e012c5308b7f14f551be50b8a4526a2321aa36c74705261d0aa35ca0d06a22892a34c76d18012e5e2708437222e2e5c22c5421973e378a610ca6d15522a2c55784e1086e308432e534da69a182c01c92b70c165082a33c01902ca50e403d54659fca50761a49170a69b50749a6850115ee00e433987eb28c5414e51c8a3d09c2414aa31cce70fb21f5c2f186050e0e1cd400c8cd300364af409989110f0210dc8348916a83b1c749a6850115ee4ee43be8cf7061250729d6ca3918f6290a829ca3920a6290a9a6c039080e19cc9d684eb0a1e06ac9a6873527724e0a9a6cfe50036314c9a68924a8b329e45398c7b14c14efe03a8165012a0a129d6caf728b21fac57b8039080e19cc3eb93bf0e6a006c9d68c52a8c328c4a2fc345148d51762de8a72a8b74ea49e0944b0035516638e93b92781515e1d58a3a8317451c0c58ddaa8ab0be4523545381aa3b844d35451818a0112a27d277148e50b61a38a18a0ab50b482a544d82e209fc26785a4a8971b1416886caa86b295457a8a40a0ab4154a1a86b0a893511c3848a4511062962a23ca571106290a895c01918a604cc00d912b25a93bd639a8ef4a88b4ee404a543da87a4842a21c20503f5510652e8033157150fe04c873aa87b0844190543b8f521e943c88da0a8731cd413a86c6a86f05ac04952fd861e4bf2a1ace93286a415c21394050d8a45e403b873103864eeaa1ace9318b210ac63780790d96404413f9168a8671ce41198670a863084418e53f994820ad452253df853e0c8a82ad05527be50c4a1193f900ee124ca0285a720223b3491a86c4a86314046118c6f1d7950be1d88a36a0ab4154a16c501085150ae9be831ca77309fc3635055a77241529cac2790d95415682a942327f201dc03c8493085250142d3942520223b3400f92350d920a1429d809d05da4e52a0fc16102d6507c03d5429837e05ac1a181f50125509e1a29170a5af1c8491a92d6a84b1684a0685a6a847415c35b871b0d89508601c9106a83f3e7c049541d87b62452a0dd3870645415638e9054a8332a345558c7b14dd505e1a48a36a82b1dec19d5413867a0cec02282371aa950461db8a3aa81f28d41a68a4aa81b070c9c347cb9a321f2aa05c23d0685502652e83b71491435e0a7899321ae052aa03c3af14a9501682b8427093e1682a01c3af14b94f7e2e68c58a77700640b8436b956a28cc1a68a4880734f7c9e2803885eb178c2d4403986d64f7c01c849f28024eec322869f0d5a40fc280921105ea4fd29f0c50124f64f842b342f5878e0bd2a00c6a9084d0dae9ef93c506d54ffe2d481950bc14f161fd850d0d964144573837b0b5207249e253db878e182400e4e9b84f61b2a1b5d3df0072127c9ed92111d360dac9fc93bb0d424fd29fec35514394fe63558426a7c3180c6aa436b86d600e49ed92110a024f7c9f086450d72450c17a53e1a7be4f6c74d836b120a1404359914307ae1df4189831101250dae01c93db27be4eec32292110a0209ec3be86c70ea60daa74dc03927b648442e685350b9e4f9c9ef849f078e0f240ed93bb27f21a8435584e90fd64ff42278e9b1d2200649f053fd8c0a3a3c5a387d4a7f34f6c9dd864527be0f1c01c92110a020bd401c93db27be4fe490853fb860a0c7a748c6090e663a4217ac2f506d61df29fcc27b27ef1c743634e8f8c0a3a3a831c30520c54fd6828827b27e71b1c36584750e75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ae3c08ddb123e37aca8dc4e114c15466182831caa2f5424a80849f27520ae4212850d0b520654a87ce9b00f5543651282211475542e0b8809b299d541e3148c00a7c34f949f043679d7652bc4948b8b16ee4f941b38a5ea9db1c745735401809201142b453e1871e297a2c6c69f085910ae354842c8573163421586030c0a0ae4a0095010b1e127c216869f299d1636a8082b90856163c24f858d2102512c9f0458daa02484430182b90b22163401c869f0efa10845ce93bb27c2541c189809498b32934527897f14ad10aea85860b0c1254042c7849f18b25434a76842aaa1b540424f950b18b2182c304858f0c8a53b481f4c59aa165404908860b0c12163c74d8c591dea0072a85d501093e542c2e6950d0859542ea80849f2a1a10b4a8092112a160ae4a8786a700a614d4297950d2802178c2d58ae71606443c383827b0c32071c0de81472a235444a8aca352a270d4450e5511a7ca24ec4a08bbb1b5e4dcca888a6f1a362ac2a88c7a11bf23682a87d50124225004761950eaa1754042c880392a15543ea80858f15ce1b2413d93baaa1b500415c95010b1e1a7c76186c4aa174eeca83909f06263afaa00d50105721aa424f842d242214d4a008b03053e0a74192548f94460d1451c437585a20b3433842b986ea008ca80858f093e101c3398ae71606443ca2587072a0600743059509057245a403a829f0bc2523c21687e916d9523e75e87b48573182c2f185ab04f62c44a4794710f1a1f0449e88b117ee0ae2a38d471156954261ba95011606484414e829f0a6a0c92a83c31104ee0e1a94bca5d14de2aac5468a4914fe10dc2f782f9252d54162b991aaaa07180c303801ca7c3181c2b693e0a83716f451d497b92f6506aa80c37507f653baa7fc3ab14a9496e3dc841d24b553f6a1986baa9f70ec452354f998862902a7bc23105b153d62768c7aa9e70d2456254f18982133c3b354ef8a1a404488894eda8960072a75c7e11ab153a663d8910a9cf1cec34f90569c870c447214d2186223482a72c60b062605bc87093aea9c705b41c354e1873e1ee2a6fc4cb099e19c2a6ec27703f5536e34f8428a3f347e452254d98762290aa6ad3a114f5508e3bd94d898df4eb451e4375a77625641ba4c5b8d4a508a1bacc5b27760c14a6a84291a3e0dd434f857486eb4eec182803918de53542148d1f0c8a2de42ba86a906ea0c72a6cc01b04564ddaa6ad4d50851535e4cf8b04a9ab4eec01c8c6f23820c1432294d50d521a7c18e94d116f23a3c1bad1c123421b2c4928911121a009448e892706ea16f42d285e312fd53569dd803918de2de418284070ce646849d1877ca6ef4ddc00d54d38e3a4cf2a68d1a1012e533e362944b0e75530e2d283750d9531be182849318de4674322837f17d6418c13d85dca7770dac9dd94c2a99b14a436353bba0ae4eec21353c1a7820492760c09d1d81532e28094250a75532604a8097012644aaa63c2b514a9531611e833aa9870dac21454c1927a3b2a8f3caa515722ab45598a810c523aec8f354b3a6a22a22a52c437217a0884384865ca2f315b49b64eaf9d5e28ca6bdd44b222235ea1b5c36b294a45e2a26ca3528570d14525517986d61a7c3548c5918b6513262ccc5922f14eee03b849f0a022b3c3be4c5986d61f741e987b30f6a127c62c8b11055240fa8bcc03906d650aca59850120ae109ca028077093e45e43058609284a4eec29d87350f061f5aa5fd451234952f61a28a48a97728b41a28a42a97328bca5bc345148952d65158345148152ce1b5942b294b14043be86ad294952c651383451479529667b89c7060e23e41a28922a85710a462d93a90c8a40fc03b8acf28552e5e5268a5d14ae293c52c8b9714a1520e7068a78a7cf517454653a18b7a2ac2706c5bd15552b3e3bd85a7202238321b5cacf06d6173462d5055874632ba7dcca25068a28ea1b5cacf27ce41541b5869d18b614049d0948314da2abc2708ab714b61e542d583af27a62a2c7dc914ca9074e8482a836b159e316c32286a10b5619cca4153d3a7a61df2a41c501295a1e0475d8919177633d47498cf729054e861b58acf18b600e4724872d132d344e3f58ce686d70dac56793e70b56415432286731a261aac62d85352742529452d4df194da2adc54594751be2305aa52ca31156e2ad46fc834506a23f6a6fccdf9179d4e862d59211294a14049d054af9d761e92a52c781123e2cd448c8bbb294a52b61a98a329a270dac5678d1315522adc5578709156a296c2d594a8a957296ca54cbcf28f720f40194d1386d62b3c9f385ab20aa1914203867318b6140429a92112742344aa20c70900654e869e98320a65b1c1ca204d138f02246448f891717762e7c59a8b8b294e344c75d8caf265a4e84a3d5477a792518e7f9878086d700e456793e720aa316c747844f0a6a140424f864506d6518c3558a3128be441c3be8cd3061a0c3c04a546389d233dc748947706410dae01c8acf27ce415462d8e8f242214d428085ab0c8a19cca3186ab29520dac3be830d061e2472a54c781123e2cd448c8bbb294b344c192546380722b3c9f38e8f093e19cca314e8f9d1e38fc266844ca8c713a4a314d1387120a7c68994a4a8c71fac2278e910fb2182ca3154a795562a345588de314dd52963d2876d0f22293452b8c0114a1528e76d8bcea943) (ReplayFast.packedGroup 6 0x54fc42986ed28e1556e10b8b112005555e15486ed041e425c2379168aaab00cc527434faaa20d3aa38d4712933193c10b820f162245a4801846f212d214ea9f88532aae5552429c85329312e3e2e385c51901214ea9f8b8f10a6555e181832ea5031b3c36c86d70c9e204c104821302f24a048b4554388ee549c8f9953d8b5206547d94853971e214caa1953d060628c4a9f95532a5a193c10b820f22d22454237850f00f603a40b280d702224b061a88a18a47b0e3c9604b8f90a62aa4aa18aaf0e1254f452d8ab52a7e291c57a893b17762e3c10a95570c9d2e3e4299460865f0854197864e90a7214c5c7953d2a8619cc91e8780aab30444022523da6e6386c48b8b8b247a3ff43df9370aaaf1b3c4ad4853971e54f4aa188532aab550c35c55538c861bbc8cc555181de0c92aa7c62f0ca92b4e2808ad2971f54f49b995432a7e19cc35c82151f26193c3678fb32a2e553caa88aab14de2ac4a048709171e422aaa8c2150c9e1e043678def1231553e52e8a4d14b2293c845954192322eec67053f3a1ca550411b93f2a67f06542d4485384924dcca9f867314ba29343c08a5914ae1c244ec89a1064e246448f891717762cd45c587c30f8206d42f1933f14a210dc60085ff0cba18c415e8852a67f141c3be830d061e23648f995270b564cfa7ffc80f1ffd5536287877caa871b94a9e953f0c9e085c107916908ee550caa28914aa8754fc372864f042e54f4107916908de01eca8b84770d5619ccaa683031c36552c1a98a23144e23e4512850f02ca03a421b954301ad55368b484772a920d34aa288f8aa9749f46ea890caa2f1404a8b5549a30a3754491551781ea545aaa3c1650b4555162878dd4aa8703e4782554183ea4392a9fc64106bd54f633994710c861bbc7d986f12a794ec61c286c1276154f60b38305233a4f3c1c2953b0d82178c9d8d1c10b4e1dec286838507020a0c1d4915b276154ee94185a50ef61b041c25539aa6e3b643c68aab14921c248bb55378f8a1f048fc870929b153eea7d8ab6aa6b48446355533aa6229ba7f2c3c9078a0f1c00c8fe4aa6316f453053afa75e2ca27f2c3c7079245c47f2834d1fcd54be3048f6caa5729bc21b8a8caa530de423885a8a8e300e4a3894d10c9d4fb69f687b2aa030f0c1e0801aa3af0c4c8eb54d196f2085c588547180725404a95952929a254b448983130a1e05bca38910f299e11bca97905103924b52a96c50d2a4d54a6a94910f299e11bc2ce8477122a0c4ca96952fa33a0e02a96d0510392542aa95c31123420a0ca8e846f08ea1b1c106807b0e76059c8288d20aa5354a4286850f122954a6a93947112295346a8080390ce60c14327820f0efa1434287927d29a200943c0846f0b3e1c2448b919d17162fac1d4915b0f8551c6189816f2a1e2ca42d493f520a211bc23a807b28e20062a93c477080a1b1426694ceaa3b468414181fb08ea1b1c16a873a90ab21543e15517a42214faa88c50d0b4616840b3846b00f5543e0b78b29213e0e042d492110342542624a85e0aa0300e4a808deb27de542496a5501a7de37ac01c95012a165426182864f041e5422a38c1c528e1542e00c8fe4aa0300e4339864f041e0c14a3b95012a131df4286850f012554069f783051bd604cc00e8019257a24443c0891718721df427585ef18f551de2838b92a8e3067c06b53ff89da338a8c8c30b23214fbe390806ea7c3414472a53c98ad6045c2bd53bb86fa15aa71dc01d1aaa44ca6f5c4750e3e1b1256fc53715be14fa6d4c7151039277e84f921086cf01e46d442b98bde249a0a3c34d11f100e61af82b9007239241af89df0d4e014ca80849f0b1a173c280869f20ae0ae42d495171b1a14d42978427004205c40db81470efa0bdc0a8908124f6173435185ab15ce2c0c383826b2a224d4c9ac8ebb06ce4f8449d8bbb0f421b4496d49df86be0ae401c8e4913bd316e286801d02da16a24efd50113be173424f842d13be0d7c34e93ee984329c48778ab293bf0d7c15c9501093e16ac01c867328ee42044ef93bb004214341fd85a9032a36340b88bad15ce316c38386bb258652649f2893d12822fdc6d7878114da2abca3a8d1a93bf51dc82b89df2a023a6c9084b079586234a4efc2b92a02127c2d584070ce64ea421280210a1a0fe42d481952a1e36340b88bad28e10f9e71d8e4686d7127c216435faa02127ca84842d057200e41af836b160e0f9a215c5ef14e50daea8b836b07f61434a8482b92a02127c9ff43e7aa02127c15c95092a2e0dac28683fb06be10ac01085a9032a542a1afd51706d60fe41fd850d07da542415c95010b5600e420386730b5205444ef91c529da1f6c3be870705ee5474581826b19ee0d7c4c089f9155229f45368a8b148e308421b84e109da25fc81885ed166d0d7e9e487811232247c490886f173e36bc82983ab06be0da43b78deb1bb60f9ca8d862693bf545c1b580212a0251dc2e983fb0a1a0ae42d481710136533ca84950128ee545c1b586451622277c5819525853e1ed2a91c3af1e4d54860298144aa3f425c18e5477aa2e0dac1fc83fb2a120ae4a8085ab2a3e4714203867328e351c4a3b8a7d14b6528c545551faa2e0dac1fd850d057216a4a80950907f216ac203867315ce1c1ca8f947128ee52aea558ab6aa3f06546c6856aaa3b2abc53d93651bb5)) (q (ReplayFast.packedGroup 6 0x550620986292b3a16f44ff86dd2b3e36a44978929158622c468b8b772a81567e2098629127a24ec56188b11a2e21bcaa0cb570a321e3442384f103c6079472387bf09762c040d88fd2a92f391c15e87c2811b096c53e8ab514da214c5508aa9011a1b3c4ff408d860a096c5368853154229f42098ab50f1a2aa431486732b3a16f44ff86dd011a24f449d8ac311622eec5ab85210f4a07f4a4b54d78dd656a26d4c78d0be617d44c7958d190236a43e1544384f6475c1028914811b178c86494750be617d4283808d08de567c2d452358a0214da82ec399042254627f9c6dd0722396261bcc3720b9096e2f188530ce63fcc36786eb1a02096ca218aa314ee55043c0425b9fe6340437586cf04b64dcc2f188532b02092433992352887140490895350b42064482b8db6a46b05e43c0891917fa45ac48b8b8b123e2cd45dd95c9288639643d083910be617d42de85c114f226a44f094d69fe7096c2f18853246a4b147f995cb0a024844ae69534ab973fcc12d95caab9b1684237807b02c20594996890aab97214c339878112322eec55195c7a6c64b6a7f9d2350072096c9b985e32b02092433995c71fe6572653f8a6f155618a48f1878112322ff482e8297123e2cd44378b95082629744fe89c5130a1cf42be85f30bea3f4c789818b1ef93f4e3bb84f3108e078c0f28e470f7e1c541b48361102e05fc7e955c78a02565690895350b4211bc2ee8db69fe719cc3c0825b0ce6510c7f985bd14f226a44f089692b294cb66f5932d003556e623795b8ab6b07f466b52c580464b12a4ec30724d5510e4b089a113b2565452b532d8e424ee291ac03904b6178c4298673265a2a8c2f987811232245c5dd8b8b246a29544da89ed12ea01e414392db0b561704ac9958d288548d6429923515454cb603a803904b65604339949d0a0256d455593590c521e0448f8917166a2e2c66382111fde4cb448e80ed273649da663c477080a331c769532da65a3e7aadac5e304b6527401c95810ce656d428082ef00f2564c1088adf0e0e3fbc3c08051123e245c12f8b351716571aadac25b293a4dccac085ab0ce608443c08919177633d46ad82110b561404177803919ea57246578477080a37ac2288fef24ed527603a825b0bc60d9ca4e93590a0e168c2d08d8d277552763398781122e2e2c48c8bbb246b0d9c8f9958105de01e4429949d0a1e168c2d0816b08ea48d4ada549da6e65724a488ecf293a3e7aae4ccf52a1e08161028279055d571e10d8ea91c8e5222ae2c4770541570e0728320ab832f3c52b55b7979e2932ac4c3092b11543e5e788d884b7178c429867304b61b3c3758d01250a059c3c0891917fa2eeca87953ba0ba2a8aa87c6cf120e39642d583892a7541765558a6f20ba29fa12dc5e32b02543c429825b2b0219cc3c08919122e2eec5c595b6ab7f11bc8d055b795461e342f190c92b524d8c9ab87a50a0e0e2494195b705060a04485816f0b522f3415c95bb88de067c03d425b8bc6560412d950fab524a1212dc6730f0224645fe8b951776096c5348a79155638342098b250f4a1464290838901b2145c8fbc1fd23ed3b3e2de892485730c4ca878ecf0031096eac085e32b52432412d8b292506141cad982830571432623b8deb27de316a12dd5812b5243243a9825b2b7656f603b933cab7701ec8ce819f064956e643d807aab6f0c147e491d706fe11bc1d491a10d922474a21c7071d51432633995812b5256cc14194430a1e4324492544385020a0c3f286732b021e0448f8b350c5255bc48c8bfd129a178cad495b708de126c2d487670e3e510aadbc07b2b6e4e8e0b385a8a193143c86493a2ab6f214c23a86c32b6b13949ce55b39f9256c623786caa88705bc0b68c53118a56527e4c3051f9201ea7b4cf9f28861c1c7b455afa7de006aad6c5931d3556ae15791d703fa08148f18910ab530e64177827b04220aba9d8c305233a4ec2ad3cedd25d22452ad2c50702de0c4ca878bcd070e181c14080189dbb0c4476e55a38626543aab1c3b32ac556861e183c12a15567e8d0816f1229023655a878d2b2e02344fc89c113021c1c38a8aed102605e403d85e11f3e2ca448a559d8db655845748ce0a50b4844942559b84f24d2aaccd51700f5565e182919d2b09565648c891f122e2eecab88b35171655e44cf9576ab2731ac8f99369aaae36dca0f9368a46f497491b4fe780323f9aac8c4ab0ca94d06ac28e7b2681563e84b87b8ab1b263c79b558b914e138aac4c0c70645561e16286c8ab0b0e041bf81672ae5560e5dd95712ac5560642986b6a5f71b9cab5827b073e2c0c8eb890d062237ac9f092fb070955f61d494892afa5362abfc3a9075e0ec45278a3b2afb0c2c73d956aaaf70d4c51655798dba0e5472c55778f1a17cc2fa8aed1026170c1cb87a4843f087c38a8e46aaeb123431b557384f601eaab8cbbb17fa1b6c9128489120d55be020803f0cb555b6373956b04f60e7c58191d712160c447218deb27de0e140e0801aaad72c4494155698e2a559e1d987c2aacb11bc2524d2f8ce6101c697835e8f3f0a743cf5563a43e447aab0c4150db618da7c5cf8b2abf0754313454587525364a448303073a35dc5ee8167116a2de4588829d06390fd625b854507ea10f2aaed27926fa32baaadc35306aa2812aabc0ed1b6d51c6aab955a90a7) (ReplayFast.packedGroup 6 0x205c09a8843105e23d41c6887110e62b0c4588daf0c6e148428c86e10176018c69e81d701c10e360da8a5b0a0e15f484b932f042232bc9448a4704d609d417c836906c205441c68bcd0b52056ca8584770166024a0dac2ef0dce43241cf9442826f214c04685e3040a1b9c01c95810ce604dc53b935714ce1e0448b8b8b12322e5454e89b513da25d42f185072ada29543ca85f3036a16ac5888abb050e1dcc31786310a36376c20787bd0f863fec7e28f368f7b1b9c38392e90f7906d62f1850703692aee2f185072ada29543ca8781122e2e2c48f8b350ba6331c3de94070f851ef658886e70e0e3e7c55d890a826f178c09b82058dce00e428085cd18d616843dc91f30f6636dc237874f0bba507c1cf9386826f19cc3738039040a4d543398781123e2cd45cf8919172a2ff43cd873d0c5225342a29161026e1dbc3de950714e6104c8f18c7d1e2641960c591e0826f1b9c09b88fb8f66096c75e45458bde298a09bc6e7007219cc58881370b263af4a9286ca857b2c4437395ad016108162f186e70a0e08142e6874a840b178c28386e7040a29a453c8413057a1dcc6ed85ab0e950af62fa84130a0e178c97d8a570f2a1e0448b8b8b123221bc5ca86e70e7a478c15e85450f850af63ca89b913e2141c2f187070f7e23ec15882bb057a47cc2d185a108de11d4a0f8132857b07f428385ab1622376c2908f9f0eee03641b4836102a20e245e685a9026611dc0498309064508162f1878112322e545fe85070f361cf4314894d016208143b78795149a293c4ec841323c62c9463e818b091a4782102c507026e178c0dac5a108de1b9cac741378f0208142f18629123e2cd4ab7891917fa253448b8b8b173e16ac2e98cc7026e1f0c32a8e47036a0af425b957f0826478c8478ddb03c6419209bcb110b561e044908daf0dce1c1c25d87151f3e17d409b8f6981520294313413796220a1c2d586290f02247c59a956f0f361cf440b8135105e23d409b892515772c442e8909704220c2418e41378c521e0448f891917fa24846d78b9f172a104c63e8ddb0a421b84279806309b634f4230813701c108162f186e7040a1d2e2d0825b88de563a102c5d11622425c1088caf03530d2451c40b18dce4324ab5839f05de09ec10295ab23ae2492046d39d0162296c3399581011a2ad45548853154218a40d4850104b63ff449e8ac31a2e34bc6db955701ea5094663846f00f6340448a8279060e3da21afc30d1575096e52d85ab1bf102c69ce86732b022ad43c68aa910a62a8431481a90a0202c449e893b1586345c5dd8d2f27620d7c56f867303524e745548853154218a4058893d1a2e2b0c69793b104b6569448a874b2145096eac0885303524e7455a878d016224ec5dd867315522a84314893d1a2e2b0c69793b106be096c38f87212a160724993425bab02214c0d4939d156a1e34058893b177619cc5548aa10c5224f468b8ac31a5e4ec41af808d26ee24548e0846f04b50d7e2d592110f4a1bac1778389288502c69ce8ab50f1a06a4280808d10a61f043e287070752428c0b783132b46569484f8ec124224ebc1af81c7016215e491a50a39dba1404ad389150dd6340423b921121454e763398bff27394f467fe8a56a73b4e749b9808d0352363c765474b9a421d2c0b6932ca6ef0a0c5a683111dbe1b1c23a80750d9e4a145aa860703fa02bc9bb53b18a0211dc66381670b9e169a9cec1a90a020234ac088530ce60c14a6b959f04b64844374846f06be2b7c8d091c1202214dc3018d970f02157448e8095008e245c3c68b5d1716310c8b851618152028c4f2843708bd335e21b8eea86bf0d7c82b90a31a01096ea6b825a978b19cc5e2425ba42219ccacb8fc900f60deca8b93b106bd06a6046885303522aa412d8aa0986f3ff452d425b956a29f412d8a7d14b623ce2de8df884b72ad43c68a6d04b622e449d87c10f8a1c1c1d495970dd2569ca7a95a51515096e3398a6d0f1a18a42098bfd172a2eec5ab81fd0b7a1e94290838919ad06a6046867303524dcc12d8781122e2e2ca0187c484b706a49b9808d10a619cc479825b0f02245c5c594890f8923ce33988f187ce295240ccb8b1ff9096e0d49373011a19cc31488191c261e0448c891f122e24845fe8bbb2ae22cd45c58daf129a267cab787c51e4a096c5278ff32b19096e3e28bfd0c52096c63e4819835202343398a4d07cf2ffc7fe41a990a61cf433983e7130a27f45558aa314de29fc61b86290826478c3c0829712322e540d4876f164a062c2468f7c835319cc42983e714de29fc3c089211b5e245c5c58aa3186e2aac31491e3052e27f44e28985011a1cf470987c10e2a3e1437088f111e6207440c81a922c10f9eac094d7011a1e343398781122e2e2c3e087c50e0e0ea4ade959684b71b74ac1408d811a14042f1885304b648448f985a1280a11bcacc425b84b656042f1808d2b3e296c55a878d10a62a84554862914da27e44e089810ce60a1c37582ef042200e4a3a85f30bea3fbc0288a1907ce24bc4998ac31b5e327c9e881d328f6170c313870709a6214c9ce53d199023cdc40e871527a10f9e1f38da98b821b6c48343e7931e17d42f989f9138226046d48c81127a207468b871507cd567ea6b9284811b096c0468a5b14fa2ad4ac08a6d10a62a8455489f91382260412486730afa))) (q (q (ReplayFast.packedGroup 6 0x24645dd94d328e61c747cf82111bd61b1c3629439053e11dca749509923a3b3ca8754e98a1e562400c860b0b45518e48e88d91d9e518a1edd3d100c61c7418294e900ee01d41cd81672b2e3f248708c1907921b1414193af08ee0f6aa74c063290a535c35b54dd81ee0c7aa42c71d00f651ee23786c4a7a3018c9e894738fbe331a9f1c3c926ea007400c8924a7a30d9c031871d27c64b149e881a10d8e51cc183887aa8e706841428095061221eaa21c11300894f8e18293d1033e068418f53d186ce534a8a9c46f22a54ec60d08eb2a4771f4491d85a8a73b2cd46f4870d1c8e0acc3a2504f8e1a1cfc8278aeca6ef1734280935d8f6e1ecc1ce90970942125c9a5d4251b6d4c9e57c85d326471ffc3db52fb84f6475a974c5d124ba1ed2944c2cd03ea091a91bc5d10f6547de23b8094a2470aa4152825ea23f17bc8bb508f8c5232f271cce3904e5419637a892d05d2475436584c90e753a2e0b38e8b1f913fee10893e29fa70e9418e4f7d9efa1ee27e2c305073a2de47bec31f1e6f03bc57c4cc7a2464452661c2a1250930de8ed921090a72ccc192406380c6214c3584c11832e066418f47bd9412510450b475194122f3c50d46e194f60ad453f446b95120ad45464063986e330c2e687bd01621d5401c8db70ebe140460886e100c61d4418d95572b1e2b7c07994250c06181c028825f08d64b5411580469987214c0318aa5155a18a45388ab7150219cc3708c370f0224645fe8c7d0e7a1e6c2f189211b5e3e148f18297131228047cc8f7c8ea330dc3a886e0986f018c5388853154a19cc55c8aad0c522adc3c0891917fa327c69789211b5e247c59a8bbb0dc2178c6618cc714be2f3c4ad85ab0d9e140456f8db72aae181c07a8c36998f19cc0318853154a1b846088ab70f022464556862917fa34bc6634d3d8ece3fdc3644cc78ce62a942f18a71156e1e0448c89211b5e2ae43148bfd193e330c2808cc715be535c9084cc7954a178c5388ab70f0224644908daf157218a45fe8c9f19863fbc9fe4cc397762e5455b8ab91312280454085bd1f32104c1aa90af102a4d74290882d09e6038261bccc7265a244a608c06329092aee64089279f0e4c8c3f64871885e1d023a9c6e92b7d1d2e10c81f12b651b863a9874b0dc2174484b47538e961d4c3dec7b70eaa1ee23a9c06310a62c4455b86b7042232bca3c474b80c62adc55c87bd125e1d2c1c487531d7621c4a5787a30b561b3c01c8db701e64ff23a9c75307324a1247dc31129b91d4e55c838915021d4c47d86cf0b7a1ea247dd1f31652244c8d0881788de46723a9cab9071216ac0d087a51a0243248ce84952342456c60889128e971ef449780631572214c5528aad0c521d2c40b8a5f12b61b3c43885010b4211bc63591f30072564c3a986c31b6e555c2ee934b122521c64298063154a2ae43de892f14be256c36e86db071e3aec4388aad0c522adc4c48a010afa2a0490f8c81102a2fd442586b714e209248f1820311e3002c17f81e528e5205e4298063154a2ab431487bd125e1d2c59491f312260a0c1888e43070a07040b38d0126591d2e55c8aa5156e19cc2d58bcf0e96297a3dec063178a2ada3a5c74b0d9e34040cf91f719791d2e86487bd265a1d2c4898475271230423dec16d0f7a54d413d91d7070a0c4448947bd82da0c145f58385038a0a0c489850f01ae16a40cf95088e974cb496a89130502475a15ec311070908161628766836b0b3c1c041838b42330c2d2413781b232fa058c5cd184502362768a3a80c70234429867300c602c45508a6d026e1d4452d86e10b9a060c53e4137ab0202c4536885315422aa4031808d0dce19cc1028a7d026e296c0c18c37127a30f4a7a8a8b0a0e1d2a0c1c41313f226043cd873d0b562c441438ffd127a24ec4a088b1158236bc2908f850c42060c7be41378dce43240da8b1116520af448a40b180c602344298673016204dc47887518dce00e43de923700ee01e4ab2875126791ef6588858f1d3504de33981370dc31b9c47d438daaca563a09bc6e70b562c442e6858f0f02246448b8b9517163a6c1c687c10e0e0a82058c063011a56044298673040a02c454e8a6714ee1e0448b8b8b187253d454285072ada3ff452a40b1840a19cc09b80b10f02245c5c593d10dce4bec93e82bd8f660a0c3a786c6816319cc10281370f361cf431487811232245c4908bfd187236bc4a68f25057a1dbc3ca80b1149a293c2098c7d23c63e1483240b1840a1b9c3d987b90e9e474c05842bd8f02245c5c581370dce1f04383825b84b61b12058c62923e602c45948edd09d6141ca748926826f16ac3c08919122e2e545c5813714d229e42098b251bb61f14275957c826f1e044908daf122e2e2c48f8b3512322e545fe85ab0c522534ab782bd026e0e363ca8a4d164a293a09bcb11050e1f043e2810d0e2a526c7fe8f25149e3e147cc911e80c704dc9a48853026e2a84554808d0bc61b9cac0850700c647cc2d185a108de0df4611874f283e4cb448a80cd0ad5018e53685e3040a29f420989f91382260412486730afa16ac58882870be617d40da8a5b00c60ebc05dc7950c521f0c49e893b158622c468b886f0c763f4c28c40638bc62c440da8a5b0f2a081453e8a6d0bea17cc14385d10b5618a420989f913821b9c3cd873d0ce61c1c3df87151f3e) (ReplayFast.packedGroup 6 0x13a47488d1f089d578e2e792111f663e4c14e86c6abc311d415055df84263e4a358c1470d61576e0a388eb00c5573623a89a2ab5f10ecad1c439166d545e1a48a48a7db04545e85369a5fa0cea8c7cb0b053e0e9a883c3491481432e0dd81c502994326368895aa1471e843d2838f1b4141e600c801b2196242a7f8caa7153a295ca4186d117531e443d04b1fa6ca5754522475788de2c7a16cc0770946060a0a3c063028e1d5c9b4806305b21d5c0a38ba927da1c743728ff097530b640a380630eae54bc03193ed0eaa1d3c5d48ff1a31e4324363950b050654ea3abc14705b2018c883860919a61cac3ab86f70fbe21f465a8b110ba20a94a8b475785b2051c5548063220e54fc55a86051516178c52d8a6d2bb629f4a7a85bd1fe222e20a3c2d900c619cc83c93ed028e178c304860b0c0a568c3c0891718721b9485195af0ead568e031953f2bb54fb637b93ec828f0b6483c80632b9a1aac38e86e5231e43243638deb050654ec00c814722e154ee1e480932917143cad153ed8fbe4fb283cc2d900c641e43ef9152a0f3018c16c907922a71c7437291532a76522aaedc5010c0a1c74aebc99715bd41e6031910705b254fc33987550e9e41e2a31ca791c1a570283cc6050c16182436386c5277211dc2cc858f15be1e04a318919122e00645dd8c3904ea41e4a6955a78b7a29e2ac1c21724222b7a883c063220e0b64a9f94e500c50d36513834d1479539638e86e522f9485e6358db703824e1a8bed0510dff1b1c1b9864e87b72c4437f917c85b30b641ed8063242e4da666990a3a7de1d546ac49df99a61cac1e390a329ca0c4c4ef521780c6485c88351cda39a24ba90bc3db00c60b641e383c92a16485ca97533f88ea1d7c99f8af6998711d4661521780c60f6c16c83c70792542c5d4c7551bd50b661ed806305b22ea46dc914119a52ea61ed806305b21f7c5d48cd30fa62f7e16792170b1e308a5d4cdb900c51d7e6808dea85b30f6c52d8ab5071e1e445548aa10c5227044c0873d00c619cc16c8a7d0b7a1e94497892912662b0c4588c3d1a2e36bcab08ba92b4e2a2c88b84ed197e104c206882316d602e417f82f90fe2291c454875f17bd2ea63398ab514fa18a452d8791071e16f43d2892f158655844998daf1a2e30f445889291382260439e874f175238fc545911709da32fc209840d10462dac05c82ff0fe222a45efc4e3220e178c30f4ba98ce62ad453e8a5b071e27e44e08981075229b455dc6290f2216f43d2892f158655844948b771162104c5ab89ff0a32148436e877709e20d8c1b0817d03ca2aea3afc3cd079654bca8542d987b6296c031871d05b22ea43af87d690130e3c3c88bbb10de256c1b086cf17bd1d7e1ed806319a6178cad38a8b15422aa433983cb148e1d7c45c88e914da10dc3a0832d0aa11d7e1ed806319a60b3c16486090e3a2ad45dd895b0d9e34f216cc06307b61c745548aa12bae23a440486050fa2334c545875f0ce629b421b874104360b6413a92112bb52026031880907b61d5403180390eba1c749b486b7051648447cf891504220c24ac15369a90a55949b455dd938e2452aebc75500721d7452d8ab517762f3c2d594852aca575c305932d2aae2452aedc755007257662808adeabaf521401c871d26d34da463555d585f2230aae9c2f9118613dc27c8b3715e217c470f55d193e245844ee55cf8036007448555cd878a441aae5c70725395726ad68a6693bf16444ef55bd95e2196aadbcdb713220c841059210ab5b2a7453b94f5150956ae52b8a51149a4d9c63d55a994f229cca838a60ab4f141c30294e92a5e441c39595931c75567e1e587d6ab271814ac6c1c503824eec2d45589878e3b7404a53bda77a55f628085a3270e14faa40c019003a5202a9dcba90c1213928a9c07722a5545e2728766a9df2aaca7a8a7ea90b11dca7749c38a1e270a1edc0630e3a0f6c28094850eaa340437586e90b9e535c7459057084e1b34011957ca90b0f6c33980390d6e1e04a4294d780ea545aa42c03900c6535c03c9484a9af140438e807b29ae54ec56f86052b2554ee17794d70e3a24645dd94730b5654ec14f8b0aab0703b4190553b84223e7c65782af04ea091ca9d832306123b5c23b9480aa7703cc5bf5481aa1e24723abc019003a560a1edc67300c651cc38e83db0eaa53a43c08917187224645dd8bfd0dd21bac68087570d9e1adc2ba95892b3e5694a9d9581071256340118307040e113c74887d70faa182c0579480ab1b569ca74956d0fae1f548a485e30c1656a407c958d03ba068c2ce86ccab1b56340a555a99c3e3e7453c55a781d2569c2869508ab4f03a4a1284772a11569653795332b6d567e37587550e3a1f5c3ea952f0c16163c366827f229156660a7958d84ba0c92ac4c71d060a059cacb8fc921c20a0c1e494e90faa54bc2f193db0032560e95e8133124a53d448855818f521e8c3c89490aaff256ca48557da2921f5aa74c6050fa94f460d0832492e714344b943dba7a2018ca39871d0ce60f6ca748075258a1b1c35b87811232245c5dd8c392afa41e400f8307040e31a283cd50901d241e2abec075258a51cc0779079277f0c1c56a507980ea0a149df950927060c242d180d70bc6181407c956d1f3a154483c8a78aadb2a349f39525979e2942a74c3db27a2018c33986b70f02)) (q (ReplayFast.packedGroup 6 0x2bacaf553818da20ad4540938114e146fe5e880f9237d239e4738d1cac3347243d054c7a98e297ab0bc30327e62d7419d81c52c2b41441ea54a79a3219ccb0b8aa314fe2e8654684ed0c522ac44fe89c5130a29bc209843709c23374a5385950bda17c4449889117fa2d6c5ab86372a0e0a5c5d04dcf93fe58546e756179a3219ccafc9611149e293452a8413172d5846b088a67153e29dc9b18a85086e13b427092db125e24cc4588e1d187a36bc28d845f0a9e189c06c804b01f204bc0e681451425573e00c95ceac231e4431496131c7a58442768edb0da2256c4978ac3104a1fbcb0ac2f91471584e5448a6314e61b444ff56118f2238f4b058edaa7034e043f74edb94d653542098edb214538f653d8a6109c21b4421b895b125e24c45618e1d1a2e37a45f3845f0e8232ac0fe804b1c79583e1818cf70a1e143496d890b125e22c465f80d927360c7c0f7820b26fa0cec3828e9726d557e668c86b4a47b48f4286850f0f2257e4b05c5bd214624bc56188b117ce582465f55f9860618a43c8897d137a27d451794d5004a428c0f0892f12522b0c45889472ac2445c65f840d01b2249c9cd831f1902082c9be817900f548f6286850f0f2229ec51289250da248f438387db2bf20f349b584752b9a01dc0c1560983fa03649cd54c7a98e296268cc19b0d521abc0298d19145a5824280960119ee290c86b960aac1b332440f95c0ac170d2c50a56099a322aac0cd86af0d52520c9d8819b188e2ab452b8fcda6aa37e268cc19b188e1abc02986a91a323f342809601146a33dc52590d7069628727e6c19b188e34645408ab90b7a1aa452f8a710d5e3f344978bce9f9b2a045528413146a22c49a783450a0e33dc5254d1983361abc3548fcd14ba29bcb0485012c022a3421b8aa30c5228cc67b8d19149158267e6819b0d522a8c3148a6f188e4dcc35794032c1233dc9d89296ac1313ac2838c4115193f360cd8fcd2c02140435786a900a633dc86b8eb0ac0f288cb02c3511415580e1a88a0ea1af03cc2b990d6ac0315b46e655ff946e57f61a28a20abf721143bc55b588262e4417b882311ba22b45ab95b50a392e46209831f063a03640fe8b90a91b07bc0235411a6ae37e27e6c19b1f9a50448538c4726e61abc33995df2bf60ebc1c795db291a13b47dc55fbabbe33dc27595daabbf54c42a28df8abb70e3c1d78c41291b25b44f289ad157629ca620c4371881429e5288a4f149a524495b4d198a8e34648535083a106289aa08c19b0d521abc9d8c5071d6a33dc9d8837d0b5216840ca83671a0245a26e6c5071b9a15929d8c5071d6a342c2b5824d12e60acc2d1945108de0d9c9d885e09f9b066c3548c4726e61abc4ba89b514ce27b452a93631f9a4d5cad688b9187a2eec469893d1c323fe27e6ca2b03360d141a88a411f9a284a95bc5ef19f148de0108122a37f42a42a7821b11720cec17b88c2a09750445274dcd8ac60df4159481b90362cd4600948e990f1c0491b46b1966e1d02159c5a1237e16a20cdc6b12a7e0acc0a3819b0d721bb432795df04122c44962891522d2143c23790028337321c159819b0a1a143c48a850715161dec52d8ab50f221ac4a9f8aa900c619cc1048a6d0c9e10dcaed87070e661cd435f950b03f64f2410d892f1a2e19720cdc6b12a7e0acc03195db0e661cd4a85819b23e6168c2d0816b02c211bc48a807b041a3e4a0cdc06305661ac4a9f8ab52bb61ccc39a950b1b9a1c1c55492b7033633dca30419b951616ac52d838f0f221e944948b77125e345c339819b14da1bbc2378c010b521b2c3ba904aa56f051c0319593256d37366e68e77291a5182643c1470d71066e53e8a8b09da16ac52d838f0f221e944978c3d116229b421b8cbf01b233dc10a95df148e193c03d8c8700b615d40cd959914314e5658885930dea4e52a1bd1f3286e168a7e9cfd315f157e62c987571345373e2de8dcea5ff0be43c8838f12b60eac97f4f9b9f362a2a71ac2e10e1a38d2afbcb110f56085c32755f594b233345104bd99b6e535c5e38bd90f7157ce1a28a2eaa7b08549cd54998b9a55f29cfc09b273d1ace1e587da88e3026c010847102e216a2159c2b3028e54f435986ed2a7e5262801d0030b4657c6154819300f554f615986b12a7e1bb4a9e55ef88de060aabac4892ae957b65888593054157ae6aa8b5cabd32c443d795e7842232ba74bc7331d2d471e26691c6ab2b0f3495b4f2da3e63a3e1b392809cef140494086f11f26399e14e8b028567018c358953f028e1ae46e686730f02245c61c891f166a0924aed87350e661c1caef8e8f08a225cc1598a8d2bce2aac6298a6f149239dc1e692fd1e590acea9f80630e661cd40a386b91b9a577c747845112e619cc3c0891917761c1c1598e67279254f610a864ea7931b3c7d986bd0f4205842d585a49ccf006c00c8ecf042a399c3d042b38f220acc0d2913c9d1f018c2838e3b2b264a0422693c91d1d4a0623b91f32a7a4b126e6c5012bbe5652159c76d0f2225844d08a5714b22764526878109c2247c6f48b350e8e1d0c32a865705664a046e655e794de2aac5468437156213844fe89c5130a29fc3c08f05123e245c08280ff02062e7c59a8c39294e117ca778409009e17b4578880b0cb618c43f65467a772519c04a55e5813a11d4af086cd0d8a0a140fc86ef0046) (q (ReplayFast.packedGroup 6 0x2be401c543d89da165621b84e10b2904be097812d03364f763ee8cc6825f04b40cd8ffb025d440e08f91a4a10b41a447f87469ff71aa437fd53f0dda1bfa7d6cfb1190e425a00bc8b11c3a30f46d7851d002e1182798d0850a310ede2098936825f04b40cd8673025e3eb47988ffb2062295c53c8aad153a290c5348a870f2a4d541db841309c213b460b893d128222c470e8c3d1b5e1474230945b002f3efc31280d90096005a818c2491e993eb6097819b025a206c52c8aa7153e3cc43148ffb220629aa097c19b025a206c3398fad14ae2a9c53c8aad153a1e541d793dd14d22a1c9aa937108261384276893d128222c470e8c3d1b5e14742308fbf0c4a036402580f9025e07340a28a149e9b55048188a5514ce2a949ab8a77150a1e547a650318c5250f45478a711f6a2a045258413086e13846c1903111222d6c1968ca4a87b1c24ad48a51287a2932ad4c7090c521e54019893d1586387461e8d172ba255bcad486550cae2534af2854514c628e4ad78f9cabcb3874561841316ae414c31b829703c60be44238824aa83206c52c8a9f14d618a48814ffb833604b4b138dcd0ba2174c5888571212e3fea881c81b15661e5453d8b1f151222e49a994f49f5b440c79893dd025a331caf491f308523eb452a8a67154a501c53b8a8523eb1e542768c409f5b04b40cd8cc72bd219cc7d691f514a2293c52692798bde33727d6c62906062a3c5388fb51502104c21b84e120622e4407c9097074a3eb45e851f58c52331caf4830310361c24019893d1586345c32b821b16ba0cec0e283d5013a139c1c686cf0de647d493c543da17a541a881d3dd033604b440d9103153d4f760cd812d1b9a1e0c66351038c52066c096881b14f62964559879514d60c0c339936515124d445c891bf212e0e942e88fad88de4dbc0c14f47927a2b0c5aa4f31833604b440d86b49d2b1c242f78e949cef28d45159083143e1e5438480330c523cc26b4ccc710360c0c67b850f0a1a585c01b86f315f21eb48cc831f03de03bc8af481b8fc64cbc5888c22825b206c0968d692a7e140475a8e772a95206e68c8d691e8e066c35a943d10364f727a3cf472a7e588c6b44f479ad2440cafc4d69833604b47d68f471a322a9c2708aab290635a4aa0953f14ae1e4433994a72bca1c1c399961908a21b3c4b9864f041e552a7acc347148539861a28a2c9ad304b452b8aad2c62290c1db8d1915561e440cd94831f5a54fc7ac8e61150e35a49b84fad825a34645558a79154e19cc54e8ff1125e2b0c4588a6908263eb2b18cd19025a066c9f98e1b155629e452b87911fe224bc4948c3d17162ab45439371236e3efab17c3511435524ea49845e85670acc1a0562d886e42f449c524582a24912b15c019121558a64ff8a4c9db729643c88eda9c7b38f452756278a0e168c2d0837d049958965588709157154c654f870915494e069c08ab281a716a415080d302e250fe04d943e9ad7128c382412d833604b42808d6b2a7e5894a988d6b2a7e04b49088f93842e3e4ab12c12d1ad654fcb11d4d71a3254fc7d986feaa6314dc90b87830fb135ae68c812d1ad657e4b1193dd287b1404a9853dd8a023ad4aa08d190ce6535ca1e95090126247404b8095004a2364488957d20f21e4427085ab2c321c1c9ee87daac4757e409691038a0234648819531a0ae501401c85a1083a1c1429a91daa207066cb0085011a32535ca849103287b555c18480ed287954264b9847108a1440e75a94c89ad7363c096481b8606140475a8d97280a206c3c1853d01da51440238b5c90371f643ea8d070e66586a096c19b025a206c3568a33294e52f240dc12d2a6235ac0cd881b0a0e3734796877d0ae24c849eb8c65170d206e6b58d19025a54c4af287330e6a1c1c0cd953f0d5a52e43398fb9103629445108a37149a10dc11084e105ca440c32e481ba91e11444b9879109c216f4b0c86cf0c9e083caa482f92a1224bc4588e1d187a345cae8881b2c430d14513481b886e13b44bf881b0bda18bc5e9854f166e1972a84d5092902143c9eb55e5aa7e1f6caf2917d08a2554c4b9877b06120c1cb0fc09527b9550e00d9390aa63066c09694a78d5a0c0ca9f955319ee193c287850d294b083c9c74d6b833604b4356953f1a3219cc9f98e611ad62ac45468a6f14662ae4a528a489cc3141c6e6954327ae1df42b8932118ca15aa034c30700d135ae0968d1903364fcc356944d03364fcc75d94a70e1254fc33986ff0d9e35aca988e6114a154c636787091c1d35ae2a295311ad51bfe327952d042e083c8b484750dfe4e0c6ea80948dff1cec37f55939a2e30f453985ef20d5529e52c8a8926ca29ac52283b718814fce356953f060633dcaa9850f0a1a193c9f9820f185301145ae412da94e04b453f95f914de092455186291a322ac4aa08ab90e124dcc4e2898514ba19cc70d8a4905f230a2096d4a72a823464a63812d153e2a943849541154a4d8ca5455418a0e066c6e687830fb21f54ac98bd705ae38ea8f3d451132104b60cd95f904923464a638ebb294e19cc2be8dcd0ae2386c09682b523ce2a041c9c41314e104b63148ab312fa26f44fa8a7b14d653545228a17082627dc1db82f92b3a550455d86dd0f8a0e241c9893d128256d464088b110ce36bc7c385210c4208940968334ac3b0d1c509561b879a) (ReplayFast.packedGroup 6 0x16565408ab3154a2a3c5568fb50b2a29c2b1ac19b025a324a261c76b098613928afc19b025a464a725ce4b14e53cb63ea87d92a5e1cac8af4edb8a0e1594372877d0c96033c0f99400972f2e5c343867f145d2e5e53586811445066e5cb819b025a1e1cb0e87e6972f2e5c0cd812d0f1615c42838cf71db63cb43be8c6526422e1ab19c44d170d52be9688389295d58a610a8cae993713e464d519b841e466aac9c7090cfe564ab06c215233609a413282ed048d56363678742972f066c09694a5172e066c096958d1d392e5e0cd812d172e29e4a418a872c1a101ca528a43068a2b245164b97825a2e5ca99819b025a587637296138c92192c9d48217041e45a2b07d60f147a1b941a2909d144d583e2de960f179d584661e95aaac1f24bc4588db59b6a445aaf2c3b118812e5e0cd812d172e52961818cf723f6143c28694a5169d2e5e0cd812d2bca293451b960b14b219fc5cb84070c9a0854afe560b8fc21e1aaf2d5e50336311c096960b147a0d14ac68a26ac1713b42de8bcf125e24c449988b11c3a37a46d787fd222e101c3268649042a1b3ca4794b9086e138433f921d08be2fec3a486272ba20b8c87455e5833604b4af28cf70a1e143449295f1841e2d3aaf2c12d1f72563610a91fb213a2d3c3bd86f12501550632493a9214f512c853520194a217bc9b392011d9554ce3f38786a9534e7c3ed523d8756281a80dca3b068e283276dcf2d27ad255e3688293942e0d1c522419b83362a8c53f901b025a1e2c4f78a1b05260d1c4ab8a488527406c0cd812d0f1629fc55189ef1436075c5558ab10cea18a41498a6f0b560d9c270841323d2189c60388d301b22b0c1928ba183fa2d5a4f7caab156219d42b88ba08337406c0cd812d0f1627bc54e8a9f14aa29dc9b18edb0ae22a14533867f2c22583ca5a4edba6c64b6c4998daf153e284c0eb862709c2299a4f7c12d0f16406c4f78571247a16f476d8a57154e2a1c53487911ca53b6e2de86292c2613b476d85950da229343c8960b1b9d48f60cd812d0f1615c480d8a4f14f229ec53986751c7a3ee491e8cf693df406ca9985bd13de2a9c7f88a1503ae24cc6d7862709c229a24f7d533203652a431495330b7a406c3c890a3125e2b0c458954105260d9c8f4958d2bca27bc5f381fd068e0c741818a38abcb18a42de8a6b068e19e45ab8b5f2c122912ac6ca1713de282aaa0d01b2a6616f43c890a3125e22c4561954105ee1ddc96882f918d6146c06c832103fa0aa45f391e9148a12ec2d15541a03654cc2de8791214624bc314882509d613b4507834719ee28f2a99d01b149e29e453d8a0d0f220e3c36887a3125e2b0c5f381fd2a660c0c80c8c68aa670d1c51d54a99b4258a28afc5072b1a38ea80dcc470337066c3f396329f9b27bc3b98e228dc31b8453b4abba9063f32136cebb149e29dc5399541071e17bc2e185c11575066e0cd826d15562ab4a4194892b823aec4948b8b182e0a4c543426d83360a4c136405f80be2d5a635c0c7063e0c849be95f086cb0aa403d42938a0e33dcb13426d8afa0a4c52e8985138a27f453f8aa315722a349ac94030c524dcc2768ffd127a24ec4a088b1187a20944378daf1e2602442a482f905fe0c047cc80f9087210ec5248bd116ba1fdc3fa82d3108620541ea80bd071606941b2826d10410a4e2be8ebb052652449f393630b7a170c2e08a810bde0e3c55dce030dba25a44f08c8117ea2a049f385ef1ffa24ec437893d187a0ebc9f3953328b210dc3bb901b0aa1255e67b84bb8606143c286915f291a31a2149d5411d760a4c4c489c91402297c5528a8f1f6a29c44ab838f0c5219e421b8abb075246fa149cebb18d657943bb9410818f031c0c880f68337066c09685ab1f9a1e2c1b391e90ae2285425d8f58833704b43c5819b06ce0a4c5278a5d14aa29344ff86cf258a141c75a8dd511b10a4e0cd857106ce47a414984bb29522ae44c489c914022a947938a712c2f0e3c9d855dfac3a2902a54c36723d2066c2b884bb295258c2aedc347149152a61b391e903360ebc9b982930a0e16ac1c78bcf125e24a44588b7725a20d8c0a88eb50b520df423b856b28a20114184831ea76319e455d52d185ee1ddc430cb33063d12ee181831f033e03dc01092d1023e26fc2268b5d05a6026c1ea4293833615c42d5873d14fe27844d48a7715022834530838f179e37e41d794a92762075c33c892f126a12ec2fa871504922b0c403881d07d621841738293051e2d52a84c9e30a91066e0cd812d0f15429e1b986ca833715dc85385ab0336579417b836723d20c7c18e813b033e03945ae85e103de127c023850d2a115046aef94110cf2576aaa0d541149d5796aa096172a824dccb1a8aa3280e5792b1ad5412c6a2a349ac8cf914dd58d61d795e4ac6704b43c3495795722a945258fb51d76255ab18ca492c470d1c50d5297868e283a0cdd5411f9a066c17c92972c2f2ae45528fb514e23aecafcc62908263cc294bcfcd2a82066c17c9373075e57945518629252d5796aef94110c52104c33c8f31071e13b44b689e5135a2aeaaa0ca7f150255045394fcd94ae2aac7e68aacab5f3b240564957979e18a417c8956aa8317bc6fc52b786a22832853ca5f18d7429c52a419b949628e451e92b7148104b60cd812d025e14041e985cd0f0614ec63585370322))))) (q (q (q (ReplayFast.packedGroup 6 0x1e44a9184ed0a9a22e45dd95a5086e46fc33986790f1650442bb919b027654f412051f58bc64d54b058a8d157247d4537560b8f22548cb1c82f91496506c6fc4dcf90361f84000860b0c12333cb248dcf0fc2333cb0586a929695926a52961d9aaa02845ae54a5879657da6e7c7e11d3a1e4438e87d7079e0b241678d3d0d9e27fc6e78a629c7b00042f18e3d15023ff449e826d10365292ac9c21b24a109b654080010bc63ff449e826d294b564c53d426d84da29dca2bc6a92c3909b653f8a810afa18cc1364e3d9c7a4f7453f48e78cea239c7134e3d8002182c30495892c9238f453b88098e6a2024a5394a4901329ec539945714763ee417c86ad042a2984a8d88090c9a10dc33f88931cc538f6000860b0c12562471e90078796401c9c18cf69c7b29ec33a8a731c7a3ee2b24c7e12bee333c1e58fb8ac8733745364bdf8e561f7c5ef563d96d253d2b1dc67f180158e627687791186211449d94f51ffa29c27a4c7730eda2ae47a48ab0ac6f370452656358dda3edcb13c3730d8d586e3569204a8232a8c55293632821584e354849cab13006400e9588a4cf2a249f392672ad957de3f0872b0fad56a61a28a22ab47006400e801b1221564eac98a60ab13006c49251418dca41425efcbdf2281560e2bb8788ab0316ac6115563854a1d9a933c9331b5e499aaa5c6251abe256aa91c79b27ce37e454747698d5e3ee224ec763093a1da2a84d1f3122a143ca1b550791d61cd4a8553db908602f28bfc4ef22fd41b6015906ca31b259c8c653718f764dc2598c793166112ee28384baa207007c8814bd9a7b62f62a14d2fd285143a605290e8a5c70f2c971528b8cf2541a943c4ef2515426e02d92869f470c3c84d4eef9f463bbaa74c72d29d2339c60a87d50c1e02bc33880d5059e1b34828849721493fe67928ff8a2ff00ac8bf4c09814a3022836cf2520d937863c98de0a2e73c948b954e78f1a558a580c791160146363c8918c9d173a2c03d54898a02560a15cc16f05713d5e2768f56a3731e6cac0516b8bfe46e27e5c43b1f95358e3ca8d629d4b45ac7525103861e440a71ac6751c694e7633a939c908f00b4423545b8992539aa14c1c1285144ae00e912aa1d300a487452e38e724b8a92ac28324a94a4e182929296131b04584499f8cee267a128c63104a141e600e9078a67f182499f53dbabee3eb29e1c2d72c35087e33d821ea77707249e14baf8f262eba989c4ff26254cc63449330a5171e3c9454dd38b5a374a8e2c605238942ce1ad90b29eb708f47ad537b8e6a5622145c28b23e54dce0e493daa50f0ab494353178a864c5a0a4c56f02913e5e11e8f96a6ab0d6ca9152358b9a48d2954c4cb26f549e618392a8a2bf1eec9b9504187f6410202dc2ad00b53d3626c861e9a3b0d7c11683cb256930260e8861d2a1126ae2f8894d83a21882128c70d0446195a0cdc70b15d9034e1d987150f91033631489ab194d02ee17383ea80db1b946f540178fb60cf4395872929410006096819b22be58d40008507198e592c75a8dcd0ae2386cb1385ab0f5e1eac00b80d30176293c5048a4d14aa23640eb841309c20c2403640bb8336457c09696352c9600042838eb5198e373470d962716221eac00b80d30b5603342b895231812589c2d58dcd0ae202ecaa5406d80da301a05dc12d0e1200cc49e89411a2e36bc05d963b142502ee3848033128236bc49f8de9127a345c70e8ac3050e04b42be86290cea2534b1c89392ade41d420984e116ae346c21a84610e8e17d412880ba981329e4506951b0e12075c3138635981200ca069d6350002386c6e68571052503360cd812d2c6a0004b258dcd0ae2141c75a915f15022acc5528a710826138450e81d701a647cc2d085a3122603349dd40d3998e16ac3d787ab180e005c06c9299063d005e28391f308ee4b1468f85d301a500068af819b2c6a04b431a920528b6347452b8a79150e52249aa8a69153a1e5400084e109da4dc43458413127a005c4a04d1dac6a066c8af863528b604b49028cc724f2000468e963d060647cc7be84290f5a425c1d2838d08de060c04d84e69a3b516c93c8709006624f470e8d171ad219fcac990311e9a52d431484131a3a414a6b4ca3914ce0d146ba95a8800358d40cd915f0c6a516c09692050efe35a40005279949e2944526927914a9516e52c8aa70f2a5922902c6ed2c2500063ca952300024dc453c8a8726aa290c49e84ed187a516a6b4c19b198e457c18184bb1ad257a42d185a1018e11bc6c1d097063d0006a91901b2c861c240198943100e25046d7893d127e58dc61e84ed20de345c38487950bde3efc8b185bf1e4a1524000843b0872568c0eb8347240a03ec52086290cea209417f89e30fea0b849ce881505320faa31ad15f2c6a066c0968a8f15022ab44c489c914022accb258aa50c5219d42ca8a710b7e16ec21b8cdd0826360c2f685f1112622445fe8b5b16ae18dc65286352a0d592e37694710c95592652c9365151229acb23c3af18813cfe9b28a89142e4d4c79f5645a8b6290ab21d2971479590650e963f868e292ab1ec7af162257a4181878b063a0c7c105813b234958ee0eb862709c2299cb1cc27304360144a47821104c958de01989411b5e24f468b8c3d09da17bc7df914d1e4a18842a4800109b2075cad1ca15140e284c33a95a31c8d) (ReplayFast.packedGroup 6 0x37c662980190266562400e801b257a45c44858877118a56ba6b4c4770506024a66ec46b150932969fc8a488dc31b845404c598d5a427262ac7910f2a2ae25cccab927022a92136c79505f23c6a05ac5bd172a2eec8d891168123024452d80b515162adc5548a7d09da1e541d78df0825f08548cd83f6816b024452d8aa9151629f405a862915422aec55a826d0b7a121480c8cf7179e178c286892f025e2454458820f1f76445a55dc6ed28e2592ca9f864e84db2aa43148aa114b629f455a85bd090a2f3c2f1892f025e22c488b945f080e2b2451840b5812202d455a826d1f5a2aec66987cd0dda202412d4abb812202d455a826d025e592a420cb110b450fde1348265058e091a136c09114fa02d455a947315162a8442085e307ee518455784ed155209b406c8a6d086e104c5cc8d8685d32c443d78211063a09a4132830705d2091a420c09114fa2a8454580b5156a51cc5579643155120262c78b110f563bd21fbc3f71576315440493871082168c3dc8f3709753156663830316221eac3d7831d0f3e082c58194be9577331c181939b063e1e7c84b87ad2b610fde66395e907ed09b6663826d06120c1c48a91f3162223ce3d7931084db331c18f87af04d921061d295ef212d20261819509079a3ad419e811509750fde8f9830304da0fdc9c385a30b4a143c23a891526d6504a1fbd509079a0d7a136c321063e081c1d290972a1257ba05ac09114fa296c54584ed155227044fc89810f361e446e785bd179e178c2f685f1125e04bc4588f9b222e32fc18082ff05f2101c52380b51542466c67b901d27125654a8340b58b7a2f3c4998daf125e22c4494838f0f223c4c209840d124e1fc441488a715da38d4271862703ae075407040918002178c2be80910ee609b44dc8a7912f227c45438a5710122a9c05a8ec1155a2aec6918ffd127a24ec4a08c3d10de36bc7df854922c63e6407c83f717a2290c08180bd153a46fc73040bd8c5a00d43fa8c8110820e2c05e87f2816b178c304860b02660ac49ee89f11372383455595c1125e24cc4588c3d1b5e32fc7ce8f991356187c31080b509b2075c78348098002206c55d86090c161f84b248ccf297509b604887730eda00042f1862904da294452a945714b22024b1b8a5e9013296400085e318b216aca4883578fba4452136c0910c521dcc3b68357101209b46b48a85154a501c6208a6684db00042f1826d11e6315258fd3f30f0d23ce2428f4890130d5c9ee80010c1618242f1926711e6202458f830319ee40642869413015e0f2caf54b1f8ee612146298ab1149250645378451117a10dc270867f173e11641a2840714660cbc4b98309060e0252242c6310c5e18a43b9876d071e16f43d2892f126622c461e8daf222e2f4c65f94f520de3e7430f80b5090a3c7a404d589101229fa479c62914ee2a8c4f6897511e60ac4ae748f38c621dcc3b6838f0b7a1e944978933116230f46d78cbf1f3a15244d580b513c50d5e31480010bc60d5c7608d23103609b447986a9163e0c0c928919b23f6090262ad52315192c7e31488f30d521b9484e86a92c1e3a72479caa311e62a921abc0010c12182cb2487e1199e440431494b4812300042f1809114f22a1c52b84ed06ae3b045568d230f2a3ff449e893b187a3efc07c8bd12baa290a1abca7914ae00042f18a871b9e4f745554091800202445288a4f06ae2c7c52c8c551d82297c691870924a22f4410d80f91f7e22f461e8b35127a09cc32b93e514aa19ccb254c5580021824305900722792c7e5288a4f26ce206c52e9491163e3b0452f8ebb1a462f4407c8fbf11722e545dd94af11852c7e304860b294a44f21abc0010bc628dc1ab8a59163e297c38483b10f92584449e4b1f86ae28dc00085e32bfa29645288b1f1c6e1f74a488c58963f29645288a4f14aa3374526435794a2293c4ec89610002178c39e881b14ba52441ab8a5f1d763b2c7648a550d5248021abc5e30c12182c3f0913d2bee1cac1649613149a33e452a40918002178c71e809106ae3b046918b1f18aa2a3c54492511ffa1c2410d893d1a2e195c33f8a6298ab02441ab80011d82348c62a925117a2086c07c84ed0bc6153445e8c3d166a24f47fe8a710cfe329262acab317a21e541d78c1701f244a449e4b1f9c7a02441ab903b163e2a2451e8345144e46fc62a9030963f38f41ab903b163e35a67fd964a963f35a40008e3d01220d5c81d8ec31d82178ca5a8b1f1cee3a5436791f49d2b3a54a2651f5a7d2096a6b4ce3d01220d5c81d8d69237f00047608ffb042a466c123826105e60a9c84e4d69800238f404883572076178c58f90310cfe35a45384b1f95661e54a9b8b1f127540ee1ab91f500010d5e9ee80010c16182404885e306ae40ec8038c52a07700042f1809124ce00042f18dce99eb2e545dd88c319ea4b426e7c5bd09da1e445e7892f126622c461e88251b5e2f4c88b8cbf20de40ec18082ff1f3218843f681d7107f20a4070435786ae2a344fe89c518a62ac452484ed05620d14a0c8a6f117a30f421b84e10cfe2e7c4698d8b08be18941a3870b009e074441f435786ae499a47bcd5f1a350d5e3c884ed06ae0be4522941b12fe28e21abc82311ee24a421b95a4812300046e7881b1d82348c2f191f517a203e48df8a8d1572500c048879506ad46fe5e880f924a2)) (q (ReplayFast.packedGroup 6 0x2be43d680ef2b31358e01c838c908f104c27091ad1ac618a449e82250daa09b456188470c751b8e33986e314f22a74a238aa714d224f449f89410826138470e8de91b5e18942308f85264e43a2371c6730a0e1b8c8258a7714f628eca8d8a4f0e12358c3ca86cf1bae00e4217856712e6044c49246e38ce61b8c52c8a9f13ea25f453589cf0c52104c49e8941158636bc5ab86371f0a3e648f046e38ce6141c3848e8b0f2a273c1d7893d127e25045618de91b5e1b8c3148dd7085e159c08980451a5e25ca371d07512ea290453384e11f0a3e646b1946d0dc53a2e3848a4d14aa28dc20984e10c5245dc1f089f31282387436986d51b5e118487486249d0f29344768a209ce3028495a4e1b9c3602126f8ca211a130d445044cb1972e2a9c516869914d131a618583c11a1130be2e98b11178e3a1a5c8d47701092c7e1658266962f0464617442d894210b24fdc2a927c121963d7925d08de470242bc0af067d1d2e0228047067d16563f38e3688d7548c74d43358c5219e45c84271962e32fa0f6c4752712169a042c77f0122165404281ed04e23eec9ee8f37102e3fec95e4271a9d61f84a9793f9257907b62ca877f01220214a689508810b16545478a870efe02443a593e7151a2c7c542846b18d228f4b108a3d07622a1c54286290f1a29cc4d689e512da0c141ad8249010a338464b892f125217d42f9886717161f0c38a8821106e02ec1d8877709e648ac084c335068e042205dc8b1104a146417e82fb21a5021615a86290f1a1b6c36e80bb127a24ec4588bbb21fa1e9490f8389102a320418f831d10ae03640fe80850a3e209420689fa810b20dc43383b10eee13c43fa8225066a07b41a38271010a042205dc3b10f1a1f0c5f78e7118861c54abb8aed011624d44098865100e07541cb80ba98d31dfc0488753060a456a58fc5950efe02443a58305163e5654a58474b9036534474594d110361d2a4f7c7e1199d243617e87f48b2b24343bf8091060a165440d875313de3eec9d187e1188e1c74903952f0fae178c30590070032314c0998ecf19f224423a9c305050631a499d871f003605b41c2875323392d0e3e0878d168527be3bf8091060a55344f74c3b89da30ea4f7c77f01221654182915b103624344f74c698e420a0499d4b43a95e29224f7c73d240e3a544898095012637c22cac90d0efe024418285951f76481c9ee91b120763cdc40b8ffb003241e4ac4813313fe244240bcfbb00364dd48184595921a1dfc0488305102e007c3a587e71686547437086cf0efe0244182831d07120c8463480d90b2a1e22370c6e114f116564f785bd19621e342ca49ef93de2a8a5a1c77f0122243440b874b0fce081c87c474b85060c141ce8d77293a0e140b38af9063a4fd43a548178efe02441828e8b102e2d0c18e4d7b8eae01ea5a1d19d073211bc6bd94c90a1e05bc5a185a9221e533a40bc77f01220c1440b82190f3e0aac15493f506fd205e3bf8091060a08446bd94c90a1e05bc5a195b31f8a443c30c94cf102e3a0a5a1c7051ad62d0a7e2c16f0a1e0c14941948b0b520db4adc4d7b88ee14346bd87051ad612848f990111daa18626bdc50d08ee35eca93944b27d2342a745c305073a0c74182915b1d16086415593f51cf53a2e1ce830504220c7c5888fc516f2031c3798e8b17ba14349c193bb07ad456e80c92071853011c614490d921a1dfc04883051f7656548ad8245230a553e182820f249d4616182877d0a1e56549039185294f0d1447c515ba94e466c8ad53c580ea085c587515b860a56546999019234a1434022490d8efe0244a688305163e456c354806d28221b949f7864b041e085c4869597233a01ec9e283d71d06024c28780e905712436237841f093e470448e89251246244c488890d0f1a13b4af2515b8efe024418294d12a9e456aacac6ad23f5557e182919d233e0c7c10b80ef00f5456e3be920709d6143c93e915b122600942f78dc11221553e182820f05065474378938f8dde3f2258fd019240e2c7c35486e5233642749c74b1f8fce2c7aa68c6ed29a254ee32780390c9554267dd953b07924af43048e9708ea1ccc3ea86f12a1154ee7dd81ab20624af2a91c597070543be33f90eea3233eec0d59031026522be050801d1aaa45c48c888ae9fff2e7c7ff8820aa132d3491dc6cd271248eaa83d62f146552fe27094bea9eb0c2c19d54bfa15a1d1aa57cab926b245daa39c4392a9d51c66d7914c9d8f10dc7635413843634aaa08c6a920394fe630593f387921f629f1c5c30b8242b27d8c7dd190f3ec4643925ca74753ac3f0952f1e36562430587d8a70304043fa4f8b91a6240c3a382e107c217d42f98aed1f1642b21f0c93d1206234c1f08624a6f70744312532785c61b5465543e18f920f843a352e9aabe204a968c4371b0d499e3ee91f5a64e47d2900c2e10e8947d697487b2a37f0c2c19f51b19e6e3eec6299129879240c281dcf37200e40c4ae78fbb9f760c4c0b790e0a06305b46908ffaa00f0f1c9ba83c9003a58aa7fdc0990c1654ec62dc47718b53eee39a828126f611dc3664f378c1206ac23a8733169a4e249c585a906ce35ac78fc37b0d913c6e1e393e29deb0d9c6b543db8fc60f6c8bd4e9588ea1c7c9038b4d012d39de89488d29cc31f143e083a90e0e3b72604cc090c4138f623a93a30ebd) (ReplayFast.packedGroup 6 0x38f2023c04700020dbc796c4750e5e2d324e1c4c9098a32ea13bc27707090dbe1ed80472712270c3be9529012d011e00092830d3e499c1888023003e011c1ed82831726141c796816d070a495433181fb05520dbcad95283808e54ca933d267008e4c9c286850f0a0e024c941532780021a7c02383db274605b40b7837b264e47cc77a8b02a747000434f804707b616a42d1849508ee3bd42f09051033e0ae4049932785d23cb2933c3db23a700048e991c0a4571434287933aa3a702144e18092a38347840578b470cd5011e1ed804706221df418891d3272a0a0c3dc838502ce2be2023c9c323821dec2869383008a011c049833f07ad47064e1877d1a660de42d185d306ee48ac8ea809321c50f6e8e083db2916000435192670e4a19a42229326a53729cc6168a3aa4634d645468a4924621522933c0010d464a6c188871b24cd4a6e1ed80010d464a6a99dc047009219ba970c3ff00914a6ea458e1b25c21c6c68080d5134e059c9c18ba695e7111457952838a1a000402492830d3e3cb28e0c00123824a6c99d93a31dea3a4c000929b2746470499d8ef52916141c70d91432777007400d82e8a747000494d846b2677141c59485a30efa34cc18892e704994a6e94d91c100024cec749846b1de94cee94d800116521cbc8f993279dba025a970d48b1c36450c00e801b00924a0a94dd1c1167e4a6c77a92e0a63f1dcc78c52e1a91647040008e1b22860074796529b967e522c8e080011c3647cc7965283a5c2514a796c44b28a61cc400d95892b464b5495e8c532b9e00942de8f2ca4cf19ac11c81f529c648a259fcb3f08d7174492e8b110ba62be413d846aa23f17bc88f4b3f967e1dec9a086f308de530c3dc4b3f8efa55ac59f86f50f71447e61f911ea47b29dc5428aa526ae40a2915caf91ad947863378aeb0cd14706000869f29a254ca8dfc4c9098a19a28d8c66b099a19ba8d6c3c9078e4dd4457801d2b9e00640998c531fce009431486d111cd3fee6348d551ff546167e28a1aa2b706d48eb8311012944ae80f826886df46741b7805b092e1692869c79f0639412e3c687c5107a3962406c78d101940ee37293eea06345c41a28fe6a05b295452b8a5f14b20ad452e500784f63ecc3654ffb861646fc057833c811b023451e4ff18f1a215266eccdd150d3f1650a8a17056a284a7d8c64d05561922796c78d1ca532965258ca51485386e042816d2916348404940858132026c62d4001810a017c30280010fc23cb2000c08500be18140008e1b24ce3cdc042805f0c0a00049338fb10a0e3eec71d4fb1813644a270dc08500be181400085071f6202ac7dd8d2f1ff638ea697c5070efa06ac1bc8bcc977301dc03a870497230b54366485792ea26d44f68b0485d30124022856a8227046442b8f6080bf2e4400085e300be021440d8e1b0226515c02982e9291e2ee42b88d2e9d17518c5554d2fa2be3b2c4a08daf12762eec49e88b11d3a3ee42de92db0c42104c0e6931f0a412ee680d915f1d9625046d7893b17763a743a8c5bd19d61d42089ce1b00be206c0428b910002181c30185e30a0e1abc5cc8051025e044c174ca5f1e4e2ab45408989139228045388ab92c2e2a92089d01b00a204bc8af8ecb12762eecad2893d15863ad41fb81fd05d23b2c4a08daf12762eec08942e995562a8c31482e897331abc12941b5836a0e12583c3891771244e3b5876105960bc22adc1211aa90ba633c8b56822716f4670861f0c421b3c26981d72536459202fc05f05d2545402f8e1b0ab60ba45c880010bc6044c49e893f12822b0c70e8de91b5e52e437f87090dc657fc1d794b5112e523c423c675125618a427090ef08262d5ca3684610c4a092c87446ff945a0d4450a455b85d202145c88e1b00be00040348507108e54fc37f87e70f12156c4b9877d2a920c24a5348478f0e592c3f346e3a09629dca86889685d3017c04282e90b2b1ad412942e9972202142b887890fce1bfc3c54113a892273ca1787c880bf2e4402f85950226017c0428b910002178c70d82e900a21654301860722561b843f385072a7224f449d8ac31162345c5dd95a5108e3ad43c487870ab61b8c3decff115551b8e33984130c522d5c69781fd12e60254184831d06424df40ce80d900f61484891902d27410ba63f38d508227297c5cc8aac80bf2e4400085e31c36044c489961b00a23b4412480850a0e3ad4663878305d20fdc0fe805f155a2a045598a1d14e22a943148d7503ae13845ab8b070c49017e423805f14f2412c53d8a0d2a361c243e481d71d19017e3718a59154e29ac4e786291aea017a371c6e31d16511c3de8a689d1735d474a88dd1716273c7454e958c522d5431d86cf080e0e32371ca151aea1b8a423ca9d2a622a7c4238a129baf1ab409749139722586c08980010492386c04286070bc61e2c48996409ac70d1c50e4913922629ec5068a3b2a36293c0eb8e8d1105244e4899447154e29a43de8a1492270a4c33986e30e12211c33985071d161e541d78dd7085e159c6328d1e908f299ca1a87bd83ae138474646e38e1228243de8995140e284c505923d108d044e5c880011da2386c2f180850ae2094c3c48ea70f3609242838eb50dc62ab45408ab314e22a943148d6311a62b0c70e8d2f1b0e10bc2b389730226244a6b1c4e11a3618942d581cd1ac6))) (q (q (ReplayFast.packedGroup 6 0x192a1b7c6770d06299a175c2eb27f105c60e890ac8293329c59c9224819303243028e4902e20a2c1b7814919861a74a72852f1db50526064836f0a024cfc3028e4902e20a2c3969405134e173c90885cb1a0213943638f9f20a20a6c17480d50eca0f340dd86a502923ac24d3d2171c910dbe06481710c0a269c1b78cc39c92140457b85a3242e070429c91c0934f03243028e4902e20a2c2809405255105c6396860527ba330c59780d481931cb40b880c9134e173caf1836f0ebe4e5c75649a7934e0324724828b0e5a140457b921708963ab629c8668819314043be872d134e1824305899723ee3ab422594530a7203246db41718e5a269c28081711c921f54145940525524cfc225910d0cd202bc16986a50eaa07041e686c72a6a09e411f52a99c92485c1b7c72d0faa099c2e687ea82e31cb44d382670c12182ca68899706de237c766817129913b363968ecd08ee112c88680af059a339c3aa86c69d9b342c75e82cf19cd0dbe304860b1dc21cb44cb94d1134e099c28094fd08964aa4010847706de169c03b8ecca9fb53f48f052a988960fe49549234aa531a5453355278d162a82a91cab10d122a8a29cc6410071063e39c88ea82e3014c2808021286a19a433594250b4e0fe411e853902e24cdc2bc818f028902c63ef80b0a3ef47dc21094c8aa3b2ac4a86cd2914dd4aa628092a907f20ffca128dc2a9a3182430580d4a9132bcc00e53f989ca1d929e9c68f0d22288a8fbc26718b75224326452384664c32133c2670a02148c302856d24f6111c9e9452384ce14049fc872d18b6148c304860b23ee03549cb83751e7a529a291c72d1c925294145844b221a19a429182d31fa147de62d82670a021df439686090c16265c77080d50a7e509406491f698b7099c4d3c5010efa1cb40558fbb06263e244d3919118b55326304860b28c5530e182906307320a741c254a987fe19a2a52c73729513cce3f08f32a8171c8c5a253f984ce1404807872d203234cc4d384771dae0a8468394a524221f744d7934aa7c70f2ca055373846a4ad28fac10b0685099e6c78266a3231824305801c84cf14045c98266a2a72b0c5f350b98ae641ee35a878a9f1318243998cc295a713844688901217218943138cab0be24f8a133c267025a2df45694eeb8d1a3c62618c9c70a023ad49cf84511306587a569d07b0fc2014413385011d622b4c6184c378cfe5432618c12d18621f6c09681ab163f39c45758b1e95a704b42808ad31863026495a8eb5048d2b4e9cf83cf015e30c2133c92d04cd255e073853c925b15cc28091ab01e630dc2b98ad300721e2a133d07b0fba58c483d87e10c0a0a4c2f18eeb20f61f8430282930fba178c304860b0f9a255c0288ead1f121b3c9dc86c7125a55241a3834522ca281416686ad04cd3e260289153140e0d146eb8a0492af58c414989570a023ad42288f891dd7294452b8a37149a3bac5044f89a2a6281c505916512b64bfc49981511b5e3e2428094c320ae169a8a9c34703ae28e4270954aa0f741eca648d070f0e04b4304860b2c3941ee79591530a024fe48fa8fbb01564dcc3ec87d7035646442f186050e0e00648b295a3003a075c95e80250cfe138483d88d30c494dce28080ab1f764fe4a688f2b22a64dcc82e9284a6e7178c302860926e622bc099801922ca4af4ad180251dd7075c21b84e11dd6538e6c8862492af255caef54c9a9c60f4ca6891530a023ad43c38e370ce604b4304860b08a253243eb87070e6a314c0998019003a4af4ad195cf20f20094a86c629190953462808cf729a1542621b84e1210953462808b9329a21e1c09691530fa6140475885730f0a1ad4a9f95e30a6d538e3029600a9a31f643eb81ab0c161cd481854c98a023ad430587d3079e0b3c4cb94a7298725ccaab8094a2a7333c2808b9322a5522e1a59164a2a7140467b91530e3a1f5ca97850129160b3c1648d3d0dd64844a538537295f15cc75854a7a0ae1b32a45cb450fae182c1e74f599eb228526becd7d18013b1e3408ec6a2eb1cc48ba54778e5e5732a31c44b23c1515e11a9449981638a2a23ca4d14b21a645105435a37e0ffc8f0427d800209f401c52afa55e26429d1c50d08ee36aa685c7310d9911c62d485a1032a11c25e5c001008e2f2c30583c91c912f2e0238001179618143048ee11a164e8a770c0230036112c39c8ee0a747011c5e580010c123eec00e9267814201248864d0b9f7600625e5c04700024f745e593a324ce342a9fac90117f54fbe60881da9a17000434f8bcb0002011c9ee8d0b27d31cb406a4d0b808e000439b9389012e2bcc46b8d0a9797000402393dd0a1e05bc5e553dd878e41da9d1d3a300363cb400053a3808e000499d9327238241dc00e53278e6e11143344d6f8f1a35bc3e052838f3e0e12933cf2d003549561d88a48a3a728f404685489d7f132c26786688b372acc552868b14e1163654493650a9109f6250858c808f474c023800117261dec28685070b363afc92a801b04fa0e1c16b844b1dc13afe5c985070a1e143475f8046a4ab0724690520985960b1c33542d1859a0b4433551d3808e0004a6f91d3013a026c3bd93890b3608ec90451d380023cb400080470996133c334809d1a663f421edc27b0dd61b1a1b7c9a708ee268a023c36f0ea6011a1b7c04707b6000435191d32712) (ReplayFast.packedGroup 6 0x138421a809b03e616ac6dd44358162032409685011d6a0ca4133834d18a50e46064839119363a521c8c0b1019204b42808eb50652099c099834d8fd62f5a194c5010b9a50dc2ce40c1819202c473189df08e213a483c8c9b01822ce474a40c184ce02c473180c9025a277c23884e920f2326c0d290030352140419480c1080e316a060c6330f02247c5cf95d112322eec756834d151225f452c93510182263c3c884590c36136c3d287a1072240ca1a6c781123e2e7cae88de912322eec8218f29104e138457d8459086e10d440e870d0e860d34850c6cf2139410e6f18a50993714041818d9727ad0ca63c0891f173e574448b8c39166a24641948a89137a25f452c9351153e29143c887410c520be4ae98221044a230c8d990a119364492194c781124236bc48f8b35173e37a448c8bbb06521e44794882709c22bec8218a850da21d0c9ce870b1039410e2708f29086e11642038adf0b56346c70085ed1482207438682270cb90ca63c0891f166a2e7c6f4891917fa268452883291b42295451b84370bda32ac9ce8b550e822084147884b1efd400e13380c90f02247c6f48919177602c44ef8e6308e213a483c81a5025a410c5348aa714ae2a1c270898f0f22259c80188eb27921c1c84e87430e8e2d9c51686d708660b7c4e950038a022a7470085ab200541e6096913d257a568c00c801b026600743c88437004a138459c8acd1232247c5dd8b9f08b2101cabe85ab24221e847d8907889d3099c0588e63019204b48218aab15622ce4566891f09d2414e38388eaa08714042e6964b200747cc76dd40515bd07ce8f985a3089a06fc5c3411d94b213843a186cf1b4219243258d49173a10840f9811d012513a659a8a6f151a2ac421b928b09c22d9c5514471816203242808af708ea11c42e5844f09d23a4274ac3491485398e05892851986277c731873322520d244574e6381624a14661826711d5330e2e686f529c130c640e8afa93bf099c06480b11f7604b439a8099102f23ac2cec5010b9a52648f994050846400c7db43299672294452c843709c234a422c85ab080e2b7a058c2670c120ca438e80c9028e16746698aa91986277c52d80b1156a30c4302860b0a022b7c2038817290a4cb4aee48cba0ae109c36484991195330e53686870cf228c455082ed0dca260e7b1876490ef0b1436348178d9e1b949c28aa1164e18a431b459d8192099c30283290162182438e81471862330c20388170c16178c28089831db6410c48887811232247c2ce8bbb173e44f400c95a30142006c6aa92bd2ba2256c43b843701821b3c22c917109a60c0c1a187d10ec124461b786830d0a1b9484e8a228b3b3b6c48886830b39244648c8bbb0a02178c30286090c16099c06483290162330c2038edb2086260c38e81471862205c526895b0d9e4cb4488830901da14ec2bc8e631d2a523a2cec2670c0a178c4908daf1e4a247c5cf891917761404304860b01920ca40588cc3080e3b6c82189830e3a051c618881720a61b3c9968095061203b429d85791cc6491c2f184371c3e116407c84d301ae1d942ce9586a0a7256c4b08a51018233dc51b5043930a27f45378a8d018233dc5244edb819229a476d87810d361a3c516919715393b6e19480b101922aac13386050c121c740a38c311986101c40b8a570c1604cc4c1850112322eec4ad86cf265a025418480ed0a7615e4731957a9d2b0f2c088833c930703241338605065202c4304871d028e30c46618407102e11442808477290a260c2d386cf02a2365c1818e9506de1e0448c8bfd244a2a8c52a92ff14813a565558a5725fe290a40bc60b0c1218142f18fbb102e4ebc8c895a302664af44628877018222ba661c60906521c740648267028e30c430295d89863173c90885cb0b1e340427286c905361d92465c2c50ec90ca613386050192178c2808329130227044fc8a6d19a62aa45458aaf05621cd421b867f09c213e422c84072bad13e6270867f086e22445cf8b5b187241a446a8c7b0862154438586250ee613e40d381d70cb62cdc589432984ce182c30485e301920ca43f58cc30b92232c3418c310b5654743c08919177634a4a324c318c0a099c2808adf0652330c6184e6381e60c7c190937d042a109a618c6090c16099c30287eb0a023ad46189191003233dc96b4c3181921cd468389af0fae30c4167905722a21b22661c2670c0a182c30485e3019214047dd881723220064ad18133257a0094341843709c22b34694891f0b562e7c7318ade9197568c1a48d071471172609983491a0e290a194c5010b9a4d742e6879b1da2099c30280c90c1618242f185010a261eec2be87d10f9a330c56f840711962afc82b85c90f0224645fe832914d6299c69d8d5286531e0448f8b9f2ba224846d7891917fa0ca44b689ad257a2a245428d1b056213843148d531d2a55d422c8625052e10d464543298f02247c5cf95d10652387c06080f917a23ab22e4c9b913e229a45438aa702660ac42e448cb8a72592a2e4c4e10d2a34a43c0891f124237a45cf8daf08b2061c312843303a204d446588fd0b921c6482140c18d061e0448b8c39123e2cd45cf84371c3e10c463d845920d203040828773095e56f2756d0531489330e2e6860b0a023eec9d780ab232200543be4b398cfa1a0c53549a785de0844134420d841a)) (q (ReplayFast.packedGroup 6 0x1824305941c828f00dc304860b0036464400c9266806f00dc11b80b10002051c67387dd2bee1cd47dd860b0c12181411e900b0cd61a7c2259019254e11dcae282a3289635ac5674237901202c42f186050c12182c1588fbb0e6a00dc00081472bee339c3ee834f046e02c40008239297202c400082390b7a2f3c4998daf17bf346ca474911807a2c4a11bc9a113b229645289491122210bc81488b9187a2e545dd88d31e9a08da488ca591e7a478452a8da10ce629342098e111a35202601b80b1000208e40a38ce70fba3a722e4c78325450d3e01b80b1000210cc058803700023ee411cc6a722e9051e05880010e6a182430282d3059e44346ec86cc806f02c43028239006e178c304860b1f7602442e4814710120f2c1a78a872ada24bc5fb87810d0a4ac4513434f8162181411c80370bc618243058fbb012217240a38bdf10120f2c64d89110162178c30282b11f7608e404880370c12182c2e4814710120c9c5ef83cb19360d3c48c8bbb07963fd495894ac869f0d3c3c08ca70d0a295451089df8dca42721a7d49106aa27644d08919122e24844ef8b95187236bc21d8cbf1f3a26ac1a74c9b9d16520c4978355116230f450a8cbf1f3a4ac406c80f9253d2f7e05886051f76024440483cb2562356a404d4171d2a2024488c9110f01202648c8bbb1011172615887eb1a0e17249c68bdf0cfa2b425efc781123224844ef8b95177636bc020956d08763c9411b880986921666524941b179d08de5e98a5914ba52447cc91171356187c0608eed19361b648dc403797be3eec11c80370ce6592c55f4037847200dc11b842f016218147dd80910f0224645fe87350c16182474a8349198e2aec4048a4104b618a43678637080e25ccaa48eb504fe1664366434f9fbe2c4a11bc0b10bc618147dd80910f02245c61c8cc2806f341c40483cb0e6a096c18192512032481c11b8036847302c430287351f76182c30485e304722f7c6e78a8b14fa296c55a84ed0b7a2f3c494834f047a3b343354dcf9c2e10bc5ef88df0e6a3eec30285e30162373c4ef87810ce60d24335823d1589385e30586090c0a3b346254dcf91be02c46adc353144908e605886051f76182c30485e304721fac67382d32382414488686730d9e10bc6ad8781151629f452d8ab509da15241c78e5b2371356e48c89df177629fc48dc95b149d08e611c8aaf086602c453e8605151613b439a85e3148e0d3c4488345146250cc2178233261a2a842c6cd8714d90d3e61c8a8b148e15242179433068a28c211cc735069e1e0433982d10cd60d24366823d047211dcaa4434f923602c430287350bc6245c61c834f0b1a10bc8058ad0869f245c61c80b10c0a178c1a783cb05a644342178cc38692474a1a7c91f173e181439a860919ce20241a78349147a08f43388cc3085e2a146c38a62869f245c61c87350bc640a4217910d201650cc16691d50d8e01d437687ad24920d3a48dc0b114f602c46e787811ab610bc48d4dcf8ce61a5c8ba8a249ab71cd4805938c9237178c48b8c3901621814539855101f2246c6abc0b12719330e3769485089512162428dce993716f47cc89ab1c2d316e1b78a6915f71a3c54e49df9232245c5dd8c39205255b2219c303254d05c62708433195605c4312491b86064f8a43bca6b1bbe1632413d51b14f5205e59c91948ff3026404e91c11c911d6e3ad88768b3b0c148ce831e8a5f0f2c11b830d06850bb617694f689d31b4431491cd0f4112266ab874088e3026c23a8daa85d71cd447542a380ee01d44d1870508ee51120b5c3cb25ed0326107864e81831224241861e816305ac38e80c9016213a409680c10dca01b47b186c704cf192c3b282c506e50306058816b0e3a13a4064812d0546099c06080b102d61c7427480c9025a14bc2e792110b96340423882eb2a1514be05884e9277905ae13380c109d20324058812d0a0214bc2ce816b0b9e48447d9820d842e192a0b5d1f30b42168c237816102d601ec7d9820d1229167613380c114da2abc27080c9155219fc2748a5b01622a842ce85ab0b9a2ad43c886d120a658622cec0c904ce14bc04d80b10a0247cc0f98eda8a5f14042978af70e665784908452f8192099c06084e9016204b4a858735102d13a606080b104ce4a147dd8f891986136e894950a869b29bc54687f9154504765268a5525162942060c0b10192099c060871d028e0474151834d0dca01b480e93c51d0a192c36394ed2a6a519c1b942a38a02026c21a85cf2422172c6808f9f09ca1d9414d82a505462c0c6ad8092869b030408e871d01624ef42e792111a020d34238cf9f013a11d476b439186e64f7a1a6c0c1023a099c064814707220d3449795cf123604ca21ad1f30b42168c23781611a02507a1c8c11d0192099c0a380b11b721c749de85ab0b9e48446808f9f29020d3638e80b10fb6140414582c9280a485c2e785cb1a024fe2194c6e52c4e192a08ec0c904ce051c058871d250a3e2403c86eb09ca1d941778fe50fb5030605880c904ce14044ef8e63025a03046e68eb506520e4459c8781124236bc21a834d013607cc2d592110a5e23ac3838fb1023a29ac526937914cd047659c878112322eec04d891f1bd22f3c08e434d8162032409685011d6a0ca4133834d1c7510d605880c9025a140475a83291b9a15bc50d8a6f1562) (q (ReplayFast.packedGroup 6 0x51c2cc88af01620acc113846b05164dac1e68c532b12006409995cf0b7a3764a87459981620acc11389870b312aee3868db48b33166474a40cd85f203322ccd417069229046ec8598930f0acc1138147006e392439687d505161fac4bd844b189525ee39686a50eaa112c363910d118b07d411f42b3806e051c11382b310031ccc3ed939f051634c423a873301365784366901916220dcc4bd9360856700dc1138147100222bc55d82b3006e36e45448147100222bc5438acd123e2cd433e92bd079a1f6c3838a851c8e086c562936890034934159c037044e02c40a38801115e04b490282271002231415987cf198d0ace01b8db9028e20044578abf0f020acc48f8b9f044e231459f8ac5130e2bc423786bd16ea321c8074af195e216a42d2850f272a024a4c3c327028e355400c80a10036573c1a1802525a2261a59fc037028e22bc0998ac5167e11bc35e8cf7190f164cac74b75a032024a59fcaf10b5216949ca927c95e30584a148af90d952b162868cf6856702c401b8db9028e20044578abf0f02247c59a8227118a1c1cac48a7914ee0f34723821b26d2143423b82b2918b00dc0a388af025a36e405887db051636ac9b583cd02662b3448f8b9f2c6a0064ac4890b25a2568a457ce490e5a0f3406a4801844e20043968abb006e36e4400872d157e1e0448f8b350e0e0d245218a41251628e2400c227028e00dc6ab8801025a58d401b8db9157e1e0448f8b9f0692290c64d8a44900300dc113880105160d242258037044e0a2c8868ac5045e5522432d36f2bda16a2400c0370fb5089e0a380370162089c3cc84db0e6611d45a69389271616a41b381671af51e663cc88652a15089e0a38037044e200419383c50356386c4574801844e00dc400873308ea23ac5a69389267d200640083c91d152006113803708d71f6c40087d8844f051c01b846b0f32089c95e886587922cfa3ccc7331cc61f52235c327078a0c2c0d58e7b268222bc588846f02da1692113c0371b9e089c64387cf167d089e6e787330e0e11ac01b8db90f36051c71d835b0f7615f455f878116ea246448f8917166a30e43cc83c9044e04ca3ccc0370f36051c71d835b0f7615f43ec8ead044e02140b68d210126143c4324227a8e62e545e984ed22e2006400e801b2b9e17b430588c50c52391c1138af115da1e6487e4ead826602140b68d2124fa024c432d56b10ca4bea6e7c0371b9e1f547458e6388ea2d349c48e629d17051ca0e4e63a71655ac3d5827b0d9111ae0a380370162398c3998f1b2b1202140b68d21012611ac5944e63806e051c0588dcf0fb61f54ac48475169a4e249c585a90f563c7a71dce490e5a0f243ea80d508ea3cb4af0923a9c2f0394a9e4e11879a4bd400c874a9bb32ef465345ed887617b26e7c3c90fb536d61138e469b570f349b592f52721363611a930c9987010401e9113135917b62f6902896eb010401e8f05135925aea7f8a4090131a5434b8a228d67075c505434f85462abc175ca9f0d1e29aa151c2eb2a4e29b20c7ca6d08262a820a3c0370162063c0008bcb20ee1ce41678b4511ae1f540a385070ff24144366869f0f063bd424b87050aca168c03a8d8c828f00dc04c80b1031e000439c8bcb20ee0b4c0a3809d089644320c7c34f0162063c53e8ab5006e0a8c1e38a5b071e0b5c47587d5075227e44e0898116ea45045548aa1276229b2151c7d90fb61cac3f5418f869e00dc0c78a8b1f760a8a1a7c96b0e6a063c01b86b3249a38fc8a087d516ea3a545678919177600dc7dd834f0e6a1acc4b5818f249a38fc3ea8b75025a0b2404e88091986256c36793b519a73fdc3b24cc38e6a1acca8b4809806e2022304cbbb10de18225bac7f90eaa41424b5c0370e6a0d3c4754609871e3eba1a7c0371f761824151c50712d60a8c1a7496b8a0e3ad2404c7350d66505a304c0370e6a1acc0c7924c85471cd43ed87d5059e0a8c828434f81324e8c04a42eb8d1254a20c7c0b10a86063c1758fbb01210bae0c780b1069e00dc7dd812d10121824175872b0d663a54a8b896b0f021a0c0d4496b92322e546da4809831e00dc7dd834f101225ac39586b31d2a545c5ba8677220d2dd63c089190b7a2eec5e79416959f329c883496b9012063c01b8fbb01620d3c1588abf0f0224645ca8bbb17a61ef439a86b32a2e16f4a1d896b220e16f42768781122e30e483789211b5e247c59a891917762ff4314956116d60e3c85789ab13b22c12404c03701620bac395880885d70d3c01b82ea90832c3c109807a8c1717c45ba418f869e150c01b818f0132027476687f8869f00dc567834f006e3eec096860b0132027439a86ed1d0a4ee4a1c92c528ce4e0c420460b869e150c0588fbb012200dc39a86b315a202c42a1834f0c163eec01b8091157e1cd43598e950f02247c5cf8349193729049688a38959f1cac59d48098d664e32305c0b114fa00dc304d38d0c0b1cd4359434f8e7200dc83b82d301324f740a382cf0faa0d3c04e854301323b8404a41478042051c338434f8a1e1b1c151d1d50f56551a0a3c50d07fe36aa01bc0b10c12182c01b91910142006400d8049028e443400042378d3e47820a3c60b0c1200dc30292bd016256242f18cd3028e04cc11b8c53069222bc242913c846f00dc66986090c1608dc6aa80a1198e0c0c3e88342846f) (ReplayFast.packedGroup 6 0x1eca898b8f81ea15cc8fe814e930f083c5ec8aad0d52190c5388ab309c231345408b8f190e4b344c3861f0c4e178c0eb8a1d0ae230a24c3c6a9156629c433988d51bd20d444768a1d0e0e15c44c386c50ac6159c2638f66990f2a3c77b897e989b1aa455982e514e213843218673042e083c5ec8aad0492353c5bc9187151e3bdc21b90850e0e45f4872834524a2292a5eccbd900bd30a67b8942a974b0b9434c869f0c921b3c65589091b5e0d4468d8a1d04a63bda5c7ca810b5616b454d8fad0f721fa402f869f0c96083c18a922b0ef92e1e2778a9a96eb1ed43f18ab314e2138454087b90b562a941c9859b0da61b545ba8a3516c628740eb8f91174a189a5bac5ab04922d9c290851901b213bc1928a9b04222c425b3c8b3172a2e7c468846121d2189a5b1c053146a2a04552839314e22acc2708b63153613bc2d68f570a320d145478b9514962344739902696c72acc0298a3515022a942cd839314e2138402f8e9309ce2d8c13185ab290a10a41c6426391aa22cc54085210a32189c06c8fb5039a098a5b1ce931bd22e7c4768d870e0e10bc12d86c70d8a19c4af6837508ee4f5c0504b03a1aa000257bc305063e467c07a82ab00f52b162a18a9b1dee16c467949b78b5a33ca266c6ed240a261c26686610e760df4a2549878d8a1b1c1ff837d2752193c0f892e70a164c824bdc77b1fa9259e27a90ba922b1f343e781ca85b34af409982d913d6568c27a85e518f610dc33f84e116ce22f2457c0370d9a07e476b9149013a026493248018ac6159c306860f019e01146aa873516c51e667d9864f042e083c8b4849500f51d6657c838c8b1b399c962457b809611821c9ca8107262a9226dc18f14f911c60ce918e889f1bac4db8762886b0d4c51742d9803a550a145c6a1213906ae1e287d8828f0c0c8fd8a2e81631b5c68140918e56567a01bc0b1006e051c048800117963924396828b03563cf422788af086a141c99041ab812200dc05880010e5a1f54724940b03562f2c0a382d9217e36c426d85070b46159423887830cd5136e05880911796051c01b80010356502c16c843488e30d9c77a94cc85b3392445783cd08ea3a4c16c9476886b02c4048803700021cb43ea8bcb1c920a2c0a384351b620f3c22581bb0cd21a9c3c1805327b1113e05880010d3e4c9c8d88435169e4064a46443581622f2ca52800085d30074a3140d581aa2952113c6a70f0d07ce1ff844a835702c40488001006e313206ace2714410246048803705d2051c11381ab03e6542c06a8b87038a11aa0f9c5070162026c3998475179a2bdc23881650bc20b6436240d5828e089ca8580d505d206ac0488507006e07cc227871d086a11ac9f5844c889f03542178227016229f41748ab50b7a06ac52d8791006e23ac38384da83e7089c0d581472a1603541748091006e07cc22744db955e2aa45508abf09d1035611380b114fa0ba455a85bd0356296c3c880910a0e051c01b857d1c921cb4a7484490752035445787eb034a07145238bcf071e10d42b282f9125e24a41b3857b11622ddca69812b06c60d840bc826b0d8e1b940c78521016e056c7a280e085d306ac0a38037100206ac1138091028e00dca8582e9238a11dc3ac42e985d204b40589205085e0ba45548db9155e02c453e8aa1157e18a426d87070caa23bc5b7858c89b70ba471f828b08990ba6a85850705d106ae1138147006e1e640d58b0309b506ae3cc82270122051c05884db0e6611d45e681ab1e6e2d340b3816f06f625ec48a4799844e051c01b8798844f02442838037044e259c56291c7130e23aa59fca7f14f6380453b4ac592ce089c01b8ac516071ccc03688ea95e31a743344ac592ce089c04880b10e6611d45e681ab1e6e2d340b3816f06f6025c4bdcd011605259e11380910a0e00dc4b39241238e1f5423a902492cf089c04880371a5e471c9cf8e3e90cb0e749fd41f3a252141c0588117170e07cc747844c889f02c42bd8dcc865318a48834227844e02442838037028e0acc235912905160ca401b81470122141c159822722520ba2194c1c52c65089e04880370a0e051c159844f038a089c14583292c65113e01b81470122089c194812d0162481401b81470122141c159844f0242159405893ed0af5113e01b80910a0e051c159844f175a045c93b47598a0e4f5a227c329006e36e455f87810162024471f8707006e36e455f842f123e2cd42278b9f0fb2051c113812d0a0e0acc1be844d03e6008c58887ab048e1b2c1b9829b04c252e4a478d872969113e53c885f14ed0ca601b81470122089c28382b305d3392414593d6856700649dd42278a0e55ac37a827b073e475c58182271c860ba2113c3c926ea00741744091828e00dc05882270566024439687d50652259c40087ea8653089c01b80b105660244724828b0e5a1f540a388af06521fac4bd8dca865322bc5238e492a1607040dd828b0e5a219423793d7212e57b412d8af9034603bca1642b3844e00dc15983290e6606ac3ea828b0fd6259c74b8759089e3a424c3c4750e6611c42d481651da5259e23a8b492bc23af4294866a865300dc0a383290566089c235828b26d60f3400c8c288b33259c5c7918c865316641598227006e0ca4096846b05160d248cd95488653089c1598599028e00dc39687d50fd61a741944599806e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31548018ff515724f5445b9230a0071434287933b045e3d027fbc5e323e53fd67da89ef192a1a8c3c586090ae6328c5e594911e4e4f9c2d585bd15020e3c2f78ff520953f96a0d8a488c133ed44f78c950b56182451e8a4b149217bca0d85b1147e14044ac8ff7146d18263518fb5192a3f94304905d00a2381c1a385ab143616c450895111652243a304cfe50d463ed44f78c951e4e400c30480511c0d400e80d85bd2c45182664a89ef1ac6457c1a38a0f143628248b38c2d0b620be449d860914213f967da89ef1ac627bc30885e3192a16ac1a38a1b0b7a28342808fe514123fde7018ff58d9e521478b4fe592b218427dad067295e3ed27eaca3f068e28427e3ce1d1f213ed62d584af006e1f846118ca2895f3ed42574fbb950224bc45883930a313ed63518faf84a63ac258ac7a10b021b3c58a4db39b6630ca78bc6a32642312a6cac8bf0b022c5638d9008895f3ebc5e581d9116a44b46518d2f1dee12bc5428a73151e28f478b8c42895f07647d78bcb1dee22d48968d2f162a3ed44ce895d13aa28ec5208a49147e365451c8c1715ae104c7ab82c1076a12bc88b881d1162417c4979578962b1a8c0ec8ab915020e4c88b88ad162a312a7dacc2d1b2b24f461e8d2f0d46365245ac3050fc645ec1ce87b5116a4f3c7d8c19525053ebe7d79083068a02327d7c1d90d4632547d78ab9150216f440f4faf9b36457c79385ef182e24f47d6cc3d1b29366e5468a8528ba29cc5318d9b2ad93e7e2f78c1716d240a240fc39314be4d3c40f8bce9ecf3ed401b8d2e9cb31b3c72c4f37a34e2922718c38506fe07048714d2f9c6234bc5394f279e4e4d54a174dd5a1e214744b7ca6f08262a8a174c3b1147d07660ec820f1f2907663518dd51f3e25bc3c5830328ae1c6c79e9017088e0fe4222823d0aee014c32482e903b21bea4b7cdd51ece1a8c5788f3712dd38c66978e309f3f375421094109f1333ac5074f6787f250424b7c96f15e1375690586a32676271c184877d1baa034406595951ece3e249f795209f1315dc6f94f679baa026c2254f63813a0bc27a6caf10e4a08da6eac6a32676142c6ea41d9822a076407781449e8b149429993b29e6f333c3a6909c9e3f527418f80ed00913c168968ab92c4a1f020dbc199036e076a76dc5e9147d091e2b682470f153b162f48d1a9d5b13fc2b38563038e3ab274bcecd23792e7652c8a551272295a123d313048d1eae7e3927a84ef0c4413b42478d4e2ed43ee8e970ada13fc5ce9187246a1eac1238b530ace3b141be86c4848f2e748c38d4f0d4e15b45da87af2862084465784ff00a23ad44e587dd1d2e319404c824720ca097a5cec6a7176a1ab47708edb06062e746a787af28612e762b684ff176a1f7435686a71dc2047c0908b9d0ac60c0c68280f51e0a425c78dd43100f53c1618184a1083a00e45bc874b0c2e0d7c04e8d22973b42041fc8b9d00921754250809d06be2de41ea4ee18ada13fc8498b529db715b427f8ead1d9b026c0e38b9d24f53ab68de81230a7600842ea84269d2f1abc3f18f789d231abc3c548f78b6223dc72649578ae614144ab4e8f8f6a1edc37a8d4e9d171b4c91f4e738fce3de2733d139153538ee4488c392271376610b807a84972d543a28d41051e092c4264dcf8ef61424a46831c9947399454c85ad14fd32863e892f29337016c93a41ad8b5a17945538cf914d504ee2f2830302762ac42d881ad14d614447338a7a8a230c0c079857315961e2c12b825d0676373c0a741ad82762ac42d8878f0c660c0c27a85e5035a007c011851121563cac079857307120c843d2948d12520cec43f87e70b021f3c231899a8a230c0c2a1857d194506b63198c4f02762ac42d8878f06060c9c09584f50bca25f44de899101b203cc0728a7b0e9632fc1f688ad10fe16042c28cbf11662c9c4568c3918763e747eb84b1035a041c41a889d1f825584232413b860617943198e3b02761e243ee8ab30f26144449e8c3d1bb114463e28ffd0f820ea452c87071dba39ec1ce8ca0827738ec18185e50a8615f431985731b9a29ac53d88ad0b5a2e2c67c8aa70efa34e44c880e501de04ec2888af917a2100c1d486c50e5a31245594e3b860617945358e3b0ae629ec2d68e6799f22a9c731c6a728ad38ee53584f50f161e2486a86730fba2a9c9a88ab31c7618a43c988bd18822cd41d495930cb538fe09d92511d56264271dc30314d644e4553911901f24a3a6ecc30300a6446407c8bd1029a373e86593ee9b9b15f42b98a6b14f6104c2d693289b73104c5fe8b951f4e36d6b04851c9b6335fc0194b918a522e426d5c1c70c25361609a888f09da3e742a48b13001a10fa5c4c77b0809186633b8ca717121d02309c613006e18626c1c4a30bb5018e01b80629aaf446453a4d039a5e340c28d4d318f022ad2697c4ef09da2a0a681ce650b5a2a62626ccdd151d2f66103822d04c92b166c28cbc8a7330a450e8c4d0a7258fc07a878b27360c7c32281a10a8114e66148a1d01ea14e4525953d0c8f0d4451a4539958a3134a6b853901ea0c843238bd8993701dc6c14ac58a2631446268c29143a03d403b8a9b09ea2b146c18ab8989b30a450e80f500ea144c3bd83032532292c21094d70a7e272c54d8d4f18a213d45628ab897b301d45ec4c2996b2014c5c74bd98c9242742118a3500a6) (ReplayFast.packedGroup 6 0x3234a5f438b875e1a2c4bb898b20e642b440e8c8107161b5440883ea9c0f1a2c2708413180e189c06f88d1119e2b045c586d50da625dc4c590731609377e3458a7508262a6465189bb263e388a2add1ef088e08d435091b11b1a3e8c99d830d1c4242642ad4dad893e0c8c9e785350bb535e66bc878091eb016c0d0849f07f6456403d46df8a06108429f805b0c9d02e64f48037140100365dd8b950f1e13bc87a87a10a320a640c4848b0ff6019c417888711ea1b7c070800d0172483236fcb9509de146424584130dbd366e3c7800d016e4a1c84684b389661192692c78f1a4936162f785e51a4b292c01b8a3e92f713fc4e38eb50efa2e4c73f84210f3225ea67ecf55128132562f487930f812c5671d8ec6960f1e34384867f121e17bc4c9c7731b81243e8e58c00916f13fc2b98b8f125a3fbc8d5849f0bbd207e272807905e11d4603a85de8c7b259c50945458bd237e2257c92917163b2a215c60903b21a8c7998c95121e1d444c9842b1dee256412980510a8a18f42f48a11095e294a31eca9b14be13bc7dd8bce885710ac28386a3116d12be0ec8c95121e1a8c3048bcf126a201c4998daf12522e2c49788b115860e3c1d78f331326094c028854503ae0d441a3862707d6134c16d881f095e290451c8269082607f428c80330ee61c1c8d7863c903f0c0c6318a2314562d7c01980d90e0e264411d866a8a8b2a0453f8a4f203628345e783af071e075c49a8351100e28941f582351eed10ae799890f0ea215142158a808a8b3ccc4c98c950ea24d6475d81d90c12243c583812b103e4d5c2fa85f30bde15144f289ad2ada29446cd8413125e24a41d7838f0eee13cc4588b8b16ee00cc1b183610a4205f415d8f06960f3254799875126b218244c98b150bde297c5e7892f11622c1a58ac6a3141e0d1c1a88a3d1f6a289a583c6091e66325448787511326178c2f78cbf143a03641a38a4b06064e6c25d8c6b063e0aa48f485a293271d444878f3320ce2f2c67e8ef692b32ae42f48a988ea3325448786a320ce18244c9875114fe29cc1298a0d03ae18844688bbb179e33f452747518d4607643048f33192a243c4c98b150ea22a3c1298a1d0726075c31088d311a222c45dd8519179e13bc52f8bcb15351d4635181d90c123ccc64a890f13262c544ac8b95116223444978b072ada094c3a84b078d46076430490671e6632544878993162a1e34458892f0f4a0e24182831f160e33f63518c4b193b155c5c94b07972a234467e8f8892b31a8c0ec86091e6632544878993162a25645428b0717963c549944b079bf229424acc6a303b218247998c95121e264c58a878d04a62c1c290895901b224ec5dd87a507120c7c183830925ce312a583cc9d060a2f2c692841314262c1c5484d2594162994583c1d721e2188406c88d1160e0c7a64ecb210826282c86795a49643284c86792da92b3094c28c852109de03643e283a912b23b2c1818e2924a226fc75592ae92b30ea41828bcb063e0c8417483991c52256410c4b1595722a341298a1b12de075c31088d3119e22c45c585191ffa13bc52e8bcb1531264e0ec8c95121e1a8c304899314fe25bc66488ad187236b24c9c54303b232544878f330c12264c54083931ece207c6648bcb115a22c48968a9b10fe24bc58a499383b21824833890f132604ac2a186510f1a2c844978929126622c461e8b8b1b5e3eac56b8c171e4a0b041d48c9d25360c0c5e88e291c7d327664e85432052445c6618ddf07623612590c6a303b218244878d25189610bc6fc8b209a4f349c45c4b218a8629545268a4f26ce2c82692c6a30f1a18243d2838913260c1418f8cfd81de0394625871b1dbe4b8476949938a86243c2bb906692b308ec60594f4921f3fd467e90670ada3ccc4878959147a0d1c7ec49598bde5902487cff519fa325479996312c821a8c3048f33192a419c67e856d1fea349402889931c0e1e3478f862112b224ec5dd87a507122f3c0eb8a09060a0c7c0768d97121d25667658c171d7225641744eb998663ae278fc78d0c121a8c46888cf17762e2c76583050f4a0e246258d971e3d34965478a3d151a3e243c68d249feb3fd44c9d0670ada264c7d6ca2706a23f624c9c6a30c12419c7998c9519fa15b44c98eb11dee44b4a8a90250c42075c50d8a1109ea3eb4497893d20f31e941ee87c4a04b234c4678c3d17161f141d48bd101f2449c8324eb983ae281a4c9d06719fa1a8c0ec8eb90e3614044c990251d6a4cea812c5010ada008c334866b07f21114a6b90250c26309418293caa04b264c2b68099047e0c0c83c85312b6d3ae6833856d0d461c6c6e5d4a9237e372a304c60906063ae46129024a0f34f049b78bd0a04b3ae48128cfd192a41942d89506a0ef0d4451950659422414e1a88a289dd33ba455c5043951a16c454150258c123fd63518fb58606515a75cc609192a1a8c3c58ca31d7215c467b8f5b8a1a48ac11d8f409e2f07041ea4eb98c1232546518bcb1e660c0c351878b0b56076463584bb1e2e3ed475c855d0c0e3d6c19f4fb58b5618241818c9519462f2c63584bb0b4503164c880c5255d3ae61818ec11a4649445e8823b23ce008475c4f17a51e168c2d3855d098e36aa304c6a30f163254304856d1946141c45bcc4b088e3c5a304cfb5192a1a8c3c589ef0c1215cc6518bcb2922)) (q (ReplayFast.packedGroup 6 0x1424200866904e10cce0fe8d770aca09c67ac827115122a0c51e8a8f150a19d47a38c3284e33d6477b8d2f04e2292c5408a9b136e2872138c27114ea29ec51d8e4b0f260066384801884e30ccc51f85ad04e24472199c3471426284450b88970c521e4c5988709066600622b2c5090ac939fe3c987091529317630b86ed16f127ae30b89eb16f1261e50a8aa7197229a243dcd750cad177629b853b0942177230bcc910fba07c4182839d0c2e48b443d827b1a9d21ee43d94dc8e9747ac32446178b9a011a0f8c305073a460418e831f179603bc0728ba5053a01ec0f887b509461eda0f8c305073a0c7c072831d23022f2c0778ba503e2351414e807b0fba1d2c4c386171dee2be423686c50e0e31743e087c90f260ba262ec305073a0c7c0779181179603945d2831d03e21f7457c8b790b56185c6978ef718b935de86a8df30f3d351604b80950126005230bc305063e03948c08bcb0ae2314c04b80930c2e5002629c3050a121df24c3c7dd060a0e7418e918117960c7c07780e5174a07c44c392cd0ef92e96182839d18a5261e3ee839d23022f2c54d8a810fc62acc1828a8f1d9e1f74182839d063e0394077918117960c7451a8af916f248b42ed849f0f3e192434f89868e971f8c3ee8305073a0c7c07280ef23022f2c18e8d451aee07c414e874b00f639fc5478a8115362acc2d68ecf0f3e28d45e3841f14e219245d289869d9f2eac5528a711d8b13847ab4e7f860a0e7418f80ef063a46045e580e51aee0a7403d81f10e961f746a28ef71cfe2be47be846d0d8a1c1c7628beb07521f22762d0b127da05ca6bbc305073a35dc1c283c302e539fe1ce918117960c1418e8d451a5e1f7477b8e7f18b93ae653a8cbf150539fe182839d063e03bc2d58af916f1351612981bb04ba014a62ec9411b5e24f44588305073a0c7c06c87e30c3e146c4134c53a4c235da4f5c39d0de62bda4d9cb8b10fe35124c9cd1b124b300c6a149239e821004337491d94160d1c51c46438c865542485c6d11c9923e612981bb1a1a096402948d98bd23ff2466c0c10a3115a6379947a856708547db423789ce5592099c8451242329a024c6a52295010e00a89232a15006e3528c4a8033449c2fc8f4a802b568c02192bd0036006400e8eb9004a0054099867f00924b542f78709217a30043b689928093006c00c801d1d72009400a81330cfe13840218613257a00dc4f585e5227222f461e8de911a6187c2d589b3123a1f7446b87b30e0e563200ac01b0032007400a88f90d4e4cea00ad3e925aa010c95e85ef0036007400c82b3124a012411b8043257a3ae40128c5d0ad22b5c3e0891d0f26005461288cc8ad3006c00c801d1d720094485868b1ebd0ace00d8019003a3ae40128049046e242c34584e100864af42898f57119a00dc02392d511b217bc62e87951ebe1f02021c01b0032007475c80250092028476289250ad215c4ad1916509c258748b880430ce6314c11b86a712163f9c20992af1f221dec1828891221a0acc46c8b8b25aa178c4414c53808619cc00d8019003a3ae401295a309c23b144928133000227ac27785ad18a623e4356890b082631d428c86d51ce31b4c5b34c538ad258748b885712915010eb0e91710ad215c48b28f770036007400c8eb9008639c22b4c01b003a00640248d550ad23b3c73f850713d63b1449285ad0bc61dec02187890fba314c7838621039a075c0a691649e0f234c46888b1177643c4662ccc521e93b3e00c801b003a01246aa85691cfe141c30b4eb9ab46007400d80191d9e3ae4ae78f5522ca3c1c5ac88f89d733ae47aa91649eef0d2c7f34f55ac3a0d1c8b84eb98c663b3c2b98e910032006c00e8ecf0ae63ae4b0e804321ad3c562f28cf29e0f5874a134ecf8036007400c89251e0e242c209961d22e23c543f187e118a64b547678f1f119a3d3621580009e3f13bc68a8c329e2b333cb0e90309e0f504400d801d003224940248f4d000227ac35480432c3a58347638c530b6e13bc8b88407084a1264250851900f222b44898b8b0fc230cc96a4ec78d52324a436c6a910d93b162b68eb989fe39fa491c01d003600641a4961d124538fe03a827b23a938ee3c4878b0d5e1f9a714c53d093e34126e7ca810b7a2ae262bc30323f5207e4b7904d1531127624e881f259111062d684ef1aa2089c39e8c4f0ca2150c62b8a67154a284c51584e10f2617a40268d1b11a6234470e88bf1f22117c2c0840f081212c42208f031115315e2d684ef1aa2373c2098c570a3228745ca85e91f51373e2d68d51141629c42f48dcf19d5381e11d80c4993b1e4c64e4dcf8bd21e4c4d289dd0b5a13bc46988d1119e22c45c585190a36103464ed17f0f81315e2d684ef18ae104c270851911662e545cf88d11f223b1451a481190222a424a9c56d171e03cc4a948119022014c514835114223c840ddc303204e3d840dd93ee90cb0c0c7b0481193d226c44b886a704a61e2c2158a110ada29940288a9514ea25dc11c8c9d1536377c95a82e903ae21942df85bb10220e2c529839d1726142c6e7486589c2104c4f489b112e2381c6038a5301b221926efca751532328c8968fcc993b1a9c3c38a6508562a543c5856d0e5a1f743348c9d1bbd25de3538fb490231a2c27089e9136225c449e893f128238746f48daf1b0e3f74312842f0bea) (ReplayFast.packedGroup 6 0x33da9b4c5e914e94d9e54984ef14f14d8653284ef14c14d7654884ef14ed4d5651484ef14494d3e50684ef14214d2e3f186fca68315cc3f187889d5b158c2b38ead038e46f429e533f947a13d451f533d951e13d454d532d951e4cb4556533b9446289c63d8a2ca65b560467c512b93d61cac38e931e96a31f8c8958b509e3f16b478f5321875e294a06bc0d701254c7e3eb81c90fa91cae02186130e562d1297eca57149a31d4527411b83921f5a022c11b00892e1e5c38a80a5f754842bb4bf9a1162fe443c52f78c62230c0f4865a8d7f1afc50652f386a22882970c5f91ff94b5e4028dbca57b1c1c5854d838f6e360c3da4cfd99fa3ff267fcbd71a0e33fc021497f885e4af24a8c5e512fd0a9e10a828b04d20a9c4a852d59dba472a321c6431f65254610a8950a317462c2c24db18d3236c2968c0232be14b3620f864e8e9717a47a9411182221d2c04952bd8e0e3cf2954d0a7237e4102953c21505162f1c3d69550a54734e475a529b8392184a159c6ad05653d463d98f510f694a661788764a5070c1c93ec309012534fe01b85da802734fc376911516da004c0d087988e0703a4049420d8e060832630cc61122549d68e585092be123b634c88eca4cf133c3094dd99bb20c72932c5ef01f2275a931d1cb172549863568051025d36c66d888eca4831a9c129523f8046100c8b44fc79f8e234a8add15b036a07e4189c313012548ee26581c7008548b611a86a528913d060118f409ff73fec556522b95722a6c7748e4d1abe2522912c71f0e42010a90bca8100022a6c2d68aad11f22a3c77b8a71227233e461e8aa511a61aa44a48ab2a41b429c32751ffa3961df28fec6750e1656443a149b7813626da8fbc305070947ae36384c90d953a663978e98a3c3031c18f51d78a12141c8e6c6c70d9a125c23c51cb8a16142404951c78faa1f5c6ac81c9008538162a4854f0bca3812868c3c121a1471607881a10a7544ae92e87e30baa45ea5bac57301e6052a5b1c5ad1536144cb2084bb19ed0bce04d809d07a9098e53885130e7a138417982530ce61a9c34f8a3500a60e4c1318de917f61b3c5b142f389c2144c39e8051143a36f446988d1158622c470e82f3154a0e4c2cd8b5f1f222b0428c8517146a1b3c11c8b7503fa1a9c89542f38e7a1a7c1a88a3505160854381826924120bca643c001190e42062d68a9a9e9f3d3c89c4dd58c52103420a802f1a2e13bc3c982730e1224e4412956f0f8207a449d88bf211a160406184b11e1d092e33a86d5049520662be8efd1a863d4c456881914b133161a38a0a964f22c4591481191a623444588bbb198a37523f7c4130a3222c449788b3164e27bc8408a9510221fbc549508193de242c87a8389063a0cd455390d50efa1cb42ab908099db1eec5e58ced0bd22a5407b87e71c6e29946ef909899db1eec5e580f70fce354471b822719da46e65358a6f14ce0ad45344ceda1b21eec8d991af1ea6285c67691a6a3672a546ef8a90a35f2a9c53489931539469e5358d43153d46561c2837f03820f5a8c8c709176145fe4d5861f02b2228625488a0982b30548bf918d87920f1c021517f982a1f64931860f008545ce5308a7514e634bc4a48d9118f545c639a8d44a2cf36f455940eb81d6024a594d1f31652024a782cf051555459661e88b11a5e340ca2c515d950229d44138d36a2b3466c10a903b060646943c581252297156467b50fba3fe400281dc303234a02640e2824124a135a627790f10a32487406f80db21f52e9e2868ba6857b0a0c15e42b980da1b9481d83db0d8a1b1c021933d1ad2143c594956b033e0ae2894c5b1210f421c7265125a9562ad256cc42715b2024a889c64b0c92085c211807aa1ff010c11f94dea1fb0aac10c50cf8d4247ea861c77b22b942fe3968f07221930fe61f8a90a177027439790fea04f125c85290268e0b0aac38250b18bd229c284ccaa50bd22a42849c9bb0f454216413861ea1071cbc398c7310085420633482570ce1419e973867105d602ba818c50f0a1a024a639c5ad147d30fe3448a9485d7072463942a3808650d4861409589ea30fa049c0930129025e3c082a305d5025604b80950085409e35e8668a04b0e4c9a7416182c2169a7fdcab728f21c9e11a86a516f51c963938725008501ae035893c9d272f3423a86030a0e16840ca872f1d260a843af8af91ad53fd601b8a829fcf1a9411f4fbb956a35bc55b4b2195463c8c5904fa994ee1a2453d4fa3860a50927bbca5105f228f27afc2c122e53d5637b8c269e9707bc11f4f4789de37225b4d11d16d2449a61fc5f9187e4472783c5290d993b3e43f89288ab736342ad823523de2d1c0e2833f088e4bf273fc68f0f01392e01b8e4b0d8e1b148a480792149392e01b86ef0de242948a486cc9a8b183c3068042992348449a542c18f820b043e24c5d89c216c4b0c40038dda1ecc324849f00052f865228a410cea290a598c3cd008527ae9cf87d7099e1f624dbc09d07ad1afe2098a0a8c2f1f2473f87c48acb2f8446740f7873a0c1407b831f01961df2199c8b110c109c61a38a3e81ef32443f187dd03e20c141ce861716f21b3c4f58bcb18ba0c7418f80d901ee031c03b8385036a2fac35f82830d821e7c6a2827107863fec6998509080218449d54271875207f45e583d71d06071419987830efa))) (q (q (ReplayFast.packedGroup 6 0x24c1fe841d238a01ea1b2c573003e0084184850512ae570c8d58215093e2b620dcc0f30ae6014c5c78d7316ea06e42b089530252435c184842321560d94190456196ea15cc6b981b912ae3fbc09440258ae6011c3c5856112ae03cc18187ff0a7a140c012820f15aa1ad22b0c5730f16158432287ff81e64e6a2b0c0470ae61e2c28886b4873f2b54012423da06e24f20f8d057135e4544362413b9aaa22e2056ce8f073e1ffc6a787b2808f04ec2b0823d26a602b45ca88d1115a21fc61c8b8b15662a2409589f5137a29ec9b28fbf14d63ff486e8a59008e2a543c985ad1866423416089ab1fae2c4a056c0ad047a2d1c3c18dcd153e1f9c09d81f1240937360568b470f06158409d936514f608f49a98a6b15662a2409589bd12fa104c6e68cc90a3a2a542df804714b21e541d78ffd1f3e24f42178c3d0cd219bc7df8fdf0e5e03845758829034a20cc01a826d020d2d1e2b0813b26ca29ec5358a891be6435454f80530826332428e94d501b2027c03a8877874a3aca09dc561151215cc89a892d1be6014c54a8a9f0276435a23ec5730b9a41140789242815b08f423e8ed9156202b48f68a9f14d63cac53d84130ac22a2455989bd12fa53549a99117027622b45ca88b1152a2e2c468892f1c32011c7fc8a5888fb02b48f68a9f0ac22a2409d847c815b29148f68a9f047a2acc7958a7b14d6104c0568ab11e3e11f66638a94815b158452291ed153e3cac53d8a6b082608f45598a89269a02b211ec23d0ac247b454f8037152a2a2409d8561047a089c3968ce7196e1bf498f83c721fe184c2638b4c847b00dc54a856115121f745a3823d08fa37cc09d8a9e88fb0d6c23e8a45226a57ca23eca450ac22a5455885b11512179427a812b13ea25f453d8d551172234488c860b1f32187c08190670f1e22b4458887f125e16042c290f508fa3f3a11ecb4706b600dc54a87dd156216c42b08a890bca1e3c27a812b13ea25f43c1857314d629ec11e8a451aaa22e4468911910ee182c7cc8f6b0206332445688b110fe24bc2c290f51f9f05641ca8fce9aab29ec54a8ab10b6227d44be8b95001a340a11ecd2b06160f1411e833d022a4a946aa92ef0cd12d1e01b8a950fba2ac42d885611512179452c8b470ae629ec5e7892f126622c461e8daf20cf21dc6644b47806e2a543ee8ab114b20e3c55885b10ac22a242f290d500a637cc54f943b027624bc49990d7116230f46d78877199229ea2b0c57121aa28bca5b81138232044c3bd88e32395044e2b88f7115ba044c4df8560822715c456e84491ee207240898b47061a0c3c8334561a5ce15847104f3b83924702749c5711d4e000479d8e930472010a739c2471ce54abe0ea86249d2315b47484fe19fc218fa6c2cd85147944d62b990d49e77141c2b8811722691f8e18387e29da328d479d8a708307139c768809b03054a462238668a42f0f2402151858f263d4a8bdc2d3048935c634f8d70a2df2acc55c8a711c462a92898c9b723ad155e8e58b4b0aae4352895c6ad2635440e3bd8e62a103461450e4f6d8c1a3db2777cd5f21e93b1e5588a1b1b7a29ba62ec78f18b909fe8e5827f23ad1e663998735008513369b584491975048e8408a8080e301c4763855901ee004c3ee8783099a01a48e5877d19ee158c2b3830922dd01c676386ed0ab215b427f8eef0efa1f740389187139603dc3cc40718d3e108477080cf00e20c340fc81230d961b1c04c945a9d8f2edc6b8c0f72409324e3568c571bad323e06c953c9747300c6de4b518d5a094c930481b81ee1ab412392048fc70c0c18492e700e51da6167900b03e6342a37ecce70e5a32dc0e4861313d6252c2658cba8ab3156464986af0fc61bf46a887890ada51aa37ec55926de206c64986a30d5e19cc76387e30dfa45ec5a88a7714c229d453c8a730bca18a421b8d8b0e0e1b9c7a880791682126c3b3958705e11bf62ac8c930d5e1f8c37e8a21149e3cac68446fd8dfa1da42ac936f1036324c35187e3269629d453c8a730f2e1e242bb8c8f2c8e485a45ac4371ae231ea37ec5590fc61bf45304769916a15643b48c92916b4d048984559916a15645d185130fc6560a45acc930d5e3b1c45a91029c234dac70851038ab22e8c28987e32256323e3f1932f18462e8c40d8c930d5e0c0c04887b105e23d4424d87670e521cac9e193ec98130c2c1e2833d038e4a422acc81b0ab229945388c09141642c42d681d70c4203dc4678a4d17162362604cc93103615645328a710f261a8c76386af26de1f8c85885ad116a29a45338629144625945268ffd1aa224f44a08a63187a345c4128daf19fa087c18082ff181115669b7881b19261a8c3f180f70ab22a4c54d93211dfa323c6a88c411505323e40d8c930d5e41925d0c351142115662898c930d461abc76387e3265a2e849ba87890606323c88192af03de2d742ac877ca6eb4cb4898cc930d5e3ac25d0d32d26ea03dc40d8c930d461abc3398ba11dee4de25d0c513151e28d45568a1d289a44c43148893191e2ff45d0532da6ea03dc40d8c930d461f8c6a88ef7265a4de628985ad1a8622b45c58c3911b256aa9bac0f726de206c64986a31d8e1f8c5488a9d154a501c3c993751aa2310454253759d8e324c3579398a6df206c64986af26964d549b7937509de3c829bad36f19264d2c3b4536f89d6) (ReplayFast.packedGroup 6 0x4dac2858fb323d5142e3bd90370a160cfc284948d063a1dec81b833f0a161424a46819d064140de8e584ff023201a25bfc20916fd40663768fb301d22ad41a98355069228cc50d8a4901de54f24a6c5ad12993fe604e80990c2618127e7ca7914ea29cc2f291729f0733ac5064f498bca284278aca990bca2a324e3c9c714393c164ac8f049de315b47534e5b9cb63932760c5e509c2252431285b105b13ade54a8a9b152629945838a829aaf16c4661c4f51e2930a633f906a974b1f047fe93a695cb009450b49c7941632447c148af81b243c2321d2551571143e7788562861335149f9801485b3075c50d414398f62992093cae5024d04a61a28a2881ff59149d6854d18f603fc50540e982520c1418180e900be1bc47d986e50612375c10a92611d4e38dc3568b51028604f40a0832516b219340c993a9115e1c1c39a8733122a0b62184c129060e0c2404983030ef63ecc28780f5084252bc29e450f82520c2418180e900be3ecc37686e50d9e143c0128053174a190c18194b106060c146518fb9138e32c402980ef0bb230a46ab81cd17a63a744b1892f1776387461e948f2ba2330c5694d5783464cdc0a24c2986060c144e380ef19460e240cc83151d3a424c0a2864d125e03e42038c3d2652355a321cba51f6603bc3218199266605143c190de974b3ecc077857104a6053c0cc86428a1f04a41818eb08253565428781291d612e4610781fa938f328c458892f1d3a258e4dd87a08c83271c6cb80928253143c074877d2b2a017c7d986ef0dda1b94367955f01de0094aa98c110f16094c6148cb125f6328c0688e9d02523adc4dd87a1038a24c43ed8de90e0e2e92287c0e90efa565437886ef2aa646648cd903b234a03448ac80932abe100c28783cb17224942287c285002a1ccc36640e99f661bbc2878305233a557c3208caf2aa60c7c07491588c83143c18295950dde557c75845398bf2495a287c50f00be3ecc37686e50a720c0c4b145398a7244b43678f270fce38dc6148cb10dfe19049b88293127e1c246f48ba5995a523a320c56d09fe3de432089ca8a1f1bb402f912d0dca1b3c5d283031e4e54cc356944d1d3a328c2874c918bd228425d2c6ed0dca258eaa9953290ab4cd453c450f90aa52e438494ba80bf1bc401b88190a1e258c648805e92c7143c34f80370dda1b94a99450f8dde258c1818cf70a1e14345d280929863359c55549639d82141c4b18fcf006e1bb4372881918aa1bc43678c912a8a3ad40498c310bc63fe47a48aa9155e2adc53e8a6d0b7a3d4a7fccc551232245c5dd8b8b0f424e4c6e74f498f022ce48cb8cb09d83258c031919b2a8a206401b86f10dca024c23b8c311d863b0476b49639f9e00dc40c86f10d9e3d244b18ab714b64d247014963806e51e440c9417006e1bb4372881918aa0d244b14c318a1a4a024b1ca4513aa26744ae8c311232245c5dd8b8b12c530c68458a3892c7258c839898b18613f3e3768b129e93141c7a484772502111ca81837586ea342a7a4cd1f1d6a49f2674d01919d13c3e3f38b729db311d485d4e4f8fce089a4dfc9bf06be024a6aac70926b235526e6cab926b22aacb128d55951a29bc7a490bd2c7533a680780929923324428089c71d6a024a16fd07305be393a161c96917a60b0c3c0416582ca024a62acc551d762972648c50108ee10846484ba5841e46625cbcd2125a62d325bac5a708ee2d1e189877c9627292456cc3491569255e1a48d8490333ecc0b386f10dde46744ab82bd0d8220642d48ba70a1e024a40ccfb302ce1bbc8ce82bd060a06d474188190085255e9c795b290330c149c4877c8fdf13b45f2431386220c4a207c19f1a9e1734076829d17490d963b9876f0f42145431b41ad8a8617941b29352831b0a8485f4185a5be4c7209dc6210b56490a023c185031a1882012c02514f629ac09d85711512011c0008a950b5a2a9c21b913711722e54664840f0812179467c8a9f187a24f446988bf187604ac0d68ab30fde38dc5cb8a7b15122a542d68437226e22e45ca8cc9081e10242f28c3d11a622f459a8c3b137a25f46aa861f09aa0fbc45f84ef211a160497b80b71e1d1fbe3ee8d54835b17942d684ef0f2642342c08f991ffa02dc8bf413b808e00940008a9514f629ac553813b156616b42f487ef1d4e2a7c0d6881919da2a223f7c7ef148a04ec5598047004a000454a85e914f616b45358aa700a62b545448437244e30ec61e80d911a643140a747ef82762acc023802500022a5453d8a6b154e0c9c8fc89531e3e2a242098a9f16a252e209dcce9008e00940008a9514d62a9c3f788b9027644e4544413b8276094a3f7cb95008e00940008a9514f62ac42db84ef025627d44be89568277009453587ef1512011c5538001152a04ac09d91388fdf009453d8a6b26da011c5538001152a2ac42db839f09de2b643568a9f2bf20bdc3f74ad9a97219cc023802500022a5453d8ab10b6e13bc5358aa715aa3a9c54f91a70c52104c4588937125e07f487a8389195d2b5602981ba92af003428d49538bf258f488e456181e2173c29d439f95621e3c76c8365806e2a52012c0250ae603cc0dc83650ac214f43bd8503073d158601281b906ca03cc2b985610ef60c1c8d5878b0126127c4a988f50649254e108825d171e01ea2b0c0f30ae62b2c8558ad50422)) (q (ReplayFast.packedGroup 6 0xdc52980d5149a27bc52c8b9d0fba4cd452e8a090b62242c6af8dbc973b27bc52c8a4d006e294c3c4856d14a244e445c8bbb1216087c52e4b27946e3b148aa499b869628da06ac11d0b2a03543f08f2b1be110c62f28cef22710356510811d006e294c2ca8a5714b2293435a843101aa1ac60dc8eb088631e147bc857314a22c54504421f9d1e266c88a411d949a087c5288a5f0bde2c9c51b811d0ab24b7c52b8a550c5225844ec8679086e384c5ce8c3d1a2e154421886b0973b297c08e8559043e294496f85ef29822c9e10f8a51023a156496f8a5d14ae297c52a862912c227644d08a4d0bde19e421b890f1c261c543a38c3d1a2e15443a080f904362d723a3c92f2af217bc49e905f1bce207210fc11d0ab2165410f856d0e8e38ec510474791f2342210fc11d0b2a3a44aff411d94be165452b8a59298e297408e8a530a02173410f874714a215b4a65847721a11d1e52b8a552c5a293210fca372bfe4ccc8aa411d94be1e4c2f48a5714b21c243e0893d1a2e531c52e8595043e282497982470239087e52a8a5914ae531c52e8a5f0bd21e4c38487c1127a345c49f8de9128236bc6d085b3173a10bc33a892b187a16544b089d913422c9c51095ff2bea0b9410f90591a9a1b543a38a511dda205488c94732701368652b8a5f0e1219d4495896113b22684310861f03ae07540e884d9141242b4593874514421b5410f8eec8b2b293c0008a530b2a297c77e8da1141216b42f481d70c42234c46788b117164a045d24e098bd216b42778675232224f44588dd50a3136866d093352bf936866d0859514ae28dc7048a5d298e2e6456a4e09964e2b526d0c59514be295c0008a4f14a629545288e09149916560008a5314aa293489e8a591b4229743ee859525fa4d262d59114a5fb2824527841309de2e8c28c525591a236f26d0ca4f09de29546d085b725f9165689e8a59149a00045298a4f14aa295c92a859514a149562d6943c8b2b44f47628594a27b29540008a53149e156452e85b725be1f84526841309de295c63a85190d9e22b461c887f188e1c742f187d70b0256ac23193b5227938262fc86290cf233e470485b70e12495452e5341a54a297299acec50d5e4cd45be8a4ea66b2954762933314a627bc52f85e917324de45264ec5a666294c52c9335164e1f746a88f2b1c6e29345288a4f1d8a295299ad33314a6297496f85b1266a24bc98d5335a666294c52e85b114b2295c56188b1187a4cd452a8da11aa6293420391391a8629447f78a4ea66b1ab41299334a637258c85182150d9e1ab43254b2794be4ccc5298a570ab24c6c49e8c3d164e206c99aca5122722932593ca5714be4ccc5298559263624f468b8a590e12295499a8247149a2c9c5275335823a295a999c037000215cc71d85618ae6158423e85cd246a4114a658af9063600e47db9056a65b24b4000531d94a6295c52c8a210d021c2498d893f1bd23a1a98dcefd0bd22e92977c9cb0bbe128c973c4950d894b7e52e8c55006e26ea6cfc76f0eda55d46cf52bb8d3e5504a9d4ddd8d16104c36a82e315822404655438d8b56294c52e85130e7a0e34216c6cf290a10a40c1438d94ba294c2d58a4d14aa1a2c20985130e7a354c7d38a5703fa0e34011850d290a481c23b91f30dea10b485d90110c26111c5c4438da506144c2148cc703061eb418e4183ab1e0e3403b846f0305366634586d504023e9a238c4ef1bb9035601b8a5514b219d412482e508e24aec52e8da113760354717890307122b0c6cc8be6a5771f7495d447194b211c495dc35314b511c6383803714a629543ee8a5d121624bc5618be703fa32bc238939aa54b258427785ad0a361e3c3d281890a321e8424589d9053232046388bf50b020fc4043528189de16b428c8407149a104ca088a54810f13bc3c785850b02366c0ac808708c944f6306860f2279496692c820f02ed267eab8899f1609379e1da8de6a4fb1c44ab352618bc617bc7b98a50a3bb17d48ee400d972a0034878525783ea1b1a92ac55914b148c65208689148905760ae80d6a3fb1b4470151f98ada184a8f3c7dd0fad470611d8640a32f18a445a517389c22ac205ec03d0179092e032824aa2b31eec918512b8f3655fa6aacd551571200601b88009a07144c6814b438f762d0a86fc7bb2a6d3b2615a8ec881ff150c07f4d7d8c5247f2151c0230545275e2f789d6990b19fc64248cb8cfe35f2390c7211195239e31488e6a1af00dca9650d181da1df204bc77f012d21ee314887a9af316f46bc450fa506479a284c5090a1d0636396818ca007008c8954fa38ef63e8a7adc5071eb51d6e283900285970b2c3ad4b17861a2c5a5c8c307172115862808560a18b0c0c94a50bd8e363b4a55dc6751575424e286948895e7143457944bb8a0212ea6b6cd6d062541ae18590d08a0b1cb4362430fa72a40c20bbc503061d03b61868176812703b4049416382c6024a0aec15d012505a60b48092823f047c04940e381c6024a073c0e701250396072809282df05bc04940cf819e024a065c0cb01250c3e282809282ef0c3c04940d181a2024a059c0b301250086010817682e700840b9401f803e05ca092c01f0249419e2858cf6a06f0f340574e178606142c7b081191a1a0f341e592a1260a4aec75a82411c2e024a285d1cb0ef640dc19f81f5067a) (q (ReplayFast.packedGroup 6 0x6d42d185a7098e010a595c16d16552ce659c8ce497ab175c10b8bd50a7a0c7c21092828baf0c842eb8324a46f30945e547319a423b74796816d0e6148be28095970ea611bc37485cb0b4e52140b74bc78d3e13fc93a46df8ce20d0c39b8b308baf1b7c94145359a9e0e8c2eb8d4f178e085c29a83232506488e210864e8a6b353c10b85d7178e14d43274f358bca3cd488c52178faa1f5c1e38d44a40b46f491b84270a7947e611892b10592097c108820700f6107408f503f863a4df481f51319726472c14191311db947060c88b1483371c340cd48e79526239c54a517785ae4fc28b5c77d1322430c06592ad234545562db8bcea27b299451c87972ba94426a378a889ad316dc6b450e78d4e306a84dd251195e0a7c294505f8e52413e90b87d89f2316dc0064e6f876a39ba32ac0d10196052a15fc65b057e1952184c7e129d63db41844f798bca16c47bc4cf589de33d27bcc919122e24845dd8c391b5e1e9414c88bf09ea153402386211ed2230c2c281a7017e32041ae92f89ddb0ce43384afb86de2bea76cc6070c06010a762c11915b64a3c747c44701d937c62038ed4991718049114b8f94fe35445468f151707328c67c4b2581e615cc5c7809e962b2c540df801e962b52540df8172890f187c310848719151cfe385873f25d2413a086c10d0e26439a56bcc0b067514b635080628a571c4c5c1438d8bfa0ed43e240d581aa2c9451b8977164a035451b838d022637c21c6cb1514be29342968a590a56293c1c680d514a217bc68d88d3119e22c461e8b8b199240a4209842f14aa3cf445b870715ae297258ac03714a629345928a370a5a29642958a4f071a03547478a5d25be2c542f28a51022628246de88d117760d4498d8a209d1f03546b9c7dd0dfb53a437e4b2581aa2c9435395fc9abf131c94d4b25a2aa14b452c852b149e0e34129878714a229342708d5f0fba297c8a688d3119e48144588b8b14aa2c946164d5f8a5a29642958a4f14ba1f9c01b8a530bca2c52296c42b01a914ae06a852b0a5a266e89a81b88a5b14ac51b852d1abe2882296ca09133614ae2958d730a5a33da6b9c0d511b60144504852b08560c0c1c6831f27360aa46b986a7258644246314d73949a296427084071442511c7c88b9f11aa36f246dd1350ae603cc029814b171e35cc08a81da8a57236c2b98f2b01e61504295853c91b7035446d856d1d0f34240bb8cf69b430c0c19d8b5d038a4242684c3030476182246dc0d50f12236c67b852b860605dc295831f27361ebc10591e891b70c0c8c3853702ee4704304c33b16ba071409243e1860635221e9ceb501250e361c68a590c1203521c6c38d149e16ac06a88db14be34241f085c10b5e297452985011b421bd41e98a37201e4c0c76c91f308ee532c80891f887a7236c52f8d0907c216bc529838d149e170452e83d31b421eb423e91549b43236c52f8d0907c2170452e847b0b56563a6afc0d5226a4552684c38d149e16ac0bc85c30b662974529850115f21df4a42928292c31a645fd48db81aa0e34527803714a616c452e87dd0b561ecc3db909b0df90f86526838d149e13841f08d091abe15cc46d8c8f01aa25844ec89a117c637cc52a48db8e7a03541c68a4f1abe44d4a238d0909c228845fd86cf05ca15cc1f087bb0b5625844ec89a111b6201c7958df30fce29545f187b9076a07441c483ea9abf1cf406a8a0900a24bcc3538347146e08e49b94d09871a293c270873d0b56035448189091c3a36bc6848a0903ae18942f185ef14a215b48c3927b080e4354217944708b134261c68a4f01aa44d42b980531a12498431281cd1ae5342606a838d149e44d4aff43e18e7a1c3c1f094471d0e23fc4848daf0e1e17cc5c59177146e03548b58fdd14a2075c0898a0887c317cc27087bb0e7a035435391351ce6282452881d722d648ba1c6c0d512c227644d085130b5a16ec2df85bd2922294c2ac803714b2297c52684e1116e29541c688dd11ca2ff45618daf12021a2c1f08a51191e2f8c7ee870f03ae3a1c7498a08991f17d49bd4be38d16138485694bf0e921c445f143e18d1630e427085ef22d640a41f0862502e21c440e88be3903a3a2a45bc69f24091656941877c8a4b17fc5f140d58a4a00045298a4f0b5a22dc52c8595149a14940008a53149e035452b895114a2323c7628ad4991f293c52984ef141236f41a888d314422c9e4588c8f0a3522de292800114a6293c2ac8a5d0b6e4b7c06a86a90f0e1f8452f85e9250222b45ca88b11716234449787c5164e18822caca370b2a22dc76295fc964f0f7487a4b158b5a346c46988d111622eec45f92a492a316b44a848b781aa01443a5cdd71d6116562ca8a5f220203522caca4d0a4a293c51b800114a6295c2ca8c3314b224f445892808b2b16b477e874a8a4b2c9c06a83030b2a1aa4292878a8b2b2c9c6c78a591abe16540298a4d1442295c98e8a5f162a294445b8d089abf2c9c18180d519df49643be4b15886e00dc5298b15226e282461e8f2b11a61f744a485b114b92e7608f8ee0964f57fc2cac595146e03543568a57149a2e745db8a51164e15643f092df14be3c9c1a38c41141213d49998a52964f16545934b9d9c6e03522cac0d50d5a3a9c29280ed084203a4324452581aa03a432485250ef904762d8843081ab295c52a8595023a) (ReplayFast.packedGroup 6 0x54f4552433584b60cd45d58aa49a5b2a6c77489488e9b0ffc3a683f91a593b463688a769ac718a45424aef938226045774ccb999608fa610cebf1e75268e2b98e3a931353b4213492d806e26c22cdc3031a1a44147b043e987d224b401b89892c810fa61f4803704b6000458189a30b562a04559825b044e1f9c131857687d300dc12d80010d4e10444d18a8115662a942d58e93151e0e4c2cd8a7109c233244598b951bd22e7c4688d87085e19a4383862707d230824d1cf4d006e2624525803704b61abc5be8d62931300dc12d89890d5e1c9c000921116fa01444d34989806e096c2088aa51566262433986a7000229c42e68ab90da21384768830b01da315423b89a29da300dc12d89890d4e30940004dad84220c0c1908c2f9b2e024a4c4c989006e096c208800117962c0c8ba823522064344337836b088e424c9f592eb0aed262601b85cd2a6523f60b78384909f450c021453186260e12208c037082214c410b82151622096c1708ab7109e23f44c4805b093e1922298cdad0649104601b8411156e096c35687871d4e14c4000842b185e1f9a208c19f006e1dfc208821700f6128c24f82e1109e19226d6c05b2a75320e07293fc931300dc47e919d00b647c4a9d48fd863e0c941818215281d213e34e80628e331a9403144d989b2179c30f452d87124bf2238d0110c261682170c2e114e10f8e1c4951885c3320c55c8ab715661a543c0891912422eec6d782e1154a0f8c367852d2a76193c54d8ee925fa101c6949275179e0e242388ef7143a297c5409317060a36b2296c21528fd104602f953a87c70b845528ab719062acc34a8781123e37a4768891917762ae47268a9b0a5a256c52f830523f50b8655b8c8315661a543c089211b5e247c6f489191776138455c863312161b448648a9b1956469c1a98a5f05c20b8c38c839308220f8c3b6933103fa28044c48305159628740eb927525f216ac2e185e3109a078459443e3956e320c55986950f0224645dd8ab9123e37a43688cab07c61e8a38cc6d10d2a1e0448f8b9f12322ff422c86371aa618fc25c862d0e32080c42788fc99071fa455b8ab314e24d943198c8315020e4c2388cc71535320e3f4821e8a6b496429a8c8288e316b4238536580262a924a6c5eb12994d4e21e84b1096e16029a6c62d05fe208a9a5c53b0a7a23d42135323a6461eca99ac7fb102a210c3fa83f11edd4bf68968ee90f4a2ae20b0d031034206740b0847701ad496ea6294a10679473e01192ac895f12bc85145398f8214e43e149db8436276a8a9ca2f06a22b925d9c6db17665582775c907210e24a443f85850da2241c4948b8b125e22c43e087c505821c3c0d78aed113a3bac23f840d08c93bae775851f016e3f0284cd09922a617a44ac82b5152545be8968bcb18a9454e2f48a94907b20f480045398a720ba2744ce8914e5057677d815ca13740c43be500b9216454c49749a38b56172cb0c87071345096e12d95149d772f2c45b800081e3140c29d853701e2399e57c925a84b7096ca264db994e22acc2168f6715022ae46e787e71b7247b48b7442d885a2a026dcd1cf1d75321e55680011ccd096e98e8a8102564bf453893351566096c216cc871559096e538812b263a4cd455984e125fa3d9c51a934b157235c412d85ab02462f2c2168aa50d322a045fd8db91201096e095931d266a28d453892fd151e4d2c55c8ab309c21a645408aa507263d5c6648a9b11662f2c6f48b9f1da223b46c386cf0e0e10bc3638cbb2016096c181879f213626449f580e4a69729c455984e10d322a043cd85bd0fce47b455283930da22b049fa5335a5fa29c4999c42b0ab22ae439e8a81151e28044c48aad00022a6c89c8f9111714c760298b24a60703cc5ea52fdaa2a28d456a942aa5f321e4559520589fe15b493d8567038e48128b5c3031a1245aa979c1c1003d4ba6182864125630a0c58582bca55b1b1c36584c908f11cee771873aa54b16dc2fc8d6ea5030dfc1e183c10085473e5e5912ca34f32b455940fb81fa03ec577515d8a32101c3235061813a026430993dc9a4f349c814501391ae3cec8f34fc794c62a345398e2315093dee5328cb914213d7e26588d6978f0c145e3877c9b6b2ff45ca8db50c7532462d691a697672ba448349c7ac4a2aaa444d22f0ea60ea45d98b288c8f1a7c324441b883628a42b88ba088371e6c89692610ada15c4809841b143a324450b8a0d1f8e346a20dc56d0ae24984809879b225a106c5598a7b0bd2191c45890f101b2352c1c490f5126636bc8e7464791a624bc49e87a50f420a647af441b8ada15c49309013138e1e6c89685430c8e13842f48d3711a6234446788b11c3a2eec45f8b8b0f4a1e8448582990dae418427d935509de1f0434c841b0e121c3c44088891ef541861c4802f0b0a16040bf83f122ba2784830515da1e242c606c8d4aa0271e6c89690b114c2282c6758fc791a623444588bbb21e23b9e3d280d91dcd271e4e38a0d104e29ec512915d0d323f1a4e3c79b225a13bc28c88ad11662e544588b8b173e234449789c70f4a1e8414c8f5f146a404c5594f5fa3ba17a468d89bd12fa3d7a93ad16714e149862b692611cca3fec00052618f3639940008e4f8856393a7fdcd1f25061f8c23b844704fa2e22773c3891a953396319877f1dce19dc7fd4b2b9656))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0e29689f90172060c4e886a7226a2edc4e689e51986439c4ea4ab3a39607bc325416382c601ea4f8c5e50bde02e2296c34913aa060c4e8852d13ea2c0c5008ab313e208d48754ab3869227545818a01006e02e429689f506060d544e68c5113ca219468683cb078a40dc98289d9167a3dcc3cb89fd19462aca628cb0301722e1e05280a90bca18944698c3d22722772581c52d13ea0d244ea808100fe01f402c80a500aa02a402b8b0313ca17bc31288d317ee31444e987810ce62e1a628c1830e4e27425c3c0a501522c0c4f285ef0c4a234c5fb834913aa060c4e88ca718ae27b2581c34913aa0d544e6818313a2020403f807d00b2015402b8d0d046a274c581868313b92c0e0c189d1069227541aa89cd1a1a2c5c8e5823110ca0ea43dd80a501521e0448b8921171636bc5d786251ed227a42f185ab16523c5c2d1452d869227541aa89cd03062744040807f00fa016402a80570a5a2c0c5c389e496072c0c1a489d5014a02a42f7862511aa028c34a89dc960714b41a489d503062744040807f00fa016405280550152015c05c8c5113ca179431288d3187a446407c8bf316053146296834913aa0d544e6818313a2020403f807d00b2015402b8b879a1a08d4581cacd13a514b61a489d506aa273405280a9124236bc3128f690bc62c0c05c85ad0bca14b2581c0a5015224846d78625123e0d244ea8355139a060c4e880a30bde19cc33e89e51d8a27c2051cde9173e028c83a4ab3830627447b488d311a22fdc5dd8ca70f4a27b44a9c3891755028e383818313a2028c054870913e208d4338842f08be277225ccacb040e05da0c1c183097114b681c89e0830701f403f80570102015402c818313a614b44fe855913ea27744a989e1000227a45598a010fba25441a889e51aa22732559c52d13fa15644fa818312a600044f4807d00fe015c040805500b2274c34087090f2641d447f8b8b19b5254e124931d1605204627788108a5b01f403f80570102015402c818313a6092405380a506a20d144e689d513ba014c3438b2513c200044f4852d21ea24bc49a8e1d100e0fac1d4886522c114b61a289d506a2273403e807f00ae020402a80590306274c124838907b20e3c65789d90a5a0f14500895313ca24062cd81ef1a1914b61828caf24a207bc120809d059a4a020c1c4b90a5a27f4053808100fe01f402c80550152015c21589f51566060c42b86d10e9224045dd90c9121627644f48b63860a48da0c1c24900a6060c4f08b2516070d444e64183830614b44fe842b0b7a0d447b489cd11a2094c3c389e50fce02d43dd878f01712ace21589f50d322772296c52d13da060c3b184b8841b3edc10686ed0c92429c24993a91a9e563a3b1c6ed0c923edc07b964b255114b60c1824906a627e41a289d506062774029877d1eb62c0a227c6c70ec6113c16282f083070d4c4fc8ab300ae016403e807f01020154296885704921a8c4ee805301ee0d144ea83030efa2c0c90384bb0a020c3c66394db03062be43d690c4960702a44f48351139a2c9408989e11eae2792559c05700b201f403f808100aa14b442b8673014e27f41a989f90d4627d44ee86d1195624044848bbb1b5e242c4f480b919c2241c4f085ab0a021df49418ff71e49159e22386710ac64b2c2b3452d8d3e12e61a989f8895b1df48e584010896131415090ba87d32a547368a88866b33943448ab284c71a0c3c0425ba0b208743a084b90879084e25686208247247c65340eb84b6098c86a8123066a2acc131825b155a2c0c54783e9154a1ab4074864b0c9229c41048213080e1084211867f02ee01ec6f180eb173e14ec46a84111a9e34b21f4cb03155a048c19a8ab304c6096c12486330c5219d45b18a710a5a0fa4280923520ae16842d394cb1d86059c5a68e6702dd14b65478437156613844e48a0115364cf477b852d2272362c0e881d7117a1c343858ffe96c70cd45598b03151e2ae43688b63245629c25b1c33515662ae43688aad0cea18a45818a8f0246098c1f485010a6e101c31b88e516de378c5384b0384b6048c1238b6282470cd4559826304b609245408b031536048c5c38c51155a3a9c552867514e20e4c2708d4318ea37747384c5184b6098c86a4b6384c638ea19ac26304b6156471d426384b60cd435382630ae60144215823926e65902216c6ad18ad0cd61318573143a075c5568a710a2631442b6842d0ab20cd4296ca9b1dee44e46c892f8866b0cd4131442d84c6144c6288a710ae628740eb8aad1572047454d83358a0233dc13185732c81098e540825b066a234c46888b1177610b42bb8263157245bc6e78bcf0f4a297c1c4830517962eac54d8b871021098e540825b10360e4c5b1855915662a04131851900022e1a216c33511a630f4458825b14e22a040958571151e4ccc7748c871b72048c9948227254e0e4a19aca710a5a10b419a8a1c885b0c0c12d812b0ae24ccc5598e63085914b6538852d025615c45478ee91536048c4a4933315c93ba612d83e900022f2c353875b22ea1df49418b3388ee4044151452d94e22a0450e80510a5a00042158b6324e914b612d8a8115362e1c09191670ab21abc215916f155a04bc5528d430cf218a445895b5125e14b219aca8104b625dc1818aad00022a6c5c3812322ce156419a838925fa24bc4588d431666) (ReplayFast.packedGroup 6 0x162448005136a00fc020865b137a21a411e874090d315644e289c9000626b432888e9166a2eec49f886913423ff446c8bcf0bc626c49308d190f1521a62ac89c50f1a000c4d68b932396141c73085e91361196e24489c9000a26d401f82b50e1209cc4e28b3501ee24fc01989a0891300144da803f008200dc3ee87e1136227144de86750912242a047cd170e81020e5858283231d00262658ca1089900160048999000a00244cc8003135a014c0dd83451339018e1a889988013000c4d686510d5a315c5a84007a0ce2d42001c03d008221a44d884f50006272432d85e50aa630f446980070fba1f844e289bd0b62346c4d240078cb6018c3c3400586a22652001c00300c600144e0867d0d0a19dc4de899913be26d2002c04110d226c427a803d0bf2154c45e8b35187a24f445c88bf17761e4c0418009000e00144a2808f137a15644e285b10b0216144488e4d0f4a1b7436d817f1319224643489b109ea00f402085f90aa630f449e88bd166a023c4de8559138a22e445f8bbb128a230211ec6791349000e43489b109ea194401f803d008222444e08003138a17942a988b9117a22fc59a87410cba26d438380e90479230602a878f0b6239343d285810b0a0a64240817f206508f63c786c50b624b62001c8911382000c2ac89bd10d226c427a8543007a01043ee89c91dee08f48c8400390d226c427a8063007e00f40208003136a18a4854489190d226c427a89d090d321a432dc9c1134a00fc01e80410d061e0448f8917166a30e432d877319c521a63288001006e27242f78891117a230461e8b3510d224f404789bd0ab227143c68c170752274c4ce8ffd120a03524e9c037139200fc01e8e69245e0352047c03f00821c24047865e912300dc4e485ef007a01042a84063807e00f4020867300c626d43a088ef108a22444d88037139217bc2a84891934a010401f867300c626d43a088ef108a44e2031c063138219cc01f80410d5226f4794889116b630e432d877320dd018e328877f00c626c427a867313a32c34837490d85f624324e6c3f11e050cc602a8c391f3a040c5c587ef0f8a0b04198907e90ab16b4539476985e60f5416b876882cb40c40b280d686ff2aac42a95c0837f26ec3cb8a9882bf0f241bf827b0702057c03d8857037e3a0c7248af90d8a1ed438e87dd13a2274c2d58d4f093e273419e938c939b27343be878112322e54275886093a7057c92149d187920e041bf88571c86057c57c86c51d061ed43ee871d04f6392401b8a970f722aa45578d4f14fa1df48e58a8b12a229b24e6c6730c922afa42bc28304f605a40af846d00f5158604c809b2502465205cca950ab22a5a054c47d1f8d029e4518464814b02a452440a3a7aa456203fc07f0d4e1cb4335822f0472028a03fc0a702561a9c3968f3315ca08e4335822f00fe44d405280b91d0a557a296c64d07f22d3a05cc7bb1ece00dc651872d0cd210bc09880b90f763d9c396866b045e19a4217803708fa178c72483c9008646fc99386cd06262d1c1b680cb063d11f62a488b9187a2eec4698d1b14ca060e4858a668263328c5468f1514fe25bc69340b995061e3c7e340a982622902053c6a70e5a029487380a92bb602a439690e7006e09c405486a70e5a439c3358239045e01fc0528037014e02e499f8d850b62075c31088d1177622fc2c084631c9a03c6367850481730d1c054c6a70e5a439c334866b047208bc03f80a5006e283c50d8a1109ea16c42f2842f08562b947028c3d11a6346c50540a7814e28443c78a1a814f576c3c78270814b19a47af901281471cb43358669006e3b5c81390a50d8e020603c852880ff1cb4334929123964f5c95f407d9a8a4c3a02cc30b1cc5015e2e28f1080530154014803b1609015629689f91402215c4f48001014627f405c878d0a02015405389e515660d1c1d789d51a66276202ac9cd0152278405189fd0a5a27e4500800113d216dc03e807f00ae020402a805913a6029c4f280a508622772054c0a313fa029c4f2807d00fe015c040805500b228044e980a5015204744ee40a98a5a27e40c189d113d200dc2b98e3b014714b44fc80a910ae27a42e693770146273423e85730ac249743d6904501e256fc07340a3814e279429689f910ae27c405c855913ea01f403f80570102015402c8a0113a60d1c79289d511aa028c33f89dc90af029c4f2807d00fe015c040805500b228045c389d2815314b44fc8a01000227a44f0855913ea01f403f80570102015402c89d3014e27944a889dc814f14b44fc818313a2029c040807f00fa016402a805701522edc123856d0ce61ab435789fd1c76277442b89f50f761b4405c8cab1c5a3932054ca010a5a27e40c189d113c200044f485ad13ba02a47b489ed11a6234440d88b1177627f48788bcf21ea03644ec838927f502a6209807d00fe015c040805500b228044e98679030602a42d68b671a85280650087bb0306274429689f90d4e2c0c3c3842b0fcd2c0e500818313a214b44fc80f713b20ebc3ca8ab313ca25dc92089d5068e2732559c0a5015227c47468c169403060c4e8852d13f21a9c5008ab3232627f2559ca010a5a27e479989dd017214b44fc8a010b621e3c4fa872d1606278401b818313a21a9c05280a91f9a27b4313930d11a22eec05a8a03263627943678ab31725)) (q (ReplayFast.packedGroup 6 0x3ca63438a991aa201c26afca111c6e414a343ca3f1c6e1a047d0868708361e22343cfa10d0247b475b434b81aa53ac82f87d484432a0c110834b0d0e22d450885731a5d1a066108a9301d23ca471b8cff14522a0c79985e31abe1c1c38e8a950d020b94a848a649e6706ac304cc470c113ca67928a3e98431a7c6108cb69e4b0d1471b8a289abf1f5c6af86c4984330846734f178886533a683c4e11e21182668387d50c121f62788d4e318f53c0e1a48a9697132e241894eeb813a02643094c9b833e326a774c82110a208a2766c8bf11713a5e1a88a2c9ccf3a5c77046099cce1ccc598430d861a1822764c093207642425a2cecd1dc112763f08b45093a13049644ec5860a0a0c3204ec396621f3c3e884d09ac715cc6b14e8d8ab2091ca594e8b875e03aa738c7070e12479c0754e67a87e0f52479c0f311e6353a72bc1770a7d38b687e83229c2f13fc8234e05813a1ca494c475180f21d426f1c6cf0d953786103939a9b7f0c0c8554db9878a47d460c4d91812614ea6b1c0f31ac64c0a6b4c0f319ee358e93c8176835b06b45444d57813a1df40fb91b09973283c65c8a628c7b2a4431e8a409a5b192410784211a4b05dc2ca4d198c26010c9e687d899f71dec25c4ce582ee13fc11d8922922703cc10a85d68987244c2618f6309c9338e650817699c3298c34c8a8899b7285c5448a951aae291266bc20f10d9330e64e8dd6994308bc7a04533842a43546e285330bad2f5627f80f30ade2f5264ec6ab18ad2cc61e58b30990f08b48914c2599d6284a156c1d113f1040640e81010fd9009e6128501010a11dc808921104f63a6c1568026984b0c4c6124c8182da0e0484f846f1a42058403d47cb867e0cf410d87ca98a31c349004bffa06205bc2d3420b81da082c108955923492f8e4a2882297672a2ca3a85e5006e2a5a4f1c58b0b0e278c2d9881493bf55e490f89c490bf39144ef885e970f434c3634b4f917e2eec65187a10f4a16142c086d90dae05fc1f984b100ce029a59bc7f51041050e0a18a92961b395c53c4aef9ac62a1a3e5c3a90f950a5e2098b570c6e0a5c426490d903a27123e5c7cb1c8d000e001890c8663000c198405580aa2bba585c05520652c16001805526692c0e02a8f9081f7000c02a80fa8e7f0154001873e890f000c02a84868337000c02a819a9603000c02a8be28e8f01540018746933f0154001899e801b0154006424b80aa092a57ec0551d152bb600180551ad12b4e02a800319f50e2e02a800307152ace00180552181213602a884c82e3015400181708b3301542cc44f98006015427c4a0180aa000c569491180aa244205ec055017927f602a80031f1502ee00180ba93f3000c02a90ac924f000c49349f580060154a7349f180aa000cabb49ed80aa000c5804035800600d24f4c0551d91279e00180551bc1279602a800315f9278e0018f8093c3000c02a89e693bf01544f149dd8006015481049d980063ef24eac0031f0d274e0018fc08023000c00847f780061fda3f8c0030fe1274600180551eb91fd600187f48fdb000c3f649c980060154576482180060154410481d80aa000c40e41358006015409a408b8006015404547fb80aa1fea033c05500cd205602a88149027015440949c580aa32024e0c055166d26f69128ed2937728b451582b5145d26e668b8c3d19ae4a2c50949b5868e42024d8c05500061e347e585f90b6e2ec43e282c1071a04d445189b1187640a469388b9081a32724d8c055000618a42fc85b70f1a194c21c8bb308ca421c2c086dd114a24cca7349ad886e30ea4d4c6871801269689587a093432b0c7f4499da7a63dd45154999a34212548e749958ece49b4178493795322a8c53f84ef12de24da092cb5d24a20f340924945a8aa296a496c6cd098e4732448d2d5172506fe0df92de90d34a0c18e454ba506152a30cd29500f5152e072831e891326ec3d2445b94a64d04527423d944e1a5c54441418f1a349201ec055000616dc277878d0da23baa002c6ef08da429a001c0051382122400289c10c32000c4dc803d00831a8462b403d936a000c4dc8bf3000a27044d2868f047a00144e08119135a1e0448b8c39007900fe5ff8bae800b00144d2403d807a01042a891190bde050201dd13511b606e2002c45b139200fc4d685ef007e26b401d803d008200142a8445b807600fc4d6803d008200dc4d884f50bca152c002c8bd173e3ca434580051369050649689c880c737cc34f878703b247ec1538dc5213a0854953830502824ea48ed852d217e1f9a01fc003137200fc00189b9132a0d444cc834712ee267201fc113248226741a28998807726f4001842b1371001600189b9007601040ec89bd0d3213844cc931908b5000e01f80051b7e000c31480631369196e3eb87d520a23512001d56f00c626d44778b6f000626b401f8005007601044d28bb51f8626a2031c005000626b401f8d51132a38dc031403f938218644d28683000a00fc01d80410f02247c5cf8b3508be3ca43a0865d09a626f44da87070dca1aac3b0461986a6266211ec3551329001600289c1047a12261a4899c847b08f44e28005000626b424489b513820d4c4cc90671eaa1fa2244c005138200fc020861882472cd4091423d800a270401f80410c321e6c00289c1000626b44da8355069226544ce8e170fc9) (ReplayFast.packedGroup 6 0x240c4709186809f023c5088b7d0d5e2a5405a8a911e561f7454c86d10446170c2e08a6509c219cc89a8a930ae616ac12489710e0e1c3438580fb04e22a0c21b82690be220744fc880b1956013ca49427183e2461a134c4e1086e189427c845f03a2013c407882081f702d454886d10c5225c446988d5158630f46f486371956101c4fc91870a6e2a0c27585f118f5023e11185ab016a2a444b8812b011e29941388a930cf2333c5da8a951506138421b826901d60b8c1f187070e1a1c2c10f8a990faa178c30487411ef6075c4698f11158630f427b8d4101f61542304c67911d223bc68b8bfd1b5e240c5aa89dd051e32aa1f1ca95016a30dc54842e3816a2a4436786d10f662a62138c227011f04ac0288271011e10ac35392c318c60b249b9408f84e229940958051044616ac05a8a91152618a433c83e3150610dc04793bf273605dc0fe853f080e18ec46e88e516b630e45b7874108b2086c30d8da316b9023e549812b00a2299413883e315060b8c54c8437016a2a4433c862912e2182435787e117b203ac77b912d0126243c7098da10e2a023a304ca930256014413883e315060b8c54c83031d6e365c049822d02490f8e05a8a9114ca2a4c33c82230b56091c74891871a0a3b8454c8a95080e03d427086d1056a354c8fc80eb11ca35145b787aa8717461c7338d0485c71dfc05c87dd01d609a605a8a912c5a2992047c21b011e1d1a112c4ff0ada461c4e585de8447088c53a80b51522299411282471d2213fc2b68bb715322a5486a8a9304d236f45088b251fde03cca82825d093e4f442ef42698da2234c4688ac317762f9c85a896303fa0f8a112c225044629d453280b515222a0c13485590d5e1f842158a9916fa03ac8968ef7152628440eb83470cf210dc6fc86211ac228fc06a88d30712345c6a589db0e8109a654a8a83044a29942708269153203dc3ee80d501d63bdc67e4269952a1e6c1348a93044a01fc3f34269844629d453284e1044a02d454889710c5210dcb1680eb0fba2a6436890cd119617c4383819b04d21e2c1718a11164a03cc12e93bf06420c940bb8305238a463a171c6d10d16075c96b8a0105c62ff45dd8c9f216a0e5c4094269816a2a44112822314ea2994b1680eb0fba2a64368868b12e215cc3c18a1100a2075c96b8a0105b62ff46028268844b088c53a8a65176a089c6678a831526089410f8a98844b02d45488a952c5a03ac21b86290da2433486d8c84844702d4548822314220e2c5328227199e3544549822515290e2e1c58a950c1218d62158a928c130e2c54a87e10d5e088c50880b5152229941298a831dee33e21c5c38b153202d454886d10c122a4c4ff8a648c1329941c58513016a2a4403f8dde8717088c50880b5152209243bf80b914ca104c1c587dd01d61824549924126523bdc61a4609816a2a446ee84e10d16104c4b88629287a1c2454189f30ae21b4c5b389fd0a3238743b784eb1b0e3d4c2178e408717088c5088a650efe02e405a8a91044e35445498225a87a2a0a111c223153203dc06a877f017202d45488971044a089c3ee80eb14ca037e0eb84130d1613846de8c0711a2233c06f8ac117161b4c1c5422584462a6407b80d50efe02e45498a65044a03ac38486351b79089653286810bc6088c54c80f70efe02e412487dd11ae1c1c27080b51522104c54986750c5225c40eb8dbd180e27cc46980df0da62b0c68b8609052e391c1128a3e8d032a4c34088d304462a643bf903501711a063bf8223153202e405a8a910cea18a456188b114ca2d5c5af81fd01b24e6c138422384462992278cc3d1b3a2f42111c79b016a2a444b88681152a27bc21580eb225a2a4c31489f70cf2567436e822311a623444678d1717762e2c08689df13ea39bc3e187151039088e4fb86dd0cf218a4ace81d7082647746758fdd0de2148428c80db01be13c44e287ed103a0ecc38a822323521f0a378c8ad11622e2c49789f113ea1c543e14681816a2a44209868b0da22b0492a43bd877a41c2163c3ff1e2d0a9e79c8d7f20e502d653282c71ac6014405a8c93058e358c83240b5816a03ac1638d631422014434087e10d3e0a9c82942c78d0202d407587e104ca28a45d08681016a03ac3f0826514520b1c34f80e90de24ea43278f93041e439443686c71e42050c6958ff9050921b63e792511e411bc634080b501d61f841328a29058e1a7c074944b0d8a1f3c399804327da3c82163c681016a03ac3f08a950fba09945148ca30d3229d41298a83058e192420393a919921414459942115250b1e07486f10dde409c3968df52abe3c1a132d00304ca014403182b381d231620ecc6ad00fe03a43258649041210841898640828715c47538ad4816b21b454a81d910da2a5435482c70286094c05a414390da2a543548b7d058d02d63dd82b3225a2a64163886d152a1aa405a8a83182e24f461e8ef71a5e050a05ac3a905d24c845be830b04a629d419e8a8301f23efc05a88b890db0acc3dd86810e7a1f9a163c86d20c9099610a86ad04ca09a416382a7203e32bc1fb486d842a0acc3dd868110da1f9a614c1d71ac10ace15980f701aa1dfc05c8a2906a2284498e8a651b621dfc05c87091ae22a4a343cd17187a30a2340cf250d0203ac3bf8687153202e41f78a651e522a0c6af8f2b23da3bdc6978dc11525))) (q (q (ReplayFast.packedGroup 6 0x2ac401b8ca314fe15fc30f85e3049218722bfca6f0d32013c27788d311aa22c46f48519103e2fec20386cf0c8d13e6a83841b8d5a106c1298a1b09f2156caed44f9800e106e01b804f083629fc2778a6f19463c5403f9419187a234c68d8ab10fc238da20dc07f006e013c7788a8d09ea3c5453786ad16fa506461e88d31c6e00dc02787e11d822ac21fdceeb0fb504b61fd8648801704b42bf8ef7009e1f843c7800b035a17c449784f91cca106c79186d10f460a3c358441b8afe13e43cd90431cca002c20d8d6306a23d2227cc57f009e1e3c77b85f1125e002c20d84f90f4917c62bf804f0bca17c230ec69f0e5a39243fc8f3d1bea3a1485286c505421b349379149253a08fa2f8c57f1dee17c439a8733008604b400587cf08360d146c293ed2c0517c62bf8ef70016106c3cd90430bc61f6c2f888b106a2283c1a28d631b0a29cc951929d2652392c2038f3d01d245f22f8c57f1dee002c20d812d0fc206b4172804f0f1e178c79186d10d1a17c43d08931126a37a44038e2717f61c1c3ed83a90c3a0fac27cc28f09f117c6005841b0afe04b477b87e10f363994821834506a236147a488db21710ace0c98b14801717c42bf800b05663c8a1fac0e90c95002e2f8844d0afe013c0968ef70fc2002c0fe85e520162a22084c1091a950a3e1c4838f1a960354084c3c5183247045e8400b8afe013c2f285f1089a18a431982490afe013c3c7812d1dee1f843cd85e31512410c2f585e701721b4433a900b125e24c44948ac31a2e37a45bb887f18a22084425888d00163614657939b071206740848203001e079c6a081e5051e1c1c62e865907ea4d4a147d29d0fb603541d4836082131e6c14392152b960e9a005c57f009e179c2f5812d1dee1f8454486d10be2113433a86330f3602e44988de918a220844258837126a201c4978d1710ce2b0c80586290492178c31a87070fb60ea40058395051e1d2430e83ea8017080c7528f7f0016042231ac657242a3dfa30dc53304c917c62bf807f1ded04f635387e124e208d486a937300a204f487387cf068115fe096879b006e1f9c215812d0f3600dc3f385f10d5e15fc6c2800116fa18261f192968be315fc6c28345083515fe01b812d0f361f9c21585619b1e000227cc3451b0913de4ad92ff125e15fc412444d87c62a1a20dc3e3144d04b6096878687c717bc2f280eb006e013a096c5e307c63bdc075841b035a113436786d126ae1a7c000812d0a0235b43be444d835a03ac2f78ef70ce6178c22680d5025a1a9c5138a6305ca49ca226cb631ded106e1f18ef70bc61a8c096841b00010f8e2f18c4707c6035401b804f0b62179433985e3035a298c2708cc109ee1b447918c210d5a113227bd1c91751113679994b08837009c280928501564894375827b2b8a35b436488fd1cea558a1f1c5e30fb21f541e487331a31040665389211b5e247c0a4939d0182105c0808880869733346568a2285d33c7477e8a5e85c7429469a844c85bf110c719422393963402110d559067d02e65468a85151231344858ff4816b20dc410404f81f602e454c87dd043e013c07d80b915321f7405a82210f6a1edc6c186f5033e3aca110c0b91532088437990968443088402780fb01722a643ee80b51ea22d0428290f88173013c5148ba10446013c5148221152a02d454886d10172240c1728cab14c902e616f879b017206fc3b68221152a02d454886d104462b0c31c81fd060a2b2a16fc79b017206fc1108a95009e28a405a8a910da203ec16f87070e6a1cb439988e7235a010c9f68a3e85bf1e6c65182e311620b7a171c79b017206fc1108a95016a2a4436880fb009e28a449787a907120c1418e879f068a1e7451f42df8f36328c05c81bf0eda088454a80b515221b441118ac30c7207f4182919f06420c7403b80d905bd02e61108a95016a2a4405c8a750f36328c7e68a6485bf3ae404191fe8443013c5148ba104420354027805314ca03ec2ac8a99016a2a443f08b251aa229d46518a830826528a110ca65016a2a442158a930c5203ec3f0804f14520d6c6ac834b0bc635146048a3f04421e2215ac71105bd0a5e0c9906a82e70e241cd92bd1c5d031e182831f063a1e7c8fb8561018e064400f817301c9088e0278a29016a2a443498a6482531c3c4e440fb80b229d405cc04f14520d4498e8a1080b3016451f804f0251023e20d936c80b3016447c8a11009e414a02cc51301d62a0c77b8a6500b202d45488a830efe02e4b168a93009e28a407b830322d61df495180d5132236c407780cb0e0e2be420186c480b302d45488513194633e431a91b2809f299407d807f01f625dc07d86a7009e094c7ea404f81d6013c53a877f011e02e427080b51522088c2dd85bf01f61a9c4b88a831a5e3bdc02c82e904d2233c47f80f7191e2c0477e895e80b303ec353804f14ea016456d93211dfa10bc7cf4269971630e43e48e51205103ee3bf808f017202d45488a930cea18a40278a75044609244b88a6509c216fc2dd80fb0fba03ac38489f30daa27f45618d1716ae09cc0f1829681f7023c9a48222811f013c6518222809f023c5088b7d0d5e2a5489a8a9314ca02d4548804f01d658b415a8a83048e2a62027c08f14222df43578a95016a2a4489a8a930c5219cc5328f2b044616ac3ee8a990da2013c6428cad1506) (ReplayFast.packedGroup 6 0x45bc0008bcb0856428a204c79b0a2645bc2de80eb12762eec3d28907053225046d788bf127a22c427785e90b021614240817f0a1e350c4858a6b1bf2035421584088a1f299c4ba8d1b161510263cd851322de16f4075893b177617a42be87a5071225046d7893d1162350c4b291b914d233ac4f48a0b14c62e6406342698b7a24f449d8941116236bc5b0862103ae2c0a0efc1f52399065e166824083133a4c7fd40fb9796017c95d40a389de2e545dd88bf243a14643d28409031220544e287f518e2366a026ca0b141a284c9a785ad2bf1012e0cb81de807324ec45f893d116216e428d817d0b0900a6025804d00722a8c53780a301f600a413442a7871a0b044e4402980520c0c2878053054e028c537804d14fe00e4551804b08562aac65181bb12b233e4546450f8052012c05180fb14de013401c8aa31cc62aac13482a7014629bc0268a7f00722a8c0258ca312b233e45cc8a8c85b308b492742a780520c0c1538e632a0d0a9e014830314de013453f804b014603ec277803912de2a8c55c8aab0c5219e46da88b911a223a49138a8d054e4e948ef90c304361d04217856b1946178c16c8620854f028c537804d155600e455186790c5207f46518936826329fc6518d42814700a4181804d0002012c8b78a7f00722ae47318ffb21362a348b5823b06762d741d481151f3e10bc96740298072013453f896f14de012c8b78aa31572292428780a314660a9c2b88a8d27aa04c40008bcb01aa10ac558895f005104c628782a7009615c49ac804d151a00e45518a6f14fe03ec651813119f210bc555920b04d10a9e0518eae84d30a9c55840a3ac62143c537804d14fe00e4551804b0ae22a349ac80a3155600045c140a38a1e012c2b89359009a4f54546812b149200e453f896f14de2a8c55c89850d4e028c55891731eae2a645e580d5281219641368269020622b446780350a3a061c41f40a38d4e01340258ab922de312c21780a28a1f143ca5e90d514650a9e2ad8a7e80532a345588693157245cc9ac8547054e24f44a08ac31162387461e8daf1b323c4c230860b030e00a22adcca3124a17c2287ca490096013400080fb007229fc4b78f1f15710136323804b157201348af890521b10d366d0850e809b013450d804b069a2a342b68680869b156c555804b1572150ca95868d04360d32346cb5d24a20ea4932434d8ab62aac01c8aa314de19e40258ab90bde150c314834d116a2cd427a893f1532305c48294028d0338ec83b455b8856156a324c85b103a562a323ca49009a588a2adc55b0c8e28cc35386488cb32924353804b1572035462a94090a8e275c49e842f10ce33547344649809654ca323c04d2c5d156e55580390096156c2b683b50d6a35721dac56d1c75013698e804b134500e601c96311436013462b90768073012c026878716fa1f9c215804b22de00e49ea8a7f151a29bc9ac8ab915560004a778c411f9603ec65188b9187a0ebc1da83b3135a22fc46989c90b0a2fa48248fa48c6b515c60d91ef22061d34076461b91a6233c61e8b8b1cda25fc5d8455b9aaa2ac2026c03900961aa434f8dcd156100e601c86a904a6286c83b80390d52012c5cc8a1b009a58c45db8a7f00020164651895909de33ac59388d2809b00e45cc855b2c6100e65378ab1007218d430d804c8c6b012c8b78ab91556000465189591ea50136025804d0ae23c3a026cab114de28cc34c91731436013431a8de9173e4c04230842f080e3cf4323870724d118d65588039009629bc46a8ffb0be3328c4ac8d1a807313fc2b68ab114de012c55c87e70f0a2dcc35689c7146636c44768a5d11fe2e2c7828b4700be00e486b457faa7a469227cc2cd1189125e01b830319ee125c657832108be06741e28d2b17a2090458a8d20892f1e7c24e92510f9e1b3436384970e0912760f7824088bf0c0c01b8caf064206749be918f074e4664399829f1a8e1b2a138c3c51db9012e02587e104e21e1a20dc72328163bac24e427194de00dc02587e10d5e1aa43518a3315462aac1a88a1b1e562e3a0a1c7e11785012e0a18a6f009645cc01b804f05b209c454684f5083509c601b804b09f2117c16c81430ca22ac45378aa30d16286c8b984ff08b208943a189091b5e36f431285ab0bc60e2c8c3927b201e0fe45ce422589fe00dc36782250e661cd40218d45168a49ec8c3837d0ea23ad45c99168844b1b3c01b827125ce089222fcca314fe3b1c601881e88b31c1c01b82710ea235ac9738707006e08960f8822488373c547888a8c82872aac0258a1b00fe41da025cab114de00dc027898508b22aac0258ca314fe13bc20d81431546207c63a8ddd172a1b4c468873e828711645558a6f156200dc027804b14fe25440a18a8c883711645558a6f156200dc027804b14fe254454684ef194645cc0a18a6f0cfe2a8c40f896f18ea377445986d31bd223b45b3404b88b2012c20d8117822e07c45a28798822f00dc112918700f212546b586c528961ccc6a28043022e2d4a20dc04b0287106c0a18e9c809729bc5588459155619fc8b98037009e2a34a959139117a2e7c22f804b1649116601d845900fe28ca22cca6f14fe00dc6518ab122e6013c12486990afe252430f8a8d0bc6044c2f8881f12de22cc6f48b9f17f623b422c86cf0e0e10bc8868e4924ae4c222f8ca6f22e6)) (q (ReplayFast.packedGroup 6 0x13c3c784ef0b7a144c5019129125e24a449983f3116221fc6d7851b0a3216147cc80b708fe45fa084c1c9273e53a4309400980b2002409e8109078a1f4437e410980b20024084813d034e439c00481090226144c02c83cb027a069c0058037009e1e3c27785bd00a60444185925b0996131c3348d3b0f06280c4978933116236bc28d862101b207340a741118212002409e805907961f84089800b006e013c3c785bd0a260f743d090a30d9e1a7c951830302222f421eec0530a263bac277892f125224cc458887f1b5e146c2c0862101b2118c0e6814f031a48ec97d43cb80b2339c00441a782261f3493387870cc64bb209ec00900b21cb4004805907962cc4609805907964a7400481090226002c01b804f0f1e13bc2de87e1027a069c4978929126622c443f8daf0b02118c08480590012044c00585bd166200dc02784ef0a26014c28d86210c3e03640e684d3028a3b0c181877d2546111406843cb8fb60162084c00900b204241e583cda5c635121e5c0590012042412bc3cb04ae1f6a1e5c7370e724b9459880431c42199c8e5912f1d1e15aa1ddc4331a8a0eec598873704ad0eee181897717a249448338e0684af2cc4266844923963bb42b541af8e5a1df472484cd2395069e01b804f0f1e187485141098012016401b804f0f1e16f40d390f50f420e243678433195e04241b9872d0d8d069e2de8513001624cc6d7800900b2069c1dc86a30aee32ca0d3c5bd126636bc0058f890c3e188449784e120b6282a004c009034e144c2bb81ae834f01641dd800904ae298c534812b00160c9c02c8037009e1e3c27785bd0a261e6c87a8d61125e24a44588c3d22ca21fc28c8f9d0bda3f7c2c0847f034e041c4e6883484af00240058059006e013c2de851307ba095c20483cb2b9222e45dd83cc881316f47778d1a84af00240058059006e16f4289879b0712095c3f080251a36234c858916484af0f74004800b00b200dc027878f09de16f4289879b04ae009468d88d311a222c461e8d1722ca2eec3fe95ad14062d3c71b8299205232c405192f7150d095e890825687bb016401b804f0b7a350c458892f1216009489080d5071e0f3601b90f3009d0f2e8808024835f06bc02c83bb806e0a3a12bc38f01a906be2de8009001606bc02c8037009e43d44998daf04ae0ee66758ae484af016401b804f0012002c3c784ef0b7a43d4494887f0b0224cc6d7892f1162146426c80c107e2060c44d8828835f095c02c400980b200240d782578fc21e220d7c009035e1e2c02c8037009e13bc2de828f21ea24bc458851b01b24e6c6f0825716ba494408f8b310796110c28441af801206bc83d4009835e01643cd83b90fc20c0c0048cf7092e1554302400980b20ee43f0800900a21e0c68e91cb035e00dc027878f09de16f4289879b07760f141e583cd21464ad4497833911624a8428d80d918d6035a1ddc059067a0cec090855d04624acc02143b999fe0162004c0590ae204646a88ad5162e472c56e80091ee1074e074954107e906be83380588273142c699405980b21cf43cd851322de03ac09c804f0bd216f413487c50f820b041c68707035e23443108fab07ba208487a882d030506be2f484ef0b7a2eec45f9213120d060e277892f125224cc458887f1b5e146c2c28ceb1f3202dc070413980b2144c7a640598f3604e4727818300b203ac3cd851322de16f40d7893d127622c45dd89070f4a1b3c1c48d4b195e036428d8d0309d62f2c2c68ce8835f060c289879b02720164181800b01d645bc0d787c50f820ea43838bd124a2496c11d909b2ab2013c3088473088a134479e84d3102234da0d7c3030f8a34242bb83a91be603145e8413980b2060c00580eb0f36144c8b785bd0002013c0e981af14d62a9c5728a89086204e44d641d38a26000400580590f3645bc2de893d127645945dd8ee6835f4dc43e083a90e122f445348a8701f239dc68d418380b203ac3cd851322de16f418181af0002013c2f4840919da035413291b9030646bc45d861710220ee41dd8f530c423e1440e897d15ca2a7c0e989c50dba27da204c0010f36023a0d7c0590f3625dc04780590a2625dc7fd40598a2610240d7805901f703ec00041af8b7a03ac0d7893b1776241c3cd851322de17a427788bf0b0212043d282990b0a05fc4a08daf081218cc287802f07e2019c443855b0831143e0d7893d116213bc9af41af81d617a427784090f3616f428781af0a32101ca08953901d506be204850f09de16f40d786cf22b906be07585e90f36144c8b782c10f821f1427785bd1c9a44a44948933096a21fc6d78585035e27245f485b91106146c2f8c0b702fa05622dcc65101d617a42778a391a36279a287c0eb0bd213bc3cd851322de16f445688b110fe24bc28789068ab7346c460450f8d9e3442279ca391a8629020c1c5bd127a24ec4a088b1177636bc6488d1b030510263cd85130ab6016400084f3081229041a28e4f145513ce000879b14720d147278a22881316f4075855b00b2143c4998daf12522ddc49788b10a262f2c79380d508121e6c8b784131f56521c4c585190a421ddc279838f06c60d840be82bb02b62fa44e4455b881203ac3cd851322de16f42f494f90ab6350c5ca88b111a224bc83c86208ab730cc51c44098b7a24ec5dd850f0812013a287c79b0a26) (q (ReplayFast.packedGroup 6 0x28f46c28559148a290c0eb8d071471110e51c8a3b000228fc0018c73088629248c9844c8887000c5248559148a023450386ad14722e8c27941899b0a28f499f8f10811b02340dc808d1ac629040798189088619cc2b986af21aa4efc5228a4302ee18a48d5853d0b5623cc2038a4902823c62221cb7d01190626795808d8886290404687890ae228e451d80031492156452284e1147a3d5c663804e811b28ec0018a490fba02342268a38811b28ec0018a490fba292c2218559148a28e4270808d147e31cc76d861f180613ca046ca3b000628e452487dd088629042ac8a45179628dc0c48a4b0f2a28ec270895d1b0a28f404690b312be33f449f89410b7616fc6f48daf191e2c02221ca3b0006292451c84430fba292c226869f04a628f475d8003149215645228a3f18e6186c4a4444d949628ec0018a490ab229145218001147e31cc76d9184888728ec0018013149110ce3198a39000628ec3cd873d0866290c6528037147e16c4485892f126630f46d791391b7a28f408b8a06886728e439e879b0866013c01b87e70886281c1a88227143d110e001899b147510ce27086d1000628ec3cd85b1121624c44998de91b5e25846de8949143e3f6403f8e3a86eb11dc8f98db712960fe41ba804288631dcc5dd88bf2426258a20dc4230a6910661e483c700861ca43738b3d098e1b241b687b487f72fa42f843dd8dee1f5c7b286ab13290f2e611839d060a1ec465a4307a4ee315caad42e3945200dc51a42d58f421e9490f829909162c2a168c86514e509de13b8037152629e416885ad089a46ba168ca7900062aac3ee8d5084ef09dc53c800315561f7400942779ac628540748c591d2d09163a98b2884872c5c8e541f38846108427f803701d21df4171880083a70ec451d4143a37e07ca088c351144503c641e911c81530c0c3b4909b04764942052c60104022432051c6c71c4a1d9a004c243048a45ec16a8edc8007050c0048003014501665a8800781d209da001c003028603c40048059006e013c3c784ef0b7a1e6c054800702223f340e980a5153a25d44b580d521460d1c1c782f9125e24a4458882516ee146c317863106c6055c0a980e10fee20ba088ca67022228e20e9c00300b200dc02780a90f1e13bc2de9263293a4efc1c480d918f21e92088c78f0b7a3f345348965022102a600180590152178c0a180f10012144c3cd81d30d6a3eba0e9c0e904ee074c16891cb0efa4a0c183856b0ac615c43c18c6505d61f62183c37d07f24832168c023041e0c1c81f4277a4c60a0caa786c705aa0912132c20f24f2193c06c921a83ef00bc015851e815307dc054830500b200dc027878f09de16f467581d711a63584458838910c107de0fb80f10006002402c8037009e25545038a150222284c5a88eb083ef02a4182814301e2002402c8037009e07dc13b826512ca16f48d78111147109de2de879b1022346a132ca6703ef000c2b880a9060a01640788009006e013c3c784ef0b7a2d44aaf8c5300a601dc04f80e5041e0c741c487a5125221fc2c080e903cf118c8d041118c5204420edc7f5113d02a60a18059006e013c2de80a90c3e136426f81db0f1e13bc2de892910fe160449788b10a320fc405385bd0f1e20c40c141db81aa016401b9155009d02a63c784ef11a623444588bbb117e14643d090a30b02101c36784632419000e02c8037009e002407881430016000c05180d50a2602a413294b1090a29a41c7840881531e3c27785bd0a261e6c8d784851f8d028e01282928007050c0048059006e000c0128cda80071e6c02c8305001603c401b804f0b7a144c0018a691a3610244698389063e03648b24003828603c40018cb10a261e6c02c800b006e013c3c784ef0b7a02a42048d1b12a20e5446988d112da345c8b28b4f25ee028a054c0030012523a001c51302861e6c02c8305001203c40058037009e1e3c27785bd04ca20448d783b91a3613644a68fc7015202944b28a670872242c3688dd1000624c49ce882082371f844f5811b0e55069e03a839925e609da0a1c143001601643f080f1006e013c3c785bd0a261e6c623871d0fae072439581a70d9e1ba4951894b0b3a03648b28c44834f311c26084c70fc21c743eb89ef0d9253c414d8994828701644f787e100123544758413d9ab23db46a2904e82231e3c27785bd12161b4433a900b125e24c46e48f1903ce345c6f4939d05fa103420a80110fe235f445189c90bd6119489441098c7a2a12078c05900fe002475880f100b204240a1802482131cf4078800900b200dc02785bd02221a7c353872d1c9204242f1892f126622c46d784f31a3656a2088c05901e2002401b807f0e5a3924334866b1d7e04449488d4505a224b2088c3fb199503c602c807f01e102a6289879b015103c6088805901e21f443e780090a2600dc3fc86690cd64c240fb877d1a7207d422491d68223016407887e10f9e002401b804f0b7a1a7c3538109125e22c42798345291e350c515407d806e4f7402181111772076c8da814d00fa472c58a80830579044628286c708e60a0c32a8b4682131e3c2de90f50f42428c1c486cf060a2e1a078c059196e089c02c80f10d4632cc2b8841a81e300940e485e30012016401b804f0f1e13bc2de85130f3604241ad83c7182a010c8f684c71f8e11f40788059006e) (ReplayFast.packedGroup 6 0x163684b8701009e2a5c20f864f042a110a18ad283062a4b322b1c56306060dd22b1c04f152e2eac2214231809e2a5c11884548ab71f7c1e54515860a0f148628c19162a0cf2118c55514ea013c54b82310a2a1e0448c8bfd15360d2451f8339152618a463e8a648a2b013c54b8515153508c654d804f152e08c428ac67715260ce48ab42318aaa013c54b8a750f02247c59a8919172a158c54d834906a628fc5148339152618a428a82311b121462118c4eb1a5e343408c821b04624c14571856a8a2b2a6c0278a97069228fc19c8a930c52005c54c855514ea1e0448c886f17fa245c36789710b5616fc5bc887d14a62a5457e8bf50ab614544ea88f10c75156e6da934d0ab5158e0278a970aaa29d454d8389069228fc19c8caf152607f4314855da3c629922adc40d124d155628b804f152e33dc8ab44198e3a1f7c20c87d68a6b472c14191ea8a3b1e7494e82811a89145e3bd804f152e0d4c1aa8a2909722842287cff3133d125e7218d210386064c00f43398a2e013c54b8339145208d41aa849714222cc43e983030996143c65d82208a2f013c54b8517046a110a28bc04f152e0c0c1a98355092e49c419f8e111452284408c87370a1e08841038eb50ffe34e2287d2f5088a19c2284c39d06062e4c8e5823b05063a6494044f389ae1c2c3a144e98c9e101c8a344cd8e12245c5c5891f166a51a426644d583221852268d19d0846193c107831b1cad13363848525086e300432e86311dd102f631580bc898304d438b4497809e2a5c1a48353147e4b0c51442b386164a04159838686eb0dd451f4489802e2a62242d57325590b5e16b81c9099e010a0b1c28104f6215c021846908e6058a23fc1771792050222cd073103a16621fbc04f08862a5a00bc04f152e005c22143658b7a0d9200bc04f152e005c8ab43659bfa122200bc017152208540278a9708b229d43cd8ca3060654f465780d9071247ec3398781177e24643b78b18802f013c54b8633002e30fc1ba83f7147d005e0278a9708b229d43cd8ca312e21e0448c891712422ff45ca8bbb187236bc1a48355179e42bc51f8a1114a60c0c1b286d10db62a5423f87a5225a0f1400b8865067a178c8158a8288ff0e241cb83e508fa019c20988ab04250d963c0891917762e545fe8d79158a0d941c481fd10a511f628c852101b244ec28b4459809e2a5c8ab8a65009e2a5c1818459152a422c34a891917fa2eec22a891321562b2c548838903fa1b4489f44598606013c54b8a650f3632745488e7f0d1e246448f8bbb166a1c9c549862906aa284407990ab159612e41c482a903fa47642038fef0a7e2a0c2d591e9086e1e943a09413225911561aa8a10889b18a4086899e88870d4c51443dd8fbe2c6c0278a970fbe02442198d4515062cc43e984c1260e4cbc1818a7518460f742d58a9106aa28443d887610ce636249104433a2362cf459843f7809e2a5c348867714521c9c5494375809e3c0a1b8c0f927fe299219cc04f06a62a5a126caad006e2a4a112ca91006e2a920fcc51d031603820c4c311249d061e19c8c0a82e31b2c363943f09922baa0a0c1771b21011e51c808d148e011c50f869b0f01011e0468a47008e28e2097c08d148e04bc50f81890ade28e46c2801b108a2484023ce7f1226290200dca39006e28fc02388d31ed6240c00d8a49267e28f44ae913718de10bc39694330cd2443433986a5045e29140bb8949030e05c43be85ab0d9e1ee41b886c6808f00dc99f8a3d147228fc0468a47187a2fdc89b8c6f1cfe10bc3968a412866061200dc037267e28f451c8a3f011a291c4ae814103f2291402388d3187a44dc637842f0035011e2d88f6b0c3e1354023892f187a2fdc89b84550f01011e0fc85b11c9a1e9414c80471616019c73f88a312323de445f8f08819f35243ed86c706ee033a0fcc5b11a51033e27f86c70d8a45f40fc837d0842033c2b54189940e02341aa8a46825f092404694f3148d03f62d585b1009e14041e9853a81bf3e8c1ba408d81be023475840df81fa037c2158a4481bf28e407e822701be36140468a07147a13840978a4903ae18944678b8b0fba292c85980f701a904be0978433148104be0018a3b0a6603f206fc0fd01be01fc52540df81be29142ac8a4900063a4451d40df8f7603f4353873d1ce628ec0018a49103629040468a0712ba03dc2ab8a371472037c2d58c7304723b648c4824d0b4503f60468a07089a28f46c281d7148628e407e8559148a138478881890c4a1dbc01b88cf14962e2c86f40fd889a28f45218a39086e02340288a071b0a0894221895d149205042d885c10b86013c01b850114962c1c52286af025e290431486791d6a384c48783f70e2a07f43a38ac3187a18e42a886dd01fa2432226c2250b56110c046838a844b11341128a4908862d447488a4108662912112c08d140e075c1128d85147a18844698c3d01fd08962268a4908860894005856d1c7611345248443044a002c2f1927b085e05045218b511d2229045f08a4508b213a2112c47d147a110c2b6808d140e075c2268a49028218844688bbb16a23a443d082251c7511f60468a0703ae113452481410886150c99f8d610c4200dc79b88cf14962e2c82e953924222222226c443011a281c2ac82471b0a11343b7933f006e292c8e190de889b02345038443048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe040da89c507ae2fd4638831f034a03940ac83ed020611942588552800f03dc0148003003e2f2c65180170f1e006404680eb26d2310c49d8bbb0f4a0e244a08daf015a10ac00380c717323e0a063c01f1796031a003c30500322eac00340ad8052000c3f38a7b1aa228346de8a60802b1ccc00a40ab9fa219a200fc01901560de438385550aba13ac280851702ee390c690819302a2007c0568af901d640f48d087930a72118c80a893a803f1554014800b0aba140428b878f015605dc6908e4302a20e2424b84eb06f21c1c00c801f0fb203ac5a1893b177622fc1b881e70b15007e055855d02ee390c2aa80290016140428b878f1a4205440c983890a0613ac1bc801f0d9e34047d987e70e5a03fc3d1892910fe03f42c240ff8a02145c014878f02ee1dec2b98527277e0c843d18c4f03fa24bc56186ff16aa4e6200fc0ab0aba05dc72183990aaa00a400585010a2e1e3c6908193003e026c0a883c70a061dec275801923421344231858b118e22fc61e88d10a8215cc293878308964efc19092490cde03fc8218f888a8302ac2ae81771a42054428085170f1e13ac2aa800b2342118c2c588a51266231c61e8e430326007c04d9041078e13441bc80190a8203cc18d878b03121d3c3319109121604222aecb47060a365a2aac4ff17250de6182837889e31b14573846d139601ea264d2ef0a6d0de60558edd0c8104e627a95fb0a9902ae09c80ab06f219020ecd4a70a7d02ae09c837b015614041bc8d9725e601dc95681c100320a3c8e6892d136e311c0568bb901d2076430e43c78506016c4cc401587920f1c00a44558ada38a209cc139002e03dc014878f075200645c984eb02ee13fc15e838907364ba4383828f079203ac3e1893b177622fc1b891a108c6002c2d8858086e33964014428f8f32438a09cc501004e00dc00c90e316ea140490895c5168d006600c8905027102b63ee80ac827304e41e2830b051e09c4141879926722f42147c28f00310ace5138a6311da2a2209cc13901ee00a20b8c495165904e60b8879b002e03ac3c9801902720acc84c87e70b623cac7e281d706e2337431088d3119e30f45c59127236e4dc21b8c0190f3645e4159c01905661ba48ce8af68567006418586411d8a47aca8082b317a104e60b880190616190466b8138851f05dc699417389fe34ca0b8c79b003210ac3f38f2b176a3a1a09cc019061603a4762864102e22e4200cc01901ee04e4062c029000651aa00cc28f01d603dc0148bcb018a000c5398e891a5e04e451280170f1e0064530842b14f60b9434c95330d3e29dc06386d1071205cc3d1836d09e224ba00cc28f01ee00a45e580c506e2000c5398139002e0c2c8d280f9022a55643be840307fa006491283db28221b1410c86e923310066014800314f203ac3c7801914f5031607b828f02722f2c047842b018a15c48a58242818b03dc1478bcb0272023c215830b0f161e2456a86a90eaa1d3c1218c990189023e0478028851f03dc014800302720f14147854305a251aa147cbcb01ee00a46518455002e1e3c14787a488ab03dc014800314e62f2c8908a7b1946005c221c9331b5e0fde4a48a6086e334e4807433995122a1453988551326298a09cc0f706160ce4916802900060ce45e58ca3027229dc4b480170f1e0c2c8908a7901d64da41b88da90f4a42bc1cb881306ea24f44a08c3d1b5e18840eb8a0d17320f76697945886eb23241534371925e24a44998c3d171636bc3e286210752075c19e8a0d01f2449c16843398052000c09c8a7714f61b445e580170f1e328c3d0892f187a345c19c87e7044e1b8219cc029000604e453b83c51d4229e4314867506160f1419e80f91d4229e4695821b18d22f2c00b86570e0e4a746a2911914e504e601480031796005c3c7830b0efe254c65187a5125e30f419c8231078a04e419e889514e50ce6014800317964da43dd8e37061600a44a986ad1796328c3f38d6f0c6a1c1c80e80e90b310abe06a8a5a846303ac55b416ba7c21b2c363919509924a02027c2ef055d005e0278a970886013c54b83750aaa29d400b953d152208c43b6939b03fa157200bc04f152e155453a8017153208c43b780d902d60ba41f783050fd21b9c5bc85ab033e146c2ed834906a62e5424f8a3f14522464197858d152105ae0278a9722ae013c54b816b08a9090e181833f240646920b5c3f706061df4121801715320c0c3be804f152e0ce4549855514ea0f7454a8acd122e30e45418d3901ca100c1b8830316ba05ac19e83c51c221ccc93f45bf9dba0c1471586e509a21b140b18bea8b73204c8e8459d8dca1b1c3628e75265516669d486c48463013c54b823108a9122670c900d138908c60278a9722ae013c54b84430912167410a8a910b32294c18282310f76013c1ce90c5063e42ac06c8a751b061fa494985ab0b1a24645ca8d890a411636027858d152d16762cc8a53002e2a641ce8cae8b3308c43dd804f152e0d241a98355147e28a450883030b32245c5c58ffd1dee2c5c8ff45998606013c54b87810ce647ec0278a97152239fc532458d8f02329c3398fb51525158e1819097218a3c6a285c303212e43146ec4315847626448e58bc101c908c6244804f152e115454d82311522158c2c690970e020c540278a970836455c19c8cf70a1634e406880e50afd) (ReplayFast.packedGroup 6 0x425a00cc07300c60064513406380e6023c539807d044e1f7407590d50d4e1564544800701aa298c650857709c2018c54284130d1608e404d8339002e1d6c84d928319fa16ac08d409b84721a9c65082270fba03ac00380d50bc63be484d9283034e47cc01985ab0f5e24f456188b108f9023e03e82270fba03ac353855900e600ec650808f0bc63be42e6864123e64a0a047ca89000e035465c88cf1716220c3e3808d0e0e439a03ec073000e0354014800300fa29cc005803b0856283c5448cb911a22eec8648351150a14cc513407d80fa1a9c029809b0376023c1f083ba811f10ac03e86a70136023c3f38bb51ff5026e03e86a700a600a4001809b164a3ee204dc07d0d4e3ac203ec0290006094c03e8bb7203501f6129842b0f0e2edc1dd87e680e7001c06a807d0136005c03980291946000c2158a7b08862f3a039c00701be01f42ac809b002e0f8c0398a7b0b5a0ee446988b1192101ce2a1807d00e6026c00b83e30aee4354a3585ad003e234c458932927321afc2098110812b35cc118407380e601f42ac80250136005c1f1800701aa1dfc04a813b119e2e2c46c86fd04610256039800701aa073404a86fd1d1502560398789044e01f42a18559004a026c00b83e3000e035488a86fd0b5603ac67e8ffd16d2546c49e80f9116204dc97d40738136005c3ee80eb00fa150c00380bd1e4e2da407c83e30ab2009406a89cf128236bc09d81cd027e24ec4378095085e02341e8861102124a8c039877c827f1a9c2e44109839a001c06a89230cd21cbc57581cb02a20f943f94073800e4a0c03990d50d4e08e433782a3021205140e5825500420e94192413b8c4a18842d6951a821303bc09f8021039501ce02980730f06052c0a680ef062e073409d40bd86061df403e8543013634e4054d1030606001c6b8899101de039457c8403247e429c82a409b80fa0f8c2a18007006e10ac05e809b060604246638cf71cc63d6c05480530f06432c9f64109804a03ac00380d500521f9c00191ed23fa29da04dc07d006e10ac05e802501d6001c06a879507c6273c49d8bbb013600a43f38003134a47b4768409b87c600dc075800701aa273c4a08daf127e37a449e8c3d116201f42a180bd0856331c45b810909d640c4187850d0a921534214842f01f22d2c0298c4f046e1e0c817814b013603bc2738758846f40c45a5830f0ef600944918c5f191a19a47a5834b0e5e547c36782368213331c2a1842b1d6a1df49418477021209f411c811b0b562c443d79085026e4c4213ec54300e6355c2178471205216ac842410988ee09f44b98af30cc211c41508b10817b01f401b842b01d60f8c2a1800701aa04244e780bd127a30f479f4109897633da05ec9411b5e24ec437893d187a22c403e803701d615f41f1800701aa023480d800317a613b47ce90f722c63e64014826d020602f450980df8d3e083203ec42b00fa00dc0758501000e00ec1f180d519ee3ad43be808d139e4a0c4a08daf0526037c2d58d1b1989037e23b85012022037a03ec03b0a86005c1a6808d08560424299869f0ec60a4c48e8ec111a630f41a2807c82130d34046801709ea001c01d83e30a8603541b8821f0fba03ac2a3893d127624fc4a08c3d117e37a46d782930212259c4a78955198a3dac86e860b16010dc61a6803b06e201fc7584371802e00a42d8834d000e03543cb83e3095e03aa1a6c03b0a863a1a12bc3cd04ad0c2627f856d0ace1652111c30313223b248d2412596ba04941a641f3848e0ed20f3c3470119069e0038707191a050c76b411b800e2cca08bc7091b6103fe0018a25068a023456a92b681fb1564014800300a603f45128345011a06ec95b40fd87c21ac207bc4370129031e1d7911d12762eec49e8c3d0f3646e404a922726a2432454e4059806e001c27f80ab018e091c07b838b0ea23bc402c8d6b033e177c24a8eb522d103de1238b59022d031e27f856d018e07cc4e5897a818f02ac056c6b5176d02ae0038c470fc21c7408d8bd70b3a1f5c27f856d1a8a0b3c16494a7044634f203eca0512ce289a02cc56d09fe115429e842707f2481200fc61f0c4213843594019868a023200ac2812286409c685400781ee00a4001801f1796001c00a8309003229e45c9872d1122472c64c8b4d034e2f1c929401980fa0e24182801f01ee00a40018007002a0c2453d8bcb002e0064328805914ee492c805407d860a007c07b80290006001c00a830914f62f2c00b878f194600643d289311bd201f402c8a7914ee1b4433a900b03fa0c741cd8a61195a1c1c041926280fb007c07b80290006001c00a8309003253a403f872d28d62cbc44880530ae21f445e3807c802b007c5e58d2f002e03dc651802900161e3c00a83890f4a24a443f858108c624cc6d7892f187a0e6c0038003001629cc055850528b102ae68083f714f5005600f80f70052000c5e58d2f1946002c00c808d14e633cc50692a3060a001c00b878f252a0c7c06c80e5172610041fe8403015a24bc494887f0b0a05441c081b5002a02ac8b240ad800e03dc014801f1796176400b8e4d0d9e3a6c362807b0e661c7427384a4800f03dc0148003003e25a45e580170f1e328c00c808d06b603ac9b49239188624f449d8c3d177622fc3d28389072a0e5c18280071a5e4a8c53985850b020d1c0a88481141a)) (q (ReplayFast.packedGroup 6 0x75c5724035805200dc00b85b10016001c06a8791003238dc4f7803480b300a40318021000e0354012801901d6016471b8ccf136a313404680c700e7363c00b4063976a008601087e700c607cc07e4063804a018c94b80730119018e00380d500520084075801900161f9c012805100b2330c03189411b5e24ec4378bbb127a0ebc039808d123a0be41a38289131e0a344aa88131eb230f421b89b90aa21c4c38a8105139101ce00380d500520e3c01080eb0032002c3f3802500a20164661806312762eec35789a717b22f3c7018b850b561b3c00b92c5012636dc6a5937d084d018e0038ffd01a9016600c80eb000e03540128eb10ac2005c46c8029002e006400586ff128236bc49e8c3d0b623e2427a91392c0a4cea010c7e100320084031856d00b1018e003878b00c61ad4108820702ee01cc29e853b20ae35ac8b44073863230ba031c037000e03a41078645214e05dc0b8853680b31f8401b8017004a00643c1805901d234b202cc029001616c400380d50f22428c1c789331ac236bc0eb801f15c900860148037002e16c43f0800701aa1e440128019004215b43c1800b07ea00d6851892f126630f46d7801f1f122a9c6f68a6a80431f8401b80250032001c01a804b01ea018c657831d00b21dec9418127004201cc4d784c880e724543cc406381ea00dc003937d062e0e9c6cb9199053e473c04940358bae0c84192877b00c500960038035004a2c945be857301e6358c79587dd00a609749df832502ee018e9be934a804b001c06a8035006e005c3cb801900c615643ee80251aa2004c88a8d2f0b563f3c03985e307c63c8c7998a6315de104c7bb8f3080e700d403187dd222a16ac3c386731aa200dc69780130032156487c8025000e035400b879704ee0ce47a7896514ce18a403e8d8b087610e403f807323ce1e649f6808d227a0be44748139138221ea03fc62912ca1f7400380d5006e005c3cb8f330faa023489e879905f223a40d281391576040c42f40739dd607243e98073008501f601a87dd002600642ac90f91aa2009400387071ce2330498f8eeb1a3201ce1e784c70ac61bcc3624063800e035401b80170f2e00640148ca3000629e44b48a61071e2f3c4978931125224cc5618c3d1bd22ddc6d7913914e6094c2b880ff0ce61abc7538025104e29dc5868be71c6a42243688f19193e1c1c3858cab081600ec31185e30bd61f6c4e489f9075221640a9826f13d900ee0ea82ac806b001c06a80eb006a358c07d80170bd2018c01a801901d231640758d63000e03542ac8025007629e438480948077001c06a801901d600d46b180e918b203ec2ac802500761e5400b85e9174a25046d7893b117e24f445885ad1a3609942c0948f08c64edc285403ba6c24d5408b9366806b001c06a80eb0f2a006401a932d002e17a4039808d1d9624f449d893f128230f468b88bf1bd236bc03e8559004a023c01d82530ce6026c13684fb09fa13bc9b0935d26ce25a4413870915763914709946d1256274400880a700fd026e58685ad1a3646bc3148a66811f03cc79593bf11e605dca82403b802e34bc01d407d81d6006499680170bd200a471d80030ae215cc1ee407381d6006499680170bd2001c06a88f90a2234bc01d855900c7018c014403b81d617a400380d50f2a00945d28339127a30f4a2c95c90b5a38248d7403581d60064003803b006a158477b8073263a023c9518af921ca40ecb0a925080e7001c06a8029263a018e6518df8806b00ec00380d501d61e5400c80350052002c765893b177606e40008ca3179d00d60038f27003200ec06a80eb0f2a156498e802526e200044a080171dee36bc01a85ad17bd00ee00c825301fa1ad201ac6e314f10066003807d003200d4383809b0d4e018c34f8d510076044c3ee8ffb1e4e03ac00b82e90bd23bfc49d886f00e64754047c07501de21da039c00701aa023417c826b09f21e7c1b092dd071221a2031c07d003200d404d86a700e2018c039808f0fba01f400c803501361c1c03880630d4e01cc04787831ff6005c00380d501d61e542f4946b0b5a13bc00f88d311a2233c45888bf1716146c2c0888301b2118c046939b1aee1b3204dc707000e3234948866b08924a0c68f81df095900d603e800701be00d204ac09514f501fe4f185af0b0d018e27f856d048e018a01ac07d0ab200d4572807312ee079a039c07d0ab2454a01ac01900fa001c06a807300fe094c6a89241022619cc3ee808d01d62bd449e893b127e250445888bf1bd236bc1a58ffb002e02542d68034812b29846d88a24806b17a43ca84ef1a36423413681f7129e299c0ab803515f901fe00c807d0ab20144039800701aa0254353855712ee01fc11c877d011a03ac95a928315ea086c22382a3127a25044338daf203639a407c856b175a178c00b85ad003d025600c807d00e6001c06a8ffb002e023c3ee80eb0bd251ac2d6801f119e2e2c3e3408f80323fec00b94e9088251aa039c01900fa091c2b684ff0076018e1848cf70efa3ab433287e2803301f4003877f012a01cc0318a272c0601f4003803b116e01cc03e80630032023c4818e1d000e00ec5398559144e298c54480d5150a361c2178cf7015232ec3838db0811f15645138ce114c6001c01d8a8905ca0acc65587070d9e22dc3638cf70f3e02a465792a30ad2) (ReplayFast.packedGroup 6 0x7f4847405fab7e444403d804313f63b8a026c03718aa009402d801d02de0a0c2cf8de30099016e00082310f1a2ad2026c57d005200dc62a802502da48941cf801d02de0c4c3b68689009a1e343c0891f197a2cd40fe81891dc6086c05082731e5a2aaa026c57d005200dc62a802502da48941cf801d02de0c4c3b68ab906a64cc417181fd28460b64796834919490076000803718aa00940b6816708ee143400e804d0b42016491282e080b357146bd404d800200dc00e8c55004a059c2c894851a020b8200ec0010afa00dc62a802500c600a42868477004605b40b3876d0f1a2ad40138b29290a1b3c680839f2a46013448c891f17fa2cd431b8407080a3b54217801d12720a046858aaa809b000401b8c55004a018c55a8167004e521468095230f0100a6551878d0449009601b8c55060a00040268037005200943c682310a1a11dc2d38411154a0cd45d385e318aa1dbc3b6838707020a0447a805b1db2101436282e1151e10bc383871b1b162ab2026c037005200943c682310a1a11dc2d38411154a0cd42d58ba718aa1dbc16b81c90d9a265c1408a81003a37c46ed4029806e3154189804d00b20e041c282bd04f640c4595806900be00a2034d031039207142d495bb01ad017e000803718aa0c4c02c838504f60af48188b2b242216ac1c0915b0ede1e34118841105c22a04552873d066a1e046ed89191242104c20a8b95177636bc28d90af01b2035c0e28043094e11d417a906c80b300dc0268c55233a0e6c23780830eae2ffa026c03718aa0c4c026846f0d8646741c2404d806e315402685a90b4a40c414186cb00b60af2026c001006e315418987070bc6133c5cb903117fe16ac16b838707020a041c48ed91f7636ac06b804d0f1a320a012c4770a1a00942d34027806e31540b3859700b2009c0b740598002165c01b8c5502da059c55c8ab506220a0c5a686cb244a128c02d805f156201ecac28aa32a460aac47d821b015e3cb471c8aaa8053009401b8c55005205bc2cb8b4c8053000401b8c55004a0c4c55a802900ee06840cf81b52b0a0af40b28043136e556458e4029806e31549588001006e31540128313156a40c41aa8a1b009a035caac9516804b00dc62a8477004a059c013c16d137a01642d58001006e2ad455893592a1900960008059151a143423b85ab006e315455c876f0eda2ad45d385e30052009c0e48a7f060a0e0402d88f50d8a1014383842f0a9230ec88f884501b20d4c524892114660094a9e809680532e9c0119267132e00a4309405988ee00dc62a8059174e181c76c828120d6512c366805b051e0e0a02cc477006e31540b3816d00c626f402c406382da059c28684771032401ca25807b08ce010a02cc001156200dc23b8c5515721db455a8aa32a461e0448c891f17fa2cd402c8973080e127c31b807b0d9e3a6a02cc42f088e24e45554029974e00dc014910f00be3bd2026c001156a039458e4029800244b4818876d0e7a2ad44c284a70e3e01b423a81ed00522a8c2d485ab230628cc2f18781123224845fe8daf0c3e1d7c6f5899702f21b3c53f8cbd18fa367c10085b880530004896871918aa40c423a85a9099601b455181ed1bd61d5c367802900022ad45c48c4b080e05245554029a25a07b43af81a10052027481884750b5231545f8958480531db462a912d004a4894010804308ea2d3401a8727155601b4551876f2a5600a201ad0311db238f2014c001156a2a349ac81330a9100963938aab061602641e1802702da386c53f83811a42178c0e38ed9190205845468d012a5640a445e8341166a086c36287070cbd008614083c105d9007e000934280333fbc24f90ab15964c4c8ce91f0801719e48cb40079a3e005a001c037002d000600380d50006023417c80190042000400b8797004a007c1a3800a803f0094028801900061d2a005c017009a2852001c00701aa00640108001002e1e5c012801f0ab200a465180030016283407f838f03ae27bc6b085e901d5007e00380d50032008400080170f2e009402c801f006a018c3ee80290006428c5068a7b2a36431a031c78919fe15da01ac5ab06ae328a00fc001002e001c06a80eb006a007a02cc3030032008401280692b2a090c81d80c500e21df484880d0806b17a43cb85ad141a29ec1d781d70aca04ea00fc001002e03ac2f4800701aa1e5c01a8ba5127a25044588daf003e324201aca7b2a3633f2005c003000e03545e789331b5e28340eb800b0c41008601280190042156401a824700e202b201ac00701aa008410f87dd01d61e542ac8025003200d402c8303085a365c03e8ba5128236bc4c38019004200d40128559043e1f7402c800701aa03ac3ca842d0606365c03e8ba5127a30f403f89411b5e014438480632936299c44b8d750f96007c10d85ab061a49440a081771b5a024c02282f322921e0c58f81d880ff087c3ee80eb0ab23a346c783e880fb178c77c903d280a0f4c6e140638e122e9449e89410d0e36bc65c4059800e0354075879500a200640468dd71e4e33149b8893d128236bc1498f590e1218244dc8cb8806b008401280191d6215641818cef0d6a33dc111878b0a4e3aac186402180c600840128019000e016401a807d0156440467b8223024a07bc22f407d806a00a401b801700321bfc3c48fad0016581c2d88f4f023a))) (q (q (ReplayFast.packedGroup 6 0x178c5ed80cd019e39ac92640cf803a22e45dd87a12a2d033665181771725011e38e803720c20314334842f01561b3c054804d003a005c265929d018e16c402340c7951a29bc89b8845124239fc55140478f4224bc61e8bf7069249dc6c2804723a5031638e86a50eaa364c3ea91c70fae07242638b4d21fd02ae000835b1a0205e436780a9009a007401b8017156a2a847268ef3125e24a44998c3d10fe36bc06280ab0c56031c5458bb3011e16145368fd7051245fa063c001009a2a8438e8037018a02ac3148aa9165e04f43aa8015802a2dc402140c589d62e4a055c00101522ad401b8017009a1b3c726892910fe24bc4588ef315421ba400e871d1b920bdc8ce80c5050602aa062c38502a2162423186cc817b35143e88e54815b4a7428e82971a8902ae3208a6d1a8629f2054c6e70fbe1c743da911525ce425a04fc68f229d026e00c9316811b00745558a49019a2a8a041c8bf0b0a2eec2188b8506ba230a038c001289d0136046804d00e2020c1e2836d06ee2b1a041c001011a026c026871d0dca32643628163010602a480e864f0d56014c5f5919d07360c6c24a809f0b7e15d2054c71d0dca1b1401b9041098e4aca04dc0010e3a1b940468c9907b6020c04d81770af213c45a3409b8e3a1b94362808d0832013464c8163050200dc2ec809b0fb60f241b68377008607743be847308d2032c0d184848137023420c803719461eec0418f67003a01c438e86e50d8a118c00b85e3098e160482088c7178a4072046c71d0dca1b140268e7504ce19cc38e86e50d8a020c0468e7500e2118c026932b0fbe026c00e8037002e1e0448c8917177622fc61c80a70b0213d4a928a8c814f00dc00b904309ea16c4a0c409b806e005c78a878112322eec2d88095979e3c32041c0710e3a1b943628463009a00dc32d87df012a39d4041809b013a026416782cb208209fc3ed87650bc619cc050856f0991028600e8037002e328c3c08919172a2eec45f845b0b0213bc5e78a7e81371c74372804d0d8a020c01b8d450fb6026c82094e481371c743ed86e5009a1b1404184c5273e35349d494e481072cbc64c82810086472c6a28082812b1b9438e865b0fbe1b140268037012a1f6c8a0809b078a0f2464c837b06da0ddc02181dd2396352423984c508d215ac2ec8485237a068a04dc71d012a1f6c8a086e50d8a01341b9864f1f2a033c9d440958dca1c7432d87df00e21b140268037002e351414082cb1cea1d94339878112322eec1aa8a1b141216c45e7407180021c7437286c500e2286404a865b013602843b286ab06a228c2050c04d058a0a6c57082f0813700dc24884bd0eba028204ac71d0dca1b1473a871d0dca1b1404a809a814304b423c40718e3a1b943628e75012a01c404dc00114da118c01b801715162ecc27a808d155231ec766808e812b0134372871d0fbe4caa047c001006e005c54584f51766007455a8ef30b010236578869d028501c6000871d0dca1b1473a80370052196c3ef8ab51de601c46a282cb0eca1aaca3040718e3a1b9436287db00e2450415783c91932010c8e5808388e61314a21856a80e3000438e87db16762ad41c78a4705f20ea400e8037002e29b43d2892f125222c45bb836104d6013455094a71a863fbc53e404d8dca4fda014c0010e3a00dc00b8cff0fbe007455a8ef300521f6c94e8f7314b629f41c787a509de24bc4588519080e539426d402999fe1f44432402787fa193a012c037002e007453f8ca32119007600e80170f1e44b40df80250e5a013455190190052009c022c02319ee0ff4327821521ca34aa014c01d002e1e3c8968025037e1e641e4804500520c4c19e4045803a06fc89680250f320f240388d21021e3bec022812680e300740df912d004a1e640b4801d225a009439981bf002e1e3c396804d154640648d090410191018e0008d30809b000400e80170f1e44b4012872d15562ad438e839f0cfa06fc383804d149234ac10d81231c8d01360008ad8804b013400e81bf004a1b142018b92804b0134362801d225a06fc03880830626005c3c790e11a8a2a342f18063154600943b784c70c2636ac1e481bd011a246448b8b951872506400b9137085e0c4c8708669221a023c19e8a48811f005c1938cd9047e286c12c8a6f028a039c098408d8002007400b878f156a018c5518e7f14dd020e00e804d004a06fc03fc6c702c61b1203ec91718725062038c001003a06fc89680170f1e4a7458940638002007400b878f156a06fc8968063253a545a036c0e301ad018e00e81bf060a000400e912d037e013436382811a8a1b142638613079241046d580170f1e00940b18ab5070246743278495042a0c6c2688355253e286a026c01d037e44b40268027078a017a014c0291491017e00087eb0fad016e0008d12809b1ba4680801d037e44b4013830b233a30640c8831e8053000400e80170f1e2b62013c001003a005c3c78b12804b000400e80170f1e2ad40df912d04e2545a00ec03718aa00940b6801d062605bc14180270d9a38ac64c8b0908ea54041eb4027800200dc62a802502da4894013878d05c1009e012803718aa00740b7831302da059c0138029103246842cf805e80530094013803718aa05b4912805b003a05bc18981670afa00a4a91804d00be1b3c35e85a125a6133c398873b1556) (ReplayFast.packedGroup 6 0x5c02385b12959011ea569233003a2efc1c49283170d0096000801d15522aac2d88355142a4a0c0008aa9215629a41c48afb177d00860238021012a1c7401480471932472c010813d00fa0054054804d004a039ca7682de804b00dc6518305165e00748c680430fb643842f1815100de009455188c717ee02ea073c0470e3a00a464c91cb168d02560738070808f025402680a9002a01f40239516812b0134054801500fa011c01b8017012a02ec48c8bbb170a0d2479b40e780fa00a402693171fde127c4c440df955616c4ae040bb994e3a52055ce7f147102565518a551d4602ac5e74047806e005c04a8ca3008e02ec52a8a9d14ee0e3c1b78364817702ec48c8781194e1a3c53440bb994600745dd837f179e18a467a8a4e808f2a8c53f84ef013e29ba010c0470e3a4a740108d4480fb000401b80a9156a3bcc0268aa1003a1c7400b807d14b62f3c1c7892f125222c45bb8a6d1a8629f404a8945148e0eac1a3836101be286204ac4ff1d6a00dc1818d97023e0f4c06b833d063e0704985407d800229b4000871d012a178c94e8a47002a00a464c91cb006e02a455a8ef3155201345508981008e092400e801701760e5c1ca80e714fa13bc4ff86db00f9039e00080a9156a00dc00b801d009a011c5508ef30e3a00a464c91cb012a178c94e80bb07120c146cb83d3063d02ee00083050f4a24bc45880bb00e10256000871d005232648e58305027a00dc0548ab51de60054554804d1542011c124801d002e1cf403787db253a4634523807114da02543d2892f116202ee6a18a7d00324c5204ac00107120e5c1ca90ab14fa025436d89fe812b00044c08815094e18a453e84ef00fa16e430f80bb11a501f631486792bf20edc17d884c80df00dc00b8d45017a0a0487083890d9205443d284631d9e161a023c0290e3a011c0378001012a1c7405487db0bc602840738865003a556c55a8a5b00fa2862073c0a1000202a401b8ca30b56011c04e80290e3a026413f8015009a0c0c6cb83d30a7e1adc39040a1a9e6015a04ac04700524142023c001002a013435b804680af0004a3040478e3a011c014803700ae429403c84912531015e38e80290d89011e38e8d450fb6015c023918d00521c7436283db0129011e02b871d1a8a1f6c0148047079e4e7c17591d7239609e436282f119a5011e38e87db16620284023856a814300a438e91cb23d61b1413c8095897a3812023c1192ab6011a02bc001002a013435b404780024b04518401580521c7401b80471932450c02b8b2f1a8a4afc00a929d1fce443202bc00100521c740238c9900fe450c28284630152007401b8dcb20fa1a94886823f18320e2402b8ab51de6023c76787a480af1c7401485051b961a9405494ad00521c740238c9900fe450c28280a9003a00dc00b8dcb0ce61a9483e910d047e30641c485b1177d011e014850508c61c7436380a9006e005c0238529059a07d403c90a5189619cc352823f00ae03143c0891917760c0c3208ca30142025478a40c5800200dc55a8a5b1de6023c7678bce80af35148e5910b0fb5011e00080290a0a02a40268037002e44345bd83ff098a19cc2258057156a2a8452d8ef314da2f3c49788b11a86011c53e405780ae1e0448c8bbb006e4a0c6a48ca3179e4b6c5278a4d1b4e027a02bc037002e2a8c5378e7f12322e540988047a5063522014c0370dd6011c01486fd0eaa409c5bd8529169100a602386cf0152013401b80170052015c06a8b1d01aa39342d8892f16422fdc1aa80c481ab000400e8ab514b63bcc50c8bb300fb0e3c6144057800200dc00b804d01521b3c023802900ae0c9c00e812b00fa260455a8aa114b62aa47798a8b176639341c7862909ea4aac6b0892f125220949a688b903a20c047358f01019f041c21c87f7107101f603e8e4d125e02365fb878106de2a7473f8a6880fb2a8c5468f151556329c27a807c80af015c06a8a5d151a13d404640578002007455a8aa115523bcc54589450c5213d46e440298002011c68086eb0dd21b3c054804d003a1c7401b801700ae033c55a8aa114b62aa4726838f0c5224a45bb8029128a291c5f183ab09de0d8453e80df9fde09aca5340cf806e005c06780d515462aac06f8149080e3fba06fca5d14fe13bc04640cf823233fc01b886501de343418187d10a521b34852856b18da472a02bc00101524d0c0008037002e01343678047019e01c468081790e7a39342d8892f126624d44588bf71b5e201c06f89811542296c5548a19071e075c18183eb1a9229f4310862709de27fc4a680570bce084c2dc88a705ba207206fc355142a329c50940cf8e3a0ea43ed860f0c1a09fc67b8070818b329c50a40ad8e06035a055c92f17ee033a023cd010d9e013438e8037002e02ac0238b2f027a02b43aa80c5002a0352062c0470e3a340405680ab0152545a023c0ab0d9e02a40268037002e011c062951701ab0334067c3491482329c52140c5808e02ac36780a9009a1c7401b801706164a741e28d931ff2178c3aa80c501aa037c726892f187a2fdc19e80f91e02033a06fc0a92a562aaa06ac0d515462a345558133226d03560668e4d125e30f473580cf950a329c80240cda5562462062c3c5061648ec19e404781561b3c054871d006e005c83080c50cd2409c2178b4d008e463491487db038e)) (q (ReplayFast.packedGroup 6 0x186110825280bb018402e41e18cf60782012c7770049039e2e180e684cf111c16341bf803a06fa03fcc9900fd060e291818284cb15f42ef425d8afa176a12dc57d1a7109662be847882eb15f40ba40178b4e005a129c5a1002d092e2d1801682df05bc00b42478b1e005a122c5cb002d090e2e78016847b174c00b42398b2e005a0b3c167002d05b60b68016846f164c00b42278b9a005a112c5d1002d088e3038016844311d400b421f8c06005a10ec477002d084e2378016840340c400b41f78a0e005a0f9c501002d07b63cd801d0f4900ae0158b04810f16dc04341e78cea375205fc5c1017d017602e824a83c3003c12d40258ee200920efc793054d07762db8d9a83b316c42a241c98f260dd201cc4ef007104c62be8130838f0c2c6dc41bf967e020a0ded38d010506ee883804c80db472c0364047808e03a20dcc6ab108100de01b8514835f19fc2794187866e061a0d3c3cd035d067e33b908e831f03b411041858f260e320c1cd8d030905e60178ab2805b00b4426417180f2530a0b4c31105b1059627f8ce282c71c8c80b416195a203120adc23d0109056619a823082a748c4063414d858603a20a5cfa901050526a9180a882870fbc00e413f82322c5c8e5813e8283169400b413f846a4a3c1a080ed088e4b7416b856a827b16a400b40b58d06098c21b8917187241a47f187130e2a02d209dc7950f8904e600e8ab1186202a209bc5bd1f9901b6a21806c800300045d9413380022f8a097c00105c104b6000894480ab000402a412780024492092c001069d048e00084da824300040c7411d800211aa08dc0012b41045e000945e822700047cd4111800223aa087c00129f504260008ade820b00049bf41038002497a07fc0011fb503f60008c6681f700042ba40eb800228c2074c0011301035600087e8818f000452340c580022aba060c0010fc902a60008ab4814f00043f54095800229b2047c0010af102160008a8a8107000453e407d80022862034c0010d7101660008aa8809b0004550403580021aea00fc001157d00560008015156a29f42de800d0462007400f85e30bd2005c28380350e0e4894892816d0b52168c23786c306ce3f2201ac001003a003455a8a7d002a007c11885e9002e141c2fa85f30bc616f44c08035125e24a44588b77009a296c89283af071e01a40a88bcd0b522e9c2d1805908de4a0c1b381e100f605e403e89c905621c5415d804315520d844a2812111c501f65f489d902b602dc28d40698002296c283836319ee251202cc5070b522e9c2d1846f25060d9c03d870302ca510c08f8070809b141c18282450ea60d9c02c85a908de565c8ce804c80b3059c02c816e809b2f340da8ba700d2010a01ac001001a08c42f480170bc6005455a8a7d0b7a260400e8bcf0f4a0abc1ca8305048a1d4c15c8367154236a44f882b1006a010c70d816d010a01a200fc00114fa16f400682311bf20abc00f8e6124c5007e0008a7d0b7a24ec4a08bbb1b5e1e941f28620802b000455a8a7d0b7a00341188981003a1cf45458bb309da039c6fc82af002a005c0108395003e01dc23d846f138a42f45548fcb005224f449d89e911622eec16a9116805339bc160881c804313b42de87a51ac224bc49481d703a222c461e8b8b17ca146c2a68fdf18860b04488401f800216f44c083952b2e0ea43e28f9f127a25044588daf222e030430f8453095616e200ac4ed0b7a0034118873d04d239bc3e2801513ce24a44678cdf0f49005600085bd001a08c46fc82af0e7a09a46218a4706161f141d48bb10e0e3984276898106ea26c44158aa103061b943d2807f21d9003602680a9002a008400f80290f763d9c01b8ca3003a005c39e8047001a01f2023c02f12ea25e44b4896d0cee4882006c00d14f23c2c5398b0d010629da006c0471e4617942f3809f150e19dc6538bbf1bb624644908397072a10540068daf0b7236ea023c35516062344310861f07ca1e944978929030622c443f88292652160463880c107e23032014c001006e328c5508aa915162ecc53e8cf914d900962c085890362385200fc015004200a4054804d0e3a007c28194ed008e009203ec0a71555011e01b8cf709920d24097402580021b1423984630046007401b8017156a2a845548a8b011e0314779862909ea231c452807f231a209449982f719a1007e01b8017009a02a400a8021004a00a400e871d0e7a4a0c023807d003e03cc25c90ab15960dbc1c481fd0f02246448b8bfd187202545df80a7aa56031a04ac0370b56029c29f8f23080e2e0200fc037002e1c74054804d0052008400a802500fa02542d8801e812b007458e809506aa283a04ac4f50bca0d544aa8a130c52020e65380bf12323de4955407d80024a0c00e8ab515162ecc779807d143203540eb8c991ac2024c654407d800242ac53683891cba44e2023c001006e005c0128513003a011c55a8aa115162ecc5188ef3000213d4314898100fa02cc0378c991172020c52d407d89ea02fc03e80e7138a2fd404a8439226e22e461e8bbb117e234c5e785851356056204ac815110a19ec27a89e10fea08748cb8417012a3fa463f8b6481cf0e5c0ea8d60817f1b6c955912911a23faa04ac9e1102a16e4442861f082e2684469407da15e2ba44a3406f9e0213d405f8fd70ef222942c24047806e) (q (ReplayFast.packedGroup 6 0x1b7a12ad07d169907560ea85b31005093e23686c4844f084c00b816f82de05b491241c38d4a08bc3364193833a064c0dbc53f20ae005a0c8d0570d9505d633b8aa481ef13d43c98baf0bf20ea490c858481af299c54291391539026604c828e8167365c1e98322811f13fc98a401b8606081c113400b8526002c00d80d72ab602cc2ea808f059211fa06bc0b30baa002c18187ff01e636fc07b82f5040e14fc20e955901ae06dc0a28255031d03de05985d500364c5c005841b04fe267407b930728fe0d4c5138a210bde0f9a083c1f3241e40f419f833b01f20ea47808b69108a2a9453889211cfd03de00583030efa002c059841b06061ffc03c92490f3e006c03b81f3241e0cfc19d80f907522da40978b3115f247aa059c01b00160c0c84b8dbf063e0c7407a807b0422556a00dc00b049e0c0c0c880f901ee1ffc6df82a90036492419f401b81ee03cc0058dbf0ffe0aa46a78e17010a0e9484b827f0256093c0c880f906060c9c12482f5040e0d6429f886b083a20cc05980d7020e06940ba801a81ef002c03e835101d60bd412f8d4f06060bdc18f853b073a0abc07b80030386023a17bc00b00fa0d44075824f032203e4181833f045a30ba156c30305ed03de11883af01ee0a4c04240f784620254005824f032203e41a880eb17e6016407b801a849f0ab403e835101d654f410a962901ea3b9484b419180160c0c0c8824f01d60bde3be82f589fe05dc67d82c9845a0c32127d307018a04940018095009a002c181824906a200d403e87ff01e636fc1548219038609c4042805909ea10dc31490a90a9e093c45e84e11cbd0646005830303223524042429389fe33dc005425f8746579a113c22d06be0cfc12f81c505920f520e1c4ff06064e6c18f82a9073a425c1d28d4f1c2e14ec29f807d083a0d440758de1137e047c7a2817501ad0646118800b00360c0c5b483a9075e0abc1ce8beb063e0c740c8840f2485006e2a1801b01e601f41a880eb01e607cc113808f0212415c149801720ba17745bc401b83e6089c2a1800b06060c7c29f909720ae128400b82530386499c362400b80e20bd407980a1262633ec17b83191a9e14fc82b801b018e0214157800b07560c4c118830916d24cdc00b43138036002c03880a1262602540428cfb01e60c646a7853f080e0c3c17a8003260e3c040b08125117a30f46f48b9f11a6379418b8058803701c4050931305ee0bd4188801a801701c40508cfb01e60c646a7853f0016425c20e928301f20c8410380d702a20e24989830f05ee0bd40638085012a04b4157832b061208c400193070f2e05840928363062a21ca005c0f905ea01c4050931319f603cc18c8d4f0a7e415c18782f721564a0c1fc8309062608c402680c7010a0254001832d09ea002c0c6805886330e8c9884317812a138400189490c4a16ac8f2853f0d9e415c282431589c22dbc6d789490c4a16ac0e6853f028a101c2bd431381f20c2400dc07101424c4c18782f501560d2448b8a4b1872006a184c07101424c4c17b82f5062201c417b80a126260214157879521662e34184431181560d2448b8a3d146e2e2c859430f92ae0002184c7bb00e20bdc0508cfb262603cc17a80ab018e0004621893b10de0abc18493111a9e1edc3dc86e701a90c261c490970fe617540a8853f083a4a0c190820701ad0bde1ce918081570d240558a4085eb01c448980a085e3068c05442eda50649ac04942e984261b2a171c5b71e8d0b8660886fa82df059c16f8edf02dd0b7e10e86c485bb36a45748c9e85b3112433442d7a48a005a104c209045e0622094c71102510b2e39782ca852b0a5436242d58d8a0f6c14ac21300f500b631b863f0c5a0a5401642d389ae1c3c6c08524859f02a404a80c5000223da166c6290e123d0a0d1c4ef0f0216b463b40e382ce0af40d1820101c6087400b42cb84421b12163c78f0b623802162c21304a50b0e3f68afc8577059c00b42b982de092a159c58120461882140cfef08424a0c27f856f1fde46ac24f8265279e0654107806c847f466c2cd416385161a747c781630e46083c11f82812412260a158c16f002d0ab620d850a85573394699402997162f9401442a78eee1dc42f4918b0f810a8e7378bef13910a861ce91e117b9087e111821f00850a6e181886504d2343408c8d2306290a4e129940d002d09fe185839d215505e61818919122e2e5461c8cbf0a9a036407c939b067e051412a849c82230264088409d81b605e204cc099013a0c0c39a827f0ef904461498110852f0d5450b42938d9e0a3e67f8303051e1e643e79144851f351418187db253a2cc467b91eb23961b141b9827908d201ec9e7958e822335140068303051e1ccc088428f9662451402142818e6e0a045784289901228bc34d8a6a850312fc145869d278a3812040c30d01a20cfa03fc6cf0e5a003403a8d93078a01fc5ee80a680eb1cb43638505001a0c0c00186fd014e1df4201807516620964040941480eb1cb436385050606131c959846913864524ac7864100ea34fa0e8c4ab09ea10fc445888f113a20ec0838fd71e5e160a01dc4e110f200ec95781d10501094621e888b111e1fc412881348503207457e8caa81231f7c21980911a8909f62d6809e84ef472c29a918d1c8500ee27086251ed600ea138c23b15ad09a668682d310c9) (ReplayFast.packedGroup 6 0x563c7c980ba800f01dc01d804b026a0abc193804d04621cf4005830303c2016431480cf00f211ec00383af027625046d7893d00b21e5404180e9010a044c2768f9f18823f2c18082ff0872004445584e3191e18940eb809c819f0c0c0038000813b04ec49e8c3d00b21e5404180e9010a044c2768f9f0a9a0c0417f80ce80f301dc118803b0096078409a82af075e04ec4a08daf06061b9c84b958f0b5608f4675807b00fa0c74105821d214d013e01d86e7037a00ec373816f24ba0af4100804f00f241445f84079a4ba0e0c13d80bb0f71013e373816f24ba035409e827b043a14c2025c077018e043c026823100761b9c02581cb00b20abc3148795014201c4027822504261ee41c480790f8a09b449d84eb05ad01e62f1800103ee068a027c0e30dce425cac7823d00f60bbc18c82112b36013c0729289043a3af4130407780ee2a9401d809d03c22ab4314815902861e0203bc03b013a04d40058077280e04d41d781e114ae19dc653891f122e2cd461c8355141203dca3e95aa80ef07e4328803b013a0d4c1aa80790f2a01dc51581e9142501de18180e30ca200ec3738ca7122e2e2c019870705be01dc11e82250f5e01ec18e82110416556a03cc1350dce29545108a09194e158c48b821300f22e2c2f18d0f0f9107e601d809d026a078452b879506a60d545168a1503d3158c03c85e318b64d1a03cc213044a1b9c03b8141244a07049f64077ab1e01dc03c41e18dce1c6c362821319ee08dcac741358dce05bc09a81bd844a084c11391a1040104d6835830b24ba0af41c0838504020f0c13d804300f6088411e82ba81ab068c12580bb847a01ea04ed4790076072c04e8795282d0276025803b03963a545678919122e2e2c765800b0076012c0e581bd1e4e3a54a0b948706521b9c2f185ef2ad20a8c04e870705be4a0c2f985f5026a223c46184eb0346425cac7823d00f60d24520895d0176276448f8b3501aa50c450f40d583c207fc8f1409d90561dd43bb82f906020bfc7bb8a4112ba1fc40fb80bb0cee10340d189190316563c5ca809d01a9072e373816f073a2de48fb823d044a55ca025c03b0dce1c6c1658c0f05be1b1c1099283212e563c11e824704720a5416a8279053a09d41e8832300860394a28804b0395079e2dd88cc839316b42f48793175e07240c28be90186234494640c389de2e5406141a189de2ebc2d68d1482fb30cc51d409d8b5608f411285190a3601ec143809c8287247c59a891900162a04552803b28fe0d541a48a1d14961c9c556867701ee3d9c1c98db481ef07dc02e8269043d03565ca88c3060207e2061c8bf0a3617c4846405d9a1a046410d88710ad500ee06a80130076068402c81430016020c06280e9025e013400f829f01ee1e4c2d684ef0f820b3449e893b127e0a9c0618ac31162345c0f388bf1bd209cc49c851f0b0224ac02e81e9066e05f41f9898c81ef0a7c01d804d034201640a1800b0106031409780f7055e0ebc0198897127a24fc4a08ac31c3a37a46d78847012903de06a80f6853f035409785e901c5068e11282c48343035400981a28287035438381a10285068e0a1803b009a002c04180d501c6068c01d812f01aa038c2f48bb10f8e021418d82ae828700ec097804d0016020c06a80e30286068e49e88b1164602520a1c0e30bd2050c062870900b21c1c61980c719ee0c0c0d1825b0f8a23641d482af258639ec1a682191fa5068e8e5823b197619ac2af8bf3006900ee06a80130075068637687b316da068436386c5053e2d0403d40f7a64608f4112925d1cf900ee01d801f01aa04bc00580e301ee3fb46b240f7a22a16ac0a18781122e24845c58daf1f56068a01dc0d500260bdc097803b00660d4407b831b14a903de01d80f706290d46097803b062a035407b8a851762038a07bc0d5025e1a246b280e2807700ec18a80d5025e1c1c38780f706a2068e3c08919117e44540a180e30b5639bc46c85e9034642341fd81de81ef0d5c07b870706920354097913101c6236451b43578f02054e1a48152869f2f4c4b640f7923222fc09780d5069228f48598a37222a038c1ce85ab01ed038e88a823d044a425c73e403b81aa04bc005803b2aaa0c6c53985ef069d00ee005814b14ee0c54097803b069228ec1a98a25027e4f1a01dca730f0217bc48f89211ffa37a46d78a4f14c21c1c71f85ef0e221c3c4b48d1b17f200ec2d581cd03ae0a5450683a101c50c5617b812f062a00cc52c831b06ad0d660fb8d3286af04bc06a81ad069f050c3e04315801629ec383834f012e24645ca8161192229ac0fb83150d9e0b7c8684315972a2ff454f889901b20c521a7c707001606b45448161069e0d463398c1b189d0d3e3838a7b0f02245c61c9029085e19c411a8434869b0e743da434b8d4a028a1a0d1fb01410ce61a48a390d1e290219bc7930bf612c42c0433586a201f203ccaf9052a01e4ac74331868e031a196c21309490cae1a880ea86370c141ce8509172644c48e582831c610c5e94180c923fd0c5667b91cb0476378401a866a86271eb418f430d89da0cc2184c9f915fa1d1217bc93d17ee025a164c4ef0b690ae69618bf3038a1da214acaf905290a4e4e98128851f080415c425f955a536462440ed804603b40019137223210bc07c852f04bd09fe3ef8bc31c1627ac94d425f8476))))) (q (q (q (ReplayFast.packedGroup 6 0x744e4812910b6422204cc01d08990086003801d046202a400080210109024600e8715292d023600e8601268e06cc70f407982ce34040b740778f022c0c48c406184a60874147401d800e0072027c1f7043e0184125816d008500ee0fb821d04ce101201cc9d30c6d00de2778e808027124c12c400b856e2b4a003c007007600dc00586ed0131002e0508013000e0034062803700721bb40278059018e0abc1d580030f2e04b400580830b5a13bc10a8f8d012a4ea420384e10d961b1428c826b0e0e22b44598b9516ee37a44688361183e43ba027c037000e002c376804a807300dc003803b073a0c1437682770ef900de01d80070006002c009808309de01342d68037060602440d38111003e016467f80990f5a0c0c18f804f195d00de00380030016004c04185ad009a13bc01c8059006e0abc09687972bf2025201bc0a1007200dc03840398026001c0058083007600e40508249001a031400185ad009a02540908125164613846ee88b3172a22c45cf88d11b0e1184313842f21d206343698463091d00ee00580130106001c001808500760164006808d018900ee003800d000e00ec03f80130016020c0428001000616b403c809d01d6031417280950d3201da04ed53d0082036404a89ad00b101e6009800b010601340428007000616b4000807900b233e404a407980f200ee0098085000e000c00580830076003437680c500960164046c951012901de4028948806f001c001800b073a0c1401b815f1efa0c7c18e86cf0f32326c12e8207049e039201bc01300b2013400380030016020c2d684ef073a0c1401b831f063a007c027c0d903fa146c5cd8b548077004c02680950026001c001800b010616b427780c7010a0004679807d19f23d5c02c84e1018a1f7c1e5827e806f156c0034013800e000c005801300760c0c00686ed0efa026412d804f00ea439401b8069041900de1ce8037038d01d6a9e8215004e032a027c09906061cb403a8505253a0e742638e830c2500ee0038003007613bc009804f041a19cc2d68ddb080e3e3410a80a0809f004c1ce8305158d012e396850505161b1c27c910d07fe4ea418b907c8027001c001800b001a012c181801314ee13bc04b85ad12322e5428d80d9013a002c003800d0096004c53b8097124236bc00185ad09de3fe454280790bca200c0468c248027012c1818007001a000c027807709de025c48c8b950a360364009809d99fe0c4c04c401380ee001c00184ef009e00340258097123224846d78917123e2cd46f48013064e3fe403c801f013a02f42778797269a13645ca8519081a146c5b082c9187222fc04f894d017618a449388c306021fc44e4819b057e0c240ea8250817b13bc48c8b950a3624846d78917187229442f288031e6a07340bc8a0881772a1c2f291372232374c79a81d0813b24846d781ad15120a5c310808d839a05e203cc013000e01e437e4077809e012c0098303000e003400187bb001629ec0a58a4f0f02246448b8921117e36bc046807719fd023626c8c390f2e25a47b38a73269a179489b8c1d0c3e16040ab84df07e6076a027c007000616b40274079800e3fe400983030006002c3968cf700ea096c3d686f515f20a14366840301a21c0c5f98e2c809f012c1818da70016001c001804b0b6616ac88a8303009e01de0d38111013229e40cf87ad2495013e02580130016293c003800d02961e0448b80030f2e4d3461c891f166a246453d896914e6179489b9119009e29e45868b3916d610e4461810106020b0a027c003223203e489b842f060633dc0768075031a2fcc20190fd01961eb4191404ba20e002c025938d000e000c277809f0351012e01d80070b5a000a01dc00b271900e61ce830502be1e6490b80bd2376010c3be803915f209da01cc305073a1df474c91cb03de135415e40138606001c005839d078a00dc15040078072004c003800b009e020c27782310f2616b42f4803b00960abc10688d91d7a24ec2318bec8073013c02680070016013c04184ef04621e4c2d685e900960abc46c8cfd127a24ec4a08039116222fc6d7851b0a323c4c846858119d6103405b84a908ca038441888a28097001c005804f010613bc2d6823100960c0c1ce89b3115a2182027c0070076002c0278a8109de16b4a3f8ae1154a027c538404f86a6012c003803b0e7a002c02784ef0f2617a42d68077075e236467e9347034224ec2418457117e16041f884a908ca2bfc27140778b5a17a4277879300ee24f449d8941116222fc6d781e70a3614642c0908d129a187c1f888a10be101de2d685e909de1e4c0c28baf05821f040e483df098212d4159404f8dce013c5128ae10e4e29dc6538a78809f245c5c58919117e1e4c5d788d90752293c5bc8bdd0b5605441aa8c1d05a22832025c04b00762b84050404b800e00ec373800b00961e5c03b82310106013406385e90b5a2364277826d009e24ea03bd479271a13bc3cb8349148227942f485ad11b2290c6ca893a809f22fc07e90090b01012e003800b009608c404180c7055e16b42778c33073a0c14199893c8097505ca3c804b060a00ec3738b79000e002c64d825d092a42f4027808d1279013e3c9817d29f2279412f404ba8f217a4003c03b0016001c02781350095013e003803b0016013c025c6e70026083475e82132752) (ReplayFast.packedGroup 6 0x8140798303246606544c881f3004642da04cd55b06060c2c480859b04d2219401182f31a4604342d88099047e0c7433981b987120b0a04cd2330131043608c81f72265037e06f81590296082c1aa810d02ce06e409d82e5057506e606f835502de056418182691a1a219458b814304360f548e5868304c60bac48f842f166a1d049928110821b05bc0a58303064e327404d8c5b0169037e06f81c1021a06e40ba41c18382327462d81958f02246448f891712422fdc5dd8b35171636bc0ca92c71b7d037e0e0820d01be06e6b14953d040a06740dc40df98b602663c08919123e245c4908bfd17762cd45c58daf1856037c12182c12b8e1b7436d88c901220262106c1c10606026c1aa8a1d03b228220e0c21103820434570817585be24bc4948c3d171605d4106935b0cee194c91e42df867a19dcae3410d8f0224645dd833d0582043457095c6821b1e0448c8bbb05ae2e541a789211b5e245c5c5891f166a18a436e86db0122043404cc09906bd0b0652f82c1179d070610881c115c20d5450a8a09142628341c78677069906561aa82f9032a28720e0c1f704d2219408c821f07aa15ac0e0837d0279084664e83e103260d5450a8a1d1412284c50783af0cee17bc180419385ea36fc3ff8205059608440c9807a85a31e0448c8917172a30e41a7807714f229cc9138a60832b262c5dd898f142a255450982d10a1d047e09e8253032a3b4a00dc23517e604fc96e80510036047a0b1c6cf00fe058a121c37b020108ce3fd93da83f3030463084c28387141439686c7038613e483e910c82bb1bac680871b0d4a237c5b88df7252207e402191cb0e0605720e1c4ff1d6a33dc3638d2509f24b72057c8651a1a08ec05780e52765012638d81f30386340437580f5048614fc8a894a707f214a402441c387061c6c36286c705be41f494181c30092024c11983910a510e0e0fb871b19ee3ad469292dd2522087435284f916910e06368823c86ff080410390c286f716dc48d43798b6e2a0452792e114e50dd64be807714f50dce48c8bbb06ea0dca1bbc5b104b90dce1b98a6686eb245c61c8919177644e405c4373921629aa098c13102850dc618187ff1b7e03cc10782cb234a05dc1b7c53f084255621b4c0771419051e33986850cfa051a1b3cfed2aa90d9621186ef2226193c10a8068869f0d3c4b4436383ee33da148c70905210d862468b0a86bf0b5c11c89f1090d0cf6ad395c082eb05d455642f997fa30ac5dd8a5714be295450480912ae255e416882c903ae27c440e82f8861724043ff4115809a1b44003405f878a0c2c19e805f022a1e620e6c62921920734494435d93ea3aa21a8cb0701090d362de82c286971b5c26e8260834724f40d143378966021a199c3a906010a4636c8745052203f20bdc2cf223205ec401419b8b6e0404494887f033502d6123813b02b2050c04680b4845b08b45bf40999776263c4c5809886530f0c8a243238e0e24a4362887f08c6063218dc157166d0086010808286331c6c2274317848601ea18ac243048a01ea189c043088a4b3a0d8c1b1031904765eb9217231a45c408e40c38d9e02ee38d91430d8a02ec73a834a803b0074061430d803a0ef2171c01d05c50c2600e830c8053007401442d3803a0b4a167c01d1839001e00382ce85e3001c1784281800e0a02132c00704c904e60038138860300749a342ff800e40b200ac0070029039e00e80e6817f007405f406f803a01ba06fc00701bd017e003805e80b7001c02d42f9803a122217bc01d0c9104c600381308267007409942ef803a13da05cc00701710b96003952a8057007401542d7803a2692086c01d02190b4600e88ba859b007464542cb800e47c2164c01d1cdd04de00e8136858b001c4e342c3803a2efa160c0071b9d0afe00e8fe0857700747cf42b3803a379a153c01d24f907c600381f0854700743f742a1800e420214fc0070c85049e0038126853b007497b4297800e46e214ac01d13ad0a3e00e8d66850f001c4b74285800e4f5213fc0071e6d09e60038c4c84ef001c7f24275803a521a058c01d016106fe00381be823b001c08e4149800e0522139c007194909b600386e084cf00747304261803a586212fc01d1c69097600e90a284b3001c3de4251803a3102127c0072ab9091e0039358847b001ca6a4063800e018a082c007020908e60039490846f001c9d04225800e3832110c01d26e1083600393e48417001ca014205800e4df20ffc01d1edd07f600e8e5283f3001c8b641e9803a487a0f3c01d1e31078600e8be483b7007470041d5803a257a018c01d0061074600e8fca839b007441141cb803a3b2a0e4c01d1bf506f600e8e228367007460b41ad803a30b20d3c0071309068e00e87c0834300743e1419b803a16120c6c01d0b01061600e836282fb00743e240c1800e03020bcc007149102a600380a8814f001c053416f800e286a0b3c00714fd057e0038ab082b3001c555414b800e2ae20a1c00714dd04ee0038a8c826b001c2f04129803a0da2090c01d06c1044e00383a68223001c5514101803a1e8207ec01d0f4503b600e87a681c7001c51940d5848a1ba411340cf843e032e110813c817b0b2c42740bb81761d82051c6cf0e361b1c3628e75040a028a05dce750d89027e00e8c39171613d42fc8bb117ca322c16084c0813b)) (q (ReplayFast.packedGroup 6 0x4c940fc86f92abd02460488005060a00fc99294f3000a0c14992873d0256557c37c80b105a236fc1c484d10b560b0a058c005060a24042d880b081230014056807784022e4a01fc03f042200fc39e812b000a03044ce80bb019a16c404c80770d9e024454040cd807e53cc065c0f3133a001418287ff1b7e26443cf838903de0b0c07781070b561b3c0c8853e817700fca3f80cb007e2674a3f800500d602b410040b58382289a01fc0bb02960444066812b000a050c347803f07520a7c1d88ea110ca02d205dc0cd0e7a04ac002830501762a9453885b10d1e0b0c03b838921562a0205dc0fb0672033407d810d0b62030439e812b000a026403b86cf012302ec048410d800a0c148558389067203da07dc0cd0e7a04ac00280fb01da04342d8807701222a02086c0ed1b7e0e2407bc5b1058501de2778076819b03340888179028639fc48f8b350d1e052c0958005064e03ec05a80f702b103ee3528ea1030e2fca066c0cd28f2032e00280ad06720142056c079019501463c089171716001403c8305040201448fb81b517d60ea45f883d71d5204f40e287070159037e19c80ee819b001406680ed0f02246448f8b95166a037c5528727204a03dc12640ed800a0c143398c5b1d4208d460540df800a1c9c62d806b0402035e103816880d7001403c906b00d5024662d878112322ff461589171716247c59a8bbb14ee29845868a792af236a429582c90122267c4f880e6819b33ec6df80d5233902b610e86c1015a0b52065c283057a467437482e880d70144002807917d60ea41e183010086178c0654051800a0e248ce82c30dd216ac1134005800a556c0388303019a0854a9e9629049e067408982a5045a01d43be402786aa05ba002c02700d60a2401380d700a20334a7980030422356c2db83030586037c1c48217041e001430c40d7804e53cc6b480cc804f03340288003042a244c06b802702f2059c0af81432a7a093c277869501b213a2013c0d7019a244c10a8027271a058406f86950351037e02880030b6e0b0c3c0838912320c945ca88ae804f033410a8913060658a412782050c9e1094013877c81af0334489821500a2000c64e86ab184e05e45878ac90d9e55442038389271a16dc076892f11624132066c0cd00d6313c1088051000637f41bb40cd819a05e40358194819b0144001806b055a025c48c8b9517760ddc07d40779bb600bc03b4005800a152a058c1b9063902be277827c813303343c04093803e1e0448b8c3901ae024c1638aa68127007c1b9878080d700340284053871203ba028c0df00a2556ca3f94f30422014c21a8d5b00d6024c14480af0132491a057c303015d02662768781029a246448b8bbb171630e415182cd08b1024e028949e80d70144a79806b00a6356c06f8435042251fcabd81470e12024c9238781051e053448c891f122e17fc5dd8de9171602c4148835c81270144108809929e501ae02894f328fe556c06f806b0536037c028947f00d6313c029821129e6491c3c08919122e2eec5c58c3904ba0de467b830309d6080411d833b067e0bcc8bb80f9191232ea035c21106a626ea029c05129e6556c07987ff1b7e0aa41658113033201ac93c805302ee0512035c0512ab653cc07983030422037c4c8803504e20432028c06b00e20c0c028814f2a7a58a4102819d23461094197405180d601c40a782152a7a58a4127922301ea01440498c870225053e03580710606037c055823525862fcc1799177038a006c848844b259d02ae1aa82a080d7053ca3c817900d602ac0dd82150d420a2c29686cf03061c1c13a815d127506ee0a7817901be06560b0815303761b44077834904fd02ae0a794790486053c055947880d7053ca3c80df02c20d245218709147201ac13a414f829e04fc15c41938ffe36fc16592f0829f037c0c9814f042a54f412780d9102e193c20380df025e1e0448c8917172a2e2c1b38521047208dca208224829f064c06f801f05fe04bc3c083af1232247c48b830117762cd45c585e3029e08820c9c303064e04ac06f809b1226049409780b5032a064a0a3c1472571053e06f812f06063d841d481a1175e09640fb805d80ba54c2016c09712322eec5fe801f154e2a7405884130da200b407740fd852e29c2077c781177a03f206fc0ef02f251e4a7980df0182053c18782430622072c145893b0d9e05765dd82d6829f53cc038871b02631a949488df7250603940988205063d04c6352813102ba1d82098c2d909c9042624d8499021103ee098811081df037c10d87272ab60c0c131869d278a014c0fc86fb05c203bc0a78d6901f5098e10d80df0e4e0844923947f2ab60c0c10580f31b7e1ffc4c882050596008c11d8107084e042210dc30301be05d4aad80af9ec209a468682f31a4608ec8e58119178202ba0bad2c317e6006c179917681bf037ca3c821b02f251e479394f3061e072c180893b0ce62eec121817521420b5a121c07129e6244c188421b82f202ac121821a82f30d240bc424395c253ca10dc34904fe290c52082770cee0b0a055c07129e6244c04d856f1fde4a0c1fc8dc70bc6072c49e8bf7015508363c0891917fa30ac1aa836881bf037c106821186a6038a106c0df28fe0264923810d04170d4c0e0ccf114490436aad8371021905161b78144821b556c6df87ff0596) (ReplayFast.packedGroup 6 0x10e11a8005060a005c5f992c3078642440408c690086042c967908329be41f469d8e4d0279013e027801700e1013e0078005060a08d463483291d32010a01fc2f51a6500de1828d490c82095465d40318e4e01c2017c0172ab5003e00b800f2ab500ae18281f301aa01e48ce91f70f3e02ca012c4ff060a035403c919d036a47dc027827b062d003e0078003004a13bc2db800506b61e041618ddb12320e5c1ca802f172a2eec45f90f10202122c03387fb1146210c0ff83f1066d009602e8062801f005c055805d00c21e0448c8b95000a1cf4031800f015a01ac0289024801f005c3c0891917fa30ac48f8b35117e2eec5ca8917000a0d6c01b85b721e243d401f836903d20e5428c810101b6122c0158b0b00ce1fec007829d0062228c4218087096e0092035c05d002e0dfc03593fc80c3005c03080aa80c7005c9e3406180c21cf402e801704190096232802480c3001400b807900e207dc182832920d6033c021405d802e0ab493b404183e60c1406b95e7063e018407a82ed00f610742368ed508a2101201fca87013e2ab2016c5fd077e05f200bc005060a00fc00b815f008205240168697219e038a020c01702f2005c108801700ba02bc0b380b50132005c02e804102b200fc0af81432116247c6f48c5104920c9c0018097029604ec04684cc80bb005c031806d00b9018e00b8111007e057c001814b012e04ec039828500c6247c48b81e1166a2e2c15382b3104221441088005060a092406b80b1046a026c6348313031d02c604c8327002e00fc16281591c8e067c0f182288133005c0588099015e059c10880b5aa7a036417840b18132001418283630196005c001814b007e091c09c40af802e244c1084099802e01b404c805d8422005c002803f00be052c0b380af027617e402e8138815f005c002803f00be052c088813f015e0a5a04cc0170006052c01f806d02ce04440af81a7012e04ec1428063122e2e2c15182b3054e207457e82870315025e1ac800480db005c10880910009017619992c28077450c8418e79008500b601f8816802f005c01d805d000a0c1401680990ce60d02016c05d005a01b400bc03f00ba054c01f8017007616c402e812b06ea076c883403b80ba00b400283050076433ca79406d8d9e0a2ca79403b80ba00fc01d806d020224bc5fb835680db00fc001812f002e01749b1823d28361a24036945d1bfe245c1878b8b03920534180830903a501b600281f7172500ee01f8003025e001400b802d060a1b3c05d914302da025c05881f7009e088c1b5813d0076084c8ce8135057a01b2058c017007e06fc02e8cf12499025e1c09362802f017400b94f2812705c418a81f3036d005e02e802d007e001418290cf19f642ac0928389233a02c416185ab0b6202ec109816d002d0176016803f014e001402e8093012e02e409780b5017a1a5c0ad8cf114f502f602e80bd0b620014016803f014e024c04b80b9025e0c143c082c31232245c4908389172a2e2c6d7831f175e325406c87bf21e2421205ec02d000a0c1405e80cb99ee0804107823b063a07ec1b6833a817b0014016809b0126017404b803f014e02e40978c4f0f0224645dd80bb120e082ca2e40bb8d9e02f204dc3c327d9025e01f8005060a34347b08119065208ec7cb83a9078a472c2b5812f0512178c1804093805a00fc0028305219e4b0c5f98c69046a025c1d483c50786245c0978043171606843838671088a035caac405d9ad200140168091007e029c6df839900ba02e4065409199f634ca02ec7ff17aa343409f823b0431014e18281f30ef900b604d802d29e5011e0ee80e0805b00b40298090805b014c04985b1005a00fc00f8781008e246448b8921177622fc61c8daf00b9024e04d94f30006024c01f8005060a08545d5955f0712205c5c980ef04021b3c9a2864e813700b401f8005014e02e409780530126026c1a980b481730f140d58d9327da499a04dc03f000a58a4a9e955f042a0e2440b80ef0d9e193c20f80d701c9024e01f812f00a600b41368cf104f1014e04d805329e5017601f800506b616c405c8e4d059e05ec0f685e509ea05fc4218299031a12043fd405381e600b401f8005060a244c029831f19f62b2c10386cf233a024c0848213048a0174196409b9b7e0e2404d80bb019a00146df839b071200fc14480692226037e36780ee819b00fc00f80f6817700146df919d01e6000c12281f30a7e108c065409b800a36fc8ce83890ffe03cc10a8de119f603b416185ab0b6214fc109805d883a0ac2016c05d29e60174016803f00d208fa02ec05d005a024601f8005060a2eac10a955f07120c8440b80ef0d9e193c9d4841f2342039202ec02d12260242016c03f014e0014016811d0b6200fc00f812f0bd20c041ec82c2805b026c01f801f000a0c14001826d0b7a1e04161891907122eec08086cf069209cc6868269005a09040fa816a805b092401f801f0006026c1368781122e2e2c48f8b35025e16f4161839703ee00141828f6104d203f41d4821f005a01740d0409b800a0c1404d80918616024201fc00d007d02c6002830521560e2406f4053800a0c148558c5b00a502460028305013653ca01fc005060a00fc9928211000a0c1401f932528fe00fc0028305264a024433993c50dca07e2048c03f01221a749e28005060a))) (q (q (ReplayFast.packedGroup 6 0x4c0508015001e001400b80110d9e016404a867f003e020c00980c7042a193c20393a90012000c2db86cb0d8a09ac38380272342498c0428437209a349c45685f716b630e46d2947313821972013c005001e004c06382af025a0e3c1d58bcf10ea0482004c005002a005c00780110d9e085432784070dae1b6402c80950cfe007c0418013018e08c40878709034224f449d88b11a2e2eec45f8e4503d2271440a8c7113aa20b400485b715da011c28f4009801a007c00886cf042a193c9d486c5299e50fc267801f2752004410a8013004e094c0a0877b00124e1c1904027802a001402c82310e1216ac24f919f024d009600a800f000a004400f808300260164118810f0e123fc470785b7055e00245a3401f800a004c02b80110026244c0384011801a005c002800f002a004c0638059009a041400f86d10c52000c01280830b6e0b8c0f3810105fa0bec2068415125e24c449480111a2e37a49ce887f114635f402a8465001e16dc27781b1250d00960128015001a003c0028105022a000a012c555001a00140078015002e0414001804d0da2007c00980c700b20abc09690c9071e0eac97f81cd125e24c4494825f1586345c6f48b7716aa35f409081e513a1004e0068025002600c402f8027005600cc0224027801a00940098031004e0182018c00f000a0abc00980030062020c8aa892f187a22c42db84ef00b2025401283030efa00cc042825b086e32fc2a780d901f215fa019c01320ce0092018c00d000a003c00a82af00b2025433f8025060619046a482ad041e0214075837100d210dc03e864b0c9a1b3c203845d1bde224a015c00d041e4b4408181888027003c00a80050056020c02c82310e12025433f802509c216f4583826100260212015c005046200ac157800f000a005404a805902e60d42015c015000a003c11880590e1200cc4a08daf012a138458380851a6e0d8a009c00f000a1b3c1b180130b6e049a014c005001e00540268083024616dc0f34025801a003c0028015020a000c02c804d0c521b4400f83270b62242c4978931126630f468b8de91b5e31440128085000200a46be9119135601bc0958910804b003400280a719fe041200ac00d000a0312006c005002a0094006869d0056000c391816315e210bc0188037008713fc020c7e30ef900de002800f010a000472d8e6a80630014012800d0d3a00c40638913068e01f2018cce519ed00ae0128043001b0014006807d06560014006807d06621c9c012400d801a003c0028231004a0304020802b0b6217a401880c70186325a018c041004a026c392803680570104018802a808300c40508005001e0abc0608031046204ac012832701fe028c7014031801e00141188025018201041828091230200c408783890002030c8254041800a003c01282af071e010449d8bbb170a0122020c00504620abc1d780c1004a06cc042817502621c1c13a4025801a0092017c00f071e0eb40aa8184805300140008ceb00f900960028015000a009401480590082021400282310bf2025401791390e0e30f40d14041800a009457080eb00520014140833480530104029800504620abc1d78029010a009402c8067006624f449d8d17177621bc002800f002e0e3c319873d15c203ac04a89a90eea2f3c4ad828d030a06041b04067804a1c1c017c0c10b3900a60128ae106c60282012c005004a00bc02c8005009a0014118873d000a003c00b80850bf213d405f85b103a2039c01483b30e2a034c406825112820e542dc94708053003c27a81d10b6217e405f8029255622e4468893b227226ac17b914c8053003c00b86dd090e271401488ce805f00bc020c005002900be017802b000a00bc012806700fa07cc1a380c720ba035418b81f301aa4674020406781e601e40494025800a003c033807d03ae00bc11880250b6217a400a81731b66031a033c005005e0c14012801501e6023c7f78031093e46741328fb120c50096002802f004a0052018c019011d00be0028059002a00bc0758335001e001407582af046207640f980f3006200047018df90d9e16ac29f811720ae429c3ff4031800a03ac1858116805f001400b800f04920abc11880c1075e0e3c02686290e7a00bc03e81d700e20f8404280010366380c6fc80e71282250c367848d0dba204c6d7880710c622a431283eb09a60b6c173876b01120adc339890f09c500be002800f002e0abc11881d9075e0e3c0268629012a19e416e802f010a00040d9843704a2380c073893b052a1ddc36e823310de0612017c005001e07cc1578231011e3fbc2d59057024e37e438385e3023d005e00280e8801f02a4002c02f001e00140338305219d003e00b8125001d005e00b803100cf019c0078673002e0c1a033cc5b001d018e006805a808b0114377919d2c52071c0cb879c808b34cc1e2830500ea43941a1804501a1018618283c51c861902013d19d07360d92007c00f002e009a007c061001e005caad8005042a430c5c94061801e005c002955b00e20854b14919f0712108c06f864e80bb082403b404f99ee080411d954e80871a7457086e501820c62004c3050402553c14180090456010c8ce919480871bbc174401386c634cc8e585350046032400991a0801f005c013802f002e003c3c089191776013c021807080a30c14103822f249d) (ReplayFast.packedGroup 5 0xf14050401f801a002402d801080270034002800900221cb400580eb006a19ac1a280c704ae372c93f40118026004200dc2ab001100660058073014100460028015001e0254008804d026e014c0414013800a00540078017002208c402686d1001603ac2f492ab1276004c01e80828027001411885e9060a099c3204011801a001400b800f002a08c402686d10016313c07582af0022020c04a8123002613bc2db9001005224bc49487750c5618b401e82b5158622c45bb85fb0bfa36647d3851f103a022c02a80b701ba271442e834b04de1efc0944013801a0054002800f002e0044041804d012a002c09182af04621b4462780eb002602140fe82d3056a17142e3838f1c06029415f4013801a0024005803503ee0102008c015001a003c002800b006a0abc118804d0da200440008e0280230024021800b80120064396800b0d42371474281831bee0fe469284248017003c00a8005009a0064001800b010613bc2db8022801700240068005001e005400880190e5a07c40928095009a000c3dd8013000e242c2708c5d0b623fbc498893300fa37a46d78627195613640e7800a80330024002800f002608c400c86a10516085474f8fb30036017483180d901ea43ec041401b801e00140048019042a1a841188013055e006c70787070a5a19a200dc00900323714350842102ca165200cc00d000a005400b800f0462004c124804d0032006c00f80c7004a020c27785b7200224bc4988929158622c46f48b8b10fe0c340168095024a048c7d38029013a147c3168849113a00e4101806503b9009600680050032006c18280131a92001a00fc009001e001400992c3046a00fc00f83a901063a640788084803700140078019009a006c04184ef0b6e005400780050106008e0de8094803700141578019009a08c4009801b018e04b40078015002e383c97f8e0302aa055c14982ee803700241818bf3258608d40e292cf05ea420c17983d500364e5c0c99094803f0024002811b25850066004801900a201da00cc015000a003c04a804d0462007c00c8137010500660078005018e0abc00981f31c064bfc2f18151049604f410e807100024a0c00c401f80122fcc96181c52106006c15c4013802a003c00480050d9e1b44145804c80231944004c0130142003c0028023000600941828009003e020c2db8101125e22c4008904d080e0cba012c015000a003c00b8059012a19fc004801f010616dc08089311bd231440d7892916ee13bc00980c7055e04b4013813325fe00bc0f5862f0635008e00a800f000a002400f808300260164118810f004a1c247f88e0f004616dc03b82ae8013)) (q (ReplayFast.packedGroup 3 0x7540098395072e006423d803b10261fec0d281df1086007449d4019800a000c008800b01d6557c19a4013800a003c00080830b6e001c04284f5046217e487a8323254900360068003060a004400d86410206553a000c009000a006404180110006013c063800704620254002800f002a021400081ad0b7a2af2003c0090016000c182801123fe553c11d80a0800700340028013003e000c00380090016004c12b80a0803f0024008801300161b3c03f81c30095004e00580a1000a003c00a8231055e02541c78013010600841b185e90811004e00a8005001e0254270823100e616c42f48cfc80230044005801f0026) (q (ReplayFast.packedGroup 1 0x8c42fc80030022003404180130d9e1bbc078819b233a0ea490c4013800a00540078009002e003400080830b6e000c003808509ea08c42fc835b012a) (ReplayFast.packedGroup 0 0x2c05080090002000c1e280628003002c0508005001e001c042800109ea))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471386 : (runProg 6 (evenMask 217) (s2471386,get4 s2471386 0) p2471386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h58 h59 h64 h90 h100 h112 h113 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z4013,Z858,Z858⟩,(R u65 Z1681 65),Z2401⟩,⟨⟨(R u7 Z287 7),Z3632,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1045 117),Z4122,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u6 Z1915 6),Z2654⟩,⟨⟨Z487,Z3827,Z487,Z487⟩,(R u57 Z1235 57),(R u121 Z2096 121),Z2796⟩,⟨⟨(R u6 Z642 6),Z3933,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1477 u125 125),Z2297,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4034,Z907,Z907⟩,Z1727,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z315,Z3666,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,(R (R (R u90 Z1319 90) u92 92) u122 122),(R (R Z2143 u44 44) u58 58),(R u117 Z2836 117)⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,(R Z2323 u125 125),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4070,Z947,Z947⟩,Z1772,Z2579⟩,⟨⟨(R u1 Z383 1),Z3724,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u71 Z1993 71),(R u117 Z2736 117)⟩,⟨⟨Z568,Z3885,Z568,Z568⟩,(R (R Z1373 u92 92) u123 123),(R Z2169 u122 122),Z2878⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1571,(R u48 Z2343 48),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3545,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z999 u92 92),(R Z4102 u100 100),(R Z999 u92 92),(R Z999 u92 92)⟩,(R Z1825 u44 44),Z2626⟩,⟨⟨(R Z442 u26 26),Z3778,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u32 Z1172 32),(R u48 Z2028 48),(R Z2777 u53 53)⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1450,Z2214,Z2906⟩,⟨⟨Z792,Z3993,Z792,Z792⟩,(R u32 Z1595 32),(R Z2381 u112 112),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z4018,Z875,Z875⟩,Z1695,Z2422⟩,⟨⟨(R u7 Z297 7),Z3642,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4128,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1923 6),Z2658⟩,⟨⟨Z496,Z3831,Z496,Z496⟩,(R u121 (R u90 Z1252 90) 121),(R u121 Z2104 121),Z2811⟩,⟨⟨(R u6 Z650 6),Z3937,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,Z2301,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z4039,Z919,Z919⟩,(R Z1743 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3690,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4155,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1962 7),Z2684⟩,⟨⟨Z526,Z3873,Z526,Z526⟩,(R u28 Z1325 28),Z2148,Z2840⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,(R Z2328 u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4075,Z951,Z951⟩,Z1789,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z402 65),Z3739,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),(R u71 Z2000 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z576 u92 92),Z3897,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 (R u28 Z1382 28) 32),(R (R Z2191 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3977,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,Z2354,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1003 u92 92),(R Z4107 u100 100),(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u117 Z1881 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u90 Z453 90),Z3786,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1190,(R (R Z2063 u100 100) u112 112),(R u117 Z2782 117)⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1454,(R Z2221 u123 123),Z2910⟩,⟨⟨(R u1 Z806 1),Z3997,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u28 Z1604 28) 32),(R u48 Z2385 48),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z882 90),Z4023,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1705,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3652,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4133,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u70 Z1935 70),Z2662⟩,⟨⟨Z503,Z3839,Z503,Z503⟩,(R u121 Z1260 121),Z2112,Z2815⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,Z2306,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3420,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z4045,Z929,Z929⟩,Z1748,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3710,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4163,Z1110,Z1110⟩,(R u7 Z1971 7),(R Z2694 u100 100)⟩,⟨⟨(R u28 Z530 28),Z3877,(R u28 Z530 28),(R u28 Z530 28)⟩,Z1334,Z2156,(R u117 Z2845 117)⟩,⟨⟨(R u7 Z701 7),Z3961,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1541 32),(R u48 Z2332 48),Z3204⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3501,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z963,Z4080,Z963,Z963⟩,(R Z1797 u100 100),Z2594⟩,⟨⟨(R u65 Z409 65),Z3759,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1152 71),Z2005,Z2764⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R u32 (R u28 Z1392 28) 32),(R (R Z2195 u44 44) u59 59),Z2891⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3981,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1582 u96 96),Z2363,Z3247⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3593,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4112 u100 100),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1889,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z460,Z3810,Z460,Z460⟩,(R Z1210 u96 96),(R u57 Z2072 57),(R u117 Z2786 117)⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1459,Z2259,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z824 65),Z4003,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),(R u48 Z2389 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4029,Z894,Z894⟩,Z1716,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3658,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1944 70),Z2666⟩,⟨⟨Z510,Z3859,Z510,Z510⟩,(R u90 Z1303 90),(R (R Z2138 u44 44) u58 58),(R Z2832 u53 53)⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1512 90),Z2313,(R Z3129 u53 53)⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨Z937,(R Z4065 u100 100),Z937,Z937⟩,Z1760,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3718,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4167,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1977 7),(R Z2698 u100 100)⟩,⟨⟨(R u28 Z539 28),Z3881,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1365,Z2165,Z2850⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,Z2336,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,Z4086,Z987,Z987⟩,(R Z1820 u44 44),Z2617⟩,⟨⟨Z421,Z3763,Z421,Z421⟩,Z1158,(R u48 Z2019 48),Z2768⟩,⟨⟨(R Z601 u5 5),Z3905,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u28 (R Z1399 u26 26) 28),Z2200,Z2899⟩,⟨⟨Z766,Z3987,Z766,Z766⟩,(R u32 (R u28 Z1588 28) 32),(R Z2376 u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1037 117),Z4117,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,(R u57 Z1229 57),(R u57 Z2080 57),Z2791⟩,⟨⟨Z633,Z3927,Z633,Z633⟩,Z1466,(R (R Z2274 u100 100) u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z835 65),Z4009,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1670 65),Z2394,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z866 u26 26),Z4014,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u65 Z1684 65),Z2419⟩,⟨⟨(R u7 Z294 7),Z3633,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u117 Z1048 117),Z4123,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u6 Z1918 6),Z2655⟩,⟨⟨Z490,Z3828,Z490,Z490⟩,(R u121 (R u90 Z1246 90) 121),(R u121 Z2098 121),Z2797⟩,⟨⟨(R u6 Z644 6),Z3934,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),Z2298,Z3095⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R Z4036 u100 100),Z911,Z911⟩,Z1736,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3670,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1951 70),Z2678⟩,⟨⟨Z521,Z3866,Z521,Z521⟩,(R (R u90 Z1320 90) u122 122),Z2144,Z2837⟩,⟨⟨Z682,Z3952,Z682,Z682⟩,(R u90 Z1525 90),(R Z2325 u125 125),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z4071,Z948,Z948⟩,Z1783,Z2580⟩,⟨⟨(R u1 Z385 1),Z3733,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1132,(R u71 Z1994 71),(R u117 Z2742 117)⟩,⟨⟨Z571,Z3886,Z571,Z571⟩,(R Z1374 u123 123),Z2170,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1572,(R u48 Z2345 48),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3546,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,(R Z4103 u100 100),Z1000,Z1000⟩,Z1852,Z2627⟩,⟨⟨Z448,Z3780,Z448,Z448⟩,(R u32 Z1178 32),Z2034,(R Z2778 u53 53)⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,Z1451,(R Z2217 u123 123),Z2907⟩,⟨⟨(R u1 Z795 1),Z3994,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u28 Z1598 28) 32),Z2382,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z876 90),(R Z4020 u100 100),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1696,Z2424⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4129,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u6 Z1924 6),Z2659⟩,⟨⟨Z498,Z3833,Z498,Z498⟩,(R u121 Z1255 121),(R u121 Z2106 121),Z2812⟩,⟨⟨(R u6 Z651 6),Z3938,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1483 32),Z2302,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4041,Z925,Z925⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4156,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1965 7),Z2686⟩,⟨⟨Z527,Z3874,Z527,Z527⟩,(R u28 Z1328 28),Z2150,Z2841⟩,⟨⟨(R u7 Z695 7),Z3958,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1535 32),Z2329,Z3198⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z952,Z4076,Z952,Z952⟩,(R Z1794 u100 100),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z403 65),Z3749,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1146 71),(R u71 Z2002 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z577 u92 92),Z3898,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1383 28),(R Z2192 u44 44),Z2886⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,Z1578,Z2360,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3581,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,(R Z4109 u100 100),Z1004,Z1004⟩,Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z454,Z3787,Z454,Z454⟩,Z1193,Z2064,(R u117 Z2783 117)⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1455,(R Z2222 u123 123),Z2911⟩,⟨⟨(R u1 Z811 1),Z3998,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2386 48),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4025,Z884,Z884⟩,Z1707,(R Z2430 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3653,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4134,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1938 70),Z2663⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,(R u121 Z1261 121),Z2117,Z2823⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,Z2307,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4046,Z931,Z931⟩,Z1751,Z2541⟩,⟨⟨Z368,Z3712,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4164,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1973 7),Z2695⟩,⟨⟨Z532,Z3878,Z532,Z532⟩,Z1336,Z2158,(R u117 Z2846 117)⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1543 32),(R u48 Z2333 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3505,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z974,Z4081,Z974,Z974⟩,Z1800,Z2600⟩,⟨⟨(R u65 Z411 65),Z3760,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),Z2011,Z2765⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,(R u32 (R u28 Z1393 28) 32),(R Z2196 u59 59),Z2892⟩,⟨⟨(R u48 Z752 48),Z3982,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1583 u96 96),Z2365,Z3257⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3595,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4113,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u117 Z1890 117),Z2647⟩,⟨⟨(R u90 Z463 90),Z3816,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1213 u96 96),(R u57 Z2074 57),(R u117 Z2787 117)⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1460,Z2265,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z826 65),Z4004,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1653 1),(R u48 Z2390 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4030,Z898,Z898⟩,Z1718,(R u48 Z2437 48)⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1946 70),Z2667⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,(R u90 Z1312 90),(R (R Z2140 u44 44) u58 58),(R u117 Z2833 117)⟩,⟨⟨(R u70 Z674 70),Z3946,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1513 90),Z2315,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3430,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z4066,Z939,Z939⟩,Z1763,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3719,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u7 Z1978 7),(R Z2699 u100 100)⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,(R (R Z1370 u92 92) u123 123),(R Z2166 u122 122),Z2857⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,(R u48 Z2340 48),Z3211⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3522,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z990,Z4087,Z990,Z990⟩,(R Z1821 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z425,Z3764,Z425,Z425⟩,Z1163,(R u48 Z2022 48),Z2770⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2201,Z2900⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3988,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1589 32),(R Z2377 u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3617,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1039 117),Z4119,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1905,Z2651⟩,⟨⟨Z478,Z3824,Z478,Z478⟩,(R u57 Z1231 57),(R u57 Z2081 57),Z2792⟩,⟨⟨(R u6 Z635 6),Z3928,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R (R Z2275 u100 100) u112 112),(R u121 Z2944 121)⟩,⟨⟨(R Z840 u113 113),Z4010,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u65 Z1673 65),Z2396,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z4015,Z872,Z872⟩,(R Z1687 u113 113),Z2420⟩,⟨⟨(R u7 Z295 7),Z3635,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4125,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1920 6),Z2656⟩,⟨⟨Z493,Z3829,Z493,Z493⟩,(R u121 (R u90 Z1249 90) 121),(R u121 Z2100 121),Z2805⟩,⟨⟨(R u6 Z647 6),Z3935,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),Z2299,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z4037,Z913,Z913⟩,(R Z1741 u100 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3674,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4152,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1952,Z2680⟩,⟨⟨Z522,Z3867,Z522,Z522⟩,(R (R (R u90 Z1321 90) u92 92) u122 122),Z2145,Z2838⟩,⟨⟨Z686,(R Z3955 u100 100),Z686,Z686⟩,(R u90 Z1526 90),(R Z2326 u125 125),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3481,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z949,Z4073,Z949,Z949⟩,Z1784,Z2583⟩,⟨⟨(R u65 Z396 65),Z3735,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u71 Z1997 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R Z574 u92 92),Z3895,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1380 28) 32),Z2181,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1573,Z2346,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3550,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1001 u92 92),(R Z4104 u100 100),(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R (R Z1875 u5 5) u53 53),Z2630⟩,⟨⟨(R u90 Z450 90),Z3782,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u32 Z1181 32),(R (R Z2059 u100 100) u112 112),(R u117 Z2780 117)⟩,⟨⟨Z613,(R Z3915 u100 100),Z613,Z613⟩,Z1452,(R Z2219 u123 123),Z2908⟩,⟨⟨(R u1 Z798 1),Z3995,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u28 Z1599 28) 32),(R u48 Z2383 48),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4021,Z878,Z878⟩,Z1701,Z2425⟩,⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4130,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u6 Z1925 6),Z2660⟩,⟨⟨Z500,Z3835,Z500,Z500⟩,(R u121 Z1257 121),(R u121 Z2107 121),Z2813⟩,⟨⟨(R u6 Z653 6),Z3939,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1484 32),Z2303,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4042,Z926,Z926⟩,(R Z1745 u100 100),(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3707,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4157,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,(R u28 Z1330 28),Z2152,(R u117 Z2843 117)⟩,⟨⟨(R u7 Z697 7),Z3959,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1537 32),(R u48 Z2330 48),Z3199⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z957,(R Z4078 u100 100),Z957,Z957⟩,(R Z1795 u100 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3756,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u71 Z2003 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z578 u92 92),Z3899,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u28 Z1384 28),(R (R Z2193 u44 44) u59 59),Z2887⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,Z1579,Z2361,Z3245⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,(R Z4110 u100 100),Z1006,Z1006⟩,(R u117 Z1884 117),(R Z2643 u113 113)⟩,⟨⟨(R u90 Z457 90),Z3789,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1196,(R u57 Z2067 57),(R u117 Z2784 117)⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,Z1456,Z2252,(R u57 Z2923 57)⟩,⟨⟨Z814,Z4001,Z814,Z814⟩,Z1640,(R u48 Z2387 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z886 90),Z4026,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1710,(R Z2431 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3654,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1940 70),Z2664⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,(R u90 Z1300 90),Z2122,Z2824⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1496 32),Z2309,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z4047,Z933,Z933⟩,Z1752,Z2547⟩,⟨⟨(R u1 Z370 1),Z3713,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4165,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1974 7),(R Z2696 u100 100)⟩,⟨⟨(R u28 Z533 28),Z3879,(R u28 Z533 28),(R u28 Z533 28)⟩,(R Z1348 u59 59),Z2161,(R u117 Z2847 117)⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1544 32),Z2334,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3509,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z980,Z4083,Z980,Z980⟩,Z1805,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z412 65),Z3761,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1155 71),(R u48 Z2016 48),Z2766⟩,⟨⟨Z596,Z3903,Z596,Z596⟩,(R u32 (R u28 Z1394 28) 32),Z2197,Z2896⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3985,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1584 u96 96),Z2372,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1034 117),Z4114,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u117 Z1892 117),Z2648⟩,⟨⟨(R u90 Z466 90),Z3817,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1214 u96 96),(R u57 Z2076 57),(R u117 Z2788 117)⟩,⟨⟨(R Z630 u69 69),Z3925,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1462,(R (R Z2270 u100 100) u112 112),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1655 1),(R u48 Z2392 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4031,Z902,Z902⟩,Z1724,(R u48 Z2444 48)⟩,⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4147,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1947 70),Z2674⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,(R (R (R u90 Z1317 90) u92 92) u122 122),(R (R Z2141 u44 44) u58 58),(R u117 Z2834 117)⟩,⟨⟨(R u70 Z676 70),Z3949,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1514 90),Z2317,Z3166⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4067,Z942,Z942⟩,Z1768,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3721,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R u71 Z1988 71),(R u117 Z2729 117)⟩,⟨⟨Z562,Z3883,Z562,Z562⟩,(R (R Z1371 u92 92) u123 123),(R Z2167 u122 122),Z2859⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1552,(R u48 Z2341 48),Z3225⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3524,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z993,Z4088,Z993,Z993⟩,(R Z1823 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z428,Z3775,Z428,Z428⟩,(R u32 Z1165 32),Z2023,Z2771⟩,⟨⟨Z607,Z3909,Z607,Z607⟩,Z1434,Z2203,Z2902⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z3991 u100 100),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1590 32),(R Z2378 u112 112),Z3291⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,(R u6 Z1909 6),Z2652⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,(R u57 Z1232 57),(R u57 Z2083 57),Z2793⟩,⟨⟨(R u6 Z638 6),Z3931,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,Z2276,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,(R u65 Z1675 65),Z2398,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z873 90),Z4017,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1693,Z2421⟩,⟨⟨(R u7 Z296 7),Z3641,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4126,Z1057,Z1057⟩,(R u6 Z1921 6),Z2657⟩,⟨⟨Z495,Z3830,Z495,Z495⟩,(R u121 (R u90 Z1251 90) 121),(R u121 Z2102 121),Z2806⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1480 u125 125),Z2300,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z916,Z4038,Z916,Z916⟩,(R Z1742 u100 100),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3689,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4154,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1958,Z2682⟩,⟨⟨Z524,Z3868,Z524,Z524⟩,Z1322,Z2147,Z2839⟩,⟨⟨(R u7 Z691 7),(R Z3956 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u96 96),(R Z2327 u125 125),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,Z4074,Z950,Z950⟩,Z1786,Z2586⟩,⟨⟨(R u65 Z399 65),Z3737,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R u71 Z1999 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,(R u32 (R u28 Z1381 28) 32),Z2188,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,Z2348,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1002 u92 92),(R Z4106 u100 100),(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1879,Z2639⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,Z1186,(R (R Z2062 u100 100) u112 112),(R u117 Z2781 117)⟩,⟨⟨Z616,(R Z3916 u100 100),Z616,Z616⟩,Z1453,(R Z2220 u123 123),Z2909⟩,⟨⟨(R u1 Z800 1),Z3996,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1601 32),(R u48 Z2384 48),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z880 90),Z4022,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1704,Z2427⟩,⟨⟨(R u71 Z302 71),Z3651,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4131,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1926,Z2661⟩,⟨⟨Z501,Z3837,Z501,Z501⟩,(R u121 Z1258 121),(R u121 Z2109 121),Z2814⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1485 32),Z2304,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4044,Z928,Z928⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3708,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4162,Z1105,Z1105⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨Z529,Z3876,Z529,Z529⟩,Z1333,Z2154,(R u117 Z2844 117)⟩,⟨⟨(R u7 Z700 7),Z3960,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1538 32),(R u48 Z2331 48),Z3200⟩⟩,⟨⟨⟨Z162,Z3496,Z162,Z162⟩,⟨(R u28 Z959 28),Z4079,(R u28 Z959 28),(R u28 Z959 28)⟩,(R Z1796 u100 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z408 65),Z3758,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),(R u71 Z2004 71),Z2753⟩,⟨⟨(R Z579 u92 92),Z3900,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u28 Z1385 28),(R (R Z2194 u44 44) u59 59),Z2890⟩,⟨⟨(R u48 Z746 48),Z3980,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1581 u96 96),Z2362,Z3246⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4111 u100 100),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u117 Z1886 117),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u90 Z459 90),Z3791,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1202,(R u57 Z2070 57),(R u117 Z2785 117)⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,Z1457,Z2253,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z821 65),Z4002,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),(R u48 Z2388 48),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z889 90),Z4028,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1715,(R Z2432 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3656,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1941 70),Z2665⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,(R u90 Z1301 90),Z2126,(R Z2829 u53 53)⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1497 32),Z2311,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4063,Z935,Z935⟩,Z1754,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3716,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4166,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1976 7),(R Z2697 u100 100)⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,Z1360,(R Z2164 u122 122),Z2849⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,Z2335,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z981,Z4084,Z981,Z981⟩,Z1811,(R Z2616 u59 59)⟩,⟨⟨Z417,Z3762,Z417,Z417⟩,(R u71 Z1156 71),Z2017,Z2767⟩,⟨⟨Z599,Z3904,Z599,Z599⟩,(R u28 Z1395 28),Z2198,Z2897⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3986,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1585 u96 96),Z2374,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,(R u117 Z1895 117),Z2649⟩,⟨⟨Z469,Z3818,Z469,Z469⟩,Z1216,(R u57 Z2078 57),Z2790⟩,⟨⟨(R Z631 u69 69),Z3926,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1465,(R (R Z2271 u100 100) u112 112),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z832 65),Z4008,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1656 1),Z2393,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z4033,Z905,Z905⟩,Z1725,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3665,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨Z516,Z3862,Z516,Z516⟩,(R (R (R u90 Z1318 90) u92 92) u122 122),(R Z2142 u58 58),(R u117 Z2835 117)⟩,⟨⟨(R u70 Z677 70),Z3950,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,Z2320,Z3168⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4068,Z945,Z945⟩,Z1769,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z382 1),Z3722,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),(R u71 Z1991 71),(R u117 Z2730 117)⟩,⟨⟨Z566,Z3884,Z566,Z566⟩,(R (R Z1372 u92 92) u123 123),(R Z2168 u122 122),Z2862⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1553,(R u48 Z2342 48),Z3231⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3540,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z998 u92 92),Z4089,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1824 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,Z1170,(R u48 Z2025 48),(R Z2776 u53 53)⟩,⟨⟨Z609,Z3910,Z609,Z609⟩,Z1449,Z2211,Z2903⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z3992 u100 100),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 (R u28 Z1593 28) 32),(R Z2379 u112 112),Z3292⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1043 117),Z4121,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u6 Z1912 6),Z2653⟩,⟨⟨Z484,Z3826,Z484,Z484⟩,(R u57 Z1234 57),(R u121 Z2093 121),Z2794⟩,⟨⟨(R u6 Z641 6),Z3932,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1476 u125 125),Z2289,Z3052⟩,⟨⟨Z849,Z4012,Z849,Z849⟩,(R u65 Z1679 65),Z2399,Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471386 ok2471386)
