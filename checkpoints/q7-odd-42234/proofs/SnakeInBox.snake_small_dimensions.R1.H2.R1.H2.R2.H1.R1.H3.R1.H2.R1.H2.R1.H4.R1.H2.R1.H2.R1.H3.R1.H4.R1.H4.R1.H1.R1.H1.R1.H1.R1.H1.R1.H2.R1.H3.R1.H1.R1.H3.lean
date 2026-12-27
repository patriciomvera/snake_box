import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 909375) (lf 286725) (lf 286725)) (node (lf 101716168335525) (lf 11274616849) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 1008928926708973774)) (node (node (lf 46731190509587) (lf 3473689) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 12483723316) (lf 16040583343) (lf 16040583343)) (lf 128106595147913) (lf 135805324288199)) (node (node (lf 6789122479188201341064) (lf 3211591) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 15705210964) (lf 66524279136309) (lf 66524279136309)) (lf 101553901283135817486237712) (lf 131407411765419)) (node (node (lf 123705863954585) (lf 3375473) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 66526426882073) (lf 111225344864161882050265136))) (node (node (node (lf 110512261243017) (lf 1157563659344150720) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 1785873) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953868503918762827780) (lf 123710025179297)) (node (node (lf 116560313417877) (lf 3211559) (lf 116560313417877) (lf 116560313417877)) (node (lf 132503030833321) (lf 116560447045686) (lf 132503030833321) (lf 132503030833321)) (lf 15772262603) (lf 57731273498665)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (node (lf 66524279021593) (lf 16107913328) (lf 66524279021593) (lf 66524279021593)) (lf 14698602707) (lf 139104127639781)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 136904298930391) (lf 9445818464107210014928))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 92369177608216) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 15772475619)) (node (node (lf 118209782161559) (lf 3391797) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 15302344804) (lf 101716973740197) (lf 101716973740197)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (lf 117112082825364) (lf 9298226494919463764140)) (node (node (lf 56627600613411) (lf 12885426181) (lf 56627600613411) (lf 56627600613411)) (lf 864796144299262110) (lf 8265118743802991411352) (lf 16577781975))) (node (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 1035945575865450695) (lf 1062977070778040516)) (node (node (lf 84628054252200188107194376) (lf 3277119) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835849238) (lf 16913006656) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3539301) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 9076798002144061571270) (lf 131407411994831)) (node (node (lf 126455515512999) (lf 12214255623) (lf 126455515512999) (lf 126455515512999)) (lf 141300197744829) (lf 1826911) (lf 141303956185273)))) (node (node (node (node (lf 172037) (lf 141304224751857) (lf 172037) (lf 172037)) (node (lf 128104984289447) (lf 12214255633) (lf 128104984289447) (lf 128104984289447)) (lf 1859781) (lf 1004422578034032798)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 117659824472116) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 3375433) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 14631485526) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353743) (lf 1071986469458493610)) (node (node (lf 123708011454621) (lf 3482023) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 66526426865737) (lf 141303419363565))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 15301640209) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14295834821) (lf 123709622460577)) (node (node (lf 30238650343447) (lf 3375401) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855234388183685070992) (lf 125356540198966) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314800843) (lf 66527500755017)) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 136901614297269) (lf 126458870415456) (lf 136901614297269) (lf 136901614297269)) (lf 51133264076821) (lf 139104127639725)) (node (node (lf 88253503491431971867082756) (lf 3441023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228309039) (lf 136903762043033) (lf 9445818464106941382832))) (node (node (node (lf 253969) (lf 3293449) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 105563317338136) (lf 11879686315) (lf 11879686315)) (lf 12027736546106405347334) (lf 59930162274341)) (node (node (lf 117659959230615) (lf 3522869) (lf 117659959230615) (lf 117659959230615)) (node (lf 103915996881045) (lf 16644522104) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3375457) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 2064618) (lf 136901614182553) (lf 136901614182553)) (lf 52232775720983) (lf 62129856897103)) (node (node (lf 30239724199971) (lf 1785861) (lf 30239724199971) (lf 30239724199971)) (lf 35738356260913) (lf 122610245066955) (lf 2039929))) (node (node (node (lf 270353) (lf 3522835) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 109962437656616) (lf 4228243495) (lf 4228243495)) (lf 99135164195684672269221896) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 3440961) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 53328528793625) (lf 3457383) (lf 53328528793625) (lf 53328528793625)) (lf 846779546229620890) (lf 9076798002144061472918) (lf 1080995317913600174)) (node (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 6510338127) (lf 1153058410315186360)))) (node (node (node (node (lf 188423) (lf 141304224686273) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 12885426193) (lf 101716705222821) (lf 101716705222821)) (lf 1728715) (lf 53332689952801)) (node (node (lf 83418980840616371454885892) (lf 3277089) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446957) (lf 126455917625396) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 8781695141208057757862)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542169) (lf 15705227350) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353737) (lf 62129722662989)) (node (node (lf 8265006124671624773776) (lf 3408249) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 53332287234073) (lf 132507192074417))) (node (node (node (lf 368645) (lf 3260675) (lf 368645) (lf 368645)) (node (lf 129205167038635) (lf 1916945) (lf 129205167038635) (lf 129205167038635)) (lf 15369674949) (lf 1013431976446263456)) (node (node (lf 47830836371475) (lf 3506473) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550856883) (lf 136351656640566) (lf 12550856883) (lf 12550856883)) (lf 5436448837) (lf 62129454227529)) (node (node (lf 10537361557) (lf 3408215) (lf 10537361557) (lf 10537361557)) (node (lf 101717107875993) (lf 16913268832) (lf 101717107875993) (lf 101717107875993)) (lf 1531274456747122708) (lf 139104396091597)) (node (node (lf 125906229469349) (lf 57349) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 136903762026697) (lf 2023603))) (node (node (node (lf 647199) (lf 3244301) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 14630977560) (lf 11879686309) (lf 11879686309)) (lf 15503794375) (lf 1603340847750348836)) (node (node (lf 13745439023113) (lf 3473719) (lf 13745439023113) (lf 13745439023113)) (node (lf 846776247694688404) (lf 117660629778496) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376005711) (lf 132506789404841)) (node (node (lf 10805829783) (lf 3490145) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 1540282755513507862) (lf 7449927759)) (node (node (lf 88858040197222780681601030) (lf 1916933) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738221944865) (lf 122060489179290) (lf 1693419987324829752))) (node (node (node (lf 1319057) (lf 3277077) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 123156577386536) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485861384) (lf 1612349146718330950)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 131954818023496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1712209) (lf 8855486620552901755048)) (node (node (lf 53330676293661) (lf 3178861) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 48934106603593) (lf 62129856946257)) (node (node (lf 26940786647049) (lf 15301640199) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728417) (lf 12913153249393488019486) (lf 1153058409375531192)))) (node (node (node (node (lf 40134926082057) (lf 141303956119745) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 14227767313) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 12986944728738332016672)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 16912908340) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 102265185861787) (lf 3178833) (lf 102265185861787) (lf 102265185861787)) (node (lf 66524279119897) (lf 15034171488) (lf 66524279119897) (lf 66524279119897)) (lf 8855446076609906933904) (lf 132507057873125)) (node (node (lf 1351717) (lf 3506553) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 119311441764553) (lf 141303419347153))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128655344107691) (lf 16643981329) (lf 128655344107691) (lf 128655344107691)) (lf 125908377247941) (lf 1153045214162190496)) (node (node (lf 84023517438318590189256710) (lf 3244337) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387141674337476628) (lf 14228602964) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7315497029) (lf 57731139051561)) (node (node (lf 12684861589) (lf 3539287) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703129) (lf 136354743648356) (lf 106115288703129) (lf 106115288703129)) (lf 119311307415701) (lf 9298240007368016167116)) (node (node (lf 125356406571173) (lf 11274616837) (lf 125356406571173) (lf 125356406571173)) (lf 105015911309487) (lf 123709622395033) (lf 135255098540210))) (node (node (node (lf 1433745) (lf 3162383) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 15704719384) (lf 15906218149) (lf 15906218149)) (lf 14430101703) (lf 130307766132933)) (node (node (lf 84626873552489231146975240) (lf 3195197) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 34638307581975) (lf 126456722931776) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 119311441748119) (lf 132507192090831)) (node (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 53332555767837) (lf 141303956299961))) (node (node (node (lf 1234000593027235859) (lf 3277079) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819226795) (lf 131952670539816) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 1612349146650951718)) (node (node (lf 119307817394325) (lf 3260741) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515577) (lf 14631469140) (lf 1515577) (lf 1515577)) (lf 62127843418185) (lf 131407546245323)) (node (node (lf 87046201075363972919820304) (lf 3211631) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187757) (lf 66526963769431) (lf 62129722499121)) (node (node (lf 89464347826474012186542088) (lf 16643981319) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545776) (lf 123710025162959) (lf 17181941948))))) (node (node (node (node (node (lf 286739) (lf 778303) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 11275477032) (lf 92919941079177) (lf 92919941079177)) (lf 1630405) (lf 1008928926708973726)) (node (node (lf 46732801122323) (lf 3490073) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 135805324288167)) (node (node (lf 7969714099905612644488) (lf 3227975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558569) (lf 131955623329876) (lf 35737953558569) (lf 35737953558569)) (lf 114912858317001) (lf 1071986469458690250)) (node (node (lf 123708011454623) (lf 3408241) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 53332287332425) (lf 13577312605488510795824))) (node (node (node (lf 92369178460297) (lf 1157563658807279808) (lf 92369178460297) (lf 92369178460297)) (node (lf 8560118009301034123428) (lf 1786001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953940561512800755716) (lf 141302345490641)) (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 117659958689846) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 2214830101) (lf 3375445) (lf 2214830101) (lf 2214830101)) (node (lf 106115288719541) (lf 16644784248) (lf 106115288719541) (lf 106115288719541)) (lf 1761491) (lf 130307900350669)) (node (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (lf 4362592311) (lf 123709622509721) (lf 9445818464107210014896))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 98966247473176) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 1892579)) (node (node (lf 118209782210711) (lf 3424565) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740181) (lf 15436562534) (lf 101716973740181) (lf 101716973740181)) (lf 15906480331) (lf 108807751488355205353373736)) (node (node (lf 6375612447) (lf 3162463) (lf 6375612447) (lf 6375612447)) (node (lf 106115288604825) (lf 16913317990) (lf 106115288604825) (lf 106115288604825)) (lf 118761551593620) (lf 9298240007367613317292)) (node (node (lf 30239724216359) (lf 13422362629) (lf 30239724216359) (lf 30239724216359)) (lf 864796144030826654) (lf 9150562459341049888920) (lf 16577781943))) (node (node (node (lf 113261375897744) (lf 3326223) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228259887) (lf 100066832859176) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 8191327264458147414166) (lf 131407411994799)) (node (node (lf 126456052383911) (lf 1523719) (lf 126456052383911) (lf 126456052383911)) (lf 141300197744825) (lf 53332690001999) (lf 141303956054201)))) (node (node (node (node (lf 303109) (lf 141304224751841) (lf 303109) (lf 303109)) (node (lf 101716168335497) (lf 12215001142) (lf 101716168335497) (lf 101716168335497)) (lf 1663175) (lf 1843297)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 14631206964) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 135805189808295)) (node (node (lf 7969822190145161560200) (lf 3408201) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136297) (lf 123159664394326) (lf 66524279136297) (lf 66524279136297)) (lf 123709085556937) (lf 1062978719843958954)) (node (node (lf 123708011454617) (lf 3506545) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 48933972287513) (lf 132507192107217))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 15302008932) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369576645) (lf 141302345441441)) (node (node (lf 47830836387863) (lf 3408169) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15772377291) (lf 66527500754985)) (node (node (lf 6241361941) (lf 3490133) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719529) (lf 15705309280) (lf 106115288719529) (lf 106115288719529)) (lf 48933972254741) (lf 139104396091621)) (node (node (lf 88255274378863047984037892) (lf 3473791) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228309023) (lf 123709622493385) (lf 9445818463007429755056))) (node (node (node (lf 385041) (lf 3326217) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 12027736550504854511622) (lf 1603340847951945796)) (node (node (lf 117659959279767) (lf 3359031) (lf 117659959279767) (lf 117659959279767)) (node (lf 846777897163571364) (lf 2064570) (lf 846777897163571364) (lf 846777897163571364)) (lf 1062963875027697860) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3408225) (lf 6375596055) (lf 6375596055)) (node (lf 7084382990303170461848) (lf 136355548954736) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 48934106488855) (lf 62129856897071)) (node (node (lf 56628003266595) (lf 15033171973) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260897) (lf 122610245001371) (lf 206716307046488))) (node (node (node (lf 401425) (lf 3178773) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (lf 99135754491495030974873608) (lf 1892455)) (node (node (lf 88520954929289) (lf 3473729) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 125357748158536) (lf 135801968320663) (lf 135801968320663)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 53330676293663) (lf 3506535) (lf 53330676293663) (lf 53330676293663)) (lf 855786745484361882) (lf 9076798001593970114710) (lf 1080995317645164718)) (node (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728441) (lf 6510338079) (lf 1153058410315055288)))) (node (node (node (node (lf 319495) (lf 141304224555201) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 12886089792) (lf 97318121808009) (lf 97318121808009)) (lf 1859787) (lf 53332555735073)) (node (node (lf 99516339658901) (lf 3293473) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446953) (lf 15704948788) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 9076843046387410583718)) (node (node (lf 120407194837147) (lf 3539273) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023605) (lf 131955757547606) (lf 66524816023605) (lf 66524816023605)) (lf 8265082710607389065360) (lf 62129722662957)) (node (node (lf 8265006124671624741008) (lf 3424633) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971885) (lf 66526963769369) (lf 141303419363505))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 129205167055019) (lf 1917073) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 1153045214564909216)) (node (node (lf 47832446984211) (lf 3522857) (lf 47832446984211) (lf 47832446984211)) (node (lf 102266796671155) (lf 16912924726) (lf 102266796671155) (lf 102266796671155)) (lf 6241787981) (lf 62129454227497)) (node (node (lf 12684861595) (lf 3424599) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297257) (lf 126459138850916) (lf 136901614297257) (lf 136901614297257)) (lf 1531272257522401300) (lf 139104396091565)) (node (node (lf 125906229502117) (lf 139269) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 119311307448473) (lf 1859795))) (node (node (node (lf 647215) (lf 3260685) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 13134568226422339960868)) (node (node (lf 18143619768329) (lf 3506487) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 14631305280) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 136904835915977)) (node (node (lf 12819112095) (lf 3514795) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 1540279456911376406) (lf 7449927727)) (node (node (lf 88859811084653856798556166) (lf 16107044869) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35737953509409) (lf 120410617757850) (lf 1693419987324829752))) (node (node (node (lf 1450129) (lf 3162391) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 125355600674856) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 1612349146718330918)) (node (node (lf 119307280507017) (lf 3178821) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 136352864600136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53331750412361) (lf 9150634525732254580904)) (node (node (lf 53330676293657) (lf 3195245) (lf 53330676293657) (lf 53330676293657)) (lf 1423172670715166748) (lf 66526426882133) (lf 62129856946225)) (node (node (lf 57727112224777) (lf 15435874311) (lf 57727112224777) (lf 57727112224777)) (lf 106115288670369) (lf 123710025195735) (lf 141304224653501)))) (node (node (node (node (lf 79790579942186610048679940) (lf 141303419248833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 14228267092) (lf 128104447385737) (lf 128104447385737)) (lf 55530505183301) (lf 12986944727638820388896)) (node (node (lf 98966516727957) (lf 3309861) (lf 98966516727957) (lf 98966516727957)) (node (lf 132503030849705) (lf 12483739702) (lf 132503030849705) (lf 132503030849705)) (lf 22146564171) (lf 62129454243941)) (node (node (lf 119857371906203) (lf 3211601) (lf 119857371906203) (lf 119857371906203)) (node (lf 35737953443865) (lf 15302606948) (lf 35737953443865) (lf 35737953443865)) (lf 14430150867) (lf 139104396091627)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 136903762043093) (lf 132507057660081))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 16644186232) (lf 1417261) (lf 1417261)) (lf 1026937276964864197) (lf 15504023779)) (node (node (lf 84023517546408279781031942) (lf 3309873) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387139475112755220) (lf 14362820694) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315628109) (lf 66528037642313)) (node (node (lf 846764701413228692) (lf 3195229) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136902151184565) (lf 16913301604) (lf 136902151184565) (lf 136902151184565)) (lf 118761551708356) (lf 9298240007368016167084)) (node (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 136904298930329) (lf 16712130791))) (node (node (node (lf 1695889) (lf 3211535) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 130307766132901)) (node (node (lf 84628054252200188107210772) (lf 3277117) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1396149973103861798) (lf 15705047104) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448523) (lf 132506789388489)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 122610110881943) (lf 132507192090799)) (node (node (lf 127005875314855) (lf 10200743943) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238511067168) (lf 1567305453124878364) (lf 136905775456473))) (node (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 136350717116456) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 135805726957799)) (node (node (lf 119307280490633) (lf 3293509) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 88521357631641) (lf 3285391) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 53332287348761) (lf 62129454063665)) (node (node (lf 89464347826477860678582280) (lf 2064391) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545760) (lf 123710025162911) (lf 140754468831420))))) (node (node (node (node (node (lf 1161947396767268868) (lf 7449862207) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128104447402149) (lf 12080021521) (lf 128104447402149) (lf 128104447402149)) (lf 1663173) (lf 1008928926708908190)) (node (node (lf 29139004497941) (lf 3522841) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 3260743) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558553) (lf 136353669906516) (lf 35737953558553) (lf 35737953558553)) (lf 123709085573321) (lf 1071986469458690218)) (node (node (lf 106113677893785) (lf 3441009) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 66526963769429) (lf 13577312605488242360368))) (node (node (node (lf 109961364504713) (lf 1157561459784024256) (lf 109961364504713) (lf 109961364504713)) (node (lf 8560081976655523119240) (lf 15033171985) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953940565911115702276) (lf 123710025113761)) (node (node (lf 30238247673875) (lf 3309863) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607913) (lf 14631223350) (lf 132504104607913) (lf 132504104607913)) (lf 14698537163) (lf 62129454243913)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (node (lf 101717107974313) (lf 2064602) (lf 101717107974313) (lf 101717107974313)) (lf 1794259) (lf 130307900350637)) (node (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 4362592303) (lf 136903762043081) (lf 8892402629997261095088))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 100065759117336) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 1925347)) (node (node (lf 100066162573463) (lf 3473717) (lf 100066162573463) (lf 100066162573463)) (node (lf 103915996995749) (lf 1917114) (lf 103915996995749) (lf 103915996995749)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 16108044400) (lf 136902151184553) (lf 136902151184553)) (lf 1761367) (lf 1957999)) (node (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 860289795624386718) (lf 9150593986187843141784) (lf 16577650871))) (node (node (node (lf 1187857) (lf 3391763) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 12483625000) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 1044961022799544484)) (node (node (lf 84122774184073) (lf 3375425) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 117661166649416) (lf 105015642841239) (lf 105015642841239)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 9076798002144061571222) (lf 1080995317913796814)) (node (node (lf 126456052433063) (lf 12885426183) (lf 126456052433063) (lf 126456052433063)) (lf 106115691323553) (lf 6510338135) (lf 136904835801273)))) (node (node (node (node (lf 565253) (lf 141304224751809) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 1523729) (lf 128105521160359) (lf 128105521160359)) (lf 1728711) (lf 53332690051153)) (node (node (lf 83417800140907063963435012) (lf 3211553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906121) (lf 9076870068535266394310)) (node (node (lf 1269787) (lf 3424585) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 125358687682646) (lf 66524279136281) (lf 66524279136281)) (lf 132505178579145) (lf 1071985919098699946)) (node (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 66526426865689) (lf 141303419363561))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 141302345375905)) (node (node (lf 47832447000599) (lf 3424553) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 15704965174) (lf 12282405043) (lf 12282405043)) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 6241624093) (lf 3539285) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 3506559) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893667069982) (lf 136904298930389) (lf 2023651))) (node (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 13893181639) (lf 1603340847951945764)) (node (node (lf 1253401) (lf 3408183) (lf 1253401) (lf 1253401)) (node (lf 846777897163571348) (lf 109964048269376) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3440993) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433594024) (lf 16913399920) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 52232641372183) (lf 7584211023)) (node (node (lf 56628540137507) (lf 15301640197) (lf 56628540137507) (lf 56628540137507)) (lf 35738356228145) (lf 122060489244874) (lf 206716307046456))) (node (node (node (lf 663569) (lf 3195157) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 117659019165736) (lf 7449600047) (lf 7449600047)) (lf 99135754527523827993837576) (lf 57731273252903)) (node (node (lf 101715631349911) (lf 3506497) (lf 101715631349911) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 126457259802696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 35736342732825) (lf 3539303) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 1777753) (lf 1076488969238724782)) (node (node (lf 26940786663433) (lf 1785863) (lf 26940786663433) (lf 26940786663433)) (lf 106115557105825) (lf 6376054863) (lf 1121531562716496056)))) (node (node (node (node (lf 581639) (lf 141303956250849) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 13422362641) (lf 128104984289445) (lf 128104984289445)) (lf 1017928978064261316) (lf 12986944728738600517712)) (node (node (lf 117108525703317) (lf 3522851) (lf 117108525703317) (lf 117108525703317)) (node (lf 91880723694654925561987088) (lf 131953475846196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 9076870068535266164902)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638497305) (lf 136353804124246) (lf 31339638497305) (lf 31339638497305)) (lf 8855378520966094717072) (lf 1639371844329504812)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 66526426767385) (lf 141303419347177))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 102266259734699) (lf 16107044881) (lf 102266259734699) (lf 102266259734699)) (lf 125907840344261) (lf 1153045214564843680)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 12886425664) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 66527500738633)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297241) (lf 15705342052) (lf 136901614297241) (lf 136901614297241)) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 98967590600869) (lf 1187845) (lf 98967590600869) (lf 98967590600869)) (lf 106115691372719) (lf 136903762026649) (lf 1859763))) (node (node (node (lf 9961593105864873607174) (lf 3293453) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 130307766132963)) (node (node (lf 48932092846103) (lf 3522871) (lf 48932092846103) (lf 48932092846103)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3539297) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 12617996333166656798742) (lf 13503521126143398363182)) (node (node (lf 88859811120685952352403462) (lf 16643981317) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96716463925156082222497824) (lf 999919527894007962) (lf 141303956300009))) (node (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 126455112319016) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 1612345848116068390)) (node (node (lf 88520954912905) (lf 3195205) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 16913072200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62128917192783) (lf 9150666052579047833768)) (node (node (lf 87045020344130017658339344) (lf 3309933) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1423171020843745308) (lf 48934106603545) (lf 62129856913457)) (node (node (lf 89464347826477860678582308) (lf 1916935) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197630113) (lf 123710025195727) (lf 17181941996)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1157563659344281824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 14362001425) (lf 101716705222793) (lf 101716705222793)) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 116558702772373) (lf 3326245) (lf 116558702772373) (lf 116558702772373)) (node (lf 132504104607919) (lf 105565330604086) (lf 132504104607919) (lf 132504104607919)) (lf 13893214411) (lf 66527500755045)) (node (node (lf 119859250954395) (lf 3244369) (lf 119859250954395) (lf 119859250954395)) (node (lf 66524816023593) (lf 15436824678) (lf 66524816023593) (lf 66524816023593)) (lf 14698586323) (lf 132507057873101)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 119311441764505) (lf 141303419314385))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 2064401) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 15772459235)) (node (node (lf 100615985504407) (lf 3326257) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387141674136010772) (lf 1786042) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 100344827939109294114947140) (lf 66528037642281)) (node (node (lf 1302559) (lf 3244381) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 15705358438) (lf 101716973658265) (lf 101716973658265)) (lf 118761551708308) (lf 8855504637150434525356)) (node (node (lf 25841275035683) (lf 12214255621) (lf 25841275035683) (lf 25841275035683)) (lf 864796144299327662) (lf 136903761928345) (lf 16712130775))) (node (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503909063) (lf 128108474179749)) (node (node (lf 84628054252196339615170568) (lf 3309885) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396149973103861782) (lf 131954281152576) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 122609976533143) (lf 132507192058063)) (node (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 11806208974138999439392) (lf 1567305453124812828) (lf 136905775325369))) (node (node (node (lf 29138736029715) (lf 3408153) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 16912810024) (lf 12819226791) (lf 12819226791)) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813353) (lf 125358553464916) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192777) (lf 130307900334251)) (node (node (lf 106113677910173) (lf 3309935) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 66526426882121) (lf 13577312605488510992464)) (node (node (lf 89464347826477860678565896) (lf 10200743953) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595480224) (lf 122610245099727) (lf 16980476092))))) (node (node (node (node (node (lf 73733) (lf 210014103650366) (lf 73733) (lf 73733)) (node (lf 101716705222823) (lf 12080783412) (lf 101716705222823) (lf 101716705222823)) (lf 1728709) (lf 1008928926440472734)) (node (node (lf 46731190542357) (lf 3162395) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 116560312827956) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 135805726941351)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023607) (lf 16913170516) (lf 66524816023607) (lf 66524816023607)) (lf 132505178595529) (lf 8781713157805590528170)) (node (node (lf 123705863938201) (lf 3457393) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 53332287332377) (lf 13577312604388730732592))) (node (node (node (lf 109962438246537) (lf 3162371) (lf 109962438246537) (lf 109962438246537)) (node (lf 8560118005452542083208) (lf 15033573472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13758963909) (lf 141302345490593)) (node (node (lf 47830433718291) (lf 3326247) (lf 47830433718291) (lf 47830433718291)) (node (lf 7084346957107568115856) (lf 123157516910646) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15772278987) (lf 62129454243881)) (node (node (lf 6241394717) (lf 3424597) (lf 6241394717) (lf 6241394717)) (node (lf 101717107974297) (lf 125359358771296) (lf 101717107974297) (lf 101717107974297)) (lf 1744981) (lf 139104127639757)) (node (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (lf 4362592287) (lf 119311441666201) (lf 9445818464107209818288))) (node (node (node (lf 112161730035856) (lf 3227913) (lf 112161730035856) (lf 112161730035856)) (node (lf 7315365933) (lf 12483493912) (lf 7315365933) (lf 7315365933)) (lf 12027664488512367419398) (lf 1876069)) (node (node (lf 117658348617879) (lf 3506485) (lf 117658348617879) (lf 117658348617879)) (node (lf 99517816152213) (lf 16107651184) (lf 99517816152213) (lf 99517816152213)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3342687) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 16644915320) (lf 136902151184537) (lf 136902151184537)) (lf 52232775721031) (lf 7584211047)) (node (node (lf 56628540153895) (lf 14362001413) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 9150593986187708924056) (lf 1117028512710705334))) (node (node (node (lf 139273) (lf 3424531) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 105564391079976) (lf 4228243499) (lf 4228243499)) (lf 99135754527527676485877828) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 14631370824) (lf 100617327796375) (lf 100617327796375)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 35736342749209) (lf 3424615) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844155546) (lf 9076770979996205891734) (lf 1080995317913796782)) (node (node (lf 1384489) (lf 13422362631) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 53332690001951) (lf 1153058410315186392)))) (node (node (node (node (lf 73735) (lf 141304224686305) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 1523857) (lf 128104447402121) (lf 128104447402121)) (lf 1859783) (lf 53332690051105)) (node (node (lf 83418980732527781374738436) (lf 3244321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 9076870068535266394278)) (node (node (lf 155033153011739) (lf 3457353) (lf 155033153011739) (lf 155033153011739)) (node (lf 35737953542185) (lf 126458199326806) (lf 35737953542185) (lf 35737953542185)) (lf 132506252353741) (lf 1941613)) (node (node (lf 8264866511433774596240) (lf 3375481) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 66526963769417) (lf 132507192074449))) (node (node (node (lf 237573) (lf 3227907) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 15436226662) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 1153045214564909264)) (node (node (lf 30238650327059) (lf 3457321) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550840499) (lf 131953610063926) (lf 12550840499) (lf 12550840499)) (lf 1679437) (lf 66528037642341)) (node (node (lf 10805813403) (lf 3359063) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (lf 1531274456747122756) (lf 132507057823917)) (node (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 123709622493337) (lf 2023635))) (node (node (node (lf 385055) (lf 3195149) (lf 385055) (lf 385055)) (node (lf 15906218155) (lf 117657945423896) (lf 15906218155) (lf 15906218155)) (lf 14430052551) (lf 1603338648727093284)) (node (node (lf 18143619768341) (lf 3424567) (lf 18143619768341) (lf 18143619768341)) (node (lf 828761849185206420) (lf 116561118134336) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465223) (lf 132506789404873)) (node (node (lf 10805829787) (lf 3473761) (lf 10805829787) (lf 10805829787)) (node (lf 9150418326558640242840) (lf 16913465464) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1540282755513507910) (lf 7584210991)) (node (node (lf 56628540203047) (lf 15435874309) (lf 56628540203047) (lf 56628540203047)) (lf 35738356162593) (lf 122060489244826) (lf 206716306915384))) (node (node (node (lf 1187977) (lf 3227925) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 14631108648) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877768) (lf 61029808136231)) (node (node (lf 119307817394327) (lf 3522881) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651925158) (lf 15705112648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 53328528777241) (lf 3309929) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 53332287348821) (lf 1974385)) (node (node (lf 57727649128487) (lf 15033171975) (lf 57727649128487) (lf 57727649128487)) (lf 141300197728433) (lf 6376054815) (lf 9445854497302006923448)))) (node (node (node (node (lf 1122313) (lf 141303956250817) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 13422960712) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 12986944728738600517664)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769480) (lf 9076870067985174806694)) (node (node (lf 120409073901723) (lf 3457357) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 16913186902) (lf 66524279119913) (lf 66524279119913)) (lf 8855446076609906966672) (lf 1639370194458083372)) (node (node (lf 1306066984232058915) (lf 3473785) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084401006900703232156) (lf 123709622509781) (lf 132507057856721))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (node (lf 128654538801323) (lf 16107315312) (lf 128654538801323) (lf 128654538801323)) (lf 125908377215173) (lf 9445746397715736690848)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387141674337476644) (lf 13423296584) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6241755205) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (node (lf 106115288703145) (lf 131956697071716) (lf 106115288703145) (lf 106115288703145)) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 125355869667493) (lf 10200743941) (lf 125355869667493) (lf 125355869667493)) (lf 106115691372703) (lf 136904298930377) (lf 1728691))) (node (node (node (lf 1302673) (lf 3326221) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 128108474425509)) (node (node (lf 18143619751945) (lf 3178813) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772698647) (lf 125357211287616) (lf 31339772698647) (lf 31339772698647)) (lf 7449731143) (lf 128108608430249)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 1540282755446259734) (lf 132507192090855)) (node (node (lf 100617059377319) (lf 2064389) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 53332555767885) (lf 141303956299993))) (node (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 15704850472) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 13208364209916567142438)) (node (node (lf 101715631349909) (lf 3227973) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 117661971955796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53331750395977) (lf 9150666052578913616040)) (node (node (lf 87046200935750735069642768) (lf 3342701) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187765) (lf 53332287348809) (lf 62129856716849)) (node (node (lf 89464347790445215167578120) (lf 16107044871) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7121298999747529801888) (lf 123710025195679) (lf 140754468831420)))) (node (node (node (node (lf 79791760605864921497911300) (lf 1157563659344281792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 14362484822) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 116560313385109) (lf 3162407) (lf 116560313385109) (lf 116560313385109)) (node (lf 106114751766697) (lf 109963377180726) (lf 106114751766697) (lf 106114751766697)) (lf 14698520779) (lf 57731273498697)) (node (node (lf 119859250970779) (lf 3260753) (lf 119859250970779) (lf 119859250970779)) (node (lf 66524816023577) (lf 1917146) (lf 66524816023577) (lf 66524816023577)) (lf 1745107) (lf 132507057873069)) (node (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 123709622509769) (lf 141303419117745))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 2064529) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 1876195)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608667668) (lf 15033909344) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 62129453998121)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280873) (lf 131956831289446) (lf 136901614280873) (lf 136901614280873)) (lf 972894631594852500) (lf 9298240007368015970476)) (node (node (lf 30239321546787) (lf 1523717) (lf 30239321546787) (lf 30239321546787)) (lf 864796144299327646) (lf 9150593986187843240136) (lf 16712130743))) (node (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 16912678936) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 84628054252200188107210760) (lf 3211583) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1396146674501730326) (lf 136352327729216) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3506533) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 135804653068439) (lf 132507192058031)) (node (node (lf 100067236446375) (lf 12080021511) (lf 100067236446375) (lf 100067236446375)) (lf 106115691421857) (lf 1567303803253391388) (lf 141303956185305))) (node (node (node (lf 46730922074131) (lf 3424537) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 100067638165556) (lf 16040452263) (lf 16040452263)) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 101715631349897) (lf 3162439) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339772813337) (lf 126458065109076) (lf 31339772813337) (lf 31339772813337)) (lf 101553310987325458780586000) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 3342703) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 48934106505241) (lf 13577312605488510992432)) (node (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 122610245099679) (lf 909407))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x32fa689c1db0d1d32d63df800d0016001c5fe832903761fa434c8cbb03f232d44e14d118f7e003400580070fd61f9c199832f0d321b9436f89b91382274c4e6829303fa193c687ccef1155343622b868c9a1709f40314d09924e186c683c8391299341636687e69a070ca43f54d0199f6239a46bc8d706e532ee00580070d321bac65d4cff86761faa60ec00b0012307267ec883107a26643e74cfb93422302615c00b001230aa66bc00d000e1a6466b847119f313f44e94cf78d521f4267ac5f30ac9307660e87ea99e71ef42d28cd90fcd33c64858cef93422562676c733008d33ae5cc88a899d30384673c99919cb254c4414ce38dca1f9a670c4330a7533660dd8bf919b1337e41c8992910f26744434cdd9326336e4ca88e899af1b343738cd7139d33664e786eb19af071c4dc4cd58dd6314a669c1610785334634c800b000e071c0fe89cf05261b344e94ccf999e0ebc4df4ccf93ae26fc666c2b106fa0d9260fcc1f08e1332e37389d299931efc197880d0fd226d41c682ad17fa0b2c200820504a20aa436c81b6998f127420a4cc58956174a661c2a507fd33061c18364997f0ac41784cbd8592199a65dc1f9137132e600680090a6532de3df800d001600240038bfd06521fac3f485ad0b6e1a644e289c30a66249441b88ab121607e465ac46d137232ce2218cb183b6273a657c997195b2f3c3394cab8a662712654c7bf055a0ca41784ca7907622ba652c5fd09521752651c9c9194314842f985ce993f1cdc0234c9d8daa326e1a287e899331ef42d08c9790321f9a64ac59b0fd9324e2cd87ea99230cec3f44c8f8a36159a646c5a50fcd322e005800905760b6c644cb99117d321e156832305e1321600580071807300c0fc4c35986a22ba641c1b10595310634e8c40936726cc4654c81854a100263fc51d0b9d31f663982b698f712ac2ea48c9907e232263cc5fb00c531c62998c71124931de4dd8c75857631ce4608c71906e26443e74c6f871e011a636c00b00121f44635c99118d3268446082ba98cf0ab419282f298cb20f44954c63901a1faa630c53318bf25744c4892898bb20344eb4c5b925631664a988c698af242c62ac9a11249314e19f87ec98a32f0c4624c4f8a36165c2b285f3139131364c78c4b934a268a624c1b1188f0b2c3da842b0cc931163388c4397ea263a620c00d0016193c5ec87d0987f1e1461ec993187726544c24c39888219c261bc90f186b26244cb4c339016275a4d9c8411363263c3e74001936600044d8805503aa2174618c98d114530be4068c2d865e1fa2615cc1d0fd130a602a84cd00c5309e0058009057530964e18c2388ae3012601cc03115d308621b8498983f305c4584c1d86760aec4dd4c1b8d8e1f9a60cc46d182f20f44884c158e421fda5ffc7c1001a00245ff84571322301441b89c5124a14ca609c4450a9e13643384c11926626544d44c0f8676205c3f44c0d88ae1a4a481c98d12052ffe5fc8bfe9817110c2364c0986463002603c43d0ce1301628d85990acd300e41d89970fa12f5e5eb88c097f700340038bfa98030e342004bff8fa627525fec2ad0f7e0ca41794bfb88da133c2384bf98f82115c36985a50d261ecc2b34bf7917e2fd64d2896297e71ebc29e4bf1883a193a5f7c6650cc61324397804697cb13ac5f24bed8eba018a5f5c07b17d306641684be78f761ee25f2c28100c52f8e08a8117093e1294023822d00c52f86261824f008d2e9e5d38b2a97bf258c4d288a897bb130c3fa4bdb8f6e0d642e74bd992b22f5e4d0899097ab02d40598bcc97a70b6c3398bd191a22f3e4c48968979b07340e78b87970e00125e5c1990ccd2e9e5d384ab16312f2603d82ba978f0d940b085ce978b0ecc1b24ba7974e149458c4bc3907625725e0c0ad05b92efe20e85710a5d2ed60e382da97672ed44974ba7974e08cc5138bb316622c6408b811500c619145c98bbd8e0613b42e64bbb8ada15845a84bb9906e230415c4bb78c821ee25dac84112452ebe33386610dc206d25cfc005034e2e7a5d4c5250ba52e9e5d48baf0f662e9c5d9c5d316312e9e5d48baf0f6a2e9c1b44bb1870e2e4a5d7cba9144e2cc458c84ab175d2e9e5988387174d2ebe3858b93070e0da45d6c7b70ba52eae382870d04b6130c0234ba99632289c08a8ba317262cc25d3ca2716622c641c284a3008d216e42d884f807220b6416884e974b20a40418827904e00125d1c64509561c2a5d0c005173f00e4413899d10992e7616d8b9b931e2e664d288ca972f1abc3264b9592c619c25c9c7290e4e011a5c8c2af06ee0d925c7c7b50f622dda5c6c4570ac12e2e2268b89894a10525c3c0551056267c42d4b8590b601525c1c409080a1c0a5c0c7cb0f9e1a8c1838adc96ff075c031806f00e227fc5bec33102112dee060856696f31a8c3e64b7783b61a4a5bac6af0f992dce04b853e96e30c1c3e74b6f8d461f2a5b6c1b10cc92dae54886a315292da61898a9c96cf2a745b2c31d14c52d8e57f86a316052d862b68b510a7610dc5afcb5f1616163c5724b5f8af215f45744b5d953e15f45514b5b85f20b2c5accb57153a0c4c53f4b5786020c1c5414b5596aa2ce45a0869b16952d565aa8b330d462cda5aac69d0d5e2cfa5a9cb0d0af22c9a5a8cb5116a62bdc2bc8afa96a716142b98b0a96a32c1458a856f165d) (ReplayFast.packedGroup 6 0x31744e08001136e028c00680090fda15b42da85bd0b7616a44e289c31396271c2998923108224bc4d18d5d0bca27442a78807087a110c3a289cf1af719043464c8b93aa31744e08001136e002c004800706820cd41a489bb137a26e415d88bf1182210441b89a311560e8c4eb89d11916202440581bb038e274c4e589cf05261904349868f03fa1d1435f88071386179422b89c69af31a6400680070ada16d42de85bb138a270c4e58cf9197135de420892f0a9d35d600089b71ae716a43f642d78d320b5c18189b90dc21b5466a89cd139e270c2218d271ab219d26b8c6990dbe31da6b7c0270212041c09a8153032133e64928929106e20ec485895d19f211c26b6c1c70746322a68bc56d0b6a345a6b5c5110eae1e82668c00b000e1a6466847838e1e1e0a6b4c9a1115533e66ab8cf89acf30442a74933932a24ca6b2c9a5125d332e34c86e119aa27344e18d2719de332a6b1ccd50da603544dc89cf0376071c6b0cbfd1379334666881f89a9315b400089b706821fb45f989c50ade35226afc00b000e1a9c6ad4bf3812e2fca6aec39d074632a44de4d5b852607f26accbf512ad32ee3de83410b521fac4058d0f1396160c4e240d58d321b7c06a8cba9aaf1a6436c8c769a1f16a4667c0971883146c29e40d59a1e2732000c9b50002275462080ad137a035418c831f1376270466789bf13ae27244e88383022a35565c987fc98ef349c4e640d58002275406a8651801600244df89d713a231dc006800b07061f3c4c8883712b21ff438787210ca22732470c055075a217c4bd88e091b3267c46c4d1d936a1fe43fa8395072634726a9c4430ce135462888c209a9b18f43dc4c418002275405189c718820be4186831f137a27043e28cf29883271c00089d501aa028c6a689c11882002c00489c90f9e14844c8883711820aec6a789ba98831f044e78c41139a26fc4eb89d10e420df43fe4d4f937e27441578d409a9b002c0048d4d0f82273c62089cd137e275c4e887cf0e42264441b88c10576350c4dd4d4d8f9e003400480071322266441b883d124a220c29980e1138a05cc62789ca9a8f002c0048c74984b1aac3608c249a570cdc6404d1d8e62011a4a1c99d1285309661289ce99930a641fb4cb7801a001c35d8d2a996b0abc1bb82ca983b0cdc15283f690c70b641ed4835928e0a1e02a883510c5000606a80a3183a02b405589bd0f7e32d44dd800105f20c446a64001937a32d44dd8d470f7e002c00480070576000446088c7106e20f443e892b01c232e44e285ad139605cc1434cb59a8e1efc19489d7196a34746a64cb599522ff413e81bb0012001c65b89cb196a20ec44080e102ca05cc66489c0996b22bc4878cb49a8f002c004800718ba27046a389bb06220aec460883710fa03840b98d489a8f1efc15689c913a234c62928d409a230f6c3bb8618983313f430c4bfb8d321efc006800719aa1b544e18c19139d24464b189a5121100064de87bf00020a1c0b989cb02ca1efc68189bb001a002c00387eb0fce34441998699138626e45fd81fd116220f4488847109e218e25fdc699001600241e88293057e274c46286d9107627344ae8d26800326f43df8001050f27041978cf28003001c00480e1110220ec48788af137a1efc006800b0fd61f9c68883330d32270c4dc8bfb08da07e40fe828708860002678c7b50e09307606a80a3138e1ef460e82f91a6226f46a38cf11a9b33cc4e04d47983a34c44de87bd18ba270418889bb055a148c6a089d0983b1ef460e89cb0b4233d64e48c2b8a4233d260ecd470f7a00340058009000e30742cd85a5138a270c2998925125620dc41e887d118e038415d81731376270419d8c2b1a9726f4679ccbf137d30766a387bd0012001c6a580e102e6270460e88c5118e20ec41e8cf31256345a6a5c00d001221f44408837107624946798caa9a8f31744e08d471a9330cc4e54d478f7a0034004800702e6038443e8837124a14cc4e2851b0b36159c6a2c4030a7534ce69c89d699e334cc2d289c30b42272c17c87bd001a001c18d89b90fd21a6437386e113a6273427e8d2719e211c2699c2f90f7a1faa684cd090a6d335e49289a1129530ae3de8c2b1997242c455800d0016001c34c8cd703f211c44dc84fd199533ce3de87e70d32146c2b3843d001a001c457890f08da270c6888cbb19e626f2695c4fd08e1328e19487ec81ab15b406a8ca3015a16042bd857f1a6626f2651c56d019a26d44e38d2b13aa16342c989c51396146c65189bf13ae27244e881150a7a026c5c98d4387061ff2695c0a31a56271a687cd0f1a4d350632287b89a571ef469589c30ada27242908d3f889e159a69ec72d008d34ee13d83629a730e343fc4d37933607e4459c83f116534d638c87a4915b26544564cdb99b622b2699c9d51396270c6198d109a631ef4006800b00120be418482ff060a26e44dd89c118ba33fc3f4859b0b4a1a6437089c513862734697cc6117e134b62f488069a5716442c58d299396313c4e24d27801a002c3274d2583622fba691c4370cc1348639687aa99db1cc46764d1d85f21efc006800706220c6c4dd89b917fa076c3f489cf0d321bac4e18c199a3a110c60c896a9a3f1d1c3384d1d8d3206ec0ed86eb139e270c68dc4430ce934662f289ca9a2f32e44e24d158e8e1a6c3394cbf875e)) (q (ReplayFast.packedGroup 6 0x35e26a7c7b705e130ce06a8d4f138a30cc6c389c71972249441b89910f961a646c589c31ae21ad46bf89cf139a18ec0d884030cc9362e06a82d705f230cc6a789c51972249441b89910f9636544de830713821a6400089b70042366411581b1139a1abc6c54d998d320fbc1528c491b2f274c35789cc9b2b1a6406a8001136e028c4da82ad18ce076c4e7869d0d4627344e981b1059e024c31f8bee9b271a6435186af139e273431d8b6c9b23179430c4d8d937a0ab463382f103ae054c22680629b0f035461982d705f200044db80a3136a361c2d385a3138635bc4e58d7f1b1a26f46c7c2ad18ce0bc40eb85230ad6058403185fd1391363618387cb1b1a27026bfc6990d6a1aec35489cd13a635fc4e74d8d932e20ec4878cb71b17275c40889d29b0f035461980a31b0e36266c18d6f938610f46b7845d139d35be3548d6e9b0f028c6c2c44f1b07148c2b34d4f85ae0be406a80a31a9e35e26c0ccdf0f9532c64de8c671ae232c26bfc63b0362198c3c4868c9a9f147c6a74d6f801a001c6b74d7d9312243a6bcc9bb06260c046bacd4b138135c660586a91ad935be2368d6d921e20ec4cb87ca98670b5c06a80a3136a15b461989c50b0a15cc2c489cb138e270c6b689b906160c5c18e89bd1376270464383b7076a018c2fc84530ad135b606a8c33138a16244e18573138e16144e5856d05ae0be400089b70146008408486271abf148c2b24c338ada0b5c17c80d5000226dc0518c33138e15e42be89cb1386313c01089b906160c5c18e89bd137627041568c87012e0f841664c4f85f2035400089b701460424083818b012e270418989ba986715b416b82f901aa313c4dc8317186626ea627c0a30ada146c2b3856509d20b5c17c80d5000226dc4da8c4f0c4e17ec0828063012e26ec1898301138226f41da8b7f05e9313e051856d0a36159c6b680d485af0354051800b00120b5c4dd82bb118220dc4c887cf0ada313c4e285850ae6272c67a89c6989f035416b89bb0016002415d88c1106e26443e687cf0146313c4dc8c250d7a271c4e985791abe272a627c0d505ae26ec00580090576230441b89910f9a1a643e7856d000226dc62789c70af215f44e589c31abe00844e98b790d5e273c4e6843708a21252627c0d505ae26ec00580090576230441b89910f9e15b4051851b189e159c6b6c9cb0b1e113c4e14d638d321a7424c84371399358606a80a3001600246128c6b98d61f3216bc0d505ae15b432842d781aa194406a8001136e028c16b89c70ae615e42be89c51396270c04b8d5f13a6358c08381050042062c6b04d6381aa00044db8339067a35864e0895d1371357e40789d685af035405182d71abb27146abc58519ea272a61acc351971345e313810899f31a6406a8001136e0ce419e89c1137225743e689d313221b6c41b89cd12b2349a66cc43d0d2d32ee62e87d2990b035405182ad05e606ec0ed89b90d823212659c1bb05b5302e00680070d52302a645c7cf1972317662a8990986b24ac3e6883d133130ce00089b7014626d404b851b020e14fc2b38477004d257600580070d7a0a4c3e68c3503f90b5e0008ccf136d035600089b713aa035417c82d712ba1efc4de89bf13ae33444dd82fb13822fee1be87f892bb1fa46bc87ea85af035417c89d5000226dc4da8c5d13820b5c3d887bf137a0bec4dd89bf13ae27441c182cd0126355216bc9d51866272c62e89c101aa028c006800b000e0b5c4dd830f1372257434c87df0dc21bac37389cd1386274c32784fd12b220dc485847108d615dc2c1843d138e323c4e2495d8146275406a82f918ba270416b89bb05f626f418789b91866272c00089b71aea271c3f6856d0b7a345c4e189230bca21044df892f0562153c65982f285af275461989cb18ba270406a82f9000226dc05189b51aba1f7c4ae89c31916271c16b8577137a32a45fe8bfb1add322e05189d501aa31744e082f91aba1f7c4ae89c30d3230cc4e58001136e003400480071afe271465d8cf90a65257634c800b000e33543728d711372274c4ac8303052620dc4de88ab17fa06ec0fb40d593aa00044db800b0012035464587bf0f7a1eec4de89c7139e26fc4eb8cd113760aec45f88c5118e210441d883d12c625744958d1719b21fc434c8d571ae2274c4e18d498e8e354a66cc347069227046b689b899a30e0c3fc4c8b801600246458d79199626ec15d88c1106e1fac4558335068e0d244de89c119a226e2665c3410fd5322e006800b00122fcc4dd82bb118e20f43f3892b1af92fce1a087e881ab275400089b7001a002c0048c5d138230cc4e580d50f7e1ef43dd87d50fae26f44e389cf074617944eb880913a61d1c40389a3108222fc49182bb13762fcc6a48caa81ab275462e89c1001a002c0048c8b0d3203544dd82bb1182336446240d593aa31744e08c8b1abe1f843ef8c33139600044db80a3136a003400480d51ac6271c4e185770a66271404b8107004e332c1078d6081ab275462e89c11916357c00089b7014600340048d7f01aa27144e18cbb0a65357e34c800d001624944948cd9906e20ec455895d1aae193c4e989cd0d8e1b844e78d5f137132ee65d89d681ab03540dd8cd91ac135fe28d8d4e9917275400089b7001a002c0048c8b1aba26ec15d88c7107a24ac3f68d7d8ada16d46554d5d93aa) (ReplayFast.packedGroup 6 0x10dc332866104b21cb402380950a85152606a82d7137620f44dc831d0a9231b445789c5014600044db85a71aae0352457c0d505ae26ec41e89b9063a35822a4c0d5107a26e434c86b70d7a1aac4e689d3139e18ec22b868d0eae274216bc83d1372035418e865101aa2ffc4e38549107a26e418e82d7000226dc051856d0ae615e44e289cb012e32c4612818118e20c744da800b000e25743e689d3132e1b3c288883b115e07f414287a90ebe2fb2638c83d1372035405189cf190a26f41568c3585e20bcc13e81e097ff152406a883d13720c74051800d00122ffc4d189cf184631c44e249a3907a26e406a86ab13452ffe2a48001136e169c06a883d13720c740518c791346273c22b8d82934720f44dc80d50146002c0038cb70f9a26f44cb82ad1076322c179454981aa20f44dc831d0ca2035441e89b9063a00044db8327137a2ffc4e38d75138a16cc04b8579139630942a482d70016001c4ae8cf90f9a274c4c789970a22210441d89a3115e07e40fe82d9050a1ea43a28806984b1adc6ca4bff81aa00044db8327137a20f44dc831d0146002c0038c35184a1f4c65b8997139e20ec5ff8c8b915e06ec0fc4c25907a26e406a80a3184a322c4e24c35800226dc2d380d5064e26f441e89b9063a028c4da8c79196e273c6118457138a159c2b485850f66257467c89cb0d1a30d44e94cb781aa20f44dc8c858016001c0e381f9190322bc41d89970f9931e600089b70b4e20f44dc80d5014626d434c8c250d6e1af435589c5139a274c4e785850c76115c4e5868d0ad230d63af875d18f1302e0c58c80907b028c60582f901aa35e441e89c319ea271c16b8c35190a2702658c0970b5e0412642cd2501aa15f400089b7001a002c0038d710f96273c4c88997106e20ec4928959121e365c23889c509e232dc6c64c35981620f44e180d519ea271c2be80a3060e32c2605c0d5181626ec41e89c319ea271c2be8d46981720f44e180d519ea271c2be82d7000226dc006800b000e32144e08d25186a27143e88991132e20dc41d8959121e302c23889cf09e2347465bc5af139632dc4e982a50da21eac6958d8a9a3b349406a857d0fa6264441b89251b1a365c4e24c85800226dc67a89c7107a270c06a8c85137a35d468e89c50b5e272c6ba89c50afa003400587cf1ae226444cb89cf106e20ec4ac890f196e274c3688d2b139a1ad43274d2b8c7606c42188664990b00044db833d107a270c06a8cf5138e15f46428d71139d347606a8001136e35d46c389c499eb03540518cf50ada352c68e8d791a3a0b5c06a8d6f137a0c1c69989c09a4b035400089b70d7634944e9838b030a34aa6b7c0d519ea15b441e8d6f1a96028c4da8d8e9a3b33d42b68d1d1b2626ea68ec0d5000226dc67a85a3139615b441e89c305ae36644cb883b121e32dc4eb8d1d13a533d60518cf51b1134964da86990d6a1aec35489cd13a6273c31d8d249b331f3c06a4d939a8e03526c4c9cb107a270c06a858f014636226c6c001136e361e04b8d7f8a3e14f26a5c0d5000226dc17c833d1a33351c4dd4b7f854a0fe241ecd7f137603546c389c7000226dc5bf85b3138a365c495883d118e028c6cc856d124a20dc4c88c4f1382309c1808d4a96ff35fc4dd8d87138e366400089b70042028c0848107026a2dfc0504c4f86261f3a5bfc001136e00846bf89bb01aa002c0048b7f1a32313c6354d1996fe03546c389c7139615e468c86e3139a349c6b1cbd90f9534666bf89bb01aa361c4e38d9916fe272c2bc8001136e008405181091b3627040b28d190f9626444c98837107225644a68d270c3227342788c2098db31b406a4b7f800226dc010869916fe10a424a4b7f9afe26ec06a8d8d060226f400089b70042028c6c389c71b3204246c98d9b138205fc34c8451139e1a8c6b189d309ba0a945bf82289b1b35fc4dd8d871b2603546c689c69b3703541898d8d9b1a272a6ccc0d5000226dc005800905f20aec46088c7106e20f44c8892b1b1a272c6cb89c50b72364c3e64d978ae632e26c9c699000226dc01080d51b26125c24a8511086e365a6cac9cd086e150a6c9c0d5000226dc0108d9308a2273a6c9c6a31ac614444e94d8d8af2351a6c3cd7f000226dc01080a30b4e36340848107026a361c0504d8d81aa35fc4dd82f91b0e27146c689cb014600044db85a719e936362c28d469b0f028c2278c049aff035400089b71afe15b42d989c51972249441b89911b0e1f2a6c5c70f0ca627326c3c001136e35fc2d989c51866271c19e802105ae03544da86991b2a26f46ba89c11b1606140bf8d87045608a40d881ad139a011c34e86af139e274c0ec850d00c61d743d44d8b8d3200044db833d0042035405181010126361c20082c90455361e4da82a5053e274c02386af1b2610d44e64d7f81aa30cc4e38001136e0cf401080a3020e025c4e285731972249441b89910f9635fc00089b70146008419e8107012e271408481351866271c06a89b50d32365424b8495137a13146ba8047138206b46c2c29f045535fe61989c701aa00044db80a300420cf40838097138a15cc65c8923108224bc08489b5087a153c68c89c11b1a35d62b98cb9124a20dc4c88b709a33062c68c4c33800226dc05185a71b090b5e06a80a305ae0be461989b906160c746ba4c3381aa0b5c17c80a31866))) (q (q (ReplayFast.packedGroup 6 0x395a74cc4431d2f153c3388e95979e24d2749c07500de10a424c4e919cfe23aa682c7bb1a093a3e03a80730e8a1e9c746c71b1465368603980711b4138262bb8e089bff1d146ff4e3f820627fa6fece3f1bfa282a745c5950fa53a2636f8c209d0f1a6435d8c21142d3a1662687cc9c3b01d403786990d46387424b4c2180ea01bc6104e83887a153a740c7851cff26244c34e7d8d4a354a73dc5771cf3110c73bc4fd08cd39d608589fe9ce71aec2c48e718f9639be62e852e9cdb1cac03a807310121b643d54e6b8a36158262cc63b03621b2c332492b9256316415c4e69815a0c146e983a31be20b72600c07300e20cec6004e679732248a732c6cb0cc1398e16e8bd505b5398642e80549cbf110c2a94c45988a1f2a72ec6c50cc1302618f830d0632284c5058c09140d352e1908d4b1405396e30d895192a6254272cc057012e031272bc51b171939562488a169ca7028c16e4e518f6e12ac5d183610ba9393e21886610cfa10526d7c2f9068e36bc16e4e4d8e1e198a724ce491405392e06782b89c9332dc5174c938f7a324a723c05701ce0312722c76b0e05390e15783649c830e741b683f69c7f01c403782f906020c3450389ff0b3a38f604b810a9c771aec3e64e398fce38de3f6832f104538d6038806f018238ce19a81089c63163c35d8e1b09fa163c30a4e2f8e1e1fda6e6c43d1b9938b603d8e289c5703045f64de18b2637821a6c34d012e0d42714c4170a7d389e0d2864c9c4b16a46654e238b0a1f2a710c07500e6202436687a89c3f1c3c3254e1d88ae28ba70dcd070f95386603a806f1c2f115c36985a5092d38562d287ec9c2716145b74e1181120aea707c6990dd6280c706c1c70ce5382e2c18e0989fa1852467c995119d381e4d48e05932a259a701c7210e053806060832d021134762c680891a3a1f426fec07100de0be418c8dfc9bff1d1c5178a330c821c0a6fec9ff1bf703040844df98b1a0c7c3e74c0980e601c46044df7887a35da6fac03d036937ce1578a0e9be324dc4a988d29bdf071c5014ded881e10242494deb80e201bc17c831f1bd304244ff4de787fe37961d78a0e9bc734743e74de1863e05cc3e786171a0f341c4c94ddf834a193a6eec6990d8e1b645178a37038e376e14981fa9a071efc6814dd98aa2375e6b2898e9bab1b043e84dd3815a15426e5cdcb05713746149877e9b9f10742974dcd8e8a19c26e5cd65117d372621e84929b8f0ccc1794dc58d6a358c5f84dc386da1ff26e0c33f0fd136fe2f286149b7b05a430c4dbb9ac619326a5c07300de0be41868d4a9b732f643264db782e630626dacc73057d23be039806f0d321adc1158a02907f20fc4774db387460b6a6d8c07300e2016402b87e907fe1efc1e24daf815a27fa6d6c329055a0b2a6d5c4fd0ef936a627e87869b4f0ccc1154da58d3a1f2a6d1c07300de076c1104da1873a0ff46cfc37d141d367619184009b37203c3fa4d99882e15025cdcb9b05b9365601d809d05a5364e36688090fd1363e46589a510f536364ec89b500ca01fc0438ba09b170e8c16e4c3b987621fa6c4c2f905bd361e0b6808501b520ae4cf882a90b7216c02a4d838bca15426bcc0ad05bd2e564d28b949aeb05ac1d083da92c70224299484192c621044c787ca9ae306ec3394d6f8bca153a6b4c6d70d19213642680389ac306945f84d5d80e601c417c83011aaf0fdc1d78a0a9a9708a40ed8a0a9a6702242984d2b8d6a10743254d299ac6192a692c3190f9d20a6630864a904f20a44134d218886153a68ec99918ca14c241cc83913261f3a68cc089057133e620e864b18be14ba652c521194933d64088c2499e7143c6904cb7865632c60ed822898df0e446374cab898e13143304c8b9916323e39a87f49917327c3fa4c858f82148c22e8c790d1a15ac3af875d0186018a63cc45d18e31a34636c6930ebe077a41ec83d18da29a43598aea98db1afc3588a72907b20f459b4bff8fea1cd439b8bfe986718ec3324c258fea1ccc3988bff808e268e1c887f892bb0c5400c80e0907b2bc435c8a788ca30d0c0c5810885af028c16b89c101aa20f44dc8651061626f417c8cf2915f16e431b483b871a0b3241bc4550d19194641b80d50ca2346241bc83d137215b441b89c701aa15cc4e2857d138620ec32889bb00160024635483b81aa1af445789d28ca3035432882d7138200044db8339106e271c06a80a30ae615e44e289cb031632c241bc0d5107a26e461989c30d8220ec3e580d5107a26e4360883b000226dc051800d0012001c41b49259ad2230241dc0d5014620ec4e185890b1e34a241dc56d05ae270441e89b901aa028c4da883b06160c5c4de89bb190e0edc1da806308a630142b489c50bf216144e5483b8ada03540518d5d18f220f44dc8001136e028c61189cf196e35844de89bb064e268a16bc0d5107a26e416b89c31076271c2be831d0ca120ee4ae80d5107a26e416b89c30d820c7400089b70146003400480070fa620de4c88997106e20ec492890f08da10f46558bed8b3a323a4aec83d05ae270c4dc80d5063a00044db856d0b12271428d8d611376152604b853c85af20f44dc80d505ae26ec2a4831d1a8d152606a8549138e0b5c4dd883d13720c7400580090ada15cc4e2895d13a631ac457c0d5000226dc4da86990d6e1aac4e689cf0c76) (ReplayFast.packedGroup 6 0x124426487fa8abf2bdc2af87069ea70adc0cc82229e170544062470785d62be429080c50bfe3d4a2afc2eb0cd62bdc2d380210abe2c0c15286e904520794227827704fe125424b840508121e643838b008abf2bdc78587af0abe3d4e5808f5195f23d3e25585cc9e172bdc7858b050042169c05f8afd05d63c7c5504f35889e158278fc74714362c0457c86450a421ee41578a87089e0c042b087cd0bfa3c5c031870f04662e8a78bc991132e26844c48959130e25a4326877f0ce6066478ac2851e2706ec1104f118a421ee2785caf70f7a3c5a68dc87b01bd320e21e8f3485d7286c158832b1a361eb43e187c50f7e2bfc57b8b0505d63c2c34c8b630d3a1aa478982a515fa2b8c6418c7b1e2a2a1c7888a4d1a4a264c4ca894d1e3e3d3a78ec51103123c727a7c16514362bec30c84f11e9a0d941bd83f11e393d360a7812f031d3c461528021030a08ac39781af1e213d2e6b882ec9e93060c08b81629e8f00840c585b902113c2e19582eb05da06ec68d87bf160a1f1457b87c315fe3c2c5718f4588863d0e2be8841908219d2785cd1b0f862bfc19582eb05da06ec3df8b050f8a2bdc3d682b1143631ec3e58997132626244ca8969129a3c1c3398b030e8a0a943748f2716022bec5d585e504623c2c0b2861909e21ea43d283f10e3a0d94097804698f72c1457b856d16a2160452680210ca10bae1958d1b0f7e2c143e28af70f862bfc3d680a305d631ec34c8b630d3a1aa478982a515fa2b8c0b282291906008400b8a87149a160418c8d251e7b339c06f4c7b98f63cf450d8efd97fe2c1a63dcf3d1a360bac051832b0f7e2c143e28af70f862bfc50d8c7b16060a941ff83f9026e0ddc1bc80471e862b8c2be8efd0bc2179457d850f0316170c3174f438dd206e41114c7b9a361f0c57f832b0f7e2c143e28af70f5e1d1c63d8f4315c63c36221857d188931ee3a38af7149a160478685e115f2031c63d8b009e873cf41958d1b0f7e2c143e28af70f862bfc0108f431e1a179457d8f41831616e47a04f438ada2d440c58f4187f63c8c0854f3d9e7a3cfe69e8b029e7b346c3e18aff0e8e0cac3df8b050f8a2bdc79c8f0d0bca3cee79b8afa9e732d4479bc813160d3cd627884909e671dfc0cc828504413cc67828b049e5f1b843f44d1b8656346c5828f050fd20cac15882ef04123cb679483f89e570fec794c37d160d3c962fe8af89e2f1bac2d28f050fdd346e19582b105de075c65f8a1b0f92346c2b68f1715ee2d442be858115c629340108ee30316042c031844d0a0a125c10483f71e470ddc1bd80a09e2f15b450d85230182030c52680630b26116457d85f90ac1346e68d8f1715ed3c8625384149e2f0ac42918d411601346e19582b105de076c57f81d7197e286c78b87450e8e2c0c58082a51e422a1c68d86a915c63c8c7928d251499346e19582b105de076c57f81bb0f96265c4c489691e4a346c5714f2585620cac65f82ef1e2e1d140ed8aff0e8e2c0c15280a30dd23c9c7928afa9e4f206c28887a89e4b263c4d2892f1b053c8e37482b1065632fc17781d7054a3c840108ee30c8a08ac031844d1756141c2498231085606e2790c37717220fdc1b18157025e08c43228063094e011c38e87029e2f0cac15882ef03b62bfc0eb8cbf0146286c78b869916c61a7435482a515fa2b8c6418a871e2a37646928a4d00423b8c031844d0856141c2494f159436179478a8afb1e3f062440d85111e3b1cbc3d54f1b889a3c66215849499070cac158837719053c5e15882ef037632bc3e54c7b822e31ea78aca1b0bc2179457d881b07f60dec1bc80470a1e18d2789caff14361a645b1869d0d561aa457e8a6b15c60a941fb837b06f21cbc788c0471e1f10d43304f0d8f96265c4c78989134a25a449786730aa206ec05182ec9e170ffc69ec811160d2eae1b5836302662eaa39dc70f0f0d1cbe3978d3c8e731ce4022873a916b0a5402a8ed311693c2622388b511ff267447f4f078e8e19ca782c80d160d3c0e0ed82ee9e031acc6e84eff8086010439e43bf8a3a1fe463f83bd8b9a096c0998bdd008d0bd61df805d07790bb617a87b105d9344e3e18d129dfb1aa422187cb1bae155277dc0ad0afe154a75fcebf0ced3be613d82369def2f5c15b42178432085c24c4ef58bc61864779c4cf0a9d3bc61f583e105dd3bbe0218045072d3bb60b083c09dd715bc2974ee98d3a1f34773cc430ce93b9616782cb02720272771c3b7017a0bc2770c4c70a253b7e3738dc09dbb1ef42d28ce29db71b643344ed98a36166c29e4ed1834a3b447134ed78b9e10442e84ed58266174a769c99d10b13b4662882b69d9f2c8c2d88ae69ab319c46ac864a9d9b04e46764ecb887a35ba764c1a11d8f0dbc15b4ec580aa02dc42f897b10f13b0e2978c5f0c9d3b0606581089d7f2f4416d4ebd8d3610742338c5798ae14ba75dc6e51d253ae614987869cab01d4037843d0886395275bc69b0c9534d603a80730eae34d2744c5b11d11249e4ca89269d6b0ac43dc495b932a256a759c383141d21fe4ca887e9d630a4c1ed490d932a243272bc5991cad3abe1ce8e5297370c045cd48d591e22352756c75714653aae4ff80c114153aa65178ea78c8228ca3bbc77707b53a9631d8e9e9d471f0422e8ea1818a15aa74fc2ad0f713a7620e85369d370d0c1fb4e578f82)) (q (ReplayFast.packedGroup 6 0x28644e280ef037208ac36b86eb0dd22bfc5828b5116063d8c3e54e4d9c9a1dfa7bfc131014135566aa83f505d62a842af8f051efe3e1c7c88f99804204027c3cf870f6235541f7836306ca0a7c14c82eb0abe3c142a287af0f5a286c0988047046e109c250841508a21f1a7c9c16507ed35561758aa10abe3c147c38d55149a02b47c98b0310363dd27c9c7b114361dbc79b8f6706fa20726aacf051efe3d1c79f8a1b0ede2074580837d07ee06146aa4f8f846e0d8a7c3c2eb1542157c7828f910abe3dfc7c38f931e0a2c142a28c7b0f96265c4c48969054a2c0c14c8a1b1e8e2bec5808f8f03763c1c57f864108a21a343b0806315f2149408b8cc49f2f1d1421e868c9f1f2c143e585e51602263c4d2892f1f1e2bfc3208e830d253e5601085bd02113e4e7c382a516063dfc1758aa10abe151436b86eb15fe2c1463d87cb1f1e2bec7a38f91949a3df60568f7c9f1f264c4ca89a9132e26244b482eb154217947be87471e0e0b644034f8d80422932644c22b045206640dd82b719120b7a7c3cf291f0e3dfc1758aa10abe15141fb81651e0a2c1463d87cb1332254c4418f8504523cfc0dd87cb131e26944658997131225a47838aff03b23e2452680ad1f170c3416f4f89943605fc0318455160219043b0868c982330446e94f8785d62a842af86eb160a15147bf8c7b0f96265c4c489690dd22c0c36b8aff143227144f48d1f1e0e11145ea8f7c9f0b005c0108a4d015a0c3406f4f8388a21a327c0c5bd0fd93dfe051855f1e0a3df679b8f75960a151457d8b510bca38566ec87ca8abf0bac5508af70abe2bfc22b86d70f82148c70a863b1eaa3d7c3498a87160a06ec0ec83011eaf1f344c789a511963c2e16f80a31ef9385657b855f15fe115c29187c11436385478585670ad6169c2cf8f5705323c927abc3f907fe0dec0aa818e9e172bdc70a8a1b0abe2bfc36b82eb0f82115c78582991eea3d5a785c4570dae148c3e083f907fe1c1c1bb837b06f205440c7859f0372158411185f903b2018a70acaf70abe2bfc22b85230f823c2c14c8e151efb3c942b54f7b8e8a35ec5804e159e160fbc14c8af70abe2bfc3e086d708ae0bac55080a31c2a2c147ba8a4d061a1f344c789a5119603140ab83650f6a1a4c7bcc1bb05bd3dd650d85a7004202fc24b806309be3cb629185609e172bdc2af8aff0dae115c50d87071e162c1c3e08a1b06fa204c7b387b50f6e1a4c2b581d91e493c2e50d8af70abe2bfc38382eb160e0df478583f69c2b1f0436b8e148e0f1f0436b84570b4e0084114849703b2148c2b38561017e137c031455f95ee0bac550855f0e0e1b8c7aa8f5f150e2c141808f2d0f9a265c4c489871e520fe414282a516061d1c3bf870f0fee2c1a7a9c1cd0ce53cb63718f5f160a0bac5508f55150e0c043e689971312261c7968285054a0fbc58187471ee93cb63718f55150e0bac5508f5f160a0c043e68991134223047968a1b160e0df44098f6707ee1ed43db8f4d0856113c20a83670cc21bfc5804f2d8b4e0084083810900f60fd415d819904551c1e57b87071ea63dcc5828e2f16060a947964e2f949a0bac550830d0e8e1f344cb8989130e2c1c1be83f9050a38bc3bf4f779e9a0d927b9c7bd0dd616943f74f538e0e157c57b8f05160a3d4c79f82eb1542293418687cd132e26244b489870e8e3c1c0dd8f73050a0fbc7bac77f0e1e1ff45834f739436088c5808b0706fa204c7b383f7055e3d340dc823106cd3d4e58282eb1542293418687cd132e26244b48afd0dd22c0c3a38d1f087a3d4c2cf848d103a3c5c1be8f718e1e1ff2792ca1b1e4a018c2ff8af89edf092c0dc4f538dd22c0c5828a4d05d62a8418687cd132e26244c38a1b160e0df44098f531ece0d941428299043e1dfc3c2870f09e22c0424884050a46159c2b187ad02b61c0c27680629ea71ec47a94f6b8f5e158a7b3c3651e9a0fda7a9c7b71a7d1c1e57e855f15ee169c010810902fe1c1c2d3802102120bac550866b07ea0fc47a98b051ece1ba4114822b037607940cc82771ed60c045438f6d855e0d8a7b5c7cd1dd2264421e89a1092a25647b4c4170c9d3d9e2d38021020e042409a83f11ea62c141fa8f4705d62a841e38a19138a286c581881d1ec62dd41808a87055e0d8c65a824b008e1ff47b2c44f084e131c2484f638e8e118c0f38991132e3c5c4d089890e221c4c4ac898712d23c1c68f81bb039e10f411081990c9e105c210849111ee13c44c6878511720a527b0c5210ac93d4e3de8f198dd61fb22afc2eb15422bdc50d80a30abe1b8c7aa8a871ebe2c147a983010f9a263c4d288cb05be06ec78c8f569ebb0db40cc82b69e331b8c05f85a7004208a414c806308a63c627a9c6e31ebe2c141758aa11eaa2a1c0518f5d149a0bfc3e68991132e263c4cc89a1131226944a988c1130e232c44182df03763d4c7b08b03054a206c11483f715f6005c0b2859301bd3d863a38f0b07ee031414281570efe0d9438787b51eb13d7e3de8e149ebb3d5454386e30b4e00847ad8b0506021f344c8898f1342269446088cb05be06ec114822707ea06645e4810a9eb71ef43f64f59885619827a9c36d07de3d4a7aac1b11969157e175855f1eaa3d5e583837d1e160fea7aac55f15ee02fc383cb070042169c50d837d07f20fec14c829f030a018c02384530a06) (q (ReplayFast.packedGroup 6 0xa6414f82070d261ed43208f8e92b31f0450d83fd1d963d343da83670d1a1a4c13d81bb1e151fbe57b855f068632243f787b112b22c0c15286e914363ca47898eca92b31ec46bd81e705d62a84231855f05f20d145828343066e2a1c6448a1b0f9a26444cb89a1131225644c389691e52309457e86e31c9a0ff469d8eca9c9b1eb414282111c9934ee50d818919162c1a612cf07039e34ea3f7cc890fde2c0c50d8c25160d3c4e28887ab160e0df46768efd83120ff23f7caf71af6079c1758aa108c6157c17c8345160a0cdc5438c890f9a265c4c489690fde167c78947ef878e2bec3e689911342265c4c48969130e256450d87ef1dfa2bf23f7caf7143227a43f74f138ce210f4784caf90a4617cc2b04d7b8abe0d0c6448a1b0e8a3c2457f84570dae1f0434a868d1af6081c3da86410c762c0c3d48f270f46131c765837d06f21d02784c7450e8e2c0458182a50dd21e8c38d8b06905720ac0024ecb9eee0ff269dc3c7143227147c0864d0c96069c3bf877d052a12c445d842111f7251447d4c8999122bf43718afd160e2c0431e87211eb132262af834505d62a841a18a4d1efa32242af82f9068a0bac5508337150e118c0f38af70f822bfc69d8f3f15ee2c143e68997131225a44c38991134225641e38a1913d22c1c4098afb0fdf2f8c3f74d3b99121f0457f87471e7d32262af834505d62a841a18a4d1efa3222416c295007220b445b4c8999123cfa678ccf106c523de4c688f699132bdc644855f05f20d1458282eb15420cdc54387cd132e26244b48987132226844ac83eb0686118c1e381e7143227a46bd8b0710262bec57c852117c634ec79287ef15fe115c7ab856b03761a4c062841302ae17523f7cf07039e1fba69dcaf71af6118c0f38a1913d2097c3f78aff08ae076434986950f6a34ea3f7c7ef1a3d2f8e57c852114361c3c5808ba304663c942e68be30b9d35ee3a2874715fe2c0422b8d7a9aab098c13082da9913157c17c8345160a0bac55087cd131e26944658343149a32242c080ad05ba200c6ec4c898dd22c0c36b8aff0abe0be41a28b0505d62a8419b8a870f9a265c4c48969130e26444d0895907d6118c1e381e7143227a479b8afb103a3c1c68f8747039e3dc43f74c2984660d8a3f7c64d0efe1df40d3829509ea3c222afc2eb1542286c2af8d550fde1b8c7aa8a871d96293417f8c89053e30a43d68f13160a16043e8899113422304795836d06f60adc0238199086a1992795c7ef1aaa1b8c644829f18521ec43d6829914360fec1b28363025e011c21a86610e4608da789c7b114363e42614c2eb15421fbc7aa8a871d96293417f8d550abe3cbc5828c291e2605947954c2988c6079c50c89e9138a3b2c526855f0fde35547978b050b020bac5508f55150e0bfc3e8899912a6220c056899113422304371898f134a232c16f81bb044e066415b836d07f6059406f801f1086267442c82dd04d2322414c8a1b1eea0eac0c18c2899130bac55087ef1eaa2a1c7658a4d05fe157c05686e31aaa286c1fc83ff06da0dec1bc8165008e10d46448f13160a3cbc3f887ad0f6216dc3308f4d031e1c8c1b5805d046d3c4e2c087d119ce3e12765c2eb15421fbc7aa8a870dc635542af85451436008476587ad0f6238bc5828f4706021f444c889a111823c4c14c829f1e82011c21a86610cca1c8c0cc8237056e0db41b14f4186f606141fd4ecb9aaa3d0457d802105d62a843f78f55150e1b8c2af854514363cbc5828f4706021f444c8898f13422694460892f1e260a6414f8f871f3a06140bf804700c610d42818ecb09253e761fd8f991e470db403d82b89e270fe47ae822a8fdf35542af82eb15423c8c52680ad0fde2c142c0830d0fa226444d088c1131e2694465899912a6220c78982a516063e04142892f132e26244c3877f0aa2201416e48f5933e23d2789c2eb15420fe41ff836d06ee05947898a868fdf3c8c3f787b11aaa286c3758f918fe216dc583837d1f133ddc1fd4f238fde2bf46aa82eb0abe15140108e2f160a3c8c14282a505322c0c7c08f471f121f2c7c88991132e26844c48959130e1e1c278864d0332089c34584931f37105c3254f4180423d027c8c7cb132226844ac864d033207941134f898abe15146aa87ef1c5e0bac36b87c69e8f00847a08b509e4735547178b0500420bac550855f0a8a0fe41ff836d06ee062c5438b511f2138be3758c7b8b7a1fc23f7cd5505d62a842af87ef149a02b47918285054a2c0c63d8b050b020c343e88997131e26244d28987119638bc57f86d71e8e1dfc7c0cb070e1e3de61be87fa9e8f1d1458086411ef21a3a717ce2f160931ee6aa8c7a9e470bac550855f0fde29340568d5507f20ffc1b6837702ca2a1c17f8c7b160a16043e88991131e26644d089a512a6230446588831e270adc16f8f8503323c4a63dc6eb0fd11fbe6aa82eb1542157c2a28f81054a0a6458187ef1f0e3d1c63d8f9b15fe1b5c7c483fb1e463e627cdcb050f96265c4c48969143227144f48f071a3e11145ea8f749f0f35543f780210abe028c7a08f748fdf1bac2de87ee9f0300846aa82eb1542157c2a283c707f20ffc1b6837706f2062c5438f871f022c1463d8f9186021f2c4c88997134226244608969056e066411582210dae1ba40dd8aff1e0e2c0a7c0c6eb1f013e1e0108afd1542) (ReplayFast.packedGroup 6 0x2bf45808f51160d120669e8480891b008424b448195fe3c145828179075e2a8450d83b10766018c266839d078e079c50c89e9160612045718f3b0e8e1a742c784fd0f96265c4c98989132a261c4b489a90f0a1df478388070482073c2f588b489032bfc0bc8b030e8e0f8c7828b0507ce0ebc5508a1b07620ecc031839d160e204c57d84810c4226544d48807091a17842f28af915ee14842d384531d41188634e896713263c1c5bc81bb061a3e34114448d900e17842f28af915ee114c29085608903204c57d8aff02f21d1c7828b050d3a0f8c1f084810ada12343e58f711e2d120657f81790e8e3c14582869d07c60f9c1d78aa1073a0f1c50c89c50c422a1c18087cd1326263c7b18995134a12044d488cb100e0b742f085e5014615a457b462195fe3c14582869d02f20f8c1f383af15420ecc1e38a19138a32d410d8f631b4a3c7c79c420785fe2f020bcc62115c63ca457f820702f232743dd8f1c993b18845718f2915fe081c0bc8f1d1e6e18845718f29193a2bfa79bc62115c63ca457f820702f23c1478ecb050d763c745814f2982f21a6450d86a50d521a7c5818b0515fa0a941a288171e5e0fe43d6837b06f2011c3978cab0f55188679486209e3b1d5c5804ecb8ec22c02310c6210ff22c1a310cd3d1e6e3c14582817916061abc57e86210c761a6440e8f590e422c02686c021021518ae0dd843d0d2518867948f7515fe081c0bc8699143618845828b630d3a0a9457e83fd1e3a0fe41a18ecb0f6a0fe41a183fd1e9a0d9c13d8f590df6243a310c34507f20a94310420782f21a64315820715c6343457f8f31160a1aec35a8b0315fa0a947c34d0d82f21a6450d86a50d521a7c5818b0515fa0a943d183450e5e0dec1fc42079e52081a10bc7c11a19081e31581790d32286c10b82a505320a7c58186211f0a0d8c7988b050d5e2bf410382369e631eec64e4621960605e434c8a1b15fe2d8c34d8b0515fa0d147978e2f0fe21ec42db8f88842f18ac0bc869914360fe41fe834506862c147c08f851d963c9c0c48b030d5e2bf431d8f671f06011c3d784351956198461984c3042e18842e68af88c5705e431582a516063d1c57186bb1e613d1e7828b050c560a9458181790d5e2bf47a386991f0a0fbc14f829906c608dc31d8f769e8f18ac152817916c63cc279fc6ff0ba518ae0bc8f05160a18ac57186bb1e7d18ae794862a91872654461462b9a7a3c14582862b1eea05e458186af15fa1a647a34f679f0a0d8c1278f669e8f18ec2288691040234ee2158c328e7f1f043dc462b9e0a2c140bc8b030d5e2bf41fb8f750c761a647c28a1b06ca0d8c0978d3b1026189c315862d1e8e3e3c1278f7d0e7d3e3e7b380471efb10d4228848e9ecf18ec0d786629e8f3e141b1823308a23d1c25384ee9a7705e434c8f8506c6286c69d8f671efa00840ec822b035e08da7bacf05160a05e469e8b62840f18ec7c2829f08a20d947ba86910e46081c023812f07f53e1e3d1872b160d3e163da87b11f053e0634c8aff16c61a743d18b010e322bf27bec22900423d9c3da87b10d1d3d1e7c180630f623d1a7bbcf751f061ebc3d883630dfe114421584149eeb190433181ff08a21a427abc4350cd134ee320876f02f234ec582881d0d5e2bf47a8c7210ff934ee0bc869914360d143dd83f70d1e1a340ec84510fda117422d8d3a9e8f053c1b24f4182b60d92792c71d0e3e011a789c70f0efd3c26118836282f305e42af4ed397261fea5f1ced300a9243e1278236918313c430c417982f23cfa451c66f05b50bae212847084db09b413582da82f30bac55087ef1e260d0c52681791efa2bda42ec5e51ba505e63f7817915c63c4c1a18a4d05d62a8419b8a871e6e2c142ca8d25131e26944658993132a25344cb8989121e261c4c889a111822bec27e8be309fa0be450c89e90e8a1d3c3a3874d15fe2c043e085230c823c240b4805510ba26344518f250d1e1a340dd843d05be034c2374f2595fe0be40f389e9041a1b2c34b8afd087a11bc06980d705be0aec0cf81d29e273cdc3f78b0502f22b8c7898af70afa1f2c4c98995129a265c4c489870ede2bec40e84fd0bca0df47924f139e261fbc582817915c62c1c4098afb0b1e13f43e589971312261c7a08be397c61df27a0c7450e8e2bfc58087c10c823cae22e868c9e271fbc582817915c62c1c1be881315f6163c27e87cb132e264c4c48995130e2534789877d0f0a0a141fb81650c3217945f18af69e271fbc582817915c6163c3e58993132a25344cb8989130e13f41be8f1315ee1794792c61902ca0fdc1428f710f0d3c4e3a38aff160219043a287ef160a05e4571858f0f96264c4ca894d09fa1f042918f0902ca0fdc1048f0b88ba1a5a784c6190bc23d4242ac039128a2152726ccdf0f9935ee3db83649a77018c0bf85c0991318a43d54c258f46131c3d44959930e26244a7488382aa0ffa42cc0ad05fe0b7c6f885548fdf3c142afcbfb160d05e62af8345160a0d0c5268337150e0bac55081e7078e118c17c87ef015a16043e8898f134a24bc46582dd13d2271450c899912a6220c1d483ab1ba617942f6805510be21644bd899d1122210c00f80dd01be02140bc47ef8abe0be41a28b0505d62a841a18c890f9a3ca44c789a511962bdc3f78aff0dae115c29187c1184a25642cf8f08984b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5401c897696f71f145bd50058b361ef43f35003945a27cc42d5001834a38b27ffc6c115d538b66778cfb0c9e38b415d4ffd8a3616747fdc0c10ac93fe60e281c1170d3fde36087cc9feb13dc30a4ff38cca198412c81b49fe332ac2894fef85260f5a7f6c0c105e107560fe81fb032a07527f5c8ff11e53fa6149897a9fcf2d1427e8aee9fcb35dc4c74fe3882e06646194fe18e421fd27efcfdf15f615c45744fdf8ade15dc5714fdd868e1fc2616c7bf18593f6e6e98aae9fb318ec36387bb0d193f5e31d86609fab1efc3f54fd385121e127e8c7b505e13f3e36687e89f9b1efc7e44fc38f763f0a7e5c7bf0b6a3f2619a87ea9f8f028c1784fbd8b6a3ef27e2c4fd08dd3f0e36987e69f8301b403486189f7f288c03140058846001447e4fbd868e1faa7ddc3350fd13ee63fa87f91f6f0e445c94fb590ee39827d9cbdd082a3ec626487f49f5f1c3c3fa4fad82ea20cc4484fab800a241a7d4c5d7083e14ba7d3cfa7063a0c4c5304fa794ce0c5c5414fa59f4a0c2c18b8a7e9f4b29841808a629f472c647d0c5e5161108be11787089f3f137c27484969f3b103c2b34f9589f613d442d4f9181320e2c1664f8f815a15527c6cf8d14c60c845224f8d861a0c2c5204f8982b6046a7c3c321003207f27c2cf250e053e0603084e51efb1c344c482349ef713a427284149eef137c28c4f7582b604627b3c05d0c093d8e30084ed0c0a01740af876b0cfa159a7afc4ed0ed6180e02e86068c03180c02f86009eab1e343ca87029e9b147c6a04f4782be031a79dc5511be20b7a79ccf391e76163c2ca8a529e772ba42c98a4a9e732cbc52e859115e533367518ccc9e6f190c3464f298d661af459c4f1f836e0b4a013c06f004d3c76593859314a93c5e52880ad15493a8e7518b0b0b02294a768c2490e093a8e2bc8593149d347e202842d191533365978b150af62972645c70313121d0a642c9730ccd31e635e87cc9343290c19a8a7e933f0b3c1668257036d26762d889958da61fb24c9c4ab0829263636f87ec93131c0c127870c92f705cc18d83dc92e7092c0da4953834619324a2c6a11da124ee3218c84926f204c645491f8c8631e248bc5231d45241634d8d1e91f30ebc66648e384de264a00ec0670039006e033801a803f019c00f401d801e007200dc00f0035007e007801e8073238c01c400591c6001245ec8e311792276471889c914f238c453484b91c6212a02ac94500a9224e4a2889290932514424485392f6214a419c97b106520c64bd883091e325ec48f489f92f6241244cc97b11f120be4c6882e912f263444c4877931a21da437c98d10dd211e4c68846912b267c4b94885933e24ea439c99f112d21b64cf886c90d3267444f4867933a21ca42fc99510bd01e64d08078832f23c40cb485791e2215a432c8f1110921864a98936897b262448b84bc832f22540cb407990ca01e242fc86700f1215e434807880ab218402a485390be015201cc8570071214642880389067214c01c400590660012418c831000920be41780049c9f190c7274cf98d3e33e26eec3031bb92f560088bd4979b004c5e64d1d863234725b0c7c916c13aee2d88eba9b0f0c446c34e2f869238ba64dc6e119353c1e1a48f94925f1f0c4974f038f863c0a771c32d1dc533061578cc09d4b1f0c7524e278d42389a6a3c3011a8d313e2bc8c4e8173004405c429780d60a5a0bac06902e905de0348176811f002404740918012024214ac06b052906a600581a88357002c0d540bb802202ea05bc011016d074e00981d283a3004c0e841d580260752223c015088d112e00a844a889300542244423801a108a210c00d08411096006842489ff01b427f401d800e007200dc007003514060368500803f001c00f408d80120232782c6df1ebd3b864068f789d970cec65a499380e6264a750c3371ea930064068c009c6b01d47704e038b5238d269ac6c51a69308e3e08c228a3301d428c451380ea144a28bc0750a2d145603a8514855301cc15442a780e60a9a0c6c0710319064e0388192831f01c40c742ab80e60aaa0c8c071032135be0388f4c9a7b1b843f64c9d835a08da4d2c5811ba5264e12482aa925f0ac478147ef82e60c441ec470790222fea1f0c021021105e60bc8a1b07620ecc031892f02f21fbc1f087af075e286c1d883b300c61c1c3e349878a0612424b3c45f0d2d24be5808af90c821d84254870d06be2ea2465c71b0fed157e27684df0f5112063d184e10f550f862af8d3d02f23c141f08a1b07620ecc03184810d963cec31d8b03160a182c40e88cb125e115422f8ae316a21aec27e8986925f3b2c34648cb8c761d147bd8b0109c6380a240cafd1e763c145828b030d5e05e41f183e107ce0ebc5508a1b07620ecc031839d09022b8c2c784fd0f96263c4d2892f12ce261c4658f7a930f1f2c4cb8989130e1df457c870f160225a625486410ec21c0a465c17914360ec41d9806307c23c145828ae30b1e259c1f483e30e8a232c58086410d2d259e21e845f1ade2bda465c179160a2b8c2c7860b075e2a8450d83b10766018c10788cb15ee16fc2f28ec11ba62932465c5230e0f2c0457c86218bfa12a42e644818c162c143578a1b08aa1b5c7bd8481135226544c98b750f960c345a887071499120640385e516022bdc3208761042d0f860bc83e10902) (ReplayFast.packedGroup 6 0x33fa825c1a520960aea8e3c227045609c415551c59c3e1ff28e1c5a923830d243f551bf852607d28dec0c50acd46ee31a87df0c6146e620e88289b9715d40448dcb1ba546de2ba8e68a2ef0694359829322ee23a41eb51b58216041c0a88190a3671c6c38151b18ade46be0b98d3319ae185a8d6d065034e067c8d5c08b2353107c5d04bb38ade374c5d99006a34f1edc0c8814f2342173a8d2c7611ef9468e27285d2a34305540c84c418b2e31028cfc7250e46011a8cec0970599466e02180410e8146662a98e950ce9465e488846ea32b11145c3519387260e540235191877e1fe48c7c7f5070a0e1c2648046a31b15d44b1518b822a174a495c575011224ac29951898a2218e28c3c5751a652ee65dc88cca30b1ec41b2836b049a0e6a8c1c365049a0daa8c0c77d187a1f328bfce4306d209e4487517d8362198a8bdc2930d7a1e12780cf0122f333bc4c1517792b619328bac51d21c242a4662517382aa06328b8c3290f7e2ff417783bb018d45be0d887250e460b2c1678139008d45b65d38abe973f067c5cf516b86520bba8b4c3391969459e0ab80c4a2cb0b7413482dea2c7076c1998226a2c301f415c5079902e41e28afc6e322bb008424a515b8cb619742654f7d8f6a3df28acc6b70f99455e3ab868ea2ab100c2b351538b2a15fc58a51518d561f328a7c5ad1fa9397621c8e5ca29b01b403384711429452e2878638a2930a8c3d35147901e1fe28a2c58d011234945ebcbd70571450e2b98550a2831abc539513f8be6424a89ec6bb227715f43e551398ae6154489bcdd70f9d44d604480dca267020c41744bd89f212f2898c8191f7944be4328938a1ff20647ea4529810614a487f4d1986223462896c1372257096c1cb4835906a17c260dc7bb183544a62058702a24f38146a94893835605dc449889aa24b246427f51238bf617e4031512180f614ca88fc00f002627c488ec1a503f1446e036806b0f09327e39a8c9ea23340f40d28a28a22f01c403a8638a22b0054889c0110aa544462f98632a21f13fc886c0391241442e20f8711202d24de60a8391126d428631d90a0a2130c5c1878adea20f167c882c51b20d9440e2d590de971b167c5c651018f761b343f650a78b22429a212c42511ee214287fc0b70aa143f618d817307b543ee389877ea1f3070433950f7880a14ea87ad0a90a81420e3649082a1e7211c42850f1a1aa119a877c4fb09721df2819c199206543b60b8812b0c2d43ae03d8540a1d3146c2cc853aa1cf01dc05c50e583322f22871c59d0a79438628e853ca1bf147483650b1a16205da4c6c5bd1319437628d851d1f45436e7fe8a1ca1b301b47ca50d78aaa43566b28908a1a71eec3df8aaaa1a33f040ba8618a19f041c0848135032143360dd8d14932b16f44ca4e33818216a471950cb8b4a2e324cec7bb1339432685985cca18f1c6433050c58cce430e4b9870aa18313ec30a4e2b8f8a38aa85fc6c50c761cac33150bd8aee42ee27e8e09024e186285cc51d1e9d33660dd8cd8a16f006423650b5a152174a859c15b0ba505d60ba90b190a62242857c6190966185a856c4b70c2942ae0ee8696a15304c404d509fa13e1f3a853c019089611ba7e2c015001e3f144f350a5953a204455750a38f821592850c6c9042d353e3e280c11a9e3fea84fc99912a23f0284ed00f1709426e21e846ea133066c15d50978e42199a84ac997179e19da849c5211ff53f4e3a78fd2a123164c3e7508f8b6641b2846c6ab038e422e5ce87cca11312fc2895087940e018a842cff90ce5420e31d8d22a10303043e282f0a0ff1a84327507d8b2634926a3cd47137935162ce8d44a0f701dc2a850798db230b283bc88d170a05d4279c4f30c3135163e280c11a8a2fb27eac32f1fa941d6004800700020372839c9e513d227844ed87bf1f7941c621b86689ffb1f147fe506f8182041a836c4370a7541ae218853aa0d305d477a506781060af2832c0830a61418e2f68550a0c3135c2a74f758ff214747ba83bca0bf1eec34b505d883e216a82dca950e8e2a4282cc36d0ff1415e0b98a42810316145f18b85201e378c297841f109a02044155055883a11b2829c6cf042d41462c28b85201e378c03f882aa09f115c2b54fbb8f7e3eea826d00f200d412e4638ce518ca23146be80890b0e006420e8dcf12ba184c23850498c7a198a823c847038200740fc50278b7a409a822c92b0a613f263de85a91f91410e3e180c1208140fe3e28521207e15ac2fe8062a083169c22b8566a07f117c031503d80ce01ac0fe503b84ca09ac0fa50378b0a40da81ccbe3170a2134807841f0a6d40de7308b85201e20bc81ac0831bc53fee3e28ffaa067105c33350318b0a1f3a817ca0b13fe380c50f502d883a194a815c5a51f8540a63a38ad8a04f1b7c3f34c8d8f7a3232808c3470f7a4042812c5a50931408e04487ef1a020ae2810c16b07b1407e04582b892fb25f43b78754a03b0064238501b8e2213ec3be50198e4228ca80bc1a50ca53dd61c88f7518dd40565a6874716850ef63fc87f5077a173a809c1330272174c76ac4050a810efe3fc87f504b614741df8ed50272011c7bacbdd1eea174a76ac25b0a3a15042648047080a3b52808c5a90fd5403e2ec85d7109d40366be8880a01710f4482500998a20aea7fac5d71fe9401e2c38d3292ef)) (q (ReplayFast.packedGroup 6 0x125c24c8a1b087a105c842893110c231544cc85330f9e01ec17c8d4b1ce9421603a80710a9e17842f28631144d395617c81091a9627fa511c9d900ea01bc03289b526464c849848991132e263c62a8bcf18963594511931d264a285c9858a1b2286153c21e84451caa125c20b86e30db614cc5018a3720f61d1c403814921094c966b28d20a6173a4c36d8437146e39543a38b94944715cc2bc857d1436289c50b930b14454c2699285730afa286c50b9309144728ac86f8a22a64b1f2c991c07500de1a64354930f142d4c862f28a2700e2178403a8630a63b28ac9858a270bca28ac9858a270af24c7298fc0a30aa14c2e9859116a63b36944c78d650a8a015c02d860700b2015c02d854f1caa1014203931b8b9a3efa98cd2bb0a794c5e2a285730afa286c50b805b00ae01c403a86310c124c5628e9313885214ea988c54500e601c4037805900ae016c3e687cb05f215cc2c0857d143627fc50b810b0212025c84380cb06260c5c5098a030dae32da985c69d26164c243e5857314354c2e34e87c9261628fa987c497261b100c24c530b931e312c4cb8bcf132233bc9868a1300ea01c4037880f0c6228dc2f087471a2a2414403843d088639541d18a17082e125c327819526154c364098a3ea617263c6258997179e19ac32389d900ea01c4032880f0c6228dc37785e10e8e345448281e7100e4a7c22283a500aa22940e853098d3a01c4037805900ae016c3e687cb05f215e451391170b0228fc4ff88130216284c04b8313210d4c1e391842f0e0613ac20a5305875e4c140988b90a60b0c8c1665303854a1e8a96ac6cb25a94c063df86e725ff0ccc3f452fd87063db26e7c5891b9d4bde16782cb02724bda97dc2af05964be61bf8381008d4bde12d8046a5eb1abc3e552f38daa314a978c33f0682008a977c37b25db045409d52eb852631e461e877ea5d3146c2cd853aa5cf0abc8ce52e5825e046a971c7f90fea0e1c67652e197260e543fc52df83b21a3a96ece5718464b6e0af80c4a5b3204415287aaa5af19043d882ad055e3df4261840508161a3434b81df18b24b563688742a5a7144440d8638a5a3003400586529f071f0c7c152cf8132046a8d1c51d234631fa966c56f01164b1466b8530a59727fc03152c985f60b6a963c4fb0bae36fa962c1710bb2185a961c40d09294b0609c809aa57f01cc03782250fca088295ec29110b54aee02c805700b614747df52b980ca26d4826c08902e649ec070904d108a007a8d6d1ad0a614ade2d9809aa56b16cc08151e1849a4782959c253055520e641c88e8a56304cc08c52af8e8a1a5a956c24b04694aae09a83fca5530c0477b87cca54f19043e18696a54b0abc1e252a38c824a863e08696a53f17bc1d38806973f107c5cf529d831a18d294dc0ab0bde154281dc1c5207619ca5d0c0ab0aa2050c06d41f190263ee20cec64d0346067494d878703e2038406e8127014e2e8294dd29b024e036c07080a703e220bc3bf891d25054a6e01c8851124220bc27f80a7099e154a94cc1a3033a2e8294bc1a505754a5619583af125d4a4e18c808919f63154299841f228a0aec8f381a724414a460cf82baa51f0cac176528d815a036a945c5b71f854a2662e853298c3022463052878dce1fc28a7c819229d4a16320876323a54a0e26984fea503055c063478b8f1618d293fc6d11a2549f625c920498c310746309212a4f70dbc0d382bea4f317fc2b248c191821242146c28d034607d293bc7470f0931a60d28c68a4eb0edc063527382e6036a938cc550a6549be8668220a4db110c482526b874a0e9c42d5269901a2fea933c80d0fd149963ac8702a2c71b548b1526383b63c0c92f8220a4c313b4381525f84e60aaa92ec32d24b7030465f52598182168c615525783760bda929c29324a549563a38676a4a71d1c3bf524f84d2493a928c195056d493e13083d6a12f18f484b48b9986222e2926cc551b9d492e30d84d10a011de63bc83dca4930e0c16852478aea374a922c8091a09490e40a8d04a483256c327523f852613f43c2523d86de0adc91dc23d07ad215e0418856a4730dbc15c523784660daa91ac55d092143ce879801aa46716243e752319862074a917c2330e1948b614083c2a45708dc1b4522985f60e8405a82dca03f0dc480f52278f9e489666e83d8a44717b421f854e9b17028c6c55221906624fc2ee521f8daa1fb290ec5e309e523b667288eca4371fac3f386e10695486640587f8a42f10742994e9d8b163a72825c0892095363e06e8d8f05bd485640b86e50fe1484e0d286b917e148460ef8696a41f0eac05482dca41b1f3c905cdd70aa5482628e8540a40f186c07084fd003d48161b992039066236a5bfc81116fd18862908620a40315cc3e751ff91aa0b7a8fec903089147ee05a8550a3f3071c1858caf18f147de1c682d0a3eb0ddc1b151f386324512696c74d1a5947c63a685ed100d47be2b98530a3db0f6c09283d6a3d712c4259852ea3d3479c1ec8127024614c28f3c12d025214c28f2c70f1b85478e4cc8951132e39fc3c283cf0c3547861ab8234a3bf0a2c136877ea3bb1d1414151db90261fe28ecc1d7076a0bb28ebc6ff06cd47560d38ec6a3a708cc38251d18a5a0aea829c75720a5473e15d86490a6d473635b81a51b7336e43e651cb82c2056c1b351c99032) (ReplayFast.packedGroup 6 0x16402b805b063e392c50f85c31d5618c2725c81314260c7c02c805700b606f42c0932f1322263c4cd8cfb1aca20fc5198f510aa2283c1b6838307b2392c843532f863e37e43e98a1b0d7616ac50b514597322f022e1c05900ae016c2cb8a1b146645147a843539026284c51b805900ae016c357932f0ada187c3e58991132e263c6778d7d18962e641a98a0b060e0e8c75388070e8e1d3416e8db31f7e28bc05185c313fe02b450f859f0b2e14843e08a17143615ac20e8d2b087a1dc423345c38ada276403289b50b4616e42d78a1f142e286c05a80b31b8a2e140ca882a86a728dc357932f0ada1f2c4cd883f131e35946258997194e264462a861f0c8e204c50989d900ca0b549988a1f26660e941d38353019a16e42d78a17143639548a1841d1cc214cc43b907b016d0d4e5078a1f0d5e15b43e58997179e28cc3e48353142e170c975926d145d4bae3e1909886a71abc2b687cb131e35944cb8bcf146616ac50d91430146283c1ce805900ae016c4008fbf06a61ebc7a74353942627fc18f82b10d5e1f2417b82f1037619cc51781db14060d4c975933587063dc2999c56d0f9228dc71f88070e8a1d1c2a78551145e10f43e1868d0d2e06ec0ed8a030dee0c7414985b907b607ec06989fea6631f1471f805900ae016c50782b11e223efa997c07500e2016402b805b265b18c40de932b943e3aae2f98fbe9bd70c1c6f5831f1d56287a1e9c3d31b5145161b68a0f070645148435329848a25da993d1f31d654c8e0b48616a64312ec297531d902234e2759ceb3140d4c6612083d6a62f1c3c3b987fd06da0f5a988c1bd143d4c2e17b820d05e14c263e58bd90c9d4a6687c8826a21b1ed43d6832b05e13ac688685009237246c2804ea99d661ff2741c7f5147d39d61b682be9c7f19145194de98d4a36aa6f2c4fd083a1df48bc864a984333bc4984bc980e601bc0dd81c714060d143738228944701c403780571d8106f60de8579262e289a0eac07300de076c1988228837b2f2434c8e750146288c5178e3f0d96280c6f487d3131e265c6be8ca71d061b1451b8c21142e2764038806f00ca016402b89b500b63ac403d8077020627fc05580191caa3aa46188de5105e421c0de808501122f8c0ea8a1b051e150c426841709f2407284cc2b11e993aa66108a17144628bc5e48e3f0d8a28dc34c8e7501461b2c5018de90fa6263c75893211caa01bc038807b020627fc00c80ab00ee265c65389d900ca39840de8ea89d632f2434c8e750146288c5178e3f0d96280c6f487d3131e4c845e486991cea028c5118a2f1c7e1b2c5018de90fa6265c653899119f63a0c3628a371842285c02c805700b628cc7588de5210e0ae41b68f51147d37966188a2f14161f0c05189d9136a4a644ff80a7003220bc0de81d50526284c6f28c869d63308450b8a23145e2f2471f86c5146e395462586991cea028c3658a031bd21f4c4cb8ca7132233ec7418a0b13b201947588ea92132281c94c89ff0156006473081bd851206f40fd529980e201bc19381089d63028c4ec807100de019405380b113fe3984084874f065a201c1d28a129d5339d40518a23145e2f2471f86cb140637a44ec89b5105621d47544de980e201bc6f44ea99842285c5118a2f179238fc3628a371caa312c74186cb14061a6473a89d900ca1f4c4cb899b194e20fc75480ab003239843a78289100e09a40fd4ea99416028c038806f13fe02dc0848149027e0cb47588a129d07288c5178bc91c7e1b1451b86cb14061a6473a80a31842285c4ec807100de01944da80ad016a02cc18589ff0fa604240818991131e01ec67d8c4b17323a0c9908e551d4e2e1a741c30b1d053a9e1d4874f100d3a0e02c805700b606fc6d98a13067242648434e559aca488a71fce5517921a6473a8c21142e288c5178a2b262226446778c552532028c038806f083a14cc71f807b140e040c4ff80ad14160ab45f88a3f141e06649244e5594463aa25e4ca23145e3a9c6108a17144628bc73a80a31caa1f3c4c78d65132e35f4653899118aa33bc5e48a2b0d6a4c84741929994364216515805900ae016c7df8a3f141e28cc28e853b082e192c202870f0ba61c2c1ad87fc9d07028c4ec807100de01944da841d0a9e14bc299843d00f604ac83d810313fe02b40688a0b08e21f0c25986930376076c501929903f12f2651f90191842288c5178e75014639543e78997194e264467d8c5500b2015c02d86610cc6105c0cc8e83210e38fc50d8bc9263138fe038806f0a6601ec0448e3e9d07198c0cc8661082e028c72a8a1700e201bc8be8a030d8210c450d8533080601ec08189ff015a006450581f90f8606ec3494e5580e201bc72a4e75a64239d42a846958f5a1a5273acc21142e288c5178861133239d435a86bb145628dc69acd35146539d65119311145d377e3e187b89843288c51793211cea1a64988898f1aca15445118a2f184239d434c9311131e35944c88c5519de377a6f4c2f9064237a26efc0a3145e1b5c5018699264228ac03a807100de42144ff81031bbe105c74184909bbf01ec02c805700b614cc50d80971bbe421a842ca2f0d9e28dc36b8a030d324c8451589d900ea01bc03289b5014e3a0c24884170852286c29785330256192c3278711253139d603a806f261d30865118a2f00ea01c403786c91842))) (q (q (ReplayFast.packedGroup 6 0x3caa1e9c6471be2286c505819d144e287c2f2856f07a639a44ff43d38c8e37c450d819d144e287c2b785e503ce282c1d18065136a03341a48a230b7a285c27e86b1083a42e449189491302242472c852f0c3211c41e9801b0e26445e8078844a173067451385e51c7e312c6b288071a42153c3a28a2f087a1b543464e59833a289c27e856f0bca2764032892312922604472890923d21864963847108ce05ac00d843f1086379c5f1874f0f0937c6505819d144e37c450b84fd1cb2287c2bb90b913fe16d41a48a22a17317941d18173060a4514830c9490c313966039806f00b200f4974851b0b363b6420185671c8e39643f681b90daa07941104df194160e8c0ce8a2700ea01bc02c80570076016c2d88cd50dd6421c24b87ed05f610f41a489ff1be2287c04d8ed89be317942bd8bc11be23e3a0cec19d147d3ad603d82b9012e281a759c7c51d69347e2188d1e9d5701c4037803b1d1b02840854e3b866a1fb26ffc30705c1379e4ec8065136a35de14592bc9ab71b1c3f44c099aee24224d8c07300e20cbc6f349478a4a1ee249eca33095637fa48ac32b1e05136626c90608b871afc00c831b1ab5126e20b866086a700e44a341d589a213643be419d80b2015c02d849b1016203c51d819d145607547df419d8936203c51b880b1476204c509807100ea0d4c2f086310ada067450f85a313fe4cbc4c88cef0b3e285c2cb8a1b097a1ff41b69326897b1c3c695419d8936202c51d880f06a6178402c805700b63efc519819d2172286a0cec49b00e201d44058a3b101e0d4c2f086310ada015c02c805b1f7e07545158a370d5e1f2c4cd883f132231542f685ef1026284c305819d0ffa0db45078383210e0c4c25e80cd1006170a25ec49b101628ec02d805900ae06743fe8a0f0706421c1b691f313fd06760ce849b101628ec0388075101e0d4c2f086310c1628dc02b805900b63efc0ea8a2b0e1e1fcc48a85b913fe149c2b686af0f9626446778a3318aa01944da864d033212f46ca893d0a61067624d880b147601c403a880f06a617843188a3700ae016402d8fbf03aa28ac387856d0d5e36ec24d880b1476204c509807100ea203c1a985e10c62182c51b805700b2016c7df81d514561c3c3f989150b7227fc18f84630ada1abc3e5899119de28cc4cc8ce5131e35945cc89971cfe31544ec8065136a066425e85330a62107c0ce8a030a52282c192893da526421a25ec07b011212f248aca3b0ada1abc3e5899119de34ac50b44bd940e0b443db8f4e8937445c2b687f51c7628ec24d8c0913fe16e42d78a17143612f42ed8e8d146d176e35d87ca897b1c3c4c88cef1a564064515449b80ea01c431a805900ae016c25e849b265512f680c87f489371fe47598e3b147628ac03a80710c6a016c02b85450c121fe41b687f50e1e445c2b6860b13623aac50d85af0b5614744ff8a170d6a1f444c8899719de33ec32691610ada1c3c4ec89b51466067c0d3871b105e28dc48a8e5509360ae449e8a1b00ca26d403d80850a8221442ed841709793ed611a870c936315b44d84eab9c7628ec88b856d0f9e38ec51d807500e218d42f091170ada35942a887f906da1fd4387899119de34ac4cc8ce5132233ec62a856d13b201944da8a170b7227fc05380891a6614cc15f9291173e06944158127108a007c0704b778d962dda743c29307b938ee88b85ad1436168450f85bb13fe16dc50b87f50e1e01d403886350bc215b43fc901914561074519871b146e1ac4325805900ae255c4af8d6518ca15446e985330146282c0448a0718020e0c1e08ca89c3b1d1c51748958d2e1a3410686f683ab0d4c2f081d51436224e28e888b8b9a12ac519452987462f020eac353102628dc519807100ea1784318856d1426182c7a8836d03aa282c18383a31c3a26444c7899b19f62e6441f83d707b20a441498143060e0db4323805900ae016c50783831b66421c92891f318fa407c44941d59426283c7a8836d0e42191c03880750bc218c42b6860b13b2019402c805700b60e0c84383131c3a26444cb899b18aa33ec73f8bcf107e07548f989ff0b4616e450f8a170bde17b429485c3073a0e945c28be3112a222c71d83dd0526280c198892f1aa628ba71dc3cf02ee1dfc01980350e2d170e4ec806507ae0f648f4828b216114a62f685ef13b20194402874f07b247a485843539026284c51b805900ae016c1a98a2b0b860e941d183a71416283c51987211ea20db41c19087062638744c8898f18aa33ec6b28e871d56286c0668e3f13b2019402c805700b60ae415b8fbf0332199c20b8e3b0ada168c2dc852f143e285c29492231f6938ee03a80711c7618c2755c07500e2016402b805b0b5e4cb2743ca3300b2015c02d89ff23e6286c15c8fbf00f6147429e8c41143e4bac517856d0b564c9450b41d59c7e1a6435186bb0d7a198c5178a171406066484181d5057e286c04489fe9c3b1f3c3e68e1d0ada27fc7438df91435368e35e8dd08b870d4c5158813142628dc71f8059007a016c2e189ff1d5626a466f8e1d05f20c1c18e83131416280c50381b11b460ab4165876b0fe60e0c11a870514653aae71f805900ae016c4038a330e8a1c847df8e4b89561c0a71dc5f32621387670e8a1f037a15b42dc87d30d76285a70ec5a31c76285c70e87cc8b87204c509807500e2) (ReplayFast.packedGroup 6 0x645198c01146e26c427e8a0b08de43547c74c0180ea01cc36687570f511f6e5fb8bc914360f4c50986471b423a4c3ed87dd980228fa3edc5b51c8e015c0638a2f143e067451385e5142e15dc22189ff0fb6016c02c803d210e06e43ee8db1865e32fc50747dd945e016450581e510b24afc6f747db80e601c402c805700b61efc3ed87dd14160ffc2008db11f1e0e741bb8939210e23541034e9387a6284c5e48a1b1b42391c0ce805b00ae181c02c803b1d26147c202931a9d27150c29d87af1c1f3ef47074e4780761ef476c859b2022383e67f809a9b430f4c5e98a1297ef2f2450d83d3142616c45fb8a2f1d7628dc3a38a3f101a36847ea8a0b1c1e1ef48028ed925d21fac72384751809383e51785b1033a289c50f8e930bca383c710ce07100d2fde5e48a1b0b620f4c5098fc317a7203451f4bc9947e2f245178e21179228bc1e98a13101a3cc4501805b00b2015c60090871b4201cc0388a370d662fdc5e94daf862a40ba5fbc1a5033a289c17c832f068e282c4ff904b1c22285c45f8e19173236bc50f4bc987a6284c02c805700b64cb451f8c01210e2f2451b869b26660be41978345068e282c50189ff038e06945fb533387a6284c51f880d00e601c45e94bc987a6284c51f880d1b424cb4039807117922f4e6cf840097930be419783451416280c5e486a117a52fde7088bf70ce54cc635c8019063605cc14984fd0c3225344a788ad121a39fc0fe901d0c9236a2997c5b522014cb67258a3ea65733ec15f5327883e39c2988c241048e0f7295ec4bb096a186a949c4b906e225da922c23f052d13ce2f484f29117211400e43d3833a016402b805b248a0f4c2a2860711163efa1e9d29307a54ae692287b8a5274cc450f524580b2015c02d85251f7d45ae156916aa173016402b805b0a423efa6f8c2b11bd714843e287b89b07067451387cd0f9615b42bc8dea928f15bc6c148d9863a45621e9ca0b07a6280c181894720b228bc46c8a3b22b2263c6258df0a10b1c4c426505986061a84747c1c70ce625b446a8db291b328fc4a38a0b07a6280c1d188d9033a289c35c86b3142e28dc70c9245143e15b42de85e513fe304440348d9947e388446c8a369c433ab471048d9928e0f4c5018a0b07460674513829311b223ac4728e7f18961e1440384fd0bca285c70c8a1e91b30f4c5018293128e28fc50583030746067451389d900ca47b41ed83d702d60db43fe870f0efe26144c0895b119e312c3268db31a5a068c0d281c306ea23645c24e4b8e8e28dc4048e8e928f392c517805700b2016c7df87451c7e41643dd8a33210a283c1578946a10b28fc3dd83d31406016402b8e3f00b6421c0d28a0f210a1c143fe8357128d42165018e21146e1acc14987bb033a289c71f80590e1e19340ef8cef0d1e260c3698da9142d4166505819d147e0f4c501830307460f1c51d86b70f9a266c41f9085146e2094149905907ad421650583d314060c0c35b8a3f00b2015c02d9085210e06948e691e5255142165078a331ec30e0c795c71b0ff9392e02b805900b63efc51f87451c7e1d1c51b8e4b146535a60dc822a87a70f4c51b8d690e8a28cc51f805700b2016c7df8e3f1c971c6c7254e59837636ca6b4ca0b033a289c03a806f1ad228ec1838df11352337c3e687cf0d321a7435a856d0af228bc50b849708ae287a6f8ca0b0746016402b819d144e016c40385e10bca28cc7df8a1f0a423d3a6b4c3d3146e28cc51f8cd99012288e38d87f487a7282c1d1819d144e01d4039806f07a6288c66c8a3b0f7a1eec50f8a2f0bca1a6c40389a91c0a354c4828d15142e10f40dd86eb092e1f741144cd98ede0e8c0ce8a27078e1f241838b750d5e20944c7899b189620fc4038a3f0fea1fe4387836d230218441ec4a238f5e067402c805700b61d1c5198a2f0f82181c7a78fbe87a71dbc50583a3033a289c1e383d3147620941838b75133620fc511817307b20db43fc8a3e944706745138a3b060e2dd44c78d651732312c4c88cef0d5e0e8c32389ff1446286c66c82dd100e028c2f085e521ba287c2ce856499b327fc71f87450e8e28bc66c8a1f0b3a421266cc307033a289c71f85e50af2153c66c8db2944728ec5ba898f1aca312c0ce8a271c7e149c2c28a23143e17940de854f100e16fc21e87450e8e35a45174a2393fe2dd44c78b991896079c02c805700b615145118a170b4e37c416e880701463efc2f08f609be338fc3a28747145e1b5c10b4a23833a289c2c28b75131e312c69689971afa39fc4c88c550d5e01944da84fd083a11c4233801b1086211447f844b0e8e460480d8dcf0e26176442743d38ede067451383c70c8e38fc02c803d00b637c450d83d3144627fc1a485a91d56332c6298cd510461a6436a8a17145e1dac3a38de50e1e28cc38287fd070608d2511c3d30c8e37c450d8a0b0746067451389d900ca016402b89b500b6161c0b98305144617842f485eb1f7e3cac474894d07b20f6c11f828b170a403c30d84fd1f2a285c1b88e589e5714845058305033a289c2c388cf121a3cac27e86b1083a119c21e8e530ad53cae461887f124e0674513858703ce285c95c8e598dd616946298a0694470c140ce8a2702e6161c1d18a23135226b44d788cf12a220fc962861907b613ec27a920f1bcd288e1d18e3f100e1d143a38a2f0daa)) (q (ReplayFast.packedGroup 6 0x7041818dae8383280c2a2902f063636ba0cdc6991b4228ec01f8a2b0dc21b1c2a292e90076243446788ad10fe06745138a1b0b0628bc50187bd09fa066c505902f055a0ca47018019203a10646d8819903fa07e461a828f0382028c6c680dc9b630ab4772419b807e28ac3708a03033627fc00c8ddd1b5f1f74509419b807e28ac3708a030d8e28bc0e3807100de0d042d4810901460b7a01dc8cf10fe286c5178a030f7a1514038806f00b2015c01d805b210e36bc6d881c703360b7c4ff80a30b5202840814db19406016c02c8057210e36bc0ce8a270b06282c817808912ba00640b980dd1426028c6d84daf85fa36ba6d0cda119be06745138df38b1e176a6d0c19d0f921dbc6d0870f1b3e37be4128e829b3f28fc01f8a2b1466367c7a84da1930a067451384fd0d321df43c38a3f0e8a3684519803f145638fc02c803d0e421c147a8837d0469368601f8a2b14260a4c50186cb1c39086602d805900ae421c0ce8a270b0a264462a87c9147e34cc77589ff082e1514293803f145638fc01e8a330e42199c0da803f1456067471f86610cce1b8c10c85bf1d55365636c8c0e9b1306748188a269aaf022417f82b89a970cf41674c23866e0b2a603c3a325913006121823f03e911068ff896c85871b1c3dd87ec8337071c0ce8a2709fa164400c88ad119e24340fd81f905be11bc144819b08820b0a5fbc8171fb90dd6901837497a7301c24849b18b6614f2477c07b05a522d662a852e91270cf42d980971a191f6e677864c87a70f641ee8263052d0b0e4ec8065136a02a40528b8680e70654326403f80e601c402c805700b60f4c50987db147600fc8438bd31322263c67d8b9911261a6434e86b50d5e0b0c4d88a2f142e28dc50589ff1a9622d415b8e1106da286c47782dd073a0ff44088a3e91df028c0568c23143d22d644989b113fe0b0c50587db14761abc51b86b5142e1a7451786b714061a645e9898f173238fc039806f033223bc11281bb1b1202b450f8ead042d224e51f87db1476016c02c8057007e421c45a8a0f1406224c4ff831907a6284c1be8f71239922d65078a3f03ce016c02c8057007e421c3ed8a3b112627fc18c8bd3131e2e641e98a130c8e01cc038837d17ee282c6008d5707fa204451b88b500f6022450d8f7117a6264467792bb1f36150245acbd3131e2e6402d805900ae00fc84387db1476224c4ff8319241e067451385931332254467289971cfe264467d83d313b201944da82bb0572069c7b88d5d116a1dfc3c3826d1f2a3984092812d108e481a45ac9d900ca355445a4d5d89ea1d348c04d5787a6284c1f187f898030df45fb8a0b00e601c4037803d07ee0e7416d81bb037208825fbc07300e20cac1d783f691270f4c509807300e228fc507837d1126280c1a18bf71aad224e02d805900ae00fc84387db1476283c1e98a13147e0df46ae8c011126286c5e9899119f601944da81a5239a0adc15d9309048e022c93e4bf78fb628ec02d805900ae00fc843830107a6284c5e9898f1732264467d807300e201bc6ca8199034a280c11081bb05b60b7c1ce80a307ee3c8c080489380b6016402b819d17ee167430388931f7d3656039807100de4aa415d836d00f60fdc757810097ef2f4c4c78b99132233ec02d805900ae00fc84387db14760f4c509807100de06f45fb4c0197a6263c5cc899119f6016c02c8057007e421c3ed8a3b07a6284c0ce8a2700e201bc2b685850af2286c5fbca1f0a3638046fe8a0b17ee0d0c50181a5057601ec29e4bf780e601c403781090216028c75a8e4105b92f4e02d805900ae00fc84387db14760674513907d13fe26c43e58e230f9a15b42bc8a1b1bfa287a4d8c03f0fb628ec1e98a130c8e00f435b8a03068606e447742c38fb628ec1e98a1300e601bc34c86b70d3a392201fca3f07a6284c1c687fd007e0f4c509838d058600ec4d88df3013a0b424d8c3d314261c3c3ed8a3b033a289c01f8a1b0b0a01c41c6807313620ff44088bd3146d26c616187db14760674513803f143616141e98a13071a26c43878d39263a0f8c51b8d9517a71abc5e4c1991b7526c61e98a1310bb0e343fe42c3807e286c1e98a13071a1f6c51d807300e20ce41fb8401102228dc35782c3059606647b8819d144e1f6c51d85851b750b0e02c8057055a4a9201fc3d314260e34039807100b2015c01f8339233a4b9c1fb82ad078900fe1e98a13071a1ff44ff83d314260e347b88647007a00fc98e8a370e7a26c420b82c3033a289c1e987db1476149c35785930f96264467789971cfe2f3c5e4885d145d2f263a3864d0ce61dfc3be901b04c208f40f4829509fa108447d88ba90bb067451387db1476164c35787cb131e35943e087c3143e217450549b1833a289c3ed8a3b13fe164c1e98a13263a28dc35787cb132233bc1c691c4858701cc038805900ae147c7a68541055a0abc16183c507ed1f6e5e48a1b07a6284c01d87db0f7626c46bf8bd31c1d26c61e98a130fba2f2450d859b143e16d44ff87db0f762fdc50b83d3142638fc039807100b2015c02d9087180210f46d08f311406069435c8315003226c450580ad19d606ec34987e507fe10041ce836d228a22fc15b4ceb85be33ac0fc4c0187a6284c5e98bc91436166c50f819d144e17942da89ff0ada1f6c5fb8a1707a6284c7988a030d72) (q (ReplayFast.packedGroup 6 0x1a5434847658eca01843b34d358d62379268fc30f22ed342e35c904a973f002c5cf4a3f8d5647e251dc015232928de0098ff8946712749834a2f8b123712515c2b122e1289e18b91cc943f0bfc6e5417580d205d250dc4091a3d285e4e79002942715dc90e4a0f861e3b22505c72d1cb9281e359910a93ff146c6a249d98b063fd24a9c6a112a526d62768f80932b1b047c3493d8f663e7248fc51f1c9d20de3e0891e8fbb1f04820419d8f76265203ac7c524b101c619591d880df09dc11a4065892a137424c4063906e016e01d806280b300ec6854057960e251c58b403f836a199a01dc19d142600fc515803b142e015c36f86db078e38746f740579426016c02c80571a6a421c032806f06260c4451d8ead13fd01be0378a3b00ca1efc49e406f9b3e01d40ce8a270b0a28fc01f8a2b1c7e01c451b87dd0cc21f3c4c88cfb00dd01c60ce8a270b0a016c02c80571a6a421c0388c7d0ede28fc509836d033a1f241e38218927b019450782b1140d01d60ce8a1300b6016402b8d35210e1f240388a3f078e00fc5158e3f0cc601d43ee82b706da086641287f880eb016c02c80571a6a421c01f8a2b0076285c71f8665086e286c0328417033a289c4638cfb18ca264403a8a3b1d5a27fc2c3896280eb00fc515803b142e38fc33284371b12286a038c03f145638fc5174065947e284c02d805900ae34d4843803f145638fc50582fb00e228ec49e856d0f9e264467d80651b0601be02d805900ae34d4843803f1456066432f8e4080cb016c02c80571a6a421c5058a1305f601c451d819d144e24f42b687cf131e2e6401d8a171b16286c51985a7143e48a44c88cfb203e266c41f8d65007e28ac71f89d900ea01bc03289b50cca198424981990fba10f415b8219146e153c1b785d7201e178c3078de7170a0e7c1ed4d8b9426016c02c80571a6a421c50582fb00e228ec49e856d0f9e264467d803b142e00fc5158e3f086e19940cc92bb21d60aea519ca131a6a01c44ff805b00b2015c8438a0b05f628ec49e856d0f9e264467d803f145638fc0448e110332199420b9270927b00fc515803b142e01d4037893c80e3282c01f8a2b1c7e01c4517c1991b05280e432892c80e3392c0ce8a27142600fc5158a3f00b6016402b8d35210e00ec50b8e8914360bec03a806f1f7e01c44ff808902e638444638ce501b602b450f85a5127b10ac24c4071942601c44d4819d144e00fc5158e6d146e00ec50b8e891a6a16f4755834914063abc5178e19143e0e8c2f288071466380c49e407180b6016402b8d35210e00fc515803b142e3a2450d8a1305f601c403788c3119e0aec708807b13fe16f46c581029d5f00fc5158e6d146e284c149805b00b2015c69a908705f61a9c0e381f511522e646d94e4b833a289c509803f145628fc7368a370076285c7448a1b00b6016402b8d35210e0bec03a806f0ada15bc2c38497143e27fc21e84571e0a28bc1a48a030d4e071c1d18e4b1d7d3ab601d8a17007e28ac754c7bf066a26326cfca1b1c3a367a749c1e50451367e01d8a17007e28ac71f8d229427367c5094e83886e1502723c07b0599360e70e86629a6b28fc70e8ea8940f38fc95c403b807628fa01ec2fb056d00ee01e87dd1d5200fc515803d1cda28ec69a8d83131e2e646cf8a13007638fc02c805700b6421c1898e470dba1b145018a2f141e281c50f84071d66282c724c3a3038e4b22723c03f145600f43ee8e3f0cc606646cf8a13007e28ac01e8e6d14760c4c69a8d83132233ec3ee8e419b860ada69ac03f145600f47368a3b0d5234d45174d839b3e360c5094e0f8dba45f201ec03f145600ec218803c975b110c2338b95121100f6519805700b2016c01d8e1d08c610147df84071c7e00f45c1870b0ed608d470787b906c22eb2707c19d0f761f0451d8e0f143d37d63be81ed987a1f4a01dce3f007e28ac01d8e1d0cc106f600c831b03f900ee01f8a2b0d3200ec50f81bd14761b6437086c7146e280c0f68a2e9b1b1f9408141ed8886067451384fd0aee276403289b50bca1d1c5ca89491302242485d86190f0a1df4237846705120a4c14784b9003207b4427867720ee2f3c0a089ab100d06f60ce803b143e118c01f8a2b0f9236343658e41037a16fc2e28df5012e4aec2a04e41807e28ac71f86671c3b380c5194d819b022612707c5bf0379380e01f8a2b0e4228fa6c6c19d144e28bc01d8a1f0aee1a643e5898f0bca4c92503c19d144e15dc2f287d3264a263a01dc03f145600ec51b86d90dba1b1451d8a031b1a0be418b83210616281c4ff8a0b055a1f146d0c0c11869363601d8a370fba00fc51586d914761b14517819d144e163c36e8a030d3201646c68a0703c236846d78a0b038e1f4c4cb8bcf146600fc5158e3f00b200f433987450e0a08d451f8dfd87063d426eecb9905bd36be15687c501820c9c1794da1807e28ac71f87dd0cce42e40cc819d144e28ec2c789ff0032300c0e38a0b0f8a38fc74f4d8d807628dc3ee803f14561b7415a803f145638fc6fa86668fbb00fc515872b147d066e0e38db280771a6401f8a2b1b4228ec37086c7007626140cd803f14561f7480c8a3e8fbb00fc5158e3f007a2eba0cdca2f1406067451384fd033507063a5909c83371f74509829324ed00ee6d08a3b25d200fc51586c70dc2280c34c803b0336) (ReplayFast.packedGroup 6 0x1f1c3dc53f985960b4419e809ca7ef4fdc9fc8a4d0af62bea9fcc56f0aea294a9fbcb0b15ee161c52753f5870e011a9f9c2af21514fc63e08566a7df045409c8368a7db2f3416d53eb808e128c7c253e9855e1c1438e8f251f2b49cc7ca53e784fa0f0a9f2c15701954f8e0d2830f03f13b2640d8ec8a7c31a743398c430f994f7e36d8d229e9f14947a753dd83620cdc169514b9036452a9edc4c50c714f6614c83b507fd4f5e15286d1045149261579248a7ab14749e9c4050ba531ce2a0853b00f615b463982b8a02714743fc87f52026327a9e8c7590eb6016a9e7cf2517054f362138493097e10529b9c04707124dca457c511115d4f2e2d5906ca7931ed416753c7882e31620f6c6bb063a0a4c0f653c5a6a616742a453c3835a0b4a9e0c0bf00b54efe0b8817321e54ef6422801a9d573aac1ed41ed8b1e07b46d453bb8d2e1a4431d86f6a77318ec365868e9fdf0c747f7537d88ae4df29dbc27d03bd4ed62028492a767056c158836b1e82093411b53b186e20f729d7c32d05d93e3e2cc8f8ea75b22ec1e953ab83ae0bda9d4c1d705d94e9e2a080e90a754e9630f853aa7471b5c2288b8ea74302f4176539f8b1a16245254b778c762dda9cec3af06c94e6e63787faa6ab04d40c751478fea4d548a35399876e0ed402d53978ec61d8402d53958f521e8412a82a6912f225c4285393994e07ea9c8c2ad064a3c0a9c7c2ad064a3daa9c6cbe31086007a9c5c229044e09441555389855a0c946f75387808e10e429d5385808604d428a8630a7073b949c0c09d008206da673c32100321f4c67380dca6ff0944154537d8dae1a429bdc5af0a794de62298568a09717dc82553778ba617340ad860697672ecc0568e11143e17642eb8de7034e48129bac2350e114b6636892d8a41715cc905931ca6e7024c16653718706350c166809319d93dae0ed87c305e515a67b58568a6df1634692438987160e24023536d9db24ba409c936b8992011a9b3d3670b9d4da628e8c7f26cf173408a84a3008d4d964c4806e9a030f5c68082b6a6c70cd41998022a6c31ef42cd8e6a9e130e14784535f8dd616c419987eca6bb0c9415692f6a6b74d6c524830714894d6e18f830d15394d6652c831f15b545ce31c91730c5d43f614990fca6af1fe43fa93558e62464a9a9c51b0a3a2c229a8cc9f0ff94d3e1b4815902354d361bd8379008d4d2e3fe9349870e4d1e1c28046a68b1fe43fa8387193d0d36165834d05a14d0e40792e2a6830ebc177533f88862b9a98cc247263148ee121923a837f0c0c0df8db29f6f0d7c878403b80763eda978c03b25e14bde01d92f6a5f700ec97d52e380764b8a0f8c03b03e1464601d9190a31f00ec8c751938076464a891c03b2245327e01d8c9ea33f00ec8cf4ed380763b4a49bc03b126d45be01d916e877b00ec1de43bf80760efa81fc03b207d3dd601d8f749f7300ec7dc4f8580763e12397c03b0e5d2eae01d8baa9e4b00ec7924ecd80763b3249dc03b127533b601d8cec97ff00ec5ff4c6f807631ba67ac03b19e92f8601d8be097df00ec5f740238076008a012c03b00492f9601d8be4808f00ec0234b9380762e4a5d8c03b17614cf615b82bb0c9e04a425c8850a6771a740d3864d048e0ada99cc6cf0eba115434853378d3a192a6fdc3311bf54cce38d8708a65b025c09b919d0f6e14f2992c31316f14c762b987ca9cbf15f472f531b84ae06e27f6c3311fd94c1e1889160a5f3096416852e1941e213a95fc4c90a814aee01d81b122fa199426492f6a57316242ed52a587462b72943c7af20d949ce01d92f8a4e3096c12c82d29e3f024c19c8f1e9d6318548768eb0a4b300ec5c98704a43f15842b585a70189487601d8525008e127c2e6478b8f121e2a6c5c03b0f860bcc3498d8b0d1d3d060b08f40a40f0e8c5708ecb1595235e17e81c70d420694327895712c22fd45cc88b3119219cc33a82db05be40ec0fa82b70576135c0a4823f079204a45f188d6a3ff1ec43da91f98d263cdc8ecc27f03bd47362bb8d20a38b201c70386729c431d1c7108d14a35f0e8c40351958a4a2c92734c5e51cd136e63578db8a2ef0e0c55e51718e161c0c13d8234a1f70a4487d510ba1e21c22436c86d10e943c613c8234a1d700ec97087f4a1ab00ec4068fb8a1771eec90f50b992d621842bb85e51a4142760e386ad0ce942261a28817250d421e3348499004206d283bc4a7046d412e01d84a3008e044c2e74c0d8dae3032820c6330c6a167c28a502f82ae046280cc1350319400e2f58b849ff31b143474ff58b121ad420e84669f2b04541b44f8f88a615826c1c6e91b053e1e1868a7e9f0313d43be4f23909a477c5f14ec9831618da75dc1610c693ad61a48d0c9d5f136c8444ead8f4609241534625807618940c48f250f4d3aae0b590d89d1316842b04e7789d20162736c41d1cbb110c34f8d589c9f2b040d28a649c971ac420e85831ced390634f869b15e138fe33886a10d3629e270ec5cd1c33136c25f85169c07161c8d74def83ae0bba6f3c089062249ca6f2c191032604d401081069b9704e41cd4dc5866607826cfc56f0d36110c20e84fd21e234825dccbb91781362e0ae8be49b1300841154d83804208a26a2c27f00b5342e061856494670c54685493d8c8a28ca294c3050a511d9e3d6893c8d2b00ec09880468d23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf4a0b805b2686181c5a3941f0f8a46849d5541f84722a4c4e89447283d5556aaa8aeea82f17842fe85f516a2505aab2c7fd2ab946867f680a30ab63ce48d0899919ca2a4c5808adb1656379c52c5561880a14942e981152ac25572ab1c42f2ac34d1c3fe555f931e3594a61555d880a10245de8b48aab72ac41d18adea8a351443e555598f96388caabc58915d1555659e8b11288e34825b3cb67060e0c2c5334bbd8a4a43245de94d700b5554658095511525554e85c8d52aaa32ab45888a1f14b1553e38583610f7155362e9954b86b61c2aa6dd3e51526040ca9f8b051562536c58a553faa7e2c02aa4c5cd0b9e130408a8046aa8f2ab41d18adaaa8b045c1b55543968e2cd45498a77155a0694954554189d213b434b553fa3e62962a9ec3850ff952dea5b8a7caa774a94557553995b20e8c55555378ae64a22743cb4515b63a1c53b5535855e0ddca0c55338f9602b46ec553185a203f4165552f968e2b6c46c8a76aa5b045c2fb85d0aa571c0ca6b876a8c07018430155298a3a531429e552796862cec5a68a7d15c22acca92c74720b1548e5308e0d14fd515628e840529893916a6b8bbd1c893b0e2b78ec29fbf3f7c572945515ed548616882cb06820272a8fc7b72a3b174c8648118a3431f2c3e68f3905f208e40608d4f23420412a8cc7cd063a546273ccb43162e2d345988e7915e9546e05e805aaa3329b498e8a6aaa2f148455d55158a4217cc2e654bb9886354a8a9d4bb22a6160457255138b5e1522611c38918455446290848508ea121c2f986310ad2062481785ceaa1f305c4c5550d8f5e4322a83c15f2a0d542e55385e5154554261d18ab4aa0f055c2e855058276011aa81c5f70ba2053c31a5501812a14f25dec4a9177949862549260a9ff2afc2f28abaa05340a456e54fd855a0c9416554fb8c1a1e12a7cc30117ad53de2f985210b9e51342b454f59ebe1732a79c4a90bea1732a78cb111ba62962120c78504821df2a77d48f162a2c142ba8a5ca91f523c57b8581149953b656c8e8714e9309e61389baa9d708241fb54e995fe2bdc57d91cd15c54aae09c92aaa9cf022494454e59f822892a1dd43b1501225e44b81a8a9c74a240958e70a9c3073c0598a3a97af2f5c3e649a5959226944c7943e934b35944d28a9aa9bf1fd4a138824a9bb0d444cf54db943e2972a6cca9906022acaa6bc70304f61c2aa6ac30106322912a69cb071532258c52f54d180ba1daaa67c05b03ae0bbc17b8331018d53360d682caa99717cc73554c9956a0e8c54d54c7838e4f82a62c5cd297a174aa61cb171686348457a54c18f6e1ebc17b82ef064e3d1aa5fd3d521c252f60ad9432a977293c2be8a4aa7571f149d554b9965e29742c38b0484732d5c5b48a7e83c7078c11c8282a96f069454c54b5968a1d1c59e44ef8bea13baa59c3bb0772016aa2ed45d26c152c615887bf0f7148ae1dc82b1245551f60b0947ca95f1f042b054ad95520c0454754ab8562377aa54c2310e15529e58885e5165552963208b48a947459c2b45435855e50d2a50d43904621c1438584a90ed50d7e1af85d4a93f13b43b5549d86164232a4dc80d17fd52660b087c10bfa016402d82810d2d525e16882cb064e0272a43c05f290d52561929462a9272aec0568a46a9230e249ee5425855a5092a47c58d0ae6293aa46c327059532ee65d852ea9170c9ca31548987120b32a43c061078952165988579162d520e4068fd4a9032034808547f960e2c5c5a794798ae639c2a1ad27305a14ffe18387cc845f08bc9ff910b880a50d4a3c910b28f651f6276805aa8f71c0c38487b306be174aa3cc5cd0ba21ecc1af870aa8ef121c29e422f845e4ffa885c281170526d6554830d14a908be2029435045e016c29285cd081226d2117c281045e442aa3ac7fd070a0e1c2178046a8e726a466f8e22a8e310142e6546f8ad615842d49166a8db5144571857d15ed51ae2be857315c551a65618747158d519e7d387cca8cb41d44db49a5957626945235463855a0b3aa30ce4f1501516e2cb945aa8bf110c6ac545d8bfa016aa2dc7c51cd6116402d5459867a0b32a0bd457131e505aa2bcd65174e2bbc59e91cd1621484636a87bb242151562c18b0aa7ff2b14202852527fd507e3e68991132e33bc67d8d7d229a507c59a8b0115b6192c0d39453a03e25da5b4cb6915620bec56f4b6996ae2da2a28d31d0b122b923eac7d50f71513e156883aa89b04cc817544b960e388c5985449960e4c7458b544795de16245805445890a131421d5443a63a2c02a20c16102b231faa1fd35b0f99507e4c88cef283d50f653688d915a150ee5648ab923e6291aa1cc28104f21c12a1bc81b0f4d50d60b081590ba150ce0988118a8632d7c5798b150aee2cbaa17c64b158150b629087c50ac14a2694487caa857041c0848135014150a65818a9512c6296aa13cc6f0ff950961c4942386460b2aa10c48708ea1582a0fc64f166950760d28a76a8373e943e6541986724672a0bc7cb168d50564cd883f174e2b6c54987ef14b1504e19f82caa8232cec4fd8a3d168629f455988d71531503e58b85e516615006a008b0ca81b2ca42f28b0ea8172c4c2f28b2ca8132cfc2218af0a80f287c52f5405962a17945974b5396a62ce2a01c7fd0fea0df441254018bca2c9a9ffc5d306aa4ff63fe8b48a7f7) (ReplayFast.packedGroup 6 0x19d2afbc80f144557d625184caabe7221c413810f10ad3de67bc8b4926ae1e546a18ac4abe314742d5853a9c3f1a6420b8e1f043d4086427837520422e12af7c24b036d254e98c8952abdb111c33a55eb8b1a036aa29d00f02e2186a8a3c80f228d4cf6264821e915f206c0c588ae9ef332143b78699169228c44fa89d1166a2cf45498a77144e069418b870f0f9a087c4c88cfb2bd62c044b88adb10223de45625133862e1c544ba885501160aea4b8c1a5062e1f344c88cef0c9e289c25c8997179e329c81d899b107e33ec899875112e20e9c98c945292e30c5c5f1897126761c52899c1a5062e1f344c88cef132e2f3c67d8a2721f2283c99e9133057557ae90487fd00f639d2af4c08b06e20afaaf3c80f0ff557960a7812f0319578e90485b3215157862cc942cabbf028c06f539fa73e29342ca8ae2abbb2adc2c48ab8a2b70c7418f8a409a9357747a84c858cb2352464287210c7a456cad055dd84ae1c8431e9193094645c2642cc851589576e567931d15a132865a28b2b1fce1df2642cd49190a1c8464f8115070e32848bfc2af22fd57662fb8ed6994335246428c9f070e04548ad87210e6e1c3c34c95d90dc63284158922ba4560d92650cb47167a52d45a28aef15262ab418087cd2302265c27e8bcf174e354c6508b10abb335246428c9f022a456c390870f0d322d1ca5a95d911f23e9c3e689971cfe2b6c5a28dd114ed5766a5a941b132e2f3caeaca77155a383459e515b9a9219643958c8522b6575431e8667036645c47a884a32325575e2f28ad0abab35243958c851589456e6a4872b190a1964562872b0c7a199c8ad87f49b371cac6cd55d38a4217cc2cf8562aba3029c51d4b738b662dca8b7c1b10c7a45bc33355cf96264c7458155cd95fe4c7458755cb8ada2d445b98ccca887510c58852f78c7e199a32dc65b0e464bdaae4c09305a52dce28e8b72ab8f0a543c255c5950a0c0454f55c3950e0c0455055c18a3a56fe04c85409a93352456555b9862e0c8452155ad8a3a544aabbca6506162a6a32cc659043d494e18a80dc9a931a64642870f0caa56b45a48723233e0454adc8d492b7a55dc3718b4f28ce265c73f8b4314fa2b849298b4caaef0454ade8df1169e56e4abb55bda69a4e72abbcb4315322b845a687472aee4c92adcc115055e49ccadbc3690dfe56da6a4cc851692467c39287232b5a352437195b9169d56ee25595b6ab732d0c53e8ab3169a1d1c51f4d49969e045434c8d49269a56d4adb86ff095255bc8e583b100b556de8ca85d2ab6b4d9c2e887b72b5f1bfc1b44d498e1e08e43e6898f1896265c5e7881f022a352437f84a90a2a56cc2f095aeab672d345a18ab315c21d1c8d755af822a4d9c3db8369026e18d4ad755b18e8e2d326a4c5d30a422d345a18af51a922c5aad7cb4315ea2d3459887472b5d0de61bc824f06c556be27e9180ab5b321438c8b48a73b0ac49ce55ab919e4b22ad3caf508862c5aa53c2571ea1456e31e86dd0f1a25cc3824c858c7e321410f86672b4e529c0d787f528061ff41c380470a4a566424f862322b5569e31f95a6ab53515c4c755a78dba529e642821f0cce350c0da82570ff9515ea539456ab431494ad055a582c2016aad1c4ab2a5532165a48c85043e465431e95a18956105438184eb2a55567e2278414ab3b01d4524559b8a4a56662e785cd022a127c02352b78a3a150495b853aab0f18d42458632a87325ccac381b4990b50e45a4863d0dba087c64282af0cce06ccacc8f41070249cc9f584a30f1e132a9b9c33926e5321631e8c84a8732d2431e821f2872199c0d9852526cd566631e91d32b2f499402d5439a8722d22acac7b706d555de4cb8bcf2aed50e631e86dd043e32166428ba2a3a71d6c8e94c29a87230a2932c4a924c94ebe1d793aeab2714742b6853aab230c8452f558f8a76150404b85c4ab1b1d4c3385557894a016a855d0ab0b0a555aac5ce4306d209e411b558984ae0e6aac3c25706cd543ea87901cab0b149402d81170ba9235e4fc8a39168229ec46b8b38a92f525c3e355838f7a15aaac0d193292d55fe57d84fd15c555f693982af2a413a263de8e88aaf729ac0e38aa0aaf319dc2218aeeaaef2c5c57a8d53168555d6577858f165555ce2f28b10aae31b1c369843aaadf4d341b3556d9d02253aab1c27b04ee4a82aaec2ad292d235e46b8ab0843f14942028409043e1f54aae52b1aac62a623eac7fd0fea174c86487d506b30d64958556b8bfa17fc02d516b8f7e45aaab4c4ed0ed1559e2fa85f700b5559615787b8aac72bd45838a7d16762cc45198a5eaac30abc1bb833b2a855566549901714ed550e1b1826f07f1536e5778a7716222a4c5808a5918c215c42ba8a4a843f101429285cd0812101410f8bbd158946863e5955921572b8c2c78afa9af32a846bc8a4c845f1f0c855421faaba4684a01955d045e10242028bbd2ac214942e981152ac6109c8d087fd06b60d641b693471a86028486485f50be6016c2f086ed0dee07646a187f50f7252ac30f86270cf60a0c10f94daa343101429285d3022a5574ab18d4308122ef434c91a10da21ff41b685252956550aa0fca83074629faa0bca87034a29aa9a3c7fd085a4d1a8d0c76f080a14942e981152aba558c6a18409177a432411784170d3255842578427085a1bcc050956506b2)) (q (ReplayFast.packedGroup 6 0x1e3451143578e360d5c8a48f0900865852a3dc74528f6010c02296158c8a4faaa3dc71b06ae4524255947a86af1ed438283570ff9583638d880f287a4d243fd555f870a08c4a5487b506d14ca625d93289ac72d246b18b4ea4b70e741764d63990a2cec6b18aca9b9b1f1492d4d63aabe58546b1869916862cc42c787cb1322265c6778bcf1c3e1474255918b1b99557e6b1960d06be1ba428e96172c3a1a64ac9955f0f95587628e961b8b2e14eab0cc06d00ce2874221846eac2f087c202918b1e4958561af86e915e9584e9a695fc9ac7358c5a7561183ae016a269c4d709a63fd2a1ec50f2879358e642835f0dd21dbc34c89d7147a2cec57a8b071ac6162420e8a2f0f9609144c88c551b9e538c25d8976ac1b25c45a4560b8a3a14eab04c37f035a0abc1654eb1a4a207426b1caf5160e3ac42c48d62ab77053441a48ef833223ba6e6c645095610546e68f84ab2f006c2384f958686062c2004ec98c8a12ac4c44eb195ea34ac58348d7822a56d43acc1370c69189608a85d48a570abc7ca804686bf18941af95bb0e362d1a1afc625168e56ec10f8625190a1bcc764835f0ffa482409c8047070a2b221afd5bb19ea18945648c850de61894add9609043e3b24231876f20422a5c1af9343165e14ac158914902c20ee402d84a90eb251ea1afc6252b763214379821f1d92408454b960908c61dbcafb8b2f0a560ac48a4835f07720eec3d995968a5729ec8848b39034a2b7c5828b4114722754558955b11ae071c82c92c9083e1d4446688d319f6254415d8a0f0a5a14ac7585609abee5014290821f240956ee3128b4eab3f021c06d435f87760ee402d84a90eb20d7c3844dbd8072213c4908dbcab3b1d4422286709b7b2e142808dbcab23078417654778f8a0bba7bcc3b10f230ecc02d46258f2232143798f790c4a582cace8c850f222cea902c6450956567a3c8cc850de63de4312960b0a3a1e4438d821f0ffa408429d92090b664b023c8cf790c4a1e447928c850de6423438792051502289c5325205822a56ea846c51d2b820264a3b479196863de4312960d043e582464286f32c161dbc34c8791078e2b2c4eb8a3d14fa423454c94b7062e289c3e6899119de33ec83f933b05760adc25c8129240942365b995912119580e3e2925ca52700740fe4de18b2627f23c8d16d13ae28f453e8ae111b2265c5e796050f222a64a5b92928f2329f457088d9133620fc4cc8951063a28f44fd89d7056a580c5b98a5f1bc205cc2c990af07b204b43c8560f855e49ccafe560d843e3214af886f2ac171c7425195ff8a1a10cc26555e180d201ac1ed51338bc2503caf08ab292e317847a746259ef23214379876f0d32189451689cf14ea2ccc57f8b430e36087c76495f71652388c2c2899118aa33ec7d495ff1522069418b8a2718fa091c8994625ac1232147bc86f30c4a1c6c10f8ec912e256765608f2ba6923caa4b8c71b043e3b2434c95f712e229ac5388e230b0a264462a8fa92bfe2984ace8cf514cd5676711899912a2264467d8cef0b0a28044ee89b90e361dbc9628313267621544ba8715266e19345cf80831b860ae24b8d5f70e36087c764876f0d3225c450c89c52bfe2a1ca0b959d2527289c18e88d9132233bc67d82b7141e4a4c83f55ff8e3640824b8d16d0e361dbc7118585132226646778c5519f625447d4895312e257fab03c4cf0ce157fe3b790212c0e349c7d38a83267606948998a2692e3388c4cb8bcf2c0a57e42c2899118aa3ea46778d271332254418e8971258a1e441ce83a32bfd3b2638d8ec8ac0f20449cd55ffa0422a0453f93f585624526afe8f0927e940868c987fc8c4b321459d8a7d2c121a643129021143228944a98d071c45408658391490c4a32147bc86f30d322b2c8b6944b15c216144c88cef18aa387c7d4902105f20c2c18b8ab3153257fc02281b7196940864c88cfb19de1dbcb0390212119581e4eb8a99296e389c99d9132a11b57ecaff839d211a2aca8a4c6252c1232147bc86f30d3223644c8899919de254470f8953160e23644cb8bcf2c0a57e44c88cef1a4e26644a88c55063a1dbc8b68971153216149628fa90f22580c810c71d1d93128c28684ca92a7539450c858514491e464c78c4b133620fc40389530ea24082312cc851ef21bcc288943d2c0e0c74185831706421e442fb85f50c491e467648997179e1444a1e8ae10f222a62764c511287a1a643e591490ada3b22b03cf79190a1bcc288943d0d32581c2fb85f5147a582c31255fb87120abcafd8b908c4b2b2c570805b10364d343ad829d076218941fe560b8ede2c1c3e68997179e57e44c88cef1a4e2b2c4b8805b153208cc93982af2c060d8c84683b9156557f61b295fb86c60454afe559d99ea2b3a95ec99912a2264467781730b264af430d84b1266d50f638e821f2bf54b2e05180da932719144c95149959e567498e943c9d93144440d91491d9218dc3ac875b03064b2ab04c5e12c0f3d3c7bc47918d32206c1c491490e8a1e443ac875b1c1a016c55981831b3958160e287530ce5580e1ce8acb055e49cc1b18365046206dc34a82d092a7266c41f899119de254aa3fcb07083e51fcb00c4bb0c955676ace8a9ca293144440d96010e3e4522b00c0470312561aaffc389055a0ebc98283632bfb08c402355fb8e3a57d2afcc0150026) (ReplayFast.packedGroup 6 0x128c8c990210e1e1ca46dd869517d13d1e290859f0be6587c2e79515067a583456283831a86045416584c3184706b40234485990a121459d456380aa436445d95c6890b12142b18357190a2d3c377869918462d347a394850f9548165948579161d41be28e95549e8f263c6258997179e2d0c598940f162e1d1c68a85791bb23d1c4034c2386ae12146428b4f0dda1a648378c230f962cc42c98a5ea2672ca42c98a56a0df32141ab86ef0dda2d3c2b1848520de1a642d38a9922661f341808ab3212603042fe85ff00e2016a899cc8506ae1bb4611c521184541be290869920de1664aaa8b3114be164c3e5899119de387c29d506f8a421a64a258c23932233bc70f9205169112166428b3b1686158c1ab8c85169e1bb43778699169a1d1c24291330f961f342b682f918462c5ca2485810a3a297caaa818b00422a640848301156641bc4d4895b2c5941be05e802103161474aaa880716920e74a79805b0532075c110931b07ed308e2f9906f14be163418c8b0718462a62837c5f320dd44ce5a687471322265c4c78cef179e312c6b28e1f1a2a201c5a4960d162e3d1c8a1962f160d3d1e1ce81bb01460b649478ab2890b0d5c2b18c85169e1bb437786990bc244cc2d5962f0f961f346118a990632297c0c58631090a57c2611cf472b5a308c52f8581162d44ce2f083570ac632145a786ef0d322c1c89987cb0f9a51242c68a5f20df01d4559830120de2a62899c357160e2d343a38a3d13f6275c2b18c85169e1bb423186ef03ce1a644c88997131e26644cd8cef18aa33ec73f8bcf1732339470f89051a2a10f426a91331532496c58b947f0ae617bc2a6936914be022418c918701b603749488127003e57cc42153698c160d0c0c585b90042042c248807b014213c48f7812104824882982c9410bb9496e2f08a3d13f6182c2a2859f2ba650b40518ab316e6073cadd5133837610f42f08b4d0e8e2d3c8378b170a9a44cc52f925b0a4a4c12899c5b922654c1619b81bb15660ab456583772b320ebc982949705dd496e1869622a2670cdc0c580210216124404984f10a161e14023828506bd41be19b85211596566465a4f47886657c2611c5ab0a3a587c61195f12b3254425b9c30105b9158e1ab8c85169e1bb4377962924b62cec5a1846303ce1a645a689d713f628f45708b310e8e158c54c8313264a4f844c88997131e26640dd8cef19f639fc5e78c4b173233944a88e1f2036241421e8b4926762dccad98807073a0e9c1d28f47162e15e470a959d01462f8c1768843109a0cc400f90ed02e2038452f4f478a3a48125b9c5e1281e44cc40185991ca615a22b1cb3115c21a642b187cb0f9a4ffc2b685930af20be4559906f14bd158e5a6874715c226444cb898f19de2f3c6258e1f120a34545658b73087a06ec1578b490ac61784ad98807064a0e74a3b8f4705d9158e157851d26d20114b04837f0462583c192836902b20314ad9940f0b32158a837cb17012e0084837525b990a2cec64283570dde1bb45a7962924b62d0c34c8b07289626444cb898f19de33ec73f8bcf1896387c5a68b310e8e406c5708a99062628f44fd89d71692407c99d884d2c1a503c58b88072b3a4a7c1d28be2a4b72d0c59d8699169a512c59887471322265c4c78cef179e312c6b28e1f1a2a06ecb0a8057281e028cad98807064a496aa3bc39d07462acc1929476ac530d5c40f8c85169e1bb4b14962b16862cec5a68ae115324c94b17c99119de58b670f95f0ac5716ac28e95ad21c214ec04c848522e558a61ab8c85169e1bbc34c961d0bc217cc2fa85f7168658a459d8b07162e4c744c88997131e33bc67d8e7f179e312c69395f92b3a2d343a3911b15c251fc54c805b253e0c4c12f933b203e216ab14cb4f16762c1c58b931d132e263c5e78c4b1aca56cc8a1832501462d345658d1500b606ec1dc82ecac4f18bc23d942cac4b0c4c521562390060b72b10c135026e0b32b0fc7b11e6958767a78b48ab3306b4acc56178a1618bab0acb492c1b14849024ecd9d9a1fd2ad4c8110ff610040c28cecaaab16cc2a44797887a19d23acc7970eb233b2a36c27906c9046608c85d0a88f08b41b1532b8ff21fd46768ecd02664f54904532999de387a926d02f0ad5358e99589908f2b4d341d883fc86bf0cdc0d6822086af0d5c5a38c8506ae358c1af9329166a2b143748699249a147467a92e30f2a087c6a187fd06da2b6c549831318e5493692687cb215617cca36524d8ede17844c78aef133225446b2899119de349c5188b01288e55545178d2b0be60914926532986ae32149948b34a8f7163c3e5532986ae4ca4562524d9656276438a924d12ea176442a53299ac61a641af86e906ae4ca428e8c7f0b9a0ef49a18115080a1e5429d92091a8615b404d87cb0b3a56a2994c6e90ede1a64577934321561f2c4c88cef1a4e28c45958b01145e34ac12293290bb2175c4bb5329932231545778dcf16014686422959686af358c1ab91a115910d5e4b88d6306be32141ab8ac123431c6c10f8f2b00860114afa878f2c291e7603d8bd686af1c6c10f83570a3a33d43fe87f524120db43ce81392bea40840238385150231cc1898ab486af1ba43b7869906ae26fc50695dd156e2ae43e5841d145e2644a718e7119de4ca469543578d3258348d0898f189651ec403839d06ae))) (q (q (ReplayFast.packedGroup 6 0x28c5818e231322265c4c78cef179e359470f8671128e10f45898491194a145a11cc219165a2a544fb89d3146a1a643a88753047215b42d985a70f962c0c5898991131e33bc62a8d651f52251c3fe870f172636ec99b8121034e2e7c42780b1170908e610c8b2d152a0d0c01086990ffa2e4c0c2810b021202540518b031c46263c5cc8d65128e2c4c6fd880116e62aba10cc3430042204c0c585b92b0e44442fa85f71d824f6402d408184722d1c11c8b3d06ae2f4c10c836d0d32321437786ed134a08e45a294b50042576c387825b1dfe011c2648a93237a4adc005819f034e2b6c34c9325062626444cb898f1336571c9f0918118aa2f3c625883f0b4e004c927806d120a2c442678b2b16024a7c04055db86ae2f4caf955cb8b6614ea5e9c239167a32141ab86ed0b72086437789a504722d14010848515b62a4c9928991132e33bc5e78bd30a164d24562421986ae1214ae58218ab9f0e9486c55cb84723c5459e870f190a0d5c3768239168a576ca7bc4292be108e62428c8506ae1bb411c94f72b9620945648bb10fe9572eae58bb11591572e10f94492a234d2456454f786ae08e42428219090a3c545c9872915920454ada85f50bee016c11983690f6e331278ac7fd090908e62428c8506ae1bb4a88961529ee588c3878b930e522ec409b8139136208e456149b18a3a26c211ccc8506ae1bb43778021134a1a640dc8f151b4a1f34ae5856d1bf608e278ac74700421a644cb95c71cfe2f3c245877f1a2a573c78a562386ae53dcaf9c8250fea1212ae7c74700421a6417c83310f9a26444cb898f19de2f3c6258bd30b4e2ad455f8a9b157656ee2f291aea9ef5854a888485190a0d5c37685b929ee1c3c5c98bb12be553de64283570dda16e4b0a95110dde00844d284850d32087ca2493492be22b0ca7b8397030e04e4085810305f20cc405187cd131e2e6455a8a812b762a6aa7bd5cf0e8e094c12b8991132e263c6778e7f179e2e64693911b1a2a24140dd843d044253dc1988ab515022aec54d959d07462f545b95615aa2226942428c8506ae1bb434c8add152a0c4c3e6899119de387cb0a88252c461fd2b0ad6152c472ec45635615a8924d245635511890a0d5ca888218ab770e8c5b951bda37a320aa88c9a5090a32141ab86ed0dde16e4a88908d0ffa1c3cadd95f395865734aedcc8506ae1bb42dc86ef0042269434c95c72b9f1f34ae580750471573604a90e0ab97572c99295daab972a1c98e8a88ab8f1d1c34c8991132e33bc73f8bcf0efa13c45e955bb8e1e061c0208121008616e40108699022a56d409d85e10be617d42fb807b012a1fe4311959905f20cc43e68991132e263c6778c5519f62f3c6258b9917a62aac56c8a9115fe54e45878ea70576069c8f891ef2452192c25b8a1697a71a643a38e1f17a55666760805b05620ee4afe4c838e8e19344ab8cef17ea260c3388c830ef9544634c8b3f15ba2a5418987cd132233bc62a908d0ffa1c3c3269337034e2b1c0c380410242274c51a860b022a56d409d85f300f602545898b030ae6107c9108530a11b2e4c3fe4f6595b20c4c5484f47a81a201a4d2c485134a3d1c5a38525071a1ff43948b930e4e14ac5644f47934a2d1c4d28357090a321437690eb104a51fc8058ac89a9743ac412947728fd26962428c8506ae1bb43778699134a0e3419b91db1a963d943fe8eff1e8e42349b5ccb515893d1e19b8f47196a0b2c169951f013a10148744f478e1e1a640cc821b1e8e46f62b68dba9ecb0e348ed833700421ff477f8f65211a45a4a7e82cb05a6547c70c84050986102c39e8491053e0d7c07c81e504fa0fda846c70f033206b46dd80470992572a7b2ceff00420cdc2d38f4722d20b2ca8f8e19080a102c2484f47835a3d940234d4b890a26941c691db190a0d5c37783370dda1a643fe870f172642346a58b511b76066416587b717d1352e5e483370a42352c5f4c38d17d20b4a6a5c521071a1ff43878337033236ec2b68be91076513c3d8961f089e17fc8de4be9871a1ff43938b930e5214ac25594c48a57045479f852a97930cdc1c680210ffa4da45c982ad0126061409d810b1f32169c9f249a5890a0d5c7a38485190a0d5c37686ef0d3226942d595ad2c564384af88099043e10cca3f87f30e7a06b470f94fd1786265ca1f49a5890a2fa464283570dda1bbc34c8d4b29de26945e4933d87062b125e4c7fd0e1e3bfc6dd8199158a0abc9fc49a5990a1a645f483570dde1bb42428d4b29de51fc02190210e1e402c5e483950d3253f44b889a4a017010c810839500820abc08a91490a5656d413c95669a971a6419e85b9004251dca3f936b23264cf48c9850b070651dc01085b9093e132c387900b0a4a547ca628d4aa6d71ff43879511035a4dac80555118596525e1578ac4a01706640d6864d008e255c5e1850b17ea265c24895cf20165732a3fcb93043e512ea2587fca8ef16e419e8093030e3432a25d0eb23261fcca24c50b2be94da69b487fca85b0e0c6a19369a8b2024c5c94be9890a32141ab86ed0dde2fa424283571e8f20948758cd115892fa629086990be6173c5f4859f0be656b4af884752ba650b48b34be98a42167c2f9961f0b9e54542028f4717d258346f5943f22ce265cae98bcf087a241459e4deb9bd6496e207942c97d32c0c52d858d168a) (ReplayFast.packedGroup 6 0x22f43878b291aba230457f8b9302421d3c731ca9114ae0c6434c8b291aba44cc3e6899912a2264467789cf13e636e470f864b034e43a4904940d215231fc8d18607027a43648568a1691832ca43948b9306322cfc4e789f3145a02249488ac3176204543fc95b5104a17849ce8aab1d4e483c8f98e110486414245ecb9302422a4452b89cf13e628b4387860b117a53dc57f48bd86321634244c7cd132231546778db90c96069c460402f8d3232141ab86ef0dda118c4d2808124de1c3c0f38489296a2a4c45e8b451cc6149c28e802f1b4a15b437fc53d0dfe582a017c991133245840178cef19ca00d452c9337063205bc042859301c2108400f884b909623f2731d2b7296a079c8b0802f240a176458048bd8d320d5c64286ed090a269404086ef08c649bc24494b515261c3c0f3860b168a00bc6d287cd264a15b4a6a83191492204c45e8ea329dd22f62f99626805f26444cb898f221e33bc73f8bcf173200cc014802f006a19343bf877d2bf2241468a819f04c2133c27f8919124221a447f8be3117a07442238295060e0e847314ea3a1c257c45fd94548dff42a49ea44898d3232141ab86ef0dda118c24289a5010249bc38781e71726048424493050dfe45846d28ea3246a4f6621490e8a2c31d1c4c88997221e33bc73f8bcf1a4e193499b911b0efe1df487795f9120a34540cf81a704c213d401c885510a2436447e8907114a20bc2f58421088e074404180788dff4c141ab8c850dda1bbc0f38485134a0204937870f17260484244869914b62cb483e899119de387c99b91610a3a482487490a9027231fc8d185d30c0e1bfc8e58ac6a2c31c3c52d8b2d0b2636ec0d3907d132233ec18c89f713a628d45c9812116062b1c20f8b9f176221548b087f911ba20941e38372a60b0d5c64286ed0dde079c24289a5010249bc3878b930242122423186990c164c1488787cd264a0c640f88a48a21f1d1c4c8899719de39fc5e78d270c9a4cdc88d877d120a069c258910ea60b182c34c8a3513a627dc52d83190f9a26446778c551c3e193499b95f1034e2c0c2c688c1883e2e7c01c930520c9122634c8a9520b628144dd8a4309122a3446087cb1b7626444cb8cef1cfe2f3c3bf901b1a2a08f40398896891326ec50284630d32182c9ec8a870b5657c40f884891506571c18f87cca7b316343e58dbb1322265c6778e7f179e4cdc3bf877d120a107c11e910f899e443a937c081134a121464283570dda087c888926f28062b1295bcda5246b46f491a8a4ca4df57c454987fd06da54fa902d205152548d67118a52a40b296468e8b00a37b164c2c68afaa223087c2428c8506ae1bb4888804309465124afa85032a561ecca01951ca22332141ab86ed090a2694040821f284e46f4a249110a37b4444af887fd06da4d24a1d5111904a1fd2799ce190a2e13843814bd3811614c2460ca8d0b26290a11cca810632291a040c23901022d1a444c27703c9020611c8b4106ae2d2c3a389a5152e28e44fc89d5190a1bbc37684850102086459786991182501458a8bd30e1e1c9c5c98121030a3ccc2b685b3160a3a5c2228ac9022a4bbcade807b156220a403c893112ca15445ea8d1480f3107c677864d034e2e7c41980b300f222244a3810f12660514866c9a9100d3cce040848504722d044608bd317260614394803b0e1e2c5464283570dde1bb410c940516961d1c1a180210d32042c084807b012a04c45828b511d2e2b24414843d2b6a105c24884df1e2b057c3034bd3990a0d5c37786ed090a0864a018ac8918332141ab86ef0dda121404082190686008429085a717a632141ab86ed0b4e1484377848501020d0c0108f331e2908e664283570dde1bb42428081134a08e45488b3d04320d0c34c88c10ada122c2d984870b4e1f2c57f940d161e26444c78d650aa2028c8de870f0e4e2e4c09081851f3201ec098928919de27cc516864d15862e7cade80b31555230610c8b290686008434c90cd281a2c3c90287cb1322263c4cc8cef1aca254470f85510146153c084843d02ca2302866c2190686008429090cd17a71c9c5c98185021604240988ca517a54336290834300421ff4799c37d18de0e4425185d3298a40bc0834239990a0d5c377808106861bb40108699047248d438791110ada121c3e589971cfe2f3c8668f32a22332141ab86ef0dda12140408239222248d495b870f04320d0c01095c71b4a2d44937960aa56f1c3c10c834300421a642d38b2b2b8e388c58090e924df10cc70f873d12ae0a7c12c8bf524dd48d6242808122221ff41be8ac4a22308e464283570dde1bb424280810686008434c91110ada122c24387cb132e39fc5e78d1503763ccc38791bd8ffa57d46374f338e8e3ccc8de5111990a0d5c3768485010244441be8c6f072200ec251821f0996140ca9587b32a39444611c8c8506ae1bbc3768485010208641a180211e2a1c3c3938b932b8e06146d2810b021202540988b51194a14845e9c5170ba6173c2029234847332141ab86ef0dda121404089a5168a0d0c11c837d18de00ec251821f0996122c281952b0f661fd4a6283f11a1908e64e98a3504321a6411c8bd30ada169c3e5940b1626265c4c78e15172a11145e780a3158e19cc0dd8bd5275e2aba5e9c23904322cb41a180210d321ff43938b93030a042c08480950262)) (q (ReplayFast.packedGroup 6 0x2eb60178acb2c5a00bc3df8acb2c6a2b04017912d0dd658dc561869913973f7c3a38c8513962adc20e84fd175a2aea4e5c9cb144a2ba48eb8b0a990b2b8c57b8afb21723212896d6370ede554c0178acb0d321bc4ab7926b101616dc3fc95871faa44b43fa556f8f7e14842d2956ea4d72b045618ec38ede2ae456290d5150226fc5068abb13c62994a308abf156a1d1c2f2856f1d2e1114761836d0ffa1c3ca4a91791c4d3b0e149830f1d8617642eb926a9d870a4c18785e51d864b3420f926b928a3404389926a9f9b16f47e65637805e57c43738ac6ac5b202cb1e55f1805e57c43728ac6abe300bc56586f1144720245118ac4aaa72b2c0178699221e58dcb1695f10dd658fcaa98ac2abe357c45615637ac6e2b0a887c80b0ff21fd48c984c3098e540c88755538e8e2aec55b9553157d58feb13802eac6f58dc562563d8a4a0ef2b1bd62d2be258dc5608acb005e43ac40586eb15762ae455b8abf0bca367ab1dd5f5204158e63a38acd15a2554c56a5637805e1efc56596358a4256643ef83bcac67203469c5631813a49c2af8d5f1158958be5808b11128e2caab16c02f15964d5c56355f1805e2b2c9ab90d5158e57c4b15cac114ca2a6ca928ab494e32c9c5388aa72a4a2b529abc80926ad195632a8e9eac530bf418a8a4497a32f4410356278f7a14842e785cd081651bab11c9d7147a2d3459d8af5162e56c48eb561984fa0792a68c747166d42b602f94d0990742b452f4657967652dc64146558cae195497b56158a3a58062d6853aa32f465c338551d8c7a5682a2fce051aa62bda8ebc41d0ae2354ca2f89650e261c44a8e4e798086011425191d7023107065988b170ade2d3451e89fb13ae2bd420e844309fa367c73c8ebd0bc6179c485890919de2fd45f8864b1aa609140e055fb8332518e03d9462abe716ec7e655f18f7e578e29295c6abb7062c2dd81091d8205741fd4d2f883a0b34165807b033234baae3c2ad1a81547662a852f2a3a14caadec7bd0b425666290956f8ac2102c2e6553f8a3a0ef2a8ec12b2441544617e8a96a9ef2fd4472448581161212a4acac714ca374455a4cbda412570464f8cbd0ff9078e0f19556a9132c445e08a58a8ff2cac0b98a58a89306c4a4a5433965a2c0c56e8a951bce296aa06cadb060e2ab2a02cf510b9e095c0998046a73b578cb055305a042128c38152b7896e5802937c1ad29f948d627584e7082948164468176a3af412c2e651a38952322a8b0c15302ba0422899c3372911444614f83f6a21f010c08c50ad960e2c5c8c38a98a0a318f4932500b98fe50cc9044f759e4a49927a3cb070ae62c5a79fca2d2c322852751cea315d52f2656b8b27161a2aa45e48a549d472ccc6908b0c9a972b0c55d8d21156d321657f8af71aa62b8a5e4c17325192ef60c4863497630d0c1ff4b538c8a12ac5de49a58f620b324c9c7b10126516245ec52513251e765e78e7f0e9619cc130877e8ddf0aec2b1c6490a6512160418b9e86af04fc0bb421997f63dd203cc51d0ff21fd41c191930992130ca629208805f32140178b35005e32141ab86ef0dda121459c8079164e2ccc59b874703ce1a6410c8f1d14aa1f2c4cb898f1cfe312c5cc89a5151e0c643ce88bd0e1e1c9c5c987290076357456081210e1e1dfc1e3831913e228a44e681152b6a56f42f08aa9241e3a9c2b18b2f847e08f495449a5a1d620941c687fd0e4e25c4403839d2bf62b0210cc02f190a0d5c37786ed090a2ce403c8b33166e1d1c34c802104321e7445e8b93030a26944d48cdf0f961f342b68b531bf652b24d2cb930e521c9c4d28807073a2b048a481150f6e3cfcab749a58bc250042909367158122f664283570dde1bb4242802f167201e4a018ac08f3b20945608e63280508662428c8506ae1bb43778bc91a9501e659a869900f22a3c10c8a5506321f344cb898f1cfe312c3ce8ad7102622f47318ac0917b204c10f944927351e7652a831916662cdc3a38699158222f43878b930e522ec4731877f022a56d42f08627100e04ec1e4879c84332cdc5998079151e1d1c01085b904322b5c992898f18962b0445e872717261ca45d88115030e56d42f085f30bea17dc8d7959906622aa245ec21f28924d2a03cd47f20162b02017c02f00f22d1a040cc55200d01e60178b4106ae2d2c0408a5d134a2a5c2428699117a2cbc8888b930e523a8c01d8079160a2b2428e8ca5822a331203cc7471592161c04481210e1e28e44fc89d5022a56d49ce85e11562329458a88291ba601e44984ca58a4232942e98f7923ad3a8e4128ac91cc72ec43fc48c18c9a2e7c32548bd805e2d041ab8b4b134a2a5c0408485190a1bb445e8729118253dc58a8b9302421c3c3058a5d147227e44ea8699160a53bc73181f115bd398e0448829083e1d1c731893112ca260c94d8d150efe0984148884d2b3a2f8a731c3110112315467d918724f64882460c5210be64d9c56448bd890a00bc1ab8c850dda087ca2495110ff900be0178b3d0d3226940178a910102295c18c87cd131e2e64625899119f60d5c59f8c850dda1214937870f1726048445e8b291aba230457f8ea30d322a4452b83190f9a265c73f877f131e312c4c88cef1c3e398c87482631e8d3a8e242802f06ae49bc34c8c850dda26940408a9114ae0c643e6899119f6263c6258b99167e) (q (ReplayFast.packedGroup 6 0x2b143908ac10d361df44c2898112b63814625864b2d02567494f905cad231f9c3f887bf069546262db9188ad1716dc288908900464c3ab1ac8191fba062c1a385bb1cea1b9c0138ec10216016c050829d076a4aaa935c3452c6a4222441c29b2d15157e40b8345054a157c3038161110538d63d48e350f45272e56189cb236f2b2c86a8ac4a25b1efcb484e75868e16f490a49cbad0a0ad45118acb1cea272c8968c111589272e5638acb1582272c34d969524d539d65638acb056a3d7c8db969714ca1a9c935912d1cea2b12b4bc7bf0c060ccc292969700b60f0427285d325020bc4b4ccf7d15895a5e86484ab15895a562de80210dd63e7c303815f02aa3c1ab49c3491e5d5a4637592fead1f4194460568d898e145ab45c6e70f455a2614f81af1b115a1e21a8046891b16e4288848cad0b04645645683811617642984bd39f525a04427900f17a55a0638981a70c992ece2b78bb2a35b15cc8d646558f7e1952ac0c2ad2b014cc62c89330a77f01a49df4ce78b2a339a9d9c16127653c7e1c58f1eaabf1ca4aaf567f8d3e354aa4cc45d29314fb616e80b501664fb2791d2d11e454136188904c9b7b3f046de4bb385fe2eca8ebc6b123ad46b600691acac6b206cb1a56398d3658e2295c52b008d408e18890229d7b160c75e48d78082235a3cec69b0f39550e1d89542ab170abcac554bfa97e582a65dc57319754efe00393be99cf1b0467353b380ba4eca9b8c2af26e13c7e0208f1ea59b176496652c78ade4b1aab0c3b12ac12e2e2928b8aac0b1a84b0254998c865262a37c7bd28dd31862c58c609bcf161c6f34e698af639a281fc1dd207d587e3db961eacfb16bcae6567b8a365552b3cc5711a410d7e14f835ea997165ca65536d84b64db25c6c7c117193e3e28d8f8eacef1a743e853c58a8a4f127f6c7c51fd959d628e85d2981b1f04606564f87d234e2b1ec81317fd560e1e3964e96d30ad45b4544f8646513a8a9c7c922a52dde3e18b76a6bf1efc9af507780c241da505c63b141524de4098936a5cb053c97241cb909e21345c281cb104d36261a18d88a89b43bc211510f8f0a18441ed5051811617648f7504980d201ac1ee50258e4241220e5c74b039619ca799c74b249e19ca761c3a50ea6201a440c71920a1046608c8acb14462b1476188810a423ccc6088ac1158e2b0c55c8abf156e1d1c69a870f0b9a173c3fe944d2b05400e80790029e6714843de8ec30b4a15943f685cd1c321014812936301e2459c2e74ec3a1aa202c88787f90fea0ef47778b930f5e04cc09b87e70ba218d42db84a90a2922065118acb158a220408c8c11158e2b0c4e5cac11c82272a608c63d0e421984b2586629103288c08c888118220d04b1e4c1195962b1444090d514464fdc5638ec315862afc55d8ab5148e2a6c3a385e5182246ba761cacb158a0ca415685250b9e1734b1584a323260b32440cacb158a43545118119110218f439086610cc610d40cc8f331cea59c42de8ac712e61c143a28403092e005c7548abf15762ad45328a9b0bca0a4c8d78c4b15862a0418786a7115207f273ac63d0e4219843318199082e43549fb8ab9156a291c54080890622258c49688c91cea3d42440cacb14460464440967115822b1c561869b1d8522065658ac521aa288c08c8ac3158e2b049fb869b0e8e14944df8a0d1572278c55f8abb156a291c54085e502e602241888e031d2e176421e84450b9a38642028493002e038443e888110f6315467d8bcf189649ec68a929f100e09a481c56738c7a1c846a48662ace30d24b1ec5bd0fda1ebc2e68e192c79560e2059582acdf1fcc7ab9192acdb2a345218a7f015a251a7edd3f71626296ca058fdaacd7130c39e566994ae291452a869b17aa19ca6b9c7bd1ae5288e5118acaaccf2024b3145138f56120428951b795722afc55d8ab5148e2a6c2f291b6accb107455b56638e561fd2b30c6ad14f9597eb2f86ad0d4a29e2b2fcaf10d4e29a2b2ec1b10456089c14c81e4acb706c4a7e56598c7a3a7aa2fc7470d4a517a5dcc08905fe2ee275ac5bd1d69120e40b9089054a120c3d556578b76594ab2ac5bb06821fc271dc7bf0b7638ea861c63d0e32198433184052185594e1a487f0aca31ebc2e7564fac5a0c14521564d8e1e1df2b25c4052c93535c956870aac8f0d044c656458c7e1982b21c349131959063df87ecac6f16dcb1b4fdd903216ec7ee563f8f7e0ca43f4563d880a102c2475637902a14443175635854a08ac98d81b9080209646444629854a08a40f2827f04fa1ea431483feac5b0bec17f8a48ac5704c404e55f186921fb2ac3c0891d39554e2f291b0a9873dfc0805455a81e530a08cc02f1596046428e83bf0fbe14f4a2a853a9d7b110c27e8ebcaa071fac08085c0823300bc56581192a06202c3fc87f5193e04cc76b5503959600bc08c912d0f7a58d2896d49b0db21b8436f8699158e2b0c3a38abb14ca2adc55f8ab5088613f41498c8f972a26043c24bad958a268e390951c8eb31fe46479192823300bc5659553175a202c3fc87f50eb2096c08c8eef072e1cf409981370ba218d425495870a2904663fc89a318de2f74263950302312eb65d6802f2c4e44b2ab7cac114ca2a6c55a8ac32a4a2b1a896c02f0d3244b437586e715862b1c4e58ac0a25b2eb4565802f2be22b0c56290d52c55) (ReplayFast.packedGroup 6 0xf6a610cb13161e1d1c3e49685235e2c444dbd6b71545222e5898b0f0d3628744e3895b115a230cb40888b14da0c3c0d28293140e07f4af4884f108a384400e488b95ca079c3759417161628744e38a4f27ee5b12337cc852d7619bc44589cf13e62ca42b785e5259a26dc53a82930d663084920894d130a317c9638da90e9e1d348975241883a06949204c2194ea1acc14981a5061e1794966856f145a27cc4e78c2111d225349638c5f0e9e1d34897864d12ae257c4b08d6518ca339445988c903fa4a5c00e8089174249ec81c529794ea0c3c51689f3139e210c4228be3109e05ac1b794eca25f1c4c3b88a17207705ac30c4c5f9352261435982930bca4a7c40387851ba20e9438990d898431acc14981a5061e256c45688c3140e4a5c0fe8089003a4b8442249b796521794966856f13e6273c0f389b709fa1ac4610894d130a26a4963861902d60f3c3a7874d142e0a443898da8879f201c1e78784984310744ad8927121a463429984710106006c4218827033e2fc24dbcb290bca1f24b428aed167a590452b8dbd015a2aac86996b491171f24b428ba70cde1a6c64287c92d0a15bc8cc89b7184217943a392cd1b3e222c4a694e521f5308665c8c5f1a4d222e34d895b115a349c4458a01061e4462445ce051a2a06ec49989470146233c34d856f0bca1d1c74b84452d8e222cb628a6314821efc158833505e5222e1878293034a1a6c2b7895b124e22b4461929717a607f4044888a936f3214337869b0ade46643e49685136e30844a685e50e8e4b346cf94e5138643ea610c56f0d36256c48689331c0a349c79f8c131842251c68a80a303762f543f78a9e9843110c72549b7990a19bc34d856f23325aec3e48c21129a59042f28747259a539487d80d51b7a26da6e3ccef18aa2f4a040c3110d361df43bf860d051602026dec56f1bce44bc2a84c2188c61a6c3e4968512b624cc69396410bca251c3a380a3126615bc34d8e051826079c33981bb0fde30847e0895922353086702856f2d8a59a23f7c7bf0562371a337cc852d761f24b428b3f28161fbc53c81a50d4219bcb3c8c2117e119be1878b2d28164b342b78a3513a62cfc81d88e9129a26a45a290f3100e19bc98c8977096a12ec6df494582e642bc6de466f8d420694187856f1c4e25144ab895f12c20dbc6b28c65116623242a78fa91c2219bc427888b27c543ceb5b953aa0771a84187856f146a274c49388ad1186233c4998e051f524a5c4a3959d0112028cb6392e114b62abc42283350f7e0ac400e82f303764f8a3f7d6bb190a2cb4a0592cd0ade2cfc51a89d303ce40ec474894d13522d143f794091c822bc42a7841d13b224c449a8cef18aa35f43258bf1231a11b412290f28fdf5aeca058b3f1d8627dc4e98b2d1f9a1f24b4284632762201c3a8964114b605cc3f790af06de36f2b20c6eb282f5a54b3853b18dd60e74a9d87bf05620ccc3f6914905e216f42519507018d40ee0f3856f146a274c4678933239a153c57896c5088a1bac52d96c7069216f4b208aae990b5aec3e4968515ee2bfc4e28a1913d22bec5678afd16061a6c2f28747190a118cb648a6b282e0c3c1498f010e2640ec474898513521e1494f8ec321b205c49d8503b8e8e3c04389871105260c3c34d895b115a3814327903b2b3a108447988fd17c600e41d383711a013c067808e26ad932c0c3a385e50d362b3c50c89c50dd62c049c689a910fe233c702959d1a2a06ecb638aa10f7e0ac419987ed05de0bcc2b685bd0772028c526938b062205cc00b80dead8f0e8c17d93eca71b46bcb5b8aa0810305cc04480810c2e21f46f380e102964e32b62c92710fe230c8264e8794ee0c3c74356c385161dfa8ccc0150022004c8cc4fcd95325aec3e496851662208c58b8b43160e2b844eb89fb147a56c459d8b4d281e15bc34d92cd03823a5c87d8445118624cc70280571a2a028c5ea81bb15661efc1588fcd225a0bcc52f94b705f23842b60c5bd2be31bacaf8558589565612b5fc4ab0e1943ee2b7869b1d2e11144a6898513524b1c761929f17c643ec42656bb8f925a14b5d96bd90124b8ab5dd6bb0f925a145a484a9232a174c08a86451ee95aeeb0e860716924654b5cc4ab219137163df82b105e2371417b56b78f7e5ad61588d30a9c30bec467893324524b2416e94e10a9d5ace24282b68c4b12a43128f74ad63045c2e756af8b6e1b7c3f856ad95022b2cb55c80b21d62b12b54c4052a555a9e40a85b70a221fc4978930ead4b1ebc2e95685ad0a2b22b51c1b12d3f08ac113827103c9431e31e90c6ad0b5a14b4f8a812c662b2ab4fcac302325a1455d8a8115722afcb4f969d158e180c776874722d632a40dd80a3128e24d45e78d150ce62b2c56086992d4359cc562569f95762ae455f856f156a28344df81190bc22a6cb4e8ac70e8e0e8c40389a9126638144a38dd31a96153c52384452d2a2f5453286a70ce55a769ab8acaa5034a042e94f598126327c7ac569b8e1e1e8ab42c9cb15914ea619893a8a0bb0d1437587f0842316dc40a86e50fe214443d5866304a208440da49cb95865a144e585f50bee178455d805b236e097c55c82b5156a2b2c40587f50ff2096c1cb8121026e417455b9679126a2f3cb4b8ac70e8e39f2b4bc71b15894176387880b141a26fc4f185b7231218e456384f10e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x59e2425c01f1096108a47dc9270ade32e47028933119e27f42f289470a9e028c22296c70cde291244dc82711e60014a2684fb1cb6262a3bdc41708d91de6323800521f23d4c133ca691d52298a0f9ce051266233c914867318262f32047c0810ef2023c04088fb12b20204042889b1266233c493856f197207cc1339667146a502cb2f877b0a9d07ce2b7830f118621fc527966703e6296a527c56f061e230c43f8a5f03e702240b980e103e6384247dc08f010a02040f3889b92b224cc46789270ade32e444d856f1266249c32387c9149e599c52d9429281623ec8c34a4f8ade24cc493940f1906534c47dd1cd0bae1b0c21188fb12dd1fbe0dd87ee811f02043bc87c92d0a2e9c0428933119e249c040856f1972023c44dc89b04cd049636c90c6811f0214499856f222a249c65c81251c0a21fc0408647011e599c52d94292866502c53c9187014e473487c89a18bae0012047c927169a534c36c808e824b02040928779952a599c54c412581020214092877912b32cb4b338b308ef324cc46789270ade32e43bc889bacce28d4a0591cd0a9e2bc43bdc4451d525b1c5574779924e15bc65c82679266233c51e940f28aa153c75484452d8e2aca092c0810f925a1413396670249099e9fb8e05126621fc7ed9433014619ba092d3f70dc2249c5a694d3011f105c8638b48810b02043e4968515fe049404289a90e8e2b3c0478afa810b020457f81250e8e02040928acf010a2bfc3538a6b28be2b8c3b787790f925a1457d8aff0d4e29ac04789af107e26b44a8945f15c617943b78a8713d2271413196411499098e18881730c321dec1ee83db06de0dc41d395ce811f17949c68b00810b02043e4968515fe0494461945f15c62c1c36f8afb0bca38144678acf150e191c0428a6b061e0a4c87c808f04ce3aa49fb826284cf29ac1878aa12af636ca131cafb0bca2b3c50c89c5149a05cc133836f11160dc4131488b89f655b48574267a60e0f744728c4b172a4a7c7618a3a811f37444c08b01189618f439091af100e1984550839d086a4fd2042c0810f925a1457f812528be2b8c5438acf11162b3c57d8a4d02e60c449fb85e51c0a21fc3238085011e099c1318d87014602b4550866f9ae21fba131ca19138a098a133c89b215d023e9888b010cde2392042cacf15f629340b9831127ee517c57186df118621fc04783711b0e021413380ad057e03841428aa10332005c6d3488b9c0a233c57f8a87143227147548aa12b3a5b1a047cafb0bca2b3c50c89c5149a05cc445808f06de00e44a085df0c2e226e58089490cdf312c9c6408f95f62b3c2f28a4d02e6222c18881e70c8e099c148808f0f7e19ba445c4fb215e25643be466f83ce2bec2f28acf0c8e023c15885251a9a2c02133c77f1d220f720a2c5252961023e50c89c5106621c442a889b1266233c4618aa105f600f415c81ab20f6073404780cd1af104965819667160d02063e496852d76020450289df13762a445448a87151a2a0c5478a950d3615bc82d85e51d2e04944a692c521f50496222856f0d3626ec50289331c0a251c68a80a303762f5453f87bf05621fbc1798a611342581487c929b2ba10206b5d87c92d0a32140408b33139a27c45148b0d15ae2c9ca0094d1166e04945398145032f0a4c35392cd0ade249c46189331c0a153c87c8197135626b473f89510efe4b1c507826390aa07164ba8716832f11142b7929f1d8628ec5c29065141e403a092c125028b26a48d78b352d6e2aa2092cb0d259a15bc51489f1139a2ccc46789331d46251c2a786eb01461114b638aa90f7e0ac419987ed05e216f41ce8a55100e0c440b991b1253626bc2eb8d77107e0f6a040cc852d76020456c8ad115aa27044f28a1115ba40a434d85e50ade19bc53381a5143e25344c289a9258e201c1318713028a022c2ec96830c2e24b4092888a828b06942b785e51d2e11144278855109a23741b98145170a58140e2826712ca25b40cb8cfb20ce209a0a2c149028a251c49a8939179e215c94c42638ade1a6c713877d0efe255c4af8263051e359463289472d06052486c4a1f8d3615bc2f28e97088a256c49389331c0a5a045038bd32d06251cb0290f910a22e14058882e8cdf02045688ad92d762b7434d8c8515aa15bc81485e51d2e1114b1c8a1113823f343e4968503ce19bc4a6898513524b1c4038adb073a590452480891842293c3bf871310aa23741b98a1f153a1efc15883332292149417884a32501293e1318a4f105930862ec816f0c2d293e34d81a72d0208fc4b0888b91920af2337ca11138224cc70289471a2a028c5ea81bb0fde2a72040cc852d763f3433789c7143a27ac5878b0b16261a6c3a3808109fa160c69a870f0e221c4c4db895b1ac2222a4dbc94d130a1e1414583cf0bd617a45c294531aed0f3e4d48985129a0f3c30c488b8b06107427e869b12b6249c461890d17e211c40cf852f0bb2403c3fe884d108a0db4413930700350206b5d866f16262c3c3a38c850f925a140408b1114da41644db408195ca02043bcd64127ed02065858ae5111626a461085e90bc2079c4c2894d11d22c4c587874713d6287462f81710bb20dc430d912f149e0c443bc8080a25f1bacb384c5f961617a42f58b13161e1a6c3a3901b13d628744e38d770f0a1dfc308871321b259041d28a4f0622) (ReplayFast.packedGroup 6 0x59840d540d588c6599cb2f81aa81a3021400f808f135202043e4968501a256ec4d4888b028a29f435380d4828b17944038b49169a2acc52f839d0c7a1c648e98dbd0146371206ac9a9130a25340a28985223615bc4d4894d11d2179494f8ec3258e0f3c96689d714fa27ec52f84f51aee43641b7897a81a3007c04789a9010a02043e4968501a256ec2b7894d11d2035435382671372277452085e504c503564d48985129a23a43e481450cda17944c2911b0ade253447492cd0d860c440b98dbd0c3242bc00880d5015613d46bb877f23ca0f72361c9a9130a29045228dd1100e0f3c158870f14b20e742789149086a57d2336c9c313ce29a4525830f1ba20a4c2f2929f1d8605cc3c292cd262243620a2d11b0ade191c0668267061e374414985e5253e3b0c9638785259a13d48cc805517c625d438b8031141e249400e410f873e0a2c1ed401f803e023c4d480810f925a142f2880715260e8c31e814514fd007e040808f13521f24b42810f003e1a94068866f15662d243df82b103e714946a640d1acce502c40390f31689007e087808f13522534474808501021f24b4281f301a205cc188808903ce15bc32387c90cda248c4968d6510ca445477a8ba101c2019c00f884310922f8c4b786c3051620c61d283da8cdb079c32385e5230e175c8c6856f2d0632e40b9831101123f04336887d19f6108c47e9239007107ce040808f135256ec3e496851116599c0f987bf05623aa45d2410f810a06ac08747ef89fa1fba0d5c56f0bca3a62087c0850102079c04789a9129a1f24b42810f019a06ac4918bf51aca15bc88a884a83571f24b428081010a023c4a689a9021e0d242b795bb0bca4a7c7618807073a20c47e08e97233224d42228bcf1cc219cc47b81bb035614cc03d889b10be2a7a44dc7bf05620bba445cab31d522bd20d5c08f130a02043238417289a06acb208af090631794761929f019a15bc3239115111625ac60b8831128e153c22288531cc221e447b80b70106419429985d70845222e2b79115019a079c425d5bb0bca251c94f854f1f823b0c222805510a619cc452887903a2000c05b47ef9aee1e12337d40f235d043e0f3856f01a202241888173021e248c4968bf51aca2194464911520ea379c07080a7003e210c4138673032a3842087c0d102e60c4404481e70ade191c087893910ca226a087c56f03ce191c0688089062205cc8c3918d0bae3bd4087896b19ca19b642580e0821f05cc188808903ce15bc323884b0846038447e887d113a33ec0878779222a28242f2929b1d860a1a0d5d667032f04945a4410f86223d4c68c8e1106de06aa068c5e5235e1fba047c08501021f24b428927119e24cc702808f01a2065c53386a7021e2b720cbcad512b22b5456681972c8616f41a487af2d2a251c0518f072d6237920cbcad5149217949238a9d0f7e0ac42928d4d15b5034656a856f142227944e08a830c8e17944a391cd0a9e2b3421e80d114ce43e40cb8a491d522a7417e80b5038e02cc16d83a91475065e8c3918d014e2682068cacd0dbe028c0688a4914c6043eb338ae081a3028c056866f1539023e499808501021f24b42808f0ede043c546856f0bca251c8e6854f01462a1421e86df01a21a9c5308a630ef259b2068c933151a17948e68a851376277c502876f1c0a191c0cb8a6101a2290c754952281a3381487c82930ade24cc2f2854f088a47344a388ad124e05cc18d80a72536222c51b800503f60344299419792662a342f291cd150a1b7c2b7854f087a251c0518e0514c619bcb36410f8f925a145d3808f021e1a9435380851266233c43f89270102191c2b78cb90cda28042f2854f088a5b1c13388fb032d19b604289330ade023c08786a50d321dbc04087c92d0a293c33685e5128e153c051843d14c62a7c3df82b1174b14946a68aee94c70d2401085bd1e0e457c24b8de5086a017c28b4a4f810a15bc047810f0d4a1a9c43f89270102191c3e496850cda1fbc47dc089062205cc44dd187110f463407085d710951fbe52287798c7e0512336c56f05f624cc46785e51b6619b42a7410f821e066e3e48ba72d09043e042808f1266020408789590c8e1fbc0cb89330ade44544938cb92d06381448688ad0336099c3bc8831061e0a4c87c85d7110e00745d28532803b210c426801d034207f2443c8c30c8e108c47e8a0f007120c679f8ea914111de6702826721f20a4c18789330ade44544938cb9115a191c29790650ef2226c4138831005a05ac4218879003a02dc0fd9063146d066e2b789271972381446782fb1ea6066c50088868fdf24cc2b79115124e32e4702887f01120c440b991871bce463407085d7014e256442590f90009065e49389330ade445465c89fd148217940cb410f810a24cc4ac87c92d0a020404288fb1c0a24cc08787bf05623aa42928d4d128e55e405187ee821f0204042808f0ede1f24b4288fb021e07ceb208a9e821f24cc2b79115124e32e4b418e05121a233c32392291ea607cc2eb810f0a6601ec42f8f3f110f17941d194e090bf0d24b2180212d2a16f43d785cf27ca041a087ce051ea614b4211800511e602cc42f8887021d07ce7028f53126615bc88a89271972191c2979065113601a40f948fb83ce15bc499887f124e191c47d8089062205cc8c3918d01c2175c42589598bca)) (q (ReplayFast.packedGroup 6 0x198464f87f325d9227629085610aca102c8b385d4835700743de81ab105f0abc69841ab835620bc583466d84ea08a22afc3b9271510ee12d839a86f7132421d41ab835600742af837b16762b845a18a99169a29f4ad88f010e1e1914336488b85621ef406083351869157e0d5801d0f7a157c4178b3110462cec5708b431532275c51e89fb169a297c34d95b101120c442c3884915ea217e2d2884b8dd61f9a424c4fd1a6a1c4438989b7124e230c37748439cc61fd2417c37b00391b0e3de96b48abf079c066834906f6208c59d8ae11686275c51e89fb169a3dcc34d95b115ea2cc4295c41d0b0613f469a87110e2626dc493890d08e2006c88b852e86f714842558b5323162e4a0e0c5a90f7a14840608f9d1be106ae00e8521033712ac31e837b1c890516390934a803f1ebc3f4401d803a007c58b90d51621007600f801d19ea2d0c00f801d19ea2c1c00f801d19ea2cc40a2801f06761f24b4282af06ee0b3400e88172ac23b2c0cd8cf50ade06ac1bf83692c5639d40e0437f993a57ba0d5c56f06760abc1bb8cf50356070659d81c115e906ae19d82af06ee0b347658e750dca58ac60783690f5a1ebc0d595ee83831a7c6974145803e007467a8b49003e007467a8145168506ae373855f0c4a4d9c2e7871f022e474c02d4145803a007c67a8b070f925a145d3801d028a066c00f8cf50ade205c54c8b3b13ae503c0d58e7515ea515420e869f1262504474c8cef054a1b9c3a2969b0c9505163e496b72d09007600e801f0f925a14b198b43038205145a441c1803e0074b19819b160e0cec3e49685055e0ddc1668ecb1676503c5a68ab32b621a6c0e0837f2c8257bc53e8363038e0e748e2437fac56297c5c89247073a24cc8664145855e05120d5ca3d15660dfc52f401d803a007c3e492692d0900760cd8b071662007c3e4968516862a6459d89d7281e28f44fd8b4d2b62367c57a81ab15660dfc52f801d2c8229f21bfd247126224e467d8865176506ae3df83af065e32fc44d80a30376015c74a8d148337007c3e4968503363b2c0d9837f0db236543d681ab03e61cb4241c42f0cc10dfe00f949b0f925a140cd8ecb03660cec1578377059a2d241bb82af04ce57f434a83b30762016c2548ba88337007c0cd949b16921b6431e8881024a1c6486188170db20a942418ff10f55066e00f949b1692007ca4d8b07003e526c0cd8b4284cf1494133428f868e26320cdc01f29362cc43e496852d6e2accad88b4d13f628f4a0789d7153218f400e8a7d03361edc255828f06f7462c8cf428f895639447af8702803b15bc17e81c70d4e3cec3398e991d2e02b405a896512d625b45e7844518aa254445989ab2d064b1c7538be3003a0a3c426419b803e526c3e496850dc2066c8cf837b022a56da0cdc63d0cc606bc8ca8267269a011cafe8c29022a0ecc02d84a924c2175200fc19b1622066c00f87c92d0a2c5c9ab8dfd0c8a14aa0cdc01f03364d5c1bf8b4883370dfc5a4837f03361f24b42801f055e0e0c361837f03361f24b42801f07060abc19f9413059a06640d6958b1a86566cb15870f0bc2180cb4a8c9d1fbe4bf4a5a839d100e515c4d4895712663a8c2a7864d28121a6c3588aec8d871b0c08a9521036e09646a14783965229c45964723a96a201a361c2af2b160da402280412bde55f21bfc01f0f925a14157837f0f5a34c21bfc7c92d0a007c1bf8717055e051469887af0d851c5e3ad823327d11b0e255801f06fe1f24b4290c90d8519be570866f15651b0e02d83c31eea010cb07437f8c8a066c3e49685003e0abc295871706fe0b2c16883412c560da411886c286ff0dfc36147178f925a141578717036e57bc12c825729420d8a38bc1ad0d8712ac292866d0e8613247a790c91ef6181a336c52509563912295c2af070643ac29582cb0fb234c2295c2af0a5606dc12c94a11e1114ae0d68d430e4e149429546138e5a3c3a1e8c04103662fba0f9d273008e0454ac5419b83361f24b42801f01aa2d220cdc7c92d0a007c0cd81ab824a1c64217910b2c1d066e00f87c92d0a0abc31e81f301aa05140cd87af1566099cb07839d07a2184c17c8ba703562b3c5818a6b149a43f48a288e48c2749cc15782cd2c5633121e8c3410391099e31e8723094639120f9c6e1067e4aea0e4c2af24e64bec16681b30126011a0d5c56f10462d0c57095b1281e19bc4d48933248e515452f86df068231ea0cdd1951a9905163df8d3081ab37f4068c383010b350c64f811522fd0206333821f0cc5007e00f8b17003e0204588872116a5007e0408085003e2a4456c87c92d0a03445a187452cce52d431e87210e06128c9a540d196522d0cb338b3f01aa1794966856f145a27cc4e795bb07460bec4d489ab135a26bc46188cf126639fc4a8883f24524b2416e92c7247a02cc42880d1039220ba068ca2d139e21444f98a1721b23bd430a882f01a20f4492840d59556434c15881f3167903461eb83db06da184c3c187fc803f1f24b428081003e03443a295b11692049438c8b8281a31d14b3394b50c7a1c843818705080a08c45d7401f810a02043e49685003e2b8456a856f2cce2b742f28adb01a22b343528e9881a31c8431e86df0cc210d49a5401f803e066a047d183046d007e04789a90f925a1400f95bb15265adc53f401f8102007c04280d101aa) (ReplayFast.packedGroup 6 0x2bd451e89ad01120e8c34f841d0bae1764811836f12ee20a24d6c9d714be2a6459d8ae115662bd451e8089083a05cc1d1869f1d3a3424811892909ee0dbc1b88bc312ee192a4c6c0d5131a268e00e86c316912636404930091ef0224070489b885604923c9c01d01aa599c0d58b4883c7078c57185871495078e2c18591149906ae3de85210c7a049438c84052a9e174a08cc7bd1e5e1b9c4dc80250c7a049438c840523a61c0c0f287930451035647b81ab02320354ab7411991ee078c0d5801d01aa04642ff85fd0bc229c44d589ad135e39fc4a8883f158e2b0c44d8f0505f226324d0c497092a131428b498d8e8e2ae402d8abf156a097c4c6489b8356035408c85e114e223dc492801d03c626ac73f89a115861d1c44d89a3164d226e06a88f703c604642f081ab14e22b0c44d8747124a00744d58e7f134217f43f18759292a1c3c5a489250c7a5aa45314b278f7a1f9cb5088229137078c00e80d5035623dc08c85e114e226ac73f89a1124a26b44a887471136268e32c89a31692298ea8e870f2929268e32c8bac91371ef47ad87e90ada208cb39889a93432b1c55a8abf06962b0c782965f0e8e21220f1c8f703560354ab780d503c623dc00e87bd0dbe591c8138823158a14ae81294a70369078e06688f70356035408c85e1003a078c378852b0f070d046b9452b8f0629c44d48ab712b624945638ab515722b0420e8ac30a56518483f41e38356035447b81190bc229c455b89ab1cfe24947bb801d0b520bd42ff87bd1342332c1a088231eb619644d18b450eca52d459584fd0efa1e1438782850ffa40841c981e3099526860d580d5003a1ef431f82b31e2123de0d580d50232178400e87bd0a4226842d286eb19aa298c5638a71135221fc4678e05164e2b0447b82f90fd92c9e06a81ab003a26842d287bd19aa298c37581190bc23c1490d82f9164e208a47bcab91586241421e8567014623dc5d2d50905b92c9e5388ac5204a06647a8836d164d29c6a348a70964f26a446182b7150129c6a64880694c71bac4dcc3491ae526864d080d5158a035455f80d514c604640f381ab0bc22ae45608ac7158639044dc8ab494c71b8460849b98e8e2adc5608a9b0b06107427e91af079e34d44d6890d0e221c4c4a88471277e1862295c747137e278c5068ab70a562b020d5c1ab13430354565498d937e278c5328a470d4e0a4c6e890fd02e6161c610878526220e9c86c4849956e48fc53241ab81aa2b1400e85210f7a06ac2d2855b01aa04642fe88492b8e2b0432284ab2a561c3c5638ab515861d1c5408f0114c9212631e87212b45156e1998f188357035408c85e1003a06ac2ad86f110920cd46b9484995822b1c55f8ab5156e29949988a468ab7007406a81190bfe17f43de83331092156cb0882f305da1ed41e0827905025afa424c333003a03540d581190f7a1484ab587ed131a578c5608ac7156a2ae48b68699137e278c5068ac3156e2a0452387470b060c440448848931b03049d4856704f20a04205840f0e1906ae3de85212cb218f43908c110cb2199ca538bae81ab06ac06a8b48924b597c59f8a750d7e2bb2131c3331e5d07062c396c481ab06ac0e080d5003a16942d4856d082617840c989ad12a2226a06ac1ab01aa00740e085a50b5215b41318b01137220f400e8521296a2cf43de892515b652d45958b4515de296453b8fe7083a543c91f4925907a2b5c5938b3714e62954575801902e60c6c27e923f232e261421e887f2bbe15aa44dcadb165651fc7f386188827589c00e42638f7a0ccc4bd956b0a423acc20985cc838306ac06a801d0f7a14840e0889b113a17842ff80c50ace10f41318b35296a064c4d48e051249098e0f394b5032626a44d689af124e21fc4618e0512a220fc4c68c5304c62bfc57e89051605098ea5a82631342118c531890515ba2cb451a89d3152a298452d4a63939e28b45948ad914ae2a44530c5872099268659e8e410ce1098e59989cd13e22b5c5938b37151e2954338858704c5263634c86711679226e0e080d5035600742908eb3131a26843b3855d003a55ac2fe80230a423acc3de89b91136293c3f087f52d1a10242484a4f8812125244dc3b905621fb444d8699037609dc97e836306da2b6ca5a8b3d152651fc33994f71d0d26e62f08adb166a2cac5a28aef14b24cc453b49a18a42496c759498d803a0ac43de833312f655ac6f5497b85620ee46f741c18356035400e81c1111625be56d8b35296a2ab459e905914ed249671f8b3c838306ac00e83491ae61baca5a81c10d321ef429089250826102420785610bc23ddc0c989ab1cfe25bc3fe84cb269125be3878ca092b30bec16e4925803a0d246b986eb03821a643de85212b3217843ea870f296a064c4d58e7f1941035631f80d491fb02246c748f794fe2a745538de71489064eaa3872281ab00742908eb301aa23dc2d4809f2c4e17fc0c988fd12b123de47b801d035624942f085210f7a3acc06a89590e1e327c08a85d3080a102c7f985670d32028ca5a8aad15b62d148d783a3135226ac4678e7f05ba374417d8a6092b323ec3eac7d50ffa127c9a449258f7a566247bc01d0a423acc06a86e111ee16a404f96270bfe064c47d88fd993e0e1c97648fba8ea198247bc6e10a421ef47598d3d0fce0d2404f889d0bfe064c06285670806))) (q (q (ReplayFast.packedGroup 6 0xe02129c01d18f62054531829b031a0354ab3874104a614244d6805a84a72054129838187863092129c815128a045c15782531c860dac3d3838117c254b206ac2af003a57cc19480d4831b007463d95670e82220c0c6878f11ae0f0c4a2c1532375235e00e8c7b2686298c14d88152be631820c6c01d18f64d0c531829b2ace1d04414801d102a57cc4a2805b0a12235c3d382a70082063246bc5092686251440a95f311ae466c0c6c18d2375220e00e8c7b2686298c14d9567110620a2612cd7b0b7618ba46bc8d71e49220e00e88150f7e0ac4af98945018e078417b47418536298c63d801d268620546d3963f184a0f0c02f811711060abc9ca850f24e60da4756824f2b6a1d02612c01d18f620546d39655055e0a6c531934304a630946c78dea984b0abc61287a324e6583c3a0919b04b254826d3cc7b003a4d0c531829b1b4e31865838b3b15ea2a6453e8c6114bd369e14d8c7b003a4d0c53188152be620a2129c2a70492094c1b14d8f80be220e5d6876c853731ec00e88150dce595c0128d8f0bea17dc02d829b11060cfc3f882290c3a09fc3d4488398f600749a1881526021b9cb2b8d8f0bea17dc02d829b004a298c6d3839d245a4f9c13c88830f523094112861d04b21f9c02387b1022a37126d3c29b0bee17d43739343102a369c3f3861d0f521eac6a282251bdf09640dc4da785361b9c3d88e3f1106309472487b1230a0dac119919a9b1f007463d88150dce595c0128d8f0536369c19f8dfd0455369e63d8d8f0536017400e88150dce595c012930114c64d0c6f7839d245a4f9c4418c25044a09640238741022a369a6f7cc7b1b1e00749a18def022a396c7928b489cb7007440a88830eb62d226f7cdef2b2a173a724c115008e10eca234e3f80ba018413d8d4506d60d8c11281152b1137f60d6959a9b1f007463d88150dce595c9808d8f078637ae02d85091af5369e6d395b49b8b0da46d3c36d15662c5c5838a991772297a6cfc2730f51298e63d801d2686298c2fb85f500b62d2438c863d23a5298e3bc8c7b003a20546c78a6300c214241e18dc51af718d4af2818d0b9e04dc6bd4a63803a31ec6c787791b3e37146d3805b102a37ac53181b32b3537be116959a9bd749cc1c0850f2539369e6e286d9102a0d2c6d387e89b8b1b6440a85bb0fce369e3d687af2ca2045439794710cc1367e00e86d9102a595c012805b053633cc6cf81151dad367e14d86d90e5e011c44181af1a8a08926c7c9ad003931ee00e87c918f6272e4e596ac9af33f741a3818b0b763b0437080269ae720641a395da993b18f4118919f0e1531ee63d8b49193a178463d8d73033600742fa846110161fe41b68383269255446bc87ad0f5e3eca6bcc5bb23821bc43f34c7b833600743058d6118f535ceb5b8b492d6e32740cd801d10161fe43fa95f32692130c1c182b10f7e00742fb85f50a4a174c1aa94cf1ae3536c59a4d619016210a0cdc01d1a7e066c5a44d3f90164d120cdc525033534c6012822a9a5f320c3308d098986011a66cc347031616ec0824cd5808a130c5d74c9d803a104cb0e4c858c7e52c2641c66504b2198263dcb0716862cec720962316852eb602e805f2b0926b608b95d893470d2469e4945822e0ac41dd91832b35104e40587f90fea2fec1c39349098e2f7431a862f2a5a16ec0c640d5a706267a00ec01d158a035486a801d15950a3e02180410e85099e13f870c835727444fa8a3110b504664e689f11452216a00ecc7b1692007406a8c7b023206ac13385ff0b4a268c3de8521128a34c4b06828f055e105ca0842678b4a1ef42908f348357268c00e81ab135a104a0d5cc7b035600745838bad0bfa17fc13341ab803a14840d5819a98f749a406a411981aa49a45d681191691317e17f8e10823300743de80d5185217fc2fe8345176649a40bc811904cd30a61a288170dce1fa2133cb3100b608cc32284ab17461c34387874516762d3469a8af4823300743de80d5068a2ecc4d18d3d0dc204642d48267004a4d34b4f81af008e0454ab583b104660d9a5d9c7bd0b4a3c625d6c01d2c4e268e06a926913452c9e6988b48905f0a6c3c9c1d704511b0e0e38a6681ab03543618ac481ab1b0c06a8cd915951b0e06a87930dca00742d287bd0a421fb436182af25e220bc3dc4a63855e548408a889a8d870354b5e86c3169122762158ff2913751b41b4488b96862a645708a7d1c922aca361c01d0f2616943de80d50dca1fb444586c32d7a0be43b7889b113926b632284ab2ad61d6c917489d960e2d0c4eb8a9915c229f451e8ab328222cec0e3841f1b6623346778cfb1c4e407c5078976911700743c985a50f7a035437287ed1be24d8c417c44f149d1e4e06a96bd169200743c987bd105d1e4e06a96bd16921b0c06a801d03561e4c95880d50f2600740d586c3111620a65838b3b15ea1074a0847939012210a361c6c3003a03544148edd10122d22361c793003a1ef406a86e710521694629846303ce26e43618edd101222745984945818a34fa44ec76f160e2d0c4eb8a5f15322cec5708ab3147a27ec2c383a32d8a408c4a689a906de0dc444e85e11d86201c3a8894490530354b5e801d0f7a20a44178b48931b1484a3785d4905326343c980d52d7a2d0cb5e8b07003a1b9c4dc96bd1662078c3b789d714be2a6459d8ae11566) (ReplayFast.packedGroup 6 0x102c3fc83590ba51eae8ca80c9043a2d2432bc6570f375ae402d479584ee09ec82f478f8c0e117414d408f811e0daa32bc76304665afa30ec61d0c461f9a209c27704f61a3a10ec0d501921eec030954109d213b434686d50a4a52c40ef40d5843a104c06494a5043a104c06a8b4909520f9206ac0c901aa087432b87572b361c96118871f0e09035606a821d0caf104c5a440d5843a104c064852501aa4d9c5d686570e4a12ac02d87631915138e34487a486bb2a4c0448a58843b138c10e835d019113be140876886bb14943dd87b906ba173a10ec21d01921b343dd864309de1d7422d868c89df032436684ee8f17102c14d462596562d143128b348ef3116c5c44741855e2f9a10ec21d24d2587210ec0c9043a14842e7864329621174a37421d843a1c5e030805f0a4a555c2e6421d8192190c10e4657975a4a1402d421d81921eec7a7821d0da611441a5c6930d1a09fc3b4421d843a102c1f2421d869608747a7882301921eec292959b29561ee42e78041055e469c08b93e51efe016c316802723fe35c46c695028c5b1eec36a81d90d25156e3b1805a86970d2c271c64301910ef622891fe869703243dd834b0da6138a1a5c0c90f7618b42ad821d0a4a009c06487bb29561ee41de85cf06960abc3ef811527ca1f8405081071ae118a62f2862888ff1fb423f82288c5b18b43db91490e4e128c3fe954b0ba118b63dc936717b61ca43fe455b8192190c2ad80c88c53359cadd46259c962bba2adc6d509df1eec271c525069717342e7840b022e0a6e3498d450d19087606487bb0c761b1c10e85211be21ee422e86930d1a26348ff81d909ce12ac3b4421d81921b1c31d87bb043a208c14d80610702049406486c70f76306c2e096931f76077a14dc0c90d8e1eec10e88230fd218ec14d902709c61de41a582af0a4a2f9a271c0c90d8e18ec3dd8ed7022e016c29281d90b9a102c349429b81921b1c3dd87e9183618ec2e083412d263eec2928ff305361ee221dc52528e10fce27384e30d190f9629285cc87031a3c275869285473d44330829d886a4d2214dc40323fd087606486c70c76566c39b88fa81ff03fc02d4211902a1b9cb2b40ff866625ea06ac04526cd032600e801f0be656f200fc01d0f92272c00e801f01aa032473a86e52d15032600e80d51032007c2db905d01920abc7658377067655849bf96af08020b34af7818b2c560da2064c01d01aa206400f85b701920ecc1d8805b0bea141431740c981aa49a45a480d5003a007c2db926915322c1c87f8ab301920a6c2f085f500b608cc07f80cb0f620d8c1b5836d1efe3364a038b1681ff035400e8819003e16dc82e926901fe032414d85f500b608cc5d1870f04221a6487f87eb068e087214dc01d003e035410886990b6e43fc40c905d24d203fcb0b96130f621fac72883470e1e08760118b43169a504420b8656842320642db905d1fba1f9c01187b12c26142c98740ff803a035400f85b710321b7c3f387ad20ba227206ac01d003e16dc06a88150dca14443f387bf04225a9c07f4211853a17dc0a9863681ff0a6c00e801f0b6e035437288150fce1ec43d687f12686144410896370bea17dc98780ff0dca087402d87a90f5609ec8cd843b06c5084640a82110e5e04548c4813706c90a769168d9f07850a6e00e801f0b6e035437288150fe2144406496370bea4c3c14d80ffad2203fc8c4429b8dca087402d875b0f5107863538dd0831b2d0c5a68ab3111629f4ad888d10d4e071c65640d5803a007c06a81e11692063406a801d003e07845838ab3162e3d3c2f095b3135224cc9238a5e8337399c29440d581aa01740c6819b003e007414d95270b6e1bac010965706924c3c3168ec0853706340cd801d003e202c4218e2f12dd035600e801f01aa1d944d6805b0a0a1134aab84ee831b007400f818d03c2094eb5b8b4883c316dc40587f9070e4d242859172831b0ac43df95f310162c9a06ac0d5003904962158b8a81ab032402d85f51e9d03262fb8bac813f1efc2ad401f803a1f244e5801d18f6205406a801f055e3b2c1bb833b059a027c1d780c9024a0094b1583692bde1b9c0c641259fba35cc37380268193205419d809f075e0ecc1bb8ecb1b2a35e40d987af2c56562c2e984050249027e1bb8b9107f6062cb15401f81aa31ec00e9343013e0ecc1d783b1003e094c414401f803a205436c805b0a1217d406484e7003e120439781890f15032628485f50f520f9431a409f98f600749a180d50192018402e9635013e094c630409f853a007440a86d9013e33cc13d934d0f2a0d8c0c487b10e5e32243f340c998f600749a180d501920a6c12981e110510a6e00e881520f21b647ee8025031a430c3b685090bea139c00f8cf309024d3477e872e803f205431a85cd07e6007a064cc7b003a4d0c06a80c9169250f4b0987b50f6e559c312958483c31efc158832f03c20bba064c01d102a3f74616956701923d2402d85090f520a8cacd4253902a1b9c93596570049027e00e881520f21b647ee8025031a027c14d87a304a60a8c0da429b8a1e4d34397879b03120454955813a84a71b6476d84090cc5027e3d0872d0e5e4d340c48115013e04ea0c6c815068a18a484440d5803a31ec6d380d526862d24322871681ab0a6c5318c7b003a2054ab38741031a0354129878f1b1e)) (q (ReplayFast.packedGroup 6 0xd2a242c7cd287e1f2c17c8ec102060c1ca8c802116b9040e5688573159d0346242863b1be24d1441286270c3e188c30585f30bea17dc0689261168e1a642f08b590d7a1aec08189a916022ab456d8b1100b629dc57791af0ae648043a2898f1bee3222081cb5919be040c55092011545040e66f87cf291e233c940920115a229b4572810315114a065678a8714d62b8c081c3a30a4a00844ac8499014610140818f7f0ba549865a384850bc22d643e68991131e266c62a8c4b1732359441f8b0113ea28c45568adb2a8e49845888a93228a47c496487450ae648a40dd854f23d210f485886910d9629da6f8c51d2026209430f93a5297e10e49ea8659022a37c2242c485168948e659685f3162512165a48b35090a1abc5a34485966a2d1c91c84850bee17d42f9860b0cd6178458089f514622ab456d940d2a8e4984588944300b61d143a6874f0ae626444c7899b18aa2e646b29145107e47a42a8854f016a10f416d8e61216230c453b81d319120654935ca2f15dd121656288250bc21fe41c184851d5a2d1a242c8250ff20db492d8b0113ea28c45a38aad281a2cd45498485255148e691c8ac49b2b52fc6ca861f104948e65a292391692147493580791af21fe4b059209269216bc5ee90b4a4d714742f093a5082e10a4679925b955a496c930cb4715b631369ff8c4d235d496e5568b3515b60e8c5a3940d27fe26444cd8cef107e4c5c325524186da31ca91ccb49104a147403c8d790ff2582c904934917ba43242e990a90b3a180c3bc522f860a2972768c71f1da21e8a916c1b30cc5486e365917ca423291c6ab8a80a3ff48045bc8b0ea3f7299c1908a488913407c24450b18526070c85883daa3a719c462193fe890b12145eb40818f5a02025d8c17f1761471636a8dc0a37b18ec362868c94a746f4526858514a546fe8688ac6a377315467d96b30a5d45ce3a59172a34f18443c2519795460c045445189955e0c0454a4eaba3da3aaa8c2c24b046d178e22285e29973446c65c877f0efa47ac6bb5173839e19ca8aed0d90f0939261568e48a293076c9dc4e49817a39222a9c0150022154c4f545e38bc6153a8a0c0150022482c4f5512f8d761af4534512ba77e11c2794c41d25113bf67948b4b1dfa2cda794cf29228229ea88cccf31696359e59b86b515e133ce6b38cf315e5445e579841d1671442e57f8acf15422bf434e93fea1e72ae42c28abe9ff318ec7fc50d3950a392c54750d195722afc5608e4b156d359e3578d66a19b113c90f50cb96521a8c59650c397de06bc0234b658bce47ea439c30716c906a643981a8a11338649da507985264a4a762c0111d8941d632086d51289419e39090250cb2199a1ffca6528c246fa1ccc3f907fe4d341c4825b026e0e62826cabf0ade2aea813d31d131e35942a880b5222a153c8fe8e60a0472e544c78b6e9bd713f421f8da91bd61862644c6d719113fc65788fdf9a562cda7e6d57f1605363e3fc8d8f0fe92c2e71f8aed0d762cfa574cb2915f62ba4b3c8b0a9f3b037c4fe4f8787fa03dc1fc4f7780424ad27bac5b322b93d6e367802e9e930cc4010882e9e6b281488c8a009e0b00849874efd8d6e29e276ec67116853b6e5b48b59152d3b5ea6a8f8714853a6e8098e9a9d9735bc1fb4c838d9218ec64143e186860f82731c51d2b96398a756c6af16693a8e1808aaa82d305a486c4e9b80f21fd43fc8e6704b61cf274cd02123264be274ac4b709621852743c4510829399e28e843309864e742e94e638a3a173c85492089cb71ca4a9e4e51a17a4342724c32705e138fe35186a915e138265998aeb161a1aa46a942a1854206b41154dfd8d3a1aa45754df1993e011c3fe82570cc50d6e1ad8be10ff937ae0b58d769b8b36945ec93369b4f0cf495d4d9f986e11c26cac7f50ff201e46c7ceff225536365fd87f906da2d54a188b470f962d644c88cfb1af70ae45494d79a31e1fe26b9cb3b1532289c53e4d71a6b61f3a6b3c6bb15d533ce3588b3884bb2d343578b3a84030a7c1fb820104b9336626187fc8ef3190c3bc805a99af05fc74d4cc58d6a1adc5344c8f968e2cac7188aee991307643484c7b82e20f62630c17314a930b609a8ec0984b076c9c54c1b82e6291a604c5b5134504d60c881350a792f6e1598f4c8cdb016c6a2866c971716d428e8548964f110c27e8c8e94c71014204870c939716d48e049ada322582a4c6c51d00f21fe48c892c10a81212e2d8884a92df1ce410f44418886071c18480ad088242724a2c76325bd23ee3dd90ca91af076c1998d8b1e05222e40587e691072adc56386bf14c91e2e1f9878a90530324441821e8fab2aec55c8a9b248e291a3d5c7630e19195e1a0819c88ff0cfc23f4625ac42064206ac0c90c860352078c7b30f76115c2d28a4f0ace1fb40788022843b335c70440d581921eec06a821d0d9a0d6429286570c491e5657083a315651e3e2a78aa28c4b0874b5e8b4886b313a4276868c843b149406487ab043a03542f094b106b201742fb85ff022e33143b4878f24221b1c369843d0c491e3e3d5821d06b203243dd834b08164322312cfdf162230243128b0086b3032406a87bb0f721e3c02d83590c0e1174a4c87950faa0d9c41493488fab03242e587d5082a220e264957086b3202c3fc934906b220a624f85d28f1f1eec3c7829b1016) (q (ReplayFast.packedGroup 6 0x186a51fc38d101a1fda4ecc80b0fe9254e9a9906c91731eec6c94765855e0b3497d809904b2011a3acc19504c208f40e988b90529188e5cf8532890b074c41588a086c318f43908c1106c213ac33e876b0816535a1b0c63d22510a0e09c8c9e824b14e409890a9172658ea068c63b0e7d02168f382b880f32d1c5a280d100f20214b1e8b48810b2d2414180d100f22ab404286bd0d461a641b0838d090a1d643118b5102491d6653a81b1066e311a092c38d0c46180cab487590f9e263c6b2812515891d6631d838d05f20c343ac8a411eb2077c4d2868e8eb318ec1c68c591d424f7495d84050f6e5312242c38d0d761a8c8978aed18b23a849ee84050a4a53121b0c0850d762bbc1b08b510c46432c2c28b6286c3021435186bb167a2bbc3118b0115262c441809201131e3594562837d0249021655685e1010a0d841c6844b0909188e31d86c90c4512163e5898f1aca2b147508aef14ee0494a5a8a3f16790d861b0844ba2da161458043618bc202143e58991132e263c62a8e7f189635945628ea706fa2c044e889f516562a4c5778125296a1c8c1d5968328061c3c3be877f165e4362092c5e10c761b243118603162255a42a7843d0d1a1ec47a081250c0d02161e38361071a0214562436188c642ac3e5899912a2263c5cc8c4b132e39fc5628ea7160227d45958a931fce323c4ec83010c321764212836128061d34387817503561e1c11f91f2884b050409f82dc85072d2406880790bc20a0c21286a31679109655694b50a3a45b41b084250f961f342b68b610b26437c52593c52b8910964cb8e7f22362bbc4e88b3d21be12142cc8b1086c3163c27e85db132e39fc3be8ac50e1e500a141c5e10c76109414186bb0eb22ab428e844b0f9e264467d8a9306c22bba3acc56d0862582a225c301061a57148478a4285070a0c5564425886232f2141d16d0c76147432389d113ea28c454983010f9a26444cb898f133233ec73f8d7d18962e644a88361158a3a9c57795751fce323ca0186190e1e327c0b28127194235743c3811525de1d149ea80950a7617142a2858f0c3219ac1418467087a112c950890703760a1c0a082da86c318ec36484370cca439490442838a4e105c141823f18e50a0e74a842481a32d1c5a4807906c203445a28b3505062d5401783c70bc252d458089d113ea28c45958aad158a2cf4709858506fa28fc2428991132e263c53b8b1119de315473f8bcf189617fc2fe91730ce61c8c02d81bb073a0eac14c875915260cdc1578cc107ee08a441d80f51add1d6680d96812d0620b48ae4283968a2cd4a5a8b550eca17844e88a3116562ab459e8a3f14ee121458885ff0bfa016c14c8283056a0e3419b87590ffa26444cb870f19de39fc6508eb7082e43a2141ca9306022dd49f0899703762b1473f83b128060a0c387824f1942399c39e44858af22dbc8118e15132e11145ea8cac86c301e44098bfb15890866409821881a301e40688b451d5a2cd433583610f82121456282af0c863c42242c66b06c217f42ff8521078e17845808b2b155a2b1402d8a931c460df44c88997133233bc73f8951090a1ff45958e23133225444c78b99132233ec62a8cef15260c0412f8585146227d44e8870f2d1a35745c08a590fba254c051841705be190caac81bb18192e067088089241e069c610903892a7115c2d3848f0dae194e5138a76890b097c5958a3113a22bbc7f38c8f083a27642ec8f710ca61e1c80b823d10590d861e385e116a21f2c4c8898f133231546258d6512a2254c562837d16022cac5568b35162258bc7539247016a53c41b08a9306720abc7a0883b0c0e01ec2669289083a409a1b0d2c713a20c0482883610e26213c0d5888d20d10d866ae81ab034e36e2068cb451d5a2ab42f0807901a217f42ff848506c11d663e5856d2c164384a5f93d52806132434a8259196a2a4a1b0c0d10f821f344c88997131e26646778e7f1afa312c5cc8951158a3a9ca018b2b166a016c3878d5d17020d843ac8d8d8b2629625c0c51d055e29b632187b88eb3500c3878a3113ea1514293866b078e0d8452c920f170a398402a8885120622ec96e8b2b15de3f9c64786190f0e429c0b78295006e177a1b0c3b10f821674321960b1e22105c9ea84292ab20d84650829903b24772068caad078e0344242c30d06022b1452c9535152503463e68991131e26646778c4b1aca2544562940316562cd4588870f0af235745b280d11f36582a068cea729e22c4459589f5019a16cc5778fe71ca101e65a3807901a217842428b3f15ba2abc0c983071352337c9ff8b811c7e15b486f8b030ae629b2242c07901a22d242f084850d461aec5558ad915da064c18389a919be1d642f99103161e480457f4759904a432c809903115fd12166c685f70be617840c989a919be50fc3e687cb16b215b4ad687590c4e12126c6c82519134d145624079968e03445a28b4916aa178464485f300f22cd40c989a919be442c5ba87cb263a040c1838aa280f332245aa85e100f2105c92d40798a3a582c90493a50b5e01e496087f899132d542f08c891b1a2a9c5509473032536365aa85e1032626a466f910b27fe388c56a4c89904a365403c8e9b0ff235e49a4960b24122f7403d96751b1a167485440d181a22d12536d031247103465a480d11589188e2fe87c108ae) (ReplayFast.packedGroup 6 0xb24611c3b719ad293e23a8285054a2d545838b4f1662388c5a18997251239fc20b8493169a13c4ad887848f270d0c0108e9287cb00742de83e5164a00bc02d850381de00841a181010532364c1648d88898b0d0c01082a1098a011a1f2c343003a03e46568b250b72169c30385bd004200bc262908907c91316010850d081f109c249401d81de0d0c01081070ca23d6404b840f0a061e4c5278b25003a00bc2624a4f8a0603bc1f0817f00420d0c36b8e9b00b5131698784951342131415080468f271e4c207840d0816173459245038f2603bc9bc8ed3081e00841a180ef020e025c03d8f590ca2369c00e802f16a2308c527829f008e140c24c8417086a2d3c5aa9289160d293e76980ef004219441a18107012e00740178f591b1206b4292844d149e4f340234ed39eb2008436b8455092e140c0238ead835a0a7c6c44da7881e2c926aed65d0c7e0ab46d34c238042261e283844d092d1e4e20780ef00420d0c083809700f619443c98f9f09d2137c34c86eb0922105c5a78b0716621614944479381de0f840bf80210ca2181c2278021068603bc1f0817f0ca23d64303805b0a461d9c03893f10ace1ef4302802f2d3e4f34611440f81de0f840bf80210686041c04b8f590ca20e3420789870f26011c0d6829f1b12560436b86eb1aba00bc3024987889e1134303440f80420d0c0778107012e3d641f0817f0ca2261c228844d00b601c4207801d243a00bc0d6969e881f03bc7ac83e102fe113402d838d081e0fa41d88ed31589103e07783e100420d0c083817f089a016c0388299081e10342278451071a3e1c40687c71d5a3e6e16387b89d5b00841a180ef07c205fc226805b05324b94660840f0816088413f82771b2b1c34562498780420d0c0778107012e3d641c686510f26011c0d6835f27f245a43da829f284a362436b81e5112709fc13b925915891e4e213849509221ba428183b5ad1a1ff2077c343004203bc75687930dc61bac01783b52cf6030405f8f5911260e3422785231f36587c90f883b05961eb407181ad042a011c1fb8427130e36542484f9b81de3ab43c986eb005e0ed47ac8893089e0e3405f80c10042357402d86050532204c7ca4d5d80c2137c0f2849106be109c0234987876a02fc75687930dd600bc0778f59023603040108523130e09f41af8047084e12842278d5d0829261e02d83c508a60ddc15783690462011c21389869eb30d0c0498eb5830a34326cad445082a12fc26d84ac9abb0ed4291844f017e030475687930dd600bc07780210f5a1ed420490cd0922137c02c835f0c0a142c9b948938f261bac7568475805e2c921dac7930dd61a640778343004211d405e8d951d6a01ec04980e31eb2224c1da8d5d082e2c1c5a79537162d0ed6282850b00b60ed41624d5d80420d0c077879308ea365475a809301c63d6437586990146124421e8d5c9eb30e34aae81ad042a011c1fb8427273211344c348939b2a3ab43c986eb005e1a6405188929d6b11d475687930dd600bca278b249b2b147caaa447588ea032a65ecdd70f95224e5a88b07169e2c5c7d187cb1bae450a23ac79301de0d0c010817f1a1a024c449847508f6102c65e4d5d960e2d3c9058b16997b057416293e52a0e132c5928cc117262b12449c15d058a109c24884c7097e541c42e8b248f2703bc1a1879302fe34340498ead017a0084987815702ba3654b4f8495058e06b4164840f0816011c26383652c924ff23c9c0ef0f26357465e80ef1aba3ab41a18021053208a40eb844f11251e4e75680ef0686008404980e31b2a1254226844f00b6032c14c87929b2b109c1c48047053e3652756c0ef0686008436b8e9b1d5a016c22a849709c2293c689821701953ab636b8343004203bc0ae817f1a1a11440498497092a1314162c3892222011a077c2c500be03bc1c68c46858b00841a182c50dae3a6c0748c8f0b4e016c22a8ead07123ad416981ff0d261ed48994eb58dae32dc0654ead858a1b5c01084271ccd3a6e0ec8299045103be07482c50dae323c1a1802101de0b4c6c9805b02ba190c1fb845103fe1a4a733c4551ca3140c24942c580420d0c0748df10b4e16cc2dc85bd0146399c16282d3071a39426f8d4490dc65972162c343014616f42dc80e90b66169c7338e9b03620b14728944f1be13a6e3da93c9107606c47284e6781de0d0c01082a50dd236246ca8389058a14346f642c58362169c2d980e90b7216f405182c5084e399c72842c58b4e03a41a18021071a20eca2787b70196057466b8215058a4f32733c0210dd2143416284929ca32d5458b8b0716622d3c98e898f1bef35944a34df18b4e4f940d680e901de0e24a824d959b2608a41fb82e903c9364e030805d053208a402c83f69abb0d0c0108d0d092e12540c284c5195b0e249e18046858b113c647834300420b141148cad11263b8c0eb8cbd889a016a656c2ad1127079402e80ca858b10f405182a505320b141fa8eb511260abc205844d0ed65a62162c0a3191e0d0c0108dc111260ab4b4f80cb058a05740bf83fa91270a941a1883b1b4e2d545a78b1724162c1ca0c83ed1125323e1a187b1134a20ec623c377159501f618c807d05752e0631d86c90cc12d8eae08099008646448c987e305992d862d89286965f02641a085b5265a042a520c92918aa35f44a58471277e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec321851f18e2100c7cd85409b97100c6384da7ad3a0354b5e8b249b2b451c3dd86cd102a58fc6e0864318e2102c5a487570d1e077c209870c99533c5c5844ca395ea107459d4c6d954a0e8c569491f8e320b063958b48832f18ec36687bb05822054654819719460ca415688d7123e3f647fc8f8308ba100c22d81dd0b82009c330805b1b961cba48fc2c1102a1e2448f419798da100c1608809032d31b631d86cd0f7646f46ca8c6c99530b044048431032d0b0631d86cd0f7658fc6e087e918da100c2068c3305822f9a636c63b18da46f249dd1950f71247e31d86cd0cc210143af875d22fa0f443dd8403085610bc02d8693004e011c0ef8ca306520ab4b108da7123e24ec06181611951369e05e8da69b9702f40bd8da78126040248fc91f085617026cacedf0f1245f26c4d1831b960d92671c15f0ac1323e28d8c878ace4b6c2b04be588624ba2155c2ab13721ef42cd87ed06662ec25edcac7158224145614bb18b36293c6438cc68557323c5d8859b0a361b5415593c517b60304663853a97b72f6c9748ed9012a10b40234bdb901620342cd851b0f7a2f942b38561014602fc2f08bdb032626a44678ce29abb54ec56e8a9512b22aba671ca93155a551c4ac8ada97b701045c98bdb043e582a5edc0411f121814272955f17b52f9620192e885574ba46638c870556323c3f082ad1db20264216919305cf533402342ab97ca146c2cd86e10dd6101466c8cc7190e030c64787e1101620345d887bd0c0a018429e80250136010420482ab0372088417387b899b342d48704cc78b36146c3de9154991f166c28d87bd0fd6272c1998a4f22aa321e0628c2382be2f96201936097631b9c4049004949f146c29d48938e2242123ccc5ad11151a2e0d980468d0f076c60644e383320afa262c81719c51276326877f00e608f40f4889688fb43ac3fe838d104911e63dd86d50fd111d6219854288e7190436a88d687bf57ec299426780de099a11ad6892d0d03e601082350ada16cc2d385b901f108d6228849681f303e401083431d36016c0bf8235053e362412b8400846b00841a18e9b00b60ecc11a82c58c822b1211ac01d07be00841a18e9b081e016c1d9823501de0b14345868721123652162c01d07be00841a18e9b081e016c0ae817f020201ec0ac816101f238bc0ed839d01de114479b908909261d142e884171f462c8c1628c55100e26a466f87cf0a66570a207c229044e0a7c0dc43ed8c76344c5bb83b717c90f7e010824a858b269c40340f980420d0c74d801d07ce0fa46c4805b22c205742d9810101f206e4125c451040310ac249411d808e327c78740f980820282077c02106863a6c00e82a527ae362402d817f01de010412c824b04ae08048b0815d0b66028408040ef80420074152834327ae3624077817f008e06e4228842b092603e45d8840102ba04e408040f98f322e02077c043008a14340dc84350e5e138c249401d9d2603bc36b801d08a2131200ece9301f2011c077842708a2007401080ef0dae16e484486431d0e14945928e9301f2011c07780210dae11cc228840e81f303bc36b8eac81df3a4c00e85a70b6616e42de80ef068600841ef838d07ca0fb4243847d023a32b402380f9035a0d7c16294fd2c3104761c68343023a20ec66c8502823b0e341a180f9023a0a641fb828104f20ec4562864524b1047607c802f071a0d0c23a81e508f2180424e8cb50596088408e87b50f6e058c1f38fb2893b017c3b58045042a0fdc1d98ac5172612849ba447981f201141c6834300b6046c24e85032a62085423c83f68a071ed43db841488f30e3416383c526d2562a23ad55d042a08141fb8c67076e1eb43d78cc700b50fb61ef838d1d2600742d385bd01de0d0c0108475053e0a64023847908e6109c6f683ed09261034281953103fe4fec1db82ec8a070ab4163969e88f303bc1a180211f3205fc1f6447587be3a4c1a18021045211d4a27883b0f261ed4157889288eb3a4c6c481ad008e0d0c010822907be0e3400e80f91b26308c1f64473871a131c3fe43e5871a0d0c15295a887bf00742de847501de0d0c1ef807b1f3205fc7498cad00420f94114829907db109c1f6805a87cb03bc1a183df00f63e640bf8e93195a008421383e500b20fb62268e5087cb00742de85b901de0d0c1ef807b191e0f940ff8c471d2632b464383f90f26207413f850d0f4a1c745a443e581de0d0c7cc82d307da36221efc01d0b4e16cc2dc85bd0ada0d0c01083df087a0f946f88473054a360c0dd8b4f08f22d0c34e8b3a88f3293c3e5447396aa2c1c5a78b171662388c4c78d65281e153a1f2c01d07be11e4239847d087a16e42de8343004203e428183e51aba0b24226805b184608a41528b25103a0fec0b0961c984707fc61181e49abb16f42d985b9068600841138d8903760a945aa8b07169e2cc47118a4f9dce2d0a1f2c1b11bda19921efc34300420f7c3718d5c87bf00741ef80f91d26369c1f280610b6616e42de856d004211d452787931b120b24262881d1b390f7e7498da707ca018400e85b30b7216f42b680ef068600846f88f9908ea293c6478793190e0ab41ef82cc9d2703bc1a18093030a3e626d3c0ef068600846d386e32cba0ab41db910d2575369e0778021068605fc080805d003a16cc2dc85bd0ada11d45278d890f26) (ReplayFast.packedGroup 6 0x1a24012822680771904976851f14c61ec44a2803b257e07fa531d2bf226507fe19b9271292244cc3a1875725ad00ee97683370c822e4c01d872710760b4c4d287650f6e4ab42a0840314c61a4c3b081ff1a8a05f409d815907ed4bb619b92f925da4bec5c9803b0e4e513c169813b0eca08541fb815907894be636586d1066e49c43b181d925f2190401d883b134a1edc34b84030a814bb636b86d525da0cdc02d876125f62e4c01d964f107604bc72184a71ef94bee36586d1066e49c497cc74309924bbe28f8540a5db0cdc0c1817d02fe32b426489938a86150428d85c48f4b010c8c989928e3b1d5c320871d0f4a12fc38152e18226174a287c71d0a1e1e821fed34d07660ff296fc18b0b720f8296ec7c303b61b448ab4c51834a0bf47088c5124251fc61a385a90fe14b3e3af875d00b54b064098c6f07f5455e3209156a56b15442a780b700a21122958cb1b0d6629ba955cb3b0d6629f294ecafd0d5e2c0a124c24905514a66a6293f30ba542061939080a37b16e401091bc9bf71cac7074d3b867a008437181b11a765a8a6f2c0211ff603046fd81551bc949f635a947aa4b70044009901385be2782661c34319853a663718d228c571afc6538d7d1bb618ac2364e218676346640c87f092c71dcc1ee48c79c4207c440587f906da210c68c88c718ca258a720c5a11115258e4b18ab69a3334646ab8a9c92c7162c20e89629c43202c42185b70a4e3f0c5b1c0c915792ca619d8c6295d3132429d4a2b80c20f0a41ec0451d311f667348aa48dfb3344404880d1016496c15783831a86390406a927d16c61f6416582cd013a58ac77f83691136390c37e95ef073a20f4a588523145606ec0ed8b1d1f462c847108b1a907b03541e18f4102ba20f43eb87b90a462ba241ec83d15d32c2458c8aa51cd2294241ec7bd1abd1f66668927d16c6390406a8d430e1e2024406880b24b60abc1c182b505f20cfc19492f10fc21f8c3ec929305a2548403d962b008604840208eff06d2226c72190130df6077c1ce87b90d1e148c20392c3107a2ba452b8b0f155639a45944ae99f462ba45e4c8070e8e2c82574d3f7135226ac4ad892710fe24344998e7f1792519479f8fdb15d253a47108fa90e8e1272949c259036d49f66a187211c82035458f4e419a8633441c18e41193e1cd404c876524921f8c32f85429c8349f46a18e41252633446a1880925321cf4264851f0a754a665c980991afd4a5e04c8b92a5273344404880d11c6496c15783830fc61f7c2d882cb0eca0094af78727046e09dc1144e4199a22d8c93e8d4310122034405925b055e0e0c97e8369073a056494982cd0eca4b3c39384c3099214742e692e92c16178430186070ada1f7c3eb85b1078655a42748a2b1e6e06eca5a872328ae26a44a48e05252e390459a529794ae2cfc5948db715d939067208672a5270abc1b487e30a3e4a0629d853d09921a5293ecd4319a20abc1c180450082093c3b2921d0fc61f6428e960b24c310243dc521d855e0e0c90e525b855e0e0c1a082cd01264b9c06a8d4317262c7a5b1c80d16c62b4a90ed34f25f92d8e406921d1a860abc9308b6324b549866a1880d21c2026492dcb9315b548e62cd84570da6395c90fcf9f1341487606a8ad2a41f1034349520782e6164430d424798fa193498482bb0252091c93e51e79d2a14ba862c7210c7a43128eec1c7132e2f3c3558672a3b31b2c31d8692a37b14443748496a32b26646d24f27854a1ba479344c58b6213128c8c04104624962465c811119545769cb96be9ca339443f5515587460b7440380a30bc2474c21e8568a00713cc1d183d907b608fc08784fd0c32400c30d4bad975a3652886c44321722412728c7ed0dce208a5d6cb311ca22b2c5928b49221a17fc5d6510d8a3614ec0628cc6a2032d2456582af1e9943962d690df9ca22cc2616c5b5004257c471783490f5e30b402e930f0f3e07946c150cd8a3a2c92865c59f08ae15a285acbd50ce93dbe7b788e30441429e6768099188142161839030a0bb0ab495d4e338f8215740af829a8a63021c2984e258f7a3892671c2ad018a1174671462586820ab4719908102a61892813c6d5055a190c46b50238f7618ec7ec91d90d25404e3da9273286a1a541b4889b0dfa243a7d9c45d16ed3eae3d887ad066e4aea7cdc38d0e5620443fb4f89a6a614f269ec7bf066634f27c3c8190b6e41727c1c3372c113d662648c6e8cb31964b0a4ed38b5a4382756d47f15b531c6493852e917322e46388d949d274ce402d4e51962e394452f4c71917231c45924e5195c239a45594c7191722b2c28e87418c861d020dfc1bf055a31c43218e510a3a2f9a728c1bf065222e45924df1837e0ca436688b9055a529446b4c71837e0ca445c8d94837f1b343dd81bf067e314c45c8c710b363652638c7bb037e0cfc45c86cd18a631c42da8d95964a03545654c71837e0cfc45c8ab30d9a1eec6078d95037e0cfc45c8c711661372e06a8b2498e32c5c52f8e6915c106fe9ab86cd0f76303c0df9101068231c452f8ae1156620dc7348b169a37190c6e54c719b2a4d5c59841bf8d9a1eec6078d951b4e4d5c2b685b50b3616c46388d1a814b00640b9887f119e243406f81bf214e02947d54d1b94be29f45988ae115662c5c57a920702e60c1400c80ad228a346a638cda70d9a)) (q (ReplayFast.packedGroup 6 0x1ef48e1493b89fa481a42fc7bd10bd1f962d6906a8cbb14ec29e843321524d341b2465586fa0d8a2acc5a90fca166c36387bd055a36c461a865d0ab219523d2c81b177919b69c5805d0cd91e460a8813a8f131144214848e8e87190c22e8689a95e17e41f4d3f11c6652ba1f2d153162a29742bf8af2878b026429e4215a9de148c1bf94ef0f8208542b68567295e057c2f985f900b6190c062822f0ec62c8c528858d16010dfe52994b886f7016c0ef954086b318ec36482c786b20a6a150c7b71dc90856a778457041f4e7c52e8b050b162bca0bec17d1635010632080610ec23ed201dc20f042a00ec00e81130082467c387845d081a0dec1638bb70f760664150437b841e116c205840d02260dfc3b1837a86ff0cdc107845b0816103410a81130c820f14386898906fe298c14c837b86f6016a1e2c20f08b6076402d840b081a044c1bdd0c91649083e01d801d022601048cf837b0c820cdc107876107d2129c1f2420f842a01ec01d801d022601048cf837b0c820cdc1e283e90d121a3434b86990daa0764107878900b645842b68b4f160e328c94446898f620b2a1f4c259040a1d0c3d784c308290f1610a803b003a044c020919f06f6190437c83c50f5e10521e2c337078a0f9628182ca878b1904163893a842b0cdc0898041195a130c10a42058d1a081434b4215866e0854166437fa1e209e43c842a1969e3d1c57a8b3b160e09743e58bd920590856157951f1649010602180410716024c9ee874282270cdc1c681130c860f94150872717261ca40c287a501264dcc169944f055e04ec10a83f71f6e05641e2811f09561eaa10ac299042a084c344815702010a8619b8643071a0a8416689a50f6e338a150c3370226190c150838d01261a0c1f4837f0f5e1494206869303b2243c90e8ac486ff327c67187b105960964b358ac522fe0dfc03c85cc86ff487408d805d06fd07fe0ff87ca99c7525c3dc4be98d1a48d41a543e980760e341508113066e190c69c881307d22fa43db8525059608541fb92e506ca2b125f4c03b022600740498c9f06f60cdc321838d292e0b2c3dc82590d0259ac20a4a6387ee03d4110478983b2082466b805a87d31a0c19b83e926d6007419b821b058e298c08487890b7d298e19b80e902ba3b043c4c7c107e51a0e94a8ac486bf085420041139a720a8401d881302261b5c2e3835f0d061e2422e879b8a464fc23c4c7c1071a0cdc062815d02a20fdc10a82cb0f6e338a341c7c1055a190c1f9435f86be4e3c93a939086bf0a8401d81130d96204c40883370e1e0d7c3c48199196a2af21afc35f0226204c40882a1071a00ec19b868305a60b2cb1587b70b9e2fa403c46838d96096410285250d06298c2e646838c0601e432095410f350d7e15081130dae0094365881310220e3401d83370e1e1ebc3d88683134a1a04165835f2c5606643c485d3080a22f4b35411390262044150838d00760cdc38781130f5e1ec43e187c1134a3eac165962b033209643c485d314c712acb354789a9de2c8c3c48957178635944cb8a628f133e8c3c4898f1aca3f6c5cb8b0d15fa29549238aa88f131e245cb8b208f133c743c446858ad6159422b85c687e7148c3dc417d8d5e2c82089c38d066e0fcc3208b93128a1a1416682af0d1205f409d811315791a161f983370d0a1edc15782c717d22af2531cfdb0f174bd43c4c9b50f9d1a26320805b0f164692342c3f3172604c4320838d0f721494206868d0df60da455e43f387e6204401d83370d0a525c31d92ba8d0b3bfcb18873c87e700ec3938043066e525c04e883a85431eec36a84ac80770cdc01d81530992130c26382a1071a4674321851f1d0e105429d802508b611741f98e9b00b6060cac787bb095b203464841839026060c75d83fa87e70cdc1c6919d0daa476c2e242a185420ddc01d81530986147c53194c516490e669cc9390854300ec0a984c90986190c28f841505421a043dc42a18076147c0a984c9066e467426186431d0e10540128e9b08b6016c3dc950d164907fe6798d6682a70cdc7c8838905cd00ee19b803b03fe0e640a984310992466c6568097058e1a220a9c399007607fc3da87b7066e316439c82a502a6130c7438541012e0b1c6984153873200ec0ff8c590e720a948cd87b10f6a1edc19b8389195a011c04b82a1004a1144743868d0f161e240a94399807607fc3d887b50f6e0cdc67a92670732316477f84ad0e7a32b412c809707e512b63db87b509863a1c25643f38e7a0a7c1158223004a07642288e870d1a0fcc3b44399866e10c42648eff0e7a32b412c80970d1100ee15783990d0a2b1494b803a8d0b1b5c36584c90da21ce496a8a1b007619fc04b802506bd0e6636a86d70f6e0e6402284c30a82025c1638025095a140c36586d10e720cdc342867d04420a6496b44ad8f6e1ed469c841510261174ac743998d961b5436b86d1055a0abc3d887b7066e0e241cc87391dfe1cf4656829f012e00941af86850a0644cc256821900f2563c9268c7ea267017ca4383f707f2204c0c743998dae00ec04c8097008e00941af8685117a36120a9c40102a60e626c2c2af157907fe01d82c70f621edc04c8b93012e190419b868903fe011c14f822b004a114474386f90d191a262648429008e00946c241ff8f6219044a287b7008a130c96b84151d0e) (ReplayFast.packedGroup 6 0x1a6cb4051c3855a470a3a1c5230e8545ce34d91728ef314943bc53bf9ac2027a5c4c5251711338e1588ce2a1030ab4840506b8a3e41aa9dcd0d5013d4ed62c694e6a7632de43e686ab14f14e3619b938c96fb00845be53a180f64a226f4cb21163a2c6457387471bd14e7e03d80a3020d1f8e31887e30c694e0e390937916494dfe3a38e0c9a1f100468783fa808312a40204945928a40021c0c3810cd94b5e96b8ab6a1731d1c5988b1715ea42e473e4c5d938a365c62e931c9fcb15cc7f29200a6f3467c952c7211595467e8cf8115175312ac5d450418be61484a8a85cf2bca18d426d84bf208139be2b98e6f2401138e3fe866906da138a88ec18b0b7218c2800c05b0ec2018a1d4c3a904da201a71ec093289d343e139937e9947025ca274bd98c761b2c089917c80a301445ec93828c4b030419a80270c4a50aa5eccb4d0b6a2c8428e95011946014404f8b930c8a2f62651c5b5200105461a085b5004e38f465181511a1e032a800d60b16413ed604b948a8d430bf43509000931b071c17e86a1223907be83780c880a307bc9bc8a9517162c82027c04f00a21d520f7c98d03de20345a641ef83de2cdc7da9378a337304404f4fb5856a4d3c3638fb5013d07be8cd8b03158e07bc55786432962147459041ef96062d3456e934f14f216d495281ef06da2c84462c5b5013e438404a908c83df0c3c0d2803d1a02231445f8bc317324b2459081ef1ed2582a8cdc52726f13eee3638fbb0f765a4c3638bf32335356e3dd8d5aa2bb1b4c32188fa8e7316a41a387bb0fda190c1618c6324f21174a2e853b2ac6087c8ae8738931b2d34563898d16414e76217809ea047117481153958a4616a422e8b7aa71b0e2c1fb40f18da603c429188faa707032459050758f7a032493c809f0c4241d402d5379958e0354590536b85564d8a8dac09723694d8e2cd87bd200a4d5e3f6834510454c4665883e7272133569678690953b1b541999310948b33545228a7f06222a729a7c5b5069242ea93cc5210b5202fc93c48fb91f6085a996c6d506662ecc0129311a2c632c4979c25103714a6619990baa24f1ed497c5009948e2afc54d8f079cd22aea5f4c7bb25e51f7e0218eff20411bfe22e8f36887704e412b82c9072d027e58f8b49158a202406a9269131a202c5d38adb013e15b42cd85b50b6210ec5a28b11167a2bbc7f394b50bca1a9489383ce813f2c7c5a48ac524d22b6c37e898d10162e9c06a851d101214ec870841727aa01ec08a81172152064437f87df05560d2485d8b45166a2c4459e910d15de3c1c04f80ca8fbf2a4c5a28b3514ee0694359864f061e402237fc439193e4d2a21dcb1f158a035428e8b490dfa1bfc58f8ac501aa14745a487bb131a20243ef86430f722fa42018405087643241634be98c8614749048be908164a624c6c0d5135a16d44c6504b869211e2823c3a31a013f663a782409ec720245924c8790162c925f2ce4116490d861a587bd101218f4390842f0d8e2f9406483611fc21f7c4058f630a46321a7b1c40b08064312643c5610ace057c7b1860509ca1c0a1b0c42f0c7a1ef440486fd21d61f7c1b085231d3e321a217c63d085d0d2e370863f069610be39090250cc210bc202904a922f01eca24434b85560d2c48b4cd5ab0658b4541491781922c7a316d025163d0d2e1a586fd0f7a1b8431d89b91012148c22e8f37295618b448b863b208e1c842178cab19aa132a48bd5690ed2017c48b434b8c761ef437089b9101211747ec862d16ee3044ab4891700be0d2a97dca471c222a0297cc2ad08ba47e2117c64104f208bc20587aaa5db10fc23352e59f722b1296bca470b222afa84ec6fd157941fe6b291cc88cb23445e78ca7119a33bc0e3909d034a4f8c232907e9d9b1fe4766853c90134b5c40492e32d2d484654d921115714b5e40487f491f71694369845711f613b41f452d5941a278c02a52bf8316206c200503f8f820ab46d780c11dc640fa309c6db0c254aee7d38fa514de299453e88f9022a29dc5c98b529a0f176c6838c189bbf19046ef4395872a3d42956c33d2b9105a630b81690c2949c61c6924d90261fea531c39514c548fe2f28a88a46f202cb2b5235868e499a916c63d20b9471e31d833f0362486c11582550362471a90fd21f134215a402f80c4a43b1b846e04fcd8a463aca6fac76f21563f346fa4b838e422e0c84b51c381260c9c16651a58e6e48b28cdc63b1fe6100c81151538d7e48fa899c4ed0c0d326e4068c9a8d171a2c16550f190323242154c3fb080209cc154504b8c7a0514b2450478d8e0514608502d8daa26e27e7c15f00b53ede19893a09f6b18f42188ff28123037c070807701213eae82590c89e3b1a84428904723513b961878c689d77113c5bd412d901657ca068c52301a101f62c68d25132233ec04486af0e264a2404483192522192403e82bf025a46a2719c69b0e92581c3be4a2b80be28aa701c7bb1f9d359e157836892cf1d844b34d31a1520d92671c3b9246d32b614986b303e9328e2da8341012e041a61ac34718c52f662028e4488ff22e432b87bb0dd60ab49c7939103b63b940ae81ad0782497c140847f0d212e3e5c78f6a893b1a6cb408713093929063888a410a5d294e7d18a5284c71efc1314bbd99de3154b474a639dfe1fda529ca8b15a62c647018a509313))) (q (q (ReplayFast.packedGroup 6 0x17cca5746258b5218926b5c0a30aad35264058aca96c71dd45b14d1f886e5a3428b8669008a06d2631cc63159512263a386a709112fde2da8bf69a0339a461ac239157d2fae31f905c974b24ec55b4b6394462d8a5cfc3331ca12d8e5b18ac715962af404f8b9f1576166c2559528973f2b0c5b183bf10162afc560910d156e16c498a4b7d9e0e291a538c80b0b5a1ebc29d87f91eb21fd2495c5bd186923c62da87ec918f16d4b0584052a511dd655e809f0c4f4de45a94489861e3a3a11ccacb158a07c42448abd13b22b243ba880f024a1ff411c8a810c4e2b0431e8d4920cd189e55e848903e227645648775101e04943fe823915024084251951515762ae453888f128f2105c20e84cb0a162ada11ccab9156a2af415a83131dde189ca8b82388eeb1fd4244c1f10e422b0438d8ab50eea2af42448ac9101604b41df87f921d6291c8208ab901920db4540831115764a2cb32892a89132ad43ba8abd0e422b0438d8ac70e4e2e4c3878a71024a2ae447884891502464c15691c3148e0c7c2c68db917d6378a244c3130912347455d8075148d1dd65c981210e422b0438d870f0c162a6c4638ac914e250245638ab516ea2644677864b133620fc4c78b991896265c73f8db9153628344f194c9024a1dd45d2923b1572052c0ea841f1e45231e55a8b930e422b0438d8ac70e1e202c3fc90eb06da04e454094c9157a347c7698a6515720324463904b148d26c609c8b9291e32df44788abb157a17cc4d84b7d94e24adc5e18abd132e1f2c3e6931d0ada1634a048abb148e44fc54d48f194e226fc506860b0ae64c744c88cef11e2538c327864b048a4882478ca71263a265c73f8417083a23c454086270626501a478cab7137e2834305914703e22b1c55a8abd11e204845c9944a91e348842ee8713052224fc3c3877f11e24a0a313cacb0ae648044c88c5519f6021467789bf141a182c55e8ac5140e2b045388b59091248840d391d1261112262b9920113222b1467d8a07158229c462a8085141a278c8f790351ce246ec5cf836d1b761c3c3fd85250c4e39e42444b59a56e4c9a538c6990d5e1a7435a8ac715862adc407871b1ad5281e31e90671eba3d42042c08b010926c655e8f4f158908e655e8acb20422a044ec8ac915722b14409880f156a2b1c189823915821abc5ba898f18962e6431384890ada1634aee8573148e2aec5c6807515862a6c377c74722a912265658abd13b22b248108a81158a204c55a831304722b044078ac716ea264467d901f19de4fcc62a86af0c1626fc50689e309121c4437792211b8646ea313cacb10262ad4189880f158e2dd44c88cfb203e33bc9f9898f1aca312c4cb8ca718aa1abc30589bf141a278c55e85e10c4e17cc30f877515762a6c2b991390912028c38886ef244241ec0448dcf148e281c55b8b7d14c908e631e90671ea20664a02836d18fa17cc2b98aba824b2b1c5628abd1596049455f823916a511f630f853c847307c455a851d0e1e4de43948b9315823eacb3e86af148e0c7c5ba899119de192c20b92092c16402c09c861f0ff1049655e8acb0a3a2b1c4df8a0d158a1f243058a71136211f4904960b00f653142518e19024a31fc2f094df0e1e4de45c98b591582048409c95c10d5e36ec3fc8a8104721f2c5eb8825034e26641e3895106e63a54901447d958e2b143e4841716b211f43fe87f5043e3404540823906da209463e8c6f07de06642198439004a08aca304b598e1e4de456086af1a5126c63058abd159614745638ac50f922d642a089b10a7a105c55b859d0d76176c27e8abb1322265c4c789990bca33bc6be8d6512a23064238855102ca005c05181011a021c3c9bc942e9a031ff43fa83eb10492d6628e8095298a2e4c25194de94e3182c3e4856d0b2654a48708a47094602545c994de8eeb2afc5658ac52bee0e8c40383c7260a2a0455f8acb157a2b14a0482d5158e29c475386410eea2b045ac8b75132233bc4cd883f0d5e1d341d189bf13c6504445088a525aa4c5c057882a8eeb419c7a8819906da34043ba92a8a8231d1c1d186af16ea26444c7899b19de2e6441f8db3262e01cc51381d2a60b2afc5658abd158a502416a89bf141a278c8a381f1158e2ad4a648a71235e19043a2874d260a1c3c9bc8b93158204843578b751b7226444cb898f133633bc73f8b99107e192c5d28db32476105c03995c1157246a420f80af1e455026183940783e22ad25b2cd6516c94ff60ed87c327460bda9fdc5830d6210743898291116a260c6d444f989f211c29fccab7157a2b1456086b1083a192c3878b52a7ef148c6d793d503ae448a9facbef07164ab2865c5fb017e432a9f9c71327d3069c5cb53238bd64c8a48ac6cb07da245295ac3311e3b169c6f24eab81060aea503ca07062e06943578a27145e193c38988931e3a219c47f92b4905719340cf882a9aeb1acc1498d7523da3aac5f188931d712e6e55486af155d2d665ac94c915022b1c5608a9b17362dd29f3c15f272d4f5e28a84dd0bf239aa9eac5a31ff54f262cd8606a1632cc427e8b4c9ceb0c0c85841cbabf2072a24ec03709392f4e34d8bd29b8f1a6c6e34c2d9cea30b223fd35f08fd411e17d904688cb1ae42324d078b1e341a0ffc7c903fd1f9628f87e499b3147466c4c198b1e30622f1c56f0bc530862c38c20a787) (ReplayFast.packedGroup 6 0x29455c804116c6107427e85830a5e24a462a8d7d129640746df8a47272a2aea0f5c2c5156a2d8c0f586d3156e029455c8a23158e1b1c560804107fe2afc9fd86d514ca26fc50689e31fc610bc1d1830311d226148a9874f1ae910be5b181eb07fe1b4c0528ab9156e1b1c560841d157e160c0208c7087ff288c5638b6303d61b5453282c5156a0a4c18180a515721b4c55b86c71582107434c82d529922b2c40587f906da0f5c474895b0c960d8638789d8858b07ac4c58b630da62adc0528ab9058a162c2b88a4720222aea162c0a515722d8c0f586d3156e1b1c560841d008214bc61a8b6303d61b1c5118ac70da6029455c892918aa252c6be8ab71582107436a8a650d32010427e8e0b203a291c2f28acb29022aea0f5cb630f760b140f5842f192107ae0528ab907fe291c1b08abb0aea524c0208b630cd628344f18a8101120bfc8c38923125a2e646b2886511920b7c8b2906301ba2e8462f81951cc207ac918442f93160b121b0c2c507fe0b545118b6306c2169481584571032487c011834521750d861b08ac1058a0ffc52380a515722d8c3dd8ab708f22a046288a65068a10ba23ccb630f7612b45654361858a0b545b187bb1596326c81142c595962ad41ff8a47058a340455d42c588f20ffc16a8a2316c61eec72083610b4a115c90f802304160b14606436187fe2d8c3dd8e41157e11e455a8a23158e291c0208ab71276255441f894d124e0b540528ab9299243f45628a6506c20cfc5609587150111e61ff8a47156a0c1416a8a23158e01045b187bb0fda1fa44058abf299205cc80485a5156e009449d894d12aa233c41f90fd07b629941428e5904510ffe5118ac7014a2ae40208b630f760ffc540878317e60d0432b8abb0fda2adc2b685bb157e13f423c85bd1b7e2b144a68c11124e2efc56045bd9446208a23ccb630f7610be9338aca87ff2d8c3dd8acb246a0ffc5b1842f22ba148455e442f95962d8c3dd8849157e288c56380a51572010455b8ac50b0619042178ac1083a2af493c8621053610f462b90d087ff2d8c3dd8acb10922afc5118ac7014a2ae40208abb209a0ffc2de8ab70b8613f4560841d0a5e315423c43ff96c61eec565884907fe2afc7478abc87ff2d8c3dd87ed06921f9c15a8a230b860ffa424c5bb1115170e8cd8aca88f3252c6df40a5944602921c0c5ad248502965b184790d8e1eec0528abf0f322b2a052cac710920e040118a6516c611e436391b7156a291c05280410f76182c4628ab725ae24ec315894e87032d8c23c863b0d8e46dc55a8849148e1eec565880906961e6455d8abf1cd22a6c9af81db22920ccc012838088f32b2c5b185c30daa46dc55a8849148e1eec1558abb0f322afc7348a9b26be0ccc01285c310122d8c8db8ab5014a11e44058b7d153a2a6a2e1c849014a2af42e189551596202404f8ac7174a45d22e1c0a528c229942e18aca974b46dc55a8849148e01042d685b1174a2afa2e1c8b31092291c8db8ab516c61eec4048ac70b862adc36985b111163362462c6c70b6210dc24a849908aa347a441c5ad192d21260528b630f764d3c2da88c5066a3f2c9ca932f133a0b0c63183ff95022adc4418ac7157629940208b63156a0c3c1498acb10162afc27e85770bca2b1430a8641129a253c4568e7f07fe21246d481bb0e8a1c3c894905e918b2d8c3dd88c513163ef2462cacb156a2d8c5628f0715362d8c9a78a6510122b1c14980a5150251844629046814b2d8c81a80a5269e218e32b8150814b2b2cb5580a506762ad419f92f105f240d454d8f5d148e2afc0b98a6500822d8c3b782931cd22aec91c8ab711064b5c00c893b129a255443f88ad107e037c4318dda814b291c81a8b63117226745638ab71a924b5c81d847914ca02949728acaa0772d8c45c8d49206a2a6c81d8a6516fa262c55a503b96c626746a492d7148e40d45b1899d156e22e456380a51317203456540a595360c2435f8abf09fa2d8c33589bf13c62ad4a648e6921fa262c05288e89a932d8c3dd85ad1a921faa81acb630a3e402e15687bb14d9010611c80409ebb288c56340419eba2ae45b18acb157a147404f900b0e5201047a784ab2a5243249e4500b957a2d4c04f4b7d957e2d8c36a934f26d62df27d5c5b11f85336655f8a470ede16c45b1899d03ce008c91c8abb1cd22a6c1948fab1c32336455e4fab96c616c43698788918b0db44628abc9317118c3b78abf16c617a43a68fab1fc6220c4248ac11302262c6258951235e2a6c805856d25ae0cd4161500b8e9a17a462591af15362d8c72a84f3157605cc9ca8a469fc729943a685e908c62d8c3588849266226045238c4b235e2a6c9ca8abb0aee39527d5cabf0bd213f4231876f16c61b549a7936b148e4b5c55d81731caa41827aecb63137e28344f18527186a175c2ec8acb157a202404f93b9158e2ad47478ab70b0613f47838ac127f2255c4af8cef12b625444c186b11eb22aec79b87ef09e61d340b9884920ea291a79bc5eb20751fbe35884fd1aee1fbc3c3874f1e6d3d663588d6509fa160c2f28e550a9e0f3c30c8deb0e9e05ac79bcbe311253c1e3638c109d1f2d8c04f864111f6182c36987bb0a4a11447a784ab1e6e42cc89948fb8da6148447d4e79a74611ca315c31b003218ec653862b1fc6170a501c53314060372728c4570a42)) (q (ReplayFast.packedGroup 6 0x1a6436386c50d9228e450a840d0f861f045048a1d061615f439d440d881a1b243628a350d8e28e434c864100d6019c32d8a05062e40cc3e889971cfe329c0fd81bb255e446a819ca151472079c03580670ada15f42c78ff7143a28942b085fb272e1f349dd899703764e4a32dc6c714721b2450a86c50d32190432d873b1fee5594506465b8d8e28e4190865b13f91cee51a8a390c8201ac033806d0fa2265c73f8ca71afa40f42388199082e1cec333465b881a1b1c51c82f9063a0c2c5088a09055a196c77184a70d0319049cb8696894f190433f81dd00b611ae2538702881b1b2450a86c70d8a1a643208681141a11ac502840d2ac911ae21e8a390c820c5c2354ff78b1215f49a98a1888d728d451c806b00ce01b47fb89971cfe329c6be8787207a11ac3879032a06b19048295023a496185a80ec3b32a89406619b8cb49c4318f49bc8e211a450a7e14f8046a02316ac804c7af19c13fae67080469fc704545e34fd790161fa21dfc843077d369e3dd8da71046471277dc4431aca3bea7e8c59f1ca13f2e28f937a9f871b749814f8f8dba0a94195822a9c9b39344744f758bca28727aecc371e7d3c364cb8d7d22993c1e514891514593bae360846c9dbb148c8214e8f887a482a744c5851c46264462a90651ce25a0c8d44e418a4a4f4a5e2c117178938ee3e28c048d0b1f043424e378f9630f43c34e218d9200ba705c099193d37762248feb0841372e29682b89b6f069435e83170d86215442888dd108e41e41b94da989461c9caa64da18a4a12ac9704d99822e17dc63f4d4984ae04e40234d3f8b6e388268fc8192515346668c8acb1b96346636f8d170a56027a646c6df1919345e37e804092571efc49543bd855a0ef2685c8b121ba333a5f6c51f0a7a14ec04a8b93268d0dee20b9096826b1904a40851b0b521ef4421845d26c22fb48fc815f0fc204d41bd810b250a02545c94d0182e60c6c06f4c578d422592150c329055a0a82612c745013e44a43464b87935a0322538d4b306c52766030805d0c11262e4058a71131635e46c7499f9016262c3fc89d90992464a055c023133d029e05580a7170d09d662b8cb104ea309266cc7bd1c8133562b68ecf14a236dc5694ccf8636006435f81730b2213f46728c1701c2407403d8d9899970cd44784c578f76458c62b81db066632c43da82ef04a2497a661c63b22f9326e1a388f087bf33bc62a83df0c9d32662d691c8965f0d042da8b2f2369325e1588da098e31b1c8114c5f8d8e3f5a414c7bd0c823c4497c84ab08ba20a428144799f6611e25e3cbc71136173c2e984e500b52f1e08b8bc69857359498f4be78f6e14ea5d7c6d71961293e0608bf31ffa01c42fc805a84cb243c1b3423d8efa1e1c11e82651059267e21b86df0b62126424a84dd1a3d1fb63528f0c8fc7110c56647678862199a361c713172d00fe0228735007d0d663e087dd0b4e02fc1ac94ae8d13376c6ee88a881ff4ba420180ff10161ef4a658b2481ff146c07685a10f7a03fc74485670bf6031428d80ff1d1217ec62f80ed0b421ef49748c41203218e49ed93d681ff100c2d08a4e81db16840768ccf0082035407685a10f7a321c66540ed81da4efc02040ed8ece1a2407686d515c2148c02080ff15660e8c54c86990b421ef43618e890aca10f420580a3017e25644688bcf1692191422c805b04661c343a28edc81ff16843de8bf327aa17e407f476790324042076c68901da1bc429185a108ba52bc361c5f316491a2607685a10f7a326472089b91c761d0ca9340ed8a4616843de89a30d8639043f68e3b0ece18ec344845f18e22c942d087bd0be630ac07687e28ecf1ef47208c9903191b0e3de85a11346009c29186c3101620643f0876701821b1c0c647679a2e1592361c6c70f7a16844d18523202257cc36185650ace1d9c2fc8403133e18e40c38be70cce2ebc12b87fb03192f9e64f818c933f14542638045175d1b0e3de85a10fd603b436185e10c651b0e80887bd0b42268c36395f301461fac0208d3f05f22accad989a9119e0b7c16e83a30d8654e2150cbe7133e4e041504c7199561452631ca5101122be262fc5a121fd315e36a8d1298a3190428f94b09873008428885b9261a123261ac5f91f1d2fce3e285fb1a152efe193919c974b113c2148f748f07169c0108f491c02148c0bf8ffb1f3e016a1a9c7c10f050b5e0a582d706a617c2174c7c305d2190c34b4ba18da2076c348476d87763352240c7a309021db25b1c33116c52df63e0852327e2158405f8643058d2d8e060845d171d288e04f8b468237055c08d498b8f5e5802462c7ad1fa11e0e2cb845f0ac11dd66c582ee89771b5c01744b3897612cc4159017234118865408041159253e454d45c38b462dea2dec75118710b160c5881b198507ae0208ac9060e2ad416a804115920c0418695771502007452340a5a3de14bc83291aa80832b2c5b181eb15360b140ce8a47014a2ae402084ad157e2af404f93b90c822ad42928ddf11f60ab455d9553150112b6405928a833b0cd40ce442f8da61eec71b8fc2858b08e45b181eb153610bc9ca8775058a11e6813932c858b2adc3ba8ac1157e0b14532442f956e288c56380a5157201045b18abb04722afc2f28e0b129a249c775841d158a2b047838aca87ff0cbc68c42c594462b1c35981eb1536) (q (ReplayFast.packedGroup 6 0x286450a84bf177d009e32d8a1d115a28e4024804b00560134014802d004e285c355806900da36b451285e51c3618626d6c049009600ac0268029005a06ac4568a3903f60c745088da983e228f2640c06b00da49da32dc8ad147207ec19089fd063a28441858a0905f2373450641fb8cb607ec51e4bfd85624d0232dc049009600ac0268029005a009c50b88ad14721aac0f38a350e8e446c4c28cdf276107ee5fe8a0503f6451c51241fb8092012c015804d005200b40138a17115a28e43558c81115a28e45fe8a050092012c015804d005200b40138a170d56196c024804b00560134014802d004e285c0358067115a28e435581fb038e2824156903d033201a416582d1064e01ec4fe859319d21f4a6b0c2ad071a508a5fec049009600ac0268029005a009c50b88ad14721aac0f382b517fa265c4cd8ca7107e3cd43958c3b102228446e1904898774d145064bfd915a28e4024804b00560134014802d004e454450b48ad804e22b45dbc0c9144122b651e8a21013e14744568a29141a3d4431e8da9269122b6024804b00560134014802d004e285c51e8809146a1d1c353911b130a22b44ad81e70c8e0f545028f351c4e0c3c506870f1dc22842597cd6100812576044858b12b9009e026804b009200b4014802b004e06aa594c8171c0528fe74883da91d70c5c1858a05055a28223f0d0cb259e42823d1c3a32bc11e068248a108e7718ec08e465b86da0e345088e4d2091009e0138a3c897f11d41c440e98b0a163c2c985791432285407489fc881b02b406f413586c608ccafe81170ef2016c2648968804f04d45148641004e1c842068d43094f409439086612c921304810440d83ce009c09a852b14510a9e29586410e42198481286fd2c9504d632082a714721eec9dc8a11026a0c3c1818781140904d61538a39026a0f5637e8a0c826b0a9c51c93b9142204d451a86b30c8e079c035806d1e6a329c45688eb130a41248f28786854f0a9c50883d506420c2c18b89fd1412281471e838d21190f5609a8a350d66191c0f3806b00da1f344cb899b1cfe329c41f878722363cd4387873a854f04d451a86b3004e1904035806700da0c745ba89971cfe329c3c3911b03f61c3c3a281bb0e06102c3484135804e079c4048a390d6e04d44088a11063a009c035806700d21f344cb899b194e20fc0fd83db03760e8c8ab87c3141104d632087570e361c1438187a30f423b4413784bf054e31bc4654027804e04d451c4027947a009c17c865b081a19040f3831d06420c2c18b8a1113fa2824502838d1e3e0ab41658b931dc657bc25386810cfa496209aca3d004e196c2068641026a28141ea878194120ab43dc852514410f560f38309060627f45088f1f172628fa09aca3d004e0c3c9dc8a1081d359ec50e40278cb6079c5db8a390da6285401380e9026a28f42b68b2906c228942c1859114322cbc4fe4361901643aa09ac0e903ce2edc51c86d3004e28543668a35081a1a6479a88ad130a28f409a806b00da0d843c3413583ce28942c185910aee28644fe8a1d272a04d450640e9976e28e43668a35081a1a640f3806b00d203a479a88b1194e22b44a888eb130a28f486a8a11141a35841ea40e9976e28e43668a350d3201ac03380e9037607ec4588ca7115a25444758985147a01ac03490d521d6284440583d587b6446c40294e481d32edc51c86d3142a1b3451a86990c82019c03680e9116222b460b898508de10f482f8745223503a65db8a390cb600ac016804900960134014840d02321a640f3903d209a1a6436981990d9a28d407482cf0fc243ac51e40e9942a0664074864100d6019c034806d00f60f548a6846f083a192421e8a1920be05443a289fd0f0230ec07043d580f6019c034890b1226315443280e113fa025c90b8a1881d301ac033806900da0ab46d6916b06522ff41b6839d02ba0b3c0518681087a11bc4898865107e037c1ea89fd142203a47788fd4976f3c444cb8ca7176d3c46015802d0092012c0268029081a456408c4bb7805600b4024804b009a00a420681190cb61a640f3806b00ce3cd40fd903d037606647888bb70fa2265c6be9041146a4134168903386da40ca826c2af1419410634c864100ce01b43ab86cf0d2e426c50a5033a08228441c68a3c976f1f2481982d1059e0db45db8ff7142a1b3c51a904114220ce44fe82150b024d4a820cb7519ba412281dc5230a3e28742b98a18a06715b43db8567143a15f42b98a15143214fe214853e8acf19042b34f1180d6019c34c81fb037640f420681e71e6a196c015802d0092012c02680290232190478887b7206615b44b18a1d0acf117434b856127ce159a819c07b0d32019c03490329e2301ec34c903d00ce10340f38f35005600b4024804b009a00a408c865b00d23c44819c7d1132226646778c5519ca03844fe80971432158c34c806b00da34ac50a86cf1c6e28d2788c64112c628747888a2092c716042b989628cb7103434c81e700d601b43d787bb0f861f0451c8a09143a0c2c32d8a150d9e28d43e68997133639fc653883f22361e1c79a870f147a1cee39d87fc92c7286404b89fc8e7701a41b6838d12c6284232dc30b005600b4024804b009a00a408c81e700ce01b42be87d1132e26646538d7d19ca3cd42388417083a28642a0806900f6025c94689fc881b) (ReplayFast.packedGroup 6 0x28d46ce878086a727f407482ad004e2804192803b00ce01340258049005a01a4014802b06a623b42d58d8b023236a49c78a172cee1a744c8899919de3394070807b059e0664327851f1c5136a6015802d0092012c0268029004e28046c5811901d200ec033806901462e8406f8a1719ca2664b3b4d8b864a1b8c5f54ba1855a009c500832503b64e4436b89718c86362a476c9fd004e28044769391271e057406348ed942a03a401d80271402019c026804b009200b403480290056285c3548f3f122635f4432899701c259dc03d944914510d4e074803b00ce01340258049005a01a4014806d00561f142cb851b17e623ac2fc8c351cd615941a98a15087a028c50b86a908de403406f48eb81d200ec0138a0100ce01a402d938903ae0e749cc8c671422028caf088ed01bd03a60138a010076019c034856d01d227f42c9858d0b2a16045128a19142a28749a98bf30f8a30d402d938903ae0e749cc8c671422028caf088e910fe036403d8f8881d303a450e85790ae6289450c83b78a3e544a074c02714024fdc0748a248077009c50082f911d6289401d8a11063e0c1c4fe8a09076e15b42bc858f0b0a287450a8a190a27147c6f243b7876e28d401d8a11060e28244758a25009a012c024802d00d200a4036802b0a2628742f28619129a337c5d08a170f961a644b84ba1804e2804026804b009200b4014802b25ba06aa4b8c8eb144a00ec508806900da144c50e85e50c32253466f8313140a0c1c50482f9004e28046d28a31245a28a2289c03b14220c4c502830714120c7c4fe88eb05f2009c500804d009601240168029005636bc0ed8523142e144c3548f1d1429144e4758a2500d201b451887cb1332254430c897114410ede01d8a11062628141838a09063e27f40138a01009a012c024802d005200ac1db8513143a36bc0ed8b6f142d144e01d8a11062628141838a0911d6289417c8027140201a403685e50c32253c72686bb0d5e28545148a310c7a36b21dbc8eb144a00ec508806900da26644a88619132e0c1c504831f13fa009c5008e4d0bca1a643518a1d16c628b201dc02714020edc51a8a3d0a263a3c5048301061a28144fe838d17421d1c5188a2d00761ff25ffc1b11ac1144e4758a25004e28042b685930af203a42c7858513fa28745028a151432146c1808021141238040608ffb16f605fc038848189d2016a1dbc8eb144a0edc502831913fa0c045048a3d10222f9c3c1802714020a9417c804d009601240168069005201b40158619129a337c3e586990a2628540108f49175e285c6d28a291fc21cac24045138d3220440138a01054a2894231927d0d5228a4516872b25b218ec655851297cf01340258049005a00a4036802b0bc217945f38a1d144228643e280c10a42424c5ff856b0b4e046421e8a151fea30dc93e4783804e28042c787830dd228523c1c027140215e42c78a1d0f0628525f3c5e10bca436a1dbc02714020be44758be713fa0c345048a3d054a513c1c6881116fe10041db935497cf23ac5128be71419330e0138a010d321ad43548a29145a1cbc6614be7804e280400e8a1501d201340258049005a00a40158ea12a6a046450c86b517ce49f2475c8eb14120c1c5088d819b5228c25d0c0271402007450a86bb00d601b46c048eb91d60be4035806d1c0627f418c831f140a28445d08d9d146a386c6c0cd810f0936760138a011b3a28f26b6c75d07312e860138a010e8a35b451a82a51e4e28540128ba10d321aa465b8a2c9743009c5008d6d146a1d147938a15055a019c026804b009200b4014806d00561f2c4cb8d7d229a11bc20b843d1742285c79f8443146245bc08c841d14324d4cb0d4d9d90360a941c68d9d031233b49384d6d9c3635b471e4e0391d60be424c8a05062628447018e91946a3a3e70d87cb132e393673f8d7d223638f63a280271402019c0368747146228b40ed87c30c821a5c689843d0dae11bc50a4e1b804e280435d86af0d4628545148a2d122b4e8c48a4e0385f223ac24c8a05062628440138a01058a32061d78a0c8933009c50093f70f9212643d9851f190216e470186d7005e2882701c021080e4b0a6d6c6e320b9320650e8027140236b4514896320b912660138a0127ee2874a8984991b5a28a45f58963804e280434c86cb1eba1f2a24cc0271402544c4b1807b143201340258049005a00a40158e030f964a244cb84171cfe126437486d7146a30e66408a168933009c50085b9004201ac0368c39093228d42858e370e1e408451e4e03804e280434c8c39146a1a8c3578a2d1d4a28a24b1ca19004e28049fb8a1d009a012c024802d005200aca2481191b5a258ca454dad9432285435a913b17cf10747864963835a16e40109477020e011c051850b084e126424886991d1d23ae0138a0111d6284418f8307062627f45048a0527ee28742b989631f962862475c56d004e28044568a1d11d628547fb85950b1227f450c8a4f14120c042a48a0491d7009c50088eb14120c041868a05003a27f2475c8ad143a1f142b680271402148c2278bf316f615844fe85f90632016c9cc9389140922b62c085730afa27f450c8a152076009c50092df0cb710a49d344bf88522f9a0fdcc6f1479009e4568a3903f623ac18b830b063a0c845028a09142227f432d8a1d004e15b42b9857d12c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d606c8a25142a163c51e87b106fa0d945fd8811146a0b3c5168a31026a2882167c03b00d601b435487d3132e1d1c74040d9942a03641678899807620e641c95e081b301c4504803b009a012c024802d005200ac2be8a1d0f82285c35480d9142221c69ff849999ba5782040c071141200ec0138a0100d601340258049005a00a4036802b01020e8c5088871093228542c7857d0b2a289450e89fd0f820b1450b8a351c7e1e063a3878090e301c450480810746284401d8027140201ac026804b009200b4014806d005628642c285730b1a289450e89fd0f820b1450b886d946a1e0e3a386a30f0330fc5bc449980e2282404083a3142215b401d804d00960124016802900564a1c08c8a3d00fe33d45128a350af22dd43578a1d132e1f0473f8c38810302044cc8090881b01c4504803b00ce01a420643798e4e28f2040c9510f621ebc0388a090f9201340258049005a01a4014806d00560e8c5088499144a18642f085e5100a287451087c1005e173c08a85cd142e02041bc8d0881031ebc2e685cf022a1eb40138a010f0228a40408d2f035e55223c0c03b00d601b4b3b869d132e39fc3c28513946a12fe67a8a3c893301c450483a3059f284406cca3d00ff204c5fd4071807601ac026804b009200b40348029005601c450882cf00fe1f3c4cb89991336339441f83db073a28f450682b1093212fc3e19343142e036451a44bf804e2804033806905de0bdc19882e4893312fc24c8a34897f283451e9343059d1266024804b00560134014802d004e28040ed8a17007601fc3e7899701b31a8c726407f81b228742b98a190a3e036450e8573143215b40388a11007601ac034807f133620fc82483db06da0e7451e8a0d0ffa0ac41b183650843093c940407f804e280406c8a1d0b0227f42be8a1500420cc42b98a19059e01fc01d87cd0d32108451681db279632c4979822688431a640138a0101b228742c089fd0afa28540108573143215b41678071142201fc502869d264a28a46a88a3481b315b41678071142201fc01d80271402019c03487c5084227f42c685951432285428d8c3517e6016c0eb8a0d05620ee417b80a3093223a443f80d900f6310224cd04906da34c429e4421859e01d451042cf80e2009c5008a25059e15b42c9858f0b0a15e44fe8a15143228741988512859f01c4508807f140a00ec0138a0100d6019c03487cf017626644cd85e519ca20fc50e904907b61f141b6839d141a0ac41b28fed215227f407080891432146c930854081d3179405dc03b213d01c605d8a25059e01c407442e581463e7205dca3d2c7a02ec1588a0c80e31edc2b6849900e228942bc858f143a3aec50a40718f6e12642b68027140201c417292df142a15f42c48a1d149e2862038c7b7093215b40138a01084201c450e44998ada27f42c6859514324c4c50a4071865603046a78071224510862b685730afa286425f8a14817700ac0168049009601340148119004e280419580bb144a0b3c6408421115a2872210c02714021f147f682f105de27f406181d722461634a2d8a18859f28f467a8e90817700ec07487cf01d200ec033806900da266467289510176028c06f89fd0182364450e40bb81d228f40138a01065601340258049005a00a40158f6b142e1a744cc89971c9a02ec51a40e9804e28042bc858f0b0a287450a8a191bc203047f68e3b1ffa13a49cc40bb92a201a40368811017627f45f387830c3102ee4a88ce500fe281401d806700d201b42c980e10c3202242f08a192a7e288203fc027140201340258049005a00a401580e900fe02ec508801d142a0b3c08c8d9f143254d450642cf80ce03a40138a01064a01fc05d8a11003a285404889971afa01b41678471082e0ab4750916f15890b3e0138a0100fe02ec508801d142a0ab435486b51e0d02ee0138a01064a03a403f8499144a00ec05d806b00d201b44cc899b12a220fc30c83db073a42047ba40bb81d2024601d87ce80ff009c500807f1452362c01d89fd00d2019c0748027140201fc514944900f603846728999009a012c024802d005200ac50a88ed1f6633dc50b407f93fa03a415a82d50076019c0248069005201fc50a88ed0d6a367c2a287d11332339407080df012201dc43680ba80ff27f407482ad004e2804192804d0096012401680290056118c03f8ba1059e285a1a9c64103550b3e15a803b00ce00b403480292cee1a744c8899919de3394070809100f621c4167889903321084327407f86a628944fe80e90076009c5008067009a012c024802d00d200a40158781132e26645e78ce512a2038406f807f01464e3c50b869d113e28742f28fc0913f0124025802b009a00a401680271402028c9c78a1705aa15143e280bb18ce21e40dd889f2bd91e061a98a25007640c21a9c9fd01d201340258049005a00a40158353143236743e28da90232367c50a859f0f02030c47585f908a63cb26cfc03b00ce01b420e86b51b3e1f426d4c353004e280419281b11b6136761a98a1913fa03a40138a010076019c0348a1d1b5228a4a24807b1b3a03826d4ca1d06a628644fe80e90076019c03487810146037c6cecce5133248023c0c9fd01d20ab40138a01064a00ec033804d009601240168069005200ac9c78a172cee266467280e100f60b3401d80e92cee266c41f836d2066) (ReplayFast.packedGroup 6 0x134014802d03f61e0c50b41fb826a28d404081bb00e2282401d8027140207640fd8a150d761f344c78b9905be028c1a9856d1fee163c2be8a25143a448c8514353826a28d40fd8a150d7600ec0138a010c760d4c3e689971afa1b2c24d914c83f7009c500863b06a6486c502803b00ce01a48418a1903f627f42c68d25011233a20fdc0711412009c500863b06a6486c5028081037600ec1ac8a1d01d221b4512898f17320b7c05192df03f628421acc52308ae0d621a9c7a514610b3e04c943483f702040dd80711412144c1d195ab11d104d609a8a11010206ec0388a090076144c47488cf1b6504d609a8811147904d6b318a3c810310345128d81097e28742068a2506a6285401d8a1103f627f42ca808126a6165c09a8d251d16281435d83c5198628d209ac99b107e144a040c353142a28440fd89fd0b2a04d404080710076009c500806700d201b450c8d711b3e265c4cc8a291afa33948ec80e1087a022423493c7140907ee09a84bf081a28941a98a15010201c4504803b004e2804033806d03f628642c48d9f0f9e28a44cb899b23b235f441f843d2bc211bc44f86bb146907ee50e807114124d4c1d185a300e2282401d806b00d20f6c47488cf1ca621c42b2413586a62854026804b009200b4014802b142e1aa43c0813506a62854167859513fa15b4024804b00560134014802d142e10340fd8a248a13142402d41fb804e28041a1818b0f0628d415292bf229607ea3c0c353142a0b3c2ca89fd0092012c015804d005200b450b86a9081a28940388a09007601ac036889f0f0228d244fc39d004e280416283a314210b3e024804b00560134014802d142e0b3c51a840d144a227c11c48999146201a438c5f314410b3e1a982cf14291e8e3d9920e897f0d4c50a857d0a8a020401d80271402019c026804b009200b4014806d005612fc08c86b50f9e265c6be8f3f08de10f43d186d1146a1f1c3a286970c8228c23d1c6430d2512fe1a98a150afa1514040803b00ce01340258049005a00a4036802b0f9e258c4cb8d7d0ed211bc35486bb145a12fc51a4769804e280421e844323b228b2347c5af20d51036074840c893310c42a0440d943a0d4c50a858f0076019c03687cf132e35f4206843d08de1aa422e8a2c881b0d4c50a858f0176178401d87cf132e35f44cc8ce5081a28a404087c9004e2804026804b009200b4014802b23b2285c354914d082e288451e802f059e28d43959644881b28741a98a15010200ec033806900da1ad46cf846f143210f473593530b3a0b942b54353804e28042068a2d06a628940748a1d0c863032074c57901d10d4e3d183530d1e017c02e84990ed121b601d87cf240215b450c851f20d912663d18a3506a61d143e38a29004e28042068a2d0c82303450e84990f4b4de4510449980e2282401d90830f4a28645089201074612623e3c03b0d5e2dd461e911a8f4b24dc51e468f86a6009c500840d145a1b5c0408a310c821d8c8004353804e28042068a2d0dae0204026804b009200b4014802b06a61a3a3d1c02b009a00b402580290092009c500840d145a1b5c04084bfa2ae06aa206c40d142212fc5128071141200ec3e4804d00960124016802900560e8caf088e919be40c450c8a211462388443844bf897e28440388a09147a203c1d188390d3a30ec514451380e2282401d87a2897f28d43518a1100e228241d18838881b00ec035806d097e21b206cc2a501b10de63718c4881030204506413590722842048c40d13f902060138a01009a012c024802d005200ac040839d026a226450883b10766016c0488a1506f228d43c18a2d0dae1154348876103550de60408135073a22644564091873a226450883b10766016c03887c906f21f1c04889851442144c035806d0d761e1c387896914610de644c8a110f5a00ec0138a01009a012c024802d005200ac3e08a170d521e0c3e98a3513320a944a88a3127a21c941bc85f90a1250dc3d28f2486f31ebc1bc4135809a012c024802d005200ac09a8a190b0a15cc5128a1d0f82285c3c188ec826b02041ce81350f8228742be8579142a289447588ed913e28d209ac081073a01340258049005a00a40158a17026a28442b688ed142a1aa441c48ed809a012c024802d005200ac943887182321a7441cc071141200ec43841358092012c015804d005200b450b856d010201c43e483b10766016c3e38783146a04d4512881b0bf214243174135804e2804152858f0b2628544fe80d98686360a040c03b00d601340258049005a01a4014802b010204d450b88390f0628d406c88e907b622b625f8a1081b303642b68783146a00ec66f87cd0d3a28a49438a190b0a22b23c1c03b00d601b43c14839807620e404887b10f5e25345188a3d00fe3c241bcd4e50bc24d9c5104135810203643d887ad007601ac03487c1143a04d451a88eb012223a41ed8a11144228c4b0984a306f2535c4b4805b178a0df451e409199be0242475c03b00d601340258049005a01a4014806d005615b42bc8573144a2864943901102322dd43578997133639fc41f878707b61c3c5089427147904d63e08a1d0102036499c81350af222b6512889fa68628f209ac02714021b5c01d806b00d21f3c4cc899b19ca20fc20683db13fa03bc50840d98076285406c8a250b1e04d441cc8391421)) (q (ReplayFast.packedGroup 6 0x9d44f2849b05f20c6418089db13c237344f144a18026005425044bf889e38aa250c6a324a9126e13a89e5093610364fb881113f509d611789f9062609d44f7840d093708bc4fc8473802600543518747212a2de2206c9f7101e27ea13ac015002608bc4fc83131dd227c41e3860b104209d492d88cd19f627d450389ec87fb277435583d58f9a0f064cb82e5979e57e213ac22f002a004c4fc83131dd227c408889eb13ea18f42918eb313c508be08889eb0026003c00a822f13e209d417289f70d3634544fd896b12da20344058c17116623544f289ef27c6301c4ee89e105560ccc4f48bb31c96279a13ac27513bd08be11789fa86c3004c00780150e8e1a9c1b0422f84ea277c11789dd0026003c00a8809101a27dc4f287470d4e0c3c1b0c67717be376a13ac9fb0dfa278a117c11113d60d2c4fd411193da004400a822f13f20d844f785790bca155443089990f9608bc4fc836113de15e400a80110bca155443089991b4a27c449a8bcf13ea4de431e827513ee220408886a90d56279c4ee917d13be1f3c83e8c4f05f20c044ed89e513c2008415293991f1e3d2402d817f017a335c7cc86131a910d8611789f906c20f044fd436187aa08bc4fc854506c245044f385ab13d10f5611789f907aa0d844f343d5845e27e44fd83c10a8a004c00a83d513ee1d1c33b914112ca2f3c4f48cef132e440cb05821913e2105c4f29337264a1c3c4ef83e99a86278a1eac22f13f227ec1e08013002a203c288932b0c5e19d44f485e112d615cc430854e87831a8c34e89f71b3627c21b0c013002a1aa47a1422f8cd608bc4fd8359819216b44058b86845f08bc49a8bcf04ea0d4e4fb82e5901227ea13ac013002a1d1c33c422f93de04d62f28011002a155a088c0130022005434c811113f208bc4f8867512ca25ac6778861026a27dc37289e703c627a44f68e1f2c2a27bc2bb81fb8bca155209ac22f026a277c08889f903f627bc4fd8361013d07ee00a80130d3208bc33a896b182e04d44ef811113f219ac0fd91990af6276c0f789ec845f04444fc86990026005436c86df13ee08bc4f781fb12122fd433a422f822227e436f89e70db227dc34c8013002a1d1c33b896b10c2078c4f4865913d904d608889f90d3219ac00980150cea25944b5896d19de305c43088b3026a27dc0ec86eb13ce078c4f481fb13de16b44fd880b170e27b20fdc9e70aee3f120f1c5450ae2154a0ecc13513e21a643358013001e277437893e3223e0c544c689e513b6278449589fa826b27c434c8013001e1b9437389e713ba4f8c88f8315034a26344f28bf1102e41ca088c66b0f9200bc4f640e98fa2375c88a40bb8ada02ec4f585730af227a44f780e18a3e4f2a05dc6c90c76115c10b848f09c2148c1f4409187820a041174081855a076c9c8832512e101c6a358ae50b122bda036d23f151901ae118811100d31284023406790221c6c3fb880906fa2b22026c6e92605012e59088091645012671a84dd0f5100ee1f7931b045500b6a85878e805715ec42c4029856211ca003c027000e003c42d4027947a00ec51c80691442027c01389fd0b6a2fb4463402780d6287401d8a39144201a404f83bf101628942f293b91422202451a8049009600ac0268029005a019c50b8027140215ec73494e51412253c726935f0d4a2852035c067007628e40138a01147a0aac5db406980ce00ec5db8a3880cf28f401d8a3900ce0f545024067807628e4404806b004e280436a87bb1fae499c0388a19217615b45088a25146a01a4036806706220bec4fe8a092d8216a40ed8a15143a179430c894d129e24cc726854f0d621da45144071942228940138a01007628e436a934f26d626744fe8a1d004a39a413a8a0880cf009c500803b147201ac85d856d0daa1eec9338a111fae2894034806d00ce28742f28619129a2554499883f128e153caf080a3087a0e8c5c78a0880cf009c500803b147242ec2b68809146a019c026804b009200b4034802900560d2c5d9902d023228544fe841d0d6202248a6900d01c101ae0138a01007628e436a806b00ce01a417c833f06920d141998a0513fa284450483a307b623a443f88cf0a524b2416e8a1d0376028c66c82ab17f2289450c81e311ed00ee0408a25005600b4024804b009a00a409a811900e21a7451686b5142a00ec033806901d2287429187c108ae024450c85850f9e02ec4cc85e119ca15842b585a705c90246015802d0092012c0268029026a046403886b5142a1a745168081144a03a450e84570d32395c2cc85e116fa378405d4081947a00ac0168049009601340148135023201c43578a3526862832038c02b005a0124025804d005206ac5068071142207ec51a8a3d06fa232a038c02b005a0124025804d005204d408c803b010206ec0488a1727c21d14038888903f628d43e6899b107e412441c8a0d06da0e74678871b147902460fd8a3500761f344cd883f1332339404881d90a2628420ecca0d004e280436882a50e3a1d5c320808103b21c940238353144a03a437f8a1c86a7206c0c487a907fa1422048c757004e280436887c1143a144c0748a11141a2894152881b1e4e143c50a934d0afa3e5404841fb807600ac016804900960134014813502321f344c78b990f8e200401d8071141232cc0404135826a28d4024804b0056) (ReplayFast.packedGroup 6 0xe2c4ee831b00ea27cc0ec902b13ce04444f886b90026003c2cd851b1a0a27dc07f8ddb13de333c458438b86c208bc4ed807513e6076481589e70f76004c0078011238a1b5423c89df200a278452289e90b1623f21b0c07513e60764798822f13b601d44f981d92056279c08889f113ba0d842d0859b13de27a451989df13ea20a44f6436180ea27cc0ec902b13ce04444f886b9045e276c3dd8cff13be0c5488f88ab19de0d844f0832f1926484c4f44361822201d44f981d92056279c4f886b9045e276c18a911f11522e64009826380220b7a117c07513e6076481589e7022227c4009800f00224e542d48e2513c2277c13189dd05fa08ba131c6d52ca508be35c81a519d5076608889f100ea27cc009800f002227ec404880d13ee27944f6809f0c8223ec4f386b103b24e5481689e113ba0c0c34441d993f620244fb811113e201d44f989ed013e190447d89e70d6220344f281d913de003c00889db0b2205cc7e2891310ca340406f89dd060a11e44f041d9901627ea088c07513e61b1c9ce89fa819301d44f9800f002a065c4fb86bf09fa27749e3846880eb01d4117811113d619ac0ec8699200a03244f641d980ea08bc08889eb0026003cafc896512da33bc459826313e20d841c589dd03b2447c9f1831513ca1fc44ed438babf2098c4f8896d11aa25ac60b8075045e04444f583c11ee60e2c4f343c185f20ccc92d438b822227ac03a87bd045e003c00a838a86c357e413189f112d6305c08889eb00ea1ef4117800f002a277c1b0885f067e279c1c5cc930fd627a42b6905486c301d44ef95f904c627c44b28cef12da08bc08889eb13ba0d844f083291a060e2c64985a5033227a45f889e686c308bc08889eb00ea38944ed88d50026004418482de84c725b446a88b3022227ac03a87bd045e004c007801104c6277c90e89dd06c207e40cc9013071738941948c931b610d86117811113d601d471289db0f7a48744ee82f906121fa43f5855913c1098e4b688d512d6339408889eb00ea1ef4117836113d2098c4f0925b05f20bf479789dc84c701d4117811113d632344f3800f00223f2413189db13ba02242c5925286c323544598075045e04444f58013001e401464986d90dc20be44fb89dd24b6376c19789e480eb01d44fc42e5801e00442c981731e7a1f3a13ac4630b1e37cc61b8fc480eb01d44f0827513ee12842398bcf06020c1c185830d132e277c4f289dd13b600744f189e72a6a4ae44f4427580ea278413a89db061a0b944f783fd061a0f044f883d50d52279c4fa811113d6167c38c863d12a6383c4f489df0b1a0d8213ac07513c219ac009801504ea27bc1728301060e0c2c4ef89e513ba007411189e713e237f433a8c4324f90b960888013002a3ba44f882e513ba0e2c2b685850b1e27a44a989e685cb00540098ee913e201d44f080110dba0b7c00a80131dd227c446a899b0f9a1f3c4fa86a90b0a1c6431e89e71a4627a213ac07513c208bc13a869d13e227d47f089fa84eb08bc172899713c61f3417c8301060e0c2c4ef89e513ba0ddc605407584ea279c3548075002600544204275822227ac2918275022227ac2d38eba80eb09d408889eb081a01d44f7858507d101d613a811100ea27aa206c11113d6279c2c789ef00eb01d44f643e9897e27a21e0c01500263ba213ac11113d6004c00a89db04ea2774190838b0b2616542c689ef13ce27a48838ee913e10e2e35583c10fa109d64ed81110026005413a89df06323ba41b089f10b2616542c689ef13ce27a49a993ca86c30c64009800f002200547748d2513e2265c4cc8d7d179e339425080dd13ee27d404486dd0c7a1c644f493df13ce431c354877a84eb19ac13a836107162dbc6d287cf13ee27c418f822313c90e2e3358013002a265c4cc8bcf19ca12844fb838b063e279411184dc8717004c0078011002a3ba406e891713e10d8608889eb0f8a004c00a85930b2a16344f789e713d2362c61a89f127323ba418f89e484eb0c94156811113d61f1417893890186016c291845904ea0e2c4cb83608717004c00a8bcf13ea191433a83250d321a7482e89f086c30c943e58da50d322fac4f842758ada164c2b085f913dd08be1b0840d071608bc4fc89ef04ea265c5e784a084eb0fa41c5827513be08bc4fc811113d6384c4f4967b13b6164c5b743e987160fa411789f913ce163c7e28d7d132e2dba206c81313f50e2e2068360844706c419b82a50dba08ac111838b27ba53f41bc9619004a03d460e438b8dba06c41c5863f17dd0fa61b0827513be08bc4fc86990d461aa4355869d13ee279c4ee89f103620cdc1bc83890e5a3d5a1b0c27513be08bc4fc8013002a27944fd836113c20c1c77489f107d21a6435186a90d5627dc4f389dd0e5606c4b3787fc87d3279411789f906c22784183851286c30d84117827513be27ec2b289f1104a1cac1f443618cf2277408889eb045e09d44ef89fb0aca27c432c89e5101e0d844fb46798aca27c413a89df13f606c4a7e838313c519de31f8e9e8cb327944fc831f063a276c4ee93f7104a18fc6fd4565822227ac4f2827513be08bc4fc8013002a1a747748675063e0c745e789db13ba265c9fb93c51b4a27bc2c289e88a2708bc1ea89f88a1f2784284c3a31bfd13764f8869d0ce9126e18089e084eb08bc4fc811113d6))) (q (q (ReplayFast.packedGroup 6 0x78e03a89f30da200ac4fc8313060e277c4f081db271e3d2499c951a837f27a401589f900ea27cc0df86990d821adc35e89e713e227dc0fd81e304ea263c818920113de1f844f54275805627e40df86bd13ee1b044f389e900ea27cc6b2821504c740d44fa41e3805627e40f189e5037e1a6436089e70d6e27c435e89f703f6079c4f4807513e6276c01182e51bf227bc4c785111aca085422b859f092d078e0df8699005627e436089e70d6e27c435e89f703f6079c4f481e313b616343e7807513e618ec309802b13f216340078011131e26646b28ce5042a03740fb87c108ae428403d89df0d261d7c1de8389059a0c8c0ef41e380ea27cc0f381bf0d3200ac4fc86c113ce1adc4f886bd13ee078c31d889c842b00ac4fc89eb0ae6154a0f1c63b077a078a0fdc07513e618ec01589f906160c8418b831d13c2276c4ef89e5055a078e30983d126e506fe4f4802b13f2450401589f900ea27cc0df830b06420c5c18e89e113b6277c4f2903f13d906fe01589f90f9a27a403a89f30026003c4cb8999194e33940fc8199037e27840f189df223e07dc4ed81fb13ca376c4fb90bf13f507ee03a89f30f8249744f141f7805627e400780110b1a44d20f1c9e3037e27840078013132e329c0fc819913323394015807513e600440f19081042a276c06e807b249227ea0f1c07513e61f04009800f075e0ee41dd89e500b6376c22f89f7259e0ba4291856b0bfa27b20dfc013131e2e641314197805627e435d8274826b00ac4fc807513e61a6436886d713ee09d44f3412d8a462e32088c6d708ae169c5be40c98d6a4152015c12d13de00ac6b28111026a27aa015c07513e603244f386d3022227ac3dd800f002221ec0cb89e500563e1c69f85b711063f744ee89df07fe27a44ed9629011215d406e402b832e279403a89f30192279c36987bb0056277c0df8c90805704444f589ef0bca065c4f2807513e603244f386d30f76005401589e90ade153c49c88d513f6499c61782f924b506fe0cb89e5101a27ea015c11113d627bc2f2807513e603244f386d30f76004c00a8fab098a16c464d880d085e276c01589e0832f21ec06489e7022227ac03a89f30026004400a819713c204b44f781bf13b6195c4ef82fb05be234c43085e50aad0766008801503f506fe007801102e60c142bd80de832f01d44f980c913ce1b4c3dd81970b6e222c4fd4197832e27a41e3887b00ea27cc06489e7022227ac007801113de15bc0df89df0cae0ca44ed8d0113ba369c37e847e837f065c4f4887b0192279c03a89f30022379c0ce89da832f21ec03a89f30192279c369811113d61eec007801126be332c4ee89db025a27bc2bd8d00825b03244f3807513e612b44fd40c9822227ac03a89f30f76004c007819706a603242bb857f13de276c89881bf269e27944ee8293025a22a46ed81f7061e0c0c0cc89df1f6a2782096c11113d603242bf89db032e01d44f987bb0aee27bc89889e500262e644f68b8b13be301c4f0812d13f5032608889eb06a6065c231807513e6004400a80c913b64d3c4ee86bf03b227bc2f290d71f8907664fd80c913b6065c2da880b135a27b2064c197022227ac0078015019a03242f085e513da27bcb0a851d1da6105c0df846d122622cc0ec90a90b9d06fe0cb807513e61eec34c879913f5032608889eb06a6118c00880150aaa24d46538d7d037e277c0ec89ef1f8a1ac406489f083b30d4c0cb807513e61eec009800f193216b44f28be913ba0c6c0ec41bf802a04444f580110aaa24d46538353032e01d44f98013001e21644f081bf13de453c2d689e525320c444ee81d98d7e376a0dfc015022227ac0088555126a35f41a9846300ea27cc00784fd1f8a11a435886bf13ea105c4f889dd18be00a49524197822227ac007801513d215c40cb89db037e27c420e81d913de078c49a8d7d08da1ae435889dd042227da0ecc9e9037e27c408889eb06a600540ec8e4a837f065c4ed82c313ca0d1c0df42c386a601d44f9819713b61b1c3dd82c313de21244fd42c38ede01d44f9819713b604441e38fbb13d627a42b8800f002a182c27e81d908d2105c62f8823045f1c844fa41d9802237dc48441bf80ea27cc36387bb24ce27ea0cbc463022201d44f980cd004a065c17c81bf0d8e0b0c6ad85c1102a20644f2831b062227748e389de837f065c17c8463019a009403a89f313e206fc4ef8311062a0bfc4f289dd13c21b540ed840e837f27a420e819705f204444f5857100ea27cc0078015117207620cbc11113d627a42b8846300ea27cc0078011002a065c4f281bf13e21074501808913be0cec59481d993ee1ac423681d9121106fe06689e9022227ac03a89f30f761b1c11789df067643c42e082c2832f118c0668025022227ac4f4857100ea27cc3dd83c7037e27c4363822f13be065c8e389f713ba18ac49a9114845f003c008808901ba21ec0eccd65222906fe08889eb13d215c403a89f3001e004400a841d140602244ef81bf13ba37c44fb86b108da24246b281e2837f27a420e811113d615c403a89f30026003c00a86b908da244c4598ddb037e27da088c07513e6004c0078011002a04444f881d92056279c11789db06c227941c589dd0d720c6c1e089e90b161074236891310ca22cc6808ddb13de27dc2d0924287830d844f2822f13b6) (ReplayFast.packedGroup 6 0x544f280c9005627e4007801113ba0c8418b830b13b6277c65189e0802300ac4fc801513ca01d44f981350022276c05d801313be0c044f08b6319ea27ac4fb81d90d5e32f2009c0c9002a2794a9a89e2802300ac4fc807513e60c3418c89e10102277a007c9f1005627e400889df001e496c46888d311aa329c430899b00262774071907d13b5038e01589f900ea27cc05d81d90fa227ac35a81be817700ac4fc807513e615e40f1401393e200ac4fc86b7223d003e064802b13f201d44f9800f0b2615e42c789db13d64d4c82189e6801f00ac4fc8013001e02ec4ee86b7034a300a05dc02b13f200544f2807513e633d44fb8b75032e263c4f38d6504ea07644f54011805627e44f8800f002202ec4ed859301c603a403d8cfd01b903a600a89e500260044a27901281c700ac4fc8593136502ee00a89e5019200ac4fc80130022025ca2789e105be33d446a89f713362dd200ac0e3002a2784064802b13f201d44f980e911aa266c5b888d927fe27c436089e7086e02ea071c0e911aa266c01589f9002a278418389dd01c6276c17289ef078e01d44f9943f0f9e1a642b685810e8627aa074c02b13f2005413189e081c7032407189df012e00544f0802b13f2004c00883a31bfe234c43080e913de27b49e290e113d615b40ec41e393d6163c0dfc11113cd03a606481bf01c7038c01589f9002a278418380c900ea27cc92d88d5133603a44fb87cf27fe078c08889e70b1e1ad44f7868f13e1078e00a89e1005627e4183925b11aa266c06489eb189e27bc4f689fb101e4caa074c02b13f200544f0830724b623544cd80c916ea1f3c9ff89f10ada1aec83689e681c7032428e89ec802b032401589f9001e004400a80e313ba0c7407489eb26a6078c4f7859703ee276c0fd89e70d82339c2ca8e8b00f6265c6be8e291dd507ee03a89f31fa227b20fbc0c900ea27cc22e8e2a83c700ac4fc80c901d24d4c4f5807513e6078c2c7859313ce410c4ed41e3805627e407189dd063a078c17289da83c700ac4fc80c901d24d4c4f580e313ba0c7403a89f30026003c00a81e3208618ec4f386c11baa08540fb40e9805627e407189dd063a03a44f78579226e0762074c0e313ba03a40fd4215932e06646538d7d1bb63bac4fb84170d8a19920fdc02b13f20c7401589f90022005490641f7805627e4009800f0d8234dc6ea40e981c603a44ee41e3819200ac4fc8013001e27c48ac86b7132e329c88f81f913be06647da40e9805627e42c089db063a032407489f122b21adc4cb8ca7223e06fe4f695ad13bd03a601589f90afa279c064910313d9038e071807513e618ec06489ed13c61474a5540e3805627e403a89f30f86032407180e913d638ac4ed831f05ca27bca6589ec81d300544f881bf13ce00ac4fc857d0d6a44ec4c78d652225038e4f8807513e6038c9c789df01d2276c1988f6b0562278a074c02b13f227c40df89e70d6a0c4c3e6899919ca265c6be80c9001e004400a859508da037420b807b241227b2071c02b13f206fc4f386b500ea27cc07189db063e117401589f913ce276c2ca80e913d5038e064802b13f2003c0088015018227ac2be913b132e263c6be8d6508da11bc0ec8555082e13c44f785e10b5e18c40718542837f01d44f9845100ea27cc36b81db0f861a4c32089f4819300ac4fc807513e6003c00889e9037e27740f189db0b1a07ec4f2831f05ca1f3c4f78997131e26646be8d6519ca085406e81f70f8201ec4ef82c313c2076ca24938f272227c406180c913ce115c096937d0d0217e496784ee858700ac4fc81fb13ca27a40f189db0b1a0c7c3e7898f1732098e00980110a1107ee0df89dd00ea27cc13189f10d9607ea131c26313ee27a401589f903c6276c2c681bf13ba01d44f9801300221abc3e59141132e263c6be8b990192279c13a8f8b13c109d6321868684c727a401589f903c6276c2c681bf13ba01d44f986d103f627c413a89ef04c64dbc3e7927d13be0c344f389e103b64ce41cc426380ea27cc0df89dd0da207ec4f889e9132e263c6be8d650192085413189e683f706fc4ee89e900ea27cc161898f173235940fd8fb304290b0e03a89f30c7627a401589f903c6276c2c681bf13ba4dbc3e789df05f20c34161427593d200ac4fc81e313b616340df89dd00ea27cc4f8827526de1f2c3e789df0d6a0c344f389e11ada3c9a13ac1bf13ba27a403a89f3132e263c6be8d65019208544f3812d1e4e17ec96741e383c606fc4ee89e9005627e403a89f3002600444cb898f1afa2e646b282150222279c06489f10d9609d45b1850f13c909d64f489971afa01d44f981bf13ba263c6b282150222279c06489f117323ecc0fd40c9805627e42c4800f002a03220fdc9e103f6496a0f1c1bf13ba27a401589f900ea27cc0f189f72572279c08889eb2282480435789f104ea279448a81fb13c109d603a89f30c760be401589f906260c1c4ef8dad13c1078e0df89dd13d200ac4fc807513e61b440f189e70b121f3c3e582f90d6a27c431d827513ca0c4c18389df058741744f0427580ea27cc31d86d1005627e413a89e10602277c0d893f484eb18ec36881db24fe0fb47db92ce83f706fc4ee802b13f20c044f18ea113bd078e03a89f3037e277436889e9005627e4088802113d648040f189e5003a0a944ef8cb70935)) (q (ReplayFast.packedGroup 6 0x26da1dfc02712ed0ef6007802721f50e6601396c68383009c0e0438b801e009c50f4375801e009c6bb4361804e475a1acc02724410d4e013800f11810d1e0138a608677009c00788348643009c0078f22861f009c1ba430d804e003c8d642e9804e28ea172c027201d0b0e0078027206d0aa6013800f207105d60078174850f003c86c4275801e209a131c00f004e2e1212dc00f004e3982124c027001e2f8a117c00f004e0a1a116c00f004e214a02ac00f004e015210cc0271065085601388548073009c01c41fb804e21420fbc027109d07be013884c83b3009c51b40f5804e2f52072c0271799007e04f81d901ea03943dd87bd0f5e53cc00f96151da60d643d887ad0082366402d823327de2d4c264804704b657f425582811915076607a87bb0f7a1f9400f40e58f7a1eec00f85ad2c2a0764ae680e5279d07663de87bb003e58543d785ad0f5a45d420283c52a1a4f447c240f58f7a1eec00f80f50b6207640fb809f201207ec3df81ef21bd07ee810929721c107663de87bb003e03d42d89009013e07640fd81f70f7a03d40d182151662208c5708b171c5e39a452f42158f761efc3de801f01ea07dc0fd86eb185a437a0fdc1f70f7a1eec00f80f50b62402404f8b610f7e07eca9381d98082076409a41fb8f5e1ef43dd801f01ea16c429e81f7013e1ec4404804103f64f4408b94411b1107de3de87bb003e03d42d89009013e2d843d887af27720854020934d0a7a07dc5e390a90dca2fda10ac0f5013e01043de87bb003e16c419d921527722d840fb41f3abae2b520f1cca1167a1a9457740f5813e189c3d681f3013e03d438f81e3295201020f1c1f3013e08549e8874503c61ef43df87bb0f621c04020901d16862c5c59d8af50cde381cb3f40f583e6027c10a93d10f7a1eec00f87b12a1a128c38080f5008e4fbc0204215813e07cc02081fb8f7a1eec00f87b10f5e1eb439293eb022a174c5e3813901e907ce0f18b4903c61eec59887bd162e007c0d181f30b6a297c7348ae1159607de3de87bb0f5e1eb40fb804509464d9c722937709d213245c441f78f7a1eec3d887af0f5a584c1d883b300b6468c25494f483e7078c3de87bb003e1ebc29d8a1b080a53d20f1c7bd0f76007c3d787ad1012027c1df87d72c16101472285d30e524a020d1c0410f7e2acc0d18aa503b30e1c3d887af1fc5068e3df8ab303462a9440487bb0f5e1eb404f8b931c89068e3df8ab3154a027c25181359cb6011a07ac4052411039607293d081d71ab46a940e989da1822072c5bb102a20240c086330bee2c92071ccc51ffe29ca064cac915362b0c5608ac714ca1d1ca6340bb8c0202ecab181de81771c34272860500ba077a049c6d70c82251203ac7c112ce156a015c33706f1004600880750b4e024c728802a81270ce400880750316169c3e480930be600bc05d961f0712038cae982cd01ca12542029514805700ac592407580ea024e0498b2480eb00442d3809300ea03241c480e301d60ce407a80e900b503d62fe871681d702fc2ff856881c7113c00840c980ea024c3e4801d06720114064881d188e0aa2064c045002214842d383390f923d6c2868acb06ee038c227956b2a92123a03ac09300ea00443e48f5b159605fc290844f019255ac02d850701d50326157837706720ec47b6822d046607cc166850d01ea37b49e6407582fe004429080930b4e0ce43e4881d0192587c70e80eb08a604d403a805a81d714842d394af0ad200bc0758496826b024c56540c9802255ac04987c9103a0ce45658377055e550a03ac3772a85015e1378248802304d48378135019201d4008801d067203340498c47160e003c0138463078e1f245a887cf133225444c78d651732312c4c88c5519de0ad40ec8b171b2e45b4565940f14fa015c2eb85d916ca0ea405981e3011a14cc0fb8be302ea23cc48c884d0c32108c0d186c30a0107de1578bc5099a3bd402d816501c5078e007802710d621bc5f1888f20d107665658de3055e391a049c01d012606fe1c6908d1ea23c7a049c01119ea0e3419c8b45158a0abc8b4883b0332024c9a88b350ffa06ce3878db8832f43ac58f413586722c941c68abd055e20ec049908d163d0326064802b902600aa064cb25031603242dc813501760e248ed819700b61414318419787122b2c1578bc4826b16e40c580c901760e248ed8339031616e405d838901d3038c56540c98f9217d42fb805b019201e40f88acb06ee0ec41198f6c81c70ec47b6826f07ed03262dc818b25a501d603a8ab2802b0054a0c402b871a007419c818b005501d6552801d00ea0abc54d4075871a038a008c011061601d400e80c9154a2acc071c33910760b2c04993512bde2ab45c98ba281930044185838d156502ee285863080eb007415795768057451c0154011803a00441578a6480571fdc2008255055100563db80970a7d004600e801500220ce416595ef252629bc5d18a76802b007400883390f920b2c16681b301264dcc00a802b005e29ba015c63f023a29f200ac42b0c7e1b242288cab091e03ec2494011803a0ddc532400f93f600544f280c900ea27cc007802b002227dc4088a0b2735004600889ef00ea27cc00780c90056420c0cb89e6805708bc00740138d7636aa008c00f002a58f44f2400f819200544f2800f13de08644f6400f93e2) (q (ReplayFast.packedGroup 6 0x272c528884b15ce164431486d5163a3d8c5908513151602ac58d8311127605cc4a6887f0d121a968868b088c53084457c801f0556272c52890050fce1fa458485ad068a0ccc58c85bb8fb22b4a155cf630555162e00f834911e10aae1088af901562c6c5908b2510160aac4068b1916122b4c2c58a5106924d3c1a5910d1639162e1088af901562c6c7348aa506660d2c8868b1d163e00a4020434b803e1f245738ecf1e3108761558b2484232c941a58b19042229440558b1b03ce007c3e4804b2d822b9c2c1841d0b16203456985bb163a40b4584852f1f4608722ddc0ab16364fec27e86b1083a160c3a38a411a69162e1088a51003e5b0457387c900960d2c58c80ab1636412c4c48b1d1d7a2c221a5c21114a2007c2dd8b2510164702108c2110a410a9e3ec8b088423007c108858b0aea161c5738b0916321bac5f24211811202ac58d87c904222b9c74e8c5512961c7c5698b25009624ec58f8b2f1631084600f86eb164a08441a2926684232c9404482b5019a02ac58d8ad3062234cc491892d18aa2e6443288c9107e252c93d821116120a9c552912d1016294a153c31101124a3410383cb1aad084656983110f92012c37589c919b22ecc58c9323066605cc5528c6d021e186c028828681571c5c05580f395a6203459240ab964a42743e4804b151602ac1a58a6f0a4601040798b1d0912321455240f38c7602ac1a5852300823acc63840ab803e02ac58e863b0d8e03cc04f8721184903ce0558b1d0d8e18ec38b880b1f462c245458b1910120f1c00f8211054e0d244d1856d0c52344c5bb81db0d4a13ac079866c8c530f1c5528c6d05f646bc31489a9087a233c65991d88d4b1b1c31d880911ae344c5bb81db056213ac1768c1109dd0a9e363863b0e2e202c58c8809078e29447348aa511ae344c5bb833303b64e8c27580250cd908460558b1d0d8e0a9c04f40ab8e2e202c5848a8b163220243e4804b0e8e0844537829309121a9c5938aa515ce346475480aa84231f24025874716121c5c4058fa3163220241e38647003e079c1088aa5066634f43528a510e4a25344d48cd517922af457c839d05623f1c6de472594a20c440b9856d124e21fc3928ecf15f2318c44391b08e4b381473e46a584222a9469e856d0f92012c3a38b090e2e202c7d18b19003e3aa46048ae715f21a9427e967912660f3a108c7c900961d1c335871710163e8c5848b19003e39a48d78a511352268cb2189330ada084238bc7c90e2e2c9238fc7c91646010438c8b248e3b2af438cd26916451c5e591809f10862af2380c2af23e91b8612d8c3103a11b7e6378f508db3429caf346c382c239da35fc437258641b2356cc23198d1a2676c92e900f64b2c66341c5842a071233cc51b21c519be1568bbe8cb31d843864657aa022e4a315ca9d26be0092313c6431d0d188e39895fe8bf7007c3f38815175903ae57a8b172b4e03ac48890b68b83092489245a9886e43a22cac6db20e1160604a813a8acb05cc18f92251d15156e54592fd157915662c285730b1a2cac58893f714b1154e3e191488a870184195939919910e6e28f8e8280f3017408b854300f20abc047816118fd01e62a181170a3a154c04f90c918fe390424f93b300f20e6c9a487330ff9154e2a18b488a972d1c54983011559150e28e96b88a7f045c8c184a31b42011a1cdc05d0a3a08dc86485412396127c9a48139269a0e6a287c74b2d850a0ea6a8c7c804f3e9453d95111561007e00f80271649068e35088cc804f20243de801f004e3e8c0d187bf0f76027c8b68abd0dfa2c745848a8b16421d1c28790d515a631b414191af0aee26a457388cf1c0a2d844ac8b1b0a962412287c809003e2c8455e86fd15161ef458487bb163a009c8b68fa303461efc57c856f24d20a0e3a389c915a631b417d91af0c5226a422288cf07d1084658e8d2115cd01461b88c7a804f014401381f1013d0146141801f15f2143c028801f03461ef43df87c915a62c2463680271016012c1088a8b091229bc7178a510a862ee2108c01f004e202c0cb405180a2007c141821115a62be400f8a5103460e8c00f853f17722c942a1c36d243114fe00f85219516144e02086fd1649140620e8bf10c96091421742118f7a007c58440518f7a007c584801f05062be400f8ae70a02143c10880510e8e007c305851306c327241b08b1a8a27007c37092371649143e00f87bb1639140600f81a30f7a1eec7b185008a1309240f7450180a2249458e8ad307462c245378747038e0c0c99f8ebe8507007c7b1801f164a0a0c2d687af0a7a202c4cf87f50ff226c44c542838b5a1ebc013853d10161fe414187f4804f007c592400f801e009c74444dd804e3eb2259c0271b6d12b600784b2814f003c01380a6847b009c11e42d7804e0b5a052c027001e0292250c00f004e1fba24ec027001e3d6224dc00f1055125e013800f1ae91256007802711c1123e013849c80fb003c013807c890b009c449447f801e009c5de4169801e05a2123c027048d11e60078027200511ce01390b488db003c01391a888d3003c242444f804e003c311442f804e225a211c0271b8d1036013800f1ce90ffe013800f23750ff6013800f1bd50fb60078cb887d3009c9f643d5804e3b121e8c02717a5072e01381ca800b003c00243c5804e20b21e0c027001e) (ReplayFast.packedGroup 6 0x33d434c823d223100ee2ce851b0cae07c486a87fd0a7a500c1b6807b007627fc310427588b23c820e0c095038109461c681130ff900ee86a8699047a3bf488c8343003a16cc01d423d8c7a1c8433084390dbd00ee010869903e23ee486a8b5500761e2411e8455076908f670c86411342138432c93650d2108760de87c90a3e4f2c34783e48423358c3e6420b8c7e4f7a0a7c317029d06f60de857922d907061a18eb4837b1f245a88b5f0ada10a49a9853a829f1adc0d28c6a8287053c0ab810881e7089c128822881e33e7c78a860702aa0422055c3311a19012e58483a300522c8c18e860b164a203c590829318f2265c4c7899b1cfe2e6441f83db02862ed458e87c100961d3c3a6833a80970c7414983a323da1af46e8917b05ba4c6425a84d105ad00a6289802914de02ac58d87c901e22be404f8b25157a43540258ad301e62c74a928aa5003e4262079cabd013e3144079419d8e9a098a0cdc2930c164cc468581bc81e303c459280f38f92012c055802925622a945378b1b13922af437e80f315162b4c63681a505fa0a4c823836d06de1ff4387864d12ae25846778c4b173220fc4c18d2d23be125a079c7c90e3103c65928d170f92012c0558029256203cc58d852714de2724545819b15ce1694a418ad3033a294463181c101e22c720e0c2930e8e3b94780887d11ce25944c187131bce3fa487e96050f0a05241b88286833b00a400f9395066a325c55e419b8a4e182c0148a6f01562c6c2318a3314a2520431240f381562c6c305802914de1f245848fa30ade03cc573841d0d722c94025910d09fa2c7458f86411a2e2a2c55e81a524d22b4c0ce870f03361d14327895b079d067675c9179202d066e158801f0f72104438140f38c163e8c58480f3164a1f2438e8b1d0f92012c0148a6f01562c6c4e48ad3054e1d1c966838b077903ce584860b1f46149c0558b1b005229bc00f87c90da60674528819b05f20cbc1948ad3151603cc63181a5164a0104051804b056207041ce82f7037632b463488aa838315bc0148a6f003e43f44728b1f0c8208720cdc19d14a21b4c0148a6f01562c6c00f87c901e6028c592804b185e2b4c18d80410dfa0ac454582f305e206940dd839d195a336c87e40f38c163e8c5928a511612149c01480ab003e30bc5698b1f1b7a19041508a8a805307040148ae701e639e458f40f3964a007c0148ae72d8229440cd8b1903821b5438f8ad310122a947348b090b4a2ecc22b879b0a46487ca57815f04161814276937c8053118c0e086d5015600a44dc802501e6409c54e40f38e3e2b4c0cd8b1903821b545928029137229440b987c9009603cc57c82110bae17640558b1b13922a946368305047a17a42f58375147e128211ec71f18da2b4c0cd8b1903821b545928029137229440b980f315f2160c3e4804b09fa02ac58d801f0c322c7c4a689490c8224346258e4b1f2e201a014c0f315f2066c58c87c9164a012c0558b1b0d62107438f82110bae070436a81e7003e2c247d18b1f0c8200a411e82a6805307040148abc847b160c27e8ad313922a9463682fb043a252447288bf121211e491e912a843b312c6b288071f2e153a0cdc1c10daa1c7c5698b2501e62be40558b1b003e202c7eb888b246e4a2c2d08dc1066629445738b0915162a9420e819b231907063e48b25009603cc57c80ab003e2c7413a81c10c16222c2db85a1043a2b9a0e0cb1d163208f4592801f15ce5b04528871f15a62c640798af903ce02ac58d89c90382257c4b08c6519ca23241a382a683831f24592804b163203cc57c801f15ce5b04528871f15a608440558b1b1012079c4e481c1054f345c54541c18e8e161c2eb85d90d3607049e189a9078207bc27a860d17923b0c1d38248847b1c7c56987c9164a012c0798af90422175c2ec827501562c6c58e869b03ce272427e8583221a1d1c5848d3513721c3c389848514a21ff41e0836d12b6230c7028bf11a2a065411e42758f922c9402580ab16362c7434d871f15a603cc57c821103ce27243758ae7083a0aac58c84fd0bb2175c2c187471a6a1c3c38984850ffa0f040fd836d12b6230c4868e05108e2fc42388d15032a006c11ec501260e09d210ecb090e8e0d82079c01f01e629444e5821d190e2c6210ec0f314a2162c3738b21269e2c741a4834b01562c6c886821d161103ce00f80f3054e2c7411e833f1dbe148211ec2a7163a03cc11e8333260214866498b210b762c2211ec0ab15162c6c00f80f310962b9c1538b1d0d3e144c2c880cd0422079c4e48aa51ec62c8427e8bb116123bec2908957130222fc43d8909256e39ec20b823d00f64bba11ec2ff251a0aec0b78649047914860b984fd154a0bfc34f8591019a3c5c77d89571292239443d93c3256e284c30c810f1b0e037c2f38006854f007c0798513019a02ac8e286d51e6218ac80282a715a503ce29080ab019a0ad43148b1d0c56087458485130fb203ca314c21d16123d8c59085bb8a2602ac58d910d15ce0d2c9af83450b75144e58c82ab990e1c5a108c0ab1636007c1088af90a262a2c155884b13962b9c5288f63164218a436a8b1d0d122c642d680ff0fd62c243a38345066659fc5528c6d17a11a2631486d5163a084457c801f0556212c57380ab16363d8c590868915a60d1464986a48d13007c1088af90556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c18f8aa5151629441db93f715f215cc5844203816a0b740a6913880471b2431d8d2300461c8428f906d0b6238845924023958a18ec28f906d0b6610dc0118c5919060b041cd90a91d0e026c10182fd1df2139c27783668407008c36484371866114412582030d210b06364863b0582348a17ec13907350b4e2f08e631f45008e364863b1a46008c397851f086e56fc7f942a1882608da011c51f20da16cc011824b8a3e4f2c21b86c90c76348c1258e8709b65a32147c28f10850a6e28f84990a724bda147c3330fe62d4a129c2ad1bbd07e632095648347456c8fd419b839e0e7c16d418d933620fc4c78b99074210941ec41819dee2de20a8c1f72409041629192b481ff1a7498c923b1b7501de03b82dc81db060405e810881d70594082407994ee1c3c0f0401f86f2316421a838880333654076818d003e2bd45d88018803f063403c80ed003e16c426286e50bf500660c68ab300322d0c0768a5f162e03ac2208a7c81d7063403c80ed003e30a437390e50bf5006603c80ed062a2cec00f86cd01d629f400c86b915ea16c426281a30bf503ae03c80ed062a007c6148df10c5603aa00cc01903462aca00cc0790d9a007c16a80eb181e006454c40eb80f20e0436680ed0bf6166c86f4019862a2cec0d280ed14be0c2403c86cd003e205c262900515ea2c5c00c80ad19d606ec8ab809e80f303ac03c859b01fe1b543a1936281ff01e42cd80eb01da008c0a881f901fe066c5d641f9803e48e472b8e170da618720cdcae1169a0c549558a7d0b3603b452f8b3b15ea03fc59888230336340ca5b415180f203ac22e831501da03ac03c8253051e007c1978c950b36297c011815115ea03fc598859121622d34955851b167639ac9f8815f03f2016c30281dd2c16159c4b741f98c8629f400c95411ef606ec20b8c1f03f10a3e28d900a84a701e407580ed0b36007c22e851b1cd6087e96d93f082a3347c91c407980f216b407580ed003e2d243208b250a3a45d4ab2804080f32c5c07580ed14be0c54598940f0af601e453e86d5043e3cc41a28151004a147c1298ab3015a01043a08a99081e0bfc1694253868a1b549888a9c843f03b400f882325fe437a03ccb17281e00a428e821f15662d3418a8b3b0d66079c0768a5f166215ec0758b49159601e46e98741126252dc677864f0c9a105c38792850ef1087e0d180ea838f1904a5540eb81d600a20e1d1ed031f13fc01c892082a3007c2d88f1881d7007c0758af50b6205440c7884b0dd64d5a0c7c31501d62bd42d8851d16762d345a1869b202a29f40c78a991596070c1298ab28387315c706418f803e44020a8c0eb15ea10a4b0a40eb862a2cec5a68b430d3640540768a5f08c6054459880ff2c2a2c5cad384170afe03ac53e8d592c2a16b400f870f1692087c629917482a3118c5a180ed062a007c30582a10b3605440c786f11c71063e2cd801f26d62e7c974821f0d5a100c9b6828f031e150ca2e415188c62d0c30582a1176203b600f80ed1e9a027a076c02902a2162c373801f2d822bd49a783150d3203b45a182a116621ed459d9015169a027c93c81c30ce210f4a2e84ab29ae1c3c6d589850a06256c70f41c3969a1a644b28e0519de261470f8dab0e1e5682076c315167605449a78b430b161b9c80a801f2d822bd40768b17164a59fcb0a932912c9068e0208c51169105460a8818d95962d24b5b8b2482a329f42da83151676007c55981c31686071c0a88fbd102e2d3468a8965164a14745c586a1153105460e181a3062a06340a886e52a4d06365708a7d15662d0c0e3831516762a640c68c070dca119457a41c3a19a2acc4318a9914fa0bf418a8b3b296e068c34c85b51c5a218c559801f0386068c36691310da62bd485883c7153229f417e8b4d0d3216d406688cd1216252c4c18fd305361ce4592429b96622c5ca0790bd0aee1864212853b02ea105c97641c39566218c54c8a7d05fa068c3668b4d062a2ceca5b85b5019a275c00f8ae10f2a2d24149904706de0dc414d88ab119a239c4c189a7195a0f6c0dd81c3084a159c58b91f1092e103214dc699062a38b459d41a39566007c478834115320c542da82f919361e5453e8b3b164a147414d8b4303462ed214dc01f11e20d042da87e719360a6c5a68acb164a573404f91571e4a4a140ef429b8ede2b2c4118b49031a00a4320801f2c2a147403c94f308060a6a18acb4927062d4c59240d581aa00a2169c1bb1e750a8685c8b4c84cf09dc0ef41f994fa2a64a5b831503f1084e30883dc83cb04cc08d4049854a1b44024868c82a747743e8411f95ba0c1c55740c999ea43547dc81f105420e3415383290e422e4c39387290132513c06481bf28324ab419c93c5030a16043db93e50a8204042028213271a521c0ac9377023d032604c86ed004a03244c984090806101428f92930a7a0cdc0a985c5134a0b4c1fa822904ce0792169c13b1b26459c7be949f0ad5032604c82d305f20cdc064432990ba0a82153c1f121aa33d4a0182af1f721c845c987271f2202640a983e3249257bc97e42a1a1aa0ca41be8333164633d40f882a106520df415387cb132e39fc19990d528061c3c6f443338a3a32948464329a1aa33d40928ac8860b0e3c1f783eb1ad10b5e09f8550855709a40a48494854f07c486a8cf51e7200eca1842a1a1aa) (ReplayFast.packedGroup 6 0x1ad49a18b2106261f344cb8bcf019e2a941588417163e147c29d8ddf0b2e2c749368b0882a32af457c8b2526862c840678aa505620ba4573802916461ad40f88ad306820e0c6a187cd177e265c5288ca702a229bc1498995163e06648468727059d05461c183250eca1c9c58f40cf964a2c7c0678a8b02a22e4c1bc4151957a07c4569832f076a2c6c5928af9019e2a2c04c8c41161200a4591830716ea263c58f8b99024614a452840cf83e22b4c0148b2307460cbc18383b516362dd44c78c4b163e2be45928b99132233bc3b782d505d203a430589c927e6256455e80a3019e42340918ca90b2e0ccc6208569163a117c9c241238b5e2fb2067c98f173225644cd883f132233ec1b6934907b20ae40c684af019e048c0a843b585d22b9c0148b23065e1aec0f88ad3060e2be41cf8a8b0f9a2af44c88cfb164a2c7c31e87211ea20db49a483a1856e10e45e5439f964a0e2658f872106f3350c55e432f87122c8217ac02916462b4c552830716f2263c5cc8c4b0d4631b43a38c4d23a60b74199854d16110ba657c821d8b5607620f2c51f1bbd076628f931281d32c9419780e8823735942218b950aaa1d2423940e9964217840f88ad300522c8c0748b1d0e8e1a8c6268aa505aa07940148b2301d22c7408d8b090bc22c843a387ed15ce1a8c0f88ad305ea182c1028af9263a15cc4c88997131e2e546ec8c5519f639fc5e78c4b1aca2af422280a30ce63b0c94f82b1045e06ec1c5892105da0764001907b0dc2378c299917b096e13fa0ecc44505aa27241ea82e903b206545378e11064a2a2a102c5ab262507d61a08a8a83cb03a458e811b161217840f882f50f5e1edc0f2851f15f10796590802916461a8c3a3931d0ae6265c4c78dd9179e312c0518bc90ce6495c63640e9964a00a459181f115a62c8408d8b0905ea03a42f0821d03ca1ecc3d787b703ea147c57c8fe506f210f4545868d0d2e0814106917705950de610e8029164648047f29139131e10f40518b990d1a1a5c98581bb180e2a920fac7b70f5e1ecc0f88ad305ea08740148b2302362c2407485e114de1af41498c79132e329c55e8b1f1756147c57c8fe5227210f405186970376099c0fa82f103320dac54581a517062c6a1b5c327198258ac92441e583e22b4c17a821d164a0794590421d80522c8c183831d06262a945379391151507963358029164607c4569811b161203a42f0860b03ca26444c7899b18aa312c5cc883f157a2c7c10e8af90ae63f9489c843d038e2a946368ea7235e451405a91f123d2096c1168db3186222440dd840d02ee1a4453781d307b61b2c0ca87731b722c6a10ec1f1157a190408d8b09108652ac30f8aa518da45145f68a5083cb00a45918b0924022dd43e78af9043a2c6a08dcb25065e2af459081f122460bd40f28aa50f8a0ac41b582f706f2046a1b5cad300522c8c0dd81dd04ee2c742ad87470d4632bc99241e583e22b4c0148b2322460bd418383a303ca06ec13b855b2592235458f899b070107960f88ad3074603a42f0836b03ca263c625839e86f308cc58f42f581d217840f88ad300522c8c1ce816106f2018413e82f50c120dac1d08aa5060e3a141cfcbc9163e2c7432087c11e150bd61bc81f107420e7c17a43a187722af21bcc161073a07c47df8eed07861394274837916420e7e9a18b2486f30ac40f88ad300522c8c07485e10ede0e2c1bc86bd02fa1a8c537855316390e2e0f88ad300522c8c18e8313063e2c945378a8b14a20e0c9b48b1e86f31dbc0148b2313921f344c88997131e266c6778e7f194e312c41f8bc9163e2c9458e92a70c8206ec0ed870314de1c3c5c987211d723fbc0908b1b1802192c51384b1061d03a6276837901d10e26592832fa6862af2074c0e9157907960148b2303e24ffc56940e9964a03a44218b1e81d307c4569802916462af45928b1f01d20c1c18e8313063e2a945378a8b14a20ac4a1640e9964a203c5908b1f157a13b43a285e103e22b4c1c08991131e33ec62591af154a0ac407481e5065e1dac02d8a6f0c82056c0af8f41198250e417b836d0fe62a2c33f82b70cc6069458d40e98f8a1f0c85680e887032c840148b230f9a1a6435d817d028a2b9c390863d1e1d0de614095a486d72c840148b230d7a1aec351817d14de2b9c58e863b18190d2e140947c853f33c458d80290f421e9c14282a514de1bcc0d281f50c8206ec381806b06ca1ec4205869680d708cc118806b20ee016a0c4c81318de4b041fc8189053d0d2658d869d16390d160148b230d821aac35b8ae7163a008c58d401f8ede00a4591817d00522c8c35e86bb14de2b9c19b801e83e32c940f88b1e8447088c53742c9859235fa1a0c02916460c7c1db8a50867f1b8c31f905d1a750cd603982da86671a8c377401580522c8c2b6858f0b0a164c5738af9002a2942194c3150f0a19c4267826284f70ac416a8a6f18c60cc47f6892f16122c743a386732b3a0ca208dc36306d60e1c08d41e5856209ec13f8ce306c6079417b432f8ede0ac42768b1f065e1dac4ec827b19c64eac0f28362865f13b40ed87631f9e0bda194c1950dc10c563c2877f048a12d40fb430982222c7217fc02916461adc34e8a6f25ba2c7217ec12d15cd0b0618386af04060c820eac98f1aca265c73f84d903aa3bcc8c0424b80522c8c3e587cd27fe)) (q (ReplayFast.packedGroup 6 0x19043e08c0703762af459285451086012c62687451e1502a60148b2303e22b4c19780a914de0c7463c898f173205dc5528abd031a2c746368bb4831b2c7c002814d8f8205320bbcb2500522c8c0f88ad3015229bc18e832f18f2265c73f8abd02ee2c743a3933503c105de0028abd163e1f140a6c52303f102a6592838916362af40a68b1d164a079c15a80ab00522c8c0f88ad3065e033c29382af0706092c4c88997131e26644cd8cef1cfe2f3c5cc8ce5107e05dc92494fd059601ec5528b5b067a45cc528962b0b1a02a4660839d01fe4cd43268e33066a06a4131417783324cd45cb40a982ce02a406d414d964a0014074812d15ce053458d8379019e0cbc0148b232572264467784bc829b06c4365862c8157001419780e900522c8c35186bb05fa2c72002c0ab15162c940a68b1b000a12bc8c98380829b00140148b23019e2c242b9832f0d5e1c4420f8d28800b00a459180cf16122c940558a8b0ae607c4569832f0ede05340be87cb1322001418e8a6f063e29441838aa502ee1c3c6778b1b01d21934695819915ce53f49ae85b90fe6131c317400582ee1c3c0148b23019e2c242b981f115a60cbc3b7814d02fa1f2c4cd883f131e2e644cb8e7f132231546778b1b01562a2c002860b139247a40ea82d714de0634326819924760d6416091ef28c62a9216bc0291646033c584857303e22b4c197876f029a05f43e581770e1e07544cd883f000a264462a91e9132e39fc6778b1b0c16272475c81f58c9a34ac91d818e831b00a459180cf161215cc197876f029a05f43e58005131e2e640558a8b064a0cf45528bc114a105de59280ab06f22a2a0a6c0ab073e2a2a0a2c36d1ea102ae592800500522c8c0678b090ae607c4569832f13920c4c9008991131e266c62a8c4b1aca20fc8f4817701562c6c0a287350ffa0db48f8922707ae0dd42f782d6815705dc0a68aa503e22b4c0148b230626033c002832f161215cc900899118aa266c41f91e9131e35946258997194e33ec67785270c1627249f983591cde47bc8c3830d083a01ec63182b715ce12cc2dc8a6f23e20cc40558021020e059405183db228617bc1ba417783e22b4c0148b230626033c1978b090ae648044c88cef0ede12bc0a28b1b02fa2d620a2cabd028a2c920a6c1f115a600a45918313019e00141978b090ae648044c88c55133620fc8f4898f173233bc5928abd0c16256410380b3029a12bc0c68357111a05dc0a2c145163d06360148b2303e22b4c1978abd164a05342579349019e2c2418992011322266c41f8005131e2e644ac80b32452312c677810f23e2098c58f8f5102ef1dbc0148b2313922c6c0be8711093505360678029164607c4569832f16120c4c900899119f6266c41f8005247a263c5cc8207245215cc62a91e91896182c4e481f7111a05dc1ed91f106e900160fa832f0ede00a40f88005103d00fe0a4814d228500161b08a8b03e207d455e8ad3074e0e9463680cf00522c8c1978b09068248044c88cfb18aa33bc2b9876f0c1627241c5836d0fe60e149a48387095e001458d817d031a4fcc13d83590741001625780cf00522c8c1978b092402263c2b9860b076a001431d94ab07821b2c364803f15ce105c72a8e7329c6098c44285dc800b191c2578a8b019e00a459181f115a60cbc900899b107e265c5e78e7f13221dbc0748b1d0e8e0f0c0f3829321f245ec1ee84f102ca18c400284630dea14ac58f400599f6315406781f115a6272457385b914a24634983800487872a2c067802916460cbc900899119f6149c53783c315ce10d428586e309c6318c2dc908687871d1ca5d43c18c761f0c33181b503b61e8a1dac02916461a6435186bb163a1cec573438b8ffa1c3c0c683819ea22c7a0c6c361151607c455e8ad3074e0e94636802916460cbc1a0839d0ede2c6c0be818c86c307c455e8ad3074e0e946368341073a0e0c66087fd06c22c749c88b1f0e424234949813124910d8638780cf00522c8c0f88ad3065e2c2490089971cfe264462a85730c161a8c3a381d5230209241f691eb1232048427f8c9f06c10d060148b2303e20d0456941f580522c8c0f88ad303ea0d061838313154a2a2c156838b157907d61a08381164a033c0148b2303e22b4c1978b092402264467d8c5519de0e742b9876f0c16272463683a5074e2af49a2838326922c6c0be8a8b095e063413d81e503ea0e861ff91ee84f7538c0458649057506360148b23019e07c4569832f161248044c88cfb132e2f3c62a85730a4e27240ea87db0492069413d818c87030db41a0c7f916490ba629193d4859f33ec80f8c5519de15cc5ac81e503ea47bc18683ff1b760dbc1df41f58a5a49ec1ac41e59ce2193c0d38358831b15cc8f7927b0a6612dc80f81ee82a3030c2b540cf95f2033c0f88ad300522c8c18981f4819f2be40678b1b157a2c9458f93430c7a0e043908f511322350c1b6934919f60e8454540cf957a033c5528af902a22c749758b1e82a32c9455e818d070e00a459181f115a60ba457386b502a22a2c18987cd132e2f3c57c93431642033c55280e90e8e354c5848ffd013631020c6c029164607c456982e915ce1ad40a88a8b06261f344c88cef157a2be459280cf154a0ac43fe870f031a4cdc58f81e5163906360f88ad300522c8c55e8b2515f2054454582e915ce) (ReplayFast.packedGroup 6 0x1f3c4c88cfb19de04b43e180751612054c1e389c902fa2c8458f8641157a0df41d782b1252a23e41b18f0914de06d403586bd037e1c0c6ec80a305ee19fc8128b1b034a091a0dfc029164602a458e812d002a2a2c55e929514de2c7c3878721144e2c6a0becb1f025a02a458e86410eae1c6c8d98705157a01ac47c412d954a04b400a8a8b00522c8c18080a9163a012c3e7898f1896054c5cc83a91332254403a8b09000a2c645b28d65132233bc55e837d078e27245908b1f1ea22c6c0be87fd211a1c3c09093e9050e18648c0874d1ba605d2086c28709ba186203ac07501522c7455e810d163d015e1fd83f71022015a0dbd295157901d65528abd00ea2c7a0a9cb1f02a62af2025c005163200a4591858500962be20d4c7c10c82076c4b39399251e030c9cb8f0a82a702a458e800516323e842f08075154a043615885231bbd01d61be80a9163a00a459180151516001418080e508ba148c18087c10c8252bc2b5856d01461f3c4c78b9905be06ec34b80750eae055c1b380f58df6500a072c7c10c820e747bc876108be259c34681bb0d32422a054c029164600545458005163227245928abd06fa02a457c858501ca0e741d78f79154a133418087cf1322263c6778cfb18962e6416d8b1f039a073c07a85eb05864cec0db40f5873a0df44658bc881cb2c9407a80291646001458c80a915f22af41be866b002a2a2c0a987ad0f621f14383836506c62a94590810d0e8e1a8c7098997131e266c73f8bcf189606a44038b1f075619cc03582d910ae039426684f52c9a54aa072c9c901c906a60148b230d461d1c0028b191c26265c5e7899118aa33bc2c289c90bd617a458f8673039e098c1e881b682a72c7c0548af9000a2c640148b2302a62c84709898f1896265c5e78e7f1322315467786a3164a03d42c28abd06fa005454583c71392148c3a381a9179219ccb4182691ea22c6c9e1901b042a23741b991f314a2497455283ab1c1a4aa41e2832883532c840d481b79ea22c6a0d4c5e10e8e2be40028b1900522c8c709899919ca265c5e78e7f132233ec62a86a30b0a2724055890515ce10f42b0856b0b4e028c5288c630632036c3078611239e1df20a9cb25025b04b455e40f5964a2af407a812d86fa232c58f40f581522be40028b1900522c8c5908e13131e312c07a8fa3179103d658480a915f2001458c80291646384c4cb8bcf0d460f1c4c78d65007e1d1c2f189c9128e19cc13480f5092902a6592866b00522c8c0028cf516421a8c58f80c9025a2f3c4cb87cb015206f2096cb2519ea2c843a3802916461a8c1e38005139219cc338843d025a2c240de8fa32b3a1f2c70a898f01ea312c1558bc8825b2c7c28f8b250cd6032455e8029164633d459086a3002a2a2c01d85990152263c6258b99019e2f241ce865d0f621584602815f05620312067c029164617844018e6b0ad21f140518b73154902ae20e858f0d3a37cc27e8a2f1b8a26444cb81a5034e35f445a847100fa0b949de40a980522c8c00a8a8b000a2c6483e87cd14a20c0425f8aa4802b0054592401f86ee0abc16882cd066e06da00acb1f000a2c640148b23071a033c00a8b21003e0ab405487c5015606ec2918d4d04a62c6c58e8da518863452054c01f025a0c8c58f80cf1642001458c838d002a2c247d180a9131e35940748b1d0f8615440518cbf157903a64c78c4b132e2f3c3a38bc91bb20e740518f4a803f03a41288b1f019e2c84074801f0c822a940028b19071a00540148b2314de0c2c3e9898f1aca06fc0d48af902a6001458c8b091952251a0d4cb1f054e2af20a9c7c11b0a0fca074caa5163e033c590800516320e3400a802916462c740748747035229bc1858152835306a458d8ea1157906a619b80e9000a2c641c6801500522c8c55e8cb503324cd46dd412d81d2007c590869900522c8c0408a6f0d6e3e6c58d40a9855a00a4591931d01522be4a0c8a5081d32c740148b2301d21a8c59040e980522c8c58e869d0d56088c58d40cf871a232a055c7c506462ff455e40a9800a2c640148b230b261f2a025c005163200a4591858f037a395c5734005815600a459181f115a6033c0548a8b06261f344cc8ce5000a149c074804b154a06a40968b1d04960ba4160816514a2318c05195ea825b06a400280e90259092e12580050352167c0258aa5015600a459181f115a60cbc06780a915160c4c3e689971cfe03a430589c90e8e0ba45288d1d276a12dc318835909e20902160c59f0f8a357a125c029164607c456980a9151602ac0fc80ce835302a454580ab019e07c45698029164606a40fcc3130f9a264467d901e8353033c0148b2315ce07c4569832f01522a2c055860b139205dc0d48b1a82ef0c4c3e689971afa264467793f302ed06a655e804b154a0ac40028b1f031b1f142918d4c809702ac0148b2303e22b4c19780cf01522a2c18987cd133620fc4c78b991896265c5e7899119f600142a2876f0c160b5460383a3247a407c16e81bb009629bc0c68b1d05ea066c5e4859f02962b9c2de833a831b02ac0148b2303e22b4c19780cf01522a2c18987cd132e35f44c88cef000a03a430589c9025a1f045738177163611748ec41778b1210749da92891ce6020c2568358809700140148b2303e22b4c0548a8b062602ac19787cd131e2e642448b1d163e))) (q (q (ReplayFast.packedGroup 6 0x4545a78f4f16a61c3c7928b4d04ba031c4c8899719de2f3c3258417082a3dec21e805b120a08cc3d58b42818f00645658ba901962d3c08a8b531e4a09747a780c7022e1f2c3e6822305f2011476484ed06963514b0782ed29b1088e5658ba9022a011c2558b530992088cac98b068197045c08a8525095619148cf8c9d29ae011c49e805a818f00640518acb0956191408a8525169e3d3c5a985e10e1e3c949bc8b3b04ba031c3e58991131e33bc6b2864b0aa2105c58b855d0829031e00c8acb022a2d4c79293790e1e3d3c2558645022e14945a7856d04462c1c1258b170196031ca42857d0a9253ccab38af51ae608cc25d81d700420cc4386840f0cd9092e00c84ab169e54542ae8b31117a163c2148af4844700645a785270b0a3d1ca8a916c843f006434c8adf0d56299c7a4805b000a220456d417b85622ad2084c0211e92087c11190cf021223140bd930f0a1a430a111c0bd1e36016a10fcf49004245844c3805a841716cc35f41e983d21d62104ca0f050d03566308ad68083087ca5740198032010204fc35f1a1d006604f801901a9065e13393b706cd043e8c5800480330014147801881cb49cc3b2408d82d60e9c1ec40098012002c15f4039882e132a014c37505f60f74087836f0a1100560208ac8800b00a45918005163200545698b25032e2a2c18980e5157a264458f80390ada16142c78593037a023457c8ae714a2147c42188250cae082c58d8e2d034a29bc3748ba480732c7c5928029000a2af401c8b1b0e420824a01420d8332425a104cb1f002a2b4c0148b23032e2a2c55e803916362c9431e80e5132233ec189820906da0adc0cc9025212e10147aa934484132c7c01c8b1b1ea22c9201cc005002a00a45928b1f157a00e44128842807300a4591801515a6065c5458b2501ca264467d8057163e2af438d8039095e4d2a02bc31323a900e63b7805715ce001458c801515a600a4591819715160c4c072899119f626644a8899b107e033c672898f1aca31544e483bf03de085401c8a27117624844a08a6f0412092c528820d04460e9c63683cb0492041477a8b08849705cc1a385df2045088e0028b19002a2b4c0148b23032e2a2c18980e5132233ec4cc8951133620fc06789c903de1dbc573820d044606dc79b82488447065c54580e5131e35946258005163217a440384d90ea20c24584420d963e065c54580e5131e312c002801515a6083455292dd020a2c747d18ec2841b065c54580e5131e2e646258029164600545698313000a0ea40cd83091f45082653786e90ede065c54580e5133620fc4c78b99132233ec0148b23002a2b4c189800516320adc1e9819902e62944010820907ae0a1414b822b1aaa0cc45524209802a2b4c0028b1902e629440b58b1f032e2a2c0728997179e31b41d292dd05fe04141248b1d2b3a2c22067c37100a20ae440190ec80af2c7c5928197151603944cb8d7d13223154677801515a600a4591800516322af418989c903e22be428f8843104a1c6c067841700ad033e00a800500522c7c59289c916462c645698197151603944c88cef18aa265c6be81f115f22af442188250ede1ad44cd883f133225444c78b990626193c32581a704124adc27b92071b7e18542338a51161210f42ce80ce84130efc38a805102e225d41d383a509e601520f8c6b52d063ea4695841d145e373c12293b5034a0b941df884509fa565a0a7c1a5144e053c15b81290909065e0148005164a005455e8b1f032e3d8441241bf8706464c3938ac4836f07dc48d41b58d461d247c041558d3a0c4c948819f00e64cec876930909720efa0a9c6431d6504b629180f581821f0422e856a811b001458c80291646164c528858f15ce161457c81bd068a0232072c029164600545698313000a2c648188c4f20fa1f3c3e68af9161229442c7834515ce023653781110b520d2203bc0e510d601dc046812918f50396433824921ce09ac17040bb8b0a378a054c2ad2326470c1734093864e0ab48c991c30d1501d60b5803f07b1018621c8057a4821ff2025c63f0ecd01262c292c506a500565928005009600540308f66802b005455e837d0701005658f80571642204458d80a9163a012c03a8b090f8200a459180151516001458c86410eae1c6c81a91b315ce012475784e524fa1ad45378fbf132e0c5c55e83b3194e0df414f405781522c74025807516121f040028093157a2c7c32080570c0a117c27695411f9a02ea02bc0a9163a00540498029163e1904025807516121dbc55e837d0f820ecc0ad815502be3d048e588f90f6e077c02b845d0d260d3c3ee86f681272c6c0548b1d009601d4584815300522c8c00a8a8b01ea1d1458f864103522a941808b751332254455e837d01ca024c0aa817c812702a458e86410ede1f040028b1900522c8c302845d01260b1caa08ae7112a08247c98c1881eb00a459180a9163a012c03a8b090f8200545458b1f03522a941808b75132e03d473f812c81eb01d458480a9163a012c0148b23002a2a2c58f81a9154a0c0455e837d01ca19043b7800502aa472c07a817d88ba1f0434b86ff041a53aa096c641000a2c640148b230c0a024c27684e515ce1c0c387801280eb012c00285450c01012e0548b1d00522c8c00a8a8b025a012c18b81b714dd012e0148b23002a2a2c0548b1d0096) (ReplayFast.packedGroup 6 0x12861008d4a893716ac7f540a78d3a36ea000c001014d11b63a387ec846b1b8c11a40ef8dae03ba006c00d08d910be005842e81530c9c05442758c8a09d20e0c5b30381125e31e84a68913190c7854481856229c223cc6e32d1106461988190867f0cf419f44739a8e0d7a08fc11f068111865cd834488b731741af440fa53a0bd21a5d1970611040e081835685e743cc00a42f19eca0b62177d40d14450a3eae28328850352b41614273ab860bd210fd57514450806aee801483e74d6451141bf96ba0d120dcc1bf018d05ee95d836082c343ac06341439b2e0d7a09bc42b22bd00be22a817b08aa3e9c54183191492017456e8adb04f22b440eb802100da3d9435182f9005e0bb417780a30f5e482c32d8ace805f09cc114802f000902f629185c280db11547d38a83063229240ed806d1f6e05840a1406d88aa3e9c56d82f903b61f0c55a897b0d02116c02d405d9f4e115417c806d06260c6456a8a4900ba2b6409b8add02c62b342c78df3131e35940c881f303222b440ed8adb0372028c05e93970aaa10f495341b982f63daa0c8c0c10a460d2a0b1c0210dae0a0209bc4551f4e01b4189805d15b24b7456d405d80da0c4c22a816300ba2b440bd806d06260c645248fa708aa125c179405d826e01b41898ad500ba1224566416380da0c4c02e866b063229247d3845505f2058c27484610f8a2ad4158897b09023fb20b1c06d0626050e24a8ada826f1784036831303e6115418c8a4901821f14291856b081604be2e6800481e73dfc074c5d100090176335806d06260c645248fa708aa0be408281bd15a207cc02e8699005e1ba456e80e90f9501767d3845500da0c4c18c8a49020a03cc0dd81d700ba028c05e805b089a06f401081430a0e124c0b1842b10c2465456b405d81e606ec03683131f4e115418c8a49020a06f40a1805d00da3e9c22a850706260c64524810515a2008417c805f219e16cc56781f3037a06e44c8898f18aa35942a78ab5087a0ac424984170a6601ec00281010a4a06440978137178d06e608281bd1b4a1f2c10f8ad680bb03cc7d3845503ae016c0dd806d06260c645248105037a01740a1cadd16de265c5e78add0d4619ac814867280bb017403640f380da0c4c7d384550632292417c81431e9203cc02d805d80ba031a079c2f908aa3e9c0368313063229240a18021020a07cc56881bd00be141c079821f0f96263c6b2854f087a0802079c06d06260c6452482f91f4e008411380f30371058e0f9855115a1050e01080f3045204140f98ad1037a2b749c5925f16de4ea4615898e80db3e9c22a82f915060c7c5218143037a2a2403682f1051e058c542802108f23d942398a9516d62dbc70a80e90146103c540855f05d911e636b8281105e3a4a0b1c14315120bc40b1414395060c7c5218a8d1f4e11540828a8502863e9c22a81bb05f22a0c18f8a430182148c1a58f650d52125c21e8ee708f112060b08480892f3e9c22a81d70182148c3e2856b091b55ac002414388aa3e9c541831f1486050c179434b8f8a076c7b582ed0f6a1174785834b0ad5058e546858f15063e9c22a854500da0a3c2448a9102c6263c93e8df3151e2a54967855282c73e9c22a82f91aca15440518162891311e483f898e85e33e9c22a81bb03b63d941788a850d523d12178cfa708aa076c7b281bb15060c7c5218545037a11cc54a8b6b16de265c5e7905b0ce50a3e22a8313063e290c05e82f905da0c4c22a83bb1501058e7b5814385622a02084c5d50009017622a83130632292405e805d05f2001455a83bb15b6231417840f18dd23d24010848915aa04140de810901e207cc56b8da51332254414784f10a0e186402d8165017a45840a1816289131ba47a4802101da1444246880f00b613a431744739f4e11cc7b2848915022a4c38d828f0a1a4d2a24acf4f0009122654985a715122a0c2dc806d0ada11547d386e91e920be45408489053e263c0028d650aa2028c32282f185621c6c932805b0776045c29f96a505e1122638d863d0c264d2a140c1db27462ebc079925f1e0509e6060852327aa170c89181d727520bcc13c82810f6a102c38644798d5251ea239ca9901960c4c57042f38f8a030419882f288cb52d459a93e11679117e351867288b342ac0ff40198032152a22ac0191db5009e00c80268883006477e44138032264a208c01929b9103e00c84ba881b006434243f9803244621fac01917750f9600c83e4841f0064107437f80320dfa1f9c019222d0fae00c8cf2805f006401743d38032556a1e5c0192b1d0f0e00c8b6887830064a7743b5803250ea1d9c0192a5d0d3600c834c87430064a18439f8032500a1c5c01922110e2600c8f38870300646664379803216fa1a8c01906a10d8600c8a7a86bf00644ea435780322b7a1a7c01910490d2600c834e868b0064558434180322d2a197c01910390ca600c8af2861700642e2430980322c5217fc01916a10bf600c85c685eb006458242e780322a5a170c01914b90b7e00c86f485b300645a042d780321bb2161c01916710b0600c86f6857f00645aa429f8f9e36941898a8e852f0c7c848428f8dd23c12133c01926b62ac49178ade84bb142c24940c7818e2d22125c22f12fd088e1838b9d27fd031e0638b24819700645a740c780322b2c5d480cb167614942558645022e)) (q (ReplayFast.packedGroup 6 0x13476b845500760062031c05f013e0d1476b80270042115417c86e3046a364c03185a707c201949e04063804e1b8c1a2804d23122aac3a386a31dae01645538021037a0d2ca85820b00c6372474b405f813e01341a28ed700b22a9c013802108aa0be436b81110696017c23c82350c76008c0238e67023a018c19780f907f5017e1a28ed700b2009c08881bd009a462414092f5131e359402f843d0059017e1a28ed7004e044436b804d00b2008417c80d90b663b0402f89a081b30d1476b8059004e04440de804d23122a9c14092f5131e3594230834b0dae008417c827300c603ac4a3409f868a01348c48ed700b22a9c013802108aa0be40e082730b0a027c140846125ea263c6b280d90dae04441a5802d00c6251c21e80eb8926028c20b93a11f3103661a28ed700b22a9c22a8027038209cc2c2804d23120a0497a899912a2263c6258997179e39fc4c88cef08c204840108a7f063226f41e382f915561d1c9e189051a2a406c21e80d90696542c70a8807029209a408640d98b4e148c0858f7f000a101470c8490813f00647a88ab2809b0d1476b8027009a115448f809f1f862044559404d88aa009c1a28ed705f21ba401082a504564c6c6f7804c813f036437482a504fe1e4c3ae80ee809b2acc06c82a50ede0f1c8528b7f08020134b0c817f259d01660138455068a027c17c80eb00b2142c0c48ab2813f3b5c22a85b903162acc409863880b316e417c8027004211540c5810b0ca2057476080f30202124488e85f922462acc02c829910264f6c04f4101804e115417c850b0a0a016c14c8059013f08a41108d491566204c04f40f3804e00842dc82f908aa062c328815d1d82114c2ae805b00b20a64114847b1566204c31b40eb9dae009c22a82c5115e46f436180d881c34b1c2f28579227a1aec27e90bd1a0e265c4c7845b1cfe359472a8551027e13747ec817480c73b5c305805d00c605fc013805f0a32008417c8e190a2e03840af810100860282070ced70a8a03849f280e881c30be408340638c1638648c48ed705f2151407080f309be018c1bc828f01d23dfc2f280eb1a0d018e07984df04e613c43058e19231203840138ed70af200840da894d19be384c3e586af0502018c7518a90836b0be42f2861902ca041ea6180e881e7182c70c80e1004e3b5c02e82f90a8a145c28c805b0c0e01140108299036a35a424580f3020d06d6305805d004e016c14c8ed70a320084b468e1905f21b8c114827f04ee1c2400c40638c16009c76b805d05f210ac03140e18a8a4f94247800480c71b8c0108e9b0c76182c07087af17025a3402f84e100c503863058e190c4d0006000870f01c22b141cf80c680030e6c5118023000258f40634001862e0e043e789971cfe2f3c5a28b11167a29645958a77296a1a8c2f281b521f21dfc70a828900010c5e15a831702f50e6e511854b073618fc21b86e30cca06645b6807b0b52152428f93cb070231d4549454b8a92031c1cd86e3086e18fc5b690a90a3e4f2c5118ed700ba23e456245498dc60084105415782ae0bda095c12b06b11056321845d0a46105229fc3650f6e13ca29cc7fd087615021a8c2cd05a206c41a845318c761b1468d86608a57123c09744838ffa18fc24193488a5318fc21886608a4b58ac28945218f8a19da28ec56d06fe0e2488283808933147c85484988a27359c44d9184864b0e0c97e8cc12c560b3416883252bdd144604483110ac6384225dc6cf0975142620680a31bcd141e061840c896b176429844b3825e52f4002449d8b6633821eac17107b1023e047860309e505c60b8816b0a110c0e8978a790d822bc2174c6610cce1b8c4b942c59dae0b14013427d90e60d141818360826f1dfc25a878481e31ad4794406d9b5e09f4840402f9506017422a8fa70632292409b805d08aa3e9c0368ad915060c64524802f05f20ba456685b901e22b82174c05d15060c64524802f08aa2d5c1c5806d15b23e9c17483d4889b16bc28f84b287ab1aa489d8997131e2f3c6b2857d0d52348472f9223029619d4ac686e100060f52174c43d017a46f43f18ad0805f2a0c18c8a491f4e115402e802f026f2b4413c8ada805f01b456c802f159a11b456e402f95060c645248fa708aa01b402e82f9026e00bc2268ad122460ba2226c5b9004203b402d8ad915ba1a8c2a2844d082e127421b8103159e482c9cf9288893b141c268849c8a0f12a456d444d8a0a1134248449d95b22b5c2a28add0d4624145e789970f96040c28f812e83cb16e4010849122be142c2828f6f2692120209bc05d08aa3e9c0368ad915060c645248add0b7210f405e86a3026e2b5c0ec8103159e1f2c4c88cef0c1627045ac8adb0c8a123c2558415082e538c0f243bd930a1272019c5e5077900c6019803083f31aec0fc44bba08612ea281c51f093114063d8912689131f0424440058ba60012279c5cf00091296252800489df172c0024115822a001208bc117000913a62e48004893f127c00244e78bfe0012271c5f7000913462fa8004898b17cc00244a98952001225fc5fd000912ae25580048947128c002448f8a4a00121dec747077900c6018848e83c71dbc0f143ff87fe41120bec64302f90c560058314897b37d417a40f98dae03e225dc111106d12ce4078ecc89633fc41a044ada2160bd2253ce090585) (q (ReplayFast.packedGroup 6 0x3168b387910189089e511871b1a86005204bc227012d09fe9e89332844f0a04113804304e70e0c11dcd430ff208d6676834e812f08ec04b8a47063e2ad204bc281012e147c13f4227876e0a241c1914705020114021823b0346147c24d8227033210ec0d882c9051e15041fc856d063e105c9848ad6844f0a04021804505f208d411d81a30a3e126c0128289228e0ab493182270e6a0a6c9c34227804a0b5c139822703ae4aca147c23b228e296c1408043008a068c28f849b14961aec1448383033210ec0d882c90a8229542b6841726110a261408043046a19bc84681f2850308ec11a82ad05f2464c33782cd0596026402381ad034509de04c8cec84e7009416b822a84770d5c11a823b04e60d8418d82e1012e19bc2d98475232509ce17c8235047609cc156851f04ee026424d8047093e188c259834f19a109de16685410866464a11dc23b0612146c13b8383232609f413fc42d0a8109f624f84b284ef146c11a82ad0f8a1ee417c82cd0ff21ff404c840919da14ec2cb834e84e70e4c937423b8a8a0d5c17c823b012e0b8418d836104e6005404c851f070658246a187f9008e130c21693a5025d09ce04b851f06160f2c20284b3000a58249408d428477147c2a28235055a0be4166883d0a7a15041c19193080a1324002812f0fea056c30f91330c064dd4511423585f2099c11a801504ce0be411a8ab5060e2a6a11ac38325cd086613e8b6706ad03e62f680f882db05b41ba42118a3e082c854800509e613049d2420b8a3e14f42a0861f098204ba0e0c70f038233d4105413f827e10e4a13420b8e1e0e7c56241e98cc2199c34c8199042106e638787fd03722cd4511836d1f5e203c5a28bd70d761af4577839b14ed070640987f4837306e40dfd343158906e65118b4516ea264467d870f0ffa0db45628d431af506d656d89d10ede4c641df418b8e7a011c29e81390ff905d60228043211a2e4c320837d0281034e0c580d306fa0492069c18b0a4e1ff438781bf036a0494069846301e61c8c5a2866b004634b477f8b350d5e05d47bc84bf037105d63fe851f02ea13bc214862682eb00145f0836681e7147c09340d3837e04940da87fd0316147c29380f301a6049e84684ab021d034e403870f078e1c8c5778b4513a2087c7f3866b1a5a1aec6f98d071c6238dc4c88997131e26640b28127050a33bc6be8b9912a20fdc17c80d3155a0ac40a983630c06243a069c6bb0e9e109416e82db021605d406981e911ea11c45cb8e9505d506fe3fe851f0bc2179409784f3037e04c4588820b0382327a105c51f09e604bc0c58eff080a2f8429d85410b3a039485492fd024904c628f908d02623b520dfc51f09e606fc84681c1822a04920dfd3d9162106d628f812f0ffa130c38784f30a4e201c0928115193e42340238b35296a2d1411d86af0cd634b40da84631cae06e60de8b110f9626444c7899919de35944a8864b0a9e3a546ee41b5968a1abc4e8821f15de1f2c6838e311322049c67792b7033b177c08dc219127d03ce1ce818b01ca0f1c28f85e1024a0e7c1be83af1ef254d438780f3097e13941d0810f0f9e327c8468997131e0fe459a8aef168a27447f38aad16222f3c5cc811b1b7638dc0f482da8317147c1a787f90fea0db40dc812500ba35e44218c7315250396092851f073e3de41d88bfb07c6062c185853d15d2039485484f309ca00120c5c51f091a12940974189895204ba065d4891559019e251870a804f0ddc08392851ef2016c08b8e428033115406580270032019c063418389561914381417f8b4e00847464141894645c2065c0cb004e03cc22a814110260e7c00a415f8bb2175c1b9821911b505262eb90ef0a6d050601380cb08aa05041be8014828303cc3fb80ca827f18ec73240cb804e032a08ed4d700b6123c271812e82171d3c0ce41078c821d84235406980d21c0a080c43d21a5009e013830102022a640838a8101e60e7a083c02706022a64079845515020df4926410181e6115406388110fe903e621f855481e703cc0638a23002a03ac5c940f3818e0064013830117262a04075c115091e12ac002405f9be630f400940279566009c02f8aaf08aa0f1c852966280bf009c3b7805f00322acc390839f153501967a8812f094631ba02fc0c708aa009c49b8018809b123c254803b89a204ba013c3451dae115401d818b01d6462402f804d051e0a0435a802705f2031c4098f95050a0a6403287fb0e1e38dc27881830c6a03be268805a807700ec06340d9873a03ba01dc345009a0a3c075918914fe2a9c6f989971afa264462a8cef0b1e017c1408ed7137a115400c80d92a1600ec0f8827281b30d146f9899912a2265c6be899118aa33bc2c789bd183205940f88a9b1542036484640ef9be626644a889971cfe13f42c786b5078e200c7188c1902ca049c0a083f7050a38dc3c287130e221d3c08640eb868a3b5c17c805f08aa009c15295a9018d036608a85808143128c097409f8e8a4dd2032c56d037e448c319406387220472026c04d00bf1154559837d15350166291812e809b0d1476b8455009a061400c908d156501361a2804d23123b5c02c8455078e017c55586a30e8e018c1408065037a0d2ca858b6f1c2a265c4c78bcf18963454ace82ab100d0196559809f068a3b5c013802105f2169c08580a1068a) (ReplayFast.packedGroup 6 0x23c07186c50e5614a2071c03b011e0d3c7f08c88815b044453b409586e21212047c08f002a02b404a8599011e082a04ac097007601740de87cf133620fc4cc8951131e35944c88cfb011e02b42938ac529fe2a044df812522da1c6c55d8ab515821ff42a880cf00ae0db4051819d18fa0ae40b281731c9e01ec7bb8a46811f147c01d8207144602b401d8097012a023c2cc80f921d1023e01d80ad012a081c04b805d0a4e06f407187cf132226644cd8cfb19ca254441f821f037e519411382b1011e0e74a0a8adb019e3ab41b7819c812b16cc24e853d2692025411a408f840e025c12a9349086612742a090a9011d095611a824d822a0d92113c097007601740de87cf131e35945cc8c4b15b62c4455695470a9e48a41d4880701a6226426b805512f9087e01d8207012e2a4a103c843040e0d3a0dfc03b22d9038e04b85e109e6045411a934908660b4a056c51f037e005401d8097037e02b40718ac509ce04949e8871b0305084682b8a82837f00ec056809701c6139c2468211037e288a108c84304660d3c13f871b09464d2a0dfc0970076017405680e30bc2149c56d8a93174e27445778b35043e1ad493e89911332266c67d8951107e015c067819d1d5a19e404a807b046a0db40d6419d8c2e42bc0ce41b9acd60e7a071c1b909e604bc2ce90a9080a104a056c21101c602b404b871b0ffa09f41cb824d037e150425584b284232b14071c0ad01c6081e38d87fd269203f6251800501f7060c08b93d081c7288c01d80ad01ae33b407193470a81038e01d80d7046a4d241c2836d015a33b49718097268e081429d80fd01f601ec0d6869901c635a43cf849f0995081618590a904aa14ea06bc11504aa150429d8095061502b6056803b069e035c3fc87f504fa2e4a06bc0971b1d02b601d834f1086288c01d834f1af2150403d87f906da210c1fc8097035900ee06b80ad0076146c2cb853b040a100c5bd42058076025c1134167805e0c7cb12403b8a3e00ea0b1c1991ed1048e19881628077081428f8097024602b400a803b0d1e09da01dc30906820ca4161803b0b5e4dec29d8095040e105c16c87471cba1c3c9a3403b8422059c3fe8eff0075048e09281230d1e048c04b8276851318eca554277a68a08443fe82770263045464f41238a3e048c2d7937b0a76101409884b2840f190ca554131824616bc29d80ad080a06e400284d1026210b49a441ad95b62a4c1898bd682631ff421084808247147c1038123012e04c413e8397172609343fa81bf0a824e940d6427d827204cc12a854082631fe41448405026209f2144c4b308fa04ba103c123012e059e421821105124232091c09702ce048c28f80971b1e187c14782768247025c28f812304221ff20b6c313005d048e77f80ad012e084401dc2b1007601142648541215248aa01dc047049e00ec24040ad8a3e048c05685af2625048e056844d015a05b45118123002906fe20284090e1505b60b680ad024604920dcc51f21ee04ba0b6c0ad0b5e41ac04b801907f21f344c88cef07f2025c05685af0032147c9bd853b00f6105c5498b350372192a056c0ad0b56025c0b3c51f0a7603e629e90a904a902b605680d7abee06fa056c09702da0f4c113809705ce0d14170832907ca0c2410380ad119a234446988cf19f635f443088e901f2288c06b8f510422005206bc09705ce0d04194835706be00641fc82c3054a0db41ec82b902ce035c20d84f8854b42343fc82890029026e77f809a82db025c0b6821102490a3e09790a91da905b60b687f9211a0494144c51f021e0454202827da74a13ca0b6c09702da0844562416d82da1fe43fe8c9f04ee045456242778a3e13cc12a93a48423147c9a4821117ba463c87a800482db0fe404b822702da2c42113c51f188213140d6d0a909e505b6a1f898f1732032e5498a59155a02b4aa38b72812f032c8c98097278a06b41c9838304ee43ac1a787270a3e128c09780050c06056c9e89374812f032c8c9809708660e0c28f827d0a81025e0658383012e0ab40b68ac50f8a3d320b6c1ad01960e0c185820a82cf0f5c1ec816702d9025e065919304ee43ac0d6834f012e128c3114097835a0e24065838329920db411380970f9e266c41f8abf156a306c1ec41ad84ee032c8c983830a3e128c25981ac84ef4cf4065420b8a3e087429e41ad8a3e15041058fb08197032c0d6851f0852150212ac405000906b604c81ad046b08d41a787f8846b33b43fe421d8a3e43dc25941ad843a032a0c5c2d1035a1042065c0cb0ffa43ac38d834f211a026414440cb81960ab43fc87fd03161f1428d92610469062e3fe87f9019619bc0c5825504ee0d3a0c5c0cb158a147c3fe829b228e1f7c3fc917f007612041ad824f025e187c940403b894a00ea065c28f0316089c04b87fd228e0a6c1db83f907ca1f4c4c78b992a8e032a14dce0b0a050a3e28f818b0ffa1fe41a78ced05320f2a12ac30b051d062e14d8227278a0a9428d85970a761b6401280970ffa2ba40c5840304b2095464787b10f820d3416b822503761192152cc4101324d4214dc51b0ff21ff41a7823519da0a66202810f158908d628d85410a7602642cb8234851f104c203853c844f288c87582270512026484683832326147c25184b28513147c29e85410c3e10140974227844e288c140c34f21d5))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3409a803b159e2b743058ad72572264462a8cef0b121aec005401b84720184026801b023a0184305803b07f201c40df8ab915822adc100813d132233bc62a800a837f07e4038c3f907460e941d3839d007601c40ff8991132e263c62a8e7f179e20040df820715822aec4df824d156d081e4c78d65132e2f3c73f899119f63154677803b00e2182c103820f13862bac5728a9f02ee2bb46098255150a05b480f8b59031d09561588383064a087e8e1908c841f263c4c88cef18aa265c73f8207179e01c412d84a702ef1d8c3b0821f02ed081e1078a9f0c8a081a107c07104aa096c5868e550492081c236820e84b7182c005425784920dd4242877e84ab2aa455189bd049b107472a94e30497092411ac48507d906fe01d8ae315fa2bdcb3f81bf15fe12543b18761043f138c02d420f8c8231dc5998aed083a34aca718484837f08d455c401b80c2006c09ac04d0471006e08e80610036083c09a8aeb037e4ae209ac061023a006c10783f90076087c09e898f1896201c09a8238843f182c03894511322265c4c7899b19de315473f8c4b107e2d6411c800b13862b948f8929f031e04848f48b930626350c542418f87da0dd4389811b831e1e12005cb59083a373c6958a2f29c61774389800b0235083e1fc803b041e087c4d48cdf27fe092c550421f80762ae440381358bc204d2107c03b15c601c42ed81bf931e312c40385e1092905de3b1876100b6045c07484a30df24d2a00dc061003607e411c413d87f207fc95c93ff11b2083c5348279153d024624284ff06ea1e1a00dc03b00c204740df87470e8a0fe40bb801b166619041038ac08037018408e83f9007606fc0bb87470e8a006c11c9451132231546778071027a081c3208aec803705dca2889971afa2644677803b00e21d3c3a687470e8a182c085825b108e087c126831d063e0c4c00d8091083a11c43b88d2a81232bb45348a8527224e3c0ae8090849b51444c88c5519de01c4126824928a2266c41f899118aa01c422d91e9090a2adc4c88cef1a55087e01d821f063a0c7c15882070c82295c178942d14e9087e1249451133620fc4c88c5519de01c4305821f049b0934572421f88b647a410384850c8234ac57641778076182c0bb8255043e2b0212aca9b060e089e05a8aba843f51444c88c5519de01c4085824d156d05de3a3874502ee2ccc32080eba32203ac0344177a8a2264462a8cef00e21d1c3a28227027a2b9454f8307016904f609e860b083a05dc22d852f16b228bc10f8d2a82ef182c4e38b0f0c82464424a806909a204841c3811500b605dc1198d67151102d62f780b52271089ea28899b107e264462a8cef00e21d3c3a6860b0216092412689c3153e0c1c8f48b59044d0936442841d1b9e2d64a7185dc84972bf40ff88d9041e09e4535423595fe19041038aa0844f12140fb923b1b7101a65c98068840f0ac424a84e309a2016c119820387722eaa0dfc74715fe1d1455c8641092a138c268805b046603ac92c411d958e00ec5818af100c204741ce83a72a760e9415882031e1248cc4c78d65009a0ac45788b030c160fe459b841d040e06fa10fd4e3048a0d62103cb03166e1074262852327aa0ac45818a5b064a4ed454a41bf9606162458992231976538c116893f0bba12bc9a4824d008d047601d8061023a01340df820385620c7418f831314f2296ca168a94823b00ec08f81bf009b18f4390804d0ffa04742519348837f2bc45819233133620fc4c88c5519de16241fc8b37083a373ca7181be83f3131409ac52300b213cc2518115026906fe59b83f915e2274c51784b1256e48ec1df419d840609b4047c24b0ea90186562806114450166262805880c3023c030819d1669018601d8b01168a2bbc35d8adb13a2182c0308a9303f205da0cec4c50267148c09984f306aa04549a84133a68a148c09987fd025e127c9a440e3a1020c92030c2af0706023c01d84c50a46350c09784f3098603dc39e883d04b258ac16585a300c1023e511808f168a1aec577408f8076023c58894b500e21f2c4cb8bcf15de354c59e408f811e18ec01d80710f96264467d80e30c162a4c56d816d13a22bbc5a28b01162207e40ce87fd06da4d2463e84af0332199c33184170d9632ec53b8a0f06b1067601d8b0103f21f2c4c78e5502da266c41f8b99132e39fc4c88cfb18aa4d143878c9f0fe604c408a9547155a032c91e820323be061c0d5813b08324482099cc9f0fe6045429f4131891e0a2207cd29b05c103de0988d4281c70e0c0478d430e6e327c08a958a811f182c01d8a23011e288c1fc80710f96264467d8a9302da2b6c6138b3515de2d14580901f02ed025eb15917e811f00ec1fc80710f962cd41c187fd0e1e2644677864d0332492403d8aef23722c02030c7df07061ff401d809d01ee18c4263851509b614aa01dc061002a00ec047851f040d023e5118061811e018455a408f811e038c3958061012e10dc9ef85950f6614e204bc097007603e4030808f01c61cac3fe819d037e04cc2738ac527a2060a099ceef06da147c279812f0266102c023902f0ad615a412b87ad0f8a16745f794c9156e1a642b28a46837f01740de87cf131e3594a7f8d4a833b018401d8abe80c3067404780e30e56025c01d805d0a3e1ff40309348833b025c540803b012e147c1038a9281f3) (ReplayFast.packedGroup 6 0x2f201ac2e700760bd4161834106ae0d7c02c800b00360afc16c803705f20c441e1838b05c20d842dc802101da00d426685ed2b3a1114a59805b12d64ea44308d6a806b002c02c82f9078616e401080ed00e20e2c00d82bf08c6182c01a89650ce2345421e81bb03ca1014247852b021e13445c986452a5500d694f8cef19f600d2038c25f1d86016c2f084a90a5500d69e182fb05f2015412480a5114a246401a8371011613fc15e8199033e07442478d151c0a26143c28285079a088440381d70bc2062402d403780360b6494f835f0c1600dc2f691f12b3a11148d7896512d6381474b8cef18aa33ec43089850aea4f0c2ab811b203e07dc1ac8875016e3aac04182b90a6a0f24324877e806f0d7c00d82d908c6182c08188cd11ce25944c186711a2a0e641a282b1006e0e94145924f23da0dbc05e4037a53e118c3058249006e201c1ce8f0900e22584464901f090a07843bf811d0dc101c6124891908c6182c9e180a5006a048427f8b93008e1e1428584a309960a4c20b86e1032a193a01bc2491006151c0a78071046a00dc4948bc30149053e80f8c5b23d1040e94f8cef18aa33ec9e1901f014a0a2c76180bd130a381433885470206046e20f87110c95040e1ac9065039502f609b811a814b098c12481f7090a107c75b4085874a0a2c79991ed026e0c3a029c02f068201643a3801b05b100be02c860b0076014c4e08acf15ba2b5c56881030d5e4c744c88cef18aa33ec00d80bd15b200bc54193c3048e02145ac819f06b20292029c05902ee062c0a780ef00a627345868a8f0ae605b43e78991132e263c62a8cfb1cfe2f3c625929f00360afc59980852b3a0fb40a381c506de052e1228c7c828f12e4990405381de053c0c5817700b2002c231860b0d5e07d44c88997131e266c6778cfb1cfe2f3c625883f02ce271c544816d203e006c587867127c2051c0298e3309aa133c2428c4d100e45ec3c2886907923ac20a3cbcf0d5e19c40c783a7100e051c0a5885706a6121447f8446831f4f840c78ec30f3a17c44a18484831f1abc04a833b1899059e6b28c4b19f6315467786af0016118c305803b0ae6116c94f801b16b2070c17c816705e200647d386712b3a345421e818f0376538c20b81e48387006c01d86af08b615cc00584630c16070c548959d031e04848f494e317260e74a0f841705623c24023850b03f7128c26541c38ae61abc9f9901f03f6063c1ac88770bda418c68e9065189a02da0a7c18b02ee016400584630c1600ec4e2840f15fa2bdc0778a8702da2dd44c88997131e266c6778e7f179e312c5cc883f27e64a7c00d8aff27c256741cc8095074a0a2c3c28137038502565ba899119f633bc124814f0dc201cc04a9250831705dc02c800b0e8e03bc0c5820100362cca100c74d0e8e118c35781f51322266c6778c55107e1ffc400801b161e273c82d82f10ae647a49f98fe516b207f68fe81fa83eb1abc98e8b7506262a220c5c03b00362bfa0bbc0590c1600ec4e98b03166e2c4c2b980ef152a05b43e7899100360afc16740ef80b202f61c182af211a045424a889b1e8203ba02cc05915890186091846080b3002c030859f007601640bb82bf0316288c56d8b01152605b43e68991132e263c62a8cfb179e312c5cc8b45166a2cf44828333087a2ab40df80bd14b106fe2c685108317002c030805902ee167c2318b45144604f40f394b50a8a2b6c59a8b3d152605b49928db927c2265c4c7819f1cfe2f3c3ce8c4b173224147198333088e0744453890682ef167c22b812b0882288c56d8a9328ce3e9c4c8899719de39fc6538b45166a29dc14981a5195a07f40dd801702ee1d148bd84f11ed212420bbc643254104f65118b350ca62a4a095c59f0dae1d0a02cd3350076002c0308059296a0afc5a28a230a8a118c305803b16022cd459e812b1322265c6778e7f179e192c3be89051c66107c22384ff12062472095cb010f961f341d9855905dd039e01d839d01c6551a02cc383055e350c02c92490596025c07385230fb901666a182592cd60162071c2af01c5018658880610076182c0488a23152605b45808b45166a288c900899118aa050c67d85730e1e182c35787130e2209ec1ac8dc307fd04761e492508123288c5888b45166a1abc22d8b01152615cc98e816d132233bc62a8cfb27e62d640428dbb0c960d6418640619446350c030800b00762b6c2318b45162252d477f870f057e182c048839d074e0e9497e824f008e12bc5808573263a265c73f877d0efe0f340ea85c0812352d415f860b160215cc98e8991132e263c62a8e7f18961df43bf929f23e247ac14585c080c3350c0308a2281034bf49c883252bde5232030cadb00760e0c157800b00c202041ce92fd2bde0b2c1b5954681031c3c005860b00762d1403084411622116c5808573263a26444cb898f133633bc62a8e7f189620fc8f88b3514ee0c7475c91e923d607d2038c9190121018677f8383055e00ec36b808100c2025c0c580472cd61324247862680c31b5c157833d28b20084165851304b21a54228842704b9002e030813500e2002c03081f9002901c601d800b05ea0ca4184857105860fcc1a0835f0c1601c416c87472cfe39b44b287130e223154297812b0a6501c603082390037190424a817709c6134402d823309561c32005c0610036)) (q (ReplayFast.packedGroup 6 0x2ce3438a6a809b00ec0268008815b0c1c3a7874d09fa163c0f68f3700aa22940e98db2809b19040268ab881231c443b8806182e21862026c74501d500f6046800b00762c0c01e89a919be0a5c711908508b2296c0308440807b023401d8b030b0a2cdc4e98009001601345638091007a05344c88997131e2a546778c551afa2e6405680b303e22bc2059c7c108ae02cc3b18761091a016c2918150815b2a543e0858513a654ec6ae8807014607c429185e1209e2bc2048cac7160616144e9834f28162c4c4038161073a54ec02e8a950f860ac48189139259a26440518c5519f60bdc7d4805703b60efc5138a78809b023401d8b030b0a00243a2804d007a264405680b315e20244387818281671f043208053042e115c0ee8523091a15aca1080c304ea016a056c03b011a2c0c2c2803d133620fc4cc8951131e2e644cb8d7d13221f043a28b3713a60024320866b2a76047c05681bb04d61a5c029843d15e23fd4269809109ee023c98c85eb258a0efa056caaf00122b1c603814d152902466778fde809b1d14046803b16060024320866b0016502c5898091009a024e34c8d13088101363e187451606161459b89d30c8219ac0268991132e263c4cc8c55194e35944a88fa90a9e1364962843d254e1a340dd81db14f20b0418e8463051a07f2048caaf023e42147f2898f09ae2e640ce408d801645b2004c0091445016696281ef0bae4302004c00900160d3c644403380162caa004c009001600ec019805881072b3c2c28ad480b30afc5958e23160101365968e23160500ce56d8ac5001600245a28033296a265c5e78b3d08be06ec026805d05de36bc0f9404d80160024a5a82bf132233bc63b8b4500661514595898f189601c42c28b35132e39fc59e8bcf08be00c46228cfb18aa337c0268a93203e02ac1e8890100b20e9c1d28803050e0f3a02ccd2d088d0136005834f0706298c11d4033801600245a282bf132233bc63b899912a2337c0de807116562c4459a8b3d0bca4b14019400980122b1201ec7cf03fe37e408f8edd14b50026005834f268a00ec005803d069e01640268083160201745958a930ff60db459a8adb2062264467d8009132e35f462a8cef0b0a06fc52c8c7d03e206940568aee80b300f4005803b0e1e3bfc02c8083827a2c04041837f022242aa041c05d0f9e2cd45498adb133233944cb8d7d132233ec62a8cef03ce2d1435792d1165607c41a38aef02222962026c3830fed00f6005834f268a01c4005834f0076024c6a187fb06da2cd40de805d0f9e263c6258adb1526264467d8009133620fc6b28b9918aa19ac0488b2b162202344a39051009a00f45a286af090a06b44338083016d00f62f28009007a301c1d480b3034a067c234409380e2002c01d870f1dfe016456d8b350123017454981bd0f9e26644a88ce5132e35f473f899119f6315467780bd027a079c04984630122048ca32834714b1024e1fc8b1125a2024a05ec1bd1526006456d87cf1322265c4c78cef18aa39fc5cc8b35162202445a28fa920a24fcc35781d5155a2d941904093837a2cac1fc8aef168a3ea48288e4b0bca0ff202cc00b04e501360449307089e36d200dca81156e291c04480f0801708e49a1801b026a288c11c801b009a006c02c800b00f3148c31f8eb28017002c02c859f003601e405e80190126086205ecadb168a01e400580590b3e2cf45bc898f18962e641998aac80f3002c02c80790035024e157838300761b8c19f81b106a258ac6608d67113628ac66988e31112016c112815d0ad211dc8bf866880f31b2422b863b0f8204ac8fc4059817a0054005801b00b202f403c8ac501da1c8406581a30126142c21a81fa81db05b454040cb8dc651240d8965b027259bc64f87f4817b01e400d800b01961c8405e8d4302f63e9c1c582e68197288c03c80590036032c0b68a9281970ac417c8383059603dc289407980f2005400d804d00f2288a05ec63d0e421b8c151407980f208e2045c48f1bbd01e600d804d04722b6c00d805900e22d143238131296a47fc4c88997131e315467d8e7f179e312c4e88b11167a15cc94f86a32b3a01e4549901f07da1c3c0a387fd038a0db40a540798706350cb2d807880e300ec58040598036002c02c801904ce0cfc10c405980b2005400d804d1445016611c8059009a006a02ccadb158a00ec02c8b3d168a1a8c5bc898f18962e64588819308b617b440183e91559016600d863b00161b249a2860b007601640388c9f0fe6048408a8a9313a22c0458895470ae648044c8898f1336315467d8b99107e48f40658187027601ec8f78533096e0d62038c7fd053a2e0202cc383234a03dcac5405388ae4a8a00dc239003607e402c403787b649141ec401b803608e201ac6410f861b5c0ed93a30ee900be5c98069008a408200dc059001600bc1af835706820b0c184805301de0b9c01a89a9135626bc4ad88cf1c0a39fc41f801b057e0b643388d152b3a10f40dd8399068a00dc17382c306ae0be4188838b05c20d8401081e51ede105c202864b0e1e1914385403786be0c2470282d906ae0b9c467959d07320d141a08d15037619c421e895b278624cc461803b05ea118c3058037203e029405e828505260d840388331004207940b1822080e30c241e080f88037006c02c4037874a0a2c8f6877f0e26) (q (ReplayFast.packedGroup 6 0x2162eb84fb23c501a608c837504820dbc10940538076002c004800d015a01748b6834f057e013401e80070b0a1f344c88cef18ee26644a8898f1896265c73f8cdf2036014c2a280b70f9a265c73f901b0b0a26446778c77133620fc4cc895119f617a42f580690bd617a43e689971cfe406c2c2899119de31dc4cd883f133225445e78a9127c22414018808504c608bc065890709fa111a003c05d0f9a26446778c77133620fc4cc8ce5131e312c4cb8bcf1cfe337c57e8aff150e030c55c80bd20364fcc9f089050a462a840dd843d0f8a0ac40038ec3100e0e741d3809505ee13d4060837f079d001e3e285e10bd217ac2b583f50146030452681731b0e037c1ba8831000d00f68b682bf0f9a26446778c77133620fc4cc8951131e312c4cb8d7d19f62c0c59b8b3f152a16149f0803d0a8a01649628ec3100e05545ac83a3267608541df88a500c3289c0e840598b0a311467d8c5519de17a45ac81f1019e4cec0fb8901088d00f658187cd131e312c4cb8bcf28162c4c761959d007901360058009001a0d3c026874710862b0a026c00b00120d3c4218ac6807b16143e6899912a2263c6b2899119f63154677940b162647349628fa9267606dc030400d8012002c1a78fe1001900b639087050e0625cc2029096801b00340058009069e210c55a400d811a0024005803b007a00344d48cdf08b200b4711903101d6110417c8034805b2bf42078b7511b24ffc17c8a6b006a2a82006c03d011a0024320800b00760134006802d00b22b040a6805d2062263c5cc809107d611043438c0d1cb22aa2048d031133233945478ac10c82148c04882b10126123411987630405024e07a850914a9024681889971cfe27342c28aa9074646bc04885d721de39c202cc02d001a02340268585007a0024005834f00761abc7118991132e266466f90eb19de39fc4a8901b0126349c02c80b7900e0f3c96283a7074a13d412b40598d5e388c4cb8e7f203601744cd883f133233944c88c550b0a148c40185eb0bd201642f585e90bc203d45218211081a0f6c051959f06e9024e3578e23133225444c88cef19be16140148093235e201c1e792c514fe0e9c1d293f3050d024e3578e23132e39fc80d805d100602462f585e90bc2388c4cd883f131e2e644cb8d7d1cfe264462a85850a46024402cd68300b102463e08a7f05ba028c206856b0fba0402016c00b001a02340268585007a00241a7802d0f86014c4e68b0d28022b0494f8807056243ac1ce83a500ba2a3c8189139259a264466f80a319f60bdc0ed844114e608241e740538b0a0024005834f0d5e388c66f90eb00ba014c3578e23132e39fc80d899118aa02cc4cc89510b0a024440392c5074e0e9412b40918d5e388c4cb8e7f2036264462a80b3133620fc4cc895119f616142f5923f00d3033c401805986ea443a016c00b01d626444cb89991336337c62a8e7f12a220fc0168aa9280246ba016c5850012002c1a786af21d6017401680538bd213d41e7402da03602cc0168807258a0e9c1d2824a805b17aca85923f074602da006c08d009a161401e80090c82002c1a78745001a024c71189991336254441f816100ba014c01689cd151e1ffc56082b100d20164148836f07ae0f741ce80d5175604b4119848c80d31d3c3a68249100205ac3bb8f36805b388c4cc8951132233bc3a7874d0b0a00b438987110ee23cdc0858d27019500b6711899119de4b4401640538c821d14049805315824644158848f00d20e1c08a810f2b5e1fea029ce2313223154059899912a21d3c3a685850ffe014c389809080a7388c4c88c55016600b63ff88011c46266c41f899912a22644677874f0e9a16145ac8db9247603b2006c03d00161d3c3a68745011a01342c280090c820d3c0758991132e263c4cc899b005a33ec6be8b9912a220fc0068aa907460c1c8758a8f180e48f402881bb00a64a841fc8aeb087a13f4233846f1e6e1064003400d99de002c3a7874d011a1614004834f0d5e00344de80ad00ba29fc9f987ff10022d64076c1711a2102b6004800b050100363a7874d0b0a0e8c18390eb001a1c4c388877307b605c4014c4731375003618383a30d5e33bc3a7874d0e8a161433592d1066a02b43ff92c516b2088c6dc864b05ba06ec91d800d00a605c40578029150903ae711908508c100b601e800b0e9e1d34046804d0b0a00241a78991131e26644cd8c5519f6254441f802d15522c341d1830716ca4b1c8f490eb023248f4547402d93223154059899912a21d3c3a6808d0b0a00b438987110ee23cdc08580cb82e20b9430d40b38286271a016c6af133225444c78d65132233bc66f800b0e9a02342c2866b00120d3c96880b3154600b4a8592c7258a0ef48758a7f27e6016447f84488167264467786af25a2266c41f899912a2263c5cc874f0e9a16141d18307066a1ffc9628db90c960b7491d800d00b202bc124404d807a0234004864100160d3c01d8afd081e013455c80bd1542030c0a6805d16ea265c2918e7f01661c3c9428107091a016c07a85068167368c05984bc818727140de8af70f96179494f8991132e26644cd8cdf100e33bc67d8e7f12a220fc1e78161074a406c27a805d150e098c9f980cf03ed02f64e283a3060e31349ff8d2d0bd6265c4cd81611cfe20fc543901b016f01440148375234d) (ReplayFast.packedGroup 6 0xdc0b9860f21ce378a001c7cf133620fc4c78d651732312c4c88cfb18aa00a45998aab15223ea403a82db05ba5a0c91e81f7077e2c3c43a88a112f2289c2918049011a201c1d4804f0006074a046c5e109e5021e0058ba70012001c38d80fb0076003402e87cf0103263c6258081010b201c3a28182810317842f28af70a4612ac08440798012001c03bc71b0eae060a006c009000e3d8455a800700123d84a64803b00161dbc03b8ab9056a45b454d8ac1137e2b0c1839085293a1a744c8898f1332266c1118cef1896254441f81cf16b203fc03c8807258a1d440b8800c80f317a42f5809280ef001c004871b0eae19048d9806d89464082004c009144501a62eb91e6801300ec005844b158a01a4004807900d2002c595803b1602001c004872b162204c42f28b3d1a8601747f2844300da2bba034cac50016001c3b7803b16022cacaa38aad05de2b6c842898f18962e646b280751622002403b8b3d00d2527453b40778e561f04034853080eb179405a88071fca13641368899011d01c66e1807480db1b6c39584828007000c05c40698e561b7424140538f823fe2004c0091445013624680bf0ad501264cc8ce5132233ec62a8585011203c41a340338a460214036848c801b0c3c10a93ac80132b6c004800b00762c040068b2b1c462cf434e8b34801b2cd401d800b001a00245808b2b0b0a26644a892c519ca265c6be899119f6315467780070ede00cc4e88b3d0d3a01245ac804d152607c402b8aef077e389c53b8347020a2962026c00b132233bc01d800d00122c04003876f00662b145958b3d0d3a16145ac80490a4627444cc8951258a266c41f8997179e0ad407380e30772123404281f31d5a03fc18783d88093002c4c78c4b001a002401d80070ede2c045958b3d1d861a744e88585133225449628d65132233ec62a8cef162258bc2f18fa9009a2a4c02b83bf035602c4024404d8076002c003876f001a00240198991131e312c4cc895116562c042c28ac5167a3b0c6b2962f162231547d480a30d3a4b14158899b107e265c5e7804d100e19cc1ce81bb064a0c9c176404d856a2cf40038801009a0be49b881f2809b178c4e8858501fe06ac187807480672c040198b2b00ee421455440339322263c4cc899b18aa312c5cc8951107e2b145d38585258a274459a82ef2a8e2ab459e8fa9100e03fc1d48751293a0854048400995b62cd4038808d001a002c00487c3006640c402e82ad091e29b2019c00d011a01c400480330a46014a019c585001a002c4cc8951258a263c6b289971afa264467d8c5519de001c3b7803b01662c44562962f0a9e028c7d4843d00662a4c0f8805715de0efc3678a2714ee076c3b693fc806716144c88c55001a3ea44c78d65001600ecb1780a3158a0ac44cc8951258a266c41f8cef000e4e3c019838314ee0e741dc83bb0d6e0c740da805b1a561934577819926720b8c16540098b0a001c0268523001249f48428d7109762a7a004c04d0b0a001c3b78991132e263c4cc8cef18aa33ec6be8c4b1732254496289d105de551c5568ac5100e00243a28a931f52015c6d981f1077e06ec5778a2726fa29da026c66b000e1dbc02682ef206101362c2898f18962e646b28b1105de551c556854f100e135c0ce403385620e0c040400d95b62cd401d800b00660134006805d160240c44cd883f133225444cb8d7d132217943ff89d115262cf402cc69d00b1003659a80330bd217ac026803b0016178400685231602001c3b78069012a200c3e28585056a274459e869d1b4a31144c889971332266c21e8cef179e339441f856b010a028c0f98a591d5a2d6406d80ff07b2021c1874095800e1dbcaa38b350b0a01dc4c8898f133631545cc883f13a20bbc5568b3d01fe41640cd8fa901270154048c171117600da03bc5851b4a421455540698b0a0ad42f585e90bc2274459a880500d22cf43a9869d1b4a098c4cb899b179e20fc04281f300ee03fc17240858f8a36bc06081bb0f2e15aa03bc5851b4a266c41f80ff133225444c88c55045e248452c8ead257a0f6481181ab02523a72034c8050b0a17ac2f485e505de2ab459e90310ea6263c4cd8263173220fc07f82e500d2033403b80ba80d31614818899b107e03fc2f485eb045e248402a89751332254452c8ead257a408c38a8cf8809b2cd4006852300661784003800b0076013402e80710b0a40c44c88997131e33bc62a8d7d1732014c0148a932a8e2ab416e81f101462bbc25d840c80a7054c562404d800e0024562400daae600ca004cd43070633b408a917e800f001c00a800900160d3c421400780160d3c0048fe1001a0024005834f00760afc00389c1159e2b5456e8ad720522b642c28e231322265c4c790eb19de315467d8e7f179e312c02e8a831a2a4f0c01e8807048e09a4b418423033e069445088b7052a07443c283ab050d00f6711899119de4f0c4cb8bcf1a2a39fc67d8c550b0a17a42f582472d06067c052800f04c253ea003c00d057e0024005834f007602b402e87cd1322265c4c78cdf19de315473f8c4b18ee45b4026803d000e16140298b33151e5a0c0348807079e3b0c1d3808509ea098c1438375062a0dbc0c040698f9a264462a8cfb0b0a5a0c4cd883f132e39fc2f485eb100648f4034828b0a1e04dc0e2406984c601a417290ef0a5d)))) (q (q (ReplayFast.packedGroup 6 0xdfc00c87cf133225444c78b991896264467d800302f22cac02b85e5168a2c44003802f06fe00643e7899119f6263c6258b9913322544013800302f22cac02b85e1001233940148a930ffe2cd402c86af00060f1c59a803d16790166291801906fe1b5c22b840d0146459c0849089002e29641ae80dc80af2d1402ac0290032000c1e38aad14b22a4c1d491f31c223084121815f02d100ee15f8003078e2b045638a8115861d1c01e4027806e00bc003837f00321f3c4c88cfb18aa33bc0148003078e2afc5608ac715022ae452392110d5e091c803824302bd00260178003004e002419b8ac50073000c1c682af196a149441d4009804e2b140018007005e009c1bf81ff132233bc0148b2b05fa0f1c0bc8055152600ec00485e1007101561bf81ff165626644a8898f1aca3f6c5778b11155a179492380e080732bbc5a28e31166a01f452c400980122cd2013c027000600e41c68007005e0dfc0ff899119de1ff43878ac1157234ac55b405384a2000a013c00300720cdc0178025055e20ecb158d3917220f9c0298113004d014e16b961904510146a7f87d4809f000c7dc83050ff900e6003802f06fe07fc4c78039009300dca7f8d650fa901168b381088073001c017803700720dfc0148abf15862b045638a81157202ac55b403b8a4604bc279840b294500e6003802f0a4600dc1bf81ff132e35f417e8041087a46fa01bc48f00060df4093402f800e00bc1c493d9037900be092802f000e000c01b82a71f06406428f81b903320764128839f0b320afc387812f1b7617845548a552a662c3201bc02f000e00643e7898f1896359401993d9174e034c556880329e100be01781250067000c1be80f2805f00cc017851f000e0c2c29e821d073e026c29e4033805e006456287cf133225444c78c4b132e39fc001837d07f2001c1cf870f16563f9c65080d3100618643a294b5073a05940be402f87f200bc01992f5136a1f4a019c007158a265c73f8003073e094438794b503c500be0018337071a001c59b8af1165a49f44c78c4b01a60e7456390190e0233048c2826f1d950036adc817a80172f640014007800e08e2004cd2b15dd001e03f80038012001c017800d002a00ec0038009000600bc00680330016017401c818d037a1f3c4cd883f133225444c78d651896264467d8c550e362ad455c8abf150253fc55d807700e22b0c76180368073003431e871b030612ac3ad870b2c924784812878d182900de55c9683158626fc55d84a100d2178c36d8263204a07dc0cc8ec6805f00bc00a80070012000c017803300160174a648009000e1dbc01d8a9b05e62ad455c8abf210a263c6258b991aca36cc03a81bb157600dc561949d14ca1b7460840378eae014a019c63d0e3643ac24b806d1ea9000e0018015005f001c004871b006e00247958006800700240038003001a2ad400380090006003416a876f001600ec0228abf15820e9417989bf157200bc02e8a810f9e01dc4c889971332266c5618cef18aa33ec6be8951107e1a74b41803310022d6402b93e103ee0efc0aa8048806717944028058805f003455c82f30e3601cc561869d1b4a26444cb898f179e359401782f9063a0c7c5328a47015200cc25194ff09420f7c2868038805f00340398ac3073a1c6c40093e10376408401784a303061d6c9e8848d02b65304002402f855a1c6c810802f094602849e880e90f5e055a022c0070012000c006871b0ede002c02a80610102011402e8585053e266c41f899119f633bc5608a81137e1a7407f805116b2013a022c08100aa01842c280070012000c0058083063a0c7c006871b15822994523869d1b4a02a44cb898f008a128c03c8bcf1896178401988070c06027a041c585001a1f3c4cd883f133225444c78c4b132233bc15a8585158226fc34e80ff16b2020c7618807258a1d4418783d481070ab4a7f85230f8a3502040c0070012000c0068077158501e6251871b005e028407493d10f5e056472440738e361d5c32082530e0613a40174061800e0024001800d00162afa017d021008602843d9802e80ab001c0048003001a00ec55c400d8e3603ec0068037891e03f2006cce305624d241b28369091e0eec118805b008e12a40874003801600ec001808305e600ec0058003006e0e8c006403795421614553400d8016000c006858522d90036005800700121c6c07d803b000642ac17f903515f602042564003800e1dbc005803b001a01e400194c915722ad402e87cf133620fc4c78d651732312c4c88c5519de00a48b68a9b15822a04561807505b60b745da869d01fe3ea4b41819b039a00dc1df800f100e4cdc1a9852d0ea202bc154400380f200ec005800d00ba1f3c4c88cfb18aa33bc01480070ede000c5678ad515ae2a0c56c869d2676091c5ac9683033e0efc007933702be372a001c0790076002c006805d0f9e26644a8899119f631546778029000e1dbc5d380031002200ca9c83a50746507c5508aa92d064cec034869d27c207dc1df807300932284030400380162e9c00480070e3603ec03c800d00ba1f3c4cd883f132233ec62a8cef00521dbc043800300922aa453f869d1f5203fcb41804f877e4cdc23f8dc31b95012600480070e361f3c4cd883f131e35945cc8c4b0ede01d45da82dd0336021401bc5e90bd608b402a88791176) (ReplayFast.packedGroup 6 0x26644a8898f1732312c4c88cfb005e000a00fc00f003e52d400c8009000e16a41c48b0b00631f3c4cb8e7f00060704650402f958a01540bc401f803e006400486cb001e2a4c003800906fe1f3c01781990a46264467d87c10c760adc15d836d00f61ff464f80c5081a139c1638ac50816043a017c5230c76198c6198299193d007e3e080090d9618ec00d800f0032001c2d483890f9e263c62580d3073a007c0d782a10a36000c068813f193e197c1c8854121520d9c159401f886230ca00dc035001f001c004800f003e0dfc00d802f033200643e7899119f600240a282b6805f002400f863d0e42001c84b90250dc60bf4202952b0e0613b427585690a46011200fc003003b16a4064400f8e42000c365813f204a0dfc0cc800f003700dc540400f828a0a0a004c00f168a003c0048011158d003e00f8b350006003c1c68009003619bc00f8d6103320ab4028801d005d006e00f8009001e0ab40018d61003600beaf7803b1589006e00f8b350012000c00f80070d5e1a0ca5a802f037a1f2c4cb8e7f003500be00f8009001e1abc0018d610a460e349378199289e1ff43878eff0e7a36ec04e856d15d1007e0078031005e002400f8ac08063000c1c6821f001100be0048003001e35840cc82ad071a001c01795ef00762afc5238593007a00c4561403d8012003c156808a8077000c1d78654805f000c6b08199071a00bc00f8abf148e2b0c2c980319ee2029a00fc003075e0a9c00f402fa7224e3c0d49274801f00c459a86af0062003c0048007000600bc5629603037a1f2c4c88cef19f62a4c18b8040805f00c400180090d062b1401886af0076003c00480070006580c0de87cb1322265c4c78cef179e312c6b28c77005e2cf4b178d15014606ec9d7403b806200d60038b2a806300c45608011001100c601d80070012003c35780310022000c19683c7137e2a0455c82f31c4626446778cfb006a0c5ca308246806b1abc55c8e23133225444c78d651896265c5e7899118aa33bc17989bf05aa00d45ed8ac3087a1d1c0558d15156e0f4446f803d29fe2aec403803f04d20eb201ec5a70a462dea01acab9019a064401a8abb01c22ada01dc00900220492018c00722d9003e004800f15822cd4008c0310005003e003800f06fe1abc3e5899119de33ec008803b001a010201dc007001e00441bf86af0f96265c73f800900061a0ca5a801b958a000c195837d075e23e46b783f7050a3dc43bf4011800e003c1bf86af0f96264467d80090006004400d8031875e23e41588f090caa08cc0358117022a123c02d8b93008e191438184ed0141006e006946125f62ae2008c007001e0dfc35787cb13223154677800900060f1c8b6801118ee00dc1da8a4715022ae456190072786057a008c32b06fe4a5401a801b1571003e0088b35002200240018ac111f242a40074011824a0024003800306fa0ebc47c82b1215235bc32a800f00220be40068543222208da008c0070012000c47c90a9001e2cac6b786af16ea265c73f80111b1a2dd44c88cfb19de1abc020401180060ebc1be832b252a0fdca5a82851e260e7a007c0030a3e071c2a08429019100260188ac700622b040018009001e0ce4008838d0062001c09290ab15722adc51788ef01e1003e0188ac500622a6c01e8007006200645ba89910d5e33bc67d8d2700060f1c007946115020bcc123400f800e00c400c8b75001203344c8898f18962e643578cef19f6349c8b6803d133225444cb8d7d18aa000c1e3834315020bcc55c81f1048e2d64b418ab7033e069c010800f02be3ee46e5864b0e1e1ff4027839107e21b5c0bf803b044e0ea4086403d824a00c60188037168900c601b8b35006e00240018031007a00448b49535033201465778a2f160101066938003078e2a4ca0e8246807b000c1be8a770ffa1c3c5138a92806300dc0048003006200448b49535033249ac0bc4031806e002400c800716ea2644677898f18962cac00186af19f6349c01781790b0a0f1c5498247033e069c007815f1b96192c387839e805f000c1a1837d019a001c28f80d301b22bbc2d99312801300bc562802f158e00bc560802f153600247c6800716ea263c6b28441005e00c401e80511f1a2dd44cb8bcf08822994020937f1585010629186410f821ee428084ab08ba0b0420a8487008100f6017812480633e3400183c72836264455f8ac1137e2a045238e4f19de33ec2c98246805f00dc5a28037155a00dc59a802f006e002401882af00060df46a18097252647da018c0091f1a001c5ba898f189600bc157803700062cac069839d17221c04af791f7013200c42f090dd06b604ba018c98f1aca265c5e78a590b2600f401894f0807b1104a5a95d48063146c321873e805f002401b800306fa2a4c59a87fd0e1e194a013c1df04e23b2c0cb401f80060abc5c88f092c56007a004c03d158e001c01e8009005e0dfc3c58997179e39fc4c88c5519de009c0298abf0bd217ac15f837f157231dc5608a9b148e2b0c3a391730ce600c425a80a4801300f45638009007a015c0f58a9a80af00f4003802f06fe1e2c55f899912a2265c5e78e7f13223154677802700060e3455c82b503ce01a45608a9b148e1abc610805315861d1c7a9845f00621ff421781b2807b000c0138337005e00dc01c4027804e2b14013802f000e)) (q (ReplayFast.packedGroup 5 0xe7c3878c9f0242061408a8a9315de3f9c09d86bb00be38dc03d8bd70e9e08fc1e2815f083214da006c035001700dc5638009006e00640028001000e002c55c8abf14ca2a0463c8991133233ec4a8800d1ea2000c1b68c6f056e10d4106400d806e18f40668003078e00b455b8c1101c20b7c55d87630cfa19ec9cb85230099002e31e80030686002c23c86e3003d002e01b87210fea18f48558c110f9e265c6be8ab7157e13f40078699002e086c1bd8470800b0004004851f211e0024002800700022b1428f839f20d6327c2ce80d6800b000c00d8f5118de10e425190c4800300140008009000e00445634005800200240038003001600345ff944f064658ac2478ea50a42001427984e51e2a180c9cc9590801b001c00680010012004e56280118006009c47c400d800e002c1bf800100121c8431e80110046003455c87cf15022afc52380891322265c4cc8c551cfe33940098f5100060db4637843503d1004e53286bd150202244df863d0c8e00b455b874512ba13f4009814902de09040e24023802218f4001832b00461b8c81281af003d008e39087f50c7a0094007cf51000631bc1c783ef00ce128c03796490441002e004800f000200240928003093223e2000c001168a000401b8ac68003002400380010016008c5628003071a334401c82af07c60d94013c115193e0e7a011c003001600761c68f510011002e003800106fe002c7c687cf133225444c78b991896264467d801d0046009cab98023000e00041bf800b1f1a1f3c4c88cfb131e312c5cc899912a2007401d802780aa2c02011c035003b002c000800700120dfc7c687cf132233ec7a8803706da4842000c0090002003e001838d05361ff2000c0090006003c00e802300022a4a011c01d000e0c2c28f82050a790076007800b1f1a0024003801d296a14742d4830300610076007800b06923e3400480070006008c1c483030f9e265c73f80e5158a000c1be839f004e1c3c24487451941003e004800700061c8431e800f003a032421b82e90e0a3d7c28f8064803b0024001823d000e1b2418580330415003e0048003003a00240018f5102ea31ba005c009000e000c007838d001606c49ee8ea1005600bca5a803d013a010c8108abf156e1c3c02f403d8536012a017c003071a4f7400d83950139003e003800f037a00f401f916d2ae600ba01fc03d000e003c0de801900120e6c3e7898f158a515c004839b000e000c09f851f01ae327a01ec007001e06f400c800900361f3c024898e803f018c7a8401b8c7a1c840018e99027e0322007c007001e006c00f837f005e00ee2f0800902662b12017c0190f9e) (q (ReplayFast.packedGroup 3 0x467a8002800300045118001006e0052000c00900020014003800b158a000c19c81c90e6a0e7a005c003003a001600380050012004c0018721006e18f47a88c6f071e0502002c00b168a002c562800306fa00340028007001e002c00c800100120f1c1cf8c9f030a04544e88a9314ee2c04225813b0d7a31e403d899117ae33ec15d81a102be378a007c00b158a00040018009001e0084371800d0686002c00c8005000e0df49a28179073e161464f87cf030a04544c88d93027633ec03d8a930576066411583e704c9003e0058ac5000600140bc837d0032001c85587cf13223154014800d03ce002c0008009078e) (ReplayFast.packedGroup 0 0x18e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h81 h97 h110 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 (R u61 Z3226 61) 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z979,Z3981,Z979,Z979⟩,Z1639,(R Z2429 u127 127)⟩,⟨⟨Z428,Z3436,Z428,Z428⟩,⟨(R u71 Z1156 71),(R Z4049 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1835,Z2628⟩,⟨⟨Z574,Z3644,Z574,Z574⟩,⟨Z1379,(R Z4118 u53 53),Z1379,Z1379⟩,Z2034,Z2742⟩,⟨⟨Z772,Z3826,Z772,Z772⟩,Z1513,Z2233,Z2882⟩⟩,⟨⟨⟨Z187,(R Z3313 u127 127),Z187,Z187⟩,⟨Z998,(R Z3997 u45 45),Z998,Z998⟩,(R Z1715 u33 33),Z2468⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3500,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1202,Z4066,Z1202,Z1202⟩,(R u97 Z1884 97),Z2651⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,⟨Z1395,(R Z4136 u45 45),Z1395,Z1395⟩,(R u121 Z2102 121),Z2784⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,Z1540,Z2255,Z2906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4015,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,⟨Z1297,(R Z4083 u29 29),Z1297,Z1297⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1417,Z4155,Z1417,Z1417⟩,(R (R Z2168 u110 110) u122 122),Z2804⟩,⟨⟨Z902,Z3913,Z902,Z902⟩,(R Z1584 u127 127),Z2271,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1797 u67 67),(R Z2588 u122 122)⟩,⟨⟨Z553,Z3610,Z553,Z553⟩,⟨(R Z1347 u59 59),(R Z4100 u62 62),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨(R u71 Z732 71),Z3783,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2217,Z2844⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z3949,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1617,Z2382,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3301,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z984,Z3985,Z984,Z984⟩,(R u97 (R u65 Z1676 65) 97),(R Z2434 u127 127)⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨Z1170,Z4053,Z1170,Z1170⟩,Z1841,Z2639⟩,⟨⟨Z578,Z3652,Z578,Z578⟩,⟨Z1383,(R Z4123 u45 45),Z1383,Z1383⟩,Z2045,(R Z2750 u125 125)⟩,⟨⟨Z781,Z3830,Z781,Z781⟩,Z1518,Z2237,Z2887⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4001,Z1002,Z1002⟩,(R u97 Z1721 97),Z2479⟩,⟨⟨Z480,Z3508,Z480,Z480⟩,⟨Z1212,Z4070,Z1212,Z1212⟩,Z1892,Z2655⟩,⟨⟨(R u6 Z650 6),Z3712,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1405,Z4141,Z1405,Z1405⟩,Z2130,Z2788⟩,⟨⟨Z866,Z3883,Z866,Z866⟩,(R u63 Z1552 63),Z2259,Z2910⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3357,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z4019,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1769 u33 33),Z2560⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3570,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1312,(R Z4087 u29 29),Z1312,Z1312⟩,(R u70 Z1950 70),Z2676⟩,⟨⟨(R u7 Z703 7),Z3758,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,(R (R Z4160 u53 53) u62 62),Z1421,Z1421⟩,Z2177,Z2812⟩,⟨⟨Z909,(R Z3921 u45 45),Z909,Z909⟩,Z1589,Z2313,Z3052⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3410,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4036,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1821,(R Z2593 u122 122)⟩,⟨⟨Z557,Z3616,Z557,Z557⟩,⟨Z1365,Z4105,Z1365,Z1365⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨Z746,Z3789,Z746,Z746⟩,(R Z1479 u125 125),Z2221,(R Z2856 u127 127)⟩,⟨⟨Z952,Z3957,Z952,Z952⟩,Z1623,(R u63 Z2390 63),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z3989,Z988,Z988⟩,(R u97 (R u65 Z1684 65) 97),Z2444⟩,⟨⟨Z446,Z3472,Z446,Z446⟩,⟨Z1178,Z4057,Z1178,Z1178⟩,Z1847,Z2643⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨Z1387,(R Z4127 u53 53),Z1387,Z1387⟩,Z2054,Z2765⟩,⟨⟨Z789,Z3859,Z789,Z789⟩,Z1523,Z2241,Z2892⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3323,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1039,(R Z4005 u53 53),Z1039,Z1039⟩,(R u97 Z1727 97),(R Z2483 u110 110)⟩,⟨⟨Z487,Z3514,Z487,Z487⟩,⟨(R u121 Z1255 121),Z4074,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1918 6),Z2659⟩,⟨⟨(R u70 Z664 70),Z3718,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1409,(R Z4145 u62 62),Z1409,Z1409⟩,(R (R Z2140 u41 41) u58 58),Z2793⟩,⟨⟨Z886,Z3895,Z886,Z886⟩,Z1562,Z2263,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3375,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),(R Z4023 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u97 Z1775 97),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z529,Z3577,Z529,Z529⟩,⟨(R Z1320 u122 122),Z4092,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1967 7),Z2680⟩,⟨⟨(R u71 Z717 71),Z3762,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1426,(R (R Z2193 u41 41) u59 59),(R u63 Z2823 63)⟩,⟨⟨Z919,(R Z3929 u53 53),Z919,Z919⟩,Z1601,(R (R Z2326 u110 110) u125 125),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3417,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4040,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1825,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z561,Z3620,Z561,Z561⟩,⟨Z1371,Z4109,Z1371,Z1371⟩,Z2011,Z2696⟩,⟨⟨Z755,Z3810,Z755,Z755⟩,Z1493,Z2225,Z2862⟩,⟨⟨Z963,Z3965,Z963,Z963⟩,Z1629,(R Z2404 u45 45),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3309,Z161,Z161⟩,⟨Z992,Z3993,Z992,Z992⟩,Z1704,(R Z2460 u64 64)⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨Z1194,(R Z4061 u62 62),Z1194,Z1194⟩,Z1851,Z2647⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3689,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1391,(R Z4132 u45 45),Z1391,Z1391⟩,Z2062,Z2780⟩,⟨⟨Z845,Z3863,Z845,Z845⟩,Z1532,Z2251,Z2899⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3333,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4009,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1736,(R Z2487 u110 110)⟩,⟨⟨Z496,Z3547,Z496,Z496⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4079 u29 29),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1924 6),Z2663⟩,⟨⟨(R u70 Z676 70),Z3724,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1413,Z4150,Z1413,Z1413⟩,Z2158,Z2800⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3905,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1571,Z2267,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3382,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),(R Z4027 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u97 Z1783 97),Z2579⟩,⟨⟨Z548,Z3599,Z548,Z548⟩,⟨Z1339,Z4096,Z1339,Z1339⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2200,Z2835⟩,⟨⟨Z931,Z3940,Z931,Z931⟩,(R Z1610 u64 64),Z2342,Z3085⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3427,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1150 71),Z4044,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z566,Z3637,Z566,Z566⟩,⟨Z1375,(R Z4114 u45 45),Z1375,Z1375⟩,Z2023,Z2729⟩,⟨⟨Z763,Z3820,Z763,Z763⟩,Z1509,Z2229,Z2875⟩,⟨⟨Z975,Z3973,Z975,Z975⟩,Z1635,Z2413,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 (R u61 Z3227 61) 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z3982,Z980,Z980⟩,(R u97 (R u65 Z1670 65) 97),(R Z2431 u127 127)⟩,⟨⟨Z431,Z3437,Z431,Z431⟩,⟨Z1158,Z4050,Z1158,Z1158⟩,Z1836,Z2629⟩,⟨⟨Z575,Z3645,Z575,Z575⟩,⟨Z1380,Z4119,Z1380,Z1380⟩,Z2038,(R Z2747 u125 125)⟩,⟨⟨Z775,Z3827,Z775,Z775⟩,Z1514,Z2234,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z3314 u127 127),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z999,(R Z3998 u45 45),Z999,Z999⟩,(R Z1716 u33 33),Z2469⟩,⟨⟨Z474,Z3501,Z474,Z474⟩,⟨Z1204,Z4067,Z1204,Z1204⟩,Z1886,Z2652⟩,⟨⟨(R u6 Z644 6),Z3707,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1402,(R Z4137 u45 45),Z1402,Z1402⟩,(R u121 (R u97 Z2104 97) 121),Z2785⟩,⟨⟨Z858,Z3880,Z858,Z858⟩,(R u63 Z1541 63),Z2256,Z2907⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4016,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z519,Z3566,Z519,Z519⟩,⟨Z1298,(R Z4084 u29 29),Z1298,Z1298⟩,(R u70 Z1941 70),Z2673⟩,⟨⟨(R u7 Z695 7),Z3750,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1418,(R Z4156 u62 62),Z1418,Z1418⟩,(R (R Z2169 u110 110) u122 122),Z2805⟩,⟨⟨Z903,Z3915,Z903,Z903⟩,(R Z1585 u127 127),Z2273,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3390,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u7 Z1118 7),Z4033,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,(R Z2589 u122 122)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,⟨Z1353,Z4102,Z1353,Z1353⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,(R Z1476 u125 125),Z2218,Z2845⟩,⟨⟨(R (R Z948 u67 67) u81 81),(R Z3951 u29 29),(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1620,Z2387,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3302,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z985,Z3986,Z985,Z985⟩,(R u97 (R u65 Z1679 65) 97),Z2435⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨Z1172,(R Z4054 u45 45),Z1172,Z1172⟩,Z1842,Z2640⟩,⟨⟨Z579,Z3653,Z579,Z579⟩,⟨Z1384,Z4124,Z1384,Z1384⟩,Z2048,(R Z2751 u125 125)⟩,⟨⟨Z784,Z3831,Z784,Z784⟩,Z1519,Z2238,Z2888⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4002,Z1003,Z1003⟩,(R u97 Z1722 97),Z2480⟩,⟨⟨Z481,Z3509,Z481,Z481⟩,⟨Z1213,Z4071,Z1213,Z1213⟩,(R u97 Z1895 97),Z2656⟩,⟨⟨(R u6 Z651 6),Z3713,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1406,(R Z4142 u53 53),Z1406,Z1406⟩,Z2132,Z2790⟩,⟨⟨Z868,Z3884,Z868,Z868⟩,(R u63 Z1553 63),Z2260,Z2911⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3359,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1772 u33 33),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3572,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨(R Z1317 u122 122),(R (R Z4088 u29 29) u62 62),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1952 u110 110),Z2677⟩,⟨⟨(R u7 Z704 7),Z3759,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1422,Z4162,Z1422,Z1422⟩,Z2179,Z2813⟩,⟨⟨Z911,Z3923,Z911,Z911⟩,Z1590,Z2317,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3412,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4037,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1822,Z2594⟩,⟨⟨Z558,Z3617,Z558,Z558⟩,⟨Z1368,Z4106,Z1368,Z1368⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨Z749,Z3791,Z749,Z749⟩,(R Z1480 u125 125),Z2222,(R Z2857 u127 127)⟩,⟨⟨Z954,Z3959,Z954,Z954⟩,Z1626,(R u63 Z2392 63),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z3990,Z989,Z989⟩,(R u97 (R u65 Z1685 65) 97),Z2450⟩,⟨⟨Z459,Z3473,Z459,Z459⟩,⟨Z1181,(R Z4058 u53 53),Z1181,Z1181⟩,Z1848,Z2644⟩,⟨⟨Z610,Z3660,Z610,Z610⟩,⟨Z1388,Z4128,Z1388,Z1388⟩,Z2059,Z2766⟩,⟨⟨Z790,Z3860,Z790,Z790⟩,Z1525,Z2242,Z2894⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1045,(R Z4006 u53 53),Z1045,Z1045⟩,Z1730,(R Z2484 u110 110)⟩,⟨⟨Z490,Z3515,Z490,Z490⟩,⟨(R (R Z1263 u73 73) u81 81),(R Z4075 u62 62),(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,(R u6 Z1920 6),Z2660⟩,⟨⟨(R u70 Z667 70),Z3719,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1410,Z4147,Z1410,Z1410⟩,(R (R Z2141 u41 41) u58 58),Z2794⟩,⟨⟨Z889,Z3899,Z889,Z889⟩,Z1563,Z2264,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3376,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,(R Z2567 u58 58)⟩,⟨⟨Z532,Z3578,Z532,Z532⟩,⟨(R Z1321 u122 122),(R Z4093 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),Z2681⟩,⟨⟨(R u71 Z720 71),Z3763,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,(R (R Z2194 u41 41) u59 59),(R u63 Z2824 63)⟩,⟨⟨Z921,Z3931,Z921,Z921⟩,Z1604,(R (R Z2327 u110 110) u125 125),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3422,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4041,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z562,Z3632,Z562,Z562⟩,⟨Z1372,Z4110,Z1372,Z1372⟩,Z2016,Z2697⟩,⟨⟨Z758,Z3811,Z758,Z758⟩,(R (R Z1505 u29 29) u62 62),Z2226,Z2863⟩,⟨⟨Z967,Z3967,Z967,Z967⟩,Z1630,Z2409,Z3199⟩⟩⟩,⟨⟨⟨⟨Z162,Z3310,Z162,Z162⟩,⟨Z993,Z3994,Z993,Z993⟩,Z1705,(R Z2461 u64 64)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3495,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1196,(R Z4063 u29 29),Z1196,Z1196⟩,(R (R (R (R Z1878 u5 5) u33 33) u45 45) u53 53),Z2648⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3690,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1392,(R Z4133 u45 45),Z1392,Z1392⟩,(R u121 Z2093 121),Z2781⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,Z1533,Z2252,Z2901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3335,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4010,Z1057,Z1057⟩,(R Z1745 u66 66),(R u121 Z2516 121)⟩,⟨⟨Z500,Z3550,Z500,Z500⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4080 u29 29),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1925 6),Z2664⟩,⟨⟨(R Z682 u110 110),Z3743,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1414,(R Z4151 u62 62),Z1414,Z1414⟩,(R (R Z2164 u110 110) u122 122),Z2801⟩,⟨⟨Z898,Z3907,Z898,Z898⟩,Z1572,Z2268,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3384,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u97 Z1784 97),Z2580⟩,⟨⟨Z550,Z3602,Z550,Z550⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4097 u53 53),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1988 71),Z2685⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2203,Z2836⟩,⟨⟨Z933,Z3943,Z933,Z933⟩,(R Z1612 u64 64),(R (R Z2352 u45 45) u62 62),Z3086⟩⟩,⟨⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4045,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,Z2625⟩,⟨⟨Z568,Z3639,Z568,Z568⟩,⟨Z1376,Z4115,Z1376,Z1376⟩,Z2025,Z2730⟩,⟨⟨Z766,Z3823,Z766,Z766⟩,Z1510,Z2230,Z2878⟩,⟨⟨Z976,(R Z3975 u62 62),Z976,Z976⟩,Z1636,Z2415,(R (R Z3208 u110 110) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u63 Z3231 63),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z981,Z3983,Z981,Z981⟩,(R u97 (R u65 Z1673 65) 97),(R Z2432 u127 127)⟩,⟨⟨Z433,Z3439,Z433,Z433⟩,⟨Z1163,Z4051,Z1163,Z1163⟩,Z1837,Z2630⟩,⟨⟨Z576,Z3647,Z576,Z576⟩,⟨Z1381,Z4120,Z1381,Z1381⟩,Z2042,(R Z2748 u125 125)⟩,⟨⟨Z777,Z3828,Z777,Z777⟩,Z1516,Z2235,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z3315 u127 127),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1000,Z3999,Z1000,Z1000⟩,(R Z1718 u33 33),Z2470⟩,⟨⟨Z477,Z3505,Z477,Z477⟩,⟨Z1207,(R Z4068 u45 45),Z1207,Z1207⟩,(R u97 Z1889 97),Z2653⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1403,(R (R Z4138 u45 45) u62 62),Z1403,Z1403⟩,(R u121 (R u97 Z2107 97) 121),Z2786⟩,⟨⟨Z860,Z3881,Z860,Z860⟩,(R u63 Z1543 63),Z2257,Z2908⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z4017,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3568,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1300,(R (R Z4085 u29 29) u53 53),Z1300,Z1300⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1419,(R Z4158 u53 53),Z1419,Z1419⟩,Z2170,Z2806⟩,⟨⟨Z905,Z3917,Z905,Z905⟩,(R Z1586 u127 127),Z2274,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z315,Z3403,Z315,Z315⟩,⟨(R u7 Z1120 7),(R Z4034 u29 29),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,(R Z2591 u122 122)⟩,⟨⟨Z555,Z3614,Z555,Z555⟩,⟨Z1360,Z4103,Z1360,Z1360⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,(R Z1477 u125 125),Z2219,(R Z2853 u127 127)⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z3953,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1621,(R u63 Z2388 63),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3303,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,(R Z3987 u29 29),Z986,Z986⟩,(R u97 (R u65 Z1681 65) 97),Z2437⟩,⟨⟨Z442,Z3470,Z442,Z442⟩,⟨Z1174,Z4055,Z1174,Z1174⟩,Z1845,Z2641⟩,⟨⟨Z580,Z3654,Z580,Z580⟩,⟨Z1385,Z4125,Z1385,Z1385⟩,Z2049,(R Z2752 u125 125)⟩,⟨⟨Z786,Z3854,Z786,Z786⟩,Z1520,Z2239,Z2890⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,(R u97 Z1724 97),Z2481⟩,⟨⟨Z484,Z3510,Z484,Z484⟩,⟨(R u121 Z1246 121),(R Z4072 u53 53),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1902 u69 69),Z2657⟩,⟨⟨(R u6 Z653 6),Z3715,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1407,Z4143,Z1407,Z1407⟩,Z2135,Z2791⟩,⟨⟨Z882,Z3885,Z882,Z882⟩,(R Z1555 u29 29),Z2261,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3372,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u97 Z1773 97),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z527,Z3574,Z527,Z527⟩,⟨(R Z1318 u122 122),Z4090,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,Z2678⟩,⟨⟨(R u7 Z706 7),Z3760,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1423,(R Z4163 u62 62),Z1423,Z1423⟩,Z2188,(R u63 Z2814 63)⟩,⟨⟨Z913,Z3925,Z913,Z913⟩,Z1592,(R (R Z2323 u110 110) u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3413,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4038,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1823,Z2604⟩,⟨⟨Z559,Z3618,Z559,Z559⟩,⟨Z1369,Z4107,Z1369,Z1369⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨Z751,Z3792,Z751,Z751⟩,Z1481,Z2223,(R Z2858 u127 127)⟩,⟨⟨Z957,(R Z3961 u45 45),Z957,Z957⟩,Z1627,(R u63 Z2399 63),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3307,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z3991,Z990,Z990⟩,(R u97 Z1687 97),(R Z2456 u64 64)⟩,⟨⟨Z460,Z3486,Z460,Z460⟩,⟨Z1184,Z4059,Z1184,Z1184⟩,Z1849,Z2645⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,⟨Z1389,Z4129,Z1389,Z1389⟩,Z2060,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2243,Z2896⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4007,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1731,(R Z2485 u110 110)⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,⟨Z1269,(R Z4077 u29 29),Z1269,Z1269⟩,(R u6 Z1921 6),Z2661⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1411,(R Z4148 u53 53),Z1411,Z1411⟩,(R (R Z2142 u41 41) u58 58),Z2796⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3900,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1565,Z2265,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3378,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2568⟩,⟨⟨Z537,Z3579,Z537,Z537⟩,⟨Z1322,Z4094,Z1322,Z1322⟩,(R u7 Z1976 7),Z2682⟩,⟨⟨(R u71 Z721 71),Z3764,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R Z2195 u59 59),(R Z2829 u53 53)⟩,⟨⟨Z924,Z3933,Z924,Z924⟩,Z1608,(R Z2328 u125 125),Z3083⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4042,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z564,Z3633,Z564,Z564⟩,⟨Z1373,(R Z4111 u62 62),Z1373,Z1373⟩,Z2019,Z2698⟩,⟨⟨Z760,Z3816,Z760,Z760⟩,(R (R Z1506 u29 29) u62 62),Z2227,Z2866⟩,⟨⟨Z973,(R Z3969 u53 53),Z973,Z973⟩,Z1633,Z2410,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z3311 u127 127),Z163,Z163⟩,⟨Z994,Z3995,Z994,Z994⟩,Z1707,Z2466⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3496,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1198,Z4064,Z1198,Z1198⟩,(R u97 Z1879 97),Z2649⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3691,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,⟨Z1393,(R Z4134 u45 45),Z1393,Z1393⟩,(R u121 Z2096 121),Z2782⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1534,Z2253,Z2902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3337,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),(R Z4011 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨Z506,Z3551,Z506,Z506⟩,⟨(R (R Z1294 u25 25) u58 58),(R (R Z4081 u29 29) u45 45),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1926,Z2665⟩,⟨⟨Z686,Z3745,Z686,Z686⟩,⟨Z1415,(R Z4153 u53 53),Z1415,Z1415⟩,(R (R Z2166 u110 110) u122 122),Z2802⟩,⟨⟨Z899,Z3909,Z899,Z899⟩,(R Z1582 u127 127),Z2269,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,(R u97 Z1786 97),Z2583⟩,⟨⟨Z551,Z3603,Z551,Z551⟩,⟨(R (R Z1345 u25 25) u59 59),Z4098,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2214,Z2838⟩,⟨⟨Z942,Z3945,Z942,Z942⟩,(R Z1613 u64 64),(R (R Z2353 u45 45) u62 62),Z3088⟩⟩,⟨⟨⟨Z424,Z3433,Z424,Z424⟩,⟨(R u71 Z1153 71),(R Z4046 u62 62),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1833,Z2626⟩,⟨⟨Z569,Z3641,Z569,Z569⟩,⟨Z1377,Z4116,Z1377,Z1377⟩,Z2028,Z2733⟩,⟨⟨Z768,Z3824,Z768,Z768⟩,Z1511,Z2231,(R Z2880 u64 64)⟩,⟨⟨Z977,Z3979,Z977,Z977⟩,Z1637,Z2419,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z982,Z3984,Z982,Z982⟩,(R u97 (R u65 Z1675 65) 97),(R Z2433 u127 127)⟩,⟨⟨Z434,Z3441,Z434,Z434⟩,⟨Z1168,Z4052,Z1168,Z1168⟩,Z1839,Z2638⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,⟨Z1382,(R Z4121 u62 62),Z1382,Z1382⟩,Z2043,Z2749⟩,⟨⟨Z778,Z3829,Z778,Z778⟩,Z1517,Z2236,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3317,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1001,Z4000,Z1001,Z1001⟩,(R u97 Z1720 97),Z2471⟩,⟨⟨Z478,Z3506,Z478,Z478⟩,⟨Z1210,Z4069,Z1210,Z1210⟩,(R u97 Z1890 97),Z2654⟩,⟨⟨(R u6 Z648 6),Z3710,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1404,Z4140,Z1404,Z1404⟩,Z2117,Z2787⟩,⟨⟨Z863,Z3882,Z863,Z863⟩,(R u63 Z1544 63),Z2258,Z2909⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3353,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u6 Z1077 6),(R Z4018 u29 29),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1768 u33 33),Z2541⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3569,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1303,(R Z4086 u29 29),Z1303,Z1303⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u7 Z701 7),Z3757,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1420,(R Z4159 u53 53),Z1420,Z1420⟩,Z2175,(R u63 Z2811 63)⟩,⟨⟨Z907,Z3919,Z907,Z907⟩,Z1587,Z2275,(R Z3050 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3405,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),Z4035,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1820,(R Z2592 u122 122)⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,⟨Z1362,(R Z4104 u45 45),Z1362,Z1362⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨Z745,Z3787,Z745,Z745⟩,(R Z1478 u125 125),Z2220,(R Z2854 u127 127)⟩,⟨⟨Z951,Z3955,Z951,Z951⟩,Z1622,Z2389,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3304,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,(R Z3988 u29 29),Z987,Z987⟩,(R u97 (R u65 Z1682 65) 97),Z2439⟩,⟨⟨Z443,Z3471,Z443,Z443⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,Z1846,Z2642⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3656,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1386,Z4126,Z1386,Z1386⟩,Z2051,Z2753⟩,⟨⟨Z787,Z3858,Z787,Z787⟩,Z1522,Z2240,Z2891⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3321,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z4004,Z1034,Z1034⟩,(R u97 Z1725 97),(R Z2482 u110 110)⟩,⟨⟨Z486,Z3512,Z486,Z486⟩,⟨(R u121 Z1249 121),Z4073,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1905,Z2658⟩,⟨⟨(R u70 Z661 70),Z3716,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1408,Z4144,Z1408,Z1408⟩,(R (R Z2138 u41 41) u58 58),Z2792⟩,⟨⟨Z884,Z3886,Z884,Z884⟩,Z1561,Z2262,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3373,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1093 70),Z4022,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u97 Z1774 97),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z528,Z3575,Z528,Z528⟩,⟨(R Z1319 u122 122),Z4091,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1965 7),Z2679⟩,⟨⟨(R u71 Z714 71),Z3761,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1425,(R Z4165 u62 62),Z1425,Z1425⟩,(R (R Z2191 u41 41) u59 59),(R u63 Z2815 63)⟩,⟨⟨Z916,Z3927,Z916,Z916⟩,Z1595,(R (R Z2325 u110 110) u125 125),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3415,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4039 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1824,Z2613⟩,⟨⟨Z560,Z3619,Z560,Z560⟩,⟨Z1370,(R Z4108 u53 53),Z1370,Z1370⟩,Z2005,Z2695⟩,⟨⟨Z752,Z3799,Z752,Z752⟩,Z1492,Z2224,Z2859⟩,⟨⟨Z958,Z3963,Z958,Z958⟩,Z1628,(R u63 Z2401 63),Z3103⟩⟩⟩,⟨⟨⟨⟨Z141,Z3308,Z141,Z141⟩,⟨Z991,Z3992,Z991,Z991⟩,Z1693,(R Z2458 u64 64)⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨Z1186,Z4060,Z1186,Z1186⟩,Z1850,Z2646⟩,⟨⟨Z622,Z3675,Z622,Z622⟩,⟨Z1390,(R Z4130 u62 62),Z1390,Z1390⟩,Z2061,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3862,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1528,Z2250,Z2897⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3331,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4008,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1733,Z2486⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4078 u29 29),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1923 6),Z2662⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1412,Z4149,Z1412,Z1412⟩,(R Z2143 u58 58),Z2797⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3903,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1566,Z2266,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3380,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2571⟩,⟨⟨Z538,Z3598,Z538,Z538⟩,⟨Z1330,Z4095,Z1330,Z1330⟩,(R u7 Z1977 7),Z2683⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,(R (R Z2196 u41 41) u59 59),Z2833⟩,⟨⟨Z929,(R Z3935 u62 62),Z929,Z929⟩,(R Z1609 u64 64),Z2340,Z3084⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),(R Z4043 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,(R Z2619 u59 59)⟩,⟨⟨Z565,Z3635,Z565,Z565⟩,⟨Z1374,Z4113,Z1374,Z1374⟩,Z2022,Z2699⟩,⟨⟨Z761,Z3817,Z761,Z761⟩,Z1508,Z2228,Z2869⟩,⟨⟨Z974,Z3971,Z974,Z974⟩,Z1634,Z2412,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z164,(R Z3312 u127 127),Z164,Z164⟩,⟨Z996,Z3996,Z996,Z996⟩,Z1710,Z2467⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3498,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1200,Z4065,Z1200,Z1200⟩,(R u97 Z1883 97),Z2650⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3692,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1394,(R (R Z4135 u45 45) u53 53),Z1394,Z1394⟩,(R u121 (R u97 Z2098 97) 121),Z2783⟩,⟨⟨Z854,Z3868,Z854,Z854⟩,Z1539,Z2254,Z2905⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),(R Z4012 u62 62),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨(R Z1295 u58 58),(R Z4082 u29 29),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2666⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1416,Z4154,Z1416,Z1416⟩,(R Z2167 u122 122),Z2803⟩,⟨⟨Z900,(R Z3911 u29 29),Z900,Z900⟩,(R Z1583 u127 127),Z2270,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,(R Z4030 u62 62),Z1110,Z1110⟩,Z1789,Z2586⟩,⟨⟨Z552,Z3608,Z552,Z552⟩,⟨(R (R Z1346 u25 25) u59 59),Z4099,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨(R u71 Z730 71),Z3782,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2215,Z2839⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z3947,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1616,(R (R Z2354 u45 45) u62 62),Z3095⟩⟩,⟨⟨⟨Z425,Z3434,Z425,Z425⟩,⟨(R u71 Z1155 71),Z4048,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1834,Z2627⟩,⟨⟨Z570,Z3642,Z570,Z570⟩,⟨Z1378,Z4117,Z1378,Z1378⟩,Z2033,Z2736⟩,⟨⟨Z771,Z3825,Z771,Z771⟩,Z1512,Z2232,(R Z2881 u64 64)⟩,⟨⟨Z978,Z3980,Z978,Z978⟩,Z1638,Z2421,(R u63 (R u61 Z3225 61) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
