import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2455142 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203773485263) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 11584834534455804051482) (lf 120960574963908)) (node (node (lf 1302663) (lf 1720445434923434078) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 704519) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69823350956079) (lf 139103053766813)) (node (node (lf 711652314142883974) (lf 3227941) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783085) (lf 105564391079976) (lf 106114751783085) (lf 106114751783085)) (lf 13356277955) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3408215) (lf 2214846491) (lf 2214846491)) (node (lf 135802102669463) (lf 16912449608) (lf 135802102669463) (lf 135802102669463)) (lf 7315497035) (lf 61030076801067))) (node (node (node (lf 1089541) (lf 1071986469257216176) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 10201636888) (lf 56628540153895) (lf 56628540153895)) (lf 846779546229620890) (lf 5839069209)) (node (node (lf 1204243) (lf 1729453183866961984) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 10200743953) (lf 3288703019) (lf 3288703019)) (lf 140200686117047) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3211569) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 12080300084) (lf 3691405347) (lf 3691405347)) (lf 97926090784102505085681668) (lf 61029942616163)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (node (lf 35737953558569) (lf 17046683734) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 1941613))) (node (node (node (lf 1368199) (lf 16712130791) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 1089622) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 68723570810909) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 1187926) (lf 15906250925) (lf 15906250925)) (lf 1581121) (lf 14899970208)) (node (node (lf 120407194837147) (lf 3359035) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 128655075131446) (lf 33538661834773) (lf 33538661834773)) (lf 56630687948871) (lf 9076843046387410583718)) (node (node (lf 12953329817) (lf 3391851) (lf 12953329817) (lf 12953329817)) (node (lf 94300641436780481776779288) (lf 136355146301546) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 8781650092566125297862) (lf 130307900350637))) (node (node (node (lf 1286277) (lf 70926889492541) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 10200743943) (lf 128104984289447) (lf 128104984289447)) (lf 139101174472861) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 3195157) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 100065759117336) (lf 11879702699) (lf 11879702699)) (lf 106115557171377) (lf 15772459235)) (node (node (lf 6241394717) (lf 3391811) (lf 6241394717) (lf 6241394717)) (node (lf 828761849185206420) (lf 116561118134336) (lf 828761849185206420) (lf 828761849185206420)) (lf 113813212455107) (lf 136904835916005)) (node (node (lf 15235080355) (lf 3539315) (lf 15235080355) (lf 15235080355)) (lf 136901614280857) (lf 14295916739) (lf 69826438324271)))) (node (node (node (node (lf 548899) (lf 9372022478413690945710) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (lf 105016045559979) (lf 990909030104334484)) (node (node (lf 1695903) (lf 140204310388927) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 15301640199) (lf 102815948431523) (lf 102815948431523)) (lf 69823216705591) (lf 16980353229)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 12953460911) (lf 119858042454056) (lf 12953460911) (lf 12953460911)) (lf 13624729795) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (node (lf 135801968320663) (lf 125358553464916) (lf 135801968320663) (lf 135801968320663)) (lf 14027432139) (lf 13355929156955920744490))) (node (node (node (lf 565253) (lf 811091) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 12080685108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 68723839311931) (lf 8120868889)) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 12080021521) (lf 3288703013) (lf 3288703013)) (lf 105015911309471) (lf 14967070879)) (node (node (lf 828750302635278472) (lf 3391797) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282405043) (lf 128654940913716) (lf 12282405043) (lf 12282405043)) (lf 125908377182403) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (lf 7449731143) (lf 68726792478797))) (node (node (node (lf 79791760533807327459983364) (lf 16577781943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 15301910628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557187757) (lf 122610379350219)) (node (node (lf 46732801155093) (lf 3260685) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96716463925156082222497824) (lf 1859683)) (node (node (lf 102815008776339) (lf 3522875) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 126457663250566) (lf 66527500755045)) (node (node (lf 2885984291) (lf 3195245) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297269) (lf 139654620758136) (lf 136901614297269) (lf 136901614297269)) (lf 1712333) (lf 15906676941))) (node (node (node (lf 1679517) (lf 1711438235534327868) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 12080021511) (lf 128105521160357) (lf 128105521160357)) (lf 9298023808194401697964) (lf 68725718556749)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 116558433779736) (lf 11745452199) (lf 11745452199)) (lf 7121298999747529801888) (lf 15504007363)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 31339772796951) (lf 126456722931776) (lf 31339772796951) (lf 31339772796951)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 55528088969251) (lf 3424633) (lf 55528088969251) (lf 55528088969251)) (lf 136901614182553) (lf 1744981) (lf 16040943847)))) (node (node (node (node (lf 1597573) (lf 16040927409) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3244417) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399583387) (lf 52232641470535)) (node (node (lf 139273) (lf 140204243271870) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 69823216672799) (lf 9298154428528259072156)) (node (node (lf 2214797335) (lf 3424553) (lf 2214797335) (lf 2214797335)) (node (lf 12953460905) (lf 136350717116456) (lf 12953460905) (lf 12953460905)) (lf 15235375299) (lf 130307766132901)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (node (lf 9076626847213796245654) (lf 138552693194836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027432133) (lf 131407411962027))) (node (node (node (lf 1613957) (lf 2023651) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 12483338298) (lf 127004935774371) (lf 127004935774371)) (lf 68723570860077) (lf 52233044189267)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 12482723857) (lf 7315234853) (lf 7315234853)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 32437539397651) (lf 3522869) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (lf 1026937276495052932) (lf 13208364209916567142438)) (node (node (lf 10625473221738958618640) (lf 3359079) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 66524816023605) (lf 128658162139236) (lf 66524816023605) (lf 66524816023605)) (lf 14966989007) (lf 13429720636300764741676))) (node (node (node (lf 368657) (lf 136905775456441) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 103916399665309) (lf 122610245066907)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 16643981329) (lf 4228259887) (lf 4228259887)) (lf 96718788228421268019740704) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 3309885) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (lf 1663051) (lf 66527500754985)) (node (node (lf 3422904355) (lf 3309935) (lf 3422904355) (lf 3422904355)) (lf 101717107875993) (lf 5704933443) (lf 139104127590605))) (node (node (node (lf 385041) (lf 16980345020) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 12482723847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9298023808193998979228) (lf 14832853205)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 869299194036617376) (lf 8634112179769926238370)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835947558) (lf 139650862661696) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314800843) (lf 16712016041)) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 9150418326558640242840) (lf 6241820741) (lf 17114718439)))) (node (node (node (node (lf 1335443) (lf 15906513073) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 1187845) (lf 30239321546787) (lf 30239321546787)) (lf 102816351084699) (lf 5839167561)) (node (node (lf 1187977) (lf 70927023841401) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 16912449543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691405471) (lf 52232909938719)) (node (node (lf 84122774184073) (lf 3195179) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (lf 55531042021443) (lf 1044961022799544484)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558581) (lf 15435874390) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 1071986469458690218))) (node (node (node (lf 319495) (lf 1859763) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 1089608) (lf 100617059360931) (lf 100617059360931)) (lf 68723839311925) (lf 52232909905995)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 1187912) (lf 12684992683) (lf 12684992683)) (lf 9371810785588751548574) (lf 14966988961)) (node (node (lf 10404224882845128286226) (lf 3473719) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 12214517814) (lf 12550824083) (lf 12550824083)) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 12953329823) (lf 3506535) (lf 12953329823) (lf 12953329823)) (node (lf 35737953443865) (lf 128658296356966) (lf 35737953443865) (lf 35737953443865)) (lf 16040714443) (lf 15906726093))) (node (node (node (lf 368669) (lf 136905708339384) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 16912523388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557138605) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 17046683665) (lf 7449468971) (lf 7449468971)) (lf 106115691421857) (lf 7181459523)) (node (node (lf 1946378261) (lf 3408193) (lf 1946378261) (lf 1946378261)) (node (lf 101716973625493) (lf 136351925076026) (lf 101716973625493) (lf 101716973625493)) (lf 58829979607107) (lf 57731139051561)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 106115288703129) (lf 5839151123) (lf 69826438324327))) (node (node (node (lf 647199) (lf 2089087) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 589831) (lf 58827831877675) (lf 58827831877675)) (lf 69823350956091) (lf 121510733455565)) (node (node (lf 87421443301523) (lf 3293473) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 139648178307096) (lf 35737416622121) (lf 35737416622121)) (lf 5570601027) (lf 59930162520101)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579116744491030) (lf 15301640264) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1053962173398212802) (lf 61030211084363)) (node (node (lf 95119098552483) (lf 3416479) (lf 95119098552483) (lf 95119098552483)) (lf 34638710399019) (lf 121510330785989) (lf 17114718383))))) (node (node (node (node (node (lf 286727) (lf 140203773485231) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 11584834534455803985946) (lf 990909030104334484)) (node (node (lf 1433735) (lf 1720445434923434046) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 1106006) (lf 96218878664867) (lf 96218878664867)) (lf 69823350956063) (lf 14832804045)) (node (node (lf 819738705199775878) (lf 3309861) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879702701) (lf 11274879016) (lf 11879702701) (lf 11879702701)) (lf 13624713411) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3424599) (lf 2214846487) (lf 2214846487)) (node (lf 105015642742935) (lf 17046683720) (lf 105015642742935) (lf 105015642742935)) (lf 6241755205) (lf 61030076604459))) (node (node (node (lf 73733) (lf 130857723101360) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 11274616837) (lf 56628540137507) (lf 56628540137507)) (lf 855786745484361882) (lf 8120885273)) (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 10201735192) (lf 3020251173) (lf 3020251173)) (lf 140200686117039) (lf 12913148743045081579550)) (node (node (lf 720660063086346376) (lf 3260721) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 119858847760436) (lf 3691405331) (lf 3691405331)) (lf 97926681079912863791333380) (lf 57731273482279)) (node (node (lf 12819095703) (lf 3260771) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558553) (lf 125358956118106) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 68726792478821))) (node (node (node (lf 1630343) (lf 16712130743) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 14630469637) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 95507501207548606221221916) (lf 12765561280206010400794)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 14630469649) (lf 12684992677) (lf 12684992677)) (lf 35738356260913) (lf 122060556337312)) (node (node (lf 102814874558611) (lf 3391803) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 127007486173379) (lf 9076870068535266164902)) (node (node (lf 7084274890716363292816) (lf 3441003) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719541) (lf 138554169589866) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 139104127639757))) (node (node (node (lf 1417349) (lf 68726792364093) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 10201653272) (lf 128105521160359) (lf 128105521160359)) (lf 139100905971885) (lf 68725718605909)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 106115557171361) (lf 15369789635)) (node (node (lf 4093878293) (lf 3457347) (lf 4093878293) (lf 4093878293)) (node (lf 846776247694688404) (lf 12885606464) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410416455883) (lf 128108608659625)) (node (node (lf 8338730055520019054755) (lf 3252619) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115288604825) (lf 14295916691) (lf 69826438291535)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040960233) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 3506559) (lf 125906229502117) (lf 125906229502117)) (lf 105016045559963) (lf 120960574849172)) (node (node (lf 1695919) (lf 140204310257855) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 15301927012) (lf 129204227498147) (lf 129204227498147)) (lf 69823216705583) (lf 16980353181)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 125355600674856) (lf 106114751766697) (lf 106114751766697)) (lf 14161600707) (lf 130307497681093)) (node (node (lf 4228112411) (lf 3342681) (lf 4228112411) (lf 4228112411)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13758980293) (lf 13355938164155175485482))) (node (node (node (lf 1122437) (lf 811059) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 12214255621) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 33539064504365) (lf 8120770585)) (node (node (lf 1812127763) (lf 3227907) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 12080783412) (lf 4094042157) (lf 4094042157)) (lf 140200551866551) (lf 17114587343)) (node (node (lf 828750302635262088) (lf 3424565) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550840499) (lf 136351522422836) (lf 12550840499) (lf 12550840499)) (lf 125908377247941) (lf 13208364209916567371846)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 68726792478765))) (node (node (node (lf 684626317392527492) (lf 1144050661371723958) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 106115557187741) (lf 122610379350171)) (node (node (lf 46732801187861) (lf 3293453) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 96718788228421268288241712) (lf 6913040483)) (node (node (lf 120407194820755) (lf 3178813) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 12482838586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (node (lf 106115288719529) (lf 139654889193596) (lf 106115288719529) (lf 106115288719529)) (lf 1728595) (lf 15906676909))) (node (node (node (lf 1679533) (lf 1711436585126035516) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 12080701492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808194401697948) (lf 68725718556701)) (node (node (lf 30238247673875) (lf 3162395) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 10201251864) (lf 12819226795) (lf 12819226795)) (lf 869299194305118384) (lf 15504007331)) (node (node (lf 10537361557) (lf 3408201) (lf 10537361557) (lf 10537361557)) (node (lf 31339772698647) (lf 128655746220096) (lf 31339772698647) (lf 31339772698647)) (lf 129207314784459) (lf 16712016101)) (node (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 7084382990303170461848) (lf 51132995625029) (lf 17114718443)))) (node (node (node (node (lf 1204359) (lf 16040730801) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1105925) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911276715) (lf 52232641470487)) (node (node (lf 270353) (lf 140204243140798) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 15704580202) (lf 129205167055019) (lf 129205167055019)) (lf 96111964126363120197550110) (lf 1826911)) (node (node (lf 2214797333) (lf 3457321) (lf 2214797333) (lf 2214797333)) (node (lf 7084346957107568115856) (lf 138549740404776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8338874188302428700867) (lf 128108474179749)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832771277) (lf 131407411765419))) (node (node (node (lf 1105927) (lf 2023635) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 12885426181) (lf 100617059377319) (lf 100617059377319)) (lf 68723570860061) (lf 52233044189259)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 12885426193) (lf 7315365933) (lf 7315365933)) (lf 140200551833759) (lf 1144036915530023070)) (node (node (lf 50031738724379) (lf 3359031) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388643) (lf 105565330604086) (lf 12282388643) (lf 12282388643)) (lf 8412670172895966150788) (lf 13208364209366475784230)) (node (node (lf 10805829789) (lf 3408231) (lf 10805829789) (lf 10805829789)) (node (lf 31339638497305) (lf 136354743648356) (lf 31339638497305) (lf 31339638497305)) (lf 16040730831) (lf 13429788191944845393964))) (node (node (node (lf 630801) (lf 16712122600) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 16643981317) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139100906021045) (lf 122610245001371)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 16644186232) (lf 7449485359) (lf 7449485359)) (lf 96718788228420168508112928) (lf 7181492323)) (node (node (lf 981871590655615122) (lf 3277119) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 6644129827) (lf 3342703) (lf 6644129827) (lf 6644129827)) (lf 136901614297257) (lf 5704933395) (lf 139104127590573))) (node (node (node (lf 647185) (lf 139104060407996) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 12483354682) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1564735) (lf 14832853197)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 869298094524989600) (lf 1876069)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947542) (lf 14227767368) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129207314768067) (lf 1117020816129425576)) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 9150449853405433495704) (lf 6241820693) (lf 16040911055)))) (node (node (node (node (lf 1597587) (lf 15638077617) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 1089553) (lf 56627600613411) (lf 56627600613411)) (lf 855787295844221098) (lf 8120885333)) (node (node (lf 1319057) (lf 70927023841345) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 16912539772) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200686117051) (lf 69825364451407)) (node (node (lf 88520954929289) (lf 3244331) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 105565196386356) (lf 3557187619) (lf 3557187619)) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 14966595743) (lf 3277151) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813353) (lf 15704342614) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 1071986469458493610))) (node (node (node (lf 581639) (lf 1728691) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 14227767301) (lf 127005338427555) (lf 127005338427555)) (lf 68723839311917) (lf 52232909905947)) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 14227767313) (lf 15906218155) (lf 15906218155)) (lf 9371810785588751483038) (lf 14832771233)) (node (node (lf 10404368998033204142098) (lf 3522871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6863008549520194945170) (lf 119858981978166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 56630151028807) (lf 9076870068535266394310)) (node (node (lf 106113677893785) (lf 3539303) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524816023593) (lf 136354877866086) (lf 66524816023593) (lf 66524816023593)) (lf 14966972615) (lf 15906726061))) (node (node (node (lf 630813) (lf 16712007864) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 17046683653) (lf 97318121824421) (lf 97318121824421)) (lf 106115557138589) (lf 990912328639266970)) (node (node (lf 99516339658901) (lf 3490067) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 17046839422) (lf 4228243495) (lf 4228243495)) (lf 106115691389105) (lf 7181459491)) (node (node (lf 4093878299) (lf 3440961) (lf 4093878299) (lf 4093878299)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (lf 12175256455500821782594) (lf 66527500509225)) (node (node (lf 15235063971) (lf 3424627) (lf 15235063971) (lf 15235063971)) (lf 136902151184565) (lf 6107586627) (lf 61030076833871))) (node (node (node (lf 9961593105864873607174) (lf 70927023726687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 1105992) (lf 58827831894059) (lf 58827831894059)) (lf 35738356211759) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 3359011) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 98967321215016) (lf 35737416605737) (lf 35737416605737)) (lf 5033746499) (lf 59930430971941)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (node (lf 135802505339063) (lf 15435874376) (lf 135802505339063) (lf 135802505339063)) (lf 1679437) (lf 61030211084331)) (node (node (lf 99517145063587) (lf 3441021) (lf 99517145063587) (lf 99517145063587)) (lf 34638710399003) (lf 121510330785941) (lf 140203773485287))))) (node (node (node (node (node (lf 286739) (lf 140203773452495) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 3408255) (lf 99517413531813) (lf 99517413531813)) (lf 11584825526706189451290) (lf 120960574963860)) (node (node (lf 1695879) (lf 1720445434923302974) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 34638576148527) (lf 16980353237)) (node (node (lf 819742003801809030) (lf 3162407) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106114751783081) (lf 116559507521576) (lf 106114751783081) (lf 106114751783081)) (lf 14161584323) (lf 13134568226422339960868)) (node (node (lf 4228128799) (lf 3473751) (lf 4228128799) (lf 4228128799)) (node (lf 135802505322663) (lf 14227783764) (lf 135802505322663) (lf 135802505322663)) (lf 7315497029) (lf 13355938164705535475786))) (node (node (node (lf 172037) (lf 130857454665904) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 11275378728) (lf 56628540203047) (lf 56628540203047)) (lf 1548349) (lf 8120868937)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 140200686117023) (lf 14967070927)) (node (node (lf 828750302635278484) (lf 3309873) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840803) (lf 125356405981236) (lf 3959840803) (lf 3959840803)) (lf 117111747289283) (lf 61029942616103)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023607) (lf 126458467762266) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 59930565189709))) (node (node (node (lf 1122313) (lf 17114783975) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 14630821978) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 95509714830349899919622172) (lf 12765570287405265141786)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 14630920282) (lf 15906218149) (lf 15906218149)) (lf 70922862583865) (lf 14899871904)) (node (node (lf 120407060603027) (lf 3440955) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 138550679928886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 113263053914246) (lf 9076870067985174806694)) (node (node (lf 1335331) (lf 3457387) (lf 1335331) (lf 1335331)) (node (lf 101717107974313) (lf 139653681234026) (lf 101717107974313) (lf 101717107974313)) (lf 14027448525) (lf 139104127639725))) (node (node (node (lf 1679493) (lf 1711438235534458972) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 11274616839) (lf 128104447402121) (lf 128104447402121)) (lf 139100905971869) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 105563317338136) (lf 12819243183) (lf 12819243183)) (lf 106115557105825) (lf 15369789603)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163456660) (lf 119859653066816) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 16712016103)) (node (node (lf 1351717) (lf 3375481) (lf 1351717) (lf 1351717)) (lf 136902151184553) (lf 14698569923) (lf 69826438291503)))) (node (node (node (node (lf 1204357) (lf 16040960209) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3539327) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399648939) (lf 6376054807)) (node (node (lf 927837191354318982) (lf 140203773386943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 69823216705567) (lf 139103053717709)) (node (node (lf 13745439023113) (lf 3375401) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686313) (lf 126455112319016) (lf 11879686313) (lf 11879686313)) (lf 15235342531) (lf 125909316706469)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 9076653869361651925158) (lf 128657088397396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832738507) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 679987) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 12214902838) (lf 96218610196643) (lf 96218610196643)) (lf 33539064504349) (lf 1549285556453179416)) (node (node (lf 5570224147) (lf 3260675) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 12214255633) (lf 7315267629) (lf 7315267629)) (lf 140200551866543) (lf 17114587295)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 138550545711156) (lf 12148170915) (lf 12148170915)) (lf 954875284410613892) (lf 13208364209916567371814)) (node (node (lf 35736342749209) (lf 3506533) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953542185) (lf 139652607492186) (lf 35737953542185) (lf 35737953542185)) (lf 14027448523) (lf 68726792429645))) (node (node (node (lf 756683911430455428) (lf 2039929) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472891) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 3326221) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 96718788228421268288241696) (lf 7181475939)) (node (node (lf 120409073901723) (lf 3195197) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 116560715481146) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 4899512329) (lf 57731273498665)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 106115288719513) (lf 5839167571) (lf 16980484301))) (node (node (node (lf 918828892453732484) (lf 16980476124) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 12214255623) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9298023808194401632412) (lf 12839352759550854397980)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 869299194305118368) (lf 15772442819)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 34638307680295) (lf 136352327729216) (lf 34638307680295) (lf 34638307680295)) (lf 120410416439491) (lf 15638241449)) (node (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 9150449853405433594024) (lf 51132995624981) (lf 16040943823)))) (node (node (node (node (lf 1335431) (lf 15906709713) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1089543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911276699) (lf 47834326425623)) (node (node (lf 401425) (lf 140203706269886) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 16643981319) (lf 129205167022243) (lf 129205167022243)) (lf 106115691405495) (lf 52232909938767)) (node (node (lf 3825410069) (lf 3522857) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (lf 1613893) (lf 1062977070778040516)) (node (node (lf 10805829787) (lf 3178845) (lf 10805829787) (lf 10805829787)) (node (lf 9076653868811560468630) (lf 14630469718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906513101) (lf 129207851638955))) (node (node (node (lf 73735) (lf 2023603) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 12885991488) (lf 127005338443943) (lf 127005338443943)) (lf 35738221977645) (lf 52233044189211)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12886089792) (lf 11879686315) (lf 11879686315)) (lf 7084410014100092207262) (lf 14967087313)) (node (node (lf 50031738740763) (lf 3408183) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282388627) (lf 12214403126) (lf 12282388627) (lf 12282388627)) (lf 1026937276964839556) (lf 135805726957799)) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (lf 13893198023) (lf 15906726117))) (node (node (node (lf 368645) (lf 136905708339384) (lf 368645) (lf 368645)) (node (lf 89464347826474012186542088) (lf 16644087928) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139100906021037) (lf 999920078253867210)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 16912449553) (lf 3154468903) (lf 3154468903)) (lf 106115691421881) (lf 6913024067)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (lf 50033081278531) (lf 66527500738633)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136901614297241) (lf 6107619411) (lf 9298226494919463764140))) (node (node (node (lf 253959) (lf 139104060407996) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 12885426183) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356244535) (lf 16980353243)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 136349643374616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1597507) (lf 59930430972003)) (node (node (lf 14832378013) (lf 3293515) (lf 14832378013) (lf 14832378013)) (node (lf 11437233557518980268054) (lf 704584) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 981897982156300482) (lf 1925227)) (node (node (lf 88253503491431971867082756) (lf 3375485) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9150449853405299277976) (lf 51132995510293) (lf 16040911023)))) (node (node (node (node (lf 1597603) (lf 130857723298000) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 1187973) (lf 30239724216359) (lf 30239724216359)) (lf 855787295844221082) (lf 5839167513)) (node (node (lf 1450129) (lf 70927023808577) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 17046683655) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691372719) (lf 69825364451359)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187603) (lf 12080185396) (lf 3557187603) (lf 3557187603)) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813337) (lf 16643981398) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 1062978719843958954))) (node (node (node (lf 1122439) (lf 135255098540210) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 14228168788) (lf 127005875298467) (lf 127005875298467)) (lf 68723839311901) (lf 12765570287955625001034)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 9371810785588483047582) (lf 14899970256)) (node (node (lf 87421711769747) (lf 3178809) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (lf 56630687899719) (lf 9076870068535266394278)) (node (node (lf 10805813401) (lf 3178857) (lf 10805813401) (lf 10805813401)) (node (lf 66524816023577) (lf 138553901154406) (lf 66524816023577) (lf 66524816023577)) (lf 16040714439) (lf 139104127639781))) (node (node (node (lf 630829) (lf 2072701) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 17046741118) (lf 101716168335525) (lf 101716168335525)) (lf 139101174472885) (lf 999919527894007962)) (node (node (lf 117108525703317) (lf 3522835) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 92369177608216) (lf 7449468967) (lf 7449468967)) (lf 106115691389089) (lf 106993846205060452603936802)) (node (node (lf 6241361947) (lf 3522881) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571364) (lf 139650460008506) (lf 846777897163571364) (lf 846777897163571364)) (lf 12175328513094859710530) (lf 13282196222757367775272)) (node (node (lf 11476983971) (lf 3473779) (lf 11476983971) (lf 11476983971)) (lf 101716973658265) (lf 6107586579) (lf 61030076833839))) (node (node (node (lf 1302673) (lf 70927023726655) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 14227767303) (lf 58827831861283) (lf 58827831861283)) (lf 35738356211743) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 3457315) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215841098488869093392) (lf 100066832859176) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6644392003) (lf 13134568226422340206660)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107859607) (lf 15704342600) (lf 101717107859607) (lf 101717107859607)) (lf 5167996997) (lf 59930565173323)) (node (node (lf 125905424130211) (lf 3473789) (lf 125905424130211) (lf 125905424130211)) (lf 34638576050203) (lf 117112149942421) (lf 131407411994831))))) (node (node (node (node (node (lf 548883) (lf 140203773452463) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 3441023) (lf 125905692598437) (lf 125905692598437)) (lf 11584834533905444192282) (lf 117112082825364)) (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 34638576148511) (lf 14832803997)) (node (node (lf 819742003734659206) (lf 3211559) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879702697) (lf 11274993704) (lf 11879702697) (lf 11879702697)) (lf 15235326147) (lf 130307766132963)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (node (lf 135802505322647) (lf 119860995244116) (lf 135802505322647) (lf 135802505322647)) (lf 7315628109) (lf 13355938164705535475754))) (node (node (node (lf 303109) (lf 129757943038128) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 12080021509) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738222026805) (lf 5704851481)) (node (node (lf 3422724115) (lf 3195139) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 11275477032) (lf 7315234859) (lf 7315234859)) (lf 105015911309487) (lf 17114587355)) (node (node (lf 828746454143238280) (lf 3375413) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (lf 125907840311491) (lf 61029808365607)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (node (lf 31339772715033) (lf 128657491050586) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 59930565189677))) (node (node (node (lf 40134926082057) (lf 17114783927) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 15301640197) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557187765) (lf 122610379350227)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 35738221944865) (lf 14765654176)) (node (node (lf 120409073885339) (lf 3506491) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 139650191573046) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 126457193447558) (lf 1908841)) (node (node (lf 2617548835) (lf 3178861) (lf 2617548835) (lf 2617548835)) (node (lf 101717107974297) (lf 138555109113976) (lf 101717107974297) (lf 101717107974297)) (lf 1712335) (lf 16980484325))) (node (node (node (lf 1417373) (lf 1711438235534458940) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 11275395112) (lf 101716705222821) (lf 101716705222821)) (lf 7084401006900703232156) (lf 68725718605853)) (node (node (lf 7822230220957683957892) (lf 3227927) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 10201137176) (lf 16040468655) (lf 16040468655)) (lf 106115288670369) (lf 15772475619)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 15638257833)) (node (node (lf 29139809902627) (lf 3408249) (lf 29139809902627) (lf 29139809902627)) (lf 136902151184537) (lf 14698569875) (lf 13503516619794991923246)))) (node (node (node (node (lf 1335429) (lf 16040927441) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3178881) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399648923) (lf 5839052823)) (node (node (lf 1187857) (lf 140204243271902) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 69823216672815) (lf 139103053717661)) (node (node (lf 1677910037) (lf 3408169) (lf 1677910037) (lf 1677910037)) (node (lf 12953460909) (lf 128654135607336) (lf 12953460909) (lf 12953460909)) (lf 14161633475) (lf 130307766132933)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906480331) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 203416228479026) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 12482723845) (lf 100616656707747) (lf 100616656707747)) (lf 68723570860085) (lf 1794139)) (node (node (lf 5570256915) (lf 3293443) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 12215001142) (lf 4094009381) (lf 4094009381)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 32437673631771) (lf 3506485) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (lf 1026932878448541828) (lf 13208337187768711561254)) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953542169) (lf 126459138850916) (lf 35737953542169) (lf 35737953542169)) (lf 14027448519) (lf 68726792429613))) (node (node (node (lf 237585) (lf 1693423836756508728) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 15704342533) (lf 57727649128485) (lf 57727649128485)) (lf 103916399665325) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 3162383) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 15704342545) (lf 3288719399) (lf 3288719399)) (lf 96718788228421268288176160) (lf 6778806339)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447603) (lf 12482953274) (lf 103916265447603) (lf 103916265447603)) (lf 99135754491495030974873608) (lf 66527500755017)) (node (node (lf 3422871587) (lf 3285391) (lf 3422871587) (lf 3422871587)) (lf 136902151184567) (lf 6107603027) (lf 16980484269))) (node (node (node (lf 253969) (lf 16980476092) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 12214919222) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9298010295745849426076) (lf 12839492372788570325020)) (node (node (lf 30238650343447) (lf 3244315) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 869299194305052832) (lf 15772442787)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (lf 9150449853405433594008) (lf 46734814781461) (lf 16040943791)))) (node (node (node (node (lf 1597575) (lf 15906709681) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1106053) (lf 1368103) (lf 1368103)) (lf 105015911211163) (lf 12617996332616565440534)) (node (node (lf 663569) (lf 1148553160883421374) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 16644104312) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691405487) (lf 69825364451415)) (node (node (lf 84626873552489231146975240) (lf 3162411) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (lf 55530236715075) (lf 1062977070778040484)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (node (lf 1515577) (lf 15301640278) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 1071986469458690250))) (node (node (node (lf 188423) (lf 1859795) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 589829) (lf 127005875314855) (lf 127005875314855)) (lf 35738221977629) (lf 51133398278171)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 589841) (lf 11611234469) (lf 11611234469)) (lf 9371810785588751548590) (lf 14967087265)) (node (node (lf 50031738707987) (lf 3424567) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 116560447045686) (lf 12550824099) (lf 12550824099)) (lf 1630279) (lf 135805324288167)) (node (node (lf 10805829785) (lf 3457383) (lf 10805829785) (lf 10805829785)) (node (lf 66524279119897) (lf 139653278580836) (lf 66524279119897) (lf 66524279119897)) (lf 14966972619) (lf 16980484331))) (node (node (node (lf 630789) (lf 16712122552) (lf 630789) (lf 630789)) (node (lf 89464347826477860678582280) (lf 16912449541) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139100906021021) (lf 999920078253867162)) (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 106115691421873) (lf 6913024035)) (node (node (lf 2214830107) (lf 3375425) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 128655343566906) (lf 103916265447573) (lf 103916265447573)) (lf 58829979639883) (lf 66527500738601)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 106115288703145) (lf 5839151171) (lf 1957999))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 12886007872) (lf 1400875) (lf 1400875)) (lf 35738356244511) (lf 14832853149)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 5033730115) (lf 57731139264549)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835849238) (lf 14630469704) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 88255274378863047984037892) (lf 3391869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1531963) (lf 12544200348022960848916) (lf 17114718415)))) (node (node (node (node (lf 873787397950718084) (lf 130857723297968) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 10200743941) (lf 56628003282983) (lf 56628003282983)) (lf 855787295844155546) (lf 8120885321)) (node (node (lf 1712273) (lf 70926889590849) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 106115691372703) (lf 69825364418639)) (node (node (lf 88520954912905) (lf 3178801) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959873587) (lf 116560312827956) (lf 3959873587) (lf 3959873587)) (lf 55531042086981) (lf 1892455)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136309) (lf 16912449622) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 1071985919098699946))) (node (node (node (lf 1237127) (lf 17114800375) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 704517) (lf 127005875364007) (lf 127005875364007)) (lf 68723570810925) (lf 12765570287955625000986)) (node (node (lf 7748434236364146507923) (lf 3178761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 704529) (lf 12685025453) (lf 12685025453)) (lf 9371806279240076607646) (lf 122060556337312)) (node (node (lf 102815008792731) (lf 3211577) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 126456051843126) (lf 33538661834789) (lf 33538661834789)) (lf 56630687883331) (lf 8781695141208057757862)) (node (node (lf 12953329821) (lf 3359083) (lf 12953329821) (lf 12953329821)) (node (lf 66524279021593) (lf 139653412798566) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 130307900350669))) (node (node (node (lf 9887797121271134814212) (lf 70926889492573) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 1105937) (lf 128104447402149) (lf 128104447402149)) (lf 139101174472877) (lf 1810525)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 98966247473176) (lf 7449600047) (lf 7449600047)) (lf 106115691323553) (lf 15504023779)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163571348) (lf 12885491776) (lf 846777897163571348) (lf 846777897163571348)) (lf 12175328519692063703115) (lf 15638257893)) (node (node (lf 12013854883) (lf 3506547) (lf 12013854883) (lf 12013854883)) (lf 136901614280873) (lf 14698586323) (lf 69826438324303))) (node (node (node (lf 1695889) (lf 69826438225983) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 14228185172) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823350956087) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 3178789) (lf 100615985488019) (lf 100615985488019)) (node (lf 11215908654132681342992) (lf 102265856147496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 97322144410151951708749891) (lf 13134568226422340206628)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 135802102669479) (lf 16643981384) (lf 135802102669479) (lf 135802102669479)) (lf 6241755211) (lf 59930565173291)) (node (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 11584834534455804051498) (lf 121510330671253) (lf 131407411994799))))))
set_option maxRecDepth 524288 in
private def p2455142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15642a98bf69aab321c37f497193e225c2235c5030b1614ca234c46b00ce11a21bec1d706fa0d826a9c5df0cad32be6a88c8b0f9a32ba6a8c87110de1a3c5f74a018d961b345dd87e9178122f643489f5117a28045f44cef8b9233ba6a7c23704e5322e2308c8a9a9b16542c887149a971fd411d873c9a930f2c1c64d479a8e1a243e8886c9a8f32d46a14d45837e1a2c3604d4390da21bc3458c8a9a8330c42ba4d3f8b3601b434587d49a7b165c2964d3b8ea61d345bc4d398b2e14ca698c7f5104934be69787d10fa634c269bc747005e00c451c87530eb229345248d358dbe1c62699cd2f0f9e1f34698c68100da11844384d2f90da21bc22f8680981726fc5bd8759161926fe3a5874d16051a063408c0a8c7321ac4fa88bd137e275c3c28639105d34b625088929a570f8c0e081289a0727b442749319262340c4274d2985ce2072693c61b14753496185827492df27544b74d238ece1cf268fc7f10e793396161806c943311fc44149ab87c2215a494ca5312520e5c66787471a3e210c4208a2b147e292c1b58a19144e0e6c511876f1356291a50cca3f19ca286450f4d21917a28044434d1f872e215a667c39710b5327e4328c5d990627d24d5ca370d9614f463d8d130e5d24a65298ccf144e339450f8027004a317464f8843108228ac5258317069224a449688b3116e243c4d5885b0e8e31ec523876f146e34545114c9f99ca287c6678a2710ae3176013802507aa0f9c1f48a2b1466288c18b8349125222cc4878c5d10a6210441f8a4b14b6088423f8c9e9a3b1fac61c4c5d804e008c3a38c5c9a37328c4404d199406269268bc47f11093456013802304421d4c12a498393d6260a4bfca0312fd333e51f8ce5143e0f8442b8a19943228ec30c8a3698bb333c12a4a19906a286401080df18ba0d7c16183609a2726c44d24d118e8e1d943b58d0f949631ec5234d0d80f6124c46a89cf12a5342e4188d0984121db438b494d93e62532683c53d0e553416104876d0dc21ed438b4c9587ae3252681c8bb13dd32b6195844706b9267e1eb8cac91b3267c458c07b11622362680c42f080133fe41c879899fb1f8c4404cfb862e0d2267cc3c910b133966728a3e99ef1f24036491591762452488c9eb122133d664189a499e733b44344cf1924e0d2263dc029004e31ea677c7c9104d2fbe3e68bee99db2f844954ceb8d961caa674c6cb0e5d332624a8cc899cf08dc39e4ce58c4228da671c9a7121d3386402888e99bf0bbc0464cdd8792215a66dccd712b1252e4a5844499b30f6c42b4cd793f224a266ac77110a9269e4fc89a699a72fc448649e98fb21cca45ac8b513d123ae4f888ea99971a4c6654cd1910a16ac44148d180f604ec46888ed93e623b2667c2210eca292a666cc851109332e45e8a0111093326198838e998f1fdc662c5c71045330e3558c2899831dac4294cbf8a5601b265ec42910d132ee4968255122722dc4894cb9905e249c50189d6996f14943004cb58fa601b2659c3e510a932c63f88890995f1a344364cad862213a2655c31109e132a64348ca793ce27de4fc89f6994b221c651cc83124d32863b28852993f009c012831706920dc464ecbf1124d326e24d8bea99131dc46444c99916626ca64bc32907860e3a64ac31109e532462ef8c909927109c1ff4c918ce2195a647c8bb126132363f8888e9917117c036497d93ce27e44948348917322e44be497993f225e2644c3df10b1321e60b892c990b2794641ca0314013206188826c98ff26c44f24c7d8a761caa63dc6cb0e0124264f1890898f30f3c42a4c778ed621524a0c8bd128131d63e3886e98e7009c012834898e30f3c42b4c6f8f7a21ba636c3db10a931ae369882e984b30944944c698b9e28ea633c32910860f241c84c658a821b4c3ed872a98c70c64217834498c322644274c5f862e0e6c11083490e5e249c4d8ca031361317641a88330c0a181c1af817b0b2e01b262dc51d0e01316636586fe98af20fc42b4c5588b201b2629c5cf105d30c62c68c3098a30c5c5008a07117a22d44938957126e0d1c266810b06e5313e38c87170b321f2c0364c4d8e321c5c2cc852c987716f461d4c4b852a1e7a624c7e90f3d311e420883c988b22644414c438d9a1e8c3c24c418d9a1e8c61b8785187f27d461eca03137d30ee179808c987320fc4474c378872226c4334c358b1e0aec0364c3394062432618c58f10d930be41d840f0cad30b63e7886e98571b9441e4c298fee223a613c9a7184b27e44f34c2381ea03cc60d4c2186e21cb460fc939183b27544db4c1b844608945f2cbe5001530660a78656982f22dc4d54c1581e20dca609c22106e1304620e88351121303e4598929068d3036453800a981719fc0364c0988ae1f0a603c7990f3e0b1c2c7806c980b1f0c4374c038f6e21d2600c7eb0f312ffe10b81e503c52ff646888c580be22a44624bfb9146002a5fcc6ed0ae61e725fbc00b00be228c4f888c297eb0dc45f9c9e517e3280c4994bef8f9e01b23e1c7c50f8601b25f6c5710d5e19525f5c32b088e10725f4c48911052f9e21c886697cb01ec45389f311a12f8e468807a97c322d44fd4bdf8a0e140c3cb4bdd846e1d025edc1fb06c12f6606f860697af0ec45994bd596662f4e1dd8afc97a32cd430f8b38979f2f3459983b1162d2f361cf83a51635) (q (ReplayFast.packedGroup 6 0x21247284d4b9092379a68cc74d1a3131263758d4a81ef00dc07b42ff812a0bfa291c6e718910bf604a82fc8363024c0d840cf804a033a0fac02703e907de01381f6845300e411442278072089a115c039045514860148522809300a4290402380460122066c025019934f61ed8cac9a7300c469e4549806234e22a2c0430a89151e02185468a63010c2a44313806214c2026c03d0099038e01680e281cb00b407240e7805a039a04ec09d0625070e04d81c2809700f40254c3b808630ea080c03f0201041601f8104820700fc08142478082091a120c0410481041e01f81068a5b00c42964215805e0852122c041048909260208248848701041214533806214ca297c0310a5d14d60188534842700bc109420f805e083a108c02f04210836017820c9cd300b47344e0b8b16382a235c03108d5228e36586d50dae002c0fb88a313e223fa755c3311ca13aa603584709d4f15c432a4ea58ee2216a635c1c10d8d27664fc89d918d533561f28cd49d471edc4374ea18b7e16c44124e9f903e16cc4134e9d873a30524e2c9d513893a6e10382749d330d14495c9eb12553a5e34b8b86938327e44e04e9582d213b2749c83f11213a4614282f49d1f068420e4e8d8baa2e12745c5c90d853a263dc87bb00d9233e467807a9d0f39e45c78e8596e6187c5c24e8385760a626ddc53d1b753a0622088689cff0b7c16e83709cfb05941a348cb80be26744654e7b9076107273cc77107ca216a73bc81f0b2a209273ace7115d139ce0df84ee914f229c0054e718c462e1267fccff0835259e4f189669cdf0b4416783709cdb0a4c20d4e6b884a106a4b2c9f312c939a605a816b01cd399e0ef81dd083539960788ae89cc70adc20d4e618fae225a72fc7d91101397614a841a9cb706e40a681a89cb31dbc42a4e578baa2e1a72ac423083605b46034cf78f9633da729c6ff0e0a1b3c2904e51846e0e32727c31f09121002726cbe91106392e23c8b329c9308f41ca44b98bbe19ec4388d53096f1954163816d186201b21c9c4b9010e12da1c5c393106a0e2a673c84919cd391e2488e458d4222126c7c6eb1092363a721c82b1bd6220a720c5450b5e16f44104e3f85da0a6271ecc25068938ee347868d00d938e6344868b00d938de034806b08cd38d641f88529c671d244278c7f0e5d38c61b0835d02ee0392717cb5708522daa626cc4d00621c62716c3a11c570c7c23a83709c5327644174e278da63082712c1fd0e2d388e1108dfd0e55337e0208cde9c431fe425688909c3f0c1c3fc88249c3b00b401886069c371dac38e4e1989aa215a70bc319062e2cc2629c51d18a61bf460b89dc9c1b07c47068d189c2b2a5c0464e13907e2e72708c6570cb2143c2bb4e0f8d961b345dc4ce399c60952467c9f1119d383664383449c17140c2bb4e098e56344c37e4e07805a05dc5f74e05805a00c43044e0382ee1812700c319068937fe25583949bfb307c1b84dfb8f4621924bdc9eb12f537e63fd888e9bef0cc441e49a993d626a2474c9eb11d137ae6f58a089beb07c462f4df388fe37c618b8dd1073237b24b6c9eb12d937be36987d91b4d37b64fd893706e524ee4af893a9bd730743954de98f2a108a6f3c6df1bcb0ca441e4de38fae1e626f0c1f10691377e64288809bbb373c442433b867620f2650c8411941376e6d088809bb308c439e4dd7994e213a6eac4730719374e370883c9ba310e44344dcf990a213a6e6c32f1079372e2ba879c9b9301f46e3c09f01361b126e2c6df04121d8c38c4d9788f2220a646c6cd0dfd30fe4228c8c98470dcc611837091a7234c03d4c338ebe1c52566c0c10c0d2b1600d814f1b152b0661f8786936f0f3c27848b7885e21a2459c77110a501f6560807d15a6187c55c407d80fa20fc42b807d107e365c4298ac10d2619c456288b3155e0f545518621157122ce2ea87470ee21d943b58aa7159a2ae456482210a7a1b2c39789b3136e22cc45b89d9130a20bc30b831701e22aac4d58aa280ff20bc12a8c3313ad01f66cb807f00fa19c43594d6f8d9635ba6e1c32b0839370606f812a9b7f31744344dbd98ba22026ddc6d30e5536e618b83449b6f04b431f4db58662106a6d9c473112136be0608dae9b6303641b143f387da037c1f94daf8a2a181a68cc1f118b124ce68c89329b5b1e442114dab8f421bf26d4c0c90691369e110872c99330884417872d193227626d2c3711b47281c49bc9eb126d368650389b593d626d26cfc1f1068a321c62d4d9d8dce1e5a6cdc01900361bc26ccc1f10699365e55e8d97158133764218cdc9b2f186455c4d958bce0542461c05f0ab625c44614d93984e1bfa6c8c23d0e89363e11e87409b1b19d44384d8b8aee19724aeca0d099a22ee45d895c9b1314f46c3c7d90e55361618f837297c32f844d44d8387920ca41ae4d818a7a1cba6bfc7d90e5935f63eb872c9af7146c37e4d798bae22926bbc0f11aeb11d41b94d73913e35c63d188669adf08843974c0d8ba2174c5fb48a793e6229a454c8a90a3230325fecbfd00f535b607883749ad70c5c1b94a198fb228626b4c4270999359e1d88319084e0d126b2c8c300bd358e0f88c5a9ac31a4c4434d5f8eaa147437e4bfb88e6106a452c8a517f5357621c889f10d1356e06483469ab301ec3f388d7133a27426abc27904fa18fc31e8133026e) (ReplayFast.packedGroup 6 0x177c702831907ee2a9c58884b71efa281c7bd8eef08c2322c61885990cb63dcc3044f7d8cf6177c7028aa7096e1a4c44284791a662c027bdc92b1ef30d1c7bbc0c10c09234616c88d0896f21c443684b70cad3dd62db8e0a897319ec438886d058e177c70284b91ee205dc0368c310cb63dce05a8ec49ee3177c33d86049edf0ed47aac3191ea93db61a485ef905217bc3804c0d83ce07b46064f6b8ba2174c4524f6981922b727b3c5dd1155377623c83bb1bb93d963808be30b0a2312347ca35156a2dac43788710d1e1f0a3d9c7b300be27327b1cacb151a2ff27b0c1f11b5d3d7e3ad8b789b5f269c66b87011b5e0d220eac9e703aa27b27aec6d91eb7176c4c641d5983a0c64369898d0bba176c7ac872d0fba234c455827d03ce07527acc21f04362f926efcddf109d3d5e38c8715058a083255ccab916bd3d562158f5383da0d127a8c55d1e9f25c46b24f4d8ed631e27a5c6df166e2d8442487c7103e1cf438b830f047a08326abc9451322355c1ff4f49848200740eb8c4c9e8f1b843de871710da21bc1618e3a9e8b1dac38b4f438ec23d0642088529e7f12246094f3d9e362ce279dc3e710b53ce6421885298f3210c63c4f3791c623ba79ac48906e53cce36987d9131a3cc650288808b7b16f42a24ab996fa28e455c8d429e5f1b7c3b088410e753cb62f085290a253cae3af873a9e53210c42b4f278dfe2f8c3d288c49e4b12342458bfc9e4720e41c74f21819e22b44724f1f96ca31c64218c709e3b0c7c77b4f1b9086215c1e783d515c93c6642183d510ad3c5e09b8bf69e2b238c4634f138eca2152788c9d10fcd3c3e3db886c9a873bf4347868d0f86350a786c92714c53c2e49d83709e130c644c64f0790823c161f388569e0720fc4494ef19de204e2780c3d510a93bfe2d28be29dfb21b443884610f85239e47388d29df70ccc1214ef99d723bde4c68a049deb1b2c4c64ef388f2298c65188849de323b45f14eef9dde0eec1d88afa9ddf2c041da8b1a9ddb3bb41d483b5162d3bb657d839f15f9298e2138a629dd70c7c1b84ee9850e1e6a773c4750852132a772c2951ca93b8e070845b06bd3b867708afd077e2b82770c3ab07522b7276fcb410f462cf276ec1a102a53b6e1df804704b13b665db875716293b5e67b806d0a561c6a76ac2ed05e2078a769c23b0e893b4614a8e890f313b3e74487969d9b022c2db8ecb8f3e287414b4d7f8da635fa75ece4b1d793b2623c84891665392e4428eb91c953b0e7618ec7978a1e8c5db4ec583420542761cbc51d762eda760ce0f1d7f1e8c37e4ebd9692345c5984ebb8d9a1bf275cc48911093ade5aa8b3f063e12241ff4d6f976e2c545df8d6f168d3ad6017802d06c13ace377832d10793ac62f086ed10793abe0d281009c9306940834e298dd21cea04cc099009938367068afd07462b72706c3b907422b8254fcb3d14e62c5a54dcaed01e22cea54bc60702f21802549c32f0bc620f2547c2b50f3129be00c832f14dd2a2e0348150950f00bc01683649507010c020874494ff263439786158c2a0dd253dc71b142f076450b4a7795be0f5458b4a7383e2318a537c0d914d70d841af82c3041d299e2ef85730ad61924297860094c70c641d68a5f83e20d12528c5730a2528763cb82bb0f3d285e15b820c942707bc62c4a038e9a383200fca41003d27ce51e89f293e328d44f849eb945a27aa4f1ca5913c5278652a89e093bf29744ef49dd94a227724edca3913b5275e51489d693ab28844ea49cf949a273a4e4ca491391268e51289a2934328c44d0499d948a26724fcc8491c91023650e808c9327286c4c9403d805600f2019ca15006525560108954809b00ac026404b8056012a011c091006a008a046ca170119005e00b808c802b005404640138026023200fca83003d27ce53f801e93e329dc00f49eb94de007a4f1ca9b003d278654b801e93bf2a7c00f49dd9526007a4edca7b003d275e535801e93ab298c00f49cf951e007a4e4ca8b003d268e533801e934329cc00f499d950e007a4c9ca5f003d020e041801e8103020400f40438086007a020c041003d00f601e801e806700cc00f49559426007a042c085003d00fe01f801e80bf255402f407b933a01ea005c99d001525d64ce897491f3267447c46dd939e1b72464c9cf119122be4e788ae915b273c4564923939e248a455c9e3115524064f1890091cf278c47348e393c6238a4c7c9f3139125ce4f98972923327cc48c48e193e6238248bc9f1122d24164f8890491f727ac47d498d93f238a246bc9f911ad261e4fc898e928727e44a148dd9406237246aca0311a9257e501898c8163257c058494992be2522466c9a11199258e4d0899292c326844c344ff93aa13fa0eac9d503a920be4f0882e91fb277c41748fb93b620ba46ec9d7105d236e4ee882e8dbb268c36e44ff92c613fa46bc96109fd075647e81d491ab23ec0ea40b191ba02c2466c8db016101ee46b807a9193235403d405f919a017a463c8c700bd22be464805e801722bc00548ad915a002a455c8ab0015312e3778c4a9d5b1b346294c51873a31426cfc7591b3d38263658e08983700e460d4e4180863902562c5e71589228e01388a29c671b2c719437d86660df2755c89d143127a636989e8996321146584cb38ede32ca724c3331c9139464248eaa9bcf))) (q (q (ReplayFast.packedGroup 6 0x18b627788190d8d0fee503888113220fec215842d084a0ed423c848b0912123423988d51e961a3c427875b0eae41c455c8f2511623fe44c585d50c591a3e239848908f2109446a8f4b140e22044c883fb085610b41da831913ce335c4e9868f1fc63c944708ff90bba176c0678fe9114d1a3e1da87df0b4a191432085cb0baa197c34781f11eee0d22347cb9f0d1e21dc3e38ac893a7279c66b89a708e6122423c842511aa3d2c5038881085610b41da848d063241a452289d3156a41ac5538a591689274e21289d29e972ba459b8dc716c129162158479091a10b44f389a7140e220421283b520d2291455a861f20dd2916522861f1701274e23c8b85148a2e7a46aca0711021f5c4e1899107f20fec215842d084a0ed423c848b0912123446a884f0c4618ac3a387510eae41cc7a58ab91e4a22c47fc89d3105241d255cc7df15713d2e5c88b8b1e962e22839cb8520e341a483748d5940e22044e1899107f20fec215842d0916123418c89e520e241cc7f18f251162274c7fc88290bba176c45381e711aa3d6483ac7e70aa61e242c38640a0e7281c44084790fbe18ac5b98ab995722e02838c4250c462e1483880c120d541c65c2906913ce335c21283b506320d240f8862b20df2e04553c877154e1f1c5d1506d84560bfc1294a4580fa2914347506ba0d241344388baaa0d31a143388baa984b30941a3506783920a8c1405065839607da7e0cfc117c5418e0ae86dca0c32d846388b36a0bf1b7434d8f24a0b72514503905aa0bb0734129505b87fe1dec4414fb793ce27dc45b842f10ce161c66b83b51fda250c498848d09163c9434d8fb7000d416633286671e49415e4fa895f0c7941564a489fea0a704dc09980cea0a307043604d5b875e356a827c5cd16093cf61d683b307363cf2826c5df0ce2181246cc8d90d4529165228d8d174d291677e88710cea2912825c5090b6a1512824c6830a5d40ee04f87bd1b9221b277ecefd0d1640ea823cc1711b5411601a80391512410e0f88254a0832df43128b8c996b1f4465a503f9f4a07c4563503595d2371e0e083cd09d9027e81a86e10f7a00bc018871a80fb01f46e3409b805a00c451e86850c1501f604d809f00fa1b1a81ec6cd11b940ee77e8c0508be38e281cc68510e122fe46788bf004540de12c8255059e0bfa7dec319085a3ef281acc6f1a8711846a34ac9976229245648d42a06706e42775031876a0eb45b6502f839a0a02789c8411e2540b62198868a0570ac4433502985fe0ab4813c43110cd40961108eeaa0471b5c10d872ca00340043cc50218c02407e281901d8b1614ba7c6c8311f19406e36c88aa91ef23dc0d84fcb83a63f2a80cc92b068d3f060f88fc11f61405e4fb8934a02b14b438d501399da22da808c3b31ab5403e67683469bd71f8c29d8deb19f93f660608fd8a01b0094013834aa01721044218b3ea01311e44424ff79fee1952803c7b50e29401665388b6a007285c3ce5001942e1c5a7ffcbc10d9a2eca7fec3331ff71bbc41e4ff98c7e15fc3224ab58fbe2ad252cc0c1069207940f88a5917693fde0d0865a91ef232447b4ff5847e1d127f9c16b016a038a7f8c16b0c113fbe3a88221109e2fcc7754fed86323fb255ac1f10eae2ad2468c319068e10041ff80c5031a23427f6c42d1cf93fae2c388c49fd3079c1a44fe784ee1e627f2c43110ce0a9c1ff4fe3891a122c5f14fe18f5e284a79ac31f1e69100e1ff8403064e04ea7efc75104422fd46304aab9556004c00b801513ad3f764218cc08c6b279c4f289431906100431a88849e3f3c7c59d4fdb831202ac09d4fd98cbe18127ebc6cb0e9a1c027eac3191ef1265649589448dbb19b44578996800f161c18c842f0cda26544cc899711d6017c7aa82a70f56249c647840513de04ec6308005000e02bc3a886dd11b93f4e00a89a29fa300544f04f159e2a033a7e7cbe110cd3f363ec8bba9f971dfc1404fc9971e3f1e2ef86049f8b079c5fb4fc38a5218027e0c0c506953efe3c082809f7b032c1a54fbb983a236a7dcc6cb1b3d3ede1da8319085e279c4f289f719ae250c45b88671ede38047c483470b0e079c06285ed1aca231c45588dd11d6245c36c813b050210127dac8410e893ece438886f0fa61a02454cfb111ba1c0419288a89f631b4436788a69e03210c7804faf83ba0a5a7d6c5cd17413eae5b88475168d3ea61a486cd19713e9e46e89a50dfd3e96048809504b13e8e096865691cf0b4c16e825281ef0dcc73f88e701ed3e862e588dc9f3f32845264f9d8f8e2d9a7cdc7c7172d3e663668b9a9f2f3c6c5994f958f8e29227c9c5d10db223ea7c8ccdb068d3e3e3778f8d85161e627c5c0f115b9248e052813b11e2248c17e4f89863210b47c3c0cb068d3e160cd84ee9f07005c00980409f031e1c2c0878a9ecb1b7c3da8f649efb1ed438d4a598fae29643ec8f7d177a035c36f875f10921cf438c823d0a5201027bfc6e10f821c6a7becad714b21f645de8cf71ee71b7c7b2c75f0e2d3c9e0f886cb1a321f947b24ab58d9a1f847934aa7954e19ec438842510da0fdc4428479156a3dcc49887c70bbe19ec7028ac91a6524c60f88757126238027b9c5df0cf638145698d32956b19ec438886d058e177c7028ab508ce12dc0b681770cb618242db87b71c1530c60f88704954f19ec438842510da) (ReplayFast.packedGroup 6 0xd341a280c7018620ac18d86ff0e021eb43d7851717ed3156302860702f632fa56bcee318a92ae638887130b390ff641c8eca813f1d5c427404d802a005c01f400787ee027c42e800708d210bc244847300fa0ff455c8931009a2d0a55cc3fd07ee027c42e800708d201f4217848908e62cf4026cab9009a33c255ccd1b07fb0fdc04f885d000e11a403e848908e62ae41fe8b43009a2bd21fecab907ee027c42e800708d2122423983fd0132189459a8ad715cd0ff61da8ab907ee027c42e800708d210bc2448473063202646e383fd13f624ac45a83471ce2030459a89d315cd3c7e0e0812a9b8f11a459b8ae915af0f340e084f102560afc6a243fd885e219c3d083b507ee2174234848907fa323c4f78e71166a2b9c56b83cd03823dcc09582c31a8b05dc23743fd916e10bc43385870f42197c1da8319201a318c7aa83471fda07940608f730c0a20dc2f187170e8e31844f28c8307fa35140e086c10256048c1e68e489a871a6c67e4007800e11e424484731e3e350c6e38b6c9a8711e424484730c4a350c5af4f1f800e18a43138b7e99e32bd45778931876a24c2316c7e90e790ff655b8a7916f63c9482f8cfc800f027c2178479091a0ff48188ab314ea2db4519893116ce2d7c738875b13ce27944fb8cd71286320c45b886718c63d547f6800720b21e8467881e51f6e37ac3164d4783ca318a454c62b16bd0ff604f842f08f2122423983fd1a3622a46a389311b8d346e04f84790916346c1d9842f063224b44938c8f122625044ff89ef116e219c2c38f1f14a62b445bf8bb3008e07c46b887590f5e095412c9029123e248448b88c502ba40bc2024f1f885e24c47388b789a370ecc5398bb30c462e5a1fec09f091211cc55c8d1b1a86351c6e38e7113ce27dc66b88b70cbe0ff26e3cb431b8e2bd2738c75b18c1351e1cb83b509da070457a43fd863210bc2398d4107fa318c1a381e50182181441b87171a8a0704277881b0d8d351657a861f15d5350e59a8dc715cd350601680310c15346e81a8b3699e3161c465905f139622043bb87b098eb171c35e4ab995722b263158ac895af2dfc5bd875118c12b263108b9c95732dfc215c62316e90ff603e8cf70d0e10aa04fc4790912023c04f8b4518e22dba04fc3fd157211e404f842509120c6404d8ca120c22b247648b6910863c6c42983b30ed62d9c50187a110d92b4e28a8600959301f46574ab988f2122455c83fd88f20c6465083fd1d922da44218f1b10a60ecc064876b16ce2d7c0f8851d157b0d246438fd687fb328403e847909120c646388a2d14da28ac5568b3f1a663bf478f8b410b9e1b4c3ec8f3311ba23ec34d8697124e26444e18fe31e7a3d547c488c50cc2154c7c083fd0c852ae681c9060956b14ac6194a458d36220204fc6850d12372451e8c8b16c1023e23c848908e60c64047809f14aa2b4c5e38b6d148a109464586890b921f3435e86c70d2613940e0882315ea1f5c68d9010948b2d0c6e38af501920ecc5698a551a663bf45d48bc10b9e31d45d981f11f5121de46e8cf088bf189c57a409f88f2122423983f7013e18a422f8ad7168a2dbc57b804d83820f3427882bf08de05dc026812a88bf0ed42128629126211e4244887700fa2d9c5248aef08be29140e08e3911ab1724363487780fa0c641da84250c5211e424483f70f8e2354344867502f629145b284670b9e0ae41618f7316d21d4442789e710ee26345b586c91efe1e743cc85b90a063502522cc8b005600b45168a2113a707041e6812a91ab1f1c436409f876a11e42448473013e24c431489d318ea22a65b38b3d1b8e2bba43bccd7131a0d1436981e50c5b3dcc5b445ef8c4a186c5ba409f88f21224239809f0c52274a215c62d19ed027e244848b08f210ac2f7809e8c5b06fc31645ef876a0c6437981f10eae213c4f389ed13ca269c66b891318e60d2482280c50bde22a44c6890712421b44365906c87f72e8c34b8b96813f186c63a8b96811f11e40478a5515a62f1c5c78caf16d9023e23c83b5011e1a4c1fd8b91157a28f45b08d4517de027c4988d47171107562e486bc813f2e4451d8a7d15760ed423c848908e60c64212842d08563d2c04f8b8903e21d5c42789e7134e335c1a480c310e619d446a8b86813f11e45b08a3d157a28ec53e8abb076a1234239809f1a5e2e345c388770d3638e418784ef0d76209c3a3875f109e07545c543fb876a11e41fd8931148a2ad4427875b17012ad61da831913ce335c1a380c1209a2a9e5d58a598d2e2e7a1fdc479091211cc1fd48d58d363f8c7928fb10dfe161438043fb884a40e446a89d2811f11e41fd8a1b011e2b5455d8caf1565262e4f3884e87f70ed423c847307f624c44c58b91157a28f45b08b890f8e350c43b8e39061e13bc35d8823104e1f5c3a38dde93170ed44988479091211cc1fb898b148a2d145b788d515ee07041e684f1057e11bc34380dd0d8e1b0482681250b8e03f43594a458d0a026c03e886d195e3e724c5c479091211cc4c5903913a72d145b78dc715ed262e1da89310c46274a46ac62b17011a3e187882287f70ed423c848908e60c64212868f11aa0fec45a884f0eb6262c7388f4a9317262c3428b8093a72e7c3428f9b10ed262e4388b8091ab0ed452b8a3b18e61a14647887713de1f1c4278757148d1a3e54c903914f9)) (q (ReplayFast.packedGroup 6 0x3e8449350d5885e00c40168011001e003442d908113e6181c4198856a1a700b40158f1ea1a300b40158397073a3c7c51044d586c213541b1455b89ee156a856c8332159433e3118a40a19b24ec1ba50cb861213ba841d08321960034008800f219e278485688332199433e41f90cd9122128c25286ab0119432e841800f001a0044863888f107e2784856d0ad148143261f38c56a18f20cc447494f915e253c22150838022003c0069083003d431669a8a4ca1830044007800d1062211486289cea107420c008800f001a43044f084a50d5a224c41990ad806200b4008800f001a186c85650c5806200bc3a3874921871c6452450c1894a20fc85fc6ad112542ee1a7802d005e42ea85ec84f11ba2792610c221217a308222ec34f005a00bc22e8362a17b0d3c1cb839b1d6a28a285dc3db06c142e6008800f001a1b3436589dd0ff6293285bc235060a0bd285ac6a7112542ce119849d071542c60f98435068942be2478e7f110542b630389f2a1570a4c3cc50a9913e278c853d087013542964ea90a381e2007a088c1ab01d200b401581110246288284ac47f06e10d3e008800f001a20ec1a79094a1430704278509f8fe61cf284ec5cd003d364e3ab81f11b26213a84dc6ad0119426631489d4869f0044007800d069e278484bc61b003d425670e89f2a12328f4843c61b1481420e3fc90869c0b1d043fa8240991b1b3c36888a4950f0fa442b434f8022003c0068a41191a28f4848800f001a004454389d7191a28f4841834f13c620d418a8e0507ce28d421c909390a642063b5908114912a1e1a7802d0056424c5108a8707c23c7a849cc8d147a423e30e8a40a1070e5c702c83510ad0d3e41a8857072e003c0068011211e21c41a789d7062a109441d8e05147a29048418a492126268c43687a114063e7a849c011001e00341f490918c3a2752847c011001e00344ed8685147a423630c8a40a02b3e5480a508b8f7a4052844c2f3095e421e3fb808ca10720e4018802f2105421652490838ed61c62840c011001e00343b28771139e268c7dc8a38950f018c030832b07c211b4543507f819641f628f851917ed41a646e89f4a00316dc32d4c8d907638723e0c1f319191efe3e087bf00d93d1e1f08d5181be0d7a672c06900ce1f5256dc53f0a822f92232c46308ca01b225cc84110862e8442883971aa240048348af907d212e483e8b82917f21bc436871702f6339225ccbbf168e2c541108515062e2b6c52e84b9175a175445f8bb71e8e2f145c186d30a7a1d4c4c6907b93661cba834d0691741416622a845720b141c649d882ea0b338ec036859910d912e625c867b10e221b422a84570b3201b2800cba120d620c48388bb710a240043d0871703ca2f2c4218b47062e0cf44208bbf106a0e5c1f483e7162a285c5b8822108720d144938bf106e211cc23a8b5d0846106c1619058a0f3051c32d5001a0e22edc5e58843168e0c5c19e8841177e2e84428883310620e5c5c1853d20f22dc483b83e9162a08843a99001136641ec83ec61917254006398872f0fae1b4c5e287b5200141ee21c89f719ae41847bc507997420f9c83bc62115f141d630e8af8a0e706f43635071872e210c4208ba11aa2145445f83e920d72be4834c6211705418632f886a917f2efc36586f3168e0c5c56c8a9d162a08840f8874d1fae26944d789b117e224546b7872d06ea095429e85411cfe03d407888be9aa3210c5a38317067a21045df8851106a20c41cb8d51179641ac1f483e7162a2dc4110906108720d144968927122630745f8837108e611d45ae9069176e1b2c501874d0f42094c39682f720df1f5c40f50698e323d5c1008a170836108c82cc16d08e135464218b47062e21045df8ba110a220c41cb9059162a08846a88b5d20d21e843e38bb71406346421389a516e22fc41f3837501e22be2834cb1520c22efc5a3831710de1c542128bb7068a1d344968c1d20d235ba6a8cadb14ba3544437886d08aa38e26a8d059162a210c5a3831710822efc1cb8adb14ba1e846a8842508ae280c65a8bb69aa32e8456d8a5d20de35445c9505990862d1c5d0883510660e5c1f283e920b22dc2837c619170541860f281f120dd416618b833d15b6297457c80f120b241c45ae9073126a0dcc239906120e941ce57c9059067a2b6c52e8cd7068e1094437887120e641d630e8b92a0e7181c71d8ff305761082838c31708ea109c1b98c0f981e24d2837c719176d41ae4198af920b22e844218b4701e20c5c19e8841177e0e5c5e5906b124e18745f88b9306ea0dcc3038a97044211cc7f98b1507ca41b45b8847516b941b641a841d08460ae4238506b90862d1c18b885110620e5c1a4834703ca10e438c8b71176e0f940f88b14a0d314f45c150618c0e18047f98e3b20bf107415c8422a0b3030406486071725411e16a81cd04fd41166e1842105d63a0a81ac2090e2d40be21c83ad03e240a26f6c47f062e37b461b5029935224ac806c6ff1ff320ac1a24fe98bbe41343388ff30cae299c32d4fb78336070a7d4c4ab08353e7682386fc9ea3261c4c6863f0c8613f43be869b0b023d427cdc6d1063623ea7bfc43f0f5e219a7aac6d1063626327a5c3c907193cf601d88c51b8d3b2e1ec8cac9b8f169c0c98be29a3708dc1e9827099e3030c18e8346997f10e41d7892b1352) (ReplayFast.packedGroup 6 0x34017908521c2437c1f489a3011a297441f8fc1212600ac4478f9f0d9242e47a18a4921162772015ca2d062e433c51090e1001a023452e883f10a6421451e80b1146a0e64016802b1c92048c35b909d2101424e0588a35145a0d3c0308011001e00342398475112622444d086ab0d5a1a9c86b4f9f907e214c3a3888f0fae30847cf4fc18022003c00689e3016228d421c90e1011a297441f9085147a28b418b839921253e5632f86c0811b0234008800f001a433c51090e121be0fa44d19085147a17345168317016228d41cc833d00c6018423f8f9513c611c444d90e7110633447238fc121860dc27e0ca1b142a2f8c4c7889b0872008449a89f719ae263461b8869068a1ddc7e082b10cd21ec2861c011001e00348678a2121be0fa44d18a2d0442086450d8a15016228d444d847f21ce3344723807b13a22f8c4418439062e0e64016802b00420dcc86180f30246229c0d584cd12b63e4c3f350e7887211fc18b8399140e283480ac92b126e22ec1a28371049a43927cac0b1146a28b423f8011001e00348678a2121c2437c1f489a3210a28f42e68317073201940178ca1139e08841b88935131a1b243659015149108761108f9e811b0044007800d219e288487090df07d2268c5168317016228d41cc847b05f208741b88935126e335c4ad808d14ba43944f190e7133a19d484e886d068a07c47ca50e7801a003c00880b1146a28b41cc847b219e288486f83e913460c5c10e8371126e281c34b88870fca3e7a872c4391136132a046ca2d016228d423d8399062e0044007800d219e288487090df07d2268c10e8371126e256c17c82cb005a00ac41f808d0246041c72481a31125023641f834f00c60184008800f001a06ac0db84c9011a109421c84270d56278c4d0888f1b1a20040a990e385321082870d085147a0044007800d0c36278223ec317073211f407a83729f8b07b47e24f87886e3e1a6b4c39908ea35a286dc91f05f9430e5168317016228d41cc834f0022003c00680e9020e06741b981a308ea10744d050858022003c00685e90136278c6a08671133a175470e90cf1442437c6a0865f016228d421c8a2d062e0e640188011001e003401788372186295486d834507d2268c0f89084a1bf00b4015800d024e04ac86ec197020d436e0188011001e00340178927125623744fd886b0f421c6c6508a490d96273a861c837087200c4017889f1aba27ec49588b511f60d1442787470dee430a86ac88519a22362867c011001e003486a90cf13c14366311801ea1af3b7404682ed08454356006800f00220cf45208109006200b430e89f30c0e20cc05890d190ae214c3b883eaa18b215c429876f07d54276008800f001a109421c887113c502c60588a550022003c006909d21772754841ca410c4228e2737c719149b20c4429445da01e219a058c45d069e00b401780b11452111c1b140b188ba28b48418a5d0022003c006903b134602c45248e6f149a278a7bec7df119d2936018802f1efa29343af8d349efb0e7c8488c6113da30740188011001e003401782211afe27743708f7ca12300c401787470ea24312737c011001e00344d180b1089a3e5443740b18022003c00680b113c61134006800f0022278c81c909081d7169432240b183e21d5c1cf831707ee130450d8021113231844f389ed13ca27bc4d389f719ae244c6418bf11efe0d241a28441213223146b288c7124223ac4b390a701d603240618139016220a438084f900923b6c73782fea14f12441b98191110942663d68c311ea3160c43240eb873e07c418b875718c2279c66b834508820d241fb88eb01d63d44843c0a502713d4644c839f18c2279c4fb8f7f00420c5c66b83450882286c43287ad118e238c1a49087143600c40168011001e008400689f3019e02a47a8899d0ce23e82075c39f03e20c5c3ab8c6113ce335c86a834881630c5c50a8021131a3d5436788a501d6030c058503b94720044007800d213218ac4ea4fa18bbe182222ecfa108ba40ea84cc3e321a540ee006800f0022278c85389e088bb003400780111f42278c8418a5d145a28c4244831f2132003c006801108ba275c868909d13aa40ec4c6893521b140ee007800d00223d0c4ee903b14921b2c7cf4f438d9a1b4c5248f43149942761f390d2a133026c008800f001a42727d0ca31210628b47d08a29213242ec52a5099945a420c7d08a2914ba42641cb83ab21a6288284cc899069e00c40168011001e003401790d713ca213c3a3836121320f5c41b89a30e321d5c5245099869e00b4008800f001a00bc1b08e1d07b2426451e50d789120c7c008800f001a320c5f88eb906e6183400f4fa194ba122418f8a1b142a00440078021001a10bc8688fa113c2226486b8347124e24ac6418bf1128227ec6228eb919a20dcc73f84011fca22dc4338191119e161c0ae8d64a1af10bc244831f1436285486a88b7117a27ec4fa8937190625041b98eb919a21004051810f0312183407b50d58022003c006865f0be635044f948d191a21b727d0d0d114ba122418f90d50022003c00683e513460f9c4ea90d1063e3e8486b50d9a1460dca86bc011001e00344d190d1067a0c7c0188853148220c40788f5706e6292449a8cd714e53e862178031005a0044007800d0ed642043b28a4913e6273c53986070d96)))) (q (q (ReplayFast.packedGroup 6 0x34040403f801a00fa042c00d010901060068040808700340214a83801a2a0a71dc00d1c7533de0068cf69c73003471c4e55801a3952744c00d1d1138c60068e309a7f003469f4bef801a2fba657c00d195d34be0068d2e991700346454d33801a34ca340c00d0d0130d60068c34989f0034627406d801a01b2603c00d180d1f0e00687c2981300346044efd82f605bc20f4e3d8b3214ba6ffc697110135062c585749a6f05b40a84a5d8da623ea52ac68510d9292615b8296948305c42774a3d82de054a51cc39f062e38f44274a358dce21243a24a318dce21143a24a2986be0d8c1ef820e944b003477e4a2183861b0a088c6e70fd21cfa04dc21f11ce1cb2018c1ef03d22fda010c00d008200fc18a8317063227ac4d088471bfd00460f5831b0691003e1e5838a801b0044007800d003e0044007800d00622784010861b0136278c44f908b13e100c68418a2080430084008800f001a00c4514811107920f1c1a7d08113c10446018834f145100c6018811114aa2894510ca3d144128960888a5500420044007800d075e31c44f841118022003c00683b1076a27c481d8a24806300c4008800f001a42344ed410f8c32007a018c03114920084008800f001a27cc6a0865f1462278c087886513f6044452a8a39079e0f4c51a89a31a6e40ba51ccf290041043e0068011001e00c45248021021e07c45128a39133a278430f801e933b210c459410f801a003c00889f31462278c85489dd1a82267452e8a41211628d421c810f20262782845c0210022003c0068c7113c2188c51083cd21a5404e0068011001e27cc6a090a913ba28c44f1899d14ba00c4524865f1ba227ec45a8c610eaa28e2518c6851a81267632f899d146238768098c62933b1fac010884709562242087c00d0022003c4f98d410cbe00845208e1d0b96177c4ce86970136278c6e889fb1256260c78c908b069a27540878616a15335040188a490022003c00687a30d0a278a852c6e70ffe42aa851c6971bb942760ce8100a13706740a95093901a1b0a848c76719cd10d621a81f30699423e17d81ef04a5422621383191405421634e88849f3f1a7c67e4eb5837213c2737c7d9110535f628b86cf0e0134ee2e3881c9a37120c5fe4c218d2e221251ecf1900410d3e1a78eb4945b1da468d41878caa16fc3cb4185830a061c44240318022003c00680310222278250dc1c30d892856177824286db219c167c9f712b108761e681c109d1073e121839482230044007800d148202c630f89da80c30b6c0304063839e071c1a24061859e132a017c3230ba62632016c0a317ed00ae355888e804300ac51480b1146a28b4008800f001a018c18f89a11842278c010889b113e297452a883f1c42426c4479089112500860158a29069e00b40178363084a0d840588a35145a018452e847f001a003c0088063063e268461089e306420c8c4158f9f14362854010811110d227ec4fa89ff136a22d464188bb210a33444418885099a132c52a82d3030e0f7c6508031043a2f8c4d189cf114e34ec3978539147104460158a29069e00b40178363084a0d840888a5507c20044006800f21750446006800f002200ac5148a2d00c60c7c4d08c2113c6197c6a08a3d0cd219ac0588a3500c2297423f8f9f14362854010908513ce27944f789f7190622ec433888319a2221426684cb05a6061c1568bfc80c300340078011005628a45168063063e268461089e310563e7c05880610222197c6a08a3d0cc62674353908f084a42444f0908513da27bc60e88bb1cde11cc1b68cb1212622544e790c11af9424641f89ab11261b0425781c29cdf1a9c737508f805628a41a7802d005e0d8a737cf9f016228d426681ab0d8130861a7802d005e114c1b14111805628a41a7802d005e39bc7cf802b145202c451a8a2d069e00b401789fb13fe24dc45a88bb210a29546108363043a109408883769cdf21a4212836280c70044007800d00c630844f08a2d016228d423f8a5d215a424a610ca2d016228d423f8a5d107e424a031cf9f005628a40588a35145a0d3c0318061005a0044007800d005e39bc1b08363212229541ef89a3211e278c236889b14ba32840188d37107e38844e78a490d9630843eb8c3921371aac84d508fa122295404d802b14520d3c016802f00220034007836107c2423c4ea50919f3e39bc0588a350022003c00690a89f3f00ac514834f072e3ad2737c02b14520d3c0168011001e00340178f9f127224ec60e89ef210a29541b083df1346087469b8ca1139e00c452486cb21161cba018c031005e1dac737508b802200340078ca1139e290429e89daa10b0d3c016802f005628a41b08011001e0034427908b144a0f74840d0d913a93e7e5168011001e00341b98f9f12b622d484089e1005628a41a7802d0022003c006802f06c2421451083dd1346213c845c75721222922842ca2d0022003c00690a2a10328b41b9802b14520d3c0168011001e0034017836107c242927e0c66310d13e7e5168373005628a40588a35069e00b40178363084a044210ec02b145228b41a7802d0022003c006802f06c20f7c10e89a29ea710d47a942a9886a0d1415484ca9e870a4c2114f0b8b4e1caa088c111099900ae008800f001a00ac00f408d84423c2a032c2f3097900ae8678a21145a0c5c008800f00ca) (q (ReplayFast.packedGroup 6 0x486e8548bc6a43308843a9872ea42f16d42848574a42b00742b78298a42701f42b5806d0cee050432b5211810e022c907c545003604028dfc19d237d48363318864a4171b346b887a31bf61f8437f8d7b02ce0abc45788c5132e2f8c34e866ca413051c2105207a4062b7a902cb1d0c3e2c82901c623164148063ec8b28a3ff0eac58b51dd834e47728fec90511fd47ee110822303e947e60e086c4a3ef245c6b250878c8618f40c69086a3eb0c0c41151cfa39e2c828f9ca0517d147c6244831f06f103e607c8080a3df06e436051ed90ca317468b51eb903e0ad404e51e980fa1ae40df8e891045479e6cb8c5d2271479629e8b20a39314748e4423f847e1cf28f1c98d140a221a6decdbd1bf547863508885031e185a8efc53d0fb238228eec6a51555476e89c91d998ba40228ebc7d922a14756641895f110a220431e82df0b4a35628e9c61d15bd474630c8b1e9d7f1b3475f51cf8c322c728e6c7a31c11472e28e853d23931d2c70451c796320c7c58b4d75873235d28e2d06910c9470e5a981f115fd2a7e54f8afca3830e641d68afca37f02e40a8404d80fa004c02651bd851e106a8ddc17708e146e61e991b78846077412151b3896246ca8dac801111d46ce4018890981f303c60a51b18c322e028d7c07d002a005c00989e2a35b068c61d51ab85e23ca603e8f28a26b1e8c3f58b9a811f0cf40474007867a001a88bc3a322693b063ba8ec08f831e9c3e0474380fa05ac036473f8e861cfa047c879011d001e12580068063009c01850a3913a428a56dc03b15b530360138c0c9eb300e47ac4ded873237b26c9c3b51b253d8e5258f62a1130eb48444f53875a3d4a55ac7c91569284e3a68a129d9b16fc7664edb8eb63b6a6c3c6d31b0d3f863a68fe0a1831fd48604dc78076371a87ec89b1ba13b4e3758ed294631bbc87e47fb8ff628c2859c3cb21653ea61988fa8897320fc25c4fcb854e3f2a796c6e31e593ebe1748fae8e171c2c88b4a4983b229228d4c07d002a004c00b89cea34f01f400a8013002e27c284ec0b92139469658882371775337e03e8cde9e53005479451a3803a08328d0c31f06e9467e2448eeaa33b10e46dcc3991b71466e19b883ca3330d141a6831d019d465e02383b904b1465650b841a8a1f143c2ba4cbb808e32ec6d44c6d8ed631b28c9c76b1c694646217845ca31f03241ce8346a31b314468b518b81be0f741b05189885e219a8c3c47f2049461615782ab04a5460e3af873c83bf077c12050cda19a26ea42cc761108221628c0c1df049145fe0ec820ea2fb114c43a517b852a1e62681cc171a0545e6117838ca2ef00640734d8588ea3612806c9a719ae40328bac4cd09a60b4417e5173862e0dd28b8c01d0a8945be0608fa0a2db1d9c139516b919e45a63f28c4505b6455a8b3c60b0c0a17842974cd386ea334c12a4e9d862e3a728b2cf0519b2038a8b1c52f22c3006c071515f8b9a23728aecdbf1105241e483822aa2b70ab415984d2a2b30aac17e4cf9908633e28abc6cb0e593d2e1948f4aa2ab1e8c3668d710dfe10940f2835ca2a70eec04f515188fe1b2c3a68221223e1cb28a7c1610999453621c8317068d452e21e91498cd621a28a3c3a506ed3bee1c78efb071534b64238d2ca28b179441e51438746032421c8317181e44d28a0c0c9069930662f38c18a27f080c1b1513d8fca311289dca07110144e62148866a26f03941b1513588fe3052899c5730ca92f763b18bdca2633214441512f91e606c2718c361016638c2896c2ad099544ae0d684cca253053c21051278f461bfa892c63d0ef22202167c2cf0999448e2838532a243053c32d511f9b42220a88ec6012237141c29751198736280a88bc5071c79445618f8fbaa2272634888c9351829443e2ea8ef7184144367338240a21704ac09480b3020d1d0e4188742a213212441e510781be1812882c70110560d22881c5090f2d4406188881e9aab1d640f88d5514c518564168614a03b2f7c80e50ff96622d746f78b56942b0e4450a838ea1fb0a543ce50f586c20d740bb90f4a1f70cac1ae90f9889e114403650f7865a1b941b0835d0e2e1c640bb859921eb0b1c03650f3866e0ce44f550f1895a0a4c40190ef912e43b64188798a1d720d420e842302f60ae40364a0b92c6282a874c6e50e3543862f385e513d5437e2cd817b00d93d9e2ed8f66a1b30cac6a850d782d2054a869d0cf0d1638e45f7845510dd3bc6322863d0316057477850cf90e221b422b8beea18726a44958ff90e0143063b390bb846a1cf26bdc7ad1af52abe55780150026005c4f550b98dc61b944f550ad910633440c282d317c542a65418b6f113a2f2a541c899113e2dc21fec32f0dce20d41968a8306520cac1fe85090e761d143b38240a11b00a40138704a117287c55088caa107017c4e687b0a1031be47fc505981b203840a950018bbe40046a9503b81763aba551caa3002a005c00989d4a04b0c5c1cc83709c7720ec419838d0722068c0804dc99b9238ea809cfb306e20dcc11080f115e13ece5cc9025169d0036006905895af003456b4465801a1192026c00d009932d60068cb48f7f00343df4c05801a301245fc00d117d31560068c54896f003425b4f83801a3eca794c00d1f053b5e0068ed69da300347684ee5801a3b92041c00d01053b3e0068ece8103) (ReplayFast.packedGroup 6 0x279c66b89e5190639ac5cb8bff1cc210942ef89f70bc6178400f883b2136108c86981531dba2e7c0ca8f9510d1426e41b92469cc32e842f185e1003e177c41d8833106e398484d841b248f07641448ed6a13711cc44187d7248e10840cf81529cc32e842f185e1003e20ec419883700ce39842398883110a1f5c34990d324562e7c9238421033e05a493481e504062c8484d8015094e125c59c919d16c549a641d883703c60bbc84d8014a48f0a540ee8b9b1cde49aa730c5e30bc2007c41d8833106e106c20e8e67051e0a540b7813f02d22e6c00a909b0b7e398284dc5c70d7d398634985bb11021d143ec8b9897ff39ac5cb85e30bc2007c2ef883b1066426c5ff926d00da398420d841d051e04fc00a88978fee1aac44b4e619cd62e5c84d883b0bbe178c2f0801f17fe49b403690d913ce335c4f28473095612bc24d84ad167200545b187f71cc2079410192471642433c6dc8439173d39865f885e30bc2007c41d88330b9620dc730829503ba2e6c9348b21062e2374369926ba3062e62934c83b01c20d8a730c42103c605ac10b926e97ff39ac5cb909b21b227945f889e719ae178c2f0801f107620dc21290f91642398423984ab0812126c59c8b631b722ffc8124e61884a39ac5cb909b21b227b460e89e713ee178c2f0801f0bbe20ec41988371cc2115c0bd816d02e62e7c211886703b21e8438b8891101e1b1a730c01f19ee01b4934820105722e6c38b8f7303c6108c3a38b99042e3b743698e610e59426e2f185e1003e177c41d8833106e01a40358ab51dae2e640f281d703b2080c91f926b1642109451c8b3909560e5484d8422a4df0d8c8128b20a4db019c144926b883610842578152a4d30a543cc8a31100215d2933c44b089201b2930c45708aa01b286bc55317f939ae7358ba10bbe2e5493090d913ca320c4f68c1d13ce27dc2f1883b106e434c5cf916b084a28f4210841b033e11cc86b888524cb1a4c360516b957e2a0451f8d7110ce21a45cd87a10f5e1eb433387991aca1f5c3f4888311022e640c9869b0e9245aa735ce6b24c72e7c89ad0cf207211546e44e6ba4c243644f389f70bc6178400f85df1076498c3fb87f9226a005443384af1cd5498e41d8833106e498c5cd87990f72312c2ba85b7218d498e6b884250842106c0cf84ad00560052930d0d913ce27042f185e1003e20cc13b828f052a2e6c36692611742498c5cf87a30f0e1f5c448888f095e1aac00a52638bc6178400f828924c90fce1ae83f306c549862f185e1003e0a2486c89e51906279c4e089f7134e49849318b9f24cb37248675263906e1f5c2f185e1003e0774419829517361f645cc87450e7a15140448b750ece2c1c3a387df0bbe076455f8a81147e20ec2f491271ae2482c0f88425110a2c842398dc320b20d8a930c5e30bc2007c14a8b9b0d9a09dc3c387a321a62e7a86cc5e1106620dc86c925f8e8e48fc5cc925d0b792b063668d710f462b0292ed23f1732178c2f0801f04622c1c3ad8b748b7b1cf42de8740a47f1d3c5ba50d9909e48fc59c839f21b22c8291fc3970bc6178400f883b106648fc59083b507622c1c5b1822f24b712541c6523f872e178c2f0801f107620cc92d8391071a38ec24a80df16c648fc1dd8b06a4b70e5c0eb822f195a496658383bb16c543661cb83a507562d8c575844721b1495e44c889d173e32bc5b152558d0a459a6acc88319a23562896c2b32259494e1d0832104324252928c2890835493e3f687ef0025493692686ed0dde268a926c7970f3a0bb43f68fd2a497492c5858751175d492e3a487571619437e5da8757162501f603e90dea1d701f487550fb80fa43ea869c07d21a5433e03e90cea1ef01f487b4a2580fa2892006c07d00192b5e03e8ad688cb01f42324cb580fa32d23dfc07d0f7d301603e8c04917f01f445f4c5580fa315225bc07d096d3e0e03e8f829daf01f476b4ed180fa3b42772c07d1dc93b3e03e8ece802b01f400a401380fa004a00bc07d002d33de03e8cf69c7301f471c4e5580fa3952744c07d1d11381e03e8e069a7f01f469f4bef80fa2fba657c07d195d34be03e8d2e991701f46454d3380fa34ca340c07d0d0130d603e8c34989f01f4627404b80fa012a61dc07d187501b603e806c980f01f46034c0980fa3022924c2b3129d28f62108a3d0835491e00c81d9084228f60cf8a3c97eb1d441108bf5109d491603e8f290026005c00a80430e7d490e36587490df9490603e867d0cf201b291fc83b0bc2178c1b081fb007d48f606f817302ea354441d8604a477231c09788d2a24f1b3489352398586084a91bc3af19e148d637186e513c148ce03e846510de48c616283629fa301f400b8fd09c2b01f435786b11c2948be41b922d8b32166c30450f580fa082481a87190b3243d28dfc9b117e248644158374a1f301f487c51ad858605ec23647c380fa1f0c3cc4fd380fa005c7e94e8f80fa21241c88741235a1cf2671c16f237d252e0d38e8e8987338c7eb42ab873608843a686cb03e21c044d289af13622fc448a8c8f22ae1cbc1b883750136094c1a283490b52063c15584c302c6233c4a5522b80fa1a0c343806ca45319e432d52278f3a1e5c1768296a44b01f400a8013002e2682910c79724421e6a911c07d0fd63b3c3cd889124431bbc90fc2eb052d48765b5889d1781))) (q (q (ReplayFast.packedGroup 6 0x207417082b50eda0272954c8311d9e3a2480e52a7884a3edc4348a8395062db444d8bc8a17f01b47db90bea54b1db487a52a3864e2372950c83906c14a7e0fe8c4ca53b08141b2529b8dbe1d8c39e4f1782663c5a94cc7a10f323b7a94bc0fb07e94156217918920aa100294ac7f911214a4e025826aa52312c42598016994f329c89c528f81fa0e2a691c7f11a454a362b98796a517032422e528988721332943c3d10132048a93fd27b24fd2f7636f8bdca50b125420e528385ca208a940c5510c7949fe0d385bf05e649f6009801713bd49ee2df81a705e6005293cc80b10d949de24f8cdf06520f0c24e804d072149d63f987f5009949ce412881d05820272938c901118d49be3f88894a4db0ca41e28de6a4d705cc0e15269802e004c00a801ea4c70ca41e2909aa4bf227c5de4fa3997a100432f8fa2a4bb01b42958600a4af2de45c08b7d1ae62d7a92ac6eb0dd200fa2d7c5af0a89390604e8e40a48f48ac302523f84060d82909cca71979480e04c8128a3fb1aa4909516b87c607040924f7d8fc23df285fc0db06bd426e11b884907213fae30d8b969f6f116c22c806c9a93352432b4e3b8bbe354c6a4c655028e15ac0364bff8872018426583450552093411491fd03ed00b644d847f0e4e1b5401642ad8872226c4ad89fb140e43942668c371ba20ab485681611fd506ae21c895b13f613346e881ab1f292f6e2f285e7139d0eae1d58ae5074a2b821d5c3bd07562cca346c6c71f6e1af22fdd0390bf621bc436868d08c900b621c8399062e220c5038a05141a24ac49b89f711760dc41b98dd117ce0aa41a3806302ca161c01647cd8fb2376c6bf463590e221b42fdc7cd08c917e653186cb1971115e101871a86fb177c5ca8457169e39ac5cf85f91742495c85f85fb17fe2f6c1be8b63167211cc6a4863521362c822fdd0bf13de22ec4f28c8313da30744f389f70bf22e8492b8e6b173e115c5a7884d0bc6178400f85df172a2afc5408a3f107620dc9018b631c7607740eb85fb09122ce41178b07000e2c841e1835d1dc6109422c916b1dae2e5a2fdc5e30bc2007c51f8a81157e177c5ca8457169e39ac5cf85f91742495c85f89e713ee279464189ef1176480c5b18e3b03ae085c5f8883b110a18d4775869316422ce41e1835d06c22b5c2fd81d4a40710a423c8cbd2272133426586650cce44b446290ac9c7742fc4f28bf11906279c2fc8ba124ae115c5a78abf150220ec41985cb106e480c3eb8d4916720c7c24490a706e239fc4c687271732356439e86cd0ebe2e5a6a4d0bf13ca320c2fc8ba124ae39ac5cf85df172a115c5a7884d0bc6178400f883b10663524239849d093e221400a86930b8e18d459083c323f238ea31ac9e713ee10bc18c8635116d35264f389f717420e346a483c3160e2c842178319116e001c31a5203974221344418be908e62ce41c68d4907862c1c0038b20a17f17e45d08e6b173e17844198837217e497c63050bf97b62ce45ff8b6306fa12742f185e1003e127c00a8473072e17e45d09257107642fc4fa8c83110a1a4c2e386bd0d8a17ec0e084d915d60d7c1db9202a17f2f6c59c8bff16c60df424e85e30bc2007c24f80150bf22e8492b8e6b173e115c5a790bf16420edc45b8aeb0cbe43662e38c6aa17f2f6c59c8bff16c60df424e85e30bc2007c24f8015072e17e45d092571cd62e7c41d909b1c76354421284d915ae21a42e2865f0d8d426e5ed8b39072e178c2f0801f1076075c1178361160e037c1df8aea86fb2f6c59c83970bc6178400f883b10660e341c7822f160e0ed41df8b2115d6037c1be4bdb872e178c2f0801f10760e7c1d583a916422bac58380df17b517e62fc85e30bc2007c730c8331cc21fe43fb80151da7129485f4d1f916a213a2fccb631cd62e7c44f8457169e10a42fc87a110ce27ec45a8bff1cd62e7c44f884f106620dc3a3923f24ba347c5cc4bff8bc6178400f83b107762c8458381fb17fd17e67358b9f16c6227c22b8b4f0852177c5ca85e30bc2007c0e28abf150228fc2e5909b17363b4c32f886913ea257c2fc86930d561ab431f863d002a04d409b85570ab20b2c5f245f9906e172c22b8b4f1cd62e7c5b1889f0bc6178400f909b17363b4c2fc84290cbe21a44fa89fb116a43644198893111e0bcc25987f70029436659c83a5063e213c46e87470d9a1c545cb4ed396c6426c5cd88330b963b4c449888f05e61fdc86c80149da7227c35586ad002a1fe444882e50962207c59c8747074a0c7c2a2884f1da6279c4ec8b98a1b30664360509b8fd620dc86387990d561ab476ec291002939ae81c868510da1f1c3e68e0724a9398641990c71122069c35584a300292ffe41d8bfe9b8f25141ff4bff872e0ef41b080df15d5201e403889088af115c92b8ba10bc6178400f883324c6388444f8b630936224444987f70d5a005222bc5df172a2afc5408a3f106e43644f389e513ee335c6418e6b172e2ffc5d08e61084a115c23984091106334444290d30fae1a745cf886710d21e842c386670f322e6c3d587e117f9115e86c89e719ae27946418e6b172e2ffc5d08e61084a27b460e89f70bc6178400f8abf147e20ec41b8edd02aa115c0b68b9f0846219c434829503b21e842c38b9b0e2e3dcc3d587470eda2e644628b070fb235fc6c38e6f1102087c6e34edda1b2) (ReplayFast.packedGroup 6 0x2da27a3c3851e8e46fc2f285e726b2020425a51bf8cae19540cf8e0b1f8f022c25a4f47999a1c241c284b3108e02f42f285e7274a1964690c15100d214b205ec83d0cae195405e93a4999b0e1423985150e8e4d842ef93211f8e4ab40a7840b028e21d49d286550d26333424b849b1e8e1a9493e8017235e18148b289dd1392210476091a9134a1f646904fb58d1e01b27a3c6930a2a1a9493e8017271133369b085df1f8e0e14956814f274a1954349840b10ea10540a38417264211cc28a874725be4e9c25e806525920b9404185010a4a141c03682c9199a3ed40f287470ee208447a391bf26064e04982889b140e4df299dc7d9110d4c0e9708885265e4cec5034ccd83ca1a4c3a3921b26061a4c3a3876703ca333410853a78bbe1a9c32a52df8d2611cc28a84a709561a9493e8017235e469c4ee89c911364b7a9d2ce0b0a0602129d1c32906c1470e8e18b18a7434e749cfce0b0b5a1af29cec5df0ca948069008b26a7374e5c9cccbb317822f1c5bf8b9d1776477e3d191dea72f226499e539596fe4e4e5648af4a7232f0c5a28b2d173e2ef457b87d91d3a368c443538f968e0e7c597538d97422e0c30f8bc8a707177c9c1538ba63a18129c4d1af13923f444ee889925bf1b343d192dea70f2edc5e58ba117063b1c5df93858a7a38229c1c605263a4ab29c0cb9f26ff2bdc3108b80a6fb221c9bdcb6b0fb22da29bcd31d20994dde5b1861f16bd4dd62ef808b26e7382c32a53718a0215129b7c0b902014b9e44c92e6a6db2f0c3ec8bbc9f8f4d84956819f263a3f1a9b5c211059137de4218df6a6c34d842359323062617949838016a6d322644f0536793e6278430d9268a6cb005c189536185e60b949b04bd797ae2d0c1cc8b6c97af2f345eb5363926e22d44278d6b16854d869a38822a6a317bc5b083a5166d4c963128b74a5ef4c949a88885140e22d442792f6a6bf1abc32a935d8bca179c0424a8b802e004c545853289b7013440484db07214c7605a931c9a0334049adc949105d4c2e37e8f9d182e4c2c4fe9138a6b317942f38082a6af215c26e86c6a6ab2e4c5c1861917414d4e5c8861b173d4d467618bcaa69f0c4c29a801b15154d1e2c88534a66b0b941798fb7262f16444114feb9fd62e22984c61b171911b6034806b08d90e161c293092642005498b93470dca1c4c99a5347870a4c24990801505ca0bcc9a3534d93521bf29a5cb6708722c929a4cbb7165e2d1c58a8bbf16e23b1c18b839b0872280a9a3c01d26854d160ff82c8a687208c2c8852ea683281c45a92f8999b181406f8ccd267f2f1c99ecb8119eb187c5cf4ccda43633d48a98ccd25e533d65d98bc91782221467a9126a62f0e149849321262e0052990c1a7033e354a98bd3212612021c98b533b93521c0299cc1bf00d94c9e0e0910aa62f177c00c931725594c0e99392e1266e22149818a06a66f2e0c30f8ba0a6431bbc9965309870a007499093090dca1c4c99a8015029a069c32c8e0b0ad614b299ac33705de4cce14781e2a66312b42578014a5e70eac427515397962edc9799152a65f2c2c5d78bb1167a39bc6d08deea2a72c548a98b70a6430e14990532d85e60bac3cc532b962a2f2459783b5162a2efc5e48bf5168d4ca6641888525774aec5c95327a5ea2f22992c9a5182e320c4f68885109e2f22990c01d062614b4372871300d2162c9909323834e067c32c53218032005466f815105d6196c41d81e2a63f12cc2588014a63b05ac0a8429b80ce0a6a98dcc831cdd4c665d08bbf1b022e0a976cbcb17861f345de4385a5da177c1c280890032400498bc15102d6181298ac3191a014c4e41e81e3108e091a976c01d25da158c29653118da61cb2987cb8d0da62e2a986cfb707860d72985cb4f0b9a2d32976c089070a007400c852d00d205449765309803a0c4a977c6af0cb14bb63528658870b022c19b92ed2002177c20b92ef0dca1c4c3b6875f03c620f41c28246a60f1a9432a5305a5c24c0e4d489b50e024bf28dfcb83162a2f145e58bb717422efc5a38af90a7a3b0411080f1074e46fc4d25301935226d497f92fc9b13281c4d489b525fa4bfc5c08b9f178636245de52ffa5c24bea97ecbb1172e2ebc5bc853d1b0d4bee3808ec1165207c458752ef8d4a4bba97cceed109d4bde5e08bb31d7e2f1a26dc4db10454bbe97685df003a4bbc32a521b9506486a97acbc117662eec5e38e6f19ea3b02979cc271d853f367e68bc0a5e32ec43ec8baea5df158c29752ed8d4a0074975c52d0b221af2974ca8311054b6635792d8a5cf2f047608bb2a5cb08843e642ab976a2a6456a8bbd16262d1459683170555311e3758c46a5c71cc45be853d17354b867078bb10da62eba96fc88519ea1bf2117c22f03c54b76425883ca5b70c5c5fa4ce1908a338296cc65525af177c18952d58b2214b2969c14702ee1082968cc1b06e14b3e036856b1d9d4b3619587990f723a24904d0f924114b2e0d1819d08454b2617784bca58f067405c8106a58b2ef43318ba4a58701a4035846ea58307c41d68254a57f1d248ab8c7f109d4af619c8422a577186c5d051338bca44ca242c485090e2f8a95cc20907ae0d9295bc9c113654ad610f92b38fba1cb293ec01524f94ac62c885970d8d4abe24e84f0a2db0c448b64c2d88c630b2956c5df2002382c32d52ab9046)) (q (ReplayFast.packedGroup 6 0x4f2429a53d59f6e0d7a941c2f325054f262ef901f0a6614ba891c1190ce2448a9d3c08b097d49fe2cb852ea44302240cf8e0b0cb9448e08c8ad78b2e14d2446cb91173e186c5e3453380360e1632e816f033e054208cc385023214cc44687090e264cb456b85292642448c9ba93c8a24738ec6a9828d08161e6480ec81105912b5e56b81a70a6604644468709265a4dd41c293bf203a16fc00b912295af14cc08c93bf15ad3b3687c8362911b2234766853324424f5408c83850e8e4c849ba86930bbe11cc80f901d0cb61f5c2df927f082e005c3ce89db0d921b9c8d48887140e26d46839268911b14cc9108119111a4e9a9eac53302320bcc9d3d01f20394d965d093238c462be2910cecd0bbe407c32a521f874a213a766c53302320e14235932322422b5c766901d0b7e4d9280ec7970f3620dc20b865a9d9b0bcc5ef808295af195432c8837082e1e72299c533203a14a41c2932102321c2499687130a562b5c76680132247276c3b58ea780264f1256bc5df265a11cc6a986551d4e04b40a885711342019c0b6921f10ea1e644f187d70fd612ec25f89df15ae2aac98a8943140a31143b589e0a03b04642998709265a0e1480e81a71d9a005c545501d823214cc384838522662a2a753c5e71d4e004a718c19f0102179c32b4a8ba77e38c4296453395160e1408c85332642177c80e80132716400280ec385023214cc99085df203e196c0a8806900ce446c9134ccd8bbe4e2c32b4a8b82320bcc80e8ccc8a6711ac9918ccd0a664d7432a8ecd0b7e448c03592208a6711ac54580170cb614cc41b8e3180d6489a666c2f309b73ba49104119870a333438981191c624e9c26d8529255a053c9e4c9db0ed64f1604289e10c3e49a226dcccd0ed6136a99acda11cdd136e1c28ccd0e26046471893a709b64cd49ba93a523ba1794293865b082e102c0a3806d061e0b229b3cc19274a195226dc4db274e4d9c25e4e3181160bac17293591c16448432d80830816051c2938e30a6cf4cd49d384a726cd4dd600985b722414d9e9e293bf278e44862f39120816302c400f533598324e9432a85e523bb278484bd09713e5136e35384ad274e30649d2935f002e4d9a08cc86d199a1dac08c439397924e3c4274119999a136c29585df0a520e4c08c93a70e260e1423987470eda1d7c8ee84bf01064dd43498db10c0a034c9ca933527434e5c99b5335a66a4f226d8cfb7065e36c29bad3a726ea12fa8eec393199a1d7c3b684db0a5614a408c93a70e260e142398747093a4e84349936915ae4f544428a07116a11cc9da884f0d4a477400983b513454f56352927c95af0ca41e18ad706b94e869d084daa0b739bc5aa8319085e416c8c453738ef60ffa26dcccd0ed6136a9a0cbc3168a2ef46f78b12a6530c6482a44db8726136c666838508e64dcc99486930e8e1db43af934127a74d549e8d397279f2e3c5bf93cd8c322e729a0d3c926c24cd69a08884a6530e14666839309b64dcc3af8393274e136c25f808b1c160e149ac8119199a1c4c2398747266a4f2c1cb83d926524e5499e889926a94f2e1b2931d0cb54dce9d384bf01164d649b950ff96aa43fc57f53c996ba2d1c18f932a89b70e4c08c93a7070a11cc3a3849d09b620cc421884927824f249b4c6a524fa005c0099369235d4f269e493b489b733343b584daa7931a9400b93c3802649a430d89f289b7333408c839327860e1424e876d0ebe090c26d85e50bce4f1e00f80b113c1136e9df849d274e136c19a865b02a201a429693c58d4a005a26dc49d0d4a005c96a84daa787046424e93a727853a162f78e84a7871af42c885c7002e14b27a3c61b16e50e4e08c8ccd070a3d1c2ef852b255a0e4c444888b0caa382c2d693a5028a3ed21c9cccd0e120e141c94f4789464e9c3848f470726222c9e0c655277f162c281852c9f672ce47d98b06a77b3edc1b14f478bca179c9ae89f30ed649a430d8fd087271a9c05e4119a74e33343898709070a3d1c1c984bb01164d64705811910ea196c0b6931d02a2006c19a883d06f64e8c7b88e370a594eee777884ea7732d645958319080104669d38f4709760e149ac82e505d6333438981190a5214ac041860501b2035c2348e31859201b208cd3a71e8e12ec0458e0b070a4d641c98ccd0e2611cc3a38119108621241bd865b243604b498e93a326064e247189360a76f17bc5b04119999a1dac9db8693274e3d1c25d82ef05e6022c666870908e61d1c90d811926e21d149819361110a281c45a884f1c631db477741199e8e486c9db93a709760b9417782f301160e4c66687130e1211cc3a3832926e21d1471883c727460e4408c826b276a377634992bb0bde2d345b08ddd160938c638493a709760bcc177808b26e21d141c9921b0e2611cc3a38e31072e4ca634993b5109e4ca44f24e31865238c41c853b7a74e3d1c25d808b1c160e149ac8654a76b2f245e08b7f173a2eec9d9ce6f0a7a46fe6d08d869e8f333438483851e8e177c35391bf108e02f29d8cb4f275f2d2c9d6c62115c53d1e3538f46a7572d3c9d4c62315c54e9e0448e0b26454e2690d930326c2213c4f389e5116a250c641888325be48049be8a2f14e22ac41568b5aa6fb0c642138400a6c32e3c5ac8bc1173a2eec59583190b9a4c163698ef71cdd4c0e5c98ba10c362f2296fcb6b1cde) (ReplayFast.packedGroup 6 0x46405e86bd0d261a94a45830910461f5c6ef839721423b8205ec52d277e1c4c384874708da377405e86590bce3482927cb5d178a2efc58a8b47190a0c7c11086d32632236a4cdd48315164e0c9e54953a49e2f22351c81b09e1124e3ec86d31b0e35fc440803b05b6169c0c988c91336254c35184931a0e2c0c0038b1c98ff1f6463f8d06885750ec564842aa9272d2c23c8b5ea913058426953cb8a9214b42c893bf27821d7c3b6948315161c4c38481190e8e4f2c961935529121af434986a527a252369aa948d29232d6458893b5291f001c595548da9160c2441184eb0fae0e5c6ef548b802a02c600980b0a9134d549df87472436493c777884f13ca320ca4486931bbe510644294412855522632c8d210bce19529e5d3cb263a196435293552912486ca29548986520f0ca438309104646ac76a80b30715521e794804d0715514e6ee924ea8831f647ef53cb8652514a05ed3cb072e213c4f28c831d7a1a4c32c9441106a0cb405e53df8bce4f7a05cc0b9007d520e54580891c16521ca414fab9f562d72a43c5df1fed493e5ac924f27694c6660e9318a9070224705852d0b22520aa21c8331fed493e23c8b6c9fbf2d5423c8b689ef706947bd4fad88fe2d227bdc19d0cb132167d68b9295174f042a487130e1204643af876d1516177c29581871ef6521c64294430fde493c55780152352489493e91af1fa627841d4831f09123f7a642d4870a921c2454593c10eda32127bdc5490e122a2c29593c10eda1c4c08c94870bbe061c642930d1ef6510e3cc944b2912354ca21868f05720c3ca31c6b909dd510ea2186049ef71f5c3f7924f002a489493e91af1fa62aac4f08319076a10bc44c80071ef6281c4414c858bbe061c642944b0c0a518c753c0131d4e276aa44d46d1dae0a1ca124c85a4361f5c3f7924f234e0054912927d235e3f4c7e889db1b2e0eec64254878a922a2c29594858d52354c7c78195101e1b0a545c5490e124efc2968a8b0f2e1e742c887ed1dba520e3548659032a1b0aa40c42f17d22c5aa3fc0dd248d061e2b88186a8fb0c04164544d863e0ea4a26546f86520f141ae43058796004c11990b3060a03ec94953078ae24c1a9f0c6570cb61abc70553df907620cc1ca8f2928de010273ad3df27c239d2a2bc40508020b5c14053c182324f042ef86a728ae1952a2dc013028a516c036547b88722d22a2bc6a728ae51e63f588949d2b05b474a54778a7a27b460e9218a8eb0fb409054738a7a4862a38cb4f16722d8c23a8fb2a783046435393c11066224a9e0c6a7278151be41d883304720e52520c177148151b6033814501060a5aa2bce0b28ae1abc44a546ba4e207d2a33d467166d51a618f8b42984b309442740b3816600faa33c47516c151961eb8360a8c751842b5944b0f320a1ca2154618f2e0bb43ce545f873e0edc570545d96aa3ae459f545b90060a1c3cc414b82960202a2cc20506b950762e68f9ca6f34de4a0e54578b72382aa2ac2b906c5514e1b0836308da138c3635451969211fc5984549a5ae1522a27c42f080951362448bf4a8971bbc76e87988a9349fc2a454498dde0a2c3ce45498a9250642c58313288f50f43024f8f8282052c7c7806ca88b45445575297872a0e3494b803e8a9336742a44c27984e3f5aa21c06d052e035c041543d8caa50f432d4d9da03e1dcc3f48d9c9f1f3e3c0405441a63a0d8a8e3ce17238d152696b8548a87f122459b4f71a55a3dc4a1ec1a126391526a17854926f20c4aa1dcaeb0c3e2b9aa1cc7f5284d4de63528e0b0d524de432d4bcd979a2f5c58b50dd96b612245a24ebfa866122475f4a6f825629bc86e8126a86f184c4c6543596b62ef45e18b450fb22fa275fcebf16a550cea198b3c9d7f3afc5ab543396823b7c75d543196a611e45b3542fa03e14bc2cb8654a85b2d6c23c8b6ea8572d5c23c8b6aa85307c459654278612208aa12c01302a1152633885489fdf2d6c5e38b13168a2dbc1d484751fdd507632a8ccd0112382aa0ac47516cd50061ed835ea7c71a942e053db86565052891c76b0a5d14ce17582e50591046689187130a664f8c2f293db2442140428181190b2e19dc03694010bca197420b840b0592206ca0e50e3894e0cc487153db8a0e140c2f2879d265a2f7c20b865d034e4f6aa11cb3d073e2c92a10c3312211507e146879ca83b0b2494188112837170400b54198eda14ba910c1a724413e667cc8b96a82f2ee458792db16814cae5a38b2f062e4caaa0ac33704214f5e41c86ef27ad504e3ce87990ae21f5c622927c9d9b0cac7665411882e1972a07c1a300995036340940b88aa3e0aa04c6711a71501e5ac88b716550e162f28384a80b0ea45fa5403908e37921c2c01b0ae60e12299d3e30a6604640d394018d4a1ad49418016a7ff19dc03653fd997a2d8a9f5cb8d27d62e4a9fdc36306ba0f1c0724533a7c61794281853302314fe630c8b7ea7ef2d345a593f58c322d3a9f9cb9127e32e0430c8b9ea7df27d4641935527db41042f793eb9cde2e2a9f4c17902f60d8a9d3c089274d4f9e1e293a2990b321473853e5969e03c457153e3823219c469c811889bb1374362530d86524c329f0c6290c362baa9efcb8f173a187457a53dd878e4e8a9edc5bf002d4f66217842916354f5e05f80809fdf2d6c5a28bbd178e3fbc58953c98b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4eec0f88c26a1df1fac87749c78eda02f496c810f1a920a3438487990e26407496c80bd021e19542b88657029a352414687090f3246ac389834f29620a7c60c823b0e8e30bc22492d713e227844f193bb13ce27944fb8c83139e020c4c98033069e275c4f087090f321f5c37987750fd6277ca09848121fa30dc44081930b0e1ec44e388cf1f3e007a96cc86d017a043c9f08f750cb6051c7fb94c504764b64a5a8337297e046428a874724361a9400a828f0612106c224806d0b224e6e41187d727364e1aa6bc1c11ce9531605e90d32989535611682f4a9a72c343ec8b0ea98b043c05e93e11eea3fdca5a833702325314a68c41b299f0a3ca66c6a500295316a6294190b2201aca5f92d9069e02f408793e11eea196c0a386930476046428a8747084a11c418894c12992532e41187d71bbe0e5c27881c1085553265db8bc529522f2a9f0d4bf021e50ba96cd4b5297e043c05e811927c20534a62901f25b200543fc828f045a0c1c17a54c5a97e08ec3b954c38ff2509aa60cbc1178e52a45d954bf817a434c11d87090e2652d43b694bf017a043c19b883d069e04643a394c11eea3fdc19b884b0d4a5292a60c337038a0fdc32a94bd0aa2382c14f828925ae167c20d82170892486ca61933729825314a63cb9b0c3e2df2a62c7cd2935530e54a8ad117822f245b68bbb276a1b4c24184811afe1f6403d89b3123a270413f878aa983486c777884f13da22d460e933729822ca45678a911772293c5cd8bc316fa2dac29e82ad10fe1cc2a60ceef109e27b460e8d7f293552fe05e810f0d4e0cdc32a94bd1c160a240459312a97b195432b858b2977051c03654b9968211fc5b554b79dde377aa5ac23b021e02f41a781190e8e4d9c3498f7522423fdc4f089d70106273c4ee8d9d0d4e277c3ec8ddf10da4da26cec03f00820e5c1cf838b13d508ee11d875f0ece3672a58c10f017a352422a8874a9570ed46ef423b821e1d7c05e942f203e3fdc3a3834f0ece0c4c8908119295652c4297806b042a0cdc352823aa9670e6c02380f119a552c628a89e113ae020c4e489dd13461b340f883b50e02305c4f6884f26d2003443954aba03e52aaa57c5bb0b7e1d1211dc6eb266608ec00a52d78512078a087c10f25ad50a6a148b129d5736ec75554ad96d211fc59f4eab96f62d7c7558b34821f1c4c2f385df295a27cc08789daa95b02f42ef93bf293e14b42c8883b106e1af435294a69cc727043c34735852a108a1a7c0bd02320cac39a834f0b2e17fc92090f91cc63b32997cb3d16ce11fc997434f8e6a0d3c82680e10232177c88380bd295a407c297942f1fee01ac2c886a5295e1dc41078d3d0d1952be1958015051e106c223868ca95b0cac38487130a5620f442890faa78f2d9c3d18b6aa2fb1f5c6ef46518a563b321a7c7350bbe181406c80e1220e02f48be8119295a4f1c80f852f285e3fdc2c8834f0d4a194400a83090d194f1e2ef8605295a0364883901f0ee6012ca178ff70d4a4f1c19581fb002a0a3c116830708360d5c13554ad81b203842ef832b0e8e1c4c29590fb21f201b41cb841b1b860a341428289029a27844ee93670d261a9c9b489df1bbe1f643af89ce8e6b34e439a4c7f8da631faa55c6a7112644de41986548e6b44dc189465186561bac00a823b051e0bd421187350ca220f2a54cec117c235c2a53c01526663b541718822a94b005411c9332a3af2e645838b631736475c59c54a397162c145b08b8d23ae2cdaa50cb6d25ea11fc5a15153a436454c5e4549f829a1aa432c549d9716186c5cc51378ed61c4c7b99136a74b11fc4f55333a666005289bc0bd065604649d291210e2614b489b85910e121af435286a9278e0054147842303c6194411c92dca9372dec30f8b98a9332d0c5b6847f276944de2968591292d3b2e19584471d9644daa4bc6a70d7951363f592cea74b0cac2c5846b21f21c4c20d8dc31d9a053c3a1828d05124e927bdcf7b020102f605e944d2876448c2cb901f288f177ca235495906a2144a4a82c306bd50f680f943ca92b20d44288360a0d741ac5d0548d8bbe50f49568e0b01124c72a45c42f2021520e5d78b0d16d2298c593547b96d211d459f544d862650ee3b580bca86b0d8c1ae83e101c94f2e41f90b4a78335fc5e04db19b624ef419689e0a3b3476465e53a1997a31746cb538990d24f645ae8b1921fa2d22909d21326314e0e5a6861b169d4c6642783bb133538b64fb94069c4708847164d1fa7b251ec58c40bda81202f2545c9fb1dde347a4cdcb070c362c122a4cb5716962d544f687d90da630746838b4e817b21b49e085490e8e2a2c3af876d133602f42ef8e22a1434d046d094349c474e348508b5917822dfc5888bbb16862e7429e87d90da6122418f8e2307360e9c595910715e942869d0938d0856441c97c89e713da279445a89f7183a320c87f934121422ee459f8b270912416a850cd211cde12245e84ddd81e23cd2690cb57161e51345a040bd8e8e2a2c2a4875f0eda4f044cd924f1a4214b42c893bf2906046405e92c3272e377435e86930d4a52326eed24f1a424be44f68c1d21fe3bb46ee8ec90cb204b49c44d2196b22f045888bbb171e2d0c5ce831f1bde1b4c2e68fba817b1d1c9e08a8b0a921d7c3b6899b249e4e5c3a393c1151615243af876d1336493c29685912906) (q (ReplayFast.packedGroup 6 0x749b4921b061214543a39123268e4e6a891d0ef003a1a9c9b4921b06120464292877300da499c80e826909d543be353801d0e26149c036901da4364da49338e0283bf1a9c0ef4ed58872367a749c2e30591397687c841a9c134f6c20d4e03850a51f2613cb4308fe2db2608cb671a2e2cf23a2c23305e91cde5c88b8516e6477c5c5440f96f2187c5cb434fa4021f645de843916d1097e0f88b1083bf00342818507017a179432d81471fee1a4c28081190a2a1d1c1a7825f0ece103c19581df084a43e422784470b22454c39b87f510460b8c3a2884918222c445b68b4308fe0e8497b4c11a2a630445eacbd5074a0ea45804c11a5ee213c4f389e513ee320c92b8c1116de345c5a24c11909e279c4d3943308fe187c5b14737802e02745e641df8a0e106c0ef838985c20e220efc01d03be0a62207c25f0ece003428185e50cb63fdc28380bd069e051c08c8c110d4a005c3fa840f00d61644a138470881f097c00685e50a063fdc32d81470a0e02f41a787670232304435280170fea1044207806d057e0bd439b883c9823007410885070a02304403685912842309c3fa882305c20b8c20d88350e89309e00e80170532090420d8835295d304628381df06060e2416441df802e2f3415a841b106a0cc40ef94ae84bf003428185e50cb63fdc28380bd069e051c12f832b0d26046428a87470ee61a9400b83070712106c21290f9088e5304a6485910a4a208c3eb8881140a27dc92b90410c4a2e24a548b90979b16c42df882284bf003428185e50cb63fdc28380bd069e1a4c3528017001a140c28380bd0bca196c0a3801d0036046428a87470ee60c1c12f83890836109491c94c1299230445e694cb0b22499a608c3070e8e08cc17a87d7101e377c1cb838b04d63dec08d86c6979b5324a608bcd109e4bdc6ef89e5295a1f64641865396d6345c5a04389850a0bb498b806c84bf1dcc18385150e8e103c1988419271a097c164806d0b22208c3eb93991bbe532c5e6425f8e8e097c13482f509d61f5ca508bcd1bbd0d3e0a385e502321d1c38985290ebe1db4293806d0d4a005c1428303059243e420784491b3a212c1a7938c86ff186c5c9434f81321a4c11d87d710460bd435c837f071204a473a423ba96e22045e08b7f17762e7450381878da6043e4da8d06817b17947fb818728c2005a006c10f001a194c05e800d10da043c08c851504763dd48908ff7069e1abc7018c26869f02f4087800d0a2a0d3c436823b1eea448470483370cb6051c7fb81190ed61dc4891831300d6164410a94cf083630442384e098e8e27744f189df0ed61d944e489db139e477c00f423b823200342358119017a3b5411d800d069e1dac891901f0626164489089e313be226c4f88c6b1fd108ee006810f0ca621b411d4e03938e00526cec7091079271e41f8e208f272e6c30e8af2847708ec08c80bd069e043c00689c70f263dd432d840f028e3fdc890876b0ee2448c189806b0b2211c410a8c118d4a529c4188f0501c7038c30247939eea448428a89dd13c630447ba86930f25271e11d800d021e02f408c8875138e4d9ca5e833724a1271e28a8f7522423fdc4e386af184e0cdc8de8014984f27744f18c11803e1d1c3b587651392276c4e78e930f4614f43eb8e08938f3dd47fb86930f260cdca6847938eca1dc43b591210e8e1bc44ee89df139e268c6fb92e513d508ee006810f0476194e32a858b224508ee08c80bd1daa194c006810f017a1dac80f865b08221e6c3f5823a8ca7046405e840d001a08ec235c83f0fd6224211dc00d0ed602f480f912113921dc44d18765139e14541a789d703e23f5c4d78915134a320c0428083007e0104087942f0d263fdc891806b00d204643a389df1c06220441888390fae0e544f582210736094c17b9342801b08ec96c810f017a0464329800d0cae3524a588411089243bc90d400d823202f408792d90476194c76a8793001a448432d8ff7010610443cd886d0fd64da2006c58b08d6003493386a724351e4e08c80bd021e4b6411d86530e1221b43538c272436162c9334653881a21cc3298c191a9227844f1828d113243bc4ef4653881a194c8908ff701061a9c9b44653881a194c20e841f06720a4c3c9808118224da211dc119017a4b644e38ed50d26043c1a787471cba08eca0c858b2242196c4f089d7082236743cd87d70fd6377c4ef4ed59462194c39a4de99072194c6f44e5d938e1a4c96c810f017a0d3c08c8747081a08eca0c806900d6162c2c891211fee27844eb8041007e020c0428d9d109e27946418e03106220e41ca841b13d61e4472e86a713bd397668b89f10622208a701d44d259e49f43eb8880881b0cdc72e423b84761dcc3b687130e12271c96c810f017a0d3c08c8747081a380c19b82951cce078a701c6a70d26380c329841d083e0ce41498081278a276a701d1211fee1e5c92689e113ae277c3eb94aa881b1c244e392d9021e02f41a781190e8e1a9c613858b0ca64efc39a86931c060ce4198840d13c2277c776917d0f31380e613865308460a34617ce0300d9309e32d84110f391cd619b8734938f043c32a858b2832271c1a792d9017a043c6a4828d0cae053432a85710476046428a8747184e106c67f93db2039309e60c8c2f08920b0c61386ef1dca3b5400a4c2793c2275c4e489cf1346) (ReplayFast.packedGroup 6 0x2e645cd87d925d150561958dc3072a053c9c690972931504e0ef865f261250644fd8a0710d24f84212834f06625084239941528364ed21a7d41913f64f844348a07271a504ca4c834f282a3aaca565421a7f6197c82f841b029e193c0a682b728421b8c2895419916a50649dd8bbb0a7a2dfaa10c41b05120a1419d89dd139e02144ed89a3252e1b4c29e8aaf28264862a0dcb2f1aba2dc2a0cc9b5116a4eeca058bc8a7df0b0c20f41df8cbe20c441a871b0416285c161841b08e64fbc5de8bc3178e2f2c0ef93baa7df11cc9da93ef277621a49f089e5190650545978dd116e150561a78882a8172eec6c38bc0a69f179400b814d0cb92b5e9a7940b15ae0032a05c75f023145f63fc8894823300342cb934f023214d2764cb6d08722caa08cc119001a165c8be433b8676090a08cc00d0cea0462748cec91f55083e04c947483bf1f6489841199d2250ec28181df041e179432e801b001a05bc0a881950232254c44a5213960e2e645cd8b3904424c42107ce912876140c2f281df0cba006c006816f02a206549a7801d0e261c2408c87470eda083c5ef8953901e1b12107c65d02de05440ca80870b2e01b432f829d12a60c3c278820f0591254e90d888d12a64e0c90993b6a7f720ec326905e9e8f43e419594349d234d3c0ef800d0b2e04643b5876d1e8e14b4449801d108e43ac9cd824502de053400b806d0ff20c0c7484f47a69e077c0068597277e14b400d85e50cba05bc03693fb28163d1a9fdc71321f20cac9fd884b1b393d1e9a7800d0b2e4efc0ef852d0bca19740b7806d0eda04647a3921b061e499c9e0821d1ce9504e4d98c1d13ee27b49dd8393165643f45b653f9960a088459b53e1978a2ca487e8b6aa7830c3c93384ef09d607041f84f47a69e1c249df800d0b2e077c29685e50cba05bc036941f0eda1c4c08c8747111a4f849e087d726123d1c5dd861b17153d1e7a38c1d13da4eec992d3f9171d4c265ce932517093d1e9848dbb1e8e2dfa984d3091781502698887310a7a2df29e0c00d0b2e077c2f2865d02de01b40a685010cbe04643a3940927c6005c14282f50592085c212886913f626d445a93bb17764f045e453e38b8e4f8aa04c81b0606506a9f0c59700da0c3c93394d709dd3976766832b056e39729edcb0d177e52b480953c58d96341a9cdc7f711294a9e3d18b66a49b43bc32951f5861e499c16441df801a165c0ef917da69e454e3b58534a03b0ae43ce4e93a4ce107a324cb4b16062dec59a8e2316bd0cee1748e9283bf003433a81de84771fe48fa420f9f6e083c1e68e74841f212c19d41dfa69e00342cb853503be380c00686b50b2e19dc036830310461fd417686490d4e1adc9a786930cbe04643a387130eda0b24107917d249a2234234915313ea4a9a107c00d0b2e19dc03681df1c060c0c35a882305da1c4c164876d0fea1f5c32486a70d5200743498747203a083c227823b27194d3e338800c9e9740bc4fd464983be0034324850728c2380a0efd409001b00340ef85030bca1952293d2e10a4d3b164218f4a9c071a9435480168e6f0cac41e4527935226d437e92fc87132e6c9b08b8c841f1c4c29392671c0601b20efc86d001a077c10786a90ed6140c2f28389269e196a1c4c503288d083e00685030a0e1aa4352801728c204640ef93cb0eca1dc43b585e50a2a1d1c32d8147041e3b1435c83890e6e4d549c3d2d927e51cde35c83090382208c3eb938726861cdc9bcd2fb26c3186430e8ae6a6872de45cb93178c422bba97dcb7525ef189c57547378e6e2e32972cb791712189c5775165960e2e646f78b3887130e241fb8507003a006c28a85250c0a37dc03691650606070c41191070fae084415593870592226c2128b6716d62ccc5b48b0116361e8c1cd831714054b6644d915f96c244ee5b18d898c322d7a107c00d0d521a9400b81df0a06179432d8147071204649e5850728c21d943b587710d26007428a87471d8a1ae489d853500d6083c6c4915f0656337420d842529924cbca5191d70c322df4a548b80a2bf0fdc238841b0662457c9a482aa9b134b841848d3d10464d543eb8d891101457e1fb92e1062a0cc4155932f25f6528c8eb915f134944ee1fb85070036145429286051bee01b4181828510461f5c8b281c3220e0aac9c3930122754596933916524a320d420d4ec58a06179432d81470d521a9400b876b1d8a4d1c36351bd91021f643294ec58eca1dc4283801d0a4a37dc363806d048a206c4078e9083bf003428185e503be195269bd319276d077e00685030bca006c0ef8ec50cb63fdc69b8874a2fb14a49e94ec5a2fa077c00685030bca006c08c865b1fee3b1469b86a702d246f490d51539906454c9aa524d8d4a1aa400b83090d2646f42788fb7072e4d549268ddf20821f64a4d524d96b24d84a478b10900f21144034d6d966e35b4574517d8d4e45f28efd41516a545f608c800d03be17942818507017a196c00d8ec522fa01a49bc85349feb21247fa51bd8d4a13bc1848016a2fb14a400d85030bca196c76281691fee34dc3a3875f0eda1a9400b90cb28a64d528a9d4411101077e86781dea2472c7c0f88b04a1df213c4f28c831bbe22143ec94ac83bf00342818507017a179432d81471fee007408c81df0d4e486c9b4830921de50e42c886b924ce13ba877d0ef0d4e))) (q (q (ReplayFast.packedGroup 6 0x2b5c38d8fa90406082c19580210166192c87c844706aa02cc20884230532349c9ac85890cb510460a7814d082215b47e888471c42521a7e8c76d0e8e091400f87f901060bd42b3881b1571007e00b91af155e46a47e88fd3234e27744ed86d3113e487ca3b801e8c970cac10e841b029e051c14c856d00da4d6404185670c953ea656b871b00421db40598a171f5208349779414a7370c5c58e947315f54bbe1068019142e4e6c25684ab0936102c9af809d25de1fdc2d68822a737075c19b8423028e053419d940d002a1abc9cd540d8ff20c2417a4fa98eda285c05982c3040244a47d4856d281a4d7e23984ad093612bca09456d8ada4d7aa09caaf23523f447e98aab235e469c1d483172825503650b86a7281950863578c28a83718845515417970214f45cf464b8a62144a010cad70e360084a0b864aa8331fdc411464ba7a21db450b80b3057a0b0c1008cc70c9644a425684af1fa1008656b871b0042505e10593d0804300840595415866e108420d8147095a126c998806d013a1fdc2e288228c97285c753864b281900863b68a170d4e4f4415e82c3040244a47d48eed281a11cc256849b095e331c8d78fd323522aac8d38aaf002e0084a09c89f17e9503620d883511254ffea06886ca74b115434040b3a1a602ca877ceef21de52e49d253ef844237bc18b8c1f212944a619c9128a74b505c5944c9f993e220a9b4d2410c114b3e2f286570caa051c2b3806ca1e7197c4324c7f8cbe154432a4647829e306482f93d0841f490430040b395ae1db405986e1278242ac107927d0d521b849e090ab24fa31fc37093c1215649f40a686470e6a3a9c38d464788e612a424c921b2655083e05986e121564f0410786470d524fb2753ca1727de0832323c20f01661b84855876d15ae1d1c879832b0e36082c10182431d4e069c0d2894b08a243e41aa92cf0ad60e2c407859d1096191c41e4ea78dc242ac9e08ea6a1e71b8435493c1215643cc14a8ea7802e3a9a879cbf90f321f5c3548693002a004c55593692956268a107c0b30dc242ac9e0876d15ae1d1c87993ed041e31fe195871b0416080c9d2420f8dc24f0485593ed0e36053437081e5142e2fe43ce93ff0ad608340369413066e1cd49698e3b259612a424c8199041e31faa09ca1727fe0834036833702f610829ffc2c30402108419c89e0a7db004c7e850f381661b8456b90f30e36082c101832b0dc242ac9e080b1274b4e942f285e701014e960a68dd31a921974425856b095243aa879c0b30dc242ac9e090f311322e048d7814d192218945c850f381661b8485593c10eda2b5c3a390f28163005400b80b0a1e71b8438d8ecb0bde27b460e8a1717f21e643ce87d7226211cc87993a5029a4f4e41d8422a74b285c9d290f3942e46a400a801324d208344d189db0a7a0b0c398841b04420cc487950ab8fde42aa736d32d1cd94f4633993fea78315c43f68796a74b05349f791fca6df3fcc21140b3a71a02cc3498ad70e8e4c645dd8b7f17822e743ec8dbb183a28244408ecb27a14d062ef8600a197125c86553199d0a3b2e2ef8ecaa5d34f449e785ef13ca4ba4a4d45ef9336213c2f783b5163d4ba664188810fb241021fac32b0bbe00640a78c1901b20fd433c924d84163b3291ac8cf123e0bfa059c0b32173177c56b8ecb8ce21802755d2350e36082c10187430ace27822b6c56d010938fe2b680169a4f38fc9554cbb9dde4eec4f288b519064ba21fac65d0b1a43e410ecdc308420bac14c40b3a7a602ca0efc899268102ce0598c190eda2b5c3a383f50d7a17242e381df1c22051c036821d04163b2a0efd2671066077ca5d86568927124c7374c7f97762e3c5888b7f16562d0c57a89df87360c5c1108cba87eb02cc60c876d15ae1d1c4ef811d06564e343a3876d15ae31fc69b89e519060fd423993ec98ff48d441e871b0bca080c4f043f58e8e1db469b89ed183a2b5c63f83f5071a0e541e38101032e1b0263fcc7f293641043ec8e6f140e26d46bf92130c364fe263fcc7f107a1c6c2f28203274a27c263fc6e30dca42e423f89f0823b1d1c9848473023a0cc49c68c7f293104769c693cf0e8e4eec4f68c1d18fe04741fac217293635fc820411d871a0e541fa811d0d8131fe9dd89e519063bbc45a92e913da30749a0924d295a21fc90994091a4e3aac01c8acf16fa2d045b58b29005a341a4efcc19106220cc41a871b0caa195c0a3936f0416080c036856713e2277c4f0801f139e276c4ee8c7f26314dbe50b833b083611cc984d3b51dde213c4f288b519064d54974d2df1106480496d8e6f15962a3452582ad17794b6e5678a91149e0ab45e144dd977a2c4c5e38b6f168a2cb41dd92da869f2eec5888bc116da2cac5a190e71cdd0cee161847081674f4c05942898b8e1a3a059c6730cee01b43b68ad70e8e02cc93381df043a0cac10590fb1d96053c562905f0b8e137210ec21d08e6125c24c8495276a4cac776884f13ca320c44187d724021a3ca0b85c71cde46a210ec30f24ce4f042778331043a06e482f841b26de0a2415b833b0729077e418883510961c6c24a820b232902ce446874715ae1db4339867700da077c32f80b32612504c1a7854706621794286883c816743e4195820b21f60d8c38d83970dc61b94059833b282a11cc9da884f13ca320c9f5861b1742) (ReplayFast.packedGroup 6 0x4627a7c2b722fd346e8a58d1a8a3f147c3d686fc8ab7168c2ad45a1910228144e089f7140e26a46de91271d8235c46218583055e059c2d08f4f0ab543864d389f722a942fe0ca90a182d2070a82dc3171319401656b86009e4f1f8c7934f8183e2449a63fc9c113ee37ec63f8c429edf17d41a64d73887235ca1dec3bb077a2b72755cb550fb22d5a6e6c0890d523842690c9c5141100360068bf58f8e2f6e33a886c93d7228c4c649d581f600fa4d0cabf150223622f7c16f0cb90e1e3d08d2087032c741cf8b3481672c7c1cf8b36801b02cc046800d0dc21ed41c08bc9070e1c6c1058203244e15ac0368dfd25750e1e5e58b5d17061db43da86e1011a2cbc18c842f0e362f2458a8b2f076a4f043a381e5142e0d143cc8cd7101e1fbc4f3927d109e1aa4315921b23f22be21c0c00d0f6a1b84059808d0bde1c6c1058203244e15ac2b9806d1bfa0e044f085e7065e051406a883d017e212c07d8e74870302342f7800d0f6a1b8438d820b0166080c913856b00da37f43b6874713424e0c4cd82030dc2082c3da92270ad615cc03689eb06520e041cb83bb077e27542f386e10f6a489c2b5806d01aa05141948de5017e0e1c07d8bdb15cd27564f890bf13a927ae194921b11320f0c7db89e301aa0d7a1c0c6e10652082c3da8203244e15ac0368573109e279464189eb226222143eb86930f322924a3693590106195c6f280d502f602fc1c0835e93d70ca437087b5244e15ac0368573278211cc23c89eb028a03542f380bf1bca2f6c1c093d529252f6e37087b5244e4f045ed8de493d702044f54bdb865215ac036857323fa27ac0a280d5017e0e041af861f08b62d8a4f5c9f101060f0ca4349a1a44e15cc4d0884b13d62f6c5fa89a30bce37325fac489063e0ea49cb8bf497b72f6c6e689ce9bfb177c6fe49eba1c237344f54dfd81c24da26e7c1450cad26864d085e7065e4b722f7c08d0bde2dfc5ce86191d962e3a690c945140e0ffc44182771bc517be059800d0f6a1db40468747272e17ba468c67120a117be2a4888d0bde1b8446887d714f61e62545c42f06320ffa2f7cecb0bdd23468988007240915265a5861f169d10c61da83bf15bd00360068431271a4cfc44c8b7f173a2b2430c8af509262e3a218c431271906be0d78bfc886310c499f44938bbe19c48834431801a02cc04687470926294c54a8ad117762f045bf8b590fb21b4c9da8b9d1b7626cc60e89f7138228244408f9f0d2610c45ac8ad1152a294c43488670cbe1e842c387ab1e4a19ac5c785df1922182432a80d91d5510c6218843307f23e047924493811a4c620efcb0f16061f646dd8b06811b1c3c08c400d8eda02cc3a3808d03be1c3c00641df8e8e02cc3b68493011a4e3499f934103bd124e317849315b2296c5df8bc916ba2f2c5e28b15165e0c6421783b5184a213c4f389f719ae276445b91891ede17b47f685870db9124e317854915aa2ef45e38b5b17862c4c59690a10fb20ed41b38493109d1526a4885492409124e4f689e5183a320c24945498a92318445ec3b5111b2c0c30f8b068a9322341b3862f13ce27b44f288b513ee335c4a18c1d1906152445b91890b0e22f44688aa5161e1f64249cd97092523462178319000e3dbc1da8e6f188a22146688c731fda2b3c54888d0911b4be44f389ed13ca22d44fb8c1d190643fc4468b29164e2c5c6f78afa911b223445ecb0d117a2ee2446cd210fb2416c5f4800715f902360468671260622340efc89917762f045bf8b2b16b22e3c3ec831903be0e4e4d98dbb1739077e4ec808f8b9a2e72046c65f011a2f245ae8bcb162a2cbc45b83b51bad02360468bbd178e2d6c5e18b13165a023c1da8dcf1cdd023632f808d17762f04a038b1116562d644fa80072635023604683670cbe18bc0ef8c6107260ed458186250ce22c121c9cb1d0c4a19c458f41df83be13044f389ed13ca22d44fb8c1d190621a41c98b0d17722c9c5aa88bd800e416a1c9c3931552124c5944393885e2ac42498b5683bf2a2c9c4408d8cbe0e4c3389303238e22f477681df113226ec5de8b13168a437404648bda38e2eec5e08b1116562d0c5ac839b1bde08842448dfc872722f45ae8bcb165e40141c948bda142438c97c8bbb17822cac5a18b590fb210bc45e50e393ce27b44f289f7183a320c43490ff290210bc90050b5a4ce3ea2383c4210f1e448432d883b0bca177c210829523b90d3e6a4865910761e3c210411d8576106a059c0b30e221c3c38387b50eda1f2c3e48cf7102e20540a3811d24ce3f447d4834f06562fac10e894b092e53327d4c33125090d3e9338147069e069c24b8fa90bbe490432d9001002e15da7d4c6930e8e3ea27e8d3d10d790d3e27584ef03760fc208ec1470e8e04741a7832b21f208744a594cf08410d3e349921b028e1e841a783311fa210744a590e308e65294984924120013f4603e81771f423ea69749354869f486c1a78c271dde213c87789e717962dc459789f717cd309e6138bc8823b205408e832b1d9a4fa40b886c2997749046a9434fa4364cac26e8cbb069d047690d814727a2195c6a988330239349e418876d0c96508425784ab095a004c9af464b906242d2208c57722410d562898082804300843b680b315ae1d1c38d8fa904060d5425684ab093612bc2089375183110462b6801e86ab)) (q (ReplayFast.packedGroup 6 0x230c7b88b8e83ab112493393d103a9230e3ec87a30d9614748e492e70a7614e44d28c17187a27f43c2878710d609e4335866911854016224926727a23a2a6fec0e32436376c1488b7f1bfa514a73ac5631cea1672148c0e3243600346ed82910d4a1aa49f683090ee62dfca09939288bf0c243f791e88523038c22f8ddb178e486c0068bb317761d1c3b9829117821e8c3ec8f7196fe19c42ef8bb317761b2c32a8551173a1e1495b8dba85230c44a09804b0ce2177c98391330522195ca178ff31f41365632a8d950cb139d640585c093af0a1420d445f81c6376c5c7921b001a1dcc5bf83112826117a148c31103260a4464a89d719be06fc1c0806c9bb7376c73a8f298cf640e4787886d17de381c0b692ad1f4139d69cb80e289b70c443f791e90ce20f8c3638a6709e2205426d4dfd832632449338fb702da11bc744938a9bb7376c6fe8f291ee2322c73a81c111a93dc66fe8ddb1e5221cc40a8bef1edb06fc3634f2981c622749db4ee98b9a2cda6fec6751bb7038c44c93529b573a243f78ee891b3499c24b84ee8c07269c66b8f6d13190e061eb820504d5038e0718381072619ec46c86031ee24d026cdcd9b067220f246cc0e3072619ec2ef800d0b41180e33d90ce8b43408432a408f811e23ea1c0d30301c5046621383b10995038e00687470c5e038c08c838117664ed45e343818232038c00687470c5e4cf41c092f11bb64bf21c0d49b0b42187c1c0416182c245d21c0cb9b147e2afc1c045a1946e2adc5be83818fb222042d091be85b70ccc8bc4119a67e0e040718bbb001a2ecc365839302322d643018881110a402475c87d708e62db416d8b428703003420783930702281c4d4949b0d96409a1c0c11901c60e0499f888508e622043eb861f169e402475c8b6305b62f4208cc393001a177c33893410232407c83c8e8887030e4c071933f07022dec36588d90c07180c50348d9969622044428eb90fae11cca4982db1669180e4d4902687034cfc1c9860316f61b2c3a381930702482c4274381963a0ec41c08b5f06621254383d26722fd180e2ef8dab2482180c3dc90048c07490498c920900da105c6fe870702310e4e74293ce85b70f2c188819309e213ac0df81b9038201b497c804b0586171c13582331e510a460c981f986220f5c7db84ea8327172497440e3801a1d1c31780e317662dfc0fc8bc103262e3c5dd87d9178e2dfc301839283272eec5e087d917662f1c3d18ad1152a14748e492f51d824e142d38193134a23644d882db1afd07e60718bc7001a2ecc5dd86cb0d264cfca0885df26362cac0fc8b5906324a349208cbb22661954096856b0ae201b40a0814527da27843f7830705225354a2084730f424152946c69328e907e65958bc715a22a5452986930e8e38ec3dd830d251a509c0fc8b4308920c5c5b68c2717ae0ab49b188fb0c262e7298dd4110bbe1a4c006946d248244cc32a942f0ad64c6aa36d33f0d265044a3694758f764e2aa36cdab1c75514e9e68b8ea823038c9e750e3902a438a9ced15705b6220a6d5c7bb282107e6146912903f22782071c00d081e4cf474280e3001a4b843498ecb023236ac80f87a1182e27f4432865f2739482e4f389a7204f36ac7654dcf8f5e409a301c9f7134e177c2f486930f4631fc84687d90fbe2b2c546920b16f5038e07187bb102a1a4c7e840e381c62b5c3498dcf0bbe490465d86550ad61d0c30154479efe3592a20c6ef278250eea2080149b9f038c56b869322aa4f44036943b0bce373aa1dc69327a244cc56b915500da425ca1d86ef2782512c0d986c0a8831fbca2540e38d26038c742938b8bbe01ac3388c91226652149c541f983f20a2c164543b901e1af2a09c3e31fd7070427949f196aa32f45b449d783723252071c69301c620544e7c7bb1d12051c9e8834f10ff05cc36140e38d260034071887f1c7601ac2ef94270ce2521460c93072826272243fc00d01c63faa134c56b1461038e99f8e850bbe17a434994270e8e18bc3388c91260e30646a48147029a0a7ca089413139e00cc4aa89d713b6264c4f180e313e20ec46eb887e81c719c42ef9411061a0a3456b9155089247d413484f30382038a43fc6cb186e0ec46e887ad109e1b744f69149183a21fc0c984810e56341c2d388d8a87311cc21154278dda15cc9e090ab269d50560a3865ca4130cac904806ca8271bbc8558014a2ab17248aa5411889e0c34146820505911c1e19590f90e0d4ed65dd8bc10fb22b4452985a111023684a05538993b226ca946c3310bbe4e24323928d0fda1fbc9f6814d20be32ea946cee513c21bb494653898952129c9f685710fda50443cd4ee58dde0cdc77246478672191a9bac9fb055a346e2408d1aa6d324ac15645418fc6150439553458952129c9f64fe19fc22f8496e533f801a1dca71dd2411c754cae1459344a63737f40365319865643e48bf5309812602542684f6f9ede1c027e9c0131fa54c0e33a8f0ea5f33a247da52ef8c362afa8bfc41d0836051c8bf42d191ce311416882db04a54ba63dc8ad722a94b763d7843b10cd29463768a50a50b087c3f29156a3bb161c37e517f851a01b28aac7b90ad6453e339859ca29327bc45d89e713ee10f48a788689ea327dc4d387ad1ea2490a890c03b00721cba877c4412291438e35e87bb27a136ae3a385151b56) (ReplayFast.packedGroup 6 0x1d1c00681ff0eda27c49b183f517da1fdca108895218e20c441a84730936008469b87a10e2233dc4f3814713ee195c32f93e910ca13725f6c6e10fd61ed487894270f322fb414a80b117eb12bc323808087eb32ec9ff800d19762fd49b1876d0e8e00843728d270c96362c1fa849b095a12bc00f4cbb8f9633dc0a38cba9b1700345fa86e30dca349c1fa808497eb1b843f587b50f320a3471d4bed8dc24f024f8c00d0d4e07fc5fa81ff0eda0234006874717da224c41888951016203c408871b1d964d4c44a87f70fd61fe43eb884710663e849e889f11b160b0c81949f18cbe34dc4f389ed13ca30745f8921313e219227d0c6570d863e3e0ca8169284927c64fb90411b7627c270ac67119223e843618c23832a4c72107c20b041d2fb600681ff011a306c5f68c23094a128c70a85e50bce398484b4e159b161af432a85c90b8e4e4a6c5d3d10cee19cc3e5830f198e362a611c08d183611cc3b687471a6e27b44f28c1d17e2308c324861f0751308e42384b30962308a6f8cb4d27f23bac59b43a99f662c1c1d48b38984750844479269002646a400a80170fae27746dd89da98371fac3da84d497db07fc2f7c08d1d95136e6a98fa1033e4c7226ac6e1265a1e64524871a83ff135426d81fe8adb166430041ff801a1a9ca068bc709aa2ecc5dd800d03fe126c2b641ffa81a00345e38bbb176607fc2b6c8931c2a384a0ffd40d001a13549b184ad095e4fb43fb9421218e2e74418883503fe4c92131c571292217bc5f641ff973a003425684af27da2d0c6118c1b062e2cac3388c191aa619542b681470816158c03681ff06ba0fcc13192d698372f0400684ad095e4fb42cf8473178e2ecc5dd8747183630646a986550ada051c20584170ac601b46f881ff26264b5c131835c9be32f1c5d98bc10f462cac7648bd72982117428a916e984715c482a4c1b8f462d0c3658ad1152a294c32f86791bf647144fd89ff0bae26a449589371176308c60d9127072e079487d4c1b96da2d0c5688a5316563b245eb8df1204a13341a380a30306306a26ac00d09aa1a9c25bc00d0cea12da3e1c7eb0f6e1f0c44744d5a81a2eec5d986cb001a1d1c5e38f8f173a4f245c785cd09aa1a9c70ac893106651d226acb59178e128425284a316864fb470a831f0fee508447d88dd218e20c441a89fb134a171c99f949117821e8c6fd91272312197c0f28b2b0cae4c7426a53c9a81a00345ce8bc717662eec2ef93c90d4e51d63658895290a1faca3a89b2a79300347c7940d094a128c70a8ccd0ce24ba288cc31f085e4462666d3c91999524674493c09f1f50345e38b5917762ecc365800d16da1a9c5ce8f8f171e1734a488895290a224c3f589b3106651d6a3a8bc0a92310a423992f516860c7c47d894513f610046b88cbd025a2f0432f87eb218e195a7c7c00d0d4e50345e38bb30e8e177c3388c911f1e19545e0901f0f463dc43eb948f912a067c97454879c462d0aa42c747112a1f5c6838b7ea5eb211c25984b128424fb2905c42913ee250c89c83ff0f423f9a7c7c7eb16b22f1c5b68429112a223c97a84731062211c74487990f2e4cb45a1920b04ee15cc7c7831f07fe197c4a489ff10d1520618f898ca8fb187c5bc4a7f93ca2fc44f68c1d13ce0ea4110831f14fd51de2398894a8eb31fc3eb8894a8db4a349745453876a29caa26c0f515b5504600a801713914d8e2559362a81b3a1400685df0d4e168633885a086df1cbc1b788dca81730a44239396a76b2dcc5ba8b1d0b9a230a9cccb8b170a4f145b953978112022c3fb84b51129362ea1280171b1512de9cb8833096d4e5e93c888ea72738fc2bb5385908e50849c2538b896222429c2c847111e224c3fc84b3235d4d8e42388928beb17d4380534196162d9c7118b3ca67f1a9c33b931b837e1b0a983c3e309e14bd633e92f4a367211c8d952f9a7b2219a97ac5df0cae050466652e98bbe195c98e8608a5cf14342a3520b80d201ac90547c38f864b9a05ec6ed0ae602f2973c68110d94ade3cc883908451f0e03387eb10621f0c15c886ea547128ca06520ba89a482c036528d894a1ac444a4a518bca29427c7c8331116211c7c78656a44712bc9988017002627ca905c8310ad6488a7c7cf8f082e12d24aec95d1cdd46fe7f992aca2ff0a34894517985d207741244f319e123cc2859c0dd209941e65b483b1164d415650e8e3a9f0b0e7c6b54dfd852a078a6edce0710d90036006938c97b73dac95188a484d31ee413448d7866e4b5a182c53f11ad038e19b8420801b038c6ed8bbb001a0c1469986930e8e2db433a8b9d09b62d6423c8f0f243a1f644438a07136a36ec5bf4305860a003443fc67517b6205443f8bee89b719d486743059b1a0032148c1a71f0909ae18b86cb03e20e6c6f781d58c0626ca08dc2eb083900360068ddb17662eec36580e30e8e486c5e3829103aa1a4c35286a9173a4fb416583090ee62dfc30c853d171e136c5e0939928161e8c3ec8517136630744d389c11412449c3c3888703ca0a8c0e484731bfa2d642448b4307960c1411990b309e209ac08d8eae9bfb2a5452983f7088e09fc595891d0016176418e88da89b72dfc35486a527da064c93384db2725230e18c88dc83ab0a442128ddb178e038c90d800d17662eec5688a530e8e18bc5bf8dfd17821e8c3ec81d516b2)))) (q (q (q (ReplayFast.packedGroup 6 0x45be871916f0c322e6a912c9fb10cd45be3d1861916c62e845a791cd21b9438e5c88b61169a2e345c48b9317ea438a88accbb21c71e8c86ec89b23cd385644d8b6699c738546714ec18a3a4bfa75fcb4d171a2cdc5c48b05163e1e8c88c4ce396ea2e7c5cd8b85172e473428e92131a263b0226dc1ff003e1dc43b5874709b6308c75f8ba117322dd45cf8b9b170a2e5c8e687a30a3a3b0429389a5138626c462192131afe154442183cf042e0e2c1c6883b19c53afe75f90e29847177c3388c910d82308c3024ebf9c2a489442192e11d7e2c0c5be8b7316962de42e691150632437288ac7a3108623744d28d1921bb336458e4ebfa5c23afc68389b3134e18644218b8d1712449c66c91229d7f18645fa4e15a5c2482c927916f222a437468389b3183a269c75f8ccd0b9a147494688da999b50fc5a644db8e8e007c3b5877103fe136c70a8ccca44b46c45c84ccda5c233345cc8b75173e2e6c5c28b97239a1e8c28e86fd134a26c4909849d093e49a2666c47325c23334905867e999b210c24e849f24ee48948d780150026005c55589f313b627244ee83190b9a14743d18f9c89b71dac3388c9109b6067c666520ba5c2493c8b7920b222b2c0c5be8b7316962cd42e691151bdd482e68389bb183a24ec50488870c32482a946cb3d063e2d4a905cb4d166e4fe418f83790c26236a8b7cbf519763aac3ec85cd0a7a2c3c8b78b40a39b2e843ec8b9aa1c72e2c30c8b7a9c2b07fc70a4fa1a5c2341c4d98c1d134e282444193eb0a3a3b0a70ac01f18e24e9a693d201165d32ee5be87d9170532669788bb697eb2e343ec8b9289ab24dc4da84d493e32d6c5c08b1316de34dc5a247d1a4d20054009801713b618644f941ff803e20fc447880b15ae326400f883f111e1fe43eb94211e061dac3a381ff0fa24e14259931f252246a4934801313b627244ee89f30a7a14748e647d1901e1fe425a87c383321b1233fd2e116aa2ee46938bbc89ab341c32444b796c22dcc59b8d37160907fe25281ff235249a400a8013002e276c4e489dd13e607a629e87a32391007e00681e90f86007a046c2bd058613ba00fc1e9001a1fac4478895108e007c70a808d17e9007e00681e90fd6225400f90e315ae13543b9401fa79e003400f81e90fd6431c447883104c614c43b688950326438c29a932d14a212dc33f861b173e227c5b1467f9722227c5b044b78fd64a34a2593c283d312dc0f445ef8fa219fc43641e993e2003400f81e919763e842f78772993332647b851dd8c362d3265dd385113e32ea7d0c9f1001a1db470ac5df0ce2195480f8e15272e3dc43fc880f1f413dc65fa88949c2b19c42ef8d8b28da203c3fb8fa09a4f2ebc5c58b9916f6349c59f4cbb908e34b465d8893284212cc8d34d278f46147418f941c93e33a140f4cbbb17821b4c7b881e90ee62c440068b9d177602345bf853d13e232664078e1493e32d644f8888f112a2d0c418847309b6088490c924113761f2c49d871b1dd6082c5f6c39b165507a67b88b11001a2e745dd86d3178e2d643a38b8f0b9a2fb45d981e90fae1fdc6938b43063e32620f4c7a30da62b4452989f1112a2d0c239831f0442276446d89351366305c1bc92b519d2316407a80f303d22b6a5f6c00d173a2eec5ac8747011a2dfc29e8bed1a4e2d0c8b7c31f21f73eec90c4f71801a2e745dd86d3178e2d643a3876d16fe2ecc3d190fb171e177c3388c911ee219543eb901f291d43ee29e85cd0a3a47247ce87d7063e27c45a14ce38caa338c32e50f3928a1002878c4a3094a4fb284bc20b0e3541ee5dc8b6b1682388c587505584124f9a819cb6b074a2d027e3c0891f8d38b62c191dc9a5f2c943658b2697eb19c426d4a1da7a247f432a44dda896516c04143f58ae22872107c3d727a907fe25184a5235d00865c8861d173d007e00686a7001a07fc10784dd07ea1db49b18021003e1b843f587b517e900860ff83f516fe2eec006820f173a14f426e936316862f1c3b68b110fee5084863883104c62f0401086d30f4233dc90c81471366195c4fb90f297eb43c4a13879927da0a545fa420f801a1a9c10749f1908e4bd4448420f87ea2d640ff8b7f0eda2c445dd800d041e1f0c697940b17822db45ce8d270da614f44f8420f87ea083c5c78b5903fe2dfc3b68b11177602340068747178e2e7429e85cd17da349c5a1831f044238b45b68d8b27da4a343eb87eb28124e245e04e2d96860c7c5dd87110c9611d436486d3126a2f043f5920a97db2d643fb9421112a211c60d8b4317820c7c11086d313b241ea325d4871775083e79483f5177600340ff808d0c962f0436985df16b22dfc3b68b11178e2fb46938b43173a14f4388921916da26cc66b8d8b27da12949468893101620c438d81e5041e2cac1cd8c629b171fe425188949a6f14f43884d27908e32ec44984b327d932ee42384b111252fb61fa8bc7177600340ff808d0c962f0436985df16fe1db4588808928424ba45ce8831108e197c33e853d168633dc90c871b1366083c71649f196861c467118c1f2431192e3f58c1b11290fd60ff800d13e2137435383f489bb1f1c9ff43f583fe27c400693630eda2fb41fa801f803e00843e48cf710162b140a38895111e4d7c998883521f2411200fc00d26c61db43a388310dc61b943258e2117ea126c009801e87eb) (ReplayFast.packedGroup 6 0x4efc8014a5d8632356c493892b11ba1b4c5e2942b25b5054600f93c3238e509452e8b5514962a345658b8b16d22c9c5df8b3f27b211d49c985cd07320ab46ba8af111f624ac07486c9068e214c060883302a25042a12d1c7170a2d3c51f8abf15022ce45b18b2117424f6423a939307320ab457589371f664ffe1f4885a94bb214c418883327fe504473492c702a229745b0941d8c3a2b920a8c85b07d2026409181bd036e33dc0a8871500364efc69c8654a82320cc41886570cba4f449df930f8f961c5225bd30f096d297652e93e7166e28ac5568a6d16622d1c58b8ae11d7f11e475f53ff906620c43da92fb1b2a1c5438b852d142e2fe29f3d3d507462b7a52ed1c714ba2d345ae8b191662450c5714a5da7b24ffc52e8a2b155a29b45a38b1727ce2b8252ec4750b9a287c6bb893519ae27646ad8b28943f2b7c57c8a1f14c22a845798a5d05594ffe51d8abb14fa2e4c58f8b3728ce2ba40788d74a793313c67b933f857a209a985c6e10f6a1c5438b93bf0416080c91352fb8dc21ed438a8717277e081c0fe9226a44324dc47d86d320f50d46a308a490f390a6e781883f003e215461c87f70ff23474644824706a220dc41d85e70bca02041018c4f0536078a1a8c19f2442195c32e858d0aee1b8c41e83510e310e1e1c393f29aeb0c7c1cc8d74835724dc0d54ebf88520c649c94d77863e0e8c6bb4387a67e0e5c75f8387079e0f6c1f283e725ea471c97b8d9f1c1d4bde9b08b989b3f1b2c9b08b751642367c5834ed58c3a2bc21c3c3871086007c4294387a67e3afc1cb838716aa2d4c5a486cb1c1e0f841f48b19238e2bfc76a8b4a9c1f2d3c2fac61d15c50e1e99f8ebf072e4bdc5d78b69167e2e6423a831f0b9a0e1c60a8af107c20fa42fa8c0b177e347433f4387885224d449b89f7131a1b247078d1d177e226c1c38866a5ef4cfc75f839725ee291c5448ac716ce2cf45cb847525ea0f841f48b2516162de4711853d126e1c4415692e11a3a2eda97ad2f5172d4bde99f8ebf0d964bdc5b1842925f60f841f4930b16e94bde3658ebf0b9a4d841f083e9238e263449a86190c913afe5c58b891d7e0f3c1ed83e507ce471c5b989bf25fe2e1275fc01f1e722e2c5a693c917122d341f083e925ee3afc68e8b92a7932e2c5c4862f27fe4f22a06cb7322de2e129ffcb6115d2519c59b8b73170a226c1d1831f0e962e4c60a8d1d187224e45c687d7183a36ea9f3c47927254f561cc839d15c94f265c58a3b15762e245b08ae928ce2cdc5b98b850d9610a418f83a30e96305449a89a713ee250c6bd8cbd20c73f948318400a787007c71a53c1863e41c471153b591f60ab26bac2ad126e35d29c9c3af0192406680c82aca6b74d6c7275389858601b29c2c0b502d603929b4cb5f0c4e2b929afcb4d17122e1436584b6a6a71d3413553258b364c9299fc01f10b54c962c988269b3f10bc6cf531f803e4c761ed885aa62f1d4c58551cfa39e2c7a7c1c16d02e6384432c85ad8b5a1b0a43fcf830bde119200fc01f10fe3632340cc2d0d0218d2989c39b07662b82974c4db16062c1c58786d31f773eec68345c18a8e170296bc01313914a4617782488043008457b5277972641d45d044d5936a1354909504f857a0afc1b14d9580d201ac2b58673143a3652611c0132821007e611801e8beb2c9c5658a8d14962c345aa8b691fbe520c1d69368803f007c0ffcb7b171618645cc401f9846007c0ff8d1d26aa308c2fa8b91003e1dac5da86cb17022d6c0ff87710e8e064c5cf85cd209e4a4466e89f0a09f2cb4a14831925d117d661185f494df037c1f08a6e9b5f36bc4d94d6d8c422b722fac5f51136457c00f876b1ada2e245cb9277209e4b5c97ac61d15dd49de3b58b79172e1a8c98b4d6d803e4fdc36587711ada413c96b91f116062dcc9da8b1d15ce249c18c948aa3e31b2c97a4d6d8d961dc435191f124ee1b2c29e8619160a2cdc9fc8ae9063e48641d38c1f1ad917d600f876b0bea4a365bc8f0d971218645cb45f5803e07fc2fa928d27ee1b2c3b8931316062d7c9da8f0d16394c4e3b892f727b21b2c30c930b960e2d8c59083ad0632367a97bca3b157629f45828b1f16c2298c1d6847926d14a369fb801f0ee207fc66e85f50d961d1c9468b7316ea192459a85cd290224d2946c6cb251a2c1c55f8a81170a2d8c59c851d063e1c44711930b0a7224d43d689a713ee00bc62d914b00614a363658619096d17d69fb86cb003e064c3b8874725224a345818b73276a2c744d289f5124e0c6421781f1116e17d41a5528da5ee1a8c94652ff960a2cdc9fc8b1f224652cc57446a38ee202641f381c102521b1488581a30d454bde365877125ae4bd68b78b07170a2bac5908319085e0ecc6cf52e991ba269462d52d7879e1dc404c81c1025204ac36080fb0cee039a948c6cb01320f6c7db904f222a4a348f8cae716062dcc5ba8b3501e2173418f822120e247c2946d16f24ef4bdc5c2516f8c3218845745115838204a488581a309d9413e4218cd889b7413c58341ff83fe177c33886bd0c02205456b41ff89b607fc00f876b0e8e44545aa8baf177e2ee45c58b7b177a2da428e889b085252a288ac01f0ed6136c0ff874721c64fc48b78b7d17062d7c5a5911516f145be87192e122de2edc5cb8b6719324bf4a1885cd0a7a226c4d98e431319)) (q (ReplayFast.packedGroup 6 0x1a040a886a90d4a27cc3538b9316c21a4c5c890e323b61fbc3d093db19ba4d7a77cc31f1df1401e37090069e3b2d5459f8f1d28b94e863b5885aa0c726cc90c4ed58f42207a52ec83f285527c64f88b9e8bdf085c76245d386121ed43f7881e88cf4e8423385d316aa1b2c3698b4d067a4fc22e9c6a50d5217bc76a86cb0da6174c19e91b11a661dac52e87928bdf418c33a85ef28c33c3c970506390561a9c35286a90d2618bc831946114962b2c8d48bbf16d22ef41658fdf23b2476c44d88850cd219ac50289f712863f9454588cb123a3f2aa30c62f0d261a9c831833d0d961b4c9f8cd330ed629745cd91f18c322df2699cb970c322de2016c02d2129119e9d086a70d4a1aa4349846717162e645aa8bbf0b9a0c6478488dd140a249c6998ed597162e6419e91b11da934ce18c8b8b067a2da421390091ab6226c5788bbd0bde520c2e8c77127fd119e9fb93a10d4e1a4c2e88d3308cd367ea368852994b214c42d884307d5119e33a8871067a21b4163846702aa10943d083190bde1edc6528d9f17422d8c5ba8b97239a11e428e874b2113221c790c527140d367e2e6898d140a18645af8b83197611e44434ca586322d845c28a3b14fa2e4c5c48bf5211211e45828887133a281c59b892b126e23ec1cc8c150bae176479045d1a7421a9c35286a90d2617442e993f10d521a943538693067a17442e991b1194a1dac3b892f5085e0c6419e8d9f23e22dd26cfc5cd0c3223745738b03124e4042652c42f06320cf46cf936117422bac5cb8f4d14ba2ce48e68489194a463a6cfc319067a39e442d83971b3d46c679d81c107ce1dc404c910b025604a407d804d01ce0c2424e8a408ba727cc184940d1e7607041f3877109e2026424e910a8ba30c64317906323622afc5d08a3f15022d8c5cf91d908f2109c44d86690cd640245038a05125623ec4fb89430ba617442f68fe507fe0d2c46381c9115546c68d89460a8db12e442d51b1a36218645c1889b16bd519e93e889b234d51862e68319131a281430c8b5f20122e0aa2dcb671ab62bba9edc30727b5418e18c8b61157628ec5c98b91084e226c8ec847923b640242c38a0513ee250c831544f940a4022a1fc83f09464a524f9c013002e27caa15c4b1252950965318c9d1c45276e0098017002a276a4f9c01513e53c861cc8db9068e07ac790532d8dc21ed499653ef96724f9e30c8b34a7bf0afc41145ef8ed617ba9edc771103d4f5e161871ca78b271446d53c3940a365a9d0c151279d4e6e23b937c9e4f1d34793539388724e4a68dc89b1a35303e18b8c0e9ea322647a852dd91364b729bfc74b27894bee37692fa9b2321246c84c2d985a38e431a52d186e603d407992d0a6eb226c9ba52ff8e964bfa53fc75114fd00b601c802ca15b02548564e53a11a394a999c82b2735130e3a684c2800f21e400346a38d463cea91ac09524694c7e1d693ee9fc3226c7f0421d86560872919c89b2741476644d91d8a3b7226c8ed51ed80d648ca8b4c89b23d941163a491688d5f0cac82242638d5e098a942c74d250947d603591f49cbb01ac72e53038bfe5232718c1a71c614bee41b93d6a5b717949ef52b5866e4cca943c6d3256948fe9438124a3230c648c84dab80ce36aa1c0c30b070148a63e7868ea4430c64a274385870a44ca691c8451a4536463758d90a42b177c9144ed18dde3b42748c3f71d21479e26093e68ab715f42ad4bd7867a2f5a215c84d08552f764248bdca3a70cb491f50f78116485255ac6df156935062818d4080fb0b1c03e44d381260254269507b8fba08949885075814a515a7c1cb8516c22ba46bb8b369c6f2e845ae8af916e232145a3831f20e235da0a8c1512606054469986810cea36344368e371f062fba2f7ca4d0bdd383e7078b4c9f670d1c46189268bdf17bc3e388be9ccb39945c24f39983e1cc26bcc20928dd17d62ec8d78870f080c87b415182a24c7c0a883871e9a05441c3801f1e76008400f8f3b238e38d452e85f5170a2d3c59c8b2117422bac244842f01920e741a3892717e239e47d945f5803e3cec79c85f516993ce600f8f3b1c6a3ce48e3907520f62c9c59f8af1085e1224607507b803e3cec71a8f3920ea471c8e9801f1e7641ec30e8ae0a0f710bc2e6801f1e7612246078af313b224d483d50a1a4322b7283dc85b1cf20e5c8098adc981f03241ce8c0ea0eb471c5c58a3b157629f458f8b37199a2e345fa8ae9085e3a741ce8935126e335c4a189d9140e33c46318a8b0bae221c0e4827b0d3e1a845f24f39a0ea2e4a14dc01724d200540098aa30c3a27ca0a8c01f02a20a6c5cf84b526fd0a6e00f8f3902a22cb45cf8b91177a0e1c00f8e350536297697d8d7485372dbc5a2839916b6109c2e68bc314ba1b4c57b93ff13e105461c381510536007c98584b5276212de25b906f96c61356572862116bd12de67c804b1a6e41ac706906f126e51c425b85cd09aa2cfc18f93da9a6f08241ef90f704ea09c4183824889ab383469b906f126e48846bb907b0c9220ac57e87d90ea61352837c479113610a44ad89fb140e132c89c888305ee1e848374d3795e62b845738add0da634da25bc89b171612dc5fa8c8923ce1e8468544b587c2216a14dc01f107e4f2c4478cf905e60a6c25a50038d86428432c4151870e007c79c81509aeb1b843da87150e2e) (ReplayFast.packedGroup 6 0x4e1467b8e5d00da17246948cee9cf70cac6e1842321f20b84677428f8e32288435486a51fba1dac25a88531aea20c441987d1051e0194172882519de207c35a8cf7028e196c9df85771a6f00747ab428f906a20c4869828f028e313c19d9194851f20d4419883120da108c33b828f0cb64efc7ab471994421aa43528fdd0ed6434c9ff804b1a6e27cc1838cef2286051c38c84250236287e41a88528e33434c7ee8a210d521a943b593ff009634dc4f98e7b060e1a4c93b90c50e32019496493db04e609bc3d08a1e8e33434c7ee8a210d261dac9ff804b1a6e1aa435289f31cf649dc862830719de450c0a38677217e1e844298831106620d432d8423277e0ba438c8273143f07941cb8a1f105620b49458a3b157629f45b08b371df22c7a945d3ef19470c5c628cadf0c3a2c8250fd0c5143e2d8459b889b08fe314468b4a1f9946287c5b18b2115d6226c9454a1fa83a173423f861d143e2bc2651cb331136328a862cb6f168a11fc9c850bf8ed64ffc9ed82ed218a20d42114e7b8f6a1b848554a219fba1daca628a210116171c25e86471cf6504470886730cee4f4467b94bb1d3e0fac15a82bf24a2215273dc5c70ed64ffc708867727a233dc1868e9e9c231b0c85f81c30cae05cc73d4a21a98a4bac7ee90d31c225044a64941b144219cc33b93d1158a52ea510cc19144252ac101820b2995533660c828f050a532e9678082944343e422885c91441506e934941b13b55326a0894278ed63292a08c0990ed6434c25a8853106220cc41a9411028e4b1c7348cf7189e048c38a833b142e4efc20d865500ca12f417286bb10493846975876b27fe012c69b89f3060e33bc8a18677028e38428a1c3070ed633dc03693db040e46ac13749f3a34e46bc93489f324fa2abc551914315554bae80387b5284e34e497554c58ed60534a088852a07740ec96d45078a0e14b2180c30111b1530679d83e70382442c3b78098a64f0f9c993511587ce44523dfc6e1051a1efc3ce51f1a3e22e32a5fc9271b7152f60258274a61f4c3c38a858f00d93ba67748b38a31f0c5c8c754bb84163d1aa5bcbbf17422e0c8e58bb6a96b06142664f7b829a3deca4f54b3862e0e6480751b9a1c6053432387350101438e043808921c53dee35f85891b993c760a68087066212a478e842320be191c20e80fd27a24b3c7bd8081199a07746e68ec500d211c26c6c6751b1a46e493085950d794bb65de8b13168a088497641d5962a2d1c5db8d6f073607c418b81d4a963293c5488acf17f952be5238a89158e2ff2119c307046609caa55c32b286a051c08d519b8dca466a08dc11b0841529e413881d05ce0272a52cb7916f632ec58191511669528e3a98deea9432e445da8b810a3a0aaaa4cc7a31651524618382729ff70cdc7fd548f976a2e045e1874b18b6344e6898d7ea91b219487e93e10f462c928ded1bd295a2212628cae917222c7c21c8c50a9170c5c9c95487910639bc9f0936c9f5b0dcc79a8fac9a6f1dbc69b5335a66a361aa42cb6916362c041358b6aa8eb0e641d08afa9ad70e646b54ca3962e2d0459f8ae11cbe328c6d4546d858e11c2a2ec5990a69510641988549b4b3694441500fa01e21a2a15cf4f08354d762b8935d0cb5505641f8c88a59b0c8c455426986561bbc14a93f1259a1fb400a814d084209a487c53f18fde0a4c96653b58dc20cac1018dfca74b019c1058c4ea7431c6c56b87168d6320fc4e394210d6249a29afd05f05314d3e42183310719396642183d31cb1401e3b59006805b0c5c1cc802d1df11ac6358930b895e224a96bc31711f5488e58283ad166e4fe418b90949f4320fc4e394211f4227cc3588f02a4170c5c23f839925a146e643693a510dd45162569331095e005c96b50e38ae64d3a7d0c4ad24453c764218331071e46e41ca4ef9862e11fc1cc93b49c6f1bb48a24d898ae25054a484ce3970a2e2c5b08b89166e2fd45b9847f0e963e82666c573052a0202340c3db274119fe34081510d521a9463883db199a46a471b867f0e8e216a666c1510d521a9463886a7199a054435286810d4e0f6c3548d89172e49a45ba874b1c6e3a946714e3786121fbc22f84f31f6e064c73b4d8982a21a9c9aa861907b6054435386a50d522cd44ed848910b60c243a387712416117c0c98fb709e533361ed89f318e22e245b9874b17262e14666885b0ee2482ca06809908be442a43fc151096e1a943548b1f164246c49b044b7a7ee473c6c4887f1c6e05443538bbd0ed63be425a8775096d38de71b86d31df30544353876b096a4c2c25b8bc29c6f0544353876b096a33e498584b7009634dc4f84d89a39e36245b48e370d022ef271bcb8b175e05443538bbf1732173435486a523522b2c5258a8d0d2647648ed889b0cbe19a433587a10f461ebc6b28bb9288202f40418cdd0142323478e4d89a39e1a040a886a70d4a1aa43498d8917422d8c5cf8b9724d2476c44d90090f421e8c5038b9b126e1fbc9ed8cdd160e388c59c4d8982a21a9c87186931b1220ac36586d316ce2ed45db8ac7148e47648ed847911364024334866b140a27dc4a18fe52105362687181510d4e1a4c66e85cd1c6e3be46c48b6f168a0c7c30e898d15ee24d425a8e230ee22c4a6c4c89b1b113be62e68ef927cd38de5b88b471c6e0c7c25a898d0ee224d47118b14a1c7))) (q (q (ReplayFast.packedGroup 6 0x91215acee514a2020a0f0c82506063f420e1c08721a6210c1988f19094e191c080839505d20b8c20d8423103e04760a3946c81cb08b4147811d01ca070c1958cdd03c2203c15a84bd0c8e1af4339867721f250ac7a342b590162b5c407808913ae14c4404819904d2064c52886bf21f202048bf93d083c30a3c11681c319ba434c08e80e50e8e07842e485c7102a0ad425e8013235e519c8d38017002a49a44ed91a924fa2abc98c847f2766277215ad0f90656053415a84210cee4f447a7828d158a50d20f0c32b03c212f432387190d7a208c339867727a2286e1628f4683c31f0c0a6832b0e32370c82f8423104611449e88c35293d070e08e80e503c2070c4078a1b0f8612f250dd0d3023a03940e1880f1e323c7414d85b9200619dc50d41c383c20a3c116811d038612f40cc86c507ee08b414790d3023a03940e194a11dd2078425e81990346053404484730e8e02642e48815056a197c33b93d1199a2b141a78ce32286039c28e8123260241bc97b89fb140e226ca434ccd87ee528414687990d9220e497d8421018210945108a1d16c22c7c44d94b2943b193450e8c0f8c322d8a50ec89b2966193e30c8b2086272e5c5b38a4715122b1c1898b248c9b2dd453c8ab7146e2d7c58e83138b9a3be215ac14d1832527c6e68657199a20dc3cc41c3a1a60cc478c8f1d0536171c1898823013a0afc03382b503850c4e2e390d31e3a3c6419889cf19ca43aca3681c38386108435f864f0c9a4f8c9738df683c3434c147822d023a03943a383f70c8e0c4c3eb880f13ae1af49e893fb03c252847748a1d0fda0d3c67184dba2863b044d289b10c32484a0f0c84306623c646fb8101072a07841214313a1a60a3c116811d0c8e03943a383f706265284774906d181e0274160881b057e1c6415a8315066e33fc20f834f19c61af432f84db228614743d1930113f64f828a1cb6711364cba7dccedf297211fc953427384e62aaa774cbbf17262e0c5b88bb7168e2cbc58a843928ea0c5c7dc4c0f981e171c3e84c0f87ee528408e864710461e844e7834f19c63394a3690eb0836107c18a83370d7a136e970865f0c9e473c13993e30a6e450c60792f11d8214744d28f9d1362136c77485cd24322e62607cc0f087246528a1d4ad29721f64974919523924c7c59e42739fa6469c00b91a904e62aba875ce83186a007400a90e38a8e4f8a836c3f7045a0a3c869811d0626528432380e5029a46e49a4834f19c6438c1f58103035206cc8368856a1c7434c8dc814d07ee52843a381b70d8206a432f867327a243ac07493fb20be215c32e8315072e1544871915514424d2c8a1837299c72d8444d8ce2a2ab438c5108c0f06e64bc48a1c935134e3b02871d2e1295a52e43ec91431c2317347dd434f96be226ca524313a1a6191c42183311e323c7438c829b0202171c1ca8e111046090c03e8e66823b1a9435487d081cb08b414790d3023a33e407284bd011205341a7880921c609a41898e31010245549e890f922fd0d3e19592730b9243e421091eb05764f441a787d481cb047425a832b045a0a3c86986470e324a2c4eb941b0b8e3a7c3f68e1119ca4f440728e5ca5170cac73b881f21f24c643ea8ce5058a50d208ec22d023a32928cacb6116d22d8c5af91cb16cd3dee5cf8b91177a2ed48e58b80823b08b404c90d3051e0fdc78c885b10a65284419811d08e612f4044814d036e068c32b81230cbe19cc33b93d101ce2b148bf8e89084a0afc40f87d7218a303e96c915c94432ce49f38b36823b20d408e8719813a0ad415f841a823b191c41a87190fae275c08e8a1d24f904762e38e9f0d7a4f4403e811c943b519c7e991a7184651148d449d7811246e44044719a4e639dc40f85c7143a05340a38fd3234e005c00a8c23235249f45578aab1d121d34139d31f13b908b63b889f321a626743b893ff045a1a94354829b060e012c147827308e6019496482eb27b639dc13787a1058a214c0368835028e108421292770e322d8459b8b91163e39946f647198e32303c5104719a6c22ce2139c77121a609cc429433b858a084a139c3070ee220d419d93db1cee275c41a906d08460a4c672422d8ee24ffc025899d0e32021c1838f7b07be09cc13a92c9045a0814323808327a24b3a7bdc719060e021c3b893ff0096267414790d31ef6019496493db1cee09bc16293d10faa352441988529ef71c643b893ff0096434c7bd8852a3033b1ca5b514397362d8c5908b9718822e7a85fd4cd27a6195a7bdc3070ee220d419d93db1cee28744ebc14700da51b44eb4a1d906643ac32b433b810e022c17691ab0846106c137814706751c663b8871913e70f7c42d47198ee24ffc025899d21a61c6425e89f30b8e384433b93d1061a3a7c15d82c528da09bc8c0841a8e33022438c8199143a20240a6877121a63dec429867727a220d4186881f057651b42104a1d8e3211cc0a6877127fe267486988b3106620d432b8a1d0cbe0a34210842510b642fc862c4b9165d42fe6948a21181e2d8458f8e651cf7226c6f94c0fa6c2303a694cb3926c22cda607ca3f157e2a045b18b2129162baa510cb9f17222cb46078af68e3305343b893ff133a434c3238103035206cc8368852851f1dac7ee8a210d4a1aa438c828f2836509c694806505ca0bac677881f0f964822694ce7b028e) (ReplayFast.packedGroup 6 0x2e5c5d78b250b9a104618b8fba84d7434c0c980e5038639e40f08099045a060c4eb829b0fda4b842dc85c707ee52843eb81ab1d3e1e8413583890822270c3c3827709b7287c20d4411a5c226d41658c0b273252dc189d2e1136a0b2c6058c7f04d10b2e5cb8b79175e2cf4a398b0a84d309a458e426ba00a138c03e913710a9070e3b58e791aea20242e386a50b7206ac6778e9f24ce39cc67b41ab861e4f44361865509ce51020c9d0d301ca039c73c809903561d1c0f0819325c208b40c186470206396c14d824d0f42339487581c324ce106c18a8337010a38fc9f191cf0a6e0a3c13581d4851f2e145c58b7325fe2e22135d2e104d209ac5cb8baf19323842135d2f707121f648e4426996f62cd45be8b7904d62c0a0e1c06b0ce6070a126c5c70d1e2b5c9e892cf0d86151c0df8e7500d908b635186a9264d064e73c80990326499c3839115107220ec0c18d8923720a6a0f0c84306620f3c78c8cc9071a42748db41ab81ce434c79d8c790306191c0d581031cb60a6c2e38825103a0c3c9e887d503874b3c2b190e28357060c8dc829b0b8e273c40e41838d4a1aa414d40e78ed639e407385c924ce06ac40f8183061e285c1068337083506ae2e492670f9633dc40c93d1037e051c520817c83071dac70d85070e2d039e412881d061e33dc9e88f6c81cb434c147822d01ca039c1958cdd03061fbc17682f30836109487c84510b9219cc0d58747038506ae25a868c83070a3c11680e719ba0394869818308e60b9417581ab0e8e078412685c9102a43e4904853303ca09a49aa92e122860d3c6718c5b134a320c4d882cb0626226c43d8b691a0e2d8a189c61923ad0b2e96c888484d34b845c88bbd17962d145898221291d093686980e501ce0a3c1168cdd03060bac17281ab03c21d1c94187a119ca0934134869326aa450c1a78ce30a3a149c50392d9237909a6175832b04d244a4a1a82c51fa109a687c840b00fa163c32c424d97964db47bd41e1a7e209a40c986ed21f244a404141ab9cee207c87c92092252019c50d4183811614c40d5842503061d1c15a81c3a7e64d548a192d9069e338c28e91d7295247c20c1c1ab21f2172425a818283570cac6e1841b028e053c7a794348307022c2988825103a0b8418181e119ca4f44346411da62e2eba073c0e5045a434c14783f701ce1f5c3f782ed05e60bc497081c329423ba41a78ce309b6302c1898b3c81cf039411690d3051e0fdc0d58693023a11cc25382e505de0baca508ee901ce1d1c96c8885140e28144d4893713ee34442088a21049a060c63f834e83070b2c043808b28961e645fc86c91062020c42b9129072e0fac2128109030509365c58b6124462c7a0c1c355110a28144fb88690b0e283445d8a07126e26a4326831318b619ac3d78c0f2612132c26688c511ea24840d882fd030609341bb44118e8e3ba404585310f42219c212934b225210441a78ec119c510460c985351869039e1fb90d329421a4c04c8825103e1ae43d08ca510a620d40739129084a4b641aac88518ba219a08ec1ab0d2603940458531045a0264869828f07ee047435c85c90d6a10443a382b506aa0a3c34980e5010e022c869884306623c64010903b1b363abc1ca821720d64b641c487cd25ee2e2a208c08b194a214c78c88350472039c00d841081cf39240918e6901ce05dc08d4239906a20c41498e54823b06ac34980e5011614c411690d3051e0fdc11c8747056a04741aad4a11dd24b641a78ce3237a31fc503411d810e022c869884306623c6481d8d9b1d5e0e5417482e30836108c08e8822856b0a4c0c981e122a64adc0a782b48473209440e82e10606078467287d528da163c2cc841b225220e441d833706a907863dc8e890a6a051c95e82b48387210c1988f19072a427421141ab81ca08b4869828f07ee070c3a381e108e6129c17594a11dd208e49a38815144206ac1a78ce3228631fc6e686f112b6281c3d787a30f5a226ca3a930919a2293c5489375165106ae0458531010e512c528879926b2020c36488311072053c60c91290cbe109442b83970c9e2e2c5b08b1f2446226c0d5464f8c9a287406080bf01d2303c44d8df30c9d08e62538ee908e64a0c3d089cf069e338c8a18c7f199a1bc20f0c1c30e8e03940458531045a434c14783f70c8e078440d85c9268e0ad411c94a11dd20d3c671914318fe3b044fd89a50de2226c8eb8ac50cbe5232562c9b125c2022ca6682f5048a00747338577084a19542e588dd10ce35c476f933317711bc65b48b0116362dac1358b328473434c147864701ca021c045822d10860cc478c802102024b6c1ca8df7042e0ba411c86f10a22106c32a84250cbe4d545628d4913f626d463f92fd17162fd49cc4d49a7c221ac43487a31c2931fe4d489b51d824bf2562cb7b16ea2d7c65d8b7d16f2502444d8c7f1365078635e93d1050a0c0c41182f500fa399c20d83310489070e072808b0a6208b404c90d3051e0fdc0e194a11dd207842e48535158a11cc17282ef103e1e845108d49069e37346714d499d121eec61a86770bce35226e6d2e10626302c28e9301290a333650389fb11362f9c6938882986b021c0458a510f76020c10a86ef25692b160f085c90386021c8698647020e2b1433b86bb01ce048c6524ac5a99a42fc0a3806d0606207c17a946d1cce)) (q (ReplayFast.packedGroup 6 0x49fc3034d69862e109c6b450bba0be46ec20e4f9190ca21a42c0815b249112de68b847f096e281a6b4cf911ad139367269451110542a6a2c806c8d63178c35847c590e21f1471c506f844245ca836c20b00d941ae0eb85bca07f14e429d8be4821b0c5c4d289af17e22454647917304aa04341a4503b86fa180222ac86f10da115471c5035914a10dc6b250199eaa0c6c3d886db1319405621c9018a00b07542bb41af8996133417c81ae87030e04036400d84c60032801c5cf0b9a2e527e8cfb7253a01b27d1c01b020d3e860d184be8f83269c89381eb0f8227dc3668dfb1ae238b419f8441131a231c7b386dc9f1f16cc2df86c49ef730b48544f7181c20f8491e812a9e8f18845d04f37813a0b84172841a9e57216c1f492769e3b10e423f90fd055a40544ff4ef7875e11fc88b8ea9926e0ab26fcc58d00d936fe23f9131243d21fe13f87888d4f36fc5c7426384c61a9c43f8ea887470e8c57a4a8f8f762a3c40f42c185820b1c27748f7908a37e20abc18102ae23da754cea904c64f3a774cae3231e2c62760c7a90f56231a4eec017002600544ee43bf96020efc5724eaf84061c5a754c2631d0906d60da93069d371fe46ba487f90fe054273ad3e92869399e2848544819b3cdc0664e5b8f96208272ac6df1e5539261188d229c7f0f741364e3b827607242024e1583ba0902708cb39073e2c82704c13b08090ade3758a6a85330adc14c4c578652315a6f9c2372535315e07e8c569b9b477c59e4dbf96fe14745d94daf88523e8a6cdc6df230536561d28b669b1b313c103806c97a70e945e94d8989d613c49338fb7058e05cc2374d75908e4e2a6a4cbf916f61d545d74931884e24c2283c2f70a0d3486187881e9a270d1c57d4ce3a496213a666c93522e532ee554903f15491d16183874498ff4d045a94c6d80fa48c25e7cbd7179e2caa61dd45f23fe2b7a524c20704d9287610190e889bb2f0c3668bb4870b0b8452442638d4e30ec50e85df0fd62254447883104c631fc00f8d951ee20e143388c91285e4c843da84dd18d931fe1268e3a98f32924a2a4c6d8e2e29243cc4c5d97f21d3c3a886e10f6a40d45814c57878e0e3a623d25f16d130ee62385df0d4e19c432a8c911876171c7058f710ff23e3c3604c478d4e32440a685df0ce2195461d85c90b8e15dc71f84ad22f930ee33894968fbb1d2c893937f03d61f743ed8be4986b0c2c74d4c2b861a081413a4c23809609ba607c6e504021c5a5fcc7490e9e2de25fac0df06c92fae1868275058a20825c8cbb917362df4a398b0e958b2ed45968d93162529467778c248e1f1c3c56b4a1f96b64df45b74a1d908a1fc4353888e94371b7c294919b143620f226dc8450dd2136a50dc339008127c65e08bb30f462f1a4ebc7550eae2c0a4e7c439184921fe3f88c3890f70cdc6234807875a2b72385c33318551c1e21c94b28de31b2c18b921903e236ba358c0d30c0d1a0680f879b203e1c2c3cf467f8c42276a327cb6915ca2d8c5af8b010a8e2cca326c9f11779191ea418b548b6b128c40345478a7a08841d380f1219a4862273c76509cd14de3ff90ba8a6b08dc1e98e8f1bcd14ce3ff879e89cf1fc4922426b84d62c9226dc8050a861cea25bc9371ad5119e6248014882336fc44043898f423dca189cb6f08fe2d12173c5bb0b7e1cea15ad35f08450a6e17382e30e790a3e5d08b2f168e3a7457c426b971207a4a2d426999420542126c28d0f761e62116c0691d5107860f08cdf18761cf2021c7851a42220a020c04100861d020f4cb25062e2cf20f0c74123561cea0eac5b90b6a1cea0a8c0210d4e05446c6883f111e1f5c9e584af095a07547d094211a3a1ac44ed9331002e308c00991a9235e07a44ee41d5a32600820e1c3e118ad06ae93384ec832732ec5bd41838da61e1a072c3171ded0086426802108ce12dc43f86810cfe4fda010c0e500420cac69e844707b60d7c0c18495032606ac9c284211cf23d3a0d5cf3b222a1dc404c419387b6060c24a8499088e34f463694c10406082c419938527a2087432d93bf200d060e2238beb09da07049c2402181ca434c1fb80210932125424b81931cf20264a50822d0536060c14785c703561fb44e7824d01cd06ae08e92e103aa136c0f041938ed6530414d85c70d4a039c2dc81ab1d3e1f2c67b93d1037e424a073c5c70d4a209418784df27a21b0a010d0d301ca064c04580872362039c73c802118e20a3c0e187d70fde4b8408e81e103a90476605811d16f10786970826908224bdc76089a51362341c90941c381ca064c0738e790116021c8d890d318e20a3c01085310612070c3a382b525c207843d081d50712139c1358313042e141e13b82f489cf1f6497b426b84d24b84135841125ee344c7604411972e173420841d5977e2e845c18b2f0a7a075226dd2f70fb21e4a208cb97175e2c942088b3c84d72ee45cd91cb1761078618488230b92499c46c81bf0d721aec03694cd0a0d070e1848e77104a499c46c86b90d76214ca66925081cf0c243b580e719de0bb493384da8327434c07283f703261f5c0e18e7901320784a50822d0306275c14d85c70b721fb413587471016204456b914f24ce13bc0df806d0712141c13b828f06264602147cb37163e0c5c1474313a5c20c4c13489c309ce1e1a283ce0923e9139e9708edf0f46) (ReplayFast.packedGroup 6 0x6640d3880d0d893f4603e90929f3320dc3cc85b90f393e263cc879f0b1e15d2072c0e51a2d3e1e0d380129eb710e48a04f598b2e181a7a1c4a71e853c5606e817b0c09049e1f080df024d12ee044808b09750d0e4d4897b11f6316c1a185f69def108420d819f097912b625784ad002539fe65a86051f86035e06b8080983344cc60c80809ceb39a485d40e3852a038a70bc7e50916220a707c6d51eb5372625284a3002537164198cc289b313649354d57978e2f245b6923316b13496215939499cb18845bf4cb5a4564972655c1970d7d320638b8715041614ac0364c7f81c230ae34386048fff423452345e7906a0d722f2c7fd0ffe004a289c49900250ff62f385e501010106020820f0b32166c28983d707fa08c40fd85378ece3202289c0d90bc618221fec0810082083c2cc859b0bc21802107c3d71dc63edc854404187ae20e441a832d065e1d9c020820f195e0ff4294859919ca3f4406f83530a6d0ff63b3883b07ae0c441fe859b0c12037c1a994bc87fb32bc3b3820f1b8a33941eb8fd100da037c0258c2a841f083c1a9832d106a038406f80d90dce0f5c020853707fa144a29bc5990a2701b40258d2487fb20d437385371076163c1fe85130e72012c138420f8dce1d9c655820f106a14dc9168c7e841f0f5c1af820f00fa16643044cab906620ec2f185e128ca07ec0204c7f841e1fa41fe4c6fa19a405c89c47d18f72172440e47c5834e1b023c9d267093213ba330c849046e1d9c0e9462d971e198c5d444fd8fea1fcc00941d38dce18b20c4c945132227ec20083ff0c7a21ac0e984fd0b020a9c78b403d8f2600f49ea8e5710f23a4470b88fb105e25145038c8f1276221c7c38c7313b63eb47078e7f084e100470087d1031207cc5768aa10f8a2bcc6ab8f7d0cc235923e2ce17191e109c3e887750f8900f6365803d19422bc201ec61d007a3e623c9ce5710f23a4470b8a6d155a28ac59e8b3716662b845989393075e03242138b45068e00f4493903d0f2530265758b750c4e2e122d3d16f0b4d30165e3841117912af65a7831f16712abe070806c9557279464189e7130e4492551cc8317e23ae43098f34915322a45724a3d83ae09024f1c1eb000a00441a281631e29276e01b803922e629b216fc88105be22124e4c3e31955268e48c88a7026e515a4c9c5d51f75255600986ab236924be0f8868513c218040608515157923e65a38dff1671233641984b5220e037ca4a922a8f7b1b843de889790da1c542cb88be8fa72f245a1884711211f164a4937d026a0ffc70081f31f1222ec5319067123a245c47c891f03620bf4264403d944a3a8c212803d1c2e1f44493862716961f145af47d19ab6463c59947c597e2189c59a8d7716e91d5e25980128d5f2d945848a63174519fe3cd8c07104614442e385748bf33c3c71c87b710de0ae433a87eb107e330c2fc467b926e23ec3658c7e8bf321b43cc879b0d121bb42ba44539f8e225a10ec08b0979021630086050b321d0a041c45310e20214041867b04d10216229886f10e2166c10e832b00320214602806d0d5e02d48f6408580ce05e4514408388a621bc438859b043a0cac51e82bb1b9201b473a817903b228a2040c08501060204009421d8656114c437887118de32d43e9816f27d2080c10e450b8b7a142c3a045a795ce18745b9446388c621ba273c7571f01115633487a910c909ce67e87e30b4e1cc2088c82b06360c744558f5911a61f94396403d807a1152076c6430b022192058c3b1055901363b38110807b30243e240338632175409b80ed018633c4466892e802f0c642fc4015862e3bda009c0b10cfe2a8c78c867f1546004c00a8017016249a44d18aaf007a469c019927d107e139c71a8a87135646a44ed876b1fa62aac110853d139233a40f886cb136626ec4d389150e021534960403d8cfe2a8c0098015002e02c401e932680672abc058804d0cfe2a8c1f08aab062e0fa47e98397234e11fc0098015002e1f444d1899312aa00cc65091a904e608841b88937055a278c8efc6851e1d01368d38aaf0cfe2a8c05887d11346005c00a8013007a0134789812701be477c4f186850ba23c3c139467f8cfe49a28efc7d1002e00540098993007a2554019804d024e037c0608aab239311fc1cc831720293d0606e81bd024527863428604816302c49f649a393c246a44d191c927d9268e4ed89e12352005c00a80130ea6268c93486210ba22a8a4f0c747002a005c00980b11e8227828e4c74f13b546ee79d931d1fe540ee30f903aa373175c36c898ca1eb0f7c7894f2f865243d22f7c4730bdd381642086df1c0a3cba8dbc8430d4546c61be8604a35f155c3ed8784995332a4427501d80fa05ec37685970a06407403651ab8bc214a4304807d0e354656561826315b11c3e3878ecaa3270694094518397c230c28c0d029244945fe13d83fe990b32148bec2631cad445e210841b033e0192801c47308363a427d5c5450b5e022c88b4e579cae400c5c24e919f563a44a2851559692226c5ad4edf9dbe2d128a9ceeb27ca0dda763cec71795453e44188870d2e438a89bcba317561e8c5d34a9b95362e52898c5c9294d44a659d847f16c9445e3f992729caf400c72b5115952e01b2875cb6f0cc62d82874cb3311362d12871cb9f11362d8a866ce911dd534c614d8d30a17f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x448c9fc83b300fd43fe87f91f5966a2ce48f8c62115c143fe010877121fe477e5818d6d160d43fe79486cb238e1bc411090ff16ea2c7457380f1073641c41ba50ff9e521b2c8e390ff15be459e2a38b20a1ff00843b28f290d96471c37887710e8e07c41cd90ff15c6005c657864ea1ff088403fc04700fd3ca62c993429b97372c9bc4ed39e522c0a6e5d0ff1b9600843b886a381320f9c99386a3034a3b4a87fcc711b95414e3448c8a9df7004c07e849f1df540e637880210eca1dc43a385930af6471c3498c391a3a1f5c97088dd1a26249c7dd86469f0711d47754dcb8042372c3b286f10ee2164c8698c2d1845372e6168dca9e53189c56e4dcba1a600843b286f10ee2164c6e54bad97462c2459d8ba5175a2d94591831704423ca2378c8bf0de2395a794c3a10a9642526b1cba50b9e2e2a497cae90b9e2bb2378c6f119ba1bc478c8843117e00843b287710b26215c1cb8d63105a172c5cb8b07173224bc59046f1a26a172c45f80210ee202643b287470b2632bc7948f0d14de17542bd8ba316ee2c245918b3b174a18441cd86f09e5332bc89a88bf00421d943b887470b263ba4786cb63172e2dd459c8b0717322d3c711854b0bf62c82774c82d105217545bb8b0915da2cec2a38ba49bb72ce42ea8b3a9ac717545bb8cc38c422bb24f0cba10baa2eb2438c57b195e00843b289e1062e21c42bd87710e8e164c8698a2525c2493c52f88db1366281460b90ff172211945bd8b0d1ac62e2a52fd2e1131927862bd943f107e27842528cc30025278641f8a5e90e315ec2c98b79195e3c322d1c2b9057e19fa2a5c939183a244c49a89a70d96088490c81f12582152c7eb457b917e00843b287710b26278489a91c70af62de45ba8b7716f619242ea86cb20e115ee4f0913500421d943b885930af62c2c5a98b97167a2d9c5d7853d0e22477c970457b93c244d401087650ee215ec5a78b2116c62ce45839425173115ee4f09135238e00843b288bf0ee2164c2bd8b2716aa2e945b4864728f6175421389271282257c46e83ff0d924b8413b8f0f0f6e1e7432f92808af7278489a8021117e1dc42bd8b33162e2bf45988b3b0baa005a2bdc59300421dc43b288bf10e2278489a8ddb0a7a1b2c8e385e9021248645118aa516122bfc5808afb0baa11d4a3a84270cf623744178945124e24ec9be85a3068a1a140999053018207cc47291670af622ba6edc9b319ae376c2ea8e0796461abc5a84ddb983a1b2c8e388da93c3434c45f8e5700421d943b8859313c2308c6e5c6191a2534fe5978bb716ba2dc458a8017177d344e5cb8b4f16422d8c58380171731308e5bc8b1d16962c0c5af801716f527865c48b4d160a2e2c58f801716c122fe0108765112f3ca40a8487180421dc41f5885710661f3c81c86851bb627823e7c5a71811008601088528eaf022404388088c6b330c147ca5f04d73a6c3ab417b95ca189c5b0403d96ca11e45a84021807a05ec5f787cf10e2381c2308635219e1edc3d085931066181442191c710824b8441f8021112e395c417898d11b624ec4d98c17023a192416586ff0c32448a01ec5d102f61edc3e790cf10a620fc31a899d238e164c4388e071846210497080211cae20bc49d8c8f17de11847488173084a09ac45f828f1f064d843608b2116c61a4c01e4c239066181205fc0bf0101297e94a8a4d9bce224a45fcb311dd22d3244bcba116422e145838b9717322ce49a98b9a90df22440d3888e81ff1294277403f81fe00fa3e7c17b0f9e164c3db8d3e8ceb2104593831720151196244933a82f721b434488531086210441f8a4d10da21bc0bd859300da1194645926105720b0c15f8e91238e207c74f87d70d0a19d472b885b072e431444b88bf0cf6281c44383fb12ea1b2c417898d127626cc324937f28e125d65cc8697174919ee8e3892b0cf6191a45fc5d11845225e1718249101200746e545a3a38e191c2d18c131a25168e58b8b3d14be2bf22c9c76b0f8e168c44b883110aa21b4437817b057e138403685970b26386c13394a6912f1f1c3b588968b471dac52687c70ed6209c6a688be85c70bc4171881e8ab7168c13f891d12ea01ec34e855aa3db166c1628e8919ee1f5221ace9b086946d618484a309e140d658787a31615266e57d83b71dde3bb41cb8add038234b481a899b24560c3c27984f100fa127c00985c7179a1b1286cc7d722b940d60e08d2d21b2004c07e8ed38382480a696c309255d10d64238d2d1da646d2008c011086a40d41a651eb8d0a21ca884c6e7221146d635580129417282c31e51a9857a0272619c6df1865469e196832f010145ce3fb801281ab03540404de78d56379a8b7c697110d38162808e04a2d31b843da8f449bcf1ab40094beb92c6251a19cc339010109c61f48f1281f708dc3b38de72136068c747927524aa1bac39f80fb0b5e012c5f5821304e145061e8928ea267007437585bca24b1ed484fc6e10e2a1c5c1a88a171a8216e43cc4a1b94363d5a1c2c81d103e171c6a083850f3534de84f87410b7a4dc469b419b901e1b1c0cd86bca19b1fb43f780129fef47f47fb50a98332065c1ca5057a0ae219210ec089043940f65918b1b165e2c5c5908b1f0d2e198c8b4493387360c5c68c89331825405e1958420983f307c6d34fd38fde1fb47e980129dd70c7c8388eea9fa7) (q (ReplayFast.packedGroup 6 0x832400cc131056369a3b7cb4b1d4620047ee88010ed638d45388b190ede2d3c5a58127275929c600b8b5b10021dac5aa876f15fe2cc41108a71169e3cec9d74a7196ba2cc45178ab114e22d247488e068edf2d3c7878f2f07be2c641f483e5166220043b78ae3169228bc5588a71002e2d6c00a8d9e9e5f20043b7885a9e1f39644004b519e5e41541c38a878dc60202400cb51133a2d44400883f1e1e505454390d09e1f2d44400883f19a92d465a88b311e324ec25a8c367100220fc9fb8857072e2bfc5a98b55002e2d6c5a593b12192049c5a48b19238e347c2a58a0318261e8c239846b16ad1a8e73c86a2900320045988b4f002e2d6c5ae8a2f156229c45a887711cf2174442d8b4915c60f7c00a8b1896a32d545a98aff0e9a4fdc4008b31169e1b2c5a5853d0c42486457189b31376049c4d389151632470c732854d0e0120066388b4f16ba2d549fb801722aa2d244218b5b16a628bc5588a7119ba3c644ce88531632470c571880115fe1d1c3db8fe116961eb43d18cbf16ae27ec50382ad1ba23e7c722848117c623143338fe916a13a8e9fa8b4c8f6f3d2c5f3468b83820f3427845a384c61edc3f58f0f0d1638e434485a31d4546be2d582d3119d18a63148ae28c6b211c31a4455a29611546b28d1b1efa220a8cbc65f0c15464e3f2917e97fb3d448228bfc9c8b120c722517f8902220a89ac90b045143fe9158600a1af0c7c45588a711a612148bf507f8c0a0cd4069504382a620f23f3c0250fcd06be1dc81ae9c0f0e64703410d874e043281cc87929490d3e43c834ea04b036494b4a51867a29422a5c7590a9539fe0a98e7e9ad30e646b44fc3909a001a4e7c89f139d3ca60a98f2880ff007403f4f5b875e3d6a7a1c6d3235d178e1fe93668bc30cc47a143358bc23f0a0a9c5e10669036619981528103036404041438286020209ec13d010105260a4808081a7034c04040d181a202020a7c14f010102de05b8080866b178c04040b5816a02020a9c335010102ee05d808081430284040401b8036054a081c01b0205006600c81528203006408041078032041a7fbcae915da3f0457b4fcfa1d62d920b9c3391ba505a60b9816901c50c4e1898bca9f63277c58b4f7196ca173c5b04f61a616004a4aad1b309662552794c6871cfd38367068ae516020e9c5994a9395263ac40404f1d8d2e2ce423f8b629e1b4b145c54a6fa7a23fda0a2c145010103561c380d506bd0ce619b83388bd720a443285eb0df91ac629e85d50da62764831432f87ce07049939193236d049e06f83e101323dc46e08127032e1ac40838a6f065e14ac6a8938906c11ac609383e11b82065c35881069d53037c9ee4e99862e1b2c1cd874d1ec109ce3a68221121e24d44d98a0504a6429c942827324693996110839b0e9a410a703cea92049372e3658c21221e281c1908323126e26d41bb944d19d1353e1d083171a9d2fde83f834c8fcf18fc31e815909ee2fda03cc07700f21f9a6a7c1f1185934fe18b81f111ba52fa679c31703e23e9a661ccf3068930b615684391d312eb60d381e0945b1dc442d826907d20f7c4834a259f9e1c1245fc4fd0e7d0f4e3b483d3117d00ce0198ae1162e0ebc59949df963611fc5974907a09a3b2c33891be917f28b46a782bd042521c61778246900f0c5c401c3ad1e3920064008ae5100e2b7a400c80107660ebc580480196360ee457d46f18cc638722fcc8011006004a2c9c13f084515ee5768ba5170e2ddc5918b3b13be2c2203fc6e5253d00ce8f393d5163500862ab90d6802f01fc63890d300fe15ec00b8b4f1e324eb200bc57b00fe22fc78c801719862e5200bc57b0bf201fc78c83670de200843b287710e8e164c689801714962ebc5468b0d15e22da4a418b27008e07c41d9892d191e109c18c8913105e00cc96091970da23ec417c89068bf70c6447e40178b2600843b887650de215ec2fc8d1300fe3c643108aef15ba3c6c00b8ade8bf3337403f457b80fe1bc401087650ee2164c66e8c2280ff1bc4010877101321d942c9807f10e2289489a8a6f184621c451280210ee2164c04c807f14de15ec89a85fb117e1d945d68b0b16a62cf45b383fb172e2edc29e85f925c21c425d6c871144a00843b88593013201fc537857b0d261d9489a85fb0de222fc3a38f0d185a4dfc3eb8c391a7e1a5c5d64caf96121a5c58a4c2d944a00843b88593013201fc4388a6f226a22fc4d98cd71c0e21c451280210ee2164c04c807f14de15ec3498765226a1bc434b8d3f18721a1493c4a2590e217ec6e580210ee2164c5c48b73160a2cdc5b086cb170a14f438890d3169921c62fd8dcb0de200843b287710b2632bc5c48b73160a2cdc5c286cb0a7a48644d990d3144a30b48e38a5e8bf7372c0108765171632bc6e580210eca2e2c89a8b7b0b2601fc3b8809914de17ec81c8bbe8bf7372c0108765171601fc45f87710132164c53789750af501fe010876500fe020e5bd8af10c422e6203fc07f0bf601fc0418dcb00421dc42c98b8916e62c1459b8ae9169a1b2c18f8547170901fe6e580210eca1dc43a38f2900fe44d45b98b0517162cdc5748b1f22464fe41d98047062e3994669407f9b961bc445f80210eca01fc5938b7b167e2e2c4388975177e32bc81c407fa38e3ca46e586f100421dc43a386cb21fe2dcc5828ae9163e) (ReplayFast.packedGroup 6 0x3ec457d889b1842368c609435f81020d7a718c10b251137a60f88b0097c32f8443245ef87921d342f74c1990860cc471b8c1895972da45468acb14962cfca568d4e9833177c4218df71ffa30640a785e10cb640040098e311bd140ae217918e9f731fa43cc4f61887e40ac7fc4a4d907618022dac8450b6a2932522d155119e3df45224eff8c462b9262ac36504163154303835f0a52469a1b2c3611dfe0d92781c0cf000a41d277fc8392356469a543c6e5150d3b7e294871a9d5b379c7b04dcd9b9a2b7a689c74d04424a146e54c238cce231a0e1c83f1982070a3e1c62115e51646036922b0d7a164430041c3838638d46118f0305e61fdc40787c30025308e0e187f91bcd307e59d8663166d0fae5b78b45177a2c4c3658c1f1c450be6179940e83870be41f58cdd1672070c4e3d22515c10be61f5883f10ae0f7c1cb8e3519ba070c66c928f05f2098c4e38ca1010529763108af0938f1dbc18f87470e3e1b2c327801708ea19342358b0915ba2c1c23ec5d5222511ae21484750d961c7c18f822120263e0c49a89391dd2269c4a18913172a2dd455f8a8115d635ec20085db0bba011c0998fb887d7328423e8b991c6a1dc41318ca108fa2e942ea9145167e20fc947876f164e11ac5b4842728f60be45658a4b151a215c71a8a5d07d62c3433d80171a7e25145de86c925c22a2c68e82770d261e640c488151d12197c839446b84c6328423e9145167e2c9c71a8747107e215c17c90c907ca2c3400b89c7177a11ac2d092e117323ba4679447d907e215c1cb8e350e8e451452e8ca1251e1dbc17c82630d9611f486483e5002e271c235871118462cd459d8b39168a2d0476f922d1d5a4bfa611cc23160e2e7c928911898471b2c77488db11ba30744938c23160629cc5c04c238a7a18848504711962e2c7456f916715f511f617c86cb107e38d48a2928f0ede11f458b8b1d16361dc457d91e50e2111f671a877105f220fc42b83971c6a451452e8ca1251e098c23e8263107e4a3c3b78d1310ae0e5c2ea8c229a272ddc59d8b0916ca152c7114c2396ea51c45b18b390a962c1a23ec6cb002e19343a3876f1a2623ec46d898d11ba308c4a28c171226307449a89270a7a3eec6888d7b197644843578c6314e62a7c16e81eb03e62c0423a847d26fa04cc78b88c50a2e3bfc27f5145907e00aa7a9ca771b9b2c846bac6211639297641f928f238e00ae015886f1aea004a17cca5d05f23c0ca1f8de6985306e40094a5d85f2271e25184a50026379c61442f9907e0be44e384b11bce223c17c89c7096712c42599172938f0be47818a5d1bcd0be641f82f9138e4a3c3fb914485f337343b792b5002e2ed49a58b2516ce2cf41cc81e904c62e8c5238a89158e20fc71a90d119421dc40848baf16164d0449a893713ee335c4a18e0f12b646747a98a8b26fa072478b8133026a04dc33288a7115621ac47a891b0f5206c414082f909914ad60e19342a4eb4dc469a4c29907e30a2927d481166949269898adf074e2c5a7a4cf491a6d491611f80b8a47b18845bc4f8384423e0a4e3c9c71bce3c0a916cc71097117be19490e1136628146bf85ef1cdd12e625c91f4a44b188459a44b99e322cf45a086cd0212168459a922507ce0fa41f08b3315fa29dc3ac8d55205e10e43db876f13f6226c4358ca12692367c25c865f251e271c0cd9172a44b3c6459e8b351e262cfc3a586a31666168442b85d1107e049c57e9349162e226c3db45a18b4248f216ec72f05ba1caa81ac4832969168642e85a1249e27c26a8c3c71aa116862d09244859f0b3c4344fb9806209522cbc0690b92165c34645a1a4a249d492492e110ba14f495b8edf244a44dc1318ec71f72168450389b5243228b481a45a1a4a24f1c42e82631d8e226c92481510bbe221434985a0a44b217495b8edf24ea14f492492e10baa4ad481a92190c4226cc60e922514124af4763898d107e0c5c4d5922ca56b174495a52bda4a24f1c7dc889b18414ade3108f1924494ad63109224a55f0c5c0f88273131a172c74c4f3d8f56397c7378f3d1b0d3a063338e80a4eb492493a52a7834a3d0294fd22b20a149ce3fc8773103d494642e927324a227c2939d29524e54a5e3a6831703e20d144968927183a2fc46d3887d18254a5678c86a2a51f38846f3888ea51706e440985c90f25497e356925ea4ff1d9c11b873ea4934914650885d249149f627e8cdf0e7d49e60d286c4a2db012c8b65277903e3a7c4045275975e1e8c5dc5273a44a4914310923ca4df1de431e52698d8e0c3c9154d3b89fa34ec92e525f894a49ba92ec4fd00260c2440f52558f561e8ca575251a47a493e30f9244a49327c430f923ca48b2e6c3d18b96a47b2df43d18b78a463127424f8012a45b5264592522595e61e8c57752099f6e13b427581bf24070c3c03640b99bce225200dc01b033a006200dc0b9033a006a8ffc8330c013c8e4188f22a3fb1ad49b8860081ff06e407f4f0ba3f2530c6f34cfd99fa1f8c78551e7873e0c5c8534e7d862e0e7c2208e7d1951470e3b39100816311fc05851bf8a2a0d248dbc0c10c15455634e848311093f7644786ab1b913c060e089c88a6b10e47e043d38f5e231a199c7690a6a3c04199832900960f4a7a5c7171e5f3204787c20b04063ca2751ceb301011dbe650876e95c7140c3004a7183ae))) (q (q (ReplayFast.packedGroup 6 0x9d26cfc0c11b3d356e4a18f5d0efe356a6d7c6371ece07249104d9f8b9618126b4c79b0f2e09dc4188db307fd356e78b840485ab070c16a4d358baa2762699c2b124e2419216ac2d51ade1dc46cf4ccf85aa070c6b787711e550b9e1738bac958732144c64a9f8d922632357c27703ba37541ff463b85aa1dac6cf44cf9826088479c42d58d5e133c66b842f06320b5431d8b670ed6216c1cb8c63068e07940608c768c771abc65084cf05aa2da466b842f06321b2c4c6863b160229cc1d9839b1f2d18ee19e85d1133a00cc5b183470baa03048268b6485ab1abc65083331286335c2178319067a31c473c86a314ce318c1a381e5018241345618a7318ee2e8c31d8a89153e393c24482d5151531de3b58cc1106220cc6158c4e8c77383c7ae8baf22d22ee216accd718e239e43518a67068e02940ac81e70182079463989f71f8a22ac332891b10d61e843d4906705aa0b641b88937140e221c31d898d0d923d1482683fa9587335c217831914ce0d1c6318c730666250c4fb8afd15ba29945868b091c9e12240618e0f15160a8c0e48f17114a199447f886b0f5a07da533c33d24922bf41ce8adc94c701dc09d46af84d2133c4fb842f10ba1abc5338f711f9e2d945b0886b1586298c36f8b669587133c5198a751331299e3578cd71e0e299c1cb83e5079e318c0f28ac3251a1d8436f8d35189a00747024ac3885e0c641a38c63067a29cc7b4912294cf3c4c357c4cf19ae10bc18c86af14ce2e1c5d18b6515862bb48159011167639645844ac38ed63cea533c6af099e335c18c8a6716c22e245c5876b1e9a2cdc79d8ae91cae0e744ec8c63171a07948b44a678b9e3c243648a638cc634cc4fb842f10d61e8466b876b0e2e07946678e008d5f27dc217885d0d5e292c5c58a8d174a3c346b1886b13331e8c3d687af0666250c66b842f06323c247aa86cf0df23c5ca2b8fbd23ed1abe18c86cb1cae2632267c94313ee0c6444d8c3708f243f43d08a8b262a09dc26786f30b42266453186af171605443658fd5170d1abe44d8479128627dc61b84cf0de6168435783190bbe36bc98a812d21fa197c32d86f314cd1abe4fb90fd186e1e844a18479151609dc26786f30b42298c32f931509821abc459883110661e643ce87ed1a821802357c6f319ae0c6419e83f70d5e422c32349998982335c4fb842f063217a46ad8fc113320544531c6e71f71266666b89f7085e217435785d11fed133e4fb90fd128611e498a815d186e161c3d0831911363f941998cd7085e21742678c7318c60d1c46581e513961ec43ba85a11ee626642f485ed02a24c14786499993ee30dc18c894308f2226c7f290fd0b0e0ccc98a815d19ae133c63988cb13961ec4545877f00be2664336c9f721fa250c23c931502ba30dc2c38319131a18dc33644cf872e0eb426791c11616210c63b44cf875e0e642e88ae11cb22bba199c85915a24ba48ca8ab306662aec42c8ad1012a024c66b89f7085e226c61b84790f42133c4ab8c8314c62a9456180c11ad226745564ac3957e30848268ac294c711e444d807300e201bc0298093009e01442178a63075a2b1c63181e522d23dcca58895d1ec5465642c8ad119ae46546318e79154a07c4563876b1e762adc55f862115414ba60e18ad8a32b31c455686a3073a2a82845c6cb1fab18dc4c64f1f81820d2c0f293a10e3a1b849814cb399ae3f5242ccab70c3e2afa199c33325de2b42199c3331586173c4fb8859085e21ac039807100de014c02780510632070c56c90fd156632cc7b189d9131a1b2c56387b10ed6272c79d861d211532ce4fb885903862b6487e8ab30eca3cec550861d8c3a2afa199c9f710b217a466b862f02a2465487e8ab306661d940648f3b154121662f48cd70cc62b0c9778ad102a2210419980c101922a8442c8cc1158d216666b85d1154a29cc53183971566026478f43338bd20544039807100de014c0278051085e0c641a3834b072e0ccc5508859295e07c41388aa4866717a40a88841085e0c641d9902b1ab62a945568ab3196628b43738332a0cb1be48325197a32e3572973c5850b0621aa96dc66719514b6603580670d21375e6eb8864a18b35bc1ef90c4a59f0f4484e475b8eb62e0a962c42919514b063388150a57b213c3a78b8291b3236400952b78a0238a2006c75f00194ad63b3800c885b10b4a2b52858da20c9619288dca4a31814303901d0a5d354e338814d0d52354a916c0d30c0d489600e86ef21913cf63d48f3ca3cb0b0c0bb806ca23f11fc6104f1d91023c744414be1a50a1f94240911e8a3f1eb45f0851ea357198c34b91d89e3b3c74894518f974e198c5c64e979d2e2e128b9c0d70c092fde0f883ad087237443db8cc313f61ebc18e831b12562fdc8615167867220f283bc20100d9315606f8c549e8f3a644d94d6f97064d546b78cdd024e3d1c57c468d8b921a326b7cb83162a32845df8753002e2f2c04c8b2f1b3e1dac5db81f1174214f47a38af91e322d1c83b8d6f16e226cc66b919ca28b034c30250a1908637dc1988eb102a60a548648f99214141de5c1832f1e0a41da890c1b90f251a36341868ca233067c00c4c0786562a4c14a8c0701c543263cc879d0b7215d2850c22d20eb106c2549001894e004a7fec06b0b36529a71bc08b010e1aca6d1c87906ce2c6c5938b211646) (ReplayFast.packedGroup 6 0x1dd43d585a10582293c6398c63068e3fb4760805f139a31d40018595150a3f0453e4595863216545c385ed018a32ce80d898c80071eac2c38003203216542f68b8698eb27dc0f091890f42072c2da87750b420b045278a9f10dd293e19e8397076a266c188876d198e207c3fc8013094a3ad2437c9f7085e21a432f8cb28b2b161c1998943085e0c644378daf13190b064fb81e123121e840e585b50eea168421788690cbe098c16a8cd7063231d41cb843516860e7457a81c120a246d46f341cb93ee07848c487a104c60b5418c859503960b042d08bc10f56293c01587f11cb131d663181e51ee63962527c2d50666250c66b842f06322d0c6dc847503ca2a2c98a8f7304fa3ef2160c1cb0b2a0b044fb81e123121e843f58f388397165416089f7085e078443491890b0e0ccc4a18cd706320ec46b3898d18e60d1c7f68f612102072c36488c721061dd44ec86d90efe16841ff840508e611d405288ab151a29b442287f10ebe49122cac2c113ee10bc0f088692312161c3d082630666250c18c8a3314ea2d944c686c90b2a21bc5b5879904ee293ca3b83fe949f0c64217894313ee07848c487a10582165419988690b0e28cc53a826316ca26344378b6b1ad221747e7865f0d561ab4a258d4102a61802437c6db0f56356a2cac7eb0fe22dac4ec8b688583098c1608fdd16c90b064fb842f03c221a48c4858704c60b54199894319ae0c64160862d0762359c63983471fda0ac42f686dd118e29f46d742c183c217a413182d518ea27dc21788692312161c199894319ae0c641d88d6718e63fb415886dd118e17545408dae83c3098c16a81e105823f542ea8e111fcd0b0643781e113ee10bc52787a110d6197c42e8319067a0fdc1608de709460c244ee83970b2931d65d48a5f8baa2e724eec4eb258636222cac5cb19ae3de2160c9f7085e293c3d0886b0cbe362c2ca8d8b058121be8be81e085831fdc614909283c30c6452781e1131a227c4fb842f0f4221ac52f826310ba0b047e7886f1e1a21147cb486f8da61b2c8c787b50fa72e243318ba285830c6452781e1131a227c16a89f7085e1e844358a5f0cbe21bc4ee82c11b16165644a84a50fa50b066f382c10b2a1b1a5d6c6cb172d165622f81bf19ee4b82160cde70946165440c86b9058127765b486d30d9627743da8b6685830b040368a410c0a2a7e730815290df0c6452781e1131a1b2444f8cd710de1aac6f38cb1108a43045d684a30ebe2c04a298b6690df0c6452789f7085e1e844358a5f108a223a3e9cc750025078618c82d513ee10bc3d0886b14be098c3168a9f0fa6211443781e08fa72eec72c8bc1131a1ed43658bb283c307843558ce083c3211416a801321822c443e98d3108ce078439d815323fa22523e9c87905aa335c3af8bb314e640c41cd90f10fa5297e32f87eb0fe21fdc3fc880d1bce004c36181b319ee297a527c26305aa0c645278d350fe2396469a87f70ff2004c3f88a4f04c60b5418c889f1a8e12945b48fe713b1351e6a38d350fee1fe400987f1149e1dd466b842f10ba0c6419e89d914be311c0dc895303ca38041cb83b509e20c444cd49538ff2379c79587f70026254c38b4d47913e34d4527826305aa3f9c3fb87f9002606e46f38f2b04c621e466b89f7085e0c6421a8ddb073e351c64285cb0eea0e7c1a380c10d8a1814407865f0e2e16844354fe79faa3f762ea8b629cb339645d44be5952a294c5f24fd59752227c5b24fbd9382250c54a8a5317522d0c5dd8f5d026a04dc78b90d70f523d0a7a2c81d103e1cf439d85c7053645c41204e11913e2e7269aca4f10f20b5466b842f06320cf41fb802b1e8a3e5c41988451a6a2e745cc8e1113b20d1c7ea8c849a6b3e5c42282d504c60c647de8bbb1a6a2ea27decf97108a20cc015826310f2335c21783191f7a32146ed839f068e3f5606084df1bce530c35a860489bf22546e48cc70b8e0c3c26f922b0d853ef618c89d929353e5e7ee88909e8b098c7cb889f16ca2d8c2ea89d9131a2da4366884519623d145b34f9784c62ea45ce85d513b226345dd86cd108a32c45d98f45911e114c0d38cdf1b35293e13182d5085e0c642da89dd0fd6293c5d48b9d16da175479ccf390057211c0154f3985aa250c18c8b43131a11d43648fe71515293e3f589431ad21544131898710ba227c5b28b630baa2634364879904ee0ffc2398891112a20cc34986ab0c7a350432f86011f9d27765e0889f16d516d613182d50666250c66b89f7085e0c644ee85b5178216845d38a91149e2ec479c945310d6318c58786650cce07cc4638daf14be1d9c784d25f1a7516d616a89430fd63d142da80b91e120c249398f6987c634927a2c47309462a2c6f3827721da223a784c7eb28f202e422f91b493bb0b5466b842f067a27740f28e011e123ce65e08f39076e07045794c018dc2300279cc33d17820ed41cf83b713362d0457984a1139127764ee84a50946004c6f38cc70b8e2b0e26f86c493bb2b0c6c59479112a1fdc4ee89530e2e3cae418889292a706e44a94ac390f2335c21783190d56379c3fc94c306121ad435c84f1072e0d1c0608f2b0e36182c3648ac29e57098c16a8943085e0c646a08d69298e2f02784c6e10fd61e6450b8f078eda440272ccbbb1a6a2e72702c5b71a821c6a6eac9d9177536ce3b683110796)) (q (ReplayFast.packedGroup 6 0x9c19981cb1845003600692b504be2eca064c2d5152a02a40138333128610bc18c86670cca031c200922105463c92063c6650cce0b5454a80a906660c6431b8137018e2c443b6876717662eec0f989ea818f2a5401381f11f8a2ecc3af8e0f1775031616a8d248153000c16a8cd7085e0c64700834b072e02a454180c5018e0cec57a839d01920ecc5a18b8f16220c443b682331d3e3a842e387cb19ee48ac98d433b80060b5418c842f19ae38041a580c101520314541833b16220e6c5a1809913a50cee00182d501522a0c0e080c7063210bc66b8e01069603040628a95072e0ccc4a189f706221db44e480c308e62a2c98a8159014a084c0098cdf05e6174c524826d103e2f040fe87a104f209f4435822f171e0a9e0a99246845f009433485ed1966231a109c1c1045e2722063c00305aa0c642178cd71c020d2c06080a9018a2f2454183970666250c4d3833d07ee031c5a18e4f07360e740ac80a516222bd418881c109e24e9c109822f834645aa109caf503820c442788feb0182004c66f82f3045e084c8b5422f96fe2ecc0608025045e17a406788e3054e1d1c37f8d7b07a50a9e136881f067601f400e8e3d0c1508be5bf8bb3171e1a9c62d87030e8e3b52109cbb30d962eec3b3925d0a6e0b1c0838212818f0c6416a8003085e335c700834b018202a40628bb3152a2a0c012839713ee269c0638b1107662bd40e08d2d024a03f400985c7054e31ac3a3865f224e21ac5e087a1219a1a3c9e8922b045d0a9e16a800319ae0c64217834b01522a0c70080c51766031c58883b315ea2a54012839713ee171c061830f18d6197c9e8922b10d608be5d48b8f1cae2662061c1c101863faa063c00305aa0c642178cd71c020d2c05480c510ba2a0c01283970666250c4fb89a7067a0fdc188822f15ea032406382a70466171c74f88250f4227743f68a0110d61c0c2398bc1131a4b9c545931504f20ede31b86dc84670c4491884f10372004c0258232854f4ad43b38ba917761b2c52f898c845f0b5400180a915060c441258367063210bc66b8e010696031454a84c1004a0e5c4a189a7021208bc0e08feb078211cc918893d127e4c5406188e102b202943a380cf191a316c5bf40c595060e5c19e83b5076e22644cd938f15f20c4411781c11fd648c406192b50eda1d9c4f08bb71dea2efa061c5c71d3e20947508fd08153335c18c842f069600947008333128627dc8c488690b0e059406186f301520314457908311e2239415383b7131a1dfc1ff8405031602942da813a854f0ccc4fb842f10d246242c38cd706320d2c01280c30de6059406290830152000c16a89431792122c5a1898d09120a9a245c31905aa02a419989f7085e21a48c4858719ae0d2c01280c30de6059406290831baa1c7c70083970b2a2db42458af507662c448d2916c8b2b000c16a8bc9152a0ccc4fb842f10d246242c38cd706320d2c01280c30de6059406290831aca02a4700894308f20eb45459315260a2c4413e80a5177646943b688a510921b7c27a85bc891704241b3800305aa2f244fb842f10d246242c38cd706320d2c012816506660314462893f01861bcc84180a91c020f041c2c9f723120b544a18319131a001c153c77f1515031666b8319085e0d2c4fb88690be6031208ac33d076a266c1cf8384818b335c18c842f0696250c4fb9189054e1014052812d1fca062c23987ab0152030c43481650f4203047008397067a03141da8d67073e0edc4c6899b019e1b2446f88eb027618bc08a838596663c04a2f4115822a2ba45b0822f86221a2a08ac76d07ee08bc38b871503fa14a406c80bf13aa00fc57990cd0709031666b8319085e0d2c4a189f723120a9c20280a51fca21a40b28e0100060b545e48b8f091211e406280cf11c224fc00383c0818b27dc8c487a101860b543d58bc10dc20c644a18fe500062f2423c8b6d09122d0c2458cd7085e0d2c1538405014a04b40c580a9018238041cb833302120ecc0258b111b661db4330822f03fa1c541198bbb0a52263436b86d501b22f9405f859f007e004a054ccd7063210bc1a589f710d2059432f91890182380416a8333128617b405480c5054e3f94202818b0c6e04ec47788e3019e0edc7e48ba8818b02a42f685cb02ca197c2c380c1004a22bc47280cf076e18145c740c399ae0c64217834b13ee21a40b280251c02030c2f680a9018a045406740c593ee10bc43491890b0e000c19989430632237c47288eb115e3dfc1538fe5176e101424686370275030e66b8319085e0d2c4fb886902ca46242c380251c020b54199898d018a0edc0618a9517663234a2340c5863226344fb91890b421dd466b842f069621a40b28587004a380400182d50666250c19e80c517662a245db9083076a508c1538fe5133619842028baf014a1b5c36a88ad001623c4472891d0b2a16d67e080ce818b27dc217886902ca46242c380250666250c18c8f7f1eaa22bc46588f111ca247478194570cc60312117c837106620ec0a981fd0d5e08ba160c6e1274103164fb90ef085e21a48c48943063217b4062898d0276062c1604595891612347e58e0885832a2c98a8a631f95072e4fb842f10d2199c8c485870666250c18c8daf039507868338a8a839734cc4c6400384c60ccc66b89f7085e0c640f0918910d21e842c381cb0b6a) (ReplayFast.packedGroup 6 0x13c5598c71156e2afc31086a31541013e02783b907422a8478c8aac809f025c55482c10466092c02784d326121094214847315620144556847f25d101461958d831d8a075c121808b05d241d2027c09715520b04037807100a201cc027805304663d8c04a809112b6255c4888c83022e1d1c3a68ac71c6a2b641518cf903ca2ab41108250854701bc038805100e6013c02982331ec645a4a588cf914322ab208bc91111d22aa4037807100a201cc027805304663d8c04a809101263e9412b81e5042e088455683290792319c1b080e90182045c55080df156e2aec30c8abe812f0b04037807100a201cc027805304663d8c125833d075a10e4269895b1222025ca57874d1975025e04b8acf08720eb416084d312b62444037807100a201cc027805304663d8c8b481e51f4a1d4c55b409788720eb416084d312b625b4488806f00e20144039804f00a608cc7b18091012e0a8c3d09255156e1d4c7d281e51c3614542a7853d157d0cce42c8ad085f3023410642ef802e2b52151c439075a0a8c160c89b25d10a8e1b684d284cb005c568423390b208ca12fc7f11f2d08ce6508ad0845f3a5400d42138dce1ed47dc41ed8b1a1e720f3ca851bfe2a020a5c14b0d52195a0f0c075076a262a0e5c0810c09062e0dc86bb026343344114121818a4e3208ac28d0841039e3768573017a507c9e840c98192199c33288ca819321a4432843d0f5a232a063c7150e2e14ac0fe82071e5201b2062cd6f0ee2214c862885a815f07f41038e7e815333dc3e5947e80eb000c00282d52719003628a860a800b000c16a89f7001a2a0c03a824b015243bc002407580ea27dc21782d500060034541886919ae0cf47778233067502a603a89f7085e0b54001800d150621a48c487a10152250c66b831907ee092c002815d1fda199c200922107622d940e48b6114ea4ad45b183c107a650c2002c9f705aa000c0068a83231210bc434858701520ac4013833312860c644578d3311e22634057848d08f229d40e5818b000a38ea057c9f7085e21a4054894315164c540e48637031501d64fb82d5000600345419189085e21a42c380a90562009c199894306322a545b6847915164c540e4815d119622bc6b289cb132e01d44c68f6b0cd901d615886f90efe1ec2006c0a9004e079416a8333128627dc4bc842f10ba0c6419e83f7018a01d40e080c916220c441f189c91fd611cc9618a8b262a07241518115001a2ecc0fb876d11fe240c061826d19be069c06388cb25ce039c0578137175223445c786690bed039e0e089c906220f8c3b6826d0186337c0bf88eb152a22941c2813a818f2a540aa8131026633dc4528ba90e3a13d42968671264100364a182d503822c444e48473262a04b41f183111fd602a40f289f7085e217419e83f70de6039c063815502ba04cc237886b17520b1c4f8800d018609b440f923119be0be43f4916b034e4a44648917681cf250c2398a8b04ee4c5416a80a903ca0c4418c80af026e26345d486c90d9a2804365800d1782039c3cc8bbb04da337c163823107fa29ba063c0a912860b540e08b11139211cc54582a303924c540018a95066627dc217831907ee031c090817f034e07847ca886a83c31eb41a5412183822c444e482ef07c60c4466f84bf01860e0c1328128822b02a44a182d503822c444e4847315160a8c0e49315000607941fb80c102b2029408a8bb3018e0bbc8b583831f41031e16a8b1107c602a40f28311152a0ccc4fb89a7085e0c64136853716fe1d1c0068bbb1752228c09a80c71af60d2c4354115818207044e483e306221db410980c319be09b2064c42f06660b5405481e5004e031403a81f119ae0c640648397068e250c1e68b431c9e05642448a8b16fe02945d981e7021204545e093cd0f6a2a5406782c111be2ea41c288a4822b03040f381ed152a27dc08a886b0cbe08bc7e483b70cca2ea208aca950f521dfc1db8c0d1319032616a80c500ea070466b842f063203245a1839b068e030412580990255032616a80a9018a01d442e824b03e22ecc0f381ed152a009c1998987128627dc2178319067a0fdc5ce8121001a1d7c5d48099177639642ea8697022a383c4d1859f1fc6032498a886b0c7a160478b4121818a0b5403a885d0496070419e83f7013204542e380c324d24f3a08ac1c11a5a48c4009868b09da03f41878d45024101d606284c11286335c4fb842f06320cf444c886900ea05747f682330802266c23983110d1604520c5c0a913ee4624158842f10d2161c1998027119624744638901115e23c44a1831903ee35c4a2b80af027601dc0c581e080eb02a401389f71132462421788690b0e0ac419988af11e23594062894306320cf40e082331a66097c4c6899b139211cc5459315039202bc31b86dd027601d47b543d39e3e41321e0c2b1004e250c4fb8d710df2515c4c6891d0bb2175c00543b783e22ecc0f68a95004e07944fb8fc5070a1b744358b9d2372420a1c2ce0f1eba2eec7b28bc08697009c45788c71a6623c4455898d0bb604ea19dcfed04bf0c6419980a9004e27dc21788692312161c699898d0b960ac466b83470bda1b740e5886f14f908ce05489f711324624158842f10d2161c01383331286335c18c94531f860ed498a83471fda420c1c285ed076d072e05489f723120ac421788690b0e)))) (q (q (ReplayFast.packedGroup 6 0x1dbc25a881f057a045c8f844b590621c54295852902961c5c41f8841106a20cc3ab85bd245632d430292d302e212d22dec83f1086210441a82c3057a445c20d849724ed052e4208833106243243cc92c1219a052c6078a6e817b210c59a86af0bda20c425c80bd0b7a1f44547806c8b7b402c4218b3d0e9617b425c8b390a7a19ec58b883f018a1f5c8668ceb1366307403a8a090ede16f479d91f0817b20fc41a8833106201a40338687152e1814297901f02ee05ac0b8801d017a2f7c913841d0f8a12d2357c8430cf62c5c2f6885d167220fc062883310621dc43b590b915fa2cf425c8b3516761a5c8f886a321d22ccc779876f03b60934a3f86a683b7210c42081db21991a9e41892a9049a48ac8ff467b908617b446691f48cdb1dac67b8c808bdb210c59a88431672186459b45bd90ba43a46a98f1c8b6b1d4c68344cf818a471c748876f0b7a133c58b90e905aa281472644cf899e2c742da8b5e8b7b2bec58082d511364f0a267c4cf164e2da42dad0e71136365a267c7530442133c6d2853d21c50fae5898b45177a0fac5c044b59f1e1acc36041758ed632940ed81c302ea3e3c35984b482eb20c435d81751ffa4f2403644b58ed632940ed885b002e20c47c786c50026203417687150e2e12d496c91a31a7112d60f281c3018a197c30e8109072e02643eb8835245617fc1618123222e400c07491c70ede08445898b45177a0faea0b8753099d08461cb82111b4629da108c2d51c3a24d41b990e883b70264197801703861f5c41880890eae06dc25a85b5072e21442de86c50d82203496081db22d21c5450b8d410f39076e00b81c3018a1b0432f81e90c921874362880d102617243eb81db07d608442f64649809e00d451f8b21160e2d8c5cf8807167118760278035163a2e0451b8b0316be201c59a41e9809e00d45928b3d03d2291c5b38b0b10062ed22f6c5ed0be72c9c5868acb177917b608e88330a7a4dfc60e8a091e3a43a49c3922b051a0b2492880c10ba6226c23f8aa7110d174e3658b1b1bea2c021f5d1c70ede427c08e83eb24662d945b48b6716c62d7c36589928b7b212c04c832f036e031441a86930d52069c0d281a1024642ec748876f110e281c4958937136a51c432491250c8e4dfc9a041db803a1f5c42580170d8a1b042e4880d0aea48940ed8a31289209dc8b491c71d221dbc915811d07d6395c33d93d91b8d16d60db81290b6a216a25ac1b707c212d409485b5901e49e20f6c9d71ebe2c2a0edc1db03b207b21e0c3c1176507b60f692248b572f4c962459f94621634912459582ea1b12290c823250602721e0cbbb0d960f02285c89f276d0fae1f58bb487830f045dd44d3a4562abc302446f88de1802245c8470fd646cc4aa80b888df165c29743d3802e2d121e0cb5916da2c449e08b42854b51a45ac40ad8f3e16dc7c440ab809e00d44a1831f17d23ae42448f35215e429c2d580f700f602b4055891d131a393c20382a51f7d0e1e0d386b284eb1e842a8879a81ab469c06a413d81ae04f40be41e788e6220a01aca79006a2a5430f8a80806b00d46508a8c823f08241eb83110eda0e1c13a826d03ce4ae4a3792910096047c4cf41e787ae1db4104831104ea0e1c22d8c4f0dc64a84068804a80772a1c303403983ca467201bc52901b100d65408035006e2a7441f83c110a500d601c8034806f00d401b8039952a1d3c53c4037807600e42378a850baa00dc34b8617130a30744f48a9107820f4c39986cb03ce122c54443d3807600e42378a850baa00dc34b8617130a30744f48a91006a0f043eb83b715121d2c53c43b78dc21ed4803881d0b8e35043cb41e7807600e42378a850baa00dc34b8617130a30744f48a911306281c4c4893b006a0f0441586cb0e422a240f387b5113629d479d8f4d14c229b41ba8397073a0e9c42a8a691a16299201ac46f150a17541e08039006a00dc01d83b7152a0f4c30b898512de3074674872f0e622a2436486d30fae2a443da87150a2a20742e1854f14f1122e3de8a9888df11bc1db8a9488df0f0438f8151209a030433885df002e216c54c839710a6210c536846f220e3cec5348a7513b632748a6446f94c2188453c43c18e3e00e401d874707822a243658ce91366269c53c861914fa11bc8138a8488df0edc54a803b00721d1c1e08a8919d226e44b080370baa185c1e9c697038603121e0c3b70ed62a521dbc61f14f10e1637286e324590bbe19092cc858313dc4b289730a421e8c2ae4265852a0a340a4813f0ad201b2049c0171751013e42c8ad103862b64160804f154a099455d8e7910b62acc429899d07be20cc04942c190b22b4402787711549099630e82651541024e55680931551099642c8ad1009e1744552409384ca2b5421c82c101260e6423f82ef1fb20b3a177c26515aa10e4160839909a6336c8a642c190b22b44177885915a2013c55282c11cf22aca132c85904c90e0e42282a286c313bc41281b906c10db63e38c8b23d50d862e3801286971a0c46a433b906e142a199c65f19790a8e9478e210fee3ab2128ca870c1108ce0a1806c822f20cc92380dd1969025e1c692cf072901be038806e812b1db45a840918b9246d42528de700261b0c2cd941880e71db46774071a31607ec0a9406f81be462c102924680a70cc492d40518ea2213a027c33305de) (q (ReplayFast.packedGroup 6 0x226ca3a8be1044223a2072c53d0d96021405e883f018a042c5808b09195e2c4c44d85d501c9042e36588331d32418a019c84101060324915829f0cbe02f4421810b0066130473c82ef0baa0b3c2cb43d38c422b7a167c31714ce0b3c5738aef15ba0dde29e86cb21f50b3e18b80f1247a1b2c417893b06ea18841108b028067032432f922b053e042c00b80bd107e031442080330d9634bc5238bb516ce00545774033908600cc064922b0cbe20fc04280bd018a210441a82cf05de2c6c57286970baa0c5c88988fb08e63a444c88db720bd0b3e00b8dcd08fe0c5c16780f115362bdc44d910e859f11fc73d83768217005c41f80bd018a2e5c5cf8b2115d60e742498b6321c611fc1e98e7b0872042c1674493817a0e743658017173e20fc06284c11cf22c1c11081f10e9a25bc086929710c23462064c83f010a02f40628843108220cc30086050a2a030415580c917322e5c5b18b210d4639e45758b07044207c43a6810d1fad03264208843107e031405e80851066180428a860501820aac24985d10d462da45b3811d01922d7a249c841108620fc06280bd010a20cc30085150c0a030415582ef0baa3fcc2498b6916362d9c0198ae5062e1b2c07884b7105d124e41986051fe62104421883f018a02f404286010a2a030415582ef092639e42b685979aea2b7a2b6c5d5108215b4578862116f515b64218a67017a0c5c2b680f115ba2bbc0f886cb10ed15b605e8317096e262441786170d9614f45bc44b7817a0c5c41f80c5106a323c49d834706e63cd42128473083a1dba177c085017a210c420883317462e945b28b230d4639e45338a9b1612088417744938d261a5c36086bd16ca07040df85c922c50aae00b83d305562a9c34b8a4311a62c8a1e9ca3f173e234c59042ab88fe005c15583771136221425b8a0716462c9c4c185d50c2e14f458e4377977a2ed45d58b2d0d96175418b90711ad50aae260801701e20ddc44d8bbd176a2bdc36585d105560fdc326437781e22134494847f002e221450389b506ee234c5918b271a5e2b7c88785d126650dde5de8bb517562cb436585d525ad0d5e365910e829720cc915856d00d902160a5808485df3a64666408590824b04042416b81e20e9c1bb4085802e0f4c4208151017a20fc0628843106a20cc0b5808521c641347658a2d01824c0c28a92ad07ee053480f811d0caa1a4c352801305de124c2cb8743050a0c0c1ab90f920061e848448359a6da226c9bd435795ae216c1ac835705910bbe08e82ab069e226c8a18b69019314f42e94035806a0bba027c04f0191271e0278be49347013c84140b1806a013c058499f809e3cf24ccc035009e43524c9c04f1a25261601a804f148925ce027803517ed25be01a92ae8043013c01a802092db013c01a91ae84e700d41394955806a013c686494f809e00d45fe47e7806a013c3f3493f809e00d46a7493d806a013c7034911809e00d461648e9809e372a22ac035009e11522adc035009e156a471c04f13c5004602780350021238601a804f207d062601a804f0311044602780350221237e01a804f20f9234e01a804f2391234601a804f202906be01a804f035d233e0278f908f83013c01a87c0802b013c01a801482af00d402781569197013ca3548c9809e3b023eec04f006a1f72463c04f25a117d601a85f48f67013c3d948c5809e482a458c04f006a3be2016c035009e00b2457c035009e3afa456c03517b522ae027894e914f00d491a48a5806a013c68d48a3809e00d46ac4485809e00d42424897806a013c78b42ad809e00d4156486f806a323242cc035009e3df242ac04f006a48ea428c035009e4752403c035009e3bc2401c0351ecd1fde01a90ac806300d402780308f8b00d40278cbe8f7b013c56d4731809e00d47934721806a013c7f1470f809e00d479246dd809e1b7207bc035009e03da005c03500151be601a88a68daf00d445546d5806a229235dc035009e2f8a357c035009e234a33dc04f006a233a2f6c035009e22c22f1c035009e232203dc035009e01ea293c04f115d12e602788ca80bf013c02f43df809e231a162c04f11890a5e0278d64810b21040a888330c021814956808515ae46ea042c84102a220cc300860526064ab44218085058a34f43518ff282d721040a8904d1d961c3c956829702d633da1e9c84102a220fc4218835106620c4960904d1d96052c9569303029a0f4c3d08085058e0b1415d841b07be1c3c19a91bb016a4b240f143df9d9614540628a2d10e2235c0a785e31c061a4c08e84971e4246f21e9c84102a23b2c960814b255a14548268897107e03144218833217246ec14b8a2d203e047432a8693237a4bb450385a10a4d0a5e0b58833066a32d460780b4829721040a88ecb258220c414b87b50e1e0cd42959169018e3d2c50b814a852f21040a882970ba21dc442d83df1fd10a5e42081511d960a5c85981db25510a5e42081511d964b0441988311fd2407c63f9443219a3b3a05ec84307a6210c2f68b39106602f414b80a9138d0a5e05e867b108617b441f8835106612e474487bb0d0e2a5c30280dd02ee05c436086c70b8e203471e8fe90d661a0400e8e3712960a5a05ec6af108619ec58b85ed1672402c41f80c510622cd405e87150e2e031c2958529142e2bf43a9814b16821f646dd89b30c76) (ReplayFast.packedGroup 6 0xda6295836889cb00bc66044cf96ea1d4c5cc44c3846244ca25bc0671cb60af462744b5a0da4c3204ac3c50129124e0ab84cc88d70384543909700d9115e41b845702a511663a88b0287d703740be43db8dde1e721dbcb1d23122d2a1c3c6e30dca03421bbc8491be50b3e19882cf00250da63e4871c86b32bc43118b98865f43e408d42ef82ce1b72167c4a905690b2e5e08b29073e2d02145c5a110c9095e15288dc84231eac3d48296841b3bb45888bed168507fe145806c83b73a6449a410b8dae1aba041cb210baa2c8a019cbad173100be019810b013200bc9b0810b013200bc041417593622fc4400402f805e210c197414b932227ec503863f0c7a3ae4467410b9cf200ba019c02f1cf200cc017884301320cbca0640c787320ab449b802c810b1b5414b402f805e00cc2d38084817b147462d86fd0562232a042c02f010700cc604402f8ba200cc420808307c2216c0ff80bd107e0314017847f22bd00be41f80c5002e4e1c9f9915f017a20fc0628085021608843b587471cae031c3f287e3029628fc5ca8b8516ea2e5c33186cb1fc2147c0ba8ce90a72076c8aa8a07140a26a44fb802f18b6452c01841db8d5e1aec01a82c511f627ec8a54175936630744fb8a09229645540b5414b817a20fc062808502160e84421884102962ddc30c8b8682d719ec14b414b8ed6308450389a9126e26d46888c13132620ac16540c79106281c49b89b50296031c1d0880082972c1c8a88b9682172c1c063cb030c322c12041c0850066395c05e883f018a210c4208017010604749c393f3015e031c07886cb01922d7c58e8a371161032606491d1164103c63e981e881930c5c72b86cb131a237450289a5110a31ec74b88b11bd2316a063c47f13be2d8c5b38b0116be0c5c1bb40af8be62eba041c017013200cc04280bd107e0314421884110621dac42d83970106313462791690e2e13d43d080c91d22031c8e380ae819306f400b8033010a20fc42188350192048c0bc8e750d8208741c340c9803a210c41a8fa3010e3a0c96540c7a07a0c5c062876f1a3e133c6678359126a2814668845d06aa51c496f8025118a25d2041c76b10b60e5c41f8085002e00cc0628843108220d450b80830f421ed43e480c723ca030473490030842471c0578d1f099e40f41ac845c81071dac01988310e2a020c15e94a7041a172400e852c818f285c0f2876b10b60e5c00b80990212021441f80c51086210441a87b519ee1f2c0de820d024603a408381a525961b043b791c71d22197c10880afa6da0faa041c76b19de285c42d8397002e00cc41f8843108220d44188715103e14b43eb81db003a083416185bd2006471c26783ea806702144218841106620c4019876b0106032405785d10152045c38a8717181e14a415e80d3103e05d430240af8192020c019876b10b60e5c00b8085017a20fc0628843108220d441988310096329406387b519ee1a1c30280af02ee05c436386c10b8e206434986b304de252c10b876f1d22454c9c889350c763732064c08310861a8c6e6883f017a021401980c910861a8c73c8017270203c48ef876b10b60e5c0628841062e304c49a8939126e18ec60e8a070ede042c0a58b7516ee064c8b740f1908220fc06280bd010a020c06488430d4639e4244876f021605ac07889bb02962dd45be8ee90da620ba0a5c14b160e528c5cd416b862e3732078ce79017a20fc06284890ede042c42186a30192020c0788b290da61c42078c93b122a39e442186a3019200cc3b5885b072e02f40b58b7515ce2c0c078906e82d739e405e883f018a12243b7810b08e6210c35180c900661dac42d8397010a2104418814b15d62c1c02382210ea6095412b81e505ee31dc5208c4e82973ba429e8d6d0c4243ec3698af28217020c019876b010a0edc3da9169142e12d2064c08300661dac42d83970de620fc0428017017a03144218841177a2e644ba8b7b0cea2c9c06486a314b903265258b69295a226c68b8a07141a24ac49b88bb212a24440e38bfe810700cc419883118fe19b2019c841006603244668082819300cc08588cd010a02f44218841106a032498e83db0e8e0b3c110814b28020d740f28f4f05de2dd45bc8ae71dd21b2c1d3816b04a60bdc27584f308e60664775905908421dba0b5cb75017a210c41a890f121a493c5f8876f17f605aa177c033021620d406483db02960d747a781e5017a0b3c110931d0e8e23344198c7f002e20c41778b97173e2bac3658047074e0954261890f121a14544d389b123fe449c39691ed1bc62e6a0a5c83318fe021441f8fb708b20d2c2c8814b037213945e686b285df02f411083db107e0214062884310823ba429e862115da2bbc34b86cb19d243ec4d989b913760c7c4d38961122a1dbc30b8cad06d207947eb854d04a90b3e019810b119a477a085c77113e5032601988cd23be00cc4669343017a0884420811d108600cc4668e0d107e021400b80c5021603949c08b5f16ee28dc064410b908204744218033119a38344198c7f002e021405e883f018a2e7c5b190e322a2475c3eb86a708d61dba072c6cb0442383429e9381243226cc4d38c7b0c422b9457680c988fe226c5f088e8806720fc0428017017a031442188410192197c01985d10d4607a4324811d0c3a17cc0728b23144e2cb44ef8b1b15f6))) (q (q (ReplayFast.packedGroup 6 0x14743138ae515ba07c47eb89a511ba006e18a8319062e1dbc00d8d2882f705ec78941d583aa399a0bdc17b07ce4de20bdc2b703860314064889b0bd22d7c1f483d502f50fa6373802f0eca1fa439d81d305d2148c2848faa856f070c06280c911363a941f483e526d1034637586e901a20ada42dc0a306e5204614994388c3b01ac898422f805e08ba064c02f019208be4d5937881e306dc07e8128819317a427280f125ca187442d803d0cc6173c064899d01e208bc4fd897b12563b4c0f8881115ce3d6c6389368902321ec3ac862712e63c6a117c03d0cc6070c06288b721fa3f043b78425045e4da230ec0f118a10d0e28e87591d7503c678c80c9805e032478280c91cf203c49248a6715f503c642d803d09ca17a41a189fb01e2173c2f488fb194634a21a1c4e5019239e442d803d0b9e070c062920d1f820acc1a18ca118a217a487792f51a520c5c47d88dd11b620bc50389a5183a24ec8538ed3023a4bdc63d87311b4d0d0e2f484e501e3328497b86cb25c9032601790d10192139442e85e90386031465085d102a2047405780f1007a1b2c2e78663102221a430e89fb0a3a0d0a064c1c3018a2c5c7d88b1d09ca2c942f483cf194217440a88b27023a03221e7c02f21a1091e122824710e20bc4772401b805e0f3c24a822f071e0e34225801b0e6a1784121487b805200942fb485b8bd209a2420c12d1f5120660528159027104ee09d88ed0d7520463658439087e2ccc5808317073607c44c682728fdf005c09347d3829210723b0d15505be1aea093d3f3024e4e02396c6cb1e8e369a093c5d11e32049a2a5d22b0c15049e0178f051942049c5b78b13168a2ef411081c3179613945da8b2d230e152c5c041db862e076c6094719842e074a307d05514290ba61748e1483af075c121432d865a44fa301c87b005e1b7c3b08a1a8bdf246435d400b801644d20dac4a5036915ee1ec8bf4801b03040064385906e0e121dac3b503e225f404f4521906e1812270c3d113aa0e4226bc1530c09092612491790fde1e620e7c60f19d1067625c892481cb10e41a68ff901821c0428a9196812708e405c403d838600f2029c02f10a500f6029876f018a1dc458484e5174621345218093175606745b2803d01ca2c8c0f88319075a24420cec4c1109a024c5d580530ede03143b88b0909ca2e8c0178ca119b231c45d28b23167610bc4004053818a1dc458484e517461cb45d585ef01ca2c8c0ce805316ca1f4c44d88190f6e1e840e784a9094e433400985c727be14820e7c05316ca1cb45d584e51746031444d80e516461dc458488190f6e1e843e98331033a08b42f7802f09ae2104270806d051a417c33f922500361fbc0e744e18e5a2eac062805316ca226c2f78771161213945d180e5164620643db87a1033a1f4c26b88410f5a1ebc5bb81f1148605540b687350bc2090c9a783d515da1f144fd90fd0c4e1b7226bc331057e1c64238816d0bc1014e0ce844b24ce130421280e5164617bc3968bab018a1dc458484e5174600bc26b857b09c2180c3e88ed10eca2e9440083090486014c59d48018d9607c418b839b068a280c94b8cd70f5e09ca301c81110b515ee3dc85c910321dc458484e517462c8c0f88823108243340dc89b709e20f9c1a5857a89af499c3dc8499092e135c8668876833b03945918771161213945d1819d167623143d0860308e624cc4004603818a1cb45d580e5164606743e985ef118a3a240df90cb0f761dc4017910d09de0bdc40b860303a62e92462c0c50e5a2eac0728b23033a1f4c2f7877109ca210c46588c5092e0a4c67f48cb818a1cb45d580e5164606743e985ef219a1fa424c81b9174a13bc17b8602918b13943b885ef01ca03143968bab164606743e98843005e21dc17b8603174a1d943738f448c07039459187711612067459d839b062e20642728ba303e21b2c1108253121e269c301898d1fae2e1c2e5851521fd21de41185c70b924484009484380d60c3c146922526d5067640c8771161213945d180e5164607c42f7872d17560314521822f16ca226c1d6843916ee1edc3d0819d08e612a425390cd0026171c41182f70996256c78c87c515d90676198802f081a106c20e828d05263cdc4208243072a06748668cc5002521063b287e9103d08be01783cf199212541178fa881cb1cb43ec884107c20f245ca80c516761dc458484e51746328440c8ba501ca2dda420c02f10ad20fe01789aa8bdf00bc41f8b230bde33645b245ef907e2c8c5d3872d1756031444d85ef100120fe39684e5226e2e9c5d580c50ee22c245d188191f02305c4fe883f186e2d9241fc4e517461cb45d58771161220647c089a5136203140178ca1174a37bc6bf8b3b042e0f3c02948198ee22c242728ba30e9a20066508ba48fb300bc66c47d396ca13945d187711612290c59d9129127d17be3b88b0909ca2e8c3ec85ef22a22cea3b8c02f11651cb642680928e232bd46728e128d4f1abc48482268d474c4497140f9836e03e409146758dbe41ac38b466d92da0a5a326cc8b10e5008613d8279004118ee017832b052a410a2f9c1530c11174e1948d508b7b0f7494e45a7842e38aa2c8c0df0b2231522cbc0df1a960f1c2c8d1d302a515b613e889680e320ec038454d9092054c11e833a89eb037c1ee820906c9130e41984c302a5) (ReplayFast.packedGroup 6 0x19421c3c6e50dbe20c41c389d5078e183a46fc6eb1c91233e3718ede919b0c7436b403980721c5a465c1f105a12316247913c91730cac6e944858df21212459c40d0e6a06840b6801890eb42bc45145f3a1f214ac38d820306b617ca438c3c70b212176470872e82930524866482f865a0a9a283c9ef117627945f889e7128611d4283464d860e3b52283c31f085238ac77383ff042e141a324c06b00d248ac35f8589196a28c40a9456585e6069c2df80128a273a2c3264073862201ca132c317215d00f65bb803d0c922ea2119c293051a0994009856521ee08ca24bc4970a25128e2e385c900263edc6c584a30612518a405c7ad05891f1643b81bf1d11097e422825e8e0f054c65b81ca8cff07041a58dc11f6e325404c42cd8d9633f44a7424f88e63c020c6c3111fd504ee213831912b625644958943068e0ffc9be82d9031a02940ac813a8303109c18c83b1140e2814506892b116a250c45d8d67068e213c1ff937d099a0aa4265824f02be0b340c089228c93187c5ca4337866e37f2323c4fd1b3518c60d28caa8397054c0e5462d81a603e2313c74f1b7517468d38a928a471b2c67482dd0d4d03b633280ec8a3b47d401789ab162e3c1459988530eca02ba252c329221109d641788fd11f625244b189fb07fe18f4435827704e911ee5e6940a88df0f1412143e9987e1fc4658927f0b7609aa1dfc86710d62a0c131862c877b0ef41df40ed932227ec07643e798d2200a1eac22508f60dc21c0c5c70b9207e47db8c95033206fc66f8380875b0eec3a88221109e2fcc8a34399887a52221abc3872541003600683e7177500361258baf067a197c260924b06ae1e840068cd713ce4eec44e8c4710e62efc21282630c6a29546b185a3167e4b8469f400d8496492c1ab87a1175e07c41d6833d0cbe130432383d5013e0e644f38bbd134e00345c58873084a3fe47b7400d90ea10947fc834d001a1c021ccc3ad013e279c66b89a703e2197c52584390f5e0d147fc834d06360c7438080c102ca237c28a860b17150d5e32f835704960cf432f84c107ce2eec62383d50732191a1f3c4c1015d0f5626090cf188d0e665d781f10cbe24b460b94610dfd0d5e5d781f1075a092c19e84c106ae40a44fd83d519ae279c43393bb07310f560f883ad1ff2364c3db83999776005c5de4357975e109421c8bbd002e2eec6c98c0325c102be05787ee86870d0c0e18bbb03820d621a1c4a3094a004c2e38de70d890d06187879281b7036c1c38c4e85ab0f0c2e485c7246248220f4d2291c7104761889412815727945f88c8313ce467c10c80aa822304440578b5f1e3618845b14111838603140578b69005a2ccc1a08b01073613945b3811d0d96200421f896f10c224cc679887d0b961cb2057c1c3018a0cf442e84e5022207a43b880ae83d3044452584e50386031419e802f03d23f7c4ce88570c8e0e5c155c92b055907a63b8802d09ca0d0c1cc8111175e070c062889b067a2174586811d0f6e1e841558837214104461a184e5005a070c062833d005e21741a0885310ae0e5c088839903d21dbc1988eb1055620dc0a990a1052a3a244058815015a1a1c0b486be855700bc1988eb107323c646fb846f0d061a1c915911b1d120a343038ff30846108425482bf219a19fa0f4c03d113611e416a8319140a402461083fb160e28fc0f88910822300b41a1833d079e0f5401e802f10ae0e5c1a084e5023a070c062889b10ba044418b847f0556197c0f483570c91044621c889b167a2bf45158b351672376c3658fe10f6e2f840f886971bd61eb408890fd0cce0a5c33d817b0906281c48889a91f360c746be86d48557070c062833d056e00a401282aa87ab00bc42990b921663a221ccc6711d9641342ef8c1928790d0e01788b30686070c06284e50b4230dc4fd89b51352047497e8d1903bd0d0e0e180c509ca168461b89fb175e0d04586811d205d0d0619e85d1133a0f3a0d6c1ad0906257215bc47f11a6367c063402d89ca00b2117c47f127900b601681c3018a006c5c58151170e2d8421c889b14762e24365822f0ba22ba44ce8b37116211fc318918c845f006c0e18b8902a22e1c01686650cce03145c58b610872226c51d833d160a448c60583ad17c23f845b98527052e23940bd8a0712561f148cc417ba2aa350c33d4111875a1b2c4fd89f5135224ac4da8c831afa0d1467e9155022100b60e180c500362e2c0a88b8716c210e444d8a3b067a43f44fd89f5135226d464191551a8605ec5b9874b005a26745829123075a330c6be8110805b070c06290fd13fe22ec4fd89371136006c51d8b37244600b473d870708fe0e642e88e31125d05ee00d84e51711032623f8b36803708bc0e180c50192226c27282b702f62c6c5b3801b16d62d7c2d08b01068626b445c8c1713fa1d6428e86cd10ba17a4134803d1ee23f3c62985f7068221aa117ce79003613942d085e9005e33641ea803d19424b8408e91cf252a31c411743d58bd205443b28f3b26f108be2f492e50b9e17a4694831719e6314c581401b89ca08bc00d417b805e03244d581c3018a226c9b4401b83860314064889b00364a5489d401b98a2070c06282b7019205ec2f492f711364b942f48151007a173c36583d515ce2d7c58183b303e2006c65c8da88037054400d43d58d9617a40a8803d0b9e)) (q (ReplayFast.packedGroup 6 0x1fbc0888cd5016a005c19e8019016e241c0178ca10fde005c429874712de006428e803d01ae2e6458685d509ca4b842d08cf3175d035e01e802f002e02dc4298747038600644b7851d01ae172c2ea8b07239a1cb43b58b9681af00bc650801710a61d1c0e180c512de147418b801909ca4b8446d8c1d172237bc0ef40b7816a1fbc00d940c816b005c3f78ca1252a044200bc017252a1f646e64017802e00bc5b18b1b13561352032c1d90531005e00b802d83861fbc44d80c4802f005c0938065005a1bcc2608ca1003225bc28e802f038604443b880c5137e0d3c23f91d70a7a4cd459489ab0f8502b62f7827e80cb32845cc802d0de6130400c896f005e005c09381c302221dc40628b271356297481c402d909a00b40e18552805b00644b7851d08fe01940168a07136a328427292fc80cb21e465080191106139464c4053899e2c1a016c74700a5006627287ef0036006401780651d0e02b40168c89163d02b64b7851d038603143f7801b003201947438b6108fe28ec017876921ea2c7c38c893c80cb1fbc00d801904d225bc0568b8b0dce00bc3f487650fa21cec032873c815b1fbc00d8019160a2e2451d896f0a3a070c0628269007a4fe43a680ad16c2226c23f8be1074223a45c240ad8fde006c0e180c500322e24582874d12de4fe451d851d09821f6458f929522462dcc18b839b10022ba4220843f008e04347328cd3121a03bc4d8873122ad019617492170f3d006603280ad02a61cd42ef840d02da00640ca810511661b02056c0ad005e3fec05a8149016a01940178eb10dda106405b879d0a06035c77e8ff081af02d40178eb108321bb405b879d0a060cac0738606816f3a2405680b5027e433205ac02f015a019405b80b50f1a107c163807d0c02149461740b5805e019405680b71d62035c0a186070a4a02d40364143805e019405680b701ae3ac419580e7818245840178eb1015a1f5c073803d005e005c0e1896f018a3c143f7832b0286249c641914f12963ec20a1c32b12de14740a181690ee251d20b4c143038603140178f050fde0cac18a896f0a3a453465087711b45050e0178f050fde0cac18a896f0a3a2c6c08882710c062c045b3839b1bc1035e03280ad185605dc0bc8171083e0a4c06b8013005e066c42940d78b7e16cc35f40b7867236b48b340b590720ce4281941e815b02b405a833910720194772828d02a602dc05fc79717be15a488a40b7816e02b40328ee5051a0a9a05bc0ad0f1e02dc05a832b12de20e476780dd079d02de05680b506720cac0328ee5051a054c017922b10a63c14300860522c22f7c40b8a40816b00bc0328ee502a63ac48218dd3016a107405b81cb0c02446c00b822d256200bc2718856816f02b4146922a816b02b401780651dca054c758828d028602d40368f59005e019477290431d6202d429040ad80ca3b9401780ad016e3ac405a8422816f02dc0328ee502a620e419c8ae30f3d02de05680651dfa02fc7448ee519fe1e6487c926124ce20e437680b5217502b605b80ad017f166c2c6879a815b019405b8efd015a499c7448cfe816f019477284d6815b01b4126806500da3974772896f0dda1b8406b4065817e25bc05b8417005e105475880ad02a6053c05a8143033e0194744879b02d215d46a0858d0c1105a610e85b7187102fe01780b7082a02b4758814f02a6374c0a180b5082e102c24b94010fda3354744868110861e6c6fc8608815b00bc05b84151d62105c7fd86ef0bbe446403490c91fa600bc7fd80bf0bbe02dc88c8415092e05bc0b486ef1d62105c62580ad0b5902fe05b8417005e3fec2ef84151d621bbc0cf896f00ca3e240568d1d043902de01783f5016e02fc7fd829501c605cc9128f99092e005c1164173817e038c0b9844b1d1105ce05f83f5052a1bbc00e896f038608747e98f88820b0a5403e859e817f005c01781051d62104c37680bf0f3e3f4c3ce40bf824e00bc0828eb1017e02dc1fa84730a0615bc25680c5149a197c0b9889b12c105ce2a8803d12962c84041869714163082082c0bf12de00bc0a98173016e035e0a983cf12e6412491640bf805e035c70c80be81af125c0178eb10dda15bc20987ed0f3d02fe4b78499092e054c017833922ce1084373828d0f2a1e4406b80bf252a041206bc0d700da10242d8922b005e4d5a204c5c50b8102de017832b1d621024223940101c602dc751440987ea00bc4b78409106e054c31d80e321f21144603927b00ca0664744859f1462162435f4409805e0cac758896f1ff61cdc45c8ea3017e068c25e80650aca0a342048a288acb405c3cd922f21f101962fc8064897b1e5480b90f90b1a162c30443f592de00bc13185df1aa63fec1fa84bd12f60bac80b90f90ad648521fac5df092e4d742b8867924821974933828d0aca108441c83f492f700bc2ef8ffb12de19c432d857312e60f3a4b7c96f0fdd25ce0a99144866f1bbc19b496f994225bc63880af19ba3c646e6496f98e233744b0cb1b1297328408849498036328466e8111163d0b3e0448087059d24ce05d8394925f0c6409a88fb21e524a601280270699248e3b78b588aa703145e440858ab2154c04249099cda1e743cc8ef70b7241d242dc3b121611fde18682c88ca31bbc8bd44c7814e216a201c4790fee131c47682c50542100a307ca870e1a) (ReplayFast.packedGroup 6 0x49fc94d8ce70a1a20e407d43bf965a07641d88b6e800b3ae40028a04802f005c1df440b802e3f32165c0170595102600b8bce841b005c1064257802e095a1fdc0170e210a9600b82a487eb005c4e343f3802e3ffa1f8c0171aad0fbe00b8c0487db005c4f843e5802e4d121f0c0170c95023e00b808e87a7005c87843cf802e309a1e4c0171d910f0600b8bd68757005c6d843a3802e4ee21cdc0171fdd0e4e00b9406869f005c1f942a7802e4092150c01723490a6600b921a8527005c90e4287802e40c2003c017000d09d600b8a0084e3005c5884269802e294a131c01716d9091600b8bc08467005c1f7422d802e0fb2112c01707e1077e00b8b4283b3005c5e341d5802e2dfa0e1c017173906be00b8b8e833f005c595419b802e2bd20bcc017109505ce00b8bba82e3005c5d9416f802e1dca0a8c26f07c6012a05fc153010242fc0e540bd802e2f1c5ad8bb512622c4a049c0170781020e0ea873a805f17548e24003802e0434001937716d9000e3f580bf091604342d18083012632c4088800316b600bc5a24003817a227c00140bd802e1fac05f848b021a168c0418093196204445a18b59005f11d40174003802e1fac05f848b021a168c0418093196204444488835017a2cf459c87490006279c30d884f25e62cdc5e7806f17a9000e24587eb0106024c59880bf112220cc41880b9021a098c4fb8003197a44e458b865f183e4a648838c7f050e1a3403640bd8172098c01e83a5017a141c5a78b530baa1b2c3a48150817b2fe490f4083810602f41c18111802e044205ec7eb021a122c7e380bd002e020c088d49b177502f613186e711ee069c6f38cdf05d61fec29985091f11020e239810d0fd6122c05f8111095a168c0174033913e4b12017c263007a1dd4017865f01062f445fc80bd169e2d242ea8032817b2fe405e85d502de2d9c019c3a5006605420b7c5d5063e1b2c30f88dd17022d7c4fa889f197902f65cf8b63113e0e949624083802e294c1528b9d16fe2db45ac8bc7176617543a5853d08521b2c4c688dd11f609d44d989a513ea251434a869905ba35ec43584010cf61ebc0998296805f005c131803d027e042443c80bd0292020c52982a5173a2dfc5b68b59178e2ecc2ea874b08521b2c775802f131a237447d8225044603d40798959134a25146bd83ff080204cc0b488f3052e06c415084c882d3245c36a90671af9020e09f937717f200cc0a885cb0baa32145cf8b4f220e227c041884f00ea279a019c71f00661b2ca3e415182a2187c5c08b4b113e493c4c54151973e2af444f90bc8293005c0a440bd802e02f40a4cbd1168502f605e83a526ed02f600b8bd7179e098c01e813f14a60a945ce8b7f16da2d645e38bb30baa14f43a5842907421b2c4c688dd11f626044d989a5128a33a46bd840106d6088c0998617017a1a4c5c790c7220d050e00b83ab16860e8c5b6413f802e3492088c6ab0b8e1af43f5810d09161aac9cb888f1062093486985c7245616543f582630d221634767410d802e0444086825f1b92171c3f58f97111602fc3b98ac31049049e00b93ce822304346e485c70fd63e5c4458311198e3a240df86c4821b02fc3f58f97106620c4a3c80b908be0c24277810d1b561e5c767807d14820444923945c8223005c3048392821b005c3f580b928f2117c8da86ab017e097c2458263021a1ee43c78575254600747b48244821b005c184881f1ed21dca05fc7eb04c61b843da810d0f2e02fc783811128f202e42db86ad298635042518a7a82231fac05f8f9702221b843da87971836222c26f93be817f1b843f587b50f2e043413192ab0b8e350405f932d002612bc60d40bf802e1fac3da810d2556171c370879704c61724287857501720a1c05f8392822304343f587b50ca21b843cb823304c6126c7838c9b28f23a9c702410d8f6a3002082c017178e2f045d98ec9295103be9708ce313ce27043c38b0f1762364c59440e7802e2f1c5e08ac11765035e42382a281a30ce43e940c58f3208cc3cb409381260a8a05bc293094e1d1205ac7f9002502be3f8802a805f0c7c8388d8480332b2400bc0190fb232840578019002e2c8494a83d2802f070c06280170ede1fbc03a8935063200640178f0518e2215c28e839707ca122480991de815f2dd400c80170ede00bc0e187ef18e23c1466c80c50a3a215c57391c7163a12241cb8075222100b603a944e8043098c01e401f8f0e00843c2401b9072034200cc0170ede00bc3f78019005a3284272877102222da45b3885716361b2c1f083c90a3a0c7c32740198ee21fbc00d801916c2007c58f8ca1015d007e00c87ef00362c145b0883f15d20ee400b876f0852070c0628479147600bc6508cc1129205445c58b890a3a00f46f8915104423f8449b87e318de256c50387ad22aa06ba00cc0170ede1fbc0e180c5005e3284272877110a6215c3a38397003233741f08e91016a24d449b89a713ee256c5038e4b19a21a4c00f803d07f625d434b869d1b9e1b2c5838b63147e2dd45758d7b085206ba05ac0170ede147418f90131e6a3e2ca384019805e215c3f78ca102221dc400b876f15f62c9c58d8019227227ec49b8e231ea5006600b876f0fde32840888b1b164e00bc58e84e51a5e1dc457d8857072e214c3d090b91642020c7c1862114ed005e00b8ca1005e))))) (q (q (q (ReplayFast.packedGroup 6 0xd9410b826f061a01b40aa81c3042217d4889436588ea1b4c71589351272250c60e840107fe1dec13d87330a7614e432042f783be11d40b9827107420f843a98221126a389c4a1937283ef05cc13181d503be071c13883a10ea608840fb82a310660fec88380df022e1a0c92641f782e6077c1228553079e102c71341c78eda183a0b5c475038a088c13e808107fe0d944a28397126e38aa01cc2450f42077c2c680d514aa07643d487ab04c61bcc0ea8269033e0f24204831702d6154c0108039124611a423a8075126a071c8ce81e51ee605cc1f08e2b04e2088c3b6829d03ee0da4036890302aa12e20e3c92304d2249c4a0840107fe04cc3bf827d1192200c12b40398042077c18b83830546070c0b988310baa1ac436988dd04e2249c3b6803882d7077c18b87ab0de609a43d0847f045e226c4698911055a07940e389371ee605cc4ae8c1302be07dc48088c881ab16343d080d502d601a403585c90d0632d435e859d066a14842db857882d709143d0858d01aa30cc0b986d303aa077c0b59267054a0bdc38d871d070a1db40cd82710a8e070a17bc2c323ca152a0b5cc33048a05cc36981d503be03fc0cd838509aa047438d8715033e09c40f28747062e070c29e86b118be148456640ff838603e631081d481ab163429587a102d603542a98291198e03fc07c80130e261fe440f4291861e0c24915806d1bce06fc36040f9998e03fc1e9801312a613bc44a86b92985035629580f902e614a40ea81df048a21e420580d5052209c43a982211bde26ec60e893b14120bdc384836d0b5e01b416483a70bfe0eac0cf820d062e304c23984ef09d6070411243a7880a06e40e0819b074e467c491828510ee004c4078bcd0d7916be0df8687080b13bc36084731ac10db6187881b24563db476b42f78a5614a438b88370dca0bdc187922b22e601b217bc81f24ee0bcc17684ef05924ce2148c11d0eda0c44783804b24ee0bc413740d590f214ac389870d01aa0c4478384e124ee0bcc73940d58e1a1c4c0f2887902e614ac29481df048a09c43a982211bde26ec48a80d5103e49dc17984ef09d606fc0e08c810449035617b830f04a601b41cb80d5041903e629585290dbe1d7c7b98d3b03720a44343922b0bfe1384640830f181e026427980f904490a4669d81b9010e1b04363829110260c442d78a3d0e7d05ae122858d0a560db40ec87a90f56077c13487a1084a499c7db8923054a067c03a8a050cba05ac41486d30db21b6c3bb877f0efa05cc44b8673080a154c4a38be912c6217c321465d8a560db40ec8fb7033e499c4918075140a091401085210ad2154c30291e51ee605cc23286930d7a41442e38ff31c16104a0b5c52b24ce0a940ea81df0f4205ac2a9867302e619c46f381c30ff21ac432e467183aa19c40cd8621038519ce3af8f088ce33c2c94f85c705860f4c4a9889482d714ac1b681d91f6e067c933892300ea2814152842503be09a40b5869703851976783827082d712243d487ab09623ae442f816a8b1b1e8452a83ec807f00fc1ca4537881a167c2c6900482a30c440a88536860f1d8c36f87f5046a0c1c39f882108321c5220fc76d104e49dc40f82f305da107c20d814710723534270465b861a396a32cc6e51c4902b616b80ac8caf1b8c29487148cab2294737460f84123424307871c8ca7053c01e464f862e248c06b81de8c9715442d1464792be49ba1d9c3b30335190636b88548c7717340e1416b8fbe1dec0b58beb0adb10141ff81330e1d12c644391e3140a176c4a184010ada0ffa255c17308164dfc0ea447b8baa070a1e0c19f072e0f0414380fb04e105ae3ef87e10ef2190409a813302d5118e09f83e990e23a121c8c7a10bf20e4465884a104d612c425583e908f6118c04e4391800632c4423826b100a33842dd8e5507da168499e40bb81760e4200dc6eb0dd20ca41e389d52136006a317c6d300c24aca301c6d30fb631f214ec76d061a303c40f829d040e1fda14ec2ed053917e6902819e8bdf173c8348fc087432f4c0ef83a104e1177e0e181df12460fcc2ea8eea824b0f8c27981770249171666f86468b830c647d9401b8dbe006a2d9c0211ef50626415818880030c6c00045ab913e16aa062c65101890e1e37183868b63019c3df45ad8c5e1aca2bac62f0ae915e63178578807b196c01e45a38caa00f22cfc6570079053e0a7803c828b051401e45958cf200f22c5c67d007905060a0803c828f051c01e414d829a00f22b3c56700791626354803c8ae71a9401e45718cee00f22b5c673007915a6338803c8acb15c401e45638ac600f2299c573007914962b5803c87fb0ff401e45218bbe00f2063c47f018d000600088e28a3b1b7c69b436f93620dba132c39f04c9143e00e86748a1b16c48fe4509879a3bea283c89d1b7d139656281d887530ea40e142938526194a271d25703a913863b68d8c89bf036427042c18b0a0b0226cc89d2325135e1d889ce870f469c1c344d587b219fa19dc8330675133e1989074847f212411f430180d60c02264c74718b912f63738532895f000c09044a7988e05ca251d07902e5126e81982448917508c0b840b3816606ba22fd38f0aa5111e86f81d888433b642a944198a024b520ccc19909b1105e4cd8270882b13f407d44138cb200f2206c65d007903ee3b382371092) (q (ReplayFast.packedGroup 6 0x4f401f85c7021e1d1c38b871524ee0af428294a704b607f413380ba821f171c06a81950aa61b4c35e86931102070c503810f03a900fe3d0800f030e00e406a81950aa620ec419883700ca05cc12281a5007d04f606a8553027a05ca0d9c2e505e6207a0d2c6930026069c0d2838f072a085c3e687470e2e09740eb419590da0a6201fc065007203542a9840b02e6061c00782450f4221b40ec82990f561ea401f813d827a0754369826304d2070c0ca8c1d136a28246ff8f9f0a4210140d74195907620cc41b8d070b6a1d1c13887170e2a0b8c0fe8505126504f606a855308e60b941798883103e281c0ea8747136a104201fc0d510da0a640ec85530816091441b81730da6004c0ea803f08e60f944418923140e281403a89b5033e34241ff8270807f035443682990aa6102c41d883302e6098c122803f0e8e1db409e8217048635fc0ee8c1d1412365c4918423032a1b0209ed0a90d8100fe41d8833106e49dc38b8715057a0274282825b03fa00fa06ac8331b8a0a3a032c7a103d20fb41c480d500d60804032815318661414296406583d20fb43d0803900ca1b7c29c8c3280cb07a41f683890dbe1d7c3d08039001e12c404481d9109239543f88553027a06bc03284a10b1101963d08039001e061c0f483ed0ebe0e2436f84b101aa4e9410388491caa1fc40ec8391010e019414c80891866382c09e81af04e2067c14381e5099e168c3788922827b1b7c424865706ed03561c487a10072003c0f483ed0dbe1d7c2588391030e30cc06a8ab50a9a01b429c81b31b1e04f206ac7a103d20fb401c800f0dbe1d7c1c484b101aa1fc4619826b0aa621240c3853b1076150c39c90a908320b9c35f4543835e1e8401c800f03d20fb436f875f071212c404481d91b1e12841fe453b8f4200e40f483ed0dbe1d7c1c48c33109214e45ee87411a9629c229cc8490a020dda135c7a10072003c0f483ed0dbe1d7c1c484b10b9201b40d980d50fe2154c044839103b221240c381c30a1e04f40d786c104d6162209ec6570279035636f875f0962022406a44b189fa424411f80130b8e46a4410438983d20e241f644a184d6070a1c8c1e907da1e841c88f728833212420c87390c620e521c8c1e907da00e400787a105860e442588c3287231e8401c800f03d20fb40e182c3094206bc0ec8089010e019429c833d1a96080c1c883fd0aa609ae331826a8a730224234847106620f942c944b18ebe1b7c42484fd2122395411f93710a863902250c75f0dbe212432b854d06ef036441e423b802613f47fa41e98f4221b40c3c1870d0a049a0c3c1870b8e003c01c87a107da07a404587f30dbe1d7c1bb8821096e02720f4c039001e07a41f68553081608ea208cdbb038508ee0ec82990aa608ec093440593f6281c32a423b8cbe098c2b481c31bfe28144fb90fd027e21c40cf41e98c6a00e20c3c00f0f4207a435a81270ad21a1491583ed03aa10140c3823b1bcd061e0e186930b5a0a640c344058ebe4cfc7b941878aa609140b9840b0eae397c40e8a070e8e061a135c245035e003c131803904d60762192c325115907a60f4812684d7226c2e682690d2e476449183e5080a067c1358425087a08442088a05130e18fc0968dc288230b7c4c2426b8d2e226c17b826b10d1101634b843921fa0bdc135c64713e907a632f800f00721e842b4868524560fb40ea81d904c609140e181e9027e21c40cf83c905ee154c9b1826b124611a444a8075053a1fc44d9827102e61d4c6dd42f78d2e226c20841e98fae0354205855304d6225206ac84918664dc472a400f84a206bc007922b061e00e42028251035e003c34283ed03aa00e43438683096a067c12281d90f5248ac187829f0ad209a43d08473094212549188553124607a474f82f700ea10bc18c81730e8e1db44d980d50da612c4138872b20464a1c47d869d0bba2382007c00f20a204fa284c56b0ae201b224ec04b186a01b20f4c5c70f421fcc0f4881d0ebe0fb2228c4d5027d03e607c819a801f00e43d0800f07da1144645868910d911464398e390d6e1ad40f4830f0b7e48c427742f98c3206ba007c00f0eda026417c8039093a114217cc1d500721e840e18619035e0be400985c70b7e1a3c91583fb98d604fa17cc13f079a03c2007c0390f420fec918800f05f2004c228c309080b1a2c09f43ff8b6a070a1fdc5c70b7e207217cc089010e1ab43ab927703863c1c18781d50c3204fc0d781170a11003e36f8d3b10920b9c0dc81a5192e27e400782f90e2d003e11b800e8757171c2dc931b1f690bc618482f110450bb618482ed104503fe07f819a874f16248f743858b8e15cc361436da196004a1b2c1c10f9d0bde2d0824504d21e843eb840b0ebe34ec40f881d02fe0c3c2e4885900da0554108427b8eda0c440dc8cef0f2507de0fb81ae84df02942fb4251838607de30c81d482d70e740cd40d5928a281c20083ff026a04cc3bd827b052e221c34d867a8073075401c80a1835e18640e140398f42163401c80a10dbe1d7c7978f72814300e406a858d0f42028418a82a502d6082c101922b066a072a0b5c1c7069e43e422784510d0614ac76b845704a1028612281730da600e43d081df0b1a035452a81d90f521eac13181d504d207dc491842908ea0bdc3b684f50412195c1b486590336012c0a1816b0142) (ReplayFast.packedGroup 6 0x11362b9880887cf22746418bf108923934668915509b23eb41b886af04461ca4393872507ce0dba224c89d19062fc48aa8874885b05342c4859e88330e945a34411874a2cd43aa8b3c881315641fa44058362456a1ffc4d122b213321f6c8310dda137a1e9c3a51c550ec62f080128743162400941a587fa06921cfc31b119904d609a939a873b09c46aa81d487230c644018897123610b41ef400b80c2002a1c7d04b18950e3606083b48713201c3ef878486f316a403d8f1086bf149401e80918122053486642318ece08c439f417787624dda0b6c52102ee05b41af860886d72dc457c8b4716ba35dc5d043639a061c121afc03d1eea167a185c82d0c850bae30586050a0a38f2172ceb11d460d8a171c70700d90b2e1d08bd504c50b1e205937f02e50afe0e0834a851f12540e0868b13a60d2c1878743216909fe7638be7179509f63a3876719e609c2114c527132d08362b285a28317007419c8495109208f41c68395079a04020b5c56b0a123edc18787bb031613ca0a7c8390dde1bb41af41078a4a1e72059c9431eba19942ee863707be1b5c13e84068123051c1368ed1029d00e604882290386075401c85690c3202ca01cc22908120e5c106816b031a070404880211e0200e40ec819f04fe499c491807513664e9c08381d508be070c14791c31e0e05cc245937f081609b429786190d8206bc2c4860b2896034a147c22908120e5c106816b031a070404880211e0200e40ec819f04fe499c4918075140a11cc22f87d724ca221a13fc56b25860e1424b4091841a1024188822902d60e5c13f81d9038206347808c8b012200e213fc22904fe248c204820d02d60e5c0e181d50c3207040c681af0696499a13fc22903861024106816b020e05240cf827f08be1a5c2ea8075130226cc5028489110e1f5c8e191011e0e07540b98747091614f4365872f06d6185a13fc311198e0f4c78042798bba04dc680426d8a661bb43cb426b8dd63762133cf8f10ed097603a91f2848707742929227007a168c0d0824284b7159424b41bb8dbe06ec03f85a3277e1c520c3c5650b6228c40c340d1a14a1b9c32887970aca14cc29284970026499c06841dd8dce1ff40ee42518f2e0934292806c8377148432b86590349041e204820d02d60e5c0dd83111fd601f412d8f010382235436086c700da069c2e38815024a337c13681072471043603e81c106964a7c363806d0faa499c0d3880d01ba043425f860b05d61a02017c02f038505ae0a48c3b02d6067a121c0131dba12f207ac0f501e60fd20ddc1bb045305241cf85f8837705241068409033e0e740cd8cf70376047403e92650f421f1c0ec825d08be0e5c204820d04a2067c0a48317073a33dc3e487b50622066c0dd824305960474212826710d6272424b892300ea281449a807d02da05543b682690496221c23287d708161f7c3f0826b04fe02cc331807f04522a2c4a288fb1f261b6c13c873f209600f213cc9c9042e337c1bc817f07ea03cc0e142298fc209e413e878104524d6a13fc76d098602a2114c6630cd20a5c47589051fb608a41bc426b833e05241ce826b0335099e3e381d9033e0944204820d02920e740cd8cf703760e5c18b825d08be1f243da831104860b2c4e48497124601d450289fb13ea25045458267110e1e0447d826b8b9602a431d80b284cf067c2048149073a066c106811d00fa49920a0c1410b3d09763e3840904a20f4c106839706221f246c4425b86160b1ca09407f80fe0ff2128c149041a10241cb83110eda09440cf839d0186066a128c20d08120c441cb80c31875090e239848909d2499c49140b58622440474f80b483bb15943cb41878a120ff4032c5650ae6168a01fc449089632d201ccc8b08c211345f790530b924e9c9418f870a2500ae0a3803c801f1e8401c800f030e019401f813d005609440d781dd0aa63a6c6f341dd838605cc0ea869310da076412286d304c6102c44d8e5f140e26d42da8dbb04e21d1c32c865703ad06663728eae832b281c4da81dc8057019412287a10072003c0c3803f027a21b40ec87a90f5606540cc8923048600ac2a94243838609140b986d304c6102c44d8d97140e28144da8075033e35e413881dd8b6a07520ccc1c310da09140b986d301ae154c14c840b03aa06646ff8a07136a186468381dd035d06662d181f7273e18020cac1c310da05cc0ca892301ae154c14c840b033214f40ea4199924610940e181d904c609140cc874703ba06bc0f485a30b3e05b412181a50dca096c03684711a12187212dc06b057e3a7c2bb42438ace140c9eb806c83d3198c17b41dd8e8e195c0ea875304e219640ebd145027d06960a7859e8333248c36982690e564cd44d98c1d136a120424189c114123e7c6ff84050d76168c2cf81af123215440b6878b04fe07140a785672712233a0cac86d07ee11a40ca81af032f441c09f402b908e224c259802a832b21b41fb8469038609140b986d30b9a065c684940304e2154c0ea8753081614f40ca8fba832f0ca441886e5070e1b049358199010e065c854846f1e4506560b982631a12500c138855305321d4c20584791c8504f60f483ec821f18840cd403f830e1e84436803f07d902ee0e18dff1b4216d201fc7a1001e061c01c80d5032a091443681d90f521eac0328553081620ec419883702e6))) (q (q (ReplayFast.packedGroup 6 0x17a43d085a10f5e1eb437387e9024209b468f80a7238e07b46548a510aee009436e40a790920dda008c4f309d215a49028447162650a400884e506c620ac053401189e62dbc90280bd09d215a43d08121002106965a28313062e345ca1b8f8482431fa40ee826d214a19441d081a4802313cca148447109e279c4d38b811afa2dbc66b8a5709d213745e187010f4a145430580c106920c7400840d989e64e02068c0d1001218d427482150ad204fc1408f0120a227d42398cca81a313a4004920501b213cc5858bb50a4215a45bc81ed1ce207844f38b5313ee034443384250c562bbc0e09051070a432c1d040d18f4203442d040d98012036490240d181a242942f285890979036627485690bd207b442789e7134e27dc66b80270c6a01d47bf80d910ca219c17790991119036627485210f42168437387e90f2e034480f8aff01b218248e3838c8013103c090824f0456213c3aa8635001248145ba8a3716be04fc2ea869708720a9c8ed8355169611cc23f814907a23942153c5a10dea19844588148849f08ac31a8009109e1d5410a828113ea320c5ba813f049e3082140c867084a047409f422b8c6a002490289e7116a08ac27989f705021d5451b8b5f016210e433084e28503335c4fb89a709d217a401387c1050219845b585a1186d0a06058861f0a7102c65af80b1166908ae31a800913ce27dc18882150453219c2129413027d08563b387a10b421fa48804167909e1d545c0415f93ca175434b8aab10a10026004840e813f27ec45a81ed109d0026279920509d200245e58b15084207c404f8d931bae0d8c415865f014f14548db83b4813f13cc5e58b15013e279c4fb89a719ae07c4053815981ca2dc2053c4f317962c5404f89e7134e3e045e286e70fd21e843cb855113ee42647bf8a5b1d0212e449289ed122607c42f484c1206e2e0c000c09f13ce269c4fb90991efe3a0429388f107be261c66b81e103e235f4023839f00020ed41a2880310c6421a004d20509d2029c0ac81ed001103ae8aa898510b2120462240098e3e17a44468dd70cce213c4f389a7211a19944fb8f7f07be259c25c892512160a5c1628be713ca2fc464189ed1226261c66b81f11b260024168882910de479c67d86bb014a1a6c0758dde82b313cc053920509d217a452b8447162650a4272884f06c620a441586cd0da21b3c4f38515076a269c66b8987201a058c0b3815916de216c1ef896719ea394a0acc4f30182111c42789e51906279c4a18b130982057c0ac416789e6160c2be863082bf13a414f854a82b313cc0b18a5709720a5c48e89510daa11140528fc3080e220c16c8280814f481427485e90456029c0f687ad0f5e1c7c42789e713ca27bc45a89a713ee335c4c38075190622ec740802709720b1414b892511ea23ac0ac8439055a455424086bb0d36377c2d2815f22ea06c467881390c8a1754583415f83e236641a28819105a19120acc7af0f5a213c4f389f71d020f7c4b384b9124a242c4f28bf1190627b44898cd7134e2c0400482650c6d029e279822b240a13a42f48a57088e2c4ca148b6f109e02f44f389ed13de0fdc4d38cd7130e244c45d815f014e13cc5b7912d02b20c4a0afc05b0b0a161c2c08701220a20a436886cf210e190c47780a50dad0566279884916de2c4c22387a1053e1e9c896908f042a2f0c2398217066e1b9c3f48a3522060a9a053c4f3109e2794641915513de22ec4f3898719ae269c52b8167045210dc8408d99068a1c04053815902be20b418d830b099a18fc27b84810d36042a114c4f322aa295c3d9829710b245fc4c2416789e6295c0b382288457481438f84e90bd213040f6884f0456279c4f689e5134e335c4898c8317e2009c31a853b111a18de3d7884f13ce27dc74087ad0972249417f83df12ce242c16287a313ca2fc464189ed1226335c4d381f10012094c51c91e70432218c35d88030d362142115c3670982481438f84e90bd2213c4f389ed13ca269c4fb8cd71226320c01386351d021ebc3d684b907be242c4928967111a00260f882d105fe094c115800900021b4476d80490e0118d6279933c8c63296431e416782ca059c1a64229845219ba0a0c589028100d63c38785208e156401a90948c3b171c307c1bf097d17fe069860a8047188c01145e1879a0704696838501e2004a2dfc1670dfe38b415786dc8b730c2400941b587e6164c46e40b5836a02d22d7c34719da21aa2c9c3190c9d147e334851e8197110433580cb201d10fe21f81f3230116363f2939c8af33d54822889913ee3dfc7a88075130e1a5c7408c21052e253c40386d509f647822bbc441195205946124547828e3a24048441589e64fca0f3c4f303be154c0ec826903cd06262178a73091224ac0c441e7879e24fc13140fb89e60f4411b8513082a03ec14c91410fae079a2a1c8c3124e29ca29dc26511962bf229ccb6301622ce206cc1dd04da151406c8d9107fa4422296c51304e112fe22584be8a270c441e5849f0829140e0a683a720be1422279ce6b09d33a14093436586ca1b1a268d1cb03a9127e0dc849f09e112fe24b84ee828b14a40a244bd841a167c0a6801289672d4c5a68d5f169512862e78e8c89171a5c5ba4029a78a1e1a013c029004a009c8828a2688df0f3c441405187760142230cb211a4e37fa22fc16f0c39) (ReplayFast.packedGroup 6 0x1b74216859f1cfa43342b98b47016e004a067c749109e279c4fb8be70f5a1b2c4d3815904963a0402783df1216033c5d040e5a19a02da067c749109e27b460e89e70d9617547aa898d062e0e7c29f8e3305ba089a03cc749109e279464189e7049617a403c85210ad2033c58d80750f822d245b5842d0a8e167c01e86930ae614cc442801306722042067c749109e279464189ed183a16344f38f510d96269c4fb815913de22ec0678185090645240ce83fe819f1d243658cfd0b1a0b3403d843d124a058465440798e92213c4f28c8313da30743658cfd0b1a279c7a889a713ee05644bf8113163604645b1402389e6028c14c863500122efc0118009164e2da421c8a4b09d217a44fb80751ae23dfc61b90fd16aa2ee43d087ad0cbe01e429086dd085a151c1af815502ca43342cf825100da234c2b9883920be400459f407980122c9c5b48a4b09d217a45cc89f71efe30dc3d68e810a4e2394478804f13a20f7c1628cd7087242046b88075130e1a5c2ea898d063a0e7c03c86fb069a188c0674079909e377c4f28079190604e43b085550c89028e99b80e50e92028c00083110c6a00242748c6113ce269c68781670a4215a4902807502ae15220b3c7490d96226463089e7134e27dc0ac89e5190627b460e8cfd12fe2fc409d81671d0204644a7817f0d3a479c866888508e60c445a78b39079602dc3e284f082cf04ec58c8121240d05663d78867055e1bfa09dc74918c2279464189ed183a279c44c813b08664b6a09dc9f71132373c3a486cb19fa3d444a7870f2109039631a8009177e2264072813b13cd055e2168547219a167c01e91e90ae6149446c413b8c6a0024593800109d201d45aa812106b1028e31a805d0145048608e82bf24cd028e31a85a100124b8427485e901461d246eb884f13ce27b44f289a713ee3074641897f1a1e31647168867055e0bbc0908b2f0f822f12090c74919fa118408c87c11735028e31a800909d217a45258b271772039405189e681cb002400640a39a921f02011c9e7001b352442740018c6a017490280a30c6a002492584e919c6279c4d389f719ae000458a81f102b2338c4f389a7177e2c5468c87a1249601d45ae8d0f13da244c2608023001a2e82011c5210ad210b40b78090801b269c0f88fd70d9627dc84c8f7f0baa3a044c682c507be0e7c46089210a2e008c81b40018c6a4814051800919c6279c4fb924b134e343c4f788bb13ca25fc64189ed183a13a4000800d0d9633f42c680e513ee3dfc5838b011c8a43f44a7867b21b60e62072ccd713ee269c0f88fd701ca14540908b62801b2da4586800d21f90246866881d103e171c2dc4001911a338c4f3924b13da244c4f28c83134e343c0888f510d96307467e84c100ea27dc3ba85e903e234643d0813b06fa2d3c0b78b751afa00042b48090800307c47bf8e81052e0b144b889210aba000481b413b93ce269c0f88fd70a2a492c68789e512fe320c4f68c1d024304640904091885a0244866859f103e15cc2dc41218ad2148430041198d9617544c6831d0af1044e63089e5190622640bd8297087a4b6a053cd2100d9028e31a800909d217a4051805d014d03be14b8085122e21fa053c5a125c2492c6718d9313ce288c3e08b0e81471684004924b165e2c9c5948afb2402226463092bf1bbe03bc4f389e5043e086c4d389f71382320c9218a1310ce310c44183f90ab50026279800901462ed444c889f176e097c5b340a3814e002400180a281ef3e8c29740a7814e13a407b88450fe20e0c46f8767015e054c12f8cb1111e114c6f386ad1c3e143493e40f78c6a029c2fc8383004202f4068cb07169e2e6c5398c8709cd02f62ea861f16062df45a586cd0a85029e00480a38c6a017644c93368013002420740278632324a004c4e90012017401387550bf2008400183830b4202bc8e383b713f62d2c4958c630dee23ec2ea8b74804f17e42f4884f13ce269c66b8075004e1f04001838316ad017600485f909e6000c26e802107062d6c00885d5118627940b3401189e62e7a004c4f30012296c5db8bcb240a13a42f48b830eaa213c4f387c1095e2f12004c40f00220344004805d0ece13a429092050ad2029c21684fd013a028c37381211d1200ac2b280832096004c93e8238814716840a4813f062e04249bb843917ce37b422e89fb13ea028c49b8c8308fe345c4418cd10322183407b409d8a4215a421684fd0139029e3b384e9240a347c05386610fd23a4405e86930b1215cc1aa864d002502f62b485212042168a053c5a110ce27ec4fa89ff116a320c45d884f0eaa2d2c5af949316fa46449948d97251233443f0811302ad027e90882b480bb13cc902800901a20044125805d09d214842b4842d09fa2e043aa884f13ce27946418bf109e62dbc38f8b9f013a027c7228b4506261b3413288a280bb13cc5b78a5716b650b418c84270302365c8048cd10276046481a84cd05a625b448f82fd00b2017415489950805027e2798b6f173e069404ec7671092424493f826b0dd2412c329401189e60344004920509d200445da8b67013a027c5f3409d89e62ed42d087a1161615a409081ed03c22d4a012c799151e207c170809c80230024068920509d217a4008802503da213c6eb89e7134e27dc8468c371efe219c580909905dd009627485690a42)) (q (ReplayFast.packedGroup 6 0x1c8435d812f0745027e5398927128207c43d687af00ea243c05e870f052e248454585f505fe4172022c00102e21b2c0ce819f00ea26cc0e1854112d624d418c82690622075429e937f0e5e1f5c43e82171046170c04281df1e6a188446380e90336145c69580450a9d021618883cb24621a2c949838b09d6127c0809238800b00042a981c3013e13a42f48001033e09a40b8819d048a1f045028935001e10fc1f981cd0d2e17546108dff05be1f5c20587df000a248c120827103e23e048c08fa7134a110418d831d12be021440341cd89d217a4000819f04d205c40ce82450f8228144d98935121e003c21f83f3098214842b484ab039a248c21684fd048209c40f88f812302269460b8425187a27f46fd82ef0afe1e143c487e10fbe09dc13581df19e6391c2eb85d9114e41741fa426b892a36d2120c001033e13a409083110ece144c8e1819b1cee077c0aa8e9d24ce0aec23990b706c107360cf819d063210bc8c4918113f627d40f888fb04e22a8c14c409f8002154c3ba80010386067c0b8819d09d2027c38f86e70fd2073434b8241000a248c126922b000e09c404c81d5051e077c13586650a36460c432426b8baa33cc18b819d03e24604220843f04d20a5c43780f304d6269449391bf186109ae2ea8697190625fc6ff82df1c8e0de430b40078fd20c443b391c3104a18747444005833e0674217800506aa077c003852c84831fa43738171033a09a43d0821504e202641358923214a0934328879710ee48ac825828f04821cfc40d83fa839b00040cf8171033a13a4139892300ea10bc49a81cd230207940f882710ece144c1408150839b1fa43738171033a1e8410a879904e209dc5398007124e2504545409f8eea00040e1819f02e2067427481730d96027c0e6892304e61a5c2ea830b0cca219482b89fb0afa4d32185c001038613a40b8819f0eea05cc04f81cd124609cc2ea819d087e1b2c2608269061609c40f88d1919e646044d28441190626c44bf88dd07be30847cf858d073e255429f91e0861700040e18171033e1dd40b9809f039a0cdc49142738ad201e20e6c19d087e1b2c134831900ea10bc8c489b3140a46044fd89f50a8216340f589a911f6250437e85d70bb2075428d86d712362154a2b409f800205c40b986cb0eea070c260819f033a13a43d787ad039a1a5c2ea809f06260cdc13881f1061623f44c682731986258c0ef8425108218fa185c31706150cde16c84e8862706740b984c110c60b6413888010617077c17ec099051f0a3c09f42d9824204fa04fc5d50d2e1b2c0cf819d04d2248c04f83191e62199c88787e30e1d0736000819d02e21eb43d786cb033e13a42f4856900f2248c18c8075136628142a0858d05b209c40f88a73000e38744938885039a2374308872e85b300040b8819d033e13a42b48079124601d44d98a050b1a1b2c2a0842f06321eb43d787a10bd20c440ea937f0a7a1f5c397826d1046172429781cd236e403a0e6c19d033e248c217831904d21b747f6815d124e250446e92210746175c2ec81cd091a0fd2135c1f100ea3874003890f140a199c442888319a202f434e88e70d75027e0cf819d04d2248c1c983191c3a27ec4fa81eb11f625042ed8390804714540114097866221243a38ce7046e49fc13586e9012e0e5426f809e85a3156c72f42af84e21d640ea42a982e205cc153c74b03a90a6628981de84bb01d449a825d0e4a467a140c1df042e467a086c4f3021909fe27983be820b13cc08240e789e6039a132c4f32359096e27983f084a713cc1f7425189e643aa127c4f3217508e627984a6845713cc50f422789e64db210fc4f307350786279942c83bb13cc23641db89e60a620ecc4f314ad06c62798bc2834b13cc5a2419d89e607620c8c4f316dd063e2798b2c830b13cc57b418189e62ef20b3c4f3179505962798b8082c313cc234415789e611c20aac4f30fa904662798bb481a313cc5ad40cf9cbe1f3450290471cc502f63d7880a816f14842b485a280b327dc6ae8c370b0e22644f289ef190622ec7cf8e4509b21aec33d898f11e61ec402c915b0c4606c2000c001081d01e6290854700f2096c01e4079801a151c9338e93083a0a3419c806d0a66162c01e40238c02181c32f80c10b5d00362ca87b906bd002630a8e328003002400085f9001a000c01186350b42000c3a485f9004201e406b80b70d961d244d389f718b202f44c685d516c635cc5cd40bd862e0cfc599889f10cd01e63a48d1f00f202de4f3884f0147227c9bb407993ee01d4433889f1691008e00084e9001217e431a8023027e07041f18f01236a37246f385c723f1008e00185a1001a008c4d98935121e2a7c26080030e9201e45838b9b01a207c468c928701ae26bc59c9213191e0c5c0ed82210fb60d148c2837504a6063c45340798d961d2401085d50c3e01e40518cf31605028e06b814880f3008400180bc80471b2c01089a700ea346457f80d7160e2bf42ea905a801b13cc5de80030b42008c5b484a717ce27ec45a800c80470d0c0118f0106b1008e279800317722ef42d092e10042492c58684e7135e323ca298b5501ae2e6459f85d519e5000627986350002002427485e901460a6401187490d96213c4f389a713ee335c687815900f22cbc5b8807504fe2f9c6e88b5d0f5a197c06785210a8e) (ReplayFast.packedGroup 6 0x674274802504e210d400381d503be22843a58a0f142202f42178075126a26cc301907b0cf6121c49783710446200a012c593004207c43a6847b1f4d001e0008005000604f40ce8311000e27ec114400780020014001819f07e6164c010847b11f5001600280010aa6067c0b8819d09d2009438f804503b60abc1258513005e077c4918317000e048412283f3025a070c0cd85d508fa236c43e8491091e27143108c430eba155c33d89bc808b009400287470002154c0cf8171033a13a404f83c9008a025c157404584d206740b8855304c6011449181df079e0c5c07382ad001e0fcc47d8ded06aa184c0e14097800209a40ce8171033e027c13183c9008a248c330809d001e070c5f3869713ea0d54641847311021f5c04b409f800205c427482af017a00be000851303be03dc0e14025800a0004154400b8cbe00ba002c00503b600040ce83c904c6154c0cf817104d213a42f480451246009438f809f03be0f3c0f38317045e234c1568271122226a449b876703d6131c073800f048a0fcc37e87c11162256427c800a81cf09a40ce88d3018208bc10b86e70fd2074c1268833248d027e012800104d206740b8819f0aa6001413183c903b6011449184e90662027c13887b70f42003c37387e90f2e0934062901f2456182c060824f1b3211cc155409f800213a40028269033a05c40cf855304c60f240ed8045124600940e185e90cc2003c12283f317ce46043e089fb13fa27d40f58959140a24ac4e2895f206a03ec0cd9237013a1a5c2ea8c211bfe0b7c3ef84090711027604e84e8804b000400282630aa6067c0b8819d04d205cc36581c3004a077c1e78317018e0ab42eb8937136a150446340258002070c2748269033a05c40cf8553000a098c1e481db008a248c04f80850baa1a5c0b980ad04e207c43db8fe10f5a039c32f802481cf21a466189fb13ea0c6c18e892b2186257c3f3834c804b00040b8800503b6067c0ce826309d209a42a983c9008a248c04f80ad04e21edc3d0813f09d2117c0b780e7219a19440128153223902b60e180850aa61a5c0ed819d079202b432f922b0d06094c18687bb051a1f5c411879b0f32171c072c6ed0ae902b609f80e701ca004c05685c720e63a22073c331095203f40db923f0d82068412740ada19a004c32885c70d8e208c35e881d037a09842db83ed1d9d021629085690109027e0008173033a0f24131819f02e209a427485e9001e09142058105087e46043e08c4101ce07ac4ac89b3140a18bc1684085885a151c03283b0808b0c6403a847912b2281444290e51106244481a896d05a607c40f990da800b00042a9819f02e213a40028085008a070c2ea809f124604040ef80ad013204fc0e082bf021a499c033830f060213bc3c9849709fa171c43b88250f423a241f9827c821b48ac0e082bf24ce01b47a092c707d502b618b89230baa05c40ce8215000e048412283f3033611f47d388db10fa12440f981eb138a1e1c0568557188504060008553000a0214022809f124613a409f80f3892a070415f83cd0355027e00081c30baa1a5c0cf8171033a09a42748075126a027c0ef8ddd1e6a066c07480f3057e03dc1388543013206244378f410cca199c036829f052d03de000819f021a13a204fc001033a067c0b884e90a2609c42a1809907e609d409f81c1057e274c1e680dd01e234b4744806d0512004a022c0010aa6067c0b8819d008a091404f82711f0226944d884ab0385027e0008553013e0116000817102e6154c0028085033a13040cf84e9008a09c40e185d501ee077c0ce86cb04e2070c2ea854305fa248a07bc6cb100221846794045800205cc2a98005066e021400081c30baa1a5c3ba81710d96067c0ce826912460c6403a842f0bf6237447d89b312c626944fa8927128a150463181f303d6011432f886b0c7e18f43d68133026e225c27d856d052e0b740b481d4808b01142e383fa810b00040cf8171033a13a42908569010a0914080812d04e207c47c081d5013226bc48a8c8f18c6248c216812f03be0c5c1a480c1027e070415f812301ee182a097c5690a4210b44248495066217840c5819b008e095410b8395213a108c01e90b5056a17242c782ec825b00040e184e90ad214840cf83110ece144c0ef810d124610b427e8d3b1cee20940aa85c70576125c85b8012821b0c5c3b38311033a01d4244893506e20dcc60a821701d2066c0a882bf282647948b541018002070c042800f033e05c40b9810104e234644d289b1095504060428001013f13a404f80bd85b2248a04fc0010386067c0b8819d00ea026e4d984aa810b13a42b485210002067c0b8819d04e601940e18923008a05cc042809b04e229cc4968c1715a630c204dc7e90dce00040ce819f00ea24d427483110ece144c8e18a8f03be377404f40858fd21b9c0328171033a1e8410a87990f2e09c413b904b14e6249c4a08a8b2442122409681df0b3e162411d4045800206740cf892300ea26cc2178319038605c427486cb0136280c1388311008a07543dd853d0e5e085c0428621013f066ca09810d1e01026e00081710d9606740cf892300ea26cc0e18541121e0c64260826909d217a43d087ad008a09c40f88a73013624b44938c17128223747eb85d70bb2027c05e89650df2012410d8d80817b06740cf8923085e)))) (q (q (q (ReplayFast.packedGroup 6 0x318400a811080474cdc90280070a92008c31a408399ee1db427086e124ed008e044889900ea279c630809f022204fc780874f04ba48c459a4007800a008c0ce819f0aa6248c03a8a05000e01fe0ed826308f230840e1400783aa02840008005033e07540ce8075130224d418c81730aa6070c34b85d50a7a185c003813f01d21a1c0e08cf700e61db4012916b0cae034a039c271013204a41e68f3f03bd008e31a9205266e008c32f8005000222642a48319085e22dc70e81111d0a32a44fa81e50e9e1a1c3a38b75189e175436488dc80c71a1c627406196aa1d3c5a5402b913231846eb8ca913da27942198c1d1906385c4cf4023800a481499b86351132152403a811113ce28146308007002b4ddc804874f0915001e09f83fb0b8e16b482840058002008c36f875f00e60674134819f0aa6018c042809d000a070c131819b0b1200540ef80610056001a031c07303aa018c2b480a080c7008c039819d033e248c03a89350aa6018c0cd807f038637740ef884900020224502831904d21d7c36f83a703b6098c23c8d9712221f5c0f292750e7501fe039819d033e248c03a8a0512b210bc18c855304d20004011875f00fe197c2b48571035e33dc69d81db04c6096c0658479206a439480488af251225b4897407f804613f4039819d033e01d449a855300021d7c36f80630336020c0ef823f005601fc00940839bba070a03fc19d033e01d449a80010ebe1b7c2b981c31bba077c42480830b45018e03981d50046000403180a0800b02743af84fd005600142b485710a12025c67b808b0202004a015c75f10660ff42908c4900fd001602584fd010a1d7c36f80af002603dc11f8233017a00140738147005605b40418835023502f611a9490815f1d7c36f85c70ae602bc2cf8ab5028e12dc036409d8ebe1b7c03180fb010e16240a6807f085a10342b8809c80ff01fc05e40fb80c61d7c27e80970116004c07d80f70ae2142467b81018606207a07dc83308ce0ff207bc4fd0dbe1d7c009823f012e021407381470056020c82588350e7e49f4174842281cf1d7c36f8cf7103e06cc14d830305c220d40ab841a81171d7c36f808b0b8e15cc05e80af096e142205ec6df10660ff419d823d1e9102be36f859f0b46051c04ed3bf261d025e27e875f00fe025c0098235060e22fc67b904b0ae200aa04bc75f0b8e15cc04b865b0a11025e3af81bb0b3e051c67b4085813a02140dc85890932053428181a906720cc408140858ebe13f404281bf012d02763af86df0382021404e856b0682142204ec14d0b1210b435e841310664a2c04140858ebe13f4042809799ee207440f85c9240502162b8844b070a0db2039c023000204fc7428063956a14842b480a90c0a3dcc83f80dd20ed018619886e10f6a151c0c390ab07ca004c82f87350a120ff4216405d93ee270443287850cbe192a011c023024e008c7424059a25a39bc4d1404596922d540288afe8047000401181db008a06740cf855302e6075413183c900b201cc0e18245001e102c29e86d310ce27ec4fa89ff125626d464188bb13d216d481a88831f3e0184031847f0d4d01660ce8263033e09a42b4852112460c6423c8f7711a1011699b802303b60004022805d013e27b460e8073010a01645938b21163a48043138b28810b06040b28011044e189c0d8405980e6076c02e85690a42016409f40798ea21d3c5814059813e1bcc054907f0dca466c08b8c0f04021d1c46b821713da30744f39377022235fc02c8b9a80e715a4290842d010a1b843da90cd02f209b48b3405d8ad20172022c02303b600043798073013e481431a80450eea279c03a8b4916aa01645a740738ad2000402ec521007f04fc017c0a920fe00963b68658804715a40008521007e00bc491819d033e154c0b981d5038601d429e89351366281401182710ea6361c04b8244804715a4012802303be09142328ddd0d2641440cd402f8c6a0174017403f8ad201e4039803e805f0004017803f240a027c4f3807516ba0274022403f813215a4290842d015e004c1848497017a05e48cd907f044a00fc27540bd815e15a4290842d00260c2430785e1092a0cc467b80bd0b9214ac176936f0c1102f6933806d050a133a057c5690a42171c2b9931b0b4633dc2b183aa813f213c029c0530222187c22c409d8ad2148404bc7b500ca04fc82883350c0a1624a1d80d2805f15a40008521005d01ce188807324ce107c67b81bf070a12fa017c76d027e00bc19a8cb50152303c0eb404593ce27b403a8c1d16aa2d2c5a78eab0c4e2d5a017c13f1e2a0472011c76d00e615a429086e100460504270402586221db40398569079600940e081bf093900961c2923109e1008e3da8090803b084414b866510c9001e424814d059e007429b40058426285c7b24001800205c40cf819d000a000c1f9813d000e098c0118383124601d449a839d0706248c42287f104c61d9c05781df1c56085c691873f0dd2114c2a24023800205c40b982a70002067400383c9000a000c09e83f3033e164c010817109d2009449182a3038620cc2ea80231f390096000819d000e0f240028003027a0fcc0cf8593004205c427481c30baa06d47ce85c113ea145406090610c15001e0008005000e097c0b94007898200040028003027a0fcc122819f0b26008443c817104d2) (ReplayFast.packedGroup 6 0x1b42e3830f0d1e1b1c03e8fea800b000401c80050042000c2fc80d701aa009413f817709460a1c13183c902c209a42c98245001e248c13883af0da601d40cd89b303aa070c29e85d5118623ec46d89a513ea25144e18be7002e21ac09a84c5007e199c13c802702e2007c3ee87830a2e13fa012c005000210d401c4005827e001c0e18553033e06740008005050e076c13183c904e200b40ea82f9004a02142908569005d00963b687b50dc2195c012871702a6034c1039246805b001c0cf800503b6070c0b9855304d2067427481710bd207543a5802d048a0b1c3e089b2805b001c0b981c3000200e40cf8005050e09c427481d50a7a05c43a5819d04c6076c2a98367005a02b4491402d8d9611e418c8075005a443c4d986930d421a7c2b480b70a46407c29981c50bfd001600381c300020e5c01c8067000a02640fb81c11a5a0afc078812b002603742e38f8f19ee3ed2033c1c1000a001c0e18553033e06740008039072e13a40b880f3124601d44d981d5013205bc16380f10256024406e8e88800f481400088bd02ee10ac002c311000200e4780811d038248c42e38f8f0d8e01f44114001800a000400380298dbe00563af8036800f001c0ce80150792098c0028003001e09142fc8593004205cc36981c30baa276446e88fb11b624d44fa89271386005c43583471e86197c06081d50a7a00842ea8003048a1b4c302860b106603540a985150546077c0e2892307aa361407a855909fd001e00a8029000e04fa01bc7f1006d001e0038e84806f211465882e7111d001e002838302c2000c000803700ce08b400340678ebe130c01f40298c6a3a1409f8001000a00542fc808700520a8c4188833022e01ac03384e126ee0524088889f08720c5c03c84d71fb232a2014c0870002001400a85f9000605848e39377029215240888083113e01d401f893513ce20dc2e5883b06fa054c1e9884f0c3e00940fe82170e461c945be87a103c609dc01440878002001400a85f90006035c06a8161007e020e9bb8549113e01d44f3809e807f02a4017829d2455005600285f9000200fc00a81c303be097c2c980f902e6000c122802103aa1ac4138876d01050056002825f002a3a12041c3111e020f8c0618dc8802b04fc0418001007e00142fc8015238e044454f80a91e160afc1488cc70382005400194c700421b4c03c8dc909de109478a806d011a0ae44a9889501721ad417a860520fe085c06081c5068e24b44938c1d17e2237439786a30baa17742ed85a9147e2ce45a784850751020e0008005027e0c443b68a9f015202d201fc435000b0014274402383c2308400840078132008a002c083000a0004003803f013208b409f8023810e06dc0114087956a1d7c36f84fd221606f467b8c4f00da0af440f403f8002001c55a875f0dbe130c2708687007d020e0008007000a04fc01bc75f0a9a212436f80a90cae3dcc28789d50962034c0db923e800b00040038005006e04fa031ccf7014d016647c8dff17d22d3a01bc1b9156a1d7c36f80370046130c08e8f1509c1008e043875f0132008c51e833b0a3a02a408b8657181e18b2011c75f0dbe313c9538022806f1d7c2898036800b0004003800500b204fa01bc6df10921534385883d006e3d5a02cc4fd0ebe016441981170152348202cc4fd0ebe1b7c39d80590b7616b202cc1c123f24a7c01185c70b8a0232011c75f0dbe018c3604007800a00040038023033a067c2a9817300b2076c13183c9010a1b843da81c30d2e175404181af0cc607a429a87d713ea1e5c4af9280810709a4131819d033e154c0e185d5018e077c34b87b5010604fc254808906621b840ce83c903b606dc07e923f01ba093c0d080c50c921f5c03682530b62197c19a857481071b843da90ab01064334009922b0ca21e5c0a9856f03ad02160b98269033a0914007840b0da62f9c4fe89f5138a320c0c18f430f0a455472f8e6f05ae156431986af073e18e202cc023038607dc0038001027e005609080150132016203fc6d313ce27944fb89c1190621943c286331cbd008e0028001004618d49028e85266e04449bb81db027e042403f8085013d01fe9bb843903b604240428c610e9e2dd434b809700fe00bc1e8808a812f197c341868705ee13843708192811720cc0a9802505b61e842398354810b10e44f389e513de27dc66b8c8311763a046ae8be71252455426c817b0cca23cc202829681071b84866824c80ff28dc59a847f087202c445a82b7045e318432f872522b901ce08986bb0b0a160447690870bed008e00380231d0a000413d8099027e01660dc80f3057e0d0408640239d0a001c000813f002b03cc09081c1057e0264933810d21961f2c18782670025001e0028015033a067c2a9892300ea281403f8015124606740cf8075130224d418c81730aa6001c0438005000206e40ea81c30d2e175429e86190c2e06bc09f80e9069601cc18881250105005601181db002a2efc0b38b2f16ba01d44f392bc802b008c0ed800702fe00142a4801503b2063c0c0819103c20c640b2874f109e279c4f28cd71286383c6418d67004e08ac70b8d43039204dc08540158a92008c0ed800500021bcc00a8a27164e2c6c23c8b1d0e9e318401989e713ca27bc8a4866513ee320c45d805925f100562a4802303b6001403a89e7140a)) (q (ReplayFast.packedGroup 6 0x20ac416832106460dbc3f2915511c100ae0008013002e3a440ed800516922ccc18f9405160213d445440178076004c002801716aa52740008b69012a2c3402990a31731005e01d801303b6001400b8065005601e40348c6100a21d1c03e94d3160a198c919407d8002082482a80db0f9d01e60008005002600ec00b806500562d3402a820920aa1db406d862880572d245198b6b04a200ac3a78b5e80cb000400b803b0026076c002809500ca015c034807918c101a623c89e713ca27bc03e89f7190622ec89c8cbd1a8639bc00f8e17225a161ca5840578076004c0ed8a2f1d562d5c0228aff13da01fc3a88c1d0f561ea49438112807f11e421489e713de01f44fb88bb1f8244e465e8a3b007d015601d801303b628bc5a6804515fe198c2e789e713ca22d43a88ca91bae25e4641843b087a350c8aa84d90226178c076858511e209bc09c4017800200143ba803b0026076c37984c918c2279c4f289f71906350c032915509b217b44e68549002e44e402a80570f610196009937680c711dc895405999062fc47268e6f25be1c9475583d3168100ee7428023800214842b48196802f11e403a401380261054000801309aa0362009c0132576000404280139132004c7428001000a047c04f89e51906005c0bc80590fae008c034845b01c21a1c19681530c1214a48d393bd0e1a20f2011c001004614ac2948063234e1c4c9de85fd1b39008e0008cf708ae00ec0008cf708ae1c6c105922b0c120d4c41e401780020ca41e182d51dc633dc25a852b0d06115c50e86090b3a2a1c04085610e3648c41ad84ed09d606e42dc40138002001408f8053000a021c0bc8e85000215a400b808919ee008c50e82030dca14ac76b8fb7061e0b2414180650b8e0e9c00940658d1e113435e4023800214842b4808900ca33dc0118609150e022a011c0010a5614a43898022811700042b485210e36182423580810b92159c55c4089800215a429081bf08b603840be8609065a0512032c00119ee320432b86e50395005e00085690a421b8475980650ba214c400b4087800231844f28c831132001416a808719ee12d42b586bd0d2615cc2c488812462004c3eb830905e20bb417a408780020f0c03481bf0ae248241c292308047469c04093bc801300041ec8590800b00240ed8005030203440b3811903221d2442789e5190640246cb80230d261f5c1138415010700042908569016e14cc29284d30c0a1eec7518f8d0101001699b800903b600145d78b6716a6291ca188d4900eb318401989e713ca27bc03e89f7190622ec89c8e6f007f44b4017c5871345001600481db000a292c5aa8b691fbe2e646a48c61006601d44f389e500fa27dc6418dcf227230843d686dc800b00240ed86cb0e9231844f389ed13ca27bc4d389f7183a320c45d8d0f02b241140179383027600fc00282cd010e01f45b0402f800200240ed874918c2279464186cb13da307482289e7134e27dc0ac8d0f13de22ec017813b0a4200fc00282cd086632a432f91071dfe01f623c9148807f2d8c2148479206a2662017c0010012076c3a48c6113ca320c36589ed183a41144f389a713ee05646878f51169e2d247228113059a148421e8ca90cbe441c9d440098c6a002444c8ba106fe00040048899010900260008009172e188c577802d89aa3a12004c027007e00bc5df8a5b17422d745a386cb0e920c7c427861b13ce279453f8b93134e27dc4a1898d17e22c540ac85cb0bb217542eb8009044617d436b88ff123647ec62c91270f4216843d6802d052e1094434815d28ad00be041949d005e020c3a4884f13ce269c687813b27ed00be041949d010600fc3658749109e279c4f689e5134e27dc4a18c1d1906343c0ac8cfd27ee01f4002894f0866021c434802f166d020e088800101121d2442789e7134e343c09d8083169d022600085210ad2441c1ac80010a4215a4883803f0d961d2442789e713da27944d389f7128630746418d0f02b233f4044807d000a253c219886902ba393c570862b166901f603e8b388113000488393aa807f103ca4d803f17420dfc01f8001010b2e8426a932280cf0bbc433403f8e92213c4f389a71a1e021403380010e92213c4f38f51027600fc2d083c305aa05ac1b240878cd640b2033c749109e279c4d38d0f02763d444f28c83007e16842908569010e00042d085210ad201941e1806724120c2429280130b1202da043c47324622214349820c810b2d3c8ee8001010713549d4407d89120c7c6418bf11d7242bc66890a7134101d6214884f0066279c4f289ef229219a44fb8c831176373c8048d97206a19b4265406780020b541e1849f0f4204c42d0403f8e92213c4f389a70d9627dc0ac89e51bae219c921843305de146414b85eb064900e6000820503f648ac171402f82ba393a016c00107ae053c01688350bce083c2928350805b00041eb814f062220f475991a7049214cc1a8857b2525009e19e8000804b19943338297112e245ca2b401f891a421200bc5331e59001e216806500250016350848d110900060008039000a1c7c00b827f000e067c13183c1050e0ebc3eb87e90fe213f413882a10336003c2a99141095243744914017800a000401c8513082e005c21883b3033d005e0008039000a144c1cb81c109d234b415f8099025603c406e84fd0026) (ReplayFast.packedGroup 6 0x20d48d392470c0e197c2de8501084a436471440158002006c0028015005a3b8200ac0010036007400283970ece0c44020804b0702209441384fd002a166c0dc88d48083000418887671e0206347db85c91cee4c9427e81a70d79006e0028013072e0074020800106521d9c11b926d24c612ec74781a324fa006c907401d800a004c00e8e9100aa4d44002405580020144026814317aa076c037807109ea037c8d39107248e3524303865f0b7a1454212901d22ba126ca548c9880a306441d281a4809b10645b8401d8026001400e8041877a00e401dd2590c36457c1dd8b04807300042e98ea910e2099401d402980de3a1200ec01d1d09007e0008329070e00fa00ec001065201bc09f401580023edc0fc8c95274e0bcc61440058c6a001400e86df0026007c00a81da803f001400e80291d0a00040118013003a00143af8045156a01b40708041009a27ec4fa88b51906213c09f84f50b2e007c7488c2106fa00e2026c00110ce109441740418002001400e8ab50ebe011403687a11e1e3dca01ccc7f0001007e3ad8b14803b004c00e81ed003e142c01c401f8026007405181ed0026007c2d0884f1bae279c32f89a713ee219c717804d22722d7c0208b66809b007c00985a103da213c4f389f710ce38bc4d38dd70cbe2d2c5a980419d76145481d401d803a3a1201cc013003e213c01c89e6803b0004002801d11be1d9c3f88845098602fc26d8e29027e4dc45ec401d803a3a1201cc5a1134e27dc4338e2f007210a45af8b6716c21b346af403996a61b34259401d8002004c0ed801f0b42001400e874703da010402384c3227227ec09f893718fe037c1ee806f0072491c9d18315061a3a440a48371042e38fa00ec0230026076c00f85a1109e375c4f389e50cce269c4fb8c830ffe219c717801d22724dda00ec1db16ba2d24075843b0039011e5af875516cd01065a5875516a5007e7428003266e004c00181db008201340f6884f13ca1dd4002871f0a92007c0288e91008d007e42789e51906007c4f389f71bae057c9fe40518cbe00ec09f404d8002000c0ed8775000a19843b384af09863a4402389f526ee04fc2a48333220d011e002871f19062fc46108b4f00aa2ce2020ce85000201042d9804703da213c4f28bf1190600143f480210a4201442b48083220e1a4c75e836a808f001474280010fd214840238e890f7603842c586091c7a1a042808faf0099011e00087e90dce1e5c3cc826d2096469c118804d010208d463c8fae8083001474280010fd201040238e8901c2162c175404780021b9c023879904da3d3c8d393bd01c207fc040404180021fa402091c280ab0c7c24490af214e228a028c4a50001011e29086e700d61654121404580021b7c9d2403b8002037c2e991070c160774282852e802f211c02240058c6a04fc0008005002e01440294005827e004c00b80050006011c02a94c7022200ec3698549000205249bb831f113e16ac427865f13ce441c2e5898c80ab0004028c4f51d09011e00083e9002d011600083c706523aa42e980df0406099450a81530c1214a44ea403fa54a000201dc00500421284820915f1442227c90f89e713b22af418f91dc806700b400040179a92004c00280030b42005c11c8b5516d2329c4274017802e1f3c00b80130066279c285884e8067005c002800300264b842d0802113ee00cc250898d157a477401d831f113e2cca019c00113ee16840108329078e00cc285803b9bae44e41284017827e005c002800300264b84010802b0076338c44f8b4916ce2c045998221063e2d8c2ea898d126a26cc0e791a08077001400180130b42279c4fb937700761522015c00101be035475485d30586491a00bc0050006004c2d08017007e00ac427403f800a000c2d08013002e279c4fb8549115200ee44f9138806700045a98b4916ae227c870402b913e22a200bc00100e2441c32f80a31bad004e742801188a20002002c017082a000400b8167002603440ed80050056069410f8d0509ea089c0c28e4d140e24dc6ee80108057118c0004017800200ec00981db000a005c5df8b5d16e210a40158b471d220c7ca028b151a0a2f1436985ef172613d49b2402b96e2076c0158b930cc600cc3a3875100fa2c52015c0010852296c3798095162a1d44028803313ce27b44f786650cce27dc4898c1d117644e44388af91706011c031802b13460b1431786030d7500ae17d82b104b1005e01d801303b6001400b8e9100562d545b48b3f08520c7c01f8b8b0cc63f042f7923313ea250422487811d6d00fe0008b7b0c3e18ac57884f5161a02ac738402b8026005c748803b03b60014015804500aa10a401f806918c201644fa89571f8244e465e8a3b166e2e349f5912d0cce0c7c50280b3260900fe000804508521bcc3ba8d05007e014457e8b05063e3f041f389f480ab0004002801303b600ec00b8e910056011459880551a0a3aac0308506808b00045a48b3316c20c7c2e79405260a2c046828b6a8057000400980171d2200ec0ed80050056011402b806918c21d1c02c89f5227232f43d0865f0cae06640e5405780021bcc682805318c201d44f68a2b146e288c4898d14808b00040158005008a015c27a93aa808b000400b8b31145e00ac0098e910076076c0028d05008a2bfc0298b4b13ca50141d681751906))) (q (q (ReplayFast.packedGroup 6 0x1c2a9840b010209c4004826303b611e40e18c21140e04fc49b807907c100260028007038600140ea8009021d009e0028023024d0036002803d008e10a43798775010209c40ea85b5105632f489c8fe5080205740174007800a049c002803d008e070c2a980070d2e175401883f70096076c131817302e21b2c2f4800d048a003c20580591cbe3ccc3338665140e28144d489b513ee270416392dd009e1e1c3c2805f120624740e8855912d2033c024874d004e1c0a006c0050386154c0ed81710d9600341388029032a37fa014c7d7027e004e016803b002648ac341802900aa0934146805100ca01aa009c03b009a182c0a982950d010036016806f027d001e002817300620034003800f038605c40d7855308161342006c03d000a011c01881c307ee012c0ed826302e605c436585530bd2006c0cd801304e200343a68fe117c20ee4122800f0816014c3498e5f0086281c0d689a90b7e0162029c03d000a102c00782450a4205cc365805d0135010e72f80cf140e24744da8c6500f5004e002803d008e17a40e18031005a012c0ed826302e605c43658553000e0914007840b00260f3c2378c9f008628142bf89f725ba019a009c005007a004c0ea874b26fe014c4d9406b8f3608740724031827e001401e806b04e2248c02581db04c605c42a9810900e2070c01c81af235600f40238005038617340b9874d0d96076c2a9851f04c62f84491805b0eea00c412d91d9197a1f8c35089fb13fa27d42f6808f250a25dc19387bd07ea157c28c84fe8063001401e804702e61d3436585530a3e070c5f08fe10cd60b1401886a10d3e1aea018c047007a00140b9874d0d96154c28f8fe10cd60a5c4b881c30b9a016c3ba9009140e28142f889a9136a023c7eb8541064e00c42af830480e300f4002826302e609c45f084790852077c16583e122a224d449b87e31286256c2498e4e80d7001409380050096098c491805b027e018601d806d00de013492380610c0e407403840698cbe013202dc005007a154c007840b21b90166002803d0aa609142058dbc809700140088126808f0014134403d800a067200bc03d00d233dc02d4001802e1db4000836919ee00f40254007800e00a40168547022a001a019c02d0dce2124041838f1b2100360168521001a151c0208059083a3d3c023803306f6021a002c0050855007e01d807d00d6007c025407d80fa48ac03f40578952015a000c1c70001021e1728000810b02fc000408395260002040cd05000101fe2f9800080fb20bc000407990e2000203ac4d5000101ce27a800080e316f4000406f80de0002036c071000101a6543800080cb174c00040639d520002030d1a70001016e640800080b3405c000405798ae000202acc6d0001014e870800080a33974000404da20e0002025cecd0001011e1a78000808343e4000403f9bca000201ec0e1000100ee06f800080670d740004027804e07d2016c32b000100a62278000803f082c000401784120002009c3c50001001600980051d0a005600082a310660cac06f9107248e31b472e904f095a222466240138c6a4cdc00080050656005400b8013003e014a009c005002a004c00fce85003b000436f875f274a037c55a90f9105d004e000801f000a0cac00a80170de600cc0ed802917aa213c4f689e5183a320c0098179003a531c8de869722c90076000832b0dc2091c9da8a92802700cc5ea884f13ca2fc464189ed183a004c5b08a3b160a2dcc59b8b8b003a4554462822124a6304c415832310b9004e3128012805300041f48014803f006c742401d81922d8200bc00107ba08241ab803e8027009c42789e51906279c4c389f712f222d40198109000a0fdc2e7866310f648347e082b3002645548a5801719a211544d180ed0b0a16042fb9087014a033200bc84f13ce27dc8a589e5190645549068fc10566173c331897910f6261c00283f7090252b46a180728027009c4f389f7241a3f0415985cf0cc625e443d89e51906261c45a800507ee2ccc5b48013029623146a1805b0d3a1aec4a68442800f142400340158c6a3a14000803303b600540f6801717aa213c4f28c8313ce27dc4d3800501be007c883860b003a054c28a901f0a0a38f45188ec2803f00040ed832b0cbe48ac145844f18da413c146932b1dee242405f85111b550076000801b01be00cc00291070c1646c40a98515203e141471e86971462304414985a11d75006e00085690a42441a00bc0150066076c7428001078e07b4002832b01be3aa42e98a6b03ca3d3c161842521f248ac30591b10a2a407c2cc83db0b422894a3e4013804e0acc00283f716c22da459988ab0b9e23146a1814b02c6056c34e85f70c860b0435d400780020cac2a38013000d00560008005065600a2003c3fd007a001c292832e802700042a3829501c61bbc87c87b9020d001609f80050026007401d8001000a004c00e8bd5003600542cb8016803b000400d84f5000a0e5c009801f26a1006e0028013003600ec002801b002a004c0158bd48037001400d8013002a000c9a880010036001400980510b42126c02080df00e2491c30286070b7a197c28a842510d627ec4d494331d76365200dc001065200a200ac005002a006c00e81db1d2201345ea814300a21d9c016935080831044023402d800201bc06f8071220e) (ReplayFast.packedGroup 4 0x8647d388fb1f3a07bc4a289fb25ce145c44b84008013000400387f1108a00ec3b388df00da021495b8606800f001401e804700ea098c0b8855303b6001c138801b00120fdc00581df079e0b2c0e1911f140e281449b89f71382494c96e804f123a0034122800f07e60a2c88786670cca0c8c1ef829701de00d403b8858801b002400d807500021fa4009400b800a00f401d800110920194031805703aa109402081e509fa1d6434180330c16003c28a8a248013001401e8047003601d40ed855304c605c4491842908f200240ef82a503861a5c887911f23b2476c36686cf0da228143d789430049002603a8038800f001401e807503b601b400d806100de013400783f3062a002a000c005024e00140ea81c3021e001400481df000e000401081c30baa012c131817300060914369801500e6248c9e0827080130004015813e800f0014093800501fe001401e80010042070c2ea804b04c605cc00182450da6003c015801504ae024c49189f500da10a4034886a800300140938005001a009c003855302e60004138800903b6007c122840b0da602ec0ea401f800a003400386e10f6a07540e18621003e066a006c005038607dc0028923000e154c0b980290012098c0ed84791b2e281c50289b513ee250c02d800d038500a60028923004e)) (q (ReplayFast.packedGroup 2 0x1400180010ebe01140e180230022098c0ea80170aa6076c00381df223e281c49b8019033601cc923801d05960cec2d38922800f000c000875f0dbe21242a6803e800704fc0038015000a00f4023800700060fcc007802100ea098c0b88923085200ac0ea81df054a11d4004827105961d640e185df0baa) (ReplayFast.packedGroup 0 0x281270002000c36f875f006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455142 : (runProg 6 (evenMask 217) (s2455142,get4 s2455142 0) p2455142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h58 h59 h61 h100 h107 h112 h120 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455142 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2846,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3880,Z878,Z878⟩,(R Z1451 u61 61),(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 Z308 71),(R (R Z3232 u59 59) u61 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),(R Z3959 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1543,Z2365⟩,⟨⟨(R Z522 u107 107),Z3491,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1191,Z4035,Z1191,Z1191⟩,(R u65 Z1670 65),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3718,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1358,(R Z4111 u100 100),Z1358,Z1358⟩,(R u6 Z1915 6),Z2713⟩⟩,⟨⟨⟨Z35,(R u120 Z2908 120),Z35,Z35⟩,⟨Z907,Z3904,Z907,Z907⟩,(R Z1479 u125 125),(R u44 Z2232 44)⟩,⟨⟨Z368,(R (R Z3289 u48 48) u56 56),Z368,Z368⟩,⟨(R u6 Z1060 6),Z3979,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1567,Z2401⟩,⟨⟨Z574,Z3546,Z574,Z574⟩,⟨(R u57 Z1231 57),(R Z4053 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1715,Z2595⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1380,(R Z4131 u107 107),Z1380,Z1380⟩,(R u7 Z1971 7),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,(R Z3920 u107 107),Z945,Z945⟩,Z1500,(R Z2300 u61 61)⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u70 Z1099 70),(R Z3996 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1587,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨Z610,Z3589,Z610,Z610⟩,⟨Z1275,Z4072,Z1275,Z1275⟩,Z1763,Z2644⟩,⟨⟨(R u112 Z784 112),Z3803,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1400,Z4159,Z1400,Z1400⟩,Z2005,Z2786⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3173,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3943,Z984,Z984⟩,Z1523,Z2334⟩,⟨⟨Z466,Z3413,Z466,Z466⟩,⟨(R u71 Z1139 71),Z4017,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1624,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z648 6),Z3623,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1319 u122 122),Z4091,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1879,Z2675⟩,⟨⟨(R u65 Z834 65),Z3841,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1417,(R u121 Z2098 121),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3884,Z886,Z886⟩,Z1456,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3255,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3965,Z1035,Z1035⟩,Z1547,(R u112 Z2369 112)⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨(R u120 Z1198 120),Z4039,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u65 Z1679 65),Z2570⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1368,Z4116,Z1368,Z1368⟩,(R u70 Z1935 70),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3908,Z921,Z921⟩,Z1485,(R u44 Z2239 44)⟩,⟨⟨(R u1 Z377 1),Z3320,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z3983,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1572,(R u112 Z2412 112)⟩,⟨⟨(R Z578 u108 108),Z3564,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1246 121),Z4058,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1727,Z2613⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,⟨Z1384,Z4137,Z1384,Z1384⟩,(R u7 Z1977 7),Z2761⟩⟩,⟨⟨⟨Z163,(R u121 Z3040 121),Z163,Z163⟩,⟨Z950,Z3926,Z950,Z950⟩,Z1509,Z2304⟩,⟨⟨Z437,Z3376,Z437,Z437⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,Z1608,Z2488⟩,⟨⟨Z618,Z3596,Z618,Z618⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R (R Z1797 u100 100) u107 107),Z2649⟩,⟨⟨(R u1 Z798 1),Z3811,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1405,Z4166,Z1405,Z1405⟩,(R u120 (R u112 Z2051 112) 120),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3181 u58 58) u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3947,Z992,Z992⟩,Z1529,Z2346⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4021,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1634,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1325,Z4096,Z1325,Z1325⟩,Z1884,Z2682⟩,⟨⟨Z849,Z3860,Z849,Z849⟩,Z1421,Z2117,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2892 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3889,Z895,Z895⟩,Z1462,Z2181⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3259 u125 125) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,Z1553,Z2380⟩,⟨⟨(R u44 Z534 44),Z3510,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u120 Z1207 120),Z4045,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u65 Z1685 65),Z2580⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1372,Z4121,Z1372,Z1372⟩,(R u70 Z1944 70),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3912,Z928,Z928⟩,Z1490,Z2277⟩,⟨⟨Z391,Z3328,Z391,Z391⟩,⟨(R u6 Z1076 6),Z3987,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1578,Z2424⟩,⟨⟨Z586,Z3570,Z586,Z586⟩,⟨(R u121 Z1255 121),Z4063,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1743 u100 100),(R Z2619 u59 59)⟩,⟨⟨(R Z761 u48 48),Z3784,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1388,Z4148,Z1388,Z1388⟩,(R u71 Z1993 71),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3087,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3930,Z972,Z972⟩,Z1513,Z2315⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u7 Z1118 7),Z4009,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1612,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3603,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1297,Z4081,Z1297,Z1297⟩,Z1852,Z2656⟩,⟨⟨(R u1 Z809 1),Z3824,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1409,(R u57 Z2072 57),Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3951,Z1001,Z1001⟩,Z1533,(R u112 Z2356 112)⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1638 u128 128),Z2537⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1344 u59 59),Z4101,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1892,(R u120 Z2691 120)⟩,⟨⟨Z860,Z3866,Z860,Z860⟩,Z1425,(R u44 Z2128 44),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2901 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z3900,Z900,Z900⟩,Z1471,(R u44 Z2225 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3265,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3975,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1563,Z2395⟩,⟨⟨Z555,Z3519,Z555,Z555⟩,⟨(R u57 Z1223 57),Z4049,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1701,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1376,(R Z4126 u107 107),Z1376,Z1376⟩,(R u70 Z1950 70),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z3916 u100 100),Z935,Z935⟩,Z1494,Z2287⟩,⟨⟨(R u65 Z405 65),Z3337,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),(R Z3992 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1583,(R u112 Z2470 112)⟩,⟨⟨(R Z601 u5 5),Z3577,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),(R Z4067 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1749,Z2639⟩,⟨⟨(R u112 Z775 112),Z3791,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1392,Z4153,Z1392,Z1392⟩,(R u71 Z2000 71),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3102 u108 108) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3936,Z977,Z977⟩,Z1518,(R Z2326 u125 125)⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4013,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1616,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3615,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1309,Z4087,Z1309,Z1309⟩,Z1869,Z2663⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1413,(R u57 Z2080 57),Z2817⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3211,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,(R Z3955 u100 100),Z1013,Z1013⟩,Z1538,Z2360⟩,⟨⟨Z501,Z3473,Z501,Z501⟩,⟨Z1168,Z4031,Z1168,Z1168⟩,(R u1 Z1649 1),Z2548⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1348 u59 59),(R Z4106 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1904 u69 69),Z2703⟩,⟨⟨Z872,Z3875,Z872,Z872⟩,Z1430,Z2148,(R u120 Z2841 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2847,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3881,Z880,Z880⟩,(R Z1452 u61 61),(R Z2165 u108 108)⟩,⟨⟨(R u71 Z309 71),(R (R Z3233 u59 59) u61 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,(R Z3960 u107 107),Z1031,Z1031⟩,Z1544,(R u112 Z2366 112)⟩,⟨⟨(R Z524 u107 107),Z3495,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u120 Z1193 120),(R Z4036 u100 100),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u65 Z1673 65),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3719,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1365,(R Z4112 u100 100),Z1365,Z1365⟩,(R u6 Z1923 6),Z2716⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u120 Z2909 120) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3905,Z913,Z913⟩,(R Z1480 u125 125),(R u44 Z2233 44)⟩,⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3980,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1569,(R Z2404 u48 48)⟩,⟨⟨(R Z575 u108 108),Z3548,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1232 57),Z4054,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1716,Z2598⟩,⟨⟨(R u71 Z729 71),Z3771,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1381,Z4133,Z1381,Z1381⟩,(R u7 Z1973 7),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3029 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3921,Z947,Z947⟩,Z1502,(R Z2301 u61 61)⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u70 Z1100 70),Z3997,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1589,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z612,Z3591,Z612,Z612⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,Z1784,Z2645⟩,⟨⟨Z786,Z3805,Z786,Z786⟩,⟨Z1402,Z4160,Z1402,Z1402⟩,Z2011,Z2787⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3178,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3944,Z986,Z986⟩,Z1525,Z2335⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1625,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z650 6),Z3627,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1320 u122 122),(R Z4092 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1880,Z2677⟩,⟨⟨Z840,Z3854,Z840,Z840⟩,Z1418,(R u121 Z2100 121),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2886 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z3885,Z889,Z889⟩,Z1457,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3256,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3966,Z1037,Z1037⟩,Z1549,(R u112 Z2371 112)⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,⟨Z1200,Z4041,Z1200,Z1200⟩,(R u65 Z1681 65),Z2573⟩,⟨⟨(R u7 Z700 7),Z3732,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1369,Z4117,Z1369,Z1369⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z3909,Z924,Z924⟩,Z1486,(R u44 Z2243 44)⟩,⟨⟨(R u1 Z379 1),Z3321,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3984,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1573,(R u112 Z2416 112)⟩,⟨⟨(R Z579 u108 108),Z3566,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1249 121),Z4060,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1736,(R Z2615 u59 59)⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,⟨Z1385,Z4138,Z1385,Z1385⟩,(R u7 Z1978 7),Z2762⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3050 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z951,Z3927,Z951,Z951⟩,Z1510,Z2306⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,Z1609,(R u57 Z2490 57)⟩,⟨⟨Z619,Z3598,Z619,Z619⟩,⟨(R Z1294 u58 58),(R Z4078 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1803,Z2650⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1406,Z4167,Z1406,Z1406⟩,Z2064,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3183 u58 58) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3948,Z998,Z998⟩,Z1530,Z2348⟩,⟨⟨Z477,Z3441,Z477,Z477⟩,⟨(R u71 Z1150 71),(R Z4022 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1635 u128 128),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z664 70),Z3653,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1330,Z4097,Z1330,Z1330⟩,Z1886,(R u120 Z2684 120)⟩,⟨⟨Z854,Z3861,Z854,Z854⟩,Z1422,Z2122,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2895 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3896,Z896,Z896⟩,Z1465,Z2183⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3260 u125 125) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3970,Z1045,Z1045⟩,Z1555,Z2382⟩,⟨⟨(R u44 Z540 44),Z3512,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1210,Z4046,Z1210,Z1210⟩,Z1687,Z2583⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1373,Z4122,Z1373,Z1373⟩,(R u70 Z1946 70),Z2742⟩⟩,⟨⟨⟨Z88,(R u121 Z2937 121),Z88,Z88⟩,⟨Z929,Z3913,Z929,Z929⟩,Z1491,Z2278⟩,⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3989,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1579,(R Z2434 u107 107)⟩,⟨⟨Z590,Z3572,Z590,Z590⟩,⟨(R u121 Z1257 121),Z4064,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1744,(R Z2620 u59 59)⟩,⟨⟨(R u112 Z769 112),Z3786,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1389,Z4150,Z1389,Z1389⟩,(R u71 Z1994 71),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3099 u108 108) u122 122) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3933,Z973,Z973⟩,Z1514,Z2317⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨(R u7 Z1120 7),Z4010,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1613,(R u57 Z2499 57)⟩,⟨⟨(R Z628 u69 69),Z3610,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1303,Z4083,Z1303,Z1303⟩,Z1860,Z2657⟩,⟨⟨(R u1 Z811 1),Z3825,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1410,(R u57 Z2074 57),Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3208 u125 125) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3952,Z1002,Z1002⟩,Z1534,(R u112 Z2357 112)⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1639 u128 128),Z2541⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1345 u59 59),(R Z4102 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1895,(R Z2697 u100 100)⟩,⟨⟨Z863,Z3868,Z863,Z863⟩,Z1426,(R u44 Z2130 44),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2904 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3901,Z902,Z902⟩,(R Z1476 u125 125),(R u44 Z2226 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3268,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3976,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1564,Z2396⟩,⟨⟨Z558,Z3521,Z558,Z558⟩,⟨(R u57 Z1225 57),Z4050,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1705,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3754,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1377,(R Z4127 u107 107),Z1377,Z1377⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3917,Z937,Z937⟩,Z1496,Z2289⟩,⟨⟨(R u65 Z409 65),Z3339,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1093 70),Z3993,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1584,(R u112 Z2476 112)⟩,⟨⟨(R Z602 u5 5),Z3579,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1263,Z4068,Z1263,Z1263⟩,Z1752,Z2641⟩,⟨⟨Z777,Z3792,Z777,Z777⟩,⟨Z1393,Z4155,Z1393,Z1393⟩,(R u71 Z2002 71),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3104 u108 108) u122 122) u128 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3937,Z978,Z978⟩,Z1519,(R Z2327 u125 125)⟩,⟨⟨Z459,Z3408,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4014,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1618,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z641 6),Z3616,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1312,Z4088,Z1312,Z1312⟩,(R Z1874 u5 5),Z2667⟩,⟨⟨(R u65 Z828 65),Z3837,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1414,(R u57 Z2081 57),Z2818⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3219,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,(R Z3956 u100 100),Z1019,Z1019⟩,Z1539,Z2361⟩,⟨⟨Z503,Z3477,Z503,Z503⟩,⟨Z1174,Z4032,Z1174,Z1174⟩,(R u1 Z1653 1),Z2554⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1355,(R Z4107 u100 100),Z1355,Z1355⟩,Z1905,Z2704⟩,⟨⟨Z873,Z3876,Z873,Z873⟩,Z1431,Z2150,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2849,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3882,Z882,Z882⟩,(R Z1453 u61 61),(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u71 Z310 71),(R (R Z3234 u59 59) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,Z1545,(R u112 Z2367 112)⟩,⟨⟨(R Z525 u107 107),Z3498,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1194,Z4037,Z1194,Z1194⟩,(R u65 Z1675 65),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3721,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1366,(R Z4113 u107 107),Z1366,Z1366⟩,(R u6 Z1924 6),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u120 Z2910 120) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3906,Z916,Z916⟩,Z1481,(R u44 Z2237 44)⟩,⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1570,(R u112 Z2410 112)⟩,⟨⟨(R Z576 u108 108),Z3550,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1234 57),Z4056,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1724,Z2601⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1382,Z4134,Z1382,Z1382⟩,(R u7 Z1974 7),Z2759⟩⟩,⟨⟨⟨Z141,(R u121 Z3036 121),Z141,Z141⟩,⟨Z948,Z3922,Z948,Z948⟩,Z1505,(R Z2302 u61 61)⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u70 Z1102 70),Z3998,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1594,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z613,Z3593,Z613,Z613⟩,⟨(R Z1291 u58 58),Z4075,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1794 u100 100) u107 107),Z2646⟩,⟨⟨Z792,Z3806,Z792,Z792⟩,⟨Z1403,Z4161,Z1403,Z1403⟩,(R u120 Z2040 120),Z2788⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3179 u58 58) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z3945,Z987,Z987⟩,Z1526,Z2337⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨(R u71 Z1144 71),Z4019,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1627,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1321 u122 122),Z4093,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1881,(R u120 Z2678 120)⟩,⟨⟨Z845,Z3858,Z845,Z845⟩,Z1419,(R u121 Z2107 121),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2888 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3886,Z892,Z892⟩,Z1459,(R u44 Z2177 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3257,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,Z1550,Z2372⟩,⟨⟨Z529,Z3508,Z529,Z529⟩,⟨(R u120 Z1202 120),Z4042,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u65 Z1682 65),Z2577⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1370,Z4118,Z1370,Z1370⟩,(R u70 Z1940 70),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3910,Z925,Z925⟩,Z1487,(R (R u44 Z2245 44) u48 48)⟩,⟨⟨(R u1 Z383 1),Z3323,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3985,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1575,(R u112 Z2418 112)⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4061,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1741 u100 100),(R Z2616 u59 59)⟩,⟨⟨Z745,Z3782,Z745,Z745⟩,⟨Z1386,Z4139,Z1386,Z1386⟩,(R u71 Z1988 71),Z2770⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3052,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z952,Z3928,Z952,Z952⟩,Z1511,Z2309⟩,⟨⟨Z442,Z3380,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1610,(R u57 Z2493 57)⟩,⟨⟨Z622,Z3599,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4079,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u44 Z1814 44),Z2651⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1407,(R u57 Z2067 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3949,Z999,Z999⟩,Z1531,(R Z2351 u48 48)⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1636 u128 128),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1333,Z4099,Z1333,Z1333⟩,Z1889,(R u120 Z2686 120)⟩,⟨⟨Z856,Z3862,Z856,Z856⟩,Z1423,Z2124,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2897 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3897,Z897,Z897⟩,Z1466,Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3973,Z1048,Z1048⟩,Z1561,Z2393⟩,⟨⟨(R u44 Z543 44),Z3515,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1216,Z4047,Z1216,Z1216⟩,Z1693,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3742,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1374,(R Z4123 u107 107),Z1374,Z1374⟩,(R u70 Z1947 70),Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3914,Z931,Z931⟩,Z1492,Z2280⟩,⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3990,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1581,(R u112 Z2463 112)⟩,⟨⟨Z596,Z3574,Z596,Z596⟩,⟨(R u121 Z1258 121),(R Z4065 u100 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1745 u100 100),Z2625⟩,⟨⟨Z771,Z3787,Z771,Z771⟩,⟨Z1390,Z4151,Z1390,Z1390⟩,(R u71 Z1997 71),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3100 u122 122) u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z975,Z3934,Z975,Z975⟩,Z1516,(R Z2323 u125 125)⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4011,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1614,(R u57 Z2502 57)⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,⟨Z1306,Z4084,Z1306,Z1306⟩,Z1863,Z2661⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,Z1411,(R u57 Z2076 57),Z2804⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3209 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z3953,Z1003,Z1003⟩,Z1535,(R u112 Z2358 112)⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,⟨Z1158,Z4029,Z1158,Z1158⟩,Z1640,Z2542⟩,⟨⟨(R u70 Z674 70),Z3668,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1346 u59 59),(R (R Z4103 u100 100) u107 107),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1900 u69 69),Z2700⟩,⟨⟨Z866,Z3873,Z866,Z866⟩,Z1427,Z2135,(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u120 Z2906 120) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3902,Z903,Z903⟩,(R Z1477 u125 125),(R u44 Z2227 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3271,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z3977,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1565,Z2398⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R u57 Z1226 57),(R Z4051 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1707,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1378,(R Z4129 u107 107),Z1378,Z1378⟩,Z1952,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3918,Z939,Z939⟩,Z1497,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3341,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1585,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨Z607,Z3581,Z607,Z607⟩,⟨Z1269,Z4070,Z1269,Z1269⟩,Z1754,Z2642⟩,⟨⟨(R u112 Z778 112),Z3793,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1394,Z4156,Z1394,Z1394⟩,(R u71 Z2003 71),Z2784⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3158,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3938,Z979,Z979⟩,Z1520,(R Z2328 u125 125)⟩,⟨⟨Z460,Z3410,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4015,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1619,Z2511⟩,⟨⟨(R u6 Z642 6),Z3619,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1317 u122 122),Z4089,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1875 u5 5),(R Z2672 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3839,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1415,(R u57 Z2083 57),Z2819⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3220,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z3957,Z1022,Z1022⟩,Z1540,Z2362⟩,⟨⟨Z506,Z3483,Z506,Z506⟩,⟨(R Z1186 u56 56),Z4033,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u1 Z1659 1),(R Z2562 u58 58)⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,⟨Z1356,(R Z4108 u100 100),Z1356,Z1356⟩,(R u6 Z1912 6),Z2706⟩,⟨⟨Z875,Z3877,Z875,Z875⟩,Z1442,Z2152,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2850,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3883,Z884,Z884⟩,(R Z1454 u61 61),(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u71 Z311 71),(R (R Z3237 u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,Z1546,(R u112 Z2368 112)⟩,⟨⟨(R Z526 u107 107),Z3500,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u120 Z1196 120),(R Z4038 u107 107),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u65 Z1676 65),Z2568⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1367,Z4114,Z1367,Z1367⟩,(R u6 Z1925 6),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u120 Z2911 120) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3907,Z919,Z919⟩,Z1482,(R u44 Z2238 44)⟩,⟨⟨(R u1 Z376 1),Z3319,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z3982,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1571,(R u112 Z2411 112)⟩,⟨⟨(R Z577 u108 108),Z3563,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1235 57),Z4057,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1725,Z2607⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1383,Z4135,Z1383,Z1383⟩,(R u7 Z1976 7),Z2760⟩⟩,⟨⟨⟨Z161,(R u121 Z3038 121),Z161,Z161⟩,⟨Z949,Z3925,Z949,Z949⟩,Z1508,Z2303⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1601,(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z616,Z3595,Z616,Z616⟩,⟨(R Z1292 u58 58),Z4076,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1796 u100 100) u107 107),Z2647⟩,⟨⟨(R u1 Z795 1),Z3810,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1404,Z4165,Z1404,Z1404⟩,(R u120 (R u112 Z2045 112) 120),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3180 u58 58) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z3946,Z988,Z988⟩,Z1528,Z2339⟩,⟨⟨Z472,Z3425,Z472,Z472⟩,⟨(R u71 Z1146 71),(R Z4020 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1630,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1322,Z4095,Z1322,Z1322⟩,Z1883,(R u120 Z2680 120)⟩,⟨⟨Z847,Z3859,Z847,Z847⟩,Z1420,(R u121 Z2109 121),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2891 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3887,Z894,Z894⟩,Z1460,(R u44 Z2179 44)⟩,⟨⟨Z315,(R (R Z3258 u125 125) u128 128),Z315,Z315⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,Z1552,Z2374⟩,⟨⟨(R u44 Z531 44),Z3509,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u120 Z1204 120),Z4043,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u65 Z1684 65),Z2579⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1371,Z4120,Z1371,Z1371⟩,(R u70 Z1941 70),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3911,Z926,Z926⟩,Z1488,Z2276⟩,⟨⟨(R u1 Z386 1),Z3325,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3986,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1576,Z2422⟩,⟨⟨Z583,Z3569,Z583,Z583⟩,⟨(R u121 Z1252 121),Z4062,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1742 u100 100),(R Z2618 u59 59)⟩,⟨⟨Z751,Z3783,Z751,Z751⟩,⟨Z1387,Z4147,Z1387,Z1387⟩,(R u71 Z1991 71),Z2771⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3074 u58 58) u59 59),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z3929,Z964,Z964⟩,Z1512,Z2311⟩,⟨⟨Z443,Z3382,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4005,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1611,(R u57 Z2496 57)⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,⟨Z1296,(R Z4080 u107 107),Z1296,Z1296⟩,Z1822,Z2655⟩,⟨⟨(R u1 Z806 1),Z3823,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1408,(R u57 Z2070 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3950,Z1000,Z1000⟩,Z1532,(R Z2355 u48 48)⟩,⟨⟨Z480,Z3445,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1637 u128 128),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z4100,Z1336,Z1336⟩,Z1890,Z2688⟩,⟨⟨Z858,Z3864,Z858,Z858⟩,Z1424,Z2126,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2898 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3898,Z898,Z898⟩,Z1468,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3263 u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3974,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1562,Z2394⟩,⟨⟨Z548,Z3517,Z548,Z548⟩,⟨(R u57 Z1220 57),Z4048,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1696,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1375,(R Z4125 u107 107),Z1375,Z1375⟩,(R u70 Z1949 70),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,(R Z3915 u100 100),Z933,Z933⟩,Z1493,Z2283⟩,⟨⟨(R u65 Z403 65),Z3335,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),(R Z3991 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1582,(R u112 Z2465 112)⟩,⟨⟨Z599,Z3575,Z599,Z599⟩,⟨(R u121 Z1260 121),Z4066,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1746,Z2629⟩,⟨⟨(R u112 Z772 112),Z3789,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1391,Z4152,Z1391,Z1391⟩,(R u71 Z1999 71),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3101 u108 108) u122 122) u128 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z976,Z3935,Z976,Z976⟩,Z1517,(R Z2325 u125 125)⟩,⟨⟨Z454,Z3388,Z454,Z454⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1615,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3614,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4085,Z1307,Z1307⟩,Z1866,Z2662⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1412,(R u57 Z2078 57),Z2806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3210 u122 122) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3954,Z1004,Z1004⟩,Z1537,(R u112 Z2359 112)⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨Z1163,Z4030,Z1163,Z1163⟩,(R u1 Z1647 1),Z2545⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1347 u59 59),(R Z4104 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1901 u69 69),Z2701⟩,⟨⟨Z868,Z3874,Z868,Z868⟩,Z1428,(R Z2142 u58 58),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u120 Z2907 120) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3903,Z905,Z905⟩,(R Z1478 u125 125),(R u44 Z2231 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3277,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,Z1566,Z2399⟩,⟨⟨Z564,Z3545,Z564,Z564⟩,⟨(R u57 Z1229 57),Z4052,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1710,Z2594⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1379,(R Z4130 u107 107),Z1379,Z1379⟩,Z1958,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3026 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R Z3919 u107 107),Z942,Z942⟩,Z1499,(R Z2299 u61 61)⟩,⟨⟨Z417,Z3351,Z417,Z417⟩,⟨(R u70 Z1097 70),(R Z3995 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1586,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z609,Z3582,Z609,Z609⟩,⟨Z1274,Z4071,Z1274,Z1274⟩,Z1760,Z2643⟩,⟨⟨(R u112 Z781 112),Z3801,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1395,Z4157,Z1395,Z1395⟩,(R u71 Z2004 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3172,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3941,Z981,Z981⟩,Z1522,Z2329⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4016,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1621,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z644 6),Z3620,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1318 u122 122),(R Z4090 u100 100),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1876 u5 5),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z832 65),Z3840,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1416,(R u121 Z2096 121),Z2820⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3231,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3958,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1541,Z2363⟩,⟨⟨Z512,Z3488,Z512,Z512⟩,⟨(R Z1187 u56 56),Z4034,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1661,(R Z2563 u58 58)⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,⟨Z1357,(R Z4110 u100 100),Z1357,Z1357⟩,(R u6 Z1914 6),Z2707⟩,⟨⟨Z876,Z3879,Z876,Z876⟩,(R Z1450 u61 61),Z2161,Z2845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455142 ok2455142)
