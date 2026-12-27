import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2470577 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 15033958496) (lf 56628540137507) (lf 56628540137507)) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (lf 7449468967) (lf 123709085556937) (lf 1974385)) (node (node (lf 47830433718291) (lf 12080701492) (lf 47830433718291) (lf 47830433718291)) (lf 12953493673) (lf 123709622493337) (lf 3416479)) (node (node (lf 6375596055) (lf 109961363914776) (lf 6375596055) (lf 6375596055)) (lf 42336097181763) (lf 122609909481630) (lf 3309873))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 14227816532) (lf 26940786663433) (lf 26940786663433)) (lf 6241787981) (lf 132506789388457)) (node (node (lf 927837191354318982) (lf 57349) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 6107586579) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 15033491552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638576115739) (lf 52232909905947) (lf 3211535)) (node (node (lf 123705863954589) (lf 117659019165736) (lf 123705863954589) (lf 123705863954589)) (lf 117111747322053) (lf 141302345490593) (lf 3440955))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 1342104577880981547) (lf 15435874394) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5436465227) (lf 68727060930661)) (node (node (lf 3422740499) (lf 1089594) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 120960776315028) (lf 17249018073)) (node (node (lf 50031738707987) (lf 12080783412) (lf 50031738707987) (lf 50031738707987)) (lf 106115557138589) (lf 53332555767885) (lf 3473689)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (lf 98530627489893313900199942) (lf 1876069) (lf 3227973))) (node (node (node (lf 237573) (lf 3457393) (lf 237573) (lf 237573)) (node (lf 11879686315) (lf 136355548954736) (lf 11879686315) (lf 11879686315)) (lf 14966972615) (lf 1957999)) (node (node (lf 83417800140907063963435012) (lf 15436128358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973036711958) (lf 122060287959190) (lf 141303956119745)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 17248559281) (lf 53332690034775) (lf 3227941)) (node (node (lf 99517413499043) (lf 12214829110) (lf 99517413499043) (lf 99517413499043)) (lf 44535120453641) (lf 1062977070777794724) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 16644571256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 50032947060803) (lf 132506789404901)) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 16040468655) (lf 8265082710607389065360) (lf 62129722499121)) (node (node (lf 47832446984211) (lf 1105978) (lf 47832446984211) (lf 47832446984211)) (lf 16711590041) (lf 136904298930377) (lf 3547567)) (node (node (lf 14966595743) (lf 123155503644696) (lf 14966595743) (lf 14966595743)) (lf 55530505150531) (lf 1585320401457348688) (lf 3424565))) (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (node (lf 1333088032240467976) (lf 131955623329876) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 7315628109) (lf 136905372803273)) (node (node (lf 401425) (lf 1187845) (lf 401425) (lf 401425)) (lf 3691421747) (lf 51132995624981) (lf 811091)) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (lf 11584834533905444192282) (lf 12765561280206010400794) (lf 3326223)) (node (node (lf 123708011454617) (lf 126455112319016) (lf 123708011454617) (lf 123708011454617)) (lf 7822338331541218279556) (lf 9445746397716005191888) (lf 3195197))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 125359358771296) (lf 11745452195) (lf 11745452195)) (lf 5302214727) (lf 68727060930605)) (node (node (lf 82814444134824463330082835) (lf 13422862408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136125460) (lf 1761367) (lf 208915598770268)) (node (node (lf 1286173) (lf 1187898) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 68725987057693) (lf 3195163)) (node (node (lf 1351717) (lf 12080611380) (lf 1351717) (lf 1351717)) (lf 127007083520195) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 630829) (lf 3424627) (lf 630829) (lf 630829)) (lf 12684992677) (lf 53331750412361) (lf 7584210991)) (node (node (lf 117108257235091) (lf 16644087928) (lf 117108257235091) (lf 117108257235091)) (lf 12282290327) (lf 123709622509781) (lf 141303889002688)) (node (node (lf 14832345237) (lf 15436226662) (lf 14832345237) (lf 14832345237)) (lf 5033730115) (lf 6510338127) (lf 3309863)) (node (node (lf 125906229502117) (lf 14362001466) (lf 125906229502117) (lf 125906229502117)) (lf 12101424440460528091144) (lf 56631493189671) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 13422510152) (lf 127005338427555) (lf 127005338427555)) (lf 13758980291) (lf 136905372803303)) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711491737) (lf 9150593986187843240136) (lf 3227913)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 55531042054213) (lf 1585320401323032608) (lf 3359031))) (node (node (node (lf 1220741) (lf 3195235) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 123159664394326) (lf 11342766245) (lf 11342766245)) (lf 14832738507) (lf 8855486620552901755048)) (node (node (lf 1450129) (lf 10201636888) (lf 1450129) (lf 1450129)) (lf 3959873587) (lf 1531274456545771540) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 16644104312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860085) (lf 53332555817037) (lf 3227925)) (node (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (lf 43435608825923) (lf 9445746397715736690848) (lf 3211583))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 15033401440) (lf 4094009387) (lf 4094009387)) (lf 7449862223) (lf 13429788193594314162220)) (node (node (lf 29138736029715) (lf 14362386518) (lf 29138736029715) (lf 29138736029715)) (lf 12685058213) (lf 52232641372183) (lf 7449862207)) (node (node (lf 6241361947) (lf 13422960712) (lf 6241361947) (lf 6241361947)) (lf 4228309039) (lf 105181121531399715324264476) (lf 3211553)) (node (node (lf 29140078370853) (lf 116560447045686) (lf 29140078370853) (lf 29140078370853)) (lf 127008023044291) (lf 1603340847750348836) (lf 3408201))) (node (node (node (lf 1679505) (lf 3252619) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 62127843418185) (lf 16175194343)) (node (node (lf 117108525703317) (lf 1187847) (lf 117108525703317) (lf 117108525703317)) (lf 12282405017) (lf 123709622509769) (lf 3187075)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 6644359235) (lf 6376087631) (lf 3457321)) (node (node (lf 8412526040113757855876) (lf 15435874362) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 114912455614661) (lf 1612345298024710182) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 131954818023496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (lf 11215841098488869093392) (lf 6107619411) (lf 132507057660081)) (node (node (lf 100615985488019) (lf 14362402902) (lf 100615985488019) (lf 100615985488019)) (lf 1116998272919339160) (lf 9150593986187843141784) (lf 3260685)) (node (node (lf 53328528777241) (lf 11274764328) (lf 53328528777241) (lf 53328528777241)) (lf 97926681115943859833552900) (lf 123710025212065) (lf 3506487))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 136353804124246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14832738501) (lf 1958125)) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 119311307415701) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 10201735192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 68725718605909) (lf 3277079)) (node (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (lf 56630151028807) (lf 6778806307) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267629) (lf 15301836900) (lf 7315267629) (lf 7315267629)) (lf 14966989007) (lf 15906676941)) (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 34638307680295) (lf 1540282755446259734) (lf 210014103650366)) (node (node (lf 4093878293) (lf 14362484822) (lf 4093878293) (lf 4093878293)) (lf 106115691372703) (lf 123160135106716) (lf 3391779)) (node (node (lf 88253503491431971867082756) (lf 125356540198966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8486466157489704943750) (lf 129757943210180) (lf 3162443))) (node (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 7822122132367603810436) (lf 10201653272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711688375) (lf 119311441666201) (lf 3260675)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 13624713411) (lf 105784551419033653416149022) (lf 3244331)) (node (node (lf 56627600613411) (lf 13423345736) (lf 56627600613411) (lf 56627600613411)) (lf 128107132035271) (lf 131407277777063) (lf 3490133))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 15302393956) (lf 56628540203047) (lf 56628540203047)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 385031) (lf 3219847) (lf 385031) (lf 385031)) (lf 7449600047) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 30238650343447) (lf 12214255623) (lf 30238650343447) (lf 30238650343447)) (lf 12953493657) (lf 136903762026697) (lf 3449251)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 46734143692867) (lf 1843297) (lf 3309875))) (node (node (node (lf 873787397950718084) (lf 3342687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (lf 7315529805) (lf 136904835899593)) (node (node (lf 1187857) (lf 1105925) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 102157552558725185994768402) (lf 9445818464107209818288)) (node (node (lf 7895918115861830975622) (lf 15301640199) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3244303)) (node (node (lf 123705863954585) (lf 11275026472) (lf 123705863954585) (lf 123705863954585)) (lf 125907840344261) (lf 141302345474265) (lf 3506491))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 16107044954) (lf 96218878664867) (lf 96218878664867)) (lf 5436465223) (lf 62129722662989)) (node (node (lf 5570224147) (lf 1572869) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 118761551593620) (lf 16712016089)) (node (node (lf 10404224882845128286226) (lf 12214255633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565801316524) (lf 68725987057749) (lf 3490073)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3293509))) (node (node (node (lf 630789) (lf 3482023) (lf 630789) (lf 630789)) (node (lf 11611234469) (lf 16107143280) (lf 11611234469) (lf 11611234469)) (lf 16040714439) (lf 7584211047)) (node (node (lf 83418980732527781374738436) (lf 16107044869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1396146124410372118) (lf 118761685827734) (lf 141303419248833)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 9445602264933595480224) (lf 6510338139) (lf 3309861)) (node (node (lf 125906229436579) (lf 1572922) (lf 125906229436579) (lf 125906229436579)) (lf 44535120437257) (lf 1892455) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 1572988) (lf 127004935774371) (lf 127004935774371)) (lf 50033081278531) (lf 136904835916005)) (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 11745452199) (lf 8855378520966094717072) (lf 1657386792662171728)) (node (node (lf 47832447049751) (lf 1572871) (lf 47832447049751) (lf 47832447049751)) (lf 12953395353) (lf 123709622395033) (lf 3383707)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 55531042021443) (lf 1585320401457348640) (lf 3473717))) (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (node (lf 1333091880732508168) (lf 136353669906516) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 100344827939109294114947140) (lf 136905372803241)) (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 3959857203) (lf 46734814781461) (lf 811059)) (node (node (lf 13745439023113) (lf 16107044871) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 12765570287405265141786) (lf 3391763)) (node (node (lf 7084274890716363292816) (lf 131952670539816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8412634141899923931268) (lf 8302034753247350751392) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (node (lf 95669055742114) (lf 126458870415456) (lf 95669055742114) (lf 95669055742114)) (lf 7449731147) (lf 68726792429645)) (node (node (lf 10134659219) (lf 14227767301) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 52232641470535) (lf 208915598770236)) (node (node (lf 2214830107) (lf 1572881) (lf 2214830107) (lf 2214830107)) (lf 4228341815) (lf 68725718556749) (lf 3244315)) (node (node (lf 29139809902627) (lf 12214288438) (lf 29139809902627) (lf 29139809902627)) (lf 118211393167559) (lf 1603340847750594628) (lf 3227975))) (node (node (node (lf 9887797121271134814212) (lf 3473779) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 62127843434569) (lf 7449927759)) (node (node (lf 99516339626131) (lf 1015813) (lf 99516339626131) (lf 99516339626131)) (lf 104465886920854) (lf 119311441764553) (lf 141303352131776)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 5570601027) (lf 6510338079) (lf 3375401)) (node (node (lf 6641602578041397330052) (lf 737338) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1477220814650114056) (lf 61029808136231) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 123158724870216) (lf 127005875298467) (lf 127005875298467)) (lf 113263389532354) (lf 132506789404873)) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 118207768879251) (lf 14227767303) (lf 118207768879251) (lf 118207768879251)) (lf 864791196094234776) (lf 8265118743802991411352) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 10201563160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042086981) (lf 123710025212121) (lf 3408183))) (node (node (node (lf 1351813) (lf 3228003) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 125358687682646) (lf 92919941079177) (lf 92919941079177)) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 1712273) (lf 11274616837) (lf 1712273) (lf 1712273)) (lf 3691405347) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 1015815) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570860077) (lf 68725987057755) (lf 3277077)) (node (node (lf 3422855203) (lf 12080070708) (lf 3422855203) (lf 3422855203)) (lf 47833655337027) (lf 9445746396616225063072) (lf 3277119))) (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (lf 100949364644900102929465414) (lf 16175177957)) (node (node (lf 46730922074131) (lf 737285) (lf 46730922074131) (lf 46730922074131)) (lf 12148056213) (lf 1540282755446358086) (lf 25636487262)) (node (node (lf 2214830101) (lf 14227767313) (lf 2214830101) (lf 2214830101)) (lf 4228309023) (lf 123709890928845) (lf 3244321)) (node (node (lf 55528357437477) (lf 117659958689846) (lf 55528357437477) (lf 55528357437477)) (lf 127008023109831) (lf 130307766132933) (lf 3424585))) (node (node (node (lf 1417373) (lf 3375481) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 62128917192781) (lf 16175194319)) (node (node (lf 117110136316053) (lf 1105937) (lf 117110136316053) (lf 117110136316053)) (lf 16711606453) (lf 136904298930391) (lf 3195139)) (node (node (lf 2214846487) (lf 1015825) (lf 2214846487) (lf 2214846487)) (lf 6644392003) (lf 6376087583) (lf 3506473)) (node (node (lf 1368103) (lf 16107044922) (lf 1368103) (lf 1368103)) (lf 119310502125765) (lf 1612349146650951718) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (lf 6241755211) (lf 128108608430249)) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (lf 11216124826914795126800) (lf 5839151171) (lf 141303419314385)) (node (node (lf 118208171532435) (lf 737287) (lf 118208171532435) (lf 118208171532435)) (lf 34638710399019) (lf 9150593986187708924056) (lf 3293453)) (node (node (lf 10625473221738958618640) (lf 12886278184) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 117111478853827) (lf 123710025179345) (lf 3522871))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 14362312790) (lf 1400875) (lf 1400875)) (lf 15906480325) (lf 16040960203)) (node (node (lf 3422724115) (lf 12214255621) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 121510330671253) (lf 3080313)) (node (node (lf 1269787) (lf 11274616849) (lf 1269787) (lf 1269787)) (lf 11658617006051033448476) (lf 51133398294557) (lf 3375385)) (node (node (lf 6644097059) (lf 117659824472116) (lf 6644097059) (lf 6644097059)) (lf 56630687899719) (lf 6913024067) (lf 3457347))) (node (node (node (lf 237585) (lf 3375473) (lf 237585) (lf 237585)) (node (lf 4094009381) (lf 131956831289446) (lf 4094009381) (lf 4094009381)) (lf 16040730831) (lf 15906676909)) (node (node (lf 46731190542357) (lf 15301640197) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680279) (lf 12617996332616565440534) (lf 210014103650366)) (node (node (lf 6241361941) (lf 737297) (lf 6241361941) (lf 6241361941)) (lf 12953559217) (lf 123160135041180) (lf 3457315)) (node (node (lf 88255274378863047984037892) (lf 126456051843126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1646665) (lf 129757943210148) (lf 3195211))) (node (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (lf 4228243499) (lf 101553901350691461298487312) (lf 16040911055)) (node (node (lf 7822230220957683957892) (lf 11274616839) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282306713) (lf 136903762043033) (lf 3293443)) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 123710025162959) (lf 3309867)) (node (node (lf 30239724216359) (lf 14228652116) (lf 30239724216359) (lf 30239724216359)) (lf 119311039013061) (lf 128108608413863) (lf 3539285))))) (node (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 15436611686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 647175) (lf 3375485) (lf 647175) (lf 647175)) (lf 11879702699) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 47830836387863) (lf 12214919222) (lf 47830836387863) (lf 47830836387863)) (lf 16711688373) (lf 119311307448473) (lf 3482023)) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (lf 55530236715075) (lf 53332690051153) (lf 3375413))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 125358553464916) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 139273) (lf 1089543) (lf 139273) (lf 139273)) (lf 7084346957107568115856) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 7896026205551489900678) (lf 15301927012) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3260687)) (node (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (lf 125908377215173) (lf 141302345474257) (lf 3522875))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 16643981402) (lf 11745468587) (lf 11745468587)) (lf 6376005711) (lf 62129722662957)) (node (node (lf 3422773267) (lf 1572997) (lf 3422773267) (lf 3422773267)) (lf 33538661720085) (lf 120960574849172) (lf 140754200363224)) (node (node (lf 10404368998033204142098) (lf 12215001142) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565801316508) (lf 53332555767837) (lf 3522841)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768159698950) (lf 59930162520101) (lf 3342661))) (node (node (node (lf 368669) (lf 3359091) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 16644014200) (lf 11879686309) (lf 11879686309)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 83418980840616371454885892) (lf 16107217008) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149973036613654) (lf 999917878962077846) (lf 141303889133792)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 1597507) (lf 6510338135) (lf 3211559)) (node (node (lf 125905692598437) (lf 13422362682) (lf 125905692598437) (lf 125905692598437)) (lf 1477224663142154308) (lf 61029808365639) (lf 3457359)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 116561655005256) (lf 127005338443943) (lf 127005338443943)) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 8855446076609906966672) (lf 1657386792662171696)) (node (node (lf 84022336846697872777953286) (lf 1572999) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16711688361) (lf 136904298930329) (lf 3178761)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3506485))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 1333091880732491784) (lf 14228095060) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14027432139) (lf 132506789159081)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 3557187619) (lf 51132995510293) (lf 679987)) (node (node (lf 18143619768329) (lf 16107233392) (lf 18143619768329) (lf 18143619768329)) (lf 33539064504365) (lf 1810525) (lf 3178773)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 9445746397716005191840) (lf 3309885))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (lf 6375989319) (lf 68726792429613)) (node (node (lf 84672462880915) (lf 14228168788) (lf 84672462880915) (lf 84672462880915)) (lf 11363464594523139899412) (lf 52232641470487) (lf 208915598639164)) (node (node (lf 1946378261) (lf 1573009) (lf 1946378261) (lf 1946378261)) (lf 4228341807) (lf 68725718556701) (lf 3277083)) (node (node (lf 55528088969251) (lf 12886392886) (lf 55528088969251) (lf 55528088969251)) (lf 127007486189767) (lf 1603340847750594596) (lf 3342663))) (node (node (node (lf 1286289) (lf 3506547) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 62128917192783) (lf 7449927727)) (node (node (lf 117108525670547) (lf 1089660) (lf 117108525670547) (lf 117108525670547)) (lf 12953510069) (lf 136903762043093) (lf 1157561459784024256)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6644342851) (lf 52232909938767) (lf 3408169)) (node (node (lf 8412526037914533249156) (lf 15033172026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1477224663142154248) (lf 1612349146651181126) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 125357748158536) (lf 127005875364007) (lf 127005875364007)) (lf 1679437) (lf 132506789404841)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 62125695688745) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 118208171548823) (lf 14228185172) (lf 118208171548823) (lf 118208171548823)) (lf 1116998272919437464) (lf 9150593986187843240088) (lf 3195149)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 97926090784102505085681668) (lf 123710025212113) (lf 3424567))) (node (node (node (lf 1613957) (lf 3309923) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 126458199326806) (lf 11879653541) (lf 11879653541)) (lf 14832771277) (lf 9150666052579047833768)) (node (node (lf 1204243) (lf 11275378728) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 12544200348022960848916) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 1106044) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860061) (lf 53332555816989) (lf 3211543)) (node (node (lf 6644080675) (lf 12886376500) (lf 6644080675) (lf 6644080675)) (lf 56629748359235) (lf 6913040483) (lf 3309887))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703013) (lf 131956697071716) (lf 3288703013) (lf 3288703013)) (lf 14027448523) (lf 16175177933)) (node (node (lf 46731190509587) (lf 1089626) (lf 46731190509587) (lf 46731190509587)) (lf 103366241058964) (lf 1540282755446358038) (lf 25636487230)) (node (node (lf 4093911069) (lf 14228267092) (lf 4093911069) (lf 4093911069)) (lf 11732412989545260630046) (lf 123709890928797) (lf 3277089)) (node (node (lf 55528894308389) (lf 12214550582) (lf 55528894308389) (lf 55528894308389)) (lf 7896134315035445444742) (lf 128108474179749) (lf 3457353))) (node (node (node (lf 1679517) (lf 3408249) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 62128917192777) (lf 16175194287)) (node (node (lf 117110136348821) (lf 1187975) (lf 117110136348821) (lf 117110136348821)) (lf 12953510057) (lf 123709622509721) (lf 3219847)) (node (node (lf 4228128799) (lf 1187964) (lf 4228128799) (lf 4228128799)) (lf 97322144410151951708749891) (lf 6376054863) (lf 3162411)) (node (node (lf 25841275035683) (lf 16643981370) (lf 25841275035683) (lf 25841275035683)) (lf 128106595147973) (lf 13208364209366475784230) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 13422788680) (lf 26940786663461) (lf 26940786663461)) (lf 7315497035) (lf 136905372803301)) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (lf 11216124826914660876304) (lf 5839151123) (lf 9445818464107210014928)) (node (node (lf 118209782145171) (lf 1106010) (lf 118209782145171) (lf 118209782145171)) (lf 34638710399003) (lf 52233044189211) (lf 3326221)) (node (node (lf 10625756950164884652048) (lf 109962437656616) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 125907571876035) (lf 141302345490641) (lf 3359035))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 15033172058) (lf 32438613270563) (lf 32438613270563)) (lf 15906611405) (lf 130857723052202)) (node (node (lf 5570207763) (lf 12214902838) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 120960776315076) (lf 141303956185305)) (node (node (lf 50031738724379) (lf 11275477032) (lf 50031738724379) (lf 50031738724379)) (lf 11658900734477227884572) (lf 68725718605901) (lf 3408153)) (node (node (lf 6644129827) (lf 12080332852) (lf 6644129827) (lf 6644129827)) (lf 56630687883331) (lf 6913024035) (lf 3178821))) (node (node (node (lf 368657) (lf 3408241) (lf 368657) (lf 368657)) (node (lf 7315234853) (lf 136354877866086) (lf 7315234853) (lf 7315234853)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 46732801155093) (lf 15301910628) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 122609976533143) (lf 141303956250849)) (node (node (lf 6241624093) (lf 1187930) (lf 6241624093) (lf 6241624093)) (lf 12953559201) (lf 121510263619740) (lf 3178789)) (node (node (lf 88255274414894044026257412) (lf 131953610063926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 44535120453701) (lf 127558718357668) (lf 3244363))) (node (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (lf 7449468971) (lf 132505178595529) (lf 16040911023)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 16711606441) (lf 123709622493385) (lf 3326211)) (node (node (lf 6375596059) (lf 10201022488) (lf 6375596059) (lf 6375596059)) (lf 111063963566275) (lf 123710025162911) (lf 3178801)) (node (node (lf 56628003282983) (lf 14362869846) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443769540) (lf 131407143297191) (lf 3359063))))) (node (node (node (node (node (lf 548871) (lf 3539287) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 16107700336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560262142083443753096) (lf 130857387475110)) (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 11879702695) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 47832447000599) (lf 475143) (lf 47832447000599) (lf 47832447000599)) (lf 16711590057) (lf 136903762026649) (lf 3514795)) (node (node (lf 12819112095) (lf 10201284632) (lf 12819112095) (lf 12819112095)) (lf 46734412128323) (lf 53332690051105) (lf 3391797))) (node (node (node (lf 73733) (lf 3408225) (lf 73733) (lf 73733)) (node (lf 10920688686960707141640) (lf 126458065109076) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7315497029) (lf 128108474212521)) (node (node (lf 270353) (lf 139269) (lf 270353) (lf 270353)) (lf 8855234388183685070992) (lf 51132995625029) (lf 9445818463007429755056)) (node (node (lf 1253401) (lf 15435874311) (lf 1253401) (lf 1253401)) (lf 11584825526706189451290) (lf 12765570287955624935450) (lf 3293455)) (node (node (lf 123708011454621) (lf 125355600674856) (lf 123708011454621) (lf 123708011454621)) (lf 125908377247941) (lf 123709890896033) (lf 3178813))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 1015898) (lf 11611234467) (lf 11611234467)) (lf 7449747535) (lf 68727060930637)) (node (node (lf 5570256915) (lf 13422362629) (lf 5570256915) (lf 5570256915)) (lf 1387141674136125476) (lf 990910679573102740) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 475153) (lf 87421711769747) (lf 87421711769747)) (lf 103915929829532) (lf 68725987057741) (lf 3162395)) (node (node (lf 93469629776035) (lf 136351522422836) (lf 93469629776035) (lf 93469629776035)) (lf 118210990497987) (lf 55531981545509) (lf 3162439))) (node (node (node (lf 630813) (lf 3391859) (lf 630813) (lf 630813)) (lf 15906250925) (lf 1712209) (lf 7584211023)) (node (node (lf 83418980840616371656237060) (lf 16643981317) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 11437260579116744491030) (lf 122060220711062) (lf 141303889133760)) (node (node (lf 12684861589) (lf 15435874321) (lf 12684861589) (lf 12684861589)) (lf 4765294659) (lf 53332690001951) (lf 3227943)) (node (node (lf 125906229469349) (lf 14227767354) (lf 125906229469349) (lf 125906229469349)) (lf 12101424440460528091144) (lf 61029808365607) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490139) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 117661166649416) (lf 127005875314855) (lf 127005875314855)) (lf 1486237360290627659) (lf 128108608659625)) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 8855446076609772716176) (lf 13577312605488510795824)) (node (node (lf 84023517438318590189256710) (lf 13422362631) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16711688345) (lf 136903761928345) (lf 3211529)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 55530505183301) (lf 1585320401457250336) (lf 3522869))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 14362034262) (lf 97318121824421) (lf 97318121824421)) (lf 13758980293) (lf 136904835670185)) (node (node (lf 1319057) (lf 10200743941) (lf 1319057) (lf 1319057)) (lf 3557187603) (lf 1531274456545771588) (lf 203416228479026)) (node (node (lf 1261025489527685140) (lf 16643981319) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33539064504349) (lf 53332555817045) (lf 3195157)) (node (node (lf 2617548835) (lf 11275305000) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 9445746397716005126304) (lf 3162431))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 136354475212896) (lf 3020251173) (lf 3020251173)) (lf 7449731143) (lf 13429734148748914294828)) (node (node (lf 1220629) (lf 14362001413) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 47834326425623) (lf 1711436585126035516)) (node (node (lf 4093878299) (lf 13422362641) (lf 4093878299) (lf 4093878299)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3178785)) (node (node (lf 55528894275619) (lf 109963377180726) (lf 55528894275619) (lf 55528894275619)) (lf 127008023060679) (lf 1603336999258325028) (lf 3375433))) (node (node (node (lf 1417361) (lf 3539315) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 53331750395977) (lf 13503521126143398363182)) (node (node (lf 117110136283283) (lf 139271) (lf 117110136283283) (lf 117110136283283)) (lf 12282405033) (lf 119311441764505) (lf 3162371)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 5033746499) (lf 6376087639) (lf 3424553)) (node (node (lf 8412526040113556504708) (lf 15301640250) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1477224663142137864) (lf 1612349146651181094) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 126457259802696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5436448843) (lf 136904835915977)) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 5704933395) (lf 141303419363537)) (node (node (lf 118209782161559) (lf 14362001415) (lf 118209782161559) (lf 118209782161559)) (lf 1116992775226982552) (lf 9150562459341049888920) (lf 3244301)) (node (node (lf 53328528793625) (lf 100066832859176) (lf 53328528793625) (lf 53328528793625)) (lf 97926681079912863791333380) (lf 141302345490653) (lf 3473719))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 131955757547606) (lf 128104984289445) (lf 128104984289445)) (lf 15906513101) (lf 9150666052578913616040)) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 1531274456545656852) (lf 3080313)) (node (node (lf 10268893333) (lf 10200743953) (lf 10268893333) (lf 10268893333)) (lf 68723570810925) (lf 51133398294605) (lf 3227927)) (node (node (lf 2886000675) (lf 109963242962996) (lf 2886000675) (lf 2886000675)) (lf 47834058006599) (lf 6778806339) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042157) (lf 136354743648356) (lf 4094042157) (lf 4094042157)) (lf 14027448519) (lf 16175177901)) (node (node (lf 46732801122323) (lf 15033171973) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 1540278906820018198) (lf 25636356158)) (node (node (lf 6241394717) (lf 14362001425) (lf 6241394717) (lf 6241394717)) (lf 106115691372719) (lf 123160135106764) (lf 3359011)) (node (node (lf 55528894341157) (lf 123157516910646) (lf 55528894341157) (lf 55528894341157)) (lf 8486430125394151096454) (lf 130307497435301) (lf 3490121))) (node (node (node (lf 1679533) (lf 3424633) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 6641530511650192507012) (lf 10200743943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953510041) (lf 136903762043081) (lf 3227907)) (node (node (lf 6375612447) (lf 92369177608216) (lf 6375612447) (lf 6375612447)) (lf 13356277955) (lf 6376054815) (lf 3195179)) (node (node (lf 30239321546787) (lf 1015866) (lf 30239321546787) (lf 30239321546787)) (lf 119311039013063) (lf 131407277777095) (lf 3473749)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 117661971955796) (lf 22542605918217) (lf 22542605918217)) (lf 5436448837) (lf 132506789388489)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 6107586627) (lf 9445818464107210014896)) (node (node (lf 118209782210711) (lf 15033171975) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487963) (lf 51133398278171) (lf 3162383)) (node (node (lf 106113677910173) (lf 116559507521576) (lf 106113677910173) (lf 106113677910173)) (lf 125908377182403) (lf 123710025113761) (lf 3391803))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 1342097980676988962) (lf 15301640282) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 1812127763) (lf 475141) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 990910679573102740) (lf 17249018089)) (node (node (lf 50031738740763) (lf 12080021521) (lf 50031738740763) (lf 50031738740763)) (lf 106115557138605) (lf 68725718605853) (lf 3424537)) (node (node (lf 87650737709102135901454371) (lf 123157382692916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 56630687948871) (lf 13060754226330580041762) (lf 3195205))) (node (node (node (lf 630801) (lf 3441009) (lf 630801) (lf 630801)) (node (lf 7315365933) (lf 15436054630) (lf 7315365933) (lf 7315365933)) (lf 16040714443) (lf 132507057823917)) (node (node (lf 46732801187861) (lf 15435874309) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036711974) (lf 122060287959238) (lf 141303956250817)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 12953460897) (lf 1826911) (lf 3195173)) (node (node (lf 125905424130211) (lf 136351656640566) (lf 125905424130211) (lf 125905424130211)) (lf 40136939708425) (lf 129757741613220) (lf 3260747))) (node (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (lf 4228243495) (lf 132506252353743) (lf 1080995317645164718)) (node (node (lf 30238247673875) (lf 12080021511) (lf 30238247673875) (lf 30238247673875)) (lf 16711606425) (lf 136904298930389) (lf 3350935)) (node (node (lf 4228112407) (lf 12886147096) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 123160269275294) (lf 3211569)) (node (node (lf 56628540153895) (lf 1572954) (lf 56628540153895) (lf 56628540153895)) (lf 7969930299079227113608) (lf 130857454854342) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2470577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea21f3c3bb0bd901861f388e700c22d3e593878716972b8c45f48c7805600a41548b2080c301845c888ba9037079c31087f38ca6176a3a1c44516f50186013802907ce239c46780fd02061d0c09a8061114e1adc43988750e161c0444987f316961b5436b8451118e235c0ce874f0de2206c2bc8ac7119613a45d84b1b805a00a45a7472990461bfe04686ff0e512bbe198832495af11d42c74abb89222c6a1f3c3e7020e2bb23b9c7f31112209a1f3c8cf07ce13cc27688d71196230c3b987f90e0e1e3455d8aef11751dce01680290ee52aee56b8305055222da463c56311a51dce25b854311d50f9e1f388cf01fa00ac01488c3060a0be445b88bb05522d7416e877311962d64165477385f222ec016802b004e2aec27188c7075e0c34459877304512d7618288b705f222ec1548b5d15ae232c5acc78d0e0e1fe45b945f586ee0f5a1f3c8cf01fa00b4014802707ce13cc27684f711ae232c46388c30dbe23ac5ac88e287cf17d446780fd005a00a446186e111ae23ac1f388cb0a8612dc3fc87070f1a00ac01482f9060a22ec45b82db05950f9e36f88e311d61b8446b802d004e2abc271855f075e2dbc463847507ce1f4c38188290b1214cc4694b6f955e138c1d7855f079e2dbc46f45f5919e03f40168029004e230c37086df11ae23ac47185f509da13dc46588c716b3150c23a84b70fe61c043e8882707ce16241d7855f09cd17d60168029004e17d4463847516b2232c2a184b70fe61c043e8882707ce16241d7855f09c92d6623a802d004e2abc271855f075e0f9c5ac87ce8beb00b401580290bea232c2a184b70ff21c1c3c682f9060a22ec45b8ac585520b2a2facaaf158a157c1e788df0cc61b5c44c87030f2a211417c85f511752ece32e8078976313842af8b5e975f194c3504b6f8cc61b4c44c8703108a0be445d8b6f0be517d656283af16de17d25d6c66b0da51dbe43c876e97572e8c3664ba98ad21b625d3c02d00562bda5d2c3a50bb12e8e5348788974329a43fa4b9f8cc62e762da85ec973716d42f84b998b6a198c2f74b97841e18025cac5650dad2e4e59186d4972322dc17688c2971f0f3c2ff4b8d8da62e2e5838824971300ac0148027026a0b3c5c3cb790e792e16220840c97071c0c4144a8b9516224a5c0c6110d891d0e3a18b7f8e0e21f435b4b7d8ad2163c5bdc4470da52aee0158029158a1b141d783cf0c5e188c18288df1166236c45b85b515752de6444878696ef157c5bacb230da52dce56388d295af00ac0148ad696bb00ac0148aaf0abe0c145ae88b696e31f4441cc88910712dbe56283cf11be07fc18688b296db20bc3a14b0b8d6a198c5854b6b8c521b122fac2df0d5617d25b4c3a109792d9e38188768e8f22043a34b658dae114436a4b63811a0514390874991061d225abc10716ad2d863208ab296bb0b2c5ac878496af230c45d8b5d1176230c5ab88be96bf1adc58486d696bb0be44734b5b8cce1b4a5acc70b11261b5a5abc02b00520bb445b82ab16412d5642385f096a700b4014877096a321ec42385ee8ee3124425947058e0a1dc25a7c543096d2d362af86d296970d2c45f4b498d721b345a3c875168b22244434b438e02221c3664b4189e62cfe37086c4967b1e1c380876d04512b1e0168029158d2cee2af86d696631e443858b30967313dc3624b3794f21e1259ac5630dad2cce2af84e095a72b4c1144af395e61dc2598c76b04512cbe16f8b2d95d21e423c7c6610c011c26384878e965713cc5604b298fe62c9e3808b2590ea1ada591cb090d6d2c8635c887511121e1c1654b1f8e0e1fe258ec4b3107b20f443187f6963712cc58cc2cb162f1fe458ac82f0f192c4e3e88b1191121fca587cb070f9d2c3654e878a96171b54584c873160f22544494b058c82236a581cab710e52c062e78aff95521ae257ec87710f2217a57dc5330d992be61dc85ec95ef16d42e74af58faa2bce431887a8ecf21c43b34af18ce21802577c8bf05e62b8c45b4aed95be22ea575c3230f3b1c2c3ce4ae98e162b9e43986b895cb134c22786d295c70aac570c02b00520b2a56fc2f911852b761e78ac495a72b4c3b84adb8c3e2b661d284068ee70fac3eb877295af0c1416588b695ab182c36247d78e0e1f5a569c70510f61ae2568c5030d892b3e400887911312b361e7860495971c8c3e5c8710f952b260468ac90e4115b624c856d077e134a564c6f50eee08fa563c49309652b1627584e295871ae4553caa70f0d2b0636e86c4957f0f3c30b8604957b0aac19882c695770aa40ff82cb0be22ae63c28ab7912a210255ac3910b9d2ace2da85cc9563191c324806a955f13b42704aad8bba176c21d865f00f12aae2ee85db08760ea2554c839154f222443a4aa5821604245384aa3931203744df484790c6211a550c1c90bbd2a7e06782ca953b1c1441e4a9b820e0b8254cc391095d2a5e0ff82de952b041c06e84d509622a4e54587fc95231c043c382c8951f1bcc0074a8d81ae12c2545c70b0fe12a2638587fd09a529f600781d714f92a1e27c84e2950b1c84541c06b15031bd438a46ef8dde003a53fc00f14fb01ac37788810e2529ee4398a79912a1e4253bc71f11021f9a53ac34b0da929ce1e784de94e308041018a6f801e023437988830e4129b6390808c94d71b24534c7031115299e432889510e5) (ReplayFast.packedGroup 6 0x2b447a8093080a101c1cd83d895d32ba442047d596121b4a2d1c5a30e0602cc057806d00e2156c2d88c950faa25942d1806d00e2156c38180b3015e16c4648896d12ea14b45354c9d827224e264dc0b3016218fc639c6710d41082e105860098ab198c2f64877992225b23eac5a300da01c42ad855d12ea21dc381852d193625c4639852d0e061f544b880b3015e16c44ba84df09c22534048806f01261b8c33f8c5500420dec35988751112221c12586c90c7e18f262ac8f501260f5c1d284c305da31523eac971016602bc2d8897509be13841d783cf12a231c44a08c9112e21b9c3ea830112791f5617683030d6a315449c887b0986012c431837f0faa0faa64dc0b3015e324c2d84c998cc21b5264bc60b0c0121de38180b30b4602bc03680710ab616c443b8c9592e2324e370894c99231b8c4a6487792b225744ba84990ade14b4359887510ee222443c88871016226436685250dae0c744a44c8f8c462b6605980ad15b1322644d869310c3218c4304b158d662f0c2574ab18c3e2e923fec61d0d4d168e03680711912168c4ac84e90ab91fe63fc8b150591168e644806d00e2168c4b884ff0ab91c8e33183bb0e432ec43694715987a0b822d1c95d0ade168a16ec2dd0be51c06391808c8b4732244ae84990b4623c405188a90a5a1adc43a887710e6222443c8895110e202c44c87fd0a4a1b4c36b84d309aa0a0c227817f011a1c84441871512ea1c0436486cd12da053c5584c8d88321032645c6090bb1322603680710ab5321e310893c990b0dbc2064c81811a1c9442a8755033531b633086a298cf2e2c2c5482d905e20b262ac08f11ea03cc0778120987f0ffc4a84c3383aa24f2618c499185930a631f85da964f0cc43664ae7964e221a449c6130c3e25a42da89648e071c0c422c093011e1602381cc6d186625144ba8c3f0abe14b4381884512e11c2e33186d28e0302cc05886b510e621d438587011126221c36986c90cc218fc3514a6b8d6a1904535484595ce1c2c44987958dae0d2c4a44703928a13b4362879509c60ebc38189650c3a182c312896d12d224f433181ff0da6311c2f947038e0632046144703912622643858703110a2114364864112da18ac308893d12d216d4603479589da1b144a280fd0f2a259462a8c3118cd31563148c5b12da25a432086630d923154641cab711091e5630e860b0c4a25b44b4893d0cc607fc36988990e061e5442282e30d5617ba640c2a9016202bc36b8349129a0d8c186832b127a1b340ea88910e120b1a636c093011e31b263fc68b18fb224c63dc89510b531e65dc86cc98ef1b245dc86d298eb29ac35a4c3392ea30cc4b8852d129a0bb4639c94118e31ad443a8701110e1b34198894898df198c5ba4c6d8b2e15fa635cb45104d31a6185894c98cf023c47a8071115a048400f80cb0756130a09dc13b0a491e1e41388290e021c0c3c387d305960fbc631c0cf18c5319609880fd09c52f6e08b8bda98c70dfc2614c6183aa2aca62fcc5f0d45087610e868c98bf18fc2e54acb9596023262ecc5117061aca62dc0b3015a31661e7861709ee101262bc0dd05953156311862f12ca24f42da8c5383fe17ba628c4750b11313e186894c989b0b7c625c899189321e43ca4c479132311643c8844988707541638b0d1569310659484b0987f01c4036855c987b2014417879898771ffc4448866952712441dd839109a62a4c2574b83970621da61cc3490dad1c1e165878d0e0e1fe460f4b7b96f6307a61bc1d5059d30d60ea8af6985330a44a04c3385f22532618c30f129930be5b98872985b041c26a4b7f96fe2012615c7f1020e1c2c3fe84d4984330841644c29860a2532613c6610d41309624884ae98472cdc1704c2196e61e1260fc491096130760cb858e98372bfc2e64a678d5e299c35c4c198426181a60bc2130c0930562b286d298270ac41704a6994d220ea608c4750d15303e23a8694981b0e3c2e54c0b870a0ecc1f54c0989361bba603c1ff0be1301624a849714fd300e09987918f22225439d4a8f91e222a405180d301b629fa1efc4d707be04c2379c8830de51bd637a838b151d2a16542808c9803041c26b4bff81b20b223b8c0dd0ee12ff630d85fe8e271c4c0354a6b94d621da5fdc49117f303742584bf78722172a378cb1d0b951bbe37886ee97eb0d24195836297e70eec2694bef8d6603745f7887c97e3223c5f7cb1f0961215e06e82c88fb3023433787271042215a1a2c8810fb10d0e1a2807306852fb62da867114b92fae21b84330bb12fa633c82110c012f061e98bc097cf10e41d44be597ca284c2798a0e97cb13dc2848a3097c710e41d64be1809604d25efc2a90556272a0c6c185031a0d8a5eec3cd0bfd2ede5db878697b713bc2714bd98af616a25ebc6710bfd2f561e784e2918f231c45d4bd38d4e0a2434e4bd196ce1aca5e7c8630fa92f0633b85fe969f2ed45e08b4f116d2f3631f85d897970ddc25e4bc983e6181a5e3c3a5098d2f161a58b9497872c4443a4bc180c222bc18188c2977f07cc3004bbd874a130a5ddc6c917732c1c4424bb791121db25dac8e700c222bc18788c297632b3c2694b9190f220025bdca9309a52dce44a87fc96df2adc41b4b5d8c2218745acc8df174e236a3d9c08d06aa1c9442a87b296af079c31085da80c32d5c03047a99106)) (q (ReplayFast.packedGroup 6 0x1b2c19889bf116314cc4de48ad964e1b2432089c091470cc4320888317461b2a44ac047008a181a444c4cf05c521e60e188789107075455e4881875612f2438c8710d9121e613181ea90e327b4437c53313d521b60e98ab280472394011486b91a221ba434c8cd10d9219e462886a90cb22f4434486391da219a42ac8d910c920d647488629067232442a4831917220d2417c8b110652086470883090272374417480f916a2082405c8c11025202646a880e8f6f22b4405404191562022017c02f008100de4528036814300943db4059805e016202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e402640518072014200dc01b0141006600c80a0802f005c0504023925a008a437c919004521b648a802290d724340114869920a008a433c93500452196490802290c724c401148559222008a41ac901004520ce47c8022906324a4011482f924a008a410c8fd0045204e4848022901f2474011480b91ea008a404c8f30045025e04b8022812b02540114047808e008a022c045004501060208022806f00dc01147b79146008a04cc0990045010e021802280d71edc035400f8f6e003a046c82101191bee41086fa8fd720843f5471990aa1c6237ec8550df91be642a86f88fbf21543ef472b90e21caa37bc8710ded1d8643887608e6f21c439b473190e21cc2388c8710e2116fe44185be900b220c40947db91061f6a3bbc8830eed1d7e441875e8e5f220c39747af91021eba3bac8810ee91d6e43c875a8fdf2224433472591121c92064c88901911f96444880a8f3f22243cf4759912a1d6238ec8950e391ee644a88088f4b1ee43d247458f721d12215c82f08551f8e417880e8f7720bc402445390c6114a1bac86306e906fe43181be8d5f21bc357478390da1aba3adc8690d5d1d6643286ae8eaf21ac35745bf906216fa395c8330b7d1c9e41a85be89471fbc25144538fca114a215c7e308550dd63dd837485771e0c15d41bf8eb606fa392c759037d1c763ab81be81931cac064408d8e4e023238cc725011901ae38e806a8e2f1c5c03546fd8e3201aa007c6fd001d1bee37d800e8df31be400746f78dee003a65fc5b5197d2a9601d8aa494e300f45384cd3808e334a581c5b5160532de2818cb6821f00ec087429b81520a6a14ec0a90539066e053819a833b029c0ce40e38052038a072c02901c90a66054829883bb00ac0ee41d9805607620edc02b03b5044601d8110821b00ec0864207807a081a102c03d0409082601e8208878300fc1e043c5807e0f121e1c03f07850e5e0168396872b00b41ca4477815611da027c027009d0136013804c81cf00a4073447b815611ea23cc0ab08f10146013805081c300a40704baf8c122eba2fac0470be92f9e01a8be697c700d45f143d9808e0f621eac04707a90f5e02383d680b3010402c448f8166123a244c0b309111236059848c891702cc24540f7806203da07cc03101f103ee01880fa854f02c415342a581620a920d5c0af03550156020805480af010402b412180860482091c043024504960218124842f011410b43a9806a0ea20f8c03303e108660228218875b00d41d643ab806a0eaa0f7c03303dd07b601981ec83d700cc0f54d2f87a6181a696c5af0b5206a428b4c7d98fa1b52695c69f08b61a9a694c3dd0d15221e44386b69a4f2c8c60a478990f21e22692c5651a09221e44388749a47126450f4d218caa195c03c471f8e3e023263dc3bb18f50e661f683ef06ce0e6268fc5491a3b0ce43664d1b85060a0416f4d1986a6345e2b586d69a2b036419c82c89a27056c164471b80d6208438d4d118ade343e24c84d29a1b1aa42e54d0b97a2217a684c5331441341e23a8c7f18293416154810705c630f426c4d03968a1ffa680c5470d9133fe2da8a2499fb0f3c5fe46f38de6003a3e1c8210f8533ee14c8a8180d62a043bf47c190e21f023dfc8830f7d200643c880109a933e633086d109b20ebc3014cf78cc20ebc2ff4cf598fa1a32679c5330d9133c65dc86ca910f222444386ca99df08042de85ee94ef29dc0464ceb8ac62dd263dcceb0bd9210663d884099db12645104ceb8d52135a674c6e3090e1a92673c68d0d9633965a2885c99c70e8c2ec4ce18c7e1a525d9c65f17651f1e44087c699bf17342e885b707293376158834b0649336e53a89cc99b3084c1754cd787761acc61784d8995b222c4148549195a1b3266ac3530aee1b5a669c3d508ae118c3504cd1954e0b1a581c6b5160617c2555caab006a1772433c8670d5d2c4e2578b1307d5333e5b883ea999b124c54c4ccb89ee2daa664cb870591331e48680a0998b13b42604cc383aa3304630471f91021c7a660cb0d058d32fe2f68b6f0b9530ee3578c3b09a532f6046810d0e4a215439c4cbb85560b1a65cc4af107a173a65bc629192130fe05980ad075e0eec61f4baf816602c43388bae991f140c6474cb58c820e443648ba1095d1fd643c87f489a313441f6483b90f220ea39fc8790e7d32a6654889a99671b7c5c04c838c822e7c64186c89963222c3e9c8790fa532be2758a72995702cc058863f195532b60aa858a8f371ee43cd4cab8ce21a8a654c8470bd9329e1a48362994b16d43208bf699470e4425b4c5598aa25a2619cc33059532860ea82ca993f211c4014c918166) (q (ReplayFast.packedGroup 6 0x1fd43ad87e5105a2fe42918525132604f40a0813f09f62e146e74ddd8cc629d26edc4fb0d8a182c30e82ff061e2904521866319b537660e581d11809375e5e787409bab2c5c25b4dd38a5e124c15580dd17f21fc43fd87b90e12149418e82c89633037458c8bf8970b0dcc2dc86f3001e1d443f0819b0b1a105c5c24dd1892a125c3774dcf8d8a35c46e7830f131625ec3058d931319373e6e68d9313993736501860b1409372e249852f1531372606e89768f0f1e1c5284d6b8abe03f455747878f0e27223dec4a10ded1e1e3de87dd135e1e1c52c8db303aa0aac35a887516f20b1c43e882d10e62c1c43d87050dae0d241a7834d063a291c5058d6b1b85371e2258a849b8b07542da8c61175a173c5368427150535ae4b9893305560b1c1958ae309de13ac4c98a1d124a0a4c1b1819516fa163c2c58a6d0e3e11bc6b54dc396f20b2c06787e50982318c29686a90a4936fe328806b10a51e1e52c8db303aa0aac6df8a651416297c2768d5f17020c3c17c8a1d14c6264c4f08475009624143c38589113214b43c48a9f198937061b383c49b7f364c6b38a649b7b13b43624dbb92ce249c5424db983aa318e41c8b790b9e318c16547bd8f7a29426dbc4ef1b6b045c27047bd8f7a36ce2b18a469b63127c3f74daf833616426cfc1fd03f229ba6bec2a108ce1a8a3deca511afa1f744e4893312e626bc5328daf14be364c4f086b510ea21ec439887d16f21c145e78b07105a1b5c3698bad069e0d3433086630e3e29b45058a630ca62ac432988eb12e6291c2e084a5143a1ef46bdc2f713251ef63de804b1b3e119c23786a31ad60a4c2c58d7b124936be52384a51b5e2c8c48286d313c219845058b8f0bfe180450e83af07a607cc5f586b310f60bdc3828bcf1326012c1f6822b08ea0a4c3528a629b5f23ac4b989330b82182430686b514c6287443d887310fa317423a8bcf160e20b429a858f19d61b5c3348667069e1c7c3a787bd0336012c6cf4dad8a6236ae23785889af706646bd4da9995e2b745c78465031e15fa6d3c5dd0bb2369613581ea97d72fac2444da3865a07441634d6b8a6a2a0c0e88d6a9b4308b411581af0411367e2c48531073135f63ee84ed0d8a182c5238a51135e297c2b18d931acd356e250849f027e29ba3eecd310fba17046be8a2d148e29444e4893312e623ac51d84910a5e0aac6ad86d7120a0d3c1a689e114160be453286b710ea21f4588882d096203740a54d5b8922226444e87f51722356c3ad4d9d920a359a3b9c773095d2a2654488729b3720b42c44b8d8cc62e346284d9986fe07242ee4d97842e00840e08aaa9b23037429784b09afb1f746988d7d148e28ec24c8d911b2a27844828899172230b436285071325365617c8a0a9b2724141a581ff1b1d364630e860b0c46298c52f87231439363e62589349b1b18742ed4d8b86962a5a6c4c34b05c1361e44b86d29b0b118c1ea4d83985a27726c0c4670cc21a726bfc60b0bfd35f63ee85c11a62291c52889c914ca28ec4d7849905561adc43a887316f21f943f78b071ac535ee0e887129ac72b8c36b834d069e1b4c35486b710e621f45b9882d09a613546ae803f06e217942278d630e02072c3954d7988ae12223eec7dd14b135ce14a86928fbb34c43ee8a4714a2272453288eb147626bc24c86b703aa35ca6bbc34f1aeb0d345424d7390ea21cc43e8b790fca2dcc583882d09a613546b186d68fbb34c451d87dd148d2a06540829a9ae30be46b7c2ff12fd1f763ee8a509a870c3c4c947dd8fba272269dc14114fd1f764d782ab09321ac40ea8d691a762e5444c875b0b7216dc2da84991132225c41d8b910fca134c26a85250a4600fc5da81410fba350a69dc2ab093234ec3f788970dad34ee298853503aa12642db85b9126625cc4758b951132282c18787891722264c26a81011a7632ea6b6c7310e2d358e0bf8d5d007e0d34369844f0e3e35ac6b185249ad714d42988713065a32ea6b4c34b1acf282c6b2c2f913c1358e18e8cba9ac302fc2954d5f8c2e1b12565c03f069a1b4c2278acb0785357605580a70b1d25764ae801b002e00644044d5b905a134c2c48d4f86e2110c25884af01ae0f7420f8d4e9ab31adc5154d578d6e295a6aac2ab0fdd34de69b81429aa724144d88d5185f226d26a1c4491a8610341c7841d0ba1353e1cb87bd0f8e1bbc2de83c29a9b0d3465e4d4b8e6e1c026a4c9051a8f1fbc44b4d4583361bf43aa47df833610343ef87549a8700fc22483c3001e1f326a0c5411a7f0e4c25747dd8dee1f7269ec9bd0ac226ea383c0dd0e0d34ee1968a7e9a731d3c0cd414b892614bc2c4858b0e861c643aa819b0296054c29284b10fea203269bc74914d934d624c84d49a67162c5be8541150934c66988a3d0ade28c2698c5630aca28ba49ac2b105bd24c6261837709c524b65278533148911ce22c8461080911b6239846d150924a608384d8924b012c1164921851a0a440e3491d8422181a48cc6130bfd2456023804309c5244623083d8921324244f1490d86962732484c9cd120b0d2c36b490188ea012c1f64123831e048a47ecc3d05c523e61d083fe91eb0e6c1ff4059815a0162479c9ad13ea271c4518a5691cb276444189b091c3261c08389d4916b28bc2998a3090e321c445a86c88ab723542ad84bc91ab130c0b484bc916b) (ReplayFast.packedGroup 6 0x3ac61558331164e1b2c2148aeb1d5605440ad83251d5f0b243c487a09d5b0aac1988b270d9610a45db8eab02ae056c68a8b8702693aae2a786fd102d2ede0e88da304b22edc1164ea995ce0cc44af88d705562c9c36588191d4f056c752cac305912066214854f103239940354ea38032203a664c0191069161e6fe82ab06622c9c365854715d6161c36b8899112e22743c4879f105a2b8465d83250646072c6ae8b898e363a8a2c3cb270a5a1ac415583310aca161c6118b891286255c2768cc51c5e033c5484c23976a2b8461188ba971315ac19886cb15d62c9c2a38dfd05563a6c37e80030076240c3a682e1028a1e4c3cf83248b0f2c9c2c385650abe14b4155833117123a9405289571b6e33145578937019e03f466481329d4b2c9c2c385650ad6157c19886cb15d6151c6fe82ab1d361bf4001803b0072245c3a68db7028a23dc19281330e7e1e826fec2ab066237f2751ce670ef6021c11f4b899712233c6db88ae9d431adc4974dfd9a3e222c44287890f3a37f274fcd1f1746345274ec5690ad60aac1988e9b111622143c4879d160e0b2419283230daa03446f44e9b8ad215ac1558331164e1b2c2a38aeb15061c6c53688511d361b5444c88970f121e7c73383249d370aac198827d0cd20c8c32787a10f12220a575c2ab15d535b66b680e29d330aac198887510e62d145bc879f160e2c9c68f83250dae151c2b58e669b57151c6d54e978362093c11f4e95816e127426a4e8595063a145364e9385421a9a748c0cf09813a3e0e882cc9d1b1d44536819b08d2163a745c90b1cf70be44814e5f86620aac3c482c91a2a32ec0e58da315c20d341a78e8b110a223c3ce8b07105a397c1a6834f05560cc42a38e7a9d170cc415587891a2a220c6d18cbb15c20d341a78b270d96151c73387130e361c7c42885691d160c9c3d2889f0da6199c3274e8b8f122b8468a85470e261dd4744c1cb047d3a1e4e882f913f53a162b48e190e86151c6a2858e9d0700a4013806102613a066de82f91b9939fe485830f11ed39f644582ab15c239c22f0c3a50bc139e61a6834f05560cc42b48e789cf7386473ccdf914d939de05280ab0d6e21d443d8b79179e0b2406784c506fe0e9473ac3ef129d39ce3c68b6d0261397e7338e5e9ce31e8459385471a3e0d341a782ab066232ec6d18e670396397e38d8e5f064d39be1d284bc9cdb32ec6d18e6b839629fa734c39f0979399e1558da305921bf405c874d0289128e004800d094539965618da29cc705d42c547dd8fba2622730c2ab066219a4336827d149a292c19186110f421e943c488911976220c36581c91852292272fc77b047d3976155888b110a1e243ad879d064a0c8c0de823f00ca07440a280d70599395e15583311cb62d9444c88970f122d143cf8e051b462c9c192854b1cae1d1c3894e5b85560cc438c871f0e9a396c59386cb0a9615343898aeb9b46094c57587849cb70aac44588850f121e7472b83249cb3037c1664e578556381416480d70289395616684b1039638da546c4971519394e2da8c4295cb15d45724e51889e134a5d8c57517622eb2727cd7112f5393635b8e4b85560cc443a8b4516f21e7c59386cb1b4632ec70282c90852072c06b87130e8e1dd40a28e49847e0c9a723c543164e223c4168885160e222c5b387890fea0d341a782ab066232ec7028da315c20b240e580d70d6e24bc4b78e45870e38662b48e18870f1c7c1c38a6c9c87271433189c29c83184c5c74ddf8e3e29b46ef8e411c6e3102720c0db01a60e1e38983870de538fe12983268deb38f43ac85cf056e1bd271ec5b90b6e1bca71dc5651c1138e621284b29c6f125424b86f29c6b18743058a6314be38ce3318d8f83fe363c36a4e31838a092a6a6c34f1a9938be3c9889705c21b5c599c0fd166538362878e0c9c5b045c5eac4f917a91cde10983d31bfd043637f87010f9a1cdc08680d70786386e1c884b29a67386c0cd8d329c570294054822c9c530e4425786a91569389e13b8281044938963f784b306da1c9a711c36d0fdd388624b80d718810e1e24a8387095d352e1708d1b1a96043a70fc4af1c3b0dfc2ef4e1b8e9e1d4438f8ddf1c331d0c2c44e178722174270ac4f71abd384e3318a049b9b280c6e6861d0cc6281a708c30f05f225ea707c0dd1945383631186c49c171a34345829508d9382624884d49c0f041c4bb4e0585560cbc06f82c89c071984492804b04ee08a453681f31506181c1c7846f075e0fa2700c18906c537fe00d8017008937f6164814d064937ee025822a9b4b17742ec81c11b4937e63a48777047e0c9c05c81449bef194c6f84df58cb6177a6f9c04b07dd37c630485da9bdf07545618cba9bdb07542e84deb94c6198c52f4de984fa2d8a6f3cb850649001e4e4800714a137963308b4c9bc716ec2de8a6e9aeb124c35b887510e62c443f28b07095e149429186d70da604fc20c844b1ae9378629b8d3e970b1e9444f47dd861e28023c3c60b0c3a292c3318a4c800f1e1c3ee89af170a36cc0034ddf8a8a15045414da38556368a003ca2d0d6e21d4439887d160e20b40038a469b9f0b2c255c6a90956173a003c6d7069a0d3c6ae87e51622124c2978dd30296148c25784b10b16001c042841901be1f7a5c2ca2d148e29942b18d9d0ac614bc24988eb12660aac44c8897113a)))) (q (q (ReplayFast.packedGroup 6 0x2de45e7882d17fe291c6e18acb0ab628ea6e1c6d30dae012c6d68eda8ab7291c35b887516f22ffc43e882d10723994475897312661b5c1a6834f1b86297c5d68dc51d96296454184151b5a287427583a50ab5370e35b887516f22ffc43d8bcf0e0a3994475897312661b4c33086d7069e0aac7738a5903aa37bc18e8dc309d628740258dfd1c053b9e32986091a6617642ff8a1d06fe0ebc772c04b07d5062e0c580cc9dc7163c210858a9dc3012c6fe4edf842a181a76ec1010de6126c3f78d6386e2134a565c6b710fa20b46ae887316e621d43f28b790dae0d3c36982ab09321fbc2698d630b6e17945654edb9bfa35da76cc04b1b830fb46e083ee9d1327546c58a409c4b0aac76d4de99b6e27f26efce89064d2a9e5538a509a6718345c74c8d85560b24192832301ae05f46f44ae39d963b642108a82954f36cc4d78aa7145a1b5c6e98ddf148a15142a08ae2954f28b45538a6482971f6c249814b1052209c3fa875b0fca12bc291836d19192a9e35b8aa710fa20b46ae4ae381ba1b5c1a6834f05561adc732887510fa2c445bc882d15c60b2c6ae81d5039634cc38d8085175a37647124edb865e344a76cc6d11d961a2c2148a829daf0ebc1f64ddf8dae0d341a78ddf14c93afe0e582ca9bbf03746d786b71a6621f44168e1897ff0aac1978bfe9b5f02ac05380a50b2204d439f88289a67037415586b71cca21d443e8b1116f22db457182cb0396377c01d803902612a9e36b834d069e39942c386b710ea21f45bc882d15c624cc69947dd800a08fa2c3c6b7154e381209fc46d1b5d001e0038587132a26fc09f89b9137a14cc76a87dd1132225c6248ebe9dab271c59189c715ce26fc4de8563138e14cc49f88ff116e1b3419a86b517062cba769c23f06513b4619986cb04a60c8a6b9c6691ae53b2e1a7834d14d93afe5a289b51d7e3b2c4dd8ecf05f226c41588a9a9d9f0d2c17c89b09d9726d42768dbd05f226c41a5893503fe270c5c0860b115a271275fc9b5061e25e26fec743089e0fb26c4c64d10d9354e1588d88965f1b5c1a6834f0d9a1b242c48e190666108c542444183fe2cba09fc93f116e26fc2a189bd0ac6124c09f89c70fba226444b889d168a1f9441688710d9a1494291825f083a0cd418f806b0eb61f841b9840d088216223eec9bd137e158c6a9413f8926158c2a1893f11fe22dc75f8dfd1132225c44e87f5168a1f9441686cd0a4a148c19a813f063e1f743ad4ebf8926158c2a186b7188221d406d8b451aea0ccc3664dfd8ac61b5c1a6834f127e23fc0a58827168a0d341a78543127e23fc45b86cd0d920ccc19a8bd1105222646fe4ea99282005c00d801910613a6e49a89b09bfb386438f8e850e9e108c6d74d098812148a3eec3730b1211043ee47df8f0e3afa3eec4af0b16162420f87de8f0f150c6844587800e161c4d289a30a663b04593834b1116265c4cd8b670d6e0be44d645878556001c1988587147a37f43c387850e121e745838891064a1b5c28e8b268f0f37f472f87dd14460aac1988cbb1b460b2444181c90396033c5248e9b110a2c1c36a86d70f0e36f46984e9b947a257c46b891f05560cc44388b270c7e10a4296853f0e2e33146988a310dae126444c88970eb61e7c19285db0282182c37b85bb14951f7651e82ab066214e4593888b0f120b2406e87dc9cbf28f45278ae706620aac59386b71c8b21d4439879f160e0c9428e86d69bfb0d2c4eb8a0105f2376e5278ac3149e2b9c1988da3149e37bc51e834d069e257c46b891f10e22c9c214853f15061c6c53688510ae2193c3338b7497131e7c7544587800e397c6fe8ec111a6246c4ad8e990d6e29142c387850e122c1c4488e9b0dad161e760895b1236234c6fe8e4505560cc465d8da31106072c51f8587130e3a7436b8897168a1e7c4388b27064a0c8c2148b888b0f3b042c38885160e2e546ed8a2e8b0f3b042c34e5f86963b2c72f870911222c9c2998ecd93aa3a0617c89fe9cbf3914765834d06960d3c155833115c232ec6d182c91106072c72f85330ac62c9c4458885111e2e443dc8b07105a3b3474f80d10ac61b4c6ae858b082e04a401f890309b23a0448b4ecd964e223c4168885160e39fc69ccd5d1c32162c0a9c71f02a634e272fc34b1236256c4ea8e7d05fe397c4c34ecb869a0d2c1a782ab066239c42998b2711162214447878916ce1ee4583882d15c232ec6d182c903961adc497896f1d8e3b2674f80d1082f158c70c858914da2a0c3798417093e148a763ca091d8b277c761c2f7132139c65228ae712b6234c5618bd11ce1391615583311c8a3b04469891b12b628842a18b27110a1e7458383230daa1b5c5b2827d0ad6396a760c5330ac63afe5938e4797721b5a722c34b1c8e39147434ebd944e198c5144e4585560cc42a18b271116221444787890f722c1c4168ae1197638146d182c90396035c722856309261b4c291875b08960dcc75e840d0fc201ac477800e9d7b105c2c44e4581ae150c593888f105a2214583888b0fea0d341a7891b12b63912723ce47144228ac75dc5331d7105e60bc80bf02893ae65738b269d6f11a41db83ec9d6b05fc0ba81329d6705ec7334ea981720c9c730c27b047d2d8e4af88d7123e0aac1988ea9149e3ac444588850f121e7458382c9064a1b5436b8b65029a02e4730817d16c5) (q (ReplayFast.packedGroup 6 0x16f40fc85ee9dff12f477ec379085e0eaa77bc7bf1506074c66f4ef5905a1632775c3b309a53ace38887169c3b0b2c25b81c91c393abe24984ae9cbb0ecc6a14e59874a13ac25e4e559dda29b26efc3a509d637d42618a9f83922a7a5b1c2750455156e003855b027e2d8c36f8a0096c704fc003855b14a226944af88d7123e1bac5268e5916c6288c6ef86d716ca1b543348e55061e262272ac3310556215c3c287090f3a22441928b2702fa14e472d4ddf9446225c5a28dde96c73974252833105562d8c69884ed1d3e2c9c5a28e2f1ca93a7e155852d0a3a331419280cf1d5d3976252833112be235c48f82ab0dae226444b8789168a1e7c59386cb1da20c94191863f0c8e19040a88eab14921c4c0a0851f0eb606f437785bb1496182c2ed81c915793966003855b027e1bac1a58e5585f2275a6efcb271b3714e451e4d6f85560cc442b834b0a9615346bb8de901ae35347044d638e361dec19882ab1ac534e619887850e122c1c44886d3164e1b2c333854b0a9a19246bb48b5869a0d3c6b747df869a0d3c19882ab1dda345455e82c91d963aac38b81cb01a211ac37b83b11dcd1a465b286d5039605f413e8ac882973bd42ff413f827e052c3488ec113451a4609f855b13360d2c17c8996827f052c2ad8007116a04fc76083310fbe15ac2b48eeb0a862c9c4428b070daa246c4ad8417855622143ce832304fa0c9444587891cf2023438c8a6d0ef61d3472e84971c6e05140e58e58847b2e8c593413f86620aac1a7834d027e27ec461894b1216150c593888b110a223c3fa8789160e20b442b8e191d9639547478d38827f1b7c20b85630d221e1c510895b1236158c52182ab06622c9c44587891cf222143ce87f50ad20d341a78ecb0e021d246cd80d701be0514193813f047a38dc37b875b06da12ba09fc2ab164e0cc41a780df0ad20d3438c875511161e2473c888f105a04fa6cdce791ca91a4619882ab1b361a44489854301ba2c9c6d7cba30591366e4a9854301ba36ba348c2ab1d3e158c1988691164e222c44287890f3a2af41648da31b351a461558e9f0da215a42a385430b0a232c3488a28882f0d2c20b8e109adf37e47654417869a0d3c19882ab1d3e35bc4458885111e1e243ce87b9160e20b473c8abd0592368c36981cb01ba03444a989131452199c7658d771bf214f420b4d6f85563a7c1a68331164e1b2c2a385430a66232c4a98913145219246bb871b0cce1dec3698899112e1e243cf8d63957a3acc6ef48b58296156c45a8d631dee35bc4864ca98cd60ee46548bac9ac7358c77bcec113fd358e1558e9f06620d3c1a688c31296242c4ff85331dee2c9a6a1c49b09a522d62ad814b000e1b7c45a85631486358c6a14e9d96f238ba6b1c56312b6246c46985690ad60aac74f8e9d0da2358c765888b111a1e244308eed1b46191c7054efb968a38ba77cc2970c921a3273cc02900560b32348cecb1aee3bb414b86490f1621843484d9b839639e245ac14b0ab6001c45a8d429ac72c9c68f88710a8e14cc32488d312b635da6a1ce11061e0d2c7608986916b1b7c19882ab1d3e3be46a18899112e1e245c88b4505922b8459380cf01a214b42a38533198a246c4ad88b51cda126c6b1875a9a871b5c48286d30cce3a2c1a6834f05563a7c6a1873f0f123a0c6d1846d1b3614cc5938c6b0b11366e4ad8d9a9a87222c6a18533164d3be61558e9f066224ac471896b148614cc7608b27069e0d3477bc88b110a223c3c487b9160e20b41648abd1b4603440e5841688db02ac2364edb90a2193a73ecb730f9d37661988b271a3e1b2c2a3864d0e25366e55e81cb1b460cc415582c9069a0d3c74f8ecb08da3bb46fc85471b361e8a6a1c34d069e0aac74f83311052222c6ae8b270d961c7c73e85470c921e343898b6d1d05052e4d7855b000e3b6c5168a0b0dbe298c523814b1bb2350a0a5c52f0ac61b7c53189731266052a77ac3af1de712442694dd99136218444c87890fea23ac4b98933055603745ff82cb039207546ec8a5906fe177c2ee863f0c46182c50e8a5f1ba711d4331868a82970aac36b86d3069e0d346e98667029629b2778c37107853bbe27b8a729db7282c523855b000e350c36f8a630ac623ac4b982ab1dde22643c48bff1b463bc476d8a1c9de331241558d6506960b846c980fd020e297c56e8a3a9ddf158c4828d649ddb2ffc6d18a829d93065c5424e8f8ac627fa6f4c2ab065a3a3a6edc5031cdd24b64bf8de919b5156e2ad8ddb125939c632985d8925b25bc49788e7149e26b419882ab148a24b42b18ec1164e0d3c1a6888b110a223c3c487b9160e20b455e82c91b46072c7648d389cbf1bcc7654ddb8ab639c44d28ddb1cbd3aee2b189a29ce32c8c2ad8e711d76268a775cec114413ba62a18eb89d332d1c5934e718ab63ba42b18e710d6e234c4ad8e989dd31b5c75d8e709bb312dc25985411bb1156e2ad8a649dcf2a0c3898a6d0dde199c20584529db7129444e882d11321f4c3c4804b08ea36b46f985890e2e0dfc29687c1098a0e64701c0cf1941156e591855a986b12f4737837f186a295a6fec47518a2055c2c74dc586962a6a2adc55b14a1370e0258be1159704cc0688110954f149420d852a8ab729946d98905000e1ba44f08d7b135e001c37288eb12e624cc6d98aa70d6e399443a887b10fa) (ReplayFast.packedGroup 6 0xaac19882c9019e2af40e58da315c212941b98899112e226c5b38b450d6a2c9c497896f11e629142968e250a7a131c38986fd074a1dd43998a1b17121f7c0714373869a0d2c55e81cb1b460aac19882c9094a228c36986630cce3d7c7ab849906e61d9410487a31d9600fc01d892f16fe136a3d1c0a5015225bc35a8af304550dce3978777047e3d8419387a10f461d6c3f185bf06e614aa7b0c141027a038a7abcabd0396368c1558331059229147ab86b51c4a3a627afc6d30cce0d341a78abd0396368c155833105922b8468a80d11eae12647ae888b110a2d9c3dc86b5125e25bc3808d770dee14f46844f5d85560cc416480cf1eb72c9c7acc52d09813d5e1a6834f148a246c4ad86b51d9621d43cf8df8958729847a98a2915860cc41558857131e0bdc4ee8f55964624127a9c33105562b0c16480cf09823ae62968eb89ea3126435a887316e62c1c26986d307763c261db8f088e4b1c944d74f47896638ce58f8782926312444cf47258e4a001c4988e3314153c964fe8e9d8ade27fa719c6e114c63d1c7198a5903aa3c9451d855f05560be45a0830f13c2264c1a58f511d3a0b2a7a8c0cf01ba28b426f8f4f998a130c2a98f4d87ea3d2e1bb83aa9e9338d45364f4791d625cc49985830a1a13fc2798509132628b451d8a1d1b3a03742bb857511323cfc53687190eaa375c3c68b1f16da2fec5f08f4582ae06726ebc0dd1c0a3bb40ce8471071a2f846eb8df29c670be456a89e114be0d2c7194e1b81ba386a394c7290af138d671e8758926324c45054d9d8096124406e82ab0fea1cfc3c4875b096604c41658bff1b460e341b681011cd52aee2d685b308b2122a498c7250556001c6ce8a5903aa24c428684ff09e614244c98a2d14762aec50e49319b3a29640ea86e105560be44f0834b120a364c44c8a5f0f1231246af82cb05c2033c07e830f132603740838a2d1476331426189310aa60eaa6cec6e11b3a22645c88e350a1a13fc2798993145a28ec2488c2d1ac938d617c89e1069638d43624abb81ba0e4455d4e55962e12ca571c75103391c9639289ae916315f42bd8dfe8e4b282c3928e550556001c5318f21143a22c443a887b10e621f42af8b7910c22f3c53c8b0716da2b8c4c98f25035228ec27a82f70b5a16c44f0843506960b8424580fd08ae13923abca9d0ead3d0e01c803d124607541144f41815602a43494f3f869a3cf633486d49e7738ac0ea89629e730bdc4c147d78fae1e3279bc1610b653cd671e87ee8e073cd405780b30e0616ca6e1c19d1b853cd605780b30b613cce01f803b09ad3cc6386804e9e5f107c6bb4f2d845a08a4139829a9e5701ac3f64f298a56148c0a0813d0a6e29fa793c4670b653c8e1c986431bd9395600387250dce0aac499897314c63c8450e887510f621cc43e8b790f3e21845e78a79160e2db46d188b115c6264c79282f713c20d2c170893514ea07dc5b28181050202346a5877b017e3b4a571cda311d625cc499858300962ffc2688a3b1bbe2b8c36a86691caa28b406e8be102ee1c643aa819c9cab012c2af84e909be13841d780fd07da04cc23881771ca9377e3a1844d07d913465ff804b1b4615dc2ba8ae30daa19a438c8a6d0eaa3bb40ce847109a204ca571c6d11aee11c434584271be522c6790887d16da21cc5838b7310f62f3c3828875143a298c47589731266160c36b89050da60d3c1a689e10cce1c6453687390eaa35ec5bc82ab00962ffc776819d08e204cc6e183ed1dba133c0e587ef037608a2392c00711621c92348c3250d220c8a458c55f14ca298c790887510f621cc5bc8a79160e22c436a86610cc6297c57189930a163c9451d83cf0c0e13940f98117126a2782650c1b7047d2b8e2af82ab1e4a28ec6578d33145a296406e8ca09163157c1a589e11162264c2858f251b6a28ea458c6d116f2368c4238861107225d447588ed12e624cc1558bff1e4e297c7808f231d962b8c6bb8415116229647928a3b09e2377c5168e3717dd377e1d28ddf11aa01e2793c55f1e4a29cc51d4f258ade291a791c571148d29ce2788a728e4b1c9479186d68e4b1c94791c89916ce3c8635b8a648e4b282c3698661069624cc4b98a6514c6278433186670d6a297c765887510e62dcc6bd8b79107223ac4b9893305563bb44588a590c1a18042ff81f3075e1c946998a3a8e4b2de415584d309b21aa476e81cb0e4a0c6c16348b183aa190c16585cd01a238f2003c0070ab61d7c45886df13693c562f686a909a522c62ad89bf1e2a22c2644c669052a322278fcf1d1d9e1c4c782c5470c8e1b22767c549157f0cd436648b1800e3c14375855b138a1d7c4df8995157e3b3c36b889d105a22c2764c47518a236ac2c785491d9122c64588c509d9f156c3af80071d9e1baa78ec3331d3719243654abf936e3b3c36b889918920be44d88abf138607fc74d4abf85620c3c74d82e112f207cc0838abf13753c6e5c887f51c1204a460f421d9732190410e8ab29d370be474d4ed58b1231ae63586c88ebf3c142ad8ed483bb1d7c025892501fe0fac0ee83850de53c6613b828104553c5e38f87010efa1d9c7888da09e2b158c4de4f1384ba1b2a788c29b04b23c3e19986ca9e1b1acc4e34f0b845608a412a829a9e130d341a787d89e0f21643374f058ab62722644cc890da93c0e0ff89349e03))) (q (ReplayFast.packedGroup 6 0x252c17c894288170cc43658647164e14b478e834b15da3a2c1a682ab0d0a35dc37e87170e36199c39987670ef61b4c44c889711361dbc3c48b910f3e2af41648d630396033c5c485390dee038c24f840b0eb60dc42dd845304121a24115812b09ae3a1c66289fd05f2274a3f1c331164e1b2c78e86850c8e0d347ab8d390cce358c5c286d28d0b0d341a5834f055638940a8878b0f0a1c143ce8b07064e1b4c33186670d0a1f8c11f877b0ef23d9404647e3839606dc11247df86620aac471896b07021b5c44c8897168a1e7c59386cb1da20c940a884290e3621443c488830c9d0e061a589dd05f2281a1b9c725000e0dcc7b487e307021f7c45a896f125e239c19882ab0ade353451c888b09ea13a43c4899110ae28aa1c0c7df116a25bc49788e706620aac479888b110a1e243ce8b0715862af416483251e7e2d9451581cb02fa0e0453648f38fbe22d44b7892f11ce0cc41558583164e3ac42a6854b15861e1442b8cb1132215dc27a8a38916b22d41a6834f12de24bc47385830ae215bc765871f14721d3c27884f509d2286c4c88a2b1bae2e8c6f448b592de24bc19882ab11e6222c44287890f3a2af41648da303962e1c51588571c0a264427a8a390aea22d25c3c4e91ade15d451c48f3869e25bc49788e706620aac2c18b270d963c7432388f31bd215342ba86fd14721d5427884f5033a286c4c88ac981ba215c5c38be091e725bc4738583145613f42808a1b1322012c75647e38fc63da43ef896f125e239c19882ab11e615c42b98d4d111622143c4879d160e2af46d183231e7e072c5644d4d8ae615c419882ab164e3c7428e853d0a7e0c9454187a514da227c79f4cb186620aac72b8e671bce3cfa561c33105561e7458383251e7e2d940be8e5a91e73da43ef8a449003190434547e39ed21f7c4b7892f11ce23cc3f1870911222c9c78e8a450ae23b9a3f1c7df14120d2c4ef86d112de24bc2af833105560b2406787e3111a218452285710ade3b2c51c88011456215c761480192de239c6db899109863bb41d28647143611c434547e39b4625bc49788e706622c9c3658e250c8e35dc2b88a448fbf0cc415586b510ea21ec4398b4516f21e7c4308b07164e1b2c78e8e79058e3cfc712864703961f7c1928e4502fa256c73347df9c4a0aac1988e790da23d043898d630eea147472447a390ea2d1459383310d9610a45bc8e25069e0d346bb85711c9620621b9c72506620aac003858315860dcc7b487a30fbd16fe69c849106961b4c33186670b7e37a406b888b1a9a20023d1c7a306620aac3f18abd0592072c65884fd09d2140450d8a391322012c6b7866708d60edc3698b0f07d935be1a6834f12de24bc765838187021c02658c331055628ac6b78857147213d44c8438192de24bc473833109fa140450d899101a23bb437b864708e20e043658cb11be51e8e19882ab0d6a37bc3f1887510e62d145838b270dae24143698f3f0a5a0d3c3318f6712c61e8c73b8f629ed30cc453088e312d63b6e6f786b71cca21d45a28b79164e1b2c7128d758852322638d8eda9587281c3f18a0912961ad44398b070dae3d9c3694409869a0d3c73286b70b0e392c29c8d7486e71c9419882ab000e160c561837308121f7e36b8899112e1dbc3c48b67168a1e7c59386cb1e3a0c8c192864702a20aac1988e79157a0b2435a81cb12de2a0c38986fd0fd21dd4399823f010e022c14a8c8904f2399c23b822b0a72012c7b04409869a0cc415587e315c20b246d180cf0812226444b8b67168a1e7c35a8b270d9625bc2968e250c8e358c29c84c11455102615583310fc60b24067834d06960d3c3698663081225bc3d186b51ec61f7c43a442b8a5a2c9a204c6670cc6198415583310592033c55e81cb15c20d2c7b3892f11e628e44ef8a5d1d9634cc50d82f7132203740688eed14561bcc323847107021b2c2608a45111e14b4204842a9ecf199c3318da305562b841a6834b06621ad443a887b168a1c1459386cb1c4a191c34287171aee3d963b380391b410dce003872506e62b0a6f4cb271e3a3d5a2dfcecb06620aac6f482cd039607547ab8b2711161fd43ad84b506da16fa7abc54d0a9635da773c53d0a7e35da1b9c33105561f8c57082c91b460dcc6b786d71132225c5c88b67168a1e7c35a8b27064a25bc515854d0a9612a429c871309aa1d1c0bc4d6f9eae35bc24c8f631dce226444b8b67168a1ad4593853914553d8e4b789531d331ad429c8e989dcf1b4c3338abd0396368c155833105922b844518ecb1dce1ad45158e0501ae14e46bb86f3164e10247afc8850f72148a773c6d30cce3b2c3bb8663069a0d3c155833105922b8443a887b168a1fbc59386cb0b7e0dc4712853d0d062e247734d6f869a368c1558ae11ade226444b8b67168a1e7c35a8b2712de28ac2a68f5b8a96358a6b7c34d06960d3c7ab86d31ade198c3d14f57807e24bc4898a898d6a124454447a3957a072c6d1896f0f461ad410488751eae1d926b7c6d30cce0d341a78abd0396368c155833105922b847658f570ffe21d435a8a2b1c0a35bc6fc8b270f4a22427abc2ab06620b245a2879f164e38946fc47e386621e143848b07112221fc36b86d3164e1b2c78e86b50cce191c473892f12de35dc29f8a4486e70cc415585830592033c1b986d7112e1f7e5a28f5a86e7) (q (ReplayFast.packedGroup 6 0x23b44ba8a0b14b2015437184d10982130c50e85550aa60dfc02583ef176635f403c452785421a8a268c48715b5133624c84d509a63b742278eca863724cc4758bd1063512861b186990b650c6e1a5831b083503a60ea80e8883727846bd8a0a86371adc44c86d3101a0c6c18e832d065e0d341a78681055621d4439887d16f22dcc5b68a47083613347658d770dfe216455386a90942127c37981cb0e3a367c33744cd91321b4c406831d06960d3c225852b0a4e128424f852d099a033c2608a2c899b0cbc15585830596072c379811088371264269852b0a4a113c20d8d76837b082414d822482231cd43a88111033a04ba074ce91059502260038725010626ac07488fb12760cc41558089037a133436b438181ba3a920dec897168a0e02044c8fb116624ec19882ab0b0606f40448897099b3cfc5b284cd111622143c4879d06460c940be808d0ef63a5c55e41bd916624ec19882ab037a1b5a266c8fb116624ec6a689a2837b226444b8789168a1e7c59386cb1e3a0c8c19286470c82054438d8eab0ec6147c3ad81bd03b60b1a074c34b132e266c17c80e8870f199c1db872081d326b407483871355105e2b789a2870f0e1c5738380870f2b9c47d88b312760cc42c18b270d963c74323840b0a7e268a1c0cb270a72268a1b9c1b503b503a64d68ae7135a26ac5938f1d16ea23ec459893b0cce3b9c4d1408589222dfc26a40838e4a0aac003858306e61ac4041838101d2021428684ff09e6142458782ab06621f7c26684d1070e222c44287890f3a2c1c42b83250daa23dc4c2817d0ade105a1c3c33105562c9c3d085390a9615343c2885711ee26142bb8cb081130cc41558b450f3e2c9c3658f1d1a9a0c9432381511d5502162f283870d220cc415580850d0a0e1c34887a10f0a02223d0cb270a9a3c742a5871b0ef60cc429c82ab0f3a2c1c56183231e7e1f72044c387164e153478e88a30d22152c37e881f06621b2c31f8539010a0aac2c18857157a0b240e484a90112399c6588579064a00fc01d87a11722135a044c17d03020c943d087a51892227c17086d51c22280c6e685da810b0224042808b0ae2395a1c3c6910bca0e1a348c6b105562b7c61145e59146258c2f2896715aa1b844a545e58cc631f47a0438786620aac2c183870bca1a1644588850f1231243ce8b07157a368c19183251e7e072c0be823f0ef6023401d82e11d1517961988b271d6215bc6a689131d3e245a1c3c57116ca2ee475840e98702020c2c180e90a1a13fc279850905560cc43ef86b1161e133426883870f1a1c245b688911bd200ec01c88f70b7f03740984387869a0d3c19882ab10ae381455e82c91b4623dc0e580d71eae37a45d0838689a315d4226844517ca261402588570fae0fb2266c2ab06621f7c4c18913143e28342b7804b1d5a222c44688850e7e1e243e98861160e1342074c083070203a4368834d06960cc41558aed1d16114c266888b111a22143c488610f3a2c1c7028abd0592368c0e580d70b7e179434586471aee15c46b145e58fea0d341a78743070d16fe3c48da31c0a14e47ad44cd86962c9c29c8ecc835b1b842d440e981061b441a6834b069e0e042af83310556160c4518aed1d16114c74380e9111622143c48b07157a0b2476685710ade3b2c38f87190e9e1ce42df8eed1a2a191c0ce81ad099916fe708892c899b1cfc56541ad8446339a074c34b1d0e114c7458aed069a157c19882ab0b062c9c3658f1d0a5a191c20581490a7e38940ad815702a21e143c6879d16da0c9c2df85751d961ddc11f81ad037a1d6426684c1097a04bc72780e9061e280c1cf88668b7f28bc6628aaf019603dc6db830f1219102e75585711aed0e06041838112d6238c495840b06620aac2df833105562c9c365854b0a9a2bac38d8a8310a2193c44187850f3a2c1c19183250daa2d940be827d14d9102e4b5892b06620aac2c1840b0b7f222c44287890f3a2c1c55e8da30d21102e514896b11c60cc45938eb10ade3a7c51b408386620aac205850d09fe13cc28485e50fbe16fc36b8899112e1e245c88b450f3e2c9c3658f1d06460c9432382ab066239e40a8871b0ef61c5c55e82c9039602e411f80870106399c37b85390a3e287c7758a0c8b7f0d2c15583310fbe1ac42c18b0f0d0a222c4428789160e3a1c42b88f70b7e26123efc0a7126e254c564894e8d0b0cc436586471e3a2c9c45186850fc61f7a587c029004e2ed45708e73115d1f8e593853906621b2c78e86850c8e0d3c37e87e30eaa00ec01c88f7122e067470488f382661d1440347df9306244c4658a0d0e2e35dc02587c10cce11ac3698b0f0731179619882ab1256238c4b5898f145228dc50c885709223674025878b0f0a1d6444588990e0a2dcc36b89050da6134c1a7834d0bca113c78b440b86620aac3ef840b0dae226444b889b0f122d143cf88611cf22c9c3658f1d06460c94323864102a223cc03d807d00fe252c22989630dc2364c56a8dba91e71e24155833105922af40e581511cf21dbc2c186fd0e362a0c399877b0fd208fc043808b0cd20a5413c8e670a723d84349822b009611da45ac6410d29102e3ef834d06960d3c19882ab1d162bb4229840b111622143c4879d0f722c1c55e82c91b461b4c0e5866714da1ddc11f8327029a02e45418df90de614f46ad8d0888a7) (ReplayFast.packedGroup 6 0x2244593853914890656088833101121a04003823b032a1334390850111c51c864c88def13151336198834d0556160c47184fd09d221fc4418e791b46295c4918963142a28cc35b804b10ea1e8c5a28f511d5906562c18195141227ec28084fd073225fa0cac33106961a042c181950b323b1428084fd09d21adc73288f7115e24dc4c0898510ea1e8c5a28b79164e1b2c7128f511031065619882ab0b06065451589531226232c35b8e650f4621d443987a1168a2de45b98b0709e22c9c3658bff157a1b4c50f8819039613320cac6e30662160c27e84e90732286c51c804b0e421c2444886cb176e06523f5c1f315e106563848891164e0cc4365863f0f0a2dcc4b7892f11ce17041a583490d021f0c52e8df1032a03646ba47c3964e012c40f8eac8e43012c4b7892f11ce0cc41558bff157a368c16481c901a21f0c3908b268f870cc455e81c91b4625bc49788e70b060ec43658721911622143e98b070ca637c452e83bb0e410ec66d1896f125e239c31f84291be23aac7368d7714ba12641d88bb087331704198868105561adc732887510f621cc5a28b79179e2c1c59386cb1cf22ffc55e863f085207246f8889f00960e643698ddf05560cc435b887516f20b240678b45164e1b2c214852d1cf221ec5e78e65098a39dc1bf8d77007e0faa1ccc04b1dc2193c42887c30fd611ec1cc489f929e243c50b8d7708162eb211dc11106620224340823b129628244618eda84770444198834b04761f8c37a8def1d891f8e003808902220cc41a6868111c6227c43f88830fc63ae452b487f86620aac3c587850e121c143ce889110fe2c9c36584290d72239c4b78a1b14ae012c0ea864d045208b4788877d0efe1dd4541815119420c9a3f1c3310fc6238a44fc89f116614b44458b2691c728ac6f78a2491671e245b388831aad227e24386e3066216a42af889f0f161e143848a9d160e224443f86d30d96198431f869d0c261ad461a8a5c8fc70aac3f1423b82220d2c11d85991ea63b1244fc2ab06621f8e74882c88b333ce44e8423b822208ec018803511d2233475c84c6847708ec384887f1ab2001c04486e30e06049c02a811104761c244488b270a5a0cc4365863f094221fc2c185990982033c198870911221b2c593834f0fc5207e2b68ee68fc71c2443f86b712de1e345b68e83009610a45f08157033a1d445db8a82832b012c384887f0f1a2db435b8be10262277c0ca80fd06c633643efc2a103d51f5e23f8bd88f4b138c39cc4610be9166635a8a1a89431b8c38184870c3e10142d986a70d3a176c23181a5053e0a8400c81ea8477001c04486e30e06044419883490556160c55e8e791b460b240e481cb019e034439c87a1047612846f884c1098614b42aa8553164e01e444282a106c616642d386a30f4a137c23185f48f4b0aac5b98b070eb21e9402587df0fba1f5a3efca39122e28d44ab86b50b761e8c3798bad1d951f762b784d3007e0eec1d983b712ce397a3ebca4512b62b9c75647a59422253c4878a17141e16ec2b68e5e89431b8c3818bb30aaa12823d0ca2b12a6244c506804b0d6e21d443d88730f462d145e78b070da62c9c7568ee11dcd08ee371870306620aac260852d0aaa154c5938bb300f2222c44282a116ce1e74583836304de169c11d86a3064e198435a86d30a42291239cc61f0fe504466b4811086370dfc25e41118112001c088831a8d33215c06e87850f1a2c7c34c86a90922310c51c84f114351a663ac84b30b6a2fb41c88a5d0d3a184c50d441b874e322a0dec0ab014a39d2088c34d06960d3c34082ab0b0624cc4b988eb14ca106c35b8e6510ea21ec439887d16222de43828bcf108e2c1c5b68bff0e7228b406e81bd059629640e581110d32194c0e488eb12e624cc6f88a5f175a19ac2ba844d147617cc278821f0e42287239cc8eb12e624cc1a6834b069e13f42748a1d1476012c39083bb076e1c0404687670f020a6c6d0472187da0fac3a18f2e8d2315bc519431b8112001c18d8a6506960aac348832b0e411c9624285b28d230d2c15586910e430e0420d46f59406276417b898a8d230d341a5834f0d020aac2c1832f065a06f449988eb14b2106c06e86b710ea21cc43e8b1116f22c1c5b682cb0396044429686908d3335dc76584251c6e12ca088c0dd1c422fec6208e3702211a461a4834b0836037415582cb0396072450586e312ea23b42508df114be1a44369855f0b5216b4243819517c22872348c8eb12e624cc155866b1aee3b2c71b8e391c3912863718bb3034e12820dec2ab0b82075435a887510f621cc41c8b790e0a2b841658f4301ae12ac37a87ef0eca1dfc2dc85b503791a16249852486370c6c53245e5819603da18dc089000e0c6c51685e51bde296435a834b13c225cc499855f069a0d3c155858310ea21f45bc8b6d0592033c52385710ade1c6451d87390eaa36dc2618993074a2ffc6e18a1c8bcb0d341a5834f05560cbc196893311d617940ea86b510ea21ec5bc8705059638ac20d80d10556291c2b88ecb1c7a318a2f2c9330d02160c4b9897514b2106c093805509a2287402586b510f621cc43e8705179e2c1c5b68ddf0e3202343aa8781033a0a6c09a82c512490c6e4b98089000e0c6c5168089000e0d2c20d86b7024e37bc155887510f621cc5bc8bcf160e0b2436980cf0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x75465c48ed98d63142471c283150923262f881051b3d22ce3208022913f005400980110c2218ac3148821101e394c464489187260e2c53f487f8eb2221242ac4911529214627484c09083196c32c8078903f07fc2dd82e302121bda40cc4d71023327c2f847e3877a0efc53747dd8f361aba3e1c4931b211e8e24880dd0ff212ca1ecc37707b11d3e1708a910f251c860f385da8deb20e442e469988ee3bdc3f4459990761e242c3c5cd0b0b1aac1634189831206aa268c7570b9513364b08019002e2152205c1cf14f90f7619b864d0d9508762dc82ad0fdd06b632085b50cc6087436a86d30306102c0d685ed197e320c4218849188a00b42128839168a2db442f8ab30d963d04345868d02ba096c38d871700d61c4c3a185850f021cc43f6871f053211dc001803b007200f4630839101ca2c0c0988e7f125d06b6331821d0daa102c36985b50c8200fc0d6844d07ba217c42e883b188a2d9c5a28ab30b962e9c5cc86c90d960d9c212815d04b6128426887c90782132c26644d1884a06bc5b387bf0de60e5424b84cd8d661d6c4b782d9057e250c179893e894300fc26643dd8cc60874369844d035a00fc36a840b030616d43208f410d161c7c37f87e70f9a0f742e58a9d111a1b24210858508ed0f762268367083e0f042b28476843b198c2da86411132225c44d883b188a2d144308ab30b962e9c5cc821d0d921b2c7a0868d04b61094139815d19f506b633185b50c8206b43698899113620ec4308d290b9506b61dd8663035a12842b1895a835b157c1dd86630c82134434583dd08ce11d45d388d7119e2a7443d888d0d661b24473852d118613cc0d644d1807e198c2da864110be217442d883b168a2c1c55985cb174e1b2436586d504b60e3c0ae840b099b2a0c1a144a18b6a19047a0895f12ae217c42e883b168a172c65286c906fe254c29684e909790f7601f86630b6a1904345868d08e20f742e58837153a2c1c44686d50d921b2c205834302ba095c541440b8cc6190413f827517322104346440994f21d6417082df0b7603fc0818a7087630cc429c839985922c5c2584343889a094e0c18a6c84770b8413f82e2832b126c1d984d68247034415782c882230444198834b01121a04003819506861b8c091823b04a6277c250868104a6295c198834d0556133444187090d3221fa129c3310b0637bc35b8e6511b6248c4b187a3081213341cc423b86861b8c1a5823b13be094c76142698032006c021425392de239c198834f0556160c12980dd10ae1e143c687090f3a2c7c5b68891164e1b2c29c854b0a9a18fc4288a1b00962f84098819d0e9e1d443a38a8302f238fa129c8e706620aac2c18a2b09fa13a450d8a3904a6222c442878917222af416481cb01a209a45224253809625bc49788e706620d341a7868105562c9c365842907621e143c6879d16e62c1c5b6840b17c204cc06c80d104a61264134856f0eb2134c2de8f090da5094e214854f1d562044129874702f20c9a205c157033a1d3c3a8871f100a15d41db8d0f0a9d0ec619886cb164e0aac55e82c917fe072406883b084770d341a786810d6e08ec45983998d6e21d45bc8b45164e389415583311cf21b2c73285830732102c27a8501143e254c4898a0d10321e8c7a8440b87321adc43a8b45164e0cc4365842916f238941558e791cca160c4c188f7126e2604274840b10323d444c243998a1613f44c1423b86621adc43a8b450d9618fc1558b791cf221cc5838e650b060e041cc848709fa187c34e8953122619843d186d2824704440ca834306620d2c09184d11bde08ec4ef44d1824604440ca834306620d2c4ec823b8476128617b87208477048c08881950686207c3f14123832a0d0c1a581231d8a04440ca823b0b0e227c1a1423b824604440ca834b1ea616641a1412382220cc4155823b0112001c088819506861b8c381812700aa0cc415584a11456134450d804b0246222c3c487d3157a0b240e481cb019e034437a47a18ae22eb237ac96f125e23a447384c1098615541bf8bb31be229741f583b9076a397a134cb07093215bc3ee86d309a6182467b412386861b8c381812700aa28ac2688f5d0f0a2dcc37a83310d9618fc593852d06861b8c381812700aa28ac2688a1b00960d2c4ef896f125e239c1a485831472048c52e8bb70f85048e1a186e31be209a40f58347003a33640b181230b5912860448007022206541a1858309420e6237ac331164e1b2c296863f098212f40b380f7068e032c13484e109c637c42bd85f487330e6473288cb0f41128604480070dc61c0c093805515ce0cc40448007164e1b2c296863f094106560888007032a1bd440f88e28d33224424386cb0c7e1a62471c34b1d8e0d341a786b7116722cc2858586916721d45a28b270a720aac1988b791cf224dc7254851960e2824371896f125e17041ed848709e2187c51c869d0922198425987590da60db41cb85750f7e3b2a37ac19502220cc41a58851103e1bd46f78ec690a306541a588511d8e0444459858786620d3415586b910ea21ec7328587168a2de43cf8bcf164e39e416485390a9612b40de8d62916704441a6834f11663a64461894b1c9922ce088889f95ce001c04486e30e06121c1988b270d9614b431f85b3035201542504851832a044440fc331055608ee1c088570e12) (ReplayFast.packedGroup 6 0x1bb2760cb73160e23c405188a909a613642f88e73093a126c140866b172a1bdc0bf87009d333a643814eb992ca1acc4398b7310ea2c444b08eb106361acc43a88390b6a024404780930b9e2574359887316e62c1c43a85b511e2028c454849911d22e1467587ef09a60a0c082810103661f8a758c9550922134c61f837f095e150c4ba4dc38aca23c405188a90d6621d4439887d16ce2d14583882d195a1b2460a8dc3172a1934325866d18d62a12756c9411d3f03cc2604e9b8b9e1aac1654e999d3225321ecc40507b2101a74cc6e31d2325d40d6896c97331ad4581887b0776211c4a88b990c5a25b25f3c2a30d3d2226356888881f305a45f3801f01f13a1e14185651c7612440bf84d3089e1f6273cc5650da6134c22783c29cef09d479e4e758d921b3432383350e25232655b8b731ce6134c26c866b0d52126c24e88c89ce72adc5b98f149cdb0c1c18480549cd713b425e4e67887a05ac03c47bd893e1ef2732c7e50a461a1436b844b02f602e40a682830e321c04536874d0dee38f40a182b70fdd34de295852302f6054469b4e638926299a72fc48709fa16a272dc6151caf08343004c0d8c9630323d7c331066e0d543d7871288d336ac2c4858b08d205545424e55928a006400b801b10c9394e24386e30b65393e016802b0ba139362e2858497930d2c53a82df0cc22f22417c9390032006c00b882e9c97350c16f82e103fe041c4c64d43946a3c0c4f448b186ce350a008c011116109a6008826890830044420473780221cda6ffc0111bfd025e0088096812b004404a40438022010a04cc011013101160088044922b004448a40478022011a44ac01111292ece0088bb29a4300446904aad80222ab203cc01100f110ee21d83aa9c9315bc3694e3f885e104a131c263049538e60088e3899a30e4458a44458552334435a4253888a094a71cc6610cc622544104e21865238760db82069c2315942c4440b87260e2c2054df98ce2180a46ec4d7089a1352436cab310da23726c9c1fd1c4e17ba5e1c10509aa05dc0974a7f83a623760e68a7e918b073c15682ca9173041c09748358c5237a2407c5091abd08f65e184b28063037458e40258c562b0200ac23d15790046012801111720bb44624013809637cc6b183ea80230054009801110ce218c00a80130022009417c88350062237417a880f0d7621d45bc8d92963b0e4458e8ada9bd314243624561893215842694de78776377e1c88ee49baf15cc36b4dcd867203641674dc38aea2eb26cec1ad0045364e441880a9b2314e458a4d7d90122e1624c8b8495b7075456d86ab156935be1c285b70b9d2e162b784d491d315bc36b48318a86309201ac6d70ac62022019c17502ee1b5a018c0130022005401888e9006620c45c28d6f0c4a203c041880a80670bcc0124031802a004c0088863006200d401985df0c7e221a018c033002a004c008803106560b5441888630662202a6bac1a50b5535be01a80330bb935a615a84970fdd358e221847a9ab3164422284789aaf0e0c53f4ac987222b245fb4b85806a00cc5c24d4d820e382269cc5390d9934a624985390961345e36e8b80804b00944624d0f8ec2076a684c44d0bd933de3b3820699cf07447354cd98aea0edc2694cc187161bda65fc6d716ca1ca2658c56118590f7e06e84910f460b243c2878d16e62db41ef4ca58c560c4a3fcc0dd0ff22fea615c49317f615bc615479182621e441714ca183fe0eec6824adb83aa2b6a64fcdaf0d95320e33882170c0123663a1847691a3112c29548cd86a60b840c086d69183192c6f688bd884a1b22455c0b90285229619b8e9a82070d4c08182e08f571adc61784d68e9f0cf437e87aa804b0044009801510c6230445e88d9004a22e43a7830511d11d3e45e802511720d2c15888ab114a1adc43a8873168a1e7c5838a790daa24145b282e105be346c0c0808d0ef61d3a44fc54b0d911d3e158834b1da200c400a8013002200cc16a83010656203c19181f7047d00962c18015002600443a7883506620d2c15888ab114a009444386b710ea21cc5a28b790f3e2c1c5938ed10daa24145b28e451c4a10a46468eaa8e9f0cc41a582b1002a004c008889f09e613fc28688d1119a20bc08380dd0e9d227e15e801500260044186880f01060ac459f8331006a00c400a80130022227c261886891b3230445e834b002a004c00888d9190620c476088089907230445e834b056222ac4528031002a004c012801100660c1416a883506561adc43a8873168a1e7c5838a790d9a3b3c76883231a322d9416f85470e2609e438f4c7d8f360b8a636c1070e2a30b2611c493184531ae2b38e6298c7042c26a4c358dfa1eac19d4c2381ba0ec25a8c1ff16a21ad2610c34f1a2d2ea63338ba897cb107c2108c2497b305740ac8c1e976f199c2b486d2870f15d41c34bb58ac231425d3c331110d2e8e1a88d1b0da9170e5a285c30d9112b625682ca971319c472045c396221fbc2e184ae970f075460d4b858ca6177a58bc5ff15db181433c821695d716d40ff89350f261e5c41c8705179e211c2e5822b07de17bc31f829308ce31b256fc5b70b721bba56dc391156a0b2c3548e54959733046f64ac98d5212ca561ce730595227e30e889f11b92a562ff8a918c0a19f410b4a7d892203746108c2c8d131a24116492d8722)) (q (ReplayFast.packedGroup 6 0x1b2434285230da61b5c20c88e2837724e476089510376023c048809312b906ee4ba84930a721adc620887510f621cc06e8b11168a1c144a084af1a721b241bf838d0706097c2ef8a8f0392079c49e804b045206ec0dc875891c7097c0bd844b11c53b0e0e482289d8318fc4ba8091011e024c4ae8ebf8a7231d264ec66914d904362488b7309a6135458388f1014622a42da83710da61b5c334866702fe29b471e8c9d0202043275cc39116013ac679584789d5b1fa423c4d478c82351a74cc5390d9138d6423889b1829370e2a183911a8f172c54e888d0d9130fe41c87fe973313cc38148b18fde1cae3c98a9a899f07fc186893c888f0aac4a4431b8932351c47441f5875e2f5a0a5c7d512a21aec43e87bb029630fc72e414b829622c407e831b12d2111c307893d0d7621cc43d8bcf0e0a133c304896d0faa254447880af015a028c048808f1152024c39580cf016e04e449c810500962e6425f8dc30ece324437b8ea903ea036406e871f1b42255414b85a3098e1c4c1bf84711be5370e35d88731732370a395c6bb10e630fc0a588b1063625a4223860f127a1aec43a8b79099e17044788091011e22a40498dc319223aa470186f70e561274060875883eb0a540fa822a9c070ab475f4dc38faa254418d89690296111c304896d097e2c1c267860f127a22c447880a30d7621ec3828dc3020a012c3808669052a1b6413f822a9b87251449c8c6985ee2532267c31b12d2052c223860912da183c49e88b101fa1f544a888f1015e02b405188a9020e042c08489390d7604e443a8873019e2de45838b73099e30fc72e84bf186629ba61fc5a3187d30ce1a886690db1133e048808f01260acc4a683031d7e3aa225fcb0716b5111e45880fd015e02b4048808f01262594359887516f2370c3568447020e24e44a6813906060c2c0678c331d51111e4588dc3099e126c24e86ad0d520c6c4b4814b12ca1acc4398b070b4630fc3ea887510722544588887b179e31a44aa86d70da60a0c0bf8b790122023c049894517963aa471a84470cce0f944b6837f0c2a12fc701893c9c6b23c405188a914da1bcc0e785cf06fe231406784be9b870c6c4b489650d6621cc58385a3187e1f5443a895111622dcc36b86d3050619840bf8b7911e2028c048808f1152024c66c84d314da1c041d783b3193a25145e586071d52083c10e893d0dee075405b82af0595327647888a902120b6c71a4c6981fa02bc0568491072212cc63480cf128204e449c8107192325145e5c2ed1299052e3ea8951063625a445886b710e62c1c5b9887b179e1c1443a8b110992024c0a589650b4630fc64889550da619842ff8bcb07a9324607e88f1015e02b405188a909220e4426984af09660ebc1d980cf02b63a5409c8939020e04ac4a283ef084218140f9820f127a29fc114414b8faa0c6c4b486b710e62c1c5b985a3187e1b4c330814b1cd2132404983d50bfd052e0a58954990f0dfc2ec4c69815e02b424884b3019e037464e4c3983e618125e6c37f179a1b22458c091011e024c5bf88b095b312644ae48b1970a25723eac31b12d223c405980ad11520f6c56c89650b4630fc634861b0c261acc49e896d10ea21cc41c8b731162136426a87d5075e1aa424e849b0cce0ffc1e1837f0f92173c0e686f291630c6c56c8c690d6621cc5b98b0710ea2de4588883901fa25a4309896d0c3624f42d18c3f12ca23c405980af015a028c048808f1152024c64889390272033c61c894502160424643837f11620ffc1d784d309221b4c4aa86690cce03cc5368ea9118a1bca643c0cf0122023c0498c87096625540798dc31d5130e605680af0272033c30d893d01660244047809318720bc41ff8ea906fe370e0ea8e9a992303f44b485a3187e259405980ad020e04140808945187232441ff4c398bf630e41754c918c2625b41bf86d311e2028c45486690cce29b471e85cb0c8225d2643c8f1014622a4354849b0da6173c3348667039a29ba634c31b15b2168c61f896512d223c405980b1015a028c4548071080a101c1d7837706fe0eb435b887510e620e45bc8b0716e6134c26c86a90d5a127424d80fd0da61b5c3308349050605fc634893912522514175820f127a172c2e7863f039a1a84379896d0cce29b2634c0af015a024404780930272033c0798ea905960754634893c987f02cc057855f0aca16ac4b04ad9863625a405980ad0c1a2b64202840712aa0ebc1bf8b7f092202cc05784d30abe15944b085ab0a5a2c5218dc0b3015a2e64359887b10e6211c5838b730636317c4a88c3f12aa124426983af080a187c385896c98bf2dcc58388f1016602c405188a907762fcc26c8e730d52127424d86610cc619ac36b85f112da05fc3298d9f190e1a8218dc96506363a6429689611b8625d261fc5e30992324430f83a512da30fc3318e729733023c04880930ddb15bc4ae431b92ca3a644b0856512ca3a644b086b310e62dcc43d884710ea2de458888390992024c04785b50bc6028c04888a90d623ae449c8eb10636130406780f31d521bb44628ec1077a0eec1df8c3f12a20dfc64885cf03aa24f417d8b99154a2512376c6b310e62dcc43a88390b6a02cc05884d916ea30fc330866306fe317c4b6431b8b6a0c6c2e78ead12c216d42f184c9039e075449e8ec107762544648862d0616) (q (ReplayFast.packedGroup 6 0x3aa44a2893d12720dfc1d789750faa24a461f8dec82a702bc4b088f10146133c4b489750faa150c364888b110a223c41d87f5160e20b455c895118b625642b28b95182a307c2c58e1918d60a0c78d815295730e4468684ae899f32ac4a68091011e024c18282f9061a0c3c7548945127a24e415481d5099e315c55c8aa0995716d44a680af12c202cc05886610cc625b44ba86df0d461a9431f86291b86254264dc5430d9131561c98b14986710a42118590954316d42f747d58c8225b43088c9a8f2b191438941f583ea134a381c6690d251bb631f8aa0837712642b78bf2815f1c0c4a686e112e2168c0dd8955016602bc3598873160e1bb44ac84e90b56157c3ca87d4908b14fc29e8a828fab1c0c4a686e312da1b844b886b310e62c1c05785a3016606ec4aa86ed12b213a42d5855f0da61b5c3348667011e0244049895d10ea2d143ea834f12911f564ba8703129a1b8c4b688f1014622a438f87d5110d1bb6048808f01261bb4422488791e2028c3d9484583762554381894d0dc225c40a5850112721b8c4b689750d6621cc5b98b0710ea2d1447880a30122023c45480930da61b5c25f866912ba12645e68c2d0e3e02343da83550fab3c747738e748e0706ec4aa870309d202cc05785a3108a16ba0ddc1bb0122023c049849312b906ee0dd8c330a1a25c43598875162206ec619850d12e213d44ac89750d6621cc43b8b0710ea2d143ea8c550a5a1534443896d195634b44a44de58dae371e0bf84d49a5b22a40518a8311e235dc79f86d70aee29b2655cf1d1291221e4ba894d037630cc28689710a162544359887316e62c1c27a8959094a02cc05880af0dc634b42af86d717e60d244b4836319560cac4434c55837630cc286897109ea25644a689751b8e15d42bb8de512da1b8c35980b3016202bc43a8873168a2c1c36486cd0c7e0cac3518c5506c537960dd850d12e213d44ac87d512ea23c405188a90d6621d44398b45160e1b24366825f17b21c4c38f8f3f1291371e4ba81bb1866142c4a884f512b214344b887d511e2028c4548dc712da1acc1c3887510e62d145838b730d921b3436986d709aa097c5ec866902fe2a126e3c1bb0a1a25c44a689750dc61acc05880af10ea21cc5a28b070d9a2fd436b4c338faa25340dd8975016602bc048808f01261c0c37086e312e225b42d182f70b5625142af895d0a7223c40518091011e22a404983030d6a3aa443a887305522d143f28b0714f2233436688a50a461b4c61983391b8d1f564ba854b1bca1b2444588850fea1ee44ba854b037602cc0578091011e024c3ea89590b4613d42d5855f12ba124c2918419095d1f564a681bb12ea124444989510a161f5438186e112e137964ba854b129a06ec323842712da1b8c381850d09ea25c44ac8ca789222c5264cc54d0d99224e2a5838d095d0f7e3298964857719c435241e78b860e5a0ddc1e70e0606ec2488939099225d425288f1016602c405780a311520f7c4b685a30b5e157c64c86d70da6198414186a30d4a18fc65389710a2e324c30988930c5a187c43a887312d224f44b28839168a1fbc5b988771836362463086c9179a30b426a81cd1eae023408082ba994f06ec49c88f1014622a4284861d0c5618444a88965127a25a46f383bb11921f3a64cc1bb016602bc0f385a30b5e157c1ef896d0e06124444c8b9116ce134c1d78c930a1225445f98969192b18445eb4c938d6625c262ac34919310f7e1ef894118aa25321efc939037612444ba83df12e21acc4398b73179a21dc5838875168a2c440f388f1016602bc05188a917f62294296854d0a962a0c2d78a6d0abe19a43694c55927206ec24883df12e21acc43981e7016602bc62a855f0b4616ba62acb73185a0bb44a243df8d0206ec0f38703127202cc05785a30a1216bc4a8855f129a0c1424880b1015e024404780931d522e644a28107185a0aa440383df0f360cac6538a9a9733024c048808f1d520bf4044894883cf32544a681e70d65236633483510da9079e4398b73160e21ec4308875168a1ac44ba81e70a9615340dd849112721324252858311e2028c45486e312da052c43b851707b62e643348bcd14da1c7c54187e70c92236436582570d292f36082857709a92e664398b0710f6218443a8b4512ea160c36985771732192436582570d192e664398b0710f6218447880a3115201ac54187ed14da236473b869295cb1144728487796e62c1c572468983c60b520f3c1e710ed0db633686d483cf079c3598c9483cf06ec2488939099225d425280a3115221d443d8b11168a1c145e78847096212bc5fd86cd0d92036c1bf84271282097c31f864100d625943e285df0bb207240f3893d06da0f6c34483bb12d2182c4b8851702951a26025868907d90db64b28951072e18341b6836718a906ee4ac81bb12e2324c5cc4a8f9132225c3fa8b45179a12ba471cba11a5106ee49c81bb12ca2c945a28b11107225342d18975016602c40578a8f12a2238c359863f0c8221cc4b68b070dc616bc6f286a2951f25d42d18959015e0244047809309e2394c4b6895d0c823a62471c39117ee2b2436586c90ba216dc2dc854b04b62a3a0ddc9390b4625644ba88f1016602bc0518091011e22a404981bb09e216ac2af895d0a72124c35b8c4110ea21cc06d8b11168a1f9458384af1a72) (ReplayFast.packedGroup 6 0x4fe33f897480db02b44b2860b0b4601b43db81e3027e1af4662467f815e25844b6847501e601c41ed82bb0752028c2d18091011e024c4ae857f0a6623b44ac8c151716384215dcbd1015e2584056896501e60e7c4aa80a306fe0244047809305761b7c4b6897508ea150c4ae84930ee61cb215dc021015a259405180f3012201bc04982bb0e0619fc30585db060a0c340f5470386f20084048806f049618f215dc0ad12ca02cc05887fc814725d44b880ad12ca1c0c4b68baf12d202bc4b086b310fa20b44398b0710ea2d1439788f10146024404788a901260aec369866d12ba14cc366858b04be00cc23442bb815e2584048808f01260aea396c5630a661622381cb9912e11b6606882ca8a2339dc38143df99d6257209fc093004207041ea860481e703cc08bc0ad12ca2f442ec40f3815a259408b895901e625c430e86250c1625b449e8969077602bc4b0847511e2028c45485650cc639cc412885b0f9e37f42c786930d160fb41f28295052e109c0258221150617cc746884702ea226c36c40f3815e258408b895907b602b44b28091011e024c35883df0c1e052c28885190b4603cc754813f129103ce07984c487bf02bc4b08969022e256405689650d6621ec43988470aca317a08bc72d12da02b44b2861d0c1225a4310893d022e25041ef830312990f7e056896507be177c0e489711272012c56981ff1921045e396896d07be02b44b2861d0c12188454f8945057a316c4b886b910fa2db44398b07127a0f6c056896500de024c2ef81eb004207041eb8c65022e0bac2738349167531964aa80af07b624e428d80dd0096319262dc5a3015a2594037806d0bbe12f426281eb09de313e00e80f6953f02b44b2896d0c3a25c435c887516f20f7c2d182a9189e25542ef8a9f0989313e056896512da18744b880af12c225d4774894887bf02b41ef472d815a25945cc89710c4a182c627889918b61cb259ec04b167a315a62dc96918b6198c53a8948989f2e644b880ad12ca1894396876f189e316e1798944989f02b44b2860b12d2189449e81ff061224e402582290392177c5e8c9750c7e1cba5cccbd1173202bc4b084750122023c04989750c8e19244ae8563015e258444c8bb7105223c405188a9195a163c3698a83006632725ccc72f12e92cc62a18c7491030cc464f472f8e5e2204627897095b315a45d64ab986621b2a476ccc501962aba443c25b04ae0892397c72f12e2220605789610122023c049895d0a6631d23c7c1f30f1d1cd663e884a8e5f2534182872d815e001c4a445878b6a370a283c0b701c503ee00e80fa888f20e45bc858683370aa417141538722150c6a3410f8b7206bc2e640ad8126024404788811d5202bc283815310e62c1c43d884710ea2d140498091011e220475480af12c2253447880a311522524610810f015a25d46ec810d0e3d02b64a680af12c2054c4398b071292043c056893910ea2de40498091011e22047548bff18420aac10d8a790f3e23c4051819b128a0d2c4828a7505c224d42b18d1b14da1c043a4876702f238820cdc2f51299043e05789610ad2241417a8944821b19b436a827f154103a60eb8257058d02b64a680930122023c4408ea9015a03a42238955024e054c43e882d10e629e4583887516f220e4057896111e2028c4548c69128a3464185893d03aa0b2c06f80d709561fbc71e87350ea2043c0cd823b16fa29b2074c95502a621cc5b98b070126024404788811d5202bc4b08565092238245ca86d310ee03a416d817f05060aac44340e9892202bc4b0856502a621cc5b98b0710ea2c440498091011e220475488f101462e5436987ef0b6a043474340ad815e258407484ef12b21594056897102a621cc5b9850512a23974252812710fa20b453c887516f2024c048808f11023aa44a688f1014622a418582f7127a25140ea82a9088a0b2c0ac8e9501c61cb439786ef03ee0b7c1a883531d1903a60a9887516f2024c048808f11023aa44a685a305ee2514154830b01d224f2440c0ad12e22c944ba80af12c20244047809318b62d144a68975015e2584364864b0c9a054c439887d160e29e44168e1905da25144a480af12c2346447880a311523b3c53a82b10e26346c38f42bb8ac625720a9cc93015b02b40a989550b4625342e0806d00e20aec44046bd861e03da283c55b12910aee4a6830502a6255427689590a0e24e455c80ad12a22534048808f01263aa447683af0d7a0c3449e81d500960aec5cc8945020e0aa43ea81f30d8618123eacb3105c51af60a9895509da25640568951129a02bc4b086df0d7a25d44b685ff0faa198468348ed82a625542768959015e25842b28ab9015a25444a68091011e024c56c86df12ea25b43ea88ed18b714cc4ae4ad982a625542768959015e25842b2850712722ae40568951129a0c3449e804b057625b45cc8475128a0fb473e8928857702cc058861105752ae6056815312aa25342e089690b6a0c1455c808f12d2256405789610aca25441dd809301223aa42238ad9187530fe1548a9a91032204260830f060a03da440c01f11012ae62d1806d00e23314735830f060a0eac267c01f01ed02b60a98955129a02b44b48e910dbe332c65b40ad82a62554281894d015e258405980ad0122023c0498c5b0c2e256418282f9061a0c3c20384050aca)))) (q (q (ReplayFast.packedGroup 6 0x3da655c89be9ecf12442684f65834a394a7b1c331064d3d8627180cb12292f7e51d8a5f17e62872410cbdf10413d761a589d09eb719e414f8ec69eaf27dc1a589e09ea707544e44f518c3a18a41d54f3d93ea2c9c4e34f39945a124451d4f2f93ce02244dc4f2b82d205ac16a4f2993d2041c4be4f1b866226d278bc64114053b564fa8ed513593c56217837907513c464fb89af010627226a1c9d31a862682784ccb705a93c0e4fa89c705560c9277bc9e9011226ea775c0eb01993a0e74188ae9dcf1f8c4d94b7196e237ca1fac3f51dc30ddc1ea4edd802e008a76dc1e104dd328652d89ab143227744c78ca1146d3a4636b86d51d1a198c7484ed58106271a763c6e30d453b1600389f695df0aac577423d847a1aca760ca29092228da5cccb9913493ac64f4849113cd39ce7398a249d47150c2574e95947615945284e879d0e28ca748ca4b0aca28d2746ca370aca2932743c565149139ce2a18a489cdb0aa416f4e678a8628026f1c43307511026204875906a2378a6cecd9d1025396e52f853914810d1e03a8077068d2ba65748aa08e4b1b8c3924e51886610e42d94e45984a12bc2498a2e9bff13f46ff4e3b8c1e38c60ef8aaa9c4313bc74f4e118c1e180269dc13d1a750a3e14782169bff183421e49019326298c4808a5092b313ac4ac40f78986235407b4d2d94fe130469680f6868703744f183431415379e32086c89bb30f443034dd5891616ca6ddc11f1b75370e65784eb08b223d26ddc67d0cf609a26cfc6770cf209a26cdc6a50d3a099c15247618ec21c5a6c2c3d107a6005c023486b8036005c00c886a9ac70fac6b183ee9a9f01e41d384bc9a5b01d40b0848b0b5534865a28cf29a1b2bcc1124ce580962b4a665c45707a9156642a8c570ab2150c2a2854103ae1d3a664c287054d331e24887aa996f0d0419f807899571b7c6654c9d89da137a0c4c5b3031216a2649c1df0bb932462aa8c64991f18046c28604990318fc6084c7183c6177a635c875168a0cc41558e45164d211643a8873168a2c1c79f884518d6199c2b886d298d70d3c78e8ee70e3e39d2422c873160e3cfc43a8b451e3a1b5c5b285730e3e29b44228e748493092400c469b8d3616b23ecc6d516ca1f62036c06d1ccd31a60368e6c802301b4008484180da210239bc06d0e6d00660368018802f01b400b401b80da006a5d9c06d176531960368d20955b01b4556405580da015202bc06d00ad01e6036807898bf097c61a4c5b8922299a623c495092e29c2611c1d71566097c1634bdd91d2291a5e8c26b05a92f2e036801b19912f2655b8a79180e2ebe35582e29733275c0ff8a4a886b16b42d8843509152e2e36e8cca96772c8c4744acd80da006c7514a9f99ca1a2a549c0cb024129fe03685530aaa01e253ecc47154125d60368019002e006c405443d80da0e9473785d90bba235421e826b00f125c622e837b082525b630d8acc92d305840d549658c1218024b0c60d0c0125661e584de92ab0a8c67449518dc62f9a455c5290a4605f4455494d8c5a1a9a4a4c11b012925162a185651526124444c8897113a1fd45c88b45105a309460f84d30d921b34708839302b20efc3268eb092831a9434f84670c7e3b5249ec89714e91c561a582b10e290b9e1a582b105cd24e624585a891e3001c4d948ed835a27122cfc06d0b3e069c69086a291cb03140a148a989e6137a44ac2150c0121fe2bb86d702fe136a42dc6110c01209658387b90dae1b4c291828308961f62410c9b3056226c23fec87f0d911f8e4f781d513311ede47289968f5f27cc32089ee8f0f279c06e897c84d301b400b82688ee716d42e5475f8f0e366c511472f822a1382381c06d0032006c00b886285230a4404846bd823e1382048c06d0121077603081dc8d330ac45e4467f8d52353a088c2bd0221020e10d80828687124c1a1455b857a156a2acc2a914f9155e2ab80750ab1077601d81dc8b4702ac34c451589263ca220dc3390f5d044610d8110881700ac53f43df8056102a1d8c03f0fc50d0e15583b081130af404442bb807a367a131c2ab1845094e0538c808497237c6dd41c38cba106a0a5c6791cb504fe0558252822f00fc1a140f3851638c2059c1c304c502c60368019002e006c41040af80da331a056cbdd012701b400b801b00322252048c0191bfd023e5168e3b147501be3a287fa80db024c048808f00de3aa4056896500da25440588971191e2554311894d015e258417c830f128a24e415480dd12ea1cbc2a1863f0bb617640e4837f1baa315a058c06d12a202b44b280b1127a189c079895517a202ca079c975015e25842a180930122023c0378c711d5102ce0368951015a2e944b240b180de086c35880af0ebe2522051c3a5098901be4a6830500de02b44b2806d12a2183430f8971011e024404980af12c225a44b6866307bd01be4b8894d00da25440568965015e01bc4ac814b022e0e94181851480df02b44b28bd10bb6078c390893d01222f2c4a282170d7221cc53c806f12d207fc4a48071869624d2037c06d159a2542036c94d17a2028c0568965016602c4036861d0dbe1a9a036c093012201b44b4896d0cc602bc4b08475011e25744ba85630da62274416872c80db03cc03883db05760ea405689650146024403780930c16176c036801d027e092c33084130c79) (q (ReplayFast.packedGroup 6 0x2b633d80ac88bb117c22e85fea0cf18042318604a0b341644c9506591322e446a6c9fd139a35344bf50638cc63132830ccf10dad407e51d8a2d14b228744e489af203e264a82fc26b03dd41760108da6a0b727bc4f889f3035a27da071c0e3146941664c6898f035a262a82bc5dd04d6176282acf6d13b5414e0f482d491db270c4e488ed1381414646d892312c62a12827c0470086139a826c9c913c20aa44e48c571325412e353869d05120a92707ce0f1405412606e8134891b101420184330919411e3458475140141164e68d5313c5379e6f38a5ea087012c06e87908c5f13dc31786c4989b313436a4daf9b5e1b32820ce3317f115661548491185a1ffc5bc85588a270c3c2894cc18fea1d6c25782b50566330281fc2b50ded2dee2488b7a9fef3fdc5134ce38cba338a039c07303d22ab281ec70d0e26013c0e8822ca0770dfc81cc61d1ce140de1bf8e70a06b00fc01d803d1031038e0718a329edb3db44f04d498562352247ec10711f940ce1fd85d8a06305e466e4e679cce1b22817c6e3053e194c33a869ea05b0c340444bd38dba18a42438bd30d4e176c00c8265046a07aa5e9c6dd0c52121c5e9502b8b6a280a7e1cbb9120920ce00b801b003220ca21bc43709193d8e24d83bd187539d606f85450961399606f84b09c7f19140eb8ab29c17124c7054e3b9e3a39d26aec5830ab52cbe6ae8b2e9c1700a473244799aba11e2234cd5d08d121b6727886c8b47393c2d14cdf9e82382a33fc03f0cfd2ec67278cde897f15d425f43bf877e2ec25e4c0a91f8522ce0ff8bc881070af404145a1803622ca2cfc5a10b3d370e0108e3a87970f2c6e148818556220238ec5bd0e391cde1558f62842b085439b40f9897603e21bcc3791c7d01b6136806c9d8305c40a24d839d8228dc4c78e8d1b053e267c489da98131274604502983c62aaa813cb411415409615883310f45408e2d885a902ca06140d550218cae1a9a80fc49100613fd61dd8ff4a03b16d43c9879718921fbc42388990936127460e8b9b19aa29c27fcca5114923fe4525415382a61aa465a4ff79fee2892707c9f91c1e25fa80dc5b50722405a80cc00713e1405e71984aea02b189404450138cc6298a808c66314a937d60f48df49feb07fc7fa4edd80323b72807c30514152a7e54f86c8a003005c8004c4b98960b927facc01020e3fd44034aeb87222baa806c1c1008924c649889a095d7012c1a58aeaa017222c3655009803e04827aecf5d13cd2ca65948c1e954b2a945cd500783d2177a802c9fb136a315c4bf4fdb884a3f6a801c9c10b6a270a7bbc947186922ce00b80191166204a6f3ca5b14a63ddc6f34fef93ce3ef449a89d092eb3aa4198897492cf259c7f7894ea003006400d88128227044c0214fff892227f210cc28b038a08626c3cd551b0d323636b8b6519193ff62da8c1a9ff70b0c2e74ff9835a29327fbca29035a28b2071ca37035a28ea05ec0bd01c538061508eda83230644700459f853e19d42cf4ff58f360b92266c01b0999373e41c8b791b9e1fba7f0c70f1fc13fce161823c9fe327b415589be9fdf02ac052895707760fb27f6c1cf1cc13fae60686a911253fa616184b29fcf151c32586c8980b12dc25780df18093c3e3268f0e9fcb1b2455c8f929fc727b459389be9fc301341f74fdf8066163223cc06b15061fb423c4c1d8cd60efc2f6447994da11e460e4a699b1219345344fdd8c963f54534ca6919353b6e1238eda959b005c56640c1818204ba13ace270daa09d413f8224954307f43368aa09fb710a42e548bd968a20e432588bd0ee53f6601f803d0be1326619c8c989faf15345ec86cc9fab0e4c32585ca9fa7121c27885a89fa31f141ca4fcf93e629d44ee4fcd8a9a152c3894c7b957226d2376cb79168a2ae43768abc85bb0eec16e8c7a90cf0bb44334fc9856211020c0c6ff0fda3f220bbc18102ed3f2e19882ab0645207e2de881e96c707f45b1417782ee04ca7e4c3eb07da107c23d4fc788523aaa7e2cbbb0da92f2e00b8bca9f871c7c3be829a8e3b072c15681f90e393f0629380789f7f288c23a8a0c9f7b267c0ff89d09f7716d41f34fb99356298c52a89f3138a075400a4fb794061b243208a069f6b1afc1b14fb393ae150c4e8469b8d3616aa7d8c9b903aa267a7d7c10703353eb653c819a9ea73d4c4d74f9d9f3a28a2381c097013202543814fab83fe266a7d2c82113ee297c53189af13c23d5c0ff86631f493ea604489c5138626544d881ff0cc63e9e1a58fa5989a29d27d1c6630be53e864ca8c5313613e7e65089c49eef3ddc5134f7f9efe28ea7ceca630a8629327bbcf7714bd3e6e3668f1b9e36278a66dccdb13c53a7e04489b48a03140474f4f9988c20f5a57acaf51be53e5e4b485ac9f2b27cc04489c49f2727dc4f6854313cd3dce7b986d29f2327b42b289e89f1f1b4c709ce13140d3e3601e85f29f170c8c0bd81449f1328d4616898c9f0f1a4c12c868a9cc30c9c73083249f0b2b8445b4f83939e2fcc4ed4f8181ba08f27bfca310a86287a0ecc76103b13df611e815b16293dee15889de9ef3032c0214f778a86292a7bac9ef14ea27627b9cd9d0cc6277448289f29b3b27c448289da8e07005c38180b1003236727b8ca3b145a27243b889929edf190455c4f6d93b206b44ee4f6b940a280c50581ad140d) (ReplayFast.packedGroup 6 0xc0417a830b03923aa472a882f21530aa462b47df815e006400b801b0fbe0c14754830d0112202a391c4990ade1c8a83bc4991011402e6aa880a9fff157c4824045802e006400d80449e6b006c00b801912291f7e057830d0fbe0c147544d7d83fe0aa40839077187b30f40cd4c958a062daa3efcfff1caa006400d801710160d2c3ef8f35061e21ac4178c3f020e1e643dd8d7c97a718743f947df8032006c00b880b008e325400c801b002e21a47ff8e5506962b3415482bd0dbe02c40ff895d05be124c3c98d550b6a400430e86530d8a11742ed8bd30fbe1a9a7ffc2f9015d3cd6276891491f3120447c43ff890e0ffa779c2ed10c93a3e30686029c83042416d8f3483eb0c1c0fa4e0b861a282a2aec4f1079e13920b5c16b0ab9137626e818f08bd367e70586d29a4b0bcc0fa4a91952235fa2d4cbd51c8204546cf41e78d5a0b220d5c5a90b6205940d540e1968a2c442498d390d9212bc12f8159084e1c4c37e806b0e661f144298e8f03ce03841608d250fdd079e00580bb03cd3a3e5888493095e109c1c8864e9c6b198c1f385650d521c8a1f3ce3507cd39f62cc900a99db0bcc308830507aa28047478cec962f2c5c4424ced939a19c4300890903e62264624829113c5332e2b289fc962f2c1c4844b138a66282a0fac1f507aa1d7c08d861106120c144bf8a03133627ec4ff849317ae0ebc1e789f900960e4458941f5860a07d47ff89fa83eb0f54308830513fa28044868565172a22645c881f495db15bc77943d58c222cac36e82f3060e0f540108b17075e1b1427f85090612046c18286710c0207cc10b82870d3e18fc4e6818b121a332c4fd8aed217a222c3cc87bb13fa135c74c88e0999728744c989af13c228b451d907d0096300473e83ea87ab184436e8307060a2cac3628509192a0f54665809f19d9062e0c590a9143d243648689e2a17b24d479482e4a1772384517509d9a5212cc83eca1d07222962775c5391f8933b633b8d9a8237046c0f18df6831742a4676411b8236184418382f303160ddc81c4cd39416320e29c89fa95db31245c8829112fa27a47588c008523243449a418b95da427208dc611008a0c1c0c5809b02363bac08c8c828237062c04e811b0c2201cc5d980790bb20e8c1ea8bd68317046c3088045060e01cc182829120fa062c5d980790bb20e8c7708cd3013e0a9283ec60120ce19e400b4291a13a19dc845418b8c2201d418385fd05e6085c04f828d0826194c31e411b8c2201145e0811b0316117c00b8291079e0a1c32986a10d3e1b745f5418b860e026c83e411b8c22011430086050cf2361408d904b1dd62ecc0c54eeb828e3baa825c57d09e613820c5c611079e2f041838073060a2fac82586c1031542e60378134a0fb0bcc10b418b9be22f040f182d3008a062c22f8017079e19e4143907c8317046c0c584e0a16b03dc2fa809d1525199680986d2877307fc1dc86650be542ce44089e2a1631b24366841d029e317a59bd0b50abe2abc07e90b11f3614b466280cf166d41164eb856313a92cde8228b37216542c6858888aa16b13b485a80cf098214b45dc50b78552273285ac90911321e2450590b3904226d4164833113c5032e0658a92a163312482247a58a5a39aa07bc4ed0f4a2aba065c09d031e17d464e401f898603dc065801f155e3e6427147958c861e52857c585156942b6107896ca1570ed41dc8a6e96d71b7c5b5436786ce0f023afc75f148e29442978a2c9a4b2b7c3274cbd93d2272c4f689b31a4a25f21e1c6ff0f9a124470484d3197a002c1e1440187920e7420050a989261244517422f845e181236cc2af0db134ae30685d885131a9c2ec809f051242a434e46a78bb234ac35390a987f62faa2b3c4e1022a3f3215ac6ad056a0acc26b856707612ee64848bb91f35429e4e58ab9136132c624c8cb0a14b27d444089c6a14727ac2b189eca14307cc301417582ea05cc1705091a12228aa76ec01b1db9427e0a28e608e43183c390489f8c8e227a5dfcbbf05bd427630485fea0d727cc4f789f71f2629aa7e6c01720d5399e73389fa9c773c747e68e3a838b071410b509b83fe08aa84ac7170e261bdc84a8109047542661548c5aa12f083c70850958e3e1bbc08488dca1270e4411e509194360e4452b508f8562170a846c54314d5318e55681e500f1159e2b38c62a117182c22f4c1f8c32395a094c543092221d4439887d16ce2c445b9882d195a307c7798e091e6616242c5844302e604a412950798c3641e27dfcfbf14514226150869e9e7724fc79d893a97a301b45e84b9d94b22e7452f4faf9476264c4e48faf13c1324e3138c92a0af183482b5087832e11b2842c425083e1622841c3c906f90a1614280b2a10317241f2507f8e3e3c7a7b1c5bb1ec541f65f586a0984f119c6134aa98d662aa43b95053996e414a83dca5913922e1c4d74f699ed227b283cc20d0c052b463118ad0a0ef1cd41dd86a918011cd61dd81ff020e1cd46034e578cfa395a83ac3d508bd11765558da703d601dc1d4437b88ba0dec22f4d4d9a9a27ea5f4cbe9003131e663c86d2a0e7118423285fe850f0a2414386008b37166c2ce86c4851b0a2c1468600a0e329544c789ab00622862837c30f0a121014836c30d00a9011602280470c0941ae00d8019209d41a64e082a913b1117e30282910bfd))) (q (ReplayFast.packedGroup 6 0x3f1e2de87ef037217c238ac1ff189912362c590870b11116e08387151859006e00d84de87f713dc3118c59079e34cc22d848c87e7008481442658ac62e32117c61d1be234ac5c0880f07f60fcc353869d0c0a08bc13285f903d50a261448265054903ae07580949bc70fc46f14ee183e619ca647c377152119d627f8ac086f3140c21e40e5826604d405b80e4850b1a7434f847f06f20a1431e4673a0ce18146478ee120b917e6010801d201a17e42ed45138ce619d400b42eb8a262b520c3c187030a0baa7afcf5f0d913f0e2da85b9040d34be4c789dd146e041c41743898de60e2454147dd85621f7449a467b8cf634ba7dfc3d320e6327279bca19143a28540d68a16858720ec3fa875b156a0b0c25a4f358cc63922798c2a920813bce2b18c769dbb13fc6a784c11cd203b607680949d5315ac83f46658cca297a6abca2314423efc39648e391c63a62449c4931a5212bc44980db01a6355a736c66d069a1b5272ac5331ebe33ca720c9710c7936c62dd8db099270e946494d758afa35d2490c2111242180271cc3d11c3f137c2bd84dd89c6137426f4d4f94fe353a6fcc0170afa13840c285aa9adb21046aec5db0bb207a41d38078991b03d42aa84c0990b19f476f4c6b8c1a2f2e839845e974f158c7e14b9393ee29444f08b578ac62412599ca490ac628fa11bce4f11b508be11b822e963319ec470c67d002d146e2b78a3a812f139c27083cf0a35025604a809681332dcc58388e911c2135a04bc099012e005a567c6c90ade3f0a32ac87510e62d1458386c917ba28ea216c67100ee1954350842d159e18f2586c655090a1a72567c0f315e1083e107861515e12b3606e81d50552315c5868ada94ef143468b49758cf219dc00b495d8b5e16b4243851680230044273495589d2137a48ac3cd123121ae4c289a1141e287c0188a3290d331e4532486793d20ac44e943a1897a13041d080f500f104f64f186b7027a281c4a5890b1186282c42289fe827b1a044e6894b1216278c48682b1027a2cb42f18671052207cc30086150d6a266c43981fb160e23343ec48659666354a2d0c50b00a61682431cf37031120ce07a8188905f23a45678b84827b282c50286b510ea21ec43989ff168a1e7c4238b0714f220bc50188bd021a243450287a1139a252c48588c30dae15cc4f1871f14da0ac41488f0f0e261ddc1008335027a3982417c9cd13c6243450582b116161ad4503844118d6194c4cd8b571369202e0e78009118a0b1c0ac8d6c8fbf00ec01e819b1205169636982830dad106e4e789d113aa276c33188bb12860c3c18289e112f626c429c804b01ba34a43f887f70ff61fd458387050e8a222c36a8b630d9a227c75a841a88e739244e940b18ade2422049c623074a2b4463484070b4a376a01ad02b0eb5008e27683cf0c2e32bc00dc473091900663208cf2802f1f7c0118acd0036006400b880b006a04441a58ea910ce219201ac7df17961acc4398b07006a02c436a86610125204e16582c702b2097c3a740afa10a12ba050c04b030100d6057801b0032005c01a8862808307fc736403580462b343ef8bcb0036006400b86b310e629e40508869101600d4779803783fe01c201ac7df10ea2d147548c9900462b344398b070f3e2de400d8019002e010401b880b12ea04446358c8d0069028600d8019002e028440982b11015204e3ef8bcb00462b34050801b0032005c220834b101520265d6866b089a17ca381c6ab055a0abc37b82bb0e0219b42f740a18036005c00c88650e0612943ef8bcb00462b3435988750f3e2de45a2804101420bb4754900b0d56202c4ba8d5d022231ac5778da3164e2e9c752814d1f8d1c0e00b801900361c0c83b886a8e07006400d8017122a413c274857e85bb21cc53c81ff10f6211c2f786ab05c60b7c0bf85bb0be63c045b9870505ba041c08483b10dde3cc45b144cd9622387a134c529083a1b22048c4990ade34dc64284d28047008c05740358fbe2e4c5e54023804613343ef8bcb002e006c00c86b310e62c1c17a8e5510160d2c01a404786523374128823e808b3864129858a805f14bc2498b188047011443587df179600bc76e82a30036006400b80232002188435c887516f242f443484e91229008e022886b12ba008c41987df1796006c00c8017008e13d4274882f10d20e442498f8106023aa2023c0451e6a21aa017c04510d61f7c5e5801b0032005c3598e3910e62c1c5a68fcc80471f7c5e580190036005c023802f04d2024427884e50abe25b405885a118de008a2d0c4870c5a1012022c01b0032005c022886283df0a8c3168ce8808b20241ed85830fbe2f2c00c801b002e011c04886b310e62c1c02281ef0c36180c33086d30aee15d400d8019002e204c3ef8bcb0d6621cc583887b10c2011c0208037012237e401185a114d61a2c346842108ee39dc53b41ef805e1c0c15186e3090e18b411c9021060207ba022c8090c4e1f7c5e586b310e62c1c02280b112ba15bc3698c6f0cc2255476e40459012189c02248098032006c00b90bf1c8220226fcc6151bf139062b784990fbe2f2c00c801b002e011c02080a1006e0244359887510e62c1c5b9887711d21b4c5c2817f0cc20a0c17a860314da39543078e41102542fe41987df179602c44ae8b7f96fe06ea85ec01b0032005c01780910472) (q (ReplayFast.packedGroup 6 0x1040b0862f1c16196483f830f140a198c4ff89fd19a615bc63b4659861a0bf44da89fb139a25fc4ff89fd19a630aa317c1610082235432983110cb218bc4e48a47145a29444c987c30fe22c1c332cdb30cc918be020863f0ca6058432c830d0ebe1b24447882d0dd6281c3178d57140241744fc4659808218940b08b41062223548154379a09a28b20b0c0410c4a2354420865302c20de418884ed003e0bf407b90770aaa214485a8a930afa32721bcc041062201040b088d510821964329863f0e1643442aa84ff09820bf4067906321663e0c1bc849913751c2e02081610ca618fc831870b14b6290c50c8a37149a06ec6818cf28e1734c438a85d30a6633cc442888f160e20b42c484750e16285a3c3cb1317691c5651e8a4b14261c8c51845d3948629045088e35145d0de64fe8e9d1f1e22645c884d482c318941bc4041868e2fcc38a8a0b0ca6210402083470ba61c5446a865b0c7e1e1c76e887102c11e1e77b87870ade22364de808913d5058600e84ff0aaa214417f8c9d1a5a058422b85ae90e3194c38a88d50c7e157c3c3cf1b19e23e3a2e9c7150ca621041a3863f0dd62b442e98a0713fa384c4fc8d0714011c5617c8040868f23543298f11008223541a38d508d87366425a441b892627aa1a3c8d50ca63cbc32980410c7e0d1c74085391d32222c4468885188a218458386c301121c5420d89988e2b41fc4c7441b8cc6106a361c2ff1319106e16b8f410d1a0a5420d82f91409106e3d080891f8a1b4c0c183550f6a023401f8f8c868f18fc46a80dd11c63e0a020c04117e618fc32988d5208e01041a38623000e0c3c75d43478c460a9e3708de880830a9c82388d510821964329863f068e1b0c868841b011201044f8441b937a390c77589b880831b0c86880410cc641fc4ee8a29148634bc1548e9909e63bea020d0d10dc21b547e28899112e14b46248b45219e3a44279850d1a5e010420d4347854e235432983470d87272452f89e1135e404c38a43478ca60a9c46a863f000e428c36b8899112e226c6248b4510c20d1c4df8a4b13ae01044d2434799e6290c5208dd314210a9e46a865310e2337c71882a7208a21c482388d50ca62d047ae8fcf21910a9e8228cdf10e2411c46a865b10821964329863f06923e941a38e31034e3ed436182a7013e122c49c85b30abe14b48648bbb1ee50d1e7d2832b02d6058c36183470ebe1e1c8644347868e16cc22c85aca08b0c3c8234fa58dc238c63af8007203238c44f64cdfa08e0c3c31188710ca618fc7d2850909ee337a7d2c871208e23547d24fcf90423ea48338ef71366272c4f5853918553e9631186530c7e1b1437080071d7743044f64cdfa18a4322438cbf3208e235442081490cb2194c31f90d11f4a21c4446888510c22c1c7b9904503061b4475d834b1f9e3be445f890719be27b2868c6e10aaa13fc867c1a71575411e32988d5121a384c50289b51336273438ac2a90e293e264ff849313f53e0e4de888113d52fce311837889ab3e247c184d517e6041c4c04edd8aaa3b727fac1e3038d3ef650289fd12fe266c4e68ff513f11b0625789fa8b5f16ac36085ae9d2326bc4cf8e99134523561828fbd1082194c179863f121a433c3758ad1140a174c7488a071136198c430904713f1174e2768dbd0ba62352867c4ff1919433647489fc9d773aec4d250cb83fe04ae624876f045204ac1714fbd8ca618fc1838fbca19327dc52f89af1eae278415890130e29418e5318a3b14be291c3918a1c9f7b0c14179890d1416432472d8fbd0a7227fa7decfbd20c5396e72d8a26a193384c7e250c793ee278451d845b132543163af8d31031643147b98a8f1eb94316748875f177534be6978a42a1872ae464d89b8a1833c448608007139543060038f2f20ce3e4c4d98c9b01ba222c3fa8789096e366485450bf8d6631bc43a88730ad22d145838f3f1d5142f64f289ed1c6a27a267acf3f052a33d2831c9e714523d744e88a270562418a553c49110ed02b60568016916714ac553840c894f1aa436484a70b9504a64398129160e169240fc87b10e60b744238a7916e622cc603810b0d521aac40f8ae51a361c02779c5331de536e615485b51b7120260ff876d0f26210c44b8225119a2a844048bc8a10f20f46f644658c2e11925d5cbab058d421601083d1152141fe1878a06876f0edc76450779b7a0c343754b8f93ae15944e9446588ca2e3a839c3d10bfd41764ff8a0504cb14bc1324e318b06001c7ca89e504ca27aa6eac6251c611e1e41088f1000e1e1c6d74435932628b482e8a1c86bb02740d2857d08690d1e1a3835d02d63752833c979011225f282ec9c9135e00c452c4ca5994a1b12827c99317f228b2815c9fb068725fc4da834313fd38ce3e184931c6540a64f589e712fa1f0c4d94811877620445f94e1b9c3625da810ca53142e270c4d48031131940364d18493133d0aee08282baa017274c24c89d495d728fc50889a3130e27ac51089d515d62902800ca3f1422268c4de8987159a28827e6c9bd092626e2435c86b13753bbe4d989e713de266401889e48d4f26641558994819b033404a4119875e4282021c11900851a463488a3e806b00d450242898d4e0a242ed446589ee185c1e78eef08ca1372728ce511e9924e621a807502ca24e2671c61f19c52e0e3598b8315ad) (ReplayFast.packedGroup 6 0x184436f8c95061a0be46de89e513323b9c4e5882100963ca40f0c7eb0fa904ae18689ef1c86266477382f913962084718897d1c8626cc4fb864109a6099445f8947120e1b245d5888b066e0ce441d87890ba2173416580d102562b7c0f98713083e0e3c54f89e50cc2185c30041c794fe078412381c689a73aec43784d31c862d6a0c4c4ff060a39ac646818908662eea5adc26516b6279c43784ff0d8a18644cc8ad513de345c4f9852d136620847738b7110a239ac067837f05961e2c54e8ded0c8227da5b8cb5b13ce21bc27f826515aa26cc36286191dce20844e589f713d209945ad89e710de13fc362861913322b544f7880f13ca345c4f98583117e251c48387af1cfa278c19b815d061e25f4794804b0faa07dc0fd8c07084a10845b88dec980f2a0c3898eab18122e141c3880714da1e6c081486f93da21bc4fb43b793963ca44f489ed0aca25f445f8947120e26cc4108c07182a226444b889d18922e445a2882d0476136445283b6980f099433085ff0c020ebc0f98cbc83d707040f54b6f8202034c259806f02612d6e4fb853913d52bb617c89b312fa037424884c9094a272c410810713ca099418689991dde2b060258ee10f212a2e370880e87cf15d45ad426584ca278a172ca970d56314a15acbfb15163cd2132ce3115821a0415a82650c460f9c4f382e516820c1418682f91f9e27da172ce3115821a0415a82650c460f9c4f889ed05f20c1418689cb104240a44cc80550fe207fc55b8a7905ca13dc00d8663075e17ca560c26507ce27ac4f388bf128e241c4f98db513ee14e4560812705fe0c3c48480e1112d2b0675d8265158232ac4f14ac193960f9c4f3897d13d627dc29c82651b6a27a442a8b6e89af1b7441a426593c627941f389e713d6124c15a89f104ca27cc30e82f913ee272c29c8ac116820c3c4f48f290776135c3ff8b1120763092560c2b504ca27cc17c83e713d6279c4f6830f12fa0c144d98821005e1ce60e48bd2868f0724854426593e2279413289e907760f9c4f389eb15da27c413289e913d62e4444c8f3484cb27c44f283e713ce0ad413289ed060a13cc186830f13660be44cc897d01ba272c410804b03fe2cf43c881c901fa138c27083470e72177a132c9f107ce279c13289ea87cf3aec1f34aa58c3a2b022f4c43717490f9e4f18305056a2fcc60389ed13e20f9c4cc89cb154a27cc4d989e3061e25f40ff89e50bd211d4276801f06fe03dc6f980fd1f5a1f3a603c9f107ce26644e58aa513e626cc4f1830f12fa198c41081ff056a22fc4a3890709fe1b8456889e51afa012c4f4801f06ba0e7c07b801d13d603f405a819b0faa1e4c3cb8c49039636c4382884711321bcc626822b0be63dcc73b8116954b2a945b7ce4313652a9615a861d13e20f9c4cc89cb13c61b7c6de89e9061e25f46be8ad113c9134e37089e285cb07fc79482e283030eec24c87d10ffe135c2b6810503010aee1bf801e856b0f9c82d82b513da3aec17289f113de266426982bb13c5134e4f889ef1d76272c17289e90b6a27941dd8c0710921eec0dd89ea857718a424389cb03fe27a445f8947061e41bc1828f29075e26cc410901d03350ad675d82e513de0f9c4cc82b51bd2416c1728ebb057627944f485651132325448442b593e2272c6248b91188a2a8471881ff13d222fc4a38f29056a0b8a1f3c30d13c50aee17289e90aca3aec4e589f113de16d445f8947077632a415d8b91188a136472e8aa4857727c44fb89ef05ca27a42da83e70cda159465483bb1d76272c45f8947120e20a444c8cad1b56242468c830d14da26645418c0716de3622061cb91188a134c26c8b9b01860aea172cebb13ee37a459b8999139637a427689f113de07fc625855f193a2abc1d780fd1736210c4258db90f3626cc17283051219312e4f889cb03fe37a427689ef189603f427183af1736210c4238db9113626cc18289089897416c4f889ef1bd2272c0ff8c4b0c52279410d89e3061e0c144be88211dce012c3ea4c4b89da1b1436f890d1df62e6c1d78c9d09c6157c07e8c4b12113bee42588470f36226c1728d6b12112cde183830d166d37a66f48eeb93963aee17c89e29bd327ac71889ef13ce25f46f48e43860a278a6f4c2d713e2124c2da8de91c853a4677390a89c8726cc41090409c630c3c4f14de98a7227da2f4c5832179122e35585e905c51166245809d08b23e5a6eac1cf1a06087262acfdb18a9374e5838d1884ef114413b871e9b8b19140e98e168b3b13dc18380551c2a316430b83cf003616744544db58ac627b45c5856f13d136662be81150ab9355e2a680db188134be35b8875168a152c65384270d912a1645e810d150934b63d786c89a4b00644f94d0b8ad600cc2c540e1962203846944d07855e035c1654d038d521ab46e743899c7a17342e581cf071133c6445888518922c1c53a878f05cd337e275843c98230f3c2788e1e978f04840664bbb8916115c2bd84de976b0ebc589c55f09bd296e27a8db4902316d44084945a17212c249cca5108ea298a46ac1ad1289135626484d490e31ac4088429185ae0a423e1c0211ba9051e1588dc481df0c1c692409581de0252090c1470129047608e8094816b02d404a401d803a048238accd313fd1c2e2498537071a2c5232ccd0b182103c60788555178d0106329863f11aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a201cad1080630e618786ea88072b44375830d00aa100a082c105020229ba60fc4af06fe2aba60ac921002d2f5614b8649181d2e5e1d78d1091e723cc5c24af98c164212557c60b0bb1220623a872c8c630e2c2e745e9866e3c4c2c2445789da182c311801e88070e943118503080e100c22b85e88bf7186c5cb45f78cce15c45ba45e5913227f4058c0b113fd165e08383af18720b9a1d5c39f0bbd071e32285cc83132f5427c811518d6137a064c2450c7901d660484f30312032403a85970aa615545578c9d0bca3d2c2614075831230247358851038e0ddc1d58075189e3de407b904b1b0a307c0c48c14838f032437084f3115215ec35f84dd1ed5032660484f3019222a4271857d038e33c45498af8838f0324454857d0af6005c6de82fd190a18c2064c4f31b7a062460483d3019e071c17c82fd0d7a25a409580c91ca239aa064c52d1416280c7dc864101910f4e2798f4e838f36f40c48c09038e42d430c8c14838f033c2798dbd0312302400f84bd0c320f4c2fb83d10aa629fc189841306ba005c09582450c7a18fc78880c9910203220c4cc0909e631ec6de818905e60c1c2a9863119e23d341e885fb038e130a678c4f31152138c2be8cbd952640241d584c298f713cc6048c7b1152138c2be859710a20bcc5494c7b860a3dac27986bf1c720f4c63d8e6b10a20eac1698095086624846fc4c7b85e60c142968597155e03f409589cd141633c47db41c7838e0252604c3091811312e29c8d46982b04ac788808901913026187831117f5301e7c7889918920b8c7d58a0497f73a7c0954bf78a7e1c5a5e5d00907ad2b260d28016842319cc564809f0136084483a908b06ee369a564cd970ce5224e29c8892915b261c06e8a20819323b44e089c5132a190449f88ff116e30247878c7b0d9622b419a8bf717f6301c41090a70696001c370830f1abe25e44db8e2f10722c440648ac91371032641c852d1cd633145e5837f019e1aa42dc85b70ba23e0c29e8d3b081603fc0644bfb938a271c35a893f11fe22dc42289bc97ef2704320893f11fe22dc60a89c70d66001c43a84e909e213d441c8b11137226dc4bc8ac997ee38ec5fd8ac8982b13b427990c3137d30264458b6718121acc4e384f3000d30264458b671e1a2d146a8882113620d2c7174c079382190409582f918f52fee0698ade979720e45a285cb0d921e961bf87a481c314e407049598af6256235ec57d0d790a062f882810bd92f0e15481d51b72202216cc2d90fdd253637182a3090e25325c0c53f1a392dee2938a7e96ab2d543cb4b7189260e446c84b5b8a722dea59fc6b71612392257cc55319892bb627184df022a2f2a46ec50b1ca50d662bb8de486af0d5c1ac801690df222c4428b67160e1adc36b8a450ac6293a418c9d11d3227523c6c4e907a6137a287c7130f2a075c2e844d388720eaa256cbad0cd6342222ec069085210841c48ded1fc1106e1c886a916022fdc0ea81d7039e374438687130852108c25b83ef01ba01321f9c03303390ede4d9812b13ea208475243478d662d1c64c426585522332117c66b15f106fe15483391a262d220d7c241037d06662e384ac82573bac0cc812b0836279a0ccc12b13ce09940cc861713ca182c4f7822f13e6134c65a89f68333278c182812b13ce38c44be819913d23ca416b8eb109a609942f18947120e26cc41080dd17f61fc43fd8a7916e61d14384819b047623740988bc3215206bc380821f19ed06664f18e31045e09940cc801b89ee38541e786e120da006a0ccc19913de278c718897d045e04ac4f384d313ca0c144d980dd19461fd44458d2d13ed06664fb89e3061a278c5a089ed045e27cc1328e3105d6279423a812b13ce25f416b84d3117e251c4cc908500960d1c15e83f315220ebc1f687d1179e2d14415889f0d9a1b242c8819918bd0d1e132812b15560724718897d13ca266402589e71366117485481c10f1618145e78ed685d741b41fd422f93c608bc132812b13ce134c18286df061a26cc56a89991dce0c3c17c89ef12fa272c8548acd0f1a279458f8e1517f627a2117c22f02560bac27b8eb109a6143c4be89e713c60c144d98bf90ff61c2417c830d1d22272a117c12b05d613dc75884d30a1e25f428489e704ca278c18289b317f21fd444586df13ee08bc31f8fe485d7099409589e5068e143427d89e9076e27bc4f186df05d50ede4f689f70256279c1c888310fea222c18789f709a609946768f9a868f278c1a384f313d209941ea861102562bb44f3434792fa27944f183b7111604ac4f382650c220c144d980dd0dbe27dc7f2863f10de1fdc3fd8a9d0e120d1c4f7867117ce2b6c4cc434784ca184418289b30256279c17c83470bb521be09589e709a612dc651837f0bb227ba1dbc12b13ce099430883051366037426987f50f1212dc651837f13de0be42ee8347868e272a095c12b13c5091e27f8d1682570c3412382650256182c20f8e3100aa21bc17c83b690df182c28183a50806101c1e685e8883f13fc59f43b7848e04ac4fb89e513e627b423a8e3112fa266402582650c16390c1db84ed1f7e13741d783ed179e20ac39689ea848f0994095860b1c6225f472189b30dbe0be464a830d170236f44e5867309fe27a479481f313da066c3cc87bb196227aa095ce431c6225f4132812b13e6) (ReplayFast.packedGroup 6 0x1e7c5bc82c909523aac127851f000a398213dc6ed168a2ae412e83310d9a10a4015827b08562de44418e251911093e3768b451572097419886cd085200ac215824f17ed09ee5bc8331197618ac3cf8b4506621a0445286cd157210a4215853f00561c6c3bd827b0a3e1d8c15587ef01060dca315cb450d022ae432088a506621b343cf86ed010618ac0a8873704f606c468787788c5700ac5a28ab90c820cc43668429114a10ac3cf82ab0dfa1c6c0ca874d0ec61dec3f781db04f6031c0d88f8a849f2d1419886cd0a7e2ae4214842b0f3e0aac127862a864b3a5c7e5427b86620aac192873704f63a5a315c1950fdd174e27a872e895724bc4738a6e882b2de44d183d3910628fa166c62117cd093e28f87bd03621cda0cac25d0ec20dca099c62b0ce9048e0998123205904ce0918b79168a281c55c86410c7e280c15e8abd0392176c3128e9e824712ac0918133032a09e45014195824612ac1238133140a2de415585b50fde0654441899a832b1b743158dbd13fa12644ff4133824612ac123842b0f3e2de419882ab057a0be4186830f157a0724099888304f228fc12789230f6e33741a581951f9509e627f8aa4849f36c45e98a52832b2de416480b9029a072c06781c915c22d1467386f7082a14f43bc86cf0c7e3a5c13c827d05be312444c86db1b1a0be41878691168232ac1e9818e82672de419882ab05922af4570842b0f3e2d144cb897711f626a44d18cdd069603446d88fcb049e06c469d86ef0a7a1d74367864b03b5048e5bc8331059a28040918a491976075418689a48247174c1668a010dbe235c48f84ab0f3e2de4198861d05f22b441878dbd13ae284c4c48a3119ba0d2c0838fcb187e2af45ff812303621e645b687bb061a2e140ca89a50dee012c3a58ec102650b362e9874f0e72174c3a7833116f20aac16680290b822d143668ab90852347c57d868108561e7c6448ed106963b323a7cb4506622bec51f8b4506622bec4ff86ed03aa0c344d146ed96f22af22e9cb450662174c7b78a4d15f6290a2e9cb4506621b3455c84290c7e12ac252842b16f20aac37685d31496235c5248a4d080622942ad8a130c4a41dc2ed8a3103920b340ad87231d55174e3768b45066212ac57d874f0806156c31290770ba51d3e5a2833115f628fa376cb4506621d3c57d8a3f06622de45a28ab90c7e1bb23a7cb45157218fc5bc833114921bb630585db039232ea255cb4509561c5459344ab968a1bb42558b7906621b843a7830f061a0be455e81c911de215c30585dd101e2aac0108c8e91df0cc415582c9157a0af44418dc91f61215e5a28d3914491d3e5bc830f06620aac45682c889572de419882ab095628844ff830f10ae261a376c75f164d12ae2558b79057a1d3c4fd8a250dda229e1868f2e8e9f2d141988d3889572d1419884ab144e34e452044ab86620aac2da87ef1f121d3c51084ab061a4032255cb791072075425582cc8e9f124c5bc8331057a0c347d88cba885710ac4a546ed8e722af2215c74f12a610ac4b780a5014e2de437686df157a0c3449d81d512c6187417c8dbd061e250c4ab8937020e300c0a346ed92d610ac4b78b79168a2ae431f864112c62af40e490150bb510ae5bc8331055610ac067805f00b601f403f805d00f61bb482882cd039e23bc453879f168a2ae436685c50fde256c28f87bd12bf1de473049218c820fea215c331168a256c57d895f16f2017c02d807d00fe017403d86ed20a21d3c4a982ab157a24843f784990856255a490c5c5157120c630a8be6885710ac42846ed8e9e254c376837f074a1ad443d8bcf03791d3e5a28b270a72256a1b9c5c506e516be1b58e228b3b14fc5a444819806066a224c32f1cc10fee3598afd0d290e8e224844d0a450ade2dc82b70eb1071e0ea874f038e095c56f903c85ab05540ac813485a32c5c7db4217842e0c242ce830505e617945c8829193fa3a746a6428d9e4a1b4a10bc30501323daa0b5c6c91ebe22143dc85250c821b244428b0711161fd436986d70b4a199c0bd8a6d0fb605ac20c838b081905ae6a384b5017238f20b1cff91666058c2b18db3035a29020b1ca430ac6293204cc099060a02640b5816283431b84684416b813204ac0038c4f101d058e09582f9024b20847d4409981322fea075c0890255026631182f31a2e015468e809907f6282c4fd875f1a62062c54789088133188c1798d1d0132078c2ed8921108202b479581a11a26188c0f185db0c7e1774010812b1bc616bc31c855f192e24240f98899112e31245a28a0b052220c204cc62305e624340958d1700aa14241d18d1d15220ebc1e483cf079a062c0b180eb05aa04940f480790242005c33e828d1c8218fc4fe8a0b0e2a24343648099110903ae16980eb1082176a092c0cd01fa049404d821712c2198466d88991892354c4e6416383160cac168816b0bba176c6f1863f1082058c2d7855f20c2431a1d1c4810746101a68ec12b121a266c4e68a051c26363a68bc30917f5344e54886051afe18e42fc4b398c462ce25e3c949178d2a06698885484e709cc325864d15013426003812a826f04dc07b4ccf964e04aa65ec3050dd532762768cb3060a007a0c7c4ed193a138c0c78cbc990b36e4421418187761e2c5bc88470502060263dcccf15ed1cd6356873498d7142468b4c4f8dc2)) (q (ReplayFast.packedGroup 6 0x3d5c5ee42eb80b62d4c175431d847e05e61918329029e05e2175cbd918bd05ae02d80390a72124c320816a85b715ec2be8016857706a446e4191832216c2142c57b0f1900f6076812102d900ee5918b34807300e449786b510ea00ec47f831d120d00ee01d890305da242a01dc03d10e629e401d83e8807f186c1e784f915d900e673f8039122e00fc2b7891a807f0a1401f8039122e00f46828e8a8073242c18688fb060a23fc01c8e7a8513037456d403980723d0c3b58a79007a00ec0cd42278c2e006e187801a80730e6c499891b1206089c493860b05b623fc15487df0f3220b401c86c5057624ac48586e1061e0bac48f8881121d00e601e8039007613b427d891311ee1e4406e828585b623fa113c227122e0c9c14285e3007a00fc22985b5124618bc21585f30cc2198c495861d17a62cac34f86c5046a0a241828b391b7a17642ed8f1510f218f2229cfd90857212c3cd8327007a00ec21588ff05e6240c17182b1025510ae425879b064e1f7c1cdc2f912150c9e497842b007a0e6c481803b165a066c19388fe87d30b9c483439b87d20e6c17d88fa87d30fa4215c8fb07370a1401e8039007e1ae443d8705179e211c115839b173617cc149892b12461984329869f0d46187c48783eb88ce0fb21f4c8f7064e23fc01e8039007600fc58186b7124621ec43e8bcf108e2db41cd813112560374310865312262ac41f4890e864f0c044854285864e23fc48582ed050a240a1f4d03707d50a16142892f007a00ec35a887b10e6211c53c8baf1fb10f062758bbc864f0c9c1428ea0873700f401f8fa2864f241c43a831d800624ca142c2db050a068448542db860a242a15dc6df12150a16186890a84971b740209039050a2f4a113c91b0932092c2f1803d007200ec450803f044e24bc499856f09b61ffc4018b450fca2f3c4238b9b0be6248c33080410bb20dfc331892b04d6247c36e869d08ce121c1f4890e84d7016c2998cf30d9a148c292825f083a053c644424b8496248c2da90350932246a125c227125e1874495803d007600fc33185f310921eec48d84990ade136a113c91b09321ae46178f3283db0acc81f41bd8a4a0c7436b418980b62dcc7048109160e2a9c36b85a505b63d22055cd3d137d02a653a8b8f0da5029e38a8f170d9102962ee8377155501762a58d3e804f016c0138eb300a1016e02d893b00ba25bc186894a80f71b8c1b186a5034a01ea03fc3cf031101f643a8873168a2c1c3658bf50da901ee23f801680df000c717405f8aa61c9202ec94b128e25cc35b805b127621d40018301127d016e4a5807b00fa017403f805b00be07b412580a9014a01bc4b789730d6a21ec382822b03fe250c176893f0362251a037c97300de0f0449f406f80de25ac03d807d00ba01fc02d805f03da092c05480ab014e217c3318692814f1dbc193894305fe07b4113826b0fa61cfc4a782bd014e24dc1b98953037a0aec4b3437381ba2f82135c7d30e7e07b405280a712ce13ec27689372092254a113c06f12d6089c4b1862304d607241b9885f0ede0c9c229437392d602a40558c290d2909ae715876d0dda251a113c07b00fa017403f805b00be07b412580a9015607543208b610dea1a52037c94b03da029c1e0893f044e253c13581bd12ce0dfc1878c9d126e254c06e895b17c201bc694426b878224fc13587d0864f01ec03e805d00fe016c02f81ed049602a4052909a844f01ec03e805d00fe016c02f81ed04960294053830f19560be449b89571286041c0ff848083e30e6c25e41ed864e07b44a5830512de029405586b310f621cc4308bcf16e607c41d783ed129e0f3c4ab8d1112b507c65eb85ff0aea25aa0f6c1ed095224fa0f6c1ed03e237dc4b141f1927e25cc0f881f3044e1db4135c42b128d089e0ea80a9014a089a0f8c32715e107b649f8327043601fc03e807b00be016c02e81c910f2147c82881ed03e2070403b826b06e625ac3388e410c050dce4b98327015202ac320837312de1804330868f10ba048c4a3442f8ca610bc738451f927e086c43c851f03920c9c1b9896f155e36942d3c6390c01147e2eb8327085e12a610d8089128d10be338863d085e25c45eb43738d6a2bcc715432786e625bc308896b00ba017c03d807d00fe016c19390510436147c79d876f10be12a44b945758cc23d0228fc373078225ba254c0a9015622d21e0c30512950dce02e805f00f601f403f805b064e414405480a50d6a21ec3828bcf045607cc1e0837312d50f0605280ab0ce2184c3038ed7129d0dce05480ab124225ca193c60b0c1a253c304896b12de02a405280ab0d7221ec4308705179e38ac1f781c906fe33842ef43258aea15c4517427b9cee0a62127cf0103f22e6c22783c0842b35642c541df834a169c2898ec68363000c592419580f229fc5b441458bb2176c1d381df03ca3b7403c40c795ea1ae2040c4fd1ca5001610a860080072de45a283310d9a38945a28ab906621b3421486ed04ba00ac215879f05561bf438d874d0ef609ec2ad821b032a1fbc001824f000a00240d88323064e0d3c0a240058dda2d1455c825d06621b34214842b00561c6c3bd86fd0e9a1e7c1558e61018e0514043817b0649000e0018081000a247c57d909e84f709ec155842b0dda00ac5a283310d9a2ae421481950fde097438d877b0b06) (q (ReplayFast.packedGroup 6 0xbe460486e11392115c30589e113260d741cf80f714be37ac1e981ff0552012c07e801d0faa066c05a81cb0f2e31243828847113208ac2f98295104a3d5c2b986da83eb298c1458a1d14160c344d78a511272199452f830f132607d4735852d087336cc5c641f586fe10e40fa47a583ea10e43d28b8c8ccb0a2c50e8a0b061a182c487830f05f227844d784ed025604947df84dd075e24043e78b0714f21992145c28b09ee100c505428b9b2a0a2c42ac30f14150a2e4f08a3b0c46264c50582a71d2a100c2818a2d0516215418289c88807188c1538b6b061a100a145c52d1bb61d7a0e2c28b0389248618680069143035c06f88a085bb0b7435c400f8d560ab415785cf001e3f42456c4db0f0111f61e6847d080922360ea8b20882b19a467a43d393fe0c1452381f5147a27fc370812b115a268c4468a3f137a105415587931242290c1e9878b153a0c3c4c3892314420a2441a8a10924704ac0fa8a3d115a268c17c82471d110f4e523812b115a268c44683d2924304ac45686810111247e0ea82a9058e330c5bc864d101107d62c188ad025607d4003491b8cce17fa0a9c153145e160c69884a50ebe3a044ea81f5137a21544ff830f130d07d618289fe82a727fc52384a50b061d7c4468a3f03ea290c0d68153123507d674084a513aa22b44468cab0dbe0c3c80081f515d5246e50882271481032e73580cb1989245e53e86d4915b0c344ff488d915a27fc36f830d060a2232456c9ff1236290c1828ecd137a22b441a8916915b1ac4456491b8d620c3434088ad15a20262456c91b115a290248dca45061e0c144de8a11148a0c344d18987123628bc6be8ecc92372914186812b000e2d0430e888c922f2b447068b3914421d7c48b8986915b2914186830505f20c3c4568d08922f2a0451748ad937a275415489870c16268c545841f1682284445690bb1581244e2ec8767040910be304842e921f13b465e8ad4921703f4603855f2045032e06580f6920f1f2c2ec4665920a35ac6a944399be61f3c5e78b0710561cb4332418f88723d340c748fb91f61032481c095098123fe0838c3d196123ee3ed85fe91ef107c50548ef961229d2470c0f5200e01e22f0c61f0bc1237651d84e914a107460e883370889235608984e0808b20a4022440388060262464c62f0bb122d6347874c8f2326ec24c89bc8e7333fc51344178e722cf2192c1ff0436062c1928417119e28bc50789bb130a14e42b982a901ba012c3c884b101fe10243f84125824a04aa42fca41144e28d472d8c2b061e26323b7c16b14a5105e2b784171422201c4c342e5956e29e4172425583fe012c3fa876f188a08a41158cef04aa204a193c85f1116226477c86cd14ea0c9c0aa80db128907b651a8a370cc607b23efc80d111622642928523120a1f7a450c62b08a5092e330824a91270e4455a85cb04ba076240cc5d708a5201e1dd81ff020e300440c88070d5631f2255ca3b143a264c6be89c8891726a40d689a683db07fc369889918922e4462285ef19de17cc35486ab09aa233c5078985189a040c245835101fe209201cc03903d9062601c818880b7016c255489180b63222440c05b1a89071e02d8039038d106e01c805b0835117601c805b08b9038601c805b01c1041601c805b0209143e02d850e90db00e402d8cbe90af00e45e1484b8072016c85f438980b600e41c4427780b600e413b480980722022061c05b01851ece01c805b0f65212602d80391509207e01c805b103d1e5602d87949017016c405448d80721232422c03900b63aa2412c03900b642aa409c03900b6224a16ec03900b60b72408c03900b6367a381c05b00721c0a048c05b007202421e1c03900b60f0a401c03900b622423efc05b21611f6602d8812814300e402d80a083b3016c0ec47d38072016c84a47bd80b638ea2acc05b0ab11eee02d8cfa8f37016c6df4799807233023c6c039179111e601c84788e53016c01c87288ec3016c01c8c048ebb016c01c87d88e9f00e402d8d3a8e9700e456f44098072016c204473f80b600e4422472f80b62352392c05b18bd1c7e02d8c468e3700e402d88248e3300e402d8d368e2f00e43de471580b600e44644469807211a2205c03900b6102a1efc03900b60f7a09fc039027d045e02d81168e27016c78f45158072016c28a43b180b60ec2250c05b09411c0601c805b1d911bfe01c8e368dfb00e46e846fb80b63bb237cc0391c791bde01c805b1d951bd602d80391aed1bce02d8eaa8ddf00e402d8e8484a700e4129446d807211b2376c039165d1a8e01c805b1a951a4601c86fa801f00e4007468f80721be233dc0390de519d601c805b1ab518be01c86f68c5700e437745ff8072016c53645d98072016c38045d780b600e438f45758072016c37f451f8072016c38c408d8072016c04644f980b61bf226dc05b0e3501ae02d806a8953016c38b448180b62a0a229c05b0e25114602d8a7084e7332c500418180b600e42b783bb0b6a265c0ea88bb12f6012c0c08c7b102230ec4648dcd071e0e1415788370ed621b4139822c886318f42188e40874329fc27e83a0885729fc42843e9893215bc22d439b9ef627d205fc67b11c1011e02d80390f3e0ac453a89050696354c5d188cd08a2352c04680bf0ef6011a193c05b0d9a227c61a40458072169465680448647) (ReplayFast.packedGroup 6 0xe5a0bdc02f11321fd421c84931d4500be21c8563092603bc2a18353005e12bc1bf90391ee500be21c802f01de0d4c249854302f6112e31f8c1e82f7158c2d286d30dae124c2a18cf31caa2214447844b0f7220b4292817b0bfe1d2423289050962050e05c814d028511962f185630926273c628871a86a7158c24985430fe21fd43dc888b037a1b32135cc5104d506f60de812a81df03bc0b8c30502770c3468440ef887200bc0a980ef0a86124c2b18a0313f233343f88b110fea1ee4413888b0a4a162c36486cd02e2097c2d288c308d103be1e98543112e2d1436686c904be227441687e511321fd424985630a46149420e814f01de33344fc40ef942a236c6288890806b225c5a286cd11320c7c01a402f887203bc1e9856306a600bc09d890913fa2814461872f140504ee23283051a1100be1a9843908ca03bc01786290d0212941e985630926155c2a1848b08060c1436f89210276226444b83870fea2d147228ac709621b2469c84270e4a123606e80e08277158c24985430da619844a082a106be0d6c6718079091a18fc67988e3110a033c3dc813b02d91236819869c89170d4c21c83d30ac6122c832890889170f4c2b1854306122ee21a9c35309ee100c4e684f706a6100c232843901de0f4c2b1812b1212243450282b108b322644cd8c49152d0d4e21c846501de00bc1a98cab14050d4e21c846501de13dc017835316d628121a9c43908ca03bc1a983d30ac6124c2a185b508b20af4182846d118625fc4cd87df14d21fd402e84b10f32036c254446d860a273222cc5b508721194077802f07a632ac24689b486a700bc34083d3061e0c245028a030b6a124c4da82171a72222c85b875a842f16d419b89cd13360aa40ea87ef101100be25283d30ac6150c3588099042e415447682a9005e049c83f848b08b206b433181ff18ee236c63c86d3189a19243238339113a0d441a9888108da3bd222cc8df0edd00be82a82a90ac6124c2a1905901ba2fe48208b0f005e238c6d787f11622171412e8339160e209c22c8a5481df119425280ef042e3422077c465094a03bc684448d8926150c4bf8f311399119623284390256048c44b848d0ac6054a246c30d121111961868307136911662d2848c88af0c1c10b443987a62804182830f0a72124c55184b10fea222c7f14435866a1bd21aec56318ce24120fac863086611620e5ce1b133902d6186860b083e084200eca0b03ea02d41ae80ef1392072c516801d14b223ac18786df1326385451d8f3918d6294474a8d6508b615621aec1cb03ea135c70589af06ba02d43af8a2d07a6124c00e8a5914be16d421a904110aa264a21ac01d14b20d740ea8a5f016a29446d9875f145a0f4c24988eb086a1fc43fb8b07156e1ee454e8ad90dae149457b817b07161c0a21ac0b5209e0aa417f89e083eb282c18681f4872b1ffc5c88b1111323094258838b10210e1e44b87e511321fd429d84b1029a14920e5c1cb05fe02d451683d30926072c00e838705fa10d21c3c2f3039721540e5435da01e27220e5c9e11326072c505428b8cd207ec626422b8df217fa0e5c30d143a007452c80b5145a0c144d78acd139102d60e5822b0169072e00e8a1d051621546ca80b50396032c505829589da1b7c64e818f0d890a2e6ca89e1003a29640e58a5f0b6a21544c98a3b1c1626bc39a88068397382c0e589ae8457325450541cb8396359a0f0c74b0b9d072e50583051392007452c81d5055221544c980b50c221b7c64a8dbd143a28ec025810703c102d600e80b5039607d430c907708ca01d20fac1f51415008e0118caf18b2185c2cd41f5860a3c420e5c0b514c621544c9801d14b228ec0e5858303ea26bc5058a8b05f20c1450e89e113923d4c025810705522b0c3ea80d903f60f4c24c882f11e60e1c1a9819d0a3e1d520fac1cb016a186447b41cb9416359451d83d30932215474a82d7218d058e1ca85ce816b00740b18f370a06282c70589af14b2297c6f582f9060a278405a89c882c7382c4d78a5f14c621544c9801d07b6418c03a8a511272058c3d2411b88ee01ac3f640b58b6a3214629401d94160c344d780b514be00741458305061e0be425589e0816b007451d828b143a182c17c89e1061a26bc08d841f060a0c3c51689c90ce6264c15480b482370c3417c89e10c160f4c00e8a3b05162944182830f139219cc4c981f311fd02d60f9810720850076145801d0c3a2cac5288e0b016a046c4e481cb1326282c17c8cb313c22be427682a9155628b40e4802f148d072e00e80b509f632cc50540b590aa0a2c50e8e0b135e297c00e861d1326282c17c86df060a27846de89c903fe28b41548416803b0a2c50e8a63003a02d40fa8e0b039507d65288a5f0ebe10e20e5c0b5039613ec61c8ad48397298c1458a1d135e02d452889391326012c0e58861179e24041f783af06fe35fc55786611901072e531801d016a0a2c50e882b14a21d7c6d98c50816b02d43059026816b382c807828b1812264c50e89af009637ac00e8a2d139203740e580fd02621cec58380b5075e2d3445440b5803a28b41458c091326272406e89af143a012c0e580fd026202d43a041cb89e637ac27084e30abe0ebc05a889b0da502d64d78a5f1bd6211c2f981ff1acd0076531828b143a23ac2768a0b061a26bc0fa8305083e)))) (q (q (ReplayFast.packedGroup 6 0xeec23689b10342275c5c78e3519421c543e7903b1dc9068612a821717e6273c09289d313b609e44ee872313a904964e683050342187412a82310249068610b8211046213b4362846d03420c4a12ac23104d2007401789d1048e2734182825484d3273418282311a11095607589b08497091c684423b870a172a118c30d1399085e4e8802f13c1084618789cc83f320a44458899195a162436486cd0dda108c39241ed884e22420f2c80d111609a20dac54d0a962de458884b305960b240cc81b5066e343c25441ab89e206aa0dec649110e1b2a0d5c3cf0c26305c71c811d09c506164c389eb028e0d2c158810310d905864a6830b0a2d054e154823a828b02343c040bf8c3e0e9427e8487016e101c0f28054816f13f453f8e6e814f21f44168873160e342a04cc87314f22c1c43a807103ee011a012c0250686009450288c3008209e417e84d7140635c44cd89f9009602640ea85b507a604ac09182ab11061db44218785045208bc550879d0eb207e433a8aee8133026417e84d713f2266c6b8804b04f2280c0ea85b50d0219340958123069a0d3c3b68843045a08bc3c6409985fa266c13c8a0318c220fc384888302550096502804109fe2734012899b01321a0413c8a03123e0cdc42b409981d6009602084ff004a3dac3128161028901064fd802f80820c1401740358ade05aa017c3d3005e280c29c8493006a02644fc8cb5140d027e05b82e0805f02fc053802f013e13cc1e984930a7204ac48689cd056238bc5888b4508963a6204fc3d3017e029c305809e814f00d460480a6817f0bcc02040a787a614e42498041013200d418382bd133625fc4fc89cd140a230c7098a0700960954193409f892614e4547890d219900d6020802f07aa0f4c2498539006a2a94182861d09e62a3c125828c806b01041828041006a0bcc017804107aa13cc1e9849306120c1c04c80a6806b00bc02086dd05e6027c01a847f002e05bc36280bf10762d741e98539092604ac0a988971406423c4e64153921a2d9466d8041005e0f540a9866d1409054e05f86810bb215d442c866f07a614e42498a03139a16d43cc40bf808200bc1ea83d31116226474c8d3904be04ac4868a051406336c19a8b650c9619b44618818813f00d4020802f07aa1b7417983d309260c241838099014e027c2be85b1030a138204fc0170af606aa01ac041060a026c04f8041005e0f541848099017e13cc17980350abe22a45e584e0806b24241e985390926225c3f28525006a04aa05fc04105e6010404c84a507a614e41848a0313f20e4472287f116e60a42053c90d1f79010605383d30a7202fc0de80410132054c44587f505f2383a0a9c3d30a72333a053c3d30a72124c05380bf005e0bf434081bd008202642c188b7138226dc4bc89950722012c25787f70fea2f3c4458df31d3234e4211864d1ac61fa424083350255029e0208099037a0f4c0538a1902a6285432088e2814f0f4c29c849303da06f405f80410132084417c80a6842314e424989c1196a2712053c4a520e2029c65a888b13161fd45fc41ed85fa02fa0dec2ff017f02fc18780bf061a06f402080eb094a3f3404c89b7138a270465a853907a506f602080bf061a0f4c29c849301321a040958821037a2c9c3668e99116e27044db8979132a0cd4199864b0722012c26d90170b861e042e2876d1e5906f6410812b0132222c0de878918921d6c33087b700e207cc2f3885b204106f644588850f122c1c53a87b6817f00bc05f86dd037a3294279835307a506f601780bf0d0226d4020809914ee0c445028a0307a616d42498539042e1b344fc888b07220b0a05fc041136a02fc18880ea817f281c04c84a507a6029c29c888b0fea383a020c0bf04d606f401784f303da0c3431283d30a7201042ed812b1f36208448681c9002a2d1471789b0817f00bc0de84f3094a07b404c87c30c4a38e470f82310bfa02fc4a4904a83db02640de802f09e62a94604826b03da02d418941ed837a00bc2798aa504d604920dec26b07a614e42498099094a00bc192821103da2a9428682b50ade13543ff8b91168a1f9444c81bd1a710ad60f6802f154a1434252809904d60f4c19282111376274c50789a1146a261415481ff082d07b6252809904d60f4c1928211056a07b2192c30d06220d4a15ac26b0132129410882b483db02644d089fd061e274c51a84a5064a07b215ac3d3013215bc15a907f1f3d0ad604c83d30a7210e422b82b50e460e5c18789f888af12944ed885f140910e64db872313850e5e4c289810e4626321a1c2fd01d509ae17c82ff068508463058210816b182c5a082f9016908c63058e111afe08c4052409987a600bc284826b08062a9425284570a723e6c01784a504d6188c2848aa50132100c22b8539062226d4249888b0fea1e241cb82a912fe401406e86c2872f00bc284826b154a129404c840305fa27321a9c9b512fe14e44fe8c2b139909ae01784d7094a115c13589b5094a115c1358f1b025603ac188897f140e0aac06e8a030c82327a135c4a5005e115c370830d01d6203c476417b805a00a425a40ef990e12ba017c02f05e603ba0a9c9b701ba2602077cd0905fa00be21c81530872150c0178897168a1b242b184930fca148c20e86cd04be14940a7889d105a03bc2e0817b005a0da403587c504d6) (q (ReplayFast.packedGroup 6 0x26e4198802314522a941868a25133e247c17c80c2819713cc01186e100360f6c095830f1b7a0be4065830d003e20842a9818f073e3d447d440e3830a008c09580e313761e44187856f05f225e422d80c281c700740c2801b07b6008c09580030ffe038c24c856f061e0be426a40e382560074001879300460be4061834b061a350a00dc0e300360094506401b804604ac00d8623054e03341828006826f20bc0c2401b8266038c00d8023018604dc00e802f02e20c3463583051e5d05c6071802f143e04ac0118a23178a225c0018305137104de06181370036062c09584d7003a34c401787391a91006e011812b00360c3418284d7000d006e011801b026f00740178ff681c704dc12380e300460c140118c9502e2140c011840311da008c816812a82e3089c01140e3804605c42818023192a008c20180e285a3158c0c24279861a156a123c137141e13b4011812b003a0be418280c3104226dc037c34b00dd04de011812b026e007417c830f060a030c4c08821136e0d2c001872a826f008c09b8171951605c209bc023192a0be41828821061a3ea4095413385f2008a091c30f0045033618680228163000c00e40418c3241da012c02f0039008e09580250046001c00e802f13f60bf400e8b37004a008c0958d31136a024c4844025860e0104179890d0256030c1588025030a158c50284591211010602089fd05e602c43058ced003a00940c285330ac60b42058cced003a00bc01186eb1b7a27ea020c041061200940c282f3018633b40918307019a281c4fc8787016220a2091c2f3018606141848025003a14cc7db888b01632e441cb40938006225a012ca010047007401789fb0046091c099802505e60c24061890d026e024c62485e4812704ac06182b11c96354c70389fc804b008c00e82470049008e27f812b003a008c049830705fa030c486882113fa38bc09189b48127008c1838023003a04ac17e831101862434410818511d2226444b8c4902462a6c4bc4023830a008c049827913f9024e095856f09323a7c184897f08b60bcc061402397f604ac17983090186008c4fe897f028e312444c80b080472fec634809300463daa049c4ff003a024c0368025804a26d213cc27909e604ac03a8c0917f632346a7807717760bcc6b68df50186182c07b82b10d7e242a13cc01d048e009409b80c305e626d209bc13304f22e2c123812b003a13cc16b82b1069638bc0658b450a5a154c7cd830919e20ebc502812b0562280c4cd85b503fe2d5454b40cb89da1304735813701950f4e0018792873b012c78541538552066c081815303ee2322020c04100390e5e658897e81db03b45e3401b9c2a185c36f801a86fb1cb4500437b99e628021b6c12b13e90d4e2408eac85230ec41578290830b06144ff40bb9866340204fc0bb013d00265b282b1008e0024351423d8d52171c11e434d855e18ba1a1c1d504e9085e70e8178830b291c0c28216864f151c192c2530b210c4e2d281e485ff0d441b642e984be1e9c3f3884d0676019c0ac815505d2193a119c33303d906164f5818514820f4c52282ed0d6e21cc53c89d5006e08ca174c4b7072208520c2c5e3148e0bb44ea89eb05620d2c1e98a45030a28f44698f5510de1adc2b5856910e62c1c53c8ba3108a1d720c2c18513fd0b0e0598df0856b13a46a741f183e2240a14ac5751e0d0a4624e87ee851f354c08180ff08a10a361548ba284d7121c30f869c830b061410b8a4684d3096c12b892484ab192c240418585da27541e98a450d6a21cc2c18303030905d60ba819c846b32bc56e88510afa2a4a119c301134506164f58a79160e06141588ba284633cfc2eb87bc843f16d42568848842f26f41e98a45036227aa0f5ccf70bb1043e08782b305bd06d60ac8f7682cf1a3c3aa41658b7a18ba01cc38b0b8e00e43ac415f8d6e21cc43b8d2f1031028e15486b710e629e45838ba310ea2de45a287ef0bd2326417182e10146261469787ab09420212051c6b710fa2db443a8b79055203748548c410262087c0da406d8c1a2e9431f8cdf1bfe10f428180cd192621040b380ed014601b41a4815e80db059c10b860d174a0334420806d0ca60e9421e85031bfe337c2ee863f0dca05920b3c60d174a194c1d290830c7607aa0b2cc9301da028c0b2815f02ce243210bc0cd0c1a2e9431c909683d7033430683a50bba0f2410b82330c05059e11a836282bf14b469886551e42391c364406d82ce01b405140cd8c1a2e94329860d087a141402a82170a0637fc1d290570bba2e940f581e31ada18e437280f5098a01b40b2815f019a1804174828f19920d8c18c42179bfe0e943068ba50802420c22a843683d718341d290570bba07ac30685a71749084630683cf023e04741ce837b06f9079643e882d014e38643d9404596ce029c02241a18b6a2e6c1408912830314f40f2412583e63392061c9e1139a030c12a89db024a3db436e8835139e085c2c189d9035a08c41088305136227540d089d3201606020d0c2950195030e092821704aa276c7b680c3139e32544e640c393ae049410b825513b63db44ec8231132e08444bd88bb07b6030c4e980cb052a2732061c04b0b6a0eec2b28715195220dc3e78d89181a302c0618899195a2e5437a812a824b085c12a89db0462265c108897b11762fcc4e7812513a6) (ReplayFast.packedGroup 6 0x3a6c45b4439887222da312cb53119d188e31887028a77124c29d8e648c3b2e8c3ae46198ade3d5230bc60d1821046e5f2811a8c072cfc51b455d8c06157433e82da8c230f3c303455d8c0636ec2ae4603879e3b7c30145e5872a17921c9c5ff0bae12043ca83930ee503161d885ff018a1f6c459460b884e10a461241b983720812148c4cb0521180e16d8a728bfb0e2c46445ed90722c443f78fe9156917a623884290d290b1e1a682c68bcf12440c445e582361a4a2f0c4931bc1042e2bb810b0109177616f87ef177e3f0c10d812285671aac15482b31fb6224a2c7cb230b7504be06880ff025d0d36156834c88930aac38b874f0ef21124254457f8d221c9a0d0c3af03410f2e56e8caf079e38b408f8c1917fa15fc08e805507950d4e1a9858e8523087414845d380160dbc38c41d98ba623a45858a34836706cc0ec45d391d228da2e3caff0ba116ee72486d30ac628c2234c43308d1149659a88e9146110160c18dc686431ab4190852482270f3c27886790c26121c8399079123a101408980548b4f13e440b43518c1a0f3c54a420386a219b410189168b37165c1b6442d97ae10b46bc8c728b2f000c49e459199de16442dd862e8b2333bc2f785ed040620922acc4f50ab113b646c86d3027e1b5214cc4f505b613b446a40878efe207414c8087011615e22c5c6691235162646c8d190da6199c12945698aea214c2eb85431936097c174864f1d9e094c6194567866a26ca2acc2db0acd155e5838aa719aa17fa28cc6d3184e162228bc4930309143629c81848a13042c084805a88d711ac3338c7f07cd141623886948a0719a414c44ff844e2b3c1b644fb88ea196435983fb0cd229ac43a85490a8e2d143dd82570d9513de4d9873f030912262168488864f091c3598873160e2ea443e882d10ea2d1423a88bb09e6347c45286d50ad619a419386ee89e7091c45d841e89db13d471c41458ad615a436886931f0e39dc0a2827a89c721cc58385630a66011226bc4991c9216941ac8e7915ca241a121c095191a3fd41218d4e87af296c05b84e910a21af473484df12d20f5c23f85aa899f005c4ba8ede88c70f5c2fa83ab098607a426743d9880a118c1ec44d5834a25d2269cdcd115a3cb2260cbdb1f3236da255c2ed1529015e1518056894325d41cb8d8483f3158c0fc448f8abe025a078c0d308a902fe51d8227151228b205bc0b701e22ecc55840b7817e02dc32f85e088bb042433d43958d1a108c34940c38d52030a031c06308b90a762b7839484f709ec14e4001855a0002071c6ad01c504a62b2812883331aac0cc448b8776207a23ec4932139008601083d11529030e35580c288bb109422e439589320e52127c00d049d0006000880a85170d4414543899c9e0e221c3c493070d10d6199843488db125c5b744699776123a232d06b06d9116e83d8226832b13f40ca44598c42318a22bc02911410416030810488ab00b440141d980560762228c61308f903c628280f0889719dc48a443d89fa23e221cc8c7054d10de2be85d286ef0ddc6f1413d827a02c220fc6b318ba2e0c43a887310fa15242a38b45160e20b445285a500661bba20bc3d510e9100e0b98252880326d4359887514160f5600189e2873718b431388ec872f1a8434e829f0451044e0898a8682c30bb417a80068127024c482401b8036058218cc01b0735025e00d809680b7006c02d43178036257218ac01b10d10c4600d90a4861f006c848430d80363c0a184c01b1e790c1e00d8ed48223006c088430580362fb217ec01b06310be600d86e685e7006c4d642e18036293a153c01b11cd09e600d83148497006c18b42478036277a11cc01b14c108a600d86e8844f006c53241f58036286a0c7c01b0a31062e00d8a3882fb006c51541718036271a09dc01b132104de00d86348267006c52e412b8036295a091c01b0c6d03de00d863281d711044e5405784720c2c02b40e38a4614a40be88e4819b272429989be8197025448184d30985030e2db85b90fa502d631680530a160f62058c01b141101062998a00805f006c7904025895e12c406d88028047006c37381f4803f3bfc31e401d8932061200dc023060a0074012802f0036229c011401b8082007c00d83db004602d4012801d005e008c00f8611061e260c00d80cd133e012c4dc812b00061db45128fb10fd608a2020c025003a00bc4dc802304f204aa012c041003e008c01283110c320bf420f80c301620072012c01f04963e5401280eb13290096012812b003a228c02089bb004604ac17c830f018625e403ac34b020e04da012c02501d62702020c02500360f6c011801f09da32cc03a812b000e008c2768cb30081009600f801b07b6008c095860b016a009436f80cb20ee001a065c01f0046182c00d83db016a0c3c00e80b10266030a058cd31003e04ac4828899112e31245c88003137625e42cb8928804b006c1ed801f004602d4305830f1b7a0be40618821061a19cc0f980250162006c1ed801f0046182c6de82f901860c3433981f300e204aa058c0b1025500964dd80ab0f2225e447e8c2c803f007c01185830275007e01280e30196288c011812305f204ac061834b09da3fc44df801b07b6007c07b80fd05c202c60588792819700940b880cb144d05c62798025019605c40118681114d05c6012812b003a))) (q (ReplayFast.packedGroup 6 0xeb622b864b210e01721b2c1d50c9a0cdc565413183ea04ac0be8491044e24b462186c702610d6e17b80b083c3018c0c5817d0256089c0d5c185032614e414e406380c605b6516816d137104960ea86b710ea20e45a28b791baa0f7464c88c11a0e114c22a81e080c7049400880630b520a2435c88750686000c4f781250022018c2d482890d7221d41a1800316f220e41ad812703550d6e2d4828905ee27947738f1b215d0d0e5bc8b111072296450e907d1baa07ea144c6710c2a395c105829883f726bc7a98adb1bda2ad47148d6f0b0a10a412f845682bf1adc4398b73160e0d640af41cb851a0d0c4cb406380c6004435c8875162218940938681021506ae34080430309018e0928011024e28ec52c8f390356278415481cb143a41f435d8ca710ea21ec41c8b1116f208743f78bcf096616dc06f80d700c6115c0eb858504be17420e5c125035627843388011024e0f6c0e581ef1415072e1548a5911d626bc7a986b910ea21cc5bc87ef1a0e1d2c37c870d009e2b4c0fd8556835729644758681041e26bc7a986b910ea21cc41c8b1116f22dcc0c98a1d163a2ad470b80df1c9a182c12f879a832719c40c28b97123104964e488b70022049c34086b310ea042e070818480871adc21c803181c221d2008c0430022089c095817102fa04ec06e8671171207d40188247159a02c417986e3106218fc1884031971207d40b8812b044e083c179836d00620aac19886a91885040617a82f2802300440c980430022040408586bb10ea000c4be41019712264c06e86bb10ea2c4423e81848023004402185830d0227244e089b913621adc43a887b10e620e45888bcf14f219c45c489b71fd6040430a8af103e601c44d94101936e0e444bc88b70992178c4ca8637018e004c1d784430fce1fa430387c703e60f14672849503a63df42404011808600440c981ab041e1ae443a8101023b27bc0018a58820320e408080031dce26644be89e51a0600c2080c993143a0a244d740a38202114a008c043035613242f185830d0227244e089b912f226dc1c886b310ea21ec41c8b11179e3fac1078671132a18dc0638013075e110c3f386071dbe30643e38011078a0d9408e40438086028c113812b02e205f409d818b048e02c4338812505e607bc187902506d90496154822703aa143438340a3824a028c0c9ca2d02db1adc43a80c38006279a051c1250086030c46d80a314b1030e09280430ce205b421c86b710ea21cc5a28a7916e632641ee80c3021703740c940c3930a25ec697810b018642620c9c6b710ea2c44694818482db278479c8a0b13260374154888d212626bc0f78a1c824b010c4bc89bb13621adc4398a790243051c4d940a3931628cc4ec8491020e028a080c6b710ea2de458880dd118a1bf425981990ced010e02180ad880202c2021c6e30202089c095817102fa04ec0c580dd09220bd41798b1d0ce207d422589190c26121c1ab83af07922bc444a869d042602b46328043024206940c9855f16b60612080c5830d02083c338816d203e1acc43a887b10fa20e45a28b790e0a2db47418125020228944cf89831f6228341ee88c10096134a080d01f0d6621f45b68e8310e62dcc583887516f22c441a381cb134e262c5198a1501ba1dc424883591c060e0c08041cba03e0d1c359887d16da3a0c4398b73160e21ec3828875168a2c442a081cb07ba017443581d508a60d6443b82750bad0496359887b179e21d45a28b111072407c4e089b912f226ec4db89950c6e3fac0258fd707220ebc1d9846d0c0e102c092416d841e015433886e30c26121c225891915e22c3444a86a50d3a0d5c1e481f3042602b4149863f18ca0eb40908043034a101c0c98593030a0d6c0b680cf0cf21a3c4718a250d0a267a347ca59135e1a160ea8d0d0d6919e64e488e3137119de5338d57055a0abc22a454192620754681452f8a5e2762098c12b02fa0c3c7b3402781ba0aa43c186af20822c7c5b687090a82151425990a903ae0f7c01380ff026119ce30a87f10ff629e43848071215207cc0e480568cb320e458887ef1a8239d430143fb8df2120406881d7059503a623a82a90cb20fec68d80e90f75128e25189128cdf176438b87288a5f3a1c7aa40af8a5e02bc35b466588ea051201cc6b510e629e458382650552236443a8b79162220e42b885e10a76124c01c418989222c1c68c8188842f37740388d5305620d2c10b4097899221cc5838f5514ea0d2c2af80968cbf186c6d446558df2172a327c9dd1d1a3d544f9417382e61bec571463b84fe37ea301c603096518de4bc89951bbe26da301c50f01ae1d2a01cca670bfe175c2ec86f90a1e00e46834085946e15bc514860316762a240428283089e05fc14a4635937212444dd46338926348a084c2a90216316c46c8dd50b6e17643e5862f1de20424663416782122e12080c04b17c204c40ce810102cd05966d881650fdd08f622b823d0595050e5888a8d1622124c257838b043a22d40a146318a5e02be2b1849310ea21cc43e80a716221f94583871b105a02bc25785230b4a1e841b488fa8c5319c44b246278b6a1adc4398b0710ea2b646ea8a670dfe17fa127c24f039a3ae2057c541015d050e2498b110fca12c40a1868485b31c7c16c409790ea21cc5838a791aa6002407e8127012d00b601680290056) (q (ReplayFast.packedGroup 6 0x2de404783dd01823e14092810582ee1ada060c6b710ea1aac356819e811f1adc43e882d10e62c1c43d884710ea2de441c88eb14be29442da8dd5021a030431387ef184615ac01980a70dfa3b8c2a2845280a3004402486b710ea2c445a28b7900a2023c00183dd024a2e2408241258d5216e4092410598b627a2047c05100221adc43a8b791f0a178c02483db1712294435b887316e62c1c43a8e951e7228ec04780bf0b4a08743f78189154e0d641b88105078504962db805d0479014600886b710ea2d1458880490d5a0aac15482ad055e27dc1ee8c9908aa12bc25985431f662a8c71681ab1efd01264e489bf16621adc4e4854310fa20b44398b071c3221d45a286cd10f6211c58889c10c9a029c45b8681025226ec5c489c3021a21242eb8ecf05d10046024812b002205f40b8805103ea0c3c0d081330d02160c15382270a2e16d42f6901b03c21d642688f470fa2210c2a588370c9a035c1178ab5039e0492028c049002201440be41b3855a1ab40338c990a9a037c0d981e683430aac1b64051826604ac0d08050849f125c37e845508a612dc41e8fd480a305c4113824f044e05c409a8051016104d619c854d01be36ba028c51707b616d411382a70fde1d6439e87931086225c41b8785095a04347ea84810e1e17fc01988cd048e0bdc09d80dd18ae04d40ea805083670ce42a681b3096106860b8812b044e0684127c64d040b0cdc0eb8e7c834304ac09985b502e2068405841e797421d820d0c2a9048e0abc15686ad044e0bdc09d80dd0342115464c854d17e106860d084b283c30ce42a680df073106ce3fd87f50e12222c16785c90d9d068637887f70c7e2a744a685cf03aa0bca0cfc83916222d146ea87ef07ba326415784551ff612ca092c06b08a61fb4315847b070a0ed41f2411d8aee2d7c0bf8cd6809301240b640a3843a04345a283dd117a000c3f2856f170223a422988490e3218ac1b7887e80a70ce47538b4880930124029807d8d66047443a406390ea000c4f740538d02160c008804900a6028c03186b30b6a21d441c8b5900f9018e46f8a1707221acc03188750d5216e42db883916222d148498feb07ba115a051c5830d0223ac50e907d14be16d4031c6b31d7221d443d81d5039e075c41c8b110bda2f3c356841b0dfa019c38687e70ec2358c0ae83810099014e008804900c6028c0cf80110d6a21d443d887310722d146ea8847160e29e45ac83dd1932049402985b5117a043425684db08a621243b486fd04ca08143f78b03075e168435340538a16121c4d4862d00a6168420383c717c60aec502419f94be16d435a88750182145c3f740c1855627da051c04900c6004406080a282ef21d403ecdd500f9030635a8875107237545ac8125018216d403e40c18a16121c4d4862d00a60f640f78a048147004452f85b514763ce403180490d7221d443d8873107237543f78847160e2dcc60e83590552028c10d81a10b41028e2da88eb135e3d4c311406387b60124008858300c603041ed80a311d6264c52f89e101ba16d435c82a910ea21f45338dcf10722c445bc8dd51ad22db424a81e70dfa07540eb862f0e1a014416a84a907be3f6c25b40c181460302085c87501e3000c4f840c18d0203044c940db89e2121c7e985b30b3e0b6a060ca5f0d7221cc583887b108e16d416b84c907b612b428b86b910f6211c43a8dd516f22c4441c85b501ba23ac5338c5509660abc1c5834d0cf6213c3b287c906ce2e6c14081b9170e30dc12f865080c7018c051c6b310ea20e45ac86b310ea2d141ee8b11068e375403e86a90d5616d402e85c30146263203ec6b310ea2d141ee8839068e3f5422986fd14ce0abc22a8ff31601018e47589931e72297c51d80dd0b6a1ae45338b2910ea21ec439887d055a0abc588884716e62db47b88c1d179a0e2c381834d0cf61d4c38780511e8a04d2024c0110d02272445b80490d6621d403181270215018e4e189b720062724359887b108e08bc4398a79160e21d458889c107222aa431f8eb904ba22dc4bc8063136201f410d80c10d5a040c424854d01b6328a060c6b310ea20e466887ef1aae0aca03ec979136e270c80189b5132a3e8407b86e31b02031a031c9b707222aa412e806305ea26d2031c979139226dc3598875162222dc4ca81cd10260612024c9c10022270c031804913921ad406089b50dc6253415181ef0c7e31943308513033e01f2060c0110d6a21cc53c89b11386265401b89b28093012417b89b4806300c435940498a2e25e416b84f1090e270c80189c11392030410d839b14ce1acc43d884710e62c1c256810d10fa2db443a88bd1072355c078837f080e0ff402483af17363f1c489817702633ad45af40f196021dcc12e81b2818325e480189c914ce1acc43d8847138621cc58384ad10fa2db44e08875117a20e426488b7132a355c6c4845310921f1c019824f026203c406084548263143458a4063939222dc4dd86350d660efc43a887b10e62c445a28847160e2dcc7eb8359109219347fe825b0d950046031817d02e2004409885a9061e0d6c12382a903c20a2417941e18b5207d40b8812b044e145c1b281d5163a07842dc85b7075907863ab8ab48263018c0c58171002207841ad8247055204c4179830b016104c618781f502fa12440958227163a04c42dc85b706ca) (ReplayFast.packedGroup 6 0x1a60ae864101be1aac2dc88cd010e1d243bb87a9100a153c034823f06760d2c0bc8d52813302640c240e78696233430e4099936a27144e089950d6a21d45a2887300ba26c445b89c90bc6004425280e718ea1b2c679852d019a14f429f808f136e013404c81059e1e26ca04cc0991eed039e4e089950d6a2d9c02e89b1116e2724008864d0c96039c5a48105000e26fc39281178ac632b2082c9c50ce218fc43988b71392178c25285830dc6009c4db804d0ace1c9404cc04f0131039e4e28873132a26c445b89c90bc6129429686c7019a14cc29f808f095226dc398804d009e039c04c83b6809f012c027405d9382272402e86410d6a21d45a286cb020a0bd478d41098e7e26ca082c05d002227044ca84a5139222dc0c280d794d6190435a8875168a1b2c0ae85f70e7e006429e8f770d6a21ec382886110ea20e412d82970ba21a5411683e30b4501764da82f511e2265435a887b179e21d45a28873138a272400884a500ba31d4365852d011e035c0c240df82ba17347ed825b0de5035e4db815d0b061ad443d8705116e272429e82f712f2012c134804e811f184c27e82bb1eca01544ba845119d2022e14f801680bb271437189950bc6004431f8671004e26dc02e804d030901764db89bb09d20a1417b86bd099e25e400b83af00960fac7ad404f90fa2db44398b07090212a43a8873107e60392026cb73160e12644748e4906b233641418294804f121c309869c8023009c0588027025605f40088239009a1e4c42e8897044e19040b882a7009e091c15488cd11b204d4043808b111620ec3fa808f09020e2424b805c811f0cdc0eb859881170f7444f8480810f17fc2c587431001013e11381710c820c4406e82f702750136013812b044e004411c817d02e20a9c5a2889f0c821b2464c8839094e2de4588819f0332180a013c011009e3fdc0088027009a022a028c49302c901360088027010e0044013804d00a2013e0b68011004e013c045ca5901162702027c011004e0134027808b83621192043c1050099013e5058011004e013401788751baa21cc5838b791622294453188eb176e013c04389e10552346446c85ff0dfe350473a86590fde41f41fd808e810f013c0088027009a037c8568f10809f0044013804d009e035a026c9c9137e42344e24027804e05b201cc88d081a02e42b9852a804f10042c18011004e00e4043810911b6296450a8a5514a61acc8088c6f068e21d443d887310fa2c445a2800310c22f3c4238b0716da229444f86d5095201ac26d84f90902060c38888230f6a1d541f9808b06aa045c09f90510b220fb41dc812f0099022e36a8183011639dc13f86930bde17cc1dd867f0a7215e2084c039004e00440844087802200e4013858307b61ad4084887510f621cc46d8a5914aa294c5a28861108e2c1c0018c99114a227c8088b0b09021b4c0c187b102360d5408b813f20a2155c2f986930f4207fc043411b811639dc2f24109820a014635a887510722d644398b0710f6211c5bc8deb14c6297c57486d5173a1b4c2da8e3f021a060c226839305b238143d94039804e01f40088051004e037c08280390309037e08286b510ea37545bc8b111072287483e82f503f5035e00886b510ea20e45bc802d10e62dcc5838b11020a287483e8a631e7228ec4fb84b30bda2a9c1ac8f3f01ae08aa028c02700a201f2060c6b710f6218443a8b1110e61244553811b1ae6057a047c3db11d6298c4f089930d6a0aa401f887510f621cc3ac89af1ea6022441c8b790e0a1614791888d1a0e037c0e34051804e004402781850aba041401cc6b710ea2c44563853b0bc2124c4398a79160e2de441c8a6313c200e42fb828d04ca0aa47aa81430bae299c0cc850e809f004435b83db0bc6013c0828875162218944398b0714c628ec4f08aa70211013e082801100930bd47884027802227144e089c90a1a29aa008c04901620044024817d004e07d40b8812b009e04cc11382e10b0e19342da8fdd0a860a9c0d081352036114c37e81cf0181013e0088049004e05c40288247009e0c2c0fa822702fa0b842a1812b02760374651867306d901460b882f5009d009e0248011004e05f2027c55b06d9009e028813307b6089c170817102560a9c340804f05e6023c1238027061604ea060c01506d9009e09585b505c20374013822705c2150c1548daf066e0cc409a812b0b6a0a9c7ee8203049e114c0e788c504021dd40d7878a811f05c4028812b05c204cc2da82f7027606847198184809f16d42a18a6903aa3f7404781351b9e12a4240876d104e210c44b87110efe1fa46c98e191e5a08542ff8197009d023e35682ad055e06cc22a8cb880a3089c170854302562e240c2818b053a064a024c16d0022012452c8a4901822702024c011009201440478011009201440bb81058d6e21d45888b79168a0f740928839005a0412092c6ab024905de00880490d6e21cc583887500a229441a1820f13c234640bb8097812e27da0bbca51160e34644758e950bce28ea028c9c9116e26fc4db85430d6e2cc41c88cd110ea21ec439887d014e19343258b490d521ab424b84951622211c5838a79105a3ae425b8e1902b22124240840b138617fc4ca8ba3041e26c2024c16d002201240288a591492030677489ee80a300440248051011f1adc43a8b11168a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac3a580390bad01a62b78e5d00d1064e50586b5032621cc58385830022066451d88dd05ea27840d0c9f7033f29e4583834b10ca1b5a0ccc8e9032f0bd47ab41938002057e3408f10800b1af458c800480d312642b78e4911d2087420285a5170a162c22e87b2801f160c000805d002212941ed800f010e280c00884a500ba00042c183db001e021c034861b09fa0c2c4c582f513b2057c51986b7185e0622007c00f1415057e14283cf09b9003e008800114b21ad44398b0714f221d441c85f700d2086c02e85e3094a0c2c4c982f513c20aa446c82650bb2175c007815e831315bc618400f8fca2de441c88eb0f2a2ffc06c800f118a17140acc7170fdd01a61ed858300021a0402e8011094a022403489ef010f1ad443a8b45114a2e0443d8861107217dc3208a6b1c9e14f426d848109521e043f487c108ee2ec4400869503aa140a034ca5900021ad443a883900ba26bc7a98873160e1f943cf8b790d02022400884fd094a003c22d8ded088e1aa435585b90b6e0dfc44680cf02b2131c2968a7f049a0cf404387a708321d1c455400f91d60f6c2c186430c8a1f6403486ab0d5a0aa400785cf13c20da42ae851b0a4505de20b86b682db21d45a28f6882c71adc43a800313d9057e4fb810f869601c45b2810f03d5046651d89e113263ebc08c8928805b1adc43a800313e500365b98b0706b221dc8284001830a00345018001001a295430a8a59054600b4524856300ae1ada016c011005a0554519402d85ea27642b786b710e62dcc1858c311315003635b800d000221d4439887d168a20b40168a070c2a057c114837b0c7e19c434e846706f9057e008813f02ab13a430a8e390ce22f5c72b820b1b0a0b6c4a484e0828727e402689fc827f178c092c0cd13f900b6006805d10ea000c00089f3054618540168875168a178c0928b89027e33cc7b4413f8c7e10b2092c873160e16ec29286d100ae0334518405790fa20b44398b0710ea2d1467985330c7e1462016c875168a0f745c0887300062de441c802d00ae27ca03dc0cd146d015e583801105461b8c04c86c90d9614b429e832b024a120409f828509d2015c2af85710ae613842ff818d04e2005a02bc2a30c2a2dd436b866106922544105807b20be083402b413f8bc627a4066cb73160e12642b78e4910ee0d642d282948133185431f867112a1003650586b710e6000417a89e1160e00440068b9280fb174c26b400d94c600346488a630b0621cc30a85e3024a28740268a3b11ba38e421d84bc801b18544a886610d6a23bc4fb400180ba01f402e8011001a02642f184a50d6a21d4001899918ea14fc35a88751072393c29e8b4507ba12a43e084db0f021da4229848110e629e4583887b0e0a1f945bc81d5170e000413a86a90e96099456285ff017215c44688b748133003402e8a63135e3d4c22d86b50b8e1aa435585b90b6e21d444687e5088e033435a8873160e21d43cf89af0132021a066c42508320e3c2918a1d0ade2e2451d4099865a27da043c15911d6136c229877b0f5a18ac19e80b910e20ca436a827d047d003602e8011094a003404385e30d6a21d441c8b79005a193432586b510ea2d145c084a90f82136c3c0876910e629e4583887b0e0a2de441c899b00020a340664087801a282a034c8eb010e01a2006c05d0bc6004425286b5001a21d443d887310722de43828b0714f200b404c800303962664066c64d0d6a21d45a28b810c96136c3c0829b09521f043b4848110e629e4583887b0e0a2de441c81d500020894222826503ee1b1c2ff87170ae21c6a04cc9e10d6a21cc5838a7904ca0a342f18f570eb9003616b805d0bc6004425286b510ea21ec4398839168a2de43828b07005a02645c0864d0c96000c26d84a90ed21e043e089990003075413a829b044a082400680010b7224940b140998d6a21d441c8b79005a21cc58382d71ea60264066800714a2158c09ac313166903364d78a630d6a21ec382863f019a037c50e81350f3609644928d7a826b21f45b6887516f204d4167815517c235ea09ac0d91af5037e3718613011e121c7498a7e819b1b8c4d7863f084e108c3388027143a031c6bd40999ea6298c35a887510722de40168ec5010e10a429684a50b06023c50e8d6f0aa201a440a825f058d021e0ad815d059d01a62d3855080bb178c00884a5139222dc4e0805d1362026410d80cd025e29ac32086b510ea2d14365815d10e62c1c46c8a7910f621843cf883900d213ec2a38d1901be021c12d87bf176104be53586410d6a21d45a286cb02ba17dc29e80df14d614f435a8873160e236453c887b10c221d43f2864104b6095c60d868d0d521aac2db88cd010e17643ed86f90ece10347e182df05c61b446b040cd819a0612082c44f052903364e289b50132086c02e89b1138203340824125810213540f74105916e27242f186b518ea21d429e853f168a1b2c08280df8d6a21cc53c8b0710ea20e42408f770eca0ac41a580711746043c10340cd81320a8c30a805d1362270445b89c90c7e192c639867108ce25444df80cd0ac61ad45a4887310fa2c1c41689050b1a0554392409980ba26c44e08011094a02644e48a6b132a1ad443a8b450c821b2c0ae88b701ae21cc58388d914f221ec430879f107201a42c18547176e346400385d91eee1f0412d8bd51761) (ReplayFast.packedGroup 6 0x1dec02b80670d960c4473e888b110a3a5c3ad879d0e6e053405e406786620aac32680631a3e15244428daf17561e740a68fec80af089c0b8836d06620a9c02b80630d960c4473e888b01a2075c41d838880c7193412a405786620aac2a480d91b5d013e2b18056800b001452c86b700c62702002c001000a23b435a8875009e023c52f404f809e000400286b510f6211c4398b070b6a12b40868ff900221294476806720262dd42b5851f0aca33ac2f786d51d8a416c10d80e30696128a002c401000a01f407486b510ea000c2da8839168a037c0008b5910e62c1c43d884716f2013c00884a5117a04340b18d1f043e12a426d84531a321cc43bd8241021603c44e582f5133103c6356888d01e202f2085c04f0d6a000443a883916b216d45a280df000622f44398b0710f6211c256810d02c6347c10f856b00663464254876710fa20b434087ef069a042c10d81b916060ed41a9410b96b21a04254834d10421f8c17b8d6f08f225f2078c1d50e3a2bdc36c836b0c5503a602789bf00fa000435a887510722d645a2800501d23b3c4d940e9937e16d435a887510722d1406f8873160e21ec423821f184226ca03ec07d000b013c00089c9000a297c35a887510722de407186ad184621ec4238873160e04342da84ad14f21e7c52889f71842147c046874d0ef60bd44f08f5700e2354c59a82010639038e52f86b510ea16d46aa89f680cf1ad40478874809f019c02786b510ea0f544da40a3819a21ca027c0a3009e019c00086b510ea20e45ac81850b6a1ad443a8839168a037c4398b0710f6211c2568a7901b6038c5c0884904ca0032071c0db1365037e32686cb04b6173206dc6b510e62c1c43d884710ea036c19a859c81b72d1478785b5095a22f442486f51bad028e033807d8002021c4e140678002272402780111416297c35a887b108e01f4274806714c637ac5cf8bb516e9019e06d8a1d030a1a0452f85b50d6a21cc583887b108e12b40868a7910ea2de441c80671566173c6b78427014615cc36b834f13ed028e47585750bb2214c1a680a280cf1a043f2883914be16d447581cf01d2147c2ec80df0e9a1c5c033838f1fb61fbc6aa80e3083a172a074c26505ea278206fc1d7039e20e452f85b511d615d42ec88530e2e19443f7823b0699036e37180db1922253203eca5f0b6a1ad44398b0710f6211c086887511d628ec03e8a631bd62e7c5858b7503060a4203ec6b510e62c1c5b9807d0309028e611865080fb28ec2b78e49093219840f78bde809f0004002804f0d6a21d403e808f8006416a03ec0010d6a21d400883d50d6a21d45a283dd10722d644398b0710f6211c2c184a500fa021c2da84ad117a023c289805d01ee022c31f8c6518ea2acc36581490de6073c15f81590951023e5a283dd02de21245c0818481171b8c289869d0d3e11fc045408782161ad203ec6b510ea21ec4398b0701e216d442384ad000627a443a883916b221cc5b98b0710f6211c0c285b509321fbc15780a2809f26cc002800113861ad4439899510ea20e46c48a79117a23b401b89b100fa26d400884e90d7a144c4ca88b70b06000425286e300ba03dc4db8b0d05ee25e4027814918ca020e844807880bb1b8c02e407d800a00044e1900311da00444dd89b5132a1ad44398b7310ea20e403e8af706fe020c4db81bb0309020e4ca8a79006e26c45b984fd05ee01541ff83af1a22061203ec6b510e629e401b89b110f6211c58384ad10ea20e46c48b73039a211c08688bd168a22dc00e87ef05ee25e45e680691092172419a86ca80d31ab415c8359076215d42ff8d110fc219ec207837480bb036c6488039890e2dec06d40058002297c2da89af13921ad422d887510f621cc41c8b79108e2c1c08684ad000a298c0418deb16162d445ba81830f6500164e489af14be3d4c57b84270d0227dc47580051b461e6a007c4fd0c26121c04780df14fe09b413386a512ea06940c84005865e37ba000c185000201742f18011094a0014034803900fa236c52485330ac6317450a865f1466163c33486670d6e2c8c43a88730e7e1f945b9800e80fb190453586b50a6605b201cc6b50bee066443a8839168a2e0445280870c82393c00c807d08a600e44d240878d6a21f44168873160e21d40cc88db14921204299856319d634842c586831fbd01f600c808680d30014000805d11d6296452886b519d617dc2b1887510e619843348b790fca2c1c53c8b7302be086c0348a1d18ba2e0c29a85310066282c2eb879505ea03a44f040698bc60f6c2fd8cfd13c228ec5e2800f966a158c24c807d0ac1001602e86b510ea064c00189ef000a086c00081930332017435a8875168a22945c0800310e629e4583887b10c220e43208e4f09021dfc13d868d0b1609944f1800d85ea272a002c19300021a04007805d0022048c03480010d02003c09181930332017435a8875168a22945c0887314f22c1c2fb801111b6269c229800d14660a1427484dd000a2764834828b119a175a006cb07093215bc2d2800c8333191c29e8c7480d31ad443a8b45114a2e04001887316e629e4583887b10c220e42fb8583094a190453580871c9e14f424084530efe01a401c827b13421a3414284e909ba162c0028265132d00e61a286b510ea20e47278873160e21ec38287e503aa2e1c13a8d6f0d52)) (q (ReplayFast.packedGroup 6 0x1b5c17b86610abe149c4aa847f08c5043e06880e30a5a061400880050b821a0408788b7138626cc4db8c750d6a2d2431f8873136a0ccc19a889114f22dcc37185130e16109c21181bb059a26e44dd899514fe00dc0638527136225e42ca8db6821f038c29681850022043c5738f9a821f06c4371852d000a1a044f880630aa6155453f8b4917660a8419580eb0a26077c22c8ec706c611fc1ab824a81d71b8c0d4830b06c6266417b8349104203aa071c18501a2038c08789c3136e2dfc4dd410f821e044652f8a3b16fe2872087c1b101e327c44f48b7f13c9038e07889b501e2282c07880d1030a1a040808f1b030a00440028851019e038c410890d059236bc3c28b070f3a242428e8aef13c5038e27484bd074e39a442883d70af617d407140f181a2061400880050b821a0437180f1116e27244d989b70d6a21d45a280e913721c2c74c8d3902170ccc19a889081e303440c280110b06001407888eb14be27dc50e810b145a124c35c887510e621f45888b7914f22db429d80150c4226bc01b89e105ee264c06e8f8100962f841c681730b7d042e37180e881e3004406881850d0203c4080c1b100c722fc4f386b900c621d2078c6e3000a03a62748851097a39a43eb85f5074e038e20986530a2618f41248f6081a3100400880050c3e005205ac0050c1210bc329902f0585023e24380b4809f000c44b879305560d2c2cb88cd1a3621b200ac653011500460278011140200445058015030a178c34080c30d6d00460478011030a1adc4398b07166a065c76240118022001401d8014818714cc43e882d10e62c1c2b186d30b4a029c70c8294807710bc43c8df680230a8c00a86b7000a18240084015802a001c1b68015000e00ec4f640638a72124c5f780e080770054762803b002a001c4f380050b821a0435b8875168a150c3668b3104be21cc583887d105a38640538b11163621ec4238705000e266480c89b31a3e22442138c33095e12dc35480dd058a364c12940158076018c0be82e1044e150c0b880050c420db400a81c90fe5018e01d8063011e1adc43a8b45136a02f450585431f3502f60618a2c80c7018c047409393ce27dc09489e8811f26fc0b18a5080c70a8c00286210076023c03189c8811f1a0404981b1011e28b2049c68113ce023e35b80678c62061201dc03b009f05c4027800706d9013e05882e106da0b44033403b800a013c003803b0d6e02064398b071f2222fc4f889e913321b5c2d28bad0ca62ac44f2811d09161eca01dc04f000e26cc02780071d8a00ec002407d90e62c1c2b18533026900ee34088bf13e227b44cc86b510ea21ec439887d168a1c14583882d1a3e2b643298ab113ca00ec4e581ff1a320bfc0e885ff09021e3423785471bf60c9201dc9f10d6a21ec3298ab113ca1c1416b8081075613044be8185009600ec5b1807c81030b5c35a8873160e21ec38281c904ea061403ec873160e14cc0f2803a809f013c4da804f141605dc027c0050c420a8c02789c9137e018e00886b6809f013c17a8f5714a200ec0c2404f800a0a8c31086b510ea000c4f68011809e0612002c005002202c202bc6970b55007627e848701023d9415d8e5f034e01542c0846118ca23d405e4011800a089c095817100fa004411c8641040a062c153836d05563dbc00183311116221444b8e7d0f3a0f9c0e78185093223a43ad86f70df21ddc0a08e60802300140c5805702e200440c2856f003a0db40b882270662024c83082470222040200ec12b044e0a9c04c8062802300140c58171025604cc008836d044e16d41558ab9111600743ad4011800a04ac099818b044e1934325808f002102f637184fd1cbe121c0408f65057624440d3851300aa10f47e0408f893215bc2da8171044e0a9c1b680d10556361c29f831b0cd61bd2008c005044e04ac325864d0b6a015c2c18171002212941b682ab0006210c44b8c1d021a02f417981d51106044400a87850dae023c3ac84cb0be102f6002812b044e05c4008805706da000c4218897021a16d460e87d10c96193431f8583094a0a8c4a681f51f760eec33085f11d8e119c04790810029023e113817106da0cc415582a70de638940a887850f3a1d6439b830d093612740db834f00b501f6008805709d20014095807d047205c4113836d060e3dbc17a8885033e091a03ec08f0022015c0028171025606141b68227054e0cc403e8e7d026607540aa82f280fb16d4155800306622ae442188971cfa222c44284ad021a075c0e7883b0eb61e7403e8fdb0179023e0088057000a05c40958227054e190411c8185011e0554031c2f306da0754001801502221db444b853f0dae1b545b280630ae6389c2ff408f800a089c09581850c9619340b881330b6a023c068c171044e0a9c1b68309055600544458885039e1d6c3ce80bd893e1122047c12b0266089c325864d054e14fc031836d0b6a000c4218897095a043437a8dd70bfd01f615587fd0e2e19d44af4057800a02c4002812b00ae05c4170836d044e08e47b780031146222c3c9889705e620ec17a8227035a19041238c211e7e043a033c22701260bd41234057800a00440958057026605c4113836d00061e4c003861505ea2bc412381f300e1015e17084a50b6a05c411382a706da0aac00183311086225c256810d1842176404685ff0e62) (q (ReplayFast.packedGroup 6 0x3f4080887d16da3a0c006882d10f6218443a8b45000e042e5db88a512fa26644f284751ae603ec2b587008203003405240fd80fe00b4000800d1a661984369855f049602d61e7860d182e0844273407f801a001c35b8127005a000443a887b10e621f45a28b7910c22c1c53c882d016a00a403f80bb01d6236413280fb13d903ae4eb8997139e11d427983271ae6060c07d40bb802229344ee89ab1a3e0aa40e88d1917461bbc2a380bb1c32094a05ac873160e21ec4308875168a049c008802d13da3e544cc88bf1c5a279423a841f1ae615ac07d400d80220bd400688b7137e27144d886b710ea21cc5a28b071a322edc46c85d70e2626ca006c6b705ea21d44398b4516f2000c5838a79005202d4006826501d503ee4528d1f01d103ae46c88a5037e27b4074cbb70bfe3c1424040e380da25b469981f30cc20b8c36980fd091d003643a8003001901be154806e81bb17dc0cc881881a3275c4e7847509e6051419340b590ea000c00889f2814303fc204402d802200b4788802d0022298c52f82f51eae2c2a03ec73f0d6500ae7c3827b0d25002e35a8873160e0bfc2eb87e70efa17fc3ed85d910f6211c67787170332218443a87e500fa09ec29f8693169211dc0a785910a52002c2064029805200ac56288ba8127124c050403b914a227c64c8480805b00ec01680878d6a22dc27b403b805a00ec04386b510ea21ec4398b4516f2000c4308705108e2c1c53c88a5169627c44cc81851702066424080931042272c0ff8441033605fc3d0828b0bfd024e0cc84810f62160c16b866316162dd42b983550a2207f408d8b6307c217ca043c02d0436061417a808710421ad40cc805310ea21ec4398b4516f2000c4308b07114a2d2c4e5807d8cc62364049402d802200b44e240438aee0d3c36b403b8086004401d88b7137e270c03e89c4814b00447ca403b82c6028c04386630075028e008802c808b21cc58380111f3a3a34022409b8b5e1032049c4810f7613b4349408f93de34944f6407d909626ca02cc07d13d9010e0088deb14a200ee6758184803721d4001809313d9004601d809b0022006c2f181850d020164093808f121a02c4021809c80b3016435b80a30149010e021810113710296319818b147626ec4c28a1f014314e45f7409d967628ea04dc08f000a006c03680110bc6061434080b10d6a050c439403b800a006c107803a8107272c0d889b080af2ecc041403788e6392453a89e88023023c05880050022006c0c2808f013a028402b89b50d021adc43a887d16da3a0c01b8a0a80b305c4068836c80af15f404d86090b5213d40d18115053213946e180a500b2070409c896501f605a402b85ac814300143048bc112ea005c22f8be91a6641cc0a58287000a1824050865d0752369a050c0050c121a841bb8c8a813b18245e084e9013a026c35e855904f102763048bc1002e052c01d408f802202d400d4063940a27f45bf89f880bf18fc63a4037806e27ea023c0a1009607f478c85f2806f2c442468d288037006c058801b06da089c0b880030ffe04cc02381850022001401b81f501c6089c0018793055604cc02f80d1061603a202fc57d034a1b8c09984e90d7a017c2d682470aaa362c22c82f2806f0db4113817100061e4c19882ab0266027400280b7017a05f40c585390ff204ec04780e88037006c505801b136a06c44f1801b808e061400880050b821a0400d88b71392270c4d98037137214e403189bb017a26dc3858c7502162d2205ec1a50dc6121c0754063892614e469786b716760efc43a8435168500de4e181a50dc6001405b89b716fe1ad44dd88730afa13a435e8a7900be16b44d88555006e11644ca401b808e00440b781850b0600142e08063055602f40d888eb14be28b4249801b143a2dfc35c8e63147621d42de8b110a76037421b899281bb1ae443e8b6d10ea2de406e8f8118ae0b241c6825b0902136c3a88763033a0dcc0ed401b817a06c4516849314be23ac0d286e3090e03ac51d856f003614b4329894d04d626bc33082dd17de35ec4f0401b8556043c196832f0dc6069424380eb1476297c7b18a2d11d60aec72989930ca6037400d89af16521ae429b887510e6114c5bc87e516e60d1470185150ada1032087c6e3034a121c0758a3b145a297c475810f0a5a1fe43298993129a09ac4d7866105ba04d2087c6e3034a121c0758a3b0c3e28b415d89930ca6321c3d140bd834a1b8c2c180b70362297c50e8b7f147623742be805f0d7a16b44f0855508b226bc596803680c71a044fb80bd00c503ae2be84f10b6102f64fb89f1034a1b8c04e8005016e03c435a857d09d221d42d68b450a5a155453f86cd17660a8419580eb031a118c2724047808e0db40588005002206140b8822700061e4c1558133017a03440748621002903a61798d8b05ee091a068c17d044e098c09d40bd800a00440c28171017a07d411380030ffe04cc06880e38376062a068c0110dc6001405e80e90aaa2ecc53f84e90dc6144c293847f0b2a005c122843109bd02f630f80150161011e0c28011000a038c068810f1392282c52f8a1d0d6a21cc5b981bb147629e4583887513ee0aac296811d017a124c7318bef0b7a264c023813585ee278208ec6e314be1ad44398a79160e27dc274855514fe2ecc00a8621135e00dc43889e10daa) (ReplayFast.packedGroup 6 0x91c2cd82270cc238440f9836d07a601c2001c00100220c1c0008227002208e4099866302e20bd42cd8246800300440018f110002000c51d82f50d6621cc58383228003000c4e4802d000e0044531800105ea278415488eb0c2e287435a887510e62c445bc8b0714f2099446c8029145a00bc2fb853b0e1617fc240802b13260de412d83808057183c72b802a805f000c003801114c60bd44f086b510e62c1c46c89c914f2099426485831eae21b2014c003000e1ad443982f513c213a40d04017869e375a001c029002e00b400080030022001c2c18033116e27144dd8979132a1adc43a887b16222d144308705005e26dc036860d13723f5c0608ef90f1e06f2017c6b710fa2db443d870510ea2d14022804b005e0b54366815702b62f82019c029002e00b400180070b0600ea017c873160e0f9c025803f005e1204019403b80223bdc01d86b710fa2db47418873160e21d45a2801101123e5477b899912fa279445283e7009600bc01f803309020ce406c86cd02ae2f82019c873160e21ec382858b0bfe1b5473b863a805f1adc43e8b6d0aee04c2014c011030a00a445b8033138900a60c28003009e0bdc01488bb005d013e00b80a4807700447ca808913321ad443a8b45114a22fc00083db00da3cbc1a380c0802f000c00b803b137625e435b887314f20bd409089b08077005c001803a809328dc4c7818913b900ee01680010c1e086c05182f50d6e21d45a288a510e62dcc53c8b0710f621845bc81b108722084041897d13d23ca45d188cd187e12fc68a819b011a17fc0f98781090233e413d8394802f000c00882fb002e22dc4e289bb13621acc43a8873097e1f945838b7311b233542ba87e10076066439f88e902ce024201dc011002e271400182fb136226ec3598873160e236425f8cd50a3e1d342ec876714f221d43cf821b042e26ca00bc2fb0146005c0c2402f8d6a00a40cc887510e6274c5a28b0716e612644528b8108e60d64240858a802f00a445d86b500521cfc4e54003802e061401d8185002e000c041802985521ad4029887510e62d145bc8b0714f22294014802e808b192414b86cb04b6249201fc64708e231d421280c6807722dc019c1090d6900be46c826501b900ae307803f1b860a6200bc0030022001c4e289dd002e00bc4c78093145213a4015402f8006001c00889dd138a13d4015c06f13e5005e00889c50992001c2c1804f13e5000e015808705ee00ac17a8011030a000c00b80931e5d005e45789830d6a06c42fb84930a7221d40cc8b4916221f9419c833700d613e43f0874d1a522c5445582c10135000e0c2802d000e000417b802b05ea01b427482850d7a1ad400b887510fa09c45a2800316da22945c0897d13ca3a0c06e85730d6a21f45b680dd16be3ad4025899880570bd40524007805a00cc000800713c200445318a51139223ac0158a3b1d2a1adc439887d160e29e45b98dd3105a2edc46c86d30bb219843e5802f143a2b5c72e8dfd0b12049c0838c2d023212743078153135d00be51d85e307b601b451680bf1de24262015c011000e272401989e1055200b40008a6314a2178c264803b132600bc43d887310c22f3c5838a79176e236468c85d90bae1f2c3be8045143a24e476c8dc1135e00ac3308e1103e6066c16f812d0cca2e0a022c011005e21cc53c8b07000227244f082a901c63c4201dc02d0066001c4f086b314a221cc5838d19012e13bc0d040338022001c024401b9a6602d43308b76801b33cc36485391445001e0038011005a000435b887510f621cc43e8b67168a2184583882d001a22dc4df89c5015626ec65685a5025226e403689b715ae00cc07486490d96095c607400d800e004435b887d16da21cc53c8b0710ea2de45a2802d0002006c741800d008a29344eb89891462229415488d904ca0f9c68a851f0bfe1d5401d848107e6288c32388b900da1b24067818f1eb1011635b887d16da3a0c4398a79160e21d45a280010bc60114036807f114a2edc05d80fb10fa20b44398b07171e273c2d2870080ff004435b887316e629e458389dd131e3a3451b82a91746099449481050da501164398b7314f22c1c43a8b45002203f46c1400d8d6e21d400189ed003600b4008800700021adc43a800300fe0b5c43e8b6d1d0620b44398b0710f62f3c4308b45001a042c02240bb930226142b2841e808b263c50c89ab1d1a28dc02586d70b4a3adc75a87b28037001c00886b710e629e4583887b179e218443a8b79168a00b4000812700360bdc0148045149a275c4d28a31114a0aa446c8265037e0f9c28f85ff0e6600ec2408a230c8e01b43648a13084a10842f483ef0446088416585070335011635b887516f200a443e882d10e629e4583887b10c22d14000804500da02ec07d80ea808b21cc53c8b0710ea2d1402280fd81f603464e9812913a1006e00380110d6e21d4001887314f22c1c43d886116f22d1401680010436006c03f802901a229344eb8a131462229415488d904ca0f9c029808d0bfe1e04240827b0c8e1412068c0070d6e21d45bc802d0002000c03f8029024e006c10d887314f22c1c5a280a301f621cc583887b10c2034203fd09713d227b43308d268037001c35b802d00020036036801a800f003400389b300fe1ada07dc8d904ca03ea03fc00d000e27b403f8873160e)))) (q (q (ReplayFast.packedGroup 6 0x2d9c4f188c300c6266c4fc80171cda0bc4046897f0f02012c00880471e1628041d785eb09d22c4c5ba40379036000200ac2ed1ead0026000800913ee297c18089af00720112005c0af14a100260058009002a061401c86b710e6017c583834b03b1005600080090016001c2e086810602061402780150c6600e435b887510e62c445a28a790062016429c802b1d3234e411984ae8063189446540158002001c35b8873160e00e401b866100ae069c1a080f50aaa1a24262839f006200f400a405780021b8c5d98061074e32dc02b80791c0200c2030c001176631c42ef81e914fe01e42628485012a104421f404f8d6e21cc5b38b070a4a0d2c01c89d711760042018c001074e0e7c2ea804e803b00045d98d5c8013132400586b510ea21cc5a28b0714f200740c28017006200e47b9857100be0ac453a8ba31aa6002475e85d70bb2018407f84930f7a059414a405f91761cfc4ee40318002061400e86b510fa2db44398a7910ea2d140058007060200e40188059005614e469c8e9909260ccc34085c11d0607b458a4059944e3d747f740338c3e02f400a40318d021ad44398b07002e13240938009117600c44e8400990e629e458388750696002453a401d80021ad40038185003a13a46468d4f00ee00fc01980010052017a019c001074a396401983c0807f00042748c8d1a9e01dc176833f03d21b8c5d982a1075609bc10c8f090486238416d8aad09761f5c564869a803b000401d887d16da21cc53c8b6700160c0474180390022275c5cc807080230014008400b800a001c35a800b10ea27a45888b45003a279c69781851d7e0bac69c401d93d227c44398b07003a061479a80f1016e27ca00ec00113e23e4463789f306020202005c8bf0d6a21d45888b450016279c0c285391a723a64249825f00a6109c58a400b80021ad44398b07117e27c4003803f13da13a46468d4f049a0bb44e581850f42007402c89f31ee6198c2b9800b0436017e09b8d6c80b3000403b833f03d22ecc15083ab1db6013e04a8f08803b0074000403f800a1ad45b388bf0022061201dc303000100ce470852d00bd00761d28df4800f001c5058033000f00ec52c8a5f0b6a001c51d89f711d600745168f390d7221d443d887310721fbc5838b73056e16d44238c1d05720d6462a8e6d0bfa01a200ec0010076296452f85b5000e28ec4fb86b510ea21ec43987e5108e2c1c256803f030a044424c856f11d239243f78deb06020c84371852d003900fe51d89f7160e010c52f8e6d16e629642da88eb1d2a061424c8d1114ce0adc1de80c4807700040038039007627bc51989d9005e0c0c4c5403b8072001c0c2803b13e2276c30c8a34807700040038039030a1ad443a887310722dcc5ac80db13d2272c181856f186225f2017c6b714f6051a016c00109fa07c2015c54d157d001e015803b000e132452f89f714b200b451689e10b6a160c15886b510ea21cc3f78493007d00ae01d84c90056160c0278a5313de236c4ec86b710ea21cc5838a79005e00fe1a582b1160e29e401f8904809f00ac2c1803b000e132402788df13e2289c35b887510e62c445a280591e1e009439f80e080b327c44ed834b05622c1c53c8d9d007f2e8c5b2803e809f1ad443a88bd00b21ad443a883916b2013a02cc8390b6a2d1406f8b591622001c4f3818500a7001469c81b51a5100ae002803b000e1adc43a887310fa2c445a28b0714f220b40158a53149227bc46d89d9144a39cc7368d1910962b6415880711aa61b342b4871f014100fe4668728807700fc01d4025892614e469482b701a60092015c6b510ea20e45ac8b45000e00ac0278de71496289c3408066809f036c0c2402b800a1ad443e882d10e62c1c43d884710ea2d14588905b13e2279c4f68f9313de1a040868c9b15b22d2417480a70bad001e015800714be27dc4d7803b008b27847ab8fc8807700e45054007800e00ce01d8184800f00fc01586b510ea20e45ac887314f22c1c00384c9030a00cc39f8017005e276c6ce82b114ea15c45d18294806700040c28873160e21ec423870510ea20e482d89f1133227bc01989cb0d020c0c08687a103fe36240b780bd12fa1e346fd89e4807f061401c803b8076278a01cc2ed000100ce00084e9191a416c3718c650a26022c01c80f68057001c0158a5f14b216d44fb88eb0b06132435a887510f621cc4238b0714f239b4256803313c20ac44828071119a1fbc100866e8077230c50280db140500be00b80db0f4227647ba82b1069601c40048db1051d00ae01581850d6a21d441c8b59005d00ce1778000805f000401780db0602280a017c00106022812015c0010602278a003c4c9000e00ac016c8eb14be27dc52c8a5113c23d5c2da82b104061ad443a88730f3e2c1c53c8b350daa2d9461080711aa6023428f8009051e1dec3a685af02f23a5c580402b800e00ac0c286b510e62c1c0168a4916ae2762016c6b510ea20e45ac8873160e036c52585631b3900ae4f888bf139627b44f785b50d6a21d443d887316ce20e45a28847160e037c2568d191092045c0c24007800e27dc0b08a0a80530c0400040078d6a21d441c8b5916ce0b5c0c28059000e001452480118a6607e2003c73f01b6030c5254005857a000600080ac8007191c2388a9e800300140018011000205c4183822705ea) (q (ReplayFast.packedGroup 6 0x14439f804500922662022c001000e007c00486b510ea2d142f1818510e6010c0208fb70a5a14e40128023009a086c1778044809b28640268a36804b232c0394023800213a47108851004612f200fc043030a007c35a88730d0204fc003401f830a010c00486b510ea2d1400f805310e62c443408a031e1e230c4fd802501c1014e4f289e716e227ba00fc043027a00240038053000219c42748285191a1af463284cf07a2032c1248431003d014e02186b50d02061400385e301862802028cb05046d012600288bf01ae27ba022c6b510e62c1c022805f0e7e0d2c47488ce808b001400385e3117e27bc09789ca8087010c01c86b510ea2d140c280450092020a022c02900861ad44398a79160e06142528039005a001435a8045117e27bc06b899880931ad44398a79160e0614016804590e629e402b402d800e178c01689f2808700e400080450d02061435a887306062dcc53c8b07000e178c06680430036274a022c1850d02001c022800900721ad443a887316222c1c53c8049092614e4028853909261ad44398a79160e21d458886810bc6006c4e78a9913b101464f28a9913dd012600385e313ce006c4e8404580021a040c2804918ca195c07a82ed08560112024cae7009100c6000803100a2154c65b4049830a001c004803900921a04366832b008a014600086710dc613a40188a7f0542149c76d859501960f4426f40458d6a001c2f180c30089012600480070d02061429685330062011635a8873160e29e40224031800200c433884e9050a214425e8efd0c7a071457886071bb23d3404a84331aea0922022c0070bc6275c00d89ec80631854151815517821224639402d93ba006e15880e68013001c016806d0012061400d86330d6e21d45a28cd30d9218fc695837f00d1006e0c28007005a18340368009079e34cc3028b19003600c41a885f905fa18fc6cc80608063000469986390e41006e003801b005b002409e8185005a014c0048044805b0004003805300121ad443a8b451f6e14b40c28041005a084c27e887310f6218417c85e300fa00c4178807b0092180430383cd07ea0fe441984c68093198458c868b030e3c9a018c007030a01f402980090d6a21d45a28fb70a5a010443e8b6d10e6178c0288e8300de01ea004c007001201b40c280590c7e014c35b806110ea185c5888b450062012436440098002061402c863f00a60c0c00486b710ea21f45a28b6d0d923a0c024c53900e5002600080390606061402c863f00a6001c35a800918ea21d4439852d10722dcc11a823701120122039c07313cd016601d8053000e178c01c818500b21adc43e8b6d1d0600a40438085011321cc5b9873f0085021e0008053000e0f3c043860d0bb6078c1a8408790e629e45838875168a001c041869900bd020e4f387af1d3102065b3801113da1cfc5264059830a00e401d8053000e00a402a86b510e629e45b98009005e016203fc87316e629e402cc0490086015e02f873f169e354a021c97d139606244f4402f800213f41e78caf15ba256421e82db0afa32340ca9009082619f4064400980a61ad443a8b4510e6001c0368009011e13ac0cf805e80131ad443e8b6d10e62dcc43a8b451072193c741807f18ea1b2c0ae802f13da25f47c889cb13d227bc7f38c2d0d520022017c6b510fa2db47418873160e21d45a2805700b23c7479f8043005e03a44eb407f8f5e1904297407d95ba157408f8b19079501ce39f8a2880df1cfc3d7406b80e60002034c6b710ea2c44360405380a6001c34085e317121adc43981250309014e000800700a600e418186b710ea21cc5a28b0700ce1b8c0078671030a009c31f8c650d92069c2968539062e279c7ff89d080cf29cc08982da801f0004180800e80c31adc5a3800c80a7014c03080670d6e21cc5838273121101860298229000e018435b8875168a399c31f86130ce2083c5eb88950d3e1a74152848304c23902030c0530452001c00086130ce2083c5788bd7112a084c1e48d9b012a0fdc1f884c280a70004003861300c200e418186b710e621f45838a7916e62db4741806700a6015c03483010c2619c42178df70ca639c40e280b31d1e0fc41cb40698d6e016401780d113ad019e5c4800680c712ac00040618002001c309806d00720c0c5c486b710e621f45838a7916e62db4741805300ae01640178001000e01b401c8b8906061adc43e8b6d1d06184c4398b0714f22dcc029805900ae20b443d870510ea2d1434083db0bc6275c4ec8b8f1e1e02a47f38ecf0b4a11e42408b7d089e1d943bf84d905360c040968da1132d016635b887314f22c1c43a8b45146228cc4e988671e1e30847f38ecf06962e8c2408b650bfd015e4c4897b178a2612029c97d1f22272c4f486d3185a24a433083af21422222028c5010001013e24980ee808f22fc4f989e7113e014a020c0411f6d011635a8875168a320c7db4009800a27bc06f8f76800f001c0048a0a800f001c0c28009007b278c461807d140d001e0048a050002002401e890d000e278c4e682b10882206c4cd403d8012281434081850012001c2e0803d13c6230c4fd8cd309262d2463a86b506660cd443a887316ce224458381810f42005c7368141063e01442ec403d8002001c40d86530d022ac4000818500121ad44398b070f4221ec4238bcf0e0a) (ReplayFast.packedGroup 6 0x1c123836d06323e9a005c005000e08e2002c0110046001c0588007030a00140c58031048e00ec00a813a800b0104003812b001e05f40c2853900220034033830f1d5e1fdc54e800503ea1fd444586cf00520bcc2e585b7060a17440e987fb0e8a2f3c3f887b914f2132401882470926178c01d813b00963b9416a83af0746181c1e281f30f9201c43d4800a801b01040038005030a04ac007817d05c2004c00681f4800b001c023804102560044338863f004a1b8c01381f501320bcc007830f0062192c123817d030a14e4249836d063200ec09d804b1d5e405c2e187f50b8a1db43c9889711160014116810314ea09dc0154025800e00c4095800f02fa061400882e100a207d45c48024801b00345d08dca8063001c01c80b0804b062c00380410922150c123836d06322f142e1889680272e24008400f800e02c40038011001e182403581850072091c009803b008a009409d4013800e00e41238185007604ec0098025831600561f4836c80270044007806d0c12004c0e18015007a00e4014806b00f22f04010806317d603b432984a0801f001c058800706da00cc09d8039048e003c03a818a801f00e401f84e9004a00440078c65006100fe00380b1000e00dc17982e106da00cc09d812b0072091c18c81850082011c1a58563120a226444b8c49168a0b7c6098fe71e1e3b3c0fb80ff08a612a438b874b1a9100de0038029016100ce003803b0161004600380b1000e061401b8011031615bc0be849306da00e41238319069600ec636813a80230104003804900520bcc0c2803702fa14e4249836d0266194c008803f007200cc123831903ea0d2c0ff803b0276012c54b82e50f261dac76184cc807f001c020804702fa14e42e0868105c2158c779803f0da60c5412f81f5113a0cd4448882d1b590046003804900520bcc0c2803702fa0db40998011007200cc123831903ea001c023804103fe0d2c249803b02762a5c3ee87930b7a2c445a2879f1da2204a008c0470082001c099866d0cd60124329802905e6061401b817d0a72124c1b682e10ac600443fa8c491a5212bc1bf85df039200e4123831903fe2414173835d21960e1c201403f800e010402382e102fa14e430f8e7106fe013c7574037800e02c40038049030a04cc01f818b0932001c3298ab103ea00dc179803b007204ec4038246807f001c1b68049007200fc01d824706320b8409d8007009200a4179813303fe1a041a58935189a1e5c624866b0cda1c1444c865318422ac404681f50f020e72024c0070162001c01482f3030a01240be849306da04cc09585b50072091c1a581ff0fb90126003836d030a04cc09585b5007604ec024818b093200e41238319069622c2024c007009200ec09d836d0dc604cc09585b5007213a41238319004a0d2c01482f303fe2a5c3cb8705108e314c3308c6500ba07d407b8dfb05261a7a028c0070082011c0958dcb009f1fd40084049800e0db4170813300520bcc01c824706320122015c0070082011c095802b1e1e114a024c0070082011c095820303fe0d2c54b8c4d0f2631243358839168a22646c48fe71d9e308440c4047800e0a9a020c007044d007629c80410d91004e009801c808b13a401282b48003032c0004005800a1f7a021cdf5000100f63448000805b0e840004025991a000200fcbd10001006e7848000802b32dc000401381ea0002005c005067500260f48000800f00244fb80070016298c00a801b002627847ab8185013a2c8c35a8b651e7e005c2ba87cd0a3e1d5439986d50cc217fc59a82b1143a21ec439887d0e0a2f3c53c8b6d00e2354c34c81f3075e38444d781f71416001426488eb0bc600ec4c9804b01fe3b946e0867b0d0e0e0c0ee80650091006e004800b14c600544fb88eb000e296435a887510e61e7c5838a791e7e004c4f08f570562241453a80711aa623345b286610a3e02342ec874d0ed21dec00d85dd0a421c5c0db832880370ac40bc81b7047e09440329030802b00244fb80070d6a21cc5838a79030a004c4f08f5714ea01c4474866103e6184451d4013800200241768a0a8017001c01180091416002434089f7000e178c00a8a2d00161aec4398b0714f2061400d8a59143a41f42498f7d0d7621d4588847d1b961c2c43d8bcf10720bdc83e8a1d14b21a04475899301a60bd44d780130fce1fa43a586550902097455a400b801200545168681000e061400580391eae019c04e4015801227dc35a8873002a06145838b3511d228ec46e8039033e278200ac0150001003e371800e8037006c4f040098086061401e800900861ad443a8b11168a00e40c280250a7234e463a825f008e1ad443a85391622124c0bd887314f22c1c39f802c80130024022803b0086061401c8001003e1ae431f8c750a5a210407a885100fd01260ba80e48013007c022803b000e002402186b910fa2db474181850bc6000401d8049074e013c53f80f920a5013e00088730076013442882ed011201ea026c001074e32dc1cf80f50972025403c8edb06c20d7c55d40498002177c6fa8a7f05a61312022c18500861ad402281270102138c46b404590fa2db40218e830101010e00f8023000d010631f804e80471824035842f01e618a200fc0090086007c0c280070d6a21d45a280411f6e14b429c8025004620e443985e3009a))) (q (ReplayFast.packedGroup 4 0x14cc2b189051132225c44e87f5168a20b40018c5103e9000e003800d00820004306806d003a05f2000c007008e0104005812b0c8200dc179836d000205f400981f5061e061424985391d32003c44588850d5616dc2dc816b082a20ec3fa879d0ae215cc6e28e17096a175c046805b01720354229877b00063a5c36883288027001c0058047008200040be812b030a004c01a818a8027002c0038041001a00040be812b0c82061474c8885160e0db400a824700262414170855f14e5005600680070016011c020817d02561574170856302d5000600380b1001601040038185006e00540fa836d025619041798001031615bc24c846b082a00e412389051a9222642db85b91722142469a40018016001c0208005001a061401b801502460db4095864100720084123801305c213a4142819f000220dc44286c90a5a12f41bf84690ba235d40e48c14802b001c058800b000e0104023818506da04ac320803705e600e412383190696004c20a82e1002a062c2b784ff11d20c6c830853f0a7a225c2db85b90666114c3cf874f0eea3b4a00ac00d006e29cc56e803b0afa015411a802d1526007c0174013801601045d380188023178c006c007001a02c2007c0070082002c095817d061e312a006c007007200a41798007001604cc12381ff0cc6) (q (ReplayFast.packedGroup 2 0x42e0803705e634a42578071013e0e0c0fb857e8017002c0208047111622645b28017046100260038041001a05f429c849300021834004818b151e23a2004c00d0c2e0002002c007001a0014000806d007604ec1f4818b008a01dc00480430cb6006c07c804c8007010400580070062091c1b682e1030a) (ReplayFast.packedGroup 1 0x380b1000e0db4018824706960c640018185000a05f4249800903ea002c3ad800700820044023834b001631243fa85390926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470577 : (runProg 6 (evenMask 217) (s2470577,get4 s2470577 0) p2470577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h63 h64 h92 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470577 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R Z4094 u32 32),Z913,Z913⟩,Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z292 7),Z3866,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1129 7),Z2048,Z2859⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,(R u92 Z1412 92),Z2262,Z3331⟩,⟨⟨(R u7 Z704 7),Z4020,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1694,(R (R Z2434 u109 109) u127 127),Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,(R Z4114 u109 109),Z957,Z957⟩,(R u6 Z1920 6),Z2686⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3895,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1204,(R u57 Z2083 57),Z2908⟩,⟨⟨Z521,Z3964,Z521,Z521⟩,Z1440,Z2289,Z3384⟩,⟨⟨Z769,Z4038,Z769,Z769⟩,Z1730,Z2471,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4134 u109 109),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u7 Z1962 7),Z2764⟩,⟨⟨(R u1 Z382 1),(R Z3912 u93 93),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1275,(R (R Z2166 u105 105) u122 122),(R u92 Z3097 92)⟩,⟨⟨Z599,Z3984,Z599,Z599⟩,Z1519,Z2340,Z3436⟩,⟨⟨(R u65 Z821 65),Z4056,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1768,Z2541,Z3635⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3829,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1086 70),Z4162,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u71 Z2002 71),Z2806⟩,⟨⟨Z442,Z3928,Z442,Z442⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),Z3309⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u92 Z1631 92),Z2383,Z3491⟩,⟨⟨Z876,(R Z4075 u126 126),Z876,Z876⟩,Z1806,(R Z2593 u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z4099 u32 32),Z924,Z924⟩,Z1857,Z2674⟩,⟨⟨(R u7 Z296 7),Z3875,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),Z2059,Z2875⟩,⟨⟨Z490,(R Z3952 u93 93),Z490,Z490⟩,(R u92 Z1417 92),Z2266,Z3339⟩,⟨⟨(R u71 Z721 71),Z4024,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1699,(R (R Z2456 u44 44) u64 64),Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3760,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4119,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u6 Z1925 6),Z2690⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3900,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1220 57),Z2124,(R u57 Z2926 57)⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,(R Z1454 u61 61),(R Z2301 u61 61),Z3390⟩,⟨⟨Z784,Z4042,Z784,Z784⟩,Z1741,Z2482,Z3599⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,⟨(R u117 Z1043 117),Z4140,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u7 Z1971 7),Z2768⟩,⟨⟨Z391,Z3916,Z391,Z391⟩,(R (R Z1292 u28 28) u58 58),Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z633,(R Z3988 u93 93),Z633,Z633⟩,Z1534,Z2345,Z3443⟩,⟨⟨Z845,(R Z4061 u126 126),Z845,Z845⟩,Z1775,Z2560,Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3837,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),Z2016,(R u63 Z2815 63)⟩,⟨⟨Z451,Z3934,Z451,Z451⟩,(R u92 Z1356 92),Z2250,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨(R u70 Z677 70),Z4004,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1647 1),(R u63 Z2390 63),Z3505⟩,⟨⟨Z889,(R Z4080 u93 93),Z889,Z889⟩,(R Z1822 u52 52),Z2610,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,(R Z4104 u109 109),Z937,Z937⟩,(R u117 Z1884 117),Z2678⟩,⟨⟨(R u71 Z302 71),Z3879,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨⟨Z500,Z3956,Z500,Z500⟩,(R u92 Z1421 92),Z2270,Z3353⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1707,(R (R Z2461 u44 44) u64 64),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3767,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u92 Z979 92),Z4124,(R u92 Z979 92),(R u92 Z979 92)⟩,(R u70 Z1940 70),Z2696⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1229 57),(R (R Z2140 u44 44) u58 58),Z3052⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3974,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1488,Z2331,Z3415⟩,⟨⟨(R u1 Z798 1),Z4048,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1747,Z2486,Z3608⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,⟨(R u6 Z1065 6),(R Z4145 u126 126),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u7 Z1978 7),(R Z2777 u53 53)⟩,⟨⟨Z424,Z3920,Z424,Z424⟩,(R u92 Z1306 92),Z2188,(R u63 Z3231 63)⟩,⟨⟨(R u6 Z642 6),Z3992,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u63 Z1552 63),Z2355,Z3470⟩,⟨⟨Z856,Z4066,Z856,Z856⟩,Z1786,(R (R Z2567 u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3854,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,Z2023,(R u117 Z2833 117)⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,(R u92 Z1404 92),Z2254,Z3318⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u1 Z1656 1),(R u63 Z2396 63),Z3512⟩,⟨⟨Z897,(R Z4084 u93 93),Z897,Z897⟩,Z1826,(R (R Z2618 u52 52) u59 59),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z4109,Z950,Z950⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u71 Z310 71),Z3883,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1184 u32 32),(R u57 Z2076 57),Z2901⟩,⟨⟨Z512,Z3960,Z512,Z512⟩,(R u92 Z1426 92),Z2274,Z3376⟩,⟨⟨Z752,(R Z4034 u93 93),Z752,Z752⟩,Z1718,Z2465,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4129,Z1000,Z1000⟩,(R u70 Z1949 70),(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨(R u1 Z373 1),Z3908,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),Z2158,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z575,Z3980,Z575,Z575⟩,Z1500,Z2335,Z3427⟩,⟨⟨(R u1 Z806 1),Z4052,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1752,(R u57 Z2497 57),Z3620⟩⟩,⟨⟨⟨Z190,Z3825,Z190,Z190⟩,⟨(R u6 Z1073 6),(R Z4151 u126 126),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u71 Z1993 71),(R u117 Z2785 117)⟩,⟨⟨Z433,Z3924,Z433,Z433⟩,Z1333,(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3996,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1566,(R (R Z2378 u109 109) u126 126),Z3479⟩,⟨⟨Z866,Z4070,Z866,Z866⟩,Z1798,(R (R Z2588 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3861,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),Z2034,Z2839⟩,⟨⟨Z469,Z3944,Z469,Z469⟩,(R u92 Z1408 92),Z2258,Z3323⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u65 Z1673 65),Z2404,Z3521⟩,⟨⟨Z902,(R Z4090 u32 32),Z902,Z902⟩,Z1831,Z2627,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,(R Z4095 u32 32),Z916,Z916⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z293 7),Z3868,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1130 7),Z2049,Z2862⟩,⟨⟨Z480,Z3949,Z480,Z480⟩,(R u92 Z1413 92),Z2263,Z3333⟩,⟨⟨(R u7 Z706 7),Z4021,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1695,Z2435,Z3560⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3757,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z963,Z4115,Z963,Z963⟩,(R u6 Z1921 6),Z2687⟩,⟨⟨Z315,Z3896,Z315,Z315⟩,Z1207,Z2086,Z2909⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,(R Z1450 u61 61),(R Z2297 u61 61),Z3385⟩,⟨⟨Z772,(R Z4039 u109 109),Z772,Z772⟩,Z1731,Z2473,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1031,(R Z4136 u109 109),Z1031,Z1031⟩,(R u7 Z1965 7),Z2765⟩,⟨⟨(R u1 Z383 1),(R Z3913 u32 32),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1277,(R (R Z2167 u105 105) u122 122),(R u92 Z3098 92)⟩,⟨⟨(R Z601 u5 5),Z3985,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1529 u93 93) u126 126),Z2341,Z3437⟩,⟨⟨(R u65 Z824 65),Z4057,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1769,Z2547,Z3639⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3830,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1089 70),(R Z4163 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u71 Z2003 71),(R u63 Z2811 63)⟩,⟨⟨Z443,Z3931,Z443,Z443⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),Z3310⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1637,(R u63 Z2385 63),Z3495⟩,⟨⟨Z880,(R (R Z4077 u32 32) u93 93),Z880,Z880⟩,Z1812,Z2594,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R (R Z4100 u32 32) u126 126),Z928,Z928⟩,Z1863,Z2675⟩,⟨⟨(R u7 Z297 7),Z3876,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),Z2060,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z493,(R Z3953 u32 32),Z493,Z493⟩,(R u92 Z1418 92),Z2267,Z3341⟩,⟨⟨(R u71 Z727 71),Z4025,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1701,(R (R Z2458 u44 44) u64 64),Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3761,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4120,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1926,Z2691⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1223 57),Z2126,(R u57 Z2927 57)⟩,⟨⟨Z529,Z3971,Z529,Z529⟩,Z1481,(R Z2302 u61 61),Z3403⟩,⟨⟨Z786,Z4044,Z786,Z786⟩,Z1742,Z2483,Z3602⟩⟩,⟨⟨⟨Z161,Z3792,Z161,Z161⟩,⟨(R (R Z1051 u69 69) u93 93),Z4141,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,(R u7 Z1974 7),Z2770⟩,⟨⟨(R u65 Z396 65),Z3917,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1293 u28 28) u58 58),Z2181,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z3989 u32 32),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u63 Z1547 63),Z2346,Z3445⟩,⟨⟨Z847,(R Z4063 u93 93),Z847,Z847⟩,Z1777,(R (R Z2562 u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3839,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),Z2017,(R u63 Z2823 63)⟩,⟨⟨Z453,(R Z3935 u126 126),Z453,Z453⟩,(R (R Z1374 u89 89) u123 123),Z2251,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1649 1),(R u63 Z2392 63),Z3508⟩,⟨⟨Z892,(R (R Z4081 u93 93) u109 109),Z892,Z892⟩,(R (R Z1823 u44 44) u52 52),Z2613,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z4105,Z939,Z939⟩,(R (R Z1900 u69 69) u109 109),Z2679⟩,⟨⟨(R u71 Z303 71),Z3880,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z504,Z3957,Z504,Z504⟩,(R u92 Z1422 92),Z2271,Z3372⟩,⟨⟨Z735,(R Z4030 u126 126),Z735,Z735⟩,Z1710,Z2462,Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3769,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z4125,Z980,Z980⟩,(R u70 Z1944 70),Z2697⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1231 57),(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3975 u126 126),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1490,Z2332,Z3417⟩,⟨⟨(R u1 Z800 1),(R Z4049 u93 93),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1748,Z2487,Z3610⟩⟩,⟨⟨⟨Z187,Z3817,Z187,Z187⟩,⟨(R u6 Z1067 6),Z4147,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1979,(R u117 Z2780 117)⟩,⟨⟨Z425,(R Z3921 u109 109),Z425,Z425⟩,(R u92 Z1309 92),(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3993,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u63 Z1553 63),Z2366,Z3471⟩,⟨⟨Z858,Z4067,Z858,Z858⟩,Z1789,Z2579,Z3654⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3858,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),Z2025,(R u117 Z2835 117)⟩,⟨⟨Z463,Z3941,Z463,Z463⟩,(R u92 Z1405 92),Z2255,Z3319⟩,⟨⟨(R u7 Z691 7),(R Z4011 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1659 1),(R u63 Z2398 63),Z3514⟩,⟨⟨Z898,(R Z4086 u93 93),Z898,Z898⟩,Z1827,(R (R Z2619 u52 52) u59 59),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4110,Z951,Z951⟩,(R u6 Z1914 6),Z2683⟩,⟨⟨(R u71 Z311 71),Z3884,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1187 u32 32),(R u57 Z2078 57),Z2902⟩,⟨⟨Z513,(R Z3961 u109 109),Z513,Z513⟩,Z1430,Z2275,Z3378⟩,⟨⟨(R Z760 u32 32),(R Z4035 u32 32),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1721,Z2466,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,(R Z4130 u126 126),Z1004,Z1004⟩,(R u70 Z1950 70),(R u117 Z2729 117)⟩,⟨⟨(R u1 Z376 1),Z3909,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1237,Z2161,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z580,Z3981,Z580,Z580⟩,(R Z1502 u32 32),Z2336,Z3432⟩,⟨⟨(R u1 Z808 1),Z4053,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1754,(R u57 Z2502 57),Z3627⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3826,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1074 6),Z4154,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u71 Z1994 71),(R u117 Z2786 117)⟩,⟨⟨Z434,Z3925,Z434,Z434⟩,Z1334,(R Z2196 u59 59),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u6 Z651 6),(R Z3997 u109 109),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u92 Z1624 92),(R (R Z2379 u109 109) u126 126),Z3483⟩,⟨⟨Z868,Z4071,Z868,Z868⟩,Z1799,(R (R Z2589 u113 113) u122 122),Z3663⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3862,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),Z2035,(R u117 Z2844 117)⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,(R u92 Z1409 92),Z2259,Z3325⟩,⟨⟨(R u7 Z700 7),Z4017,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1679 65),Z2413,Z3524⟩,⟨⟨Z903,(R Z4091 u32 32),Z903,Z903⟩,Z1836,Z2630,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,(R Z4096 u32 32),Z919,Z919⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z294 7),Z3873,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1139 71),Z2051,Z2863⟩,⟨⟨Z481,Z3950,Z481,Z481⟩,(R u92 Z1414 92),Z2264,Z3335⟩,⟨⟨(R u71 Z717 71),Z4022,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1696,Z2437,Z3563⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R (R Z973 u28 28) u52 52),Z4116,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3897,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1210,Z2117,Z2910⟩,⟨⟨Z525,Z3966,Z525,Z525⟩,(R Z1451 u61 61),(R Z2299 u61 61),Z3386⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1733,Z2475,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1034 117),(R Z4137 u109 109),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u7 Z1967 7),Z2766⟩,⟨⟨(R u1 Z385 1),(R Z3914 u32 32),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1286,(R (R Z2168 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3986,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1530 u93 93) u126 126),Z2342,Z3439⟩,⟨⟨(R u65 Z830 65),Z4059,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1772,Z2548,Z3641⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3833,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),(R Z4165 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨Z446,Z3932,Z446,Z446⟩,(R (R Z1347 u28 28) u59 59),(R Z2221 u123 123),(R (R Z3311 u126 126) u127 127)⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1640,(R u63 Z2388 63),Z3500⟩,⟨⟨Z884,(R Z4078 u93 93),Z884,Z884⟩,(R (R Z1820 u44 44) u52 52),Z2606,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z4102,Z931,Z931⟩,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3877,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),Z2061,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z495,(R Z3954 u32 32),Z495,Z495⟩,(R u92 Z1419 92),Z2268,Z3351⟩,⟨⟨(R u71 Z729 71),Z4026,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1704,(R Z2459 u64 64),Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3762,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4121 u126 126),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u70 Z1935 70),Z2692⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1225 57),Z2135,(R u57 Z2928 57)⟩,⟨⟨Z532,Z3972,Z532,Z532⟩,Z1486,Z2329,Z3412⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,Z1744,Z2484,Z3603⟩⟩,⟨⟨⟨Z162,Z3810,Z162,Z162⟩,⟨Z1057,Z4143,Z1057,Z1057⟩,(R u7 Z1976 7),Z2771⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3918,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1294 u58 58),Z2183,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z3990 u32 32),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u63 Z1549 63),Z2348,Z3446⟩,⟨⟨Z849,(R Z4064 u32 32),Z849,Z849⟩,Z1778,(R (R Z2563 u52 52) u58 58),Z3651⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3840,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),Z2019,(R u63 Z2824 63)⟩,⟨⟨Z454,(R Z3936 u126 126),Z454,Z454⟩,(R u92 Z1402 92),Z2252,(R Z3315 u127 127)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,(R u1 Z1650 1),Z2393,Z3509⟩,⟨⟨Z895,(R Z4082 u93 93),Z895,Z895⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2615 u52 52) u59 59),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z4106,Z942,Z942⟩,Z1905,Z2680⟩,⟨⟨(R u71 Z308 71),Z3881,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1170,(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z507,Z3958,Z507,Z507⟩,(R u92 Z1424 92),Z2272,Z3373⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1715,Z2463,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3773,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u92 Z988 92),Z4126,(R u92 Z988 92),(R u92 Z988 92)⟩,(R u70 Z1946 70),Z2698⟩,⟨⟨Z368,Z3906,Z368,Z368⟩,(R u57 Z1232 57),(R Z2142 u58 58),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3976 u126 126),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1491,Z2333,Z3424⟩,⟨⟨(R u1 Z802 1),(R Z4050 u32 32),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1749,(R u57 Z2490 57),Z3611⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,⟨(R u6 Z1069 6),Z4149,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u71 Z1988 71),(R u117 Z2782 117)⟩,⟨⟨Z428,(R Z3922 u109 109),Z428,Z428⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3994,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1555 u32 32),Z2368,Z3472⟩,⟨⟨Z860,(R Z4068 u109 109),Z860,Z860⟩,Z1794,Z2583,Z3656⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3859,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),Z2028,(R u117 Z2836 117)⟩,⟨⟨Z466,Z3942,Z466,Z466⟩,(R u92 Z1406 92),Z2256,Z3320⟩,⟨⟨(R u7 Z694 7),(R Z4012 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1661,(R u63 Z2399 63),Z3517⟩,⟨⟨Z899,(R Z4087 u93 93),Z899,Z899⟩,Z1828,(R Z2620 u59 59),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R Z4111 u126 126),Z952,Z952⟩,(R u6 Z1915 6),Z2684⟩,⟨⟨(R u71 Z312 71),Z3885,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1189 u32 32),(R u57 Z2080 57),Z2906⟩,⟨⟨Z516,(R Z3962 u109 109),Z516,Z516⟩,Z1431,Z2280,Z3380⟩,⟨⟨(R Z763 u32 32),Z4036,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1722,Z2469,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,(R Z4132 u109 109),Z1009,Z1009⟩,(R u70 Z1951 70),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R u1 Z377 1),Z3910,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1269,(R (R Z2164 u105 105) u122 122),Z3095⟩,⟨⟨Z590,Z3982,Z590,Z590⟩,(R Z1505 u32 32),Z2337,Z3433⟩,⟨⟨(R u1 Z811 1),(R Z4054 u109 109),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1760,(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3827,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1076 6),Z4155,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨Z437,Z3926,Z437,Z437⟩,Z1339,Z2214,Z3307⟩,⟨⟨(R u6 Z653 6),(R Z3998 u109 109),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u92 Z1625 92),(R (R Z2380 u109 109) u126 126),Z3488⟩,⟨⟨Z870,Z4073,Z870,Z870⟩,Z1800,(R (R Z2591 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3863,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),Z2043,(R u117 Z2845 117)⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R u92 Z1410 92),Z2260,Z3327⟩,⟨⟨(R u7 Z701 7),(R Z4018 u93 93),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1687 u105 105) u113 113),Z2415,Z3545⟩,⟨⟨Z905,(R Z4092 u32 32),Z905,Z905⟩,Z1846,Z2639,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,(R Z4098 u32 32),Z921,Z921⟩,Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z295 7),Z3874,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z2054,Z2869⟩,⟨⟨Z484,(R Z3951 u93 93),Z484,Z484⟩,(R u92 Z1416 92),Z2265,Z3337⟩,⟨⟨(R u71 Z720 71),(R Z4023 u109 109),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1698,Z2439,Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3759,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z974 u52 52),Z4117,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u6 Z1924 6),Z2689⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3899,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1212,Z2122,Z2911⟩,⟨⟨Z527,Z3967,Z527,Z527⟩,(R Z1453 u61 61),(R Z2300 u61 61),Z3388⟩,⟨⟨Z781,Z4041,Z781,Z781⟩,Z1736,Z2476,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1037 117),(R (R Z4138 u109 109) u126 126),(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u7 Z1968 7),Z2767⟩,⟨⟨(R u1 Z386 1),Z3915,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1291 u28 28) u58 58),(R Z2169 u122 122),Z3178⟩,⟨⟨Z607,(R Z3987 u93 93),Z607,Z607⟩,(R (R Z1532 u93 93) u126 126),Z2343,Z3441⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4060,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1774,Z2551,Z3642⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3835,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),Z2011,(R u63 Z2814 63)⟩,⟨⟨Z447,Z3933,Z447,Z447⟩,(R Z1348 u59 59),(R (R Z2222 u105 105) u123 123),(R (R Z3312 u126 126) u127 127)⟩,⟨⟨(R u70 Z676 70),Z4003,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1644 1),Z2389,Z3501⟩,⟨⟨Z886,(R Z4079 u93 93),Z886,Z886⟩,(R Z1821 u44 44),Z2607,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3739,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4103,Z933,Z933⟩,(R (R Z1876 u5 5) u53 53),Z2677⟩,⟨⟨(R u71 Z301 71),Z3878,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),Z2063,(R Z2882 u52 52)⟩,⟨⟨Z496,Z3955,Z496,Z496⟩,(R u92 Z1420 92),Z2269,Z3352⟩,⟨⟨(R u71 Z730 71),Z4028,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1705,(R (R Z2460 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,(R Z4123 u109 109),Z978,Z978⟩,(R u70 Z1938 70),Z2693⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3973,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1487,Z2330,Z3413⟩,⟨⟨(R u1 Z795 1),(R Z4046 u126 126),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1746,Z2485,Z3606⟩⟩,⟨⟨⟨Z163,Z3813,Z163,Z163⟩,⟨(R u6 Z1063 6),Z4144,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1977 7),(R Z2776 u53 53)⟩,⟨⟨Z421,Z3919,Z421,Z421⟩,(R (R Z1295 u28 28) u58 58),Z2185,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u6 Z641 6),Z3991,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u63 Z1550 63),Z2351,Z3469⟩,⟨⟨Z854,Z4065,Z854,Z854⟩,Z1780,(R (R Z2565 u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3841,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,Z2022,(R Z2829 u53 53)⟩,⟨⟨Z457,Z3939,Z457,Z457⟩,(R u92 Z1403 92),Z2253,Z3317⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R u1 Z1653 1),(R u63 Z2394 63),Z3510⟩,⟨⟨Z896,(R Z4083 u93 93),Z896,Z896⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2616 u52 52) u59 59),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4107,Z945,Z945⟩,(R u6 Z1909 6),Z2681⟩,⟨⟨(R u71 Z309 71),Z3882,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1176,(R u57 Z2074 57),Z2893⟩,⟨⟨Z510,Z3959,Z510,Z510⟩,(R u92 Z1425 92),Z2273,Z3375⟩,⟨⟨Z746,Z4033,Z746,Z746⟩,Z1716,Z2464,Z3577⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨Z990,Z4128,Z990,Z990⟩,(R u70 Z1947 70),Z2699⟩,⟨⟨(R u1 Z370 1),Z3907,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1234 57),(R (R Z2143 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u92 Z556 92),Z3979,(R u92 Z556 92),(R u92 Z556 92)⟩,Z1499,Z2334,Z3425⟩,⟨⟨(R u1 Z804 1),Z4051,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1751,(R u57 Z2496 57),Z3613⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,⟨(R u6 Z1071 6),Z4150,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1991 71),(R u117 Z2783 117)⟩,⟨⟨Z431,Z3923,Z431,Z431⟩,Z1322,(R (R Z2194 u44 44) u59 59),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3995,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1565,(R (R Z2376 u109 109) u126 126),Z3477⟩,⟨⟨Z863,Z4069,Z863,Z863⟩,Z1795,Z2586,Z3658⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3860,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),Z2033,Z2838⟩,⟨⟨Z468,Z3943,Z468,Z468⟩,(R u92 Z1407 92),Z2257,Z3321⟩,⟨⟨(R u7 Z695 7),Z4015,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1670 65),(R u63 Z2401 63),Z3519⟩,⟨⟨Z900,(R (R Z4088 u93 93) u126 126),Z900,Z900⟩,Z1830,Z2626,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4113,Z954,Z954⟩,(R u6 Z1918 6),Z2685⟩,⟨⟨(R u71 Z313 71),Z3886,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,(R u57 Z2081 57),Z2907⟩,⟨⟨Z519,Z3963,Z519,Z519⟩,Z1434,Z2283,Z3382⟩,⟨⟨Z768,Z4037,Z768,Z768⟩,Z1727,Z2470,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4133 u109 109),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1952,Z2753⟩,⟨⟨(R u1 Z379 1),(R Z3911 u93 93),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1274,(R Z2165 u105 105),(R u92 Z3096 92)⟩,⟨⟨Z596,Z3983,Z596,Z596⟩,Z1518,Z2339,Z3434⟩,⟨⟨Z814,Z4055,Z814,Z814⟩,Z1763,(R Z2511 u53 53),Z3633⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3828,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1077 6),(R Z4156 u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u71 Z2000 71),Z2792⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),Z3308⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u92 Z1630 92),Z2382,Z3489⟩,⟨⟨Z875,Z4074,Z875,Z875⟩,Z1803,(R (R Z2592 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3864,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),Z2045,(R Z2857 u127 127)⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,(R u92 Z1411 92),Z2261,Z3328⟩,⟨⟨(R u7 Z703 7),(R Z4019 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1693,(R (R Z2432 u109 109) u127 127),Z3546⟩,⟨⟨Z907,(R (R Z4093 u32 32) u109 109),Z907,Z907⟩,Z1847,(R (R Z2641 u113 113) u123 123),Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470577 ok2470577)
