import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2390666 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358887647) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 12214919222) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751483038) (lf 139103053766869)) (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 15906250925) (lf 116559507521576) (lf 15906250925) (lf 15906250925)) (lf 7822338331541218279556) (lf 141302345474265)) (node (node (lf 118208171532435) (lf 3424585) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782372) (lf 125357748158536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480331) (lf 1925227)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 12544200349672429617172) (lf 131407411994831))) (node (node (node (lf 1597603) (lf 1157564759124345024) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 15301927012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744829) (lf 53332690001999)) (node (node (lf 663569) (lf 3326247) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 14631206964) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 828750302433935496) (lf 3359063) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579666835947558) (lf 123159664394326) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 68726792478821)) (node (node (lf 10625756950164884652048) (lf 57349) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557187741) (lf 12617996333166656897046) (lf 132507192107217))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 828759099802173604) (lf 12215001142) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602263833815416992) (lf 140202833862815)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 126456051843126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614661) (lf 15369535652)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825655861) (lf 128657893703776) (lf 3825655861) (lf 3825655861)) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 3422871587) (lf 12885991488) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 5973401673) (lf 679987))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 1053944578930204834) (lf 15302008932) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 53332690018385)) (node (node (lf 14295670933) (lf 3309887) (lf 14295670933) (lf 14295670933)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3342703) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 138554572243056) (lf 12416622761) (lf 12416622761)) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 125905424130211) (lf 15704563818) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 999920078253801626) (lf 68726792364093)))) (node (node (node (node (lf 286739) (lf 1153061708313116862) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 12886007872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 35738356260921) (lf 123709890928845)) (node (node (lf 1695889) (lf 3293473) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 141302345375905)) (node (node (lf 10805764245) (lf 3342667) (lf 10805764245) (lf 10805764245)) (node (lf 11363464596172608667668) (lf 138551887888456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738501) (lf 59930565173291)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 120960776315028) (lf 9372026984762366017742))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 15704580202) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 69825498701855)) (node (node (lf 1712273) (lf 3195179) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 106993846205060452603936802)) (node (node (lf 972878685320429704) (lf 3490135) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11437260579116744491030) (lf 131955757547606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 15100813471) (lf 1187845) (lf 15100813471) (lf 15100813471)) (lf 139100906021045) (lf 122609976533143) (lf 132507191877809))) (node (node (node (lf 9740061023700435124228) (lf 3178761) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 828759099802157192) (lf 12886089792) (lf 828759099802157192) (lf 828759099802157192)) (lf 5033746499) (lf 140202699579599)) (node (node (lf 46732801122323) (lf 3473719) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614601) (lf 7449927779)) (node (node (lf 4093878299) (lf 3342691) (lf 4093878299) (lf 4093878299)) (node (lf 35737953542185) (lf 126459138850916) (lf 35737953542185) (lf 35737953542185)) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 123709622509781) (lf 2089213))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 3020251173) (lf 15704662122) (lf 3020251173) (lf 3020251173)) (lf 97926681115941660810297348) (lf 12986944728738600517712)) (node (node (lf 47832446984211) (lf 3440961) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 14631305280) (lf 3691405331) (lf 3691405331)) (lf 5436448843) (lf 6913040457)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 5839151171) (lf 69826438291535)) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 53332555767837) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 14228185172) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010401) (lf 139103322218653)) (node (node (lf 1433759) (lf 3522851) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 138549740404776) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 14563942551) (lf 3211601) (lf 14563942551) (lf 14563942551)) (node (lf 101167217803412) (lf 123159530176596) (lf 101167217803412) (lf 101167217803412)) (lf 1695823) (lf 13355938164705535475754)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 1761367) (lf 9372022478413690945710))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 16912539772) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728417) (lf 12913288357932668928030)) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3342685) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 15302606948) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 999917878962077846) (lf 1153054011731837136))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 9371954918371161194654)) (node (node (lf 10537312403) (lf 3391803) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3424615) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719541) (lf 139653278580836) (lf 106115288719541) (lf 106115288719541)) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 1351717) (lf 1785989) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 15101272279) (lf 2089195))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 12986944727638820388896)) (node (node (lf 10256777044238822162438) (lf 3195205) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33538930286643) (lf 128655746220096) (lf 33538930286643) (lf 33538930286643)) (lf 6241787981) (lf 6912811049)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 51133264076883) (lf 132507192090831)) (node (node (lf 6641602578041397330052) (lf 1187847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 68725718556701) (lf 1153060608667254972)))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 1785991) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238511067168) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 105565196386356) (lf 7449468971) (lf 7449468971)) (lf 98531217821732469624815622) (lf 7181475939)) (node (node (lf 14563942549) (lf 3375445) (lf 14563942549) (lf 14563942549)) (node (lf 31339772796951) (lf 131955623329876) (lf 31339772796951) (lf 31339772796951)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 52232641470535) (lf 7584210993))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 11275477032) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545776) (lf 123710025162959)) (node (node (lf 5570224147) (lf 3391797) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 117659958689846) (lf 35737416605737) (lf 35737416605737)) (lf 4899528773) (lf 13134568224772871192612)) (node (node (lf 120409073885339) (lf 3375457) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552431766) (lf 16913219708) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750412365) (lf 132507057873069)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 48934106603593) (lf 1153054011731607728))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 1786001) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 1843297)) (node (node (lf 117108525670547) (lf 3277117) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 126456320278586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 972891882211803272) (lf 15973802182)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (node (lf 12953526455) (lf 139653412798566) (lf 12953526455) (lf 12953526455)) (lf 132506252353741) (lf 69826572574827)) (node (node (lf 55528894308389) (lf 15301910628) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 14564368585) (lf 1925307))) (node (node (node (lf 253959) (lf 3162395) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 100066832859176) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 141302345490641)) (node (node (lf 12282224791) (lf 3211591) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 827433)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 48933972254741) (lf 132507192058031)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 123709890977997) (lf 210015244632126))))) (node (node (node (node (node (lf 286725) (lf 17114718431) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588483047582) (lf 121510733455517)) (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 117659019165736) (lf 12684992677) (lf 12684992677)) (lf 8412634141899923931268) (lf 123709890961569)) (node (node (lf 118209782145171) (lf 3457353) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782356) (lf 126457259802696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432133) (lf 61030211084387)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 121510599237829) (lf 131407411994799))) (node (node (node (lf 873787397950718084) (lf 1157564759124213952) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389105) (lf 69825498701911)) (node (node (lf 1187977) (lf 3424553) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 972865490509791368) (lf 3408215) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437260579666835947542) (lf 125358687682646) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 68726792478797)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 139101174472891) (lf 12617969311018801217558) (lf 132507192107185))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 792726454291169416) (lf 12482723857) (lf 792726454291169416) (lf 792726454291169416)) (lf 4765294659) (lf 122610245099727)) (node (node (lf 84672462880915) (lf 3359031) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494649641645491191824) (lf 128655075131446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 1286173) (lf 3195235) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 131956428636256) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 6644097059) (lf 13422362629) (lf 6644097059) (lf 6644097059)) (lf 35738356244535) (lf 6510288981) (lf 203416228479026))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 15435874321) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 53332690018337)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 109964048269376) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3375473) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 139654083887216) (lf 12953526441) (lf 12953526441)) (lf 5839167571) (lf 69826438324327)) (node (node (lf 99517413499043) (lf 16107044869) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 1810525) (lf 208915598770268)))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 13422362631) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356260913) (lf 139103322218709)) (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 126455112319016) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 9445746397716005191888)) (node (node (lf 10134659209) (lf 3457357) (lf 10134659209) (lf 10134659209)) (node (lf 103915996881045) (lf 139651399532616) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 61030076801067)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 118761551593620) (lf 9372026984762366017710))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 16107044871) (lf 2751782949) (lf 2751782949)) (lf 141300197728441) (lf 69825364418639)) (node (node (lf 1204243) (lf 3244331) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 1876069)) (node (node (lf 972878685320413320) (lf 3539287) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 123708011454623) (lf 1089553) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 122060287959238) (lf 141303419347153))) (node (node (node (lf 9740205138888510980100) (lf 3227913) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 13422362641) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 140202699579551)) (node (node (lf 46732801187861) (lf 3506487) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013061) (lf 6913024071)) (node (node (lf 6241361947) (lf 3391845) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 128658162139236) (lf 4362543157) (lf 4362543157)) (lf 123709085573325) (lf 139104127590605)) (node (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 119311441764553) (lf 2072811))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 16107044881) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 12986944728738600517664)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 123158187999296) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 925799)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 5839151123) (lf 69826438291503)) (node (node (lf 125905692598437) (lf 17046683653) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117047) (lf 68725987057741) (lf 1711436585126035516)))) (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 14362001415) (lf 100617059377319) (lf 100617059377319)) (lf 35738221944865) (lf 139103053717709)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 139649252048936) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 14563860617) (lf 3342673) (lf 14563860617) (lf 14563860617)) (node (lf 103366241058964) (lf 125358553464916) (lf 103366241058964) (lf 103366241058964)) (lf 5436465223) (lf 13355938164705535279146)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 52232775721043) (lf 1974385))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 17046683655) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695665) (lf 123710025195735)) (node (node (lf 5570207763) (lf 3211569) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 105565330604086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3162463) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954168998) (lf 15436824678) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 132507057873125)) (node (node (lf 15101075617) (lf 12080021509) (lf 15101075617) (lf 15101075617)) (lf 139101174472861) (lf 122060220711062) (lf 1153054011731837104))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 14362001425) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 9371954918371161129118)) (node (node (lf 12147925139) (lf 3440955) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607917) (lf 14631256122) (lf 132504104607917) (lf 132504104607917)) (lf 936859236700815496) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3457383) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974313) (lf 128658296356966) (lf 101717107974313) (lf 101717107974313)) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 29139809902627) (lf 15033171973) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705591) (lf 14564384969) (lf 2089179))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 141302345490653)) (node (node (lf 10671546515) (lf 3227973) (lf 10671546515) (lf 10671546515)) (node (lf 31339638579221) (lf 131954281152576) (lf 31339638579221) (lf 31339638579221)) (lf 7315529805) (lf 925797)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 48933972369429) (lf 132507192090799)) (node (node (lf 8412490009117514285188) (lf 1105937) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 12839366271999003951132) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 15033171975) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 9298154428528259072156)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 109963242962996) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 6778806339)) (node (node (lf 12416360585) (lf 3391829) (lf 12416360585) (lf 12416360585)) (node (lf 34638441930775) (lf 138552693194836) (lf 34638441930775) (lf 34638441930775)) (lf 6375989323) (lf 1941613)) (node (node (lf 53330676293663) (lf 3473791) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 52232641470487) (lf 7584194609))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 101716168335497) (lf 12080021521) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545760) (lf 140202833862871)) (node (node (lf 5570256915) (lf 3424565) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 14631223350) (lf 62126769446957) (lf 62126769446957)) (lf 5436416071) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3408225) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465886920854) (lf 17047437438) (lf 104465886920854) (lf 104465886920854)) (lf 53331750412361) (lf 139104127639781)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 5973401685) (lf 1153054011597390000))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 53332690051161)) (node (node (lf 117110136283283) (lf 3309885) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 128655343566906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1486230763086635074) (lf 15973802150)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (node (lf 12416639145) (lf 131957099724906) (lf 12416639145) (lf 12416639145)) (lf 132506252353737) (lf 62129856929871)) (node (node (lf 88255274378863047984037892) (lf 15435874309) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672799) (lf 15101272265) (lf 1794235))) (node (node (node (lf 385031) (lf 3195163) (lf 385031) (lf 385031)) (node (lf 11611234469) (lf 102265856147496) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 14429708439) (lf 3227975) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286629) (lf 117661166649416) (lf 33538930286629) (lf 33538930286629)) (lf 100344827939109294114947140) (lf 925769)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 12544200349672429731908) (lf 140203907735759)) (node (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 139103322218715) (lf 210015244501054))))) (node (node (node (node (node (lf 548869) (lf 17114718399) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 12483354682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 139103053766861)) (node (node (lf 1302673) (lf 3244321) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 14631108648) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363446580124630417428) (lf 128656283091016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832771277) (lf 61030211084331)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 121510330671253) (lf 140203773452495))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 15436144742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691323553) (lf 53332690001951)) (node (node (lf 1319057) (lf 3457321) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 7181459523)) (node (node (lf 972878685320429716) (lf 3424599) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437233557518980268054) (lf 126458199326806) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 68726792478765)) (node (node (lf 106113677910173) (lf 1089543) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 12617996333166656798742) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 828755251310133384) (lf 12483436602) (lf 828755251310133384) (lf 828755251310133384)) (lf 5570601027) (lf 140202699612375)) (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 129757741613220)) (node (node (lf 2214830107) (lf 3260771) (lf 2214830107) (lf 2214830107)) (node (lf 4362543159) (lf 138553498501216) (lf 4362543159) (lf 4362543159)) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 6644129827) (lf 13422862408) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 5973385289) (lf 729145))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 15436226662) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 53332555800657)) (node (node (lf 7822230220957683957892) (lf 3375425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 116561118134336) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 7584145509)) (node (node (lf 12684861589) (lf 3457393) (lf 12684861589) (lf 12684861589)) (node (lf 864792845495992488) (lf 139654889193596) (lf 864792845495992488) (lf 864792845495992488)) (lf 5704933443) (lf 69826438324303)) (node (node (lf 125905692565667) (lf 16107217008) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 53332555767885) (lf 208915598770236)))) (node (node (node (node (lf 548899) (lf 141304359002337) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 13422878792) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260897) (lf 123709890928797)) (node (node (lf 1433735) (lf 3457315) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 128654135607336) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 8302034753247350751392)) (node (node (lf 14563860629) (lf 3490127) (lf 14563860629) (lf 14563860629)) (node (lf 103366442524836) (lf 117661971955796) (lf 103366442524836) (lf 103366442524836)) (lf 15906611405) (lf 58830516477995)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 120960574849172) (lf 9372026984762365821102))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 16107233392) (lf 3288670247) (lf 3288670247)) (lf 106115557105825) (lf 69825364418591)) (node (node (lf 1543675923) (lf 3260715) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 138550545711156) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 7315693667)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 12953329821) (lf 1187973) (lf 12953329821) (lf 12953329821)) (lf 106115557138589) (lf 122060287959190) (lf 141303419347121))) (node (node (node (lf 13490266249) (lf 3293449) (lf 13490266249) (lf 13490266249)) (node (lf 58827831877675) (lf 13422960712) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 9371954918371161194702)) (node (node (lf 10182836931262867980292) (lf 3522871) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 114912455598217) (lf 7449927751)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 131956697071716) (lf 3825639465) (lf 3825639465)) (lf 132505178595533) (lf 139104127590573)) (node (node (lf 11476983971) (lf 14362386518) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 14564384981) (lf 2072795))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 12986944728738600452128)) (node (node (lf 10256632915856606773254) (lf 3547567) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 125357211287616) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 843849)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 12470386349580669698066) (lf 110620845065368920025317422)) (node (node (lf 125906229469349) (lf 17046741118) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 68725987057693) (lf 17249050861)))) (node (node (node (node (lf 1597573) (lf 141304358772929) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 139103053717661)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 100067638165556) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 9445746396616225063072)) (node (node (lf 10805747849) (lf 3227987) (lf 10805747849) (lf 10805747849)) (node (lf 846777897163456660) (lf 126458065109076) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 13355938164155175485482)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 48934106587159) (lf 7584211053))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 17046757502) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3260721) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 7315693637)) (node (node (lf 102814874558611) (lf 3277151) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954168982) (lf 15705260138) (lf 104465954168982) (lf 104465954168982)) (lf 16040845519) (lf 139104396091627)) (node (node (lf 8265006124671624773776) (lf 12080685108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 1777753) (lf 1085498367919390896))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 9371954918370892693662)) (node (node (lf 14295408787) (lf 3522875) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607913) (lf 123157785346106) (lf 132504104607913) (lf 132504104607913)) (lf 972888033719779464) (lf 13208364209366475784230)) (node (node (lf 6241361941) (lf 3391851) (lf 6241361941) (lf 6241361941)) (node (lf 12416639157) (lf 131956831289446) (lf 12416639157) (lf 12416639157)) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 55528894275619) (lf 15033475168) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 123709622493385) (lf 2089147))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 12282159251) (lf 3342661) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 138551351017536) (lf 33538661834789) (lf 33538661834789)) (lf 6241755205) (lf 7584129065)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 51132995624981) (lf 140203907735783)) (node (node (lf 8412526037914533249156) (lf 1187975) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866551) (lf 12839492372788570325020) (lf 69826438225983)))) (node (node (node (node (lf 1335443) (lf 141303419248833) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 15033491552) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421873) (lf 9298167940976408625308)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 6778806307)) (node (node (lf 14563844233) (lf 3424597) (lf 14563844233) (lf 14563844233)) (node (lf 34638307680279) (lf 139652204838996) (lf 34638307680279) (lf 34638307680279)) (lf 6375989319) (lf 62129722712165)) (node (node (lf 53330676293661) (lf 3506559) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 52232641372183) (lf 13577312605488510795824))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 101716168319113) (lf 12080783412) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595480224) (lf 123710025162911)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 123157516910646) (lf 62126769446953) (lf 62126769446953)) (lf 5973286921) (lf 15839568068)) (node (node (lf 120407194820755) (lf 3440993) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 125359358771296) (lf 1515577) (lf 1515577)) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 6644080675) (lf 12483338298) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401632412) (lf 53332287348809) (lf 811091))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 53332690051153)) (node (node (lf 12147990677) (lf 3162431) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 130857387475110)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703145) (lf 138554169589866) (lf 106115288703145) (lf 106115288703145)) (lf 8265082710607389065360) (lf 69826572574823)) (node (node (lf 95119098552483) (lf 15436128358) (lf 95119098552483) (lf 95119098552483)) (lf 96111964126363120197550110) (lf 1008925627905638600) (lf 1144052859522465978))) (node (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 105564391079976) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 141302345490593)) (node (node (lf 14429905047) (lf 3342663) (lf 14429905047) (lf 14429905047)) (node (lf 33538930286613) (lf 14631370824) (lf 33538930286613) (lf 33538930286613)) (lf 14027432139) (lf 925737)) (node (node (lf 4228112407) (lf 3506553) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 12544200349672429731860) (lf 140203907735727)) (node (node (lf 30239724216359) (lf 12080701492) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 123709890977949) (lf 1720444884026638398))))) (node (node (node (node (node (lf 155655) (lf 17114587327) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 12885426183) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 139103053766813)) (node (node (lf 1433745) (lf 3277089) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 123156577386536) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 141302345474209)) (node (node (lf 7896026205551422750854) (lf 3195211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464594523139899412) (lf 131954818023496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906513101) (lf 59930565173323)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 120960776315076) (lf 140203773452463))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 15704342535) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 69825498701903)) (node (node (lf 1450129) (lf 3162411) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 972878684649324680) (lf 3473751) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437260579666835849238) (lf 128657222615126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 12953329823) (lf 139269) (lf 12953329823) (lf 12953329823)) (lf 103916399665309) (lf 122610110881991) (lf 141303419363505))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 828759099802173576) (lf 12885426193) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644342851) (lf 122610245099679)) (node (node (lf 29139004465171) (lf 3424567) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 138550679928886) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 1892455)) (node (node (lf 1946378261) (lf 3309923) (lf 1946378261) (lf 1946378261)) (node (lf 3825655849) (lf 139653010145376) (lf 3825655849) (lf 3825655849)) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356211743) (lf 6510288969) (lf 25233653816))) (node (node (node (lf 1286277) (lf 3178773) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 15704342545) (lf 3288703019) (lf 3288703019)) (lf 97926681079912863791333380) (lf 53332555800609)) (node (node (lf 1237015) (lf 3408193) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 117660629778496) (lf 3691405347) (lf 3691405347)) (lf 1679437) (lf 843877)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 5704933395) (lf 69826438324271)) (node (node (lf 125906229436579) (lf 16912449541) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372719) (lf 68725987057749) (lf 208915598639164)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 14227767303) (lf 100616656707747) (lf 100616656707747)) (lf 35738356228129) (lf 139103322218701)) (node (node (lf 1695879) (lf 3506467) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 9445746397716005191840)) (node (node (lf 10805764233) (lf 3178833) (lf 10805764233) (lf 10805764233)) (node (lf 103366442524820) (lf 14631469140) (lf 103366442524820) (lf 103366442524820)) (lf 8707854109071898132676) (lf 13355938164705535475786)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 990910679573102740) (lf 9372026984762097385646))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 3288670245) (lf 16912449543) (lf 3288670245) (lf 3288670245)) (lf 141300197728433) (lf 12913153249393488019486)) (node (node (lf 1812111379) (lf 3309867) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 6778806309)) (node (node (lf 1270031589472165906) (lf 3277149) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101717107859607) (lf 15034171488) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 68726792429613)) (node (node (lf 15100813469) (lf 11274616837) (lf 15100813469) (lf 15100813469)) (lf 139101174472885) (lf 118761685827734) (lf 132507057660081))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827026554915) (lf 14227767313) (lf 58827026554915) (lf 58827026554915)) (lf 5570650179) (lf 8265145767599913156766)) (node (node (lf 10182981046450943836164) (lf 3359035) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 972891882211819716) (lf 7449927719)) (node (node (lf 4093911069) (lf 3408231) (lf 4093911069) (lf 4093911069)) (node (lf 4362543145) (lf 138553766936676) (lf 4362543145) (lf 4362543145)) (lf 123709085573321) (lf 9298240007368016167116)) (node (node (lf 93469629776035) (lf 1785861) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148527) (lf 123709622509769) (lf 2072763))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 16912449553) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 12986944728738332016672)) (node (node (lf 10256777031044682629126) (lf 3178821) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 126456722931776) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 843817)) (node (node (lf 2214846491) (lf 3506547) (lf 2214846491) (lf 2214846491)) (lf 11584834534455803985946) (lf 1744981) (lf 132507192090855)) (node (node (lf 125906229502117) (lf 139271) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 68725718556749) (lf 141304224653533)))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1785863) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568160) (lf 8265136760400524181660)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 12416458901) (lf 3277139) (lf 12416458901) (lf 12416458901)) (node (lf 1499191) (lf 128657088397396) (lf 1499191) (lf 1499191)) (lf 7449747535) (lf 16040960235)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 52232775720983) (lf 7584211025))) (node (node (node (lf 1105927) (lf 3293443) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 11274616849) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 123710025195679)) (node (node (lf 3422740499) (lf 3375413) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622121) (lf 116560447045686) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453701) (lf 7315693605)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167352037526) (lf 16107913328) (lf 101167352037526) (lf 101167352037526)) (lf 1712209) (lf 132507057873101)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 53332287348821) (lf 9445818464107209818288))) (node (node (node (lf 368645) (lf 3293453) (lf 368645) (lf 368645)) (node (lf 129204361715875) (lf 1785873) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 9371950412022486253726)) (node (node (lf 99516339626131) (lf 3178813) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 125356808634426) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 972891882211819656) (lf 131407143297191)) (node (node (lf 6241624093) (lf 3457387) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719529) (lf 138553901154406) (lf 106115288719529) (lf 106115288719529)) (lf 132505178579145) (lf 1957999)) (node (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 15101272277) (lf 1925339))) (node (node (node (lf 647185) (lf 3293463) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 14429642899) (lf 3162439) (lf 14429642899) (lf 14429642899)) (node (lf 33538661834773) (lf 139650862661696) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 827465)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 51133264076821) (lf 132507192058063)) (node (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 123709890978005) (lf 210015244632158)))) (node (node (node (node (lf 1597587) (lf 1157564759124345056) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 15301640199) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421857) (lf 1826911)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 117659824472116) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 14564139157) (lf 3490133) (lf 14564139157) (lf 14564139157)) (node (lf 34638307581975) (lf 14631485526) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 68727060930667)) (node (node (lf 10625612834976808796176) (lf 3539327) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557187757) (lf 12617996333166656897094) (lf 141303419363565))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 12214255633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 140202833862863)) (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 125356540198966) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135164195684672269221896) (lf 15839568036)) (node (node (lf 120409073901723) (lf 3490145) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 126458870415456) (lf 35737953558581) (lf 35737953558581)) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 2886000675) (lf 12885426181) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 6510288983) (lf 811059))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 15301640209) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412161093) (lf 53332690051105)) (node (node (lf 14295474325) (lf 3277119) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 15503769766)) (node (node (lf 10805813397) (lf 3309935) (lf 10805813397) (lf 10805813397)) (node (lf 12953526453) (lf 139653681234026) (lf 12953526453) (lf 12953526453)) (lf 8855378520966094717072) (lf 69826572574799)) (node (node (lf 99517145063587) (lf 15704342533) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 14967087323) (lf 2072701))) (node (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 12685025453) (lf 109962437656616) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 123709890961617)) (node (node (lf 100615985488019) (lf 3375433) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 123158724870216) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 598057)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 12544182333624451366932) (lf 140203773485287)) (node (node (lf 56628540153895) (lf 12214255623) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 121510733455565) (lf 17249067231))))))
set_option maxRecDepth 524288 in
private def p2390666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272c3e3897512ee20f441f891b11d231044e380e1024a0c3c0cc842906ee105c4df4cdb81ce0cdc19a82ad18ef26a44d189cf0b5e16b43238531012d19d665a80e71352268c01286870f8e25cc4ba8977108e20f441f89931236261c49e86751882271c0708127024a31dc027858b0b12178c284816300e207a418a8377076a1f9c4f34c77996a039c34387c712ea20f448d8973108e264c4bb883f127a19d462089c701c2049c0268ce1135d19d6073802d005200044d089cb0cea271c602858113a6273c2f385ad0c8a279c30f89eb0ff6332c3fb817d137e03bc40c887313c620c442f8c768ceb039c07081250b1216b40cc85e30cea187c33589d28d0f32d40738cdb139616fc2dd89d3138e038409286870b11336e65a80e719b63374262c0e71352268c01280e1024e162c2d784c5009d336e0738cdb138e170c2e289d3138633b602681290cfa16b266dc0e701c2049c2c485ad009a19cc4e185c713a532d61b089af196a16d43e38975107a246c66d89cb1882271c2ec8cea99b7174c6754cb586c226bc66d87c712ea20f448d8cb5139631044e380e119c233ae37f89c299d30f243fc4ce783f21b6a65ac0e7196a16ba66dc361135e336c4e585c10b76270c672c9c719c70384670c6f913ae337e23e858a99b7039c66d8cdd938e170c64f4cdb86c226bc5f5c0e717d5336642389210b3d335e3f18cd597fe2612669c2dd1376322c4db4cd18d7a1fbc2c34ccf8c46332a654c02d005600a46544ccd85ba26da5f8cbef13762fc419a4c579996315c4f54ccb87921fea664cbe10b3d331e4bc8924998b265449048df81060f74430895d11bd2fd65fa82309987156c5f34c17805600a416e8c16998307b465fc7330d7d32f64f1881713a52fae37786ff17d531be28a8c6e986330c44f54cbb894a135a60ec35d183924ce4c0893297d72fac4ed4cb9859210da61ac02d005230d263bc9a7134231da65bc35d05aa10da65ac6ef13b61bfc25289c290cb1bec4f1483b810620ec4324cb390c220d449a862e99630fac4f58caf87823212656c38506d932ae2a1866e97f70c241c7837917f5329e0168029194d32a645c891b060a1f042bf4ca3994612fa653c5810bce316662c89e6994b187c2d94ca3891216ca650c74300e1327e60289d2993b1ccc3da4c9b8ed21fda451c979114532665d087e6992f07b45e94c958e82324e23e86bc99231d1c3dd4c8f8e861eea634c74718d132361f58c2497432e8445d4bfb97f626ea645c3df0669322610b86da990f27ac642c6230ff5320e25286d89903085c6064c7f8fee31f65ff893898f70ab404b4c79907e24f263bc75f0ec2020a63ac91f0fce210c4c74c7398da239a638c6270cde31be28b87f698db262445c4c6b8c6616b24a5c989129531a63a4807097bf2f7c3fc4c67894a16c2632c7630da9230e461899511c9318e41f897698c322c443cc98110f1317e4bb897911d1312e30f8c4a98bb1bcc4eb4c5b8ff614843fc4c598f9a273a43dc98310f5315e32289ce98ab188c629c7c718a330043fd4c4f8b3e147c3fb4c4d8ebe1fda625c84713261fea624c2d5087d310601680291881311e10b89da988b07b435f4c4388fe01c2620c5630afd30fe1bf87e6987b21044524c3b8f8622dc4ca8968987311cc2c34c378e9a01c261ac5e70b0130ce25585b298631f4c4e74c2f92ea30b64c489869857085c19b4c298f2a1f8a613c61f0b5930961a883349847172431d85ac9843191c2d94c1f8dce2ff44eb4c1d85aa110260dc7570db5230642288c098330b541234c17860a305645c8c13907a30464ba87c6981f0ec40384c0d86a60cda605c843123d302648f8941117d301e4c4891a980b16b431989ce98071fe4600c97317ff26544c94bfd83da0c325fdc7cf13cd2fe61e0833a97ef264c42389730f8d2fd64d380031342020c105885f113b25c444e4bf386d6233e42388ce97e326a44d183f307e2025a5f7c2df17db00ac014830497d7270c5f4c4a517b52f9e23e84d897cb020c416885c97c720a443c812e905b20b443d812e97c324945efc979133123ee4b888fa97b30d445ec4bdd8b3e122436f4bdb8b9616ba5e2cbc511712f661d7844097af129436f48ad92ba22b25eac2df070a0c025e9c6c10d7e142c3a2807097a31b0435f850b09012f262998bc8979f1e1c2998096979b0ac43bb809697971a64390870e97930ac404b4bc7967e1bac5a14bc5931225d24a9c96712a52f0e062857c9783116435e4bbf8b6a16ac5b44bbd907a22e418146058c0a01c25ddc5d30b5d2ee642e8bb780be20b44284bb5904e003a5d9c00f00be209c4c0884e976326544614baf90b626044874bad8de62cf25d5c3d30ff12ea61c787e4974f12942d54ba590ba020a5d1c7e3174320fc4c54b9f8426025c05180a5173b0d6c0944b9b84221b7a5ccc0fd0b5d2e5e2528b95842e1b7a5c9c47d15fd2e46070858a971f2da43e34b8d8dd62bca5c5c3450f8d2e263758ac0970f07b43604b85954e2e0e3758aaa97030d2c5594b7f95660d3c53c4b7d962a1bac58c4b7b8b6a2da42c3847d16f32ddc59085c715f52dde2df85c115fd2dd655a85c115712dce5b88ab306962a525b8c341068a2a625b6cb6d16922dbe3758b4c96db1b9c3798b5496d72c8c2df8b3c96d32d9c58685bf16212d9e2e185bb1641) (q (ReplayFast.packedGroup 6 0x128424e809700460c6e0ef82c5841a0912000c0e700020b1426289c7063626bc1a3834d069e26dc4d989bf191a30944f583c1101e272c21a8cea901f310448c8847132632144e986fd103a278a21ac9a91346000418d89af068e26dc1a789bf01ce0d344d98c2507ce0fa404b85d3094216ba18dc4c5138e0b14000833d01ce0c6c4d9834b068226fc4db8c8b1376203c4e5843517eb2f744e14bf1841e0cda5eec0e71951203e16f802b005231042b18919123e211c4218921117e0c1c1c289e71036203c40c89d313d6278c31186eb13b6085c5ee4435863626cc2e98bf08637131418d89c30dee32d44eb8cbd03da1144360431b80020cf41628bf5139613144e38c41186226dc1a289bf063624644238993009a10d42ed89d319e209240f689d70de6278c4098c8699e310bc16a8bfd18bb31744f14c3181ce26a40128c0d042e276c37386eb13ae278c0f6831101ba2f4a344c6f3170e275a21ac04d058a2fd44e584c5138e310448d883d1276000419e80e70252066421a84d70a6e1a244e9866f183f188c618443581ce0134000833d024e034c09489a91346009421a89bf068a202e4db8c0d066a202c10981870046126c04b44359346009421a84310492307c0ef89db093e008a5fac4c517ea174c4e18cdd196933be2d98195012e190c4e74cb58dee1bec37689d713c632d44ed4bf5898a039c5fa8ced8b5e33764e186ed13b612ac65ec9c3004a1bdc4eb81ed17a12fd6000833d01ce0134094812701a616bc0268001067a039c4d489a3004a128424e802303be202c4db8345137e10d40d3823f041a025a405c20f18191316000833d01ce202c000833d01ce13142ec89c317ea26cc623c34118271bb460989b697eb13142ec89c301ce2fd44db8c0d0dda311a5fac0e1098a17644e18001067a0d145fa89be996b07b435f879f0db12fd64d480250dee1bec4eb89e303da2f4c1d68314898b000419e80e717ea26cc1a089b7098a270c654c6ed182730ac4ed44c580022fd426289b297eb0cf407389a9004a0384092858b0b12058c284807103d20c425f8c001098b0d044db834b137e0cf4073804d025210a419a42c58002039c4d489a30b6a0b144e385c30b7617144e989cb138613144d78347069a0d3c4db89b3137e30941f483e7012e219631c84a10b61131616289c70b8a270c2dd89cb0b86274c2da8001067a039c67642c58b6a000419e80e7058a272c2df85c113a6270c262804d101726bc1a3834d069e26dc4d989bf184a0384210830e898b0cf40738129024e06cc07089bf069626ca162c5b500020cf416289af069a13144d942c581ce16d42d785ad0a62000419e89a913460b1433e863d024a025c07089b306960d044df89b707ce2e7c19c42c581ce16d42d785ad0a62000419e89a9134600944e985c7138612740268129024e057c0c480e101aa06d404b89b3004610a41068341067226da000c00113660b1440589c7182632a2405c00113660b1460b89b7101621944d787c712ea1bbc37f86fd107a276c4e189e3117221045f5c4a3114b1ddc36c4865901600044d982c5182e26dc073802b005221944e587c712e625d4423883d132622e41848bef13760cdc19a8c8b042e0f041fa89bf13b627ac1c78c850dd632f44f34865800226cc60b89b701ce17342d785ad0a623054420c0e717e1202e00089b3058a305c4db802b0052009c1ac835b137e26bc5f589cb0f8e1bf44b9897512f6278c423883d108224844c988b9114a0c1418487c1071e279c40b880b13a627ac3118c850fee167c0be83cb08161bbc28f8bf4858b00044d980e71352268c01285b510ca272c2dd85bf0b82165c4e389d3138633740268cb50252049c0af81a90d12035467089db09b2135c22884790946008c038809704220b141234ce18dce136423e89d699bb21944e585c1138616ec4e38001004a26bc37786f90dfa276c4eb89e308fa1b0435e879f0e8a1b6c0e481f0996b00ac014836306b626fc4db82dd060a22dc45d8847107e264c4c58ccb13d6204440689e313ce1bcc1c789d70fca315e23e8c358e361af2432c5b501ce33742da80e71352268c2d785ad0a622fac4d78c3518ae19f4339863d0252025c02689c3196a276c10a86db0ef2219265ac9a30d8e12c4228858698af039c2da85af0b5a14c45f589af186a26a44d1802513a6171c4e1849d009a04a4093815f031203540da8097004610d41068246986b039c2da85ad000226cc30f802b00520d8c1ad89bf136e0b7418288b7108e264c62b467583f21b8a078c47d0b1d000633a85b5196a00043e3897312ea211c41e8993123631044e380e10bae17644e989c30dda276c61a80f1136d328e3ba86da986b039c19b82170dfe26ba481c1f9064120c61e98c8481e30c3c0788c308cbb277c39089d681e3333c64289bf07a60e744dd40018b6a039c00089a11396174c2e885cd1386274c4e3865d136e03c419a8873078220c442f89a7005a00a44d087c712e625d44bb8847107a20fc4c9891b11d2160461a86fb13ce278c40c880b137e27ac3fc87fb0a4205fc32f80830526106232ec0e7005a00a401387c712e625d44bd8847107a21044c9891b1206160461a86fb13ce278c40c880b137e27ac665861f0cba328a66dc7c718821a1e60389748ceb32d40738675136e0cd41e0868719b6) (ReplayFast.packedGroup 6 0xb7419144ed8e2a1c4427684da99df1d8c6744ced86f2105a675c34b05be0de418046458c8a2962427c84f00bd33961a08a4099c7029c052833d068210dc1ef8a4099c30e3c1a58cdd997a1f9a5d1cba312ed2ed6244845909a520a64148bb499b70f041bb843c99a718cc52c448f891e167a666c97d181615f265ec98b107f20fc65ac9770f8d32c61c787e69953020c3b68863126e257a653c0bb025d2eee07e8bba920b260448243bb88a613fc24243b9877601ac1dc4c9f8fce261442389931755323e2ac8c8e992f0d5c643c217048d303e1d98c0e98ef141c28186bc988f1de410d86da98630d5c1994c13836218443474c05895a22925fdc50d00e218443aa4bf58a1212025eec4ab179a1b642d987790eee041404b4bcd804212ac36c86df0ef208825cfc509090924863bc87b8923f1dd4532491b8d82276245fc5ad098e16ca405c185032210f2302c6070c0913163bd85510f71045e1b181b30251000600089af19d6039c26289bf000226bc08b834d13660d1c4db89a9134630941f383e91016025a45cc5db0d25210e1d7830e901726a44d186fd0dde278c4ed8bcd086b128c36c4117822e10d44d984c5137e1f1c60b8975136e20f41ac88b91241045e00089af0b6a045c4e585bb138e16fc4e985c11016270a21ac001135e33ac0008435135d21066668304822f00044d7811719d5131600089af098a33aa407c5cd0b5d131600089af098a26cc407834f005600a43e38975107a22e45fd480f822e272c00089af0b6a16ec2df89c713a6202e37e89e31352009437c89d708fa1b0435e82850e8601c406f860d0b1d131600089af069e10d608b89cb098a336c21a89c6898b045c4e58001135e16d42dd8ce4886b176467141178ba600044d780e70dfa1bbc4f189db094a1b643bc8c768003045c19e800113660d0426289b6822f00044d98117138610d44e585c11015131608b8bf48003045c4e1800110820d8421a89cb022e270c26289b7101e271c07088430dee275a421c1ed062113161b08c30886b045c4e184c50b6a10d442188bf13660d045ee89b6917f210c08b89c3000222fc4db8345108326fc37d884113c60eb40d68c1c917f13142e685b5022e337421a80e71352268c6068335042633ba421c4c50b9a271c2e889d30b6a1f1c4ba883d1236329a262c0e7180a1312420c9a9004a1bdc37d89d7192e278a262c4c51366274c08b89c30b8e10d40738c47022e270c2e3880b886a045c4e180e7182e304a262c4c5022e039c67644c593a6045c4e185c7086a039c4d4802501c204942c4858b0b5a058c284818900e206d40f483ab062910d619e836106b626cc60b89b6822f10d44d984c51396202c2ec89c718ba247c42188bf01ce000408b85b50bb6274c48d883d12ea307c4df8921068226dc48c884713262e7a405c001086a26cc26289cb022e01340738129024e057c40589c70b76317448c891b123e211c41e8843132625d445f8c1f137e06cc4204c1f86961f1a420c0e713a621044df8921068226dc5cfccb106692486073802b00520c145f78cd29017039c0268001086a26cc26289cb022e049c06a89a3004a202c1a089b7124213542378bf10045248621a89b310160d044db804d01ce000426289cb022e04a4093815f124221044df81a71346321c4ed86eb19c2278c29382d5173e091a405c04d01ce000421a89b3098a272c08b8129024e057c4908841137e274c2df880b136e322c4dd8c1517dd202e4e5880b13a52486073804d000210d44d984c51396045c09481a91242276c60f8c879352268c2518097042a091c15286da90830d2c20389a913a606d42df880b01261f1c4db897f1182210208bc02b00520cf41ad89b705ba0c1445f8843123e202c4e98c5d138e176c08b4c5d8b76310208bc04d022e307e26b84d50ab611f462e4117809a24844ed89a91346128c60f81170352025c64389e30de6275c23e84d90d0a163a643c55b0ef20b2c3dc4c1f809a24844ed849f01ce26a44d180250246035406f8023183e13042ad855513c601c437981dd0d82275a60fc6950b0a1362490c6eb19c2156c4f1480b8b7e305a262c04d0002039c4d489a30ba61314094812702be16bc2d684a5094206244ed8097124226fc16489a9004a1b9c375880b0492275c4f181eb0aae01c2490c9a901ce174c02684c50252049c0af85ad0312101c60281b490171bac4f182cb0f720abc12346898592091a262c5d3086a26cc073833d06b626dc26289c7193e170c60b44c58ba6039c5f48bdb13b6127402689a91346009437386eb19c2275c4f184c10b16035406f802303c22f4a21ac4c50bb2271c21a89cb06c2013400089a91346009461889b7101e26fc40581ad034e1a24124824703da07a44eb80710dce1bcc4ed89e3042a155c04b87770f71202e1b0804d01ce048406e868908820c2c12446899352009416a82cf13c601c4379868908f6275a262c4c501ce01341b0812701c2271c094815f086a272c4d480251862135c26a89b70a06203c03889bf03d20b3c12444c5886a272c073804d06c2049c07089c70b76310448c88471242158c06981291352268c01284890b3e13144df880b101f16ec620891b107a25d45c544c58366307c4e9443581ce174c2d780e7009a0d842e9812701a604a421a81890b5910d64d489a3004a))) (q (ReplayFast.packedGroup 6 0x34fe16e8cb1067e364a480c97912011a0652a85df014e028c030806519fa353469f86810c3a35246bf8a4914ca325c51c86ff149a36662e58ba68d03177c05480a51b32177c3408d589a7f35346cd8d3f0f8d366e2ef8d5c9b2b29742fb8a509a7f29c468d8d951a9a367441185e31a3629d44ba8989130e1f9c1bb87e30e3625dc4bc89991a7e29b405480a7014a368c5228d5b147a0d4421b83c11b35368e3ed8a589b3b178c4ba8989130e34fc5368a59103a292461f8d9c9b431bdc5304d959a9a29c469f8a6d0bbe178c6ae87c712ea26244c38d970fc535762da8d5981fa16b26a6cd1b14ea29c469f8a6d0bbe02a4052806100ca178c5208d951aba35645328d4d0f8e35fc2da86930c39353605480a7014a25d44bb898912f2261c4cc87e30fce1c6c1bb87b70eae1fe41e083c91a9935766ca8a410bbe02a4052806100ca357430e8d998ba21a4a6acca710bc634fc5368d951b2e1f8c4c5897912ee29642ef8d990bee356452e4d978152029c6cb4d999b2a29c469f8a6d0bbe02a405380a500c201942f1861d0d2616d43e389751312261c3f18d978e361eea6caca411a3629d45388d3f14da177c05480a700c201942f18d991b2a365c528861d0d0220742d58a49094a0f2452685c50f8e25d44bb898912f2261c4cc87e30ff21c6c6904d979a3629d469f8a590bbe17dc52e8d971ab335643e34d9794b2178c4ba8977131225e44c389990fc6367438d8a6d0152029c6908baa9b2b29046cc8d1b14ea34fc536806100ca29946ca83c91b2e29226cccd3f14da01840328d5d068a187440e8a489b2b36540738d989b3f35fc5324d9994ca346c53a8a590bbe16b42da87c712ee25e44cc87f90ec61f5c5344d9594ca29045388a590bc6366452483451b2a36763ed8a449b3734843fc4d999a7e29b403080651b2f20746bf861c9b2b30fc1728d939316231c19148cd91da23326c8c0e70b65363e6b58a4c9aff1b9c3768a61149a172c6bf4d598b6a171c5d38a4c9aab03f45204d3f9ab2355469f4d5994b21f3469f806100ca18742e78d589b1b0d8c21b4d819312360269fc6fb1a7e29326c5c0a9014627d404484d709b211bc2594d8998021fda697c5bd1a5d361e05480a70e361c843da876f14d1361610886da9aff1bb46bf4d838eae1fe26c0c9870fc535fe5f38a4c9a7f02a405186eb1a7e135a5f3c0a901462f9a4b2c96712c935f6343857a99a7334c2cf4d7b878a1fe26bcc6fb1aef176c526485f90be020a6bac7b90dda247a6b9c7570f6d35c61e084369adf31f43354d6d927a19c26b5c6ed14c924fe4a0893e9ad31c7c3f14d6788ee1af26b2c71b0f69353e38d86be908f353c51c464581c20d7c09545df908e19142ef8089010a1f4c3274d5b870a1f9a6a7cc9714c9334e6628938908f334c41ec5f714b119162ef8cd30112021432a85f70cad177e2ef883d148219146a78a7114ea334c30f85e3132629b44238d558b963562423c99314da1bcc4238a60932702a40538d5a908f02a40538d65108e264c3fb87fb0eae0f4c52287b91aaa29b26b2c0a9014e028c4c287e30e361eec53686fb17ce29322efc645011202142ef4d638152028c37c84d908fa29826b0c377086d357605280a3067a0d0451e85cd1aaf0384095483d8c8a29d46a78a7119a6187c2f18089010a20f419e8d491492177c05380a5087e11041e083770ff634e666a87e6907b20f46ab8a6d0c8a353c5388a750c3e178c05480a70f8e34e46adc7bb0f721c6c3ab87e319aa1fda69cc5b50c8a353c3398d39104520f66ab8a6d0c8a353c5388a750c3e178c05480a7011202144b98975108e20f44c989870fee1f8c3ab871b0f6e177e33985de9a4b02a405186f71a49355e3228d4f14e229d430f85e31aae19cc6ad8d5d14920d5c6afc6fd147135766ae884713261fec6aa83c5148935764c28cb10dfa28f41a98a389ab7029c0528d5b1326211c4c287e70fc60ddc38f844114d229243ec837f1489356e05380a50ff635541e08a45087e0f145244d598df629326abc645011202142efc5df0ca5355668c87d914d1354e33587e71aa330b449d4d4f99a6022404286010c16194a6a6c43d1491352e16e83009a930294051833d068a290407e85cd0251351e07e880e881b10343354d4581c20d92669c06500c2334c2ef86169a8707b412447ef8152029c3dc87ef0f69350605480a309ad34fe2528a649a5f150c3344cd399a634ba69ec3211a772664463c979118d25464bc89509a7302940518d3781fa0d640944bd9814e0294043808517b2101421e4d3581fa04a25ecc0a7014a2f62699c923131225aa698c59f176a15ea697c089010a019403085df0c361f2432b4d2d814a028c695c33d025131e663c89769a530ddc3f34d278dfe28e2692c4d91499348e66289729a431d5c3da4d1f8bc61a4268ec5630af5346e3e98a589a331d643fb4d178eae1fda68ac5630af9344e10e86de9a2330541844d0f814e028c37c82491471343652c87cd14e1342e4cf88eb882e211642288ea9a131d64683c6230fed3416172822b0641340e17283229a030d442204cff864208a420a48358ad220a22fac4f100be215441a892f0be933f63e68a5899f715942b38bb299f31c843f24cf787922f7e1908bdf118d33d63fb8cf38eae1b62415c98310552ee65dc808299e3) (q (ReplayFast.packedGroup 6 0xe4024401b8036025a00cc019012d005e00b8096804728b40114981942a008a4bcca11004525c6504802292df2804011496d9462008a4b5ca1d004525a651a802292cf28a4011495d941a008a4a4c9fd0045251e5128022928b2884011494393f2008a4a0ca05004524de50c8022925327d4011491793e6008a046c08d0045022e0458022808f011c0114045808a008a020c041004500de01b802291c7268c011408f811e008a021c0430045017e471805e801f238c00748a191c62282041c937010520de49b8836911324dc4444877926e21da426c9371099223e4ae888e90ab257442a483992ba20e2419c95d106522d64ae88b4911725c4445482f92e220ba44bc971112d21ce4b8887290d725c4435484b92e2212a354c9830d51241e4c189069153260c454489593062252434c98310d123764c088dc914f2604453489b9302226a437c98110dd24364bc890c921726244b548d193122342476c995121521664ca885890c323b443048d591da2352291c9410a4524564a0892889f7259c27d486392ce218a3e1c96f0f8524364b687c2921725a43e146a992861aa2448c9490d51223e4a286a8911b251c354456d922e15b2445c9150ad9148e486852289f7242c27d41c7911e071a431c88d038d218644881c690b3222c0e3408390c6020a42ac8610105017e42c805e90a7214c02f483990aa017a007c839001d20de41b800e906720cc007482f905e003a5eec01b17b92f3600d8bcc904f00ac4134bd9875e2f62632c69f18c937160238dcc983f0d646e24c139036304a60bc341182d2f3e2df8c1e8a8b011c5e740ef807603ba161c09f05850b0604f82c0833f02740cf41a1813a0682067c029019d0afe04f82be83b700ac0ed40ed807603b2103c03d040d081601e8204841300f4104420b807a082a24ac03f0929126601f8498892f00fc24b4467805a119a232c02d08c911ae016846a88d300b4234404b81421512013c0270095012601380488a8f02842a340cd805203326f0c27b1bf5370e1ae8de09b7302a46dc4bf5806a2fd25cfc035173d12ce02384b2895f011c25744b1808e12c2027c041009d1576054855c8ac302a42b0455f8152157a072c03101c90b6605382d885af029c16b4bc9808e2f22110c0450441041e0218106890300d424042db814e0b6a0dac0a5036908960228224844701141114485806a1212241c0350905121e01a848683ef00cc0fb41f3806607ca0fac03303e907c601981f09a3713fc68d4dc19b8637021ddc0350775209e34b86a10d46003c0ed88271302224a721c04d025139060d986909c7f06b42204e3d8a6a14a43dc4e3b8f6614ac3dd4e398dee2be271bc6df03f22f7a71ac6f3162538ce3738b149c63013426b4e2f88a21b7a63ecd0718fa19ba4abc96712ad38b625285cf099d261e4c387c6996b25e42da8cb49c570f643fc4e29809a04aa713cb11161a2da4712cbf71a0d388e18088bb92f222ea70ac1eb0d7d25564c4895490bb149c36c48519c2e1d94041885d1306214470a87250e46017a710c47108ad387e23d86c4930f261c4ba4e1d8ab21a4270dc7370e7201c242dc85b0105386613a83009c2f17b41cb87e69c2b1f943f18397072a17ac02f4e13853e0a741904e1187b6383e31487fa9c1b05541814cb39966020a42bc05f126e215a705c1670d19382638f87e49c0f1ecc28387b89c0b3464701ccd51ad1380607383249bff36441924dfd836210f2415c82b001d23ce4b888f291e324444c188f09bf7072c0fb4df9809a04826fbc199086d37d63ab8df389121b6212ec7d904b9261e4c489870fc937c62aa868c9bdf1d8c3fb4baf8a8e2ebc0414ded88e21af26f5c1990cdd37a61bb87e49bcf1f6c5874de5903a156c3dc4de3893611c426a4de1873a2ff26efc071194311ec35e47518e8a32823a7c74f00de1d4247bc98111ed377610b83329bb70b941e9836c9bb32eac3fc8dd7878a2aca1ffc21d06750ff61ff809107f937563e38d230b49374e4c5893d0bda1f9c0a7866a9ba30f6c6e7c62d0ff537361f98bc88c27185430980709b97183c30880708c43188433785130b3d37260ca84009b8f16dc68e4dc587d203e419a4dc38fa61f6c5704dc1967636fe3ea8ad29b7b2b6c1bf8af097a32f446ddc0350d8136e6283855c9b6f0b941e1832092d725ac3e14db583c21afa6d9c741166131ee0228c7a9b630b2c3be87b89b5f00c401a858a9b4f286404b4d3385be0b745584d31832216ca692c6970d322d4a42dc98110b5346e22984e4932700c40b28c6892ef1f0c699859e924b00c401a858c8fdf1fbc48ecd1b14e91fbe53287ef14e229843408a590bc6249452e85f714a2158c2dd86f30dee29b45268d870fc6262c4bc891d0af611642ed8d24924b1fbc5328a610d02164403080650bc619642df86230c3a29c43f980a7014a028c04289f50de61bdc37c8a6d149a28e46c389930fc6208c4c58c9712f225dc3e3833d0bb2369a3f7ca610d02164452c80a90146178c2fd860114ba2da452885630de61bdc5368a4d0f921fbc53a87570c461fdc4cc8979123a24946984da9891236a26d6c08301da21844ae88749b570b7c1804da981ce168a6d3c129025602f40834da58e421f8a6cec71b0fc5366e2f18c3e993b02a4053876f193935364bc891c929b25e44a64d498792) (ReplayFast.packedGroup 6 0x11642bf438187022cea431c4510b650e0616f89dd10c62a141a68ec30c52189c58789cf142e295c59c86f90b862cc43e3897512f625cc4be8c0718da255461e8bff127e3afc5d2885f10b62204458838112161c5473a857b0afa111c06580c9176e20bc27781bd0ce233ac0cf4e758bd217945db4715869a13a616f8e748703212c58785c314ae285c4e7834d05be1ef42b28567105e074c67583051b56032c2ba8381033e2edc33885370a7e13a42a08027166e0b0c11887cb1d2e06fc59a87570e293b0e542834d161e170c3e3897317fe1fdc37c8b3116721d5c3e58b351a321d8c59b8b33190630146fa8e969d831be437786ff0dfa2c4c58a8af91632129464187410ef21b7c35f81c91776088275fc3d50ff21d9c7334cfb83a6075c67d4ebd8aca159c4144ebb81fa04924eec9dd15093ae607e8be893bb27747254eb794c6288c5dc4eb58dfe2c0273bc6bf1cee2baa759c5cd1ab127764ee861f10c62a147578d991d631bbc5994eaf8dfe2bf2756c19f0ce127764ee8b3a9cef074467549dd93ba2d1473b8a869d571bbc59f4e778dfe1bf473b8afe93bb218c59c89dd15413aa623e8be9094a162c08584d493bb277437786eb0dda2a3c64a8a7e9d4f14fc3344ea38f962bc24eec9dd078a0de43fd8999133e22ec6318845069633ac3e3841503a208bc360847d14393a860e886be9d330de4545834b1cfb33ac117841493bb39f44ee8ea50b8e28745268ae30dfa3a8c58349dd8b6a36bc16f8a8b14ca27742e3834d13322c0c45d847d0b0e162c30980c50e9a0c140e886c49cfb39f44cc8c631d423a64752cd9917d2320c29a81930ca53a8e4fe8741180a1af46fa847f0f76303c16986130fe13a664f987c7067a39141a68a7f0df6173407e8a8f0b5a04a46028e989d432a2c74dc34d0f8d39f63fb875713ba320c36c84ad1bea3a5c74d8e7b0df639f274fc6c10d7a3a7614281f09d371fdc3ac8b369d2f1d043d84df598ee15724eec7f70eae27745328aef1bea1d043d887b305a6184c63b8e969d3306243294e97981e1fc274ac0fd066939d61c081d7060137d63fb8e751a321d8c5aa486390c637d459c44b78b6e158c4cc899d1a9a331c25b890c9beb2cec58f8aa11bc22da43e582df161e2a1459a8563069a3a1c3e38b3312e633145ff859f1bea1fda66cccd912e53a4e422899e9d23231c6e64e8f8e821afa746c2bd06921052745c12f019e21ac43e4e8987a60c8a743c69f0ec6242c742c9970fed3a0e29984ae9d031d5c3d84e7d8f962c1273ace750eba39ee3e58b5a9ceb1f2c5a948639c9a2ce45508863167539ce23e8b0a96ef1bf45b148639bc2218c541834d16ee266463187c716f21bf423e8e7516512dde3fb87570f962c9c68c8763165239cc59248639bc2218c3de8b77150e16fc73d8999198e318c2cf8bcf0f8e122453e8e450d961f2c5458d130db21b7c1578e7d0f1a2a3c29586fb14fe11f42ec84ce9cf71fdc3ab87cb151a1a7c68c8a8b1ce62a3a5bbcde110c639ec4cc8c6316ed39fe2df87c69cfb1d043bb86bf0d7a07c423e847f05a615743dd4e7b8f7a1fdc3ab834d165e16fc3e587c7166a25cc34f8cc5166639e66f9859e90c72a1416f8e79121615a42b58b2f139e285c52b85bf069a1f1c4bd897317fe1fec3fb83d707aa1d5c3e58b350ec61d94599885f105e1b6c0e9825303f2218a73cc97516ef0d343e386fd0b7e2ddc73bcc95168539d63a086bc9ce71d0435e87b10db211f423f8e718a4e1572737c6f9150539b61eb83d5177139ae43588529cc7028404e866e9b4f29646d344b7927e167c25b8668801f119c00788f4896f1134289857d0af6032425b84ef1cc539a616f890a9ccf1f2c59a4e658f922ce2731c46711de23dc41486a3092d39861ea8dac9cbf21cc42f4e5d93f2396e48589969cb3067c72bc839110d146601f8519092e003c47e4e5588c615ea729c6f915093946441819e9c9f22040cf4e4d950a392e37c8b309c9319ac63885e51771391e723834f069629da723ca7d069a2a62722ce45068e0d3454a4e4594ee0d0453c4dfb93f22aea4c4c3791311378659d8b2f1baf188c58f4dcd85ca0c826ddc58b08a216ba51ac5290a62135a518c3c306fe1052516c5bf150514f62a0853d177128a626587b4944b038c1d6830e94432b0c3908abe943b2a1c2e38a7e94332d4437c8a9280d30aac15781ce80cf01a403386191249284629884b2940328445004a15878a0f4c5594a118ff627e46eb4a0d96be1c845a84a0993f22b1468c8ac2940b2d7c5a88af706fe33e2500cacb19962ac24f4c9e916b61c845a649fd806636ea4fcc3d30ff5194601980310621193632880930c9927d60c9810693e7028c02749e98e3e1c9c5a549e18b16059c2c349cd954616fc54f49ad808e011437149838396260a4d1c1d917a92656188830f050607ca4c4c2df06920764180434387860d0c20a498384f607c2011c9e5004526064e6898092f327244bc4971938225c24b7c9b912dd25b64f4896c92d727544b5496993da25a24b3c9e112cd25764e2895c929326d44a4494793ba251a4a2c9d91289250e4d88942928326f44a0493793a224da494c9ad1251245e4d58916808300bc0204037934a00da471c02511c5025e0198de0809f00bc02740278136009a024c09b0091009e01c80268093)))) (q (q (ReplayFast.packedGroup 6 0x385c6ad85eb1e863d04790400d9ab617ac1c287e51c2e329c4cc88d31ab617ac1c287e51c2e0f541eb82df0cb61fdc42884bd06e209b442b8839115e0954004800d0ad912f61ea83d307ae02ec097887d10fe212c44e888b10aa20e40068c9b03ae13a4138820b117a30f4013c231097a009a653c8d3078a0f541eb82df1e7a3d0c7908bb704da329c1b84f21933224f44418f2117493d0e1ea83d70c4e2e947a0cbb71e7f305438a4f3d933224f443f887910aa220479dc6271e4331bc0cf866e9e3b0da47908b471e3a2a4a799c1730cd53c861b48f211e663cda79cc2df070a0a641b588d311aa22ec4c88dab13461f940e88d4f16793cb616f83851e72316c4cc8997117630b44688edd09d2356c1b685ef1e5a21e44274f3985be0e1442a885b10fe3ce46ad87e50bde17c44278bf389d209b45f988b69e730b7c4c589851176233c796836c9e6f2a1c16f8385069a2e3c4ba8973185a23445ff87e506d61fe438287d716812e3e5438a5d13aa15bc5c786ef0dfe1bf459f8aff16863cd67248c051dee320c07d80f7179a1de400c80429e670b7c1c285e71ab626144678bff06da0dac3fc87fb1dd70a647754f318e160952775c6270c52179c6ad898b18c622ec6a682df070a3c7451b89f710b62e942e18ee7112621ec7948e45025e3bac02c80cb0d560c1c797c1bb03b53cb616f8edd06063cae064812e9e53159c064857c9e433c841b44c4f8c56313a793c51f0b3d33263158cc919353c861e283d507a60f5c1e087df06ce3c845438a3713ee29e453e85e70b86356c4c58985131e318c5ff893f0f8e0cf428b8f258c463c8e74a8a829e430f541e983d70ade3c7450d89d314b62af41a68f1f0f8e2e3c2e286ef15fe3bdc59f4f1f869a0b7c1c2897512e630b463688d11ab61f9438a8dab1dba0c0c27c81d3019215d44278853105e23b443c88a70d4a04bc12a83709e3b0d3478d45178cd61fdc33481990a2e10ec21f885b04fe22041df8143033d3c6e2f38d5b1e33262c774cc631dcd116e3138ee88703216c22d8ba486d30e041b487cd15593c5e555875d154d3c56554875915553c4e2e985ad01ce03f46818a949e231be4552445b909e116c4154f0f8d3a1a6c4154f0d8c463b7a1b4c38106d23c2e3e68b449e130d241bc83c505be22dc63688cf17fe239c1b6836b0ff21fec20b817b05321484783c14510b63c1644081a09da3397c0bf832286d33b44782836916c93bd62b28567105539860e6825a984f0f5c730436995220d341b48a90909323144cb83230ff6039c613436994de28bc2e187c712ea31b41b48af5078a0bfe17f8cea86d3170c3e3897518da279c5378a2f080e21646d589e714de170c3e3897518da13a42038a2f10b20b0c1ea83d712e62ffc4be893f1dba14fc3138ba51cea216c427884919f60f4c5638359078225ec61e8c0705be0ddc1b4890b0872070c15a82310af6117c01348598b861f1c4ba8c6d09d23b744be893f12e62ffc0e982ff1dea0f5c1ea87f50a7d0da62b18b2b0f7a101c2e187c712ea31b42748edd12fa24fc4b98bff13ce29bc51782df05860f041eb83d307aa0da429f8ac70c4e0d6407e8cfb067207e442c4f058f9a0e02781c73b0d7d3c062b18b2c9dff2bdc1e18ac89dfb1bbc5ac4efb8dfe2c2a77bc0fd1c913bae544861f0c462a0c07e85ad0ba61bdc53f4e498ba612942d7453f8b863bac0cf8e4885870b7c2e187c712ea31b418280c909d23b745f6897d127e25cc5ff897b187a23443fc87fb0c52189c77b8cfb10b62e9442488811162213c43d8e75033e04bc33883730a7e15040df8027058608c277bc29305320a741188373025e1bfc43e884b004d3bce14c8bb899f7170c3e38975180e3bca17fc5c30f8e25cc5ff87fb0c4e18a43fc897518da3b744688c0703a600ac16f8ef711a2301c0eb81d303b200ac16f85e51cea33ec42b8ba512161d9c3b58299111a111c1b582ff0afd3bde7778ef70aca15ec77cc44712153bde419882f10fe217c097829906e53bd62e187c712ea31b476e897317fe301c3fb87f90c52189c1ea8ef390b6217c5d2884f1cea116c777882e9de3170c3e3897518da13a476e897d127e26fc5038a470ff237641ea885b174a22044278e75033e03f433885ad0a7e174c5714eef8ace0324666445b8aca116c2bd4eed98c6234a67fc97312fe2ec44228cfe9cbf0c8c7098e5f01dd3bae440888310b639d4774cc6f0cd13b9e2e187c69dcb08bc6d54ee3969a1d645a54ee195e21d645794edf8ac6168276ec2df07063b6e06583029da30e043e68ed116c93b660c4843c9dab006c00b80449da32a4458d8ed50c3e188c7688b2a9daf0c0c0a3836c9dab2c6c548834d1d5225cc5ff87f70eae1be45a786ef0dfe2d5c5848e9d88fa1b6c36086bd03923a72454c87b115209541b88ed3815e04ba754c7c70df21bbc37f85b50b7e2d3c5ab8b091d522caa768c6ef0dfe2d5c6cc8b089d9325d44bf8c6d11a221147644ecf8df22c4a764c2df078a0de47644ecd9176318c18187c7018a16d42c445f593ce29bc33585f50cdd3b2e14c8be49d930c0c1b68415082e02bc0a282b7019e21ac42f438195420e045974ccd999a1f1a763ca870dde1bf459f8b43094a320c3a087790dbe16c435f81c901fa0882762c76f0db13b0e3ac8baa9d7f2cfc3ae8b4293bb) (q (ReplayFast.packedGroup 6 0x2fcc2f9814b02aa0db418188d39176234a496c34d07ae24b22f9c5f3107224ba496cb1105be0e1437c8b3d125a262c45d8c6306061f1c06285b50dfe2e4c2c5492d96220e1437c8b3d14b6274c16f8d5b0fca178c76688d3111e055418188c112fe1f1c2da86ff11222bfa447c4f905be0e142f9892d126224bc43c805f09d209b439288b706e204bc004800b01761bbc44788ec8cc33c7416f8369070a198475c8a81146e26bc79088a90ff626644cb88bb185a23446ad8e170fca0db41b585eb04da3c8e429886b112e3c8a79ac01912853c8e1368f35019e0c1c0dd8f229e6b002405783071e471adc0ed48a991523912790c9af146e0b7c1c28e6b1e421fec4cc8997117630b44688dab0606356c1b6836b04d206ec05785eb10a6215c41c8897115e21fc0ed812f19f201f412a4f219cd627dc51b82df070a18a43138f211316261445d88cf17fe0c0c1b6836b0ff202bc7654f218c4e18a473589f7135e28dc1c28d5b0fca17ac32d87c71de70b7c4ba897318da23445ff8dab06d61fe413a8ef29d730d3475c4ed7815e033a75cc88d1cd630ea753ceb314a539ae16f83851cd530ee16f83851d723c8416f83851ab61f942f185eb17e630ec76b8d5b1d4e196c4dbcc17136d3ae616f83851d723c864c589851176233c5ff830306da1fec05786291d153ae616f83851ab61f942f185eb17e630ec75c8ed78ff626644cb88bb11a22fb4181836d107202bc43680ce9d73187c3118ea71d66272a753cd5b0cb615b43e34e6b9c2e262c4c288bb119e3b5a5f9c2df17e5394673580ce911b293c4e389c914a20d342b687c70b8e2da437786fd15f22c5479a8b188adb0b7c1c2897512e630b463688d117fe356c70b836d0ff617ac314856c8cc33c741b486611119389e4c7893f0cd531c62f58ea6911b0f4c53c83c10e1a0cf44468a8107a629e445483c514fa27dc51b83d507ae0f043ef83670c42262c4c2898f198e2ffc49f87f70a2e17ac2f68e9515061c1e3838c710a3e067c2d2859f110215ac43780ec8e0f0f141ea83d307ae215441d88871226067c33787970a8e12ec2d2859f0172309a310ca8114f222a44fb89af146e0b7c1c28d5b1c2e1f942f58e270fee26644ce88bb198e24fc74a8a830c4221a45db82750e0d18864388883174a067c3104e2793ee26bc51b88511bab1f5c5464ca790e23c845d28cc7175f147c47cc5a50b3e02e407648a98c3e188c7598a828e1b0f4c53c83c507aa0f5c1e08a7d13ee26bc51b83590e1a22362df8f228e1b0e143e3897512e625f46168c6d17fe24fc6ad8e170fca36ac2f5827509f51c1e18380cf0ccb02b42b585a089f72edc27d8ba48c4319bc31085130ad603b42d2466186d23c741a6800c8a770b4c3dd45398a7619ba27dc62708b631bc2f58e590cdd12663848254801b0f4c006898b18c6126451f87c70b7e171c3778a5314963bdc5314499870a0b7c006898b11760c0c6d581d303a2268c2748bed131e24fc4c28bff119e26344ab8c6307aa0f4c1eb87c70b7e171c23486ef0dfa016c0a185ed018e05340a38371089e27fc5098a0b1dee288a227c5c7089e19b46378bae889f16fc2da861f0c4e1fd4041885f115e20bc12a86a5121a113c387871b093213ec7598b791646148e23e86c489f729044dc8abf17a62b1224ccab71ab2389a234c3d30b7e171c3778469141e27fc5098a0b1d72288a234c385131622ec6d581d313460b7c18184e917da263c49f898517fe233c4c683d507ae11a42f5865b0ada2edc42787f706e22e94453876504a911a61e283d507ae11a45db8883174a067c3138c6f0cd911a61e283d507ae0b7c1c284690fee126429c87650cda22a4728449990aa2e9443688a9019e02cc057890d0e160dc2234c5c707aa0f5c16f83850c4e198442a883b174a21b447a88a9019e1c8c00580b3015e11a448683710e1a13ea006c3d507ae0b7c1c28d5b1c2e1f942f185eb1876003445d8c6317da36ac27483031346074c5db8857107223e443687c70cb61994067800b016624340038ba50b7e171c3778499111a214438387f70a46267261dc2df070a293c37c8a5f187616d42e38891149530ee3e3897518da0c0c062858d08fa22f637f8a4a909b26644698d5b0bd6385c1ea83d705be0e146d584e90ada074c5db885706e22e94457862704aa21443fb400d909a003225ec3c507aa0f5c25e484d85be188c450884d17da16fc60a48a1807e00ec2df8dd4909b356c2f583850fca385c2df884c912311f42c3488b83a62eca426c62311a60f141ea83d705be3cf47908bb709d209b445b8371198a04bc2b580b50b4100366ad85eb0bc6385c1e283d507ae00344e58a130df22c8c5bd84bd8f8e25d463684e9176e2e943138f20801b0f141e983c1097a0034503820b13fd12f64df89b704170d6474a402788ee161a006c99911a6356c2f583850fca385c1ea83d705be003425e865b0fee2144013837104da2edc42b8ba5115e25643af82550e62071461d89a2804f1fdc1ea83d307ae0b7c1c2856d117a22dc61e88ed1116075c3978271194e04bc004800b1e82326c4468891109a228410580269e83020c42f888d10961b4c0134ca790fa21fc425889d10aa326c01381c30415222e5db8857174a25643af86ad0e6115b616f84e9060620e4057887f025d12f61eb83d5078a) (ReplayFast.packedGroup 6 0x27dc3af8855110e170c1e28a7d0eae0f040cf83591d2a2a0c2b187970db219bc2448cd28a7f1fec1e2853f1e8122861c18e0c8a7f17a43fd83c507aa0f5c1e089f9069a170c7788e9b12ea25f4636893f17de398c29f89ff1142284c1058a06800f001c3e68a909e3b0f4c7928a7885ff13e45db4007800e1f3458d40078cb6197c00382ff013e29bc51f834d1d360f4c4bf88450832291c40c8ead8dfa29aa17fc65b0c4e0b7c1a68ef11d3625d44b98c6d17622fbc73a82ff07a627fc72b40078c46187c0038a5301fa16b42e988bc800f17942f4865b0c46189c314861f05be0d347788e9b12ea31b44688bef1cea213c43c8ead0586001c509812f01fa0db42d683791e393ab672b8d5d8f9a28ba02bc0c700ae3ab44fc8a79156e28fc2e18d5c9d5b0b7c31486270c463ab451b89f7150229e42e18e450f8e0f4c5d58eef12e62ec472f4ead8c463ab458d8ec116193d1e182890b0eb207643544ead9d5a028404e85c31ad93ab616f85c306d23a6c4b98bb11d5a0bfe161803b007a0ca44ff42c3869a170c74d897518da2fbc17f82c29d5b0d3474d897518da2fbc4be893f18c6189c31483d307aa0f1450a8ac713fe206442d84bd158a22042a08eac8703074c1824057818e015c5488a8107021fec1e28a7d10323d165478d191ba90e062e189f7135e28dc16f861f0c52189c3118a8301fa16b42e98a7f1e4a1fe437d8a8f103229f472383791dde1f1c4ba8c0718da23446758edd06d606ec134829907013c961e083c514fa0d647924057818e015c3fd83c518f23d0658d8ae510323b9637e8b1898f3170c6ae8c791cc535763fd83c507aa0f5c1a68ef106d23a6c4ba897d18da24fc5f7853f0cd619a45178a07033e20644418a2b0a822eda02bc61f0c46015c58680fd0b5a174c37f8af880af187c0638f3f00ae35747724d6d8ce231e663c8e9a80af187c79f80571abb3574050809d1ad93cfe2da8d5916d13b966ae88e91e7e0de41a484151d3625d46368ee49e7f188c79f89cb14260b0a79fc61f01fa16b478ec5d3069a3a6c4ba8c6d17de0b0c42cc6ff14150b0e1a688590585015e2e18d5d06d2015a6aecc631d350da61a687c7178a3b7202bc93d0c460da402b805d1aba2d9c509834d0979357630f8d5d1de30d3479f4369878a0f5431186270c520da45958b671396284c573881910b63c74594436986d20cf41ac8ef09e3b14f44408eac9de31fd41e286270c52187c778436987823a52063c0c706d22a82744c3870fca09b41b54e5787ae0f545d24be58cd619a40cf84f31cad145e1728e8886d3031c1b48aaf17ca2a7428b8997185a3c742f18a770df21bfc7a34517818e0da428b8aae8cc31fec1ea83d70fce1f8c334845b070e13cc5dc436f86d60dbc176812e8a2f2f9454e8a3b13f62a8c53b87df06ce19844c78c2d127e3d044fc87fb152a0f041eb83d5078a2a641ac8f450a2e1be437f85e31e8f2a9454d85d911213d1674a89cc9e83187c3118a9f0b9a3acc54a8e4505ca329e1e988488cc32f9454e8a3b13f626cc5518f410bd617b47a289f90ff61fdc54a83c107ae0f541e28a9906b23a544e68a9f194e2edc1c387e50e4a19827a2c61f0c46196c54f85cd1d662a5472282e507a61f1c4b98bb11e870c8c07385ac9e832f9454e8f1d94ee1f8c38d8ddf8df21bfc5528c9315352f965508be5067a2a8c2f38a3b136629dc7238e45069e170c6ef8f411332265c4ce8d4d198e30b449f87e70fc61bbc37f838707122a9c54d8ef7153e188c2b18f1c9e832a8c64287fb153e187c07e85ad0ba63cf637f8a9a9e7313f42ae4ddf8b86179c51d89fb0fbe0d9c1e083d707aa377c4c2898f17fe24fc28b86ef0dfe188c5538a9b1dee2a7a6efc3c10bce1f9c3f183770e3610ec21c81ad147a26d437c86fd0dfe2a945558a9b05a6377a5f2cbe514ed3c8651e8017003600644a44f1d9b8e168433584f71d7320e44438171033d393e28f8c2697cb2a8c2f38a3b13f626cc77385c312ea25cc4be8c2d17fe24fc3f387e308b60e1c1c48be50ff21fec3148e4f0ece1982727cba501062edc4af87290e461bbc3b64be5947627ec4d983d707aa2e945db87230cc31f5c55440c78cc2031c59d484d8b7e2cb2063c661150a0d34063456d8bce2c3a063c661150a1984597866106d22f9406389cf14ae15b43e385bf0b8e1bbc58f8afd1d4a2cca274ce6308b619ac42d814d1c9d031e0638be488d3058c095444f957e2c8c5808ef71691031e1ea83d307ae15bc16f8385139e285c52b86f9109a262c4c68985131e22ec6318957119e2ffc49f8dab09d20c0c3e381d103a611a437e805b028617b40a680c7028e113c1b8484d878a2ba41e98abb14ae285c4e783c1109a23044bf87c70b7e082c58f484d9ab6178c16f83851d9a2132739cb150eba2c625f2cf1b161d19863308a93069a2f925f9c177016a04ba5f2cf1d0cc22d1c1b4893115252e4e3eb8b5e92632c7416f83850df22d44498898b1176318c18187c7018a16d42e38e730b1524c637c8b51163a356c2f18931118225fc3e385b50b8e22445854931870a2c7437c8b5105be0c0c062858d08fa3bea330cf1d06d21984543892d925a0d3452d89d314360b7c1c2892f1316261445d88cf17fe0c0c1b687f90ff6316c0a380af1e7205ec5f2492f85be0e146ad87e509f2))) (q (q (ReplayFast.packedGroup 6 0x33463e385c7178b324c5854b7b869a0de437c8b51168e0b7c5bd85cd1876334458580c50b8e0c0c5e28e9a96f70de41a682df0c023b3449e86f916a215bc51989eb168e2cb45bd8bcf12ea25cc6368cc519d60c0c0e980c50cca33442ec8b0b1cd6033c43388291cef122c44a4e6b833a05543354e0d88fa37562e585869aa3001c697cb7715253346300858898771804448449990fe22bc35f81d1060e03242ba812f121a01f40e2c1c509312ebe45d8302971f265c61688d11ab61f94744836d0e52052c2f94a2d950a1d646ea4a1d870a2a3c5428f45132e30b43f2871f1ba9257e5d08d5a925b2e8418148a98ebe1da45628b0716523bdc5aa48958ad2167a446c02900560c1a412cd5b1aa219a229ec0a10a791c36093812902be06d2383c95f15211aa62b1859e889b113424b462186f23a322a1c3c50ff514fe293856089d314b4272422b8e661af2006c82b1cad001e003800d1436274c52d8a87069a2cbc1158b11171e3cdc1eb83d51e3d08ae2b7892c801b031c00387df103e1e4c4118407070a0b7c006834d146e27dc1158a810bce170c6ad898b130a263c45d88cf17fe24fc2748f1d0ff20db4775836a845700341a680c7000e1f7c40f8823080e2a142b7834d135e28dc1a08e45067a0e1416f822b1332265c45d8c2d11a2356c70b87e50bd614fc744836d1e460daa29fc56f07820f5c1ea8e95145a1882115c34d115227dc51b83411c8a0cf43c983850456356c4c58985131e22ec467893f0f8a13a63fd83d507ae0b7c22d86690cd613a472b885b060e2254440890f033e016402d81450a8e0dc437b8f2e84571fec1ea83d707821fdc2b789f7146e17ac2f68e95150616fc310898b131e331c49f8706801b001c1c28f1b045626644cb88bb18c630b45ea87c70fca074435b871b001a2a0450e8523151108ae003800d1e362a044fb89af146e1c3464287f90ff6316c541861f0c5208ac3e385b5143a196c6ac8d991ab629e4545898b0d9e3a42115ce6b070a25d46168d5b0fca17ac779400d800e3c6c115888d1e360032115c0070ade0034735856f001a30ea003c0c7000e266445d822b168a2a1c37c86fd167a2d0c3a088191ced08ae11580071332318c29f8a911636170c74d453f9332318c4af844f9d36170c7608b6886d3229c12a422b8a7e001c4cc8c6304562a4474d85bf0b8e1bbc5958b091d4a2d5a115c53f150a001c4cc8c63133e211445d80c71d3616d42df85c70df21bbc37e83690d5208ac5608b5507a6206474c8aee84571bf437786f9069a231c45d82df104a20642278a1506460c84073822b17d2150a412cea5160d1aa64cc88bb018e0c5c6ac80fd101e14c432981951d2a0d64227882486d31bf41a6864d1d8e0da42fac3791cf9113e227874119a21afc23e81d10a8733ac354453f800e266463187cd15220d3475443838b7a150c69781510cdd001e0038383168a2a1c29f861f1e1637847558d990be921be3e68b2e8beb1bfc57f453f818e1fec1e28aeb10322d0c68c87cb16810e0e29f89f9000e031c7068823158e0d6454889f9158e1fec1e0856f07063a545954383869a29bc51787fb078a0f541eb87f713f216fc3e38ef112ea25cc4be8c6d198a24fc1c185f5033e22044378baf10b53c9637f8b089e1312ac36c4e0d8a7e383406387fb078a29f440c8a8f1a321f2c5464ecb843e1b6a764c19f10aa221a706c53f1c1a1fea763cae710322ca2161c2c30f8d0e0e3fd83c507aa0f5c16f8383114213a41814e0d818e0f143e68ae9103235b637e8b3698f31bf459446a995c62064583453f8c46187c003853f0b8e1aa45488b2b161236645b3c6ef16ad1aa62e386a912bf1f3454246a98c3e1bbc3e68de115fa36645994369878a0da229fc6230c4e18a430f800705be031c29f8a2f14de2a4440f8b2b069a3a6c3c98eb312ea25cc56388d117620f4c5d58e131cbe0c8c1908083017202d40ff895f12160dcc385876c8a7f14fc2f186230c4e18a430f856f05be031c3e68de1142e295c5428eb30b9a0d3474d8abb0b1225d44b98ec907a62eac0628c6d17622ba472f832306420c1470988190012002c05c81ff03b22e9459b890b0eb21aa21b4c3d306d220645738eb31429228616f88a08a7f188c31386290c3e15bc16f80c70a7e2d9c6f08a17150a2ce4759834d1d362aec4ba89731d920f4c5d58c6d17622ba472f83231b9a384c40c8009001602b405c81ff174a3d1c59b4b678c46187c16f87cd15222cac1a68e9b1d6617344b98ac717620f4c7a1453f814202746b68a36897b1be45764369958a3acc5944007818e001c5a28a8706d22d9c3fd4369818e187c543834d1622296c50d853f06d23a6c4ba8c6d11a231e43fc8c5b19a60de425e4cd385be0c0c1b6836b019205ec7654c79950e2d9e1e284bc8a7f16d45b385c515fe356455e8bab0a7e2bac40c8b430eba2e9c59f453f950e296c50d8f0913123b1c59e44bd95d6206402bc6fd1685001e063800700ae2a1458787fb18f217a42f289cf142e295c1a685c31d36318c25e42c392fa24fc73140578c52189c4e78a1714ae2a1459c8b0f0b863bc474d8369058625f41ea83c51cae24fc42a8ae91cea221c40c819f166e14f43384007818e015c00387fb078a14fc5488a8114fa17a440c8a8f0fee1d7454589f914f228dc3fd83d507ae) (ReplayFast.packedGroup 6 0x205c3f887cd1b65287658d87cd161d126630585f71671012e0638f0b0bea2a3c0258a1d145a26bc51b838505be26644cb88bb185a23446ad87e50f4e0dac1b685ef0be21c6c393883910ae12645444df7860615dc3e34c278b763b7a5c7c1bb04d2095250ec9af146e196450e8a2d945a1fe250ec38505be2e3a025ca8f143a3b343fa861f07a629e41ea83d7151e27dc4d78a3705be19646ac8a830c5620ec54288fd1d522a042dd85631c9e262c6a68cc7121a3d3425a86eb00963ca468e8c27088e263624b85a28097393c4c288cf131a25944c588bb07aa0f5c41d89131cae21ec1c282df0bde17c46fb804b0e561e741378267060e3cac1b84ea9951e3d347548f489d9b176c7a641bd837a076a75dc7e50e3e3aec5464ec19d420c1a75dc7d7150934162dd85630b42302e69187c6974f07446a7492f95e21f5c57448c18cb217ca454c27f05b117d678580c70bea1bf41c282df0cb228ac4f18a6b069a1be445485b51d363bc44ba8973185a31b44688bff1ab61f9445084f910ae256439888c106d61c143fc48c192ea30b46ad83850fca31b41a688a111a21be41eb83d51e3e223a454c34d14d6278c515838505be19644548ba7116e23044678bff13220dac1b687f9053205ec796892e974f22a41a6838514d628ac30f82df060603146058b19174e2ca46828d59158934161a6838505be0c046828385174e0d3416f830301921fe462d8ebb1ab6262c4638ed09d770d3476e82df070a0c0c2bb8e9b1dda334a5d3c34d1dba18ac2dd8e9b12ea25cc4688bff19a61fe2454c6f9169a187c45488c112fe3a6c37f86ef160e2d547608ba7165122a61e28af307a62b141ea83d7069a29ac4f18a2b070a0b7c18180c511522c640d98ebb165216ec76648a9869a0b7c1c28f568beb3c2c2fa88a90b6a1bf41c28a2b13c629ac1a686f91d363bc44ba8973185a31b45ff8d5b0fca1fec3fb88a109f239b442b876512b21cc27acc1b31d753cde1ea83d71d9b3c7c74d4e9d93e63cda454c0c71e161bf44544e4f9ab61e9c6fbc5f10bde39b246ac8d5132122a651589e314d6393c5948e9d16323b3445b88c117fe26443fd89f90fee356c2f885ef0dfe1bbc4548df69d9b0d341c282df17aa0c0c06281b31d762b141e989f91a0b26644638d049d770d6475d4e9d869a0e1437c8b4d05be3a7418180c50b1611f47664e4f869a29ac515838505be3d6458c85bb0ac63a6c4ba897318da33145ff83031dbe19942cf87fb13f2393c3fb4f59869a0e1437c8b4d05be3d5c74ec8b717fe1fdc3ab86ff0dde2c1c74e8b549eaf0c0c0628c0b9ea22cda3e1cc0b0f853d560d9868e9ea7158c5404f0f9e1e2e927a8c5f70b113c3e78788ec9e9f1f3455d4f4d8df629fa785cf0b0e0d3d2e31e86391da93d263798a889e8f1164062857e9e8b0f547a1c7610ff130de3a58c369e8306cc1ac843a9e5f1f2c3e68b348bbf177c7974f3d806200d44e4860b0b1d177e05280a90bbe1a5279bc1b30ba234da2fac6fd069a2bcc1e287fb1332267c45d85f49e5f029405486929e47182c2c44f1d807e00ec2d14f138f9a295a788c69f12153c2e37e8ef396c21f3459b4eeb8b8223e2766c6ff160d3b1e5778d9915cd3b062dd8b371d522c622fac8450be93aae2ea8ea98bee22426efc5cf174d17d62fa8af297cb17ac39487e297bb17b441fc3890fcd11ae23588f310a51e9e1c3844f8e561f92063c83f0fbe113c5578aa314ee031c411881f0f4e2f9430f8623153e3cf45518a770dde2f745538e45190636643ab8a9d0ff230047734be58f4e29dc3fd8999132e26746318c2d127e1bfc54d8407147626cc5518a770dde2a9c754879f0ef21ddc6ef8f21153a05b42f385c30fce1f8c1c3838917c93aa653b86ef154e320c4e687c71c8a1b6c36c821f0946307c79047a795460f4c54a87a70c3e188c5ee8a9e9d2309d43f24bdd947a29dc37f86ef15362a9c2528bdd1a2616cc08189488f4f29dc37f87a7153537de1ea83d7107639b44b083870eda24c639287e48f4f0f045518a7712621d5c3cf87a70fee377c4cc8997133a2a746318c2d127e179c2e18ee70fce19ac19e83771bed24c61e98a9514ee1bbc55386f9154a0f0451d89fb136626d45518c830db61b644e6821d043e127c25189ad1e4203fc19a833d0f8e25d44b9897d18c630b45ff893f1ba619842f38a9d08fa3a7a41fc44f14ee1bfc2278aad14ee031c41f89311c8d20fe2278a9b15462ab441f8a9d0b8629dc55780c70f8e25cc5d88bff1d220f144988a989d33174c6ac4e918ff6321430f8f13153d3a360ff8dcc9263206437e8aaa907f113c53b8f11089e031c41f8e4710322aac4988e7d8df62a6a61dc6fd14ed24c62ec8c3b154120fe2278aaf14ee031c79e883f0c022a8241fcaa308fa24c46ea8999139a20fa498c47d1baa2a7c3118c85078a2a6440c8aab1a322aa439d8c92889f001c22789311525281650287d71675389e0f286be96f7389c6ad4931968e0d3478d8930889f001c50c800716ca2dec0038b471526113c4ba8c6d018e34bc40c8af719d635460e88e8e99ff1f3459d4cd18d4a20ba5bdc00715260d345b28b4705be031c6a8881915ee0de437c8b510e8233444ba8c6d19d62dec30f8e6b1d662b241e18cfe9cd71f346f04b7b800e2a4c5b280c71aa2206457b8b7b1675)) (q (ReplayFast.packedGroup 6 0xcfc7ad89c90b761f1c4bf884512e62ec4018802f002a004c008896d071e3e6409181991f2e105a7ccc9b905ba05dc4e0833f002a004c00880e706463e5e1e183c912821f544f64f5b802a004c00885d71eb635427b4cf690ff53e5637580229f271f3c4a04f91925a1f927c7c76510b53e264a186f91f113e361ed832302fe1fea0bbc177002a004c00887db126d113e1ca844e9a471f1c69185a29edb3db44ea4035806a00bc2ad85cf09b13e264fe89d8923700d401986f712353cf625184d29e6f16ec3e346518022005400989790bae3cf20bbc013002200540bb8f3712d905de4de865113723e240bb8f8d136925262f787e282ef19644f683d305ca26ac4d28025070a0d044a48177060622dc45d8bff1762233c4c587f913f2316c1918e1306da3a246ad87e502fe216c27c814b109d05de1c283d305ca26ac4d28f8f1ab6327c4c58985118e2ffc467832313f2316c1b680ad02ee165c72f4f8f8b6a005400980110bc615dc6a8897892930e141e982e51356269401289870f8e25d44b98c2d18da23445ff8d5b1d121fe44fc8c5b114213e466985f28ca326f44dc8015002600444ea8f8d12923db432888d89f1b00c40198daf86be0c4265ac3411e35236632c8015002600447c688d912f2262c65a8dae9e671894799492581d6168246cc9d5002a004c0088f1b1ab625e42f18924873320e446c83989f1b00c401986511dce3c6c4ba89b5185a34a41894f8b91da25ca328c33d068219444da4f89802a004c00887d3126d3e1e1eb8e0e9f0b16ec68a4f838832053c20a44f189de13c468e4f819efe105c0a8814d1a293dfe0ab81531a293df62e985ac9ef7090c4d84f798ebe189c3fb4f77842a0b241594f75870a261a7b9c21307ce0ce27b8c5d118d624da7b7c3d91c261fe27b6c015002600442f185e7124a25e27b5c0110026005449b4f6998b632ca7b3c19901ce00c401785b502453d961e483208d6330b435887e29ec71be44a14f618ede320a358cc0712161ac42bd4f5f8dce251a7adc5f7126d3d5e36c86df0ef208821a1c69b0d3a20a215ec2bd06853d360958127030a06d229fc4d50a7e1362231c46308ba2eca7a0c8ed13093cde00a801300223cae3e689369e3f17242c4473f8e7e1cf40384f0b81c20c3a768c06d00d61d52767c37706250ede1da83b700e13a0622884b29b673d4459d4bbd86462ef44624d9387920b746c98ba898871efc180496b94ba006400b896a945b0e5439787e4937f1a74170890a911f0c8c14d8324891716242c581691885013e02684d4801b0034063804f091616d437c89d7143e297c79b8ece911b006400d804289171aac2da838507aa0f5c16f8e9b12ea31b4446848b0bb61bfc5258a0b1e3d122e2da8e9b12ea31b41a68c2d1ab6228416f8385111a1f9446883d70cb2175c527888e809f1be44df804b018e0d9c00687df09160ee440e85df07a60f040278abe937f012c0638367001a1f7c24583b9103a0f4c1e08a2d13e61bfc4df8ab4945b012c06383670fbe0ee440e855b145a26145ff81b30d2a1a4c0b4861f077e1fdc3a28e80937f0d640d9843f025609fc0b283be8917012c063848b078a0f4c1e085db1b65122e1e283d30782012c063848b0df22bb440e8f568917122c1e283d30782012c06389bf1b671bfc571881d1da126fe00683c507aa0f5c6d98a15137e281c523834d1e3e1f1c37785bb1e5536ce1a6800d07a60f0402580c7145a262c45d8bd503a220742ef86bf13fa36cc3a881630bfa10ec1ac8aba945b031c025881d0ab6356c2f18f0a8917012c0638a2d09153b3e76785d51e8128b61e28a2d0bae2b92516c3d3078220742eb8a2c9de31dbc36d448b801a0f1402580c709160d344e08a4915ca1be45768ef108fa22442f1860d1ab61d444c586c5117607445ea448b8096031c40e83c507a60f0424586f91ead3d0637c8eb49e5b262c6ad4f258e361ec2245c04b018e20741e983c1145a122c37f8ed19e822ad26a8c031006a163a516cf41156d122e2ad881d0bbe330c017848b03661eec34a82d30c1a1824038448b903a177c3a8860d1b6500361e283d300960b7c0638ed10b6a28b41bb8d51145e29bc4f38ac715ea0d3474d897512e631b466283010606074c0628f25163603242ed85d103660d644f98b09165604842b180e71dbe168c315848b00193b3623f86bc93a317ec52c89d09aa31be47a68377069a0b7c2da8e9b12ea31b46a88300945b0f141e983c1145a3b32792c5d51e4928b61e283c1145a1a0c2fd8ae90bf6296440b843d05a627464e88dca945b1be45164ed18096031c1e283d307820d9c7968ed114e22b1c57a881d009f06cc1ac843f04fe0efc0b481650d2a04ac2ad804e9da31be41e283d31da2205c2ef8aed13b20ec47ad81b31b963d762ac86949da3205c2ef83c507a63b4430785fb15d23d6e607802f006226e40d9835902553b461e287cd15d2205c2ef89fd1da2303a7abcaed1e822afa796c3c507a60f047968ecc9b6720746d987509e5b1be47964db3836236ca796c8170bbe3cb47a6c7cd16613cb640b87410fe20f141e085fb102e2ba44e88dcb03660b4c21e4f2b95ce3bdc5774f0b83661a52778c6ff15c53bb67898a6e9da3156434a842d191d3b365638af5103a3d02754c2d30f6d393e06f85889b6710f43d78694945b) (ReplayFast.packedGroup 6 0x164405380a50146021436e8a511f523cdc37f833d1472091c0958129042e3f627d4cfd70dba29442b18fd5010e021404489751b12301c61686231f513f5e36e8a5103b229347ea8a650b22029405180850eae3f5c79b86ff067a28e46448fdd825604a47ecc0bd020d3f5e2b18087010a02244ba8973180e30b466285a11e1a3ea67ed8da714ba178c3f785fb0af629c46b0c459186a1f8a36ec1d9149a02a405386dd0bc629642fb86010df629745388a6d0c463ea44ba8d89185a1d5c6b287e28dbb07645268fd514ca3f6c6b085a10b4a1f042448fa912e636245d887570b221bdc37f8a611472322436e8587148207e423b8fd906493ea60ec8a4d1faa29942c880a7014a028c04287c70dfe0cf47ec8a39048e007c10b8107025135860ec8a4d1faa299405480a7014a248c6638915185a26644be86f70df61bfc5308a6d14721fdc3fd875707821ed4644871b0e8229045388b8b0f8e1f94524833d1ac107667ea8fd70fde3f6c5308a650b2202a4051806509ae13642448451090a3f643e3897512e631b45ff8cc50b3e16943e080e70fee1fec3ab80a50146021c0428089024604a406280e101aa3c847d48305148207641e48a3906c629227edc0a9014a187c311868d14b93f6605380a50146021c0428089067a04a409580bd020e0384494821d1e42091c1a68a389faf02a405280a317ce135c26c8a51091211642b18d2b12462454603897d0afe1f1c062833d025534ae2b180a9014a028c2cf85a30c3e188c0738a5d0d1a178c2bd8c0712ea34ac3e34fd58b221b1c05480a301121bb47408a4c9fa703842c44e8189ae3a0426c4fd185aa1eca7e7c84508293f3619b822306693f1e188830d02ca3f1a7e5c30d074b0e941d380709f930c4418686bf0d8205942858fc7850e01c228fc6230fee167c28f84969e870a447a14fc58fc61f9c3948389109d3f0e1d0813902d53f06286816900e13efe15087b49f7b156c2ea868a9f77085436d48dd870a0e541ee88dd109d3ee624f86de9f6f290400c8017003625ba7dac8191f670b543dd4faf9f5e1f9c7d8c65f0cb6317a7d7c98b1322318c42287c70cc6105a7d6c7f918b627141498ba49f57156c40e86949f531b6c36c849f043a011a4adc05f12b61cc27d3c3d317560c843ab86749f4b0b7419f83208a8315042f28f6c9f4706742f4866a9d1b2c947468ad0912b110c44a43b786ee106a008c011076d3d2e0088f4a911b00444464c37802230da39fc0110e7d122e008848a9dab004476a408d80220232045c0110115010e0088042811f0044047404580220112023c011008d26b600889ac8c270044309475180221d426e5c0111b95386e0088e1a97f700445fd4c69802231a2607c011181d1816008860497a700445e94071802201c27d0c6fb14d93e7e2ec81229f3b1bf4379894303da25127ccc27b04b53e263e487cf08093dee01186f312893dc60df82069edb188c3344f63871e1faa4fec5a30a3a16824ecc1990d21257e1ab83df1bb900be0ea82e1060900961ab8338802b041419a401392be2f52008c9fd13b2009400a8013002200bc1ad8f629ecf1e843484f5f896216ca7adc0e7067526c63158c9a80671d8c3fc402f8026004400a89fd13b2009401780330df226c412282171ebd37de2a987b09aa306646fc4d3f8d6e2ea24f6c3cd177127962f38d1c93ab158c2d149c98d421a8c41749c582e605d43fd49c186b226f607e8c8a937303f42e88c6a84470ab411149b58fca26ae61688e6934b0d4c188428f85360a3a0e0c1c103720c02147c28f082924de17485671215246e33885150a8d00c60568bb2804b00944da8031002a004c008803306220d847c4438b87160c04137c26f0829236610a86e082ef179c6ad40678b9a162a01ac5e7196100960088013002a0094795896c804b05dc4e089b9006a27b41e48025071e3db43f38d3f00ce2642328c89703b5019e4228177138226e419f8417082a0b747b387c712e62ec47bd8320806b05dc01289d51372270419f8015002600443e487d50fa6019c4b689bd1392179c46c4025804a27b401a8177138226e400a801300220f0c3ea8940806b26e416e817713820cfc0088013002a00d44b6838f123626042e8865101ce0c8c69f88c5119a178c636897f1aa237dc4e446518ba23d6a012c177138200440098015006a25b41c7891b130217444dc82dd067e26ac4d28031005e0f24012832301ce048c0cc841711d2239445d8bff06061fe462d8f8d015a397a012c38f1356269401288c5118e30b463688e913322ea465883011db6105c3fd87f918b609d427c8151052605d45dc403580220054009891b130200d43198936806b05dc4e089b90f9227b41e4865100220054009891b1302174416e833f1ee2039c19188cd12fe16ac4e289471f2e1bac4ae803513c9271625289c51f2f17143e34f7180220054009891b1ee226027b5c1c3113a081a7adcc6b1ed53b6e1c7841492373d6c2ed891a91170b7419f83c701d60c8a0ebc1d711150e361c68eda9237246c4e24f7b856a07e40178033045a3dea62fc7c718be105a246c62b091a167a7adcf5b139216ec4dc817713820cfc018802f0f8e25cc4bf8bb1108a3e5c7ce8f9902453e760bb89c113720054009801103323e4c676c33f078633b27cdc7590ff13e5e0bb89c11372))))) (q (q (q (ReplayFast.packedGroup 6 0x30b437387e31b0e299236ecda303b233f45388a5d1e1a290436e87571a0e350236ec6e70dba2992786c1d914ba29147c385c30bce117c52487f3014e02940438085062e2eac41889f9080a1d5c52a86271e1a0cf421b83770fce262c6318d810dce29346418a649e1b0f4c17281d914ba179c2e189f1013226a43e3897512e630b44688bb10fc62f747448e130e5a2ee23f6c7cf0fda2f626cfcd390ff135066a08a549af3179c3f14cbb8c46158c2f38cbb0b3d355e13882770835355627c84f30ce114e631385388dbb1be47eb445f88be1be437386dd1471177e2ef81f69a831be437386f7147229945cb8a4c9a4f16dc7864ce99332331c76f4681810a021c04487d71b4d177e05380a304920724123459d8492091c0e481f688bf1bcc536845f0eae101c3f981d90152029c3dc87b50fda208a22fca4103b2297405480a3068a117c4cc8c630f8e1b9c37b85b50b7e299452684d7094a295222fcce91481076622f8a5103b229342ea8681014a02a4346859d0112021453a8d550cae177c2528d9e8bbf117c52881d9149a17546a041d999fa29c46bc8da3148a0dfc6ab81d914ea3ffc2e085df130d076622f8a511a4e076452a4d2788be29446d18a451a4e0b7c51e868101c23c7a695c151082d177e67e8a710bbe2044536871f0fa229a2693cd791b4629142ef868108be294405480a50bae1a3430f8d271332150c3ff8a749a4f117c52885d71a5629046bc8d5719fa29c46d18a4506fe029405188bb1faa349c0954d2b9af2355c67e8a711b4629141bf845f14a2029405183c305ca34ac51888e91176231c63183230f8e039c2da8fd5024534ae6d18a4505ca35e41e18d5719fa29c41bf8659013226a46958a550b82261c3e3827112ea30b44688c3f06da13e40a58839110e317c0b781a09fab031418180e1147934ae340845f14a202a40528087010a02242e48d2a83b3175c0ec4d5788be294405280a3067a0d2c51e85d71aad37a61c782dd0605365e05480a71ac935e62ef8fe5149120f638d8de88bbf117c52885d70bbd1a0622f883d14a1117e34085db149a35e42f1845f1f4126c63fd817d0b41117e67e8a7108be29244d886810bb629342ce8a751b0225cc5ff80a9014e029440e8e410c3e1fec1e0843d087e365c1bb833d130d360605380a3010e021404487c70dda1bdc37f833d14ca298451c8c97049229040f683411e4135e62ce8a750d02176c52689b108be292467e8a71014e02940518087010a02246d38d7914da20747ea8d810f8d3f5605480a7014a25d44b98c2d17fe1f8c3f3871b06ee1edc7fd843c9b031bb437f833d14ca28e421f8c970fb6101265dcd81124530a648c8d4d17fe262c61487f69363167453a8087010a02242da8a591fcd117e67e8a710d0216d42e885db14aa29342b18cbb12ea30b46bb8c0708be26c26bbc3931a5b17c43f349b1997625fc42286810ba229542da85630b3a29d467e8a7112e6313c5ff8d770cb227c404c89a91faa400441c8bb710b6221c7f889b103421fe4532829308320d3c1a28d2c99771a042ed8a4d197635aa800c39113e202644ba8973185a2ffc62787e510b61cbc392872b079629845348a6d0ff232743b58a649fab1a042ed8a4d0ba229542da8d7719fa29c432c80991352220442781a11faa0d3c1a28a3914821bb436ec6dd14c93f561c88f37130e25fc13888450835117e2f7845f0af5349e1ad8d268d03167453a8087010a02240ec86811fcd35de2ce8a75079a021c0428089200a1fec4cc8cc718c635da030c0a5014601840958129017a03926bbccbb14ca400c2b185bb1faa123c6bb4cbb997629542dd87c717160d3c696d001148132ee05480a30ba234b47cb8cbb149940162ce8a75010e0214044862d200729543408da70ba235527fec345064d16767ff8ffd0b39400636e8a389ffb3ff44088d7914d93ffe52a85d10152029452a86810c761a327fec5df0bb629347d085df0bb629346bac0a9014e35d27fdc3c11b053fe63b08e2a9fef0e4439589869feb0d5c6ee4ff3814e028c37586fd108d3c9e2908f26989f33145ff8c4e9fe327c404c83cb079a2e927f7c7d31b4d3fb60f38312936327c404c89b1174a3fae1e58fe98ed61fe27f3cd551b4d3f9640e8fa09fc729143ed8da69fc30dfc3f24fdf872210527edc7591af53f663e68da69a2f2ffc68b4d55815202946aa868c9faf322451c4d558c66076452a4d2b9a561a32696c3451aaa34b27d4c0fd0241368606981209b2b09c420a4a5994b21a042df85bb1b2934ae3198da693eb24442a347ef8dfa29b22cec91d03b3164405480a5010a02243f98fd514ca07642dd85bf0b82294452e8a4d0bbe2f9c53087ef0d1a1bcc3e28d630cae29b451c8fab102e29245388d870b3a1b744fa80bd1ea11b7605380a3042e0d6c123459d814a028c0438085011204a4091836106b603147908a4105ba0e3c7c8438185c20e020ecc1d9149a36840ec8fd514ca1b740738d2d0f8e25cc5ff8cc50b3a3f6c3fb87571a56009c2c880891cf312bc36c4d2b94a2158c73c459d99fa29c40ec8a4d0dba039c69687c712e62ffc4ba8c2d0152029c2f187e30e3616743fb87570f6a3e822ceccfd14e21b740738d2d0f8e25cc4ba8c2d0bc61f8c38d8a59198a188c2ce8a5d0bee29445e08d2a8dbb07645268fd514ca) (q (ReplayFast.packedGroup 6 0x1362052c0130032005c00d89468147004c00c8017003625c204cc4350113004c00b801b003226b2043c193067502160098c7a80c7006476a40139a1a1fac38d864514a2076452e85e70112021c04280631e42004c032c34b00c3170c65e8cb080270264526845f14c2004c5f38a50802729240098a391a1a076452e8099149a0224043808500c63c8405380a50146179c030897512e630b46368bb100ca02a452082dd06c6092412381d103f20c140628e011bf102a60448087010a018c7908d5b148a34a42ef406583b229742f38089010e02140318f2100c225d46168d5b148a34a467140618fd61c6c0ec8a5d0bce170c2b7845f013229340448087010a018c79089f10152029c05189a90f8e0cf41a082471482085c0308a650ba61bac52a8a6d0ac61eec3da88130eae29d46838623133212dc6a682f30af9004e0328a7103b229743f5871b0c8a29442f38089010e02140318f21069a117c53086bf03a2004c7f146458132293422f8c9314c1019652487ef0152029c7d4900a80c7191451e8a3900c60d3c524406388be298403281e700c501960328099149a117c530892908e2117c53087ed0d7901963228a3d14720d1c520833d014a028c07a8da080c7191419e845f14c2018c032830d0d7e0ebc7d48f190ea528f6322833d08be298405380a31a851a1e3fd83c1184919165ec8a4914b20264526845f14c2191452a8a3d14ea33f423e847114a232742b1892906be1f1c0f3868714d128f622f8a6100c6019451e86bd1f523c643e48752947b191452a845f14c20264526847d14a21f245388a3d0d0e400264eca5114aa2f645248a5903b2297405280a30f8e25cc1af80d3198a4024090464597b2292422f8a61013229343f686bd0c8a32726afc3d31b9919165ec8a490fda357c322897520011fb603180651f523c643a987c90fd9357e22f8a61013229340438c450d7e28e40f386ef04422f5c5324645985a301c67e845914b2076452e80a9014e3fcc1a88a6d1f521eec40c8a710bce1f9c322858097b3343452c845f14c2026452687eb0f8e1c6c4ba86bd08fa2f645284d4b8bce371a67ec45f14c21af43608fa903da357c5364a3d8fd61c6c04c8a4d08be298435e8a3d193b11f45284bd983b229742f38087010a02246168c3f1fc52f067ad85a294d3117c53086c11e8e0c4251ec45f14c2076452e87eb0bce1c6c5e08dc6923f0e3c340c33f1a95026667e86811f5202640ec80a9014e247c41187ba923f1a047d480a9014e1bb448f87b48d03021c042808914da1a045348a3d1fb229c251ec71f0fd502666ba8fa1147a1bec536809910321f3c5ec409994ea1bec53681d914ba171c4f88099010e02144d4808914e21fac6c0897512e630b45ff8c9d14d21c8c3928d6b0ff21fdc3138da70fb629146cbcbdd1cd935ae3f587571b2d327637d8a6d08be298464e8d6a9f43401c8028fa114e202a4053900b90321eea803d0071aeb1bec53688131ae9401e7d081d914ba29d42e38d8112ea30b470b897317fe1fac38d81d914ba117c53089f10152029c04c89a90dfe1bb43da8a3914ca1d5c64e90070ff21fdc5348a4107b2189c31487250e462ee2802cfa91f413c6622f8a610e361cec78c500381fa0d5419b4fa988be298438d87411e331fac5384da9803e0502672c98b0fc51fae3f58a5503b229746728a510b6e158c78c85e70152029405187e3131635346638c631b8e15f48008d8108b2031419e8da914991fae78c87eb19ca29440ec8a5d0bce02a405185c3200a262c6a68c6320023ea4062858108b2360452685d309b13ea619e845f14c20294051831103da28e41a38fa9148140060ec8ee714b93c666728a5103b229748008f19200940063f5833d1492117c53080a701460d3c80047eb8fd6400a804c0e71a4d1fae19e8089010e02147908ce514a2076452e85e70152029405185c30696292403087eb131635346638c631b0229342e98a550ac634546e380c508b236a60908da909a51fae1a58a4903b229746728a510bce356c3f58a4506ee338a803c0a70146325a802cce514a207646bc8a5ca007339452881d914ba3ffe2e185e71ffd40066a18a389fff2e8c3e34ffb870a3e426c7c6271935362e0f68d7f81c20d841884ce599ca29946bf8ce51b1e17646c54d8f99ca363a6d1cfe11b8133966d18ce51489358e1c287e499cb3fec5268d6308be29840ec8a5d014e028c04380850112171c7ff833d0492091c0f6821719ca3c827ffcd6308be29844c38f7506ee0dfc51e8a4903da0d741864ffb88be29845f3c5d917cd358e51c86ff149a17646b14ff187923e927f3c1f918353f962ec85889faf03842c64a5983b229742da85c314b23f4c5284fd5841e0cca786c01d01c9361e1e18d029a830d842ec80e11c51343e20b841b05220b0248ec0210909211e16e832488bf117c48e46dd87d630c2322c0c506ee0c3a2efc0a7014a0d5c1ef843688bf191422f8a490d56018c37c8a3906c6177c687464588be292405280a30dba2944322884712ea36043e38a4d067a03842ec812a908f3504520845f1492029c05186f90dce211a6a0c085010e022467e8a711b4e30b422f8a490fe6029418b87db0fae10145348cf90df21bcc1bb8a39196e29b2322c0a5014616d432246dd99fa29c40ec8a5d0bce1bcc53686dd132e) (ReplayFast.packedGroup 6 0x2a7a85fcb190ac62ca25b3cb67152107fe0ff8a86a17b40841a8830ca1772b442b18acea14f429c58950b993321fea85bc35f1e1542d65a58763169142ce5b28b2b0c462d12854d0a9164542c659f8623164942be5b18b290c462d0a692cd2516961a7c5a450ad965a2d1c6a58b1ca1572a3c37c8b4c909b21345a350a98c462cf2853c5e7167942961b0830ca1472c8c850c6f31651427e5d487e315ca42762f38aeaa1372d8484cc6f3169d425e55586f3154942562818480a12709dc5dc5091831603040834d0d80da01bc1df43d1903a34321e7c3cf07a22e92847c1ed06ba0c52827c019209d3d7640e8f5ca11b0f9c21f4c158b1a161c06285b5182a0c0a845cd1d163d422623684d309fa115a843c071204235ba842c1df14d9420e28490209173156c45c50818baa3802176c2ed11d941fe0f08bd0a0fb17347e9507b8b9a019c07085890a12184c008907983d20c5283bc5ab0b5a12b407d888c80cf03840335075894a1b82839c2ad044141c61dd84d2a0df015c543506d870a358c46a836ca0d703f4834c5d10b59419e07e8359067135d62e58d74a0cb084c19d506386b6418a11fc2c9047d401e3c29006a0c70fec830c0f90671417e2558046a0bb0e3c20b505b895a37141f883f3011141663f786dea0af04141f4833aa09712b41f483e7209541561ab8c2aa0a7085c1ab89471fe9414615187b6a09f005c00d8968a09b0fa4042835107ce223419b504b803240fa824c7770ef22232823c89710a541163a887b4a0871dd440988089f9f3f3c4c8504186a6377281fc4ab095a40f600b80469303006c00b8019130140ee37e8a8a85b7091c122827d05b528f61a98a3ca07301c423f8586a06f1b6c10f8098a06b09f416c50338a4e12ba818c5d71e321622617cc2f187d40be3c28787111940b65498aaf170e2d42369c773052b0b2c3da41b983720a5413486d2a05731fc33650298ac625da813c2a105b13e3e3b38f8ea04b0d646454d6f81ba0c3a206c5bf0c46179c81287e71ade3cdc4b9897d17fe24fc2068c849adf188c20484111ade3212812c5e70c46262c4c2898f18c62ffc49f8f37190a103c33550238bb6400c07e8e95183e21940425021875a0eac0384893871e0a3c20a8301071608a4369c2071126076a018c3c90da61a8401842ff871e23a44c589991db6105c5d48cb104e23eb40a882fe98e71054639830080630e3c19f82dd0ff226644cb899f1176231c616884506420c8c6588ba907160c0c0e0815509f200c236ec2170db9407e1fc901d843e0cca80dc1e10d8109361268e6c9d071b6c74186de84af095c00c50198332350280bc3a1073e01c26a2c30d1a8a0c4a80aca830df22c8a809c3df06654046541834f15cd32a63fc8c5b1951365613b8d9484df09cc137500fa01a2a243778b48a01b1b9c37c8a8a9f832d3c37c8a908027004c7e04fcb80263f2a7e4c0131f91004600980109e97004c7a54c37802630da39fc0130e7d122e009848a8033004c00c40178026005a00dc0130035184e00986128ea3004c3a84dc58026371270dc0131c35264e009899297f7004c5fd4c69802631a2607c013181d181600986048a8b004c2a24bd380262f4a5e4c013179101c60098070a01709dc1cc4f8b8ac63e2c79b50098eee401e25186e09a6b0d6c69a50058026180c2ff8070a00305847854ff38f9233fa7f1c28303ed3f661ad8e949f8f004c0f68c450d82142c7e34fa996c60f2457941ff957a07fc59f455f8d1e1a4c282855e874b004c1d24fa7850605a41de49ab93563f827d0c35f061d3e662f38da49ee70f0c1b44f678ba616aa7adc79f1ecd3cd6009801b1e69251e00983370dbe251c36d4f47855e088279cc01f003a121403781f69e33004c304860d00e116f62de848e9dab2cc4766c6f3166d3b263778a7a9d6f1bac5994e618dd62cda700c01308fa224435e86c113c21434142807089c714b422a84e29b97040c19d406983c201a2526c18b1499368634787ab0d19364e3738aa69b030a8c3da4d75894216aa6b5c7631551350e2ad868c9a5320747e848939136224a15dc39105761052686c1b30d250da64bf884512e62ec44ba88d1185a0dfc1728c3f1fc21e9c6e6836d06d613e40a5871f109e0a3c0df836899fb0b4c2204ce380261ecc3d882d30ab2372c60787f0820304040454cbb83521a4a292c5251e7132764cb8baa98f70f4c1728328986303cc04546f58dea29da5f3c0c7152d2f6613c82d694eb084c6184a719af633547f04a6d84220912534c5b719752996298808494c33f8452eccd50a85296654b82e5152929562b18f410fc5294656e872715ad29360608140911b004c00b888c949315b45974a458a4a13f42b04a4181f616b251ec213066528e60da815f009a049a4f8c3ef07ee2bd41bc8ade92db004c00c801b002e25b24d6c4b31353135426b85030909251e0c88bc89253013412448dd809a091a3f7c2af00c51fb608285ac80c7004c03147eb85ca3e9a3c5c38f0fd50036177800c8beb089c2fa404b8fe6012a003c2ef000d1e263c480950f151fae1cb88dc801b089c00645f58fe617d2025c2ef0095001e3f980068c8b0cfc6c945df813a3b2228cc9db1d6d117e3a18ecc8893112428c44358ef23eea0ecc3571ee5071613681c483970a9c73040a983963e62053c4d50a4e))) (q (q (ReplayFast.packedGroup 6 0x429c8c687211fc22b947cc8aeaa46f06c4348523586c610fa87fd0ff0fc931860978c61058148ce07b8042a46305c40d04d0b9a1600ca742ce691d0948be06f8f50a45b2bbc1a58aa6a457176c1b080dd035e38a2914c9b90b762cb2841c067243e420c85b423f841a08fa913c34119e1096612c81cea44b057c0b0830ea447159c066522190321fc422081ad18d1487e2ec8fd285db3af417688289db3065476c521d85be23b290dc563156d48663a483b10fe125ae00d896aa42f405c1f0843ca42b0de41a58414a4272b4416f8a9ea4232b5416f8aa2a41f2bec3118afea41b028404e8670a4172a5c2a18a98a4130be42bf4d97a406365a903c2d506ba20748108438a40b17ac39687e2a4071cbc1c387e4983b207460e520186c606cc22051ff95b230fc57751fd903a06ac60e51fb83d20a228fcc98b05fe16661e58598a3ef027404f84189e6b005c79a51f58cde47ce4878546a3e3452452785c314b547be39783910fc93f7e3138629174a2edc2f683930fcd34b64dc8ab29a5725fc4228975185a0e4c69587e685730ae47ef49ed872e34b22cccd7713d912562f88f7f0fcd112e28e8599089612528f6c81d23d706cc45c51e98ab6173c34551e7893a011a8f2d04d0669478e2ac8070a3c32b342e28acea3bf2b643b18adaa3bb2b3c6bd8ae4a3b72b745d58ac492af255c4cd51d98be217bc42751d781ea010a788c0dd062915c62b88f109d933b2456c51d595360d0455a51d3953a0d0455b51d1870a0b7c1b551cf8bee45d23aec7fb0fee3ea43ae9192a39b445c3fc51cb95f2179c57f51c9918e3e928e3c77b0f6d335e66b87f8a38b0d7c843510b8bf2442a8d7c5d107a146a68d785c32351470e6278518a383285477f51bf983e45c28dec72115d946ee02380430b6146e61bf8ae0a36f2c0c2e28b14a36b14d43c651b3957a179c55b518da31a2d028d8c2d506ae10da8d7caf90b8e2c428d6c4f90fc9458e8b187f6a3471fec8d18d191f5146ae5768ccb157d46a62e28afe96ff2dfc8d3c345068e29f28d2c5c115cd14a629485350f6d468e5788ccb158546860d88faaa33f0834159519d95161d8c546519ba22e1fda8cccac307922bc28cbc5310a6a1b8a8caca930de22c2a7d4cfa91589390640e8e40a3272bbc1e48ac0a303460458c5191873a42da8c7caed0e422bc28c6c5e7162d462e09f86370bc1462658185c11649461e6938b249a7b0f4c69e8baaa30b450458a5183a28e2caa8c0cb610bce2d0a8a0d14116ad297652e8c3ea2ff30fc66a8d7aa2fb1f9c87f8a9719622b2a8a6d0ff229a2a5a8bdc0f9111945e63f387e31b7a1c7c56e8c3f15e545de56683c515c545d62eb8fd2a2e7054420d49e596ba2c9c5a089e5162d458e3fd9163223545c6031888d0671458e3b19168896314c42584a099412458c56d516f95ba012c555516d8182010a77fceff15c145ae56f8ad50bce2b3a8b4cad9078a2bba0c5c1930315459e1e48acaa2cb2b845b28af721d23f820c5c18b0bc13c067808b1ca27b44f43fb51639a322b72893c67b087944368938d7b221a2b528b0c3c91f5d457e038915d81be40c28adcad50c462b428accaaf06962bda8abc3530619455636887f6a2a72b9457a8aeb13ca2b9a8a8c36b229f05e4097425586e20db414b8254a29b0e3c565514b8dda2b025f6cbed13650da652789c7159e2c6455b8ae5228a0da28a4ce6314b5451e59085e7161945168a28ab6817b02f4021514587862b928a1c6f3158945062f38b3ea27f2b5c5d58abea27b44ec3ae8ac513f22b7289dcad913f22b0289ccac515560d04181513783ba073a7cfcf9f024e0d8c0da513595ba356c555413d827a022a899c6e716ad44c60f4830ca25f2afc3728ac4a25b2b2c1e48ab0a25706ac7d55129870a0dc2893caf715ce341c5754a599a662962892cb271682446c6424219866a0ccc02182191119448e56685c715a9448656f83d3158d447e56b83c515d9447656f83c515e9446e56d83c515e144663008b9e9b4b43f43f38da51b79445e88b875d0eb22d4a88bcb550ec62d6a154c2a905460a2288acabf06822a92889cb0b22231bec5b1510f83222232886cd0715a1442e2fe8070a2132c6c2b18b2aa20f0d541865105952a35ac5d550f9812643e2847d021211d440e1aa8310a20306440c680c3011543fe1c2837f153143f656b8c3f15d943ee810830ea0a30ac482850f9812a101287bcb450b7e2caa86ac2d321a943d61d28312a1e7070444950f1961643be3768b58a0db0b7c83650eba1d62b7a876c5c10b762be278acf15155d114e27f845309013a3655c8e8d150543ae0258aaca1d32d7c38f8b62a1cf0b7c1bc836c9cb71a7c72d8032a1cb031c5704bef97de26ea871caf100662bba6b5cd6b154d43865648341155d437e22884aea1bb2d743b18b56a1b72b5c3798adca1b30d8418741f583ea0a2286bc01700452e064cb87fa96e32dc45c050d590321eda0a0c6f316c502fe05f8140a1a727a43f250d1963a2d945578ac9196a2d1a867cb050b8a2c5a4c4cadf155a2bd44c48a90877b01b403783bca19b2bb41c78aa48e3b27a45a78b5d0e3a2d82865c7fb0ff242bc3ae90b0a19320743db50c79fc22bda0adc195031a17820a0c15b028143163798b60995b0b7c65650c3824e04a40af80e4a183158c5908ab9196a) (ReplayFast.packedGroup 6 0x30367908c0d1e693c7601d8dac8a27179c2b1897312fa318c662893f1ba61aa46138f1d0cd219ac289938ca71f2b743758ad8877f318c5c54161887210fc80b9021050e05841df538d82e2177a9c5c5e722f94e263738b22a70f2c543738b12a70b2cfc3768afea7071bb457d4eb59d6a2a229c0cad70dee2b329bfc6f915014df6592937b8dd62ca29bcc6ff151d4dde3758b24a5db0ad49765375960e1bdc5a65373856a106a9b8c5510f694dbe3738aa4a6db085c803536b8bb2013a9b4c21526cf013412153658ea2324a9b1c35b009a4b6a9b0c04d1d014d7e0f58240a6bb0d8c721535b86822b029acc4f509de19a29abcb5d0d322d3a9aac49f08ad4d4e5548aab1c122ab29a8c6eb16ad4d3e37b8b48a29f453c1b8534da68a1bb43778733188a29fa9a5c35506693d562eb8f54a6731bac99c534985a207a412453478a6e348287fc6ed15352e9e87f8ba717a94d163739344a66f4cdc99d5343a6862d249a2c6ed16014d0e37386f716054d061688249050a1ed299fc6e7169d4cf61b08fc6a6772d5499cc6ed160d4cde37586fb16054cd637d8ab4a6674bd468d86bd256a4ba2998c6fb16014cbe37b911485130b3c21b823505114cb667c8ada931331b46168da513122d3a6c6c1a71b194cae37c8a7ca6531bdc37c8a7ea64f127c2675325a1be1b7a965c4550db107d613181f4a58b4b2c3f792c4a6470c8c461905ca6431c6c828531f8f063eea98ec4af25ed4c6e97a845525ed4c6638d86bd0e394c5e25486d8a62b231c6785313988e006269ccd390fed4c4655c921b0b3d4c3e59490bf0b3d4c3615282a10db54c2e15382ab0db54bee29885350db1253697d8b1885f3253435c82f912193b8e7718b50a6131b5c3da5307a5ee02145e486da92af0ac43c6470f8e1e255c3fc5305808a4c0e02386dea603006c00c92dca5ff2a9416e8abea5fb1b7c36c82af0f194bee3ac8b16a5f32c4c5918b5121521aa297bc6df0fde1b6297ac52f0a5a1b62979c6db0a661b7a92fd25f16054bc63ab8d9ea5df11ec26746f58dea2aaa976c24b05654bae6fe8750a37b1fec66a87e4a33328848cc83c923793a7e0108e9ea5d34b8c35e850100e1486e90d8ab8a5cf004c35f52e5938a105a971c6c1050a1af292dd12f15812ee692d8b1493bf277c5138a6717714b864eb8a1f14be2ee296fc50d0ea54b7602380430b654b6e16592d98426091a69dcd3b14014b5e3dd87b1054a0b5a96ac72115514b4e082888ca5a31f9c3f292390e42429a94ec2dd071e0f2419f8849185a31b4485929d0fcd4b3e0fb92a6a59b135c26a85030ac1459e191851722cd4b2e03182da99e30cfc67852c983d61b12963c6070c0a30dc70a52c5854a091a961c3f107e6018c19b4bf181fa2fc2243c50b090d4b0623a86bc925b24b43f352bf8896319295ec7571fa133a66748deea5770ba441752b985ae1ed295bc74319414ad6036806b0ea53f2e03581ef17a5387e7e587431c3d4ace1d28fcb061e07bc06e8070a5630b8400752af98ee1582018c2dd067e00c49364f63985a3d8a0cdc19b0cdd49b616e83c9067e49b2956c7d721a539761728e5ca557179c6038c2d1ac2352a954c1ed24ee4a9e124824505420892952c30d03de4712951c7cd16c94a864cc8cc71a4d42767f0909d0fc53d9640e82cd0e661dcc3d9403180623d9294fc7b91b7336e43d9529d8aea0c0a4aec017003600644ae529b8a0e158294cc2cf03d624a294bc47b00e1145629085150f394a562ed855b1c614a4e43f8bf29923155c64845e9819617a42be48518ece21427e2c7a71f893e7e0268f9ea1971fcc86552918cb2001a83dc36120f51986731866099a71484669451f8b7e147a8d1c7f323453e7e2ec8f9ea21b1fcc8864031807a00c27d6c09f1f5900363f9800c9993124c664421986a208622a0c5b70a8117d617785f4a0ff008483f502386aa408a671c81d19c53fee16f8ffaa45f175c91750d58e924352894c2df22513d662e88f58a51f18ec8354381869a0e028e0c3672381486640c9218a47f204c91f4a7587ce29d25b8c2ef16e1004e1438012a51b0b7c2f38f411ab524a61b18928a517032c2f48f84a513027404f841aa50f18940cd866a8da31fdc3688f8aa50b1b9c576528396b21b9c5a852818c4637ba93fc0af04a949f63dd8e3b0ab949ee93b81ed049209141648224a4f307b48ab48358ad620d293bc1e71f9149d628486bca4e72d645a98b55222e1c7c538527184fa1eea937c1e717a149b648682fe975f2ebc17f526b8eae341a934ca930a2e29e25e1c7c117860c3a933c50d0a0a1eea37ac6f515491f0e3e1857aa187223400b90c2a4cb45bc5b15263855a089286bd13f16a1380e00c90d6928b005c4a24ba1969a2d2c59e90a71646380c684430997420c22930c1c900893d4e7a98a828433413410c525f960a1d8c585525da16a2d4292dcb170ec62c7292cc27d050610f292bc5bb163149562ac9020977b03a40648bbc94ab179c52a5253955233ac578525183da2692927c15d00e1493656c86ed1599492e0d7868ca493061c0c8812894a343f43f187e714a21c9c1bf8af2a48f03ac913524586ba43ea921c2cf086d490656e8fe115e548fe3be83ed101148f62f38b1493470d344d1523b963616ec59549458032006c4a25239a31a2d727cccda522d6)) (q (ReplayFast.packedGroup 6 0x134a0b824722e224a40e48c8d061646ec40f8d00a5b34a9c93d823f012a03041b1804d283637e4a0b9171184a107c18752a781820d8c06e81ad1bf149ee1b18fc7018201341b181a702420244a0b892922e20c2c8f3c3e91b1945c61b193b6847f0d8c026823f01a6005ca0d90790592091c3f78b6d0aae1ed428584d2a20f0304026836302420b24a09830b125108fe0268363047e03048dd8b6d03da49ec49481d9220e10748b851bb86c601349a4807106c6013416a855711ba134c23680448cab03041b1804d024e045c96c935d01a6069c32a91e7047e46ec953940d254e479c060935d034e4bdaa06ce8109aa4b34281934900e14a9e060935d009a0d8c09380d325b219548f381a7047e46ec023849f0036076474092a724f607a4038855716d946ee2d8849d2375479e8f392d9009a128c26b85492819479e060804d06c6049c069940f06c6013416a8551048e24a426b81c90936011232ac04d146a03049ae81a7009a0d8c09380d3022e193c11f91e7009a03049ae81a7022e195211fc1df047e006232ac5af0c9f193c3e98654a81b01c4a03c1e9059e24a296cc36301ba42960d68e28a11f301c58789ad863650642be431b8ac62c7a086cb9f0d19041e0ef83af2149030608680c106c60134083809301f603e40d3927b1a820c6c01089ac8637041c0608363034e38a4026810d01f24a9c0c8830b196e49ec5b64107821a03041b1804d020e5044a0d831b111a128424d940d003a03d4112902fa82e091a18dc0c1282204341b1804d059224a412381df0426501c07b849d0b524b72083c10d01820d8c02680e101a603740848a29017a0c6c26a849b093a22340838fb985924b62514c02103be49dc1628019281a12844d4431b817a11b48108071059e5052086c0c106c60134a0e810d111a128ca0884d701a614ac6448c83020d04361b1804d210a03040798191034e022c714849f01ba135c26a85032042490c03840c186c6013418d90850182024c817908f204103060268363063650747dc810d0222174c2ec85db111a128c0609021283e28a418a541fa042507444684a3200e325c083801f1086121422084d30aa2207a060c31b009a03041dd541d842a1a22847c0f32112022a817c10d06360d8c026908502220c54a09888d01e606440458437093e28a611986de8777128c2a484d28183043418d90071f720d8c0269085022217642ed846d0a161424021940301ea0304421830f07760e748178247042a101421f881f209228a2817c2d505923b5444692fb0bc1401e803908e9f7304341b187d31f720c54494902105aa3b54803c47b170d3ee618d8363009a42140f69007059208cc7dc50078fa6091c10a900707de064c8218ed4a00f40bc04c4fb9a00e22340798fb901150c6e0268363021a506c18d8b6ca837494493d431b82220d8c02682d511ba24a40e494152042077c0f6941b008611b45b6804d0aae0c6c269541b83da0d8c02680f516da155c18d81df03da134c2858b6d05aa1ed412382af044950665248b38a82f0b545b65415a826091c21b83310449504e04a80910592091c0428436a8230d8c0268e2909ae13540d6850320f3408483c807086370d8c026941101ee128424e80fb00860c6c446541186c60134a08824712520724a038c1f01ea084c446849b2819501e11280950122501aa08c2d5281f4cf45b6540d8086041ca05c1df041e0912a04ce0716d9501e259801f020d50160c8840492d30d8c18881ed16a21b9c37b86f316b22c2c5b1804d086a42149a491c5211225a40699403209e1ddc04c540381e6069c6fc5089893e4222a00cddd042e251a9ffc52b0a6a1a4a5d9c0b102a62eca9fec47d13c14fee98687b4a7f31af471d87bb099637d28ecc5ad01f647629fbc7db167533565008cd522f94fd646382fea7e72ac46b18a94a7e3205c7de53ef8de62d429f6cbc70b862df29f5c35d1f8d4fa6780862516594f9e0b9817106454f962ec8e00a7c71bac5ac446ba6b211aa9f0c5c7160d491e1ed9246a7bf2b9c2dd8ae4a7bb26646318f36a7b726641a28ee8a7b307b45b64e038036380a606c88d00c630329ebcc4514754f564ba8f369e0f05bc78353d38bfa442c9e8c1eb17a54f3e3768ae2a79b1c8c3928852a6ef3cdc9bb53cb8df62bca4b3c01b002e00644b349498e5225229e4c6fb15c54f1e0d08418a78b2c5c2dd8b26a787339c19050a39c6a16ec8515235834e48d29e0c25306d529565728aeb15e22b2c576869914a94efe3a287b4a77b084465153bb81f63df2980c6fb1599476600b93009f8b1e9c8ec8fc4839b073411053b98dde2a0a9dbc8dd1252072411253b595720d0454f53b3958a0d0455553b18d324ea61a093a8a74f214c427882f274e03a444753af825e0dc2772cee515014eb60f690a4a7571bac57753a985ba3e2a831cb95042e32248318544a69703e49a549d5807e00ec4ea8a12a74f216c41480e913f94e9637e8a7ca7471bf453d41b983720daa9d0c6fb0dfa29fa71ace35163142ae8558f498dfa3d229bad33126e9295657a8ab305ca2954573539f967e1b9c59e539d959e170c56a539b8dde2a3a998c6f326614e6624e8f66a72f0134954539585ca1ac29c9c34515d924965e981eb00e118963128924a7231bf41035071948a41c24bbc69912ed4e3656286f3157d) (ReplayFast.packedGroup 6 0x1fe47498eda92bb3fbc827494587920cfc16e8288843316d400c801b002e011c0208943014a1b9c37686eb0431250e00b80630032006c98142199c0625144ae84d509ae11f42ad89790b8625aa011c7c700464f640514023867a006c00c80170082018c01180a50dd61bbc9db8e0280470cf400d8019002e010444680630432250c60c824500463e747908341185625ba10cc01b0032005c74d83471e4208644b753d98036006400b87c717160d3c1a58c0d12dd4b762b486a51215260696e8980a76f30644a14c678b9e319a99fc5030a121a42996c5d7004d37c63048df081e7035407981229453174c026836101f603dc5148046a61f2bbc37386ed15da4e5c571530981f63082982c3451dcd4bd658e85e716c94ba607d80f72626010a6dcc921261a1de46dc52d98b52064c97b52d3a5f64bdc0c985aea5971f4c57e52a7a06a10da4d5c9ab14613d1e36c8f470dbd41267248c8301f641226e5cb950956085c9798c891b964c141ff806925a54a5e52b87d314e549ee311922195921f4c55d5089a1122d1a8f3c3671b81476e57b91c18fa62ba28ddca0d23731f4c7bd461980d618628c2c25106d541c68388ad4a28740244465131843a44b64a38332a20f1f6c5684e79a5964bd473c50d78ff62cea868d1b3158d42e68dc8af6a11f00847414f57804211447ab50898fa62cba838c7db165d40f6590856316212f863118c8517c21aa2780cf010fa63ce277fceff238244b2817cad7265a2b7a510ca21158d28365068b649ef72cc459c872116693ce618d8b0e9e571634009830e9dc747046e64921a61a2482735c09505ad36b636c877725ed0e9e1d38374975f03e40d180dd02412e863ed8ae8948b332c54a4a099bb244b43fc49779f522bcc5558cf11589255e57483c915751cc689880708cab07bc03844e5a7ee2b8224bc3430d4a1cc2214c6a712150a261c78bae847f3b8c86b423388aa07de97a84e4801720ec47e85631dbe167c6d6800b092d022694c9296808b01341b1941d011216d42ec85d30bb60112044c4d72492127c81e4045847e01341b1941d018202241198063034e0114167892905061102022c0c1011207dc494841d009a0d8ca0e823300c60f8c0c881a7024203140c6819507de08fc10b83c1020e0a240228167093e1b6483884d325fa1d5c2f084591bc21f2c2148c07135a2a742148c070caa1ff44cc8c630f8e0d048e9921b0afd195658e8f010afd0a260628a59031a06541e0807101ca007c32a86d90912255c3e58e6b05122d445968f0112ee2d7a4abd0db21a20a2485786f321510a2685c8cc7051119563ab86d720e2134c2858b9f0fe217846f0908f085108ce1238245059e07da044c08907de4c1a044d29912d201341b1941d046602241f1865484674a644b4804d020e0d8ca0e89571412134c22c86550f960f8c6f3896d12d62604701904f0bce352c3118c28808b018c1198044941325a41b1804d0dae2f2412383e3059e19524b4cc89172a0fa45e44655809a132c0838363283a030420281a7032206540c68121018a022c068807108da1952214c975132e1ff4214465588f61af4974873f0a1a17846f0908f12ea265c5048429a1c21f1a11fc107009a0d8ca0e80c1084e10a464b82471252018c924819107c60fbc2da85db0bb2174c090881f047e07dc236823324c2132e24f84c788e2134a236c071186e328211fc0c514b2074403581eb01ca3ce426984890f9a3784236823f212d11b64918289a61e1bcc97c423f98da0c1488a83412285041e0268363283a030416a8c191252018c0d3810700d60a1413d828303d60a2422092490322176409080e51e7208fc36b84c7268108fe26987a50db1041e02680c105aa0d8c60c89290422041c0d3807103ee08cc930849f08e2134c11f9235088206440b28120847f1eac35e423386c60344a01410780da01bc2ab81f708f61d4498484d281830d8c02680c1254e041ca0e9085280e01c411982d5183224a411f8063034e048406991bb093e498211fc55707761ddc28587b48467041c0268363283a08fc0699403013211b41ce8377009a041c1b1941d047e034ca018017200e19542ed82330bb2030464085d30eae1e143c089692136434c5d089850de62ffc8ed446d86c608fc069830e847f4a9ca038071020e0d8c0269085047e11ec2368f7a847f041c1b1804d210a2e1c7bd92a7280e01c40269089020d08ce953940700e2041c1b1804d210a1954119823f148a034c795849f08da134a083c11904664a9c26582cf00e2291406981071e5611b45c38b6c948b0d8c42144cb823208cc9ec8928847f0ebc2ed84cb098e2914187845701a63caa119c3af254e19542ec85db06c60b543e68c6924423ed4282861682330d8c08c80c5009a506c8178363023203141878119018a08fc11980c106c637e49539079009a506c20f8431184a45c41579408847f03041b18df9062a10b449441198caa174c2ec85db0b6a03041b1804d047e1224263811928362db416a9107191a204c6d89170a20f441c9c48b24a20f4e1c9cf8563220e248c603857d230a179c99f5107a5f21aa4373862316b1046632a823f09860d8c02680d30232441c5c3927b03be0c2c023849b003640bc11991e7044949eea0b8928847f4cf432a92d90232034c953927b047e02542ed80c106c6)))) (q (q (ReplayFast.packedGroup 6 0x6cc8468c1f006e154ca19869099fb0ec467e54338c6a2a12846c2cd211950c60d985db0d293f6e5478a7b1fb62a32a17cb07160a45dc7cd4f1186c23c42a16c3af2857206c3f8542996a21f4c5985427953e2a8431187d3155d5096a128aaea5434a8468454258fa62a82234c0dd08d149be010926ea84711d4038542184fa0b5aa0fc0dd06aa0c3a06bc0d70115504663b92d6a12b130484a463f8c7e5042a0dc5350c9d505e32a830ca82b10ec22082a305b150463208036a81f14c4a06c193006d50261ad9400a80f3fcc5b2540386a65002830c35b20c149867f18d8c9d3f4bcc36f8e8321be3a7a00ec021003a498435f47718ee21dcc01b53d98dce2d629e1c195006d4ef606f81690b114ede049809508014b16325803681b3036404552378ed60f543fc5137903a48da80dc7d709c61c6216dc2db01224b125fcc47d20350ace0ee8bf9226d095e24f846f099d086e01b821b04ae1e0c159536d89564c3e2d58639260716bc96c85aaa0733c6481c52d3830a1a32966d2d30b55491614281f2a2cf4bec97b505f8fc62d927dbc7170db1073e10881ce8f031e043c180369e5b0f8c01b4ef1842e251c8204ee380e2185c16792009d8f1b6c979878c9a6306546984e5d85aa090272dc0e11cb5023682690408117022c046408f86ba28948108730811b023c04680369cb70d7418792450026142c2c644fd8ede01bc39b87b509fa396a727c5b50b762c7478c8e4e9cb71f640e587189c6f2d446ecc6f7161534ee80b83e30879072e0e58ef098d706cc2ed935c9837085c7784be98ade1f7c5a392f5215a35347964ba78ef21ddc01b4b9b9036303c21d4a158f0202624b8c7d3166d24be5fb89f88b2b2b441728ab881e70d5474a40179cba24bc57180f315e6005c2ca86f30dd61f1c37e8aed15de16d453e89711c022b9c5728c83094a2f5c7738b9b0b560abc7a58aea8b2b16548ed492f81e64f2a2caca1501e62bcc4b98bff1f3624ba079c017156603cc5738ba715d21f4c3eb87cd0fb62bdc5788af515963bfc1728e5b15de31ac5718be91dc607e42ca8c1b14111656559801701e62b9c57487d30fb63bfc57b8acb05ca1f5c57887cd15ea2e9c72d8aef18d62b8c4cc8997117630b42ca4c6b990612943ab8e3681ef30142d585ad01ee03ec989905e974f39745d391da97d323146168c6d0b292e9e0798ae7002e2acc3f98a15174e25cc5ff8bb11bb23b8c3ab81f917d22b8c36d8f3497d3320c57487d721c52e9e50a83670f8203cc573801715661f1c2da8849174e2b8c6358ae51c022bb43738aef1d8e2fa460292d898d716d43e080f315ce005c55985c315d22bac82487d718d6438c0738999118e459a5d3cc6d185a3fbc2cac0170dee1bfc5768a7d1f6e2e9c54c40f3802e2acc57487d30fb62bdc56582e501e647044b987c70b2a164c69d9166a3832ffc5d889f90b36145a079cab315d21f6c56582e50fa63bfc3eb8af115ee03cc00b8e5b12162bbc34c8aed12e21f1c4b98bff176237645d0c757278525c62c885b50b824f7c7008ae281e7005c4ba8f3715ca265c3e385b50b8216fc5718aeb1c022bb437c86e714fa2bbc21a9295009a127c2518037035203cc4b893bd04222bdc36d8757174228228d3c7411889413e0e48220802f005c7f7caf50f9a2ba27dbc6f7267a2bb252ac0e10bae3c8a00bd1c11566469c5b9833d261e4cf457686f70de62b8c5798a55002d39765d08aca94ab1a644974017867a01349a48ba120922b9c21a933d15da1f7c57b8ab315963bfc57487d715e21c847c98ae514aa158c2ed92950ab6442c72e84a30c3e005c0d4868c9f27401490f4a29893a28a279ac6ed15dd054e0ea8009005e0c040a98e50888720ac77a84430afd34d61fc83fb26da00da51cc04d1ab203f469a818914712f266448dcb042e2e545e48191066d312607d8be8981b08d43604c03807600f442389fe93031fdc14f87fa92f30d7c1d7843a92db0d8c62449678b7e19aa4aec6e51665250e1fd80369283142c2c340a5946a4b32023cb590fa62cca01bc03712860292011c725072a1f9200dc5ef00331c8c3f140178036005c00c8219004625cc5ff8037008e029248bd3590af500de01b86ef1e69238e61280c6806f257402080a30036006400b888d00c63fbc00d8019002e00dc47189170082028c4bc8c631f2625b44b787f31282259c201496f86960bfa4b3c2271819250602080a31f2625b46018981014a1dac4bc897317fe316c4bf884512ea23444b7801b0032005c48b803726063edc1a2896712820b941bf84171e0e0db24b3d04f0fb2259a981cf9312da25e463180410146006c00c8017122e238c01b888d00c60ce419e835305fe3c82827c97912e62ffc827803313020292827c0410146006c00c8017111a018c7f74f938082028c00d8019002e413c1e28f92a09f25e44b98bff1302029401987cb12cd26064bc897317fe006400d8017008f011c0318d830dc125be10c802312e62ffc02080a3130225ba5fcc279048525be00d8019002e22340318ccb0ff62fe44b74fef87820f2419d896e9303006c00c80171301300e10c8c030045260630f862313013e763118d889f2b116c6f2c5df0cd5306616a8de48083250c052801b0032005c02082d51f2925e610c80228083006c00c80170082018c1b1824692d7) (q (ReplayFast.packedGroup 6 0x2e2aa48c5c92921510e0d59442a95b1d1464954ab86820b747c654a985aa3f443da881d0a49529e1e4896ea94b06cc40e896c85b7085c16d8c889933074464c54a38c3e3662a4dc1c903e145aea4d916a833718a40cd4e2f97a238bc36054a1a9362b7a626c62b1899527e25286330b55527656d87d715a5526e3e68ad2a93306cc1ac843ea92f16ec568549597fe3742a49c2170675524625685aaa91f1484149885aa91b400c83582131e9523c623388f10a8d1d261f583570871010616a855b18321eec39a87410e9231a45fd9137036214d476c843d05620102a45cc8f0e82303c35f87f103d62742a44c63d01f6319aa43cf3712ea30b42f78a1509ee1f8aa42cd770036213c2cc8f8f0ff1373e1e68dcea9071d841e587f8a90318a44e2866aa8ff0d6ca3ec5d3147151ee17180c90609073e0f081ce91ab358c46a91d0a8f3172c700535588e24d528c2c81528610f3e172882f1056217c1e79184a8ef12942e7930ea8eb07bc23d91c49e473c8c30580df004e30dca39d0391c4e0352a38c04328df04c4061546d8bae4fd62c493f1804e0352669cedd19a54d3619f93f4a13b1b4466c44978fbe4272002c005092d26b62b789aca6470b749914f998fbe3e625f0c5b717c12ece0148bb2977b0b745de4cab8b8e32aa09dd34d2671036e30593f08117036c0454135826a022a098c1310115040e09d808a81cb040c04540d181a2022a06ac0d50115034e069808a815702ac045401f803e0392a35ca8b0dfe2c0aa34c6ef1509519e1fd8084a8bf12842e985b0a7c71bac81d53a383321a329cdc6eb273518361ae945a81e3037c30680f0973b01345ce53799542012c56953278fae1f4459d52478cd62cba259c0210965236e22088db087542768b58fe1213a2b928b7d2f5168d45569d1916ea27325a46e54f3b9fce3732782cc89042e013416dd2f305b53c0e4b48ddc826f04dc0454e7ba4ee035c1874e698dfa50ca70cce47229a261a1b4c369163533662b185bb19b23cda701d3e316c535f60b1843c9a03158c2dd8c4e995f17bc4bf884518c647e442d8f051aad28562dd85631afa3cda46bc5db0ba62d0c46b8b2892e311c499348898366176c3464865942a00da332c5cf10c90e6e3e085c30af903d64b890ae804b25c407a8973004a2b142c88bff11ae19645b190af13f2517a012c5bf0736176458c80f512e6331444480e717fe25d446b8591217e196433280c1155625c45b190af195e1aa4012821716aa517c8aa8e688ccb0d641cd85d9163203d44b98cc51112039c5ff86649113349ca3146658b22196419a83eb16c642bc33240f591ae0e6c2df87c7067a222456280f501820ebc547941f061a1be45a681ef08d903d6555839b0b7e3a6c547804d0b2219642ec88d70f9242bc5b187c711122b1419e90bf1a0203e407a8e031c320b7ca2f4e03842e50749798e029c332d545b68e8716b63c0c39d81e10d7a11c40454d0196c6322c56e82df18562d547438e7a91af25c432c839b0bb246045b08591217e2c6425a85bf080e29ac5158b63215e207c28987c7067a222456288d71232261449c857d0fce259c06282fd06ee06645558d01062a10ec06088db854640d246bcbff198a313c68387fb13021aa4693817d0d9a002a444c34706822a3c0608aaa8a2716fc4b9851317fe26021cdcb0707364de2343d379160d1996645868722dd0e6e32c85910bba4cec1cd905315890e6e4b88b630b7e0e6c418899918c6519a1cdce19062e164432c8971215e2d8c2b785bf080e2b748c88aab06820b74a33897512e625f46368bff1762331449f9247155616fc5358a2b1302199489c830504e622141cd88d711b6216c4448f3a910b053c0ab89668ccb26042df8665110a05540a68966910b033c433886b10b6221479d4e198b2219644b890af16c62c1c2df840714d628ac4f1946712ea25cc4be8c6318da2ffc49f8dd31ba226044fc8c7109f62b748c88aab06820b741ca8e19130d519e3e3937506822aac72d8c44a8cb037c3018588a207038488153f5a7ea3e92a31c97116c551862cb87faa8bf1f3c56e4f33a8be2b723c5cb370f9a46022dcc5b90c46179c6a58919180e35345ff893b13161fec4c08c710fce3ccc3c54de58c4624646038d4d17fe313c49d8dd31ba226046f24c9999320c02a2fc7db166d388e17f838f1c45517601084ab1e8d516e1d68436a8b30654983545781c23d32a2acba70dc149ee55e927b1571514e97d864ea8a30e443f3544f856200da0dfc1bf09d951363e48b3a8d071a0c67e544b8c1e303a30bc06f00d6185c90c5449818e2b4aa23c09301221e42a22cae9078a2b4a061c0c30115510e1f7843c8dd31ba457e40ff95c20b7c557404381fe010aa20c2af05421eca7e7caed15ae447c87e837f1f9d50fe0d9881d088150f63e98a84a8770b341f6843ea8672a14a1987d3018e1f6c53d54398f6a10bc3d85437951a1c84544543394ee391c19e8e452866207440a8a93009629ec3ed8a84a86706cc53b9433286e10fc21d943704fe409c199543787d60f7c5499435809629eaa19c1b3286650d467eccfd13a150d60d99433286e11041699434a86f2a440d9908d287200dc2a994330bc60ddc009943707820fac20e8a9325e24322a1bc1b3286d50e6a1981b307d210eca1bc43f04fe50d68858a84a867) (ReplayFast.packedGroup 6 0x1b82055c0ab25860cd2055cd1301560cec10f80370206030c08f811b01aa26a2055c32b07e65152000d4bf23fa3bdca6287df238e4134a1b89e90e361224000855b02fa0d541ac92d510d20ffc19d80ab043e1b5c01b87b10f6a204415a82d7141a09e413f8d8102060dd26c0c6f9231e0e3c5a58a1f13ae297c56b911f1f9e1c8c17f82df1db622ec63988e711424b740eb486993d2176c2ad91c70e3636041f988689b032e9c6c0803690d30f048c792d5071e1f7ca1b81a9032a0fec3468a0d0bc645f46cf89850df2233c5a58ad70e0a47420bec7df13d2122400085db0ab647f48e3904d286e1c6c19a8337297a1b5c04294670f6a51640d483f3141a0ad434685e30df23f3a000d1fd1dee53143ef91c7209a50dca6483170fbe16fc3e3897512e6318c6368bff198a3dec3e98a0d26e2321466c8dd30b4a167c1e0803b017200040be80ed0ad20cd4438835510d220ac96a8381819e0e028fec9e923fa128c24f9260a5d32e7c345526181f24c4c8eb52558d221eec169910b1ef547f607c8dad13d1471e4f4871b06b6132610b90091bba30ac0c88037174e0a8c96d88d909921ed21ccc39912e62ffc3fc83c116621f6c88f8ff519e90e663ef87c7067a500482641718dfe2a243ef8a2113d21c6c3e38b8b067a44548c7817105aa47f440e8398a373204c8e3506993d21c6c16a87d303b2410c40e87b506ae41a48dc94bf125223742a8820f297a00dc0609260a3735314a6487df141a012468386f7216941a664590692323191c3218036a0d326e4a6489e90e36356475985b30ba61ed4a608527270252ec96a8d250fbe27a438d85e70b8632d49468d5b19c2403c5108563131e463ca628f7b127e0b5407e81d920d21ed429b86690c3e22fc8a4d4bf227f4d149a750698fa61e4429986430b65410e3d98e3b0f213ece5a4872116a53cee3ef91b89d733ecc8074e778e3627a442581ab103a39dc3dd869505a63c6273bc9e9286e156ca654df78e3627a42ad94bf103a3f4467ac6ff286d212e40e8ba71bee212a652c7db1ef524264f4871b103a2424256884b120203ec8344c7187de410a484c71b13d224042e885aa9203207431c863d10972e9c01b82cd0f6513b63ed87df1ef510a6173842888231f7c96684ad04122884276833d082211ac1a2911504222bb4407c1df1cb908261ad820889db4b3425294bf095612b438d84ed0b5a203c2e285c729822cf431e8ba7006e4c4c16580d50f6619cc2c4480f8c3e1f7c3e3897317fe46ac8dd44ed93d213b496684090b5a27a496684ad0fbe10d401b86471ef514e62d580fb22cd13b64f487df144217342e894c129923b9c4ba897317fe2ec47bd87d3141a13b436c9309174d13b62e885cd214e30b43f3837705aa12b42078d8d0fb60f0456b8f3b227d11ae4f4840909561f7c19e8209222a034c061813d1ef510464f4840f886a00da204c4ab095a4ba217dc9e905f603ec5d38f090dc2084491942fb8fbe28844f4871b068a0bec5768a0d10261dd47e842fb867a1f7c51089e90e360d143e2911515da0b5417d881d287e0e6692a87ba85f732944f482d519ea203c85394c913d21f7c38d899d127e3dec3348c210a6e093e5d387b4841303f46154171896a4d145a486ff15122d2c391872514be275c50f94c90fbe4dc40e380490bda1fec3fb884f07823e3c6e88ddd144101263ef94c3209a0cf425a86f7268a2d24024834528022882024d4c913321bdc4eb81c70bda17049b8899d127e45245a593cd10961c946638e770bce11ac25a87df268a2d2450f899712aa240446384f92986413411389e90e362bb416a8049041205b45d387b50a6e19bc25f817302e212242d086e10f8207e410b8329144108263928839110e017c484884f1cee3e3c0cf866f0a7212eca5c859f0f7a20d412784ec838f530c2e093712992071c4cc8997133a331c616893f0dee1f9c8a48c710cd2259c25d89d704ee10444428eb90b49071e3ef94c3209a17049b894c913d21c6c3fd87f70eae071c33489670a6e103c37b8aed05aa1ed20e3d4c90b824dc43fb94cd0ff62604a6184b5127a24ec49f8d4d198e30b437b87e7268a2d2c50f89d714be1024382870315da071c5ee8e171efe2b5c96a91911bcd071e391840904ee1f7c826822729724f344278e6d07320f6c4d8889d106a0bec1788209038d530e2e0937129921f1c4b9897d18c62ffc49f8dd318e2533c22d94c2a993532459e54cfa6e217043e384f912e62ffc3fb85ed298653363b286f71695530e2e087c712e62ffc4c087fb12fa24fc66294b9138a05f433784bb0b4952e6a588b4b0e5e277aa58c7250e424b829b8c5910c465332826c71d067a52e47e0943729860d1c510900f183e2e9c8268c25203a0ccc01b9317843a4c5c8eb504d8e361c74a5c94c3201e3f04a1b83471442307c5d3904d26e252c4a6554cda99242a29b8d4b91f8250dc1a38a212986403c826871d183e2e9c38d842726e250dca65c6ff297d53263908b40a98f176c7d549b18c5a26c2a62cb270e422c8aa61cfc1286e0d3496a54c1962e1c8458954bf960a1c8458054bd87ce0fa401b54bba09a03caa5cd4b915220d3c57a54b9a86e52e41a78aeca97350dc390834f15e14b5696a8aa4a96f2074810843b087206c4a5ac2d300e152ce31f8808a96315443d854af8b76))) (q (q (ReplayFast.packedGroup 6 0x1f7c50693711bde265c61687e70bda2edc4278f7b0002403c92e811b133210444ce893f11a2331c19e8a1f0b7e27a438d85370aa2155c3378199081e1e9483494bd2362039c80b85a10b4a0cac3e088350926395c9e0441182324452207c2d51fa2410c158843e87f7192496243b9903a0b5408643999e323ef217dc351296d04362ad87ba815700047d9407b93d22074000871b1d7200044f4855b2291012678c8f5480031f7c8dd80ab299201248c787df000228841a289e90e36466403d8d2b17160bec2da94bf0ab60434a6285bb298206143ab87b5056a3e0c47488e5118e2ffc66585971ef633c48e792d4830b0e4c3fc8d9f133e0544475410d821a1294452407b809200048cc807b1332267c631884505f652fc0c2807d015653244f4855b0cba01248c787df000228841a291f703ea36545db88830e36068420c905d056a0adc96a87b5286e0d8494a86d711b90bee024918f0fbe00045108b8b0b6a27a437b85c10dfe5314a1b92cd081210420c2c9e9030a05b45d38049231e00043ef8a21068a01ec4cf88450156532438d855b0f6a0ad45188ca50655061632e8049231e00048cc87df14420d1403d899f108a47dc0fa8d95176e22cc441899918c62e2c2da80ab299227a43c9871b2972144417d94bf021a53142dd94c1034241741cc92d4821b156c9b684a51c5a043431e8ba7006e1ed415086e0821b156c6418c671b322e9c0c2810c85f71bfc0d081c78582106203dc049000246640fa8c5b00f601cc03a94b880f701240009199231e1f7c510834500f62e2c0e3897f108a365203dc049000246643fc8757231e1f7c5108ccb18b602aca64834503ea01eca5c8dcf138a05fca628f7b2646320c96a94bf0b8a53042fb907c80f7012400091990ff21d5c8c787df1442332c30f80ab29921974145807b0ece0a749a692d505f652fc64194c50b7653041ccd1cf1ef50bee05594c9096a103c2e090cf04325244a6241c783ea01248c780ab0cba2edc44187df000228848cc87f9068a2e2c4bf8845038e01f414993c6838f1f7c0008a210092463c5c589731762332c30f919918b602aca6483450d8e19740fa94b91b9e05fc7c694c51ffa0b9c0e38ddf297d071e427889b0dfe081a055c4ed0fbe00045108049231e071c5c5897317fe19641a280ab2375071e4f485bf0b86171c1dc94c5298252fc0b8cc49174d01261cc81c7299201242df85c30b8e5314a608c49297d01263ef89e900921dd450687570732024c0008a2105f61f1c0b8904d020e52fa17dc7df12e62ffc7bd8bab0fb60caa0b8c7df13d201243ba8a0d0732000437b87c7222a05c419e904d298a0bec23586d7101d071e3ef89e900921dd450683990002288438d881d0356071c1fd82d50f76156c2ac94bf081e1f1c19e83410882408496a440f8b6a1704a62863d14810fee3ef800114420e6402489e90eea28340e3904d0f8e16d44848e77298a16eca6041c7835627a440e87570e361f7c4b98bff17561fdc195861f24aa062e0d5881d0f52156469d404993d21c6c02494c9103a37dc3d8415b8c8231c2024c7df237619641cc800113d21c6c3ef87f31ef6056c2f185e729821f6c1958049298a191c7848d99297e33d4a5483fb0bc1056e3ef8f7b077219640ad87c712e62ffc3ed80aa82b70e6404987df13d21c6c82682d50f6a069c08385250aba52fc28281c70316056ca6286471e12065c1fdcd8502790e663ef83991ef50ee62df85c7298a320ca5f43998e3627a442580010fa61f6c1958049298a0e64a5f8cf513d22e9c36c84ad081d02ae3ef800114420cac17283d329921b1c3e3897512e630b45d88f6f01550e66000871b13d2212c3e987db06560124a62827f974e320a024c7df141a53242038a2126e220c42df827f009224bc96a94bf0182413213fc7df14420d0450694c903ea4dc42df811b182e1f1c4ba897312fa318c6168bff1762525449f8dd31302300c731885116961cbc27d40ab98b61fec0fa89e90f2618a4a5c805117ba09fc055432b95b609fe3908ad68157289c6544001800202ac6448cf483eb1cb43918b4a82fb18e431e8036823f085c37040ab82fa27a45d380ab298a1f7c082811e82fb1f7c4f48775141a2e9c05594c5020a1d5c00086d7066e0cec19e83c10ff2266463187c70dfe16d437b84111511047e6108f7a81571f7c4f48775141a1d5c00085c10dee0e62000c9e9297e2faca5f80010fbe27a424f86d90eea28343ab92f71dee53148e3904d023653242ad85db0156133c12b84591a36530450a85e323163dea08dc5bf1c4902ae3ef89e9093e3bdca6291c7209a156c2ed84cf04ae1164a608f37142a046c2f1912a800352fc00080aa823705b477b94c50fbe471c8269437237625d46168da509f21f844bf884512e62ffc8c787df205e150c1e2862b1a56105415b94b88157344c8e380ab01a60d544ca40ab93d247f40558d131dee53143ef91c7209a50dc38d92d5023e0cd419d8359043e0ee401b817d0ab6176c0d484cf09ae046c13f89751e6e1be4a6084790186063c09886930d1a01c440885e303ea283415a8fce84ff1f7c4c485e30d1a18dc7bd417da31e1f7ca648bcf12ea30b47cc8f7b01aa04f4061411f9dee53148e389e90fbe0f04a5e8869229a532408183fb141a32140638997185a40ba081cba7010a) (ReplayFast.packedGroup 6 0x2abc67f92c70c864b8a69dcb1d16ca2d1c3a9861d05aa058c21b83df12d22b845ac86ed0d3e2c2c946846b1e0118163e98ce5155e33fc35f81eb0c0a190c35e4cff869a2a4a672c33d1a7635040f7860519ca33fc00992749a834b9c18a4d3b82ce34ec0f780710a1a49d269dc33d25ce0c3267fcce5074a004c8108fa70d7d339619e830e97d32b241a38a928c870cf43e982ef069a45648708a930c862c74431d0050c0617dc0f58bd30ea5190e3e98643221607ac94c82cf04822c2c10b90ee8c8715bc28484590fa62d943a9861d05aa05a40b18437297a0f7c5708be901fa11ac321886317e9315e17b839a974707ec192475396c61bcc5a887532226315c5a88b650ea643a45b1871b19ea2c748b78ba313161bf45498c450fb228a25d1cb4718c633fc69d475396a233d45b18b4719ca35043a98b1d16ca2e8c69dcee70dd61bf45ac8a93170e414c870475396762d446728d750ea6444c2ff8d3a9aeb324c889475399ca1f5c3a94d4196a233948b785e322222c2c69dc5d90b0d34de35e8753a5c61d4a672cb6319ca34dc8b74ce596ca33d45b18ce519ff116467f8d3788fa349637d8b0a99ff318c6a68b47163a42b42e186fb0b023b9c3758b0b018a1bf45ac8a93200e2e5c8704cf596c62d1c57b8cff22222c2c67a8d2502822d4469b847d163a45bc82f898b18c63b9c3758b8b067a0d3c5ac8ac928022a4a69bcb651a6e25d46168da29a6f1f1c1a5834f205934965a385b50b862c7470093ee99eb44445858cff16ca2d8c5a3871b0e4e2d4467a85c319262c7267acb650e4e2d4438d8b0b19ea45bc57b86fd152631146708aae99eb2d943938c5716a1329617588ec98e322640ed4c49842e0902621d01d22f60cd2620c0d50b1528a65148ae08b6f155423d84d88a83267449f8999198e35346e385b71882150444a8f29256212da080c10128dd305e59d87cd22dd2f6616b806f203507960f28070891703842454a75a7ee4392514cd5b155d288606a8588941b0254048865693d34b2c58549a9966e1d6459a4989872a3a44621496b8d0e414c99d4967960e17043768b55172a12242d28cc713321fdc484c75719110d261d788db06190ade1a482b707961d9c4b5448b862207bc245830e91d7188c8ed4615819e002493f4613a6162f643da43b58c260ed430a46c38dfe29f230ac61303de0c4c30981ef0c2a30dc2c286c2914b2ce4a0c87e68a7339242e98538910b39242e984a5190603ec2d5853520b11fb610882b28cfb2fc4a46465d8562443a276c98b13323844428440f8fbe01ec8dd42c587f635d49dd80368433128426b41f586c2515a055c3cd1c1d01ee03d80ab0dce2d2c0fa897317fe00cc276911e838f27140e341f58002403c0fa94c1110a01ec8c780ab0002349432e87df0dce287c52f821906b60d8451092d524da15cc4a2421983ea103ca5f89e9298222142e194c90ab616d402684d90b76531494a849d090a01bc036871b00021fcc3f681df25aa086409381291e1a19f483592ce843307d4a6088850b7653142da807b231e000469287df01fa4a7451041df893a128402685b51452049c09480d30352077c1628218910b01ec8c781f52982103ca5f800113d21f7c3e38b8b201e0cf41a58a2125aa124ca64840d28fa5312249c04d2816156c2ed929509b21144208c0d323ae049a0fac07b231e103ca5f800113d2403c0fa87c7067a0d2c96a85d9082107d63e285b5000202ac37390b514be2d2c377900f0fe6103ca5f807b0fbe124c4118b6b03ea21a61ad8a3883eb1c943f9807b231e103ca5f80ab000219740fa89e90e361f7c510919919de06144cf8bb7108a22cc4349043056a3b6c20c901925a921a620794bf00f6463c4f487930e360a2c16594410582237476d836125a91fb62da87b10f76135ca238533054a0862249c7c50b6a02ac37380010926403a3d4c5e30d191e9631e87ec8927103ca5f89e90ab619645a5856f00f6013426c846f08f2124c86687a906b61e9406f80d500e2083c16888dc8f5301ec8668b4b0e4a000485a8a5f231e19740fa91991b3e06142f947a593d2103ca5f9295009a156c3f9807b231e02ac0008e29033206bc685807123324d049b185330f21124e0708361269240c2208cd41009a038480093491e9a3c648ba440f800212d489f432b879a4b9208cc3551e1501ee055934500f653243ef8f3b141a02ac3738b4b065625cc5ff8def0c52363c5d88975185a0004807840f298a07d44f4811908d64b5488a92ff1442385c7b794b086573cec00080ab0dce49744f4900f05aa103ca6287df141a01eca648493144210448b885d31252046402683631dce0254048809725fe091ca6080850fde467c0fc8fe317be0f4c19583750a5e45b4320c0d5024d14be24e846f26d5124e000900f081e53144f4846b8ba601349b18d37034e356451a8036881f01ec3ef8f3b141a4dc4a6485bf096a02ac000865d03ea27a43c9900f0dce0b545a58a5f24ba1c946f7811b133a0cf449f8411081e0ddc3f088851eda259c5db8199122210dc2a385112979103e3ef800100f6403c05586e71e762834a64925d02364dc45a58def0822265c61689e905aa164438d87e725a2178c7bd840f0f6a511ca0d8a750f2214bc2f087db017e3f92207c65d01561b9c5a5872503ea297c03d94c91e76)) (q (ReplayFast.packedGroup 6 0x18542ba80c9068504b644c838518da36ac1a08ac519d62bcc16f8307185a22b43ef87e702aa178c1b382ef24ca0314014833d114e46040d98f59165204b446b8e28825b30b44568899166e0d9c17792651ac61c6c35e8b6308a604b44b3933901ce2d540ec82170fae3b1a096cc2d070a22b43f385e31ac613e444c8a2b16c619fc46882df0c3e18ac2f0812d0fae0db4894824d16b5229e2c485d912d52266453856f185a0e1445687e71ac613e4227867f18da0bbc4e4802b1132089c1a680c71142230244cc9c9185a358c39383850fce113c70488d11131229e61688ad0f26358c393844f070a38243f388d11392229c58e85f5113322640a591291b0206ec32888aa913300ac6168d630e4e0e143f384f9089e382433f88d105be20e442b81bd10fe2264457890b03b6360405d8d9c914f27240158c2d1ac61c9c1c287e709f2113c704867f11a231b416f89ed1f8a215c43c88a71132360453a8303069a076c0048d9d8376454253acc2d13da0e143f38d6311a20b7c2ba80c9121604bc0bc8a74939330b41c288ad0fce358c27c844f1c1219fc4688c6d05be0bbc6d58307067a0d340148155286620e442b885310fe21b445786150aea03244858a750782071451990e11bba27245ac41c587aa0f5c0e293ae94eb47446568a7503892e3e5c791d09b030e1416f836d22520a5c5c74cd199a2242a6bad43b0c7d35862ba85f299eb154c9834cb586b20fac91f88090ef646fa456ccb50fa631b46168d630e362cc467a8d610e3e2cdc45687d305de0d341a0834b28662aec57482d507d63f4471d92350efa369a6b0c7d31789350637d8afc99eb1f4c1778cf5069a0d041a5943315762ba483188131a7739845994cf58fa632d46168d6318da2f54672c1d11a9e2cc265ac6ab19690d0e1a1890a996b30b46b187d1081d3266516872b169906f613a904703792f3697d9458978b1f4459a4b7786d60dc40bc8ed294eb01f40974a2994ae1f5c533467f94ae19fc6168d630fae103a4eec6e70a3119fe33f8a4f18da30b41c282df252e358c3f3871b0bc6277400389ef115a01dc03a807300aa01440298341069628fc5238fe51496414c4d349ef818a3b024eecc2d070a1f9c2f18d630e3619fc5278a570bae4cb491794731ea1269e3768518915b3a845ea467f985a356c52b85e714b631b41c282df0cfe158c2ba8a53060626e41a08a3e8cff19fc16f8385185a358c38d8a570bce296c6368c07121622b40648303060e0d040e886b3147e297c4dc8a530d8a16ec4ee48ad85be242c6168d6300ea01cc02888d1115a21f4455812f038a44a2456c2df121628dc4f789a700a631b41c28897037a36ac6758341148e28fc456882f0d46218a456c6a110c7414c53141bd8d6606f233fcc2d252e358c03a807300a22344636838505be0d34006830323a232b40648575025e242c43f88ad0389181623e85d50b1517ee3e98a16888b111477c4579859a20740d9943f087e004c828422380de01ac30d4141a006088c74a406180c205045a840618fb61f4c33f85f7163a17ec88581eb044e1f345b280610c0a1aac2f18ae110c61164362871b1b3a262c631902d0f8e15e47fd48638fa628544dc8b2c8cff17ec3e687d300c218142f18b470ea632d43e98b65163a3b9c4ba8c2d0fb628a43f381ed06ee455a2fdc7d30c0a1f345b285fb168e19fc53a8975185a01842f187e706ee2ddc58e87db168e170c5b28ae121ca30fc57b8351061e03144314b778fa617ec549867f0dfe2f1253ac7c71dce171c5e28b1c8cff1f343e98753168e2d9430285e30ea23674301898b1dd22c722fdc7d30bee2a4c3e68b6500c2178c2fd8a750fa61f345b2867f16ed29d63e98aaf163a2bdc9148ce08bf71f4c53a8efc80c31f4c95180610fa617ec5ac87d30c871bac5b140618fa617ec5ac86050bc601845578fcb221640145a38b1d1dce25d46168d9d188a2f32030c06105de1f4c33f8643163a32d43ed90e48c871f4c17780610cfe2d1c3218ac88cff18142f187d3221617dc2fc881d05a61d1458e87b30f7638ec2ad8685161617143e38975185a28a40c59217006d01863e982ef0fbe18142f1867f163a01845a387d30bf62d649e98bcd8dde2a4a33fc7d30bf62d6480294ad196a46522fdc7d3159218142f1867f15ee17ec5a38cf50f9a2d945e68aaf00c20b741c78b1d0c0632645e94061955e2d940308af68bf71f4c2fb8b1d0cfe2bdc2fd8a75155e442c30285e30fa62d949718459142a2cb467086331bbe17145854cb5a00a180c9e8467f8cfe1f345e6c7d314ea2d1c30285e316ca1d4c7e59005163a3b9c4ba8c07185a367435f86bd188a079c22c90ad179a3d1c2528bf494eb18142f187d3221617ec2fb85fd03de2d9458e86bf0e361d445b187e31316318c3e38f370df616d4596949f1615218e5a38b651dce25d46038c2d1ac2160233fc7d31592218c5498b7710c629d488585f70bfa20740d992e305a61d145e992590f76212c0c8855b0cfe27cc5fa801f024529d63e98a7490c71f4c65a860110c532d63e98b1d0c0a4b1c5b28cb52532442c5a387531dce041c4ba8c0525562cb265ac7d3155e2c2c88887d3258e2d9458e93d3168e190e65a8dc08c0b18143e98ce5155e33fc87091590fae2d7c2868013067a4b1c321910b200a34ea321c7d319ca) (ReplayFast.packedGroup 6 0x2e9c3bc877514e6413c4558a5303f24adc460865914ae1f3453787db1486026c3fc8d7b0782003452382fb1475026e0e8809f013626644cb88a304da08c451d834f03de471452348c194b6188c63f91f0915704146108a56863f3ab49f28a4f094a294c2b185bb0c0a4adc24f848903a2027c04d831f147607bc0f3807101ae230479b897b12e630f466282310b4607e407388aa91830cf41a7830f075a291a455c49f0db651bc5d3431f894a294c2b185bb091218140e8809f01360d34455897b12e630f45ff8cc50462168c0fc80e70db6328c3ab8a730ff20f0418f833b147d181637c860514bd22ae1a686fd14d6235c45e46058c0a28ec1a688c114de1bf453586c10dfe292c23e8a4f11ae22ac4ba48d79dce296c79b8a5304ff522413f48c18dfa29ac029807700aa01d402880731d1e229a455c67f0e2b1c5452148a1936a4a2242bc7d514e51816029805500e601d403b8051114e181437e8a6b0d6703745e946058c0a36bc523834f0f8e25fc422928923ee0ddc18a8355147e1a861e492968c0b215c19e8347069e28fc52383110d66296c350860514a6408c525485790ae181452586a114a616d40708a4f0b862282453c6f925c1228652d949f14ad18162e2860490af027c37e86f90dfe29ac52f8a4b1f921afc95b835f06aa1c6c3a090f5148e28fc53789ab14851ace2e185c70b7e293c3598a4a90671fcc94b47158fb6295a271c73309c608aa27fc7d714ad138e3b787d70e3213fc2718ec48d67420c52946a18b7618160708a4e8ad318ac58f42bf9e860afa183c91b0cd5075e0d586850ee243220e9c35f287d0716167807082f31d443a2915c82970e1416f82ef18da22b4126814b19fe031c18180c502f23b7458e85d71b6505e6636838505be22b4126814b19fe0c0c0628a9313462d4417780c711322d8c05981d1185a05e40e287e90bde2c743028efa838b1c8c65f8b5e82f322b41268c6d02962a4c4d18b51070a02cc0e88c2d02f2353c3f440058056215c4ac884f03a63af4064890b000a075a0bcc0b3005631b4456824d02962a4c38a867f16760bbc0638659070a0b7c67f830303a628cc2f980c9060e2e4a0a5c14b044e02cc015867f11a230b41c282df1ac61f9c13a84f9107206f443f890b038a05e400481bb229d0dc61dc801304ab17547d5414b915a22641268b6311a231b4616838505be0bbc3f38bdd029622845a3836d22b243841e08342849b30b41b8822704aa27b41264371985a0e1403c87e718da0bbc9488e47000e09b43504255985a0e1403c87e71ac61c6c05988d118da0b7c1b38227049a17b40a588a106da44a419e8b7106962ba41e081bb15ca281c57585d71d2a2b9c2b486b3223d09366168d63070a1f9c27c80b304ea00ac33f88d105be20e40de887f0499071605988d123a206ec0bc4079880e02cc0e888d118da30b41c282df05de1f9c45380790bda052c450826d06da50cc1e082d50c2a07144948833270901e66168d63070a1f9c27c80b304ea00ac33f88d105be20e443f8079000e089c0de824d921605e400481bb049a0daa0bcc0b3185a358c13a83850fce13e433f802b10ae22bc4298897107221fc46882df03b633e412a80bb025e01f40bc8b8e80f302cc0158c2d1ac60e143f384f904ea19fc41c887f109e229c46882df05de196440e81b304da06f41b8890b286625b41e091d1195a06ec05d85f3025e01e475e46b393de3d422b4c275005623446168cf90d66095448588af0ad615a441b48a791322cdc6168d63070a02cc45386ab2559229e38d81d10d7e2d32419c35718911a86450837185be19fc059802b185a0e143f38d6309f206f448582750cb231b46b0830284db02cc6168d6304ea0e143f384f90056226433f8c6d05be268c1a683031142256c6b0826c860f00a42f7857519a2214a0aac121024a176c4f9412d836650fc067c5531c761ee471e80131eb502ce63682df070a0c1c01488990cfe23446168d630fce13e40aa80cf0d5602cc096883912b621fc485870916ed09b66168d6311a20b7c485800d0e124742096cc6d05be0e141838c2d0fce05544688d6304da0dc40578e8902f21a84097887b0aee179c1e08725016604b46d588ad0cfe0bbc1a68ceb068250cc30a83c106ce20cc1a18af715d2446c5038d2d1836395c5738cc922d120ce2f3856f07821f7c5a38b411436306c72b91411fb233248a3461585de0d34a1983410c291a8663682df070a0c1c4688c2d1ac609b41b880af1d1205e43f381551d15185655e94a515650d0e16a81c5903a5262059cc6d05be0e141838c2d0fce05546b1867f11a215d405981c504da3a241b881791d150716059857502aa13e40148e50819f31b416f8385060e30b43f38155005207142ba80b3019e30b41c287e71ac613e4456867f11a20b7c433886d10f220e4516826d1d122d44126c37107ae04ba0e2c2df121630b46b1840f0e0231b41c283070fce055427c812d005236ac44c88ad0cfe2344177824d143e2d444ad834d222a09b4744943318360dc45a480af0d461a84419883710fe22bc0e2424d985a0e143f381551ac613e4014867f11a20b7c51689bf1072215c43f886d115e185453a8254825b31b416f8385060e00a444c867f11a230b45158d630fce13e40aa812d081e2d3464c87011072215c427886d115e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106447488c713be039c91388a71475277e4ef85ac906713fc4194b718c123d7252fc3c1013628dca5286a1148d27be3ea8a4293bf18cc52b49c9868628fc1ee809f013a0f2420c471589fe292c2e08714936b175c791486389fe292c2e38715868628fc1ee87c712e62ffc37686fb14c629ac36d8ca30eae1c5453945458b7e218a27fc9b514c6027c03b807500e6015402880a100a62dc453589ef0eae151404980910de6297c27f89df0f1a2f5c5298a6712f625943ce871f1391299e1ee87c71e6e16d44b1ce01149d15164f789b514c61514533878310c915165b88a6b13de1d5c4da8a63013e028436f854514e6258c3ce871f1dd9258e1a18a3f12c62ffc38acbab0e2928a65148a7296ef2e9c36d4b71813628dc4da8a63194629cc4f78757145222f45234a7581ce319a514c343147e0f741e491f71d261fe24f7c9b50db6298a4eec55b1b6218fc60c83b905aa1dec01b81ab2886004c34849b5936a291c94b8343147e0f741e491f711ca2ffc6778a28937b21a45238343147e0f742ad89bd14de277453983c923ee23945ff8cef0f96299a4eeca4710d2156c4de89c98f9229ba4dec3dd013628dc4de88e911ce23944638c63185a2ffc3e385b5139229cc4088db10faa18fc5218d9b0d1527263738a5f068628fc04d8a37079233bc3fc8a670d9e1ccc7d293d6937b0d0c51f83dd013e027420c8a310792215e42b8a42936b21a404d88bd146d24e678c8890917b0b5445e491b809a0d8c0d98c6b1fba064c0c88049059e48d2020c3b9008223863a38c0e917b0d8c46e487781be40e2434c6eb14d50d0e1a18a4710ee28ec1ee886911c108c61188a4290d3026c51b835b117a026c51b891b14a61704525804d0b76293c2da88690dce1bac52f8cc314d508c611887cf14dd246e43489b914ad21a61a1809b146e296c48d85b50b8e16fc525886914a5246e1a18a4710ee28ec1ee88e18f8e25fc422867fa51208c41bc8a6f0f9e290a1a1c67f14a623841a18a5b10c724e4161c3dd05850d0e431809b146e269c52586ed14c625a41a1891a934f06cc1ab85db18d60134714929901f216dc038816502ce504c01b854f146a2222470c67f14a6218c04d8a370b6a269c2dd85c114b6293c52580f1253240e233fc8e114b6269c04d8a3706ae21dc51d8f1314de19fc4de8a428cff0f7433f8c1091c301cc03a805300ee014402a8863013628dc1ab8bc90a323c4c53789b5013628dc7ea83350666039408282131e9600dc25388e10b5526d643188771476026c51b83c107be0faca5e8a4314e601e4375899714d600cc16a881d1c761ccc533486380a60154039807500ee0144970809b146e1b9c43186f714c629ac52582171fea4024a5e49a7813628dc2df85c70b86294c5258a4f01fa3f645ed8eb30a6252f249cc623252d23862e786ed149521de029805500e601d403b8051013628dc45592e110ee2772455c3531f8d21de04d9403146d20ce525807700ea01cc02a805100a6269a1eec09b146e0cf44558a5b07ba291c1a28a3f106616d42df85c714a628e45254833a52e0f74523834b14760d1451f88ab14b601dc03a807300aa027402880a100a620cc52986230cde24e45ff88e110ee1462470c09b146e41041e087fa90ef0f74523834b139228ea419c3dd148e0d2c51d8345147e22ac19e809b146e01dc03a807300aa01440299003042e1464376947d149519b6375851887bb0f74535866d013628dc1ee8a6b0de6297c0f6833d1f9119b651d834110c628fa302d19114ad0f7645589b514760d0451f83dd14de206404d8a3705aa0cf403b807500e6015402880530c0a292c0269363190e14643738a5f0f961d043dd90430aae303c3a446059032026c51b82d5096a1bdc52f87411f6a31dc93e43dd936a28ec1a08a3f1156296c19e883314e60f74311866d14a6293c4de85e714860e1430243dd9156296c4da8a3b068228fc4198a7313de0274050866f1156296c1a08a3f080e0cf404d8a3700ee01d4039805500a2014c49e893b1272331c03c8bff14861fec3fb895f137a0f7428c8a5311c216fc43b86cd11f127be04d8a370b7e171c529846b149519b630f86231d4d181604e80a10fce263c49f86710cda16fc2e1861f0c09272604d8a37067a01dc03a807300aa01440298fc70dce4b824dac09b146e030452589c920421bdc4da8a5f03da3c424e4c09b146e0304525806d136b026c51b86f714be1d4462249a38dee4b82455c33d013628dc4558a3f06820d1451d8a470366268c16a881d294a074c1e0837720420ebc1ce855914de26d453989bf0d22187c0ca91bd264210124dfc5e30a1a35cc6cf49b58ab22074a1d83ef0c7e00dc348850d2371268e04d8a370182292c4b3c6fb14d5256637d8a4a811b1ddc04648d793a206c4634942c91570cf44558a3b0696291c46b891b94d6218e04d8a370dd6218a46bc33d115628ec1a58a47013628dc460c2d5103a529409694bc9157026c51b88c111563f1c52f48c1813628dc2498a6b0dd622f6a008a6291571bdc52548a781c235fc0f49030914733f47d5409b80e601d4029807700a2015404d86ef0a3118167538a4e863f25f449f920c85f70d4465a863f03664232136c61f1d6508c61c792888137014c03b805500ea014403988a7117a4f9418f82270c0a3ab436f86d90eae) (q (ReplayFast.packedGroup 6 0x19f203cc07913f61bbc99e89f680f301e4350426d868227fa03cc343142609b4503807906820d344ff89f70dd628ac376846b141519fe3758a2a80f309b4503803d007e1bac515881d1032286c517871512ea25ec03c89530cfe280a38ac6e7143e1f1c77385b50b8e283c369ce01141509b63f98343142600f401f826d14361c543758a2b102e1b4c5138c650ec6254c4cd87f90dde0f047ec89f68da70d2c2038a2f10421b4c4ba814b0cdb19b450146d38dce287c399834314261f1c2da86ed0dde08ac35f8a0b13ee07842ad84710da603943d28665006d1c561368a1b007e00f41a586e7143e27fc60188c5119231b44a98c650dd6289c5158733102e1afc51781d1123d09b601f803d0696101c3f98659104609b46018833119109b620387f30cb2208c42b8a0f0e2a0d0c509803d007e31944a9899b04da37ba42bc4070fe6196401f803d0696208c773897b1067254c63287158f96289a36bc6ef13ed1a862fd8a328cff31943ec8a268cdb1f6c50b43438686285a2a2cc0313f50f764f0903886870f7450d85bf0fa628cc01f803b0c46169401e834289ff1bb450543dd8fa628cc2c8803d007e0f7450785bb068627521eec6ed14163aac3738a1e8687249c4a98c650fae289a192c5b5063e284c2dd85bf141e420450d431f894a320c267852b26050b0e17392ba84632adc2dd8ab8814300746628c2701d22ffc68087fb13020c74787409fa1da2bec2e28b0c813b509c551409b8d7a2db203bc1a718624d7203acbab24f61fda039c42f048e09241088fe280ab49ec98840538d8211445e8405187f641da024c5ef1ca9010619f9322803b010452d805300aa01cc03a807700a2007497086e714c61bdc525854514a612940248a4f0b860b0c30f8f668093014c02a807300ea01dc028801d25c21bdc52586e714c6010452d854514a612942e592cc8083014c02a807300ea01dc028801d25c21bcc53586e714c61bdc5258049013628dc0208a4718321b5c94a4041808229bc029805500e601d403b8051003a4b8437b8a4b0de629ac2ad8343147e0f7404f809d014229cc40887d50f62290c38d89aa8143014c02a807300ea01dc028801d25c21b9c53186f7149601240fc8343147e0f744e483c911d223944638c6317fe0c9c3e38ccb01ce187c2cb8c6714a501063e7805300aa01cc03a807700a2007497086f314d6205c04d8a370dee292c0208a47009207e41a18a3f07ba290c3e48db714e6231c47489c8813b014c02a807300ea01dc028801d25c21bcc53586e714c61d5c3ba8a28803b01dc03a807300aa0144029801d14d619b400e8a6b12b20d0c51f809b146e02746228a3b05ba01240fc83dd110a294c2a28a6714b625cc4bf8bb1108a0c940738c6b148e36dc118409d803a29ac02481f9068628fc1ee809b146e027c050871b013a28ec16e831f14c61bec52584ff0f8e25ec4b9897f12ca2ec4422879d064a1d5c0738c8314a6151452d8c6b0cfe291a27fc01d14d61bec525831f14c616d44428a530b76258a18fc01d10d1027604d933d146d00761a18a3f07ba026c51b809f09fe293c38a8a47003a1c6c3a087430ea229bc45089ab071e290c51d81ed01c643d200ec715148e0c7c02481f9068628fc1ee809f013a1a84539801d0782106447488c71b6e27ba350c715148e026c51b86a127ad00764089441003a52ca38ac31f013628dc0248343103a1c5453988331fa2510400ec775003a089238ac31f0e2a20ce27f8a4f02f20c7a405c97512e630b45ff87e519b61fe23f7c7570f423d6c34a861f0b6a2fdc3fb4715903a026c51b82d5009207e41a18a3f07ba3f4471d87bb0eae1fbc0c58a4305ca34f227fc31f013628dc024834307ba01dc03a807300aa014402984ff1e6e1f1c52985c514964a5425285190c0a26f2350c04903f20d0c51f89c907924724474460585aa3064157917089ff0c7c04d8a37009207e41a18a3f07ba25cc5d884ff148e0b5440e8c8f252e357c5219017240113fe4bf884512e62ec402481f9068628fc1ee8db71392215a18fca5b063e291c94b804903f20d0c51f83dd013628dc4e483c911d2231c6318fa51dce28ec6c58a4e863f296c27f8813103229cc537831f0a8a293c529860528f2292a302c04903f20d0c51f83dd0b8e1f1c4b98bb114ae357c38a44ff813628dc16a8a5b07ba13fc537854514a61a843028751063e293c3628a4b0b8e1f1c4ba8a57013628dc0478a3b02961c563ed8a428d8b172c9fe431f87ba170c2f3831f1dcd181652d809b146e0b54350854514a6012471d8fd1288249f43f7860527751a862a28a53013628dc02481f9068628fc1ee87431c0e51043dd85570a06292c36285c703c207b43e382c3044a28ec4b9861f0dae0b745d88dfe89ff026c51b87411f6a31dc024809b146e0b5471d8fd10fde3ed452d927d181e202c76c8545117e294a024c4ff149601dc03a807300aa014402989a310661c54529886314b6174404d8a37259a12b44b386a106c613fc52586fb14d6529416a881d28b24d7c02449679066218c52d84ff14960d0c51f83dd149e17143e389730db62ffc3ab86fb14d6328c52f87f914e51a86523871510c6296c27f8a4b068628fc1ee86a1149e17143e3897f108a47dc52f89668d43294c1a18a3f0d4217441a18a3f07ba026c51b809f013a) (ReplayFast.packedGroup 6 0x7bc06991c5256e2a3c3758a8b18ee132c08e8970807b030453c803b073a29ec172803d0083408423d86ab01820ebc548839d14f60eb41bb8a7905de01044c28bff19421d4439f8a8f151a3b0ca1e902c808311ec61a87e4807b03041d78a9120420ddc01e8041151903662f185e7150e01e60d994c680832a24379900f151e1dbc2ab8737287100fe54486f3201e3d84547403d951233e434c898b0de6403c4868a8f20923d4a01dc0c106be038485b831105063e4c54240398076281c01c803d007e01044ff8347018227da020c03f04da00e4881811905063e4c50b403f807a0cf401d8a0700f2288c4fd834d068227dc78189fe807b09b403c8a23007201045098d990c3e19b450f84a5007e25cc5ff8a170fa6464451987f70eae236401e4041922a00e4136867f008222844fb4041807209b42ea80d9145601043798a1e808300e4700826c807f00e41368079144600fc4fb80411436036451586f30f8e0c9450f40d9807209b42ea803b140e01e451182d5103a156c60c8ba703560dc4059ced90d25010602087c6807f00e413686f90dfa287c5158c930cda52b43a8803f1cfe286a01fc0390076281c13685d51e32468201cca0b007200ec503826d007e27ec72d86a0807f13fc517803b140e01e4511885913ee02cc01f8343145609b403c8a23141602cc37b8a1f08be00ec503885913ee0b5427f8a2f06c6232460188c50296280c80b943f1436171c3e340b38076281c42c89f700f217ec511403994161bec01c403f92ea25cc0a58bb11406257c60140399456282c01c86f7143d00e65058079144600e401f86bf0d7a116406c8a1b0b8e06945d38927016614dc6fa84bf180a23fc5098cc50b4902ce50d85c704da1af423b86bf08be00ec50380b30f621ed436982d5086601c473d81f0834b282c06c8a1b0b8e22fc13686bd08ee1afc22f80931bea02cc01d8a0704da249c37f89f703d601c40d28130816701e4511826d0d7e074422f84ff145e00ec5039021202e50e44fd8a030eea02cc063897511961f1a06cc079144622fc13686bd08ee1afc22f8a0b0076281c42588cd00e2249c06c9030924f0784350413181b204c40b548cd8076281c40e826d05a60a0c76c8f54917f09b435f8a0b0da6401450b46d383d61a8637f89f68cdb09b4a3c8a128bf70d0482989fe808301e451185bf0bf500f637c89f6807719b44ff8041007a00ec7fe83c90d410106020866d13fe09b403c8a23119a25fc5c586f9143e1bfc505832588fa0c92020c9f70d42010450d866d13fe00f401d83c91ffa23344bf88c7133201e45118ccf171617ee50985c7110a282a020c26d0082229c4fd40418cda27fc1a280791446300c46388cd133225fc3698a2b0bf628cc3e385b500824b3420485ad0c3e332a020c66d13fe0d1460188cd12fe2ec45098bcf0082357450b46d38cda27fc1a28c03119a25fc13686f30f8e287c2da86fb0da519b635088bf142619b44fb807914463bdc42c48bf8cda27dc1a788bf122b286c2df8c0b0b4922fe33689f7114209b437f867f1415228637c8a1e8cdb01e4511826d114232243ab835b04123f1c50989fb117e286c2eb866d0b821b4a336c07914462284644875706b63f1c4fd834b0f8e19b44b948bf9f3a2f3a336cbff1af619b2450ca1f11421bdc50548a180f2288c10b88a109460d6c4a38c42914301e45ca8a22906718f45d3454585aa522a136c26d106627dc2fd8a33141e01e4511803d007625cc5d88cc5114215141048a0713fe0f247fe4545941e01e4511883313ee25cc66288a1110a282c37b8a1f17620d8c5e4803b0bf628cc01e89ff18f6280c41989f7117e370c2a2426d906627dc5078079144609b451586fb1416221450988a11e6e1bcc4958a1f119a24545039053117e27fa48ac33d122909b641989f7141e09b450585c50f8e0cf437b8a1f1196281c48ac34b1f8e27ea465c079144623244ff83410f4a27ea464c217191225a48308ba6917f20cc4fb85fb146600f401d8c7b0682280c6e189fa84db01e4511883313ee283c442804d14263cdc45f8a0701820b544fd8c9704d922fe03c8a2306960d144fd89ff042e32049b1900922f520ce507807914461bfc37c86fd1416287c5158833117e25cc7738f37143609fc50948bf8dfe282c50780791446331444288a1942616ec4ea4863983e215e5d3903690670d341a789fb140e1b5e95b8fcb238901462e880510f0e3eea33fceab142d169601d803f0b4a188c3504041803a0f2445b88e5130a00f401d89a11fe232c45d482dd067e0e3c02088cb02a2365427c8303122a17cc2bb89d489ff1f3450b40798d4201e433f43438df6282a03cc34313fe01e450d84ff06820d141a389fb140e27dc06087a5268913fe36b803d0dce287c1a189ff007613fc1938847079220cc4fd44ff807e00f43738a1f119223344a9897f18ca1f1c51386ed0b861ccc5058c93141d01e61a189ff00f21b1c01e803b007e13fc37686ef0dce282c4fb8a1f009a215c43183271192231c4a9899918ca289c3998d830f61218e1e083c9294a281a42bc9ff067a0d0495489fa89ff156c27f434389fe0d0c509885710c521a61ad8bf090c70d0c50985d31732128437789f706b63f64a5e8a3890af26e450b4833940e1e961ae8bfd03da0eb45e940798dce01e450f471586a6))) (q (q (ReplayFast.packedGroup 6 0x14443c98b690f8e25f449f8973198a2ec479c84b505ca373419181f9201207fc746862501d207f442d890f03e2016c0a7830683e3007401c885b10ce03340f841fd83fa080c54542d98fa606941bb881312fa24fca0c8b69087610e40cc81a7059a00dc3bd88090c3e491a161c0d3061d0aa65b487c70fa62cdc1548b690fa62ce458f87c712ea30b460387d328320bbc2038b0f0fce1f8c4a48342855300744ba8c2d180e50645b48f3905ca069459c87e30f4e0e2439482c3161e317415442c3803a272c58682a980be23d423341a592ea30b4452411d8fa60184060835f0366176c40a81a507a204744ba8377204230b42aa91850bc61f9c59c411d8fa6505446d811d0876088c154863f0d1d09de92b8b28807b0b6401e8f93075642da01ec01d00720b6401e8283007603041af8407096a2da413b84cd0f8e25d44b9897d180e2ffc5d8893f0fae111c8c192391ba20b0c7b792dd063a2c4458d8d090c46046c2f685eb0eca3e3c2ef91f4863b007401c8bff17623dbc6e88cc51f1634042b18c5d0d4e1a7c41d885f11fa159c41742c3a472460c6628bff16d21f04627831d16220b0c5a2431d8f82188c642831d0b410b0e00e803905d20b9c3e08dd116d20bbc62e85f105860f6418e885b174a168c43380cd08850b0e00e803905d21f045b482ef0ff212fc3b38f8f10ce1b5c06682c30afd111e5b487c712fa24fc4b98975185a318c20384ff088e0b942788377073a1f9c56f42c3803a00e417482e710be2e94161844308ba4be22b3c0e9131913c63e38975180e2f0c223c039003a1f1c4b98bb117fe25d46168c071f1a3dbc2238b21168a274c68094870fce1f8c24a9092888f007401c87c712e62ffc5d88f6f1f1a25f449f897508b6216c42f8ba511de21cc22389cb15062cac7ff84670ace3bd40778ba288cf301c2bd86b1088a13dc2334447803a00e43e3897317fe2ec47b78f8d12fa24fc22d885b11de25d46038f8b1eda158c62e8d1d0c46111c27880a108cd13fe5ff8b0d16222c6ca4a862304d913363e682d8897f3e6c85787fa84ef12d43e6801d165a2c745a389eb16d2101c3a9916f16ca1f1c50a879312ea25cc4be8c07185a331449f87e720be12549f4827709ee2edc72c8911060d0b6601e82830076018459d8b691bc2101c16c8371925e0d263e78ad285b32da46f094190f8e25cc4be8c6317fe24fc3fd83db16722cbc136c0391302374c7ca40618bb2038485b8061204107c66668b0e80c311e42c5403d850600ec06081b300c200fc1b8806f0aaa00f440e83491112187c50682d903e20d7c1e8897304da2ffc1ce84370782435a1a4c03d103a00fc1b884e700c20a0c01d80c105de101c2f1860907a225d41368c07185a0d9c59c87e70fc610cc7728343803a16ec62e8342807b00fc1b8855500de01840d98283007603041af94310c1200f4a0a83d1073a09b201ec03f06e21554a18850d00c20d7c1a4803d0fba4adc06094390ede403a1a4c35f069200fc1b885550366176c34994310a1a0e7421d83e3006e14d43d843718bb6408485b806103660a0c01d80c106e23eac11191c486e30d7c1e8826d25663b52136c97312ea30b46038b1f16762c3c5d88bff18ba34045698039003a37441728f6f1672216c7e28b3680c3176c0d9837104da1f348f691cf0cb20a0c01d80c107a225cc5ff8bb1099a13fc01b854f0d1a1f6c25f80611ba216547c644ff82da1f6c25fc3d112e625d425f801d007233145d88bff11a20d7c17285a50a2e3dbc1e98d5f09fe2eaa2d2c01d00720b9461689eb16ca2c743eb8b2d1e022d8c8748b5f0b7625247c587a70fc61f9496e86a702ae4e9a266c5db03660dc43e6828300760d7c0488fdd0366176c13691ed239e196406085a515261f5c03088890df2133469b8b508b4b007401c835f0fb60a2c1e8897317622ffc4ba88d1097e0b9428b8d5f07a62eac7c684ff81ce316c7b4812510aa020c8e080dd10fe22bc476807103860994798814986d60dcc0a48bf286e30d7c31a8637006e0d2430f91cf050600ec060837107a225cc5ff89f90fb612fe53d86fd15b90f461e8843398f22a0a1e8cf371dc90dc61af86350c6e00dc1a480c11a5d0d262ed81b30ab615e47d543439efe402a141c0c1050629e201fc5db007d0c963738ac0807700ec1a382838df21bf455f86d7158909b62aa85f90d1907c607090b7075640c20d2c815036635d48f5411d88820a04a0a403d8bb606cc40e8fab07a215e421d80d90c7e43e40ca8656807703041af803b150200f42da85bb0b862a0c54381b3034a3eac547811d293e18cc545868d0dca1554544902125490696060835f007a16d401d8a810b762a0c2e18a8701b22a3c08e949f0bf2442c54590210dca2a240f7830c81b3156c1e8857902f900fe0d980c106be206c4518348807b030401e8a910f9a047201ec0c1007a29e401d81f11246265c54280c115022a243798a8f01b2030454486f3151e06943e98a93007e1f8c4c2904900722a044d78a831ea626c4050861f0c4647b4543403f95122a0420786b50d5a00fc3ed8f5314f60b943e141f1834a03045448a8114f230b454281f10de61f8c547840f1ec21f6c7a9939514f507c654085e30bce2a1c0d985db1f563d2454741a581824034544411d81822a1201ec0c1007a0d7c186830f03ce) (ReplayFast.packedGroup 6 0x43c3d4857a807f2c3c07e8b1f01ce156c2ed891116622454542803f28621a2c574861f069e341201fcb0f01fa2c7c4888b31122a2a142ad85e3123a0d3c1a68ae9154200fc11192b72389247607385db1a0a285430f84590d26043c26c491581fa2c7c2ad85db06b6269c026929526c6124c57484d9281e2a841a584590d16178c50a49118d561be4542855b0bb6013494a936309b2503c22892e8921f4d2c55d49058ebe111a47fc61f1aa515a62b483aa91fb1f6459a48f58db63ada477c1a91862048a475cc0f285505c60b88c8291bf065453248db920a0b6230cc06f0c31022e045858891b34b5c93e8e6b0ab91bc657d86f116492336108908e865f0cbc06146558caa42f21fcc3f91285232e3778a7e917f30145d38ecb006d22be9058aae9147037c0b548a19536358c566487f812a0d5ca5e8cb88ed307b41a98e1e81730d0416e87690ed6262c4c288c718c62ffc3e394ab0d9e1b242df8443108e243443980b901dd217e0ab852090b72aa41a08ac286cb103c3f1423b824a048c11d836490b3204c1f5880890ab1c9439182d890a70fbc8a689f084db24f413640e981d2125c221448f9666123c57e4851867e0bfc46380308dd3119c16c40a18dd22cc201cc3ab05b1007601c80a0800b00e400e8004837b00740de484f803a256a421c01d1cb120ee01c801d294d150601c8540907300e400e8f6889db00e400e84ec906f007401c8cae879f00e400e83ce906b007401c948e905f00e400e88de905700e400e934c9053007401c8e22904f00e46f245b9803a16e2401c039003a52120a9c01d02a51ffe01c801d17651f7600e803912dd002e01c801d0015118e01c801d08c51f0e01c801d12890a2601c801d05111e9e01c801d1e0d1dee00e8fc48e6f00749e646e5803a3c72371c0391069003e01c800e8da7007401c926c806300e400e803085db00e417646a1803a00e46cb467f807200748fc466d803a00e46594599807200742cc4661803a00e47ef4649803a00e465442ff803a00e417f4625807200747c745fb803a3dca2f9c01d2015177e01c8fac8b6300e477a45a580723af22b3c01d1ce9158600e803919a514f601c801d19f514e600e80391cd9148600e85f289f700e400e84fa89ff00e42ef44f1807214f2268c0390cc1133601c801d1cbd12fe01c8836896f00e44154497807220ba233c0391051111e01c801d1749110e01c801d10bd0eae00e803910b50dce01c801d10750c7e01c801d10a9020e01c801d01050c7600e883880bf007402f4315803a214a188c01d176d0b6600e884e858f00e425b42a98072209a141c01d00722142101caeb11d62b9a0ffc5350cad07ce24b87e283e3156c0f1d3291d69042e37b8b0881b33c6478f40a5a2762d6204dcad119b22b3a020c6fd150900f6020803d28ee00ea020c03d007606cc2e980410c66080c2d54041807600f41af8d3b0366174c06c8faa8077026c81080c1007a00ec05292b7007a174c060803b01364084052847b063e010437e81098dde2d52052ced52092403a04dc35f061a0294037803d01820d7c08481f3110a11ec161849d08ae4adc280809a821300f401d80c103ce0724084810b201d04760c783748217174c25285af232e1b8c07d88030ca504260f3803d0ba603042d584a5201d0296084803d0ba616bc08e803d007602942e980fb0ca628d40858fa0823b04247b3803c821300f401d80a5023a174c060835f094a127425081f103fe06b403885ad021248cc0f1831483ff0d7c0ff41f186be194c2d481a7032a049421d843701ba52d440f40a586be02941fd83ed03e206b403882c70ffe10e20f8c3fb07da19242e9908301820d7c21d843710260b1c2b0807101ba049418a85a9099e07c493b847103f907c648e81f2814b174c841835f0b564eec9cc85ad094248cc01b9277247e12142b084d902160c3a01dc35f014a07c4810803d0ba6080c06085ab007641241358fcb201d09ae6b78070840700f42e980c106be080a0f8c0a5007a174c060835f03e200ec2d58203894a12740ffd00f24ee07f60699233024907c601e904901824adc807414f803a00e446882e5175627e41e985171ede3e342908e5f010602e405a88af1216376c1b9826b1e61029601e80c106be02940f884a5093a053c1af90fb034e00f42508037059a12940d680c106be155c18784310f761d4480741f18ba607c42ab84d7021e16ba0f8c35f20420c3c2e981090b5d029601e835f014a00ec2e985ad062216ac9cc923303ce12945b6403b823a1f4c3a9803d210600ec30f87db03e212943e987530a7207c689e899918c64fb43e340a58ba603041af8115021239247be80a5093a053e0699277201d04763e683af007a174c841835f0f92047440c8617061e47143a385570fe214240a7897920a23e240d2c1951481053e2e981a7022a042426885ad0942194a08ec11d007a174c1af8843022a04240a78a3528bd053e08e835f108604241d7830d034e030401e87c90ba6194c2d884a5093a053c069411d818200f43e483af0ba60d7c3e7830f061a04740d28091148240d40ca8436834b174c32993990b56034c252814f83ce403a08ec09521f24a9a01ec03d0f9200ec141803d00c21f4c060835f05de12d408e8b6928321f1c15487d5034a0b641e083ed07de00dc5698039003a)) (q (ReplayFast.packedGroup 6 0x17ca395c7511d511c9e4e78b0f0bde0c421e3c97f108a25cc5d883c727ce105a2b6c7e11d6e284c58785f1139e17bc395831111061c7c59a86fd150a15b43938b310e36311455086fb0f362bf450b8abb05ba247c6398c6d078e239c4f74a17939e2e5c6448b1f0efe20dc59d4a138e4e33920b9c41502e6106a507cb0f0be217bc61689cf121606f43f246518ca20c52505c6fb166d281e3a08a038dee2cc24ffc14b06824f524fdce1b0ee21ec2443c9fb075625fc422897317fe25d461684f90e4a273c2f8831d110e24cc3f0856d100618c46829231082e0a4420d49fb961e17c44e7885493bf173c4ef49f792fe21144b98bff12ea30b42cc82d906221fe441a8883278d27c61c991728eb71d7c3ad8bc5167527be0d0841a93bf1294689936d01ca16ba4eac97511322a824e4c3450792199c7d88cca8ccf26644cf8c63108a1f1c3338416937b204416687a32965268e16e888e93430d8c71f499b92fa24fc4b98bff290126361a885590aa652f4a5b4979a1aa27424b7c2d5240107ee4b98bb117fe25d46af81fb029d259e21b87ad08750ede2ad88170bb61a540cc81af18d21edc3f882b5076d256e40e82d525d63f42291c1eb0a4500662f5801892b30f244154945815a0c8a4a1c1a901f204a2461c0370aa618e48d7401f803e48ca454c12f10f6111a437cbfd170e11ec81047ed9302111a300c60103411c6631282d88c3331bc1d591f28c030c7c443458f8a620cdc0ca80848b1733b44618d86839b0a9c0e64525915210ea237c74324e911a6038902102ce0c3a184c0c901961ba2159c5250e3107d61f79234836b2bcc1a28ac4824f035491981268307037c0fa406f9b321294323916680af1bcc598403b807616fc0c1805700dd060e037803b0b7e2da40da82b306121d440c143098c062cba159c06f007616fc5bc8b690df2324c59e41b5836a2da406f806f007616fc5bc86f926ca2cf20dac06f007616fc5b48b790b6a06d42c741f586c64292037c1f5007616fc2da8b7916d22a1c0378891167a0134159858f01be01c426c85570de62d0a159cb6903ea2de423c807101be00ec2df85b5150e01bc2c441f58b6a2de45b4803b0b7e2a1c0378891009a16242c3846f01aa2cf454382b30422058a037c03b0b7e2da4037836306b62af42c581f50c022cba0fac03b0b7e2bac2f181f5139a43dc30c87d3196221344c283c91a922ffca30406f807616fc5b484690b6a2de45b4803b0b7e01bc5a18e01175901be0378b79009a16d4184858592c6041a184c03b0b7e01bc5bc9299273d058e3738b3e80df2de402685b516d2058c7a685850b1601bc062803b0b7e2bac2f183090a7e0b44124430983ea273401d85bf03a20c2443790f686130d2c1c783091961162e01d85bf16d211a68028b2e82c7037c0b18e2883eb00ec2df8b6916f216d42348a87009a0d8406081f5243d11a65b485b5172200ec2df8b7916d206d623e81838df22cf201dcb6916f216d40da8183139a3f4c01d80e10b1611f45918e6f04f701341b081f588d207d20c1ce01164639bc4a18183018a1fb20c1ce011646060c3738b24830716240c19005163d060e026846f1572380459182ef128a09f41b18ae70de62ca4168824303a20a1413d81dd1fc625643ab8775174e2cb461883c902461fe40c3818313320dd445d8ceb15a125663da84c10dc125162378e011646428410a8211009a258c01b8c310246060c06147ed928a2c94026846f08f22564038895b0b121fb406a495b88f22ae41a0895900e23804237895b22322c7a4b1c4a30aa2135a4adc5e305ba2cac30c892d070a441a4acd465163d25167009388928738045918e6f009a161c4f0936b09b2141403886e7164a127c3f68c40836b2da45bc85b5036a380480a41b5836a2c7a493c04d06b6152401b821304fa01c423c84d90a0a161a0dacb79009a0d6c5b485b528ca249c2a481b5006e190607c8b9c8a9301341ad854900e2029c237827d041e475c320427d848a09f4123454988f2152426c49278426091c1518332836b2de42da8b6928ca01341ad8927006e3ee40da49278b6a2de41ad804d0fa62cb45b4946513961f6c07c81a715a2049c57381f50f9a0f1406289cd24262cac1a58288879b187c6eb8b0f064f3acc55d422d924e2cec1a787c712fe21144b98bb117fe0f344e287fb083205fc4a1822d064d250e1a787c716760f344b98bff1b9e1fec30f8b1f20d62aea493c34f0f8e196459d897317fe2c7c493866d1fd60f2c59987f90eae320c7574927869e1f1c4ba8c2d167625cc5ff85430ff62b4c493892b803623f2493cb3b0f8e25d461689cf0b320e444c3872511f924762b185bb1e6e25cc5ff8cc5189e373c48e8c271302002c37280b72139247679b897317fe373c4ba8c2d1aee25fc42285630b76313ca4386590c3e24740cc81a10d1a220c2f19451062124766bb89150b320b643fc8835083124561c88d57130d20de79b897317fe373c4ba8c2d1aee158c2dd8c4f18c633843ee8ba9079620da488c03f0ab6176c1ad804d252a4d8c5ce81af035200dc29984a326822ccc03885b70f531b9c598403f961e039c07e8b1f1e7216ec01f881d15d21ea4542835b252a124c2448aa10696348a3d4cb0f163e16ec79c80e70ab6176c1a787c71a0a348c4ba861f0912301c26784d708b2) (ReplayFast.packedGroup 6 0x204c3a444c5965e2c7c2628d4d1a961b9c3758459166208ac59b44c59316356c24bc7d915a5106e6a6890d05e63e12162ca85058a0d3c1a68ae915420c7e37e86ff166e1b5c57e41bb963e06ec542834f058b1f1c79b85c1058906ee58f831f0f8e3cdc14785c1161e1d140dd431f86960d145508abb03da1acc928428f963e1f1c79b85b500761704587893915f9076e58f87bb0f620a9429a8037032a076c31f8775165e00ec59986ef150a0b545748bcf1716243c55041db8f761ec41528535006e06240ca861f0eae2cec69c837703b62ba41c78aa1188a3f2c96b41db85aa10ec542833d1e6e1bfc58781bb99262bf20b7c361272d02be29a82170f06503419d4051880e0d9c02880af288a0f0c59d814d157504be59785c7025d053637e8875150904be57e947f007502be1bc834b051e25fc422841705be25d46368303029a0144310838b19d623441b590e7037605bc057812f10fa225c37981da851f01441a586f30dd61f1c5988b330df62bf49f28b0f0b76221458f405186f20b7c1b3834b080e014459d9445051a35ec2a18c5b028e105c20a89c5106a0a4c433831f126a0a3c4ba865118da234431783030ac2439c0ce8ed6851f014459d8367080e51141468d7b06f20d2c2a18c5b028e10541498417138a2cdc3e3851d051e20e437c86ff1e6e2cc4162cafd27ca2c3a0a3c37905be23a447388bb11a20c0c1b590e7053205ec057814711510a3e0288b3b06ce101ca22828d18b6150c6bd8b3706f20d2c4e2851d051e239c20a88350526220445882c100b20682147c37905be23441b590e705321e9a146c37905be0d2c4cc8997133e22ec468884519d60c0c1b590e7082e0e2c20a822f029a0a340b780af18c1014659b83670696014430f82c5165e204431d863f163e19443e385c115fa13142ad82cb124208a67588a8480a32cdc1bc82df06ce0d2c20d858b15760f0c028897512e625fc32883c718da2ec44228ceb060636dc6c3838b082a0a3c11480ad092d01460cc834b0f8e16d428e8b2f10221a4c2ad8afd0dda1bfc2e08b33150a014458f458b883606641b3834b0f922ce40a589750f8e16d428e8b2f10221a4c2a9855b07f22bf440486ed0eea2cca28ec6630589106e1bc836706961a8c28e87c91672052c473841b056a131458f858b161e3b9c9478b2e8a3b2aec676851d11cd162e58f8367069622d459782c50c3e1a8c3e385b50b5a3acc073858b157522d61a58c2301ce162c07e8aba898b0d2c3288bcf0f8e2cbc2da85c110222bf42ad84c50f721df431f8cbb006d21d6375906316651946328887506962b4c16f837912ea31b4181897f108a25cc5ff88d1080e2ceca22862d082a105c873814d0bbe02bc416487595a61a8e4ba851d82963992162cad3058a2c7c28e8bce858b2b4c1bc834b0ca21f1c77385b50b8e2c3c57e86a3116e2ffc2a18b3b058a1df46418b330dce51e459846a385be0c0c0628cdf16621b9c4428b328ca32b4c28ec97512e6052c5ff8b390a86513224bc0ef058222d443a44458df21b9c5428c1b16650bde4ba814b15a615bc1bb838f15d20f7c17b8a4906b206cc21d881d1cc10bde1c78ae912ea052c5698eef138225d461689ed180e25cc4e78b1f0636422ca438d15062a0bdc47684450d46125a100cb3312ea31b461682dd040214741ca8e9106011476574851d03f21bbc5428ae90dd61bb459b88bd15f914764e78b3b0dde2a144b98bff17620b747b794ab12ea30b44f6897b12a6211c30d8c9b1b1e147437386eb0dda2cbc6328b31166e2bf440e8b3505aa1ccc086461b8ade0eac223831f05b21c9c43a94871dde03ba100cae9166651a44b98bff16762ec4a5582dd1ede16ec2e1883907822cbc0d985c515fa16d45998975185a27b463689cf044e0d8c63594a51c52039c59b80c5108e25244ae844f060a080432846058ba21f7c2b789cf0f8e171457e804d110a2ccc37586e7166e2cc42ad92950b6e128445c8b3b0c3600dc9b18abb14762ba430288bc947720ec45d88c71bd215cc018461b8ba218f407d81a90d1a048c0b3861a9173156c408863b1b6222e40d4803684ff19f413f8a85009a22141b08b3325521ea213fc6fd0dde2cdc13f8b328cfb03f480180f306aa19f43328a85010a1bbca448b329257101c495898b18c61f1c5c5833d069e0d2c55d8a851542082433e8b3328fe28e63768afc925717bc61f892b15a513de2dd85ef069628543e384f71ec625d251bcddf15f928ce2e28a2f807a2bf2515c0eb064606046824a298f8e25cc62794870071214e1b180d10241130e7db86be86d320141b443f7963633845724369a67a3eec04c83f707de061c0c886d9093e1b6c10887f327ca320c7808bcd0fa601345b987c910a611ec84a84c30476492406280d10472186c038868d277e50645b487c7199a0da2429c6db0db23eec04c8191030e0fbc9f28c830f922dcc02684891452031436081d1046a04a42da85db10a62a7c54e809d19b1214e1fb88531a2128a66068120944f2e9c04c49478662251a511c4a5020a0394238931b08ad287e0f08a6c94371dbc3da4a1783264b4a121c04d04864da4108803701aa23ba509cc63133609b24f7c71b0ea21f8c9f980df035a178c7e18aba8be724b40628cde89e73d3c56344d1927a262c4cc8dd30cd21f8c3f384d109e6)))) (q (q (ReplayFast.packedGroup 6 0x25cc616895512ca2ffc2278e091ad23e6c68c839709b60a5c0c085ef161e1bec57e85e30baa0fba0c0c18105b20c441d588b30a2a1bf415f44db8e221c4c35284eb0a36236c26d450783e2141c59d43ef966a0a442b4897317fe346430f81b30d190a461f78b39052215a22cdc6850ad319043c986eb0c350a461f7859b16762ce429b8793011a2a84203897512f625cc616896517fe113c3758b330e9a2cd44d4871f1f3634643ce86fd0c3e060437d8291057e2bf46ef856911611d361f78b39011a1a164ea84968b3707c4283c815296610e63c982fb8dd60bec37e841b9666085454243ef8f9207c459d841b0872206c1f7843d03621a1403887f10e9a015a20dc7930836206c0f8843907de071411c88f488730f94607441b811a0fb63e79378838b206c6078b9b087206c40e243e58aaa35020f8c08d154207c420d8341069a2ce455d8a85103652f41f28b3707620fb41f543b19036182c30889d10c1e0ec477143eba86235021f2c81b05aa154c86488e112dd07c61e0808d154219641f28b3b07d62ce40f88507166e154c2ad94bd07c22bf455d8ad31a66052c4628975132e52ac7b787c70b8220e2283c1f107d62ce404687930dd62ccc28389d515a60f841f6c54f1a8107c62cd83e507d62cec0f88b370dd60fb430dc5071665166e1f28b3b07d62ce41e0808d1542196440e8b370dd62ccc283897512e627545ff8bb115a61fe43fd8c5b07be1d8455d82dd1f1a489c1908443107222742cd890b03864e42283cb370dfa1bec76a8a8515fa320c94c828e87db2ce41e0808d154225cc4ea8bff15a61fec62d83df0c3e2aec0d986910c361a4c2eb822283e307c43dc43eb83e2206c1f583ed0f722cda1f6c3eb07ca2cec0f883ed084f206c37e92011509107e036860f0fe230dc02b43ed90360f04607841f0c1e1a5434885b50c3e314a1f5c3e516760f0421394bd15760fac1f68b3687df183c28387f087db156c57e8a0719c50fae37583eb16650f861f08f2c87d7023455082dd1cce1d646738bde87cb07c41e0808d15420fac1f283ef07da34cc56980370f922aec40a808d15422ce445688c5064207e421387b905f723d459b41f185460bec0f883ef006e109e2a9854f1a822cda0f8c2fb078202345508b3b0ef62cdc0f88f2f0f9e3e6c3758ad326f2266459982df084d07c617d877b166e07c4151808d15422ce43758b330c12322455d86fb15fa153c64193e5006e2c7c58783e313fe2b4a3bdc2d50ab610967578a8483e30bec76a82d503e10bee17d84251da91a0e5ff8f9b1ccd109617d8b3707820234550842516723cbc3e78ff30eb22b4c37587f905be012c5998999084f322436d88c712062aea212c2fb166e10941518427011a2a8434183e50c7e2b4c34988990b6a3042341c2fb166e10941518427078202345508b3b0c120b3c341819507c61a4c56985b513aa1f1a341c6eb1666322455d80370a22186c4cc88c718c6489c3e3828f01ce16d40be85ac8c370b744e78ff90ff6187c34986910b6a3c643e38b0f12ea25cc6168bb1089e27b49138f8d0c3518260208b36883b052c5c042fb85f60a8c31f817d163e187c16a8a850782107472544238f9e2ce220ecb3b0ff6300416242fb85aa2a142128423084e023455086930d2216d434185e316723a6c4ba8c2d1e4a1f8a0adc1f90db62cca046c15b150a3ac40ad8749166e20740468b3b05f61dd430482cd2966108c20e830d209e1b6a304c749166e023459d87750ef50e7640e85530ab200dc810923f07da0b34893415b811a2cec3a48b37103a0b541ce8b330eea056c70387b919ea481a1cec749166e20740468b3b13ba28e2046c39d15761d2459b898d06a220740468a850dfe1bbc37c8afd16662cc495b8921144e0fa4a5b408d8e922cdc16a877b011a2ccc3d287a8873b1d2459b86090c820c5c1ce899918c61f1c51986dd161d1e0e37f86f915fa4f94598439d862e1d2459b881d10de1d5c3fc8bab07822b4c1ce878305aa0d7421c48758e5a0c42437c3170e922cdc3bd82d50f072a1437f8a2e8ef71d2459b881d1c0e40840e947498de62cc437e86fb150a2bf43a2c35d10dd182659c87450c122cc41d7830d06ba394a3a2cb390c122cc476686091662394c1d78c1d03d2235a304c60903de07b44e88a85285a1d046b64609875e0d7c18645298f4a2a1218fc31f1c99023e3d48b328117023c304898d103a3d743458529083e3f5461c808a8a53023c16a8439297a250429446dd8366175c5b89021216d1ace1a788a715091a8e3768b328cc73d141d5877a8ca31bdc57e46418c822a147258641150a0d3c574841b063f0c7c54246418836190499e8b308c83106c19e86f70dce2bf459986411de22aea320c34501822ba2310c6e716651476060827b8bb209ec90f441b95420d2c1a68341150a106c55d8ae90a3a162e2ec8183124e069c320451d95762ba457e8a3916661bec4648b3688370d0455d834d150a0d2c574841b04122ccc37586ed166e11ac57e441b86822aec1a68a8506962ba458f851d165e106c599895f15a6052c4cb86dd191249ac59d451d86822aec1a68a8506962ba419e88c1166e1bac8298b32898b0b54a1f441b9e722c7c587834115760d34542834b15d21f7c5979419098a2cd434f841b131626646b487e725022cdc1bb8b3b05aa) (q (ReplayFast.packedGroup 6 0x43ab861f0cb2273c0348ad30fee51144cc8997133e318c6168845010e2ce4320818506fe30fc53884150e36365427c82b50f36148459b8f97021a2bf2043c7570c3e023457480690fee26644638ad300a22a843f980870f96047455d83451b6e07e48d391b50762283208ed041234e1e22043c7570c3e023457480690fee26644638ad300a22a8459880871576410431040879662023457480511542187c1a28517125e039c2da8ed50dce1bdc5998afd174e06241b08e4280d302340348abb12ae021c15f861f0eae023457487fd133e21144cc8c631176062c599876f03fe3b52043c00100d22aec30f8757011a2ba44ab87fd1332267c422899712aa30b445d8535166a021c3e78b3903fe2cc47bd8ed519f21a643888ba706ee092c08e41ff8d8e06061a289cf0d5602bc99e8aa0815f0e3c41582dd21e5021e0468ae9068a1fcc59987890f220a94155808d15d21d5c37386ed16622bf43e7810d16721c6c3a88cd71752178c55087ef02b20e9a034c7f30a6a1d5c30f87cf167219043fb899918c61f1c2da80af0302021c59994470f221b9c37681ff16622bf483280690ab616a40728471099d021e10b8087174d02be0c580af1665062e0468ae90dd61b9c59b8b310ee605f40dd41818f1246d476a8dcb141900064008b3b0cee19e43ab861f011a2ba432c89cf0fee26644cb8c63185a25540c08817167219040c58b310dce47bc37b8b33174e1dbc000863d166a0d943f28b1f179613ac42f94af1239062e40b8b390c8219cc0468ae9037605f43bc8b330dda1bbc57e8a851c1a2c3c13f86051541060659b875710022cec30f87f71332318c33986770a6a023457483e5163e28340ff86fb0f1e2bf40c08f371daa22445874181868a0d3c1f7408d8302062c180808c811f0ac49e1408d811e2cdc1118b3b0302062c29a861f0eae023455083ed163e28340ff878f0fee2664631841f0de61f1c37d8f37166216d457e8e01161d107e1a0834d07df2aec20f8a8487db023c0c5818107cb05f415783b1966e0a3e37d86eb15fa2f5c59942238316023c59b81810c7e1e1c75b418b811e2cdc75b818b167620540478b370302023455087850f0e1dfc01b8ff31b822cd40d58b3905be052c1c2871f0c823e444ba8987018a1bcc2da8b310d1e157c66f947704460a3a0edc3591885062e0468181011e2cdc1d88b3903161c7c59a8757166e2a843ec8ad326f2052c4cb86eb1756076c59943b18366023c04683ed0762206c1f7808f166e23ac1f28690883f085c83043ef811e2cdc0468aa10e36062c59c881b07de107c1a68a8503660ec434785db1a81107e38d818b1672023c3e38ed50b6a304c61b43ef8e36062c59c808f166e25cc5ff86eb1666023c0c08757011a1f3c56993791756076e8298aba8317023c59b808d1542273c32086fd0df61bac76a8a8515fa2ccc8298ddf27ca2aec58f8f39161e0b7479b85bb0366176c0268c6b06c63f744b9898701ce05b45d88397072a223c514408f830220740c587a107de2ce40ed85e3083e023c348441f8302107c59d877d0c7d107e0c0818b07de2ce40ed85e30c82207404787ee87df1e843d1881d0e8e31a46078611036210f434883018562065429a803683b719040c0818b0f421e8c38d881d0fc6262c63187c70b6a023c34a93ff0d26004c76c944f0879023e0c58181036206ac3a88ba7011d062e40e818b15fa47ac1808b390302062c57e83b9150a1bbc599877516761be459883ef0bc6156c40e87570c3e24043fb8c0103b50fbe0c5807915f90c060c58afd07722a1440e830124321fc41d986f908da2cc2180c18b15fa156c40e853b13a1062e0c58a02858b207470e88ea831720740c08757011a2a8437f86ed150a2ccc16a87750a8a2e9c3dd8b3b167206ac0c58ad30296265c3fc83c112d908e616a8c8e83e30b747b7418183022cdc1808239166a1ccc0f84239847207c2148c55b0f6107c60f88181166e0a44180895b150a20743d8855b1d5d08e60f88181166e0a44180895b150a08e459c8641103a023455089cf0e361d440a181b1087a26f459d86ff0dde1e0c57e8b33161e320c18d8b1f0b760b14a43898712ea25cc1ca8c2d12aa2ffc6628d0105b20c443f183eb9362189422387f70ff20a5e14b84da86030fac598429183022cdc148855b15fa07c437f8300852308e459c864103022cdc40e808d15420a4438d801307d62cc43a881b107421a5456985b51ee90fae0c08b3703e21be4180d4a515090a460c08b37103a1ec211cc181166e08e4598874119c508e60f88181166e08e440e82910602338c33d87af08790c061488181166e20740f889790fe231a40d8843d05aa394a148c181166e303c2ac8747287108e640e8239181e183c2ac87470d2210b43db4239903a08e46718c690f5e37f211cc81d12f21fc489b8c688303060459c87cf0472060459c881b05220234550834d150a0ec41f542398082060459c944d083e0d5c55d822707de060459c881b011a2a8418086eb181e109c59982390db5107e113808d15420fbc0c08b39103607c40e2850706022aec6448eb686032b4c16f8b350f2626a41e98ec317be1bac20f8999132e0ddc45d88d106021bcc0dc43ef83020afe3e58b3883030604046859a83031e4c0468aa1080e273c59a871f0a0e15a44d4897512f6) (ReplayFast.packedGroup 6 0x2cec6df8975185a2c3c0c780db16761f2408e8b31167202345748659139e0dfc61f81810786062c55d418f811a2ba41a582a281b701a457e86fb166e2c3c08e8b31011a2ba406d8abb031e2a144558aa100a22b4c3e78b3900d22bf400089cf1d660d6c0dd8c6305fe0f046ee86a2831f01a4757418b8bae0d54245411d80d2194206dc06915fa1bec0468ae9161e036c59c87cf15a6014452a8aa081b72cdc0468ae907920d140348afd161e00044e7811d031625d46318c2d0fba2a8406d81ff0fc61c6c37b818f0d7e2cc20ffc08d15d20e441bb8b0f00d22bf432c89cf10be139c03880e30626063e37b8783166207b454240db811a2ba41e4834500d22bf45878659139e060406d418b8f8e1bb42da85c1166603dc58f418192ea25fc0c58c2d108a36543f2411d823a06042f1806b04ca023457483c9068a01a457e8b0f0cb2273c37b8b310ea2062c3e381bb0b6a3c7c71393f0831725d46958c2d235a148208ec08d15d20c5c0348afd023a2c3a0c0c08d15d20c5c0348afd161e036c08ec377071e2a84501806b0ea207bc6228d4481b70f243f3898b13221bdc3c186ed117621140c08b3080d301a417d8b3280d301a4a0480a1161d01a658793e516623b3458780010ab6036c59c811d00d22cec40887750f620e6414087b8823b2c3c9f28e4c81431e0c542407b8f062c3a034c08d15d22aec4e7895700d2318c41d88a7154101a6034808d15d20d140008d99163e273c3e38597114e2a8498a883a80d3023457493e516620d144e78ccb132e30b44538aa105ba34fc4144001811a2ba430f8001023a01a458f818b04962cec50680a10c820a941808b33074e2cc40c78f370df22c3c54288a7252a2a84a078051071e524c56989570fb201ec8de418f811a2ba430f800100d2062c1258b3b01420a941808b33074e2cc42ad8a0d163e04744ba8973185a2ffc8f78ccb1b9e260455d83b7161e175412b81ff0a62503c01b83ff06760cd40c780d5065d0ede3208b1f139e0c6c2dd8d7714510e9e3208b1f27ca2c3c6f98cd88603187c0c5808d04962cec03483a70dde0c021d8c1bb0f510e9e5748abb199626643738c6303762cc2180c30115420a940c58a8506a70d4c2494301854a0284320808d15d2092c59d8069163e19644e7883705f72c3c2ea86e70557380459842a595fa1a8c0468ae904962cec050864100d22c7c57e85c10f8e187c4b98bff19962aec00086ff19122a12148c6ff150902860468ae90316047459c829115760a9419e834f06960aac5428aa11666124c8d380a0854b0bec59c808d15d2092c59d861f054a1f1a17dcb39011a2ba41258b3b031601a458f80010c3e16ec2e08b0f15fa1f3c24c8ad30a8601444cf8aa1108a1acc1db429196720234574824b1676062c0348b1f0002187c18b8345052216ec2e08b0f15fa1f3c24c8a011d260eda148c24b167602345748345062e187c3e3897317fe1f3c500424b811a2ba41488abb068a062c408863f00d22c7c08e80010f922ce46df824b03761f1c59885c10dce2bf4599855b1241092e4bf884512e62ec44ba88d10786092a148c18b102218fc0348b1f023a000430f808d15d21f243ea8b3915a619041bf8051154228f45428783161e3ce42dd8f3719b2261c4b984890e36331436c8291091d0afe2ed8e3083172cdc0c58b3b0c7e000421c418b966e062c75b42a38d662a820c5c08d15d20474155818b16720a8c59b42ab868a0d3c1a58abb150a410455042a3811a2ba4034861f05460a964b98bff0a860d22151cb1f1e6e1bcc58789b51661062e59b8069163e19040c58f370df62c3c57e90811da9062e0468ae9166e187c4b98bff0a86346447e8ad280d305f40348b370dfa1bac20d83b080d301a459c86410c762cec0468ae902fa000430f818b1576255c6658997133e30b442282a3071e2a84152827f15f90a9637686ff166610d454242a38fca105438d82b50f6619e43da424b85ca0dfc6db8a3106d607e4976418b82fa047407e906506762a1410f8eb080d305f408e818b102e01a455d8223154228f40434223811a092c5744069811a2ba41118068849701441a44223811a2ba41a2818b102e18ec59d80010c3e332c3e7899915a6231c6db81f90446021c8d38b3083170234574863b167605f408e861f166e062c569854300a2266455088c704962aec1a28db703f20ec2125ca3d0081062e1b38348823b062c59b811d00020bea0c5c807023a0ab404a819500020234574865704462cc40c58ad307fa014455086db16661bbc4558a8484471b9c37b8b3320ea2bf20c5c08d15d22cec30f811d0f9e2ce41f88abb07821fec4cc899f108a22ec0c58afd0dfe1bb40c0c1811509062e1e08b3b011a2ba430f811d032a025432b87cf0ff6265c6168b39054600042ad87b50e362ea413f8aa0823b06541e080010c3e023431f817d1b4e2cec2018531023a2cdc0c581ff96621be43738a85023e2cca0c5c08d15d231440dd411d80021bf43758a8519122cca047c08d15d20cf4320834f06962ce45428aa107520c340f68ed4800314d40478001167618fc3be87871a7501a63e78aa100a22b4a000c00100d22a12043ca85011a1bfc37c8afd1662156c3a08e8f24e24b5a034c08d15d21d5c30f87f713321bf437c86ef18c62cdc5988b33106606ea000c08d15d2))) (q (q (ReplayFast.packedGroup 6 0x4740dd8749166e20641d7800106a2500c54286ff0f061be457e861716621d0495b84690fe100fe0dd8001008600ec58f8b2f167219043e3897317fe063c0028b3b190a0f0401f418f8e92047459b41758e4a0e1c4c3404382ea010c18b811d807a2bf437f86f7023905d63a48b36829b129457e4043957605d40c781c7029a0d4425684ab043a087c81f804323c9071e0ba8abb166e182410b8eb6831f063c0ddcb33029a39820c7c1751576344c10b8749043e2a1459b86ff0df22bf45988a27144634c4612417595760a3c05a9057166e52f40a684ad28a9053659986e70dde04762948b30816b0d44199408f8c821f1a046c29f052d021e3208001165e1f1c2da85c70dce0aac57e407b8c8200045978b1f00763152034c001165e171c01d8d9915f900fe7fa831e800b00143e4803f042e2a140008b2f00d225d4773807a80d32ce401f821f042e1f545698c2d115a2a8418f800116722ba461f8fe128321c6c3e88b351ef61c7c9f28b370eea117c35f86d903de39c495c403f829a328c59b40058c823992000c03f000a000437586fb146e2cca01fc0050f263b540478aa1011a2ba401f834f267a2a1201fc08716721f2459d803f00d22c7c0028f370d0625ca047c08704462ce2043c0870fe601a400289cf0c8202345748b1f0b761f1c0478abb0bf63702047c087029a0012043c005007e19040468ae900d22c7c2dd87c712fe211415d897317fe25d46168b3b1b9e520c1db403f807e00143c9808d010e20843f98b3900d22ba458f808f1e6e25d461687d1166a1c7c6d14087811a00fc4068086811f023400287930c822ce44068b3b011e511201fc08d000a1e4c01f86411672023ca228ff2807f00fc59c87c9011a021e0438b3a807f01a40468ae9000a2c7c79b8975185a0f042b78001139e00fc1c8837f08162b4c05a85e30ada17bc08e87570eb620242cc8b3a823b25ec4b2800500021e7429b86fb0d16176c57e40b580d2001479b8975185a35a447e403f80d22c7c79b8975185a1f9c0028069011a2ba42b7856d0fc90016034856f000202345748b37007e190405a8b31000a2cec40887d50fa22b4c59a837f03fe2c7c0dd85bb12ea25fc4c38c2d108a1c946bb8c3f0e4e22cc08e8d0f082e0f0440487751d61047659b803f011a2ba403480b5166207fc0dd8975185a35dc2b7800516761f545698c3f0fa22cd4320837f163e16ec4c387250e4e220c4b98cc50636196491889fd184e05d44434005831e02d4598803f0c82001455d8069038e2ccc4ef8afd1f2e1bfc4ba8a85185a372c5ca905b0239063e0c78b35016a2cc459b803f011a01a457489cf163e06ec4ba8973185a2ffc6808dcf10060e4449841c7816a2cc459b803f0c8202340028abb00d22ba432c89cf0dda1bbc57e8a85038e07fc58f81bb106e04743b48aa083ff001455d800120d5071e0c78b35011a2cdc0028abb15d2262c4c28c6317fe0ec401983c11fb1063e59b8005157602d4598818f166601a42b781c70dda244457e41c7966e02d4598818f045104764bf884512e62ffc01f808d15d201a46bb86410ade2b4ca22837f0239063e399876f0db6138c15387d9030302a435f40b5966e00fc320808d000a2aec0348ae9139e02d43e3897512e630b45ff8181031e2cec8f78d011b9e200c2228b34831f023401f8641016a1f1c4ba8c2d0d562ba43ea87d115a6062e2078fe08303001455d8b1f0dce2ccc4ef8650816b001455d80690b76171458f8afd13be188201fcb39007e023459b800515762ba419e834f06962a1455091a709261944598403f8f922cec046803f12e62ffc05a80878f9e511201fc00515762cdc40b80690ade000479b8f970f8e2c7c57e85b5010e156c9b18693007e19f41ad804d03521994861415b8066399a06dc1050b6502d659b80051576205c3e48b3b0ff21d5c3e58b350ec62ccc6448086800b2cdc0468ae9062e0d140028aa101b61f1c4b98bff176202d40c08b390f9e1f2c5698a09166a36dc3ab8cef02b506060468ae9166e001455080b507920d1403480db0f8e25fc422897317fe25d4616856f0cb2273c6bb8ccb18b604741c881811ba2521c4fb4181811a2ba4034856f068a2cdc0028aa101b61f1c4ba8c2d12e62ffc4bf8845016a0f246bb811d0722316c66587f30cb2273c58f822d12560b641888933116618bc03e81c6823b105c3f284150fce365439385de816b0234574834500d2036c3e38973176225d44688c2d139e2cec3e48b391aee047457e8181163e479c4958ad306fe0f0c1728d871d120db41e382d9016a2f8a0c0c811011a2ba41a280690f8e25d44688c2d00021bb459987750faa202456983c10fa20dfc7f082e506d62cd43848f8a823b2cec3e48b3910220234574834501b61f1c4bf884512ea30b4000855b1b7e0dfc61f83c3082e178c4ec40db80d2171457e85bb04fe2c7a002c08d15d201445698423011a2ba40288ad3068a01a400089cf000a16ec2e28b1f15fa479c1e4883b1476231c5998a7519e100160468ae9071e0b741a280690ade1f1c670898712ea17c42f78c6d1bd21a042ba8275000a283a034c08d15d22c3c0c780db167601a455080511b7d01a60348afd14162c3c0c780db167601a457e8001011a2ba408e8b3103021f1c0dd85b50dda308c2d5840916650606587818f01b6) (ReplayFast.packedGroup 6 0x2ba40008b2f00a22a8400283c50fe615bc3e3897317fe150c6428de1079a41ec0fd8a84831f178c0038ae900022cbc0288aa1000a0f140c787fb1332318c77387c7161e41f401d418f800e2ba40008b2f023e0dec2f1805115420f143f989cf1bc218a4313865b0cbe1f1c4b9897f17fe21146bd84190526111c2b3907d161d047e1e286671f62150a043c00715d200141e28001165e1904020c37f1f5e1fec3338a5c800b047c0028b310082021c550411f9fe62ce43208001165e001c5748b0f28323b9c4ba8c2d187e3702043cd8b014101962ec8cde800b063c08f8001165e019458785c31676001c57486e71666001455d8345130e021a0c7c065161e2cec000800715d21bdc37386b50d5a2bf45998005110a2aec58f83451f16285417283492831047e020806500be021e7f98b3880ff128401b405f80022cbc58785c3000e2ba44e7864114923b9c1c8839312ea301c61687e30e5a0c54435805f0af6488c2c0405f954219043798001165e001c5748ee712ea30b43f186f9150a0d841c889cf07261cb402f8913062a21ac16c897d127e301c3ef85c308b2118422e8afd060e01340cc807f036e002406689ad0ba607f424e84d480ff30b43f1872d0b4a1ac43ff8ccc80cb0194729406981c24362032c0410dee2a84000851d15f9015e9ac84648083001c57480511b8100fe3ef8001165e001c5748b0f28320192003c03f1542021c59980571672190400380690f8e25d40a58dc100ae2ce401f8aa1000219040438b33000e01a43e3897502962b4c4b98bb117fe1fcc020898103e237844e08aba808300045978057167219040438b33000e01a43e38975185a00fc550811f1c2e273c59a80190046017c48987f300820c440a58ad312fa24fc4b98bff029a01fc3148e11138a2aec337895f0522151a0a6c1890c4e111a08fc03f1542015c59c8641010e2ccc00380690f8e25d40a584968083015c59c80010c82021c599800700d21f1c4ba8c2d165e2f940438b330002047c5978b3b0c52015c59c803f1542190400380690f8e25d4616844f12e62ffc7bc8e1702962b4c4e78311088e3fe40208aba823f015c59c80010c82021c599800700d21f1c5978b3b12fa24fc4b98bff0fee047c4e287970cdd047e0008057167219040438b33000e01a43e3897317fe2cec4c0803f154225d4616844f165e385c4be893f139e047c27883110bd619a208fc0571672000432080871666001c03487c712e62ffc5978b3b1ef21fb2003c007167600fc550805716720004320811f0c9600ec3e389750293052c6e040078292047c0ca861f0002015c59c8087166600fc55087f30c9a0534569814b000e265c6e58dfa829b00043f9864d00ae047c0c9816d0c3e2ce40438b33007e2a8459789cf0fb22cd40c4814d011d06264ba8973185a2ffc14187f682932cc408f8093010e2ccc37c8ed50dee2a140838afc823f000408f8653010e4bec599411f810e2ccc08f83fb0f0e3eec6418424823f0004a0d864f0a62021c36c8b3280af021c5998149031e2c7c3e48b3b023e00fc5508057031206540c9841f037e372c55d8371029b000459785b50b8e05342d741bf8f9200fc00081c68313021c59981490f92000497d865280af05243e480011662015c59b88190312194c72982d51c79062640c8149032a06244b68e52831f052400085910f921932020c95f008105260a4808716661f2401f80010f9e414ca244149810e2ccc3e48b3b00d2047c01f8aa115760d041b8411f8002187c3e48de1023e021c599803f15420d041a68abb150a085c07e9067209616ca08fc0010c3e1f246f0811f064e00fc55080871666187c03487c712e62ec45ff897511a2000459787c91676189c31482dd0f9e2b4c00383d31abe145c7b78227088e110c43d889d1ee2052208fc03f010e2ccc30f80010f9237845978b3b0c4e18a43e58b35023e063c59881bf1576372c0e3c0c7069106fe587803f1542021c599861f00d21f1c4b98bb117fe25d46368c0700022cbc3138629139e0b747b78447088621cc0df87bd0d4e1a942f4853d096e0324a3d8273060506fe483803f15420b74587895500022cbc31386290c46273c49b890b0aca16c40778323108e1fd40df418f810e2ccc37b888515f9047e59a803f1542021c59980690f8e25cc5d88bff12ea234459d800107821fe43ab8767088e110c43d889d031e12b40e38abb07be047ca2441c792e62ec46c89226831f0f04043803f15420004a5e83e11576296456992270642001c0a482271ee104765d58fe71abd01a60008b2f0b8601a45874087810e2ce43e787a9023a021c732411d823a021c59c803f15a61b1c00080c70dda2bf43e586eb166e20643a082d50c2e3f448218c910562303c0388d7d0fe1047651c808716721bac64a8b36810f00fc5508001165e19040438ad305be052c1c28f1b12ea2c3c047818f0b6a171c37385e315fa17cc59840878f521f5408e8b0f010e063c4b98bff0dd62cdc51c8b3b000211f41158dd5166a37846f741bb80022cbc2e3803b1c1a2bf20c7c001165e023c2e3803b0dce2bf47068b30810f047458780870bc604745878975185a1f8c38d86e71662324c51c411d80022cbc01f8aa10c823b9c4ba85e7185a170c36384070fce0e543ea820105ee2aea021c3d91fd100fe3a48b37007e)) (q (ReplayFast.packedGroup 6 0x1345c6855109a611c49424063816e0d2c5c68063016e391c5b9834b067a024c026870d01460cd2031c1591c8e2dcc1098063016e0d2c5c68e4716e602dc1a5833d0dce2bb409780a683370f041f9826682b302dc1a58e4716e651fc1018ae7067a2e349b1815906720f040cd83f9006e456406683f3045a099e20e8aca83370cf45b98e47016e0d2c0ac8339171a013404980a30e1905665c69363009a091407c888d0aa24a1402681e123ae126c26340b79c8e2dcc19e8a99033605641338a9b009a02dc13acc2b05b64b6c8a14273a3220002133ca991c8e2dcc0ac86ed154e1bec555824d974e32220cdce4716e6085c91690ff1c8e2dcc10b80b7816e2e120acc159245a0d2c87f922d069602dc5c1415996e603e4723833d185503367238b73067a0d2c066940115dd033601f8b730696391c19e91590dda2b8c06685d915ca4a1407c859104062bac2b181591332331c2de8ae3025e03320accaeb25023a8a076c47101a237e2066c0cd014e4a12066d363009a250c2ad9295102e03b401b40b796e6391c9b1804d245a0cf40ac80b7019a250c2ad9295102e3c84076c5330a621ec474b93410d161cd45fd40cd96e6391c0ac922d016e1f248ac87cf28fe2a7c5519427139a2a640268a97115e0f144cc899d198e24fc3738aa504962a745f08edf0912039c26b8b9d0a6e37aa05bd4250ba62a7c2ec8a9d0ac62a642ed8aa3013a16d44d98793096a2dcc18b87cb155237bc6748e87199226644ce80b71a9a331c49f86a90dce3e8c24887cf152e0bac25b846710e2219c07680cd250e066c2bf85e511e1056600087d702b108a6835817d042608a20acc001245a2e0c5548a99045a48b47238b73067a1f4c8ac824d04ce43fc02692950ab6176c74084d90c6a14b4299934122161784346815900e211ec9b74267953e27345519281081a266454e8c630dda06fc1258a9a849b26e4a3f90fe8497324c23e85d913c21d42116caad06962bd2114c0fd06b60cda111d35116c108063da87b1059a208a0ffcac723661f8a0add23302b507f64fc824d132d07ee0ec83e711c506fe3e386e706962a920ddc58d243e120a0dbc6f71569068ea3f91a8833b0c9455f418f809a176c740415b81a2030a0a7c37312c105363be803681471bbc53e9363009a0f042ed85d30bb216d4051814d15960fd457b855115d6080c5738ae5029e122436684d30ffa11644cc8d4d0f9e454a0a7cbe115ed05369b18367007e1002097c5d315ce176457285630bb62bac101835b28022bbc99e8a99012604bc1e083f907e62bdc5658be10d9a1b2c742412f86b60cd2053c04d280251fc9b180a7029a083c097870d0252024c0d18e810aae2492097c0f9025d05360268245067241840f0812f8146378c8eb40a7a6c6013492480a30e1a1544053833109ae114412281e123ad019637386ed154a019454d40b995962a5c6708ade8163149421f40a18fae0002047c99909da341a043c6f11505019e301800080a31f34000403f8fa60002008c7db0001001e59f91871629001618889f4800300040088b3480030144550808f167200fc0038ae9071e00140008b2f139e01ec03385e3139206ec55d8b31025e394a033c001165e171c57e803b00a22a840478b39007e001c574800519621e0c542812f110a2aec03380b9166501ee1c7834b19c21f1c4c385ed0bd625cc631872517fe0bfc18880ab07960532034c7f90cce367a033c0511542001c574808f16720e3c002800100ce2cba008c011092d019e55d89571392367a028c01115a61f3c028405f81622512028c00715d2014455d8345000a255c1778001165e273c59c807b00ce2c3ca0c85c3260a3ffc65e892b133625cc695805f0fce2ffc1c88ccb18b6053a033c007000a01444ab8b3900f60044569907d00ce14241d28069014101460288a850f06023c59c835500222b4c04392b309ce1aac0038ae900a22a141a7800500022cbc4e78b0f2832170c2068fff1dce266c58f897512e625f44bf80f3185a2ffc49f8845078235dc22d82b90ff6053e40186612906213a047c0110691021e0288e4c80bf2ce4000805e80a301440f6815a80a30004003812f06aa004456980511316318c0478b390752455a028cd7f00a20c3202fd41900be1f9a028c01115a600041bb83a9114900460038ae900a22a840438b39029e0cf41a2834f15762a140c78011134a4cf45988ed50dce1bdc4c98b3309922bf2008c00715d20144550801100da07b459886e70dee3b545998afd18d213220c7c00715d2014455093ad02b72cc4373940316650046008941f0e61053e0438b39000e2ba40008b2f00a22a840a785c30b8e2c3c57e851d243e2a141da8e4a829f063c0038ae900022cbc0288aa1010e2ce400283c5139e06dc58787c712ea25cc4be897f1336301c4688bff176224fc4228d7b0a8632140a7800915760d540ad819d037e139c0e3841506f60b643128e66838f0f142ef841310f60c44133836e837f0d54008941f282d056e20b84190ce20ddc1bd837d106a0c3c16c80c509de16020a7cb31000a1fcc000800715d22cbc3e3897317fe150c6f0861f078a32146bd8bb1031e266c4ba80511542021c59c8009157603f4801814f06aa056c599821d132a30cc069414f81fa3204310400998b60b940a78009099906de0438b39000e) (ReplayFast.packedGroup 6 0x4452123c23d271a08f49d98b8916e639140c191d3047a4ecc03b8abd007e4384026833d110a287c9da809909960dec0738422847b01dc722804d152a2dcc19e82d5117a09240e4824704fa1d4435d81ad047a259c4d092630f563cf4083423d80ee3914123824b152a0cf45b9827d0e821c6c0ff898b198e1d440d68ac723a622f402682d50492072411e8165074238a46fc8ab10ba6039c86093b524f6168213ec24b2532093c45e804d05aa09240e4823d157a3f443da88190a6e15442ab8ac721a2041c0389263035a10dc0b283a11c522ac42e9927b1049091e5b98e45049e0cf402682d5222a091c2ce424f917a0b5415791710eee041a123c04d268215440838324847b2af402685b50076170c55b852f024d089616a80950aa2093c8b84167834e2e9a08bd41d047901de0b3854f1c8a01345b985db022e0cf4112807701f61a2401b4077844a10b47228b73067a176c02681b30256045c03b86df24b6013c12281e1017901de722804d0bb60cf45b981b31fba10b49d98245271a1bac0f08ac1093e01da112ce4516e60cf421681670a9e01342ed81170366091c01b80fb087209f42598224887339140268b730bb6045c0b3854f067a06cc2168247006e10e410884d500ee11c49c64439885a0afe5c493b2848f013415f4167885a39140268b730bb6045c0d9833d048e059c15fc091042a08347ee8ac1246644bc24e804e82cf01342ed81170366059c0c9817d1fb9059e2ed804d036604ac15f888902ce09f4112925b17f23c3213ec5db036601344428211093e01dc7ee42478bb601340d98117048e2b04442827d1fba0fd450b42478bb601340d9812b048e0b3c89785b709ae091426c807103c21144068442d9c8a2dcc11a91ed252a237c45e442b90320b547da874718d2303c4d04099a7660264212c6fb23a902668e993b30dd61bcc88a809926b62a9a04cd3b30cb214dc722804d00c60cf450f8425083a0262212c5bf0b2219640738425068249ec76f8cc7127a19a4213c05121a11096073803f155e108e950841f8142216a20ec04d08e20dec0444099809a507432c86bd01324a6a20dc04d283a1164354848909a6106c04cc0930a56026220dc659255d0d36177834d2865106637580f4882716d4013839288172e5486f86bc802b407400a44038b6a2882200c31b014604cca11800087ff2e9c6448ecb006e154ca1087b485db329417643fb8266065a1fcc2d307eb0c1c184807087e3135c2998e80802b005401b43ef83562e9a1f6c31b062600da1f3c31b109508e640e823887cb154c1898690879b0f641d543b7878252921dad0210ab246ba1d8c13301450ebe22a84e8875304dc06143a7861a16b21d2c18d01450e6695b8fcb210d0e4e6a384b11d650e461aa927702810df67ab86bc841f0c7c00080a2820b3d1c97b8105041d0dee0d6885286e7085c763437186c63972165c779042a0b2c37087b5025e1af21b7cba7040240fa19fd3a10d0d095e5958cd9163503c60789364847b0eec01b423b954627342e19479153908d6a528e44845b500453b41a5830e0644a0481a526ba08b411e41a5a8124cf40d28187031a06540c88093046a08ec1b19249024a0cfc3a8825702ce39e4051433f8d7e1af411b932484af0b543a8879f06c611040b28124846b0694048809304ae08d436f86db21be201435e87171d8d095e02986d90986201497e423b8322061c11d818d032a024c12b833f046b08d411b9248867f1b0465f8bd31a36059c0514257994608f600883fc84770494091823b047a38ba121c08516ed077694a84a3009a156c12b82d104860a140ee87b501aa23bc5d342ada0060ab407940b780c62dcc05b8ae7019b0c3483540b780c6391c05b8aef019a0cf42c8833f15c6013494a85db0ab63a04299849b14224d042ed804d09b20da4038847b25090da60d783090d190d262ed82a30606492a19fc0b71e690cee0be906a80070b8400143398c46144a19bc06b1c9d0cb619689468667229c28e433186aa2eba09ec6392921000609e8000826f04dc000432f8bfe0002193c607000104ce0998000827304e4000413f827e0002191c4df00010c7e3238000863718dc00043138c6a0002186c63300010c262fe8000860f17e400043038bee0002180c4dd00010bee270800085ef14144df41df879221420a9c36103bd000e001815283e30d040f842db8bb2246a039c42b00e50aee04a8db885572dac97c42a78fbe4b42152d2050d41022e1ae808a80df01bc75242a38bb21522096c81d02590a7e2e680f6852f2da48a9429196d227920d1c1a316d10a3e27788f084ff00a41844275869618520a0c3550281099e40d8cfc805b00b4231400f805a003a116cd3506d1076ea5e81da830717640c14213867e37a20dec02b0379083e1a891e481e31764078419b8baa37c20acc35d20f104be2289094809f11c402740cd95e602dc375922c816f018c7238b73067a029c05b8ae2814f01342ed8943014d02de19e8b731c8e02dc07c8c2a816f2dcc723824d2795029e10b804d04e9018e7238b73067a02dc1a5806315de029c5798f052791029e5b98e47016e0d2c0318aef042e32241048775174e2b9c101915920c203340cd822c80c702dc1a58063279d028e2f0800080c7391c5b980b706960564109820f00c603e444691d70936))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5c09283d3237a027420492cc8227069412140ed867a2dcc722804501120d0401f80bb1e2a2abc6b58741155a040c8e98751035a050c083874310b61d9c3b28407022600dc0b684ff029a47548e985c51c8a01141a08b7305aa0cf421b823506ee2a8c2ee85e711fe03b20a6c10720fe1d0c3a8874105aa1d5c1f0819114b22a5c0a6943f0bba1b6478486db00a608dc1bd414d87822ab43ab803f0e360ddc21087e504ea262c4c285d1119e2a7c1b58563057d044e7228045068200fc05d8aaf1ad61d5c7dd41038ea206b43a08aad020e1d0c16a803f155e1c6c0bc80df1546044c2e68a9f029a265c61687e500ce0ddc2c689671146437c099810282271d4406f81ad024a4ef44f089670d7606440428e5c8177065c8e980bb27ca475205dc19723a601141a08e4516e60cf4165875101be0b5405d80670b1a162435d84771cba092410881130751065e0508045068226cc722803f155e1c6c5b9833d10b60abc0cb81c527661efc3e0831905ce0ba47cd870f1332331c37586fb154e47542248885153e16ec2d143258ea206b41d0896685971bec9d942af808a0d0401f8aaf07a608f60088a96838b39140228341007e216c557808916e60cf40cb93b31f3626646a688c7198e1bec8ea804d038a1ef434f8aa7110a507450f8a9f006e1e342dd81a7047a039c6188329093e19d211ec885153e31ac6fc8aa3013a031420d857e838b4ecc02283410df647544868563276a22145c2412d8ba601340968139025600dc00f81652825065e01f8aaf0e360b543a08aad0ff2335c4cb85e7185a2a8c3f28377287d04e607d812d8ba64d72076c1a71b1a03ec143924f032d022601f812d276610940448143025a4ecc022834102724384288871b16e6101c722818323a6170c076873b155a179c6bc8985131e2ffc49f8ff91c222e1427f8885284e19aa076c13916e60224722818323a601340d6812d276601141a090e1067a216c3758aa70946221450f8a9f2542026407380ed09a5022609693b3008a0d047228b730dd62a9c37d91d5009a4a6404483bb00e104e619e8b731c8a01141a08aa3036604b49d9813910b61cfc212817b809a153c2ed8e29146a382a09cc04506820cf45b98e45154604e409693b30e024ad4189817b00e24b7c2a58889084905ee7228b732532109209cc74b012a024c7c481c4825b1c6c3a087510e8600fc09c8e4516e60b54022833d068204b455141399c8a2dcc16a8095008a0d045568139180a45c40aec0bb23a904e65b981ad21c202540498045067a2a7c0a68997185a1f8c3f28d790bc60ddc8e988a3086e04e4202414d990a20c41e08a97202e10da05dc6ed154d0116022922080ef204c16a8fd11c760532022ce45047a0abc5628b7305aa011403b8659017605743ab87b505962b040bd8df4859705743b1841e82f702ec72282af158a2dcc16a815d0eae0b120aec0bb008a475403b8051158e391411e82af158a2dcc16a8a95067a05ec0ae83c10ff2265c0a586ed15622b041f083e3174e0b1642e87b482f72dcc0d38199017601148ea80770cb201443f982af158a08f4722817b229607fe01b8ba70596080422f855c82f702ec02291d500ee171c32c8e45055e2b145b982d502f62b043bb8c050f6a4ed493d853718f905ee02286ed23a9057632c8ac705aa2a5421b817b24f60574602914a82f70ddc32c87f71a72265c8d9814b1562117c80b415d8cb2187c93d914b027f10d401b80fb032e16b42d9813f026617342558d0d00e2120496440bb80ee0144722823d055e2b1402291d516e61d440d6817b130a2ffc3768ac103fe4ed46028435006e03ec05d87f9078209cc1fd40bb855e2b1411e8051158e01148ea8b730dda2b0472281ff276a3014399885b0ea206b40a1871b05aa0cf40ae843707820f8405d41ff96e608f41578ac500a201dc0bd898517fe1d440d68e4505aa0cf46838c8502ba35c20bdc71b0cb22b1c4f781fe81771d9c3b28a9514b22ac49f9838511aa41b44c291bd0e1605ec4768447017620b20aec33d16e6391402282af158a08f43f9805100ee19643a887430eae09d4399885b0ec62b043b38765035a050c38d8ac7080e0ddc210816502ba0e843f28ab1131626144c78cc717fe24fc7c384ff088621cc1628c050db23eec2048037024a169c0cb42c5808a475403b85c70cb24ed493d866f09763baa13ac2d502c2268494f83a121f101de0288ac71c8a08f41578ac516e60b5454a833d157a09d40d9881d287e08e41e0901700ee2964558814b132e1fec3fc861f0eae1a3c7aa8fd10ba21c6c399921b27e6235442d898b057f1c2c48642af808a109206cd03901be0362133c377085e347c3f3423d808a4cbc8ea4117903a303c1d983a318d2512c2ac90f920a24f0c162407786ee178c1338013158e4bc43d94045855e01dc72281171582221493d93b5007601141bb823d27662af401f90e1096a2a545b984070d564a649f291d3048e2b1c8688c291a72354c2a0928b0ec21d7c4e284fe848f0ecc2364117847a1bac9d9404596e601140d681a71c8a013419e82af253202240388117048d011611e93b3008a2e2200fcf0d003d091e11e82be808b091c11e803f00ee2af4722804d16e60cf444293b5055e4a640448a1f27ca01c41dd846d0132207c022843a855f08f413ed3b30de6) (q (ReplayFast.packedGroup 6 0xbec28742cba7ba35ea162cc8915890afe1a28db6857b196441c42af8c5a03ac68242859456384c0a7c14f0ed909f66448dcb05620dca0dccad115720de467583c31b9a0af40dc4275a1fe2a9a12ecb430df62bfa12cc6e715b1094e7b08aa6849f2cf437b8afe84931bdc54d4245848a2baa123c35b1e0902de1a580b6848b2d1c1e28ad484832d8c1e28adc846f150c77087f6846b4dd4455833e844b2bb43738aee83ff2bdc1a78a9283af075c0e241e184060d1493d41d7868a06dc55f41c595da1bdc57141a58366175c5b8419f860e0fd481082d30e72075c220419ba44a1d420cbcec509fa39c450d417d895a1b620aec195074904e60a58c9c8263069c09c40738bb2060c442804d036601cc635412d8ba202ea081c5d70b12385443b409983c20844120409783c2084412c40899ff2384448287f680cb3fe470887f70ebe13fa022c12d23aa0b2c081812d008a0d0404c8a9700a2057403283771c8a00fc0448b73067a0b5409883e11b1a2e9c01b81ff042a3ddc04b8e5c826302247228b7305aa065c0ae4103867a2dcc722806506ee1314081812d808a0d0404c8a971c8a0574032837716e60cf40268885283a04b455181b318d6013c0d2909124860dd404b824504220972096cb731c8a02240ae8165008a0d04096817d23a504b602283411c8a05744428a9f0b7e509c5b9808902ca4ecc01f8aaf00a22ab44d98407067a158c2f386f3104e134488a8d1d198e106a04cce45008a0d0401f8aaf00a22ab40ae8b73080e0f4c09891d30336067c8ea804d110a2a7c2b185bb025a2a8c2f3809917c2209c5da8dc6825b066c09641a5809a22142ed92491fb9013e0d985db009d067e165819b9c8a05740448b7302ca4754997815d16e6101c02283411c8a00fc5578051155a04c48e9806506ee0cf416a943f011205948ea819b032e07fc6c68bcd031a1af42298d3109562fd4051419b9546179c2e183d3153e43045f088270972371a0cbc777058905960838093044904c6722803f06ce01440ae806506ee02245b9833d032e04c488a819f02c904c616a943f08be4f946b386bd124a36d40d680df086e43e40ff81910262160c0924197a76601141a086fb23aa05f69f2909682bb01141a08b85008a0d04553806506ee02247228b73067a0b5437686e723aa4454026824f253245c4a0987b5035a155c038411789fe3552039cfdd032606440cd807105b601cc92140bb82fa4762032c1170eae02ec7228045068202245b9815d1ace36d406a8065154e4f9470a91d520621af437d847f15560b543da8e710db105760228341011239145b99115212e1bdc37382d50f6a47545538551020d045e05d8045068202247228b73067a065c08b9115212e1bdc21691d4822f175c0d98d671b6a045c06a8aad02ba16220cfc04d0bb216120cbc045068200fc5578197132e2eac11e4197808a0d045518051155a02ec4d98e45007e2abc1138c2d11a21f943f385ed0022028452c8a9710b6103c9a983d31756376c39b885504960dac4cc889d10f247541288253118e2fcc376820718f5057601f8aaf1e320b3c2f18f19193e367c54b83c1073e10da0a2d23301aa3e7a08bc60b0bae161c23f88ea817701141a080bb2766045c55686fb23aa39140268045068202245b9833d170a425c0a288852532287c12381ad0d7a11c420e80d121220c9c0b54145a76601141a08e4516e61bec84b91d5253211b208bc0450682045c55180bb025904fe5ff8d011ba2111a096cb7303663914022834127660cf437d91d50bb62e140279096803f176c7148c6b003e05ec09641179c8a01141a080bb2766474c5b9833d0cb2170c2f386f30fce44544c58d4d198e1bec8ea8b85110a2a7c04e841b1a9502ee8e98e45008a0d0401f8aaf01122dcc203833d05aa02eca1f8aa30b86014455685e70fce26144c78bff127e116c08b8a97027e10dc6c681990ce214dc3da824f174e057209fce45008a0d0401f8aaf16e60b5404483c107c20f8c6cf82250eae47543da86ed0a4e1b6455341178fce26145ff8e11131e24fc46783d305ca327c6ed836b0eae0a643da83ab0a6e22043388145033d02ee022834116e602ec5568c0f16e6206472282d5011210ac648850323aa1bdc35e91148177474c0228341022e2a8c2e18e45007e2abc5b982d501120cf42f387e7130a263c5ff893f02da027405d91d52092093c8b88fd1012a10c409640bb9c8a01141a0803f155e1f7c0448b73096a1bdc3769115154e02ec2188421180a04fa0b6c7f7268e19a209fc61f027d02ee16a80bb1fa20f0491a8ba6822f01141a08e45007e2abc0448b73046a20740d983c1022e2ab405d87e70bc60f941f08d0d008a0d045b9842d23aa20740448e450dda1bdc7e88aa7222a2e9c35e892502660c6c22980a2817726145ff92bd0ff102267228b73067a022488a80bb05aa03b40b2c6f723a905361ec83db09f5044e21a827301ed03b6026859d050a092205dc27d011339140228341007e2abc05d80ed0e663c5c9d98b730e7e022419e8113084a01342ed941d143e4a6c01b84cb18620dea089ce4516e606b419e8103009f0134714935d143e02f424f804e820710949d940ed817639140228341007e2abc044871b16e60cf478a8d6b05aa1d043a88aad035a040c0768113086e08d4192837702ca) (ReplayFast.packedGroup 6 0x279c00540058062094c25a801d000a170c0b140058f2600fc02884070f8e25d44b9897d185a31b45ff893f069628b44f6802d17da1b9c59f914116b248144cd845b000a210c338402d80a21f1c4ba8c2d13da28b460387c105c20b8c01686e7228215ea00ec031003a22145b4401d807e0144203803104a61f1c4ba8c07185a31b41d98bed04fe00740658a2d0092242c19d8f61172e0d948d992390aea00ba024c7bd0d3a012219dc051185a3e2c8c1830581420d9200ec3b300621f1c4ba8c6d17da1b1c25a800b910a01445a28b650f8e25cc6628bff216644245958981003a34044d8800a84ff00c419d40498d36012413f86af06090ece01887c712ea30b420382530f7e1f0416f82dd05c20b8c19d83b3145a27b401683db07e3028420743b380a22b7c4af8ac68677014419d8f611f821be42078fff150d0cee02887c71f821be450c8a8706722a0a129c051007e2ab45518aa5155e3ffc773840f067610343738253153d0cee0288aad007e2abc2078339153e3d841ba42f9903a06cc846833a849b15dc2b98f411961041e1dc80ed85aa0d8c07640cb872e17c4065892c806300c40839386806300fc083934300a20be45a78b51020e2d244eb824d0ab6403c1f885cf0932013494a84d9093a2e7c03c8aed090a23141d98abf006215cc3e1448580a212145a7449980a2093417c8b4f09920f0e3e383c312e90fc60288107049a0be4807855b169e2c8c2dd85db099201343e383f112ea3064242cc2d0296130c24943c38296120217cc10726860934083855b0bb6132424285910696403c37386f9009a4a541e18b5913b6126426c849d158222ec6318459173e1f1c03c8aef123e084c35b86af0ae60be224cc5910bb6156c545804d252a0f0c26c849d15822e7c41d807915dd121612684c90bb6156c0838499201e1b9c026929526c22c9426c83f1146a126c2dd848518322e7c3e3850b15de1a344bf87b5071e06644229372899302dc1a691ed252a22f446f94a489330144083913286e7052c0088ad886970144899424d86ea041e01f824d1626041c8248e38820f01441a5824d153a2c6c58e8b13138e027c083876f26fe306c60c8ab727be339c4ac410780a22c3404f85b516362c4c4e38373081e1be454080a7009a2adc4b1810727be0e3c1e486d30b2646f21a5c051049a2c6c54e834b0931131e3e38973198a2ffc4d88a28896312c4573883b157112c66628bb117fe158ca438d0113620c4433f844703e22aca126c0a1096209342da83eb00a216ec2da8659013e4f1491d8b23165a1c8437c8a83009a258c08393df1752262c4c288c717fe029c11894ab03e20f2441c424d89620d2c12683f38ba20fae9668409074d0d2e26480b6849b131c20784b1049a275c5a58b511646158ca4387c7130e25d44b98395072e30b44aa8bff198a340418882d907d60d92126c4c7081e12c426581e3049a103c4c38377071e0d2c1b184c4849b085c234824d130e41841f9914c8997103c26592950946041c4c3838f014e0d2a265c40f0f8e261c4ba838f185a0d942f180792655131e02884b116564d5c26344c9808a11a41a644c780a22d3c25b810b00a24ea456380a786b6029a25bc0511f8112c655784b10b76171454f9049153512c626384b7153e10bc25844c7954a1f1c37c86f7067a29dc54d8045014f414c05344b180a22ab45548aa5136625d44b98c2d17fe331468084b106ca26c454d85e300f22a648f78802805f0b746168c6d126e242c00d802f0aca1ba2250c0510941130e3ec8ad6896f12c4a3b8a9a8967014408544b18dee2a9224cc7c712ea052c24c44a196262c5c58d87211eea12666f38ace892f1f74565449380a22bb45a7840f1751123e680880288d3207416a835708d20932241cf750903004456b437d86fa2fd435e420b8b6a3cfc5cc80fd06b2163c105446d8c46336479b848912e6345c36c444988922afa234c1ab07d210fa233c35f035a0374095405b88b619a4335861900b613fa222c5cd088905460a884fe802b52f400a43af875e33ca232d3e5067d118e06090aa88c352f4621445d92be42aa03fc0fd177604c40ec807e88ab29ec37f8acc889300ec854892e888b0094594401d8ac62ffc708801c801316444b98bff17560f4c004443d963217145834439910a2c0221bc277163217144428b06809f0d8c02741c38bea070c6af442f953a158c54f40ef90e2111c07789a2885b2adc2e18abc88572ffc5d8839e884b179448b43a995ca2c541d486ef267a2a02211ca991546509c522441fa3564f6c55f400992ea25cc5ff8bb1001110764db89b2883731744e543fb91562a3a1f1cae50b862baa1f0c94d23b90f6e4a58c071216482435c43d9852648521e1cb2507674d8c19d43a9959e2a745dc83c5051a47721d2caa507471be453b43a1867a391c61580f904990e7e7b78648871b2ffc5d88ba114110dee34c86af24a62b6a1bacd9315490dce58b869916250d2e5728af115da2b9c55993b115310d061a28ac8821304245474329816e2e12193c28d12ea1fec6bd8c6d11a21582167c55508f60b3a0dcc6ab1332265c4cf88bb118e318c468884507a23cdc2ca81b9267a2a7a18ccb2523264f743fc42fb8452391a174c30d0b550b9e2e78b6d094a4c3a103cc892155070e0e1820685b70e346048f80859f))) (q (q (ReplayFast.packedGroup 6 0x165c2664197a34a2b8a0c5c659000a00c48a6816d0142058e20787e5130a26445ff88450dee2b345719177160a41b46bd905d18b61d9c3d3414d8062042c02b8113844e0176008805980a22bd44f38adf223a0b7c1bc828d1af6150c62d8147242a0cac20b8293106a22c4160805900ba0e2c46981c680af0144085803100ae2d3c5448aed02262ea44c5899111762114008814c815f0f24057414d95da2b5c88f9215045e33aa089c05107e22d3a02bd0ab0216001401886c70ade044c25b83f104a6015a089c11328ee078a089c031096e0fc405080111c3245343f2898b130a22ec5ff86f91cde0dec53e8a7b243a164c2a1410b80a200c400281d502162d3c5a682d502262cf40a681711602065c2e38482829b01445a68113167a414c55f8b4f13ae101c59190a900761f1c1f8897512e625f46318987185a2ffc49f8dd3072a1f8c64285eb0299044e00282a300a20014181816316022d3c0c58b230b82120a085c1d500620774085811303ea2d0c4f1840701ea00ec3e3897512e625f46318c2d02962ffc49f8dd3145a481456e87fb12be0534562411383ba001416a81b702e2065c12a87c70b6a044a12ac00502e225d461686f704fd06de82981dd080e00ec3e3841d12ea25cc4be8c2d17fe2ec449f8a2d07e21f941cb8255240a002c0db8e1103e213ea12ac1dd0016093a085c05103aa2d84028800b021507760ee807380e64dd20eec255000a062c0ee42a3861a172407b41dd860620740ee94a51eaa26141e08c4a84ff0044450425580a200141818b6102c6042a124c051158e0edc19041d580a20014018856f03aa2d3c5a68a8904920fc40f1817100a22cf45a789d7164642a401d87c7130e25d44b98395072e30b46368bff0fc626042f5825505b20c74371856b10da0e0212accc517fe26c462792e083ab42ac0ea800504a705c40f141d584a600c436380050ade12dc1f880578dee00ec3e38975185a1f943f18157145a25f449f8973198a2ffc4a586f9135e2a0c5438057240a0b6447b81d50d721ef434d851e83ab075435782f50dc6242a02bc15709ea217c18a862311e6225402b4253a1560014124c30300f2078a11ec97512e630b45ff8493183646aa0fac88526e901ce0028363030631ac0268073283a03e4151803683bb20743f2837712dd065e38d8197081d062e38d840f0ede34a20b2c81d00f2156c29d8f1880632a9437983a500622abc55280051556059437b8a9b02da062c4cc8c630f8e22144e6418b95322a5466594a3084505b62ea855b009a077426c847922bd05965558aa50dee002c54d416384aa0fbc60c40a787a63e341cf4031954a1bcc0288aa5155a2aac0188a990df21bdc53b8a9b1836029c0b18975185a062c11e41638f8e3bdc4e6409d8ab6184a018caa520a60e8a00ec2cd006d00160028b6d000a38d40288005003a00c45a790a7167a2a942e18ce115da01dc0288b4f167a3c6c00890da8063001400e8031013a01dc031409d80a20274002801d01da1f1c3798975230230b4008913481db2da444291a880631bcc555401d803a001471a401d800a00c400e8aa5016e2db4a148b4d0df6058c028937515da2d345a789d712ea25cc6318c2d17fe0bfc22789490b320b9c6268b22803b00145b6803f000a00c400e809d21564dd43798af313c62d8c1238885158a09dc1df883a813b0144002909a806300fc0028b6d000a4dd4028801d000a12d403b8031169e2d345a880ed157e4bfc065809d02c73cdc21c8b22813b01445a789d712ea25cc6168bff089e25247fc8311027e0272076c0ed0b763bdc59140ed80a22d3c3e389750296117456b409da8ee2c8a03bc0450093414c1a64031a8ee00c400286f304ed00c600e9477000a1f1c4ba8c6d185a301c0188077145a4e34379804927522ca203bc051218900c600287c712ea00c40a590ab0de6257c56e403180a20014862401d800a425a005d05301da0592002c00b1626001471c400b806200140058063008a00745528b01069a23243768b48803b00c40058063008a0014124834d11924d0a005c051006200148d4801d169e429c59e8aa50f8e3c6c005401d806200148d487c712ea30b400e824f0bce0c12024c7bf00910076028810b000b00c40028063008a007454e8b13069a414c719401d80a20014022803100c600745a790a7167a2a94016834d05aa414c5a4846b01da02745a8881303ea01da04ecb23167a170c4eb90a9005f0b1c3fb86cd0d9240a200ec031000a018c022801d069a00d401f802e806b11ac5b4402f806200140318045003a0d34829834b27b200140188063008a00741a6807f000a00c400e8063008a0d348298163005a1b9c2f382d5164a42c407685630d6224ec4cb816c805b179c17982f118ea0e6a00ec375007e2abc00e8ef7008900760288aa30b862ab42f389b300c6101c022809d153e134466386f91a4e29dc0739054800b00c40028b13003a38cc8248b68803b001454e80a109410016028803104a600145a790a7167a3c6c773800b95ae25d461687d906c900160188253000a002c2e1908900a2170c4e98b4507c62da437c8a87110a068c59f842d0d2e0b7412687c2801700fc01880050f8e25d4616825300160d2c3738b3f006a2bba005c031000a1f1c4ba8c2d04a6002c1f8909e801701443638031096a) (ReplayFast.packedGroup 6 0xe4c0b181450502287436886a885372b3ca50833915a100d659f8aa3029e2b540a589750f8e4e14190803515790626203808f014206244d98a9d02ca2a9c54b8aa91dce179c2e18fff12ea25cc63184d102ea1c8c6168bff0c4e2f7429c8032831306241c98163031628742e187c712e62ffc019823f0dda11ac0a64189959e45aca50939d13762b6456d8ee713361a7c4ba897b12e606246038c2d12a62ffc313836f0fce00cc47b83ab18ae1bb414d92bf12150e4e78d814b162a25d43e38321235200d455b436f9c2e00641b7428392ea25cc6168bff1c2e0a0a047c08f0717031c0088ec88507008c00c828305b10e060a584e486f7058c1408def03150d2e54c8aa302ca2a5c8a6811f22f90c96192816280f72b2c4dd8ad5224601eca4e408f811e2abc551834b153e046c0508d6a8697023c55390ff0696000a047c003011e501c0b1837b050200ec3e3897317fe37bc0c5873319260c921bdc08f02c6000c1a583258dda0532047c003064a0044047924d06e7052c4ba87c7270a171c5858b0306422ad21b7c02305b1023e23e822b069600ec4db87c712ea318c0a58ad515c22ac456d808f15a10d2e70686c50ea2148c1978070864b000c008834a826b0f7c1ab83251b6a359c8eb80d501861af409a847f12490d2e1a582df070a052c4ba87c70b6a00ec1b7841301fa0e4c2f18dbb018a24b21b7ccdf112203142f1892c86972b6456a8ae10dda2b3423e822b23be046ca3c8ad086931c6c8de40898606022219dc6251c560eaa141ce1105061fdc3fc862707990c860a588c502721b3c6af405180a20dba12bc05104ad088e02882228403014410040b980a202e218ac05107ed0c16028875285eb014469b42f180a24132173c0511f4d0b1602891088583014497a42a380a243da0b0c05102c10a5e02893328527014498c429180a243aa143c05124750a0602890b284ff014486e425580a20a5a129c05116cd09060289164847f0144890423d80a24502117c05105210836028911c840f01441de41dd80a234320dfc0511da1062e0288b5c8307014440f416d80a2208a0b2c0511559058e0288b56829f01445a2414d80a22c220a2c0511655049e028861c821701443aa410780a22d3a059c0510e9d01ce39788748007000c0058b4916de00fc028800b00062d3c5a8807315da028492e840f14e21202039c0b300e50236181881d01130c347aa407380a2000c5a78073219a2bb459e8b5100162d24552808d007606fc6708089023e130a046cb511692403c9a2848500a22bb459e8b4f132e51fc55f9161235501ce0288003167a2d3c5a8800b154a01cc01d8b230f8e046c4ba90b50296130a039c00300162d24002900f00e64d12044c05116a22d3c5a4897317fe363c4ba8c2d1c2e25544eb925d16960d9420787f70ff200640118629011a4b82039c5cb05aa041a001c03f00162db40288073001600142b780890dce2d5c59f8aa716b22bbc001838f201e4d0c085899728fe2b048c98faf1995042e028837316ad0226373808900e6002c002856f154e2d64001900f06c64d0c16a88dd0a5e04c40c1892903920512083c07f06c622f4297804d22e20834093400393b62cfc858803b164a1f1c4ba897318c630b46368bff1ba64814516898105b2041c00186e2820f33145ff89b1238501ce01f800b16da1b9c059808900e6002c0028aa716b22bbc08388e712ea1f1c9a185b50ab60c0c085830d0d1a066482e801122d1042e181855b0b6a2bbc9b0831306921a348c9819920b9041e0058aa715de0e3c616814b19f22b643ec8b52816701cc005810726850226028800b2265007640e87710f621ecc2a9801c80e7002c807406f8baa156c03c81651e320a1c14087b9174e06ac059400b807e002c9f7800b0f2600c4002810b00e6053c4eb8b3d266201bc0a6803b16461f1c08d897512e6318c3ab8795185a2ffc6e982070fc6113c9c685eb06220222039c0a100e5053e379800a80e7053c005879300621bcc0b18997185a01cc24941638016053c379879316963e6c008911f20a608fa0a7cf490015053630f8d992151042e02890990015015e568895f1571002e02b8b511bb2014402b814d16c62d94018800502164c9c0b8840f109a261c1c7800b15ed053602b8b511bb2001402b8b6302da042e50c805780a200c4002810b00ae05345a78b4d15da43340a78b3d02c605c458085c719c2047c2404163967a2bb459190a9047a2f3a0a7c051169e00c40a78b01078616d42e083eb1645053e0b68004829b015c0858005006205340a7937500a22d0c5b08af3071e01bc594803b023633843ab89c90589053e9ba810b15e600c436394771652058c380801100a22d8456e824102960a346bd8c5b11ce373c1ec814e82c701445948b610062042c579838f00ae1c748698987131626144638bff048e468c2cb8976829b015c085814d00220014018818b03ba45340b18c1b1dfe07d42da803b01ee4c7c13941f58f8e10744ba8c630296125a0b1c40f02c6261c3f285b50076171c8918c2d041245dc16f8849156907760b8803b0f8e25d44b98c6d02962ffc008819683ab2bac55e83c905fd065e01d8ad517de2b2c8ad807b1402306c892418b8022062a056cb7505ba065c1c78ba90c8a3e444c58985015a231c0dbcbff0792332c3fc8c5b02fe)) (q (ReplayFast.packedGroup 6 0xd60a58997118a0b7c1e981391f1a384c41c400d803a003401a832504ea027c02e4035801a007400487930ab600d402c81651fde28740a294a1041a3cdc1bc832680b3453402c89b3153a2a9c54c8a97153e10bc1e285bb1e6e34ac4c3897312fe2ffc42292371b2a131a02cd14d0cb2000c02c814b11ce25d44cb87c70b6a4f7c1e285431af6105430f8757056a0da48224059a29a2b2c85d8ad913762b4456794870b763cdc05c8cc9130e25cc4bf8c630be219fc1388bff108a24540b98feb0c0100d6001805902c61bbc38383b90ea20c2403c4019903a156c3998019021a06ac18d82d30069016640e80030ab602346038c2d00b226cc54e8aa7152e2a7c2178f370b7612544b98bff198a26c491b8a2904ca05d41fa8aa9003206ac18d869080b3052c02c408d903a156c4cb91ed00f2187c18483f50fee1d443ab8ea880b3207485d8ad913762b445678f370b7606244b98ab117fe01648ef808d0ff208e416a83b906ae0f040b04059903a156c39980190d7e06ac18d83e924b200d61fa8690801b1e4c0068059006a09d43c98009001a016401a914d061a164432c80a1249a052c4cb916320d6036202cc16500b2089c12940358012173c2ad800d061a453401a8aa715322a5c1e280a11ad62aa48bf8d0b01e3178c9d140bd878a25cc1e38bff246e20e201ac00d229a002418685910cb2028401a8ec9029603c4473899716a62a2c5779169056e02f201ac009006a000a06cc14b132e231416f8eff01b22b0462d8f6f295619b201ac5cf061a00d2078c3210dde41ac53c40d98296265c4738321246e2acc05ec32b107100d62ad92b706d22492006c009000601ec13a8003001201ec1928003001201ec050881d061a007401a89f3011a1f1c2da91e11ab206cc16f814b070a1a3c46289970bc60c241fa892d05a6031409180e724d200343a88d830f6502364ba814b1d9100d6004881d00060b54046871b0ea20c240d88da10b6a00d43e3408d85aa002440e8fd120860ac4a52407b903a0c348f4807b06121d42043c14b182101ee40e830d23d20fe4086401d8012000c07890f100220072013c6ef0dda29fa00ec01d0012000c0788027011a021c4ba897312fe30b44688bff108a01ec4d9816515322a5c54f8a9b229a45f43f28dcf078a170462f84f91a56023e0e3841480f701ec192408d8606000c0bc8102804f002418180030b923c7c1868027011a172471380d8811b1d440af8da0804f0c0c2e48027061a3c7c05e85ac803b000c00480f1064a0024046800301e20074008827501e201ec043c7c7010e46242e088ca80bb01ec3e3401d80120c0c00180f1003a028402e87c712ea00440478ae102962aba047c97317fe01ec8828a9680bb16d402e8027207205e4713840280f725d40a5924c80bb20742da93bd12dd00d67ba91df1015007616a830306ae06cc40e83e5297a10fa00cc7330039002602e814f154600d400c805d168e00240b6803500064f9457f807b0dfe2a1a03dc00308be053c5518aeb071e24940a4806700064f945518c05057609cc01b8133014602840088d1b2422305202ec009006a01ec076808f00ba091401a807b01da1f1c4ba8009023d044e670831506722b9a03dc05d00064f94122807b1df62a4a03dc00327ca01740638009002201ec5f3405d801200d402e80ed0226023ea0382c1011e2aba089c035001201740cb81650f26044a0cbc0ed0f8e25d408fc011185a45f41a585e706dd017600193e500ba501c5578b0b0b8e1f1c1c0897480bb089c0048793023e01740b2411f806a002408f8149802200ec3e3897317fe25d46368c2d0696052c0cb411f886a09cc14f40098012053c5518035023e00660768018823f002401a811f018e41c208fc00308be053c5518925023e00663e38975029641c2004c019006a052412280ed0f8e501c119897317fe28747c3800908da0512004c00920a613ca0a4c019280e00d400193e5029a171c3e3897317fe2ec40a48245818e08ca0a4c00308be249446480a100ce13cc0a48145106208ce00894a08293301421a8273006e04cc051801104661faca50401980220062076cb69209246a200cc1490032031c2038003006a43945f3939d13761f1c076829b048a307c45f41498022000c00c80c727ca1152076c4e3130632fa00cc035029203b43e38975185a00641608aaf1ab6139200cc0ed014200443e38975185a093454b8bdd20a60062126c97518da2fbc82982448293000c01a845f124a232408f87c712ea09340a48aae849b050c050801100331f1c4b98bff12ea30b420e8245152e2a545548f87175605d400c8718848b25d40a58ab105062b6a08fc5b500764b341b181ad01be1024092408f99c22bda01ac38b011e00d458e9407168e2abc78d8dc0806b1e4c001808f006a004408f423b8b860f8c0d18a9d143a271c58a838f156e0f244ac86cf00d1047e113811f167e2a8c588814f13a6091456a921115d60a240a588290192239c4ba826f055209343e3411f844e0e4c2e183e32352068c9ce823b143a45141c7811f1f5e33521c9c7c712ea30b41a5836f271601621b7ca1d02962b3a0c4c7c712e633145ff89b112ea30b44f68c6d00864ea44c48a28806b0044203808f006a06245b487c705360dbc54e816506722a7a1b7cb690f8e25cc6628bff05be) (ReplayFast.packedGroup 6 0x379c00c833926f900660048bc680270024111400f80124cdc203858b00fe2da408687c68013002400980450742003a009c009008a003c00c8469103a0cf403c81b3000a423403785d7034a27cc095894301be2e9c01b80710aa60b4c7548695002650fa00cc00900c600fc004800f008a414c1a6833d018e2a5c0ed9013204a1ddc98b400f807e008c06c8aa7001e0024022801b1c8e016c00c90fe80b7008c1ba401b80462a9c007800900361bbca194023801e00241a680b70037207416a8009008a52944b781b3019e52f2007c0d9001e2a9c87f8aaf0dce2a94551800900c6101c01d824b096a2a7ca1381651366002419e8793085e2a7466485e709a21bbc6a68cc714ee352c7c285a10b3e225414780c501ce1b346a8902a801f03fc3558009069a0364031804501aa003c05090f1080e0c5c0818de7270a0c9401d802d0bce006c4ed8b25160642c45a985b9058e12e46838a690e0640a200dc01b132e03aa00dc5e7180e30b43f382fd1f0a4e0a007c009008a0364031834d01fe035401d80a1001e501c5ac8b47163a305c7808b5f005a1a7c48688ed131624643f382fd0af9003e004804501b2018c07f80a1069a22f40fc84b501aa1aac01d801b050205140a78163143a0dec13f818b058a26644ce869f1d0e35344a8893f0daa0b8417982e3084a1244007857e803700241a6804500c622f407f80d9014207e425a80d5002203fc355800900c6101c06c803b0f26006c4ed8b3f164a2c548588ad9047a00b4163898100b5006e0048063080e00ec3c9807b129e265c08f89d316422b545a0903d162233241c2869f006648744c289ed0046006c29c411f8076363c08f92371f0e110c47d81230c464a048c6805a82472c9c586869f18ca37bc225928c823f2b449408ada80f701ec0a58ad522b62b6c85d802d1d0d04364ba814b05362b5206ac407062e04d412580d521e2040e192803b270a49340a589231276265c7c380eb164a2c0c8588b531a0e26043b2844310e623e425d8f6d02a219ba075c6ed15f64a0458240d5849604d416a87330456359c35f8db508fe475c06a81eb124a076412d94710ee20acc07540ff80120d340318045000a162c9a140d981b20024022833d05f20bec02240eb8e661dc43da40d981d600240318045067a03f44e080d9020603fc5f341038012011403189c101fa0364075833d01fe0d3202dc14b132e24ec5bd89c500b503fe43482d501fa09cc2d98e95297a14cc25385270f6a1d4409b815a81d700140048063008a03f475989c104e60366031804503b207ec1a68a96801300fc00440d1956646cc2168ce081271274710408d813e021a006c00d155d01ee1b78a9c80f311a440e81b306b2423403c809303b501e65d380370db61b642a9821d09521ec48eb875101a2055200cc55b0bb6006494a804d06b614cc2db934100e206bc0bd405d95ca271c41d8ab680b3362479b400da80e2b8458e8b2d02964f52004c0110012000c0069407155e2b840a5897500f62cb479b80eb1639006e2f787230fd10036006800900061aac3c9801b02ca2a5c1f9805d1532453407583c5153e05944d98a9d290e16ec79b898712ea25cc4bf8d2b180e30b442280591b2a213a02eca970006017403c8aa880b333145ff816502ea2a7c4d98a9d085e521c02c4079953e05944d9800301b201e404f8a9d085e1f1c0ba948712ea25cc6038c2d17fe331402ccd01092a26c451485390ece1fe200dc00d0012000c3c9801b00f601647f78145294208341bc828d0a8635ec6e782df18b6051c90a8417106a22040a2865901d6068450e828705b5016603d8009001a006c001914d011a03ac04f87c712ea052c050805881d7117c18185d702f2162435f946d01be0792046c6590ab64f9405080590296239c4ba89970f8e4f7c9e283c5242a105c6bd876718b60ad43d387571aca41b202cc9bb159e2b44565805915b501f6680867e80f700241f9800c8037006c001807b00fa287403c814d050e0b1405c814d29420b7c001805d0316051462c881d0d56089c464896f09e608fc1bb8bbd011a231449182490a2e12340fc80eb06e207446d588b7119e487435286a7079d023616f8c6d11a24b742148dab06d612fc1348c7080f3156c40e91ed00f20c6c18483f5174e1caa03ec00306064f9440e81b31eaa05e4996946d07ca0c6c35f84af0392515200dc07b000603fc00d8975011a027c3e3401b81fe01ec001805d180e30b40a5836f083627b456d90bb15a2006c01185bb1e6e0b64263897300fa02043b38bff06761fe43fb8ab10782187c234881d23da06cc1ac94991d3e10ec169949b04ce1ebc35f40ff80060366181881d1eaa05e41f3407b80f651dc0a68c050dfe1c1c21a812c81731bfc383407b811201ec60840898b6a0faa03dc65928ee0c3440e80890b22052c8f08acd0f8e25cc5ff8bb120d62ac4a5581f110720f04a5286ff14f5017627187331eca0602006c01100190166a4385bb1e6e261c4ba897318c61c946168d010b321f7200ecf37277100662ad818e801b00740048003001a2d6458e9407155e2b8407f814b118a25d43768b0b0ab6006457b8f370dde176c5968a93061a3a640268369159216dc0388db703d60b440fc93668033501c3768b0b00f600647808b5f0d3e23b437788b715262f5416a81d11251)))) (q (q (ReplayFast.packedGroup 6 0x1f1c4b98bff005e0014031800900761f1c4b98bff005600640898d070bce39ca015c00900562ca2017caa31e2e341c54f402b800a018c01d87c712ea30b4227897317fe2c844e58ae71c2e520c055802a802b0014004947f266d002e25491d6800f0c1c39e82ce800b00fc003800502ca01dc00480051de60124003800b000a501c0048ef302ca1b1c82984f305ba00540a2802f050e28743e38f8b055e25cc5ff8bb11a023fe4041889f038608ca017c009000a3bcc011d3e5003d005600480051de6001c0119477003d00160028045001200545558e6920a6001a00ac043000b001400480cf000a00246978009000a012c0089154800b00240028aab000e002c011804f1cf90016003800b0046013c0049113000a0054003800b004606cc027802f008e027c046841d0f8e25d44b98c2d17fe4c046f380350df62ad406c8afa808f013c18188cd28d900be004895f042e32244b48b9520c23a0c97984510f0200dc17a81dd10fd00560048007001600bc03740058012008c0038065067a0114002834d008e1bd2002c007004644e4002813d0029019601185d1000e002c004947705d20e9c25584ad246602ec19f836305920262023d1391dee3a72011c03f000e011c022800b004613cc0048ef3029e05942038305012e00ec0a282810f8e25cc4be8bff292a24fc7bc8ff9088623ec06a814d19560e0c03240d5828a1b1c25a93e5143a095c22693a8812f002400380231de6015e442801e80931bf4383404780460024779801f004605940038077000e008c0a7800b1dee4f940a28a1d08da01ea011c03f0012011c5558023008a0cf400386fd0459011e0118043808a01240034023804600ec0048305000e101c00587c700862a8c5558a9f06722a749f28e7c8087008c0048007060a101c02b809720de00ec00487c712ea31b4014800b08ca25cc5d88bff12ea30b401d8043008e02c655c8339156d025e0048007060a060c011800b00761f1c02b809712ea052c0588011260102c6004896a812f0d6420393e5021a0f7c64581db203a44c48eb80b108e2044408783bb0a7d015e00480d504ba008c01d80090f8e25d46368007060a052c02b802901aa25cc5d88bff185a025c0239334812f008c01d80090f8e0c14203897518da001c005814b00ae00a44b98bff18c62b140218add01ea2ca46e88283088a09b45ad85e3012e4fd202bc31712be322402b8ad50eae046a06ac023007600243e3897317fe25d46368c2d000e002c182840727ca414c0868de7005203545a18abd164200d406ccff9027d0356011803b00121f1c4ba8c6d000e002c8298029080e0c149f2810d1bce052c4b98bb117fe30b460380430672179c01a8f7900ae266c79480ee819f30ec55540479ff252ac02340c7894a344c51185b28047001c0118009110a0cfa011c009000e008c19e8045172e2f249ba4023800e008c062c0091556221473e4047889e385c015cf79088e2f941884023800e002c89c8009060a221401187c70b6a011c37d8ab5005601e616e814b194d011e9f08b428047001c442800b227225d4636814b0052008c37d8aff156a2b3414187d9160900ae44280112245008e003800b227225d46368029029600245a18ac500f22b7200fc6fb0299001e0048223018a001c00f8045154e0d340048022805300a40158840803f004400f4035889e25244f68310803f00245c2801f27c600d4001801f000e031c3758ac115b2011c592814b010e0f4c0fe88c50b2e489a063c6eb15b2021c4d39188806b164400f80070cb200fc06386eb16b22b0401a8ad8818f033400340c58dd6007e0048b5527360024003801f008a008e0628022803f0024555801f00dd03164d39336803f00245aa939b0f8a007a03fc62d07ae1fea00fc0090006007c017cb2904ee17049f28b06803f002400380030b6a00bc00483630366007c21e407b807e501a03cc2830fb22d6a037c0871e65001e003800fa7c6003a021c97317fe00243c580f51425003e0048108800f00fc004822300122e140048bc7080e001c0078009060a0114037841d0f8e25d44b9897d185a2ffc49f8e1700f201ec6f383391af2179c0218ab90e52266c2278ff909f501ee0038009008a000c9f2933680f3002499b804500de1f1c4ba8c2d1c2e25f449f897317fe10740018407009a174c70081311bce179c66e899b072a010c4a484fb10860a2c33880370a6e0862021c0450bce33741ca87c712e62ffc4be893f08b6266c4ba8c2d1af2385c20e80030d5600245aa8ac50506010c08b884e80df000c00485b50b86379c017ce01266d003e004802d001e088a016c0091709003e0048305001e3afc56a81391579003e0048045001e021c9c7400f80120c1402280030b6a170c2e3800f1c020dcc566400f885a4e747398138800f00fc0048b8500122f1c00980071382008c0078009060a0c5c99b803b06ce1aac004840727ca379c2f3802d005e276c5aa8b2521620b1c61490cb1ef226047c2882f05fa27146a9402f8bce00ec00486eb13c603d40178b28800f008c0048305062e01bc02d93e5178e00ec5be938f0bce052c0bb89231276265c4c5845b1f0e432c6a683d51e521b940038d2726f501be03f805b80124cda011c00916d9006e8cd84192161003e004830500264cdc004800f138200ec3e384070b16) (q (ReplayFast.packedGroup 6 0x261c4b9897f006201cc5ff88450bbe105201ac333000500c61e28d2a80570cac15e4009801a000c00b800900562d245a88ad7157e112437786eb15122d3416a881d0dba00f4900809f204224bc18385590c3e3902015d3d90056002400b86e715b22b040188b25162a0abc17283d30f8e3e2c37989730d3210aa015c003002a002400b803b0f8e25cc5ff86e721620292004c01700122d245a88ad71646275c0158b131e6e16ec2b1897512e630b45ff8019246e131c0ba80a1169500ae0018009169200ac3758b4d201e4d0c2ea808a8057005c5918b51167a046c05090b48013000c1a88407002e096437389db16b22c940048b151e6e521c19c85bb0ac625d44b98b3f185a2ffc6279203003201fc29c84c70cc61fec3fc876716aa187c5a9881d131a067c3489137035627ea00cc5f1107d005e01580090b22003401a8eff002e2d245a88aed15ae2afc58986eb06fe0b945a6900f2686006459e80bd000601143e3401995da3ebc20f4017a7b200ac00680351dfe002412c86e715822db49a180190b9e156c00b404582a64a5200bc65915de0dfc2c8830d002e261447291ff008703c420b4019962a276c59f85c3003100d60158003007a4d0a00bc3d305ca2ffc5d8801713f100c6001803d236d00be56c8ac107a60b945ff8bb1014a005e7b78c5b002d00ae001802b0e2a403a016d023000500ae006900f0012008c0d187c712ea30b4014c0290dce429c87e4029967e48f48ff4023800603049a140198f8e25f449f897317fe25d46168c0712fe1b9c56c8b3f162a480c7ff85e717ba3e1c22d920506220b6435a86b70d5a111c152857b0ff21f042d28299053a218200bcf8d0cd900260018009002b0c0c8ba400f8006038483e8067065e0562006c1630dce041a004d00f26861474001400585de000e0078009000a000c555800d008a391c1238e7c801b000c01f8aaf00122aac0028a9902ca26cc00780310df62a6c9f28a9d001a2a7c2178f370b7625d44b98ff7185a2ffc6bb8013a906131a006c003018a003a001c00d00f600340048ef30dfa1c1c0018a1d000a02dc00a81451e6e25cc6628bb117fe0a1c1628fef002613cc00c93a88027003c00b80128033222c00786c7189a520c7f88f6b0885005e6448217172a37142448bc0802b00240068ef300ae003a001c009001a3bcc00280b70046000a009c0051fde003c00494a1052224246bd400d800a02dc0048013001a005c00c801528c61bf401f838f163a2cb456485bb1e6e13dc9d482dd130e25d40658c6d037a247a00ac019002e00340098005016e005401488e712ea265c3e3823107921fe43cc8eda8053006400b8015001a004c00280b7185a31b46588ba9089e1ca43ca802b0032005c00a8013000a30b45d4879b016e00346368029089e32c43e3897312fe318c422805d13e212c2015c029071e08c41e48213139206142bb852080330064015802d0df627a2016c885001d00ae00c8017001a004c00280b700061aac00786c700561bec57c8ab513860b741e480428057003c00b800d0026001405b8c83094a1d5c36f81f9005651dc068402b85ba33da00cc0090032518a00bc03f0056005c00280b700064f94692402b802e0024a314017802e001405b800327ca003400980190df62ad44e182dd079220ec4148c6303a21f1c35f871b0159005e0048005016e000c9f28017007e444a00bc005016e000c9f28011002d00663f9800d00260e3c00280b700061aac00786c70012278c7d48ac505fe0b743e189591176231c63181c1112633c402f8034802f1fcc0068005016e3bfc0fa85b5002e1bec55a80791599005e0048ac500f22b72006c01100190056009838f000a02dc00489e316322ca413b8f3709ee1034670897312fe318c2f88bff1a02211417f832b005500360168015007e001405b800f0012003400b86fd0df60064123808d159900ae33f83cb005500b600a8013071e003c00280b7000600249f2833f19122e5429990df08164b8c38d89870b6a0f745bc4015807e005437e8011005a0064549402d8412003a00cc0092869005600a8011002f001405b800f00122b7421b8086802b00fc00280b70006003c00493e5067e028413e4013800a005c002800f00122bcc37d8ae30dfa091c53e400f807e00247018019005e006400a800f000a2dcc009802d00061aac37589db162a2b048c982dd008720ec3e188bb118e318c06480af19e200d63e381b711c900be00293aa80330054007800516e6004c016800916aa278c5798b19158a00bc0ef87c318c615cc3e3400f8012380c0048223001200141948015001200b400c800f006a4ddc5be4035805a003c002897512e6318c616844f0dd6276c5778b15164a252403e400f801e1964004800516aa278c5798b19217e2ca413b8cc91e6e521c670897312fe318c2f88bff108a19fc6e78feb0057180448a401980324f8c114800e8033003c0048b5504524e6a00ac009170a001405b8003001e420402d400f80122f1c0048305000a018c00a802d00260064068800f04761f1c20e8c63005e20ec9d5401980120c140028063002a00b400c803b00561f1c20e897318c607545ff86230eb900be00280091f520bfc579401980120014031800328f24cda00ac00f000a018c0018009060a005402d93e50446001403180090076) (ReplayFast.packedGroup 6 0xc6c18986950f5a086c92280691d9e261a034d3df00d6298450c4065800e00ac00e806300ca017c020855b2092176c039806900ef3f2c00140699dfe103c03793df046201a403585e31356286415a8d2119ad01be207806e80e700ac2ed800720920074031806500be01042ad8073256e01c41b4831b06262e9c9fd803680e7103c1fa806900df1f1c4c389751b7a30b43f18043217101a600393df046201a434681a9174e1ed415a89ab00d7525c56740698c3e0c6c1898ba7006e1ed415082b50dc226ac244809a80cb156c3b78a1b1d8a02749868bd880c700ac0318065009b000c2ad85db267a0d84026934909b2142c08540658006018c015922b1c35018e015800700b3000c2ad85db06c2013494a908512c6127c02c80d311dd017e015805d802a000a02ccba7052a00da027c3f506360ec2022d0c715c1010e4c381570f8e25d4603805712e62ffc4aa8c2d00863f841c38ae715ca01fc2b18a2913021d9c12884da80872ffc5658acf15a22b5c6e791ef091d01060018007003a5024015855b0bb60d5442b9131012206a49a580f907823724092868d01a6178c24f89711d8a1b64207875719ae2862015c03f005500ce001877506a2323442c901f0326503c8b3402b8006001c00e80331dfe0104027803b0f8e25d44b9897f180e30b45ff884500ae07cc021871b008a311435e8fcb256e00ac22c8071215a095411781431402316c1bf885524f60cac19d404fa092001a020c01d006601049f2804580761f1c4b98bff008625d46168a0500761f1c4b98bff12ea30b4500820307e23f82021cae122b62802020c171000d00ce001801d02da001c019804100761f1c4ba8973180e30b45ff81f30e36010c7cc88ab0d7a3f2c22c92d7215a1304679910c80871dbc60d8ec51d961ecc3d882d70aae09e480d40419dee001a019c0070063000c9f2851d01c20d54017d1311329009e0138ac880571dbc2718cbf0e6608ac0e680a90dc21304100402781622af200ec003000e218c01e4007807e001a00bc00306aa440c08c80e103ce0b9c7e6858d08ee475a004cfc70005001e001800700124cf412940078006005c0048007003a2d549f1816f266d00760018017000e002437593370dde05bc5474007802e001c00e8ad915de0284939401d802e002400dc0030dde1bac1fd40178006001c0048017003600745ac8ae1004e1bbc54986ed02de2c2a013caf706fe2c744f58b590cb20c5c0508b5f0d3e03347808b2d1e6e16ec7c5897512f625cc4c382eb185a254c662801910aa226c49982ed09223364691817f0c62020479386d50dde081200ec017000e009c00e8ad915de2c54560802b16a600bc5928319295e521c2dd82af0eca1d9c01881750a3100be003801d15de2b641bf8017162a009c77f801b0cb21644186802f130a23944b991ff082e3e5c3e385e303322c0c2da8d428057000c00e8ad9004e2b041728017162a001c77f801b0cb21e4c00486ab0e023304545802b17fe2ec40178a0918b60a12015caef15b2276c4c288e523fe00647f082b9008900760018007004e3bfc00b8793001200ac050804112e64cf400e83a88057001c0138eff0036005c2c8830d01421bb43778041130a23944b987c70056265c01991e1219e497c55a8ae315f245fc17285708067001c77f80090b9e156c019804f06fe010c61f404f800605bc53e4033800605bc53d402b941200cc871876b1b7a00aa020cbff1762282401990e30d9e477c15f8ac2804f006c00b8007004e276c56c8aef22d22c541bf80cd164a3cdca4385bb18be25d44b9897f006223445ff884500fe023a013c6ef004e005c00380090142013c5418a8114fa29ec8ce82ca804f033400dc017000e006c5708af7168e305c58e8c2f1dcd006e0038017004e006c02c8eff0dde010402e8a8114fa29ec543837f0b86179c66e405d800605bc00440598012013c1c88002809f22ac0014017800600540018009002e2d643778d8b1525005e0038009004e005c77f804128f211f401d822b0f8e25cc5ff8033224901060018007004e1bb45718acd15fe04ec1bf925f00d1009e56c8aef22d2010459f4017800600244558007002e006e01d87c712e62ffc88687630142449200bc00928f2009a003c00716b2013c3214007809e001c99b803d0005001e001801b009e005c004805d000e06c41d6927907a225cc5ff80a1000601ac1a891cd0782516c81380b4800f000c0048017009e006c32a9337060e01740038555222e222430f87f713322df4631805926ee2ca202ec003210208d200dc01700761f1c4b98bff009e028400d405b80d6471202bc41b138d013e00180090f4a1b5c025404780060d4493b84670ea2195435e8475082100d60018351073100b61978fd6802f000c00b9337007a000c004947906a200b4105927703061f1c023897317fe00d200bc00300121e9402580170079012e013946a808f000c1a8806b075a489493c9414806b000c1a88655014247341e0833501ca0c8c049401780061e941c8400d80060d7c2e6848a8013003494180030012005c01a8b4916461bac80780470f8e3cdc5b588a71625011e88f89d715ae2bb44ba897312fe00c46168bff108a43f47f080331b2a011627c884e806b002400b86e713b62b645779169164a0dfc8079343006a2c542dd8f3718be))) (q (q (ReplayFast.packedGroup 6 0x3e00183b50989001e00a800f000e000a00ac00f002a00d40254015a01e003e00187a50045001e01e804a800b00fc002800f1de6007c0028007002a4f9450e800f1de6501c3638019047e00747f78027133206e463194771dce053a013cf9b0142062a00ec0030e8a012200cc003002a00140078ef31156012200ac005001e3bcc3798106801f0014003800f00320534a0394a1003a13cc11f82e50056005450e80271f2d00560018007000a00540a6807708be01c407180670b1a11dc01c8c4704be1bfc0e787068057053403980b8803b000c0078019000a053445580b88033001400c8fef001e001c9f28a1d0f26501ca508c590d8e007427982e5006651dc0a282871e6e0abc7c5892f12ea25cc3158bff176200ac7b7851725ba1a9c0744033800a52840039407001e00647f7801d09e60b9410693e501da1f1c013c38d12e500769f28a1d00ee4adc03880a110ae00740a28f3708da25cc0a78bff009e0ebc6bd401d894a0c7c06d401980061b5c007c005020e12cc0029407020e1e4ca5080070d8e007450e800f28ee05141628f3712e62ffc5d8801909e60b94015869911d9003e00e8005001e3fbca0394a1000e03b43e3897317fe35ec2a1875719060a0200ec0052942001c02e9407003213cc0b882a3050224ba00cd409096d004e2598106801f0014083801d0965001601f80070026003c0298019006625cc5ff8975185a00140139241008a028402b40278006004c00780270033003c0098053000e0064037806b130e01e43e38975185a004c00284551fc21b0c571407980060ddc62281ed1e221d42037c005002607cc8d48cbc8033000c007801300a6001c937801500ee001438d8c450d7a114c034806b0f8e25d44b988d117fe2ec40378eff00f227ac5708b5f163a2bdc564817506fe1c8c1728d0306da01ec616801880f70c74949407980061af462287f90eae3d1c36d812f1f7e0882037c07707ea1afc35e840107fd01ae044809e80d305b4a0888d880a7000c007801300a6362c19f40578df650ba013c71b004d014e0018007001e004c03b801508be01c407180670b1a162423b85b50f8e25d4616803903ce3fb441e86be807304dc06181f701464bec96c8193263900ce00187c7067e16d404f92cd03da014a002c005001e004c039833e804f311419f4005801e004c003806b000a000c0378751075a01dc1fa807313e601a2002c003002601ac8d48007001e49bc01987c712ea30b4002807d0fc50016001801300d646a4003800f24de00cc3e3897317622ffc4ba88d1180e0054203871b0d7a011c0288459045e009c85680570e4a1c8c03c8cdd000a0f4c28b8bab13f20e2462d876702fe00e2002c005159e0d0c5684079800649bc019801500f645aa037c6bd08a601e2019c00300e6204c651803300dd01f60078013000e25cc5d88bff182e45ac023811d084d014600180470d7a114c9378073180a0414a2e837d1bea083c028407b8e361af42298079182e46343f08047084e0f4c5d582e50e0a0daa023c00306a201cc4f9804708c230142ee40798d7a01dc40e884b063606ac027933f00e101ce9f5800280df088404882bb073a2482035c00f00c7000c22f902100ee01c40718fa0802b01dc0e584e2801f00fc00993750142004c003800f002a01ac4ba87c700c6027a035c40f185a01bc3f24015801e0284207801300d600544c3806fa7020dfc0e240158006005401d406b8026078c001800f0142103c0098007270207141bf8fe1130e26145ff80150b6a093c2e380f704122c2c30f8a0080d3000c40e835f03a606cc16682d307ca10ec01b81910636048472080dd23c5003e00981e300060d7400780a1081e004c035809f00d101ae001800706ba003c050840f0026018c034c7c7130e25d41bb8c2d06ca1314032d0a70dee472a031c5b507d603b2007c00f00ca32f4031406580061b7401d40638006028420787e506ee42da007c013001e078a02fc76f05aa34a427e87b51ce23b12021c0031c361dbc21a8c051b0a3c2401b80d70201010600180f32006087404280d3220100ae17280a6802700fc003804327ca00ac020806300ca0f444b98bff014225d46168241180e015c8bc83e10be2004c11b861f0bc6017c03482970145017e031804327ca00ac020806507a225cc5ff8975180e015c0508c2d22f209041f085f10026017c920406980061c6c14986bf08f611c40f781e7026e01c2032c003267a010a031c0070086010401580a1094a4bf46418535018e1d5c9f29477060a2efc5fb8a0880bf3f849d2401380864f940158ae115ba01ac0094043807e00ac02080a1081e0194034806312ea30b4528824121a6017c0218dbc80d3000c015833321550196442800680c7428c3e3401380822b2c5678ad121763fdc009405fa7be3f84035404180060104015800700be028401e800301661d1438d835122620a5c9aa8ef707a225d461687e506ee0b0a02fc003008200ac9f28e5b2155010602080030d7a51d435f40418006118c015c03f000600ac2ad801d0082017c031800700ca41242ed80730e3601a43a88971035e03741b483090c3e01bc4c3837702d63fb409b406fa7be01ac5308337165901a603793df046201ac0348fe11316231c6c38597202901ce0018e1b01ba06bc399871b07fa001c1b483090c3e) (ReplayFast.packedGroup 6 0x240008005067a001c7e3824726e9001e001933d000d002600180090002002c01e833e801700040058ef300120122005c00d002601b40048005067a003c2308c1f001606cc00a830706260c040514015817e29340aa400b800a0cf40078461012a307c006800b001200041828015002e0cfc219906f0dfa21943118a81151a179c702401780262d0c5948025067e31dc25192ee802b3bdc19f40138006016c32a400f801a0024000800f003640ea007c01b16a9003600480012155002e0008009067e0184001400980060004060807326e9001e5b680018006001419e800900022dfc7e3800500020024003800b16fe075c001922b00b2386c026400b8006001400480010052007477f8b7f000e05b4005800d03c2008c0eb8a01188a265c38d8c2d03e50036001800b000a2dfc014833d00463f1c00687570ede103c00b400d80063c246c280d3001a081c86c400d801a1ee43d882d10086042a006c17d0ab9002e001800516fe00a4442851d267a07845008997185a02847cc4001800600240038005067a000400581b3001a01dc93b800f0eee2e9c00985590e8611bc35e8e4108ea064c06981548027000c0d994b700e2197406e8154801f207400785590e861ec2007c00324ee52dc83986da801b000c00480010041002e00180010012001401e89f3000e0cf4005800d0bba119c0f1807724ee1d4403886bd18ee11d406982c30256059ca1c400d80c6078a000c007000a0cf40008003103a0b54a5284c5204215647039267174e065472040018012002c0038073001a004c16a8005067a00042ee8015081e38dc0078757174e005c1e08d8d06ee0a9c4c28bff00ea4e0200bc06519ad003e0038073001a0004002833d0012002c2ee80151c6e005c00c800f090e14040158019000e01cc0068001000a0cf4004800b0bba005471b800f0a02121c01680030032001c039800d0002001419e80090016177471b800f0a1a140416a8e07002e034c0179091004d00be001812508624362013d4530145003e00c82d5000e1ed42818505001e0034a548005067a005c004800b0002177400a806d00e6009c015c1a7005600b60098457091200b40328364805b00ec4c58985198e2ffc9c082ab00aa27e437b920e8057000c0698c310249009e01b864f042a51548198da901450066001800700e60024005800d000a0cf400085dd002a005c8108019037e042c0ac812703d24d241b88115042a259c2028e7902b90066001902105aa1ed42ae809521f2098c65b81ad23f601c200ac00305aa017c70d80dd035a1834092931f280900060018009000e0034002833d002e0b5472d80150f6a2e9c00c8003000211cc01640018006038461880008033000c0d380e1204205646c6818d00ce05aa00ac00301c200540ac855d035a43e43064015800614142818fd6801b000c004803c8017000c0048005067a002c5f4803d13e60064006881d0366174400a400d8006002401e8007004e01dc00691c50e860142013c0030012002c010c03d03c50066383834709e5003e3bb854d0f69002e0038009000a0cf4007800b01f610246d6400b800a0cf4005801780060844407400b80060b540608c05000a0cf40058ba7006e3c2494f931f042a034c72e830f03d210841308f768017002c255831f0b65002e00180d30003000406140098006001c002833d0012500400b801900ee49dc01089f30016310c121832d03520cc40aa875100e24b04069400b800649dc3bb93b70db2002c19a4021800649dc2ad85db10ae25c40d480f901a6049200cc00500120cf40039401002e007c0ff81e300060cf42ad85db17d6215c8988c43035203e40ca83c1024a1a3406985e3093e1b64762875705e2335a00bc003000e0014004833d002e50040ff816d003201dc7e4802113e601a43a8819b0d7603740958f2b0bb90086001833d1f9201dc00f901100624adc8968beb10ae0084135821f188603e40c3834f06ee0c2c16b83c1024a080c1a493f88033000c00b800500120cf40039401003e40440ff801901c200ba00cc021069e12f200bc0030012001c002833d1d2a0ab49db8dc901fa30cc0204009800a0cf400c8007002e002401a8046802f000c002833d144a002422f86548013001c464886303c5001e002833d000e005c5bf8009004d00a67f7834509e5009e0028225068a0672011c003000a2dfc6c5827b03ad00761a08af6802f001c0028017003a07fc00f8003000a008c19e900f00961bbc93b8fcb0ab6176c95b8a7d14f601c413580dd035e05a40aa868d23ae187c6f6871b14c1008e545834f15dd0076001801706a64d0c99e8002802f001c002801d002e007e7f7834f0e0d005e0028007003a07fc00f9011002e00841a786ef15dd008653e8a87081a2a0200bc0170006001408c910305ce081c070833d132a00840dd401f8006050415680f300424edc6e480fd1d323d7a00ec003003a058c373933d020d00760038005067a007400f80090052262c4c28cc717fe4a0c8868023167e2c54592840d15dd008e37386cd0555007e0038005067a51fc0049342803b000c00388ab000609ec9a140198006263440e81b3211a0fb4348830707ea408416981d2802b04a407d88c3059a110421f837720420f0417b8f5c801f000c2e881b3294a13140078195080a40842ac85791eb9)) (q (ReplayFast.packedGroup 1 0x265c6168eba801b02847ed400b800600240028acb069e29ea003caf3069e2a3a001c003000a0cf47e380050012001c00081b5271a1bcc9c940078006) (ReplayFast.packedGroup 0 0x11007e002c002800900060004003801f03fe1bf453e837f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2390666 : (runProg 6 (evenMask 217) (s2390666,get4 s2390666 0) p2390666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h45 h52 h58 h59 h60 h64 h76 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2390666 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3245,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z3950,Z913,Z913⟩,Z1584,Z2361⟩,⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1099 70),Z4037,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1741,Z2473⟩,⟨⟨Z513,Z3654,Z513,Z513⟩,⟨(R Z1291 u58 58),Z4106,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1941 70),Z2700⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,(R Z2143 u58 58),Z2844⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3312 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z3966,Z945,Z945⟩,Z1617,Z2387⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3506,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4054 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z574 76),Z3716,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1344 u59 59),Z4124,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2758⟩,⟨⟨(R Z761 u12 12),Z3895,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1510,(R Z2193 u59 59),Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z999 u116 116),Z3986,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1639,Z2418⟩,⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1186,Z4071,Z1186,Z1186⟩,Z1826,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u60 Z1379 60),Z4142,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z2025,Z2790⟩,⟨⟨(R u1 Z806 1),Z3914,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,(R u60 Z2231 60),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1055 u69 69),Z4002,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,Z2440⟩,⟨⟨(R u76 Z463 76),Z3611,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1886,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3825,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u76 Z1415 76),Z4163,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2061,Z2815⟩,⟨⟨Z875,Z3930,Z875,Z875⟩,Z1562,(R Z2324 u105 105),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3262 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z923,Z3954,Z923,Z923⟩,Z1588,Z2366⟩,⟨⟨(R u71 Z303 71),Z3473,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,Z1746,Z2481⟩,⟨⟨(R u76 Z554 76),Z3670,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1295 u58 58),Z4111,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1949 70),Z2707⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R (R Z2166 u105 105) u122 122),Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3970,Z952,Z952⟩,Z1623,Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3519,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2511⟩,⟨⟨(R u76 Z578 76),Z3722,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1348 u59 59),Z4128,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨(R u76 Z772 76),Z3900,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1514,Z2214,Z2895⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3351,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1003 u116 116),Z3990,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1653 1),Z2425⟩,⟨⟨Z431,Z3577,Z431,Z431⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,Z1832,(R u52 Z2595 52)⟩,⟨⟨(R u6 Z641 6),Z3774,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1386,Z4147,Z1386,Z1386⟩,Z2038,Z2794⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,Z2250,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1063 6),Z4006,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1717,(R Z2456 u64 64)⟩,⟨⟨Z490,Z3616,Z490,Z490⟩,⟨(R u57 Z1232 57),(R Z4093 u45 45),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1909 6),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,(R u57 Z2078 57),Z2823⟩,⟨⟨Z882,Z3936,Z882,Z882⟩,Z1566,Z2342,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3958,Z928,Z928⟩,Z1599,Z2371⟩,⟨⟨(R u71 Z311 71),Z3486,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4046,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2485⟩,⟨⟨(R u76 Z560 76),Z3690,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4115,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1958,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2170,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3322,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z3976,Z972,Z972⟩,Z1629,(R Z2406 u45 45)⟩,⟨⟨(R u1 Z376 1),Z3545,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2547⟩,⟨⟨Z607,Z3749,Z607,Z607⟩,⟨Z1365,(R Z4133 u45 45),Z1365,Z1365⟩,(R u71 Z2002 71),Z2776⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,Z1522,(R Z2221 u123 123),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,(R u65 Z1670 65),Z2431⟩,⟨⟨(R u76 Z448 76),Z3591,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,Z1847,Z2606⟩,⟨⟨(R u6 Z648 6),Z3787,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1402,Z4152,Z1402,Z1402⟩,Z2043,Z2801⟩,⟨⟨Z845,(R Z3922 u45 45),Z845,Z845⟩,Z1546,(R u76 Z2256 76),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,(R Z2461 u64 64)⟩,⟨⟨(R Z498 u12 12),Z3633,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1270,Z4097,Z1270,Z1270⟩,(R u6 Z1920 6),(R u52 Z2657 52)⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),Z2118,Z2835⟩,⟨⟨Z892,Z3940,Z892,Z892⟩,Z1571,Z2348,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z3962 u45 45),Z935,Z935⟩,(R Z1612 u64 64),Z2379⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4050,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1770,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z566 76),Z3707,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1325,Z4119,Z1325,Z1325⟩,(R u7 Z1971 7),(R Z2749 u113 113)⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,Z1502,Z2181,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z3982,Z982,Z982⟩,Z1635,Z2413⟩,⟨⟨(R u1 Z383 1),Z3564,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1174,Z4067,Z1174,Z1174⟩,(R u52 Z1802 52),(R Z2566 u58 58)⟩,⟨⟨Z616,Z3758,Z616,Z616⟩,⟨(R Z1373 u123 123),(R Z4138 u45 45),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2013,Z2783⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,Z2225,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,(R Z3998 u45 45),Z1048,Z1048⟩,Z1693,Z2435⟩,⟨⟨Z454,Z3602,Z454,Z454⟩,⟨Z1212,Z4084,Z1212,Z1212⟩,(R Z1851 u116 116),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u76 Z1407 76),Z4157,(R u76 Z1407 76),(R u76 Z1407 76)⟩,Z2051,Z2808⟩,⟨⟨Z860,Z3926,Z860,Z860⟩,Z1552,(R u76 Z2264 76),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3441,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),Z4033,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2469⟩,⟨⟨(R u76 Z506 76),Z3644,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1277,Z4102,Z1277,Z1277⟩,(R u6 Z1925 6),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,Z2132,Z2839⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1578,Z2357,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 Z3251 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3951,Z916,Z916⟩,Z1585,Z2362⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),Z4038,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1742,Z2474⟩,⟨⟨Z516,Z3656,Z516,Z516⟩,⟨(R Z1292 u58 58),Z4107,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1944 70),Z2701⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2154,Z2845⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3313 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z3967,Z947,Z947⟩,Z1618,Z2388⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3510,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z575 76),Z3718,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1345 u59 59),Z4125,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2761⟩,⟨⟨(R u76 Z766 76),Z3896,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1511,(R Z2194 u59 59),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1000 u116 116),Z3987,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1644 1),Z2419⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3572,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1187,Z4072,Z1187,Z1187⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z633,Z3767,Z633,Z633⟩,⟨Z1380,Z4143,Z1380,Z1380⟩,Z2028,Z2791⟩,⟨⟨(R u1 Z808 1),Z3915,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1535,(R u60 Z2235 60),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4003,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2442⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u57 Z1226 57),Z4090,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3826,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u76 Z1418 76),Z4164,(R u76 Z1418 76),(R u76 Z1418 76)⟩,(R u57 Z2067 57),Z2817⟩,⟨⟨Z876,Z3931,Z876,Z876⟩,Z1563,Z2329,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z3955,Z924,Z924⟩,Z1589,Z2367⟩,⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4042,Z1110,Z1110⟩,Z1748,Z2482⟩,⟨⟨(R u76 Z555 76),Z3675,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1312,Z4112,Z1312,Z1312⟩,(R u70 Z1950 70),Z2713⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R (R Z2167 u105 105) u122 122),Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z955 52),Z3971,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1626,Z2399⟩,⟨⟨Z368,Z3521,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2541⟩,⟨⟨(R u76 Z579 76),Z3724,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1353,Z4130,Z1353,Z1353⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨Z775,Z3901,Z775,Z775⟩,Z1518,(R (R Z2217 u105 105) u123 123),Z2899⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3353,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1004,Z3991,Z1004,Z1004⟩,(R u1 Z1655 1),Z2427⟩,⟨⟨Z440,Z3578,Z440,Z440⟩,⟨Z1196,Z4077,Z1196,Z1196⟩,Z1836,(R u52 Z2597 52)⟩,⟨⟨(R u6 Z642 6),Z3776,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u60 Z1388 60),Z4148,(R u60 Z1388 60),(R u60 Z1388 60)⟩,Z2039,Z2796⟩,⟨⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,Z2251,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4007,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,(R Z2458 u64 64)⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,⟨(R u57 Z1234 57),Z4094,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,(R Z1450 u61 61),(R u57 Z2080 57),Z2824⟩,⟨⟨Z884,Z3937,Z884,Z884⟩,Z1567,Z2343,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3299,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z3959,Z929,Z929⟩,Z1601,Z2372⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4047,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2486⟩,⟨⟨(R u76 Z562 76),Z3696,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4116,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1965 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,Z2171,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3977,Z978,Z978⟩,Z1631,Z2409⟩,⟨⟨(R u1 Z377 1),Z3546,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z4064,Z1158,Z1158⟩,Z1798,Z2548⟩,⟨⟨Z610,Z3750,Z610,Z610⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4134 u45 45),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2780⟩,⟨⟨(R u76 Z784 76),Z3907,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1523,(R (R Z2222 u105 105) u123 123),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,Z3995,Z1022,Z1022⟩,(R u65 Z1673 65),Z2432⟩,⟨⟨(R u76 Z450 76),Z3593,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1204,(R Z4081 u45 45),Z1204,Z1204⟩,(R Z1848 u116 116),Z2607⟩,⟨⟨(R u6 Z650 6),Z3789,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1403,Z4153,Z1403,Z1403⟩,Z2045,Z2803⟩,⟨⟨Z847,Z3923,Z847,Z847⟩,Z1547,(R u76 Z2258 76),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2464⟩,⟨⟨(R u76 Z501 76),Z3635,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1272,Z4098,Z1272,Z1272⟩,(R u6 Z1921 6),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),Z2121,Z2836⟩,⟨⟨Z894,Z3941,Z894,Z894⟩,Z1572,(R Z2351 u45 45),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3963,Z937,Z937⟩,(R Z1613 u64 64),Z2380⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4051,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z567 76),Z3708,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1328,Z4121,Z1328,Z1328⟩,(R u7 Z1973 7),Z2753⟩,⟨⟨Z749,Z3884,Z749,Z749⟩,Z1505,Z2183,(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z985,Z3983,Z985,Z985⟩,Z1636,Z2414⟩,⟨⟨(R u1 Z386 1),Z3566,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1178,(R Z4068 u45 45),Z1178,Z1178⟩,(R u52 Z1805 52),Z2586⟩,⟨⟨Z618,Z3759,Z618,Z618⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4139 u45 45),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2016,Z2784⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,(R u60 Z2226 60),(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,Z2436⟩,⟨⟨Z457,Z3603,Z457,Z457⟩,⟨Z1213,Z4085,Z1213,Z1213⟩,(R (R Z1874 u5 5) u45 45),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u76 Z1409 76),Z4158,(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2054,Z2809⟩,⟨⟨Z868,Z3927,Z868,Z868⟩,Z1553,(R u76 Z2267 76),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3443,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1089 70),Z4034,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2470⟩,⟨⟨(R u76 Z507 76),Z3645,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1280,Z4103,Z1280,Z1280⟩,Z1926,(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,(R Z2138 u58 58),Z2840⟩,⟨⟨Z900,Z3947,Z900,Z900⟩,Z1579,Z2358,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 Z3252 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z3952,Z919,Z919⟩,Z1586,Z2363⟩,⟨⟨(R u71 Z301 71),Z3471,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),(R Z4039 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,Z2476⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,⟨(R Z1293 u58 58),Z4108,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1946 70),Z2704⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2161,Z2849⟩⟩,⟨⟨⟨Z35,(R Z3315 u124 124),Z35,Z35⟩,⟨Z950,Z3968,Z950,Z950⟩,Z1621,Z2389⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3512,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z576 76),Z3719,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1346 u59 59),Z4126,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2762⟩,⟨⟨Z768,Z3897,Z768,Z768⟩,Z1512,(R Z2195 u59 59),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1001 u116 116),Z3988,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1649 1),Z2420⟩,⟨⟨Z421,Z3574,Z421,Z421⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,Z1829,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3771,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u60 Z1382 60),Z4145,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2033,Z2792⟩,⟨⟨(R u1 Z811 1),Z3916,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,(R u60 Z2237 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4004,Z1057,Z1057⟩,Z1715,Z2446⟩,⟨⟨Z472,Z3614,Z472,Z472⟩,⟨(R u57 Z1229 57),Z4091,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z676 70),Z3829,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1423 u124 124),Z4167,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u57 Z2072 57),Z2820⟩,⟨⟨Z878,Z3932,Z878,Z878⟩,Z1564,Z2340,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3293,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3956,Z925,Z925⟩,Z1590,Z2368⟩,⟨⟨(R u71 Z309 71),Z3483,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),Z4043,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2483⟩,⟨⟨(R u76 Z557 76),Z3686,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4113,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1951 70),Z2719⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R (R Z2168 u105 105) u122 122),Z2856⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z958 52),Z3972,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1627,Z2401⟩,⟨⟨(R u1 Z370 1),Z3522,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4061,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R u52 Z2542 52)⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,⟨Z1354,Z4131,Z1354,Z1354⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨(R u76 Z777 76),Z3902,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1519,(R (R Z2219 u105 105) u123 123),Z2900⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3357,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1013,Z3992,Z1013,Z1013⟩,(R u1 Z1656 1),Z2429⟩,⟨⟨(R Z442 u12 12),Z3579,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1198,Z4078,Z1198,Z1198⟩,Z1838,(R u52 Z2600 52)⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u60 Z1390 60),Z4149,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2040,Z2797⟩,⟨⟨(R u65 Z830 65),Z3920,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R u76 Z2253 76),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R Z2459 u64 64)⟩,⟨⟨(R Z495 u12 12),Z3620,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1235 57),Z4095,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,(R Z1451 u61 61),(R Z2086 u45 45),Z2829⟩,⟨⟨Z886,Z3938,Z886,Z886⟩,Z1569,Z2345,(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z3960,Z931,Z931⟩,(R Z1609 u64 64),Z2374⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4048,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2487⟩,⟨⟨(R u76 Z564 76),Z3701,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1321 u122 122),Z4117,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2174,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3324,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z3978,Z979,Z979⟩,Z1633,Z2410⟩,⟨⟨(R u1 Z379 1),Z3548,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4065,Z1163,Z1163⟩,Z1799,(R u52 Z2553 52)⟩,⟨⟨Z612,Z3754,Z612,Z612⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4135 u45 45),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2781⟩,⟨⟨Z789,Z3908,Z789,Z789⟩,Z1525,Z2223,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2433⟩,⟨⟨(R u76 Z451 76),Z3596,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1207,Z4082,Z1207,Z1207⟩,(R Z1849 u116 116),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3803,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1404 76),Z4154,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2048,Z2804⟩,⟨⟨Z854,Z3924,Z854,Z854⟩,Z1549,Z2260,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2465⟩,⟨⟨(R u76 Z503 76),Z3641,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1274,Z4100,Z1274,Z1274⟩,(R u6 Z1923 6),(R u52 Z2660 52)⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1475 u89 89),Z2124,Z2837⟩,⟨⟨Z895,Z3942,Z895,Z895⟩,Z1573,(R Z2354 u45 45),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3310,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3964,Z939,Z939⟩,Z1615,Z2381⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z568 76),Z3710,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1334,Z4122,Z1334,Z1334⟩,(R u7 Z1976 7),Z2754⟩,⟨⟨Z755,Z3885,Z755,Z755⟩,Z1508,Z2188,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z991,Z3984,Z991,Z991⟩,Z1637,Z2415⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1181,Z4069,Z1181,Z1181⟩,(R u52 Z1819 52),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z619,Z3760,Z619,Z619⟩,⟨Z1375,Z4140,Z1375,Z1375⟩,Z2019,Z2785⟩,⟨⟨(R u1 Z802 1),Z3912,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1531,Z2228,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,Z2437⟩,⟨⟨(R u76 Z459 76),Z3606,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1220 57),Z4086,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1412,Z4160,Z1412,Z1412⟩,Z2059,Z2811⟩,⟨⟨Z872,Z3928,Z872,Z872⟩,Z1555,(R Z2270 u124 124),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z4035,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,Z2471⟩,⟨⟨(R u76 Z510 76),Z3651,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1281,(R Z4104 u45 45),Z1281,Z1281⟩,(R u70 Z1935 70),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R u7 Z703 7),Z3863,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,(R Z2140 u58 58),Z2841⟩,⟨⟨Z903,Z3948,Z903,Z903⟩,Z1582,Z2359,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u125 Z3253 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z3953,Z921,Z921⟩,Z1587,Z2365⟩,⟨⟨(R u71 Z302 71),Z3472,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z4040,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,Z2477⟩,⟨⟨Z526,Z3663,Z526,Z526⟩,⟨(R Z1294 u58 58),Z4109,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1947 70),Z2706⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R (R Z2164 u105 105) u122 122),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3969,Z951,Z951⟩,Z1622,Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3517,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z577 76),Z3721,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1347 u59 59),Z4127,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨(R u76 Z771 76),Z3899,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1513,Z2201,Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1002 u116 116),Z3989,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1650 1),Z2421⟩,⟨⟨Z427,Z3575,Z427,Z427⟩,⟨Z1191,Z4075,Z1191,Z1191⟩,Z1830,Z2594⟩,⟨⟨(R u6 Z638 6),Z3773,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u60 Z1384 60),Z4146,(R u60 Z1384 60),(R u60 Z1384 60)⟩,Z2034,Z2793⟩,⟨⟨Z814,Z3917,Z814,Z814⟩,Z1540,(R u60 Z2240 60),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3412,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4005,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1716,Z2448⟩,⟨⟨Z474,Z3615,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4092,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1905,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R u57 Z2074 57),Z2821⟩,⟨⟨Z880,Z3935,Z880,Z880⟩,Z1565,Z2341,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3957,Z926,Z926⟩,Z1593,Z2369⟩,⟨⟨(R u71 Z310 71),Z3485,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2484⟩,⟨⟨(R u76 Z558 76),Z3689,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4114 u45 45),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1952,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R Z2169 u122 122),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z964 52),Z3975,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1628,(R Z2404 u45 45)⟩,⟨⟨(R u1 Z373 1),Z3524,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4062,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,(R u52 Z2545 52)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3746,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1356,(R Z4132 u45 45),Z1356,Z1356⟩,(R u71 Z2000 71),Z2771⟩,⟨⟨(R u76 Z778 76),Z3905,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1520,(R (R Z2220 u105 105) u123 123),Z2901⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z1017,Z3993,Z1017,Z1017⟩,(R u1 Z1658 1),Z2430⟩,⟨⟨(R Z443 u12 12),Z3589,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,(R Z1846 u116 116),(R u52 Z2601 52)⟩,⟨⟨(R u6 Z647 6),Z3786,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u60 Z1393 60),Z4151,(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2042,Z2800⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3921 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1545,Z2254,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4011,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R Z2460 u64 64)⟩,⟨⟨(R Z496 u12 12),Z3632,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1269,Z4096,Z1269,Z1269⟩,(R u6 Z1918 6),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u7 Z688 7),Z3840,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1452 u61 61),Z2117,Z2833⟩,⟨⟨Z889,Z3939,Z889,Z889⟩,Z1570,Z2346,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R Z3961 u45 45),Z933,Z933⟩,(R Z1610 u64 64),Z2377⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z565 76),Z3703,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1322,Z4118,Z1322,Z1322⟩,(R u7 Z1968 7),(R u125 Z2728 125)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,Z1500,Z2177,(R u52 Z2865 52)⟩⟩,⟨⟨⟨Z88,Z3325,Z88,Z88⟩,⟨Z980,Z3981,Z980,Z980⟩,Z1634,Z2412⟩,⟨⟨(R u1 Z382 1),Z3563,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1168,Z4066,Z1168,Z1168⟩,Z1800,(R u52 Z2554 52)⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4136 u45 45),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2011,Z2782⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,Z1526,Z2224,Z2909⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3378,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1043,(R Z3997 u45 45),Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),Z2434⟩,⟨⟨Z453,Z3598,Z453,Z453⟩,⟨Z1210,Z4083,Z1210,Z1210⟩,(R Z1850 u116 116),Z2639⟩,⟨⟨(R u6 Z653 6),Z3806,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1406,Z4156,Z1406,Z1406⟩,Z2049,Z2806⟩,⟨⟨Z856,Z3925,Z856,Z856⟩,Z1550,(R u76 Z2262 76),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3428,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4032,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2467⟩,⟨⟨(R u76 Z504 76),Z3642,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1275,Z4101,Z1275,Z1275⟩,(R u6 Z1924 6),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2130,Z2838⟩,⟨⟨Z896,Z3945,Z896,Z896⟩,Z1576,Z2356,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3311 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3965,Z942,Z942⟩,Z1616,Z2382⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4053,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z569 76),Z3713,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1339,(R Z4123 u45 45),Z1339,Z1339⟩,(R u7 Z1977 7),Z2755⟩,⟨⟨(R Z760 u12 12),Z3886,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1509,(R Z2191 u59 59),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3985,Z998,Z998⟩,Z1638,Z2416⟩,⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1184,Z4070,Z1184,Z1184⟩,Z1821,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z622,Z3762,Z622,Z622⟩,⟨Z1376,Z4141,Z1376,Z1376⟩,Z2022,Z2786⟩,⟨⟨(R u1 Z804 1),Z3913,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,(R u60 Z2229 60),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),Z4001,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1704,Z2439⟩,⟨⟨(R u76 Z460 76),Z3610,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3824,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1413 76),Z4161,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2060,Z2814⟩,⟨⟨Z873,Z3929,Z873,Z873⟩,Z1561,(R u125 Z2305 125),Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1097 70),Z4036,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2472⟩,⟨⟨Z512,Z3652,Z512,Z512⟩,⟨Z1286,Z4105,Z1286,Z1286⟩,(R u70 Z1938 70),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,(R Z2141 u58 58),Z2843⟩,⟨⟨Z907,Z3949,Z907,Z907⟩,Z1583,Z2360,(R u125 Z3240 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2390666 ok2390666)
