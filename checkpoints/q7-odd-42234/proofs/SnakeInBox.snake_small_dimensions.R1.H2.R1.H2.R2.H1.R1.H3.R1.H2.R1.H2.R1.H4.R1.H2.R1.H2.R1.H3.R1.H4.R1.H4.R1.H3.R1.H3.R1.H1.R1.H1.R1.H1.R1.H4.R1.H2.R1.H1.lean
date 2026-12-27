import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7852433461) (lf 548869) (lf 548869)) (node (lf 56628003266595) (lf 109962437656616) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372719) (lf 136903762043093)) (node (node (lf 1433759) (lf 141303956250817) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 138551887888456) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 122609909481630)) (node (node (lf 6715326495144419672198) (lf 3260777) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4279914871868140847124) (lf 120410416455883) (lf 108807751488355205353373736)) (node (node (lf 6375612447) (lf 14630838362) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 1080978823225868432) (lf 7584211051))) (node (node (node (lf 73733) (lf 4464643554372395663416) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 119858847760436) (lf 57727649128487) (lf 57727649128487)) (lf 292766964886405152) (lf 14832853195)) (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 106993846205060452603936802)) (node (node (lf 84122774184073) (lf 12080685108) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091735) (lf 7315628109) (lf 1925227)) (node (node (lf 35736342732825) (lf 11275477032) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504349) (lf 4280059004650550493204) (lf 131957436039342))) (node (node (node (lf 40134926082057) (lf 1925339) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 131953610063926) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 40136939708425) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 15301910628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 7449747535) (lf 68726792478765)) (node (node (lf 11476967587) (lf 14630920282) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 4353854988144777674774) (lf 141303419347153))) (node (node (node (lf 1417349) (lf 16980484285) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734143692867) (lf 778331)) (node (node (lf 30238650343447) (lf 3277119) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 119311039013061) (lf 66528037642343)) (node (node (lf 6241394717) (lf 11275395112) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 16040845519) (lf 130307900350637)) (node (node (lf 125906229436579) (lf 102264782405656) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 8120901719) (lf 974947)))) (node (node (node (node (lf 9518817198302440767492) (lf 8121147447) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 125355600674856) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327662) (lf 136903762043033)) (node (node (lf 1187857) (lf 141303889133760) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 14227914836) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 51683221241888)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524836) (lf 129206509461699) (lf 136904835899593)) (node (node (lf 10805829787) (lf 1106022) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 5704933395) (lf 7584211023))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 131953475846196) (lf 57727112224777) (lf 57727112224777)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 98531217821735768159698950) (lf 59930162274341)) (node (node (lf 119307817394327) (lf 12483338298) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168982) (lf 15906480331) (lf 495455339820105770)) (node (node (lf 87045020344130017658339344) (lf 12215001142) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977645) (lf 121510330671253) (lf 508967238281003088))) (node (node (node (lf 6198790635083801870468) (lf 2072701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 109963645616186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 3837319128084159971396) (lf 61029942616135)) (node (node (lf 10404368998033204142098) (lf 15704563818) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 6375989319) (lf 68727060930637)) (node (node (lf 29139809902627) (lf 1187942) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 122609976533143) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 141304224522429) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 46734412161093) (lf 778319)) (node (node (lf 47832447049751) (lf 3227973) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 8560262142083443769540) (lf 66527500754985)) (node (node (lf 3394471143134332141588) (lf 12214919222) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 136902151184567) (lf 7583965263) (lf 132507057823949)) (node (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (lf 4362592311) (lf 66526426882073) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 7986798679) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 136350717116456) (lf 783718705347707014) (lf 783718705347707014)) (lf 860289795624386718) (lf 136903761928345)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 8412670172896167501956) (lf 6913040483)) (node (node (lf 31337759301641) (lf 1187845) (lf 31337759301641) (lf 31337759301641)) (lf 846777897163456660) (lf 5167996997) (lf 136905372803241)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 6107586627) (lf 7449960527))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 3837174995301750308872) (lf 105565330604086) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744817) (lf 6241869853)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 118211393151171) (lf 4280113054993776934948)) (node (node (lf 101715631349909) (lf 13422862408) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 14832738501) (lf 1941613)) (node (node (lf 106113677893785) (lf 12886089792) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 120960574849172) (lf 508966138500743216))) (node (node (node (lf 368657) (lf 68727262249052) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 3837319128084159954952) (lf 4353900032388126785574)) (node (node (lf 120407060603027) (lf 16644087928) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 55528357437477) (lf 16107315312) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 999917878962077846) (lf 8892402629997261095088))) (node (node (node (lf 647185) (lf 7919747134) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 116561655005256) (lf 7315365933) (lf 7315365933)) (lf 97926681079912863791333380) (lf 6376087583)) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 14832345243) (lf 12886007872) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 101553901283135817486237712) (lf 139104127590605)) (node (node (lf 8412526040113556504708) (lf 128653061865496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341807) (lf 66526426865737) (lf 8121131109)))) (node (node (node (node (lf 1597587) (lf 66527500640313) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 105565196386356) (lf 1384489) (lf 1384489)) (lf 2398355985748246003744) (lf 1117012018828214424)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 7181492323)) (node (node (lf 3246879172297385738248) (lf 10201636888) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353710855362368126998) (lf 6241787981) (lf 1117024664621449384)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 4280059004650550607940) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 119858981978166) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 8389369941)) (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 16107044966) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583311200390) (lf 128108474179749)) (node (node (lf 119309428007061) (lf 14362386518) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136309) (lf 1695823) (lf 68726792478821)) (node (node (lf 2617548835) (lf 14228267092) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 52232641470535) (lf 132507192074417))) (node (node (node (lf 1286289) (lf 17249050861) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 136351925076026) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 1135028616763637916)) (node (node (lf 7822230220957683957892) (lf 3162419) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 128107132035271) (lf 62129454243941)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 14966972619) (lf 132507057873101)) (node (node (lf 99517145063587) (lf 16912621692) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697948) (lf 48934106603593) (lf 974965))) (node (node (node (lf 1695889) (lf 64878568783934) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 13422608456) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (lf 4279914871868140961828) (lf 58829979639883) (lf 66528037642313)) (node (node (lf 12684861589) (lf 14228185172) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 5973286937) (lf 8389566549))))) (node (node (node (node (node (lf 155655) (lf 991351) (lf 155655) (lf 155655)) (node (lf 56628540137507) (lf 116559507521576) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 119311441764505)) (node (node (lf 1695903) (lf 141304157634800) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 117661971955796) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 6376104025)) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447573) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 4228112407) (lf 15301640199) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 5839167571) (lf 62129856929839))) (node (node (node (lf 172037) (lf 545000433077911608) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 125356405981236) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421881) (lf 14832853147)) (node (node (lf 3422740499) (lf 3244301) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 14630568026) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 1876069)) (node (node (lf 101715094462613) (lf 12214255621) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 14027432139) (lf 59930565173291)) (node (node (lf 2214830105) (lf 12080021521) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 121510599237829) (lf 131407344681134))) (node (node (node (lf 79791760533807327459983364) (lf 1925307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 136351656640566) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849705) (lf 138554169589866) (lf 132503030849705) (lf 132503030849705)) (lf 57729796874311) (lf 129757741613220)) (node (node (lf 7969822190145161576584) (lf 835589) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 5302214727) (lf 68727060930661)) (node (node (lf 11476983971) (lf 15301640209) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 4353854987594686316566) (lf 141303419347121))) (node (node (node (lf 1679493) (lf 16980353213) (lf 1679493) (lf 1679493)) (node (lf 1053944578930204834) (lf 119859653066816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530236715075) (lf 6376054863)) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 128107132035269) (lf 62129454243913)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 8781650092566125297862) (lf 139104127639757)) (node (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (lf 4362592315) (lf 5973401625) (lf 974931)))) (node (node (node (node (lf 1204357) (lf 974951) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 11275124776) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299327646) (lf 136903762026697)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 51683221176352)) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (lf 103366442524820) (lf 129207314800843) (lf 136904835899561)) (node (node (lf 10805829783) (lf 15704342535) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 6107619411) (lf 7584210991))) (node (node (node (lf 1220741) (lf 141303956054201) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325284) (lf 136351522422836) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691389105) (lf 1810525)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 4280131071041755430980)) (node (node (lf 119307280507017) (lf 12885426181) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 14027432133) (lf 495454789460115498)) (node (node (lf 88521357631641) (lf 12482723857) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977629) (lf 120960776315076) (lf 508967238281003056))) (node (node (node (lf 7379382255801213173892) (lf 68727329366109) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 116560715481146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 3227943) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 3246987285079943315464) (lf 61029942616103)) (node (node (lf 87421711769747) (lf 16107044869) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023605) (lf 7449731143) (lf 68727060930605)) (node (node (lf 55528088969251) (lf 15704342545) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 122060287959238) (lf 132506789224625))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 131954281152576) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 778271)) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 92484965266054652776169490) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 10805813403) (lf 12482723847) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 5436448841) (lf 132507057823917)) (node (node (lf 6641602578041397330052) (lf 119856968712216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 5973385289) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 7986798647) (lf 1335431) (lf 1335431)) (node (lf 819747502366670982) (lf 138549740404776) (lf 819747502366670982) (lf 819747502366670982)) (lf 1581121) (lf 977398781112287384)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 7181475939)) (node (node (lf 31338296188949) (lf 1089553) (lf 31338296188949) (lf 31338296188949)) (lf 1499191) (lf 6241755211) (lf 132506789159081)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 12685107371) (lf 6107586579) (lf 7449960495))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 109963377180726) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695672361) (lf 136354743648356) (lf 62125695672361) (lf 62125695672361)) (lf 927851487757353094) (lf 4280131071041755185188)) (node (node (lf 119307817394325) (lf 14227767301) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558581) (lf 15906480325) (lf 62129722712165)) (node (node (lf 725166411895472272) (lf 13422362641) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810925) (lf 990910679573102740) (lf 132507192107241))) (node (node (node (lf 630801) (lf 68727262249020) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 12483084346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570601027) (lf 1135028616763703500)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 119310502125765) (lf 4353927054535982366758)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 14966989007) (lf 110016824881924623227781164)) (node (node (lf 55528894308389) (lf 16643981329) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 122060220711062) (lf 9445818464107209818288))) (node (node (node (lf 9961593105864873607174) (lf 7919616062) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 97926681115943859833552900) (lf 6376054863)) (node (node (lf 100615985504407) (lf 3293515) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834789) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 10805813397) (lf 13422362631) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 114912858317001) (lf 139104127590573)) (node (node (lf 8412526040113757855876) (lf 131951596797976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341791) (lf 48933972287513) (lf 8121131093)))) (node (node (node (node (lf 1597603) (lf 545000433883349080) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666533936) (lf 1794139)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 6913024067)) (node (node (lf 3246879176145877778440) (lf 11274616837) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4353683833214512447510) (lf 7315529805) (lf 1080992018976014504)) (node (node (lf 14966841503) (lf 10200743953) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 3394597273064513765396) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 2072811) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 125356540198966) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728433) (lf 6241820701)) (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 16643981414) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 14630469637) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558569) (lf 5436465227) (lf 59930565189709)) (node (node (lf 2886000675) (lf 14362001425) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 4353854988144777773126) (lf 141303419347177))) (node (node (node (lf 1417361) (lf 17249050845) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 138550948364346) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 1135028616360984732)) (node (node (lf 1237015) (lf 3211577) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 128107668906183) (lf 66527500755045)) (node (node (lf 1286173) (lf 10200743943) (lf 1286173) (lf 1286173)) (lf 94300641436780481776779288) (lf 16040714443) (lf 132507057873069)) (node (node (lf 125905424130211) (lf 92369177608216) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 66526426882133) (lf 958563))) (node (node (node (lf 1302663) (lf 141304224751857) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 122610177982670)) (node (node (lf 118208171532435) (lf 3342673) (lf 118208171532435) (lf 118208171532435)) (lf 4279914871868140961812) (lf 12175256455500821782594) (lf 66528037642281)) (node (node (lf 14832345237) (lf 14362001415) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 941365585509941392) (lf 9298226494919463764140)) (node (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 8120901657) (lf 8389566517))))) (node (node (node (node (node (lf 548883) (lf 8121147495) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 136903762043081)) (node (node (lf 1695919) (lf 141304157634752) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 119860995244116) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 6376103969)) (node (node (lf 7896026205551422750854) (lf 3342701) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101716973625493) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 6375596055) (lf 15301927012) (lf 6375596055) (lf 6375596055)) (lf 7084382990303170461848) (lf 6107603027) (lf 7584211047))) (node (node (node (lf 303109) (lf 544999333566283832) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 12080431156) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421873) (lf 14967070923)) (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 59930430971973)) (node (node (lf 119307280507029) (lf 12214902838) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 13758980293) (lf 61030076604459)) (node (node (lf 4362346525) (lf 12080783412) (lf 4362346525) (lf 4362346525)) (lf 68723570860077) (lf 121510599237781) (lf 1974385))) (node (node (node (lf 79791760605864921497911300) (lf 1794235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 138550679928886) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545760) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 57729796874309) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 1089638) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 6375989323) (lf 62129722662989)) (node (node (lf 93469629776035) (lf 15302008932) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 122610110881943) (lf 132507057660081))) (node (node (node (lf 1417373) (lf 141304224653533) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 125357211287616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412128323) (lf 778327)) (node (node (lf 47832447000599) (lf 3178821) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 6241361941) (lf 12080701492) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 1712209) (lf 139104127639725)) (node (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 66526426882121) (lf 974899)))) (node (node (node (node (lf 1335429) (lf 974935) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (lf 864796144299262110) (lf 119311307448473)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 51682952740896)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (lf 101167217803412) (lf 129207314768067) (lf 128108474212521)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 279256166205636650) (lf 5839151171) (lf 7449960551))) (node (node (node (lf 1351813) (lf 136904835801273) (lf 1351813) (lf 1351813)) (node (lf 3837174991453258285064) (lf 138550545711156) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691389089) (lf 6241869909)) (node (node (lf 84672462880915) (lf 3211535) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 15301656676) (lf 1450033) (lf 1450033)) (lf 118210990497987) (lf 4280131071041755430948)) (node (node (lf 119309428007063) (lf 12885991488) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 14832771277) (lf 15906726091)) (node (node (lf 106113677910173) (lf 12483436602) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 120960776315028) (lf 508967238280806448))) (node (node (node (lf 7379454313395251101828) (lf 68727329366077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 117660227125306) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 3162411) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 3837319124235667931144) (lf 4353927054535982596166)) (node (node (lf 120407194837147) (lf 16107217008) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 7449862223) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 15704662122) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 122060287959190) (lf 9445818464107210014928))) (node (node (node (lf 253969) (lf 7449862207) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 136352327729216) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 6376087639)) (node (node (lf 84023517438318590189256710) (lf 3162439) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 8560226109437932765320) (lf 66528037642341)) (node (node (lf 10537361557) (lf 12483354682) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 7583965261) (lf 139104396091597)) (node (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592287) (lf 8120901717) (lf 531488534281470002)))) (node (node (node (node (lf 1597575) (lf 7986667575) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 100067638165556) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356260921) (lf 1117012018962530456)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 43435608825923) (lf 6778806339)) (node (node (lf 3246771085906328846344) (lf 1187973) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 34638441930791) (lf 7315497035) (lf 136904835670185)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 1744981) (lf 7449927759))) (node (node (node (lf 319495) (lf 136904768684216) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 116560447045686) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 138553766936676) (lf 62126769446957) (lf 62126769446957)) (lf 963880284776317062) (lf 130307766132933)) (node (node (lf 101715094446217) (lf 14228168788) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813353) (lf 15906611405) (lf 68727060930667)) (node (node (lf 864779649745649808) (lf 13422960712) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570810909) (lf 1761367) (lf 141303419363565))) (node (node (node (lf 630813) (lf 68727262117948) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 6641530511650192507012) (lf 3211569) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497287824) (lf 128106595147973) (lf 4353927053985891008550)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 16040730831) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 16644186232) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 1777753) (lf 9445818464106941382832))) (node (node (node (lf 1302673) (lf 7382745150) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 6376054815)) (node (node (lf 118208171548823) (lf 3342667) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286613) (lf 1663051) (lf 66527500738601)) (node (node (lf 12684894365) (lf 13422878792) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 132505178595533) (lf 9298240007368016167116)) (node (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 66526426865689) (lf 8121131061)))) (node (node (node (node (lf 873787397950718084) (lf 545000433883349048) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174565) (lf 116560312827956) (lf 31338833174565) (lf 31338833174565)) (lf 292768064666533920) (lf 52233044189259)) (node (node (lf 1812111379) (lf 3326217) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 6913024035)) (node (node (lf 3246879176145877762056) (lf 11275378728) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4353710855362368028694) (lf 6241755205) (lf 1117020815994978472)) (node (node (lf 1318945) (lf 10201735192) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 4280059004650550607892) (lf 131957436268750))) (node (node (node (lf 1368199) (lf 2072795) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 12214648886) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728417) (lf 8389369933)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 16912449638) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 129757943210180)) (node (node (lf 7969714099905612644488) (lf 14630821978) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 5436465223) (lf 59930565189677)) (node (node (lf 3422871587) (lf 14362484822) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 4353854988144777773078) (lf 132507057856721))) (node (node (node (lf 1679505) (lf 17249050813) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 1826911)) (node (node (lf 30238247673875) (lf 3277113) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 119310502125705) (lf 57731273498697)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 14966972615) (lf 139104127639781)) (node (node (lf 99517413499043) (lf 98966247473176) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 48934106603545) (lf 958547))) (node (node (node (lf 1433735) (lf 141304224751809) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 131954818023496) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 122610177982622)) (node (node (lf 118209782145171) (lf 3318163) (lf 118209782145171) (lf 118209782145171)) (lf 4279896855820162596884) (lf 12175328513094859710530) (lf 62129453998121)) (node (node (lf 14832607389) (lf 14362402902) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 1080978823360118928) (lf 1957999)) (node (node (lf 56628003282983) (lf 102265856147496) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 66526426767385) (lf 7852564565))))) (node (node (node (node (node (lf 548899) (lf 8121147479) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 119858042454056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 119311441666201)) (node (node (lf 927837191354318982) (lf 141304157569216) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 125358553464916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 51683221241936)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 120410416439491) (lf 132506789388457)) (node (node (lf 6375858207) (lf 835591) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433495704) (lf 5704933443) (lf 62129856897071))) (node (node (node (lf 565253) (lf 141303956185305) (lf 565253) (lf 565253)) (node (lf 57728185999397) (lf 128654940913716) (lf 57728185999397) (lf 57728185999397)) (lf 106115691421857) (lf 14967070875)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 98531217785703672605851654) (lf 57731139018789)) (node (node (lf 88520954929289) (lf 12482723845) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168998) (lf 14832738507) (lf 495455339820105802)) (node (node (lf 4362346521) (lf 12214255633) (lf 4362346521) (lf 4362346521)) (lf 68723570860061) (lf 119311307415701) (lf 62129856913489))) (node (node (node (lf 110512261243017) (lf 138554170359994) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 138554572243056) (lf 106114751766697) (lf 106114751766697)) (lf 57730333745221) (lf 61029942616163)) (node (node (lf 50031738724379) (lf 15704342533) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 7449731147) (lf 62129722662957)) (node (node (lf 1351717) (lf 835601) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 119311441649815) (lf 141303419314385))) (node (node (node (lf 1679517) (lf 141304224653501) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 12885737536) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 6376054815)) (node (node (lf 47832446984211) (lf 3195205) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 128106595131529) (lf 66527500755017)) (node (node (lf 6241624093) (lf 12214255623) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 5436465225) (lf 139104396091621)) (node (node (lf 125906229469349) (lf 116558433779736) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 48934106505241) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 974903) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 864796144030826654) (lf 136903762026649)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 50583441113120)) (node (node (lf 48930482233367) (lf 1089543) (lf 48930482233367) (lf 48930482233367)) (lf 103366241058964) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 279256166205636634) (lf 5839151123) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 140754200363224) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750325256) (lf 102266795671606) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744825) (lf 8389369947)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 118211393167559) (lf 3984965149814424109092)) (node (node (lf 88520954912905) (lf 13422362629) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 106113677910169) (lf 12885426193) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311917) (lf 118761551593620) (lf 508967238012370992))) (node (node (node (lf 237585) (lf 68726792364093) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 119859250413626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 3837319128084159971336) (lf 4353927054535982596134)) (node (node (lf 102814874558611) (lf 16643981317) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 14027448523) (lf 68726792429613)) (node (node (lf 29140078370853) (lf 16107044881) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 118761685827734) (lf 9445818464107210014896))) (node (node (node (lf 385041) (lf 7919747166) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 138551351017536) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 6376087631)) (node (node (lf 100615582834835) (lf 3342663) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286643) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 12684861595) (lf 12885426183) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 7583965257) (lf 139104396091565)) (node (node (lf 8412526037914533249156) (lf 10201382936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341815) (lf 5973385241) (lf 8389599349)))) (node (node (node (node (lf 1335443) (lf 2039929) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 102266661453876) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356260897) (lf 1117012018962432152)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 14362132566) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 6778806307)) (node (node (lf 3246879176145877778452) (lf 10200743941) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4353710855362368127014) (lf 5436448837) (lf 1117024664621449416)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 46734814781461) (lf 7449927727))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 117659958689846) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 6241820749)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 15704342630) (lf 62126769446953) (lf 62126769446953)) (lf 963883583378350214) (lf 130307766132901)) (node (node (lf 119307280490633) (lf 14362001413) (lf 119307280490633) (lf 119307280490633)) (lf 31339772813337) (lf 8707854109071898132676) (lf 62129722712109)) (node (node (lf 864779649745617040) (lf 14227767313) (lf 864779649745617040) (lf 864779649745617040)) (lf 95507501207548606221221916) (lf 52232775721031) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 563013732344234044) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 7822122132367603810436) (lf 3309873) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827363070096) (lf 119311039013063) (lf 1908841)) (node (node (lf 837756402579759250) (lf 1187847) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 13893198023) (lf 139104396091627)) (node (node (lf 95119098552483) (lf 16912449553) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 5973401685) (lf 9445818463007429755056))) (node (node (node (lf 1433745) (lf 64878568783934) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 125357748158536) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 118209782161559) (lf 3178833) (lf 118209782161559) (lf 118209782161559)) (lf 2213861519564692815892) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 14832378013) (lf 14227767303) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 132505178595529) (lf 9298240007368016167084)) (node (node (lf 30239321546787) (lf 138548666662936) (lf 30239321546787) (lf 30239321546787)) (lf 4228309023) (lf 8120901705) (lf 8389566565)))) (node (node (node (node (lf 1089541) (lf 545000433883217976) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 117659824472116) (lf 26940786663433) (lf 26940786663433)) (lf 292768064398032928) (lf 14967087323)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 7181459523)) (node (node (lf 88520954929301) (lf 12080021509) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 7315497029) (lf 1117024664621220008)) (node (node (lf 2214846489) (lf 11274616849) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 4280040988602572242964) (lf 131957436268718))) (node (node (node (lf 1630343) (lf 2072763) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 128655075131446) (lf 97318121808009) (lf 97318121808009)) (lf 141300197630113) (lf 8389369885)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645356941328) (lf 131957099724906) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 48933166964805) (lf 129757943210148)) (node (node (lf 7969822190145161576596) (lf 15301640197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023607) (lf 6376005711) (lf 68726792478797)) (node (node (lf 11208532131) (lf 14630469649) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 4353827965996922093590) (lf 132507057856689))) (node (node (node (lf 1286277) (lf 16980484317) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 42336097181763) (lf 6376087639)) (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 128106595147913) (lf 57731273498665)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 16040714439) (lf 130307900350669)) (node (node (lf 125905692565667) (lf 100065759117336) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 5973401673) (lf 958515))) (node (node (node (lf 1695879) (lf 141304224686273) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 136352864600136) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 122610177917086)) (node (node (lf 118209782210711) (lf 3309923) (lf 118209782210711) (lf 118209782210711)) (lf 4279914870218672078868) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 4228128799) (lf 14630469639) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 1080978823360086160) (lf 62129856929895)) (node (node (lf 56628540153895) (lf 105564391079976) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 119311441764553) (lf 7852564533))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33364028ccc99a31754667c7f110062724666c6db1035332e1ef83ef088e0efc4d64cc98f1a1b3a663c35d089533161ac8822998720144e44cc18662207a65fc46b0d5532f62318497099932ee1f08318997303441864cb78e72214a65ac1ff0da132ce2c38589161532c6057830c9913026404b87310e663222657c60b1372160c2ea8099012620b41b184ed1352124c40a85be995b255c4888089016602e45854cab8f461f4a654c6050c0226d423689b8994f1fc434987330dda1aaa0d0c1a1016e045a447c90d111d2c465888072994b039418d4ca38ade1ea2395c2d90631145639587290a2a13ea650c78d07d22c9264fc37904a5327605b82fa9937161464cc62d0b31227e44f8056992f0ce445a4c95872e2152649c3a310a932462c18c8f81761672646c357103d22361a8881e911722344454c8b893e16ea644c7d713a1321e1d68854990b02ec17d4c838e6a2142640c46d0d552c4e07b8b1298ff0f8c43a4c7d8176074c1a682fc98f71a4c63cc7390d5523c648588f087b3115c292848e87af0f6403283d696cf0f3c5b34c778a5e14ac35e4c7586ca0c9a639c7a515a531c60a6862898df14c42444c6d8a62123a62fcc5f18da28043788a7698db1bf43778a0898d72a5436c8a9698d3016c02e80990ef61f5a62fcc5f1561319e36b802d005e24c437b8c658d822502631c34d18c3010408e4c5f94fa1bdc5074c5d98ba29e437b8a0a98bb1b7436f8a0098b720f462cc6611551315e2e684d70ba519360c58197088d192e326864a98ab0f2c1854c5386aa208a628c6030b9d313e1f0841c989b0b342214c4b8fea0d2c5c84c498bc2207a623c1d9188b08241274c43837e0c22620c20b065530fe4028c3d8dce206a61dc6d7103530e625785d0986f1fd445a4c358e621af2619c7f5103930c63be886e985f17544114c2d90122072615c65f0d1130a637f8822984f0fbc5cd4c25928e1ce449f4c238baa207a610c6f51039307e1f48870983b1bec40e4c1b86f620c260cc1f50655305e3048834982b0fa418b4c13901e2382608c3e91735303e2ea8832981b0dec41a4c0b83ce093a604c37b106523861f4887287f301cc1fc88b1120e2382603c1e7180b1c1c35f4c0387c621ca600c49f0d992ffe1a88bfd8fea2fca5fdc35117392fe6401881a97ef079c3838bf58eaa1afa5f9c803103d150629f854096db0dc45b64bf18dc2208a5f7c3b906112fb61b882cd088122d6404881e912b01cc44a88b497d715bc3464be987be2e6a59dc7fb16752f9e1ef887297cb11542594bd790162f5a5f1c36310692f860d3811c97bf1da40354bdd8dd220725edc65d17b3200c4394bd78f2a21ba5eac80b17a71e144374bd183360a942064bcf875a10725e6c3cb06112f2e24286bc97931db43eb4bad8eda2eb25e3c785178b1a443664bc3893e1ace34886d08d5f1abc3ed86b297830fec1944bbf856e08c25dec79710e12eee1528086977318bc3444bb789261b325dac36310652ece1ce841c8a8315044374bb186ea20ca5d7c65d10dd2eb63b7806a97571e144384ba98e1e20ba36ac78d0da92e9e24085aa974b0b8418b4ba38cba21ca5d0c71516b52e7e0118021023916864048b968b37166c3ee85a0918324344604b9d8fea207a5cdc665101a21ca5ccc4ff08b52e5e3f7881e972b1e244374b9387960d742224b91900e207a5c7c3070d852e3633688729717121c0354b898b06167a5c3c36306512e161ce8854970711ec2d54b818ee601aa5bfc37f10612df60e0825e96f7180441a4b798c0220ca5bbc37510612dd6330887296e719742e64b7186ba0ca25b7c6790ba52db6166844a96d70dfc5b4c2cd04a12d9e1e6806a96cb0d7c1954b6390fa20ca5b0c4930b9d2d7e2b784d096bb009401182fc96b70de441a4b5983ce0c225abc62f10a9232e48488ca96ab21f45a9c36910610c0640082fc85ef0bdc3ef830096a321f45a7c36910652d3624284f29697182c4174b49894616ec2a686cc968f0dd45a2c88110612d0e1ae8b3e968317fc2e74b3f8796112a59ec36306552cee16d83a305f12ce616c833505f92cde3fe846d0d612cd634886ac96670f1c0354b318b0a1fb2597c6010b992cb6478890b11c92cae36086bf0a661dac0354b298d821afc2998488964f1fcc40d4b25900621c2581c7fb16052c8e0ff86ce96431ccc3554b1f81d2039c101820515ff2bfc0044b1d815e167258dc0e506312c660ff8316962f03942de4b158d861af438581ea8c97192c0354b138c0e173a588c8ad161f015c448c89111412c363bf86ce9117222c0044b0b8012015c445890b113d1d962ea881a8ec71d943b1806a96131b8440d4b07901e0fbc4384b058e862c0e1d68852960320443664aff80e6223c48688ac95fb22b40394afb867e207257cc2e10fd920961b58142904720943ec882295ef03dc2e74af58dc2201440e4af38fe21bb440e4af1819616ba577c7f3103d2bb60ec830c95d703442d74ae9890a2b9e0f386c095cb28943708a2895c70d2c5184ae194622b7e1aa89fa95bb2a243708a8c95b717842fb8a7295b328cc2f28a3695af2b54518834b14292b5619c833f14312b4e5688ab315761b645624ad195a22ab43708ab095a31b6c3768ab8959f178454a4acd959a17b42f08a82959b2a3c2eb8a9c9597206c3f887f3150d) (ReplayFast.packedGroup 6 0x385440e4e17907a32aa70ac6db0dce27144da85ff1bc1384e4ce80f7135138460f382489aa720146a94e0f900a206a706c6910e863202705c041134138261be84409c0f1dfc4e64e059006356a701c5f7104538062fb881a9bf70264049895900f213c4279847709711d5e04c80970efa1e343e98757139937de36d87f1103935364098d4c995737ec6fb89c10cc220ec42f8cab13a22f544e44d07994626d2655c099012e01dc03c8caa9997025c04a83df1996341c2244dff8f1a2732665c097012a332a6fec2b7084137ee42d8df69bf31b644058bc69a93177c6a44df780b2017432c4de18dae1b9c6f04d379b2a34dc4d44df588520c226f9c3e9063137c63be88709bdf26d424989c90f0a37b637186cc9bd70f7c1934de9970a26b26f3c5fd104537963848b4c9bc71e144e84de1969a26d26efc5f718a52d3604c8093169936e604c80971b7137762ef849f1bb715bc2644dd98df217c45934dd783ce26943fa881a9bab1d9c04c809710f6374e38187d69ba312144da4dcf90063736330886e9b970f8c4384dc98ffa344259fc097012a0dd459f4dc785b60bea6e2c6930d5922be45780729b871be440d4dc187be21e2410c5d5104136fe2c585bc9b7b1df43e94dbb8f1a21ba6dcc7670fa536de1f788729b6b1fc43564db38b16197c2de4db189d626d26d7c7ef190536b64dc8dab8bda207a6d4c09501260dec3078d929b4f036c2e04da58b162c5a6d1c99d01a20dcc0a24da1867e16826cfc1d304593676020822c9b23026404b8d909b371d0c4284d9980ea256409180a70201365e36b883511020dfc4e889a10dca27226cac09501260cc419c8345134a26743018d9381a205126c8c7d71b1f1cc44284d8d80f201d46c5c61f0cfd36261fd89ac9b0f0eb46c2c7fb10a9360e4408d2713613606417883506d2221a6bfc095012603dc6bec36f028535ee3bf8d798d321b326bbc56f0bee1a1a5b0c0db16c135d616c82f89acb02bc6b24d738bf21a3a6b8c4930232036c2e74d6f834e17e43444d6d81960c3a6b5c09501260cc419f83571352267407b8603028535a607b8c509acf17dc40f4d6588ba16ba6b1c0db063935863ff81d31669357e0e986b09abb18246044d5b8bda2c9a6acc80b10dd355e39886aa9aab181441a4d538fe617b45844d518bde349a6a7c0bb05f9353636b87090e2a27144d086911645352e2f58d498ade1a1a6a3c0bb1a8b17cc236859a9a870b643f64d4183a60be269fc2b708351abe0e986ae9a7b1a443f64d3b812a024c69cc0f706ce050a69bc09501260cc41a88d369687025c04a807700ea2d0c20884469a6f267469ac0f7028532363f985f5191934ce02c891501ee03f406b4b43812e02545a14d3180ba016432d4d2f9022322a696c363134934ae0ff89a09a5311742cc4d27834e1a22692c8110b06322a691c09501260cc41ab8d218286267268fc1d305f934762ec8cfc962f205458b4d1b8dae1c0c4e489d103fe346615b822e9a2f124c2754c918bba324268ac5dd10023242689c2b70f55344623685989a1f1df43e84c898e721ab210dc21b139a1a4c356873319122742686c5830b31342e3c0886e9a131a4c39986ac9913086c4e686930d5a273404c809700f201dc3988c89104e32aa683c3691351322639c8c8910f62762682c63910a1340e1bc88309a0327443e88cff8efa32a267ec5830b3933ee3fb86ac99f31b6c4e44cf78b061fb267ac6d719ca2722679c62d0b3933c641f883d135a2704677c3e316e933b6401882099d7025c04986d70dea094c4d04ce787c62e6a672c49f19c31e343664cd18efa31a265bc9d1195f1e04654c80d18d3199443746a78fee32da111c5830c72167210dc9cd19a2275466f821b0d4e1a4c0e38ce11342074c4d289b10baa31a40578ca9137a088c4ce860f0c2226e44da87fd0b061066236859e844726c44d08c69015e32a44de81c70baa0d4c67580db01ca0c244d4839706520f7c0d38353023a088c20c4ca98baa181430489b5133a069c0208353023931a60e3830c8d4f086c4d88cdf19a227541988ce5134a0de41b189a113521a9c4d683e105c20c5c0ff89c88d4f33444ea89cd19be086c4d88ce5134a0dec4ce836313520de44d0882d1056322419881c70d46025c65489bd01ca33ac057830f078a339c634845d0d4e274465782b719ae26d2675c5d519d3069c08b4ce7939a322434986a3012e0f144ec8c690fee274437886aa995333444ea8cdf043626c467289a506f626741bc89a1105a20ac19881c70d46175404b8605195226d40d386f70082134408e856f015e274418783c518d133964168331038e025c04981d313420db412689a903ea0b6460a421b99a2275410d837f06ea26840e989a48437337c66889d5038e27343498ce11342086c36b86f119ce20c210dc9cd19a2275466f821b10623394673c88113a1339639987810f5221bc2b78665136a18144de421b939a071c3498cd113aa337c67089a103a626943518097012a017402d882708960f2c4ec877b0435338e1ef8870843733444ea882719be273404c809700f201dc10d8cab13a1086e4e4873913421a4c3bf86cf04361eaa670c0970126092412981f50dae1c444e88b0d1391337e40589c899bb0e5c66dc3630611336615b8cd78ade1ec266ac09701260db41294cd38fe2)) (q (ReplayFast.packedGroup 6 0x3c2e1da88549e13214c42883b5076618f402b4f07852e0a5418b4f0587ee3c0e33588729e0302dc1da82fa914f015c47e88a69dff19b477ec58b0b753bee39a88529df318bc5424ef78f9e14bc3ea4ef5831e112276cc2d9102a039476c4ef38c1220ca778c6611a153bbe38588349ddb1a44543488f911e0022775c62f19053ba615c889180ae224446a48e9921223a2773c0af05f5239e47c890d11cd3b9638a88309dc71c5441bc611106d3b860e081f09dbf011c09d4edd8aca124c2784edb8f0a31a276cc33706353b5e31788509dab1104769c39710a53b462ea88349d9f14a43bc4ecd8e2a181441b4ecb8cc236ea764c4ad0b9d3b1e38a88349d8b11e435e4ebd8cba172a75dc45d0d613ae60c4816b03653a962f28c3c9c1f2b3440d423786ca26e45448e0f151e08dc75d86d71d4a3afc41b8a870dba1b645388a8d0c220b3475e4ea59d722a0c5448e0f1d4a2a3a75dceb915060d947078a8f15123a9475f8ebb151a3b0e38888309d7f1c2c4184ebb86ca0c9c0fa8ebb151108de1b28bc103163ae454183651c1e2a3c1938a891d4a112411b88309d4b202c7524eb986ca383c5478a891d6e29c475c86d70dc62d145464eb993720d945e080f7064e07d45448e0f151e03fc75b8a711d723afc418888110fa2a3454888431d833a345454ebf904e08dc75ec449088605d40d94eb99d7220d275dcea7150d3ae63858711150e3a9c5464eb78e2a355275ac715106d383e1b28bc1102e383c56680f70bf6279a758c50908b53abe2c58a849c1f0d94757832715122014105820d178225e44dc89351c1e1b5c56e86db0dce2a1c5388eb1143a2fec4f380ef008e3a1c00e8087095611e42bb84ec9d6712ac23c84ee9d630d947564eaf8fe21fd45438a1d1d5b079c5f74eab80d63aa624186bc97bf0ee422047778ed62f7a3bac77500d21dda476c90b11d93a9e348880b0f0a1b3a752c881151a31a43c28a889d471bc46894ea1960e21c474fc3e314613a76407880d146d3a6e4038809146d3a664068a969d2f1f743ec8e948817065c0cd8b2e8813102c04084089d2b03942f385be9d271944327806a8a7b198c346853d0b753a4621b8429064d0f56033806907a93a3e0cd840c9d1b15bc3bf86e30e6a1ea2745c5d71a1937de4028df69d130c34184817901ad3a1e20180f306513a1640986990fd93a0e52a839d14d12ca65948e81805e1b0273fc52f0af539f63488c809cf71a643674e7985c20f8418b4e778e22340a73ac4bf097a1a1a739c46d14e939c60ed86be9cdf18b4736c7fd0b3139ae1708e6990262c62733c46d1ccb01042664bbb807a2eea731c8130fd93986015802f0b5d397e2f585851a2139763028ba89cb71c0c3624e5985b60b645174e5790021ffc5434e558c0216b2729c995010d39462c587ec9c9f1a443498ab69c9b205457c4e4b83a61ab2455c90b1155392616d87ec9c8f115c2874e459552182c53a4e43893e197c6c14e41805600bc2d84e3f8bb62c9a71ec7f1103538e64038d5a9c2f01cc07588b1120e22fa6f6c2db05f1364606d85be9b0720442dd4d3183fe1b4a67ac7470d59042e655883d0215334643e8b3f1349042e08589d1195634c44ec8bb3139218ac66885d50c1e267467a86d70e0627143fb8841043533d64ec86651b06026404b87d71b2237b43fb89c499a3042c4e88cab176634c467a87031392204404c80971bda33443e84ded90221d544e6878d18d133d62da8de5136a27244088099012e01dc02d807900ba27143488841139a1dec3d18cf50fa137963878dfa8d370adc3d8410b9956272470b89c9176637944da849f0c5634c471c85b50d36042a6f2cbb3139227646988e391bda16d434d8e33138a1a443a18de51b62389622e86aa9bcb27243488bb31a6238e42da8b010d37272436b86e31bf626d2085c81112ae0254049808912221b4c36687e70d361a444e28de5136a177c2b78d49021616fc331899d01b62c7c71281429b6302640498493093e36c271dc6d90d5537b640887db0fee27146f289b5093e37b271cccab1a622ecc4e488110c1626d424f86e31c721f9c70b86cc9c732724698860b136a1b8c5d9849f0ade183c4ce85d5102218ac085c4cf0b7e042c3474e178efe385a71bc6bd0b06175c6944e358cca3522719c60b1bc938c63fc8d9a9c5f1ff46404e2d8bc6349a715c6651a1538a63fc88509c4f34a435e4e2586de26a25d9ccab107a2eca711c77f0e4d38860d3841c9b2b15bc2f5846d099136360e98b3897672ecc6ca89d5137a016402e86010cb52ece3158cab13b22ecc6c689a49c3f1ce44284d8d908a26b45e3c3a31b092ece6558d311b2a27545e38da9133a26a45d983ef108a26b25d9c9a913b236345d98d9791022ec25d9c9a91362069c19e8845176626b26c6c80f10e227443c08e16978f26f46ca89d51956363402c805d0c56196c30085cb178e18044ec8d970fee1fec4e289a5176a0d8c4438e1b8e0620d26cbcd9713b137be422840c9bd31a4436f8d5e9b2f26c44228de8978f337c3008369106622046cb89d1092627245e389c51bca27244e88def0d32385e42089cc9b2b26f402c805d1006385c4ec87ef1b2a386c40d865b1c2a272270ec7ef17e5386e6c685d50b9a03dc2fd899c9c3317542d04d95939226a44ec87ef1006016402e865b1b2a) (ReplayFast.packedGroup 6 0x16bc22a85ce9f7718bc5544fb98aa615742784fb787c20e7420d4fb593fe1bc4535456d929e264c4e98ac513ea1a2434381a3033e15a62b6856916213ece06983c906153ec607285c09f5f3ebc4fd835913bd3ebe1a2834313b53eb651f873914753eae2fb8a009f53063c0d94fa78eee01ac24386c29f4b290c7c48a589f472acc3538ac09f431c1435e4e9b9d36206a7cfc55d0ab2116a7cec03f0076173a7cdc9e11f333e244ef4f978aa615fa7cac1a70d15332634c880b19913e4e7c68e9f1f12202c51e4f9187c60fbc5184e9f90e63e2474f4f8f9f1229046858a3e98f3393c63c4f8d948e304c5174f8b8d261aaa7b9cf73157e1ce45584e81805a3a027c4c80f1b6d3e1e2fc8f858ade01042674f8381021a0233ec02d00560c3233dc67d010619ea7c0c19902053df67be8f7f8bee17ec4f24f7d93ea17e453f4f7b890213aa7b1c47709d53d767b18f5c9ef31bc437d8ab2809b024c0264f778b5e16b4298865902ee0514273804c9eeb3dd44fd833d13b53dd61a9833b13bd3dce39a8743155d3dc62fd89ec9ecf3d7c7b387431edf18bc5504f6593d6039451c498193023d944284f6d9ed619642d54f6b8b5e05ec2d54f6981fa0ca27b3cf5f1ecb214c1d1862f14413d8e2f085fb13d13d862f0895c9e93005c7a44f5f978e21443a18a229ebb2a742f189f49eb7287c2f08a2a9eb3019c0ab498983822622627c33106f60d8c4f98a41034e313a7abc9dd06de28527aac1d316753d4e36c8a0a9ea3177c375849f102216ec2e087e701b61b440fa81ff065a29027a4c0cb1dc30c34185828103d93a9624585aa930326044284e7d85b60d1c6a04e0d87c20cec20d49998c16265638488349323204c4c2498d834e0d4c210498984ea07aa4c2c2e107c20cec58c49818c5e293a4bec5e3162d25e60e88b3492eb201475249718ffa39f24b6c5d71e9125a63fc8e0c92cb176469246d590161b524b0c7ef1e8d00764a6801c92bb24e44b44959926a25924aac92d12c124f6492895c922b25544ac490d92a22432485c949121524264988908920f248448349039232240a480c945120123fe4a088fe91fb247447e48f3925223ca471c93d11c5236648a88d8807300a401c4087805a3b82026c029009901260148048809700a402540438116010a022c08b0089010e0188042808b00c40224015802a021a009c013010d00460088086803b264400e496992fa00724b2c979003925864b8801c92bb25a400e495993320072486c9950039242e4c6801c921325d400e490792ca0072481c95d003924064c4801c91ff261400e48fd92c20072479c96d0039238e4c0801c91b3256400e407d80fa007203dc07b003900fe01f801c807b00f400e40398072007203fc07f003900ee01d801c80af238c02b489d91c62272039c8fd00e5233e47e88f2914b241c4524893920e224a466c907120100264848008917b242445e489b9212226a45bc90d120522ce48688ce9163243445b42eb92160baa454c90b11991a8647f86a085d723641754073916601ca452c8b100e5015e45480569147228c02b4893914a015a004c89300113d3e37086d70dd2283c0f386e714fa3d3624286c09e97204c3694e7d8dba39f268dc33b1a353d263fc8222969320445a44b1f80662c7a706c6e31c192c163fb8b049e031fec7804f05901e3c12786c7fb1e193a5640a8e9496870f2c5a14de58c1637920d0c34903411b5634c86d49e8f200c40e4ee387063b8a753c6d91d4d3d161b38e869ac31b7c6b04c37867230da625c5e1189503b601980ec857b023c15e42bb811e0aea15fc08f057d06a604681a8817f008c05f42b9811e0ae2075c03301d5081e01a8206894b00dc25244a9806e12a2253c037094d11c6013847088e7009c23940438042010a2b8c0910ae1011601080449e871c246aa4ee184ea3b827a0c37517dd3ab61b88eac967f21f459f4e7f813239fa6bfc6091afd2f9601f8be498df00bc6374c6d805e31b22bfc0990afd12e601f84b8896b00fc25a44b7807e12da259c03f09651236017848c809b00e40264581813216022bdc0990af515f604c857c81ab00ac06a40d78056035a06cc02b01b10b4604b82d0859f025c16742d5812e0b5216bc09705ad06de04a81b6809300e4024404b8072012a0d9c0950365040601d8100820700ec0814215807a0852082c03b02091226017848885a7025c16941f3805a07ca0dac0950369084e01e8212842f00f410b4211807a0842247c02f091d122e017848a892300bc24841f1805a07c20f6c02d03d907be01681ee83d700b40f54eb9812a3ae2723c5251c8d0f6601783d89e7f17a458b4f3d8ebe1afa79dc1a70692107279cc04702853cde376881a9e6b127c790c66d0b16360a761c37f1d8508de11b83fb146a203c1ef8f2110e13cce0d8844a9e6315842a987d48aab1f3c2aa87d69e5f1fd457a4f2d8bf6208a795cb9b15053ca61bf88811d7d3c9e02381449e4719b44374237846e28d44078f229e4b0dfc75f4f239e4221146e68a849e1317ec5fd48ad82d61112450cf0d0f2201cc456890d11423c243a0873f00ad3c864218f1f95163c763c68a889e3717ec40f4f1988f2116a78bc4830d893c562c58a828eb71d643ad806a915722ac039427984f2097a789c49f1af13c462b2868c9e1f06743474f0d8c7e))) (q (q (ReplayFast.packedGroup 6 0x3c764378f1d10762a2a840c5870b12222a83fc63720ad3f563048fd4a0fb1c0c4f94f999066400483e83811f3141f67c48a30a0f7352c4f950778ade17e434350759426281c330883b20ea283281ec5ef191d404632e80db165d322e6458ecb945a2884765903c9fdb300c50c45938b260022765c6611fed322e6458c491d9641dc7f69011156a20ec5575011869e30827f6cfed156a2a8433090109fdb3fb43308aab20f320ec5525069a0d229ba7f6ce7d1f123fb45648a6f148a18045a74feda01239f4300883310e63fb41b49050a0ef3b2c7f98a12a03f300c4ff4ecba03e3b2c50350759b76282a765cecb141541ce7e1881ca03f322c624901f15562ad433090730dae1bd48368ac8a0e739f4537905d159241a6300883306d2400a80fd069203e19743308aa115521a4c300906d0b961b5c2498ce1154541c62b787810f51407e834901f0dae41b4559906f8dbe2aea836c601105d407e834901103a63424437878d203e2aec72e8ab8a03f39f4437878d0f22074c390901ea0d7271c4c38b10a03f41b4437877d10e60fc41f98f8905b637b417e839f015e41ac3008e551cc216bc41986510c9e042c749848b08aa3ef42e581990cfe154c80f8bad0fa60b2c533506b9326274c53f906b00e6010446b82bd046141b61988335069a2de4835ca6d148627d430180f720b6173c2ae8f450cfd41a682e86f520cf1ba455650658dfe29da831c5f920c3010482fc1a7023541761a7881ca0b7180c6bcc0f70b99322e6458d790cc2281c5108aa9069e2f74551505983521a3a827c1fd03f22bfa81bc6030b55322e6bc8c8b145a405e5098ac91b730d3c5ee8abc991740dc80b887310de322c1f1877d0f1a1d9c6dc87cd0f9e41441658e81209d405e80b9036a0af15ac34350178dae21bc645878d0e0a405c7009026a0a320ec5345037980640dc82850558d821af414181eaa0a731dc2bd505190de1df44a289c914ce322c3b387cd0f9e0b2c827ce9318ee413a81bd037202e17dc645870514f1413e5b3886aa09b0d9c825c0f7065135e66248601105e1c0c6bc90499556411e5638abd208b19845e95023856e26326bcc601105e1c0c36b90230cba172c2498661154e2a8c3c2883b1af22a92821c1ff1991408e300882f0e06322a80cd0070ade4064520500794ba0da45194fe9957e15bc53d4fdf8e0640ac2b78ab8991721bc8118d0b0f1a2ae2624cfbf1fd231247ef8a91155628b454f8a130bae21cc7c483e3148a29bc6458fc11591322e6458b529fc321cc7c483e3148a2d4c5374fdfa00e2b347f08fbf10763fec7df9007159a20ec7ef8dbb141a2b041a78b90a0831594343503d9076289a81bc6d7206e36ec41d881b158140de36b881b1575401e7df90071f7e40dc81e503f88ba071c360503d90763efc81e8dbb1f1228fc5a98ce714d140f67df88731f120f8c51e8b5314cd40de3849039206d40ee2c185baa073175c2ef8a70a06f1c0c6458aa717a62a8a645c58b0e121c0c64585bb093e2f4c53e4c8b8e062a248158ab90c5a352a624cfe91f7e31246458a9f206a400c5a98ce714dd40d63819033958e3fd65e98abc99173efc1c58c8b1442287c7fa85d50bbe178c50d89dd0e1220e41c0836f1f253fd62c58ff520662d4c7c48a14a0671c245128d2f14353e6e38186be99173efc6458f9b200d40c61f78b18a05f1c24417502d856e0d1c20d502b8e1229e2814c3811071322e7df8c8b200d409619a8b189917322c802500b87de0c62645cce72016322a80fcf8f20330da4535500ba0161a644a289c914ce342c55c87670e061af4243882f16ce168c4354c8b8b16409480f87030ece1af4242847f203212d4645902914ba29a424287090eba1af2814d0270c1638cc2428709107213bc1c08048a04f20ec53d502590de1e1480c5023a0321e1480fc83b157d406641d8ab698933fa480c8a2d15922a7c6248a12a03340644fc8a2b1eb6407a810cfc5103d407e80f8a290df62fe280fd01b0ece1af42428a1b0dfe2fe280dc6d717f140667df90071f7e406c80c883b141a1a6450550199f7e406280ec47f08b5406e16d90191ca2281a80cd01718930d3c624501790de402480ac78d15753fa67df8fe920222ad2809c2af0f5d4046437883b201f2abc3c68aaca01b0fcc1f88b10a0170b6c728500990762b027f4cfbf1fd22a7c803c83b153221bc3c68a969fd33fa4555900590762a94437878d1545400e7c48a449f3717542f188731f360f8c8004f9b87163e347f88f9aa00320cc1b4836f13c53ffe3078ffd86de20ca7f4cfe9145a20ec7fdcff7144d3fe606d83289fef21bc3c68a249feb339c50c4ff3907628327f8c60f1fa93fa616d858b0fda1a447f48abc9fdf15bc2674fed87de20ec51f4feb812202343464fe99076393a7f3c6930fd93f9654a865f15413f8e4e080150022004c4714fe1953a28147e08a1e9fbf2aec7e08a0a9fbb203454a4fdb90163a627ecc3f11c2d3f5e45e88ae9fab0e044194fd38352224c4644fd18c6e11bc2cc4fcf950a197c5414fcd92b6266c7e489ea9f9723140d44fc98b0a18b434386890a82229446481a902ba16727e3c3971bd93f167e28355069627e27e2c9ff069e28627e1cfc306860d3c50a4fc393f20ce44fd4fc1869e207a73ec3991cf93efe330866515253e3674f8f8c9f7b) (ReplayFast.packedGroup 6 0x2a3c4e98993129e2acc88090fb015e16ac53f82ff08ba089c0e78225161e1344887c56715f91c8e32e866520b62a7212bc3e307de125412b85d50e4626bc5a789a68e47125412b85d507c60fbc16d83a305f63d5405787230bc617e488790f98b5a3c063158bc6915302bc72a425787c60fbc12b89af136e269c1b488330c020e464dd86651fd5095e1f183ef07be186c391809d006600c401a896f12ce046c1b4819d089220c415686d7045d02761d182db1e02429c6f68b5d07e20fcc5e3863d013a0e445ae8f010c7a227c45586691152072487c8256a21f28d452f8a87150629c41b48f428e47186c391510d8c02183c4f4510b8cd231242a0863d1fa61a32391c3a31bda072416d82fb214e2d741f883f3178e3c34429863d013a227c44988a9117202fc05087ed07221c8c12b510990822a2a883c96f12ee3fc44ad5105946a279c87a8a82a207121436250e581ee0502350c36721c912561f883f305b60e8c5e38f0d0c5618f48348b5d1bda429c17d8f550392229c44980af117212542ea8683220217ec05f800501421fb400186a0a20316b454746a192c21ba435090f9914221ba24ad06905b62d74853889311720e8c17d80af161e3d541f883f3172e2a3c4c98ab315fa19a42d685b108ba121453f856721fe02c402090f9092a132a87fca8f017e27d4050809b0c0616f454e50698746274c4db906913862e5c2ea85f721f626ca87ec5e1172143ee24285aaa1f337b485381c9161543de23f85aa813b0b6c85382fb112602744618148852321c416d83a305220e3287ac6091af143ce0e48fcca1e3162405a859ca1df430c17a50ed8a9616ea875c67317ad43a63a7874d1615439e3738a0aa1cb0f7c332904b1539430e31c8bc6a1770d9c8614c498cd242ea232c8ab08ca2bf25fac5ed172d0bd662482f517e9438e3498a26a1c328a486fc7851449437651387811451433e3c088709f8f2e6c50f4bf5907a28b2232c89f08ca223a17acfc7219e284c17a89f717ea436e53790d987c643325fad003159202ec1a682db17ea0bea81ad08b207a3f362c38589111d2fd605d85ef072e3f340e98ab5206a074c55a90d9038e21c455e87850f1a2b1c5fa8ac2a1b31c0c86bcac721a32eac55e503587be0fbc522836916a61114384819d18c62a02801c5ef17f53f660e1825c85eb284c8018331066a0d3c1a38ac914de0bd4522810713ae265c16d8fd510662d4c54f85d50c2219942c18a81206a2ad40e982ff016a16ec2de849b173610661f98fd885eb284c801834f15920cd4522834714de0cc417a8fd510662d4c54f85d50c2219942c18a81206a106455a5003942636ac564900314de0f8c86890d597362a7a868d0c9148a264455e5003942636ac56490d103a62ad47ea8a9f0cca40d45a99002a1a337b45098dab21a22b22869ca4516e70c6443980db16e543461cb8fd5153e199443983810826041c1ef83ef0886111452282ad20022d4c09486d7065a07d411550cf907a3122866c3991e75432e308902ea19318247fe50c78cca427a862d09f1539430e2ca904b15994306045808f046142fe3f38b36a17b0a3414a822a88cb161c23285989faf0b6c17d80b51326274c783c3191e0e3f5c076459783a6207c4c989d315662a7407b85d30b9a124c3038a7f0b2e166422e86c28b2f009465985970ad6132c11484c8a177150434350b9935226746bf89bca16f2a647ea89f0a16b1e1453350b394ca299c381878514d542c65588781155d42be3498a98a15b0e041b489dea15707d466450a992723f5448c50a7873e073c6f650a58c0a13ca851c7ab0f520abc2b450a18e0620c234fc5870d3e1fb284fc5830b79427607289daa1370b6c1d09017817a0bea7e3cc491f8e20f480b5099831e111a84bc015002200f2460c8c11166095c1c8809d029142563b086c2a12701042685091955e42366858ab0a0d3074c6f64fe185f6207c05785d50b593f1e624883d1522284c7e3865d0cca2a7c300906d165e20cc06d8fe1156a1c0c5638abd0f0a21c458383e3148a0da45374fe1906641a416d8e7d14de0da48058a449f8f3f1c7f08ab4a0d30cd41a390689fc321bc7f08703210f2b1c83ac78515793f1e5488a131cfa3f1c19a9069869a29144fb860f20013f1e5098a911cfa29bc8348a9f184e29147f889f706d220cc3058a8100823f8436b8b9b07be074c7e38443055a08c2834ce7d20d13b2e6018a5e989331247654c8b8dd2289263ec781160d31266458c4920ea421c63e508b8c7618dc5875087a0ea0d3c6d59086a1130d3c6d55087a0ea3c761a7881d1de71ba45444c7d98fa2a445558ac90cc221cc7c483e32106291453789f706d23bca63ecf1d0cc219ac3348a85127625fc4df8aa918fa2a848438afd1156422c4f59089211a40f2847c785160d423605d834d0c7618dc44f839f039e0bda844c6610b0e1624844508b8c1220bc419870306de0e045518aa70f0a3a82844c97f1276223c0e48fcca10f0fc4438879320f132ce0e481cf196542162e6900581b6045a7e6c2db1f9931f6330865d05b631f44f5860910661734198836f0702036c51c8f9106313f361a68d4e9e3b3c748024f998176347a78ec87307c60f7c1c58f1d151e3e945369083209a27d278ec87307c60fc41f98f1d21063e642ea86091f99420e31685852079)) (q (ReplayFast.packedGroup 6 0x43bc12b912b86b2258212bca191346258c48f825713b9404e3c590129fef0fcc1f88afc9ecf159c24d84ce9173027417a8eab143a22e47b3912b1fee446a896c5410a96133a83ec9a312c6247c3a7907ca25718ac32e86650d0a1a0c50f8601165e395441980db015e0cc4091811713b925e63a78978a0170b84805511d87c644927b3ceab143a268c4b1891f10aa21445c283a5074e28647b38f8910e628541f983f1221241f65878afd17ae28927b3cb851432199488e8a1f160e18045a78a149173027451582f513f23d9c1ac88b89ecf27745158eab143a268c4b1891f1ece18f431f912b1f1221cc4378a1507be0fcc1f883e314320d9c8258f5b143e41f458783a510a61d0488d512b8cba19943418a1f20b644867e1881e9ecf27745158eab143a268c4b1891f10aa21445c283a5074e28647b38f8910e628541ef83f307e2095e1b38257223f412c7ad50ef8dae1bd437f8a231796286a7b3c9dd13f219743328a1f20b63f0c51286e912c13aae4fc8eab144243bc5158a210cc218e44d18963123e0e2c7c4887310de28541ef83f307e20f8c50c9127130221547b3827122120e9c4ee8b0f0bde312457e4f6786d2268c4b1891f0716260442a8f6704e244241cb83a7145211142218b0f058a06bc57e8539224543be877835917e943be330887307c60fc41f985ed1346258c7e44eab93f244848958341142a3aac51590ef223e21ca895ceab225628541f7863910e221cc88ec85510a20e941d3911ca257277451590ef173621cc50f865d21e93aae890833113f23f147e183591d5627745cd8873143e197407b85cd0c0e286c37f8d5aa253148c2bd4eab87be277431c885510a20e5c3988445088606c42f689a51242206c36b86f50df61bfc5118a2914360b2c755512796a61c0c8705125873a3882890cbf5145643bc8908872a247269400880150026241a890cbf5145618e442a83a7074a21448778871223b19a433589a312c6247c88e8afd161e1cfc88d511f8cd219ac31c8b851432214442a83a7074a268c4b1891f22122c3c57e8871223b1e4c88dc841144d43be1f18a1907de28541b483f107e60f7c31c89a312c6247c42a8851072e0e941d38445033a43bc2f79109161e2bf43348688a2131d343a48a2321fe28a2877c3e3143218e44ee8fd5143e19942eb868884af31244559109118a146c82c409d84ae0bd4773809d069a0cd412b82f521de446c2658a391ffe27aa88dc09d069e0bd412b910a9df318e477c510b9f762f1a04ec25705ea0274773c4cb140d027612b82f5013a132c4df897f1276442a229c8a311d2114a04ed0ef1dce132c04e4fcb9fd6312434488ab02ba3f2a04ec3ef12fe26fc51c8fff013a27aa773d0ef09963b9a88cc17702893b9e7738aa8a2272a243c28a8ca1df430c54284cb8c5e2f1a229cfe115fa159c24d84cb0b76133c352845308e5132e2b3849b09953f860c3866315f93cae34886df0d613b9e1d182db178e18ac7f04257a1de0bd412b8f2b14063b9c8898872a22f004c47e511386621994502906916f22842834cfc306a2303c4ed4ee790e6199450282db07462f1c3158683103e28447738e549e573cac8348331066a0d3c1a6911310e5394e4ea905b209619e433b84011ca54456009890ca2271994391910d10651c8e521872313e941a6795861b1e1a30dc461c87300070b6c332800316ba0e3c4d389bb0c022dca1c7cf0d05b60a44019831912cd000e5e386850d06199432e91150006022c4dd905b165e266c0a4c0db0235000e5e3866b0746429c31e8f0d05b60a444498003118605241c74c37a22e2f1c315906910e62f1c8898683129e30dc4915117978e18ac8348873178e197433286830d0a444c88acb9f126e416c48b5113978e1a0c148881f13253cae48d9111068e0d3452f89e71faa3caa888c977136e24cc885cf0d10e60a46334866b178e18f48538b0f05222bf248dca8f069e3bcc4b04257a1de0bd41f983ef07e20f8c12b8a0313f627fc8858a1106d22d4c4198601140a3c344af899f2222246c57e50578c7a415a48dc91b133e0e8c5e388530c7a444c58751118cca444443751138e961d3c5078703141144463ca8a0aa21722c41a883ef07e20fcc501910793f6276c607886f12be246c4cf88a122032104506507d91762bf42a580eb8b8216ec05280ea981f1974332905b140922c61f789fb07c60f7c45888b98bf62e5a458c9ff13b60d9c5cb85e12096281212bd0ef05ea095c19888b12202303c1f7834d066222e47c88ff113bd22e61f19107200220c4307860b221a2794332891713360f8c1f883f307462f1c78688530c7a41f458788b8a0fb1d3c3a5907d13d9440612b834d07c6297c4f38fd522022a0a884cb0f22162bf2880c66507c6441c1f883f3136e24cc43788a1221143fe3818b5291630bd48778257069a0d3c19888b10baa2a3c1f78a4313ea0f7c1d18bc70c56412c54e8fa38bbe29fc87d88411f4522c617a90ef04ae02fe1a7834d151e0fbc52189f50e460f8c1f883f307be0b6c1d18bc71e1a214c315863d069a0d3c4fa89d31326253c54780bf0c1a29fc45c88b1161e43fc463c1cf05fd22e64638afd035214f62b3868c817f0d3c1a689f513a6264c4a7833120962a7488081d30e9e0bfc5878893118e2bf445c81a9017e163c29e5101869e) (q (ReplayFast.packedGroup 6 0x27dc6018665153e231c30490d2844b22045639021044a27dc4638a4520ea2c1a112c881158e43442f780bb069a199454f866911022b1c4a989d7132e0b6c1f78ff7044a347c540856f0dfa3b9a68fcf431a3e2ad2810c88120653e1e43e887b107a3e1c7e48a630cc242d44374ff381ee18240a14d7d81ee18246be4ee79fae11a4849446588ca3b9c55586611fe6400e6018a6e9fe702fc2328ee7013a2aac44090469faf0d3464e90a7161d3b9e04e80bf10f621f47c38ee71f930f8c7d1c39920593b9e04e80bf10fa21ec7c38ee714c53e1e5538cef14d53c762a8857c9dcf19847734465817e0274232883d05b621cc5cd865d153e2cbc06d8f1d13ee416c522833506313c764389075158e220486d4465817e119404e48c78cba199478e439f85b60e7c4634deda0b627da458c60b21f511961f183ef1bda22c432e866510da119443e8a4513ee3c7687a8a9e88cb278c2328ea09dcf342c8284ded87c60fbc08388b10cba19944368ded14de3a8453086471ca7180459785cb01fa143a6f6c107110221f41128ac7148a2a7c3008b2f0b9620d407e84930dae143c32480d50b5e13547c38a808a1f180472a85ab17f6035422a862900ce21042ab850e916322c441e8a6e9163220443e8ac71a1622364208ac2844b0da443e8a44817f089444688b1111a089405f910a986f121438284958eaa1af205fc225178e22345088225013a21244428495066a0d3452189f506620e8c3158e53153a02fc2ea8fa2817f22341128a11092a0cd41a6872310e6165405f4495892a22c68618a8e892b1254508488d844a22341a788b11237430c50148b1911a0d3c1128ee7069e41a41a8833910e60fc41f99106911b089444688b110e62e5c3418bc6911b08945fa891b044a12567868595092a30da350cac10d262aca12bc0db0631089604e86a110e60f8c1128ac914da21fc5628d0b201108963508f89013a08944428a451e1227dc1b38a1313ee3e24522887307be095c8258a9e84af0d3c87e42258d4221cc1f1809d044a27fc43f8a0f1a163fca112c34f183a027435082251e120d3c43983e307be3e2412b888d107a19ec825836717ba299a28cc1a9114a232220cc68d0a321a22112c34f0d4221cc112809d1e1210641a78c1c9bb335e44f74db9841e0c9a5fdc16d0152035220cd0fd08311a863508c5b159122e601b80311fde25ca446ca3110fe29023d3ca5d10fe29f2350c6a11b72284a350c6610d4220f450346a1869e2074374883d154510661f183ef04ae106443f8a6120b63e422b6ca3113c6119682d8a608833095c17fca4120b62a6a112c09d044a0bfc43983f307e20f8c20c899f12be281c5088a030bda22347e4441990e60f8c6f6887307c621bc844846515910bfe3308a07150a42245544225813a0894350887307c60bfc5098a11140627fc2f6863b10fe283c5fd886f133e21cc1f883f312be1e2445288c90bda0f8c0d48b270f4e1a3217fc2ff1bb20d3443983e307e20fcc43790031592253c4c989d314da21fc56287891e390bfe43983e31bda21bc43983e307e20fcc1ef8f8905b64224564894f1326274c52189f514da22e443f8ac50f122bf4845856d073e073c54e858305fe02d420c46a18d4220f45094f1d95fa429c8454eab8926133a350c6831f82165e41e8ac88adb0f7c1f1904b06ce29b2112c09d071608942b68f891f4a27ec8448a348adb15b45088a030bda44822b6c56d1bb20d34334866b05b617bc05d82f520062b244a7899314860fbc58390cd14da21fc562878b0d422bf22b6c5970cca19a433590891592290c1f78335160e3f5c1cc846594da21fc56287851575089604e822508ca3aac6ec834d10e60f8c1f89003159229b443f90a70bde041c2b6446588ca3aae5089003140511962328dd99e122a3a64ec2db07423272232c34d0cd219ac16d85ef01760bd46ec887120062b244a78993219a29b443f8ac50f1643c4853909b05fa07242324dd981760d3433482db2006253c4c98ff70d4340f487982fc843f087c3694225862602741128a13133e257c5088a0313b617b4350887310de0f7c1f189ff06ce21fc5078789209628142c190f1083310642de46a18bda276c32e8665140a03dc2e6860714023764507887f2041089604e822510e60f8c3508ded95222a3c52f834f10fe2a34462c6fb1e8d1a8643983e307be22e47f5886f10e60f8c1ef83131f822b244c989f514da0d9c43f8ac50f1243c420c904b2189089611285979e3a2a3a112c65d013a089c3508871044a0bd6048808d0d1d089e2ea85ed159a35e44fa42258cca197416d8fc1159227d454e80f70b9a174c303849314fe0bd41d080bd21360bfc1a38227044a29b4267887f0ade2b1217acfc113ea2b24332865d05b60bd42098399068e39f44448ded05f62acc0e387670b2d0bd67e089f50cca0bd48448a9c85eb19a4335865d01ee17343038fc11592264c5368a7f10fe2b143c5856f11560bd2350c3df07c622e47e08a6d0d4227d245cc5ed14da42ec4fa42f5918a416212bc9f713c621fc4f9409d85ea027445c825714421984317838b1f1221cc4378a1507e60fc41f18a19224e288c4c0885522120e9c83e42579d56287412b89f8a25f157489142579442198443983e307e20fcc1ef8f89142a28ac317838b130221543988271074e) (ReplayFast.packedGroup 6 0x41a2868c0bb0231431637f8960a1770d2464250b389aa11542454c8b8bce322a684c1d31a11426e7c48a3aa11721bc6858785156d42262f8881aa0fb342c50650758e661ea2834c091011e1eba5c0c771170141666858ac0a0a31d74016802f0d85411e6fc8aba99c31a6467048979156225c0215033846208b414482bc91f7015c47d474588de1d143575021980629aa4e0c34f068e29b2432c0bb0b3d027604e80031382219481086611442220450c83e310e240b6512878d223540864408fec9917127c36687e70b75247e1a9911c90cb219400189a312c6247c5148c8b0cd619a48108fd70f171e2c43850218cd219ac4d18963123e0fc47ebc8ab1fae3fcc44f863d0e9221427f9c63f074e2152645c003191628a27ebc3a51f0f1d2c4294109a13e042467e4c8ba1be21ba4e0c8651092000c04e88851456322c51589f912c2356c40d83311f860d644e08a1c9917322c4fc486580060274516886510fa3fb47bbc661107a28827a8c353034e107a432c003145628b44328a1d13f202747a88fc510fe28a437d8d5a9ea3000c5158a2d10ca36ac50e4f018c0e35e2773c1ff17491a7634e81f90d9d359e22b8525091521960018a2b13f2219451186f5181e207440d83311f860d644e0c9c113b9303e7e2881c90cb000c51589f9013a21941988fc51f860d6443f89dd1452270400189f90df6206a4e0cf5b223e416c07b8403080244bc6284865800628ac4fc809d181e28ac4e0886521de2072607cd6714352e7e1f18e20938312141488a1f0cca2e6c43783e3143221fc87049819fe610cc825491b8e123d32461c49f099115b624f85c08ad716142cc450f892e114a0b2c1a502ca1a2222fc48505210bfe05785b0852317fc2d542258c0616b205fc6111329000e11280031236000c11280bf05b6027414882ff141e22044ff8873173619745028b2f01b6117c4ed8c0f13f60ccc18c445f8692449217fc4cb140e21c43c09100852302fc0018225013a0fbc1f189fb13fe220417f89db181e0a4217fc003017e02741f189ff1102089408382910cba19843328a07140a18042874291978e18bc5038a0f1a164402001c225017e027400182ff21860a4443986650cba441419a9110873f1afc361870909110a461d182db10e60e7c1a6845f1e1a24cc4bb829085ff0f8c17f90c314bd0e7e1a68c8485ff0fbc44082ff0cba19941cf8bc70c7244121cfc45f073e430c4bb445f936e18e42f782f4873f2f1c334863d0c7224cc7a842ff9e1a0e8c5e388530c7a18e449989b712ee2a343a58b952019000e1128849017e0274001888705fe19743308665073e117c4618347066a15b222fc661069a230a1cfc3e31f22298c530860120b6143a17fc2ff10e60fcc1f883e31f2224ac4d7896f13c6183c1b788350e0629942b58a6685ff0bfc439438f890a16ba17fc34d05fe21bc1f18f0d0b2a0e3c41a85d50c02182c530839f14b9114e2c685ba873f0f8c4b789af12562f1c31e83a310a601041f883f3069a3c348538fd708a50e3e1f1896f135e24ac8598a671ac21d3c3ca874d20190bfe1d182db10560bec05790f8800702fc11283a310920b6c04e888108be197433080031f7e2704553860105fe3b9c4f5883520b63ddc51c80af066a0bea17fc661137e25fc49d8669069a3c344c08290800719844408b9f073e0bfc1c7833500050e3e5e386650cba3e1c78086690cd618f431f887107461e2c3c28afd10a61d2c4a18b0e85ff199432e894b139e27cc54d82ff20b60cd41c7439f8cca443432e83ef215a3e1c1cf8bc6a03f1b5c41a4f8792b6259c82d897a873f0fbc1ef86650c7e19747808669073e3fda780c99b134e394e82d89ba85ff0bfc4f94b9f8cc20d340018bc707de0d3408386650cd21974315863d0d061a145cf8f011ea2259c729897a9ea33f5c7fb4f01934e394c4dd450f8b963c04232cb2f1caa029c287445f844a117c23284cb12fd1196232886f0f1221cc112845f13030e2c5e38f0d130218f4317874b127626fc8064ee78702132c4f54465813a02fc112845f1102132c553445f817e0274112845f08c92306048856888cb2204437846511810e7e315863d0b5a3b9c057839f161d3b9e49189372096245a460cf89215a22044608d0b10de1e1468fc841156d230643983df1f1229044f988c120962a6a460c9f310e60f7c68f860f139e252c43983f107e6265455c8ab10ad72f5c45583a3178e3c34429863d0e9e227a22fc0bf013a2204437845f08cb263c3c2898688bf02fc112809d1102186c460886f08be1e143c48d0b1ea221ca22fc86f1f1221cc16d834d1e1a0e8c4a589cf14822a6c1b4860108ca20d453e86d70bf2010459d82fb225a07240588ff7111e3f5c22f856b09a123064378f8910e63b9c52089a712ce342c3c488c09dcf178c1b48ee7006e00cc2e04ee790e621bc7738d0b0f121e147a8c9c711830d3459d81c9214e0e8c16d82fb07e20fcc78688c11fed3b9e1a68f0d10e621bc23283df1a3f29f47a88ab888cb182c4ca8d1f131e119268fcf550f0a2ab2232c94b139e2ae45588bd71ac23fdc3a6874f161d089605f82db013a0894509887d13fe0f8c232865d0cca281486689db0c1243d44fd833316e5231e0a0814302e606d2232c87d203d089605f82db013a11947c38a91044a29bc1f18347219a))))) (q (q (q (ReplayFast.packedGroup 6 0x3944078913121e007c08c91cb063644bc7b385bd225a02840fb8afe9e3b003c006800b06fe47348bc4697a152254434b800f001600342f589090baa3c744a091d70bde240a78ec02f005200b43848f1c9b1b07fc76c4697801a002c007802d1e3642a44a88d8d1206249434b8941005e00a47e5895d23b2470448487090c0a3c7636284f3105e1f0478e51d99e36003c006800b0cc2211447151c1801a002c007802d1e82241c3fd8639005e00b44288d4b0e62396c4a64fcb8cca45c26c6c69712820034005800f005a3c6c85489511e82241c3fd8925101e104c48781070c72363430489390b0619947828b9b07ea3f2c2ce4d8da15225441c0800d0016003c0158029028205148e0819d035e2204082801d1e8624c42b7868e8d2f0034005800f005a3c6c85489511e82241c4928d8d12320e048eb89310d2e24748e6801d21d318e4718469788da0b64489890f003e0cd40e986f7166e0c0435786970d2a02f405a90e8a3af0e04007800d001618448e991d5803a44dc4a251d391021c3c41c4d8d924a0034005800f005a3c6c85489511e82241c4a29137129a363448e837f239b1c448ce4d8d81761fec6c650a99e3600ac01690a912420ee418750a9924a42a48e651d18f2222aa8e7c02f005a473a8e6c00f001a002c47e91cd128200bc01691c5239f1b5c36051cd8dea471619c87f51859061640783f70632061443950a9a15246948e24f8787663e1a8e5c80f07ee038418c51c98baa2e5a8e2d0a9124a4714007800d001616842fb85fb1212246438991c88b430ce42d051c586721fd4407800f001a002c00e91c512621be44b051c5801e0034005801d15e62504017802d0e1a363c36250a9924a203c007800d001624548548f091205470e017802b0c8e16c2854c92506721fd4007800d00160df4854801d18ca3d1a854cf1b077e00a4006802d059a313412483fd042d313643f8c4c9e3724944948f1b2152470c48c800f001a002c48691c5122947261be919c892f125c57f51c5801a002c00791b3120e0ce43fa83ef05c2203c015802900060df418c80db184605028e1c00f001a002c4868915101e003c006800b23663c2448350a9801600340078f1b122a24948d98907238a42a419b91c312ba45bc4ac91c78c0239828b7c801210542a6005800d001e3c6c48a887d123242a48e085d50c22183c498916f12694716005800d001e4714471516f8b0619948b751c5801a002c0078f1b107a24528e1c92907de0b848b651c1805600a400583811faa05140a081af020946fe41e88e2a35f19044284f1b9252003c006800b1e36241c8d28bc69e372494407802b001e0034005802d235e0c34486833106e61fbc78d8902a37b0c34211830ea377114427d51b981d216f246fc62b1c810ede44988df076d319636b802f005a1bb46324d098de234228d7c02b005a46ba8dbc7ef103946d64098343183946ce015802d07960c3a8d8c67d124146be1ba830ca35b0fcc78151ab8fe633f28d4c6070b99352632f8d48a34f0834200832ca34b003c006800b0c5618e47208958821f067406d802b00521754087813d12314676014802d2339468e3fa8c20a343017c015802922fd467e2f6890c973b0d2c5ce519d859a094a8cdc62b10a946661a08e6a96e7203c5b95197856e3d428c1c0f503691d160e98913121e007c3a29183166d46560308029005a464e127825305360b4a8c8c7310f510c060e98300a31f07fc40986ce9bd3003c006800b0e2224046f488fca31b18248c5c3831065462615b87850f55461e015802921c946161d682faa3071a5434b8b0a9a830eb46a04e0d856e38328c0c49f0d32459a8bfc1450282062c0da4f1d805e00a403184ef1e3a13ca8bec1a70d1d45ee36e86911603127c58051799a9200727c2c49f1f0945de31c8b84a2eb11bc2338b0aa2e718e442a51718bae160c58b516f801e00340058d2f120145b640a8b1aa2d7063c0da51698cca3e328b3c77f1601215e3a783af10ad37160ea8dc4a2cb1d843af806aa2c70dec8b0c0d10615457e03380650ef5457640885bea2ab20448aa515b8e1e13ca8acc49f1d29128625084a315fd455e1e883d300d5455624f91538dd61b428a8c49f1d2d21962c185dd10c9453e22a84b8a29b0eb417c428f851e06ec12a514b83ce1afa8a4c7f7075a0d1c0e991469a131ffc68451478d5a45163f482f8a2870d8c1b08f5ca283079c3b0875f06120c340bc806aa27f202c753913d90e237ae0fa8deaa2771fdc1d9874f10a544de34886d910161e1489b86cca2730d8c1935131806e44c289bc785101621bc2a49139006e21c489b81870db21a443a187f720d2225447786ab0a92113c33284a4a2632c3c89851398f0a1b6434887430fee1ea425e86aaa26f0a4c753513586e62fba899c191020144c62a4818715f944be18c8293063544b62c684970b7d449e05882df05f544861d683490fee0bdc17c80b701621fa416e86ad0d621d343a78463161543fe44090fe971716b42d7817d17152cce7d98b32a23f011c2774b0d8d322c32888c6b70d7214da885c481052144260098015007519be3378bd6a20f173c2ae8be4a20b17f42f38a9ca203157c5f250fd83a611b479550f981b6427a879c091011613444d950f188ba0bfa877c0a701a9437e16587d2a1b71bb450450d38f0a) (ReplayFast.packedGroup 6 0x69c46f8688a3bf0fb458851cf801e002c006890d001e002c006867d239e2574828802d128239842ff893123bb1bcc41151cf805a2504006800b001e241c3ff90511721017e050805f025206d40c68328a0a3003c006800b20a225648e7890d005a25046698900a39f0cc4007800d001619f4483918712060d341a4891d12aa46968e68901003a471c49c800d0016003c730860b1262127c8d2891523863c8447151a5805a44dc4a051878c1e398289fd18701414146198802d12820284007800d001641444a8867d120e4694481834d069224744aa91cd120200743c2913ea34b41444a883310142003c006800b234a0f7c5cd895d230f18248c351a58662028419480db01ee431c49c519d893e45728cac18b0365459e43e8830a18f20348635051805a250466989449cb7200c59341818b0616fa0bfc17f030221ca632c3a310a525361a5881c92930d9c20dc0f71781018e2ed8b9080c308440408102805b00bc016841b12a20184031894d0ece396a031c00f0016003420d8951120201848288949005e00b43d2877f00c61b143988c65106221f4496919523493196016802f00c61b14398806120a22524007800b001a106c4a889010efe02841b6836911fa467449640638836254403090511292003c005800d12021dfc05086d70e161c2447e893100c60da48bc892c80c7003420d895118ca1c2c74087091262003c00588fd0dae0184828894912021dfc050832b0ade018c43e892d056e1eba031c69900c620cc2ea91cf0c12459a8e7c19701b6003c006800b11fa241c4818103069a01048e390d1126946c6405809c9d030a941084c6598ca24b43d2806120a2252420d8951014200bc0168e810d8a1cc48d8836d232946c6007800b001a24043bf91a591fa467615b86e50f553a0603090511292003c005800d12021a64632892d08362544031890701421b5c385870911fa24c41a3919d04220c9c197836f1206010474080ff22cf24e424f91669d03003c005800d1206036c7408102a33b24b4006800b001e018c483834712621b5c050808121560c9c197836f01b6240c08180411d03471c49a85f321a1319603080a10836254402f800d06d221f419383291d7e20cc10880810536112409481b280c30034005800f083625440318907005e00b448a87fb18ca3a0438589011016027447980610d853196005800d001e245420d895100c6241c050802f005a43fc72d892d124b1cc4581488f854e0842031c0a1005600b41b1830c80c301840318843107e1de220dc945001e0034005841b11fa223c8e78805005e00ac007800d0016208c40e85d50fe616bc4ac488f86620d3c8d8441b801e003400589010836201448387f5124a2554447919d003a319440d519d81420d94383919c911f02841b2800f001a002c2ea91a5230e223a8d2c00f001a002c7b0488f920617d44474925805e00b449287070d812496006800b001e106c48387f512020d2c57a801c88370284015802d03730d7c186410f837a06e417c40a1801e002c006892512820284486810f0baa106c8e78822924b003c006800b014224343f889251012043c2ea841b103d3886347853f0ae1095e2308b0a81430284496892507d2003c005800d04ae2484015802d061a0dec481830f072e106c710410f924a203c005800d001e095c4908925021e0b8447991dd122a1f7c015802d061e469464a51dd805600b41e2830e821f095c49080a1125a2494015800f001a002c016810f07c223cc1878397078a245473091a5126a1fe442a410f821e106e12b8921066219f2110c7f90c662152087c25712420284496802b001e0034005802d021e2544186830f06f60e5c7108902821f249418c831704ae2484050892d005600b41878397083a106c08782211045476e2c286330b39095e050892504ae24e4608892ca2f30adc45ac56f0f5d073e1d481cf05f1223e730895884af223c48c80a1125a2494199800f001a002c8bc89351002095c2ea8609116a243212bc0a1111e246412b80f500be00ac014813d22d617328ecc6611825470630185ae84af223c48c800f001a002c12b917912b1095e050892d124a223c19991c1014224b449283e9101e017c0da888f12320b64199802b0052095c09e51c19002203c48c800f001a002c2ea8609103e243265dc2d9066632ea8bcc6031cc144b62a486cca24f18e46c350178c66361a1d5c8010756405a110c2ad03ea00a401686d70442093448e50a98ce6126c2dd4fe18282051478ec18b02093c6e2338008911f003c006800b111e243449288091e11223e49282d9014224b4199800f001a002c78d8915190a223c4ac4c85875a1fec642488f924a02844968f1d07ce0f94005800d001e3c6c48a83ad0ff60ccc73091c70baa182c49c888f1261198e331853c911f039440a82d91226243c00f912705f20c6c89681b9111e3f8457e849b1f613c76050892d001600340078f1b122a0eb40d389250666107278dc00b001e003478e80a1125a433478d4f1d814224b4492800f001a002c1f08f1b907e23ca720c833105e1c2c1c240a19e36002c006800f0142319e41f89148d2f02ec18040a1801a002c0078f1b21522544492869712b23904006800b001e00b47a089071cc2183c48183370c0224e4332860b1262175416c862b1e3a23f463380410cca)) (q (ReplayFast.packedGroup 6 0x1afc36081790a66478e142806aa3bb1bb45fc51d785161e2a8eac37906f601228e7c5e71a5d32063998c80a39b18042d551c78a6a05f403545938b22164a0b5c629108a06240b58156a38721ac8dfc5b10d760c3a89fd13f0d6132fe3fb874d197d25e63fb8978835b22048d98445035a01aa8d9c881234b0b2c221415fa0ae1a1c344856702be2c428cfc9a90026004400a893ca30f21fc16687d6a3031fbc42a86858d0a10728b2c99d0026005400889029a7b0b6440a87ff1a79455e16c8333062d45160cb8102a28305e406a513f8fb64512884ce6b102a0c5c18c81ff01ca27ba735ca971cd6293285ec4e518dd2cce04b8093049a20b41244453889e114a005c00b1665425e0059156a10b002c8844b8180162e02828c00b22c940d600591409717002c5c54fa78016425a7cec00b1f4d01f6005807c80f7002c03d403b801600ea03fc00b00fd00f6005803c9d27002c7ce403f801600fa744c00b1d251dde00587768eb7002c3ad4bad80163a225b3c00b17592cae0058b668c97002c3254b1580162caa44cc00b162901ae005806a8ec7002c3b1402f8176069c46f802f023a40d444c8044a00b127c6fc4e7d8a66122a733c6e323013986306813c9c23198443a4de984fa0b4a585c16f02ad24b613a825c885b0f2c216892c92a305cc2234945907e10424a0c17703652486490835d127a20f441f88e311e624e63308f889243002c41e88e300f600f401d803f00fa01fc41f883b124219fc197890b0cc2174c74e8dbb120124c60f68308925b05cc18549218656104248ec3711c2124663c2890092270c2c187837903d9243e332868683a307f485e86ce839707440e58b0a91bf073416e82fc87530d9419640a181ca045a00fc0bb0055003e07f8328801b1c4441c400b803e003c006800b0752467c1d4801f0142003c006800b0bde175c48c895d06de44fa1d4c01f001e003400589590baa398200fc01f12890c060c88102805b19b4685402b8dee0c0200fc02b005a2504050800f001a002c00f836d11bd00be1d481d505ed00a606d832e803f003c006800b005a250446f89211272007c2c18811001e003400588fd123a24b401580a106c60dbc48389030176069c63189090cca00ac01780290b761a34249856509d620b4276401f924224e4408802d1282003c006800b11fa1b7c48e892d005602844ac895106c6241c73081d30c1624c424f801f122a470c77f88e2803f003c005800d014200ac1b7890306c6241c01689411226243c00f9120992318ac6c34c678dbe127c733493581ee35e42e98607096524a63ff8e7c9243003c006800b11fa24d4494891d125a248401689410ffe3242490cc67124132460168e7d128124d6005800f001a319c49a890698cf002c007800d005600b44a080a106c6237a49ac00f001a002c47e891d125a00ac828802d128202840e9895106de471c481893501760bdc1d68c6692a300b44a0800f001a002c46f491d805a250401580a1001e0034005836911bf334c48646af876a02dc17b467da26e0072015c8df005a2504007800d00164754016894111be1fdc357802b20a2003c006800b0cfa475c48e467d801e00340058903005a250446f87f70d5e00ac007800d001637a44a8867d23a6241c3058605126a24e431c8c909bd3237c01689410fee421246fc02b20a200b44a0800f001a002c48a91b3120e1ffc46f9167123b2fcc48648df805600b44a0800d0016003c8d989070ffe1abc050891d12a21c5443e89011066202c3028611013a37a4479900517811abe828800f001a002c46f86d70d5e208c4864745888a11043e488828d5f237c498802b20a200b44a080a1001e0034005867d120e1ffc3578959238e461c49c87451bd240145e08929101a000a802c00d001601826f4c0a100160c9c195840302051d16007800d00164692357c00d0016003c33e89070dae401447e802d128211b43ff86d7001e00340058de906021abc00e80bd016a1d1c3a25005805a2504236800d0016003c33e89070ffe4734480801d0d2225a435589150e6620ec485430183a60c043f48b3691bf00ac46f8951168a002c006800f0056459c48a802d23aa250246fd00512611a5623186950d6100ae006800b001e00ac486802d1282237c49a87fd2109306606d8c18a34307d41275085a0a22fca802c02d128241448ee491da0a2230636b882280bf067476f402b801a002c007867d120e028446f8935125a2304418802b1206017c194832b03ea247448487151d012476005800f001a00b44a081a70176318c48e871112023a9c00e405f834e02ec82890048057230441988df126a00ac014913f00be46fc49c48c191be24d40158029210a24e446089192342017c8dfc13b01b6431a460d0851272199446f8935001e003400591cf122a21ec00e867d120e00b44a087fd125a414405d81a7192218ec3468117001e002c006867d120e028482880db01c60ca41ef81a7121e007c79d841f07520ac44605085925a003c005800d227e240c0d388df126a19f448380bb239e245443d801d210a002c006800f239e245446f89350c5a46fa842d051001e003400586890d1e19742b789090c0a42128e7c00d0016003c33e890711be24d4893892c91bf24b446f91cea3c3036c1ef832891bf003c005800d230e240c8e389390cca) (ReplayFast.packedGroup 6 0x1dc03a8ccf2246086c4ea88030fe23c244ce84cd1036356c40e85d50bc226e469b89bc899b333c10d89d5099a26c4351805b0dae1bd44d0837d24d233aa667c21b13aa13344d88d2b1372333c6c4c095012617542fd8da29a9b19844228fe29a57086c4ea85ed0436333c4ea4cd186e645825a1c83f10b22d0a10dc4cd1362086c3fb87ff19a22762633c45d21252cce7f789d0843735344da8c671372042c26689b10d46025c04a807700ea016c02c807900ba272434886dd1bc637ec4de8dff0c1e086c4ce8d2b002e006424585b10196448c0f8884310762ccc1ee8369089534ae6fd89bd1a56025c04a837517d21122695c60f1bf601d408189c9101626f44ce80790d02042c04b809500ee016c02c805d224603542d8848b0036115c0f88b3306d22f0422481571b1218a43f6858b1fc52cce4e480771352085c76c8b331a5537fe6a686a3099a26c463389b91bc6042c02c805d1bfe16b47f88bb101a937fe00c8ea49bf7042c02c805d1caa18048e68fd51762122c6f2c01901a9378e26689b110fa22048fd4d4d98ce26e408584cd1362182c4e48de313a244dc3c289d910fa2d3c4d48d4d20da39548e688331b3213545a04d4d9392182c6a68dfa9bc7220472e8de498cf319c4e44d2d869a42e2633c4cd136234b44ec887d1996319c8f64d2d98ce202c3fe84cd136201dc03a8079226e27444408cf906620dd41b4837f0702448c4d489a1133a0b647cc4cf9812e0254671844898cf13344d88099012e1df43c289d111021f4c3ea87310e1e483a266c099012e493c92f877d24ce319c4de8cf9099a27243c286910eae494a266d267249e319c4de8d7f0216497c20986a300b226842668e551a5a03544e483630f1a1d5c4e6884324b934b603a807901fa2cbc33f89c9108237fa266cc67137a499c92f86a30132024c02e89b913921e144e884cd136a1814387915b09e2115424744cda4ce497c4e4878d139a1e144e8924f0626319c85c89bd19f234b43be8099012e010423689710e6213343e987d10926209c03a80790b96210433f4c67a49e497c9338d2d229e26746f189b524ee268493a89b918ce272293bcde3136a499c92f877d249e026404b89c90f0a1a443ab86dd24a727444ec87110fee33543e881c724a549d69338de3136a453c4ce81a7249e497c696810b13420d4c02086f71392127c938c11d21e213326f1c5b524ce497c6f1914f133a069c332924f24be499c6969271137149ce41f89d8a4e327243ab89d90c721a22937c10323dd453e8a789c8a4db199481d514fa49e499c1b7880d0cca16d492f8d2d0132024c03c878513a249b44dc8965136a1844387915b229e13c2936c5b5012a024c3078de5028626d406d856c9a5b34b42da85df0bae26d44dc8de3939237946f14d2d8baa0c4c03b807500f242e42fc89b513921e143c6875713a227344ec884310821c3c4d68fe3106a132c696526793aa1fc44019267139149ae13682710841499e36d8d228a7b19a429e4cf98dae1a8c02d926719f227544e486df13420db466a9269a49a07c2933d26719f22752933c6d706c620d430289b50dba272292fccdf24bd4996057811ca4c71a44367525f90e20f8c92f89aca4c337347f1525f907e497c4ec4d23903a206c2ea85e11a45431e2eb90c6a4bf1fdc03b807500f2210c42289cd1fc618bc70f525d80ee01d402d805907b61034184832724b706fc0f6525986aa308292bc7ff0139495640786910dbe2c8a3abc78513a221ec3ab52538e621ab2610c7f11841493e4d4880f07d2493c4e688710f1a2722928c7811d45493e4d4807500ee01e48ec88411fc5493604b809304a606fc128524b84a609440df81f0a493116425952478fde206a922c3ad05b20bea920c8032481490e43981830b79490640d86e7139148fe37d89a0a47b1fe41d886438c862152320c7f90c8211a42cc523b812a024c02c81450286029c06c523986de20d291bc7f91a19090e35e86c304861c7a91ac0db170d2c6e19e82d9163543b62a690eca467206c918c6e113912efe0208353177d30d622e8c34a45f0e74429453f8a7e15343d44b1b87d22c6a709c8031b85348e19f8d2306ae384c4de522d8de638f2915c30d014e2eb2914c19f0d11489e061813aa44b0cbc11c83289957191c6554c3d987a26d2911c5e1176548866f0881aa43f025c04a809300ee0cc409d80ef1352085c1a1833f067226844d8891d134948760fc8008a4371d942d548fb91f615c290cc8f90ae13cde3f78f36a42f044c34452158bca34ba714c7351c51484e3fc8d04a4231e34654520f92e226d2906c80b1b95482e3a186aa98f31fdc63c4c818ffa1bbc64052098dc6328a903c6391905362616c82db1b1226a26e8cdd11391348604a80931a4148160a28143014e0412901cb271371480633285bc9a430cc41ac8d209ba3178433285b52402201c669881b164e27143ee89b91b06127c6e88db0a403026404980790dae1b9c8fe89b4a3ff03442d651fd89e2453c27951fb93b244dc4e84bdf812e02545ef4b7d87f60d7403291f902da05cc1ca844110860a645be8308a3f30d7418551f7859a1f3a8fac71106da20c28f9c7330e4d47c6517904314a947be1958e81065147b64058870a3d7006406b51e3861a0c240bc91e2a3d30c248f3c3c1078601aa8f2c30d0612))) (q (q (ReplayFast.packedGroup 6 0x1f743fa89a519724574088899c9a3733e440b84bb0e3e01644de88070bbe1b5c10d8dd7138933e602c89bd0bbe1b5c10d89c50e0e268467c89a90686208a67cc6d700b226f44e485df093e086c4e28707056633e42ef882299f326844de821b138a01dc198834f134a1b0c0f08211100e0cac06d8bdf8cca170202cc21b138a01644e887030e0e27544d082b317be0cc41a78359068626944ce89a901ee32b436181bf23dd2f7e02c89d10436271438186d717bd32b607b836106552f7e70189d488c3005c06a42b38436271439887671b6103764008d4e80b316d45d98de113aa47344dc85eb043627144e4870b13421b5c04a809300b2037419882b3102607fc19d83411362267459f860913b2051431c87f90f0a02bc36787e70b390ace19889c91342086c4e285b500ee26a485c8d7f06a613044d881e1042247bc699880b0f0a0c2c7488cf881bb1b5c6f089d50436271438585b51766473402c89b90bd627244d0856f01ba26a485c83631afe0104849846908c213040e381e1046208b48f782b303f2036c656811889832eb4915801723dd03762da8bb3239a26e410d89c513921c2c4d086d703fe03744ce80411a3608b44d881c7167e1b0c4ec87310215037610d89c50e1626844e481ff102617ac36b809501260dec3048145028602bc06d831b063a1f7c3f487eb05c20f7c368859f135a13045ef8d1b136101664dc89c9134216d425d8095012601dc03a805900f2448c6968e0d05b2204c0ff80dd0636267406d8609027a03642e78019096538364d0807900ee01d48918d2d100217ac4d490b90176318c02081a7023226c406d8369178226b440580029a5b0cd46964de18dae01dc03a80790bee378489187f51986206a6f0c5f7198226c441183310b6a2ecc10d89c51ad626e42d58603133a0d644d081e70d860c2439883cb1b63042c4ec4d6b8bee1fcc7094cc1904635ac4dc8cc3164d2e5640186691729327e03b807500f22734685866117eb20f47f145a18e062d1a15dc80317e9042e0859213137107261ce8e0c8217086c4e285a113aa38cc4da81c91b6226742fc870b021627246608e55137a204424f85b108fe199415d924d11b2369c64f4cc18b4227540e48cc11b63086c4e28d898e162cca660c1c90b42275461e805901aa029c64f82bb84362714385837f06da26c44d482bb1825327e00b8077039216844ea821b138a1c2c04b80931dde09443008217137a2fa41944c3d8436271438580970126327a2d0c9c900ee01d403c88051982448c2d08f09133930ee3348bd68b4330f40e4821b138a16840ed88d9018a487c6c4821b138a30f40e485a103b62364062921f1392201404a8093239205122d0c07900ee01d46609123187a27240e4821b138a025c0498c3b018a23646d8825304921c3410589b5135217dc2d04db1900a1fbc10d89c5066204e46f0881c9877072461d83311b130dac4d48d891c3216b261dc9c9100a1fbc0e48097012a024c0a282530baa30ea660c1c9043627140f38cc11b5303446ccc3770619330610d89c5139220143f7899d0bf648844ce85fb043627140e481e7139220143f78d990b4e33041864d99933a17ec10d89c50392079c4e488050fde30ec3604c3d939220143f7821b138a11fc61e85b51c2a2ecc90d4c3d8436271423f8817039236242d585b1187a079c06886c10e1a185a61ec21b138a11fc6c485b10b5626f42f08019139220143f7805901aa183461e4d898c560aba64fc1e7193d31963fd8c649a63079c683c37106112cce307844f870620d2157c7ef10a107264d081c9055e272215dc10b0cba19944de8e550c0220d46cc8b2e855f086c4e286e90dd6275471989b4839326840e489d5139220143f782af134a206c6918d8913610abe3f7905c839326840e489c90c0226f410d89c51c6626d46d4899d0bf2010424f8b330436271471989b50c0226f424f88110132025c38182af1362220487f87d513521df469842af8436271471989b51b5226740858353034e127c2fc804124e1072610d89c5134207244e482af1c362742157c21b138a38cc4da8da9133a17e4020810b0ade424c267845d1b6247344de41c9934236a44ce821b138a38cc4da807700ea01e419882bb0e0627444e48cd913620dd41b491231352037640981ff05b215bc2fc8041045e08b418d9093099e0abc0e4844f093a037215dc21b138a38cc4da89a11b5247ec4e8856f057601e403b807506ea448c3fd8369135236a48fd89d1101e02744d68d070f02210c4e64d07843627147198d06a41f1e1465451fb8436271404c809700ee01e48fd89b111021f5c3ea87550f4547ee19889a10436271471989b5133a01040d38b03134a0d8c4d4821b138a38cc4da85f90216047408d80af01ca39544de4da98436271403b807500f236a4307912323f627443819029160626c2814c881205147ee10d89c51c6626d42b789c90f0a1ea28a7c1c103d941d605783109fdf17542f6922323fe26e27ccc0f706553a9610583269bff005c06c4dfb86ee18340688f2685771a6c4d8428b883a108414582ba9bc717ec6664da3893e20443684d2b802e34aa69bc5fb19a534ae0df8bac9a330394675c2d906350ebe0208d1881c30ebc42940dd92ae022448880e101ba2bfa667c56f20e913364018797164a0a4c931421b80f2) (ReplayFast.packedGroup 6 0x1744ea89b106fe3d0c4de809521fe274490789c8812b01744ea89b106fe025a02ec07900ee01d402d912300b226d410d89c50fea01744d0870d012a26e45a68bb315de17544de82b3100e48cc4e840958436271402c89b500ba268438689b10bda23644ec809513a248c472d40978436271402c89b50e1a025c049807704a2493410b48d982161cc42f685950436271402c89b50e1a01e403b807500b6448c04c809711b20cc41a8899d247627243038d531a0226f246cccc3172d017602e88d913b2042c3988aef137217b403c807700ea016c89187f519863f02577c059136a086c5e589c491b3017403c807700ea016c891834f136201644da821b138a02544e886fb11b230bc5a648d980f201dc03a805b22460d3c04a89d10df626e4460c5ed1045025604c8097056621fc3eb405d80f201dc03a805b22460d3c3fa8059136a086c4e2870513a227244028c1c80b7230457789d51686268402d83551361016e57789d511822d0c4d08359133a0cc467f821b138a2cfc4de88070cca016c0f08cb917ea26e487c8c3c80b7017402c89b50436271446c847900b62bbc4ea8059136a1b5c5a189a1167e26f440388c106b2267467f80951ba130f602c89b50dae2bbc4ea88c11686268459f89bd100e0d644ce8cff1a420256306920280b7086c4e2805b0d79017657789d511822d0c4d08359133a0d0c4d48331012a024c077922680b72fd457789d51686268459f89bd100e33fc10d89c500b601741598d2d0d761de46558d1a97eb2304198821b138a016c02e83090d7e0f2c1598d2d0ef12d0e460833100b226d410d89c5012e024c0f3870d04a52cfe57789d5118201644da834306b226a44ce86071a752bbe46083310436271402c89b50e123d0c4de8aef13622cfc66f4aef987a26844608cff17ea0cec4d448c18436271402c89b515de26c44608b3f0e120dd44ec8f43198226f2460ccff13aa23045a189d499bf33044ec4bb38b6a2ecc02c89b50436117c4e24b439686337a691c3ef1749337e67f882296872bbc4d88cdf00b601741598d2d16861de266fc21b138a452c4d086e9139132ae10d89c50d7a1b0415981e7247e2742577cd2319fe35344ec8aef195626e2577ccdf1352348c4ea880919fe2bba6bac1f51749353666f89a91a4627544048cff172d3306085873100b226d410d89c50d7a330424289b89a47337c10d89c500b226d469189bd1aea02fc6a64d75937a0dec6a6c99d0436271402c89b51c6626e47e589a89a47337c4d4807700ea01e4691883d23b23f8a691c21b138a01644da87090132181466f89a91392204c4178413012e27640858731110e0fa46f887d099ff01644da821b138a33fc4ea8e331372175c2f789bd133a0dec7a14cdf80b226d410d89c519be175467f89d506c6265267fc5fb1fde267266fc21b138a01644da8bf513aa337c2428cab13b2042c3988cfe9957086c4e28059136a12144ea8cab19ff230435e4cab8436271402c89b5090a32ac14889bd100e0acc69689d11c562732678c7311a5a381c3d54cdf97ea27544dc8ccb8fe62fca5fac21b138a01644da8e3306c626e47a180bf137a26740d38bf49983086c4e2810b0ff218e43988e36996f005c0f08bac97eb01dc03a80790cca1a2431c862d17ea276260cc1a7173b0d4c02089a582363064116405999be0162268c3331ae901664d289d509a20acc04b80990436271438187d10efa01644d8807700ea01e46e5886f1a9a26b24d2c9a509a20acc02c8099012e205c5ce86d7110a1f5a5cecb9d137a01644d885f719812e764d2881700b213441598099012e221467f87d2934b086c4e284d11baa27544018b9d1349327e1f48c7f83fe455a5cec21b138a13446ea89d5100601644d885f7056601dc03a80790dae1bfc4d0914b173a448a4d2c059136217dc26882b30436271469188230fea0d544d28c071341134602c89b11392202c2688cf113b113464e489d10f0a01644d8807700ea01e46e989cd1082210c7f189ad043f198463f405980b212ec10d89c500b6017464f821f091213441598d2d0d6a1de44e6887d20da32dc4de44d1993e086c4e28099012e134438188810fad134664f807700ea01e44e884d1139a1e046e989d910fa332c41e8e111fc5374e39a810a89a301e403b89c9101627443c280751082498210fc21f0436271402c847f137217ac64f807700ea01e4268888110fa27444ec856f02161cd44e688411c2a3f8a268cc9f1ba627442b7821b138a016423f89b90bd611744e486e30992134424f89bd1faa3c94705899c9ba7086c4e28099012e374a6ebc1ff0d32455264fc9d5193e0acc69689d1139a1be43c08e0c993f27544018de1134a375c3f787f313b226e41e58cab10d621fc64f89d09baf375c4ea4e158cc218bc3434c9f9076327a706c7310566328c4e84de193aa1fd46ebc5f7248136c62fb8e129aff1fd489140598436271402c86bd043f0acc4e8856f1a5a273439889c90dc62744088c77f0f51016608889d500b226f410d89c513921b5c38189d10e16268424f88110ade177c3c287af043e133a699c0d10b61346e4118b2706620d541ac89b9136226741e5916099f31fd47e0411180b21b5c4e48cf913a2346c0884d2d84362714398875d1b6104462b789bd093e201c2ef88231aa6206c26783311372)) (q (ReplayFast.packedGroup 6 0x2c243d2881714ce207c54b8b91100e0cc41ab83550696206c4f78a0b15ca1be456981e714f20c3430680af12da2a2240fc5d50fde2c2440f8a66a28f0d5c411481f8baa2c244018e13103e29e41ab860713dd44ce6418ab69613201458451298b9a43e605381008acf12742b384ce9abf1b7c34887ff1abd42e600b8b3d06c6029c77050a98bbe34ba851c80b10ed41fe3328b16a0d701640098011002a23ca827c059090a43ec35e86c11ed614d4141806a9d830dfc512800d145220cc777887d1d8141060ff9152801b0dfc440800ca07b03f41974fef8032040a7ecc6db1f8317b45fc4cf1832233c27d8c6db14493e9e25785ca9f0f1e345134f678e262d0a760ca23226e28b271dc345142920264048afa9c6f1c4c3eb4e338596112a07dc0fb00f538be82087d49c5718ac4284e1b87063c9a2a7c54f2251386604e8a169c2344dc5144e0d98262852705c6dd1c5d381e1068c74821304243444de187de21e26edc55d00e9375631c87829ba7127c6e8c78d178937165c28a189b5b1e3492a4d958bb234ba6a7c369064d353624f8bc49a77320c5134d2d942e0b8450a4d218bae197c3434d1b94a2074c4fe4d0180ca196a67fca570e862942678c0ab02ad338650c8a1513ba285c66fc33d19ab0f848924cc38dde3652660c6dd0db229f265cc05900224212655c691195532ce3488e3a99571b3436f86d9141d322e4b88a7c990b14b432d4c818a9e148c2be4c798bae1b6424f846d1bb530f607a85cc985f083419341b7836a06dc0b980470281308e58b89f6983b07d49314c1580b2004c00a801112292fd625c8bbb89de13c4295848e97673b045384b979d1a2aba5c6c62d12a92d3602382529687011c1284b3f854e017602c805c95df0bb44ec4697869a1a5a2eec4130bb9000e1768002844f16541134957901636ea3cfc72118f11cf639e89568f3b202c67046578f3a02143cf46538ca6019c32b49d9843202724eac6ef1945072e3fb920a804b00940e544a1806e12822eec80d22d104262ee810893a3009465942278bde089a4e6c035209d27262f8922c938b1ffc8a349bd9022322a432c80110c926e61a791a28a33023428c49b5928641aa4d8c80310dd26b634991f29353203c60a49a186923212331c5df0cc5267640690a892f31fec7c348578fee215a4abc7ff1b892556400903c925b17ac83f49118bbe3d9a46fc8151f61236636f89788f071fdc70f47578d2632022b4c78d23d913462ed91aa875720345c643018ff2476a179c80d1b65018e3f9806285671ffc46f422986ca469a10dc2a11fb1073e2ab9248821707044964099815644ca04bc4ef0aa213ca044c0590026004400a890080f301640098011002a255203bc0ab060101d602c8bba80bb004c7d3405b9522431c54f405980ba104c03c807700ea016c8918059136a086c4e280890e121c3438289d51f8a274479789c8812707ac361408980ba01e403b807500b6448c049808906960d244ea80971339022610d89c500b226d408589d51c6626e403c807700ea016c8918093012e267405d808901320bda085c05d00f201dc03a805b2246042c4dc8bb3189626f2085c07900ee01d402d91230fea17b408587e5103d042e03c807700ea016c89187f501120be404cc05d00f201dc03a805b22460e644d6810b24e50226049807900ee01d402d9123043627140e386bf0566274404487e505e6073c04c89d4839f017404b8cd5133a408c4d040898126086c4e28059136a071c360848513721afc69689cd05662744398808913aa200c04c408980f201dc03a805b224601741d58801038e255c0448911012e33544ce89a10bde069c05d81cf056e045c08e8f51030608a4851869b0f0615a204cc07900ee01d402d91230436271402c89b5038e1b0424289b9100236aa049c05d00f201dc03a805b224626a44078333012627543fa8c2300ba024c4ea807900ee01d402d91230fea26a4199880f00b226d410d89c5169a36b2049c9a90216276402e805b00b226d410d89c51c6637544e88099038e1afc049899d0c2248ec1c189a1056e27243728cf08127086c4e289a90132071c360845d012601e403b807500b6448c02c89b51c6626e440080bb09a218145c489bc89a3041c10d89c5135202640e386bf00ba042c4ec805b0826216472040998216276403c807700ea016c891821b138a01644da8e331372200402e84d1073220fc4d640938436271408589d91baa274402c89b51c6626e404c80930baa175c2f784f1137a26742498f4313920e0c4d086e503fe1d5c7a5410b82161cc457789b90c7201e403b807500b6448c6c3805c812f01644da821b138a02561b780be80bb01e403b807500b6448c02c89b5043627144d8805d13aa1c2404a88d9133a0cdc4d48b53012e21f44ec409780ba275404a821b138a01644da8331012d236604a83310436271402c89b500ba02fc4ea409580f201dc03a805b2246086c4e28059136a01744ea8e331372200438489b111b20da41c089a9133a0b6404a89d902161cc435f81c71a9d025603c807700ea016c891805d13aa26c446c83691352203c04a821b138a01644da8e331372200441f89ad00b6027246cc21b138a01644da805d13aa1c244d888d922ce276246cc21b138a01644da80979e8626f43848cc0812b086c4e28059136a) (q (ReplayFast.packedGroup 6 0x346c9a85357944a287c5138e6714354d5600d86d726ae1ae49aa85010aae142c2ac839f091213949b6c7050b964db29bfca8b151a2a245018a9114be4df615b877f0e6a1eaa9bdc141028605cc06c52c194a6299c9608a24a6b7200c9ad8a9ca6f3295c5358a29219a27ca9bbca8d0b062a6a9baca8b0d322a229b8cac9158e2a445098a45157a1fcc8da53658fde3a6a9aad357108a4d5438193650cba19dc9b85373a39e27829b8c3df26854dbe5458cc915114d5642286d726aa4d9433b884126db20f4986536ba4fa4da61ae8308a6cf29342c18a4aa6bf006c244924f26bd4d96041801b002e2104314865702ae019c24484d509c6158a9b1c01b002e18a40ab806709124d8627284d50b954d7e0e2806904c14d56422935700361c142448083002e4d529aeca1314de465c4fb535b9006204455d53598c722a1a9abc84501060f6400b801b091e4d56033815707be4d4e314865d0cee4d0a9a8ce4f26924d3e3fb86b0a69b357c9a5d3491c9e48cc9a25349955e2a545568a77268f127c3ce53458d621e7c51381d314194d0e7ed8872a683206c99fc7ef0fe22ad2215c42f08561f4a644c7f719114cf67d78822a6772b0c2b48abca6732b042b48abaa66f21c48078e3d202b405456053358fde2fe2999cabb164e2a22998cacb1582332455d532f859e4cb644287d2a6570de4929531995024c6456353299ba23f6c845531186f20c226e8cab9157e2ac454d93111fb637426afcab5157a284c6af8a2ca64f199454f5325a63e4c8e89b93218cca2a5298fc665152d4c763328a9aa6372a5c6578ab6a6332a7c5618e6715794c5e54d931595724c446c153139572332455f53119572127c53e4e4f9c9e2abc34c8aaca5d32b1c5618ab515221ccc974530f9586332455e52fda5fa2b12986cacd261e2b24548930d15794c3e56692ff261e4c4492392fd95824bf4547531190223a62987cab9151a2b14986c80b164d4c2e40189b8a613199454e5307959e2aca982c309061e0ddc06b5303950e2a2c5468ca7151d4c063fb87f9150d4bfe5418a9b15324bf631c8e28a5f728cc5208a3f1d1a28f26d7ca2d145628a45138a1d0c7236ba97cc8031486205454e467d8cfa23fa97bc1910156041297acabd0c662a8a1eec06700d20f72979c8030db6498a978c705179536ae4018daaa5df079c1b88310a5db1dfc34c86e10d991e3e0fe878f0d9d4bae2008448a5d31ff43554d0d9a1a16642c28a928a4711d4276852308b54b9e035927d25014b96298927c99b31c1c8f34c358df23362264c7a9186a1322971c60323fd4b8630192d701a216b42988bdd210a4b7e0f18310a5bb03d465c415d82ba146296dc7431dad4b6651a92d781a2470296ac3d909d94b4e3178d86a5a3361c51252cf8bfe413a6ecc5d50bf63762966c0f706ce0cb2965c34f11814b263ec83ad16ad3e9e2ff8fa6a58f16bc7b580d4a58b18ac2d552c385820922960d0cd13dd4afe39a8b02a57b03cc19652bb8e6a319295cc6ff1c054ade1c4832aa56b03fc201832ea567320422d52b183b62ca2957c29d0fa54ab60b981b2a5571bfc9554ea38e663a8a955c5fd19894aa61638260a54f100c03a835d080232e419552a5872e2d5a4aec0150022004c4ae52a389fe158c295845aa5431bec505529f873a2d5a94ec17b01ad4a6e128824f04f60b4a94cc35f185d4a5e7be8822a52b2eb406b806503d94a4e13d82d0a5230d7c8f3528f83c20c32946c30d06163b84888927ca51707a48f186c2a513160c40687eca50f2a845438aad152a16146c1528585360b428e8c79323a14a0e1b38bc0a5030334185527f8fe618e442a8063082a2e6a93ec3c9078e01aa93dc1f503fe32b451d5279819e01aa60dcc1b1812184438d52779102397293ac36f06da0122939c6010b9549c638a860b24d30db441a526786be478a930d26113c60cfc4ef526186ae0d14518525f93e20d5c5344d21841600f2667c62d1a4131ae54b8375152a31ac3c29137153e21f441d8a991066182c6678a72a4bb076c360525383b20c22927c20b0e3d49361de83bb00d549261fd8326a48328141aa8a60a47f0cec17181f7135148ee198881ca4671fdc3fd8a22a3d30cc41868fc2a0cf47a48338a08a3d31b6c37a8a0a835b2ad437a8a1280b301640d651c780b2471a8eac05923a9478e02c91e2a3cb01648f4509780b24792005c0590015421602c9096a0a301648424b8180b22e0281ac05920a13e7602c9034971701645c54e8980b23e72009c0590025004602c8010802b016400a4bdd80b23a223bbc0590eed1d6e02c875a96cf01645b34b2b80b22caa325c0590c952c5602c8b1480930164024404b80b2012a035c05900d51d8e02c8762876f09c41db4805900a2f72918c3ab155548b634886db0d5534d61b58d34a44f0164324864500d5488e0ba9160a4431fd41a58af4a43f0d848d1c0d1234532263498c88a4170a040f8520386d6412a88ac059002a44528fdc7fb01620bea8f9c73912e1479e02c81e722961b0429991e29b8717c46e151db87d229aa6f9c7df0fb237ca8e4c7d9175546ae3fd8002985b0cfc3f78c2ca34f01648f351a380b24584186800b22d30a040be83daa2a70a141418310a22f03345c8c373061523ee343816511f525b62e585d30c0e040240fc059002a445a403c5d50fde) (ReplayFast.packedGroup 6 0x3a4a3b2d3a10eca1c3c38888811ace3a045a786290b4e4fe23b2d3a107be1b5ca07935b26724cfca0887650b5950469c186291c8e115c6b3807f01964e5aa07c4010dae50342ea93d707be4d0499c540d8b9a172ca05ccb9280f03f4258803ea8033d649d08557081a10249f89401010a221c34094070e2e1c6c300940986da20caa03c4d508ee2d04a02c0fd00f9500e9c185aca8034e8420693f1053a0aa4042840907be4cea9feca690f1a299a99dc65d27ce1a049f687d3110a1c3c3888be50b9e03dc9fe933aa7ff29446018a64a7fb21cc9fdc80b1416294c533891f13dd4e8604193a0a7e33d641ef808501020a947238629270616b49f893fb0802391c31493830b5a4ff472a8e9d27394ff62728716a7f713949c184090e2e4fe672a860f105a0cac9fbc0ab02054fd652c8c6514554fc67ac8081270616b414e82a9010a4fc42ea83df0dae4f9c3e9842b104e10a418593f3a7722fe499c53f19eb202049c185ad053a0aa404293eca7df2b0c3c68abca7db4f9c3e9882711094fae1bb830aa7cf138c295857a83df07bc14353e390364ccc5478a7f1a4a2a729a9c01100394cb60ff8b0c9eb321147ac4ae395c6290c1998a6c95c72b5457152ff9c7e17c45394f59907a4cb49e293c107b2155c97f81930c4e4ea42728f590ac64d4c3878656a6a7189c0c9938326a6195a7acc01500223d6424753538b96103420883df0e264e5c1ae928ca5ff4cb41ec855707be18a40cd8411081a4f8c1b492ff0e2a47bc9a98cb8a5ff4cb41ec862903361034208855727c619749e283df08ba1b5c2468491002a01a433b856127ce4fa497f8872a7d32ad4561869325d14bfe40692fea7cf0da498086d711021c443e981ed084a0c249f2cfdb013a4e0452d53e3833619741ef93e3002a00445ec890ca7c7197433b93e1a6b621ca9efc87f0fa54f763fe87f315654f5e401880b15754e0e0549382a79f202c96053b585c2160c74252fda5fa2b22996c08107be20f499693cf276a10049aa8ba326aa4f041ec845d0dae18a49d484e50b9621cc9d393d59c9e4ba498e9137263d4ed620493c1107a11749ea84e50e2a4ed49eb53db9ee6214a9dac081010a4ed49ecc5cf0d014f5e36b85cb1fb6393c44392e9176a4e629eac83d08120a9404083d90e364ea41b6862906564f4e0408085276a4f462e28680a79f4cb441e82a505520a740408085278a0f642ab83df0e1e1c443e98491275222044148069278618a4204832b03da1974340830901ee21cc9cac7e510162a245058aad144a1a5c4f7532da7824cb438b84e527294f3689b8ac4a72b0f7c99c880317464ce440185cb27394cb604083df2672200c9968ba327294f2e4018d5b15214e569e083d90dae18a49d484e50e26172c9ca53c9952238fc54f53a9891a124400c8f58a65b4cb49d48408a78b138c2958490a7534f1415493551c9e20f498083df08ba1b5c99c93a906e20c240e386b11ab62a1a9d4ce4f07be117436b871d09c610ac18481c727514f1e36b83df26724d549e0871d09ca172c5668e3d274d4f1614e82a924fa10a429587d2a65b0aa441e829d08024f14295932ca78b20f424884e326594f0e033806907b54f0626a845509194efe53283ad144549e60ee82868aaf155c9d08013054601d493c86b903894ef655c8a0f148227cc6c68a9aa7734ee49ddc7ef0ff628aa9dccac90fea28b29d0c19b03264e843145279908249e29dbc2b714c94ed62008321269f221c41952798aae391c22e927907be4d3a9d9c7ff0d614d3e0e3883d0dae4cec9d38e4f269d4eb67b993ad15694ec643993af9006203c52153ad95861ccc56353aba4c220729d4c6b1274f2ab42b48aaea74b2a2c51a8a87151a2a24501878124a94e8e502925914c14e864208e46a73f02748398a58a73b21cc438931d0f0a4c7a9cdc7ef0ff22a3a9aac80b101e28f2980d301156a1ff45484b21956a2b1c5908ac2a4f349e4954c19b032618a293cc01300ea0a8c0e24557908a4d542ab84e509ce135424284811082020c0428411081a0f7c04280830dae20f42d69385255219dc7ed927927364e52954c5ad270a20f42e58fdb24f24aa49cdc70f24af4e6452d8ab524ae28b29ccd233013a2944529913714ad4aa69cb8718a4f3005c105836506564aa40eb927902054e5e36b8713272b3f6c41e93871eb64ce43fa809d0bc229329c2d36b01a60774035538382da055a2abc083108a0214208840d26aa4e0c35c848726d620f42ab867710824e149c9cfdb0dae1c0c9c953858dae4e149c7c7072715155e4208083010a104420686d70aae3f6c9c7938527271c2c98c93910ff602745248a4d14a64d1c52a5391a6ae28a29c2c71f249e4e141b2832b0096048409585aca71f1b5c383870327154e362ad87d2a7173f6c9c49387a70e2b2452d938b14594e2656d8a7f0bbe2a722abc083010a1044206905b0096155c9c2846588ca49ca9c2c71f249e0d94954c1c5255209222abc083010a1b5c3838703270a18a42ab85cb0baa4e1c5648a5b271a28b29c3d38727121fbc51553858822416c00b815717f601942d682610baa071419285d309264e149c48ac914b64e36401938b8fea02729c4c7fb270f2fe455d91b114b14e16512879d144d4e0e04188450036005c1ef848b00ce14940ab9352a7033f6c919809d142e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b2096c7650d72189c2c084870aae11fc95492ff2686104403e8d6d277212140428e47053a0a9436b94030c521754096940526314d0e1ef93430cba4fe69eb8872a6871ae424393b5090a0f7c36b934327174f5c9ce5343a772416c7be940528614bfe3b28581090a11fc31392a90d72155c1ef86d70e0e4d0c208808500fa12cc97f938a9adb49f46b6538ba55210440428e47280618a42d380ab237a174c9c55343a7ae0f7c5d19342a76b0d740058308a6871d943838581090a189c95486b90dae4d0c95b938aa7032b0453f8abb153a339634c8ce4a48f29ec5068ab715324fe44f845818c4e1d9435c8581248e1c2c38493812769501e5618a45157a410c5094efb90aa18e45458efb15194ed69548411010a2f947238629270646f4a03942126aa4ed2a10d4211522200451654218ff61fe450e53b5a8424ed450f54219cb2000c52a9367145e3a1452953b5942e28545138a1d276a2892a03c5d30b96182404c53b1a75e4e7a999cac128662b2297fc65d2761491e3b286270b02491c32e9420a48f4aa420880851c8e0a7415286b90c524e0c8de92ff287204b635c92470e1a2f942e985cb013204b40958248a48f1b5c38f84d5248d4bfe36b87050e0e2f94923938a9187230c54e51f194a647c44fe5247a75e172c2ea93868b03189c20092a90eca1ae42ab92470e061c2c3848211286a160497f939306d22cf418484c1061a10a40928ffca5ff100433b8c15254e022440594268b031c2c381865706d21c2435c862927060c349c9862925fe501c8f78cf10b8e019c2c08562a48f189c95487650d72155c1ef86d7266650ec9ad92472772383c99c49d994b227645085247a6b64a9c1ae83090ac2154c2128429159a1f4c97e9247164e2a42a1dc4010dae19dca088011182a44549c7c5d526694cce31392a90eca1ae495b9333271e50e636b930ca71f1b5c382938ea86f296c0018a2ca6671d9435c92a90c4e155c95b934326c21b5c99954358a4a115c2445333a7ae4ccaa18cabd15922b1c51689f706a22fc2a02d3d710365012a03c5cd280e172aa02ca5915824aee56292bb14554fb6529878514ad4cce9dc93d30b9a17549f6881b26662b04a188a7ea7a703dc07e803b0c3211542e553438eca1ae49548627256e1b5c382870726854f466788628a6874f5c9c385d51af23df297fccb917ca174a95bd36b06ba149418693830c5139ae51b8e6b140948de93e830e9f33175c31c92368c4f20f495b92a9081a02142ab829d05461d9435c8f9908fe121c03e92ff0b5a189c9e880aca5ff032c06483d7050e01aa7ccd2b70cba4aa4206876507be3e64381870b0e124bfc9a153cf949a46ac50f52ff854a10241ef888727a6432459e93cea36f43344fb4f99a56e19741ef93e1236e155c954840d053a0aa404284090eca1b5c9f388850fa64bfc7cc93eda7962b2297fc4e509aa11e4a0285ce9f334aa4206829d054a102435c86d727da3e6497f543394fe2aeca18ce8d15894bfe9dc804b04924fc404e8daf148e29641a592fea7db1b5c19892ff158229b451592bf15894bfe9dc8f46a36f4adc2ab92a9081a0a7415282a9010a10243b286b907be1b5c9f6935b236e0d8418680c300fa11e499c92ff285f1fcc3f78a90a5ff197440d92ff27ef3b2c52551b7a5521034152935b0812197435c83df0dae4fdc19891b72006296a8dbd35b236e4ce29fcc49f1cc94fb62048cad27ce22143e993ed27ef48ac19553ed88120f7c36b833106420d7c9f684e509aa173a9f6cf7d27ed4ade954840d010a391c2ab829d05460a9415484090eca1ae41ef8629107a4e0c95b85ad08fe121c9fc807d01560544195806b06620a1c1eb8b6506c2175436b93ed27ef208c9fb542d94aa1cd452b53f794da2844562919713e94aa60418e4725514ade20487650aae0f7c2068085054a391c3149383256e0064055832b27ee50b43848b3d272550b619886b90dae50b418793c309121c14986542d9fb64ee440e9338a7ef174c26a84b2a7e3200c97e52b7881a0214723862927060a7415286b900fa05ac0ab845508f205bc18793f127260f7c9dc933928464e0c20682a508121b5c383804d256e4e842ea813d827a0c840a252b7a7ee4ada9f8c40907be172c2e985d5064203dc025824927e21c0c9e7d3cf2857509c52d8a91145a200404e5427a82e46ac52a8a4914a63a3452b54179452289450d8e8d144d50064058abca7e31b5c9f953a1a7ae206a3b2c8450ec945565098f5983fe45523b2c83d1eb24e842ab94010eca505c20893f1282e4e02a10c3df2761505ea1093a1282e197422e83df0dae509c4395429813a506691994189a37346c50b54278fb2203454a8a9f15323dcc7c554178802505ca08542188024e841ef94212845509605391eea8473f6c9ce5421a81a13943008716a83f29545288a59194e295aa0ed3b90139500ea0186289f0f3e1c512541b95662b0453f8a9d1ba62aeaa0ac35d1dc11d969d0876508224fc49c0c65d07be4d544394765a8023d649d0855707be117436b84010eca1974a0a84e50b4e505c34085610aa610ac9f0871111021f4c212830b27014f963c68878a7034e049f29419956a1ffc51654178baa100433b86010c06004460a92a72246459488a83511c39505632e94112685504e4408b4ea82319dca07c0150022) (ReplayFast.packedGroup 6 0x51cc259808302ae5014a3bca5914860fbc99c5475870e0c2aa39d3610916019c6b385310c5251c667892250e3951be0e98a2ca8db005c0f6546b8c5651aa957cac9142629141a192aea8d74f3474154698f3e4d0456048c1a6b623043cf945aa8cf38fc54a48c1958223045454e83a4de21543c18e8282572114095546590e2518ea3187850f022adaa31cab90f1a2afaa30c3750615517e381870f091551767d7881ca6872acc56086932685516e5438a951c7e2acaa2cc5f71465515e51d83391445515638387130915514e5629451995e2a72857d0af1529513e2b4931ea897512c564532da7ae2b045088abb158a4cb4521544d947e1cd4520544b9582284455d8ac526fa29b2689c77f1a25512640d92fc825721040955447945e27f450b8a53149a36344f050bd8b4642f2a1dd3b9276150b66548a4ca7a729645e38a2a825b0d0c402412b825a187c0954d3b8fc6202c54489ef12aa2892593d43d10350c865398a99152e3a3454d4265959a208c97e413d9a7650b4428412b827a1ae409685310c56099400c801b08aa11e423f883d064204ac3859433164d36d6525800314392c9ea15880b28022a2455c8e29156d04ae41e86b90a6218ac1ef86d728661c7c59385cb0ba64f4c0cb840927420404208807502560df414e8248964f4f5ca1093391b6a2c9c69dcbc71a7628a29e9d3d30ba550ce18f865aa7e70c3c184836101ad0c86132812d107a04f423f86b90a620f7c383870306414db605d859a9b6b292c524943b0bb22932593ca9115022a7c2ec8b268643196c190831f82f605f41874265827a1ae409685310c564db424285a90b46191c18f8db504ca10249d091bd0966172c9c942658d720f7c132913327e62af48e48ac6a7e71fec9c5ca2923922892899c70b2266027452a8a5b1906295a899d401101644cc55c4265a76a09926dac6470b4616a424286b907be1b5c38f8db5274212cc2e5938aa743020ca194db5837236d46bc938a9b6b4aec9dc86239efa4e8218fc12d26da191c2d4813d0d720f7c36b87070e060c8418f91bd08110c7e1ef8647064214c49da831e86434f5c9dc809d14aa294c52c878d16490c7e9eb8647090a168c2d483df1b6a172c9c4933927e6489c323830d061e0c7c19082771036071431187ef015a24526dac4b3010615446da5445a772510e40d92baa883293407289e0a5df49f4977536d827a1ae409685310dae31bc85e839f09aa4db2a1fd43b013a50f63fa87f3143950ee5938a4aa8730b847425409a44228b29f3c361061904f6420813ca73b02749cc8a5aa72f0e8c1ce8a18a5d31a440e552af957a2b244028a12a4df294486fcb8514c904f6096861f0279387e93e83109b6b1034442842b85524aba09ec12d25d2191c2d185a90a6242cc31585cb085604f438787151fb636d41328375084749f41854265881207be4438bb4827b10ac09e812d0a6242cc97485a30b96191c913862b07be122c00d942304ca1c447408fdb1c3e0b2c44088331762108c0f74e1f881a10240cb8b3d1b6b506404e8a5514a2387c52d442b825a14c485992e90b46172c1ef942325d2437c271812d0a6242cc2d185cb0dae191c09e92270b521c4c6da933724fa49bc20880830f4610ac185526f8a620f7c9375337a6b610ca937d39724fa47e26dad35b07be22146da50df825a14c485992e90b46172c99b4db59be21f4c13d827d05920c3c219d3cd013a29545288a5b14b2346c39c86931b6904f6096853121664ba432485a30b96191c91385a90c56021404082a9053a4f9c2198019003611dc99b813d21be4eb438d931910a248cc0f191bca1bf220486f413d881206d409e871b110e502209ec7110fa60134414813d24dd4cde7ed83df0dae4e2499b4433825a4ba404293e70a6242cc2d185cb244e191c22e848b09ce10cc3878fdb07be4e72219c2a901021b5ca1c84091c9e4d6c36b83df159e437c2159339274e10cc9028f5d1c7950e69ad829d0552100444287d31c9e2b3aa19c085082150c652d8a4514de2af44c88a12959f4eb49e6934310361aac56753f98bc22a7a9e6d33f15661fdc564534395662b240e58ac4a5d320f497452ff90fa3f52974c12d0a62124422e92ff260218ac36b92e90cba0f7c9fc52ff88ba04b429883d927824f14636849109ca139c980862b0dae4bfc9a192e98e1e393c9e392e8a687172c3159343156a2a4454f8ac90b06176c7365343a6024f1c1ef86d70e264d0c3be935b10e14d0e00d8563002a06340cb930107be4ce44289343080610ac9d381430e723ebc545806315314d0e20491ef0662258297fc12d0a62124422e93010c561b5c72793430e1e4bfa9a1c12d0a62124427293c10b963f6c36b934315222a7c71f8ac8a68704b4980862b26864f1e9d68850a68704b429882a9053a12449e287130fa6221420093c6a5ff4eb442886ab156904b6420812ca553469c1874d6d8fea1fc4511476595662b249e68aba8c4f28ec1a289ec825b21140964581a6aa24f4485801d11fa4cb4480455790264cb2096c83d0c4e4aa43b286b90aae160423f8485090e04b497f8411010a01f42598d6d26861a04a13ce550c02029c2e75343a4e64e4a97fc401276a4e4c3009411281904b63b285810c4e0f7c97f9343275e2e8c09652bb94b22b0495d8ac8a80b2fe42ea8f7f018a)) (q (ReplayFast.packedGroup 6 0x4e02a5bca5b0c72292a997c08100d2020c3d1932ea6bf294c1f18a6682a721040418e4704ca096409586d702a612149af84b3244a2dbca51d47729864c62a16d3d726e3518c6344265833209929afc841025609640a984850e3d383e1f48a4698e31fbc4118a13068629120a9c0831c8e1b5c0a9870d09664c3433c85d304cb064431441538e3e09949d780831c8e020435c86d7090608549b88e0f11064b2c0a9867926bd06269cf886e82a718a46388153031201ac03d844704e607129afcacd26ca4bf2707d3af0dae52dca518e0e84cb020c72380810d721b5ca16935f00f6054c07c8629065219e41988264a9ab342c52b542d8dae139426a930d0cf2172a9c3d36b270d31a66348dcb2859534e1f49180848f1d141238446a9a32c1c5214e0fa736383aa67c03b007a0ea285ad0b514d553361af8308a5971b5c242870d09064e6c93e8db5013a27644fe92cb142d532e54b8b1713dd532658b89f084db1ebc13687a89bfb299c6fe8a0aa98f2934a62d4b9178d530e9c49364915b0eb4523416f82de22b2a60c34b17f952fe5268a3714c20f8473554bd946634bc51e544b903a512aa5dca89150642a4538495182f225429cdd39b285e2b22a5cc639150552de52c8a11157629b44c88a4284b320f412c54ada95a28d29dbd3b7141152d61708a42a9671ffc17d54b1814e00eaa57c7f1150d52b61f08a5e994f28ec51f8a43194e290212cc84104b152961b8830ca83f0ce41a889dea7833e24520539fa6861e145208f8914ad4d0e5298f891479414656a881c83af075c124467d8022305404480130cf939865638a9f1db62af263ace6102820df40da4acf94ae2f1c51444338e86319212cc4330256117436b94a504b214c485e93432166200c7279463159e3af443743d983c60c2212cc3d908ba1b5c38b84e509aa12042d693c10b962d0433c86772932029c828820918ea43e4067806b03ae09640e24c75a7ae4f344608c75273d4f06a11941f07de0f8c9e08d21147a3c74a55ca3b226e2902690d22518ea029c69053c194ce4bdc5379303a26e29aa1ecc48d09ca123c03393c107b2117498154a7a8c621ba981d3d7279a1b5ca539303295623045669448a9574f3419883651e8e51eaa54d22506be0c9c11a820b007a029c0dc5303a6064f5c6ad9476a94f1b5c2e5862928464bf4a0f8cf107de489451b8e39146952962198718a94719e49b04433908210caa50cab30ffe28aaa4fca4707d228ba93cc0d3019649f4035927900f552769eb93cd013a29644fe8a5b142e526e1a78960a933173c0538e92a92f02143405495a4aa467a634cc6914c1524e9c1830e9cb32a7c55e8d2f150134b672c8d2ca92307fc521548f953251e45cd548da6b62b349a09476841f0ca4193803b041e32e2a39c3ef146951c65668aca886720f4219546993d217944f2545d9f12290a9f0d3cd10394e7e198881d28f5230633b86790b9e3da465c8db91d2510ce460865d279a04ac22e86d70c3e4f8427284e709aa138c38993d7086638f4a3b939f17f220748ff8acd0662123c9e585cf00ce4cc408f8f930e8a0e5ca2e935910a95176a39879f06862832998c81d066219740a2830b22d610f421c8c310fa538f69eb93cd28ba51da219d3d70c3e10cc589933723fe0d84566832703ea4cc2219d3d70c3e4f3471e84810b5a10cc7ae86770cf2173c07e9051007636e4198881d14b251ec9c2809c88674f5c2199471268251ea71ed3d708ba38f47ae948d156651a4564548d9eba2b2a71ed3d70cba4f3433b86790b9e03f4828803b1b7221cc71e923b291727d42f78a8e9c7b4f5c219835d28f638f497b53e18c3e4f3436b848b091a019c38e93d7291219dc25993e128ee2fe440e85d51efa0cc42d691ff0b9e047c1ee874515ab2b545718a14a7c31b5ca44922524064f82a44d38928a94f867be94550b8a187c9f085aca8ab4d04a0d53e18cee19e425985cf01fa414494c80d4a5e717dc5244f1d94b60fbc5224c6d828a3d2478e8140918323049e686d725e614c485e8c6d0b5242cca2a85cb266e49f4668830b1eba0d749f052f3918204ac979540595022af46008a9ea7c32fe4a3b52f3a79a1b5ca0292f327c21394389936128ee4cdc8ff8f5d17f14f869798d67091618a40338cf127c1521e52d8abd158629143c68b06a7c34f3422e86d727c2521463dcab3158231ec56454858baa2fe2a39d47314754f869e686d70b9a4e2474d8a59153a290c33283ef27c151ce51f8fad1f154bcea0286d728e64bcc2728713090216b499b947196e251ae9c280cb0075501636b848f091a0f64033871326c218a467893d7159a10cc5b88acb28ed4bde52883e314c94bce6b3848b0c52019ca3848c1a79a1b5ca02935b25e6521427284e70e2651dc9579337275651ac8ff845d091e0f6446093c30c520cc493092f70616030c0b58142a90b4bcca0286d7279a520e9c48e9b28ed4bce09592f328aa019c292853128ff18a46789224a5e750149ad86d702561c74272947b266e4bcc2988c6d243e51faa40ca5b07c629ba979d47b26b64bcc8ff947f9eba4d02a3ec78d1b9551ee52c8a6d07c64ce2a3cca5507c629a2979c45d091e0f64033862919e20cbc19481f50662230455a8abd15922b0c3c692f2a80b1b5c9e6812b26c2359c245848d00ce14c43148cf10ba6) (ReplayFast.packedGroup 6 0xc342d381ee8643054c384870b0e061ae4095839f18de50d4033806910820c841ee8d3b26de1c24385870306d20c9c194928519e21104314939320963ea269dc7090e161c0c69d936fa6aa50aa69dc7091a7620b41948cf10c5217149c94d3b8e061c24385804d256e4f4433c81b5285635f44058ad51a754ade3849392864301a40338709286a31bc38587030d721b5ca5c837506120c34190935526de209c95b80c30266112416882990536071403e536fa6aa4dbca2193d1a7a217329b7d355009a512c95bc0d70152510c314432186ea51a42609139256e07d498c936f0b060c82a5cc0672786091c187830901520d8c31494858cba3e4aa25c375181210f4902826502854ade7ed8f45256e19746ef908b262d4f8e5568a0b14ce24a45124f5586623d52974d2e92757283c535898514814ba69749387941229944c88a3aa65f2f1c51242d585aa0a1a81cca6707c228f2590ce4f0c722c826efd03914e617ac5414ad584b22a22191d4b9153d09de31c8ac684b318e455e4247861e0c241bd80d682a720f49eb8153217a14c431582590d721b5c12387050e0e31bc2d4922715aa296455d8a111bbe4ee491b8a6d07c648ec187830d04ee0c8c4c28a428647187c2e680fd06460714486523b97362a726efcac9013a48dc8f44ad595aa4ee43f7923714262a046ef8a6e95ab512c32493d715aa48dc04e938695ab4f5c56a93d724760c32977ca5b153e29bc461c6651805091e9eb8153217a14c431582590d7204ac22e86d7265e296455d8ac50f0a4eac637871f14fe19242d492270ade230c12393b925de06e4750424791061c7c5648a590c562e1453682c7192a091a461ca7f2712230a9d5cabb158a1e145648a5927ae1ae4242870d273627645c28a6d26d65342997d3d702a642f4298862b04b21ae409586d727c631bc38f86490b52489c441932f27560b1c97793b9048e0e5c42a8e011501091e123844306fa06cc7d480830c9a12cc2e853aba7564ee43f781b9157a2b1c5378a81148a17dc19f8bf0a7574f5c9d58ad5903620747be833115aa03dc6bc916b027d4eae9eb81b91b324eaa997d3d72712206c9dc81b9265d4f8e35c86d7090a1c349cd93e327ae31c29f1c53128654e5e42a9397142e4d8e6c38a46915b4e5c4568a16a3d32e14536507393fa294c52b91b5145d341e5028e3f1405054e41e815298e30274a4248218f0a372a311cc03216a21ba0a9c2590dae210468387050e0e4d8c0a994d5280e1fbc63893d720e64b8c3114153a6c6096468387070e0a054c42086b90dae4f8ca6a939b286a122403393d729ae1974314938319e217348f48820a9af4d0c6dd8a0d025a28faa6acac114222aeca51d04314854d8e12c8d0727ae1c1c38293632772027452c9387949227f450b85f719f14d8e12c884102a64e1c09586b91a0e1c143839363090e4f5c9b594a314b22b0455d947d14d9528e36b82591a0e1c14383938702561ae40a99363090e4dac9eb92e31efa206c41187ef14de0d54509548394aa2b0c5348a0d123e27c29b1d3d70dae4e6c24493630cee12cca41809d14b252164fe905d142d520e033946906c20d7430c93c30b9e03f49f95469a09613029b1c48900ce50d49b1862919e2174c19784b3010a08429c3c2591a0e4f5c383870510821ae436b93e3090e4e249c3947b28974e249eb881b0fba1fbc55e8a9f1502199490a5445864e048c1975105a8d244142f48a72a87729241f18a5ca7c7096468393d70e0a1b5c9cd93892762206c98453b1a7124e6c9f1538195de28aa965c8731b5f36bca3c505180ba32e41964daf8f1a4d7a683c1531082096409586d727024ebc965944b1b5e121c82888831a0e4ee4a1d92bb103a206c19885d51efa16b4067806b058e112408f8c51267b173494bc55d0965341e82884870d72341c36b929714b251145605297a5c63df499e5051a75e1b5c94b93b920a24aea94bd463252e534452c5297a5c6498494b4dafa8964b2c9d786b90dae4e6ca1a848900ce520c9d888832666528c1ee8daf048e06cc1be84430582521433b881d0672467aa42c62919e252142e653b18912019c9cd93af0dae4ec4a51d443286a18a49c18cf10b9a0c341b98618a9074e6c9d786b90dae4f0c999905124760c22a25d2cb0dae528a683d27d1a0d51165628c7d1485510e32e8f8f9f1e535452a532f8fde2b1c55e8f1d23914b2e9d786b90dae1214386939b265a4cbc965881d06620c247e1532fa65e4ebc9b0942d8cba3e329c0c84104b204ac9c0942d0e3e4f5c36b922501ee52a49dc8f7d288550b635c86d709ca1354242870d09064d84460939b27ae0cc4a16936b290550b69eb939b28954e0642082590d7204ac36b935b2702535ca6e8487285a4ed469085ad0baa5112a6ed4350912019ca31935b10de51fe32e947ea9b7295c0018a28a9b3197431454d7a7021c7a055c0ab0075520e40e89d8a8934e6c9ad86d7271251229c0c84104b24cbe36b84852619054e420825902561b5c0418e4704ca054c382870709662dbc997938118e34e24a3b8c7129054e060418e47090e4f5c38382650d7204ac36b832f03ea4e049da93b92987027452a8cc914a54e060418e4704ca04ac19483310e0a1b5c9c4882328f54cbe0418e4704ca12cc5b7939b091214aca418265265e4f5c9c48b71287e))) (q (q (ReplayFast.packedGroup 6 0x4daa652d4a5108a2104638812b194a19749eb92ca994b4ec46525491868628d2652c6d70cba4f5c38e8ca529da19e400a8e071f4a4d046ad93e18bee29c29d8c6d708ba210432e845500364f5c38e82cd276219dc33c80151c0e3e949f08331268217547be85ad0b9e47fc090811f2a16482ca7d8249067207d451f8cc914794ec69eb948898e3197436b86b908fe11f438393d725964f5c9cd8c7114b22b0455d8a11013a33249b5949098e34f5c9cd94d726d631c2652d3d7276131ee51a8ca513cd1d163a293cd0dae31ec198880327c1542e36b93d70e3a0b34220833106ca4f847d252cba59621baa84c78113a9541e50e81d31405541643994f71a16530aa81ca4307d229b2a80ca65182628eaa7fc1d3191153f610682aa9ba72a0c5388dd3151153ee5118a2d0f3e289a570cae1067e0d0c4ff54f98aa615843e954f794d2304c51f54f5a8c621bca00880b156e1e7c55654f3859e1f4aa78c209055553be505878d141953b632e8677276153ae51f83e914d1487690e88a2a9d30cd465254e784b6071298dd31b15713a1616c8e84a9cb3b6c55f546fa8de284aa6cc781158d530e8ed8a40a973299c1f48a3ca95309dc54654a5908a0c82a2dd04314894e9e51d8a6507d24e9aa25c3b919a1511e532873914d104e618781390611511631c8a8aa84f2b3497e93e9a6b64d029edc5ed1e6d4f46a2d93010d614d465608a6924b228326d6ca97140a2a646d68a36a6672a245018a8b1b5a28d2994cab915122adc12c8e28a64b28d43fc8a44a267206c9994321907a0c82690d2f7274d23065588a95195e2aba26ac26502050c860a9832105aa04ac22e86d709aa1c3c388945f1ace019c29888c107ba3484413860f0c0220b4991913308894c8e4208fdb28322c8404e832714a642ac52a4d21a83216b46908881169e3fc49aa944b1f070274a234d218b5a34849e886770cba12cc2e7942701aa03dc7c94d21908250646908f55a696501a690cfdb10823484a2281f52985348606a8bfb002e029c314832f042231ae0428f8291831c3ca2f80690e22117436b88c111020dd441985a70c1e180418681c724b644e4420935114b6284c5228f1d153e27dc2acc2e10ab12306298806900ce359c9e188c10b4e20b418548c1a2c616b40658c6b27a219e433b84b30b9e04041b188c098d721046358bb516433f6c5904c6b9fb62104414830924b644e4590cc69291e3e4c3c6931e89ab054c19082d502561b5c26a8d670916019c2988c6b07ba2c84690860110823742690c71b06fe1b5c2d688411a423744a2593d10cf219dc33e84b30582173c08f84409ba34c646e8932526512c8636b88871eaa18044208b2126324ba698f932326393d5638d86d70b5a20cc1b6838328962feca6c8b2098d7359c24580670a621c6c1bc8f5518d6169c413860f294a090422491339f523ae43144c6b8e361b5c2d691ff108252a4a5c93551ba231ac3328f8e9eab4f0c443830b0b4e20ca26ac2d502a604ac27284d50e2a3d548999419273a3f6c9aa936106d22302899cf55064212040a9871505aa0dd493e8f49226616a4913831103ba49e603e807f00f619f2899cf550642120493e815306ea139409585ad23fe034c035830904ea09ec220927903653d560a9871509ca0b54443913328324e74a00880b1066294c5568a0b1eaa2892899c15305aa1c542728887176a4f1c22e86d71f2644cc97453c7957a2ad45638a13148a1e1492a52e99f264d5498f931d25d24e9689b8a50a26719749b04b2190823f6c43992f729024d7c89b8dd0891b0fbc8b643d7a96247ba190c2d502a6117436b9301091a1c3c38a8321273a1f84a00880b1572072c556432182a60b5424687150e1e1394247812b0dae1174034930107ae2c8419050bd94760fbc9d34b2186ea4c0422e913924b60c241cb884127b64fa21ebd301110e2ed4190c841280e4e9459093c685ab20f40a9870b0e061ae4190848705aa42f42d483d72265538e52d8abd29c32b1c8478a44a9bf17e48495417a35628a4512908f14294dbe3c286d2a2671c0c31587090dae210430f939324e6124c89987d90fb6518c7a586cd15793d2e3fd94169c3f1e1460f43d78dae0f5c1ba8e1e87af221c5da9355108234ec30f92730926518c1cf89fd14a628bc0ff8f4a873f518c75042d58642054c384870302560e7c16a884107ae16b4a6f92b726de512c06793d10cba5376a3194dca8972feca258628a9bf1c241b4939306523da4825936f01fe2fec3148677041d53769aa886ea6fb27e45918a1485ab0e7c19081530e161c0c36b884107ae0b54a03935526fa46ac9b8ca2513f228644c88a1487af1c24300939285ab054c381870b06420e7c35c8709090e21041eb812b0dae16b416a8bfb256e4dbc314865d26e25004a68d08b158d4dc69be937110162ae455b8a67257e28929bec9fd14a6295c523937d14a94dc604e87fb21ba21ba9b7c1cf0c4a49ca16ac0cf018a0dbca22806b007a36e40e182d4873f0c8424381530d720e7c1ba927d061115661a0916c873f0c840a987030d720e7c2ac884126de1c242d691ff01a64dc4a5cd3d1289719e433b90f90966173a9b8c7031a75391e5348a3f156e2644506455982a61ae4381870906420e7c0e788411c8e15649398d3aa6df169c416830c9a774d549b8439f86c6) (ReplayFast.packedGroup 6 0x21bca6187852971506ea318b24a0b319749eb90591589500e54093fb8c7229c29f4ca81093e2a7a9f0d2270b614f769138490a7ab1974a53505d9426417451653d183ea2c329b0c37325cd44560089114a66f004c00a801112ba179448453239036208c3f78a1306b227da986c5ab0b62034430b4f558f2e22aa71fc8ab11a60af2680c4911035196e0348d00892317b49f0439f86aa201216ac5691581054e55d879d158104ae41e812a829b2a2471f8a96825705340a9812b0a620b54248865b26c23d5422e86d710820e7a32dc15305aa4c0409585310922053431586d710824d849eb865b0eca4eb442893c88cb7054c095853105aa124438988411c9e4f5c0a69361108a117436b865b266e4f440e3831e8e8b29b41d68a2a85ab20f43a2812b0a62054c7aa884505aa11e435c88410cb60c7c9f44745907a1d1274dca5514a6291c6508a2e8e8b211416a847908aa054c0a686d710821d1498693d727363a6a3a2c153108a0b5423c86b902561b5c383853128661d128f4ca05152e2a6451b81ff1cf53e0e8f48a589ba315bc5384b21940607fc51a43219cf61b4c24f8a7a82a7054c0958647029a14c436b8b21264642cc9398841108a0c8423b8dd09643054c09586470b52168c0a685310c561c0c388945f2166006c9398841108a3e0c9ea8ee106c62c827c1cfdb11022d3c7f88d971f054f56a0c939722654ec634c86d082a704ac2d1814d0a62054c99190b30b954ea62fb8a7aa69b1ce45325331807e00ec2e84153a7ae04ac32386d726462104422815308ee5222991c47f29493d56381870f09213c4e5468a291002536a652ca0f15722904638c1ff26252e2656387f715612dbe4088f128f6f395c50e87fd1445138e22388290881115e5248a0114f228cc4c28a5c87bb29e42f88a88848f3eac1a1945882df4f74a578a8e829b187c095c12b08ba1b5ca52845708aa138c420883d0f6e18a4422814d02de091c1ee9361073f0e7c6af43dd88ba1b5c9d4826516de1c6c91294dd073f4f54990424788aa115c00c86b908f211f49f48c71194a09945b78b872632357c7ed839f263a4c7c52a8e8d149105be0a684550dae11fc23b92731ba1053622b801b108a18a400c816b08aa117436b87030e1e1c440b793a9092202040a6826500d208445b781ed065e0f749e182471ea90f7636b87030e1e1c447ed888107ba0dd418680af17112fee52d8a9f148a2a4417092889713377c9808b89280d0f7636b83dd088a20b49984931a51a28b20b7c71108ae006c4228629003205ac22a927308f605bc498808104ca08441978b209617183c8ff49318e221c0c31486d702ae4e0c585940300ca244c416932282df1c4438188811fe224c45fd85ad105a05bc222844904fa01aa3dbc8450f6e1974a52884109c604ac22e86d7269a021404093b10d024feca7a4fa9a75a3ea456353fb8d7211e438593e927e20d8ca3453f1a6aa3e3a9f4c70b278b50aca10913310164ca26e9ce4f1ba54ec632e845d0dae11fca7a534d8cba357c9a5c6770cf200529a2ca5b153e4cee406809ca51b2a445098ab50d2e27da8d9c63914693ea65618a812a122ad26e9c6ab2691357e7ed94a68f6f20f43db4931a4fa0dd48d989308f6f529422b8841108a138c3878711009a1c0c32e801b003204ac22e86d71ba61edc980849100ce01a49e1916b03da091c9a691331abe4b2c6be93fa9abf4c046af47b78256529400c801b08ae138c42088451ba61c44387870308ba1b5c3db860f0c023e045908b8726991ede271812b294a006400d8457108221146e987110e1e1c0c32e845508ba1b5c7c9928d176a47fc89c8b870f6e1f241088265010a4cec7d49480a51b50649a685cf226603dc7d4513394b6500404e4fa9a7f64b2a6e9c7110e1e1c0c22e86d7110244cc9e28491266220b46e98329064e09942e294970421374e41685d500d207b498086d726aa501c7d4928d175a02bc3048b89a68a42f46e9879f17122a629a2ca550f3e29427d4c06707ba4d2c22286091f514cc69808b4f17624d54a03809d14aa29245298a5123e6292a899c6d72266183c300882d0b4e3f6c7c08ee106523e0ea0c8f82a26720cc5a7837526aa2104a0c809d23e1357e36b93a71c9e4d146af4dd39ba62a2a272ca8725122a52271d4a50dae138c420883d09ca44cc23c847726c2509a899c717107a210422a86d708fe4e6c9f894491d37172c2ea9132994b49f4638830f061205341b980d689cb5294271883d10822114095845d0dae1394382847508ee4d843898acd293a4ec474d44e588ae2104422801908aa32942724e9ba79a4fa452c8ac915822acc5368e3d8e7248ba272c6d7107a4f34314816b27ae1c74272826516de48949c48e9b283513969eb93cd16164e0c9d485ad0baa38f42e98603020213947d2c2cd06ca110271ec5d527ae5152652c457107a006c42088450c52115400c86d70d7211fc383939b0e8a31c4040826504222dbc197938917f25352638cb0b29251d169eb939b013a2964979943e89cb206ca3d44e3907a138c420865d27ae529a271c841108a1974a528ca527ae4b2c36b845d108231c4389949d08ee11d427184e709ca115400d812b24fa4ec42e787451c7a2c4ca0a81731f5138f6a4e93d7279a197471e8fa5023e06c499853b1a7ae393ca4693d1038e)) (q (ReplayFast.packedGroup 6 0x45c36b822715822aec1909308844f2aec6dd8ac0822f2a3c1218ab315922b0439c8a1115761c7436b811714da089c6b08a2a844f2aec560904314860d746648deb0ad1045e5608abb0f1a4f5c6e58a591576090c5598ac10f1a495452193cd1592236432e869113a6253c9eb86d7071619cc54e94a501b603dc237822702a61e3c2b489f52262069c1a980b9022d19ce55d8ab315821e3456488d90d22274c4c993d70ce619d499c83eb15fa22cc74d869d04a93a6e39c8728964f0fac593414d908205326f6c5fb1335370e046808f083d207e008881e9aaf3fcc80648f791ee15c2070c74f01c1341e1ae84af095a4a9c7b4820e95b319a43358afd161e18fc1d8885483fb07f43cb92628ef314843554643806e00d436845b7876a190a0a6c2430e3a4f5c36b87790b6e05345578d07141a1b5c9a8881d06620d644f8950b15b24582644c6d708ba355c0954c0f84ea453a593d23d23bd11be237874d0d5516de121883d267d05363bc82430e3a4f5c2db8a0b155a303c36b9259103a21cc533833106860d641ef8a3d13de412c593814c981f1b5c32e881b103a17541a18359147a27bc6bc931e937315148dd45b784864f5c36b878d1372303c437883d0cba4d042ea879d092616dc2e58a04981f207441e8dbb268219741ac8cc90f3a08742db8c89153e501c6f693ca937320f41218a090ef21c749eb86d7156a26e44b0835506b229944f68b2799a2542c56cd27d0a6604aa4dcca8713720d644f68cc924f6519a4dcc96115691de641e824327ae1b5c9e6905d04861c7436b8779164e4f5c56c93d70f1a303c190879d268221bc2db8a051372287a190c78d0f3a21bc249865d0641303e504949b14451de69eb8779155e289c4dc8a0c964f2834a4d8a268ef34f5c3bc8ad9941628944dc8aac8ef34f5ca38878d0f3a2b2c43784930baa3af2190c5ff0b95090e41e8845108250fc9eb86d704862aec5648ac114b21e3419087790e1a4cb48d58a2b1b9629b41ae908925fa489ca86490d81b60caa481c4ad007d1de641e824310820c84422943f0e3e4aec82c81e70d8651dc1af94cd0372486c93390890792471c294862919e24e0c2019224864321141218a59107a2104a1f86d70e0e53543bc890306ba42241908fb3244e544c2d8806b1d1203440f091ef121a33c4281901d0c52172426a43218dae210441e8243108a2964383870529aa1de4481835d15762b049eb878d10de21c41ef832092072104422947a8ef328449eb93b92701090e41e8845108250fc9eb86d70486303c481870d164e0dc40f390890d860c341848779238e05e42948ad9108a2104a0d94a707be51fa56cd46315b216ac2ea933514b62c1c5224ad9a8c64f5c9cd8ad91b852c9e481870d107a50fc9eb86d72772525c593881b0baa2b6c2d5861f20b63df2481cc0f107a2114a1f93d70dae522438f8903285e1fbca844903a87e20f44228c0f1082522412186d727ae41cc1ae90890e3e240c913829129ea206a481c243107a2114607884129121b5c9eb943f20e60d7438f93d51205341e6ad8a8a92074f5c40d85d5103a2104422883d20e6240c1ac8e9b29e9240e2ea8d071406172c2e68d790bea240a74dc5cb0b9a35e4481c4ad01fa32dc4814c0f848620f4420943f27ae1b5c38387051d364ee4a178c0f06ba422491385ab0b62175406893229d371c143838243107a2104a1f93d70dae3a6c607835d211244aa9aed2a7065144ae40d85d527ba16ac248508980d24a2a190c32703ea19744208cc90da60c842498a990b96412c30c4e9b907a21149eb86d728664172121c83d108a2104a1f93d704864224a31912b03ce1b0c74d921ba4ce4f0ca66512b9082518c41e8845287e1b5c38f921b225650bc3f7950b29024d72895c83d2892542ca8a89ff14de44ac4f15515903a52761aa835713b55126a248d5b14bd512640e83551ab6280a90dca571b9629aa839d4070fde41ca844c243107a50fc36b87070e0a486c361876b0eee4f849cd9088a43720f4422884103d2486c3f793fd957a4b66a248ac2a4374f5c84492272435422642093d721124b649fe50c594a61e3452a5089a18a372c52f908914b94b6640e881b06aa3eaa862c83d108a296c52389fd14920d548624c0fa5b2501a121c83d108a21049eb86d72772303c383870d28c6525ca4e82430e62372c50c8c6514dd090e3868707287e1b0c1218235064e0f7ca0d4c0f907a4ee49eb86d7181d544e06585b0aa1b0a44a86551194ae2c1c5204e9b9d423a6a593c491164d26165068a3f130a29a2a87c3e30ad1543698494a6aa135424a85c60d15d554264fb85fb26453e760f38f9d0d8553ee077803aa9eb17545668aeb1eb953b635b875f23c552be0668310825b283c0968ab8a0e741cc40d881d0baa3ebc57594aea9af51341a18a0f0e6a2832a57d463160e356c51a4dc39492370c52b4ad990362c1c5198ad90bfa277aa52c5d309b617326e1cdc3149552765298a5725e62c22a4bc81b103a17dca49ca1b067228caa46ca1d067228d2a44d3b927ae0274a6d8a5313fa285c1a78af4a8d30fbc1a18ee6a7c3034c9f0545981622732a2ac34f06b22772a24d4810ad14b6699a89611f5e2b641a18faa95b328cc56c85f125b150fe35a812aa8674f5c9dc8961103650cc1a78faaa8674ee470c542790e6) (q (ReplayFast.packedGroup 6 0x1b5c08b870f0e061c446dd8dd51c9e26146a6952aaa5b3ffc9da86450c5213540ab8193170d35363c6880b285254a46a691e8aa57202c6008a4caa5333242b481f507be44e24c2c80b0c0249cc249879d14aa50a45da8d9713093756528880b217a50a45da8601269136ee08b87031b762ab455b8a891baa2af26ddcdbb28b64b62a93d0f50981516e08b8703251b4c049724f55955e4bdc2b44dbb822e1c0c72787110e1e1b5c6dd8a5b15862a4454085eb1eaa4c9c8a7cd25153d3d56509945b156a2a0454883691faa453c51682db251936ee08b870326021c4436b95271eaa24fc4c189c3155e2944680d2130e7e484c3a0880b1a0236ea7aac6d7022e1c0c38893010e1e549c7aa8dd514f53d5636b81170e061c44980870f1ba6549c727880b0b6a3d5452a8a0d013a2ec41ba8609216e466451f914fa29e13028ccc3ef2331549e5258a8b14065464405809d06ea410c664913d1469374ea918dd314f629dc9fd87829ba7377c6e98a95264234926e9c46d1ba62a64a92c66512c9374e98087391ba5548e54195191951548652595191b9526164c28a54aa3f00640805473a8e6292aa8ec78d1531546e3c68a7aaa331e34545400b80160f6258fcb1f0d65545e19a8a2aaa2b4d6c67b8a9caa1b1dcc0ef86c2aa1307a436154f594be286406e89e2a9ab4eac55c54cf930a2adaa4dc1a713e1525e0f381b8a9132a5c3bf8a9a95971b5c7a3477990062b2a28ec51d0ef151fe0f194cca80729ac1cc8a289ccf52a4a01832315aa399c9ea547b86e23e72711c6991c4551de0c68197028549be937885110aa33fc3a1839d14d5108e1b88422a8e32ae45568ad51b35519e1638440a793200c9e454499512096445954338c722a22a0dca4b16422e9451a540995f2290a9f0c9c7103626ca9eec013002a23fa9edd3c314ed4f56a228ac2a7872ab45438d2515294ce65298a4d14924d9c69752e59d0652dc9ac94450e7248bc6ea8a5ea58701949f048eb81e200ea08bc83d022d227644e88eaa2a717ec4ee4df9942e0d444f04dd98542070c10b4d5b892637e213ec28104fa092240eca6706962892403c57d09d51c5e6bc8cad209619dc33c80748487454c9134117822e090c3b28dd915622ab43c28717264226c238bc2431bb2201c08b8765279a1c5c38c93d70dae356c9a0881d0baa3dc4a2b80471a7203dc6bc81af0b9e08a433b801500224b926adc2431bb2201c08b87650e2e4f5c36b93411ab63dc48728a869bb3045c121876527ae1b5c6ec934123be178493351df8bc22a5a6f1d22501a2542c8ef92269bb3045c40382430eca4f3438b871927ae1b5c6f193391bb24b0a9d4c5fb13ed4e062fd89ee9bb34f5c12181170e321c5c9e68765100e378c99c86d70c0e3764516881d067229146bc80f70cee19e41148c149bb344dc5129341103a0ce451e8dd901ee19dc33c822901114ce651493391e1227ca99cc6d70c0e011c40e8339148235e407b8d39031e19dc2e78229002212b4972c013007d4b0e99c913725c9378e36b92c31bc64e04972d2e513dd4e0636b9137267327dc972c5fb2681378e55c8de313e54b0e99c90e5a5ae48949728cd095f70824961494d810e0922403c11704861d949e687170e324f5c36b9381100e2ac45568a650f0a26c499085ff268220749108afb1ee20cc451190e51475201e36b894d15722af45339341103a201c57d85fb0bc20cc41a58a3d13de2a5c8728a24929b25345638a6f2812253453786d72682207457d85d50bf617841988a45275227da4a6c6d7226e29ac4a691370dae4d0440e8de315f617542f0833113e629049d4d26721cb034402390e4a703045c12193518eca4f5c9a85339a6724e029a8d35127032ae45568abd27b62a229a8d3391562354c54353398dae356c93d494d929a28a2410cac714de208452d532d82e605d418552fd93c2278c5c289f6a4f72a3489b8a90a4cf2a6c89b8a9ea47b21fc435844b03622d9a912c60d23fd477e8a9812aa133066c84c51bb8ede0f34435514f838e2cda898c01701ad44ae1b881e3049141d66018a60844f0f7c1f183ef14da089c5214117907a045a82ec3651d4a3da4a674fed949a0b6c50f48bf8cca29ca113cb2b06ca31320a9c6470b55045e9eb81531082045c11343219b7629ea08bc84102a6045c38986d727ae090c19086d727ae090c437878d27524d02452c62b244e099c24f8bd710de21cc7c491ad0f2e229445f90570d1203ac0d1900c9aaf3fb450b481b8122022c4dd849f099d0a4e9c4904b1ef90a3e82e8d5682a7090c08b93d70dae206c5598ac910822b0439c90751456054c6328a5882a72b0439e8abb0f1a1a444e989930716054c66488710a920a4c0c3807311a21ce41478728a0eb2aec3c693d7108a29646e58a6d06e233244388b0703ea0f7c1938a429eab11b43cf4e9b8c7a1d344284e018f2e498c14988709a0319a43358ff31aae227c7aa88709037090c9e681170e264f5c36b881b1c0229da40dcd011082090c9e693d70486393c08b8c890dae206c32e87131d364e247be905b292d41ce2ea85aa87830f041ec505d8e9e0e944294d0184864f3408b871327ae1b5c6805059838e41d274dc5d515d63df26f5c0c31b3122ce5298673970a299a190ca790bee4d020a6c353173d045e41e814d04861c749eb8841044e) (ReplayFast.packedGroup 6 0x19946c14e5794a2288c72b8002a517372452452518ffe1ff450e50f594a628f46138a969d331ccc928400b822e4e140058abd14a64e74a1f870b251628943fd80031d324d5487a8601165e03f4963528ba73a045c0059385287e2294529884128c632a45838a97147a47341b186452516489a9cec00b157a229455c8aad0e86045c36b939d0e2a210453c946319454e760058abd155a1fdc4528ab90e86045c9c2871b1082182c3ba812b1c5616aa9c9cabd14a62b545e35385914a002c55c8841156e2af439a9235a4262a228f4c3df2469391e74e91e882af0cd41a689de8017045c0ab870b0e1250fc00588a50dae391c9c28601165e47342d7862b1082029c96390f5280e3d2e7a5813ca70b002c08b81570e161c24452880b108250aa789c80b1e254d4e8d88a169c8f045c0ab8709001621049c94157822e055c7238b2f0c02002ca0c88a510821dd49d6812b0b5616bc31580a7258e43d442894e114b5391e08b800b114a391c38a94191fb64e727d4c12b0b55391e4528e47158e2ad45409005153d391e45293a5001621049d68c652721055e452800b2832045c0ab87151a772104645cc8b29523ea489b93589a43202ca0c8f13286e4e9489b91ab1445322e9d688511f51300615282168c431e1456345818f0a2ac226aca5b13ee29bc51694812199064e9aa939c82af002ca0c88a510164e72005c1171916002ca1f92c30e161c2426a88a50dae210431095130b5620b4413908900d61604314819302ae0f6c04183090afe44422c0c5290d8607842818580832705ac31481570102064c16884488c431b5c26a811700161c2c4528c8b287e21049aa922721120dd469d94631c8e49ca005c1170c420de438a84d51916229436b935510821dd40958c010c0247344198645244e002c4434c019c9e4d24a3188bf1802499a403c03f00fe201a310cc8b022e229438d860b09aa1b5c4208775025616ac2d780cb1a420dd43228d2124fa489c72793550c420c240ee927926a6116a690cd2128c64f1c89b9510a6a7124ca3186cc89ab322c08b836326a650fc38592c32112489c03591cd2a2616ac413860f270a0f6c18481e123de00ec28184d4a70b0d8c84492270b56183ca8991cd258601ac9c281e10d8614a4a96538586c647bc9fd8102a6a7045c64588a506c621043ba812b26a6182c938950b0b5616bc5da8f490c8a221c9c291ef27f6040c6839272a7f7020420193b5842244e29a9c8410eea04ac36b871b26a64ed498c5353a6a64ed630091cd176a1914913888703c64ed29a9d4052691491e4c88a449d57004c9a94c8b822e322c38586d710823aaca0388411d562b0c34c88a5158e1e14a00811719161c2c923943f0dae0d8c87a94a5196e07a48f780fd122a1b3424994e510413aae420811719161c244528eab1c51391e24995111af6391c52a4e29a8c6544471494632a223a3452a8b07147d3aae4528841022e322c38493d11d5638a65388a7b27f638a2755c6d7114a045c645870b10820d8c9239463101643d465b91ef01fa00eca5281e9287e3aac3ed87f91496372c52f86cd09265392755c8a5022e322c384870b10820d8c92393d121ea32dc8f780fd007652940f4943f1d1a43d436b8a55141a2a2c9ea89f1170a17ac7f4804114d23aaca72c3630b96116c41385070a064a9c035927d265a11129e8ca57157e252c4c789cf151a1fe468052479082045c6458709114a4c64420811719161c244528caa9b2336448f74e67996e47ba655ccab1cce491a9bbcca914e5399ea318e670ff232a45415315a7a22cf2733ce671905491e7ed94e5153132ae6ef8a9b26ee4c7498a4c8b914a045c6458cab0e2a21047d44cab99162ad44528ac7248e1e14a0081170e3618142e58493195552961b195269917491c08b88a5274a322c558880b0f0a529438a8a7710822e5aa52c8a5022e1c6c4208605294a42f42e58dcb01fe341c532552ba9623b82645c8a5022e54ac38a8841275a44dc645927aaa57229442086d72a5644dc55f8a0f2a5f410c520552b914a210408b86d72809491e452924728b72a7c4088ac7264e2f4a9eec01127b932c60e38cb0a48f229408b86d7274a210492353a5a74a295a923c8c1248e501689b9529157d491e89b931d2781229642088a4a43b4f8c529451b893e01041a68d61045a429c64e84cf0a364872636c0d106f6183c636455987de156286fcd2d0fd941662368b3720b2167a741c1bf007938f6528935921bd37565268a4b2a4a2922107d2a7041d36eea5b93969a9b1a4459b491186822e92452c1170e062294440891114a62ab455b8abd14ce1fdc71e4911822e229444093fd114a1eec09581171102209c381945b0b5618ac4884c69a91e1e3463449119eaa1fdc74148a5822e1c0c388870f0dae36ec4528a5314162ab455b8a79157a1ce46a6931f26861fdc39c8d4d152e177c4e3898712863ffc4f780411222415ca954d4d8c0220cc6a68c651449353619883751812299c88e89ee914b36ec08b87031c9e1c3c36b88a5158650049f7940524e62616249879c914b1b5c08b870f0e061c446dd8dd51016261445f8d4d14aa251c4c589cb1532177c3328bd7114a50a45858a990bbe272c4c589470fee491c235952b851e2e6a6a6c6d7022e1c3c38187111b7626146a688bf901622fc1904d4d8f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x3863fb80e083fb1b7c0fe446f8fee11ba2dbc7fb0b6d3f463fe8fd0a683200c9a0478f8d321e3a820c813208147ee16f91fa9e6f200c79b49c9900627222eec38b0bb91c5e1b08716a2570b1c89555338fe636aaa88c5df1e6948b63f8922ca017203c8054c219006308292cc80324b13c264018f0899f3200c67c4c8d90063232579c80315e5471e2099534a37721fc8dd4e078802381a4dcc51113712b8e1768ae2a20b0d7462a4b4d902e4412142c285238d0806587889f15fa0804445478786fa2d32210c08d011e1082100c78704021b3aa67cb0914d5532e5848a2890ef0fac3cb8876827b20f409e51ed8f0a47b2a52d43b14ba286c86689e4a90f4c74601544995722adc4ea8a7890cf219c78b9084a7a3532c51e5363aa9e294a994c12523dd3c4e6578a8a9df729a44ea8a5c98d3518ca8849d58e6627525cec7d70aaa15ea2c0ca15219a277a09ecc69001604f42c0836906ea0dfca109355280a2e7441785cb1102124c789809d0f0a28bc4fe81ff1c531b943694b9d827a16041b48c6906fe0dd43028b23908250849aa9405013a295452490c5145e27f434c86eb1645160609e8b9d06c62104a43800b0b022e7409e8363108238a477d95329c53533c5234b9da84204f4714882b173938a6005884118d220bc3048ce789aa10c64988ce70862292a5cecb9d14b629bc5169133290251225cec13d18d2508494685cd01b62e741b68cbba6a6202c0018dba976752dc9b14b9da6aa339c5258a5f143a32ec51a413d98d2160400588351e8620c4304804b027a3ca45ce888110822ecc55e8ac71502500456186e31c5210ec98a94a529c2171c01d81e92aba3b3e35e8ecf08b538a668094069767002c4188b9d11022104994884118d216040058831173a220409e8f29106a18247a1804b1c5210eca5291ef29c207a401d93d117661fe431c88510e621af4aaed43508fa49f4035830b02da05ec314443b83ce533421d82529c5320c44408f431c514ff69fe86eb0dc6283a9feca7d0dca2802680cf2903ce094c12782c1042d2e7642093fd0016160463488350c123d0c09e88410baa34045298a4713c229240d394cf23ce52944fe81c70dd62e72a67ca5514a628bc76dc3e90ad134064208edb0c721fe4339800b0b0231a441a8609027a210476d91e7290618e43fc8b85125626bc4b78d009df7202caa594cf1f2215a276dca4b151210c676d8a5e827b31a42c0800b106220d43048f4300965084aae88811082518c09e8abd158e2a04a00913315861b8ca438e7b03ea09442188326827b002c418955d1102210477d8639284204f277dc00b2aba20c44409421149628741d188411df55576634800b106a1824aae84d519cf5084673555d94962a2452f88411db70f8c2b48a8a98d33f6c6348e6118d23b6caae832315361fe44208c831531557663495569db73f6c5448edb1505556e0f394cc9e53078484b4c69801631a45a38f28aab314c435e4f2998d2160479490ff1fb63984aac94c7143d556663485811e5243fcaabc8412aa555562188250aaa7518c654554da42227c276dcedb15194e7e0ff8cea9e533ca44208abd28422b0c34c8bfa9e533ca49cf90f514994e7ea10954d1e5243d6332939f1951386e3088e1a9c8f2a5c54d8a050dca391a794c8411e5243d2aa8cc2714693ca6794954f949a484452a554d8646324c50f4f298b0231a474e94211e520272977ca8125de2912aa5c1e706f2425a672c6eb19c955261c18838aa6b268419e89dca5df45644fb4c6998d22a7c55e881125dd31a6634953395122b543fc88b2aa63079c6cc552d870620c2634cfdb108231a2a93ca61184e28c2a54cb45149536eea108dbaa8e30dec05f541b870602fa9bcca5f224a279a8d0c36310613b9e51289ef14f2282c00fc34d003d34ee89086b3038e46824d0c333066e278a498ca531512299c51289a113dd160698089310b02064c9469301032634ec52d8a6f29023b9c690944914593b9e1b18379278d34ee9808193274a34ec690836d07064de489b94a89a770cc4980836306f24d54773941a83270dd41bf83690325160649893010b0251c455e45818b0234ec7ed45818b0234ee4989301001620d43028d3a8b0324c4a93858119522a52a93d2670cca2104a53527ba4f62a1aa24d0cd070627da773c639170a3e445188ee713fd339e31c9396968b2a0c6738a5e926324c49808b45251b512455e4b459262210494692d885030a040354931a602002c4409527168a0dfc1b4838126aa50146969531105e54b42ea8605126218e4a9a5531aa5a4c04a9886392a652d160058b44aa8f02a40b680d6963b1fac58e5545803607c24d0c2db134137166e28a2c963b2c7418551b794de52048db554390822952aa0ca45142646644fb541ba95a506aa9fc5dd146154f65c28a5e8ce7294c3398abcaa7728bca9ccc11148d54965199525146d54de29a852d0fad54d6a14925114a154c6a988a9eaa6754b4a149367142e25544f055319a5a2ad43488cf6aa5b50a4525552780162d1aa89c6eb1411542e52f8d1513c55356a6a8a56a9cb288c3998a26801720f400554e181fa47ba9bcd4c326f152a65328a51144643644f6542b944a27bc533935f2199501604e8a52a73b18447fe5251a4a202749a98a4b13fa29244f0846d0d2e1fac7365385893e) (ReplayFast.packedGroup 6 0xdbca70937aab432d94acfc075170d567640594a6ab37291c8d88a66ab330db47635597a6be27bc51290cd14a555ce9fe8ab914161bf453c5449951255cc5454b97a6022e5a766c36d1d7d322e1b68ecc972f2e5c6459463289156561ef8568ab27069c1a995918082046a017c5ef005d50466858aae985f19dc33c8013282110162028c2eab1f2ae47518a0aab1b2adc92a8a0cab170ccc19d89f89df729ac77d8a64a9cb5394514472b86661caaac4ca3b147e1ccc520558794ce27fc8218a68ab0b181477a5583a6aa509a620c0f71881560601d803d065555fe40b8845064505d6224844302ea06caabec5d719f955ee3878b46aaf322043878b529d8722047614ad5a4f6175c9808ad519f955de36f918eaaeb28fc6578a40aae72c846644d4f87f6353aab8cd4b14f155b61c080bea623079c98855278f2e549656c8c129e371fb42cc82e505c63c6aa64d3ef2991548e36f95289a271b946894b9795622ab455a8b9714ed532655e8ab514264954522527ba4f62a22a55c7691d5152162ab8a02a6cf01940f48b14a6071994a8252678e16552a8f4d1a723ca0c2c0f480cd00d520de3848836a29f0dec41b48b58d8604ac35f489d8dc622d2158c3e50562107a022c045113a11c26c7cd8f0d79446e53d86eb141943d638184949cff280c1a38a351642375616c89a8834b06946e9c63f0d1137160d18688889f184438a844e9b770dbc68fc6110e1e20d267bc957158532ae4ab8aae9793499c54a4b35a956291257cc33b13511f869818a6486470c8c54e8abb24222cd23cfc70d23cd19ce0f38f290b2f094c127829b042d0c8e2cb813d0cba0c8c33987e10f3e2be45448a97218e4d0c8f4887295f32f242cb83230ce61e7c3488cab15f243fc4208e4e995716845284af98b2e0c8c339879f0d22168454a8c2714751e7e3398a250d32446a339c13d0cba19cc54b93432aae20f455e8a89110243fc5a98aad0dae1c3c53c846d0f3e347a339c67315f22f2609e8fdb0cba555cab74af9827a220457c8dd517921c3c5a98a2e97f7138435e4bc9949a292c2eb93670cba3754aa88b1713c12be6440883d027a19745e48af921fe2d4c5a786d70e1e17544208dd3229e2a0257cc13d0cba36ec41e85a126022fec5e487f90b063f6c5a3870f15f254925e4c8412a4519ce09e865d142e287c408867317a628a2339c83d284202743888e7e864733dc1918a890fb620f412c8672864733dc34c954319ee165ca648dc5107a1a443ed888717920c8ca4290f523421c244208cab2631532634887db027a19746358e8f1b8a20f45e494850e0653241b191391e52479c108432386462a7aa64d5270fc2300aa42cab522ee29926e2ca1d107a37128dbd4c9147d33de09e865d19ee46dc5294cf7827a165c67b8a4d142e292ca428c6b1d1e55ae5c3954981b6431aa42d485027933de09e865d0b2e2f247ed8cf720ea04f46358e8f1fb655245c380db0b063f6c32e85d70b7955a64ff8557146133de5e4883d19ed552632e8d5699ef3f6c67b4ee586f23b92a63c9ed162e28ea67bcf9121aa1fe41918cf705c228c48d98b849b8b28b4a1086391b89491e537924714252f2652f813d0cba2a0c4088c028b2f165c55d8bc90b2e296416d8a8f1002545275ac37f1d694e4e38895489deb1c544174dbb9f1228da5d9ca65217627b22cbc597176620f49c98699107a550ca6387e11b761f6c3488ef52ad2197486194a9aaba2b1a77ac2ed1dea1c3ca544ef58cba0bb477a8703295339fc04e4ef59bbe4f6a73fc88106fe0b34798868103363bd26ddc2ed1cfe20f46dd8a5a9cff1a6441e94a91082430c56147d58faa39fc3e74bb397662a2454b956d14a546de5338fdb18052ece2cb865d176646dc7ed956b2adf2f4c54d556ba36e55ac9078a56aad755acab6c58310023f6c724556b9fb646dcab4c65d2acf2f4c54651b79fb620f432e91b7149a4d9c52594b70bae25544f093392aa30e0430891d2a36f0bb441e91b7298e0b6c17694212511531ea638a9ea36f50844408a832aa247d404e5003802200548db4bb39fb6165c5d99003107a296a801c59720061974311552d8efe27529b1c011002a004c48451b780262562801c5971766400c52d883b26c5400e2cb952d10022ecc32e82ed013a46dc7659002a36f200417691b7013a21ec8fa8f92aacb0e6416d90bb1252276aa96cbb3107a2a42765c87b0e2254b25d9c84917661fec19195651d9514be297857c864721241918b8514c13b2e32e8ecaaacb0b6c3fd8cf6aac70b1c0f28786aac3120c0354bc98d322cd64208ac08b2f04f4547859714b123ee2bc8bc88e8f1d1c0ea8b348b2f430c2cb402f900200ba450c02311f50a3e3fb828e8f271e4c4504c75808e31d2a70c01729c1504633c9410a22f0f2488b41fd901607f22abc6e50aad2dd64018b74a5c30ddc9704b7d87862df228dc6f70a3500be1a4802e91f73fac47d415f9fd6057aaafcfdb28c9505e9aa9416a62b202c98a4c758c1a31d27ecc7fd1fb1452637a9148aabb20345e9443b86ba10ea58ec7df163920864058820900f00e4403420f86ba083a71fc08f1c7d4c8e4019322a747200c9d14c33900630ca33ec0150cf954d64018002899b1b6c266513f8ffe44fa8eec7f123b92c6e40a8b1a9ebf48cc7af4877901621da85dc8012175)) (q (ReplayFast.packedGroup 6 0x54ca5b2d12316ca207ab14c0331c2d589e52b8d5314a558965848a8cac47354c55b562192ca2ae2b0fccd3152958765448cd3150d586eaf68a792c331bcc5564fb59f6a2992a04ca3b142a24a44fd52f9a5f25022b0bcdd115195856af98a790df22ae2b09cad30ef1584616587ce8263111c0988442ac1f2504223560d99a62ffc4f6511f8c1a447ab05d0671e8d58263bb92f0a9fb0dac02392e485870b0ca7e541f808e47f29dbc6f5141d2f1655889ed14124edc4c68a6495c72ad45e28abc95af2b8c56b8a2aa4bb1c3492e4e3ba83e38ec4ee560783ca092a79cc37d1e7158160f086c29e7f1f743f78a9f13ee3cfc52255e3abc6294a5dbcbb708b5580e56186931569481651486ed144510de21b843d24092f864ef8be1146158063e88299021557fe5408a9f17862ad284ac1e9212957f655e8b09158d5796af28a3cabf71f7469755f9abda1b9c374875522962802afbc7ef161157d61988cecabe71b843738a7cabe30b240f182529a1f159468755ef83be1afaaf6c6db0dce29daaf5c0d1062130ce36d834b186557a6164825305061f42af3c37723cd57965338da11579578e51283a3157957869308bf2abbf1be453b55dd8dde2aca704c1af1c11576e5608ab30e722b22aecc6f30dea2802aebc34713b557560da81732ba705dc2d655d18d224102ae7c6911eb1572606285ae8487183c8ff80d106f6090c307837b15d604ac41a55bf8fee2a52adec60b174156eeab48a68ab73183c8c5559f94ce298452e89ff1eb228c277ac60b1de92d2e3848b4aab371cd46514e959eb2127c3f38e949f0b178c3728f8496532ca482a81eb00d2122294ad2951dc1546ea8d8a22aaff4cb40da555591022d4aaa0ca6f07d2291263dcc7b1505546e54393c51765544e54885d7153d26b63c089aca7ab2b0c9ea8850a89329cc53e8caf14f54f1651182d914754d365438a95264240ea5a1c71507062d0a9a5d51b14f14d0e2ec8e6ca5df2b3c4fb51f38d321ca2483ca6f120e29127afca611ebe28c262ecc5d23e629da928d00f160147cea898aac9cff39fc50e50bd9f5a53ac1f4934ca0070a0c0f84f5fa2e2278a692d00312ba4d8c69280889dcf0c2c0358d4d82e6112a5e4cee715592e5e48486bd0a5201aa591cbc9152d2b3e4f789f3226e27b23f0c7e114cd242636082830d79241ea318c1e8c4b2cd451e4321953e4bbc55e420f87063bba0c9cf5f159d04f6abf8845027a19e433b84311082083c3029277064220f493d867d275a1dd498081931d6e20d436b812b1212567ca708401009236e493c84ad256613aa190c4312afe083c93b8845027a1974adc420f908255fc422813d0cba10c41078881107a3b0c7ea8625120e49445a386d72a824d54a249343164656fcadd832123e629548cc8a0c964742f452849078862083c312957f11023f547618845027a19e433b8369169e2d4ca7081750b8a1b5c9a593630026400c40f808927ba566c6a689068c4b10c41078ec3107a211487f85a11645083e420820f107a2e5a107c845108204f432e94dd086220f4420957f108a04f433c867706d25554a7093c5041e566c2e285c9106a1894a1f845aaaab0da47778f250e1618242e2804b0452414402e9554ab733d0c1b48188aa832af4aa08a5aa4a34d549809405013a52dc52895b524a138465128a2d1c22288a0c4d355031105d6162840102e941ae83591b10111242668294069203242447e890b1202572449e55a3928e262c4e58b10927f24fc4c189c31621568601f803b0ba550b60e38f2a81bb0cdc06e52fd842e0942972c2c3251b0834128524783fe27fa673c6391a4e4bf265dd24714b510c62189355108a50b409e4c8b957a2ad434895bc8863322c218883d2afe211409e86790cee197465d884119ce4c04946880b2595339e1b187031e5220d42e291ee99771c445ad85c52b4110c6422813d0cba10c47c949318e22569a218c845191655fc21887b7108224c465d92e5226532ee3888ce6926321042188845027a1974645957f10f656e48649395259510c6abf884519161c0c41e94211082339c8998431012a32ec4984431908a5084899957f009a10c430495a299cf569c6735333a6662a1aae6cabd145a29bc5098c9f1489572e0ff89a8ab8f1f5c3e6829f059d563655e8a1315024fbcae38a44aa4f549cac655c98f1a1a64ae3c6eb231d571616c86969a9b074c6a655c38e72289aae0c0ff19713b2674981011d913b6e55e8a6f148a3b6c56155bf947628cc7d68970ab7b1b7459b55bb93ca27c48f989ecab7321ec8fa55b7ab6652e443955b5ab6a29c42f789e4ab6b17ac2fc89e6ab67255ca7b55b18eee1af2ad7cd87142956b627884ef0a5615f2ad5c37b182d383e18c900b1c1d56a638a95a78706305a645c845027a19746459582ab2f297c4f3833d1469529638583790ce5399ea528a489a430f8c8f64c8b908a55fc41e88871916399c3028bb5284244ccacb8931205e3482acbc60501ee0dbcad185cf09be20e2733cc8b107a211409e865d2afe569c30485c510822e5cacb83631ccd569e645804d107a221c422813d0cba55fc5da95a31082565a645c83d110e55fc7668c8b10822e5aacfc60501ee0dbc60b95a309be173aacdd59f1679565eacb8a5f14322004acd5597ab3a565aad2ca4922f227f2ad1c71701ee) (q (ReplayFast.packedGroup 6 0x11c1be81410186240c79c81af086e099421f813101a202bcb3d803f08b2148c5dd8b438e2a2d0a5ddc0f11e72011c1be8141018659ec0688131120610dc0d78265087e00fc22c8523002a08a40ce91fd0b2e34042b281e300d615e47df8b2324f6175c3464523827a045c0b58c8523f910fe2e884ad266110de48180f1187204c4023837d01e2050406180d12cf610dc09e8117159a311c21f82c700d615cc27984830eca2b4c72d927a887f03c4023837d0282034409e8117018659ec1288787037e00f40f184ab0a4601aa21bc08501e23ce40d7837d008e2eec38a95991dc610dc21f932b25f92eee09880f1008e0df40a080c301a202bc5a18c472bce2eea623c37d008e0b342bb82510f0e13c40df84ab00792eee566891d95a624725a1cacd15f71b5c386891da6822b349cd9653151d240e09880f1008e0df40a080d112064d447dc490381e23ce40d7804706fa0504061868104ca240c0788f39035e4f62132c1d915f6004a098c04706fa03c40a080c301a259ec5fa892107963ce40d7826509560054160883d02623d9c1528c4c826303c4023837d0282030c068967b17ea248479c81af0956005416084ad092604c403a8fbf123a2d0c566896da50e2b34b099047158904c60788f39008e0df40a080c301a259ec5fa8921035e12ac00a8229058212b41e5883f026221f4566896d03ce2b4c0b7883b1c9e4edcb09928d25f229624b6c04706fa03c40a080c301a259ec5dd4265808e0df4078814101860344b3d8bf512420f2c132806b03c64c12132c47509de13ac38992b281e3311cad090e501e203dc07a967b2ce62fd401d84ad12da311c1328715022e5684872967b2ce603c45fa803b095a03d407b80470cfe02142a9821709d644ac23a806aacf70df4066967983623c9ab3acac515762c345605673ab42439413293518e1a1c543899350ab43311cad080d10b5e48942988422ab43099438a935b022e1b5c06d8acd2b422a0c6d98a84ab432b3472d95a0aca74a34b3d859cab432aa46d98a9ca51b16142c18a9297eb07645ddc3cb260912e693d8e050ec90996623837d008e12e404180f501e606bc6808dfb04ca006c5fa42658972311c1be81af1e4e52c402380cd2cf213bc22c808301ea47f4079859703c601ac2968265032e0c1c5f68dfb1a022e845698acd2cfa3efc41d96528973311c1be804717763c9cb3a968303622e8425c8cb9095e12ac2a8967309e6005c0778c550b2e085c0f1825100d60b34240967c8973311cb3a837d008e0b043c3825103b2083425c80f1095a1724ad04bbb988e0df402380d10186033408f8bbb296259e427784ab095a32e40828c4585824a325ddc01b03b23ca462280132ce612bc5dd5679a96211d493e806b058e59e2b42c57309d959fe36b871321d34d045628a8f159243a45594c47808e0df409296830c0e18343088c472cfe0c441e5967cad07525c3868d00acff0df430881250c1a181c62381e718aa59f2623c12906fa011c16687131ece1e1c0df967924fa07640f386070c1a0494308967f00765a0c23a8c472cf95a0e092968186fa3152623c0470e2615e462384ecacff079c303860d024a18441be804701de3154b3e87130af2311c0ec81e709da14cc62a967d059a1f4412882a7042d59f65698b2324f638e43b2567b9df218b45555679acee09442208325042d59de04280810582094403a8440aceb0df40238f2709e213bc0d8852b1c3749f496f806a988f0df40238e1b01e212bc25680f50076311c65c4e1b86fa011c70d82510f0e06fc25c8f4501de083465c84ab2ce512e610b8085010212e270dd677087e386cb3a5653aca6584c4ab8abaacef340cb3ac2cd06fa3154af38ad30eca2c8c71c927b19a210e46fd567380760414b38c1d90416093a25cc4b900320412b37c4930d6559b62428f6aacd70dd47d9566781a60dec307922302890a7eb3486bd010a0a7cb3387ccacd31af42aa87d72ccf138482956659f7e2592172c7eb05ca0b8c2df91b9094134fe1d68d3eacc718cc68a5661949e3194510565f945e319450a565d8cc2293ab2dc117287e473409e5485a90a2a2450586fb1c0952166a99484acb317b456e56579a16289ab2aca610bb6297ab29ca8b1c0a2b02b19d633151d594651889e305c258e2b27c33d13e959360f486be9d5700547554b65997201745b2564b8e7e1d04451490b802a0044009890aac9327fc1ac89e2a35f1d248d75647991a27cab22c6e919d9590e4aa89e2ac832a445258a35151a07245015639a2da2982b12ca91151a3cdc543532fa65e2af2b11c5fb0bda279aafec0f52351535e2488bf8a40f1e1c64bc1bf042d09de9cd8acd2c4a160cafe92072c2609dc64b8bf310a21664398963929ad481e566939b2bfa588c9cd9206992f290464b8a28ac7f28dc19c8a1eac7b290419c8a28ac770044ac0563988ba079c362427584ea097a39bc1e706ee0c2215ac2b50e6e1eaa0c0c037006606044bd5637959a2fcab1ac6f90df628029dbc16f159a2fe454750db9ef22b149db8ab09ef33de486d8a10abbb2ac43798a7c8ddb1bb4aee8a7eac6729fc2368ab2ac630064b1855df8bda292a404ca5f101228d2376c6ed2bbd58c6256896cac5f011c339562d962a079403551b98cce46e2b12d62515112b7e19f8adea5ab320496a562b867e) (ReplayFast.packedGroup 6 0x2cbc05392c701aa1154033848a83ab30e4300883506620dfca0c80af10ea38340ea8a6f13c628c416c82fd05f609bc4698601106a0dfc52e85f9187229bc495896f0d12067c20f83f502bd234e317884514c5107e407887283ab30e4300883506620dfc83680af2832383444387a5009608640ea83ad13ee29140d382d907d20bf420f81c7055a09340fa89a883ab108417d82f705b24f140ea89671466277c0d385f91e760a2c1f683eb11a614f44554e0d9c1a286243ac875101e3e32704ce09101e21d2623c5cf0b9606646234e17990a43e2704cd2d1c1130e61698601106a0db470b887d187220ec41f8ea9a6aa3a0ea318e0f9d42527c4384e099c1e21d650a89df1462436451743d98c023822169ce1710fa30e4300870b0e2a20a416992e107b203dc82d8d691b8a15747b5815322d619fc6be840b04760cb21ecc6d710fa0f645ee91cd1b8a036c41d93551d52518c9aa88751d050f669aa887d0c020f642e5865d1076541243ac87514ca288c6808a3a9d53530c5358a290e56290243ac87519453a0e50d8a5d146634061f4872a90eb5394399958929d61cac53443d980d242cc1ec42d39c2e0b4c1ecc85b23990b4e70b88290e2a1c2c6e28d0105a621d45ee886907b121d63008e1710fa1c544148dc501fa03fc43a85cb1caa034c74190851d230f640354e838a6611ec095883f2b0219fc75280851d1d21d622a8be5007e0214752883f08190b4e38a8dc50e16340407e82d324e642cc033864f01aa3952169c6010e161c5441e8dc51a0203fc70b88290dae21f461c865d0cfe0214169885b0b590b4e07e804b01aa019c032848b05a6006c41f81f1049207d441d946310ea3324a3c90a290eb4d7c43a4dc58c02371270bc6011dea41b441995b90e160de41b68e09985634046e2d107165d34063008c47190b020c0cc8c8197ca49ca623d0f9020216b400c864f091530e6388887b20d930ae2d792c7014e0064605cb2f252e173a40ac0e5102a2fd62f18db297771c4441a4ba98c1e57225a1c0af0b5d2bee3fd885092db07a4035491d8d7a209c43549038ece4bc2477c499093a2bfa340c0db063518c64408ba88a4718c46e244e1a45a2fe422e907289b72a1c3168aa089af3be4555862d1521134e511916f1541129e26f804c8873197c55c8965089e29f211ac36f22c63ffc068860f1b5220d411a8245064e3a4421c8144886f10dc563862f0d462e242538c9522c5129e563862f17120dbc546957d015e0c2c22cc397044110de22c8abf0cbe10dc604887d14d6203425344b9a2c603444349085090216ca253cc031086295a21bc5b5086d1166390865f101a529a21fc7fd20b110e6a3b957e886f186c2ea86110c1e29f4546846d0ffa18b46864005912a23bc2c1909f0b76385c00284a68583558cab04233907a3efa0b5c06b17023aa2078c1310c0e184401e80f102d6045c7df883b26b6529a10bcb99002905ae01e80f1097204c4303860d0c2217541be804702d60b1c035968101862fd4490823308ea13b42498ae7107a3efc4b6416b807a0df462a84b90f0e078c03581d906fa011c128803d079604c406181331d0659dc10b816a84670f2c27084d719020c2c22d80c3124103c61e584b9026218341be82cd0e2620f45b3923d230e14b432a403d8262184430685d506fa011c01e80af2d0659fc11982cd01e23d9a119c04706fa00f405796830262184456985d50c1a43a2111ca91153e2aac3168c2a82d711d400a84ab2d0903c6185803d015e088c11980f106fa3b7c25c8e1b008e5a0c09886110baa109c21e8b7104ee0a9c77b816a844703c41be8edf062210e43c3416b95a64d043b2403d8262181c30686110baa0df4023803d092605acb418223153a587c54b4223a7364d6c1608a8f04462b22160d26d2c3909966698a8882d704c401e84d309b6181c30686110baa0df402380c3026610fc573816b03b20c1c01f84ab002a085c12882cd123a220c3b28b23088a100c13242178466116410b416b8c2218341608786807b00f409dc70d2bcd00f609885230266030c25c813b02d60214303860d0c2217541be8047086e0b0412882770f0e06fc183803d1106331a291c4b9027605ac04281310c0e183430885d501e20df402396831dbe10dc160827716e2109c18544b981e20df406681b11dbd04ee1be879f01e2011c1be81af0276020409886070c1a18442ea843705821e1c13b830708b3100c70442c1859a2b4c25c427786fa011c903825082d704c4303860d0c221754078837d008e05ac06180112d06386c160822904ee10de3898117123909de1288b3f04ee15e43e8853309d909de48e876516460996420827682d7011c1be8265026218440b58437022e00f421f805d181619f221fc0f1008e0df409d82c12cee0c1c3c344378262181c30686110baa2bec023837d04ca04c4303860d0c221754078803d123a079c680878704524fcc2129050807b0df402395f1007a01aa0b5c04706fa099409886070c1a18442ea81332d06386c0b5891d0e2600f20b5c6070d0218343088047022e00f496a927908ea05ac29684ec807b0df402382cd0af23d9c2768475007904c6078837d008e0504b3d8f39015e034406181af0262240c21b8265087e11645a1813d022e148a5a1cb430a4747f427795ad0a5657c4035445981e2)))) (q (q (ReplayFast.packedGroup 6 0x441ea813d11c50f5600a801300220f5447f89590ffa11b433e8c9a87ab12ec38183d52246552c24490f50056005400980111201122600980150022256409e8fe300720f5489187032a96122460a86330ff2161433e8d2889131c0c43d87670d7a122429580692b8d0f560098015002204f47f1870312b200e417688f30c5618cc48a887b0ece20fc43583d509121af2479c013002a00444ac813d1fc61614381867d11e624543b388011c4d23ce01c8d8700f100e602e80150026004401c8b29103e2204015919f11e6448c1ba8b6b0e1e1c0c9b188ff178625746ae8e9325292f0e04486d703fe203c5e14b6b80ba0054009801100722ca44798b4722452ca63888b6a91e719f44798d8d108a3f8c7b08b2912ba19b46924c9988da3262594cf6126c6004c00a80111b1a256440f82ed007232e459488ff003e45941c0860926f52ca6009801516513d864798d8d108a3f8c009801500222564aa8867f22ca18b468a895d0c0a4cc26c6c8811fe245940088013002a3a4c4ae881f0056467c6c680889da3182c31848f38026005400888f30056467c1f7881f066a0b644079244805732e400a801300ba004459e9123005643fc47f87ff1d8632e402e836917822cf4835402b8022004c00a802b1d26257465c805d1da13a4e3008e929da32fa4197402b80f232e402e8b3d22460054009801112b200ac43d9127182900ae009801500222564768836d1972017459e91231ec2459405d807906924cdc4ae8e5d002600540088959103e32e402e8b3d22464d8c01593dd16531c0c59453379ec2459465c805d167a448c00980150022256499b80bb100219f467e5337827a3f8c0098015002218b44ac4f6186de3b42755c65f12c919f600a801300222da47b091650cfa0dbcac0467da66e3d848b2867d1d56004400980150baa2da4749895d2aa2177c9b153378022004c00a85d51d2625748cf8c1100f1491658c80889ec3004400980150baa3a4cb404ed1802a004cb1d490b8ff60ccc922467d8cfa4d8c2ea80150026004474985df12b919f63d28b690baa004c00a8011007e00e433e890b105256b2485cf6116d2022477a881f002a004c0088b4b11fe32e401f8b4112ba1e142f19165273a525233ec7a516d23d8400a80130022266447f8ed1266e1c5403c881f0cfa248441d91231a12242a768ced116d14cde99b91651ec2004c00a8011007e32e45a096818bc6257299bc4130baa00540098011007232e44634f618026005400889591ec2175c4ae4f61802a175400880131d252da688a8013002a004401f8cb916d24d8c99b85f10bfa2564628916496d344540098015002200fc65c8f610bda2d044ac4b658fde387447e8b6500f123f65fc86d7066200540098011007201740448b090dd23aac5b488fc96cb005400980111c3a36841aa834b16ca24f2403c90300fe01ec03e84852d062574403806700d21dc40b586c30e1a1c240448117103e07ac88a8fe3124201e41aa9680900f01fc03d807d090a00fc01c857d100e13b42ea860b0c1a1b5c386911522ca331440f5683852217fc3278806ad03018c4ac807b00fe01f42f09511104638749b186e1122a240c75554c98bee2fe276dcedb1065135626a934f827a4a1a26ad4c909aa0de443a934eab1b1c0c87a904f1b89135626a838323163b6e41a8711110d135626a88431db5532655e90d529925a0455e8601148a203c56189070d321c0c827958ca9932af4a649681908632eab3fc5af0a6239527cac5651f2959f676190d4992f325c129567b8fe62b743b3942eace725544f256398cc2352ab0fd2930881460e300837b2cce03449f98141028a21f48c1557f86f635f4825818d2afd584e5428aab09ae38c2af8c5691549485e2fd87f30b0a18b45f992170b3957267a191d5214956862fc917caafb0db4777556186e20f02a72ce550b5e121c32c549f94661b8c4ef85f90ade27ec8be90930c5618b422e91cd1469526e51e9355208945f62b7917ca8f319b4aae53f38c1e599c12192d723fe4f662988658a78b019432c53b78cc22aaa9adc66121d14d46a4d8a6882132034084532b8fba1fdc2de89ed01ca28ea982c80d0b8132c6658811ca1ab29bc86a8a4499d327ac5318a0706a633a297eca9f0c5e2a4a97ccee1014e4a5296ad1b31489234e4698a6ea51b205454f4c618bf2318286ac3e921a948fe6088a62a0c328e44f58a63067a4182489c87b10d61dbc5b3876d01a616c4489801b091541862ea8e45152627ac5318a071eca41825cfca5f13ce2e7c525510fa51a28d27e6cf91256625fc49d8a39154226fc5278a0714ea203c3fe82e10dee11b42cc8ba5247e472c8498fcd03f6443a959c1a70cc21a22946d1d915094a1e5378a4523b22aaa93ccc13146d49b654a87fd150548b65268b17145d481e336903aa2c758e44f14eaf9d5e4a345414f919f22527a895cfad1489441e5d29441063943a65508aab0e722a92851cf65152541ce06b817b10d5416651c83e914c5414632e86291f7d3abe9468eaea08f3efc4374fbd94de18cc52f4f3b9f222e9276fc085059d38361f4831c9c13203c70749a9901e21c243ac71116b5107e6e28be5010643e2137c8750cba2cbc06d8e0883ab198451c40d58c0203542d685af0a62122c00c84551f7a04040cc85ca81ab18040ea865d24e6) (ReplayFast.packedGroup 6 0x28d41b89484ad831f646e556bf818e01eab5ec7732c995aee63b95c6ad732c5c51a56b78dfa45e2b5ac66115095ace06d82f2a8b30d3408d8119033e5162292c525151d40be302902ead63280c51a8b2115f15abe5da87b70e0620bab56c7bf08955aaea1093010e064682292c13d150a2a2429296a995165a9e3308956ad4b21f479256a394be279c09e8a852c2e069c330868cad4304f454295111511590644391a08a4b04f4542883b28421494b20927d14be469c525969f8fb233bab4dc3791ddd5a664b68308ac8320ec98094210fb2590409e8a8510861684b4aca4b19de297a982c66501b64c12b20c52510765084980969503d201acb4c96410e125a7ab20c83b28421494980969503d201acb4c88431496590418580c72d365a7eada883b15225a7609e9234ad3720ec980942103c201ec0f389e7140611e47a18a890e5a2c8451a83410fbe1f6463d569986f64a02b4bc3411b395a5641d93012d2a3e6e3aa8f9aad2b210c525883b28420c24b20c36306ea5902b49c44505a3112c14e82d0ac83297c1c583792c815a46a3c8a8cad1b19847c94525907614920b5c70902d51496980813d150a2a243ec85251e7a1c0c8228a8c8a4b4c0454485250e062a343c2968cad1f042c397568d827a2a143ec8dccac031f6c5804525a6021d7c35e8c770a4a2a2409e8a850fb23734421877d0f0a1cbcb008a8ca57b0dac95e4d3b8dba34eab45c60b209d2f4641a88330e1e221a3cdc7990f36004200ac36f209632b45e88014ad13221c418568787562a6a48cc08312315a1626b8850ad071b6c7a3568186ca2f02b1dc0cf02fa16b2b11c60f06f603440a055dd8c1e0e0441a55ad87022d8a206c083010a1032ab2cfbf0d1154665588d4b14ed3a46422951906fe3adc7488ead144228a4b1c8a1a9d2320fc4228e9114fa29d4540802b14ed3a46ab286611d224a52a8cc8452b5a54643308a21154e20fc1bc88871d7e584c94a55ad943220fc1bc8a6f110e3afc3f05519908a546441f8379110e3adc75f95652b0329f45408a77226e29e2ab2d301248a352ca6355199452352c50d844f1aa22772a45ceb70095503ea0786052b32304ca4554f5aae22ae2a63ca7d292b397c558443988722a6aa45ca39142a238c4ef44d389a627b2a34d5a1154d503e6a589e4a7f729c45428d4915054f7651489dd1432568450d40c9819201ea06ec2d901b93f5e3358fd6a76b4f9c1858ee103ba0f6a9cec6910dbe1ab291aca852c2e3852396c6bd0e620d8c79481e7105a47bc5f191a1020601ec30085c708b6216427a872d273a48d455e539da73a484c9ba95190e4e2a2a9ced3ef15861a64393482d86c647bc0408197276913fe304882d0c0232dc09e882729c213049fd91ef00f607a435c85c708b6142427f91391dcf4a142244509a65a06ca27fc3fb254e100428484ff2526211c8428ee684af1fe42c285f30602166432080b90166095a9b1c47709d13e0e7c18ac895e3122c578807aa66f1afc35e81e9090e01aa998c9f30bea2a3296dd62329154b1e4f582f313d14a563308aa0a48b2a84748d613154d0ffe1ff80108ef318b451c46279ee2189c5f946ed8dda1de203ec87d16ed01ee03d807c8ddb1bb4aee407f86e23ecc93e8e9080fb01fc03e8010969b2d345fc51a38702182441c4c978e22183c8fa804b192e09428cfca8f0c662aa28b2cfbf1f19448e4f686f113b5445613982d0927b0d8c49e506b86c2412a7f1c5ab0b5a1204069806a9f9717dc5f94f6189662f9400c92c69d271d9c6034e278bda297a6c6d227244934d68ff92d70a62468a0dbc0471af203dc69a818f036d35fe37994c89ae73e445b94d25806600d4675896699f321bc14b8872982b0dcc1e58444978717843444bb38e1a2f2a5b5ca7d13e63b8c507495985da1edc1cc82f912b25594a834b6594c6281c4948aa092bb0bb453281d329e925665d98a86927b531c54a492186ea2d8a299c5330b552466042840e922b11b44f24901901621ca47fc363061523f68cb89ec91e70eac51c481f93de2a5c5448fcb1479201e7dc95ac8cfb18b483b402b8fee4b6a00ec1a71ae50056ad586092afe32b407b823b094e1742009c7410766214a008c01d222a19f40158089103e007488a867d002a004c008880700f2248467c9122900f022440f801d222a0d54044881f003a445433e8015002600446108c2917e64f749b187f3100e25622a4c80328d112265eb87950a921b4a044c01d222a122403c867d002600540088b65122a23cc19f8bf32a66208c3f8895927ba201c04486e726c523ce65c801500260174008893d0656007488a867d06620d7c6bf8bf28913007488a84890cfa23f400e9115091219f45f948e38b0a2552244c01d222a005400980110fde1fd448a8921224500e600e91150cfa2d92015cb65182900760098011002a00ac00e803912ba1994406891910dd0f5632e8f88807300e48cf8013002a0044749802b003a022409e88131fc624646e6403f8c5a1a3a01cc013002a0044ac080390c124594009801500223a4c4ac8cb900ba2cf489180bb0c0a4d8c33e836906da01e440f81a718c500e6009940e80570054009801100563a4c01c936300260054008803f1972181409e867f0ba100e60088013002a0f54749802b92ba00e403c802b1822467a1eac0150026)) (q (ReplayFast.packedGroup 6 0x42c46e547b7814e4c0441d80a702de1ff43db93011eee29dc43e82cf155e2ec43028caf24d93dde25d80a7059e1e940b787fd027a4a5426d9518900320ec86e40a782de200405394211eee05bc40080a728420b3c3ec883b2cad41ce15b83e31ea13fd63328a1e930b43849be40a7930a51c44c287091fea18140538f4306c64c940b787f920e6012450982cf0f4a1f6c3ec914f157a124c3728cb49feb029c0b787f9264e029c167816f0ff21f647fa5073930a029c0b787f90fba1f641bc81e71dca113c7778f4313ee175454f9073264e16f406d80e5264a53342148b86a0e73b941678f8f8f4a221a4c2c13d014e05bc3fc8a81059e0b4626b93b71a95029e41f82d122f2261438580a7009a357443e957f20e533a60669118930b45e416882cf0f4a56ac025807d19d20d8c4c281e7299a0f448be4985827a01f48bc883b059e26143ec8661211533a6168807d22f256ac02582cf0f4a3e3cb5e917d107a33a28bec1e7232533a641d8ce8a2f30b4441f8f4306ea0d8c839c83b20e5453e40385ca9f1f20f441d837919d30b3c3d287d9130a1984a82498594c629d45528a070f025ada053c83f059e1e943ec80a7196e0dd41b1883b1d05029e168883f014e0cc41ba8363107605bc38495b5027a1c2c1678f8f130a33a44ff89db140e280431695a0930b56ec8a783e1149e18b44c24ce9859e33a43ef87d91632453ea4f8a389f1f1c2c52989ef14ce282c81c919699d30b3c534956914cd261652389e122fa2922053cce90dae0b4441f883b229e0f2c43e8c5506121adc81080a7027a0b3c3d287d91f1e197433085d315462614552514f907620fc839c2cf0f4a1f647414ce985a204f438587090dae20fc16787a523de036c41d8ce9176a13fc16787a528c641cc5318a7522f2281a839c7d90cc24b2a810c30720e533a641d813d0e161c2441f887d10ba0c2c05795b52042198467450218fb24b2a168c83f20420b4409e8fbf0fb220ec96542d186c60f2c43e8b53220a2d3c79283090e120784994861282730f2c43e807d0e162d8c1858139026607a41688c14a04320fc41e883b1f7e0b3c3d287d91f1d391e41d8a988ee7522472342cf82de1fe41678ac720421dca681c70b1a05408641e8c198cc22a9a3b9c2cf02de1fe4563880114521fcc56287fd15621f743b989f30bde408436b87090e162ae4507914f183221f441d9317157e20cc27f952e983305bc1678c18a29f1c2c55c883f14ae1f641ba8363275540860b782cf0ff22b1c3f98ac5107e295c3ec914f22ce40828a7c16f059e1fcc562880114520dd460cc7f9158e20fc52b87d920412ede5208b1715351dce167816f0ff22b1c3f98ac5107e295c3ec877310fa40823b9c16f10020b3c51487f3158a0dec3fe8ab11aba20dc54d962114f90b3e0b787fd0fe60b3c55993010f6e21ec3b9870f1cba49b45db914f13d92ede3fe87f3156621ec8d08a3b107a2054550477382de1ff43db93010fe62acc41e883f10f61dcc73b8bb70c124a5460c8b4706ea0f2c818886b06160c240bd929d0caa005c03481eca0630f2c5b387bf1a9a0c2a60cc7d927fd2ede0b787fd260229dc2f5883d1fca4f0a3b9c16f0ffa4c043db87f3156621ecb57887b155a20fc5288e7717624e1a167c2cf0ee605bc3fc87f3159204f45558bb7264a306493b9551251a27da60cc16f0ff22edc3f9934f15912ede0b787f90ee650843f98ac9027a1c0c87f8be3012a29bc2ea860513ee069c111477382de1fe4a1087f3159204f43818a810ee622042f58bb724ce0d8c7948be314de2af450986eb212e071c8f780db20622a7c3048c1913ed40c63ee919c976f05bc3fc92868ee705bc3fc94210fe62b2409e96ab0b424a1a167c77302de200451287f3145621ec3818767107e1afc4178831142e2edc16789f9047a59a2167c7f3100228ac381887b105e1d9c35f82192cd20a7e14f827b059d2ede41883310fbe1f645a98ec3142a40c44fc47738ece05bc3f9883b107a3a4c2928a1115822aa4a1786d70e0a2aec53f878d1d562a743b993f7079621ac5db8619287a4a7400b933ca87b4414a51533da53a0064053933d29312ede36b87db0fb20dcc184830b03d2078435c80c326c201ec2938bb68ee705bc3f98525107e29643ec8772a85f05bc3f9883f0a4a29643ec942f0ee721fc3b9542f8ece1af49b3816f0fe620fc2928a591d2628443ef87d927ee0f2c435853100d605ec882830b14860cc41f78b1915754fde0b787f3107e29643ec877394da0f8c62d88728a4b3a4c3b385a110f61c0c41793672cd20a7c16743c599de29620b7c525102e50bca1e87d90ee6045c542866102de0f141e593f682df149440b8773022e2a143308a890fb2559c29288170ee6045c54286610dae2a240b7942f287a1f743ec87670e0e1c145018a71107654845458a5f20864854664887f146a2a0c0fa886b06ba441465694e1253933160668cc48ee71dccb3d56c387be2dd2b3dc7d90a4a50bc5448a5f2a4320ec41f9520a90b463c5014cc586c20c2a3b9ca890a4a205c0b7942f287a1dcc41d96bd22961af435f8a8b140607843749043199228d40fa835d220a0caca58847d08f24d8453892ab13cd1dce292943d285e205c0b787730ee24d844f3875d0ece59ec96d948503ce33145015485951a2a2c1e5936b0612) (q (ReplayFast.packedGroup 6 0x16043878711009a07ac0c0848d1632125c636858b173e2a8453a8a0714722a8c2dc95d09633183c2c081eb10f635744198b9f0cba2cbc2e581230b5a16bc32790b2891b21ec2c0870f03d61b5c388883f030220f42468497107618044198331133a124c58c8a3d0f3a28fa58ccb19154647645334b199f221fac3f18b19188f1e74506499d8b96173c623819921f216ba24bca61146e281454b89911499060641e85810e1e1c440f5887b0302123424b8a1f12270dd45d883cb061620562d28912892f21ec7f885810e1e07ac3008d9707b112363f3858b14ea281c51c8f591545060643d8ff1107620f42c0870f03d60bb41ec818103f728dc2c58a38830320f42c0870f0e221b5c0c08a05152e410c54c41818b1629d4503881513d5039e2c08b9f0e1e1c4436b81eb10f6039c41d883f1c9e3fc48f882d912b20fbc19b848d1cd5039e0f585810e1e20fc0c087110dae039a0c0c3ef1a79039e9aa82d901ce280c8128a8881cf377c9aa82d927c2327c0c08335163239ac18b8319128629e48dc899d0b7607ec0fb80e7092d327e5008a051a5e282a5cfc5810e2207ac9aa8b9f1446282451d8a65193e2ab25cfcb9f1ccf28f4533883d23b22a8a5cfc5810e224d547338b9f13fe28c40ff83351e7620fc5234b9f8b021c44609883f173d39be2c28e6d88da17ac7364e67907a36b65108da5942a476450c4c9b85b20cd4ae54b9f946228544fd8929145d2dfe8588a949373451453b48f399362a1a40ace951545160643d883d107e20c441783310b0218043078fbf102a2dfc8fa8e771f222e7c4798f911a5a458c7df8c11173d205641e887b105e16043008fbf0c1e1754418883f102e20541b1837520c226e45cfd27914c126e6a9f858b162e47644f14815907a21ec41785810c023efc30785d5106207ac4dc8369173e205454a8a3b13da36945504b9f9442287c50a8da513b920560f5883b10f620bc2ea85810c02183c41e8fbf106226e41b48b9f0ffe20525cfc7e7215e1a4c8db481590f620bc2c086010c1e20f441889b906d23a7441f8d2d066220ec40a8a371ca228e240acb9f149a293c40a89e0973f0fbc7358d2d1d3a12344f589f10b163f9a4dcc87b105e160430081eb173e26e264cc7ff1aad2e7e41f8fdd101a42c24dcc83b107e20f4468cfbf2595160643d882f106220fc41e80a70b020dec1c0860906de3b2c4688a2f12ba291a468ce9d013917760538db48b0321ec41785d510620cc441d883f107a07ac2ee858106c639dc1ba93330f6e23444ef8a310c5a3f32468c8d123b2291a468c58505c223423dbca0713d6293c51c91991545160643d882f0bba1754418883b107e20f40f585810f6e1fac7fc89b91542281c4f58697150926e63f18585150e198464d836928e632623dbcb9f06d234b44dc880f1b5a1edca39866119333c7c43c47b79b5a32644f687b71cdd32660538c9922de288a64cce672b8a326450d4e67993228026d6caa1140e28844f595c515092e7e2698c9b173e29d45038a2113d63d1434b4c9b943a297c88c8a02973f029c64c8e668b03029c41785d510620cc45bf91f509a616044f389eb0f6e326a2c0cf910b0236b47fc8b9f0b0a298c8668a4e973f297c5258399173d3fe65108585143936b66d68a211eef24e450b4dada2ca203c696895d07323fe4467495da3b2293a4acc9e913e227944f7893d8f1a2c022eec87b105e17544188331107620fc41e81eb0c0a3abc7df895906c639dc1ba893d1f22422c40f85dd2a9a36b22eeceaf245a17746d6495990f620bc30285d5106220ec41f883d03d62564417860516fe47d47bb49599f7e3abc053833112b20da46968e9d0fda3abc85791b70d262a1c51d917113d925664ae80a722fa256499d8a1ea2fb285c5258a4d149e27843168d1492bb28644ff8a4705b625728bcc08301021e8a8b2ca5f22de298a8a2ca1b149228044948a5c92b30b6c4ac51199252292a871c9fd05b627e286fca17149645bc4f050b1943e42c450250bb94c60f8c52750b1949a24a453050ad97362812056c0ad00f53fe67fc951b0d2629a44f890bb151516065188581145d34f650b8a4d14a234f4529508baca2291a804ce4f21bd3fe68718a229eef3a748b244d389a62a1a7a2c2db1496007c4f04e5781f200ea637cfdd1cad26e650a8a3b13f642b434b8a3491a34d5472788cf814e1fb2292c3ef27c910d654b866d154507ae381887b105e175446787030ece1afc13d86bd08ba21ec41e8525106208f40f5829f00360da41c0843510d618ac2d180a718de18147df8eaf11a21664b5c8a8291a3029c2cc89e6919f1d9c381887b2cd220ba2a2c2a705361f3a14fd669053e1afa12ac54504aa234446780730ce226e20bac08102e938ce38294aa97270ca45c9818b0a1124565068739141109ce1988fc31f8a27e41a889db04e6200c3fa809d108a27f2139c80313f21fd448a904b140e281440189f90fea24542f088031ff236ca077c4411c6601941398395108a3d1494180ef02b138ce9428326922b0fec00189fc879b0f3471947f3858a4baa3dbc91513cd018603091ee859f44e48a28b3c82df0ddca5740a7814e05bc3f9939b059e1edc3c090088f6f029c0b787f327361f6462d886e814f1edc053883b26011ede053816f0ffa1edc5329301107e294416787a50fb2) (ReplayFast.packedGroup 6 0x20ec13081291466277c51f81d5239e1e7424b84930c022672094c0d701ce09842c09355107e1c3c388845701ae039c41f82610b0207ac41d8e4f03021c3c38886d7025207ccacf8497093e3a5c4ed899113c1098643d85810e1e07ac48941f39c9e4d540f981ff1c9e25641a08261093e348c52642619c9e41020f9ca051c9a27f2094c58103d6039c41d8e4f0e1e1c4436b8601133a124c8208c4681cf20fc01d85810e22280c51a89e714962c84409834128e62e9206bc83f0076060441e85810e1e07ac06b8a25147a2a241ec843501cd035e69680d7007606043488129014e398c51a412981ae1a4469681810b021c3c0f583d91d3a04a40f98a148253160438781eb07b23a7406b86911a5a0604388812913f207ce3ff87ec8253160438781eb07b23a7469681ff025229cc50d94e913c904a62c0870f03d60f6406b8691025207167ac8a1e8253160438781eb07b2035c0c0883d0dae074c0738335025227ac33689e8825307fc6ce40d780761604387871103d6282453b8aad150e28ec4f683d91d2a2a5201dc0d700764d542ca80a7030207ac41f883b2011035e2c084d30b2a029c0c0887b06ea0f2c818886b061618ac5d880af0baa167201dc4d30b2a20f42c0871103d621ec5a783690a3600ec09483cb220a0c24996813328da035a094c83b09a621ec5a785d5030220f42c0870f0e2207ac0e281f3025107162c081eb1076393c41f84d310f62d3c2ea83690b2a029c0c0883d0e1e1c4436b85b5219219549ca81f5064e0f7c6a684db0cf61fb2094c03b0b02134c43d8b4f06d2165441e870f1fb63efc30981291b820ca201dc58103d620ec727883f09a621ec5a785d506d216540538181107a1c3c38886d70fe6218425a8b2b079600ec97f890d1fb63efc2ba81c503ea07cc2e282611446294416d84e48b8b1b3c53c42618b2a029c57c892883e74d2c688862d12510716193832b084a36f45ae403b907a1654269851b0b021c440f584b5079607cc595883f107621ec1b487f304c22d3c2ea81810e1e1b5c30985b529c24e5432a81f5064e0cac0e292b507be17142e3803b002237c49514655979216549ca8e4f0caa136c33d86cf19923e1c85b8697141919ee2ca90e30c5a2f3232ace4f1a221b3a25ac87b0b02134c1b488610fe62d3c2ca883d0e1e1c4443584450896100c3e587b9002236540bd86550a4e12d430994e101ad12d6269836910f62d3c41e85810e1e1c4497f81250cf647bc2b1801b09693656269836910f611141ef858110c221ac315883b107e2d3c2ea8181107a1c3c38881eb220a353497f8fdb1f7e344443c4d4d9c9e165405393951a9a34462ca80a726963444807486190c25ab26b3c329064e3e0400b82109a9b21e494a87ed21c619845e6ca751e8a28825aec1290f792436743801089a71604387883d09a629d4330883f14ba29e44058c031491134e41e887b09a620fc4868b5d21762f346ae8c6f97362a4a5e6c83d107e16045518711140e11b42ca80a70f6e0d8c5d6d42d09812d765ae890d83d629940f5883f14a220f45508aad0f7f202c67744d38b2a20f40f5887b0f7e243486484d310f61efc48690c9107a16043888b5d140e288400f89ea96bb16540538af98c5a397a486c83d0b021c440f5890d125316540538aa1140e2a8c87e8a20921b20fc2c0859503021c440f58b7f0cda31bc6ca8a2514ce282c4948a528f7f1604388883d0b2219845cf4591940e28e45518a63193628820c0c83d0b021c443f581811d5e1ecc46885910f7e161451c81ff121a4bfc57c8a62921b1efc2c285910b0220f4388883f0f6d1efe2c88581107a060446881eb0f7e1c445ae8a5f121a071ca83837517992d763f596b0921b06042c08711107a23442c88b21146a1c3c40a87b31d5e1b5c43d8fd52d2e16322c8c581107a0604387881503d61efc3888eaf0fc61b5c43d90c90b2224347fc8363107e13040e390bf2d2a2a12486c83d03021604387881503d61efc38887b30fce1b5c0e98b370b021c440c087e305da20fc2ee4591907a060443d8eaf219216342c087110f661c3c40a88d103d61efc3f587dd0dae2d3c1b485d529c20f347fc834d16ba074c5d689b7150a16441a68041045a159c0fa890d28b12eb63f5869691a32a8c2c28a88902b29d42c28a708f7f2a842c28a868f67281c2c28a028b1b279c2c289ea8a3701a4032865523750f36882903120422eb20c0c5810e1e07ac43d818111a22d3c1e69105079620521e6c83d11a2060443d8b4f0c02175441d83691ffe20fc3f185810e1e1c4436b81eb0a362a5c54c951d079a100c19381f51cf50f36468818106d221ec7ff85810e221ecc2c68b2b079a46ec2d8886b00d61efc6a643cd97ba25041e6458d8eda193c43585b12282005ca12451b8fba162c2c6858f154229d4503893b144227ac4bf89bf149e2a8c0e9851a8f670604468887b1ffe0da40ba8011107a2d3c300867b1f7e1f8c2c0870f03d6168c6b387b310d60f3c59581b308f614ac25a85630efa1ee43decdc108911ece3de876d0f6642cc2b148d183022344300887b03d61604388870f1ffe2ed4615883f1d96172c32e883b0fc64b2a765cf61216602142af855100d21db4a7948d1907e1f8c41e883b11a139ae54b8cc9153134f65108a4f0b7324a4531448d81c627320c0c83f107a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9a0d4c13d106a50fc2d5862b107a20cc381888713323bbc4ac86d70352211400592b7185e30ac20092cd03ea3d2c98741a9a6aa1c0ca31813d287e16ac91382670c56104c41e899d157e272c4a38ac3156e3fa451f8a27241e1fec54c8d8510e2214461583b507ee0fd43a481072b46224c33488c903521a2a4cec7030c561b5c41e899d0e062af455c8a250e6a2bea4cec69926aa518c41e940726fa1fec6418ca492b304f441a943f0b56489c41e88330e06221c1e381e919b62fbc9aa9443001524a63f0871a922703448bf47d58c162f42167d00f027a0b3c300860b2a3a4d2c36e80f8859f20f409e877d0fc20b3c3ea838306f20db426a8f8706621e349a894eb179e29a23eacbbb0fc10b3e388837f001a2204166860b192e02143ea40f9a6963f6c41e900f27de393c3c687950f2e03e44898f8681f34d2c24f878d1fb61f843888e4f027a0de4121804b1d8629a46088a3f25ca1b440fa82cf167a44e407c8dee9227127c786913b0bbe19945cd8cbf0b82060cad1490d8c0224c44308c2a91e72adc53d8b0115312346adf8a9e90c3180443a47e1827a20f49d6877510c21b5c38a812b0fc22e24a318ca32b011f8641e93ad0fc2554c5918e2b23991f2e4ab87cb0f39218641e813d112221823f0c83d0fc1218641e8b231fb62182448c60120da21ee41a837f110d218633294a68fc32ad441e940129a24c9c41e8ac7157a19746ad92728f97197424992728f7f400c0f88069173912d625a89df142a0d2451847b987d2286239dcc11143d1b3e3328a368d2f029c428467d8896110c0c689408cf7433ca47465585c22dca31dca5d14ee29ec74c8a008c6f0de457645c5807631c4507459f83aa352a2c8ce8d1549163606d8cea8b03204c70f4515902628648708c1e89cb45bc4f244d38e164ac2264c6610cf912763f08a6e892f125c4f195d713b9125e24b834d069227fa24bca1906a627e221ac0a71512202c6da41eb83d627da15ad64314bd07ae4aa8a908377029c9cb41818d3206020a6c14d15150606409918f26fa276c8b78a06824b049454440e78c5a58e201fc70b2b4e00fc0c0883b01cd060600d80191d6e1814256836d0b96173c0cc8ec881cf30e401d96a50e16569c0f5803b18721c2cad396a5027a00fc9338435089a0534ada80e70b1a161440a8aa7127625fc4df8a630ade568431b863b0efe1b8c2c287e30d32132415a8b0d093a227c478908103761452073c70b2b4e30e4ada96a5007604f4933814d086a029c0738497030227aa24bd16f01762a9c53a859f0efe15bc371845d23221af201fc83b007d10d654488d1024900feb52803f107e10d201fcc39007604f4b52870b2b4e0db4abe8eb70baa125c4058a6714f227bc5518ab9151215bc0d3803e892f0db424b820b00f63da41ef883b0076519224bd6a50e16125cad3803b06da3adc025825125360a746dc903d00f5125e41f8496896b471c4d08a18894745bc5144497ad4a20ec21ac03b1d510f3638595a7294a0de4a4541ebab6a5a8a0c0cc39007604f4316916f13c627cc330940e829b27c4552916f144d04964f78aa3171a2892073d3dd0c5a288206bd0df149d01864068a60807721ec0f5818101ae01845a780e7107e00ec41d86011c9e3f6c0928aad14a605345124125907a035c43d8061169e00ec3008fbf0b023f6c41f883b03d63fc407385d503021c3c388812512e624bc53b8a011366409c53989e5143629249a587ff1b060d3443c84a3214e32746b0873b201904967278261079a04944f691cf15290f369b98a4c84c327748e78a1e824b3f6c0a6403b907e039c06b887b007606040f580a7150e2a2450e869114960b6c09290c9150620443f64125807620fc52580e703d62a1c2c087112a0e28745448a030e1e29c44db8933014e018420986d70f4a279c1a680410d2208c40fe93b3214e327415e846b1121039e06b806106d221ec5a7883d0b021c440f5910504c20f2c66d851b24b62cf485c81250799018606b803b107a21ec03080e7107e2ed43008a8914be292cb5a81f39016300a073c5810e2207ac41f921d107e21ec06b8061219200ec41e85810e1e1c4436b81eb11e61804615845d10763b2c9398f550cba07cc69e8e4f01ce07ca1ecc5f913c107ce4fc89fd0ffe46c2073c0e71a36074c3df8a1881cf202c64c86b080c320fc41e80e700c2293c5298129aa222932030c03b168a039c41e85810e2207ac030812916ca2882094c0e700c2160438881eb02524f8a0a6c7ff1c9104a60f585810e22039c030951116fd018643d80d71ffe060441e85810e221b5c0f58363176a3d242ea883b059e3efc0fa8061037e336c1cb81291a5e39aa094ca0b13de053453340e781ae00ec2c0870f0e221b5c0f5887b14f229c47ff89b906c63d2441d82cf215629ea06bc1f301ce160438881eb0e1e013406b812918da2e7c41f883d092e19b42c840e783e6039c06b803b0b021c3c38881eb10f62a1c5388a03146a297c3488f591506357473f41f381ce035c01d85810e1e1c440f592ff03e62a1c5388a03146a573c54141f390f63fc2073c0d7007621ec5448ff100762a2407381299632035a073c03b0b022a2406b883d0e1e1c4402681eb18da10d45cf40d781ce035c01d8a8904c2399a073c0d7107e060441e85810e1e1c4436b81eb01ce) (ReplayFast.packedGroup 6 0x21f48ec8a6a89132ae4244883906620e0c1bd8381141e29ac0ff8b7e89131b5c0a98ab9231620ec2e24153891204c409e8aa701d229f455c815305033cd454d415382a656ac5148c172b4e0dbc1c08a4105b20a02244c131151a03a42f58a7c85032ae40748a7d02622a3409e8aa7158e29045358a0f202e28a41bd833b03fe01342f583011572204c05786810281061607b836f009a5384abf937a82a704c409e8aa7151a03a453e8ab902a60e040c285c315363f54140870b009a2602140c13d154e2a3456386331339061652086d7026204f45538a8d01d229f455c85c31536061452b83ef050106160c284888b87268424f85d9240d1226514813111921222140c66112010616098813d154e2a34563863305da3a4424441538262029c546813d154e2b1c3198a6b02a606144218b8514ad06164d0946482a7054c51489a102622a3409e8aa70b0a03a453e8ab907be530c5c380db01ee2a6c24f815d8cda170a0a9ca6b026204f45538b21151904c655c81851452054c1408aa7026250fc55886910ffe3222098c60f0262290455c8813030a28a40ae8a6b298620dc4439157107207fc1c18a0e906f0a0457d4637aa222a6a140c15d030a04c43078a6b14820fa4b438a4107d228a41998af882bb04c4520818514522ae4409860f07020a0456387fb106a1b5c0ae870b29b612264218ca485a7033c32485ac85030e0430780e914fa2ae443e92ff107620e454d8abf28c61b5c5b741538c1e0a0456395ad05022b1c0a9813114822ae44098b5c8503183c5a18153030a28a43fd81311482283c19a80e9009a2ea416c860f05020b4c1c084888503033c1404489a30a29aa140c13115720614514815305021fec07493fd1482283c5148ca5206a1b0c0e38b3885a747047f04281830a28a40988a411572283c0ff881302ba29ac8ed915682a7183c8c5860f0b563624315813105a62b1c61c815315360a0455342d3830a28a43fd815d190e29aa140c87d16c9061630780d10b5e03a40988105030a03441bd860f1b52458431b81e300f611ecb1d806a830b183c00b8019175237ac8ff81e70a622bc2082c0d106f60134b338105030a31b4243916105020c320c2d1831ab90416b11837b0c1e364c0c58ba925ae0412098c60f030a04c45758a2882630614307848915363dac7ff8d7906de20d4074813122d6221c6be82d3009904c64d0860f09122a6c07b836f106a0c4c5b18bc1158e04c452b87fb0e16000a244c2ed0c1e0dbc41a86d7157220442448b63158e1fec0ae870b1776536a244c0e9030a183c7ff8ab914fa221c0a98488887303449f341858c1e0dbc41a8185287e2a9c55c80e908722a6ca888a7c891354445534185956203a421c8a9b14fa2ae40c2946322f50616074815d14d610e454d8843030910e607b8dc4830b295c1f183ab15d905760c2815d2bb910de3308be6876b183c41a418595722ac434880e914fa1b7497f883b1536518c580415d81d21c6c0ae824328962a9c52b82350cc24f020aecac701d205745768a291572132c21c415d97122b1c49493ad076904c65208fff01d21c6c1c08131153603dc4c0823b065504c656395531082210c55384cb14ad03a630889a116320e040748aa7027a26641218131148249c45b1884524ad04c60748aa7027a090c51482d916320e040748aa7027a266455889a109762ae408389cf131e04c42278a0e826307fc19a86df02ba07f42448185112d03a658c83810826268430884bb1572041c4c78437148204c416c80e916d620dc41c833515621b5c3ff869103a6392c115827105f103a658c8381020e2ae421b8a410262186c20989a1131e21f456387fb0cc218bc5e48ab113323d0c5468ba501d22a6a5e4cb1910fa2b1c09887fb157210dc52082d9082626844c78bc9141e0cd40e982f9076608ae36f81ff045606140fe84891c7d2f2655c8691163221f45638381086e290409887fb05b2268475b8e51153505760ff83350dbe367a074c5d701d243acb29868919f20572098cb19070218445148131086e290455c899516c620d456386d70cc232947c4843990864e92109c1bf042510de58c83810c220254558843914523ff42278437153603dc656904b23de10a46214439812a2ac455c8439141e1b7c176861116320e045b18ac713424e645ddc3fb064e07d44219312974b2a6c8638a8c887349c454688c908712c662278b1896cb530c1d54b19941e2ae458c8a4103fe29ac4d094c316ca455ca388a2896cb2c645078ab914822d945589255173f210ca314b8d86760b646a04b19963221241b7861117a12d964d094d51632268452b91ab14520dec3088be316ca2a9c6f1813c96cb2c644248095171218444d08a57235628a45f1837b14d62e143158633151a03449da85b309ce599a58ccac7107a2a9c3308b6515362684a1380f706de2f9c19444a781ee0dbc57b8b19094e305a5b2cb65158d2dfe6ea8a2896cb16d453589a1107e521c52b4b5d907e53525a2c3d306152c8680b8ac696330ca40a1814128ee033c0da4b0d8c1e20ca57dc83d154d2be616c8b729153361c485862b11512bb64208aa693730d4c82f49a190162ae2464ca8d134223244f949a1ab522a344ac8aa70c5a1824107899d814e531a4acc609041e251e42087e0919304f48b78aa6912730e444843b59dae)) (q (ReplayFast.packedGroup 6 0x3d127a4ca53082604f45278f458cc23cee40586b49e37295c5828a5a9d971fd44624ccb8bea332a673d3a514b5058e2ca813d02c6293a473c595014e1614316859902c629242368a510e064ce4ad58b4713c222866938a4682c7294c01d88a102c5147e23888e70ae1058e5288a5b0ff21614317859906020bb449389ab10aa21440b1851f076e104ca388ce6914300ec52d85850c5e0c042ca84bb0f4a3b2c7e88a4710ae19bc4504ecb9496029c09e8a4f082618cc2c282ed124e26ac42a88510e9a0edc0b1859c9d931bd45fc4ea9962a0f240b74ea186962bca74bc66b24513a1e6698a509cff0dac73dc607036d399e81a93369cbf033c5c086bd090e11fc725ce4b00d5395e35f933703d2034c2d68651244e211a724c1e100f51e065698ac50f0228443728aba8f03392454780a70f020e2c5628abb0dc629fc72f883b10822b248cf8f831cae398e1b8879e9cbf2b1455d878527ae1e0472f879f06e20d7c7504e5f95762b0434c93d70f020e2c51592bb05b620f45988aa89caf20ec4208ac9233e4f4a724cac51c92397a725d5ef0189392636b8e4b1c922a72725ce4b158221045548ac528f22aea726ce570297052c0564e4ba8a61b5c724c5ff209e2b4a3c0cac514b2210c4228ac115521e040168a9c8f03392c52c8843158220fc5648ac51c921e042ff8e4c9c932b147248e5f94fe1b8c55d4781958a296441f8ac910862b043c08e4d94fe316639a90708f0331647258ac514b220fc3b2883f1592210c56087350f02121482785af1ed64f5c3868a110f560adc5368d0b0cba416c2e685cb01fe12b4683846101f939262ff883f0dae413c9e68e4898b329649d7884315822b14685884518b1392e52c884510862b0441f8ac9158a029c8cf8c829c9320fc5628ac910862b0439a88451dae2aa271fc56f158d080632182009c3f1ff478d4df18ff64532130c261144937be3fd918489c31fc427042e58fca0b926f5c80f220d378e05393d48f271fec3c94dd58b2a594a5dfd573177d2ea62da8ba89b7b1fec17c4db98bc61a326dac5ef26d9367e9aa95b68ddb205c3764d3f868e34fa113c03b044d24a6494811689a7006c269402d901a00b2009c7fb002536763fc91ae9b2b57e4af947478db21d1a6bfc7f11afd05564068f2281971fd4a9a407b819601ea0a7c14f00f5052e0a5807a81fb03f403d40c1818201ea062c0c500f5030e061807a81b3055403d40a9815201ea00cc01901b1056600c8158802f005c0ac4101802e0402081c01702052efe50589ef14f22ae45df8a669b271ba41ac8f469b0727dc50992ab150135367de8a629a8312bc30385d09a7b029c5f94c97992e2ae2688c9f313c6276c7d189e0993b076c124824b0e1a012a64ccaf5192f3d1c3748a0e9887451c4fb4825808e20925ddcaab0cbe2a7a58cca73102229e2063caf10c421c2c06388410eba569c58c8a2d15562a448b789f6964350048244b198eba2104578873116312bc6310870b0eaa224c3aa875d10822c84063873115e22d0e5538aa3241e2a4a578ced70ff628a45129479143d26163178d488d6b21bc31193ec8c4318843aa875d206a261457880c7110e2d2c4218b428c431d543ae9035130a2bc4063873106d231b4ab988430d6a2eec55e862122662a045e4d601153d2eeeab98bbb192d1ad63008f6b0d6a20d25ddc7fb18852d0e7ff8b431fb62eec9e78c970ff62f2264bcfdb013a501446494da95e3029c3ae80c715e23226421913298e303a44f94af18e621d744208b188e5b2794396907a930b26146368af0988f2eac5514985988e4d543ae875521ae1d54ab99355018e31c43ed87fb130a2892638cc4726aa031c04e88731082210cb2e4bbb97762a7a578c0c70eba1cc44218af098db1c24b454c478eba210406387550e62210ca71965f2cc23b5c1f787fb142d310e51490e11946286a617c7b914292f3653781a713ed2f265148a2513f227747c28a1a97772b1c55e8a1315023e144fb4bb7953e27dc74a8a8097533a749e894bd0b7a34bc07289e4974b2edc4f94b7f9eea278c4ff834114612dae548937914952d963368a3707d229825aed2f510a1031e4219035018e59ac06390350eba1d545ae836329da5a225aecf91110e508c5a1c60120da1ad47b54b398f0a2c0258cc0a72d0920de3308a068e5b19844f540c7814e1d744208761206a1d7c3aa873124ce20dca7691e30d762c6493e93610616135c063872d10a2538a590cac7153e2af4a3c8aaa9633499cb448837814e0dd41b1943110a22c6441b8633154e281c3728b20906f4d5441b4b21954e281c8c48a6296334bd454441538896054c2224afbad0e2a9a57cc7851c1d2bc60538af12cbe029c40792131b6903762cd903f01b92bc6a1b880f14892bb678489ee87b30f645244abf9ed23a9403d499da64e2af4a548a9e9193483c526415182a201ea44bcf292d7e0c2a41bca8d28e62eac5444681814e406a2e2c177088d170e3f587df0bda167213fc535088a110c0bb827f00d512262da931c850303348824153853a4a4a098cd2f0fba2fe2074cab901d229f4098813d154e054c2ea86090501054e098813d154e2a3405380e914fa1224520862d02a655f4a4a415382a61224520836f16c604c409e8aa7151a03a453e85eb15720614140448982a604c409e8aa70912) (ReplayFast.packedGroup 6 0x6ec52b83af05ee291c5248149027a293c5258a531d5629341ec8129030b18240c243d9ab4227820ddc149027a293c5258a490bd606ec33088e683770524525813d149e00ec52d863305ee06ea1d7c2f7148e0524517813d12b90bde17282f714ae052409e8a4f149600ec52d86331492161405385eb064627842d08c8e85ef29240a48a4b027a039c527414985ca294c57c89fd075e05241b490ff1332295c1918a4913c20f642b782f70c0237aa17bcebf1491052652383af05ca13bc0a488a10e060bdc5f148a1875e0d8c1728a5314ae3d2c42088c90c0206a2297c19d1af905265238af913fa052452b8a5309de292437587852b49052650b84ef14922be44fe803b14b622b40a485d50c1e18044f0852f1499052601d8a5b115a285c172870315f227f4523834709de29241d7883506de27841ec8041034e14bc5268c2b02923712297ca47034e0d1c49389ab12d61994344863f0c7a198c20e83ed114113be1d78af905ca02543058b4b090a1c2402484f309de154429787c117950ebe57c82e514a62c7c52b8d651a760ebc3058999090a1c248ea8e2589e613bc2a8852f8a5e2f2a1d7ca4713fa28bc19d86e503fe292408283af13c134ee1728d6506ea26645248d3b13c22c7c52b8af913fa294c71286011d7f3e145264e2585ca35941ba899914922c7c52b856f1a760f646f5cb631e36296c70a8a4e9acb0b946368a5315f227f45178b1f14ae285c64d8a471a7627843728a4911920f642b7860118ce30aa69dc32305c91636615858d1b892c7e57c89fd145e2c7c50b82e50e06294c0ff8d3b0c16266424291d521ea13bc52a8d6389261b5269dcaf913fa28bc58f8a171a762204523833b1f22294c0ff881305ca292408286eb1bd618048f88d632b1934ee172870314a62be44fe8a2f20da2d2c5268a49020a3a544f04b1f85ca1c0c5298af913fa28bc0ff8813163e22048368a4d19ce278474a8b4b1491339e3079028963f28bc5238f9122ad2be658f8d3b149a2be41378a5695f3339c1bf8b1f14a628bc4098af89a772c7c673837f2a75339e58f82e50e16339c5bd8a4d1a762204a9d4d3b85ca1c2c5bd8a571192294a673cebf05c92c7e172957d24e20bde3008a4d0cca294c524895714aa210417b48a186922c0c5e7926b07d62c42419c11b023a036c057848d9b8a16ba17bd511149d0b9617b8833149a29446738a53114219942468a49163e27f417285e313c23e047c942e594a628bc5268665101607f41728d1baaa23e4a172c1ff149a249c4d589e128820d04172831a963f182c5178a4d001a54e2246c833149a199417b8a2f14a6202c528892713561b7424f85df17ae17042878b1e85ef20cc5268a5119ce294c40588a1124e26ac17b88811d863fc476889fd18ba27841ec8a490cca010424f8bd7197a02962dd85c10d66029424642f790662934673803b14b6294c40588a114a2249c4d5896b148e0bdc2ea860f0c162784524804b0cca1b7424f8bd70b76170428786b3014a036c07181f5139a2cf44fe8a170e220db469d42f799ce00ec7e68833149a339c52988a10cca00ec17b8a4f0b1638941b187d52152292217bc21919ce294c45088330076296c17b824306c62f8c4528cff98d63a3c6b342f7948e294436f8219142e346c4568347227e359417b483399ce00ec450860119fe293c41994131e913f364fe8f6186da3b6a7a4ca5b0c5e19845238e2506c600543ea89e107b2349a712ca5b0c5e29443fb93969067294467388a114a609bc4fe86df106509be300893104dd20ce51788a114a6202c52881ff10661974b3792729067294c51781ff114218044058a511066036cb3785ce9067339c52988a1145e07fc300880b1f2622045d888331a5a0cc418d4cff914229446738a5319fe28bc71289fd0dbe07fc66495429c4b18047b0826f90ea3b0c25a826e99ff22843008ce719fe1c449344cff91422944673803b14b61fdc529869113fa1b7c4208a550e7233fc71291cc99ff1ce43fb8e2a99cf294c9d28a5b19fe294c7de8a569143292c09e8a4f1e9227847f0862d0cc2228409e8a4f149618b47e68fe1145e294c2c28a5106d24a2c6738605149a51e452b88810e1e20c2673cb6323a6339a7f0cf4913c217bc5254fcd9e92278409e8a4b149e3f345284c8f991e285a7e6c62d0cc217bc529880b0b0a1a4449389ab12d63c143378cf91c3e22ba7a4c13d1496293c5298fcd148e47647f0860914a604f45258fcd145e0dbc7a48a5b274a347c49881849e93291c01d8f489fc3294c09e8a4b1f9a202c5278a4d0cda3aac5248fe1145e0dbc68f86b49fc3294c525813d149e19b47e68c13148d3f7630895ac9f9b293c528869107023e0452486dd1d5629343048b6314b64e940068d971a362cda7c0c3812aa218449d28b6314b50c8e1c08a53102e3e0438195512052305c524860f149a0c8c7df896514953e065298a571f0204f45278fbd901641127c0ca570702294c307880b0f0a3c6c6e68a4e9e3721040d44cff907a293a094cf811ec2293c52d862f14ae291c529812914a233fc78d8a17089e1fdc6598a4908ba54447378a4d25ae292a094c70b2836569c0948a489f033d845278a531ed300ec7a24f618706294c09e860f1ec220f476d4f618c1e20f40068a5b1b124e927aac24302793d2e5278a530826))) (q (q (ReplayFast.packedGroup 6 0x502022c4ad08ee447a01ccdf520ce1b5c6f58927119e3dcc1b28b691c3a34e4b0688e7008a22849ae929901fe00e2022c671119e37d436d8aaf1ee6419c16686e90dae37ac493884909761fbc4018d1b0e62021429c85770fa215847d3891b26b2044c0d180b90602170c2cd90e90d3e01143d180db0229044e4678df50db64d6448d8aaf138612ec3f78c251a36592c47485710226200c2e1859b0d3e11c22b8c4bb1a363dcc3d28c25119e37d436d8aaf0e82270c58788f90ae24d643474d398c0e011ca7e8d39035e35e47dc801096d3233c6fa86db20ce1b5c6f58927102e3dcc2ea85ed1ee2246c023905b29fa34e47dc818f16d137d66f5892710921fbc7b9896117f2381402c85d50bf6246c389867121ca011c47383392256416c69c94fd1f72063c0084deb909217849a08665119e1b6c6554da38c4e00f4a2b46358c6a3c2a6b2c84501ad34ee52a873914a1346e3a6873f155d323e4068efe9917177c77e4b3781ae21146c3862f21d12c7eaf69618961b17dc9a0447b80fe381c1b28b711d4a03fc07e8011096211ec5cc4af98cf219dc00847a38f46157c33b85d292cb1f3c2aa87a2914b229417688492852202c467caad0e722ada452cf7310920e2c38888a5124e132c874813d0c0249a413748a58cca20347b9838b1d864b2a212c8171ee6212445289652256233c006838314ca109409e8a47a3b243a24b2c965114a0dbc212813d201e21bc32e8d791fc925964058aac914b1754304860f0c2204f445248cf955a212489595db1c9e24547b9900f274e554462e918e884b3dcc5568e4f0c1e2c341da8d1f11021b5c38888ad201e4e9c58084a715290f66a1480d6843b14b42bd41ad835a2abc3a795a2835b1d0439c893e80b308740d68915119e576c1a1912b07b2016419893ad0e6225948358cad1d0206fc6fa8cad20d63a040df84ef01ee291c2128308948f1554a7c8d410e3925960d688cf2bb6419c4939341119e1784aed495d890216ba33ac6752485249e54c87391529233e10e81ad07b2016419893ad2aa222047ea8e4f124e44ac0828e9d123604f48748633027a377c46782e101ae0ee458e48cf9d5e233a493c8811ffe04f42ecc275108d08760d6805907b24eb448a88e7069e576c4408331161a246caa888ad1faa48cc09e90e91d5e18cc4938a950bb20872493c73908da4d0c54c491b95161ce454348ad94f61ce453b48a59fca4f6a10ec59908da2a547f28d2f155906b61ec805906624eb4b018ab5142606b4516946f069e576caa8888115022c3437b8b37152106b650983d900b24eb40d6912b0686576caa88105110231745488d5d1d3a0872450c40108060042277d2a720d506b69d6805907b213bcaed81ad114232b40fa930e91432b0c54f92111579087655e8a812bfe087464544efaaa222045408fff157a04f445043d980b20cc49d683d9142629bc1aa833b068e576c8958a2d1a3e2af40268a810ed62a4409e957f09dd22865488d5d09df2a7c5dd896487b3016419893ad122a0f64532835506760d1caed912b11ce347c0268c5d14ee2ab4727900f2afe2c0454a43d9922a016419893ad0e7229a41aa833b068e576c89588e71a3e2adc88d804d14f60f641ef84ef15161dae068860f2cce45fa277c7390b2a04f4874957f07562a621eccab71c9e44e483581f51b462a6202cc8a5122a19c41a9944709de44ac4528671122a0d3447383592bb60cc49d6873111022d4ca09870f0baa232489c8b8701b601641ec925b0ed605d41dc84c10e72180455b8a99114229ea02cc069078e0164456476b914a245433883592bb64eb41a684ef225622045a9870f14ee0cc455688e70e6223245c380db2272504c2ea83d924b605d41dc84c10c02359c3b58a9491cf570c51148c98802100c00883fb11022324a0948a589de44ac19893ad0e62284c4fb834d06a60d645168a6f2bb622045da88a5254e100c1fd88c9915a232466d91bd26d6130421285750b4a169c9c68536919307b492d8b3d0206180409e8846915b22041e382cb0a12331a452c9f714260d4c53793ad06b2576c440834d145a0cc445283c723492296277912b142627dc1ac95db069a28b45c380db22724eb41a98a6f110246843878a81176a17541988abd07b2496c0ba83b92456180454f88a19ace1dae24f88a522ba162c87444ef89de284c1a089f689df24541a0867087b313bc48a867106820d647d683d92bb519c64f8873913d913be50989f706b20d04aed912b07b344e492d8cda875f0b2c035427587722df41ae83fb17820c9c0c883950542070c13a8bee83230ebc0c88016875f02ac0c8815885930b2471b43238ed64bc217bcbd70f2a44b2172c67107da21ca0ddc0ff1a0d065e3988ed682c7071c48d414986c60c9c59e81971fdd04a60cb810281af0524525813d149e18b40a4813d149e058c523812913c2069c52585ef0d12197c526868f0aca0b940dd87090b0a029c06b859908ba57220b1c129029204f40b1837501ad058e0a4816305ca06ec09e8a4f14a63d0ca3c8a4c82530b9419181bb02c61e941728a4702520bdca388a1685ef27f40dd82e5012a28bc64d8a5282c70b940dd8149027a293c52b866102c6025468d4163829204f45278a4b0076296c31981bb0cc216144f085ef12aa058c50b41bb829204f45278a4b0c5a) (ReplayFast.packedGroup 6 0x129e3c6917a884b1e349bb41ad947628fc0d68881147a109436e86df146627ec3058eb4835b28fc0d68425947a1f2c29c41ad947606b42128a3f094e3adc51e8539a42228da253ca3b14661b7451e44658c5e1e0a212ca3b035a0de450a8169146106b64fd86df1479035601c80d5035a55445188d1f020e0dec5818f56835b03545198a3b147e1a4c01c8a3d0dba06b4518878d160228dc4988105160628520d6c8811faa24f451b40d58c1e00e41b79413106a347c72786d70e2201343b580d5035a05a45338a690f1a2c042538a60835b183c1b788350dae3e1c5128b01094e287a0b4c0391605035652e8b03143500e64248f730a7222b42b695db01aa19c401c8dbb225500e6424856d2bb6035433884250fee14e44568039288e05a44738b8d089e24520b4c8490ada576c06a86710a7222b43088f730e1e303206ac8490ada576c29c88ad0072511c4678465225642f419e88391236069c0b488e72b7a1a0c06a884d04e20ec42b48c251a3606b401c9447119e262ca938aae81ab233c2b480d48d07213c20e416982d200e4a2384650ff60eb442a86831b3d20e62f7816888cb05a423285ef1235119601c94470a7222b47b988490ada576c38781690baa2f8c4739233119e202c938809d166d05a60838539115a3dcc424856d2bb61c3c01c94471072246c30581a7114a212c32e866121d223cc5f188e71922119205bc0b702d123ce424856d2bb620e448d8039288e069c425866121d244ac4228cdf01ad212e29c88ad109215b4aed8f730e1e00e4467880b0d12212c31790e91b3e182c9388be3119302746b248a58072511c0d389270cca3c44424856d2bb63dcc29c88ad1072246c01c9447124e304489592710e1e182c5f188e7075a041c02489150e6213c48fe855f0fa20ab44c64839909215b4aed8039288e165409e90e90c664aca0d6cd1b00da01bc03881ac8e2f0ddc489458d87da3c0a2b6c56d123617b401c94470ada246c64686710a7222b442493411c3a36848338331225649fc73d89268adb00e4a238539115a163483387171c3a0cc41ab834b0ce2239c306856c8e2f16342ea88cf0db62abc83388170a7222b401c8f71260e1c5c39cc36b036d1c5e01c9447119e2124650912a8da312b49b1458d8072511c3f78539115a21244b08bf9066201641ab834b0baa19c4473856d9bf6011c068922322fd14e642484bb010e576c58f93cd29910a5636882950d9903e61b0916081ab2abc3fb8854810f00e4a238849010e44ac06a8a46810f021c07c88e710920354874803925a6511a043c84901aa43a404389270072511c2ea86010c1219c477c92b281f3212406a90e9010e249c25d8039288e3dcc43a804d2afe19843178d6f0ce103560438927097600e4a238f73109204f430080f9121a16bc48a8059015e035429c87170ce2069c63045399ee624343008039094e30aa17cc60106de0d8c61542cf8c0220d45f1836f185503e6043892701aa04f430087310256233c424880b00723d845f194291ac9035609e8087124e12ec7b980d50072212485e912b119e202c0438927027a1804727891500b207fc8208b6106390356388886112620352043c8cf093e21242ef80871e4243a2043c665010e239c2ef88cf093e20447278c25027a090c338895713962abc36e8b0117ae0b3c48a80a5008232f2043c8cf010e1b749088aae810f021c467849f102216d425d8e4f109215b439c88f30cca03e464590e8810f12ec48a8c5d010e00d417c86710a7215b64678e4f24a114e601c9447184a1ce40e989cb22410be648a88cf1092016401c9447075a1fec2ef842503a6199417c87eb1a5d021e25d8c5d119e127c4088e4f0da100e646788490072576c04385390ada239c41c88ad0b1a175430089271022127c45280d7119244ac1b483fb1b4e0ca2464c8cf107222b442480392bb614e42c68601124e183c02586710ada239c7b98e951db224540fa8b288b1b20e42b688e7109200e4aed85391ee62204467800d169e245402c912b03fe204c46489271faa1632464c8490072576c7b98881169e44ac0068915107222b44678e4f1eb120e62b688e7109200e4aed85391ee62204467870f2aa2182c72e95550ce23f6c00689272256245402c87a381ca4e7a2b6c539109200e4aed8f7306ea15b4456860b23a515b67b988490072576c29c8571124e12ec34f86710bce15b234fc8811ffe339c38881048adb3dcc42480392bb614e42b88927010e233c3988d2f0ada162c33890e919ce183c0958aea8adb233c7b988490072576c29c8571124e127c04381070ada237c89545718c02365a2b6c8490072576c1ba8539010e3dcc44088cf0e6247d45da88c90652180406d89271fb615b229cc91b109200e4aed813d21d216143198087119e3dcc29c870f115a17ac6e48caa8a73233c40588490072576c09e90e91236021c7b988810e6221bc3be87cd0aca38542ea85ef10720e043384087909200e4aed8087027a4d6a043c8490072576c7b988810e62198433290e9124e3f5472e906d0c0204ac01ecd97185500e64678849007222b4af68b0c8073233c6fa86db201e3dcc83382cd0dae37ac49388490fde00e489586271b4609dc3038787007a011c1be82bb010a02040438251123601d459f94f1241626a41f78d3b072a01140558113818a)) (q (ReplayFast.packedGroup 6 0x23043c18de2915b2104a31467b8cf621ba452d27b093a04f40538aa7158e18cc5c280d7173e26844374697a26e1d0c5ae41038296040c36b813d0f4249ec26b885916421a5c4c7894b139e283c5588c71154e2ae446c85ef0d2211bc74b852303fa30ec58846978d2e2f545564859a52a306433093b7109744dc55147a186ea21f47ee8c8302a70f2c0a983090a120204949440996463efc5e98ad48207052c03e83751aaa20d42ea8611027a4bbc7578409020644e46d08b8688133efc5918b170c49052e0b5840902960dd47a1813d0d05052e09e814a8a73518c823414b829610240b580a70f422a4442c8aab157a3d0c2c283690a711e860a5816b09ae10243418f4306d24d54a3180a710de30643308c608d073efc6af462198e22a345539663153514e65168ac31d0a2912204c40902d614e40a580a7191110260b584090a731c241ba8f290c421afc35e81e9090611e493e8d0900d510260b580a71086035ca0b8369013a3d0c7ed416b829605ac443902e82d705ac204814b014e1a0ca318539108a1e8442c884b1452287c510802d144d21665558ac7153e00b4561484b909621647918aa690b321646a6950a90b32164545802d150921661d692bf1159212e5418a61202e2a4a3d0c80d134201843d08a9e8a73518c06b93450ada14e46e5880d0f43287c95f8a988d072104204814b014e210c06b93450ada14e41f187a10bba000c3418a208f43203450f8d3f1409102620494630e12052cb209355120e213ca6188708cf721c45b2905888131c240a596410811195e24184f28813210c0a5813d014e035ca188f9105ae0f4e77c8b8485af28c485a89a885571e84b47416ba8e2052c4528095014e210c425414b907e052c38480a701ae05ac43e8b5304274d5404e416b814e052c06b816b013a202ca15416b813a02549aa414b907a1c2441f883b2d7a05ac1e9814b19b61afc18483751f22216441786050cf5052e384947103c2052c03e821317c60d8c41691ef0c0a3fba109c709107e20eca38804915f61814256914e829720fc38496bd10760784131816b07a651c4b5f946111fe0b5c2048f910cf601243848605229e12bc10986570556004407d814a95f73e4433dcafb1d3a19ea6d6c84301ad36960d395649b4714b42754da19a564be2081c375080636847f781029b430dd419591ef1a5606fc3058cdb08522ec2081c1032a55363e38182bd8eee4cda087c2890ffe1d343a788a3114e235c15e83ad23f6043c0044d3b90823efa68dc0d10519048e0918dc49a272e1406b4d09ad7e5182673c375110d33760cc90f92cfd00f6300803c8917180493985cf0332122a493c92710a932ae8d594e2914b33742ca8cab19ce55b4074809528362292673c13d155533760748c8b027a029c5488a851dd62a2a655c661012a5372650ca5d23b228ca645cb4b191655b44434c8b96962664443837f0092245209ac709090a2dec09a91c0990721f41ba83cb0886112c0c6842d036531866418aa4984b2a543ff8a1e981b197c3464b9386de0ed2084c66502112e3641f8cef01ad2da660180d696c318b4a634b37a81228c2596cb9302a6100c2844b1f8c66366a586caa11a122882575ca630c5e29ba568c37b0ed52746568872da67e3d1a234c72d154e1804542898d014e320c2348aa48e5b175430089d1151a0c0439684a293a3175430086050c1227442b78e1493a329c44f2916f0602286c396c0af08b223fa234c98d0c12181439685d5140e2a9c53a86fd0ade424c4c686090c0a1cb42ea8aa714ea15bc34781a32b42298c4248601248a25fc50382f508ba11a45758a21108625541a689d11676035a575c98d0c02029c27f8d8e948f2cb427e498d8c0204f477c4927872e23fa48ecd6920b61574450904a82a70f2c0a983089237404460947b18c021c24615428d861a07a45c5830a84d71ea43d8826b051a3ba248ac4850e12182c71248e7893e179c46f482b90560f465ee83d111cd20ae41589139702243606983d3237d20ae41580d113c624342d586c30d7a079c18389ff123a21ac53692ab14ba1c14444490d905603444f180d3090e1214842806b14ba21ac0f496bd06121b5c19888291bce29b2415c5ad0b6217542438485210a2974185886b061e0cc441581e714da30a44ff48e797ba07a4473830e91e711fc36148e797ba07a43288b810b521b0a467c9fb14665adc518409380d21dc404948c99b5a2324515902d119d232650a880f11ce36944648a2091cf0e143ed80a7144a145401d941913321c0c5bd81c4919f30bc59244a3954e128c63848ad84422a92245d0f92a3e122c2d748a5a6aa213e4278a3113f628f451f944d1a25213ea3294b907d255a4a7546978e861a5a425d35501ae000c9b84515944a145450a47738ee62a620e2ca15143607144fc4839947e342452046938e6a344a341c6331709095e31982568ce327ac05d8a848adb2684a6d45399432018400144a79b96035a212c1ad2aaa504c7688ec30dae18047279349084a282c5068a01127a2812212c1ad2aaa393c36b80390fee109455b86ad1ac2214c0e38cdd144d10960d69555282618042ea888106d203540ba8ec31da23f6c36b8369084a2a5c98f84a710e60f7c89c8b871ace08440df80db1e8236cc0058aa2894f53fc5124425884a129ca9494ff143d) (q (ReplayFast.packedGroup 6 0x22c3328c0d014e1fbc3fa87f11b72275c4d189c31336079c0688c9281171ce44d985f70112055c4cf808b011a26ec63180a70fde1fd43f889d71346270c0f383d125c6266c9328c9387a216c42439085061d318e39c89b3083717dc20d4c0d8bc2106a39cc9c70e722ba64d782c7134e02241f48dc28d3b0b3434e47398f3e2b8c4e780890e722fca571c08915e91e7e0ab899f014e1fd43f889a313861c34574473982ae267c16685f70bf626cc4cd869d86fa3d9a163c69d02ae267c16385d50bf617dc2f0899b13661ce44dd42c7858e1bce37989a28d3b0b1c4d187f50d3a106a379c7f508351a760ab899f0bc217dc2f689bb136626dc6f6857581ee480c5a0905b0aba228220dc08917e50b1e163808910461b5c0ab899f06be0b1c0448bf30fe2479c4e1439186be1e7a163cded058e17844dd42c78baa055c4cf835f15c617dc1c8408982ae267c1988089135e0d5c19f899b134e0b1c2ea85e10bee26ec1c8c1b713650bd6046809118190b1e036806f00a201c40278053136a0b1c4e78089135e0d2c4d1833102ae267c6698cd91385022604489cf058f0b1c140c39120d1022604489a306a2266c19c89a70502275c17a8661080720f44df42818112268c19c89a706a2266c3fa83310806199414089bb136e106c31c8c931355100e04489a306a2266c19c89a705eb3fac0ab899f0bee0bd438989b285eb055c4cf85e10bee26ec69c89b2850319743328e528113271c0ab899f066202244cd8345134e0a044eb8ae3102e01c4037806d00a6013c02882f50c5e26fc08b91e71a6e24fa140c2cd220a0f2c43f8c4d0896100c956408995c6055c4cf82cd066202244d386f313ae39ec88283cb050221fc62681e301a22d9c4509361014e15d434e46f382ae267c07889b315c61bcc0338d7d26691bce0ab899f15c601fc6fd408998c6055c4cf80f113662b8c19883131c6e49f404489d7266a1bcc6be89c303ce05ba044c2cd10fe313422593a1036206bc2bd808916ce10aa71bcc630626055c4cf80f113662b8c166833100ce35f499a89d7079621fc3b68443089648f49d081af0a5a10ac0444d7d82ae267c36b86f313861ddc8a54c6382ae267c07889b300e201bc0368053009e01447568d7f127d1a7680d87d687231e144e342c78dc2271a0ebc2c703ad08be163820b03ad055e0ab89d3045e26ec2f08391045f055c4e9822f06b2266c1a189a7069e268c198806d00de0144038804f00a626d43748219195a34240df869d13ae1fbc631422f80da01bc0288071009e014c4da815713a61ba475a8d7d134638dc036806f00a201c40278053136a023c045815713a61ba411781ff134e43040e3830906c23cb44cd4e7b87964da26bec15713a61fd4036806f00a201c40278053100a26d268cc0a71e8d318e7a38bf9069e0d5473d89a2903720eca3147a3809a183c568810510fa2ed20c7c60f20b635f40c795d4882b029c84189b682af01b4037805100e2013c02989b502ae275c01d8415139d108633094a682af055c4e7806d00de0144038804f00a626d420ac6e521a5055e20a89af110201b4037805100e2013c02989b5011a10844d1881b02ae26cc37590f327c211747ea803d133626dc05d8c6282af01b4037805100e2013c02989b50e1e554493b95551336055c4dd8e9d0f46269a40dc9a300da01bc0288071009e014c4da85d52826269c19a881303fe206caa89277133634644dd481b80da01bc0288071009e014c4da85d52826269c0ff89a3066a023c04589b30dd608ba210c415135e10842ea8d96884310544d7881b0b42108240dc08d0122554493b899b13761dae3328db8884301b4037805100e2013c02989b5127e1b7c20a89af110226cc40d8bb10baa263417a44158432104c74289a308420cc41a9899b1a3e01343b589b7027a26fc110833b134e0d4c4cd833104320e5c20a8cdb075626ec68481bf1959108674289a3043210846e18397073a0f7c4d58ef907d2269a77cccdb11fe44e45c381bf042220b4a5882a1072a21140b681589dd70d8c84b4ee988ee16aa75fc9af075a108275ac96113ad323e3fa8c8e9d0b0eb41a384208d3b0cc41aa8309079626ba2f8c5f10bfa1a7273dcae3135d38de1cb83cb084226ba712c03910a12b8e2f685f70bf617844db89b315c6266a710c5d51fd60bd4332898d137537ee4db863905e9323e1a788c495c743944dd469d936e03444cd42b9a3ae0ae22a5caa7191e2a6a252d3ef15c507e634e81f90d66152c2524df59c421a225f7c37117dd37ae1c180d122c247fc12185af2c764f6266bc74319ad2ca638591e68f7f0dfc44082cd0e222ca473b8253037e1efa6f1c45d0b6536ee3488a9495ff264c4a78afe9b471c1c8fb4da1890e2e726a6c37f1ddd34fe53190ff147134ce40589a126aa2ab487f8a669a1332b4740904a9913182c7634c1988ee37942d74b9f83ce0e5ca6645a38b52168c1464b8f8bfe4b5c14885af1ed6012403d806b095a368a5b2c3d11a652d7643591c316a7034c5c04afb890a0f442d880d317022e3c4354ad5940e28845778a4e924f03142d74907a7221fec98c48a5a82e538a204c1030296221c09e84090c0a2ed442c9582881304f426b81030296029c7df89071fb6229420480af124e2c82483c13d09ae040c0a580a7250e49bc42188c1a75a) (ReplayFast.packedGroup 6 0x25cc14084c9083602344c9809112f649f42418415971e38144bb42f58a8a25cc14082c712c6105417a45f1811a264c140898f10fe265c3f7841b0e0a53244b942f5858e258c0468993050221fc4cb87ef08360c2419882f48a8b02344c9828110fe265c3f7841b299113261b88b590e0e079c1e48b1488370a041638963011a264c36b86e10dce1ba436d898f12e6257c4c181e706e22d6420ad27d08071da478b41118222263a0abc08d1326200c01a803702ad0bd60468f4713250b1e04689930fea02444bd82c712de0bd41a88339069e256c4b3895f0222263c20186d70dce34e44b94403811a264c4018035006e38145fc86b312ee17542fb898312e60cce386904e8223200c08842f5858e25bc04689930fea0bd44c7887f132e02344c98df713061fd45f98f47057617542fb86d712ee413c4b942f5811a2bd44c942c788260a060468885050220ec4c54281806a00dc36a4239900a257a046c035011a260c11c8ea7131d08e611c808d130622044b7880b006a00dc359880b012225ec01986d70dba1b7c4b9895f1aaa0db468089668473202c0468983012225ec01a803712c61acc36e86df12e6257c3028ba0811b08e40468281132e258c3fd880b006a00dc04e80d70daa210c4c54281901602344af8035006e00ec16342398472265c01d887d107e263c4b78d2112d508e611c880b0c5602444bd862f0c7225fc4bb965b050108e64058238858f263c3c28e28847302444bd823912fe04f430082812cb620a4a1f9227212a06a2140c09112f6180401a803316f62f8c198837512ce38344b74239812225ec330823912ee18041408b7b17c60dd44b391d912dd0a063818bd3131d08e633082390e061c24140898e84731984046895f012225ec01880332b56256c2f7823906ea26e44b74239812225ec046895f006a3d0c4b986eb1a9633244c7898b1102210c4b78c0312d50236385808d2a96258a046c09112f600fc4cb880b011a25dc09e897f0c6608e44b7888106fe263c7a186610503352c4b94239807e361c4cb408d8e1618045bd957d0119057688181e517b90246048897f0b162044019803702b902464088033006e02444c985e117bd05be4c181578db61aca088c035006e1b849b740918cca04f40488811006600dc2e085df0bc625cc4ad8b9312ce0444aa88381107a263c4cc8997226e260a088cc1312dd02464088035006e1b5c047809113261b5c3818709131e25cc2ef88b88123205c08b897f0b1600cc01b85e122b9023e3598982811b0cc4692408b8dae1af456940898e2647da038caa700762aa2037cc6501ad01b606b8b070d9e21ba029c4d71b0d014670895bd2b010086027802100622c42027c08d1336023c04589bb00da01bc0288071009e014c4da808913a6055c4cf8091089e54444d940918112274c3078157133e022c4dd806d00de0144038804f00a626d4048800d241e273a048c08913a6055c4cf89bf1eaa268c3078091135e04447b089a682230444048c403011626ec048899b0bc60bd2048c08f0112274c01d89cf02ae267c1c1860f203e0a02046c08b13760234048876a811f02244e9813d137e022c4db816f1375022e04489d302ae267c04583790706268c4cd808f13ae30e409e8415137d023e0ab899f0112274c045837913460cc411c8ebe811702244e98157133e023c038806f00da014c027805101162dec61c8eb70dae1c2c38889d7136624fc66b89ce811702244e989b7027a26fc31682c7011626ca163c08913a6055c75b899e847308e44eb8157133e02244e9837f058e273c388800d1102468c3028f2500961efa163c08913a601b4037805100e2013c02989b502ae267c89b89c31c423bba11cc157133e02244e9837f007630e441e92ff1d6e273c4db89bf133613244d9416f8122333a088c9d7011a0fa41998bce8117023404885eb0d1d0226028805300da01bc038804f011224fc04586db138d022e028805300da01bc038804f011224fc3f882c6811302240ab899f00e201bc0368053009e014420d89cf022226d4045870d1796029c57a408b82ae267c4d985451346079c20d89cf00da01bc0288071009e014c4da86e10222022c8a586c3047211740b790f28a8b106c4e7806d00de0144038804f00a626d40448f2e822304444e342c781123d1a088c11113461fd420d8ae3139d044620d89cf00e201bc0368053009e01440888ae3136905be0ab899f03ce17c4186411182ae267c08889af06e2079c05387ef061a2d4c4eb4111811607d416389a70112200c0888e79135504460ab899f03ce022408889cb0ebe40d48d3854502de26dc665899a82231cc420d89cf0122271c37081108a8b055c4cf81e71b52266c20d89cf01164aa48f280d304722e0436089d7090a1fbc4d985fd1c25106e5748157133e1c1c2a2887f13ae1fbc3268c0d136e26ec20d92cf13651516044873913ae1fbc60689bb0a8a1ddc32689b70f3e1bce2ff966c8c9b022415d454582ae267c166873913ae1fbc6318c0d13761c1c045855523ee15143eb8b9d167e193457c9099254a26fa326cc572bfa19344cd927d0bf61bca631c157133e1c1c04487690fae15e43cfcfcb13651ce60ab899f0e0e1d9c8c38c770116055c4cf82cd0aaa47dc59f9187173a2cac3cf864d2132303462b89ba8117055c4cf808d0122))))) (q (q (q (ReplayFast.packedGroup 6 0x13c0188ad88faf00c402791d0876f013c1db45938062164a0afc03102bd0096018804f0049128602784a08f7f00c484047b38062013c7fb479f809e00c48064519806214623c9c031009e3c1a004c03100111dae018888a8e7300c40278afc8e3300c402788ae8dab013c01888aa8da700c4027889480e700c402780728c9b013c4534057809e015a321c04f114517f60278b0e8be3013c44f45c9809e27322d1c04f00621e4a2a2c27b1739120e45280d6887b282c5049137141d106e3328a60875f1cd417e833514190c4623f8151266d0bd67c480d6858f304452e4155a68e28fa09fd0eb0cda0554439903b009e00c434886330d9211bc428874f164d04beaec9065141104a61958129064d049ea5a8a58812318ac6bb408f8e2613a2045ca3514965ad47c44035811e439401a8d19011649f40788035011e439421e8e33011e439404580910df603363748ab881170dcc18480cd00d2023c87280a7006a03c41b98817024e07b42418281095a116c71985290115049e0f0808f21ca029c01a80f12c150336066808f0c0e173c09f808f024e04bc30380f50cfe3ee40908b90827f03342d1808e819b023c093812f058e43940538607006a03c41b98817095a12bc066813f036201ac2e6811f11d60774188413f86e60bd2066c3730cfe17240d7819b027e111422080cd075e220a097c6d7011e439405380351e8d049e40b811706e6049c097927d011e181c20d90e5006a03c42e585450be24d9c21e45f1a50201aa21ec0a72c15106e04790e5014e181c01a80f106e6205c21e42f585ea106a097c127102e023c87280a70c0e00d40788373025e15142e5843d895a582c20d81171e51106e06182c591d604fa097c08f21ca029c01a80f11c66582a093c817011e4394053803501e20dcc0978117024e12b420d808f03624394053803501e20dcc162927d00d60c440f4960a858b06bc04784af00220b1440b81170362439401a80f106e615e418580a7087a1f5c3bb960a824f045c30385f10af213c409385ce8be30dcc93e830b0c0e047c2e7412f811e151409785a38c0e172a097c373006a023c163812f0a8a181c25689d1251e23ac2e645458cba21140c4412f902e4394053860701e20dcc097811f022e46a440384ad0837030c17acf292c150b1e41e83cb011e181c8728373058e21fc28d830b26c21db42bc886b0a620bd460a842b128a10560cd8c3c85eb181c0d7812f023e13ac2e684af0cfd0b1e16383cb011e181c0788373102e3154184812f023e0bd42578d411f72154c27586b90e310bd6163837318aa047c1e58309035e03c404790e5014e181c01a867f0ba212b417a42c781e2023c87283cb014e181c01a8373107e0c2c18482c7082a020461e92930336110220ac67f2c620bd606181e12c150b1e04293a12c3d022e0458f46811f00d411c808e8533205cb1b428181860c2a11ec299222908e6068860d19a205be4ae927c811f205c5668d3c80b3029c02c8063940a231454d4059814e018c7a38a030df62a3201ac08f19a201641a18a350bda029c01a408f80b20d0c1cb83cb078e29143f7808f1b1a2d5c51c408f80b20d0c1e58a450fde0e5c96a8854806b381476486d70df628ec01a8a4080b303c40478a030bda0162063cf8913f901660638373061602bc078816f011e280c11c8841107a284c02c92128473280c0538a070f6633ca0b7c0f1018e023c1b9830903d24d847198a0f014e2c2450540c7811e024607883cb14260e5c50180a722e5023e07883730c1a03446688c55072e49f450984810fde466c2d9408d83d2168c3614037867e231201ace3326ce4d82018c031130d00ce2fc89b88063202c047808d012225ec01a803113061b7436f89732b0a257a018c09112f6023c04680350dae41b44bb8031006640bc418882f12e60cc42ea86090dd6256c4af8d0321a2258a01ac09112f6023c0468035006e190c34c86911316260c06386d30efa1e144c787031f361f3c418882f047a0a7c2d0902f20da1af435f943502af2624397408f811a264c401808f0fb6029c3f787f50fe2265c4b1898315f625cc3738642811f023c4c941118dce17dc99a408f8222055c4b3816f12b60d14047416f82ae259c4018035006e023c19c833f0686258c4b7895f01e213244c195ed0d65023e11c80351bee260c0ab8967100600cc18e8ceb07d2023c4b1415782ae25cc373816f17f106de1b58c4082af055c048897b0c0e2bdc257828112be0dac90188a1036d0a060b78157012225ecb22833106aa412c450896e82df055c048897b100600d42ea816f050217b44bb8d69090a12b496b892712c64974001904f12d61b5c4218cc913150a062fb897282df200c01a803702dd055e4ad81571b26257a0abc95b02ae258c1a88df717fe260c2ea85fd0bea25cc199897682af17ec5848cd317e6263c4c18357011f13244b7408d85ea055c4c1808f05020b1c4b1808d132602444bd8d5312ee17fc87d90e507a2256c4cb85fb2bed0bd6047841b011a264c4b985f71171023e20d808d1326200c01a8037011e02344c98281131e21fc4cb87ef08360b1c4b185f10a8a25cc17a81e90c9a105423c8483090a01ac9b0889725b657d220ac2c712c60bd40f081e90a8a25cc14084c9083602344c98091082a25ea326c2c712c60bd40f081e90a8a) (ReplayFast.packedGroup 6 0x29c2428817277214fc2f486d70d6e1c3435d80d1061e0a142d946bb93ee17ec99145e9a09e029a29fc02d0fde144c3f88ab5014e121440b93b9030e186c2ea85ff0c1a2eec29f8f3f0722284c99186fb158e16c406987768aff079c509453f830e186c01687ef014e17fc5dd8a9f0c1a144c31585a5050a14fc3f78bcd178514fe0168817277247e479f453781a6542403545138fde00b405387f1156a2af440b93b90a26284c37484850a7e01a42bf81e1171e2a7c29b80d113ee17a499145378fde205c9dc80a70fe22ad42898485157a284c37485370b5d15fe3f780a70fe22ad424286c28a7f1fbc3f8802d156a029c24286c30fde029c3f88ab5157a205c9dc851314261ba424281e900d63dac29bc5d50c1a4c8a289c1e70e1a440a1c6c289071909a650a8c2f16e500b613487f5102e13d4053802d0bc217dc28993891efe286c1e892e28a27029c2ea87f5090a43ec2d78bdd07a254348a98a1f018a0c46256901c805b061c27a8269005a0c443fa883b0fb2115e3308ffa8127029c033864f221614dc2d885ab0c061af423090ef01261c1c2bf8f970aa2174a188c0a708ae0c4427dc0a707a2144a22bc0a70c360a241c68485090e11fc22b84fb014e0f44971881710562224749949d0a7d187667789fc8a7f208c29f8c2921cd14fe53c86e91401115e053883f0fb23efc5268457180620aa22bc0a705120e3423f887f0c3a2a6a016c269030e205c27a80a70fba1f642da865f0b76124c80e802d0a7e0a241c68485090e115c27dc41310fe13ec30e807f0f4e0cc46148a0e88af205c29f885d1076029c144883f10562224749845706624584a4e4457902e029c3ee87d910461b5c72b861701f2115c6148c9e8513029c1e882888c3b029c1e884fb05120cc41b8838d10461214b1a453f814e0f4457d930d090e4214289c28910d513ee05383cb18aa3924184402d830e197c3fa802d100213663ec886e805b09a40c3865f005a1fd405387dd25e211ce50d92151449108e37c8a1a805b1fd4134876714521d74513802d030d0c4684284870ee20e32144cb81121a029a134c7f104d2061c30d92950a2509a63f880a7051235b4327908517ba061c30d87d9252a0c445328423155e210c13444238fe229941338d6d030e029c3ec84f909ee540467c82e501f224fc4f68f710a450c463f880a7051235b40c3861b252a2f743279085059621fc41f8cd114a219f41ae909a851335b40c3861b014e0c4426c828909f61db45b380d30b5a48dc21185b10bfe11ca27dc7f1252a1fc46b68ab1014e1f6429f8a3b220a034c27d453f8fb221cc3f883ef107e2942144c83f0511144e3f887d91076424227dc763282113660c3861b0fe23f9441f87f1062235b426c8a510fb221cc7c492f7220a28ea26cc7f11ada029c3ec80d30ec62d9c84844739cfa0a0c00d81ec86231fc40c3883b155e35b441f861b0fb24a5414483cb10d621fc8464289830e1fc452887d919de29920c3c187107a0a240c387f50fe213d45108aa106220e3605383d10b62034c99b86c303d20784183806b00f621ac29b901d0f8e13642a8857e8623061c3fa8a210512029c3f88aa1090a121c53a9085062201ac99b81e90dae324c18480d10662379c4f543118fe22a840c380a70fea28841e88487210a121453a80d3135e16b418581e70baa0cc46148a068513061c3fa87f1014e20f45108aa107a2244a13fc6bb0b6109a66018a50830f1fbc55584f5030e09a43f787f1156a210456188172772029c3ef8b2529b21c943bb876901a64b0c35d92a9061e296c1cb838c84d3029c3f787f1156a205c9dc8269244e07a445a426984d2205c05387ef0fe22ad49dc8629116a078413f81170d7909fea1f831084d3061c32e87d910e5061e40b87ef0fe22ad49dc80a7030e2114a408f1d06ba3ecc0538117266d061e0c387ef0fe22ad44208ac3102e4ee4134877729b226c2134c269014d061e40b87ef0fe22ad49dc80a7030e09a603380d32586211435d92372901061e32e88170fde1fc455a93b90eee0f7c42294811e3a0d745b88cf10c520a14441827e82cf144423940018dc200043c2880b0a7e21ba000c80b1a161b8414491ed030e1b4c47a87390fde1e1471191f310a621440b382690a2618742fe800109f50a263c287ab051233224d7c0d31925100e0f3835f080647924d5c7690d89269e5708bf283b307645f749a399a6189a4cfd0672645266e5608a27067228fa4cbd2611c39264e4058c1d0655263e3a0873f0be1262e7e18a112a2e290a4c3c1e12269260e6088a6492ff03945fa422b83a636f41d9822a92f72a8c53a869f0bbe127c46f89ea92ef322c0a5497380121c62181c3070606094a163c2c714e525be7768a8892d736ec54b48ef91de287a4b3c70b2b01258e58f8aac92bf1dac2f8495d956200ec55a495b8daa17c24a2caad14ca282464d8a2291df286c8ac89dc9173283c5028a0728f2282a027c04f15fd09ae0278fd2821f013c13540318062013c087422b806208aa052c04f01490fe6018804f07f10956018804f04a922be0279458915700c40278fd6914f00c402788ee84af00c40278256800b00c40278004914b00c402791749147013cb25489f809e58a2100c04f04012256018804f2a49222e0188e1e851f013c018828e805f00c4027802e900f)) (q (ReplayFast.packedGroup 6 0x29c0c3806d18720f1601d87d9107620f429c424d8e762852036c0a7030e1b5c01d87d9049a2d5443e883b20da518c41f806c849b029c0c3803b03c609340248915094e0f12289c0d707c6436468844a7807620eca3187d9091320fc25343c58e4a27fa126c0a7030e1b5c01d87d91726093441d9302849b061c0f180a700760f1412680e914c227fc09a86fd14b90f1607486d7172627ec51b86fd026a28ca126c18700760fa43ec883b28c904d609a891483c7061c01681e3294200ec1e286d7014e317c305882f10fa3ed412687d9107a2e3455043c5814e0934424895d187230941e285e914ed0f16053860b2b323bd451d887d13050936053803b0ffe28a437786f1143627e4305959918723b0450a8c25182228620f1c187005a09340f18a6d049a1f6441e883f078a2aa2113c0d127d5078e0c3824d005a078c41e8aa9014e09341e58a9d0cda089c7bc8ac519a20b564fa80a710fe0f2c54e87dd1eba2c5c521910506ba034c164cb6710d62f74165867c844f093411382c910fe2b4a164c37101e20f2c1268ad316da31340c68508844f089c55941e3805a061c1268ab303c6089e53f86dd1575078e0c3824d005a122455981e320de28420f1c187005a2aec01680a725c227d42ff8ac518b6078c113910b1fc642143b7886a844f029c315864f17ba217c03f82c91f2a29b20f1c02d158a029c2ff81e3221620fc52c883b044e0b520f1c02d014e4b844fa8ac510fe29b43ef8bdd10d2078ca668a432a060cf45b9448998e6093642486d7014e00ec41f807d01ae093461c95ab1f6a0f8c244895d11fa2822244c4890de23d4a244ca0f0dbe2ae2126c0a700760934244860b198229e43778ab88913093436b807d00761f7441a8b5b17c60dec7da85130912448c6384513940a1bc454d44898a2612242f18ba48a271bc460889fa849b2a5436b807d14ca20fc06b87d91185061e36b80a7030e1fdc12693cd2832144c51d893f06f22d6c5bd83b50baa23444f689ab8fba41fa4b6c98311a124fea0c93cd127e144c3fb8a3b0fbe1fdc053837514ca260c54a83310c020fa45b9493f8dae029c41a860b18b9144e9e694190dae029c1b18be316f6182c4688c5d0fee029c36b8be30c1629dc2898ab10bd31b8c55645138fee3b0c5568b9b2a224bdc4228aa0849b061c36b8513277609349488513005a284449f802d0a26061c9dd86d7014e17a40698bcb0eee1e022f4c02d0a26029c0c386d70bd218344fa85ff26121754242824d0b621af4489c62b005a4eec14291f91a4e29b2126c1870a264eec36b80a7049a246c489860d0bd1246e0689530922700b42898a7f123628422bdd5c7173a3b7c2bd424d805a144c52189f5049a2844489893f94fe246e3758aba922700b436b80a70fba17a42ff85d5153a4c2458b424d830e144c9dd86d7014e079c7a6804b005a144c53f81870dae2aec371802d277619cc1b88a6d014e079c56287a7121a4aa452c8a4307c20cc43ec8fb7055a35d4126490d814e034c58a47a7890e26aa289c51324ce061c28987a7014e36243fd86d70fba1f6450c89dd034e23d42ea860b0c02286c50f8ff50d1a130c2dd48f5814e1fec50c88352afa0cc450a8c11143e246c6f948b5814e36244ee81a71fea1a223d3c0a70ff61b5c1bf8ec3133215fc50d8a290dc628922bfcd8906fe26640258f2508765292289c1870ff61b5c05385130baa182c300860f0f4e20042bf88f5195222d450248f5814e0dd4a318fb31ccd22d653986fd153520063ee8b472aaa287c4ee8a151fea2c5a3d3c0a70a26180430581870f4e200452e86eb14cd200605387fb0baa182c300860f0f4e1f6440089dd1fea069c60180d7108a2ee451048018dae1f7442e866517520d8c794880090bb29cc3758a9690030d8c8f780db0fba1f6490047a7940228143328a0b2a22281c4ab884122351c9652e86fd14d5144e36b8835105e061c3fd85130e4a339c2bf4725814e061c3fd85130e4a11fc3d386d7105e22045f1883506f6029c1988d8f01a616b418f817103c202b406d831b90020c6c415c9df146628c483189fa86371f7c3ec831b1be6491a400c7df0fb252e418c8a3c8e4b1b5c41a8725057a1e9e4fc8a1b0dd6289215ec0a71ed60af2392c6d7014e1b042bf83050b5d15fe4fc8a1b0dfa28a2289c6d70bd1061e36b802d014e2b2455e85130afe061c50986eb209e2a020c3cabd0a2655f40c3457f805a2b2455e80a70c16180454086eb0dc6284c56385439d862a7c9938b9b290214fe4218cf68a27029ca0c8ab50db21b7436f8b891502284c3058874830f353426a402d8fde00b42898a81030e1b9c55e4187805a1fbc29f89f7030e29142898a810bee0d14411453b8a8614ec267453f8fde00b40c38a450fe22ad440b93b9014e034429f8331068615fc186453f805a1fbc2898e031501061e01687ef0a262a042fb87f1156a205c9dc8187014e14fc53787a701a2525c39247a794de17dc621472598a6284a37dc0d106c2180c14646bb8e0e4a4229fc81727721fbc54085f70fe22ad430d80a706ba3ecc36984870a7e525c9db86bb014e1f7496b8e588da725b49b5453f814e1fbc3f88ab5090e1fbc3f88ab5102e4ee430d853f1d5a51ec423453f8fde205c9dc853f014d09f6105827c8a7f03446c145138a261fbc3f8802d156a) (ReplayFast.packedGroup 6 0x7bc19081150066029c3008269083e221c83688911ed616ac2d783050d8614d432c88451193187c0054891814e1804a1f86b91b8a2c7c87c8e55063e539220fc0a7110e2de2155ce171b8909a61a081ef022a029c300806d0fb61f641ba8b7b051a02bc13480410556107c8438abd0bf235c436642ab808207bc0538601051a02bc5bd834100a20c8408a803300da13d42fc811901b617346e285cf0aba22446528081108653b415586c2883f01b420f80d710862be462c8ab6883f1f641f78b0728c61e144208fdf0bf238546234269822a29f48158af90f0a210c4d483ef01ad07be0288321022a00cc053860103de124c1348921161e223420f883395021fdc53b441f80da107c419488d919227da419c0410bf2133a34dcf892022402a20fc56f171109a6053841f16f200cc08a87d904d2221a20fc375014e0454028832100661804036841f17121a6c26a441f806604541ba883b28c620fc3ec8e0e80a3029c30083210066223493381ef16b623d420f85ab0c560de461c811517120bb40288edb25de20cc03f90770c8a4eda448c8910aba44a247ac0a70c02395458a85ae9123029c2598be52a3e16ac6c585cc911b04540538c3928321c2c4484321814e18041908c391b1237aca0c4321814e00cc082811501d201b419092ff155e18ec42189d118b2501a31dc8c30fb61f6406b8cab142a43848c78a248643029c0198105022a1f645748269907620fc74141158066029c036803b022a24c4082941911861c0caee8269148a29bc55e91d92086223447e4269822a00ec053803312620414a0c8703182e0cc430095dd0fbe1fec134431ba3b226a481688fc822b00ec01980a70c022bfc08a88610e2223d4a0c4115807600cc08a81ef09260af65878b9100da1f6c3ec8cb515f907be05386010b9e122c66e85ca822b00cc01d8aff014e18043818321057a371406d8b7f063500ce0538601006655f4026863b03de045487f870317c62dec4618aaf162201042fc89cd1b8a036c4dc8bc8939b0be405341ef814e063c7ea836f1301045631d80a70c0200ccabe806d022a07bc4618aaf162230ac22e94df0ade1cea0f7c0a706d22dec30084f517720a3406980ff03661b4c24385ab0a6a1b0c0f0830701fa407425892a7002244e414d84e2822b00cc31d89cd0c562f14053860103de1cec6388a6b14fa0d8c5dc828d034e01042fc80db015e04520f7c63b139a18ac0f78aaf162256845e4ca6f0ff628620f7c63b014e18040f74bc5814e1804abe89db1402283cad089fe939b18ec053860103de029c72a80af0c761804019957d1186125c4e68b2f01b62abc58880410bf20462588c9f70ff62772557ca810ff6286a4e6c65d0fb2273442194a693a32b0c3fd8a268c7720fc06b803b1076518c053860116a220f431d87d92d8229a47788a628c7700ec41f80d7107a00b43ec89d08067029c300806d005a1f640198849007620ec41e883f18722d44a3180d7009a063c5578bb510b6473422e89d10c762c4441b907c962315bcb5b94df13c52abe37889b313625adc3924033814e1804a0c8be300662e2457e871b014e18045da888708f60f7c8e448338fee29dc0368b1110822aba019c0a70c0250645dc80db0ae22184587804d031e20cc3fb89ed14ee299402080329773173459e8b870b9e066c6ed4833814e18044fb8a8114de2f3402085f906a620ca5d2c7dd27092e4651d87f714892e365cd95111f22211451c4b538e761fec9ab42618fba09843fd89f7157a2a0454f9327239d09863ee8a1b1fea09822a1c543157922d63fd862f116a286259fc0fd23dd2c9e03d882d1fdd2c7e6428dc4962b14c4859848a96231fdc94a8f6f20ed2abe53b8c59155d2c3e50987f7141123be05387dd1da22bfc47785a115fa27b4468915914ed23be3ee88ef14492bfe44080a71da215c401e906d2832121c23f945e95f31f6c0368af891931fdc4f64321814e1f74a0c838511921c0c4cc8b7b0ff60c8257ecaad0fee2af257cd463231d2ba63ec85150ff65732571cbc91579226644c8ad98c1e0dec68d4a0d9b2e347c0268ad0928b151428a87ff128926c64d88a6493af035c97b83e31361274e2f18ba8939f155c4e749d194d633bc03849cf955a1ffc51244b9ab7a182c01d84b9183527363ec86b4939719fc6404135987200ec48a81350091271e2ef95fa82bb1c34328815c93071c3422f86f302bb2e040ae486981a22f7443489829387476452149bfa61234ba4ddc31f0cb214d436149b780d24f124dac04103fe0d04036822c936729dc3ff8a1a93631ffc50c49af944e1ffc557498386ee4b7a426c07b0b591a6e3fb8a7714ca28242b7869b109a2f124b6c7f712da28ea49fd4630cba136247ecaab0ff6288247ac8f509a9230e50987fb13f11cee56387fb14511c9651487ff12b91bc650487ff13f11bbe8368c3916f621f41c245e994421ffc550454594761ffc50a424d849a286229cc0a724fa121c36081e3860e16c20c3c5b1090e49f2036c02d00da078c0c385390ece1e0229cc02d030e078c03685390f021b5c0538bcb0d7e1af424385e90a8a2f722f4c06d005a061c36b81e30a721af441f80a7090e20f4554886b165617a45364539830e20fc29c45e9805a01b4b4f8a588a7300b40368a59030e1f6441e8781155221fc6778a6c80db))) (q (q (ReplayFast.packedGroup 6 0x1494521887907be1e7c22183a1028e0d9c22389f5033a02da049c76709ea029c243809284b700b400e8a7f05aa0af45368ac50e42029c9dc93cd15761324508825b00ce01a43b484871d124cdc96b81c7022e27d44da85d91485096e00e93cd277200b415e8a6d014e107c016801d057a29b49dc80a724fa33444fa8ac5279a13245088abb14fe1c8452189b5038e48dc069890d0eee01ac08b86c3059611fc143807b04b6211a16ac02d003a0b541e28aba883f0d747d986d2878b00b400e8a7f153a1f749c489be86470f2c27d42d5803a00b454e82bd14da2b140538323279a528441e80710796334433682d4864700b400e8a9d057a29b456280a70fba240c382848517960c8c71993b9209e1ddc9b085d5258627d498483c5162e290a15ec02d003a2b1415e8a59083e104c00e802d153a11444228aa9003a00b453f8a9d2a222aea228c01d107e4f349dc8845014e1c142428bcb1c66413c3608777234e0f1430681e701a651d220fc01d107e4f34053838d003a00b44228aa9107e2b247dd93cd2772107c00e802d108a270c554441f805a007433080a70df627d47be8d26857b0f8c15e43c5805a0074554865f279a4ee456480a70e0a12145e5904f0eee175430680d313ea244c2d8438d8e0a4b3a15ec02d003a2b143ec83c5005a007415e838d14210f166778aa8871b0074016883d022e2b249dc93cd2bce479c4fa833122490af600e802d014e5a7c554883d15924ee49e6811726ce489c48f89f523fe180c91d401d871a0af400e80a718da20ec18d803b107a518c3ec8dcd14c50e3625382bc863700ec42480a70c162d4443e89211dea151439289af139e1bc215ec0a7003a31b430582bd0e1e2bf45c48785071a2104422831a871b216426c431b814e211c3ba800b0c3e3ea215ec01d014e31b4a0c95bd0c162f8c41a837b23aa0c6c15e84930b9e172c7dc81990cfe43e430f8e548637029c00e8c6d2832182c41a837517c625b426a41678e062002028d6b7153500ce0c58440803b014400e87d902ce00cc01d883d107e01f47df82418c46035a019c03300a2059c8d080a717c617545c98363003a0904794831b24ce20b48f788871fde52c47d986d306164cdc29a8538863700cc028836302ce00745f185d5014e09047948b9309ea555435d8d8f00ce034c8f7830b234e036c03b817d01ae414418d43219806299a18dc7d920ea2f8c2ea87dd0fb216f2120c7dd11a22bf49c2883282cf00743ee824102ce1c0c4688afd0cca42a4419416782ce2104422893f0015059e1208051003a01b4053859506361a8c93388b90642151ca31872102ce0e3453e878514f10e360538ad9071a17e4a6f8fdf0ade2e9454d438d93d231c490789ee82cf11442888a4702cd0c8600e8fbf09b10c6e3ed88d117122bf459c95808483014401980a7048208d43d14241803a20f47df883f01ae00ec01980510fb2188c0abc03b06c639ec43e8c8304822cb2028c05102ae2abc00e806d15c6055c557801d00da1fec1908a1e82af2abc18d8b110066007427a81570ff63e1c420838d11f9055e3be9419210e4fbc3aa8f9b0a86055a1c6c77d28321fec50f90e11f0e179c3aa8f9b21fe1cbc45a8988863700cc00e806d014e183c5c98051155e5064abe87030636210c1c690e10ff6421a1c6c7d915c61fec9e78321ac02289218dc0a700662e4c02894190e062abc00e806d28c62d4c5714051803a0f12019c01d014e1f640288033007620ec41e94630cf6045643e8ff08067014405380330c1e37ac0824033806607ba028c051022a28cc1308b9103de0b1c52085a1171a28f2163d20f1479098601d883b2ae9045602886650fba04544be89e4822b014433287dd0bbe098408a8c2284c319943ec803b107620fca318de101ad014600e87d9146e0144130803280a300743ec8051153e098601d883b107a2a6c54c8fbf1a15014600e8a37109201444688a6124ce3dd45028a9714c20fa43ef8e68822b007402882c7022a30444f141158bbe26aa028c7f7003a00cc028811524ce1fdc00e826113d229cc54d8a050bf215bc020834100da029c2ca87df0fb2472c84984cf0a761144288816711ca23b447886d509521e3c27e42ab93a62ea42ef89e484c332a46138dad28c504563fb87d9111a23449908a770bce4caa028c2ed11dd00cea0c801d014e00cc38180512bba04543fd90d4822b30bc18d8a1880a300741304033955e506400e80a700663624588805101ae0fbc9c587fb157a454454f40519086241a019c01d00da241c421863a803b029c30081150642014400e803316222abc615845d1186010439d806d0bf22d7a0f7ca450ff62852019c0a700660c8400e86ef00a2045438d86011856371458f90f91caa216c7208863128220fc41e89cb2742138c156841316f2035c41d946300da31a40f78b07147907bea3187af28c6227480c8fe90aae280200ec3210066029c27a81ef003a0f441c682698556395200ec321022a00cc00e8a331482277c053860100da1f6c3ec8a3d0f0a1b3424985cf0b9619740cc907721f218ac72a401d83de01441908115006609a45078a0113b6029c300801d06ea2dec44885ab211218ac913883720ed00765008a0f0ade276c0538601110e27fc8368891258a0072134c321022a09a44f78c7100da1f6c3c2918e84d3) (ReplayFast.packedGroup 6 0x60401f8a6304b60dd414d8f4314ea21f426b88811a962a9a14dc181007e298c103888115263efc406829b02061c2469881e724fa21bc79e94628537060401f8a631f7e21f410384d7150a22045538d4b14e9096e06b8181007e298c43e820709ae2aac5e38a20840f060401f8a6310fa2aac12d870b1546202c103884301ae0a6c8d58a20840f060401f8a63110221f46458aab04b61c2c503820714e90a6e0c0803f14c6220443e8c8b04b62d0c4148827051a034c56c89eb0e1629d455380d7053628e43698bb9108e01a43af848701fe1b0c8e681e10c56149c83b80930cba44e4200940c85372a8c40583a084b7060401f8a631102096c3008b4284b7060401f8a6310fa22046458a751556353441a8a0706ea0da447e8a39101e2b544218206826f134c0f3969b04b6012c09b8d9882c70254304957d009a063c0c2403f807e2a9c381829b02c6281c55184f52b56305c510836f094d13d6209829b007e2a9c3818c6f07be41641b78b93182e2a141949549152500fe01f84131f1e0602188c80f22ad0a6e14d89eb007e0c445558a21124a2a8c0c0803f0622058c5038413101623f404e80d710862a9434c878d110e1c0c97886bd14ea01042fc86eb16022a4c6e284a981b626e2253c80b082628e482c8c7e86232a8c2098181007e221c38181a702c6281c1a983111472416491f8a930c02058c50381ff10160d4c4c8831d01ae036c42185cf1ac62a92188ca07102e0d8c5f18f2923de175472280db2b210a6e2098181007e221c3818aab014e2a1426b9127170a288406b8aa305360c441b18d551f7e210c4ab8aa48537058c50389eb06a6104c0c0803f110e069c0538a8509ae17bc555912714422a8c14d81c714ea0104375831106c62692188c03f15562e1406b841320b212a214dc70308263bac7cd90592be1058e0b192671441096e0f3870b06f2093c129829b1bd2336c2cb416382c62a1401f91271555058e385841302c60db45bd8a931f7e2e6c85d8843154a255c551416382c63624025803f1556096ca528a2084b727ac51c8b1b11522a4a0b1c03f1556113c4f5825b14420d241888a3905b2242c6f881630ce10c4612d8a21007e2aac93891271509096e22789eb0e1600fc1bc969b2b7a35542ea84d71b4900fe40b807108260c4401f8a07094e096c26cc03f007604d40b544a78076206a188c03b10362a4c40690468303205c0c08a630622203c1f48aa3094e2eac03844a78622060425384cfa47e2a4a253c4a7154e1c0c0c08a6306222aac4178aa307d241b44c680a7170a035c254c5690789129e0c08a63154616041884451901e2eaa223c83f15a90c461888aab00760604531883b28c620fc06b920d1545107e41f8aaa862328e47668a070302298c4248311154e107c2348bb5154623f44058693078a2b5220fca3906222d0a1e2c84315490c46766870323422884381882f0302298c5818731053d0a1e26b885484b75adc53a4207954a2a9ca3186fd2b3506062098207154e34fc1438207154e1c0c418838113d6104c69f8aa31e4a281c40b8a7503023a548368a92840f2a8c7928a07102e1e9412d8a7503023fc44f5820706ea2de47c28a92840f205c79287a504b606047f8820684b72d2c0a542078f4a096c7928817040e2aac1888a39169e11a45a14311902e3c943d28a0713d62a8c3728287168629d40c0906d0f6215bc16ac5f918cd081e41f820715a906065518a751552096c79282d503022ddc5d885a1154e0c4427f8a39078a0e8406b43c595521684553883f1086164455543a187de311a188c375196e2a144f585f31d5e2a4c24f91591b2228e216ac3811faa20c454987031f7e5574553418194ea2aa47928a0713d606045498e951472184c5a7418195523c94053825b03020af604e80d683032aa4792883f1556060487f8469169d060653a8a85140e1bac51c8843154a1e340c042879696432c8178a8513d62a4c7df917084b7202c551420780e22aa441f80d7007620eca318aa52d4a281c3ec87db014e2d2c53a86fd15462d2c53a8ce50d9a2a4c2498b7924e60da432e8f89147102dea318b0680db05ec5a2402d8e32232c103401d805a00740368ac11086296405b8a6d10825a7c55440b7805a00740368ac110822aa44218a590cc202dca2e421ba8f6121c03f4147868239a205bc01d005a01b456088411552198441d8843279a4ee427a80a70fb20d747d990350da601a42438f9d0d8607840498be7064d024e10d888f0e5d01b6049802d003a514400e802d016e29fc049806d028e316456441478126007401687d918b6342a05bc01d005a13d405385ff04b6051c242831121f6045c2d78abb016e4ee403d81e11375051e00e802d028d096e00e802d014e4b3c0a3cabb003a00b49e680b798b6255a049c01d005a029c56282d501260e34016801d014e2b1416a8093157617fc15e8a6d0fb24f34a50883f10fe0f2c87280b714b221ac62d8bdd0a4a0b2c521835d0cf902de3b7885f1fc5024e016801d04b6316c15e8a6d012652841e5883f14b22b1443f80a70fb22aec05b886b16ce034c8828525148502de43f864f17ba217c03f82cb0e3a2e72049c25b107a00b403884f709f2007441f8a59158a0af4536887f05aa253c05387d90ece0c8c55d8a2b0f1a024c595886b18b618ac5ee82670596)) (q (ReplayFast.packedGroup 6 0x8b411886af0062358455140a18fee3a6a043c817005e01c4555803f1542298c0438a21075a210c3538aa4810f2a8c1e28021140e00fc550878d2a46495451c402f807e2a84017884b155500be00f8a85010e21f441d8aa501422ec4300802e81430084503803f1619021e0108a0714c600fc5508e9920f1007e00f80871076205c038803b0042281c01f8aa1154a518c74c89d514c61e8453a40878166007e01f8aa10ffa165455584d7040e021c5498fbf0b2a2aac26b801f147200fc55080a11442361c8b88a6313d655447398f988143021c54985d71f7e1654757801f14722a8c6978c1314ea55ec53140879556007c51c803f15421ff40108a071276021c5318aa30d221b7c46c81fd08de2252043caab0b2a135c01f8aa1010e38c45534087803e2aac010803f154249dc4408a751faa2a8c3db89711086021a00fc59501420384555810f13d600fc55087fd0042281c08d8369029249dc53a8aa308da007c5d68a20829300fc922411b8b2a02840708aab021e27ac2f784d7007e2a843fe8a6307422e1451080d70042281c01f8aa115461b7ca9483c4821f008401f8aa10c120dbc7fe8c17154644dc553870f11020612070c0a1016620fc07092ff0029038641f80d706c6205c03880e114c6055c8b340e193d600848398a06816700fc55087fd00422a8c40584468143205c5498fbf101a028453a80b300e2342c83c40b3807e2a842368f99155502867df8a93007e2a8455180a1155644dc553921117361c3caaa8aa5108642ea050c80d007e2a843fe8021007602843d08446814300ec406883f0d6900be6578a9280432a8c40b802f00e21e1440580210912298a010c02f102e01c40108a85007e2a841bf916710761c54552875714e900be01084d7005d008601089eb16661c445538aa30706134c01f8aa1200a44dc5498c39155500860598aa300420de473b80a080432a8c059802106da47d4050cb79154e133c5494021807e17a45108aa101663bd453a8aa30dba1a442fc8107005e18ac10c893b14720384553856f04d22a4c010851d1bba117417f833705b2028417e81a30d52043a010c1a70ade28e419b86dd0d2217e40838f650e8e1474331868d0562068408d8667004103865518a3910260cdc01f8aa101663bd453a85f9020e00bc01d87111d862aac8368a630c7a18fc54990a3034e1cac1f283e701c2198c010811a816713dc0598a2106f2134c017862b007e2a8455186910dba129c549825b15561fdc0a481b9038e3aec2d84149954602cc51081072b7a012c1bc84d309ee129c549849f102200fc55086dd09f21c44b38807b0402052227cc0b314422d0c253c03f094e2a8227bc0b3144256f4083802f0c5613dc549826984d2473227bc0b3144228e4ade84f58b6a3efc91f897b1685096e40b84cf00e102ce55180b31526096c55384cf807e2a848028a7509a649c41bf923f1471096e0598a93102200fc550888114c62c6c51c8b9b06da0f7c26983270dba127c100c1f50d6502ce017862b187218048e68e55155611740578aa301662a9c4408a631ec2242c51c40b3807e2a843ff8743196500be551802f150a080477a8a7504b6133c531837f16f202cc54944cf805e2a1410095b913d63bd453a946904b700bc54282010e223b0c8fa906d099e28e2100c2011442096c01d888105362aaa12dc02f150a00fc5508aa704b62aac61c887d15263efc5318e2d13d60e0c26990051545096e01f82010bd2096a269c81714ea39147634201805e2a1401f8aa10402129e61c88611556212c5534201840200bc5428379094e1c444408875076a298c7df85d51a4e27aa253ca93154e00bc54295bd1c6a29d2100c02f150a56f453a837916f239dc5498aa3016700fc5509005154d00be01789eb04023b8c53a80b3155600fc55084a70c124e4c26944a7807e2a8401789eb04023b8c53a846d0bd61ff4686420195460804553888114c61c440598aab005e27ac2538a751b0e2884ad596651525129e1008aa7005e27ac1c18d1e840302cc2ca803f2c262a82059c02f13d6205c038844f14ea2a8c01f8aa118f22a4c3048cc31a96124c75e402f805e288427a8aab102e01c41bc803f15422a8c0598a931d6e29d4a969078816702cc2da8fbe81672a8c40b84f5155601c401f8aa1005e2884253837901662a4c75b8a750eae41e2059c6d90d221ff449d858310223a2c67e909f1fa22d2423380af016602e4071830d0402071c67a44f5954600bc51084f514ea2e843028fbf007e2a8489b8aa71d86354453144f5805e2884253803f154224ec27a8aa71d86298c55189710e9e1b74348846f034e202c2368e970a7a166c05c85f10daa0fac5de44f5807e2a8442485952c25134e55389691545129e2ea85f3174229d21d0c0bb007e2a845318349075a1ff42ce87eb296500be05d803f154200bc6a28a74805f1c541d08aab005e0dfc8b3402f94c612ec01f8aa1043224ec01743a19a2a2a4c75b837f053736141d68a6284b700fc55082079b362a9a0c0c3f50f1500fe12d8181007e298c43e820709ae029c4408aa71556210c630425b830200fc531825b05360e8421dc3751e861c2cad3804b087619ca1d0c181007e298c1d08669040e096c1ba829b1e8629d44408aa70ade035c43e80a7155624ec50386fd202622aa1d0c207150a) (q (ReplayFast.packedGroup 6 0x180417f89470e36360217fc4bb157a516c1118ac7005e2ad413486451ab6122a111c02f04462ccc3888947164109fe5d78d78844709fc167884504450b3e01794192265088e111836f1726183c1678d7915ee03dc82582d18aba0cac03ac19b00e90b3e0108abd153e2eec2c582cf21522a02167c70f28f22b1a13fc22306de00bc12180d108723b840df8cad22722a7c1ef92308447284c0178ab5148a2af40ff82231fe222047538ac68447088c017827f020a1c3c9e3427f948a203cae64223948a183caee83b52a820cc41bd8a2d05b2088c5b98a9e84470ed41bd8a45101e00bca0c95dd013a296caa083ab108a2aaa017c22304fe00bc54f932714de20344228b68844700840178a9f0b16088c54085df1c862af213fc02f04462af413f945b21fe3b0c4408a45142620c41c08bb684ff00bc381899c805f09fc509802f0e06088c5408abd0dd60b3c3048c1720520dbc5378a4520864764561884115550b3e017870313ee0b3c4408b4720da28b4548813d09ae238c00f42cf93ee2af4537822f059e210442292d8859f00bc3818223150217e413f8a1305a20b3c6e280db2b250b469db82fe84ff00bc38189311d8627dc537822f06da2dec548813d09ae4edc6a8422f89aa18049a7402f84462a04563802f152204f4168402f958e088c540860104fe353450986fd009a38fc1d0802f07ca27dc16a91cd0c5641dc11793b687cb3f541c0898129c500be4219407005e4c3a1d0cac704462a04300827f1a9a284c37e8b7b06d20dd42418843280d09fe3008ac704462a045378887105e1c2c843827e8447088c30283c50e1235541d0809506c627dc5168c6d15220f9422e843109ae36d21f2cc6d044618141e28709074202545e68d5524ea429409e856509ae4edc34543a1844618141e284d484472a7c40683e5044643fc730422387ca02544fb8a9f179a178c1d0860b027a088a1d0c3e5012a27dc54f870917c628b4827813d15220e8468a43e5953e20341f2844f28e255b4ae643e5948a2a7c4fb80e521aa0f14305805a878b18c46a68976874318ac45884d685ff135c6a88a9085fb184491c4285837e084213fd6b714250166570805884a31da4aac423180d649f40bd830a80df01bc09e8fbe80df34ec118825b00de09fc4408ed11cee16841288c5d263e410c212427f80de34ec12d88490cba3efc9748c8b108a0dd410388351e5259ac99b827f00f616942d38909172e3b3c3149383010612da13fc37528c20c34142827e80df3efc7fa8d3b0462096c17e8ec3263a1cd4422806e85fb35947fa87fb1fb60272158c4e70b65096e12d8fbe816b02d405e895e84b7096c420823084b7106c422825a853b153c397425b81ae0f8ca2742518cca281200ec7db003a1c9a118c665153108be32e8207908a002a100ca6b067e29020eec3732bd5075e2588eb0828303144758140837335b4a504063819e018a0dac0af1bc506863288b6682df1c4c2bc84f280c70df4b3c403f8bc2205c7ae8acd15b6175401f80631eb647fc01a80d10b5e121454a93a3010f011c1bb8ce90e2d018e51b833900c62a548e280718db62a5a031c7f5209e1c343828062807f205c5668f5d15b6175401f80871eb601c40b78705209d05be502930b152901c654d803f140a01c45308355102e2b6c5668f5d010e3b2c7ad40878baa47fc8a18d1b01a245849f38ee10b5e05f40ee848100d501c640b8acd1eba2b6c2ea80711eb63344068816e80e301c454a803f26162812038c8171eba0d9c54d803f140a2b342ea8d1b191e3d6a01fc03f102e2b342ea85af007e2b6c043870d152a1c4c54d8a970dae01c45498817159a3d742ea880301a23d6c0da81a100562a7a0d0c04706d616ac5ee81a1045e249a0d0ca9b034220ec54c877f1af61ea424985651ec506d654d922114c1068654d87331c8d00fe56d80870e262a6c3868a95007e205c7ae804706d62b342ea848108ee01ac0d080d1018a3d6c10581d71d4229820d0c36b028245fc11794fa810f00fc40b8acd1eba2b6c2ea8087029100fe40b8f5d15b62b342ea80cf2ba600fa0a4c04706d60384008820d023601ac24084f30a5a16aa043c8171eba2b6c023836b159a1754079814302822a5c82781af01a22a545308c331eb501c640b8f5d15b6011c1b58acd0baa0b4c08b808701c201c4008811381e62092070c04706d60384035809708ee046c10594fb0225046e127827b04a10386240857309e5021e1068251053a0c9a038c81715b6045c2ea8acd1eba0b4c023836b00e2004462281b480e3175456d88171eba0dac0238acd05a6211407981af0282298438b883d015e3d6c7f68a9f069637ba01fc36b1e4d00c61f78e68805f07d46a740218042281c01f8aa1010e035c0178a21006216e2017c02f154e007c542802100e227ac307837b141901c601f8aa1102e00bc0388aab0fee2a8c405808701ae0084503893b01c2298c60188d903fa043e5c286690cd618f431f895a81c300fc550802f154e2a8c4058021140e1b7c00f8a8512763b444408571176229d45498fbf0baa010424f80b397ae029665e80a4810f00bc553801f150a00840438ed1006228842b883b9152613d451c83fb1df100c600f8a85005e2a9c7688a750042281c4408ff113d6010401f8aa10dee205c0388aab0fee24ec0e9834d0d2a) (ReplayFast.packedGroup 6 0x215413886610b0a24ac05280dd22de0ad4786836f1a3e29742f586410d1205fc13540a5814a01bc09b8fdb1abe21bc87090c31b5904de052806f1092165431c813d004204dc204814d14fa18dc55c414d9fb621bc3c29570826f03741b18b29014a212459180dd28460f7cab540a581ba21242ca8639014a0bb41b1813d004219840848e911d6e035c09b958129ea17ac61d890107e20fcc6a58689125a1b544a58c711562068c2f8874f12e104de766843b026d042609e836310921024234804d17c62ed438d8887130232dc26081e90d6e1ae42ec8363167e20b442181d7114219fc89c85cb039e024a052c10901ba212431c87f910aa029486488871292035c8d895e2824b064c06b40a59092165409e8021014a052c708916f25dd02962ca813d004202940928a7c821303742ca836d1d6e042409e8021024a139450d41258b2a04f401086610c72352c2514109909218e43fc80e90c12256434b820f14ee4a546a540dd8b2a037400fc13d003d037633085850c36042406e85950c721fe49aa886f0446166422e82e521ea367c2d0812b070204944ab814c85cb4d54a5388430311088e2ca85eb1bbe56d46508a791faa1e144408a7c8213037431c8223021200849aa82e50cc221bc31c87f905fa1984a7a878516c10bf631c866110de0bf43908f0519f216143fc87a511020e9c53b8aad0bd6190461d8739116e3b5c3a8827110a90e9e782866119f216142ca8e6f125e29e43488c3b0e32222c6ef8fd52b690bf69a58e6f201d0b965198e6f1475088e06e82230212007a111c6390cc254047378ca08213165409e40dd8b2a04f49aa80210cc2037474f80d7044618e43fc824c81bb088c06e81090e1e4d5431c87f9168e0b3e04e80d7049b210c712422381ba04243878595027a0084424935504460f1444086610ff221bc3be819717f61f32117c13f1f1908b650a8d871461088e2ca813d03e3008433093551f1a198409fc8431b3d04262ca813d004219849aa884902961024708810901d22f4c3fc8962821321242c2863912aa4bba06ec13f0446042411181f101ba08b442186390b2a2124460422d84463a740f888450042198438a8639001a0b3444085d5186238ba084c44f0211088e9aa81f1108a0084330813f0e2a088ca13837f1aa9088e302800d1262161431c91272c8507c606b90c3027f165409e813e83d729046cd8a3a827f037438a80210cc204fc761837f1aaa3a7443794631086198406b8f89148200ac51d413f8042113c31c813f0cc227746a88a18827f008422780dd0e2a2d6c9aa85d50c0a04fc4f18a3112fe298209fd3550b2a207c8ec87f9124628ec09f8a3681bb165431c941b01ba3b0c0f581f1027a008433091d91aa2277a0f8cec30b2a278c5188a190bde04f41e68eaf00de2c5c53041eb8b2a18e421880210b0a449c15a41098c7201bc08440dda836212431c80dd110e40bc772806f049a04266c38f5e81bb506c38a884908260f142ea860500de03740848ead031103762ca813d1d3a0374310410993ba287c8b88a1481bb18e43fc80dd13be042451b40dd8c72037405d80bd13d232a47828cf90f1206d628c868881bb18e43fc80dd19fa27a206ec63901b905965c28dac82572204850411b874e1e7a052c6330cc23ef4ab8405b93be28cc8e78a3c805f5acc1944025804a029408d870f005e2a7c0958a2d168e016c5cd80db07be2e1caa0412b804a2a440178a9f027a4edc26b80210b0a029408d81eb2aa229bc6098a4500b62e6c1b791e0823b0f7c1b68328805f009409e8a91004216140178ab5157a1a44a0080a70fda04ac012813d09ae2a440108585023904ae052860502361c3c5168be31b2e08ba08ec0a502361c3c01281eb05b20bf4522411b804a04f459040e385ca33e439c40a5804a2a4454085eb004a2a4409e80210b0a00bc55a8a8109ae3722012c0a5004a04ac3058ed109a902960178a81014a088c3008025025609a426a80df8c02220401e8b15105d02960128a45005e2ad455e8691153e4554012967d025500960958abd044627dc01780250baa17e42f194131ec22a0454f870f01be2f8ca0c853f226500960128a9f014a2af40178ab50c0204aca098f6114261b7c1118049179a50043878be3059e037c42184a51dba1a3206fc6010256504c7b0870f17c60b3c42293b6814b009454f86010256504c7b08a1314de088c4fb8a810082029432e84a9165d02960128a9f157a50044ab8873158604ac300941310865202012c02f156a2af4a00812b044627dc4a985b50cca06d43058a8127d21b745eb802514de3b0c50980410149009655e802f156a06d43058a810dba19945eb85b527d2088c0259401025627dc4a9802514261c4406f81f52bfd037e1b685b50252046c12781f1260a2cf2012c1a70dba19941a980410832564c08e8cbd01be038c0b285c9004a08b20dac22313ee04aca098a6f1ec2284c1a98abd005e2ad436f8bcd0cca16d4344868d0c5615941d58a8127d2010408e81b51cc90eae111804914262af4095802f156a1c3c8ad8be308ba5064a378f2a8743150436a88f685ff309c06b412b964200bc17f95810c1604ac77a871510f504ae017812b28322114899412b908200bc17f9581156a2b1c55e86d9280e1dd43058be30256211446485aa85ff12ec55e802f28b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c1218ad9147228ec0e581050e1e12e4520802b1489072e20b8ad91476034421882d30dae183c3888a41147a1a448ff85af10d211740e58a4487ef10c41698829082e0fdc3858711191228ec5208a33147a0f9452284199872401451b43f7882610c41698829082e0fdc4cc8703148228f43c288ce87ef0bb41fb8a451606106489542d3882e183c16988348863105c3078ff1181220bc5188a15086228cc38790cb148228ec5828a45107e105c30784311466432c60495b91fe22cdc5174431882e3fc4adc8431148a00ec52084bb1076518c4674431882e183c6048a152b7227ec7f88a31105e28f4218870314821a4c51f8fc91b5910c620b860f105e3024adc84bb0e3603544248419a6aa50a46d64417946a007c522803b148204f4204d49b14710fb641e8a44870728d400f8a450076290409e87790b3d0b4e1bd8383148a07bc1f682d30c560e04518837b190e28521f6c37b142a0e045188383148a28e41d681ef16ad0e0e1f6837b142a0e0c1fbc9fb007628ec41d883887db183c417885b1cbe16b2169c60f105e0e0416985ad0b5620f444383ed21ee1ddc2438e4a87db28ec01d8a45003e28d43079029076a0dec1f68a390c5e08b21f6c03b148a007c51a86a3108206b21f3c71116650f9635188490f4a18921dfca3d1612268c2648a408757121c5b243a7a93a592218cc41315b20c6409e8a891546007c3308abd107e300c52943199fb6058c9aa4311867e0fa43428c1285fb17ec8ef85f713de39fc53c42f98baa2e2a172c2d9225d01ce03988d6859f38ac2d940e181c253f400842b586fa3cca08bc2b510be518c01d901510fe1df408b82cf23ed045ea31803b202a0ad4172877d10be045c9eb82f905fa3e1c3fa8003107e431217ec3730462334428d42f9a8c600ec80a82b50efa217c43f864f0a5a029c78f87cd0bda406a172c85f28c600ec80a877d07962cac1df8f870a5a43149ef82cd01950ad6172878d05690b96a3191bb0076405443f82e529de0be4595806b10d61d9c807930b222e289217cd4630076405443f876d10d60f2c1df8f8701964312172d4630076405443f877d05c90ad6a31803b202a21fc3be82b529de0b96166837d247a2cac3b68ef7059f0224383934b1afe403a15ad463007640549eb887f04320ad43b6886b07960efc7c390c50fea000a15ad1bb10fe2cac035886b0ece403c9859117144d09be22087c30889045e43f81172c22192a0b4c87310de104c6d78d870c5e0b3a0afcd87040904fe4248205003e3d841378169027e01bc6488268827f4d540af813f01ad09be09e910e82d3212438a882f110e3d849aa820502d201bc0af80d718da210c47081ac82d3212438a882f110e3d84102826f10864b3c0b4422383ca440a102c01f1092297c5338223023a0ad453082e5040a113c13788d305f1081600f8a5f023a088c38782b514c2299c17292cf14ca28c44ff86df04090be6176801f14be1c3c17292cf10921f541c2826f10861fec71242e5803e297c40588490c161fec1768f61013a035c42188d30ff631b471242d58c7a1cfc42842b5803e297c424811d0faa299c405860b0cca057c15a836f13c6178c18980d70cca299c4058bd719f221cc1fc884515d63a5a15ac01f14be04743058a67101619940af80d7108656ca0afc8490ff60bb41c5809d1ec23e3208eca67003e297c3fd82ed14ba057c2ea860100de2984030849f056a035c04e85c11f2621cc06d811c856b0ad4167c84500410ad600f8a5f02be18045308a5d2a22299a117ccf907f1057e0af87fb14ce202c00180d7045e00844218a672d4e29a2117c15f0ff6299c40580031ac908163fd8a671016000c06b88432b0d057e52e8223003e297c53388490e222ccc7b089e31462057c315826900de239c530415f845e00844248f61003e297c51882d914ba088c3888b3313c617e4533880b05da12d449587fb056a01bc5308f8d1db2210c8b6820514d20fdc42a801302bd0ad6422826e845f21247b08a6710161984117427194ba5444530422394d6212400f8a5f14ce1fec405849d110e322c52e856f241e1b8c530906d0e16000c4ff80d70446210c427422396f2180480082d505f108861f68568841f0fa4188409b81360c620e7c01911d5068e5198a79287229ea0a6c02b155904de0158ab8812b025452e40dd93d2025453940a58c721fe4712401f8c720374052801f101604dc0a692d114cd053600f880b0b2a0374052813d1546198431c813714ce3f6c0a681630345053600f880b0b2a0374052813d1546198431c813714ce3f6c1b187e3155a053460b81a39aa227ba0a6c70f1cda29e209bc80b0fc6504caaa90ff0baa1c3c5568dc914f1007e05280dd0c721fe400f90ff1d860b3c2ca80a501ba007c09e80210cc2504c2ea8ec311020da431c8689033a1fcc09b828517ce44e209bc59501ba04f4010845919b5007e06e88490b2a007c09b8021029a0d8c0d185d50bd617bc7b08bd113ca06146ef41a38cc218e44398689082e08820c9c86f10863e1a071cbd701c5053631c801f026e0084330887307be361c06e8639026e00843308d51062627747ab904b0652552450f41378c721fe44228d12803f165400f858501ba212431c87f910aa0e5c09b8a1906c60c2c057859d0baa17ac5e88a5c826f18e43fc88510b2a) (ReplayFast.packedGroup 6 0x845548d69058d11b60108aa915460bec3708aa687ef28e41fb846d154e0bee0108aa915461b6c37482fb154111b651c8cad08d3105c4f543f7995a27ac3d283f7082f008455485fb05562fe44118f0915561fc41ac8a21082e39ea22cc35d064d113e2ba8a06888f03840108aa91c3a25842ea85f70dae1b6c53a904f154110c601f8cd284eb008413a8aa88833469c24381e30d85105e55081e7140d032677480c884471c34111440987ca2aaa1c4c0c500f60e221ffc0e100422aa41fec7ef070a3d1a13ac27515550fde553802115521b8455143ed87fa0ffa1f2c02115521fbc0708f46870b008455486e915450e0e166837108850c163a685fc85f7132450342ab80422aa413ac0e11c39062e421827482cb0d7445084410a12062c9ae411397062132070c0e100422aa40898a0706b20d541a18a3902ca2a8437a82c7140e00845548aa10dea298c4f587ef01a210e4a0a81bf195a00fc5fc416580422aa40898a0706b227ac07083310fde05941cb82fb05562a1217dc7ef22e5059607080211552044c503834314720d54531835913d60cc43f78849045a0c2c18480f9015e07845428d091ba9044e01080e115521fbc0898a8502ca2a8417d8a39067e0d141828a6313d629d40f38021155217b472d8db10dae3aa455342fb81c2059455081131092135c0f394cd072e008455487ef10a905960108aa902ca0bea182c02115520cfc1a28a6301e227aa17dc0211552044c163ce051509044e01080e11552044c53a82fb14720d144f5891b058d0bee0898a7500422aa43f782fb1b622a9a17dc0e100422aa40898a750d760b1e6bf8aa0822703840108aa9022227ac2fd834514720e445508aa30db6008499a8aa8822303c4043c60d010e4892070c021155228841a5834f06720d4450389eb058e28e453181110c1a018c08980e1154e05243868aa3226e2a820a4c60d00c6044c0a440e18c1a1c4c0704113835e044a088caa300422aa40888a7485a717dc61f42c780422aa41a889eb067228e41a78a070696298c54282c700422aa43f785ed1c0a1b5c5518b090dce2a9c69c8a74858f2a8c7578a93150a008455487ef1092135c1698aa50d320b1a169c02115522a4c2ed87ef1f32334c5fc8b0908ba2a8436b8495154d0b1e40187ed05e21342155c0211552346c2ea860d17f21bfc53a4295807e3872130c3770e1a58ba116c021155217b42fd81ef950a33444f541eb80422aa42fb8a7500422aa401f85fb1cfe27aa0ead5331509072e1c580211552293c1cc834b0fea2fcc7a395330baa17dc5428a7505b6008455487f505f602bc1c781ad9542059636d8aa282ab29d401a89ea821f00fc5f940c98b5616b424080c900d5037e34886b3052a00b202dc05b148a00ec520840900b60fb2059c0df04d1016e0aa8417147a212459a81ad14761fdc9aa805b13f6248c0598a331da228c446c81fd1b5a043c60140b382aa105c51e8849166a06b451d87f726aa016c4fd81cb13be248c25d80b3146e09a406f862b02ca28c2059c5f900821b7c24f86650165055620b8a3d00b627ec0e589df18da28cc37581d5146e127c2f381eb142a483c9de8e6508ba43d40aa41eb8396016c20b8c6d1466277c0ea8a370bce28f424f89fb0dd601040f58a410e062d1c3678a3116fe069c3448be11cca18ac87841eb83aa0b1c51b41d5a6aa28f40f7870314821e140f588431c1e105c0f58af103de08b43818a41039631b4134862b1466277c1ba808d244e07520f5c1ef0e0607ac522841718da4bea116c1eb03de1c0c20b805b18da27ec51e8a330dd6120c42187cb147d07be20b81cb00b607ac63682690c561804519935513be20bc5bd822d03de0e1404e888101ae290442281d4845b105c0e58c6d045a371406d8b7b06620dd40e5805b082e31b4415422d96f6180461585af060a1b020f5c4170396016c02481eb03f700ec48a41eb839628cc01d8a41082e28f40fd826903d507ee01d8a41082e072c4ef862b0c8e07560ea907680b728f402d8ec303f629040f5d20f146d016e1c181cb03d6016cade860b142a08b409f8a44845b098451b405b8396277c0f58a370bc61b3c51881a71466016c01d8beb1481016e0f58a3700b629143178021173621147c841eb80b618ac1c181cb18720b4c134405b83d608b402d82ab148a0e0c1e6886114760f9452042d38706180452281cb2b7a04fc50a42ab8396277c20c81eb83d60e0c0e5837f03f6322436782ab146d07ae1c181cb13be07ac1bf8ec31912290451981fb0d9e41da0fdc37f070618041698b7a83d7016c522838303f601bc3ee822d079a21840f5422d80b608b452241fb9462016c52283830396277c0fd85f9146656f4ad741fb83960fdc4ef405b870630e402d883d03f5016e1c18c390d9e10c41c18c39146e072c1bf8c8900b510c60e589df070630e420cca370bc61b3c1fbcd2714610e0e51a813d1472007c1c18a45007628f441f8f44870728d400f8a4506fe459c38a8a330e2229043858a3b147a10641c142d38e221c2c1bf8b630c49072e20b860f08620b4c41481cb142a0fdc5188b631102111c3858624888f105c0e58a1507ee28c421882d31052183c5b18a4526aa46ac06b884308620b4c4148417039628541fb8a311102183c5b18625133228cc5208a450dae316451f41cb85a6)) (q (ReplayFast.packedGroup 6 0x76c315870301d2115c16c87fb075e214207dc07702be1452054c0ab108a008441f802500ee4d5463680a90c02210c7b58dc5163e04046c4963b019e01342d68177139605141c08919072a070407d87310d7e1c0c42780e881f701dc9aa884308ae2c0c10240ab815218044218077015652c407d838f0b5e16b40b680650c9205f44e5808504be0e541ef840f032241b42178b7a832301dc9aa88430e0651920b6c0ab29622114300883f29c902ae3008b2f0b9e157463684b2815318040b680a901560e3c246416d82da21140c88017032a2cba188c2c705f301dc02d880f10861082163c84500410aae421802500de529a150c0391dad0936422802100ee476402d42118c5a297a0e5c5350a65070e29a85270e5d062e300967e80ef211403b4051940a0144539407780ee20fc01241699572518c7518ab681ab072c0124077851203541b483fb24922f040c5816902562664421807703860934108860101fe30ac243924d072a005c0b6c16d02e23952126c949042301bc6af407781aa0da41448169133204ac5e080db2492210c150957303ea062c1fd8849049a0844042808100ee183c4a494fb096e11fc87b845b0a4e3db203bc02100ee18044e58c2a80ef036c03b8e6b1fde0e5417994b107760be2150c999109200846c48eef0baa180496382f300de2a6c97e907714e50936150839304be084403294671b1246520b4c0d5031648cc010862f0499035614481691092035442c88871ffe210c15540d582d2008414483131086035433082ab858e202c55682ab156d0b1e01088490c5e21bc0af900f1f0e0aac1b1935113e21f5434485f926950aae232802085371b7c3e541699086212414481691916221c766957303262ae455b8c5914f1064e01086612b3905a614481690e065a2a0b4c0210cc218bc381828902d21aec1b68b7b1fb6064c6c3811c82d30084330862f05121c0c5c987a50d4605a4300829b101634cc4f78d6f14f10a6e3818be300421984317815f032505a61448703172605a41b18f2923de2c9c18583c31b1d05a67ed80210cc2064c0b4811c8513210c41f8845004a007c143ca8b00425a9c54441eb8b0a19846a596731435038e41f80e283ab18b46a582f314e5038e012801f046e211426b81d5150e24cc52f8021014e2a24b5a80a110aa215c1d885fd1016038a0eac025003e08dc52f8845014e0a1c00f8397075a4c4450e41cb9fb600eca5341ad81ae29620aac61d13fd03265ee80c881c30cac69591ee80a717f490c4021804203845524021839628840d68aab00a6055453183ad00422aa439094c103aa18ac18882c714722a8487481eb2292281a0eac1cb144206b45558155053503860708843149d06b60e58a2100422aa40aa8a6306961fd4a998c4b17e63d1c5428a930bee0e1453a8a07130606b20e5c0211552055453181cb13d617ec1ab82ab17e6208c1448aaa83970384527883f0395026e04f809a83970084554815514c6072c51c81d52c562a120eac155039641645558c6f01c2293c97192d70a62469c11383ff140d072e0108aa902aa298c0e58a0706aa07541fe8aaa83ab0d840708a4f081247a40aa8a6300422aa40e58a0706aa0eac0ea44098396281c0aa8a630042107c55441cb889e079c20440e180422aa40aa8a6303962884070833f06aa0d5c51c8a0713d6111c227cda9014e05540f5802115522fe436b95e7081305540f5802108122aa2223c15514c6008455481cb144207ac0f384099542334c55140e181c22aac0aa8a6300422aa40e58a21081217b42fb85fb150a29d44f58111244a281c1e8841fa4b22a8220bc361210a3314b4c440980422aa45f980e11556055453180211552072c51088230513008455487f115420a2436b83852296281a1fbc3e310061a1460140e182aa298c1f180211552200c070839d230221ca1c7c5ff071d0bee306838e845b12bc0084009839a0022029c84902aa014c5314155954608b4555883f05f62a840aa80211afe2aa20aac155154a08b441d8aaa87cb00fc584415594ea008455482fb15421b6c1f280211552055451087f507ee3c247a389eb06720d3c2278a3887ef484454943e585f62a840108aa90db6055451087f51f822a1217dc2fb150a08b455581551442293c0108aa90fea200c04e83e514ea1c3441d8e050dc22a9c43f8767059a146c044896511f60aa4595806b0b8a21aa1f2c02115520bec54286e71c090bee0aa82fb14ea00845548a2106471fd416942fb949e08b455580211552055451087f510060bec1638b0912062a9a17dc15d01390b1e0108aa90bee00fc22f8a7484eb58c4475422d845a111c542422d8042038415d8aa883db0ee4187830b06e207b20aac3f702aa41e20f7c0a717f1055623680211552055401f827502aa08b451c8a93079600845548e39082e07ba116c155152608b46138a4e845b0f9420f415585f61024163822d10fe0c8c17d831302aa00845fc8aa885f70bec116415580422aa42fb85fb02a908b62368aa7058e10241e5822d08ed0fde1fb8aaa8647008455487f106462a8223bc0211552396c41191dd150a0d1455083d125c627aa1fbc46d07c90b1e0108aa910060fdc0fa82c7092611dc55182fb276111de163849300422aa44018aa725da2a8a234c35d20d62dc422080ff0a110b1e51c846d08d2) (ReplayFast.packedGroup 6 0x7c40f9860b17c61c3c03b8f4483e704645458a5f150e280c0aa803b28c63a8c54641f183920d8c30d81192b7a3adc5458fcf12ad072630d81f0838b00940fb801f2b2d070609e8021038a1984ada862d0422279c54681a70381071609e80210cc201dc06b81c51e7653d20e2ca8903e6297a08cc119027a20ec0aac0a700ee071406b4119849a07240aa95bd01f6072430595bd02aa01dc06b824d00b62dfc08c424d83920d8c41d87d4839320ec138824d00ee05543008b79176a0de40718f9103920b5a126c155110e0934138817d01c509c6012806f1fb601dc06b832110820084677827081f701dc7c88b7f01f5093603b833106f20d8c0718f9101f50906068860f06f60ed4568807709ce458418691690b65077e33086b482ab01dc0aa8f55004219840ef8f92846b56e44348b0a82db05b401041df9eaa008403b80d7002a08d4053816d007607120b6cfdb0cc201dc120415582da210441d807701ae00940aa84d7032b007c0ef416d832a01dc0b6802500de3e4a0b6c07702d9065603b837b1aba00540ca888702db05b409e968d004108ce6e68020842b01dc06b821f1df5081641e80208393009402d807701ae0e7466f89db0392313a0fbc025003e01dc06b94ad16d5077e053953c838b009426b801f2a79070634686890c5a37420ccc06f046600920cac03b01c618145e841919dc22c9c8f7417d9872180476d417787c6508a0b6c7a315b212e20aacb930c1e01dc56880d10872013447f91690561048e0718331092e058c0c2871b0769039e52f813d01ce0082082c0e3009a2ae40828155024628920aaca0b14ce01dc06b8399068e408c6fe852f13dd048e0828a791416299c071804d2afe0d8c4f78bbf06a6069c2fc8041196104165058a6700ee035c81c80e315720adc7e48f51144a27bc18c871b2b55038e026807701ae00ec012801f020a1c0c0718a6715122dec9af812300b602643158d8719be28949f989ee8247007c544860100ee058c5f192c081c7038c082803b004a048c3818b7b040a05b450c40e3820a00ec01281230e0605545c980e282ab01dc06b810500760094091870316f60cc40aa911d13b5055601d802502460414381807701ae202c5bd815502be05b61b180e381c6016a0afcb110139048e00f80770246035a082c03b004a007c03b80d7020a048e0538a5f027a0f4a082c03b004a013408293f30246299c50589ef02ab01dc48f80d6824700ec026810527e6317403b80d7004a202c3e5948310820084091866f101601dc06b8cef0cc205544958a5d13c621cc2fc90570a4623643cf412394ca4a54601411985c235ca082c03b00ee506408293531449041601d8025009a01dc06b811d28520f8c4059355031e4b0207dc07701ae016c170910920164274a5f40e593421ceca6d40e38076204c189807701ae038c1988b7f16f60414381942881c7180403b80d707de1952058c60116f241b48c6837901321c2c58a8c2a813318042d691cd024609a203bc07700b6210c04c815f01c620fc012801f062202c45418a97140a3b440ff885d1cd502c607183111102026441f802500de007c0af807700b602c45058a031da23fc450088e713b502c607183111102026441f802500de007c07d80771d3a016c19a816d12862a247688ff114f227bc2ef804101ca046446f850f0162126c19a82d919d6472c17281f712e505b607d807700b60cd4188883f004a007c07182d901323a7442181ff02da2a2c6eb8a712aa231ea0b6c0e3062222044218ed11fe205b44f889e50d321bac49e416d80ee016c0ff8ed901f5057e07d824d00ee026474e883f004a081476182aa82670dfc5b141018dae410c4fc40fb862200ec012801f00ee026442180e31d8603ec5138a25143a1a6476881c481f700ec012809910863d042d08b47038e393c01c86d70e1e33ec9a440e381320c4401d802500de093442180772b66299a059c1330a1102664218077013202cc9d380b300ee016c0718a6723b20b1a071c0e310860404a7780b301f601dc9aa805b0f1a07fc53494eb06760c7480894f6820302cc07d884301c604040af8a69053627fa0afc07726aa307c02d4101816601dc9aa94b910e102ce07d8311110202ca07dc84301320c4401d8025003e01dc0718e4f00b63c7c5448a032aee2a1a059c3111cba026403b8fd50165038e04c80e310861f8417c802081c703ec07188430c0201dc02d8ec310ea3e1c9aa87b910e103ee0718c39004a180407d8ec307ce04fa07dc09910861f8401080e3187200943fd82a081571bac664409981320a22054ca8926ea521204cc6010152006c23f90f71ed6026456c8d8920aa1c0c07d883f015503ee03481cb113102ae56c862b1086009432c81a9070203ea04cc601015211fc2d78077108a02648948f9f0cfd0266054847f0c023dac2d78de5108a20fc87b801b108602042058099165e06540554099810221147b5883f0b5e210c03b8099015719644db81cb04be1b0c1838394815301dc0558c6d01520f34082815f0202020c0cc84b324e5057e3008c0a815302ac636860100ee02a46158dc5163e0402054c0ab0152077ca73884518da180403b8d89042a021404084b30cfe172a054c0a901562114010883f004a01dc9aa8c6d0c02210c02d806b090e062c0e586c30b5630ac05786bd038e))) (q (q (ReplayFast.packedGroup 6 0x2ab2073c0150c1601dc06b883b187204d45a8831b0425037630580151da2037400a83c51645037600a883b16a204cc3b940a9805e29cc00a80a90ae20dd453e8b7b01ba29e43c280e3816221ba05fc601002a0dd478d40b18cba19841038020815300bc5398015143602a443e888101622dec05f80dd901629e205fc02500ee035c4b391aa816301dc06b8015005e29cc20983310d36401a054c07701ae286c0178a730c0200545a7906d16f2016c1bf880f140246ac012803b204e29f42ab8003205626ca017c5b5002a02a41b480b11da2182c4ca8b5101ba008401780bf01d100be2da80dd004200543058b5106d2265403b80d719123f6c5a79429004a3b4456781910bc604a40df8cdb085200ba06ec0150c162d441b4899500ee035c6448fdb169e50a441a8243001606446358d67025206fc2148cda817f00946548785029902c62da80b1007620eca2440b1804a16d400a807701ae2c6405880bf1fe222048d5958115b2286a05fc0b10b6a2c64012801501520da4189807701ae02fc4199581084a50a40c88841025206fc01080d5a54a336a05fc015015243fc53e920f14f102c653c80151d86483c53e402b80560082054c05b00ee0bfa030c05b00ee0bd200ac06100b601dc06b8f89002a096a04ac15d21f5005603b8015027a0084030968c80a318b433094f4802b0054533801500a229ac030805b00ee423c06b4015812a018402880151872221c058401580ee035c030805b07c2180400a8d2d2b162dca04ac06100b6014400a807701ae203c054809d012a1c244a2409580ee035c00a806100b6203c054809d012a0144836888709b22512054c09500a21c54449409580c2005403b80d700b6203c053809d2b5212d47c886051a5a2dca030c051002a01dc06b8061012a165405380a90c0a566404e856d101628945338a0b26be3e8a054c0950b2a04f4010862d00c2005405f818503d602542ca8061017e005409180a700a201dc05480d6817f018404a8595027a00843168051017e18240748d790cba53d4405878504fd02fe030836d00a205aa054cc711452500c05d8dc6812b0254544809500c2014403b935f01522e4c0b1836f01aa05f438d40a9802a01dc9604095812a0db4030807701ae05f44058a5f027a33bc010409580c2005404a84bb00a201dc06b9573009a202c21a8601031e30ac22e80a90f0a15bc6e589e329be27fa054c051002a01dc06b8a6b18e2436451440959016014400a80950152009405f80dd24e2286c52e8a7d160a29da06ec015015202fc03b802500a24e6206ac0611726063c26f8d68817f01440308601002a01dc06b957d02c6012448a8aaf013902a60308051002a01dc06b8c39015204d450d8a5d14fa3f2450040a980c230e44248051002a01dc06b809d0e4a275c5d5409580c2005403b8a710c0a56642ee406180c201dc06b813d00a23f6c7df862280c3018406a820500ee3f6c02881de80c302a4030805100ee05dc06b4061802a01dc06b8a6714c2018420d809d138e02544d840a981521994028807701ae3f6c31140a980a2005403b8a1f0a262982028c0770076009400a805101520f9c05f80d501ba180409f8ce081bb01dc06b806f1d3d035605f801500ee00947b092710c0201bc6ab807701ae300c08e40bfa6aa3f6c1b6817c8153014400a8077015202fc405935526be2e4c96040bf8152014401d8025002a01dc06b809d28521fec05f806f259e038a05fc01500ee355a054c03b002a01dc06b87030e1e50a40718fda80a300ec012801f00ee014406b401580ee035c07d837b002a00ec68f8025020a007c028c0a7027a135ca9e401581f60dec02880bf002a12e4120401581f6046403b80d7027a0084054801f0cc23e2402d801501a902a609e80210232518c03b80d7043e297a028c119020a04f401080510c5a5aa45444051820a04f407d80512b5605b2028c1550e361b5c082813d0042029c08c80fb01d2041c03b80d700a229e45388a7b102a068c0c280dd1bbe199498a80db03a901460aa871b0dae041409e80210232518c07d80e901ce05a4028818500b658e40544169863203ea028c105027a03ec07493fb01ce0554010811928c63aac02841558e160464082813d0042518c10a410581f62b44307804d046a37aa07dc15501f60de4082816902d705f40e04169820a03ec03b80d7007621d44308025131a0652082c11900ee3f6c12d92ca81f705a4012815501f6038c037811900ee3f6c96540fb82d2009400f8155023201dca31957326fe221c07d8601176a382402d40fb820a05a44438077023203ec1b18193234233fc005410582aa0464082931a82d3046401d9463107a0554119880b020a3f6a0aac169038a05ac1b18999027a055401d814a838b05a438483792b7a3b945ac81e7027a219c0aa416b82d205ac01d8c6d038905ae0248169039207ec0b541c9991605aa0b4c11900ee035c0e48a67155a27bc0f8805b20720cf40f98a0b02d200ec66a802483e701dc06b82e106f23adc8b68a9683e307244f78a6706c607c4ade8eb7027a2a2498f80210c5a35420f8caad14ce046403b80d703e2009457e8039245d07c608c8ab714ce00eca31958e839301dc0f880210392007c7b4802483e301dc06b813d107a56f430587d506620d8c02d8f910caa03ea0e4c61b0392) (ReplayFast.packedGroup 6 0x18600a800d06ea007c01d8107015203945bd86d716f200bc012808b101600ac03b80d7087617e40308313128e0084317907712962ac45c4869117ae1fb417382e91d2e33e445380de81cb00bc00f800d002a281459180d58e1615fa054c02f002a003400f837500ee035c41d887d00a22de402d83ef2abd022e00a800d003e0dd4045883d10fa2de47df408b8cba00bc00a800d003e0dd403b802500de18045bd800b10b25a6c41b4051802a00340ab807c807700ac33290a8805f0054006801f00ee035c44085711cee00bc1f7803b00a242b201dc01f005612ec03b80d7005e0fbc00a800d0d3e15c401d4051805e01440ff800d002a007c03b857101ae0fbc7ed891080a300bc00f802b09760054006869f110239dc2b8807701ae27bc5058559152d00ee5cd89e8805f00bc01d8025002a00342d0801f10821092017c015001a2d1c36b801f007600942b8806f0b4200ac0108fdb005e1f9c2c58937152e03ec54a402f802a007c006857106ea00846cb85d500760094037802b09761a7c4408e770b4200bc4f78a9715fa2c5c02d8191025206fc06a402f802a007c006857106ea3f6c0108d970baa2d1c36b803b004a01bc01584bb0d3e220473b85a100ee035c0178937152a4434502896b11a23e24291805b0fda064446c8cbf05ce0ba409485f103ea1dac24c86b2805f008400a800d1b2e175479a802a803f0054006802b09760144017803b110200946ae813d003e01bc75794ba805f014400a800d06ea00ac25d802f107a01f449083cb25fe008475786d70baa03947df808b087e1a44081408b802a00bc41e805125fe3efc072808b09b602a2072c051002a00bc97f80e9150620ec789402f805e022e028800d002a01dc0728025003e041408c843b027a0424045411980a203a40728025003e00ac25d96171bbe2a0c70a802110823c4a082c025003e0144006802b1aba5a8454140e5802a00341ba813880a30054006837501ca007c012803b10fa320c02896a502a50146072801f004a20f402884db252a02a2028c00d002a039400f802500fa20f40108585005612ec36b83cb007656d41ba843f0d220142081c62d29e903960158015001a24cc072803b0b422d1c012896f150e1b5c09e8a892d6a202c07dcbd701cf32fc03b80d7051e21ca072c00d002a01dc0728025107a01f40ab808a81cb00ac25d95b52d39037633e886a813318bc010403d90823854010400d802a01dc06b800d107a04f401280dd11023b0c7f8803d1fb60264381882f0baa46ac0b3809c8133005400680dd1d8620f401e8fdb00ee0f6201ec13d002a22047f8802b0976180401e8b7920da504ca1f8b1501310376006884101ca357c006813d005612ec00a860101ba24a40d4943f070230aa06ec00d002a20f409e807701b903960068015107a009409e80770cba01bc00580dd96f6224c1b48482801b039c00a85d5001a353407d400d81ca00542ea802b097656d41c08b6301ba2a24053807701ae49ec405800d0139039e06e80e5020603740728a1d004a039c544410390760a1a07dc0dd01ca01dc21a40e780ee035c01584bb002a48d44058ec323550396072802100ee035c073805b07de03ec01284cb1f8d039e07380fb8076039441d868281cf00541b480e51fb601dc06b802501ce22048fa812b2851039e010862f00ee035c07380fb241e2f1c50f40fb8c6e00aa073c0210c5e00ac54b8d4915710396010802b09760054300866101ce0da45a8941316f6009431780e5157215bc83b868b13de067407b8d6920b6050c2ae804d0476228495e867e81cb008400a860101ce2d44012862f28261984015807701ae202c07d81031a9a057c83b80e482070084012862f00ee049207dc80b002a1804a098021208a03a2073c07700b6008433082f481bb0084316802b0cc2352c00f80250076128a054c01f0056352c4ae402b805602a4538801f004a00ec41e8a7d004219845ea8a78815300ac053801500ee035c05480dd00b6203c073814b0b420272073c07701ae00541bf96a51e8600940378f8881bb0054384836921fe2d547a1813d004a008400f8a832d222a22054c02b01ba039c0548fdb01f6029c03b82bc81f7005407395790205039e00a87151d862d5401740dd805602a409e8fbf00c102a6053801500ee035c30280a926aa03740068d970139037600a80a926aa1814053807701ae00bc0998921013902a6302801506d22d448e9802f804a007c93d402b802a00bc0548ed10c16037408280e706ea43945bd80490dae03ec015812322722e1c08e81f501fe341c939931310820462091c105002a4394024860b176222842148fa7095e154ca308b411ef63d8ca35411d802a1e144058b8701fe341c5d79272823319fc0428553050a3dec9b5402b802a3b4455c860b01ce24840128c8b155a1d0c57e80fb005600541ba8b7b0dae041487280490c162ec435686ab038e11749b58cdb052214b421484eb03762e1a015caad157200947278841005503ee00a80e71da2182c4908c8b21ca4bbc082807701ae016c17083ef01f6282c1a08b7281f701dc06b805b07de114403b80d700b60fbc17080151da2039c3058921191643949778105028e283a073c105002a3b4430580e7002a0f1407d4105802a0dfc64440fba8323844012807701ae02742b6880b0866)) (q (ReplayFast.packedGroup 6 0xcc4098820d003e036c0798cb9007e200c03c94ce803f3f1410f805d06960d444f18e7f007e1fd4a678fc5043e01741a5835113c60cc473f803f19a62994012801e826301741a5835113c60cc410f8fc50fea0cac09894fd1cfe00fc40180db01e632e403cc5770836298484f80790c1a297a098ce7f007e533a02ec05d0262287a02eca1906ae27747e2821f1cfe3f1410f82a1143628641ab89dd24063f1410f820d14320d5c4ee881d050e0a6c0cd855d00b90a1e10f828710390a8610f8fc514320d5c12d89dc850f35a4143429ba0b60a1e05382d284d30b4c51241318b6a3fd401f881d04d2286c373813084d328641ab826913b902560538d6d031e183404a4079808e1c4c03c84f10106124c6d388c684d3087c7e28269103a39fc7fa828681ab06e406a42879076255c5134269943209a414386070c1a0a8450f4287850e0a6a150d27f14390a1e42182868537087c4018d570cba35e47fa429392ea286a146ca1d25e2286a143ca271432063c1ab89dd103a3f1410f82870513484450f42879cfe09fe1698a1a84e34bc4242860d1ed61dda134ca2d027a0d2c53742678ba6154462b84b284b703dc1b5832a83e3051c08a815f0dca07c2127cac7027a2c2455e424d89221bb2122ca4523662142028c8eb00a1090612095e084873d1c5f986db15da454a120c9a317e60efc1a289ee84770c9c1ae8365013908d67c4814a8017002c80a423380160e22113c00b1335087e0058ad6842b002c4c541b9801606e2109c00b21b508460059308824f002c093404f8016013a103c00b0d4107ee005878083ef002c7c141f380164b6a0f8c00b2ce907ae00593f483bf002cb1941dd8016576a0edc00b2a29075600582928393002ca8141c580161d120e0c00b261906ee00593068357002c9e641a980164f5a0d1c00b0ec9066600592ae832b002ca0e41938016329a0c8c00b27a5063e00593b88317002c4ec418580164e220bec00b249d05de00589c082db002c391416b80163df20b4c00b1eb9059e0058c5a82c7002c1c3415f801628420aec00b129d055e0058a6c82ab002c4444153801618520a6c00b1581052e0058a42828f002c56241438016220a09fc00b110904f60058ac88273002c53f41378016185a09ac00b153904ce0058acc8257002c30c412580162a3a091c00b1455047600589f48233002c38f411580162aea085c00b156504260058ad2820b294c6fb8a50820708a42008b710139039e00580e7159103ee33080e990820082073c00b151e18e40538b8501cb210c0d640e38b1a33e436a40df99f2227a06bc6db268103565f98cd30696288a051cdbf0b16028c3f640c180164b6c73f8490817f2b84b0540b78db64e02058c5ad0b6217fc73e402f805e4b8a054c03f266902667438a5281171b6c99a40798e26507a03bc00b24c2290cb278a6c80df029ca6b40619ee21b6c17e405b80164b6c70e4051818202b2026ccd3157900ee00593b90d764cfa017d2d70a62089c6d492e1234e45a2015c00b216a2c9453640258c0e29845f4836b0651007e0238e7f29fa007c015820b004a231c0a18083035647f42bc962c804b03cc012402b808e093c19692bd03b6009603c8eb329f5007ea7e804728ee01e44638577012e0c942788455049e076ca7d40158c1a413a006c6db0dce288c17d8a1a8017002c00680208017005400f802f00ee035c005802510760454028804c801700ec0058aad005e04da005c03b00162a5c015802f157202644c28024801b00ec017800b2aae2a5a005c02f002a003400f8375005612ec5bd800b017e2104494400b807600bc55c8015001a007c3008921004a002c01580210c5e01bc03092d700b501be00a800d003e1804490837516f600bc01584bb00d201941e389b723fe09a4369947f0e35018600a800d06ea0184298823080c30054006801f0c022484012803b0c5e00bc55c800b005647fc02dd07713dd002e00f8015001a0dd403b865d03322dec330800b0041013605b805a80770184058804d005617e4017802b097600ec10c80610e36007c6ac946315e21e543cb877d01320094006806f017e008400a8bd50c5e252c03b83750c020a34069804d20ae148c3448e97033a1b542f8826700d6121c8e686c303860c1c11e810b0546138a037c02f101655bc015802f097600ec10c80610e360264012920f0b6a01bc24f804d0bce1bac0454099803e003400a887d00fb0f2c1e88b5c80c30184907802b00c2127c00a800d003e01f4012837516f601bc41a85d5009a00ec375802f011726f4456854a80c30054006801f00fa00941ba8b7b00de3f6c017956e809b00bc00a800d003e0dd4638804d241e443441a404d805e31c43c2880b01c500ee00a800d003e0dd401584bb007601848868bb1124220d4072808b01a2460c0c5804d048a49f40ee408b805e007c006801513b603549774061807600bc9078c70807701840178a0f00761f8c0458bd280c300ec3f187e7020e0054006801f0056035404580990152018401280df004218bc83b802f001a005400f80d500560dd45bd86d717ae252c0738ab081bf0054006801f005e03544a34099801a005400f80d5005e162c4a3802080c300bc0548b22807700ec083802f002a003400f8375005612ec04580a9004a03945bd80610e36283c05f809920ed) (q (ReplayFast.packedGroup 6 0x23406fc13d107e10940d640a3814602340ab86391b0e1f940a68123022a002c06f80e3839221c206fd59520d5028e051808d027a20fc10881570fca300c0d6405780ae24143a940a3842204d40468157029a05740d2898f0fca0534654879101c502363f287eb03ba042c0a68731011a041c0c38125014606b409382e905c20b6c0918281027a0ffc31c8c0701be0b8c1db8135042207546d943b785b6048c3f2843720d50b8e1b381250bd604cc09c906b195a1c147948e8081bf04f416d8123024a037c2f5813302720a9407b84ef075e350206fc63905b6048c17082e9020e1f948d68c4901be41ac1ef842081bf1f943f581350422037c2de4281824e06b416d812306ce04941e591051cf61cdc05781e105020f9c09a8133040a1f7c3168cfc8147028c0a582d902460774085808d06e60ee47568731130e0a048f4847d0d7a057c171814c81470b1c0c381250c5a02344a48133042204d418981070fca1fac3f487df0146427c0eaccf918920e1444f4187811a1f940ee810b029a057439883b7077607540c343bb876e0774085808d058e061e0d6812705b60d9c091916101a2061a12bc13503ba042c0a6815d0e620ffc78692f1131e04e40c28256876f02341db83bb078a0b1c0d68127243e0b6c09143b7811a1fac0ee810b076e06b409382db06ce048c68d86fb0baa183409a8211027234bc08a43b7811a1f940ee810b029a057439881d5a896048c16c82dd05be052c4a4836707f604d4108883f027a0ffc978844d027207544c782578a1e1daa046c08d024e0b1c046814b05b2048c093883f03ba042c12b8ead02be104c0a6813d0c5e1cfc16c812305c21f7c0ae873105c64cdc0ad83b710a90b8e36b845084af0774046814b05c6049c08e87eb0fbe042c0a6815d0e6204940f9883f027a0ffc3a08639058e095c2cc813908ba3e82173ccaf026908be79a8138842f15e432b41e38baa07cc87d816a81b3002c437408d88ee04f41ff8313023a104c3f281dd02161cc40f1862b011a048c16d81ad058e036433092f102d63a5c624822f10e502360f18477027a0ffc0ee810b029a1cc41ae8c0702be085c0468fb3266e08c436b83c5022a0f648559248842f18ac08e87e50fd205340ae80d903e6196c1638231035a38cc12882e905ce04e436b811500163a5c366878f114d078e23b813d07fe1f7c0ee810b08d2048c10b8397078e49f41e481e322e604920f1c48703c63a22234c14d027a0ffc08e87e50fd60774085815d0e620b6c0d682c70c5e19844aa886f024a168c978816b1d2d113609e87df0c69085e23b813d07fe0774085814d06ba47e418481e108d205d422684892962085c5be83d8842f1b4c719847d23d643dc0e080ff0b8e085a244c35d17820f62226c731180e0d740ae82c7035a0ba4173844d0da6120ca58807b01c1120e719847d23d60ed487b81c108b6171c8f7446983ba042c1ae830903c247e423b813d07fe05340ae873108d20f640d682e905ce120c226c15b2d7e263c226876a89070d7418491f90da638cc0b58483024a18e458e448383c201ec99b83b50f8e4442234d1f906ba0fec5e08b7d29621b4c23e91eb1c661af40e087c908d111de3f281dd02160534398883f035a0b6c09183cb02ce01b4435887f08db342c0a3406d9cf6079c0f0910506ba0f4403691eb29620382232c7e51b9911468218114889f17546bc8132888f16343eb887083bb1a8c0ee843382ce10ca21fc661040910ee09585ca875f0ebc1cc8010886b45bc08e4433829a255c08a442f869a0472214cdcb02ad10960ab87e502ce300a210c5690229107e0a6840fa4220452205c60d174d102641f81ac88074cd4200d635141e1bfc53e43ff829a1cd40a3428d824617b42fb828c86772b7c0a5833b02bd0ff607b8af705a235e2152ccad054a41aa15fccd314cd0ae615c82be87cf006c1b141f98dbe07e2077c3fb01dd06ee7ed81ba870306a41c040018e6a00021f0c61b0cb10f6630d884687a7186c33f40178c36005a0acc61b02b1036630d865280430364010415182a200821e6c50700410f163228020877f192401043bb8c8e00821dac50300410ebe33c8020874b142c01043998cee00821c9c50100410e26286802083f3001c0fc43878db6138217bc80b05ed0e16406867481df0d9c07741bb83764d321c0c18f28090a3e050828e82370e9408d437f8c0634d21bdc62702150de69aa8e0e86eb5894092436fabca0452060c0c102650db6383962c816b145c28f4023804602d21b5c70508050da63f78b5686c70d84684434b8e2634e21a3caed02290cf6409852485831c341604027804e229219ad62703590cb69e4813c86574f2c09e40638c1a018a194c80f1a450c9e2ff86d086430d749ae431d8e1a558a18dc3711c350c6636b8d9486234ea409e42018402051a186c64f22150bfe3b0964c85fb4cc40a342f9a7f204f217ad20502450b96b1f813485af59540ab42bdabbe06b2158cdf903590aae8a981228547524c09c42a1a8ae042a14dd48d02490a1e97981ac84e7497c0a6425b9ee2042a098cfab02bd03ce56e812480f32b94091405d84e6057a00fc05d0696299c02e834b003e0c8c52e4075a40601d412d40258c52008200fc05d06960d444f187f51f8a087c73f803f20363f1410f805d06960d444f18e7f0fea) (ReplayFast.packedGroup 6 0x87c0c982a10e1a00541224193829628543fa86a30c4a2cac6a98a35061a0f9200cc14b01ae58f451e86e1063e064c22e832f029638ec10a830f147a035cb1e821f003206c416086250dc2181c023880310760c34113857d1a2e35ea0c9c0d7029638ec187963d043e00640d88a3d0582064c312432f81ae052c71d8215061e58f400c8a3d0dc2181c02384af065e13ac2a985d1023e470418f432f81ae052c71d830f2c7a087c00c81b1147a0b04312845d032720ec0c9431f9c0a0a6a160ce3b0c0e0854023821f063a1c34160806b09e614b422f82459aa60a6a00cc14b01ae58f450a87f5147a0f9406b831f0c4a09140a58e3b042a011c10f83310c0e3ce40a28019039e0a445ee946707be0cba0e7cdff039d0cbe0a580d72c7a200c41d90cf044d0066198814b1c7608540238607028a087c79c80d7063e18941508a3d048a0cbc00c883b0b5256241c340198032123a197c48108ea37fc475431f848a052c71d8215008e087c198870d058259dc18786071e72025c96e430f8296035cb1e8a3d142a1fd41f24245829638ec10f821500c60a6c2f680d72c7a28543fa8b091479035e0a58e3b042a035c1388a150fea0cc410f830f0ece1cc4122430f84e20c7415387130d3a011c1668253037e368c3e8887f0af2291496a806b180206c422083bd178e28ba06bc21f042a052c71d83310e261a7402382cd04a606fc18f82a12416035a153c69d0e260b34153827681af0c3c06b8a3c863f011c0a585d5007e17b451a80450281035e06b814a861f1a7402382cd0e26094c0df8c0118990bb6198835913de183468d42eb8dca1b840af42e985da0d3c02e4289853e0a241088d5e85130a24242870d15ce0a7c170816917fa0baa144c29f05c21c342428ae7061e0ba45128289144d0ba60b487f505d10c3e14f814d022a484409a42eb80f2208a174c34706a22c244f942e18e1a005214fc70d259d0a2e59d81ac85030d848f4427588420532119c3370239078e11983d680af045434c805683bb38cc9b392e6837b394409a41a7a5e21c1c1668da10d7905c696b847f0c064b5c8ff853107c20c7c0b881e100a1058e185830f03ce058a0d2cd69252e416a0c3c3611e520d8a0adc66118621f420aacdcd058d046e3838e70813f04f431c81f680af04940538b30800f001c04f81ac806315a40a64007829a001c08a816712ad001e0038125014e053409e873f022a057461d863910aa046c2b44007800e0774085814d0e62015c219813d07fe1d0439f809f035a04540d480310dae1c1c207815f032a04d4821814b0df60d741ec8fb301731b4c24383c52c0a16c42418b3e806306a408a86bd090e02e40af8195266e3ecc198803106ba052a05cc11502ba0db40ad85fd0ad230ec3d940a3960e052a04fc14d058e5a9c08a404188fe1af2014c16b0dd6010434c85670d9a332443c849903ea22bc1ef802880af015c09e814d107e06b408a950f02ad015e02b862f02ae053408a856907c6023616381ac80af0ffc0ab81dd0216001c3988057023a02346c38122811b4bc409c8157029a246c0af811500161bac34c8b01026a1bec0a581c9067639a202bc14d07fe0774085873100ae04542b48157034e1a240ab83e3030e06b202bc10725e205aa003c1dd02160534398808d0146047400380b900ae027c0b581e307a204f497883fe813f055c3ef815d02aa0f8c1f581ad107e027c09e8741034e201c344415582ae1f943ef815d02aa06b441f809f027a1d0442a83b1088e17c20aac7e50fbe2e1409e816710e5015e051811d011a055c0aa815f03ba057429081a5035a0f8c1a981a724d6465c892841d0736015a0d2c83f027a18bc16341878cc20b1a05cc1230fca05543ef809d035a028c41f84688157361c0ab409f8e7e20fc09e4007811a05543f287df024a001c091809d02ae449c204813c800f053408a8569022a077417680a303e604940aa815f011a055c08e814d02ba0f8c0d6883f027a0fa41f187eb0fbe1cfc31c81870b3a02e404f898f11460bac4748007037a02ac23841878c7216620aac0a3011a055c3f587df03ba042c398818707fe1c1c0aa812503e6449c31c812303ce34a4362415583ba042c0c383ff0e62301c0ee810b030e0ffc383808d0432055c051811d029a1cc409181c5069230140f2815500d6121c35e41558e7e1d0439a811d034e05740ad864d11ae0a2a06fc5ff090a0a44b028f6b07a22e3c03483e08147037c0ee810b01460494046815702aa069437d812305b6095e0d681d5858e20fc969813c82ab028c092808d0fca1f7c0ee810b0e624bc41ff8155027a20fc5d98afb0315069606f80a3024a077408581a5107e06b416d81230756105a0d2c10701be0c4c051812502da0774085808d0fca1f7c398813d027e0ffc0d2812305ba0b7c12b41a5923603e421c8361072e346c42a829f0c561ae40e040df81460494046815703ba042c398814b024e0b64091891b01a220fc09e83ff25e204fc0d292d701bd069624392a90d7207a42bd40df982204d2051c0a30baa165409985eb0272002c3f280df175e35e42e695fd04e9037e39881dd021604540a680df03ea06fc35f86d71991037e0ee810b0e62028c2ca81330bd604e408a808d029a069438283ff01bd069635f81e102460b640a580f72b2a0cba051c0a3030f))))) (q (q (q (ReplayFast.packedGroup 6 0x3d200cc0090032002c1038080843f198419e421d90fe109c9d0841110d6087421542078012002c9aa8154833b1cbc42181ad09960e2447583d504cd02560d7809482f332a409a40859bb22532040cb07035901e678685fc80430fd4438401d808239c406282c48013006419c8a25001258f412280190672002400e8e1100f2021200ec01906720024b1e8079144a00741138001145a0214122401d9076063c00c8339001258f4512824500320ce451280092c7a085458485d506660b4c151400980320ce4512800d072e00240bc8215043e0cc4166801d0dae1b9c36d82a30542011c153831d04ee59dc3e881b10af201aa00ec0190672002401082a1051a007412a4021863e1fc4040400d80320ce40ce8021001a081c0dc808121c1081e010821500320ce4103870721c1081e0108019067243840ce8009042a0034010877d043e0b343e7887f040d09560c78bf8801b067410a8019067200240bc86d704d2010473880c5001a2892010c255033a006419c86d7042a200c0048179160e21bc50b8ff50cc209a40208e7111d6008406280ac84d3206400c83390542334c5124255833a085400c8339010a063c5fc8255007e17dc151829f1c2109560ce8085040f063c040cbf9042a087c1668179007e17dc15187130d3a018c022878704ee06fc04081fb91d6031463a4085842a00240bc821f010a21fc0d381b929920a8c0e7c2a70111021600c83392c7a20ec113883f0109067614d80a700320ce400e91731459007641f8f77040900564378d0f0d0d00260048215043e05e400e801505420cc416682531afe0a8a004c21f042a05e400e935506620b3400c80090eb21d6c0d8826d01f621ca004c21f042a05e400e800906620054166825302720a840dc8731044e04860908f8a81eb06b426580e880130cc410f821502f2005400e801902460b3412981cf02720a842358233027a0574083841326aa002407a875b044e048439e81fb097a39d4782868d0c7e09aa090c6dd022903d603381b104da21ca004c015066208540bc801d043e0b3412981df001209543dd87c10f6a117409c82a10cba198408a86dd01ea124c07481fa81eb180c2e88f6b0396470403581212bd10026108813526aa0cc410f821502f2005400e801902460b641668253039e04e4150846308d608cc09e815d03721cc407a819d0362374c346875b098a089c103873d0fda190c2c780090d5903d610f8179003a0cc49aa821101ea2f9c13740f5843e08540bc8015003a08cc09e81b901e9095610f821502f2005400e8233027a06e43988ed30662087c10a8179003a0b3422182b507be1d6c210822684670b345b3887f0619073e0bc801d08ba00541988215043e0b3412981df030a073c09e85d503721cc4119875b019e0b3a129c0470e26492c1418252846704e426384bf03f7089c3ce8114839f068481b4179803238ec1198122803b4d5400e81470246005415081b90e6200640bc81cf044e518c10386ab0f56342c58386ad0e7a1ca44d691d7039a09520e7c015003a20ec0d1417983f6007600a801906723844b1e801d044e006419c8803002a0a8486783151d4e2892042cc7d142d007600e821500320ce400a82f5043e1d8c031831e803b58f400a81b90039005600c8085067200540bc875521c105e600a8019010a0ce47c340f58e623b4a00ac0851c76085400a829b01ea05e41518271051105e600c8085067205e43b3818f04d105e604287312c7a1be465140f5802a0a6c0428e3b042a087c3aa90350eba58f4031818f003b36c415140158032021419c8e3b043e0cc400a87550ebe40d43ae81b1164a0f7c1f78a17249a050c222401581ea085400e82a30e1a005200ec08500320ce4198821f1c760f7c1f78a17003a05163bb81b1077a09ba00ecd6b2c79005600c8085067208541f78a170b2a38ec00a821f066205e4b1e814505ca00740d882c1144905e602382cd0eee09dc0d883bd2ced05160428227195e58f207acb25010900763038047003a02540a28011039e05e4b3b4085802a006410a821f0662048c19b80850ece1ddc0c7813d023a1cc407a81b1059a1cc476a4085810a04f40c7814726aa006439882ad1dae0cba156d0cf10e603ec0a640f587da31940d640858eba089c00c8085028d025607a801c810b31f4204401d8c0e3ce200ac2b90e62006410a821f012a051c0918337023a007409c870d002a0a6c19d875d044e518c1738047010a12bc303827709e20ab42b287ac86771cc4909813c803b0254398801d0eba063c09e832390a218bc074401d8572025400c8123066e087c198822728c60074191813d0e62006476b809526aa21c4197c3ef01190c8e0a3856f023a4d545c081b110e21dc4398826d055a1eb200ec7310039025615c873100320ce4b1e809505461be42b7830f0eba43743d4430f831e36c204ace3b043e0c3c10a8063053617b404a82b92c7a006419c8b0914490c3e15c963d00320ce45c09035145a089c0008a24861b0f3c15a42b98ece1ddc3b48755044e063c10a8707043e0b340428019057238ec19c827704d20a8a15cc33102460cdc08e81b1084209b61ef83ef088249340d64019947a0064151814b064628520c9c55520a501ce335866910da1ebc13691d700e60ae206bc5f71e6d006651e80190296035cb1e8e3b042a) (ReplayFast.packedGroup 6 0x1a0412840cb876e00a410296c304960d7473d83cb10fe003422c84430596496a064c03f20ce07ba059c24b079621fc6688fb30591020612583b7005221fc1ae8e7b040a00341c38175050a5b0c22c4029876e020410280b1005204d405981151206061411740b3816208140538029024620fc0d682db107606f40a6402984960edc04080b1024600340af815d10760534102866101660454005890302720324014811c816702c41028123107e06b416d883b00af015c0a640b19076081422b83b7010220fc00680b3120602c2064c603063d02c63fa80cb13fa294c14380b0816720fc00687f5019627f415e8a5301631ba45fc4081907e06e40068e190102003417480cb14a230844fe40898baa07cc2278af701ee0d9c168904c8103048c085883b000e00340af8d61022900360068fdb01ba092c04080b30ece1c1c8c3883b059a02c4064808881bb092c04080b30ece1c1c8c3887f059a15541b288a1088631dc59540c9849621fc11981ce8167020405980dd03720024064800d021d0376125887f07960dc45b68383085a20fc0c68b67043a092c166887f0e2623ec0e78b2b01b902ce04080b304960d9406482cd10fe081408b8aad1512272453c871311f62cac15041178192003401f80b3014e081480d883b0102092c1b280c9059a21fc006811f0796331c9968b671c0e2592059c24b010220ec102836501920034059811f144a4c7c4378117068d047e0dc803f023e333454a411f83723c8c666900e81930324085811504960d940068135010220ec0a682cd10fe1e348bd813904221c4c47d8b2b1b823132064c14b022a003409a82050cda20fc0d6883b067a0532059c24b059a21fc1e58cd100fe1db406e408187360034108883b08da0532006c1a904960eec43f82cd010200343b387071076461c05882f5011102c6125887f0ece064a040c24b10fe0f2c1b8838316da20fc216818d16ce0c2c28480b301e20ab410e400d87760484006824b059a21fc119860306fa0bd404083fd0496180c0408415040a20fc43f93a107a608742e5844b17ca218c81b4081849621fc22184491656218c81b82250a56047c3e9910118a10036006824b0776048443f82cd010203240dc816b07cd0206006824b07760484102887f10760b3404085ff011206845b385ad2d862542040c009037205acb0d8cec801b092c1dd8121107e21fc41d82cd029a0204119860306fa003417a8b2b089631340d783fd0439020612583bb10fe048441d800b059a020405880c981921c4c4508f311f4d02c612583bb024221fc41d8115001602041b2816702160b3409c86dd132603fc0d980dd0896313433e876f16ce05cc19280b12a8a089a0d9c24b079e06cc3de412184960eec43f81df04660bd4154883b03be092c1dd887f0466048417ac22d039d0aa6b0d806e83bf077c102408984960b34389887f11f62cac044896510d645e4154960e83bf0eec1eb883b04960b34389887f11f62cac0f981b907aa077c5438ccd1511077e1dd824b03be0d94150d6c31899077e2c28e4f03720bd415081df22de27b20efc6db1a8628f2090c1b9021604e40ef8007024205321ebc83b03e606e41eb83e7ac362fe21ebce4f021604e409280071c1604521a9c353144d020641f814b02ce02021eac123086a04921e8ca3b127229421ddc1a9076f0e6c41d814d040a0e6c7788146876358545fc43a1880207ba02acc490d0e1a241d080550a3105860b08518875707ccb0a81ee87370814330883b1006529a136c16b04d90e260f98bf2870f0a941428cac845b03dc5898095045208b21a9c35113e10d3e4f3835114390cee0b58bf88193092c1b285ff157e3a940648c18867320fc21f93f0866f15bc039432f8bf627ca18fc36707fa413218ed45500b90c5650e8583143d0c362c28f1485eb00240dc8cec80fb01f412541bd822a1a640de42e785ca0cfc71342e58bda28d215fc2bf14c90b3e05382c59406201454442c18dd2280a15cc6db13d90ad6b418a88855b41ac1b083fc80e301c454a42a39cb60a867d88a2285372bd4096c8c5141500de01b8a6b1462299c8da89fe806f04b457a8a3d006e282a096c12d1481078e2308de503c50a360d48cee850705ac5f9426f82123d1a064c065019109b65fe8823084628a2134c6611b3d099e1f182748227044c03d85a70b8e2e62094c1370252044a12ac66507c62f62094c20b0251092e102883f107619840d492ca848b04540fa86dd1991069e7c88bd90422106c19f86ce801b1c8400381150c9e00340a3877f028e102c9048138801b003408a800d034e0d9c48e81351076087e908814c834f20ec0068101829a20fc0d682050296019e10f8114801b20fc41d810114aa00341b3891d149a4844529400d8c9e21fc0338b6710d60f2c41f8a1708160a1c1cb800d17f90406401864f10fe019c5b3886b07960e5c2058245001a040404e81a70493586c7a341018c9e21fc0338b6710d60f2c41d87f5037228545138487034e1af40808a24848b0814330864f10fe019c5b3886b0796102c41d8367123a061412287dd0fea11cc50f4245900621fc04e82cd1c0e406c4b2401787720e5400b82c6844f092412587130095081e929807a81eb03a400540819bc206b200cc84302990026004808100310076383801c810320ec09e81231086)) (q (ReplayFast.packedGroup 6 0x5a0470395c080a7018c330862f0e9a1d3c4058c3b19f2014c39c817f0d150a8676b82c683d707ac09e402d808e06ac085802d02290036006830e813f003404f4171801a05c2145c00d07b10a1600683e0849f003412740e7801a039a13bc00d062100ee006803a84df0034a2d4259801a267a129c00d22d109460069086849700349774243801a5502119c00d093908c6006837e83ef00340fb422f801a5602115c00d05f10876006932e841300341b74205801a32ea101c00d0c4907ee006838083bf003493d41db801a544a0e9c00d10410746006832c839f003490d41cd801a4c8a0dfc00d264d06f600693ee8373003419541ab801a06aa0d1c00d034506ce0068e5883430034a5b4199801a06620cac00d0329067e0068258833b00349a04193801a52020c7c00d031d0636006915e830700345614143801a050a09fc00d027d05ce0068a44827b003409e4167801a29ba0a0c00d145904ce00689f6824f00345484121801a2b1a08fc00d1579045e0068a808203003454f40ed801a0f6a06ac00d0ef502c60068ab48157003450940a5801a296a016c00d024604f440580a5000e05340058dcd011a202c34883a3160e35844e282f7199238048d681cd00590296421800d10161a44091813d02ba06b41d182f71c0246b439c88531e1a018e3a78304808f00340d58063155a011c57a8ab0808f00340318ab5008e4efc5328aad014a00fc06a40a5955a013c83395ed001a299455a81ab17e6096c73f8a3b29a65402023c00d0356043c0068063155a008c0d5804f0dae419caf6804504b62fca022c5ff059a011c1be869d029201140584063801a06ac137800d0356018c04a8abd144a299c08783ad009e419cb0d82431cfe28f4a5c91811825025600680a480c7003405580230356043c12189612c160df436b961b059a3d9c022809500c61e1c0df81fa81af0d941fd8ebd095a2afa058c27704120502055c00d157a029636d872c810b00346108a1280fb03a401c4067801a06ac087404f801a1cb2011c00d009e042c09e8023028e1d0c09281ab1a09013e0068023009e28745438a91151a3a8452f930b01ae280c1ba8af314e207cc099822d0011013e011804d82123812021c10912c1008e021800d0826008c0048313009a04f409286390246042c08a81a900ce04e42f5804f00fa04744a4819080fb003409e86391a8d019e00681a9009a0454209802300120c4c0928123035604040278067045a02c2033c0a50245013e006813d042204d42c190eb218621cc67c838507f1008e006804d027a049431c8123004602aa021c00d009a055c09e8123224e0492013c00d22e604f2011c00d009a049402181390bd604f431c8123021605740d5811503521b744b8804f0b6a019c0a582d91b9216242c38023004d019e006813d12e21d3c34886dd08de17ac31c815d0b6e372407685f1023a1efc4a481cd0515010e006804d0246049402181f3026601f4209813d0c72042c3d281ab022a06a4080814b0456057c38982cd054e019c023869d06fa09dc3e88085041206747124101826607cc06580b19292000c0d64043801a045425d8413027a18e4091810b02ba1e940d4804302be1c4c16680b10296040408e82a700ce011c34e837d04ee1e1c3e8924b0412300490585651e1e519a080c00d02161a440d580bb1a86009e006813d0c7236141d985b7004e042a058c00d03561e940ae813d0216048c20984bb022a06a4021815f0c7202c4076811d045a04d42c192130d4a1662076c00d027a18e48b78d8507460232058c00d03561e940ae813d0216104c25d81150352010c0af804f0696029608e916f01d20292021c6910c7223640e986df08de16dc32185fd1136235447c81d1189240cc6fa8739033e010a052c00d014a04f2026c04d01622a1c6bf8a7081630134b0d84911cb50136058801f0012013450e8a8705d2032c132404d801a02c4004801f009a2ad451180c705d20d444f68aad0696003454a880303564c8471c886f01671b1c944404d8162007c00480b305d20134065c1f3069604ca026c04d0162007c00480b305d20d44065822d01bb58344f740cb816202cc00f82e906a2200c6698639059a1c4c4f7931f00ce0052063c63905e2170a026c00d009902ce2f682a2816300340d580b1056a2a1a058c5ed00530034014407d85b60b640d689490295008e05d80bd0e9e1d342fe80231176080c6758317030603b2036c3fb0359019e166837d04a5009e1598589004e166a027c1350b0606a408a869121d60e1470081db0b06057416c82dd05be128402785bf08ce219444f40578db62582014c1ab17e500360d4883b00da015c014824b001a01f443f8338801b0814006814d0052052c41f8066801b015c0368029001a0e6c41f80b3066202c433080c70cc23e246108a50816327ec6108a3a80af20ec10280b1005220fc0938056816320fc1028029001a02c4125802900da020405380cb06862fca065c0a717f21ba451e40b193f624e44fe408183e600d4248406d907602c4014810080cf019c0d64029801a092c1db887f005208141e5910506ba02bc05980a701020494316858501961d9c435806d05c61672065c24b1076001c006815f1cf6071c085939d022902061db802904960d740598e7b079621fc040803f01961d9c0f4886b0462) (q (ReplayFast.packedGroup 6 0x1c1c166803f00eb03a4036c6610c5e005202ac413062602b41388041035200fc5fc82a7235a015454b8a79263e2adc6548cf90f221c6445e80eb0986243c0b0868c80ab1b9c45f404184e202b438382cd0eaa125402086bf0236121ca7d80c503ca0db4114825d1c9a1e6c14e821c80a3004c1748351000600fc00f8009031e008c028800701b9014601f83e68033040408f8975022d001e3898148800706a4009800900aa048c00c8003023a0d341a4815f02ae001c0288279046e022405d82d080a301540d48019000608fc003c013024604741a6815f0692055c09e818f058e0ac400390c30249001e09e83a301f6001a001c01900aa048c09e80130012063c001805102ae4a7c12b4051827a252426581ac800706a419880750006055c073800b10e20f7c82540038352252407e81ad00a2000a00cc055022a048c009800903520cc40c780230216040c08e834d0692057c0ab808d0cc201b40a88139047e4924122801882a31c4c0db85ff064e2d042e5857705bd01b682e82a300d902360918013023a0d240ab834d02be057409e8009025604e404686dd187638040f5412b836e17fc2e58e07075d040e198905b1ad2157403a83d30336412a03ad05b1ad215740d483af01fa05dc03a815e81fb03dc4a4810303590156009818f055a054418e80fd00aa28944ee866105a6286c1659217069d015607e8013003e0544156841303521e940c78351026627bc330862f02fe07cc169868919f2015207ec013066200241568151063a007c16682e30e0e06a415a8a25036203f4025812b25ca0ebc2e585cd01fe502a07ec0130012007c18e82c706620b341718707036e0b7407f80e901fa11e416a83cd114200440ba820d2c0e1af413187b505850b8e1058c9c85bb0b741d785d28363004c0d8831c856b004c1568151058e0d444f7817f069e004c1a8813321860ac210ec7550f361f420dbc4ad095e228482e417f80260d4418e818f05960b4c4f241518026007c00481a9031e25240a88a251c320d2c13f4151802606a4004801f129203dc16e82ad06620ba41a58051031e0544067811e82a3063c3178151043a294a0a8c62f178e0ad202ac17f00a901460db82cd0e0e03dc1d785d3209622842af84b10aa21f443bb815100a10b7e07f83d2855b008c16f82ad1446289469b89dc855b008c16f8013003e06a41a889ed13de0ab40b5960c855b004c18e80090e260b8c1fd82ac85c70d4448b81330562133461d81eba35a07aa16fc013003e0024198891c85bb007c004818f0452040c1748a1685b70e7c05542c185820aec54442c185760b044b042d981122fca16ac4ad1e31003e203800e85a30c0409e42c58a9205ca153ca530dce2922003c00710a50a0e37486e71401004e0d48012847f04f43178190804f009c0924223827a0494074822281b3063c0874013831e004c06c809d047e049409e80e5044509a667c83f902fe1a2211fc01301b2083e0c78dab031e0b1206cc01301b2049409e820f1086088e0039212843f18e400a420f827a18e40c840d9802603640eac18f17e617b471380c1143a049c5448a3507d2083c59286cb12c105be0c78bf281b303640098237031e36aa06cc013031e03640b78dab024d05be15d8a891e8e2fcc1538491019628d206cca4b0576029200ec66101b1004e00e818f0566048c009809d013706b4421800b02aa06b2009c01302ae00f40d681d502ad00f61f18b9b0135004e08a803d002604c609a80219086087a009c03d022a057409e82790296210c0a68c3b1e0a008478682d5002500f61668707022a04f40988135242232a40a6877d0eaa1f445d98565030a00f2098c1ad027a03ec0038c6481f71c1c3aa804101f60a8a00ec18f021e00740c782b3071a3d1c5f985f702621ba453c401d831e0074087414f823e06fc4ab8182803b063c159801d027e05bc0a782c90446210c13482c68447063c1438bf2829f0acc00e813f02de1c1c0c78bf30baa05ac57b81a508aa053a0b7c707090a17fc22f86f30eee088c881806b02de08fca9b41b1831e0b2c13f401d831e043c00e811f0566063c16580cf85a6045a00ec18f021e0b440c782b305b2121c141837d0c060db406781b1044a00743158731055d0b66159818f05a21c1c141814f8c06053a168c18f0566043c165c707259d0b267a38bf30bee29e41538a328027004c2f842b585a629220a7cf6b2b6102b61fd83650e0e0514738804129f6031405686bd029e121c1b6427987f60d943838949157e10147528843008209e43bb83bd1f4a3ae41ca42b3805a011c09182b51fb608440ab813d18060aca15ac02d008e048c15a8157027a4b2403e8b02856b011c01685b502ae048c09e802301360ace15981ac8137163409e82db1b960f8c601854d219a37bc0b6809b0f250ace421800716050a3e2c68c3b10ee07ae39c8079a276028403c402d808e00b409a810b022a087c0728fdb042204f40ae80d79876014e1478872805b011c0d180470046042c01681ab00a60452010c7d700421b52029c1230dba1b7c09c815f0bfe014c003814d03d604e409e815d2276028478685fd1876255c2b4866b01ae1ce41fa814a80a7048c09e805306450ab6031905d0aee0c9a153cb070d960ca2151c8731b6e0f7c82e814a80a71b74074813d02ba1e94786805280c7) (ReplayFast.packedGroup 6 0x38f201ed433116500a6004804f0212586c0658028806f0e942b140098356007c004960a803f06ac00f4009801204140d58027873a0fdc5c24009801200dc013804f0dae0424b0d804507a2000c0d586db13de17ec12040378356299cb418a64804f000c027961b00fe00861e2910a801306ac004801f823e5a0c058401583ea004e1ef823a801306ac004960a801b000c1c38438801306ac12480090006044402780611c39002600185ff00fe06dc09584811682172c07f83d30aa6023c021400794ce299469b89e2800706a400180070012051c08a878501c6002409e8007038a06a40c780270626000c0a381150f0a001c0ab8123001a0d240b6886e801b001c0ab8123007a026a004c007003e00340ea8008801b002400680128013000c003801f0012063c01b400d800e007c023829f000e000c00f818f00290026003801f031e043c0048007003e063c1c48007003e011c0048003001a09b4003845f071e05ec0f1400d8012001c00f804700060a7c1364009800e007c0c7810f001a001c00f820f008e008482d8d690aba06945f2801b00110086023818f15964b3a006c00d0027001c00f80d8801b001c00f8003031e39fc00a40098006046482a4007801a04540018147034606a43c28179001a000c0a387851b9a003409e8041024a18e40c88013001200344a480070042057a020c003001a051c3c28179000600340a387850246104c0c78041035a062c577829f027221bc43886e3066d004e0c7800d0352004c0c581150083000c00681470f0a0552016c84307fd004e0068003028e04543c28179001a0acc091813d005a049431c8013023a2f1c0d68041029645bc0104041801a04f40918639000636141d985b7028e04540d4815d1b3a17f40204013801a04f401681250c72000c0a3812302ba104c0c781070b6e004c09c856f1a9617ac428866b0e921d2c135868e8027003409e815d0246000c0a38115035200b4092822d0296004c020cf05030230ec39c402d801a000c0a3811505660a7c09c86e30ade08643c281a9082621bc0398870802725e46ce85b70bf90036001818f001a00b408f8277002500b60068003031e00b451282ab299500b6016800d068e0c74020402d80060034016835113e62b3c4f795f70baa07cc199816a805b00b40068347031e2bd2016c00d00063c244f9402187f6018c82e8399079a12c416a901d087500360068021042a063c016812d042a0106001818f193100b610a8003031e325a010c00d1006000c0c7819500420ba45128a29142e25241f240218042063c0204021800600340c7856d15ea07ea006c00d0012000c0c78021001a00b4004818f17e6011c00185d50bda08dc199961512c100b6004816f00060024023818f0baa17b42fb802d06660b24524402d85ca0af48898b0680272c24090400d8006063c0068013144a28a41f28003145208b450d85f72bed004e0068051129200fc016801300060c4c0c783b1007e0e2c001880308260b8411b8639018e07bc02a8ab9263e508c5ca826880ab00fc001818f16122a6c0598ca8801b000c0c7800d022e08b401f824e801b000c006812080a300b4001805100ba0b8402a405d807e000c0c783b080ab00fc0f780f321860cd2028c22d000658540c78bf90baa0c7a016c0030212067401f85f7045a08ba009c013005901064a4810e8043047c57a81208027000c0c78013002b58547a340138e1a05241168298800f515421781228007000c0d48013002a048c09a8211000e04740b4834d0692057c0ab80210e0e0b3408a81a9026a04f4908814d0eaa01d2010c123002604540c780208047127c2e086b310e6036c0fa83df07510086085815d027a035c0284007800600541088135022a06a40038157180600840d64007800e000c00a8211026a045409181a9002600240c7802302720614020805d013a1bac072814d00162dba020c115083e104c083813d0082049431c8d1d10862e6c87580bd035a0fcc1f881b48047001c0018015022a048c0d480130012063c011809d026206b2011c4bb08261a8c083813d06261e9410c82e10d3a0d6c09281f511ba18e44668701199205344218bc70359001e0838003002a084409a81150246057409e81a90216001c09c841f004601540ab8c0301c9015600980090626063c209835b043202740d69511058d008e03c88da800f042c10881350246057409e8007051e055a003c10b0046048c09e80130012063c003809d00a306b434882c70c5e162c42a82ef0fd900560c78015144a09fc00981a90006005451280510862288c18e8707143e0154242849500d9015650f8ff5007e063c18a8bf919521b242dd4051943e063c1498431144600fc13884bb143e3fd40a0801306621e940c78315143a43ac31c8bf90dd227e47cc84d10b7a114c05a80af01b6017c3454015800600fc009801f0352063c1a88051002a27a44f7805512ea279202ac01300aa01b6908835280ab1994009835102660ba438382cd0eaa4bc410f834e802b063c00980090006007c0288015029e004c1748009003e01440c78003002a0d4402a8707059a00fc0d48331011a0fec0a2806d058d0236001808d1512294c0cf8bc6811b553ca629211288a2f1a00ac75505d21c1c1a88055007e06a404681bf024e0b34074862d002902360d4875505d2)))) (q (q (ReplayFast.packedGroup 6 0x19843178047018a0144179810d1785011e001807f00120cc47d9801f0072132401f87ef0c5e2fe436b961b0af2389416688030eb6056a01cc039003e00fc3f780c7008e012404440c78072007c050c03f0141031654b8a951a6e27a201cc003003e132401b80090662018c01f80e900721fbc712921304ca4d62031c00300fe0f140948033800601fc1e282cd0e2612042d885ab00660c1c181822709ba082c03d83b508b500ce001807f078a12042d88207076a381c22d84ab064222840198010806f000c01f87ef01e20f9a00fc0030fde002400f803700c63ebc01a808880c7000c01b801f0992018c05cc0030fde0902031c003099200dc00f87ef006a0f9a01bc003003e1fbc0048331006e018c050805d017232dc59f828b0eaa02243828ec481731fbc036808881431fbc8338bf880c700dc00f87ef0142096403180888143000c01b801f0fde13bc05c808980e62fe201bc003003e1fbc00484c9006e0f9a035c0030c0601aa01bc0031c0e02f426482cd0e2600dc31787ef1c4a022405040bd8006570419040a18aee1e643e840898fde065a028c9ef13da3f644f34037800608b40db87130992381c3f7833102560ebc2e980ff002215dc01b803900a2156c71288530c560e5c0129547061501460018037059a1f442b1818d0a520f3418d9131296100de3cc8036803f000c004801f00a23ebc01a824680a3000c04085d5001201440b5806ba3fe4b5c298807e80a3000c3f783310e2601fc2bc8481064e0a442d7862b192a081a00fc01f013201440358705004e4b3c0f9406b800600242fd8331013201ac25d88190b6a1fbc401808904b607cc7d989ef122e276c348862f11b238947f98369014217c4321839711da4da40e38c0f03f21ac42c9845d0fda0a4423282850efa070a044c0030132200c83580f709de35041ef8ba280d7000c04490e500423ecc93e936b00d609ec0b283991f4d0266001816b092203dc277905b0aba3142028c0030baa1c4c0db80cb00fe15e424084e8803f007c3f7809900a22fe204cc099003f007c15e40bb827e5aec2bd40b987323c0205ad367000502ce01c82ae815b3d1c5f986d7259e00fa04ec00301a20bea04dd2b9022d01860308048812b4a44001407980060d8421c80f901a2078412991ef0b6211fca7d404599b2000a013c00300da00d2004c045004e047c0e98027008a047c004809b00f202b408b809d040a000c0048045004e047c04d8079015a045c04a809d80061aec04e80aa815b029c08f8705090a1254b538182813b1ba4701409b804e01140b380a5100603a40de8dca80f3000c013804502ce002403c8199012b2fdc0de837880f3000c08f86bb05b5009e00180790fde011400480271f2200ac04a8a3d1572082461685d5053658541998261151217d44f74095800601e402280271f2200ac3f7800915ea2584b0a8f4f0dd203cc50782612c8d009e022802700f200244b0808f80061b5c37486e12522283a03cc04500f21fbc01380951f222584374808f0136280c4ff917713f9026e001800904c2016a04ac045004e01e43f7800912c21b9c37480950136025ca1d808e8137280c8bb89fe812f0e44001409580061fbc0d089fd173e215203cc0450012009c03c8f9112c21b5c04792cf0529023e0018045004e1b9c18c934b1649009e3f78a53004e299a03cc00300121aec14a800912c21b5c9678282808b011403c808f04a2373a047c003008a047c00484c901561ba404781270bda07ba047c003008a002426480ab014a047c1628003008a01e408f8009099202ac374805d0456208a03cc045023e01e409086e11a32011403c8121023e00245f8822b005209da03cc009008a029403c8003023e132405586e9037101e6001811f099202ac162805580aa011a03ac003266e1b0c0f38118808b011414a406180060d747d9960880931c1403681530092085c001806d00921c141ae927d0da6225c23c84f3012e018435e406d80060d7438281dc808f000c1ae8fb30eee1b4c24383c525e20702022c961008a1b5c0049615259e01b402340458006258436b8009099201cc967807500061fbc02240758006258436b8009099201cc96787ef030e0e22023c00312c21b5c3f7800900ea58549678079006a2fcc02386e105f902360668a0e80f3002496782d880eb000c4b086d70fde0024264807300c64b3c0224073850629e437f8a0a80db050c5ba83df00ce19840c4406780060d7403286d300d211648268b7101fe48ac28481e71dcd0196001835d00ca0f24996955b2d25018e001835d09921c140c38f2900922cfc23c84ad05aa38cc35e84ed079a49f4030c7c502c9015e001835d1f661b4c02b805f0232399c145405f8006117c29a80de80af015c145405d800613241ae8fb30da61ddc03484872c0a2cfc145850503ae024c450845880af086c001405580061324014835d1f661ddc05c40518006294c37486e113fa132452b402980060dcc3018d1a803f000c14385fb21ca2782004c0670052007c0288f9100122994528839d14ca4604a804009801206ac04a8dab15110146014800900a22a1c00181ab17e63d1c2fa961b006a27b2028c029001206ac02b8bf3008f000c54483dd0bea00d44f7404581022fca014c1ab0052582a021c8a1047500a600481ab005203045f940418356) (ReplayFast.packedGroup 6 0x79c001404186be000a01ec361000500ee0018017010e586c99a4005807a00140208017008e02ac04d803d000a002400b802702ce00ec8ec8172807b00140048041007a012c36b80b50fde005c05d87310541012e013803d000a02a4001817109224cd2022c003050203e41e284188083000c1bb8044807b000c01e8005027602740208ef3140501060018009002e001409d803b15c20aea01ec003000a002400b813b00762b844b0403b800638cc1404005802e001401a80b1008e021201ac0270c5e002442180b2800b000c01a8017004e06ac0028b7507be090c8358018806b0014154961b002e007c0544005804e00140018017010e00d401d803d0cc2540201ec6db0bda299c51e833f1a7900d67028034800b000c0138017010e12ec0838313018239fcb0e8e5b00e20c344018b751b9a19b41c290ed052e0104002402b835600ac712403b8006005c0438012806b000c00b808703562022015d3590db6067a013c2c70011005e001802700120ee401d87372896050c00b803501020e82013c003007600241dc87372896009c039802b03dd005e001837307720fec5be80ef088606bc11e8395002e0b1c1858159018500ee00180090076512c01e812f00dd00f600180090076512c01a8949019100ee0018009289603c4154403980fa2142015c0030012512c24840259ad6045a00dd6152669004e54486db150d0026004802500562b8401d80390026012c03a801b007a07ba00dc009004a00ac00d8ae080770024012802b002600ea025ca6b06aa283a01dc04704660d5421e4039801200940158ae10076011a015c0130056012c1d58003001200940158077072200e2025c003001200940158077066200e40f394970722556c0e788f301a6012c03d827d01d900e600480250056004c1198357049500ae004802500723e44009820100560cfc51e878506f100e600180130072013409d9615004a014606081ee809b00e40098049809a077a01cc003004a007c48d803f035600e201bc6e1254100be501835913cd009601b802f03e60024009802500a2029c0e68b09254100de001802f004a004c0048037006a012403f8d6b14020d0c519407fa922280a024ca410686283a01bc049005e00940098009066200dc01f805f80be07bc03ac08f2541017e55c8a8d011e381201bc003209632b407b84ef06c6061c1ef803702f901464f98359141d01260098025042600bc02481f3033901260098025042601d40178013049a000c0048331006a412c07b84ef07be00de5ed8d40805f00dc0048025009200bc3f7801300a2017c2008b4c80bf000c0048013004a012401b8051007e07347a782ed1415014600183311f5e3ecc3698051080205ac0e6405180be008201bc025001201240098037042600bc0e6832f0bf644dc4f7404980260144014804904de047a024c025002601240288029007e100a028c013004a0124200805100eb00fc0ce4051800600241988230809308e4001402580260024028802500921fbc03a807f2c2a0cea03fce63000501d610183450495009600180510026050c044961502d601fcaad806524fa009409b81ef00af121c0e58074804b000c03f955b24fa525c028808902d6004cb0a8e07017a020c9c181ef017a004c02b83c507260ebc012407f80a202240b5807e8113000c1c880510026042412585fb033901fe009808880a3000c03f801301e25854045891b00a1022e001801301e2585411785f7033901fe001801301e2585403f803f0116246c0f7408b800601fc01f801301e20226b0a819c80ff000c00980f12c2a026403581ee80db01fc0014051810207ba024c173068a04ca017c0ab06b204ca009c013005e01240d380088093002403c804900da014203cc167067e05ca036c00915c20cc4022405180120b9c15f833f147a022c51d4049801201dc00f8ae0807b49042ed82d706aa280a017c013001200bc01e804782ce0d54055403d8012004c017801b248200ec054803d06aa1ba4533403d93fe49fc501403b80120e9c03c80a10037000c00483a706c60a94835801b081a3a3c49a402f802600bc0c9803b1736040201dc02f0012004c0b383570266047c01d8e7f019d00be01d801300120cc4017803f007a000c017803f0076004c00486bb17f2586c0888007800e0d5c15c89ee805f00ec0098009066200bc02280c100122fe4b0d8e7f000e0d5c028402f800600bc01d801300121aec00f800706ae4a7c4f0402f8076004c0048331005e030401ecbf9008a00f2020c6db0d9206ea01ec03d0db60102017c0030076004c00486bb005e00fc01c800706ae278412a89e88073000c04383e6805f002440180e9003e001c139835713de51f44f0401f805e000a009c003003e047c004801302660d6405584c901621b6c1a28173007609dc5fc40138006007c052811f0012004c08b803902e60d0c05584c903560b4a01cc01f023e029400981170dce06e401c81170bee00340df80190fba06ca01cc117023e00ec1694013800600d4036800301e2419c0dc800301e206ac01a8803001a334421c81bf078e496c0098bd8806f28241ac89ec803f007c01b80390006002401f8faf006a01cc9b24039800600dc00f803f099202e401a961b26c900de00f803f0fde00dc0508061011100de001801f0072132401b803f0012)) (q (ReplayFast.packedGroup 6 0x740018001000a1d54066800d000e04943198585014e06b4330800b027217ac1808599015e117406c80fd046a00040d681a9010a034c59f80a90a0a075c04980428017000400181250c66029c3828e3301961254052845d03e615aa003c007001a06a46e640078002002c0038157035a0a340064007800200143aa92f1001a0454003800f800204d4336858b215204e2003c001035a0034002805d0052052c003811c801b0b1c00081ad001a055c0d48dcb000203d2006c00104460004074800b000a06b402a80a28013000400192130249001e0008005019a057c1a0811503fe0ca2002c00d000a000409a8843083d00160018001000e055c004815f021604540fe88d9001a210c0008115029a08840008003029a04540d58e250006001431f863d0bfa1ce4334895680130004001800d0216003c31788430011003e0008007001a003c0e48843000209d2007c00100060034003815703560104007840500220ebc009812501ce18e471240138002003408a810b0352210c7d3814d001604e436e913d19910036000800702ae06b4006800104cd00360008003035a06ac0ab929f01d1001e0018001000e042c31780091086001c00081150352373400081ad0cc21e54000810b0006001402940098002000c3c1814c800f0b1c0038001035a052c1f7811501d200c2003c0010006001c0928639035600e2003c001035a06a408a800700020454085815f0dbe06ac0d480e9029a002c93180150ad1001e0008085000e002403180e9029a565406440098002042c09c86dd0626041c035816d026a06140114007810a02ec019400580020572001c13d0003001c00080050012000c099811f0dc21ba409080ab011e007c0b38c8d024d000e0038001001a000c009801b01e6005c01387ef000a0c04af080af0171005eb2c80008027000c006800500260e9c1604013800600343f78005002656d4af080010dae02540034013800e00240688005001a07cc4cb8003800e0034001800500b500360038001001a004c00b96150512006a00bc00d0fde001c00080050012007c1d380ad00e5004e00380010dae001400480c500ea020c07b8095003630dc039400d8fde001c00086d7000a0024047801b00e64b3c0308faf0159001e0068001002e001c0158012802f000405886db023d001e00c8017052a000400280068033003400b80012c36419c08480190356000400295e1016e0dea00cc5ff00021b5c0048041001e02d42028011027e15dc7d385610f9a072c06a40178002586c833810903561b5c0028009017a0374036800d01ca15e403d8327007e03bc00480dd017a01c400283fb0116381c75c825f0729000601380010012373c42181bc800300044b08019000600141d3805100ed000e198800501420024038808f00fa3ebc04d91eb29620382000c01712c20cc400c8005001200041d380770096025c05c809901064e3c02b400192c2009c00b8595003200140048803011e3ebc1fd8003001a0004a318f22802f25843f78019000a002400f8faf074e026c3bb92f1067500060008a9a800700140048071011e021404d80d30112038c03f8017004a035c942804d01be000c0a1867c804b01a40378098803f012c38380fb0f4e1ddc04180b2803300d400282770339005e002802f059d00364218008800b00dc00f800d0202006400b800500f20744411809d0bca045a00fc00d004e005c00c800500f203c468c4019801a001400b8079009d001600680170076006401e80a7003e003401d8019007a049c002812101d6009201ec005001a048400b816701b602740558c35022d00ee0068731003206e4002800d024200240638045013a03b408b86610121006600680170356006400f800d000a049c0d5803b03b6093a01dc00d002e00140588e7f139208ba00cc1ab001a005c00c801f808e3d1a00cc00d002e007c043801880032a5c0008a98806f0014084961501d6006e01b808c801b005c002800d007600f402c801b009100f601d800d007e0014024805f0037003401f800501d6006a01dc00d007e1fbc00b803d134e003401f80db007500f6006803f007a0124002809d08050126006803f000a042499a403d8186003401f804b007500360068017007a2b8402487ef01022fca01ec0050012200c01e904b07be210ca324081802e001471382e507d22c942f69112801b0124006800501d6124400d4049801a001406d8081013a03c41128119077e18ac15787310181003600680050091003600b87ef003e003405f40038226000a07ed605000503ee603800281f314dc00140f782c6000a078c171000503be120800281c3038400140ed8832000a075c13b000503960f6800281c7116400140df82ca000a06ec1d90005036e48d800281b3425400140d78da6000a069d1f9000503461b58002810f021c00140cf971e000a066c4c90005032e17f8002819311ec00140c781f2000a062ce67000501ee03d8002818710e400140c1a66e000a05ed561000502ee07880028173525c00140b58782000a059d2a9000502a693e8002814b4d8400140a1996e000a04dcb7d000502668f28002811f3ab4001408b97da000a044cb71000502161ae80028107034c001408181a2000a03fc309000501f6185800280eb0f0c00140718772000a037c1e9000501360f080028097) (q (ReplayFast.packedGroup 3 0x1eac00280010006121439883ff01fa03640678178801b001400081a28013001c00081151f7a00040038003022a002409c80e900173a340a64009800e000408a87850352373400580e9000a000c00083ff0011002e00380010016052c08a878502f2001400081a3090a04540d4829f004217fc1c7815f01f23dac0ff903503e1002e00380050002050c0d181150f0a06a403280d700160034108886e801b001467180668017000400381150f0a00840bc4007800a00040a34005800200340d4801d10860004001800d000e029c092863303ee000400681a9003a000408a8005001a001c008800b001d0046000800d0352) (ReplayFast.packedGroup 2 0x4003800900064d5408a81c91755000e0018007000204540028139001a06b4421800a801b001c00081150f0a06a40048428800b00340018001014e0024092809f24260014000802d000500360038001022a1e14006800902ae025c0af82eb056e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h63 h64 h112 h115 h122 h123 h125 h127 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2956 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z4036,Z911,Z911⟩,Z1565,Z2252⟩,⟨⟨(R u71 Z311 71),Z3308,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4111,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z521,Z3797,Z521,Z521⟩,(R Z1295 u154 154),Z1880,Z2673⟩,⟨⟨(R u7 Z695 7),Z3962,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R Z2063 u112 112),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3076 u188 188),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z4054,Z958,Z958⟩,(R (R Z1613 u64 64) u160 160),(R u125 Z2310 125)⟩,⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2511⟩,⟨⟨Z555,Z3908,Z555,Z555⟩,Z1354,(R u6 Z1925 6),Z2700⟩,⟨⟨Z751,Z3982,Z751,Z751⟩,Z1487,(R Z2143 u170 170),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3148 121) 125),Z161,Z161⟩,⟨Z990,Z4073,Z990,Z990⟩,Z1634,Z2346⟩,⟨⟨Z448,Z3443,Z448,Z448⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z1803,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z577,Z3926,Z577,Z577⟩,Z1383,(R u7 Z1968 7),Z2762⟩,⟨⟨(R u65 Z824 65),Z3998,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R Z2195 u171 171),Z2899⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 Z3193 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4092,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1695,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z480,Z3610,Z480,Z480⟩,(R u57 Z1229 57),Z1836,Z2652⟩,⟨⟨(R u6 Z648 6),Z3946,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,(R u71 Z2004 71),Z2786⟩,⟨⟨Z880,Z4018,Z880,Z880⟩,Z1535,(R u48 Z2229 48),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3003 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4041,Z925,Z925⟩,(R Z1582 u127 127),Z2259⟩,⟨⟨Z315,(R (R Z3315 u112 112) u127 127),Z315,Z315⟩,⟨(R u7 Z1116 7),(R Z4117 u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,(R (R Z1317 u89 89) u122 122),Z1890,Z2687⟩,⟨⟨(R u71 Z714 71),(R Z3968 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,(R u57 Z2074 57),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z967,Z4059,Z967,Z967⟩,Z1617,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1772,Z2560⟩,⟨⟨Z560,Z3912,Z560,Z560⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1941 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z760,Z3986,Z760,Z760⟩,Z1492,Z2161,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z188,Z3158,Z188,Z188⟩,⟨Z998,Z4078,Z998,Z998⟩,Z1638,Z2362⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨Z1202,Z4165,Z1202,Z1202⟩,(R Z1820 u164 164),Z2600⟩,⟨⟨(R Z602 u5 5),Z3930,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1387,(R u7 Z1976 7),Z2767⟩,⟨⟨Z847,(R Z4004 u115 115),Z847,Z847⟩,Z1519,Z2214,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3200,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1704,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z493,Z3635,Z493,Z493⟩,(R u57 Z1235 57),Z1846,Z2656⟩,⟨⟨(R Z656 u142 142),Z3950,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1408,(R u48 Z2019 48),Z2791⟩,⟨⟨Z889,Z4022,Z889,Z889⟩,(R u63 Z1541 63),Z2233,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3013 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u115 115),Z4045,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1586 u127 127),Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4121,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1745,(R u57 Z2490 57)⟩,⟨⟨Z535,Z3900,Z535,Z535⟩,(R Z1321 u122 122),(R u6 Z1912 6),Z2691⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u148 148),Z4064,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1622,(R u48 Z2333 48)⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨Z1172,Z4149,Z1172,Z1172⟩,Z1783,(R Z2565 u178 178)⟩,⟨⟨Z565,Z3916,Z565,Z565⟩,Z1375,(R u70 Z1949 70),Z2753⟩,⟨⟨Z777,Z3990,Z777,Z777⟩,Z1497,(R (R Z2168 u105 105) u122 122),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3179 u61 61) u64 64) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,Z1212,(R Z1825 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z613,Z3934,Z613,Z613⟩,Z1391,(R u71 Z1991 71),Z2776⟩,⟨⟨Z858,Z4008,Z858,Z858⟩,Z1525,(R Z2221 u123 123),Z2908⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4102,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1716,(R u63 Z2398 63)⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,Z1272,Z1850,Z2660⟩,⟨⟨(R u70 Z668 70),Z3954,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,Z2034,Z2796⟩,⟨⟨Z896,Z4027,Z896,Z896⟩,(R u63 Z1549 63),Z2237,(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z4050,Z951,Z951⟩,(R Z1608 u160 160),(R Z2275 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R u57 Z2499 57)⟩,⟨⟨(R Z551 u140 140),Z3904,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1345 u155 155),(R u6 Z1920 6),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,(R Z2138 u170 170),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4068,Z986,Z986⟩,Z1627,(R u48 Z2341 48)⟩,⟨⟨Z434,Z3417,Z434,Z434⟩,⟨Z1184,(R Z4154 u115 115),Z1184,Z1184⟩,(R Z1798 u115 115),Z2583⟩,⟨⟨Z569,Z3920,Z569,Z569⟩,Z1379,Z1958,Z2758⟩,⟨⟨(R u1 Z795 1),Z3994,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,Z2181,Z2892⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 Z3186 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z4087,Z1031,Z1031⟩,(R u65 Z1679 65),(R Z2379 u112 112)⟩,⟨⟨Z472,Z3553,Z472,Z472⟩,(R u57 Z1220 57),Z1831,Z2648⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u71 Z1999 71),Z2782⟩,⟨⟨Z873,Z4012,Z873,Z873⟩,Z1530,Z2225,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R u63 (R Z3237 u61 61) 63) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),(R Z4107 u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2421⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,(R Z1291 u154 154),Z1866,Z2664⟩,⟨⟨(R u70 Z676 70),Z3958,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2049,Z2803⟩,⟨⟨Z902,Z4032,Z902,Z902⟩,Z1555,(R u48 Z2241 48),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u57 Z3000 57) 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z4037,Z913,Z913⟩,Z1566,Z2253⟩,⟨⟨(R u71 Z312 71),(R (R Z3311 u112 112) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4113,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,(R u48 Z2436 48)⟩,⟨⟨Z522,Z3811,Z522,Z522⟩,Z1307,Z1883,Z2684⟩,⟨⟨(R u7 Z703 7),Z3965,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R u57 Z2067 57),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3077 u64 64) u188 188),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4056,Z963,Z963⟩,Z1614,(R u125 Z2312 125)⟩,⟨⟨(R u1 Z382 1),Z3375,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1150 71),(R Z4134 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2541⟩,⟨⟨Z556,Z3909,Z556,Z556⟩,Z1356,(R u70 Z1935 70),Z2707⟩,⟨⟨(R u48 Z752 48),Z3983,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1488,Z2154,(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3149 121) 125),Z163,Z163⟩,⟨Z992,Z4074,Z992,Z992⟩,Z1635,Z2348⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,Z1805,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z578,(R Z3927 u115 115),Z578,Z578⟩,Z1384,(R u7 Z1971 7),Z2764⟩,⟨⟨(R u65 Z830 65),Z4001,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R Z2196 u171 171),Z2900⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 Z3194 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1055 u69 69),Z4093,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1696,(R u48 Z2387 48)⟩,⟨⟨Z481,Z3613,Z481,Z481⟩,(R u57 Z1231 57),Z1837,Z2653⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,Z2005,Z2787⟩,⟨⟨Z882,Z4019,Z882,Z882⟩,(R u63 Z1538 63),(R u48 Z2230 48),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u57 Z3010 57) 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z4042 u115 115),Z926,Z926⟩,(R Z1583 u127 127),Z2263⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z532,Z3866,Z532,Z532⟩,(R (R Z1318 u89 89) u122 122),Z1892,Z2688⟩,⟨⟨(R u71 Z717 71),Z3969,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u57 Z2076 57),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3097,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u148 148),Z4060,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1618,Z2329⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,Z1773,(R Z2562 u178 178)⟩,⟨⟨Z562,Z3913,Z562,Z562⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1944 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z766,Z3987,Z766,Z766⟩,Z1493,(R (R Z2164 u105 105) u122 122),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨Z189,Z3175,Z189,Z189⟩,⟨Z999,Z4079,Z999,Z999⟩,Z1639,Z2363⟩,⟨⟨Z457,Z3501,Z457,Z457⟩,Z1204,(R Z1821 u164 164),Z2601⟩,⟨⟨Z607,Z3931,Z607,Z607⟩,Z1388,(R u7 Z1977 7),Z2768⟩,⟨⟨Z849,Z4005,Z849,Z849⟩,Z1520,(R (R Z2217 u105 105) u123 123),Z2904⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3210 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4098,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,Z1237,Z1847,Z2657⟩,⟨⟨(R u70 Z661 70),Z3951,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R u48 Z2022 48),Z2792⟩,⟨⟨Z892,Z4023,Z892,Z892⟩,(R u63 Z1543 63),(R u48 Z2234 48),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3014 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u115 115),Z4046,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1587,(R Z2271 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R u57 Z2493 57)⟩,⟨⟨Z539,Z3901,Z539,Z539⟩,Z1322,(R u6 Z1914 6),Z2692⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u125 Z1463 125),(R u57 Z2083 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z4065,Z978,Z978⟩,Z1623,Z2335⟩,⟨⟨Z425,Z3388,Z425,Z425⟩,⟨Z1176,Z4150,Z1176,Z1176⟩,(R Z1795 u115 115),(R Z2567 u178 178)⟩,⟨⟨Z566,Z3917,Z566,Z566⟩,Z1376,(R u70 Z1950 70),Z2754⟩,⟨⟨(R Z787 u112 112),Z3991,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1499,(R Z2169 u122 122),Z2886⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3180 u61 61) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,(R Z4084 u115 115),Z1003,Z1003⟩,(R u1 Z1649 1),(R Z2376 u112 112)⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,Z1213,Z1827,(R Z2619 u179 179)⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,Z1392,(R u71 Z1993 71),Z2779⟩,⟨⟨Z860,Z4009,Z860,Z860⟩,Z1526,(R (R Z2222 u105 105) u123 123),Z2909⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1718,(R u63 Z2399 63)⟩,⟨⟨Z506,Z3668,Z506,Z506⟩,Z1274,Z1851,Z2661⟩,⟨⟨(R u70 Z670 70),Z3955,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,Z2038,Z2797⟩,⟨⟨Z897,Z4028,Z897,Z897⟩,(R u63 Z1550 63),Z2238,(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3073 u64 64) u188 188),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4051,Z952,Z952⟩,(R (R Z1609 u64 64) u160 160),Z2276⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,(R u57 Z2502 57)⟩,⟨⟨(R Z552 u140 140),Z3905,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1346 u155 155),(R u6 Z1921 6),(R Z2696 u115 115)⟩,⟨⟨(R u71 Z732 71),Z3979,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,(R Z2139 u170 170),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4070,Z987,Z987⟩,Z1628,(R u48 Z2342 48)⟩,⟨⟨Z437,Z3424,Z437,Z437⟩,⟨Z1186,(R Z4155 u115 115),Z1186,Z1186⟩,Z1799,Z2586⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,Z1380,(R u7 Z1962 7),Z2759⟩,⟨⟨(R u1 Z804 1),Z3995,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,(R Z2191 u171 171),Z2896⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 Z3187 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4088,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),(R Z2381 u112 112)⟩,⟨⟨Z474,Z3582,Z474,Z474⟩,(R u57 Z1223 57),Z1833,Z2649⟩,⟨⟨Z633,Z3943,Z633,Z633⟩,Z1400,(R u71 Z2000 71),Z2783⟩,⟨⟨Z875,Z4015,Z875,Z875⟩,Z1531,Z2226,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3301,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z513,Z3696,Z513,Z513⟩,(R Z1292 u154 154),(R Z1874 u5 5),Z2665⟩,⟨⟨(R u70 Z677 70),Z3959,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R Z2059 u112 112),Z2804⟩,⟨⟨Z903,Z4033,Z903,Z903⟩,Z1561,(R u48 Z2242 48),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3001 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z4038,Z916,Z916⟩,Z1571,Z2257⟩,⟨⟨(R u71 Z313 71),(R (R Z3313 u112 112) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4114,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R u48 Z2439 48)⟩,⟨⟨Z526,Z3817,Z526,Z526⟩,Z1309,Z1884,Z2685⟩,⟨⟨(R u7 Z704 7),Z3966,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1422,(R u57 Z2070 57),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3078 u64 64) u188 188),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z965,(R Z4057 u115 115),Z965,Z965⟩,Z1615,(R u125 Z2316 125)⟩,⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1153 71),Z4135,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2553⟩,⟨⟨Z557,Z3910,Z557,Z557⟩,Z1365,(R u70 Z1938 70),Z2716⟩,⟨⟨(R u48 Z755 48),Z3984,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1490,Z2156,Z2859⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3150 121) 125),Z164,Z164⟩,⟨Z993,Z4075,Z993,Z993⟩,Z1636,Z2360⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,Z1811,(R Z2593 u122 122)⟩,⟨⟨Z579,(R Z3928 u115 115),Z579,Z579⟩,Z1385,(R u7 Z1973 7),Z2765⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4002,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,Z2203,Z2901⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3198,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z4095,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1698,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z484,Z3632,Z484,Z484⟩,(R u57 Z1232 57),Z1839,Z2654⟩,⟨⟨(R u6 Z651 6),Z3948,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,Z2011,Z2788⟩,⟨⟨Z884,Z4020,Z884,Z884⟩,Z1539,Z2231,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 (R u57 Z3011 57) 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4043,Z929,Z929⟩,(R Z1584 u127 127),Z2264⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z533,Z3868,Z533,Z533⟩,(R (R Z1319 u89 89) u122 122),Z1895,Z2689⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2078 57),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3098,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u148 148),Z4061,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1619,(R u48 Z2330 48)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3384,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,(R Z4147 u115 115),Z1163,Z1163⟩,Z1774,(R Z2563 u178 178)⟩,⟨⟨Z563,Z3914,Z563,Z563⟩,(R Z1373 u123 123),(R u70 Z1946 70),(R u125 Z2734 125)⟩,⟨⟨Z768,Z3988,Z768,Z768⟩,Z1494,(R (R Z2166 u105 105) u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨Z190,Z3176,Z190,Z190⟩,⟨Z1000,Z4080,Z1000,Z1000⟩,Z1640,Z2365⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,Z1207,(R Z1823 u164 164),(R Z2615 u179 179)⟩,⟨⟨Z610,Z3932,Z610,Z610⟩,Z1389,(R u7 Z1978 7),Z2770⟩,⟨⟨Z854,Z4006,Z854,Z854⟩,Z1522,(R (R Z2219 u105 105) u123 123),Z2906⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u63 Z3231 63),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4099,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,(R u63 Z2394 63)⟩,⟨⟨Z496,Z3642,Z496,Z496⟩,Z1269,Z1848,Z2658⟩,⟨⟨(R u70 Z664 70),Z3952,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,(R u48 Z2025 48),Z2793⟩,⟨⟨Z894,Z4025,Z894,Z894⟩,(R u63 Z1544 63),(R u48 Z2235 48),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3015 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u115 115),Z4048,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1588,(R Z2272 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4125,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1747,(R u57 Z2496 57)⟩,⟨⟨(R Z549 u140 140),Z3902,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1327,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1475 u89 89),Z2117,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4066,Z981,Z981⟩,Z1624,Z2339⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨Z1178,Z4151,Z1178,Z1178⟩,(R Z1796 u115 115),Z2579⟩,⟨⟨Z567,Z3918,Z567,Z567⟩,Z1377,(R u70 Z1951 70),Z2755⟩,⟨⟨(R Z789 u112 112),Z3992,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1500,Z2170,Z2887⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨Z468,Z3546,Z468,Z468⟩,Z1214,Z1828,(R Z2620 u179 179)⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,Z1393,(R u71 Z1994 71),Z2780⟩,⟨⟨Z863,Z4010,Z863,Z863⟩,Z1528,Z2223,Z2910⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R u63 Z2401 63)⟩,⟨⟨Z507,Z3670,Z507,Z507⟩,Z1281,Z1852,Z2662⟩,⟨⟨(R u70 Z673 70),Z3956,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,Z2040,Z2800⟩,⟨⟨Z898,Z4029,Z898,Z898⟩,(R u63 Z1552 63),Z2239,(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3074 u64 64) u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z953,Z4052,Z953,Z953⟩,(R (R Z1610 u64 64) u160 160),Z2278⟩,⟨⟨(R u1 Z373 1),Z3359,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,(R u57 Z2503 57)⟩,⟨⟨(R Z553 u140 140),Z3906,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1347 u155 155),(R u6 Z1923 6),(R Z2697 u115 115)⟩,⟨⟨Z739,Z3980,Z739,Z739⟩,Z1485,(R Z2140 u170 170),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,(R Z4071 u115 115),Z988,Z988⟩,Z1629,(R u48 Z2343 48)⟩,⟨⟨Z440,Z3425,Z440,Z440⟩,⟨Z1187,(R Z4156 u115 115),Z1187,Z1187⟩,Z1800,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z575,Z3922,Z575,Z575⟩,Z1381,(R u7 Z1965 7),Z2760⟩,⟨⟨(R u1 Z806 1),Z3996,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R Z2193 u171 171),Z2897⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 Z3188 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2382⟩,⟨⟨Z477,Z3585,Z477,Z477⟩,(R u57 Z1225 57),Z1834,Z2650⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,(R u71 Z2002 71),Z2784⟩,⟨⟨Z876,Z4016,Z876,Z876⟩,Z1532,Z2227,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3303,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4109,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z516,Z3756,Z516,Z516⟩,(R Z1293 u154 154),(R Z1875 u5 5),Z2666⟩,⟨⟨(R u70 Z679 70),Z3960,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R Z2061 u112 112),Z2806⟩,⟨⟨Z905,Z4034,Z905,Z905⟩,Z1562,Z2243,(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3002 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z4039,Z919,Z919⟩,Z1572,Z2258⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3314 u112 112) u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4116,Z1105,Z1105⟩,Z1736,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,Z1312,Z1889,Z2686⟩,⟨⟨(R u7 Z706 7),(R Z3967 u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1426,(R u57 Z2072 57),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3095,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z966,Z4058,Z966,Z966⟩,Z1616,(R u125 Z2318 125)⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1769,Z2557⟩,⟨⟨Z558,Z3911,Z558,Z558⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1940 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u48 Z758 48),Z3985,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1491,Z2158,Z2865⟩⟩,⟨⟨⟨Z187,(R (R u125 Z3155 125) u127 127),Z187,Z187⟩,⟨Z995,Z4077,Z995,Z995⟩,Z1637,Z2361⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨Z1200,Z4163,Z1200,Z1200⟩,Z1813,Z2595⟩,⟨⟨Z590,Z3929,Z590,Z590⟩,Z1386,(R u7 Z1974 7),Z2766⟩,⟨⟨Z845,(R Z4003 u115 115),Z845,Z845⟩,Z1518,Z2205,Z2902⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3199,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,(R Z4096 u115 115),Z1057,Z1057⟩,Z1701,(R u48 Z2389 48)⟩,⟨⟨Z490,Z3633,Z490,Z490⟩,(R u57 Z1234 57),Z1841,Z2655⟩,⟨⟨(R u6 Z653 6),Z3949,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,(R u48 Z2016 48),Z2790⟩,⟨⟨Z886,Z4021,Z886,Z886⟩,Z1540,Z2232,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 (R u57 Z3012 57) 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4044,Z935,Z935⟩,(R Z1585 u127 127),Z2265⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4120,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z534,Z3897,Z534,Z534⟩,(R (R Z1320 u89 89) u122 122),(R Z1901 u69 69),Z2690⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2080 57),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u148 148),Z4063,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1620,(R u48 Z2332 48)⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,Z1777,(R Z2564 u178 178)⟩,⟨⟨Z564,Z3915,Z564,Z564⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1947 70),(R Z2749 u113 113)⟩,⟨⟨Z771,Z3989,Z771,Z771⟩,Z1496,(R (R Z2167 u105 105) u122 122),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3178,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4081,Z1001,Z1001⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨Z460,Z3519,Z460,Z460⟩,Z1210,(R Z1824 u164 164),(R Z2616 u179 179)⟩,⟨⟨Z612,Z3933,Z612,Z612⟩,Z1390,(R u71 Z1988 71),Z2771⟩,⟨⟨Z856,Z4007,Z856,Z856⟩,Z1523,(R (R Z2220 u105 105) u123 123),Z2907⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4100,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,(R u63 Z2396 63)⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,Z1270,Z1849,Z2659⟩,⟨⟨(R u70 Z667 70),Z3953,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,(R u48 Z2028 48),Z2794⟩,⟨⟨Z895,(R Z4026 u115 115),Z895,Z895⟩,(R u63 Z1547 63),(R u48 Z2236 48),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u115 115),Z4049,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1590,(R Z2274 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4126 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,(R u57 Z2497 57)⟩,⟨⟨(R Z550 u140 140),Z3903,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1344 u155 155),(R u6 Z1918 6),(R Z2694 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2126,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z4067,Z984,Z984⟩,Z1626,(R u48 Z2340 48)⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨Z1181,(R Z4153 u115 115),Z1181,Z1181⟩,(R Z1797 u115 115),Z2580⟩,⟨⟨Z568,Z3919,Z568,Z568⟩,Z1378,Z1952,Z2757⟩,⟨⟨(R Z790 u112 112),Z3993,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1502,Z2175,Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3184 u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨Z469,Z3550,Z469,Z469⟩,Z1215,Z1830,Z2647⟩,⟨⟨(R Z627 u69 69),Z3940,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R u71 Z1997 71),Z2781⟩,⟨⟨Z872,Z4011,Z872,Z872⟩,Z1529,(R u48 Z2224 48),Z2911⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R u63 Z3236 63) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4106,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2419⟩,⟨⟨Z510,Z3689,Z510,Z510⟩,(R Z1290 u154 154),Z1860,Z2663⟩,⟨⟨(R u70 Z674 70),Z3957,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2043,Z2801⟩,⟨⟨Z900,Z4030,Z900,Z900⟩,(R u63 Z1553 63),(R u48 Z2240 48),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3075 u64 64) u188 188),Z35,Z35⟩,⟨Z957,Z4053,Z957,Z957⟩,(R (R Z1612 u64 64) u160 160),(R u125 Z2305 125)⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,(R u57 Z2505 57)⟩,⟨⟨Z554,Z3907,Z554,Z554⟩,Z1353,(R u6 Z1924 6),(R Z2698 u115 115)⟩,⟨⟨(R u48 Z746 48),Z3981,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1486,(R Z2141 u170 170),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3138 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z4072,Z989,Z989⟩,Z1633,(R u48 Z2345 48)⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,⟨Z1189,Z4158,Z1189,Z1189⟩,Z1801,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z576,Z3925,Z576,Z576⟩,Z1382,(R u7 Z1967 7),Z2761⟩,⟨⟨(R u65 Z821 65),Z3997,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R Z2194 u171 171),Z2898⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 Z3192 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1694,(R u48 Z2383 48)⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,(R u57 Z1226 57),Z1835,Z2651⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R u71 Z2003 71),Z2785⟩,⟨⟨Z878,Z4017,Z878,Z878⟩,Z1534,(R u48 Z2228 48),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3305,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4110,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z519,Z3773,Z519,Z519⟩,(R Z1294 u154 154),Z1879,Z2667⟩,⟨⟨(R u7 Z694 7),Z3961,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,(R Z2062 u112 112),Z2807⟩,⟨⟨Z907,Z4035,Z907,Z907⟩,Z1563,Z2251,(R u57 Z2955 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
