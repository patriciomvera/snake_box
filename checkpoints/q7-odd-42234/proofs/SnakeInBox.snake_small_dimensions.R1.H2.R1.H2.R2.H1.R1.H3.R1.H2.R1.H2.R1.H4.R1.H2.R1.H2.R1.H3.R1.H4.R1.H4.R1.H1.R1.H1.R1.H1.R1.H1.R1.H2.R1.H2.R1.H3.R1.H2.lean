import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2473922 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 130307900137643) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 32439015923739) (lf 1712209)) (node (node (lf 9961593105864873607174) (lf 132507192090831) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 12214255633) (lf 128104447402149) (lf 128104447402149)) (lf 4228341807) (lf 119311441666201)) (node (node (lf 100615985488019) (lf 8389492796) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (lf 5167980613) (lf 6510338127)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 270246767524986900) (lf 131956428636256) (lf 270246767524986900) (lf 270246767524986900)) (lf 8560226109437932765320) (lf 59930162274341))) (node (node (node (lf 172037) (lf 68727060930661) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 15704342533) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026805) (lf 123709085556937)) (node (node (lf 1319057) (lf 508967238280806448) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 423388948615217178)) (node (node (lf 88520954929289) (lf 141304224686273) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 1008928926440472734)) (node (node (lf 6375596059) (lf 3162419) (lf 6375596059) (lf 6375596059)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (lf 129207314784459) (lf 60480052543526))) (node (node (node (lf 1122313) (lf 130307900350637) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 12214255623) (lf 56628540137507) (lf 56628540137507)) (lf 95509714816837451367415836) (lf 6107586579)) (node (node (lf 1220629) (lf 141303419314385) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 117657945423896) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 53332555816989)) (node (node (lf 50029859676187) (lf 3260675) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030849705) (lf 126456722931776) (lf 132503030849705) (lf 132503030849705)) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 53330676293663) (lf 3195211) (lf 53330676293663) (lf 53330676293663)) (lf 35737953542169) (lf 7315497029) (lf 128108608659625))) (node (node (node (lf 9887797121271134814212) (lf 1957999) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084401006900703232156) (lf 47834259308566)) (node (node (lf 30238247673875) (lf 2039989) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 123709890977949)) (node (node (lf 120409073868947) (lf 3244303) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405331) (lf 125358687682646) (lf 3691405331) (lf 3691405331)) (lf 119310502125765) (lf 9445746397716005126304)) (node (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288703129) (lf 6376005711) (lf 136904835670185)))) (node (node (node (node (lf 1204357) (lf 1071986469458493610) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 270248416591036442) (lf 53331750395977)) (node (node (lf 1302663) (lf 131407411994831) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 12885426193) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405495) (lf 136904298930329)) (node (node (lf 6715326495144419672198) (lf 17249050861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (lf 97926681079912863791333380) (lf 6376087631)) (node (node (lf 12684894365) (lf 3326245) (lf 12684894365) (lf 12684894365)) (node (lf 12685058213) (lf 128658162139236) (lf 12685058213) (lf 12685058213)) (lf 1663051) (lf 486444291670442020))) (node (node (node (lf 1220741) (lf 68727060930605) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 2031621) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504349) (lf 8265082710607389065360)) (node (node (lf 1543675923) (lf 132507192107217) (lf 1543675923) (lf 1543675923)) (node (lf 58827026571307) (lf 16107044881) (lf 58827026571307) (lf 58827026571307)) (lf 292768064666533920) (lf 122610379350171)) (node (node (lf 101715094446217) (lf 141303956119745) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 12819112095) (lf 3227961) (lf 12819112095) (lf 12819112095)) (lf 104465954168982) (lf 129207314768067) (lf 131407277777095))) (node (node (node (lf 79791760605864921497911300) (lf 132507057823949) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 12885426183) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472891) (lf 6241689621)) (node (node (lf 29139004497941) (lf 9445818464107210014928) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728417) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 138551351017536) (lf 132504104607917) (lf 132504104607917)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 87045020344130017658339344) (lf 3211601) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11511056563710617518104) (lf 14832738507) (lf 136904835915977))) (node (node (node (lf 1417349) (lf 7584211047) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 16107044871) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 122610110881943)) (node (node (lf 47832447000599) (lf 138555109966004) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 139103322218653)) (node (node (lf 1286173) (lf 3227925) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 16644751446) (lf 1482805) (lf 1482805)) (lf 128107132035271) (lf 7181475939)) (node (node (lf 1335331) (lf 1089543) (lf 1335331) (lf 1335331)) (lf 136901614280857) (lf 7449862223) (lf 9150634525732254580904)))) (node (node (node (node (lf 1335431) (lf 62129722712165) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 103916399583387) (lf 101553310987325458780586000)) (node (node (lf 1695903) (lf 1080995317913600174) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 14362001425) (lf 128105521160357) (lf 128105521160357)) (lf 106115691372703) (lf 1117015867454570648)) (node (node (lf 1253401) (lf 16980484285) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 119858981978166) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 14832607389) (lf 3309863) (lf 14832607389) (lf 14832607389)) (node (lf 31339772796951) (lf 128658296356966) (lf 31339772796951) (lf 31339772796951)) (lf 12175256455500821782594) (lf 15638241477))) (node (node (node (lf 73735) (lf 110016824881924623630434348) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 139271) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738221977645) (lf 712787)) (node (node (lf 1812127763) (lf 132507192074417) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 16912449553) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 6789122479188201341064) (lf 1157563659344150720) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446957) (lf 131953878499386) (lf 62126769446957) (lf 62126769446957)) (lf 98531217785703672605851654) (lf 53332622934048)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (lf 1515577) (lf 5436448843) (lf 130857454854342))) (node (node (node (lf 7379454313395251101828) (lf 139104127590605) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 14362001415) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 50583038361620)) (node (node (lf 83417800140907063963435012) (lf 9445818464106941382832) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064430763) (lf 138548666662936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 6510321693)) (node (node (lf 102815008792731) (lf 3178765) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 125357748158536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1646665) (lf 141302345474257)) (node (node (lf 123705863954589) (lf 3162467) (lf 123705863954589) (lf 123705863954589)) (lf 136901614297269) (lf 15906513101) (lf 132506789388489))) (node (node (node (lf 1679533) (lf 7584210991) (lf 1679533) (lf 1679533)) (node (lf 31339370061861) (lf 16912449543) (lf 31339370061861) (lf 31339370061861)) (lf 35738356244511) (lf 122060287959190)) (node (node (lf 84022336846697872777953286) (lf 16712016089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 1826911)) (node (node (lf 2214830101) (lf 3277079) (lf 2214830101) (lf 2214830101)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (lf 128106595147913) (lf 6913024067)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 136901614182553) (lf 16040730831) (lf 59930565173291)))) (node (node (node (node (lf 1597603) (lf 59930565189709) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844155546) (lf 132505178595533)) (node (node (lf 270353) (lf 62129856946225) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 15033171985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299327646) (lf 52233044189211)) (node (node (lf 252215324504653832) (lf 141304224751857) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 1026932878448541828) (lf 123710025162911)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (node (lf 252231819058266134) (lf 131957099724906) (lf 252231819058266134) (lf 252231819058266134)) (lf 120410416455883) (lf 130307497435301))) (node (node (node (lf 1122439) (lf 139104396091627) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 11274616839) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 6107619411)) (node (node (lf 10134659219) (lf 132507057856721) (lf 10134659219) (lf 10134659219)) (node (lf 10994736881380318609451) (lf 100065759117336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691323553) (lf 122060489179290)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318524526761) (lf 117660629778496) (lf 97318524526761) (lf 97318524526761)) (lf 118211393167559) (lf 123710025212121)) (node (node (lf 8191210140627843104918) (lf 3162439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953558569) (lf 5436448837) (lf 130857387475110))) (node (node (node (lf 368645) (lf 8855504637150434525356) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 15033171975) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 52232641470487)) (node (node (lf 702645114753925252) (lf 679987) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4094009387) (lf 105564391079976) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 8389369885)) (node (node (lf 120409073885339) (lf 3293453) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557187619) (lf 16644636744) (lf 3557187619) (lf 3557187619)) (lf 40136872591368) (lf 141302345375905)) (node (node (lf 106113677893785) (lf 3178861) (lf 106113677893785) (lf 106113677893785)) (lf 101717107875993) (lf 8707854109071898132676) (lf 128108474212521))) (node (node (node (lf 647185) (lf 7449960495) (lf 647185) (lf 647185)) (node (lf 252224121671548936) (lf 11274616849) (lf 252224121671548936) (lf 252224121671548936)) (lf 4362592311) (lf 123709622509769)) (node (node (lf 118207768879251) (lf 1153058409375531192) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 55530236715075) (lf 53332690034719)) (node (node (lf 6241361941) (lf 3277083) (lf 6241361941) (lf 6241361941)) (node (lf 33538930286613) (lf 138553095848026) (lf 33538930286613) (lf 33538930286613)) (lf 128107668971721) (lf 106993846205060452603936802)) (node (node (lf 6644129827) (lf 12080021509) (lf 6644129827) (lf 6644129827)) (lf 9150449853405299277976) (lf 14966972615) (lf 486447590205374506))))) (node (node (node (node (node (lf 548883) (lf 131407411765419) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 12483338298) (lf 93469629776035) (lf 93469629776035)) (lf 279256166205636650) (lf 53331750412361)) (node (node (lf 1302673) (lf 132507192090799) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 12215001142) (lf 101716705222823) (lf 101716705222823)) (lf 4228341791) (lf 136903762043033)) (node (node (lf 118208171532435) (lf 8389361724) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 6510338079)) (node (node (lf 12684861595) (lf 3195173) (lf 12684861595) (lf 12684861595)) (node (lf 252230719546621972) (lf 16644833376) (lf 252230719546621972) (lf 252230719546621972)) (lf 8560262138234951729288) (lf 59380406698052))) (node (node (node (lf 303109) (lf 62129722662989) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026797) (lf 132505178579145)) (node (node (lf 1450129) (lf 62129789599792) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738222010401) (lf 414381199000682522)) (node (node (lf 101715631349911) (lf 141304224555201) (lf 101715631349911) (lf 101715631349911)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834058006599) (lf 1004422578034032798)) (node (node (lf 6375596055) (lf 3227955) (lf 6375596055) (lf 6375596055)) (node (lf 101717107859607) (lf 16913465468) (lf 101717107859607) (lf 101717107859607)) (lf 120410416439491) (lf 56631426072614))) (node (node (node (lf 40134926082057) (lf 139104127639757) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 12214919222) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187765) (lf 6241804357)) (node (node (lf 29138736029715) (lf 141303419314353) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 6241869901)) (node (node (lf 50031738724379) (lf 3293443) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607919) (lf 128655746220096) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 53328528777241) (lf 3244363) (lf 53328528777241) (lf 53328528777241)) (lf 31339638497305) (lf 7315628109) (lf 136905372803303))) (node (node (node (lf 1286289) (lf 62129856929895) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 15436144742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808194401697964) (lf 51682885550102)) (node (node (lf 47830433718291) (lf 2072805) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009381) (lf 125355600674856) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 837756402579759250) (lf 3260687) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 9445746397715736690848)) (node (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136902151184565) (lf 5302214727) (lf 9150666052579048063176)))) (node (node (node (node (lf 1335429) (lf 129758144315562) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 279255615845777434) (lf 62127843418185)) (node (node (lf 1433735) (lf 131407411994799) (lf 1433735) (lf 1433735)) (node (lf 128104447402121) (lf 12886089792) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 136903761928345)) (node (node (lf 7895918115861830975622) (lf 17249050845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243495) (lf 105565330604086) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 6376087583)) (node (node (lf 14832378013) (lf 3162407) (lf 14832378013) (lf 14832378013)) (node (lf 12148056213) (lf 131956697071716) (lf 12148056213) (lf 12148056213)) (lf 58829979623499) (lf 59380406452260))) (node (node (node (lf 1351813) (lf 68726792429645) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 2031749) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570860085) (lf 8855378520966094717072)) (node (node (lf 1812111379) (lf 132507192107185) (lf 1812111379) (lf 1812111379)) (node (lf 32438613270563) (lf 16107315312) (lf 32438613270563) (lf 32438613270563)) (lf 292768064398032928) (lf 121510733373595)) (node (node (lf 119309428007061) (lf 141303419248833) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 14966595743) (lf 3277113) (lf 14966595743) (lf 14966595743)) (lf 101167352037526) (lf 981897982156300482) (lf 131407277777063))) (node (node (node (lf 110512261243017) (lf 132507057823917) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 12886007872) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 6174687300)) (node (node (lf 1946361877) (lf 9445818464107210014896) (lf 1946361877) (lf 1946361877)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 106115288670369) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 117661166649416) (lf 132504104607913) (lf 132504104607913)) (lf 8486466154191170060422) (lf 123709890961617)) (node (node (lf 87046200935750735069642768) (lf 3342673) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288719541) (lf 15906480331) (lf 136904835915945))) (node (node (node (lf 1679493) (lf 62129856897103) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 16107233392) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 119311441649815)) (node (node (lf 47830836371475) (lf 17249018089) (lf 47830836371475) (lf 47830836371475)) (node (lf 11611234469) (lf 16644374568) (lf 11611234469) (lf 11611234469)) (lf 3615931174303144902723) (lf 1008927827197264028)) (node (node (lf 1946378261) (lf 3277077) (lf 1946378261) (lf 1946378261)) (node (lf 33538930286643) (lf 138552827412566) (lf 33538930286643) (lf 33538930286643)) (lf 114912455614601) (lf 6778806339)) (node (node (lf 2617548835) (lf 1106053) (lf 2617548835) (lf 2617548835)) (lf 106115288604825) (lf 14027448523) (lf 9150666052578913616040)))) (node (node (node (node (lf 1597575) (lf 68727060930667) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 105015911211163) (lf 101553901283135817486237712)) (node (node (lf 1695919) (lf 1080995317645164718) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 14362484822) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309487) (lf 1117012018962432152)) (node (node (lf 18143619768341) (lf 16980353213) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 123157516910646) (lf 12819243183) (lf 12819243183)) (lf 918844288368394372) (lf 123710025195727)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772698647) (lf 131956831289446) (lf 31339772698647) (lf 31339772698647)) (lf 12175328513094859710530) (lf 15638241445))) (node (node (node (lf 188423) (lf 110016824868412175078228012) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 745555)) (node (node (lf 3422740499) (lf 141303419363537) (lf 3422740499) (lf 3422740499)) (node (lf 58827831861283) (lf 16912621692) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 122060556427418)) (node (node (lf 7969714099905612644488) (lf 1157563658807279808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62126769446953) (lf 16644522042) (lf 62126769446953) (lf 62126769446953)) (lf 113812943986883) (lf 436900847076114464)) (node (node (lf 12819095703) (lf 3178821) (lf 12819095703) (lf 12819095703)) (lf 35737953558581) (lf 5167996997) (lf 130857454854310))) (node (node (node (lf 237585) (lf 139104127590573) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138605) (lf 6174572564)) (node (node (lf 86321931657363) (lf 9445818463007429755056) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 68725987057741)) (node (node (lf 120407194837147) (lf 3195149) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827363070096) (lf 126457259802696) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 44535120453701) (lf 123709890896033)) (node (node (lf 106113677910169) (lf 3228003) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719529) (lf 14832738501) (lf 132506789388457))) (node (node (node (lf 918828892453732484) (lf 7449960551) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833158153) (lf 16912539772) (lf 31338833158153) (lf 31338833158153)) (lf 4362592315) (lf 118761685827734)) (node (node (lf 84023517438318590189256710) (lf 16712016057) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685025453) (lf 105565196386356) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 4093911069) (lf 3162395) (lf 4093911069) (lf 4093911069)) (node (lf 33538661834773) (lf 128657491050586) (lf 33538661834773) (lf 33538661834773)) (lf 128107132035269) (lf 6913024035)) (node (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 7084382990303170461848) (lf 13893198023) (lf 495455339820105802)))) (node (node (node (node (lf 873787397950718084) (lf 59930565189677) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 103366643761306) (lf 123709085573321)) (node (node (lf 401425) (lf 62129789829200) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 15033573472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 51133398278171)) (node (node (lf 252219172996677640) (lf 141304224751841) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 1026932878649892996) (lf 122610245099727)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (node (lf 279253966913847318) (lf 16644915306) (lf 279253966913847318) (lf 279253966913847318)) (lf 129206509478091) (lf 1062977070777794724))) (node (node (node (lf 1237127) (lf 132507057873101) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 11275395112) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 5839151171)) (node (node (lf 10403094675) (lf 132507057856689) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 1810525)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783085) (lf 119859653066816) (lf 106114751783085) (lf 106114751783085)) (lf 127007486189767) (lf 123710025212113)) (node (node (lf 1318945) (lf 3211591) (lf 1318945) (lf 1318945)) (lf 35737953558553) (lf 6241787981) (lf 132506789404901))) (node (node (node (lf 630789) (lf 9298240007368015970476) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 15033491552) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472861) (lf 51682885648454)) (node (node (lf 810733704834072708) (lf 6577340466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 105181121531399715726917660)) (node (node (lf 102815008776339) (lf 3326221) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187603) (lf 138551887888456) (lf 3557187603) (lf 3557187603)) (lf 43985364631560) (lf 9445746397716005191888)) (node (node (lf 123705863938201) (lf 3309933) (lf 123705863938201) (lf 123705863938201)) (lf 136901614297257) (lf 1695823) (lf 136905372803273))) (node (node (node (lf 385055) (lf 7449927759) (lf 385055) (lf 385055)) (node (lf 252227970163572744) (lf 11275477032) (lf 252227970163572744) (lf 252227970163572744)) (lf 4362592303) (lf 136904298930391)) (node (node (lf 100615985504407) (lf 2072701) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (lf 5167947843) (lf 53332690001999)) (node (node (lf 6241624093) (lf 3178785) (lf 6241624093) (lf 6241624093)) (node (lf 31339638464533) (lf 125359358771296) (lf 31339638464533) (lf 31339638464533)) (lf 128107132035209) (lf 1876069)) (node (node (lf 3615787041520735256611) (lf 12080685108) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1531963) (lf 16040714439) (lf 495454789460115498))))) (node (node (node (node (node (lf 548899) (lf 130857723322570) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 12885426181) (lf 1351717) (lf 1351717)) (lf 279256166205636634) (lf 62127843434569)) (node (node (lf 1433745) (lf 132507192058063) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 12482723857) (lf 97318121824393) (lf 97318121824393)) (lf 4228309039) (lf 136904298930377)) (node (node (lf 118209782145171) (lf 68726725247036) (lf 118209782145171) (lf 118209782145171)) (node (lf 3154468903) (lf 16644472884) (lf 3154468903) (lf 3154468903)) (lf 6778593349) (lf 6376087639)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 270245118056103956) (lf 138553498501216) (lf 270245118056103956) (lf 270245118056103956)) (lf 8560262142083443769480) (lf 59380406698020))) (node (node (node (lf 565253) (lf 62129722662957) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 16107044869) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 132506252353741)) (node (node (lf 1712273) (lf 62129655382064) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 423388398255423514)) (node (node (lf 119307817394327) (lf 141303956250849) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 1843297)) (node (node (lf 10805829787) (lf 3277107) (lf 10805829787) (lf 10805829787)) (lf 105015642742935) (lf 129206509461699) (lf 60480052314150))) (node (node (node (lf 79790579942186610048679940) (lf 139104127639725) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 12482723847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187757) (lf 6241804309)) (node (node (lf 1677893651) (lf 132506789224625) (lf 1677893651) (lf 1677893651)) (node (lf 102816082649251) (lf 123155503644696) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 8389369947)) (node (node (lf 32437673615379) (lf 3326211) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751766697) (lf 131954281152576) (lf 106114751766697) (lf 106114751766697)) (lf 127008023109831) (lf 141302345490641)) (node (node (lf 53330676293661) (lf 3342667) (lf 53330676293661) (lf 53330676293661)) (lf 35737953443865) (lf 14027432139) (lf 132506789404873))) (node (node (node (lf 1679505) (lf 7584211051) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 15704342535) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9298023808194401697948) (lf 423386199232135190)) (node (node (lf 30238650343447) (lf 2072757) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315234853) (lf 126455112319016) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 981871590655615122) (lf 3293455) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 110514274869385) (lf 9445746396616225063072)) (node (node (lf 8265006124671624773776) (lf 3219847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 101716973658265) (lf 6375989323) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597573) (lf 130857655943338) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 105016045559979) (lf 62128917192781)) (node (node (lf 1695879) (lf 1080995317913796814) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 13422362641) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405471) (lf 1117015867454570696)) (node (node (lf 7896026205551489900678) (lf 17249050813) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4058562945784431853606) (lf 109963377180726) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 125907571876035) (lf 6376054863)) (node (node (lf 12684861589) (lf 3211559) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 16644866148) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979639883) (lf 15906709733))) (node (node (node (lf 1613957) (lf 68726792429613) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 16912449541) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570860077) (lf 8855446076609906966672)) (node (node (lf 3422724115) (lf 141303419363561) (lf 3422724115) (lf 3422724115)) (node (lf 58827831877675) (lf 2031633) (lf 58827831877675) (lf 58827831877675)) (lf 292766964886405152) (lf 122610245001371)) (node (node (lf 101715631349897) (lf 1157563659344281824) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446959) (lf 126456320278586) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (lf 855785096552431766) (lf 1053955576194228418) (lf 128108608413863))) (node (node (node (lf 6198790635083801870468) (lf 139104396091597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 13422362631) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 6174687252)) (node (node (lf 3556974613) (lf 8892402629997261095088) (lf 3556974613) (lf 3556974613)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 6510321741)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 119860189937736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486466157489772093574) (lf 141302345474265)) (node (node (lf 87046201075363972919820304) (lf 3342685) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 101717107974313) (lf 14027432133) (lf 128108608430249))) (node (node (node (lf 1417373) (lf 62129856897071) (lf 1417373) (lf 1417373)) (node (lf 31338833174565) (lf 2031623) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244535) (lf 122609976533143)) (node (node (lf 47832446984211) (lf 17249018073) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 1135028616763637916)) (node (node (lf 4093878299) (lf 3211543) (lf 4093878299) (lf 4093878299)) (node (lf 31339638579237) (lf 123159932829786) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906183) (lf 6778806307)) (node (node (lf 2885984291) (lf 1187845) (lf 2885984291) (lf 2885984291)) (lf 136902151184553) (lf 14027448519) (lf 1925227)))) (node (node (node (node (lf 1335443) (lf 62129722712109) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104466222637226) (lf 114912858317001)) (node (node (lf 927837191354318982) (lf 1076488969238724782) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521225897) (lf 14630469649) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309471) (lf 1117015867454455960)) (node (node (lf 31337759301653) (lf 1153060608667254972) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 279253966913945638) (lf 16644882534) (lf 279253966913945638) (lf 279253966913945638)) (lf 12175328519692063703115) (lf 128108474179749))) (node (node (node (lf 319495) (lf 110016824881924623227781164) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 10200743943) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311925) (lf 680003)) (node (node (lf 3422773267) (lf 141303419363505) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 7969822190145161576596) (lf 1157561459784024256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91880723694654925561987088) (lf 138550948364346) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118210990497987) (lf 53332622835744)) (node (node (lf 14966579351) (lf 3227973) (lf 14966579351) (lf 14966579351)) (lf 31339772813353) (lf 6241755211) (lf 1071984270166769830))) (node (node (node (lf 368657) (lf 9298240007368016167116) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 14630469639) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138589) (lf 1761367)) (node (node (lf 99516071190675) (lf 811091) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 100066832859176) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 68725987057693)) (node (node (lf 102814874558611) (lf 3244301) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421747) (lf 128656283091016) (lf 3691421747) (lf 3691421747)) (lf 44535120437257) (lf 141302345474209)) (node (node (lf 123705863954585) (lf 3309923) (lf 123705863954585) (lf 123705863954585)) (lf 106115288719513) (lf 15906480325) (lf 136904835899593))) (node (node (node (lf 253969) (lf 61030076833871) (lf 253969) (lf 253969)) (node (lf 252227970163589156) (lf 10200743953) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356211759) (lf 999917878962077846)) (node (node (lf 87421443301523) (lf 16711884985) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906250925) (lf 109963242962996) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 53332690034767)) (node (node (lf 6241394717) (lf 3195163) (lf 6241394717) (lf 6241394717)) (node (lf 29140480991253) (lf 131956025983066) (lf 29140480991253) (lf 29140480991253)) (lf 128107668906181) (lf 7181459523)) (node (node (lf 6644097059) (lf 10201636888) (lf 6644097059) (lf 6644097059)) (lf 9150449853405433594024) (lf 14966972619) (lf 495455339820105770)))) (node (node (node (node (lf 1089541) (lf 68726792478797) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 15435874309) (lf 125905424130211) (lf 125905424130211)) (lf 104466155389082) (lf 132505178595529)) (node (node (lf 663569) (lf 62129789829168) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144030826654) (lf 423388948615282762)) (node (node (lf 88520954929301) (lf 141304224751809) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226791) (lf 16644489270) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 122610245099679)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 279253416822489110) (lf 138554169589866) (lf 279253416822489110) (lf 279253416822489110)) (lf 120410282221763) (lf 1892455))) (node (node (node (lf 1368199) (lf 132507057873069) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 12080021511) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 5839151123)) (node (node (lf 10403111059) (lf 141303419347153) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 105563317338136) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 6510321755)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 123158187999296) (lf 132503030849709) (lf 132503030849709)) (lf 127008023060679) (lf 141302345490653)) (node (node (lf 35736342749209) (lf 3342663) (lf 35736342749209) (lf 35736342749209)) (lf 31339772715033) (lf 7315529805) (lf 136904835916005))) (node (node (node (lf 368669) (lf 9298226494919463764140) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 15301640199) (lf 127005875364007) (lf 127005875364007)) (lf 139100905971885) (lf 423386199232135190)) (node (node (lf 810733705035423876) (lf 2072825) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3288703013) (lf 117659019165736) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 120407194820755) (lf 3162383) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (lf 43985364615176) (lf 8302034753247350751392)) (node (node (lf 123708011454621) (lf 3342701) (lf 123708011454621) (lf 123708011454621)) (lf 136901614297241) (lf 5436465227) (lf 136905372803241))) (node (node (node (lf 647199) (lf 7449927727) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 12080021521) (lf 97318121824421) (lf 97318121824421)) (lf 4362592287) (lf 123709622509721)) (node (node (lf 118208171548823) (lf 68726792364093) (lf 118208171548823) (lf 118208171548823)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 6510338135)) (node (node (lf 3394471143134332141588) (lf 3211553) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 33538661720085) (lf 126458870415456) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 11208532131) (lf 12214255621) (lf 11208532131) (lf 11208532131)) (lf 33539064487979) (lf 16040845519) (lf 131407546245323))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130857723322538) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 12885991488) (lf 29139809902627) (lf 29139809902627)) (lf 279256166205571098) (lf 62128917192783)) (node (node (lf 1695889) (lf 132507192058031) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 12483436602) (lf 128104984289447) (lf 128104984289447)) (lf 4228309023) (lf 123709622395033)) (node (node (lf 118209782210711) (lf 68726725247036) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 6778626117) (lf 52232909938719)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 270246767524872212) (lf 126459138850916) (lf 270246767524872212) (lf 270246767524872212)) (lf 8560262142083443753096) (lf 55531914428452))) (node (node (node (lf 1122437) (lf 68727060930637) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 16107217008) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 132506252353737)) (node (node (lf 1204243) (lf 141303419363565) (lf 1204243) (lf 1204243)) (node (lf 32438747504683) (lf 15704662122) (lf 32438747504683) (lf 32438747504683)) (lf 292768064666533936) (lf 122610379350219)) (node (node (lf 101715094462601) (lf 141303956250817) (lf 101715094462601) (lf 101715094462601)) (node (lf 62125695688749) (lf 119859250413626) (lf 62125695688749) (lf 62125695688749)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 10805829783) (lf 3211577) (lf 10805829783) (lf 10805829783)) (lf 104465954168998) (lf 129207314800843) (lf 495452590436827174))) (node (node (node (lf 79791760533807327459983364) (lf 139104396091621) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 12483354682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187741) (lf 5570600981)) (node (node (lf 3556941843) (lf 141303419117745) (lf 3556941843) (lf 3556941843)) (node (lf 129204361715875) (lf 125354526933016) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728433) (lf 6241869853)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 16644571200) (lf 132503030833321) (lf 132503030833321)) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 53330676293657) (lf 3178833) (lf 53330676293657) (lf 53330676293657)) (lf 11511056563710617616408) (lf 13758980293) (lf 132506789404841))) (node (node (node (lf 1286277) (lf 62129856929839) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 15704580202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298010295745849426076) (lf 122610110881991)) (node (node (lf 47830836387863) (lf 1876149) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 139103322218701)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 92484965266054652776169490) (lf 131955757547606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 119311039013063) (lf 6913040483)) (node (node (lf 8265006124671624741008) (lf 1105925) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 136901614280873) (lf 6375989319) (lf 8855486620552901755048)))) (node (node (node (node (lf 1204359) (lf 1941613) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 105016045559963) (lf 62128917192777)) (node (node (lf 1433759) (lf 1080995317913796782) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 13422960712) (lf 101716168319113) (lf 101716168319113)) (lf 106115691372719) (lf 1008925627905540248)) (node (node (lf 7896026205551422750854) (lf 16980484317) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 6376054815)) (node (node (lf 14832345237) (lf 3227943) (lf 14832345237) (lf 14832345237)) (node (lf 1499191) (lf 138553766936676) (lf 1499191) (lf 1499191)) (lf 58829979607107) (lf 130307766132933))) (node (node (node (lf 1105927) (lf 110016382146554406048989228) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723570860061) (lf 8855446076609906933904)) (node (node (lf 5570207763) (lf 132507192074449) (lf 5570207763) (lf 5570207763)) (node (lf 32438747488291) (lf 2031761) (lf 32438747488291) (lf 32438747488291)) (lf 106115691421881) (lf 122060556427466)) (node (node (lf 119309428072601) (lf 1157563659344281792) (lf 119309428072601) (lf 119309428072601)) (node (lf 62125695672361) (lf 128655343566906) (lf 62125695672361) (lf 62125695672361)) (lf 98530627489893313900199942) (lf 53332622934096)) (node (node (lf 12819095707) (lf 3309885) (lf 12819095707) (lf 12819095707)) (lf 104465886920854) (lf 1679437) (lf 131407143297191))) (node (node (node (lf 7379382255801213173892) (lf 139104396091565) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 13422878792) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 5503483924)) (node (node (lf 3557007381) (lf 9445818464107209818288) (lf 3557007381) (lf 3557007381)) (node (lf 1053937981860438178) (lf 16644243480) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 8389402717)) (node (node (lf 87421711769747) (lf 3293449) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855234388183685070992) (lf 123158724870216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466157489704943750) (lf 123709890961569)) (node (node (lf 88521357631641) (lf 3318163) (lf 88521357631641) (lf 88521357631641)) (lf 101717107974297) (lf 14832771277) (lf 136905372803301))) (node (node (node (lf 1679517) (lf 7584211023) (lf 1679517) (lf 1679517)) (node (lf 31339370061863) (lf 2031751) (lf 31339370061863) (lf 31339370061863)) (lf 35738356244527) (lf 122060287959238)) (node (node (lf 47832447049751) (lf 17249018041) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218155) (lf 100067638165556) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 1135030266232406172)) (node (node (lf 6241361947) (lf 3227927) (lf 6241361947) (lf 6241361947)) (node (lf 31339638579221) (lf 125358956118106) (lf 31339638579221) (lf 31339638579221)) (lf 119310502125705) (lf 7181492323)) (node (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 136902151184537) (lf 14966989007) (lf 59930565173323)))) (node (node (node (node (lf 1597587) (lf 68726792478821) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 104466222637210) (lf 123709085573325)) (node (node (lf 139273) (lf 1974385) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 14630920282) (lf 128104984289417) (lf 128104984289417)) (lf 864796144299327662) (lf 1794139)) (node (node (lf 252219172996694036) (lf 7449862207) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 1026930679425286276) (lf 123710025162959)) (node (node (lf 2214846491) (lf 3244331) (lf 2214846491) (lf 2214846491)) (node (lf 279253966913945622) (lf 138553901154406) (lf 279253966913945622) (lf 279253966913945622)) (lf 113813212455107) (lf 15906676901))) (node (node (node (lf 581639) (lf 132507057873125) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 10201653272) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 679955)) (node (node (lf 5570256915) (lf 141303419347177) (lf 5570256915) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 120960977551514)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 91882494582086001678942224) (lf 109964048269376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007083520195) (lf 53332488618016)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (lf 31339772813337) (lf 7315497035) (lf 127558852591782))) (node (node (node (lf 630801) (lf 9298240007368016167084) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 14630838362) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472885) (lf 52232641470535)) (node (node (lf 99516339658901) (lf 811059) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 8389369933)) (node (node (lf 120407060603027) (lf 3260685) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 43985364631620) (lf 123709622460577)) (node (node (lf 123708011454623) (lf 3342691) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184567) (lf 15906611405) (lf 136904835899561))) (node (node (node (lf 385041) (lf 7449960527) (lf 385041) (lf 385041)) (node (lf 216195324652584968) (lf 10201735192) (lf 216195324652584968) (lf 216195324652584968)) (lf 35738356211743) (lf 122060220711062)) (node (node (lf 100615582834835) (lf 141303956185273) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 4899512387) (lf 6510338139)) (node (node (lf 4093878293) (lf 3244315) (lf 4093878293) (lf 4093878293)) (node (lf 33538930286629) (lf 16644784218) (lf 33538930286629) (lf 33538930286629)) (lf 128106595131529) (lf 7181459491)) (node (node (lf 3422904355) (lf 11275378728) (lf 3422904355) (lf 3422904355)) (lf 9150418326558640242840) (lf 16040714443) (lf 495455339819909162)))) (node (node (node (node (lf 73733) (lf 68726792478765) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 1548349) (lf 132506252353743)) (node (node (lf 1187977) (lf 508967238280806448) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 860289795624386718) (lf 423388948615282714)) (node (node (lf 119307280507029) (lf 141304224686305) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 1008928926708908190)) (node (node (lf 4228112411) (lf 3309873) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091751) (lf 16644964464) (lf 105015777091751) (lf 105015777091751)) (lf 129206375243971) (lf 60480052543558))) (node (node (node (lf 1630343) (lf 130307900350669) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 12080701492) (lf 56628003266595) (lf 56628003266595)) (lf 95507501207548606221221916) (lf 6107586627)) (node (node (lf 84672462880915) (lf 132507057660081) (lf 84672462880915) (lf 84672462880915)) (node (lf 102815948431523) (lf 109961363914776) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 68725987057755)) (node (node (lf 32437673631771) (lf 3227907) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 125357211287616) (lf 106114751783081) (lf 106114751783081)) (lf 118211393151171) (lf 123710025212065)) (node (node (lf 53328528793625) (lf 3162443) (lf 53328528793625) (lf 53328528793625)) (lf 35737953542185) (lf 6241755205) (lf 128108608659657))) (node (node (node (lf 630829) (lf 9298240007367613317292) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 15301927012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100905971869) (lf 51682885648406)) (node (node (lf 1237015) (lf 2040037) (lf 1237015) (lf 1237015)) (node (lf 4094042157) (lf 119858042454056) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 120409073901723) (lf 3211535) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405347) (lf 123159664394326) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (lf 106115288703145) (lf 5436465223) (lf 132506789159081))) (node (node (node (lf 647215) (lf 132507192090855) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 12080783412) (lf 101716168335525) (lf 101716168335525)) (lf 4228341815) (lf 136903762043081)) (node (node (lf 118209782161559) (lf 8389492828) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 6778560579) (lf 53332690001951)) (node (node (lf 10805813403) (lf 3277089) (lf 10805813403) (lf 10805813403)) (node (lf 270246767524986916) (lf 128657893703776) (lf 270246767524986916) (lf 270246767524986916)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 11476967587) (lf 12214902838) (lf 11476967587) (lf 11476967587)) (lf 33539064487963) (lf 8781650092566125297862) (lf 131407546245291))))))
set_option maxRecDepth 524288 in
private def p2473922 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19403186ef0e221bb239cc08701061c8439c8d409a8b18c466b4d41955e2a4c04f8d410142351409c8a770d76351a6a4c41f120535166a08a930d76028404f83b111c229fc6a38a7702660fc41f780c114f635145454d4791c2337453f4d4591ba237c5598a9f086a08441c34d418de235026a1c8e1155d350606f8a931a7f18c432f4d3d81d2197a69dc585151d34e6199889c9a6f14143254d358c62192a699c0a3013e0f6c6624d318ed220443c24d2f8dfa1cba696c6310c9925460308591137e2542695c25b0f7134a612d87b69a4f16b43574d258b5a1ae2691c5ad0d6d348623c83949a3f0d741cb4d1d84d6227268dc60f113534661e584d88a07140c3c14d17902e241a68ac0e91a2711b41cb4d118d9e23fa687c6d11a1b18d431b8bc29a171da440c85070f05342640b89009a0f0d7446d4d0590c21ec2681c7691a0320443c14cff800e263449dc9e5127533f630788651135257e4af808099f703a43304cf986aa0e5a67bc7fb0fea16dc2c84cf581920e02679c0cd18a133c643987a099df10842544cd199a233b646e8aae99d720446674ce98f9a1ec2673c255075d33964a8806099c708446014cd199a2338646f8aae99a3334454d8ab30d9e2a9c54f8cdf902e23fa66ec63119b703343264cd986b624da668cab3154e2abc46f8cd09273205c6674937927224da66bc5270cb5335621a890299a703341c04cd1953e1a1440b8769151e333e2828782999b0ab4159869f0d3a050c0a4858f0b162f0a4dfc9e3137d119627785c70a31118e232806d08c5332e3b38769172a21fc5cd4cc987060e141d8841f09b131fe3128c7e998f0f4c662c255054130c622d8c309987221c12c87b299830f4c1d34cbf83ba1ba43af4c418a8a310265ec5d700e61ba442e4cbb8ba6144a65cc54319721ec433b8887110a041c04a4cb98032150c3d887b7110e097a65bc5d30a3132d644388d0996702840528a93153619ec3b14cb18786010c08d4caf8ce2159c33b4cad834e06cc26a4bd98dca2f62655c5f70bd62342654c3eb194f077c09c4ca58d0e1d8a651c53b0f61328638b875a993f0d2c2684c9d91a60c544644c9b84363266125829e992f09341d54c958e2e322629c8674988322143d84c2f8a7a19ca606c51d0f7127b65148c4113da30bc6064c6d84660eaa606c3b111f2312c4f9868318dd27b66208a29181a32241d883b313fa31bc62589f301be27b44f3868318d931065148c4118df31545064c2f91ba28b446f8a19004a008c6174c4191c227e462589f301be008c0108683192a31bc6204c2f985e1e2c4108a24992b312c4f988e113f2008c01083dd188130be3e187cf185d324e0dd81389897312c5144c918c021d82647c76f191b149c3cf4c3987be30e24b3c33f099d251e040894712cd312e62a8c4a990710ac2024c678c721bcc34f4c4b941a037c6338c4b076231bc4fe88e1076e27e2633ca0d18ce312e33d8c4b1429319e50680df004600846338a0511c2320c4fc8c41988227f2645c8ef075132265028929123a28545168c87804a00846244c67941a037c6438c671429321e010801f038e046a642c16108392126424807299070f5c6374c81909a234a63fc84911a5318e4268c6298fb21a463dc7670f3d31e63b387a298ef1d9c43487a098eb12241d44c7384aa1eca638c53d0f6131be4f689e718db19c433983ab075206dc2fc8c6b863a0252634c6790ce1319e6218a1118cb1c443384c63909e01ca630c53d0ce9317e43987a692e7278c4b94c5d836e12724bac9e512e9316e4108c0098b3112420b4c578696135a35ac7130b4e1ad262ac02500423142629c61f119d3146318864e989f10944814c4d8e36169c35c485390a601ca625c025004223745168c498d9e194a623c3570705311612a83aa988700940108c1098830d541c14c3f87960ea261ec6270ec530ee38e867698730d2c26c4c3787b60eaa61ac5a90d7130ce1f6834b054130c622c8072985f286450e8c2b8ece30aa616c025003e183c2ae4c2b804a008c3c34c298ede21cc3cf4c278d7e240a612c5250f3d308e3b38786984311cc253498f93c2263a60fc02300420e0a60ec8d90c9d306e46f8a18983314f43db4c178046007c13d4c158ede236a609c51d0f3d3046319864e981b30344fc4c0f87a20eaa606c8e11451302e29e87c90f6d30264bc899993be2662603c35708560dfa602c355076a0e0a601c5050f0d30063b3878497ff18cc46d4bfd86020ad25f8c5fb17e12fee165880c97f31da440887f497ef093c3e587b697eb1da440b87f297e7205c5dc4bf1864202525f7c7690ff52fb62e586b697d70aec20c4be981de03b45f24be7958a033457d4be58482090c5d7cbaf000d2f8e0b086b297c3123420b4bdf89fe1e0a5eec0e9072d2f6e11e8394927b24f4063893b000d2f06003821317812f66371807297af11445df4bd5900e203417d85cb00e52f4e340867297a30c741014bcf840a080a4afc95f179b01844a9c93d12a52f2e43187a0979324e40638937926e001a5e3c5a910152f160678bc3800e2f06030893713c625425dfc845108601ca5dec443082d2eee4108bb9886a24025dbc53d0cdd2ed62828b4e976714cc5d8c5a309e52ebe040893b13ca257a5d6c95f01012eae2778804975303fc3394ba784aa1eda5d2c04b053d) (ReplayFast.packedGroup 6 0x6a01cc039003500be017801a9363279c00d408d811a006a01dc03b003501864d88060800f26c4003498993622622040c9cf0101250e4e78942929f273c4a7495793be255a4a2c9df128925064ef8940934327844d0495b93c2256a49fc9e1127d26a64f089a8930b27844c2496f93c225ba4b4c9e112d125364f0894c934b27944e0499593ca26524c1c9e513051de64f1877892c7278c4b1499393c6264a4c5c9e313151de64e887789347275c3bc49a193a61de24b2c9d50ef10d9e4d2836692c726841b3495b93460d9a040c9650101255e4b1808080c3256c030495592aa01824a2c95700c1001e4a280069287250c00349419282001a49fc93f000d39463b48bfe9973004c65c4be980662fa25f2c03517c9370601f8dc09b1f004c6c74e4f90c6323a62fc76f18bd37e61f88df89b7f00fc6df4def87e237ba6dcc3d51b7132fe4918cbe81e700cc079433781360cda0e4c0990391073604c81cc839702640e5433581360cd210ac0230429085e011821681e300cc0784247806a091a122c0350489092601a82488a5f00dc2974531806e14c2284c0250a11184604e8610808f007c0234045803e0112309c09d0c25012600f804881a300840684df585d637d2726c0a31c9936d60528db49acf1a0c6b34cbb805a32ea699c7cb1a6532de0168cb68c5f0294317454f807e153a2a3c03f0a8d152e01f854a8a9b00fc2a64549807e152228bc02d0a2d014601c80508c530294314462d814a18b2315c0a50c55036601480d881b700a406d434f81460d3a1a6c0a306990d4e051835283c302840f041e78142079a026c0390099013e01c804e97fb0b545fe41e38142078a5f8c03f17e1042601d8108821700ec085410d80760432132c03d04c9097e01e825e821f00ec0874513805a144a06ec02901b90d460518350846300ac11841e581420792131c03d04c5099e01e826684c300f41304519805a146228ac02d0a29146e016851a845f00ac117422b805608aa116c02b045908a601582289bbf02846ef4df7805237da6d1c5c71b45119601684649c9b0ba41a84e4b838e0f042544e4983221bbc723c07108d1391602581389c8715143dc4e418ec21d6c0ef86929c7f169c4024e3d83b2136271dc5fd0bde234271cc8cb0be2234a71bc7b704660e5271ac5a70d5d38ce2d38889100938c602585849c5f169c2ff4e2d876e2f72715c53d0ced38a618d84149c4f012c09d4e25844a0a8a711c8010d6d38860af84169c3f05fc2694e1d8a1a13ca70dc1b1082d386631287609c2f20ec41e80729c2b0b0c20a495d92ba0202709c2ef059d384636a8e0f887a240a706c1790701256603089cf12b1382e3828e098c72196a703c8d50f05381640989008eaf1d5c4694e03919617444684e018356135a6ffc1dd09a924ee49d800692a70cd40308953133926d64f089b49bfb0b2420a4dfb91b234f26fcc7e10d1623e26fbc0bb0302036a6fac1ff045d37ce02581309be3080420a4def80961a2c09c4ded8d7e23fa6f5c04b0b0d37a612087730f41379e3f0867f11f1379616584149bc714d43394de1883e13426ecc51d1bb1377e0d2817f03c537760eb815f0371376e0bf84169b9f373c3cf4dd98c0215fa6ebc41f1201375641089009ba7208444e4dd18fc223e26e7c8d50cc13736495862711a1372e30085849b9314342c14857883a10540c18bd49093212c424485590aa01c442b49b993c626e26e3c255074d371612a8cc09b870d7423f84048933096c1d744978932023c24b4c2195c22e045948333184137062a385ed0bf623326dfc49517e136f637386e900e50a3e148828f0b0d1bee37d87350bbe196a230c06f00e211826ddc60f10c6204c44d4db9892203ec1d44db7965e10945a14db58ba218a26d9c767199d36c61ae846d072936be2828b4c98d700f46354dad8c6634da6d5c35706aa2c226d4ca6f0129369e0d986769b4b1d9c3b48b9092bb278c4ae4da389de16b26d0c065155d367e04080f112c6277c4b84d9d86ae0dfa69dc1131a5901966598d9d15461ce4052809f00c6019435d88dd11be1bbc54f8d9f0e9a23ac4928aab18fa14742938d3a9b3f238453f80a501421d8c3448cdd14ed367603180651b3a23743774d9d9b3a029404f89f100ca367c54786850b0a161c29b88df0a31367e65986310d7634dc6cb4d9d8f922a3c3de8a9f19661aec6cdc6311a6d33ae3b48cea9b331aec47f4d9791be2a7a659caaf11ba2acc55787390d76365c3928cb312522a2c4708cd514fd365e03180650ddd36563b38d5c9b271dbc4398d509a4b005c05e8d249b2311fc1cb4d8f802e150c08486769b1b1d9c6c5c821199d362641088fe9b0f14143294d8587d6133a6c1c211070536063b388da954f0294051880f102e233443f8aa69aff093c3d94d7d8a4e35ee30785569af31f444694d778ed21e126bac39717d20e524b0c961010135ce40988fe9ae3005c0b08d249adf0f5c26b4d6d8856240a6b5c201059d35a64498804950f12245434d678142027c07f8d6587ba04e26b1c8630ede1e7a6b0c35506fd357e1088c009abb08443c34d5b901e1e0a6acc0a5013e14f43e4867f0b09355e0e387309aab08146a9c0cd0705354611e87a09a9f183c397473999da1ce26a6c35511b5352e108837e9a8f03fc1ea81389a8303fc09c47398e72)) (q (ReplayFast.packedGroup 6 0x3cfe6dc80ff0ce219cc1d483ab0e361eb4247801104c11c9e3938e9c9e6f10847254eb5829a1012393c8dd0e4e2baa4b7c0ff185d1c9e79b83b111ba0ed41df83c3168e3d1c58e8acf1e6608443938aaf145625bc5b480ff1db23d3c247849110c20eac7a58e959e92096c33b871b1e2d25be7998acf155a29b45578a2b14522c741ab83fb0c62197c46d865b01be1da43b687670ed62e6c5ca8f3f12de01f40ce80eb1d2a101449f86d10d9a3ad279fc63105fe01fc74a86bb1b720eac12d8f17111239d471a496f9e66236c3b58767155a29b45578b1d1e7e25bc24784910bb636a27a7cf3301fe3b647a78e5716b214146018f390f16235435d880f0c9e245406084b302613d3e3408c2f0ce62e547a6c51d18f530be3408c2e8e4f3ccc37886fd16d203fc33b86710a3a1a043938b589e972e541308873002208045cd85a710193d2612d85451e2d1c9e2828f390e4e155a7a3c46b1e7f2c745678f3f1db22da47a2c6311e873ae432f496f928e25844de896f01e2031c2988f418a0a193a79fc6fd1dae2da279bc8dd15d63cd479b4f3d880a3cee09e86b29e73141432588d518053cde7998aad14da28a41ab8f011d213cd61088f3391c62e32798c9150d66107c09e840489f718d427d864a93332d1c194ced51e3a0d5c60f847308423c842538405080636741c0832903da031c0a68a6d12ee25e449f89991e4a0ada6b3ca8314ee359c5494f2f8a0a1e2a604c14d18120ada796cb8b10ca2e22795cb4310ca2d12794c3ef07ae2ae2793ceaf1d361cc2792c6350eea236a791c2c1100d3c8621081c109513c7e31888da9e3b0d5c2148f1b819e0e0278cc1ab09a93c5e009800f00793c56021855c9e27208c306889a9e2308443c54f0f974221a45cb4f0d8bea368a74ece9d1de32c1c46e8b049d3b3bc474e8b829e171b0c7464f098a7a1f14783c87f0f613a767788e9c9d2308447484f058d7a3bd63198cda9de33bd47784f038da21b345e64ed586ae3b52780c3831dff235432387869deb3bd45bc8ba30dee1af43198a2d14e20d5c77ec8db19b61a7434f81430292051c2d88efb91be2e3a77cc207041a343277bc8dd16ed3bd61ab88e311ba2e345148a6d16ee18cc35e86f711b6336c34f869d028605240a385b189d23a2c3b4876d1276001c4be89c503921ccc2d885dd0b253bce31a8637126d182636686089de32bb446e8aea9ddf03fc09a4eed819a2ad2320c641127d3bae418806113b93ba64088cfc9dcf2a84530895e9dcb17e46dc871e9dc703fc3384ee18c7e236a76fc1c90e6d3b7611d8237175d1826304872e9db70ccc2534ed987aa3b5e07f83a89dab109c769c20d06fd26ce4dc89b29da30ccc4514ecf9732183c5aa4ecd937e3392755c6311d56236a765c47f076a3b2611e8e869d8f1ef43ea8b529d8b17ec2a34ec39a7a2c6a760c7bd0f613afe2f686289d7b120c240895e9d7724fc4cb82b69d73037c1d44eb782922f0a75ac42712a93ace49d896d01e13ac6307855a9d5f027404c87349d5b2dec5b086f316dd2a5e54b8013001e00444e74eab8cb63a843974ea98a12001c4db4ea189ce177c326864b018e154c2dc8ea09d4f0d5c46d4ea5903628fa751c7670eda3a5a750c509136626e449b87730a613a7e46e8aec9d3b23745c24e958eda1dac3b380370c9634b428280c71d293a6e0e48e99928a25fa74bc0370bc63a56298800713793a4e46e8b6a9d230d5c46d83831b3a1dac3b680cf018e109c49b8ce51d1f1b34746c5070c953a2e2108a569d133a245b6870516bd3a2637b86fd16b93a1e1ae83949d0b17bc2fc85849d070b2c42b4e818c1a181c4af4e7f9632205c58a4e7d86360c7c1014e7b84b21ee273cc2cb1c2e201a73bce17100939d604985f5101a293c1664e738f8a1ec2738c03f007619ca086c1b5021933c63b78cf09cdf04243394e6d88e611fc5854e6b90c61fca734c1b102c5399e6d28e65902e1e0a731c7690f05395672a8b99102e2e2a730c5fd1126397e04787209cbb023404487209cb722b445b88049cb306d40854e57813e014272ac81310422e22729cac301d22c42726c105075137d61a782f518b30ba44034a739ada29be47f882115f929ae037816294cf00fc01e87b894c72014527885e949707fc5254a5f8422301a52dcb1507ba2b1a52bc357077e352a529c5a909e5293e40282ef1019292e175822894870d7423683b917b528fe1078c008037289c00d4a3b941e290a51bca07147d28ce4ff8a3a944728bc51b4a13942e28ca4f3ca2b13cd279651189e493c7282c4f149e193f627824efc9f513bd275e50f89d693ab286c4ea49d393ee274a4e8ca0313a1273e50989ce93e3122462c409593e202524e0c9ef138100e60138038805f27a401749b1803a26c2523c02b1be927ae1878e4c80a3009c028404d804e0132027c027009d011e04b8046808b025c0224049812e0122023c031008d01160188044809300c4024409593d60252009c013012900460088094801f003c04a401b94d6006a521ca53003528fe525801a9477290c00d4a3794e6006a519ca5b0035279e537801a93cb299c00d49e3949e006a4f0ca3f0035277e51b801a93af298c00d49d594be006a4e9ca3b00352746523801a939f295c00d49c19466006a045c08b00350226044801a807f00fc00d403d807a) (ReplayFast.packedGroup 6 0x2b3c3ce869706523c7476a8aad14da28a41ab85511b222da43188e910c62196c75588db1e06139c37dc97d13761bec2984f35819a3cd41c14d91985e25bc6c846c18d823f627eecb9b0ed22e3237dc07d0df53a66398872f033207243068e989b23037c6c88b1c9fb7183c6a781750e693f660a1869e8d4b1a7c2da86a4981b08cc6064fd7808615627eac1b10d6d25fe0e4895712fd3f4e39a85bb0e613f4612e87b89f9f16244024fcd84ae0e9a7e5c89b11460b8419a4eb1806e00c47588a4c9c1b0d5c7064fc98f7e31c27e2c6f716ed38362148e0c99eb1bf437886bb06ae2b3c5b480ff0d6619c409e8df70d02395c67a8fc5168e3f1e21084049f8b03fc1ea81311f8312f476b4cf588d611cc76b83d5168d1c9e1ab842919e9156e152880684e72ab437e86f106ae2e8c5678b6901fe19c433b86810a3a2d643938429019e3c741c283bf04e62d1c2ad89210c1e2e7a393cba30e4e3a2c7994727959e1bf45b487010e061bc407f86710d022e8c5368b4716b224845cf88710c1e25743934edf8ce203fc567472792f63b7a1e3cad1157a248456642a78e4e0a9c1e34fbf885a240416d84029f7721ec6f44fb9890612045d64a3f905a28fa7dbc35d1b210f1e57d86cf15a63eec58283c7077a2bbc48188ff1f82107c216842f1f6d0f1e5828fbb07622bec3678a7d13f22b4c1e38aef0772240c47f842d085e3ee457b86fd0c6234d432f87310b8203bc74d4fb98d9e3efa1e3cb050d9e29f44fc838f120623fc627842d085e0f1c7dc8bcd134d3f0e2e286289f7b10940e384a89f772bec5698b051f761b3c53e8a3d13f2240c47f841f085a10bc7de8fc30e621cbc2de8ce51f6e2bbc1ae83971d0e044c11a8ef30c993ede4fc8a7d0d9e1cbc2de8bcd13921cc40dd8c4f15e628f41eb84d3091e124453f85db11be2bf45398fb70c2529fe53f800f002600444f04fc395f62b4c5828fbd0d9e240c217842d1f7629f451e89f90e061c047e08aef06ba0e5c74380e1046a08e47784fc195f61bf457b86cf189e2bcc47f8903085e10b41eb8fbf91be29f451e89f915fa29cc7db8b0315ea19fc7be4fbd956e1b3c481842f085a313c47f8a7d13f23ef457b86fd0c6234d432f87310b8225144bf819903913ef66278af307de240c217842d11fe29f451e89f915a61a0c46f88f915fa29cc58187db1f6e2bd27ddc47315e611fc57783d70902120c23586cf14fa28f44fc890311fe107c216842f09a606ec7dc8bcd175a1c043984fb99056237c57e4fb79e72141441582091a1a192a7dac1130e613ec67af8fb4854f0a9c3938fb11f6b2db47d9c6c51ad93ec67af872694631afc6b640078b2627140308a31000d3ebe46f8a5c9f5b237c5b74fab833a02c40a64fa9833e3dea7d3c01113a536a676b871d0e36123c6d44fa58022279a7d1c0a90c7a197a7d0c34911a53e7e4398b949f3b08341c24f9b92fa2eb40e486038c061cd27ccc7f1056d3e5e07f81369f2b367476a8f93840e2f0a7c7c63d0162197a7bdc3571daa0e044a280ab1ef325e40a646fb83921bea153c3570e4e10ac7bd8f5f142a2a6454d8ae117060a9c03d8f8f1ef13e460d08404854f2e0c5708a9b1532285434b835708563e4417f8f93076a0efc1e18b13167a2b147a58b5f0c62236c6b68901080a100c36b86d9101e1fc415282a7128a2dfc5e38979100e053440580a70bee284c6dc80109f272a6450a8f889f232e0c5708a9b1532285434b835708563e247c7c3b5077e0f0c5898b3d158a3d2c5af863111b635b448084030dae1b643f881f905b625644cd82b69f130d5c2158f1d1daa35b420286d71f1225cc6724f8d819e0e127c5c6831dc53e261ab8f1d0702031c0a64f858c6e031c3264f7b8e4e11ac241847f090211cc7b78f5f15362b845898b3d1ef60f0c5628f4b162610ac46f8b7b1ada1aec36b86d91f093e1e386865e9f0b2b1459e83d71536285c54c8a1514b22404684882d16fe33944ae85db07520e9c6dc80f70e421abc2d4803b04ae00427c1c68b1f031f2447c4f7f91be2dea7bec7db11f13dee5708f7991be297c5bd4f778e1a196a7bac8df15c53dce416882b17853dc646f8b3e9e53237c5634d679e52359c7b888df16c23cfc58a4f7191be23e43418b609edf2e0c7afc6cf1ad93bc64ae8f5f17591c9e3938ef09edb0d9449b4f6b8ed22c027b4cb0110ca2c0a7b3c23d15dd3d9628285589ec71f146384e959d2a0eaa7b0c76718053d7e67284fb12753d7629e87b89e9f1db43b5893a9e871bf469f47278e4e2e1446e8b829d3b2e044328b7e8e4f3a743938aed1e863d3c5684f5b88e63cda7accf0319b63d5e31a863712753d3e5d18c479e9e03341e18c469e8f08041664f4395da2acc5168a7106ae1a5c7a383b1076a0efc58f8ba316923d5c46f8f4b171e2dac10886fd0c623d0c46d83850cbe1db43b58405019e031c49f819d12ee05327a1c6311e853d5e5768f4717460ed458f83bf16920ec45598a2d145e2ac41ab842706f2237c7a58db9171e2dac37e863111b634b4327865b0cbe1d9c3b58f030a0a037c5cb89bb0a620eac12e825b0bb63c5a7a1c46b1e853d5606f865e9ea72d247a8ce8b1df53d1e5768ba31e8e3d3e1088efa9e8f2bb45d18a2d156229c446f8b8f1e8e3a427a5c3ef0d063cfc47c4f479746237c5c783571e01))) (q (q (ReplayFast.packedGroup 6 0x4e46a380df0cbe2daa323c2111566236c3c386310c66191c5b58b7907060ec41e183b511f22b4479f8b1ea01308445168ab114e21d9c3b5876d172e3fc43e483b111f134c61088d3098a303342828c50a00f18cc60a500591ba2e82664ccc915d53fe638c87171e2d3f9e060864e99933f9c6648b9f1ff22e8a801c6010ec5400676a8f1d1fff3fbc5e64ffd806200d452e821104f1214e04e809b1145214642888529ff7077c1ea84d29ff30a9c72b8ffb16d23ff45ac88e3171a08445568a6d14523fbc7fc8c029ffb0f0c1da8acf1a8e2c720e6c11912fa06640e64ffb96b2238c5c68211155a29b451483570c62141446d8fef1e22193c7c6876b0eda20945e44fdf8a02155a39ccfdf0142029439c87649ff31dac3b68ff09a8f077c33e8d46999333247f34ff58786354a7f6ccbf0dbe3fdc35981d702c602f46324fdf814202943b14cc99fbe2e7c5d1855106ae0a9c7f68acf03be1a1c7fa8b691fee2ddc3198cc89fef1b7c388875e9feb0a9c1ab8631159e1a1c2a88cc991b633243bd8f329fe701844e54cc9959e077c5568a6d155e28ac51483570e4a2e34108876b0ece1db47f78ff1076a3e347f98bcd19ca252c4c689c9126e011c0638cc9064a09dc124807f0c223f527f9c2d3065e20946de88a50c021d927c6c35708523e327f8c3571daa3c741c18bc9979233927f7c50710463c4279ac3c31e693fb61e183571e693f7e1538fdf1fcd3fae7718b0a9fd319f47714fe79fca2e7c5a38fe388e63f8a7f2c3bf168d3f8e2108eda9fc33a2c5b74fdf92462e8a7ccc0cd1b053bee451841f064a133a77cc679176d0a9e15382731df63be47cc892715e62bec7ecc6cf189d3f56438832b11453f1636a8fb5885e240a7d4c6cf1a9d3e661398afb1df63be47cc8b029f3b10b47cdc829120134ee69d8d3e9a3b31dc4108d1d18013e6636788df14e53d4e6968fb51a7d3bf640f89009df709cc58388dd1df103c6078865e9df309cc5824ecb8ee608dc3d04e9189de171c28a4da98a4e155a4a6c94d12a9285630685c111352466319864a8557147c31d4273854e09cc1558a1515322b8448c8b851b52249c59e8473077e10ac1ab8f1d1ada101425486c50dae065c7bd4e8183f23e626d4c2ab17020aac13982a712322e14215890110423dfa213c959133610ac1ab84269843209c44d491995c20fec48e8919167a10841df8c2085573d7c1554d918786334a6b2c8df1715109e6038fa9084d309643d8c248c7718ec32d46fb800202ac37d82b6988f0cbc414889c92f7008401183848d83027474044278812081c15b42ab84e63a7c13982a711ba3d4c5168a7106ae0aac5bc86f70c661af477e42ab924e2e845168ab114e20aac37886fd16d6109c5ad860f12f62b443608b1f076a36424bdc357078603343938f1519620e0c28087291df2336a213c927174219fc337851d0a7a2e5c63e8efa855712845168ab114e20d5c6238ad107de109c1558e5716b6183c6a7860911461cd4368832b065e06ec5e68f9b0906066469f8b6b0d0604e407f8d65163d0aae1f783570d1625ec1558b971d962c7c46f8b8f18fa1d9c28e88db0c622ea45b542ab86ae1f2446f8f9d171e08446988b9d111622246d482ab16d536a64b78c2f1b522c7a155cab3145a28bc5588a710c62196c748851d076a1edc58f825b055525ee235847f163e3b5c7a28b6a884f2b445168ab114e20d5c430886f10e221944348b9d172e25ec7ce8e5716b6183c6a786090e6a1b440dd897f0332065c69f840508162dac21382a50d0625644068139133616a407c82b703d2288a7cec7c91de21ec45b58e958a3a31b6318865a92f721a45cb887110de21845588a7108d6120c23f895d163e25ec74a8c6d16b53bc63e48c709d2b2acc51787c90f621ecc29b853b04b609745118f1702020ea26d4c0df1acb0ed41cb4cf581fe1a0c6b24c9389ce14c2636c60f0e6a3f6c0e449998cfe2eda49ec5ed0c591b0637886fd0d811bee1ab84271f391b067c58b6a8b6317cc2d643299faa1aba139cf6f04e50aae6dc8f1684e72e0c1538aeb17460ca41d883b5077e0f0c58e8b47159e248415586fd1f8a33d45b482730df631b2155cb9f05562b3c5a38357173e2e544348c6d16d218c474a88da855729b45148aeb06ae0aac5bb86330d7a236c36085b085571e745678b470d2e1bec5b482ab0da2033c69646fb955e36a477842ab959e2ab45368a2915d60d5c5b486310cb634fc46d84e701be266437d89751f56324c213820d08120e14155893c99273c0c74c49998aa2183c72b868d19261cd2194ca6d14522e8c57583571e3a0ca47e28b770c661af478288db0b631a7434f8149028e16c47994329854e0d5c5758ba30d2e26641948f35159e1bf45b486f1155a29b45148d91163a33d41398c6d1de303fc1ea8aaf14563b5c33b8db90756123c7a44d918e021c0c78e8ed506ae11fc1ca823504722eb47818f851de10ca65758697133224845cf835706522e547658869163a3cd45678c6d1b222da2636c3d5172a03fc6368e958ece3cca636cc6d0f4136465568a6d145218c47488f3286532bac34b899912422e7c1ab8f35159e2bac34b832913323c7476a8aad155e28ac51483571b222d646a7860f1e061cd44be81c9032a120c0cc8397163a0f5469f8b691dae03fc2478e949b23) (ReplayFast.packedGroup 6 0x3fec79a8ace80a3077c1ea84d705e6119c0c8818d0eca04ec3138050980f18943b249a189da144a4bdc34909a925c6319869e8c8f2c7c5a48ad112563fea291c349119d0b5e3888fec83f3191c07881f8855f07b416b82b683f310ac0fc8aea84e3148c32d41f995d2237c6ea8ae283df07bc10b40f18c8e0d5c15389a101e209c460381f90d1219ec34282af13e60f0c60f42af86ae10ac4b8897b078628d45608abf1dbe1c3c38282ae92f70d5c215897108560d5c6b686c51b222b043878f8883f310ac1ab897b03f21de604e809b202e1a6641088a483f310ac6ea8c1b077e0ed47d783c30de210ac1ab87251ada24047ce86990dae1b64409894500c22f3467289791396359c387870d0c622eb4438832b11b6100c20281f9060a0534001877911461e9429386109acf3ca46b38feb1671306e52f90171ada297c60d842b0d8a3e42603c27101e210ac1ab8c070d1219ec4b88eef078628d44f98edf20053bbe1ab842b12e2307c76f8eee9e7f033408c4eef88560d5c6c88a3520053b7e3868d911581301e0788c0704e105f60a1817c9acf3ca44948d671f59301e2158901104211fc80b8faf183611ac37883fb1ada400c35d86c50e1a301c2398f70980f24a43af81d703ba237c58a8b6f16c20f5c3598e4d02c509c60788a69144a2aa46038689159a0f0c1384c079552289453486f104e20efc1e18b45159a24a40ef875f0df71aec6b64271885635b448086d70db23b544ac89db04e2297c417427186ae3c941c08207818e3e52078c42b06ae03c4344867b0d0a09c44b886fb12f635b44808f9d08061014413881302de25144bc820707862b043629010840f0d5c215897b02de25644cd8c07040e3dea37dc357085625c437d83c3146a27cc560900f157d1bee1ab842b12e2307c37d49719b2229d237dcd6d0d8a402a138c42b06ae364456640f188560d5c3928edf01e225ec6b689011f3a100c20288271042204c0b79017128a25645e68ce512f2266c4e48faf0d8a09c40fc82b71de601ec438830511b6053400180c70ef21e947ea86110aa6193a0fcc20703f20e14213c64511b509c603e807f0df60532078cedf1ada1b1479f847f08562404410901718363ebc40988271f3a35b421383c30902120c1ab86d91dde25144ac886f12f225c44cd88df167e2dbc56389291ace18c40788270884f297c213901791be2a72213c42b1202204c4138d6d1f3a297c60d84811c1a1b14213500b885635b44808f9d102638344138481084d3b7e215835714d228945548aab1dbe35b44808fbf080a05bc2e1894512f2402c1df83c3076a2d145668b1b12521b145ba8fab1e9634fc5b3500b82de170c4ac89db12aa10ac1ab8a5f180e0e04417820701563c9449f4edf88d611fc2398b1b168a0f5c49488df074e2e2c52f83c3159a077c26b84d306223a7e179834e9343191c1538e9f173e28a45368aad1dbe402c80c901707862b3c343867d16b22da4387870d055f18c421583571ada24047ce86d90dae2084409894512aa2f344bc8bad11b6100c20282af029a3eac00186610a4e268280cd00b0d31405e8058aad145210ac1ab8d911f122b3c387867d16d140563868b68a0172ab45368a2908560d5c801870d2015404e6c88ace9dbf3b7c5cf83b5163a0f0c56786f11dc62da4387870d1fca0f0c56781df155a29b4514842b1ada24047ce86bb104e1d7430086d9179a3f5276fcedf20261a6621583571ada1a642025013955a28a42158f9186ae3e447c44edf973e3b7c1e18acf1ada3e7423f8b1d155a29b451486f11dde1c347718b689dbf2e7c76a847f163a2ab45368a290de210ac1ab8d6d120238344138ebd0e1a2da46c88edea0233eac69f500f8c62196c2919002a01736445b4867d159d3a7e323842b06ae0a9c5cf8e9f12f635b44808f9d0806101435d880f104e208440982a5027a05bc5568b9b19ca201c4058973132617dc3628b771f561acc3888b690c62236c80586649ef70adc362807b1ef53a7e235847f1d3e0ec41e18b1d159e0ea406f80ff1a7e2da2805c4e703f21de415b879d05fe224a138c271070903c631880c701e109c61ab820704e20adc45184090bbe3eac33250039ada3e74777c6d90dae3af274fcfb309023b541ab8c1f085635b44808aad0db21b5c409842699930f5477746479992191c74f5001865a129a7ffc76911b528be1e08cd28c8f33241538647145e402a7fac5eb0c5528be378835711ba2e8480788df171e08445178b6b0cde3ffc7fa8ad09ecb010c7b24fff9252077c1f7875f0ec623e42e785690bda18aa28ac56309da1452517c929201e237c5c78211156628b45178ab114e21bc4387870d0e0a2de480083c315a2077c3af87630dc21b74300807305a63f547c68ffe9fab3f545d650019252237c5c78211145a2ac45388357070640040668bad15a2077c8018fd4a01f28b45588a710d1219ec3428ad120132dac8048b5aa01b03347a046479992191c805c8dd17423cfc5a45009808618c406683c306ae236c327811907061c9c76a850109c2038c7c94ff189e217cc2a34fe38ebe1d942f7862a9e7f0efc7f1464799920a9c46e88df171e191c344867b0d0a2b445b58c5116b5191e80288df171e08445168ab114e224a41ab8fef0c8e23543b5876d20123fc472b83b107860ed45688b1f03be)) (q (ReplayFast.packedGroup 6 0x43c86dc1330262436c47a90c7215e1a3286dd0a313ea003400580090d16279a86cc33321af183c45150d193fe42bc85189f506aa24f450383b300ce00a4013839701be43440994ed388623b4a86ac43106fe434e16e84a6a1a306ec0f281a92183069486050c7a14627d4006800b0012431c34189e6a18324f450389ff076600340058009095233bc20f90c0a18f24f485189f5215e431c07e8067004e00a409990390ce1431e006800b0012431c4f350cf8d9e3352863c93d140e27fc23c90af00ce079485189f506aa0ecc01480270d06431c09950cd85921072865c66d0afd43264a68044a173261410b50af927a281c004800b001a42e45118435214627d48578a3b0cfa27fc1aa83b30052009c23c839701be04cc0dd84a8a18f037c1cb50c5862e201a861c67d0ce1430620b89d0a17f0b2440650b186421272857c00d0016002485189f52162195434490af07e2274c4ff893d140e42e451190bd886a11e41aa83b306fe0e5413590b6a1771b1466a50b991ba42c211cc239072942de21a84a6a16b0b3c20d447786aa0ecc23b80ef072d3e4e1068f92a16710cc78d4cef876611b467750b1801a002c00489e6a15f00a40138009026e04ec0d3810ea147003400580092146279a856c4ff127d42ae2348416a1530c6c20e50a78d763352852c43519a5428e49e8a070012002c00688dd144610d44ff83550766334a49ec00d00160024515893d21114286006800b00121f6c3e4806aa13f19ec338509d8dfa40f249ec93d14363e2646f8a2a927b002c004800d145623844f089ff213a27d41f7802d1416141449e89f72136006c410878311aa34dc3678a171ee71a247c4493d8a0a0d544f789e9003a0ed41088c031b063c443b6876b019e031c7b9402d87de003400580090d163e247be801b005a347449e4f7d924e3df284ec9ff001600240068a2b11c2278484e8a1f213e42644e9509f876e0d54013800d0016002401583ed0f960a7c82e82330036208447f86cf142e24a447c867b141e03a41cc509d9a3a289c84c89f707da426e3ee905ca13303341088c04a12f21945fc509584be1eca849c25f0f714246324855690ef21dc4ae508f82be1aca846c415062e0b3a7cdc43b1f35422e09e8416935b25144d64c9f9242327a844c8dd14453e261f78f88a10f003400580090cf61a243428a0f13be314450550858dae23fa7c4c029004e3e22841c6891f11420626f8590a0ff352420b507d81de197a83dc945135a10fa83cc15f0d72200c20e5077819a3fb2790c443082911c62388f20a0eb1c1469f5073895605cc25350718b7216ec69a4175a0e212a40ba81711a5941c60bd81771a5941be3408670a0db082c7ab42718e1a09c2835c33f06453fd60ef875f0ec21a1c7fa506984a2123c1d6506790021062832c2c9100d418e47f877d91b61df432550618706417e3c08652a0bb009c015834b0545416e7798981042941663d887b7110e097a82bc21113de27a400e8fef2096300a82ac76b0eda24da829c00d001600243e187dd13ae36544e95051866609d2827c86911393e5e01480271f2d01ae035801aa09b20b4825c76b0eda2f0a49ec7c9143d01ae68e89d6805b00b4013806b0b0624f42c350498f661ee4823c7c90a8d411668e801aa08706bc35c50419042006a81fc50709fe2f0a81ec6311a7940ee07d8130a07306ac0f24d77842635da81bc841107e01ca81ac06f00da217267dc52719f540ce3ed8586a06314ac2968bae88bf117422f8072a05f0334327502d8c4e1612815c4ed0a9d40a63138764a04f061420d5025882e0bb420e5023860a07c415a5021882e106c18c8e12a03f10d41df8211203b1e1480dc8d706fd40660d581e0a0232a6c008800f1425403e35986b9032217240394bc184162f02805c43b201320b448050038eda0d6446d4ffb87a20e9a68ec8690ece20846008783185631dc68e88ff1202214c44e82e303d616fc181817b179a25644ce8987066a2ee410a4fed88560e027f5c1ad02113e461cb830b0731328612a83db053d030e21a83c1070e0dfc06480c311ae0d643c28787105620b427c8bc297971f6402585828c8f1dbc5e540518c8e07e41538ca11f2201427eac3c314bd3e461fd88fb08c624ac23f846b14562abc58e8f61159e1a1c33e81df07aa395c26b82f30686119c0c8818d026203ec07b8d6d0d8a2ddc7bd861f0e2639027bdc011002600ea028c1f9054e0fec32388fb1942118c495873908fe11ac7bd8b1d00a22b3a7c4c1df02753286239847f08d607e41538f7b168e24ac6504f7b8c8e3d862158f3586ae36426b3c5130f3532c643f87b299432c747fd8ace9837187c650464788e611fc0fc8357054e306c46e8b1f1692191c20f8cb10d1236445684cb1924a0f5c47c88df0f861f6c5c78b9716b608447b0464791ba249423f8b1f08e62d241eb8a2d156229c4235864709a606ec658867b0d0a4022658c0cd07ae23e43ed8cb116b5306e0fc82a71ace306c5d1841f08e611fc2358357123e28ac5578b1d168e30c437386251b222b3c343867d07aa2da472083a90de2037c69f4eef813a025c2ae8a8c98372e8c239847f08d60d5c48f8b1d18362d1a76fc70516c1359e239847f08d607e41ab82a714562abc5d18b47123e359c20f8c310dce18943b281df2025359e48f8b1d1837) (ReplayFast.packedGroup 6 0x445e3e3911584a61eca281c82b0a05444e5418011001e004c519511192420d2c469510f8f8e217a886c62712561d92884c7b322121ec2885c537007d442629b825b007d441e03089dd105d44163bf901aa20729dc0088013001e277a880c3551b0143fe1aa83b3072943f630686cd1a5d43ee0e286d10e61403e198895e8c77137431d40098012403a22fc00908bd3fe60048ff89ef700247bd48518012214281bc009206d3d260048f489e2f002478b4e79801239e2741c0091d05022e004808a9cbb002472e4e77801239da044c009011100ee004803a811b0024046403d801200f2738c0091ce100fe004803e94cf00245334849801221226dec0091b79215e00488569c2f002470b4cbd801232f2631c00918c530c60048c3097b300245ec4073801201ca5eac00917a92efe0048bbe97af00245eb50f7819a071c4f4905d02363d6487ac94b009143ce0c88185083143860c18162a18b0bac16650878012421a850c18709a9426e0c581e2a10f21844348a6713ad2f0628384ff1781419631387c50b013e26073870f0cbd286e1078209178527d61e984891b8d27a61058359070524f61e983ac805703346c1401d8d0a3df2006c1070751002e3ee88f8801324f4006800b001200ac00e89e913e927de445906480d71b3c39b401d801a002c004802b127a007403549ef905a10dc4804069835a042a033c8a90ec1009e3e38c72803b00ac49e800d0016002400e8067146d00760668f891436009c82e80cd1f12286c01389f704223e2450d89ef003a0e0c1c388d90866193c283806893ef27dc006800b001224f401583db13cd41762188213070d414e38e86709ecb152433b4a2b8c72287e3828cd6942f037c1d7470781ce1c1c69f4a0f8a4e3d924fdc627206527a61ee89e6939f304c33b406b93f60f444f3406989fe27a4672406787ae279a016c43d01920e1a015d053139e003400580090056279c7c48a1b001a002c00490f3213601aa015d0531f12286c01589cf004e24f4034800d001600244e9802d0036208468e8a1f1456238485089e114be27442448c75074e09741a780671252344450b4a0b94160982016cf891436414c01589cf001a002c0048a0f005a279a507c00d001600244ef90530056273c006800b001228ac4708f7d13c21a1433f8a17141e415e3678cdca0a700340058009144623744f3402b801a002c004802b13cd3dce166880694170c7c862402b8056282c4e780270016002400688e113c23dcc4e98f8914361414006800b0012414c6c18f110036033c063882520ad3dce7c48a1b0016002400690f32136275c87a801a9b0708446c188d7180500ae50589cf1f12286c006800b001228ac47089e1210e249c47c85050056285c7b9867b13be33cc507402b9f12286c4e785050012002c00688dd144641744e980270d9e192c7c48a1b0016002400688e113c223643188f99147600ac4fa50878012002c00689cf11ba288c7c48a1b11c2278482e89d3004e24f4034801b210e287c52f89d1091231d41d3825d069e019c4948a170d9e3622033c067001223e426b81a721c1421e006800b00123e2487d8a1aa0bb3e2450d800d00160024879909b21fa275a27cc4f90ed61e1a4f4c9e9003a0d6c1ac8936939f00340058009139e279a7cbc8c70545289e30f88c8822f071c08b4a07a1663392501c6870afd273e006800b001242244e78a170016002400688e113c2281c51389251406006a513c9cf142e3e2450d800d0016002451389e30d0a428447c4a27940e273c50b800b0012003447089e11f12286c8438f89143614140058009001a23844f088f91406414c5134a039f122eec50d46b58d9e1ad24e7c00b00120034844800b0012003447089e1219e281a35ad0a511b2336a04ac6390de6197a015c93d0d063e5a014c6cf1a69009e0058009001a0ec451588e113c224f40338029004e00ac82e8095140e0efc1e089f713ea43dc14f83a5026204dc0d4868903c9025682e800b0012003451588e113c23e2450d893d00ce122424784911406058c04a88dd144610ac6b68d090d761b3c36289e5142e1ad44e7505d801600240068a2b11c227847c48a1b20ba274c1df83c3042228dc4fa90891ee6285c7c48a1b005a1b3c79c8a0aa0bb24f451583b1074e0ea47c48a1b001a002c0048dc721ee09444eb905d21fb006c87dcd1d211141760058009001a0ec447089e11f12286c49e905d140e0f044fa88dd01f6288c04a8bb919aa203c40b86c513ca273c87cc5a71102201287bcf8914360034004800b21e6275c3ee87e10036282c87acd8d211143ce49e8027005632863e58ca0a1e318c433050ef8d5e43b62fe8804a1d70c4c1a850e987aa03fc63a50e781fe19f463250e5811e042a871c31d04c14386092810b0cf6078a86fc3d503be133a86dc261075d0c2e18590daa1bb07cc0f5837ea1b70c0c253493d801a002c004893d13cd43461b0863711b5178639b85e10c25431e0548bc2a18313dc5e150af8d761d6a49ec93d11c227ea851c6c5120527fe31986c50c9924f649e8a0713fe11e486889ff06aa42bc85189f5127a281c86d90c708f20ecc0338029004e0e5c06f8131037643040f250db801a002c00488f513cd431e86381a9214627d401380290366436a863c93d215e431c85189f500ce00a4013800903ca)))) (q (q (q (ReplayFast.packedGroup 6 0x425c57a841f0d8a0a941fe87c915f22bc43d987130e2a31ac20a51cd91c218c446e8b0711be2bf42fe91cd239e1b1457c871514fe0c6c190888711162c0c72a8b01212e24043b4841f11b610541fe8af0a39f23fc66f8821160221fc58151cd8de2238457f88df15fa1d9c43088dd160e347458189250f3e14742938af50d0a1f6c31388f90afa16148e584f508ca1e0c6bb880f1602234c441880b05d20a4c1a651cb8c620f5c1f78aef1a7a2ada732c7691cc9329e1f78ca6a393149c61451c780c61f6c31386851efa1d6c1f783ed009a4716819858509da32da8e1c52718f547063ed86850af946fe578835d15dd46f62e485aca3771bcc3974d138766344a8dccb3116562b5c8bc8b2ca36f2cac1088ad6a36b0ecc1df8ad4a3671ae4357818502c546c603686eea35f2cc44108b2aa35b02f40b14fbd95e62bbc55b8af1077611b47de4d7b8a0a35ea6c6cb0315fe363457a51ab80c6003c7bd51a98ece1e0a8d3c6cf0d8a2db28d2c0f901b604ea2b2c5650ad617628d1c63504162f128d0c2c50829467e8cd86b90d5e06148cec5cf0ddd466e2f585c50c59466623286b90d5e06148cbc5d30ddd465612883a6822f03341e0811683cf07940f38187009604da8c9c0630592215a8c8c18d08d1463e1f784d2a31b14e4337518b80c60044009800f144546262a791878b0616142e68518a30b203c4028e54a30706cc5f8518180960a8a8bfc04b054145f618f8ce0a2f7041c3384ce180c63382750c8d51d4145e64108d5e80a30da402840f184d203c28acc3c31f3109ce1b482729ccf0eec8ac4d778fda399a447c81b1aed22364468093111d3a667578e9880a309a40284a1b8046286a5e0c023178140c601b9030a2ef0d5c7f641f986d207e276ec0351db944be2cb912ea2eb0d5c83b497f813225fa773ca1d1dcd449e3b49126a14b0f048524ed3877e3b4a74bc4e31d2d3a8e2748ea29ceb17f473a5117910e445a834c3d320d13a0616d8e809e8f0c5c7a34cd18be63342862c1ff21893fae05e8feaa2e7160c2f68586a2e3018c008800f0026275a8b7c0630022003c0098a369947328c8b64069817a01a28b6c063001e004c0088a66a2d706d41d75169963e237458e4f1795d609545ca4c6b80c631aa670c0111e2d2a7e7a18b6a80c7018c6708a9ea2c7081427a879aa01311fc7434e2d942e19826b0c3b31ac1381e27785129b4303fc1e783aa9a3f005c0b14cff819a0edc1c04c1388562402559c47921fd26b60ff822a888326b42204aaf982615fa294c93f0a521e7a555c2cb100d2a9e12683a69547005406d4a9b88da347a545c7e10b0d2a0e00c851894f70d541cc4a778eda07ac3c240a38032151a050ccff0489021e216900880c7018c557408386aa38b2031c0631536020c55188dd15662a9c68840859c0e192a041d1631b422a2c0318a9b010a020c0438d1d0d9e2aac49380a107620f8c1eb83ed07de29fc5418a7b14ee0d547cc40a1814602846a484d8a2cf1f0c3d85165838e183c39a516391ba2aca8b0c10b21c5457e3d891418a3a196a89ec51d20571bf46364337a06640ac2c242df85be0cda301c7010c0536866d08aaea01f1d9c3d04dcf8462080a35ac3c10d6936860318a9b010a020c04388dd11c22acc8678a7e954f208455587c3154d365e4128ce49ab3219469c4d338ece3542676c2a3054207f41174cd189e21522659cf0312952a4e1aa83808e73149c6e74065802a058a031c0651526018c545873912522aba549c689155d2a3e21c85018db2240a04fc6d70a02192a031caaf00ca1a246768ab311c20214041808714fe018c1ee83f1150642f453d40638142027c031813b027202e406d4a87865a403a052c69d11fe162489e4065952602940508cb31b421d84378806515561ce4318865b0a3a2abc3428a8f19ae2a8c3e18f0719a101965578897152632cc39c863114ee029405080650d0a1d8454786f119ae2a8c6ac8a8b11c218c45438d3d15052a1e0438085010629fc05180a11a660f5c0fc8a8709ad356653b8631151e1bc466b8aa3010e020c04288e114fe0f040668d43150634cc53d8d831b2d350e1dd835522b132ce55789291516020c042808719da2acc6a18a7f177233b45598925155620846cb4a9399da2acc05280a1010a020c0438a9319662abc33d875d0e222a5c36286331ab2365a89ec80f1009356689e8925155645045518d591a6e2a3a8aec4251201456e1028c00a2b311e45ee51578b521aba8aac2cd10192e9e3e08ba6a2a71ee43d882890fd545462c486ae837f06fc398514f875e0a241d44e4b88d6392a8a6c1610835452e40b8784a29320ac47f4ff39fe6184a8a3c9c90c2545164108782a2871b1447f514192363474559513f82c21ada89ec67b0e71043608680bea27718e446d51399be2097a1b3c94106cd44de09d81390172043a89ac78711ae0e0a899c5852056161a898c991048944be41f850f100a17ec279512d891244b40c08bbca25b239c036848907960e341d38415082e08040bf822b04fa133a895c34b1195443e3e0910ea253116c5df512790221fca871c3ab21c60ea2892c01701b1448e165880aa243112c226807297a31ff417c8bd110ad447e1ad8bc2a23b0c8424f8091112119062eb819100e518fe31f8640a23705fc0b2511982fe058a80dd01b0f0d) (ReplayFast.packedGroup 6 0xb6458086550c6229bc35d86cf0d8a477457d8af90b4e16842d486b3239e347457f92170f921a1490d87b10a3a475c57992150cc1475e47088dd160e237c57e882114de043435d86c515f20b6458091dd0d66473c8eb521b91c204348ee88dd160e1b1457c82d916021aec35991cf15e2169c3678afb11be2bf49028a7f034a1d7c4949219a2ba2bca90bc6b30a8e18ac90487b7223245f40d2876111da1d72537c8e111ba2c1c46f8a6ea42b24a447c83d707de2bbc0748ab6a427180444d521188fe0d741ce520fa28a483646a8d36a41703d404451198d6618ac90487b10a8e19ec632875d035a02f488c520991e223ac3ad51e78c561d6a8f2c8e111ba2c1c46f91ed15f9043647088dd160e237c57e91e5021a362458151cd87ae47c2086d1cd11c204342fe88df15fa237458382d91602481453f81b1035606dc8f391e5124e240c20f84d5082e0d2c903c2a715e14736470810d0bfa237c57e88dd160e0b64580920514fe06c40db91e523994816445888315fe47fe68e8b02a3e306d40db83a8a3b30ba41a6410da3b204348f388e111ba2c1c46f8afd23fe2084581880f23ca47c457882a70fba44ac901cc4f15e547c647082d9160247fc40788050bea043453f81b123e2237458391e520fd476647082d9160247fc40788050bea043453f81b111ba2c1c46f8afd10422c0c8f891e5124e47365798903189e107c8ec410d91c2237c16c8b0123fe203c4038a4711ba2c1c57e882116060c5c18782c915e2043415387dd119623bc14d410d91c2237458388df15fa47fc4108b03101e47c4086892515ee1c448e68af8a403018c3a381dd1c2e233a8ffc8e111ba2c1c8f288fea3fb094466051fb816a052a8f8c1b711c20b645808805100e17d418c8a7ea3d723d415051df854a1fd28eac67f19a10b6647088dd160e237c57e91f111c20b648fd91eb23aa23848ef8b030cfe19c4337853914fe069c8fe8afb187b249461e51fd91c2237458388df23de2bf216cc2d915ed47ee47088df15fa2bd428288dd1cca2c1a8fcc24f053d47de081815d017d47ae47088dd160e237c57e881723d647ce6888afaa3d7475447091df1606237c57e91eb10c2221c57f91f315ea31ec28e852715ee47d633d866ea3e723848ef8b03124a475446e8b0711be2bf431386850eb61aec66f51eb91c2475446f8afd05b22bdc33d866f0a3a47ac8248afea3d723848ef8b0311ba2c1c46f8afd102e1da47b18ccf15e9479e470810d23ce2bdc38b8a7ea3d309743d951d5a3aa479647088dd160e1b3c8f251e791c2043438c8af6a3bf1fb4470889723d6477c2fe888d1122479c047831f23d21edc57a853d15ee043439051f195f647be3678cdea3d7237c4708afd11ba2c1c8f591ed9a3a2bfa8f5d1df11c2479c3d8851d23d22bd47788af7021a40ac57d51e991be238457e876911ba362c58351e791be238457e876911ba2c1c3e48d8b15e9479657d86c5021a2be43888af6a3c706dc3d987b123c317e463551df91c2237458388df15fa21945fa858919be477647088dd160e1aec36286af15f1476e0fe906b0461473e031816102b2057c2d385a10b5229fc03989e1058e457c40383211cfa472e17b8414861307dc15b42d991c22374583810d0c6229f44fc88df15fa1da440b88db11fe342435d86d70d8a1b6457c86af0b121fe45fa830903ee0ff416c8ce513260ad2824c87318f5156e3f688e10c6204348e78af920921aec359813d0d5e237458386d90dae0bfc53e89f911be2bf42ad846b0632201c407890122be2bc48ae842d15e62564247899b15de0d7446d840b0eda0ada8afc0630b5216840ac816100e62f44045455b91c204348e78af920921aec35986af0b42457c09e88dd160e464c57891cb15e645742398425101e156c20351cb80c6472c26984d103ba0cec039515f80c6060c5ea82bd00e5412647088dd160e237c82491d51602464c57888ff120629cc627880f083e2c0c579834322be232a8eac8e111ba2c1c46f8cdf15f9473e47088dd160e1b1482491cd91c2237458386c511be2bf447f8cdf2146203c4108b01083e2c0c8c9880715e20c3c62788cb15e6457e47984d0a093238446e8b0711be2bf418c88ff19be203c4038b00821b1bc447088dd160e237c57e810d15fe347458190490fb6351457a50498de24734470810d15fe237458388df15fa34745818925239e457c8ea88c9101e41248ed8a7ea0931c4c82451db91c22374583880f0e2a41228ecc41715e1475647088dd160e237c57e8d1d16060d0c189830f067a2bcc8ea88c9101e47648c991d6a3b3203c4708af311ba2c1c46f903508d210548ebd15d15e1475647088dd160e237c57e8d1d16060d045698311061e0c4c47988bb074e201c5778b0123a721cc699515f8c6223443ed915ea39f18c4313915f99ae2bd2086d1cd0de218c408687c322bd425e66f8b00821b238446e8b07239a18c432a88df15fa2c0c410909716020434824d14315f1043647087130e2a29fc46e8b0711be2bf458188211202107c8e7880d100e1ab42d085a90836217c578806d05f20bd48ae8af323a22784824892911c231ac12e84d503be037408651d184b2080a8e7c8e111ba2c1c18b82c906320c3c3d98af111d623cc8ae84d115e5425e47088dd160e237c57e88210ed2236c675890111fe)) (q (ReplayFast.packedGroup 6 0x148c6de42d980c6232c46483490c4a36f46188914821b23845378b030ab61f0c16c8b0110fe1ecc783810d13f23664476892515f61bf457b8c410a8619c47b3880f100e0c5c1008a7f2233040c0444f6791c229bc5818d99124a2bec46e8d11160d36664708a6f1606156c3e182d9160221fc3d98f0711be2bf46cc88d10622446453f8c410a763d9c57b8d9b15e9446603188e114de2c0c16c8b010ab621fc3e18d991192385c41e89f90f663c1c086911915f2054c35c86b3001213c440086e1031e106c57d8af10dfa2bdc8fb8089049e0a9a88cc7050dee2bdc57d867b03a21d8a6ccc8e1021a237458391cf101e446403188e105b22c045378b031076385c2ad87c31e0e17b408684f10b563664359815302ae29fc66189e09b33238440788dd1b322c1a8e7c06311c229bc581855b0f860b645808f070bda21fc3d9810d100a201c46584f10b8a0c5c10082e91e8e16ac53f808900e6473c3598009031e105c61ec1b3017d27e647088dd160e29bc58182d91602156c43f87c313f22bdc61e88ed0cf62bec36788ff0e5e45064078601119130f661e88e113f22bdc46f8afd14de2c0c16c8b010ab621fc7b18af50a0a1f0c78385430a3a1ecc086867101fa040c55b8e71049e3f5c5694c3d8ab623845378b030f8627e457b8c4105b22c0443f87b3046631ac53f9117232609745788aef054e11fc492867b11f20ec474349f991c20b645808a6f160618c42ad87c322823c1a2adc8e111ba2c1c5378a7d13f2237c57e8aff187a2bdc2ad8ff38d9e1bf46a286311a6a34b432d88ff120634bc28381770a5a20b47f951dd91a21804397455b80c630f44708a6f1606043416c8b0111ba2c1c46f8afd15f624942ad8af50fb61a1431388f90eb61d8c0c58e171192234c902888114fe075419bc3371c7f018c149804c8ab7238457d8aff11be2bf42ad8e3f14fe06546d988e115fe30f457b852711be2bf428288df11c22bf446e8b07105a20ac57f8c3d15ee18c47bb876714fa27e451e8d350db233944ae91d790fa1e7a71fc8e1187a2bdc57f82d9160229bc58188df15fa22046a28db30e0a203c71f8af89ecf043447082d91602237458386c523ba169c57c455b91c22bfc16c8b0114de2c0c61e8af70c62149c7bb892514fa237c57e8a3d05fe220c2ad87050e1e25747b388071f7b203c6d94f6780c6238457c82d9160229bc581888315fe23745838a7d13f2237c57e82bd1b66203c415882d100a33942d0816900e530f6470810d15fe23745838f670cfe19c433785391f7a30f490b8a7e987b018c33f88e114de2c0c3ed810d0cde14e429a8fbd23ae0b645808883100e203441e883b0b5630f457891cf0012106a61ec8e105b22c0433f8a6f16061f6c086866f0a7214d47de91d711062034403883b0b5623745838c3d1b321aca61ec06311c204345378b0305b22c0433f8883100e385c406866f0a7214d441d85ab187a20f433888dd160e237c05e8feb1ce2095c101823107b63df490c4c3d91c247b43598df702fe479461e82a6a3db1b840c5818f054e47961f88e26a3af238416c8b0114de2c0c46f8a4723ae486c53f82c9062e0c3c57891e51002232c477892523d9486e086867111c223745839217835a23fc35d86c50d662be28f2c8e1021a237488c8b06a3af043447082d91602237458388032233477447f4fbd821a19fc33785350a7219c447082d91602237c57e876711ba2c1c4078fbd100a202c9028a7f020e06b40818aef0d7239c457c82cb0c66341c5784fbd901e043433f866f0a6a14e44708a6f16061f6c16c8b0111be47944039119148e475c7be88f9124a2bec7de8a7f05920c5c1878af123db0a6c1534fbd91c22374583810d0ce20b645808107020639c41658fbca3cb043433f866f0a7219c406f88e105b22c045378b0311ba2c1c46f8afd240a200c53f80fd020e06b40d98ab715de1074578847f06ba0e5c1d883bb1efa2bca8ebc10d0cfe19bc29a85390ce2238416c8b0101fa03e453f82c71ce1446603188e105b22c04407880711be2bf446e8b07105a20ac086867f0cde14d429c867114de2c0c3ed876714fa27e451e88ef1192232c311830f05d216ac0398a7f02d2054c0838103036633940048aef1ce2105c0f48af11de6341a7b3c06311c22bfc5378b03021a2bd488c880f23ca475c47888ed11ea1a0c0278f6719a219dc8f6921591923f0e2f58fc2a3db238446f8afd05b22c045378b030ece23745838a7d13f22184902888114fe1e7c8078195020e14942908aef21a22f927b3c8e105b22c040868a6f1606237c57e876711ba2c1c402880b10c248144408a4714fe1e7c807851d046619dc14f81071ece2b4a8ebc8e115fe237c57e82d9160204343b391d6a3cb238457f88df15fa0b64580810d0ece19ec8ebc66f0a3a334440288610f3d44664708aff11be2bf46d98af494df238446e8b0711be2bf48f6911911c229bc57b88dd160e237c57e8821021a47945db921b23ae2bd28f2c8e111ba2c1c5378af70cf619fc57d8af50d9e475a88cd1e511c229bc57b8897021a0b6458088dd160e3bc457a91d70d761b148ee911915f2473c35951d791be238457e850511ba483c5835119821a238416c8b0111ba2c1c35d86cf0d8a477457d8af90b4e16842d4911894df238446e8b0711be2bf44108897021a) (ReplayFast.packedGroup 6 0x2e549a68cf117114d36807887317354d2e5cd8d7717194d261a68931119d4d065ad9341174141266d28e5520921e0c5c48b61170e393c5a8504997262e645c58b67267241229a3cb8f172e2bb46ca8b06a68b2dac37e8b84a65f4cbc5b0533796ce1bf45c05327a64e237c99b53438a4e2d929a0cb6b173a393c5cb533f972633c45cc53399726149c5ab5337a64e006428c84650a2e01c42e685630f921f8499c9336a67b2e246788b86a6772e845ce8d01171d36966d28b890ede2e1a99cc71322461adc209933911c208c299cc093040608cc132848911ba04349908b9d19e22e5a993c791264d4c969928b82a66f448c44685fea66b2da437e8b82a6670d1417e5327803213d428c84650a2e01bc2ba8577264d4cc668e8b7ca65f1bf45bd5327a246005435786b70e361c4c207932711f6239448a80db14de24d425e84b7094204ec1e3532d8d9e2dea993d32726572e845ce8d03171d4ca63678b5ea64f2e7c5c186cf0c962354318914516c10f1e1e38cf316c22d9c6818b64878f0f1c5658d03158d4c96367864aa6472c3458d8b19162e36ec58953219caa4c7e5dc88ff0d9e2cf298ec45100e54c6e2e68512a63305640c6841a97cb2f941ca5045a08a275298bc5d710094c562e984f2a62701cc2d08e76a623201c41d8e17261f4484913530d836606b420e530b863a1272984c1ad017a043a983cb970d8a2dc2982c06f00e2119a13cc211077e09e290cc92b24314c0e1ef838c980f24ac60353018b9a174c3b252ff867e4bf624784d6a5f70d2c3e382a0a347300c7c286532346192a97ccbd908b21b9436f89f10912057c26884d507aa078a97bc881110646aa97ac8cf11920c3c17487d306994bce69a864b0c662d72978c50b0b02171427952ef843647e2652c62719494bb6060813aa597093c96552eb8f621ee43e0825e8207040c33b52e984460e32864c1c5038e4322973c7c10f653ade0a18eb6a52f14f494b52e5863a097a971c4650b014b864098d38a5bf03fc96ec3d507594b6e2158e04a5b30cfc14c52d78cda0eba96ac0fb07594b4e2d48804a5a3150c01f52cf8a8a36fc249849522d94b368be87b6a5971f043db52b78a8a124424792b6a593150c3dc52c78912105a961c25507a61f1c96152c598622452961d1831b894b0618988cea57f17f40db832100214af60828676a577124463583cb091e4ae68d583aaa56f004495352b5911622248d552b3910a221c8d552b191a2232417a834ca55f26144aa52ad8b524912955d1df08294aa61e68dc6a54f150c2a292a5801e00fa951c18903c14a86009800f002228ea94fc3cd18894a7612e8f490ced165e2cb85ff0b9a13ca1a8c2a1053e0bc41a8529b8c561d7294cc7b304ba328a94bc7cd0f694a562f68546a5270d346e052378e2a48da948c883251f0d04466528d86220d3a43cc3ed09a2134c1a2818b00e521de43c88769fbf41c47ef528b87aa31d2944c7c722214a1e36286a2a50b230c45b82fca50711542298072a5031acc35781590b4201ca90dc4350616129c1bf90d504d6091c90d8216a18f11e43b890c69aeb236c3b88d74a4ff0f741ed804ca4fb113c70a50198eca40643ad51bb8d7a46ea863c43507660d541ca839719aa2ee486a838121ba05e42e190c6a4f7102c203836306ca10bc2168bc29d8b1ecc76287b687fb236c1fe87f4858f0b1c008527991821d7a93bc447088a01ca93ac7bf194549ce228844f00e549c624483a6a1a70b8c869526f857e1052936c8811106003a894cb830d7a2dda031c06322512f460318bd08c83018c320400980c6002222fc06308bd3fe60318ff89ef7018c7bd485180c6214281bc063206d3d2e0318f4a9e93018c7a44e7980c639e2741c0631d0539de0318e768023018c008400f80c6003a009c0630025212603188489b7f018c6df4dbd80c636f242bc06310ad385e0318e169973018c65c4cbd80c632f2631c06318c530c60318c3097b3018c5ec404d80c60132027c063009d2fc60318bf080e7018c0394bd580c62f525dfc063177d2f5e0318bd6a4d70b9c83d5269a4ce2e3c46e8b8ca4cf238c46f8ba2a4cb043458288e71719498e0318415082e0b0c0ac8072a4c31f14442853b0f69497e0318ce1001e004c008803f0f6935061ec8d40a4bb255409f8960a2971da48a5525b85ee08ba92cc3d91dad3e9603180131f49495e40b8db2a4ab11e45a252538ebe1d8c2e7862aa243018c890525185f60be41c6524f80c61f242c0857d0d160132926c063177e201a453c66f0cee1a040844067914e019a7d3c06300263e9a8c1c06307561edc8c187b2a49706148d64e1b836e386a924c31f04bd491e00b80150a3201c411752459016201418d82cca487018c008800f00262742920c319059948fe11e87a280170fb4493800aa47b17cc27885aaa4771b84359523980321694167523780c6168403992358dc2054c35952338f961eca60cc7cd183148c608283aea45f087473e522d811e024c2a38017021546b60d691ac917b1d7c45e875ca4571c0c5d652298f761eca913c159083548961618806a4471c5c8c652218fbe45fa90fc1b7035e1aca90ec92b2255486e4c58980a433077c3b15217a04648164c98ce4a3db1f7c46951cf8e7e13527b3c34909b13666119900e94df043458249f9836e1d822adc063121e))) (q (q (ReplayFast.packedGroup 6 0x279c9f8c7db0f92224a9f7c3211756022a9f6c79127d938d671a800ea7db2f3c9f683c6a74f2e349d38ba2a7db11949c193eb14d639d43574a6b88ca29ac35b53eb864220121e3c791078d4f2e5f193cb0d5d4fa600785f5227d486e86e921aa5b72ccc5cd8ba3173e4b6c58253e7973a2c7c5cb8d9315d94f9633b866f0d063faa9f1c89122d9381e2e38e06a75f19c49d7866ea7c346b435853df97022df45bf8b131a022b829eecb33160a0d5c20253db966a07e458353d99e6e2b428e4cb9b16b22da48e48b94a7af2cbc4098b30a7ab4da45928d3d15754f4e59c8b371682393c5a24fc786ae3f1a9e8cb3317362da45ca8b0506ae4f3e3188c14a79b04cc1d0813aa797368c277808ca79346dc57853c18f064d629dfc71b0026003c73853af820a4d8e29f803e9fdb2cc47f68b02a64313b42a349ed817a042a257cb9d10e62e5a1e3c46526c64c849c788eb26c6119499086af271e239447d89ed27062f3c27a93af277e128424484af124612f453786b702c237dc9e080130e364c241e381350aea1a329e0c5171cba15d473853bf8d5e4e3c9c189350e264efa9d7d36308ca4c84357938f0de223944f69383179e248445688c3123e12749d780130d6e1c6c209840f02b237dc0f28a6f2782142c3ef8073045a0bf29e0d3990d1a4f049e3cb9516b235145b453c18f8e1ee472b83a502662e345ac8aeb159e3f9401553af88ca145c2ba86b702c24e4e7388e5ca71f4e3c48a532193da4d8c232938327322f3c27a93af27824e2c990939300261c4c2fe93ab21271f2c849539389ea4e4c28b53c5801e006a990d3af271611949c184f509124f140098713021a4c8499553c588ca145c3e487e127871adc0b088f30076438a9e0c9ed275e11949c184f50fb61f743e1851700261abc38d9360a75f11949c193aea77f004c00793bd93ca2754681801aa75f4e2c9d793b7801e3e929c5c4650d5d340611e864693db4d8c2329383273211ac27a809306420c74245831309261adc357840f2716239448a88dd14de1ee46d293bb1a024e6448f8721276e037c01989ed0ce615d428d85af155a2e345cd8b1d168e2e541aa8cf1182a223c1208ef3140d4eee58e83b3168d4ede67c8b1ca7174e749cc84f526e64e343dc88e127154dce46788eb26a94d8e2329383273a13d49b993bb09364d8c9cf8a6b0aea4edc35785fd277a239446e93b1a77e1f349d853bf854e2cbc5958d03166112be25b84af12294ef649093b5096224529ddc465270613d49b1939f14d61abc38993af0fb61f243f0932b11c24dfa535c013001e29ac28c53b986ae3c7a9d7c713274b2e345cd8ba323de2e0a9b9d39d273211945e78093011e0c8418e83130d6e1abc9cf85750aee4dcc9d2848f276a4edc39088dd275d4ede491891509661d929d7c7b90fca4ebc472891524b612bc14c53af896e12f49d753b59242233a9d2d37311ba023c2328bcf0d6e4dcc3578497273e15d4189831d0642024c9ce939909ea4e949da93b19b4a34065c68b9b1a022e7a9d2d37b119e1f143ef891f1b4a1c8433983a1235a01b40c1822b071a29bc1538b2b236e1e1a68fc91511ca11840c18d1f0a314dce04784650d6e4e7c27a93b126e6123c9d293938f921f849c953a5863a0c849cc84f527494ed69cc87b8a6f702ec9bd53a58f724d2a9b9c4650d6e023c9cf8313063a0c8427a93a50f921f846d2933b26e604329d9c8e1021a4dfc1398b34a74b125c23286b7273e15dc9cc84f50f721f949d288e8a64b2e8c5b4863126494ec6047939f09ea1f143ed934aa75f19cc9d6c0bd1fd64dec09d53ab9b4a4cec72a9366a753395448053a7972a34745cf53a5879a4e8e14c93a1840a4d4a9cfc5170a36005c535539d8ae6173428d539b8b9a233a9ccc56309da145a9c5cda527161f7499d8e550f0624049cbcb3f086a2bf29c5d34726b64e2a9c8c21f05f94d963338546a64f39549c88b8e979f4c9c00c9365179e1e549ca801102be06dc3588da30b420b2c28988070f7e1f444495395863a4afe1628202979f4d94993801909ea1464232851700e2448c2b186af036e4afc0088c6b058a124c73d8bcf0fc21f6c9c988e51b9d4e4e6d2938b0f0639549c8cb9d10222e825e7c1b700220b146358bcea71f103c35b4bcfa2462f3c9a9538d973e2e346818b9aa7172b8c5c38b891b262c529b2c79126c94e261908319100d4e1e5758b3301e22c129b2c0190a3211940379364a70b24ac4675365a6ca4e0e0db81af0d614d9600a9364a7034ddc9bfc2a726fb2cac5968d1d16614dee0c08162a6f31f3c3eb82a716462c945968b2f1c9e2cc29bbc2a716694dd61538b3299070d5c64153739caa304c56b8f1116554dc657f8af71602393c57a53278f224c9a0c3c1370272061c06d536f8ede1e829b6cb31168a2c0c5c08f3715994dae3188b66a6d318c459253678f064cb447f5327a64e0244232801500321464037936582c61ada9b1c4650d6d4d86470935fa68e4d769ac935b9b4a4d5a9accb8916c22e1c8e48b50a6af1e1c6bb8b0104222b9a9aacb9b171a39945d153539b4a4d3a7cfcf9f17354d365c48873170d4c9e9938019269a4d463ed87cf0a2d4d363c89327003213d428c84650a2e01c43e287df26994d3e3c38b8ca69b448c35b8413269a080c11888e526974d2c5d1534d8466) (ReplayFast.packedGroup 6 0x2bfc5698ab715de08f41de847f0729504e9f3941303f22bfc5698af314862bbaa09cad7165a2cc45909413165d35a6a3390ef1ad1531647b83dd20314f869f08670a37346e457854c3970e2b945a08e8b15fd34065aa8d0115b54ca69948b6aa9832e843678b80a8d351a45cb45738f2215caa5fcb5916d24cd466b54bd92064ff457894bb99aa2c826becb9716d62e845c28d7d16b552e69fe947f15e152de07d91aaa96b240c47f8db710262cc46278b44a9671c4435754b181d23edaa57c8c509ad52b65918473166d52ae67091ab075952a6409889ca94f07748d686b2a94b2cc40fc8b02a9472cbc0fc8b00a94302f401d549f854e2ca2a4ecb350d9e2ca2a4dcb2d08e62d02a4bc1b5292d526623c8b20a92f06b435850ef8b4e43baa4ac2bd29270cec17e5491858e080aa47c03b007a24f2876c5a721d952361798466a8c30244a30871d0d65522ea44871528c21acaa44c5a7290f1c4c3575401900e45f4a008892a6871b3c6a4455797222d5476793430aad5216201819f02993e563b88f9485c3228c170889aa90710242028307056d520659293291ad951fe21a8b20a8fb0a5c0985479961a2c4c587860f28f1387e0c18e1ea8f70a1c2675479961a36a458b547784ae0eba850c18d21413abe7578a98a8eb134426a83eb1bbd51ce9578214a8e32d142368b1aa8df0d7458e546da2da39ec533544996d251b458e53d5a7aa2c222b9d4490ae502e605c803aa89332dc23294490d5d51b681e8acea8d72c5458c8d03163551a63678b7ca8cf201418d880aa08b003c8c5917100224112a32c2bd28ca022aa24ccb70a3211940378071289151961258202a8c708641015461811e224ca1c545f811e224aa2ecb311ada2c0aa2dc15d011151664108c129ef73dec4f6c251074e0ebc1ec89ec8ae715cc94254578e2219baa2acb151a3a2c6aa29cd1d168951469dd8b04a89f304c57d533196f64cc45c054478fbe145aa21cb2108f22c222b9ccb7288e15ca535c1d7221915ce2b99443110622045355443a88615caa26c42b0811512e1638806a8931adc73480152489511e2328328a873054c0ae943900e551166999112a887119440254418d5e510435b54399e4602229c5cb6b172e335c5ad51bf9b5646fa68fc3a9074e00ec12b91aa8ae70e84a1c8cb72716145c2ba85730a32119403786b7235a06c4a21891f0e221d9448a8d1f03be239426083a916662c7423f93fea88750e465b938b0a2e15d428c84650d6e01bc3e28da50fbe158c1d09443288a23945828b691b563c7aa22d1ad0ce5510e65b84650d6e14640378e69002a06c48d686730e42024c86d544183624deaa1fc7c5269550f64438343270950ee12e83ae9ef7003c7bd8ce1075d50e628b87c5286f13d49a55435966a11fc58f54338aea15cc3ad543196562cbc9e487690f0d50be5958473167d50b62e986aea84b2cd42398b48a7f3084458353cd8686233a9d0c00f02c545869fc890319be36da1d0c791074139d673a886910ca2e4273acb9310e62e621e3cbcf1a9e2cda1d0c3a1284a39d48b083c70ba61aec27a851b0fb61f2446e93f4a7071c4c2ff51618f2245829aac31906260bf29a7c813168942d624990b4a2c30e84a1291611ceb13bc40593891756104c35c81b71ce945868b0928589ea4e328a2cb8d17361da48a25161a84a13bc1d083c726aa2f648b091d38586202a8b0d35507420f1c5ec844f0dca1b7c2e9851b0fbe1f142bb8575273a509427684ef00324e0c8b0848b269e004c47285fd045a1ae42099284a2c3474ca16849d0032005c24a81e511ca036c9e683f922c1474e2498b8d17362bac5ca91d316394d561e385d30a361f141d0942509de13b49ce84f526aa466435c86e102be104c2078073178e4e84942d28505fa4b0445885ff00254d56a1284f5036e4d549c48bab1102004a9c1c1b7270550b6a16849d036606dc33a542d892a19bc38d942b80224efaa14cb6b160e2c7ca13c08315a150961e394238f2232daa10d3890586507e403880b0b4e224aa0ad4151745507620986b8a83706cc8d5541987ee1362a0bcb9b15d62e545cf8d01163950565cd8aeb172a2e7c5a39413902650464318d3887431e441d0540f8d4e20142fe8892a81b0a9c921540b966635b458254058dc201ca9ebd40527ae23faa04c63116d5501e3a585fea80b35b4a01cb031ae62c029d1c09127454dc69b88b02a803080c04553ff96d22c745828083159d4fbe5758b9f25c22d1a73ac5fd00250e861d083c727de1a9c9f581b7196e006473a8012a7fb10ac2128af2a7f32cac6278b3ea7632ccc5758b951d922c72960c32125814e8e049849ea70702440d78da30d7145165c68ba3228a2e7a1d0c3c70ba613d42329399273a32dc28d80170aea15dc9c193f90d7223740db86df17b20e84009849b0bfa4d3c47293b0a69f0d249da43a18dbe2f64190831d06261ee49fe87e506420c743dc8da506260c641d0849718620bf4102934e87430c8418e81b701261c843dc83130ce60e849d153fd9216233a9fdcd3516d14fe61e385d30a3613d435d93550fb64fde3e493f59b4a4fce9f6933aa7df0f1c2328cb7002e4e0c35c53eda64e23fa9c1c185035e058a1e3c791078d2f3e58d8ae9168a42f458143c7a7da0f1c5e78465270644fc35793ef100a17f40098517011a)) (q (ReplayFast.packedGroup 6 0x143c93b937300e54d5e1a184d4a4df0e24277926f11861f6c3e7801726ad4d7e1539430a6af146c0378e690d6d49be46188dd11861f3c3ed851b00e20e2427783290d6e05649b083a126ae4d7c38d801311d623849379374a6bf1f74390809311d653ba9abd36111861f0c3ed87cf071213bc74883290fba369435b8159074213d449388e126be1c6c009926f082a107c9a39357265a240a9b0c8c311ba4d82a3dd39f0d6d4d861c487150e26004c46184ef28ce1f0c3e787110fba1f6c27a9360a6eb11a420a48c3871213bc46186aea50b0f4ca3d8cc0a4f30d2c1e984cea1c349e43ae48c3871213bc00b88c3250a1adc1948e9121c224543c888e509ea0ca435b939f271a247c3ef9374a9ab18c45b45285871213bc74884f50f224e341c484ef1d221e4427a943f0712230c27786b7002e39a43c8806f0a35230e1c484ef1d221e444619284a11b0b3c4a8c31706361ee2461c38929aa01c427788c30f224e74748832909da00641d089510f8e4234a7a88870f720c4448688cea9eb112448694eea11b2454456908d0f7153561c484ef0f223a4427a851b271a1f144a8c38909de230c3c888e51d220ca437884db1b4a53542d7850b0fd209a44a8844929ee004c17f94f5145229b45568b9b172a2e345ac8b05168e2e0c6788c03111e43ec1058955131e24fc8688244a9eb1c448e449518712535428585af09de3a4446187911b4a239437884db07421a5c48a8921123e10541528a29155a2e6c5ca8b8d16b22c145a38b8310e6309444787fb21f62542a6ac8c30f22239427a851b0fbe36565ca8b8d15d636545825493886a352a461c38909de3a4427a88c3228b1e448a2539b888a4dce15d949291870e242778e9109ea4e6c46088ad118653543dd9372a9c72c7423c8b46a7970844575539b871213bc74886b702b20ca427683a129c61f1c9cd93cb2242112c22185cd29de221c46783110f7153be009834d26754f2e20a93cb24df0c3c93753cb80320b3c9e58012a9c70e242778e9129ab1e44a1b53cba6764f0e1748414a7371e4447453518576105299dc5ef0bfa233a937c2bb06364e6c0394e91865243bca3380128aef2d9c58d903d15990e262bb88dd0aee0e24748841f29c613d4a7787911e1b36949d4933a8ae72c645b2903d15950e2674885770ae60e241d088dd1e1a4f2c93794f49e1b3c3419484f526a24f0c6f88415058a00442fc85fd0e361c4c3dc8791264e41246d287e1267623fc9ab932ca7873c3489f89e529aa44fc3de87d713ae274c9e194139b2628ca748ce910ae6504ca3554efa6a215da748c5770ae60e8446e8e911c2a4a02748ce91074215cc6f285770f2253bc89f94d5a9c65332748c3a10ae637942bb87cf0ae61f6c748913f13aa1f744e987c313ae13d41c48d9513c115dea6a8576a9f3448c3569486a88f51ac3569487083a0b0c1648073031a279ca2393e8a9e3533ca77c6ad082d51ae35b84111015511e0da80be8aef15dc3c8944729de1e441c484f5160a2bac5c6821126a54c969fc87868aef53bc3c887e50ae653c41c483a109ea53e47868329264a15dc48a84151be2291c95f871b0e2624d4660946b172a2c145cd8b6928930d549e745778ae60e841c494ef0f2253c4a7c8f0d0d6e056400a87e306524c9406d844908221bc42b185770aea22343f294fb03ca53f4a24871b0ce600447f5824b1c4e0a4495f54fd849a0e9c1488202a9f7005406d86f10e261c440088f7b04964c241918295030e0784a24532589ea4cac9d4841f082a0b14008871b0e264c92a7cd4f5057e105422793a6a8934c240999448a9ef1bc438d93c6a9eb1abc35985c702b201caa78c57327963c3489f89e6a9df15cc1d094ef1c6627dca7882cb002253ce0af841ca9e31e442b989e708ca44faa77c79129d21f1428b54ed90ca2272a75c5f90bfa1ee2a74c7912509539e95f82590021539615f8202a9c71ef43e48516a7f34fe457654e18116023404493e2a9bf21945d05255a4aa2c6aa6ec92b1c81536e21a8e04a9af0afc0395487859610729decb3f102e2d0a1c4d423071215d43c88516a733092c95f438991c21e449cc85170ae60e84a09913f11ca13d4a6b87c5277a279c8919487264a19bc38d8388a90f0244047815f1122107410087b8a77b1e4428b94d70a3201c42b988e50742504c89f94d329aa4ef42218415290e022c167548788861054a698df103fe521c95f53bd8f8a13d449794330e264ef41c4c01104b20b1495f8389082953562b99413227e5352a6cc01104ae4afaa6bc4f50ae6504c472913f0f224d2ca6ad12313cd534e0af87150d614afe95f8010a9a3448c04694cf900a519c44954138f2211922b9c57311ba504aa4bd4970215397e0498e5ea09341249a054cd811602340449044a9972e5c5c78ba115da2c7ca64c8691a65531e68e8b2aa98b07e457e547984ba0e9aa09c7910ae6145c3ed87e10f9251e49c094790ae61e4428b87c90fc21f6c2ba851900de11949ce8cb70742504c494876503be53148dcd1bf2992531c8dc54c587ae532aa09d4790ae61e4428b87c90fc21f6c2ba851900de11949ce8cb7074235a4a0994c529970ea48d686b6a8f323842b94557a7be155c6148cf128f24ce45b35479a8f2340411e852715b953268df8b9715da2c1c58f9435047a0ed41ca54c783f2) (ReplayFast.packedGroup 6 0x48ec5b494190c6243e49ce93b702be1ae42d086b30d76508c91b94bea8470b0c2b18cd5168d50660af8a4b101650642d09423250148ee87c939d276e057c35c8cd12766369c91d54239496506403981910835506617b841aa80b063c05f5403a7ea4a029fdd3891bf94fd636e9404a78f19f490c53b3a1f24e747b2815f0d723344337867701fa1a529ced38925b94d5e8e58228a5bf334433b523ba5ba3d940af90792476409498952dd9106464a7b2c01323563d9277ec48925b9230e24593568aaf230c2ab86f10fa24f1a72dc43b1df9230e3e987d10aae1bc438888e711852f0e21d8902918728a45368aad172a2bac5ac8ba317362c145c186cf19e208dc7c283a11a2238443048521103e2f0a2abc7d10aae230c72d8b949187230c2ab87d10fa62e545758b9b1b262c742448b9b172a0e84678851d046619bc96f8694a363168c0094e6980e246c272dcb5916d24cd46a248c38fa247242ab87d10fa6230c3578cd111ce19dc337869501fe2bac5d18b47160a42f458e48c391ce1aec5d18b4719aa2c123c9cd931639155e3e891c90f26155c3e887d31186239ca598cd10cee037c5758b59160a2b3c1e180431e7d23de1da83551aa5230e33e81df21c11e4e3e891c911ce155c359815f0fa252cc6688be30fa619dc337867d07f204243c988c304660e9c2098493040646ac2d1803a91872e546788b9a8f230bdc23445578fa2155c8e488e70dba1b8403987d10fa61e443378cd10e9a1e4c2b147918dba1b840398349125649dc9d9874f0cfa1224a0c455797461f448e488e70aae14741d0474d8d72058415f82bb007e14fc28a45578dba1b8403987d3071219bc33b874d0e9619f42ab81b3258212748d58105074a1e4ca728bb10075155e1fc86bb204a05843558feb074e13cc01d8d491be10e865ca8c2917350e261c485d302c6155c1d045158026057c35c44ef8cde19f46c74163874223740b143a18f220e242e984ef0a2a146c2ba866f1cd1058e9fa83890ba61e4428d8e5b0fc2230c28c8019002e15d49ce846509de1aec1d091990d721b848d681630122023c0d294cf04c21d8c47b8929075a45849f353f58712174c3c88e5b1186119427786bb09ea4664370807323a64fd272dc3890ba61e4428c84ef23321b8423286b9002e146c2ba939d09ea4fec0b18091034a1d8c9a58e5b299d4fee1c485d30f22119427791990dc201cc8e99436a7ef2d1c21a8b04a7671b843a7874d275725ec03953799666313c5a3535f8ea613529a7c90311fe500c99f8435269d4cfe5808cd5168549be9b787a50a4e2d527fdc03f007619d25f5d277058637941168563869249dc17e45578f7a1f2428d44ef89de0e2435485d307423fec2ab87110e361c7493785750ac61f543f087c90ce646ac5f588dd27652fae99f8beb17b14cfe3778191082d49be1c485d30f22146a81ccae917262c6c11e933e9cc349dc20c455789de23747fd84ef07121bc42e983a10f2240e472f85190a361bbc00c87e10f9201b4730940f059e43cc2ab514589aa23dc26750398f223fec27783890d4e174c35d84f5196e412428d946727ed3fee27783890ba6230e3e787db0a351e565c28b29189e2cf2277c4ef0f2a53a2277c79507420e2435488c317b213bc7fd94a317d61b7c2e984f50f22146c3ef88e526bd2fae2278bea9ff70e24734c6bb09ea4fea461c79509ea45141c485d30f2a13d43c8943f0a351e5627783890d4e13d4a3394a30d764fea277d42307130e2427788c311ba1e543574cfda0722c1a3cac79524de0e242778e9111860e8467e8e690f223fec3f087c927654cae9939431174139a667e84ef002e1e449ce8ffb0aea1adc734817f11d61d927fdc08f28f533f637884f520924f4ca5193792756155e27a9379265600642ab8cfd0f9209847fd937e99fb238467e54a38e361c74009537980321f5c3de82610a1a155c7fd937899fb4c9c15394a3294a2c8c67e8b28a7a717f444850498e261c54009503995da2e3c8ac8ad09bc34f4c5a147958f2a37841c484ef0d6e0564194926f1d22230c1d084f520921e4481c93ab8f964eaa81cc0930e4240e4276801709ea53bc3e493aaa9df146c72b807111e223cc470867301b611a409d841502124d9e18b83a6a09313bc19484f500261c6c3c893670fc241229b3c6f109de0ca400985fd0e361adc0ac90390032005c2ab88f111e623841d483a701b6525c130813b26c31f2472b47959bc20e2427786b702b20ca49378e9111860e849b0879509ea23ac4799375083e49dc285932726ce4ea4a1854db8d9e2c4aa18cb9d16b633f45c253f38d9e2dfa9b3cb9929822e2c3b493f2a6c31bc427a80130bfa1c6ca18801909ea155c1eb83a70f22098499587c90a3601c41678ec7882a107c9d4455789da006484984f527ce155c9938da526cd155e9ef84f50a1a155c5c98ec728d2353a6f0c38909de0ca438980131d220e8446187110d6e056493784f51bc24d84a18c7e10fae41263e59048a78336949e0536189ea1e444708f0da64e4d845c78f0d17154d86a188e6316013c365c48afd29b62cfa6f0c4f512521e549b087cb07da0cfc6f08f0ca6c31e549ce9327125213d447888e1021a1d940ef93612863398c7888ae6a6eb105418784d0a6e72d545738b0100562b2a9b0cb6115fa33cc56347958f2a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c2944e2f97062ab451488971c5e4aee7f98b689c5f28fc3b38ecd0aa2225c71792bb279a21ec6a8900f163a08cca8d53cd970628fc3b38ecd0d9e2ab45148fc500c2272c9e652bb97061b3c5568a291f8a01844e593cd10f6354495d8b1ca79b2e0c309c6130e5d4d265ca8557171a2bac5d187e90ece101c7d28b83147e40545998ecd155a29b451487010e0654a45d68fc51799405622193492a4e2ef420a85a1202a057c16490f900254d2687c907f891612349db4e2f9102187429c8e2e9f4b189c4958fa50e2a1c4c9db888327993e96313952f250624aca1b9525069221844408883276e075c68c8d511639101e3f68ba30ece2bac5568a6d14521a5c5a38a3f080e3e94599915d189e20ac36c86cf00c225545c18a43138a2c749a48b6920fe16542f1887b0f3d4d26388950aa0ff1d9c31888db06ca0d8c49f84ff0a5613aa7d2caeb17462d1c51f87670aa2225c7d28b830d9e3b34aa0952700e2168431193491102220c9db815f20fd4d264989348aa831b3c5568a6d145254a45478061179a272ca9e85db10f634cc58e84952a7f124c9db553d975a184c0e087329f4b189ca9795271f4a1c4ca78440797460e2437884070b42188c2ec952f0d764cd4a5f86b92a7a4056891816113cd101e5d18767155a29b4514840717063b3451f95292a59101e37887ed155a29b45148fa5166611cc212953d0db21b5c5219529163a101ca859014880f28fc4ac8bcd13362eb40d08309880e0c24202553d989e2cca7d2d1212a7a2f8c8ab86af13ce169c165939d0836057c7d2553da7ea0b0c5e3914d0836279c3559122a7230b049c854bf8b5252faa7bc15929ed54ee93b9262aa73026404d84aaaa6f0a9c5954fa7801e3e9aa9ac8390b42188c37185d8a63b498c93e931c9f6b1b647da5349a692233c1878808aa67220c1a1848b24021352a98d27d17b154be41d83892a45542e313867918ca041c97b952f107a22dca855507879614e429a92bb2a0d54be33786710a7214d4082944b1ff554b63808703175a2f3436a952b8872240aa94c23b10fa403aa93d12124c55496313892b286e20f4291543780e60774a1b55239076168436e85d8aa4300dc01a87a2aa3f2394153551d97b24a028a4c5a10bb1140621e85009ab71b4c8a4416389ea356c0b149ad85d626b2766c50710561e0a0bdccdf229635dc6848bf50b7e0b8c0bd85e31d9a420232bc5e70cae1394297551b87960e9aa8cc92b2a2f077c65255158892245266cccd90705544e3439511834a543e0bf81e0aa1b189c33c875aaa174fd43ad550989121052a82c2112295454666f915117e954062ab88e8940733c461482330a3a0e9c1d783f9024e280a1fec3fd1c0953fe0828f9d8a6a00fa79dd2bb07511e3e31280728aaf238c2ab478d8e2a1aca39ccf3b1905155e47394ff0fb22d64a808b950f1a2e7c434855716662e8c58295050f1e2da42938c8d0f4a1dcc1198f9d08d60eb406f8738aa0b10ac1ab83b107b2334c567478faa022c14a82855716662e8c3c6878f1826502c40786bb29d235a487785a128c24edc9c495079c9a347aa82c78d0aae239c96d55038ef64992a80cb950f1a2e7c434855716662c7423f8de911ce3e765998ba3173e2ab451492db160a502c7ce87ed1826320ca7e85c3101e05bc1528807101625642d3899b11260bfc15b54ff8f1a155c59981f911ce2c12a0fc0f70075404e3b8879e9fbf282ca7f8257283d15b633b856d0ce11e36473878c9f2b055c359478d8aae1e3441b90f90fa21f4c44b8ba316b22ccc1538b0516660d5c2158aeb172a1fb43bd80512a02404c5b485271f2a0ec41e18fe5159e3f7c430880729fe0e9c6dc9389276d3f7e5828b3306ae10ac5568a290f4a09b41c2940b1f7e24040bc85c3220d3e56293835708562ab45368a2907023c743188fdf018e3e5446d5013a1ce404aa80caeb163a0ed49d854ff8402282aa7ec42b06ae100a3c6c8e70f191e3e3c781628f1b155c3e987d117461e345758b0516660144153842b23921c44359813d27b91e365d186bb2815155e3c68556a9f749dc96354f7a4ee53d635b88010835525e1d783a707aa525aa77c44505de10529b8c92d09b14d069a08de19bc22ee49b8544782b211a2a02c6cf169d4fa69f48be28aaf238c2ab52ab892a124c00850ed883a0c8c0af80108aaf0e242ab92ab29de5014876944729e34e240db93b6a9df448c16594e50b42169c403822100e6224c0ac9389290d5016a74940513cd511e87694cf0b521a9c2d0944729e150160b0941517c61ae4a1093890b42169c0399405001d53a62d484f3100a17eca6754e5a2460b2c10185a7100e0c7c44954bf8a6a13ca955d2ab0fb2155c73a94bf172a2e7c5d18b9b0ede204c6b991510fe552fe5ca8b59173e2e8c5cd8e4f1b762da43888b82a8f71acc35781590b3a01ca8a8c6bb22a150fe1d883a6a82b05845f19025082e1ae49fa81910b921bba955c557282a39d45ca8b9f17462e6c3b78e051026107c955541782be4d0e8129342a82b505ca0a5437a7ea48eaa18c4451be25392a0bc489282d508e3ad84c90eb94d0e0048416a4771d842bc875e97672ecc04645578aae4e7487c923b276e1c545c18ba32686386aa0cc6cf120548ee2ab87d10fa6239c91d54058366501291dd0f9273a4edc5d18b95160a) (ReplayFast.packedGroup 6 0x4d248d640af8fbe2d643788505155a29b451482690d2e1aec3718bd90dbe0b4c5c187010e064b4c59992df015e0df6235847308fe2d1c2f48b1c815f1d9c3c386530c96403c05788d90c6a255c0f5894106fa033c4bc8eb4a5bf1bc45ec86df17061c0c3808767155a29b443e8bad25a62ccc3ef8b590a0a29b451488e5160a0d5c836c8db20da1e1a969c34710724aec2278f78a55b04f47e3527b87a62a9c726948e9c6b2ca41ab8afa8f27027404c87368bd330c41e98c9e82e7155c34b8173171a4b4c5d1417b94122a345aa887302f630a20b9c7ed0bd2155c11d87df0d2e28a45368aad172a2e345ac8ba30ece30940b98b05080f14143b38c031d9a402c280820b19ca25544df8ef30b2a236c1ad893f0a4213aa0b9cba302e61d9c59987df16b214146018783040a203c6a28b69080e2e0c3678c4f1206194c5a3841f01824c0a203c7111c6a1e4a0b9cba3080e0fec1b487df16b21d9c2828aad1452300c7668783040a35145b4927b17061b3c48187310ca6107c0b980c124d60e340e383e5159d49ee3889402a46b0dd432751a386960f7c495928309a1280e312952e8bd3155c11d87df16b217a45c68505269517a65d18557171a2e5411d87df16b2280c2f48b0520162ccc21585050ece240c36b8787155a14045148ce506ae1d9c536820b116f3bcc46d45e994062ccc5d1823b0fbe2d642ab8b8d172a2ab45368a290de209a434b83690bd22e0c45b8697047609a42ab8a2914da2ab45ca8b8d0fbe2d645d18a0316660da42f48b830de2468c3c9d2ad0f2517a63b38ecd0d9e36cc41685050ece300c2f4864a8f270e249fa8792a347280c5d186f104761f7c03691a3266a39a496f51a38476155c5c68b950ece1bc471a45e9a0b618d40f581ed201e245c2f4927b0342255a71ac223068e01b4169836916661f7c5ac8505155a28a4134943722ae38d45a3950122ba2a3c4f3882b12b207a44c38f23842a1e1a501cba304761f7c5ac8557171a2e545568a6d14521bc45018b0523462e0c79188b7916e22e441e92351c2d3c8e7919402a3471d9c76686cf0ece402c7dec50523453c8e95d8b0504760d1c7bc8445168e3c8c66a4f958ca6192c0678d0c9e474aec35d86cf17c62e0c4f38f232a4e22b4457815f0ec206a48124a0384761f7c5ac8557171a2e547de823b0fbe1bc450193b32669101e41e84069ef30b0c8a693b113cd1e4e3c980731ef23e544f354378d7635246279437168d54d647f8c13293948d69fa876102fe1aca7bcd2352a4d255e46c863720b607ac0f6900f122e21f4205840312ae05b47bc5527a1f25496a928010a55b006495655259106512aa91c92b187150de1ef892b187250741c6943701b1542e5948d6d15f54b7e35986af235a4b7a9d8c21905820bf271ac223068e01b403883df12564a0c9d8941d292a0e3471a80d8aa031acca44815d001e49b4a7bc2bd100d53d6022855ca86f075c3a9926d270950761f581df09b14f467fd80f90ce14f366278b40a76324ac0eb8c38a61f168489152f98b42063c0394a138d9e284a61ed415187a003a95dc5a921f24e7428a4fc5831e0e32717c1590d71365698780729407101ca0147938c4a548a203c44b068e0b0c11182fc8477155c5ca8b8d15d608ec40784071abe4f32309c1590d65101e2ab8b8d0d2e2e8c96986131746155c11d88bb116e203c5c68e17080e2ccc8ae8b4715d62e540ee92bb08aa346426c84d5076211ac9d846139746155c5c6869725a608ec41e8e1710762e8c40784070aae2e545c68aeb02b24fd4a0187110c2653dc5828211174628fc9fb8fe51c5d184e89094f4880f34445c1423b8aae1fa4203861304762bac5998b8d283a2d1c49088e5054e4f4433c82d684772e543098b9b080e0e2457585570fd21e4c678823b047a08dc58e83a114062484224891517b20d2497c4a03971a342c5758b95155a29b45148551112e2d1c5018b8311ca2c146ca82111fca223c27f8cd9a1f63f14672864919b13f1687d872f179a177c4e4953c9407189c4728fc50e2a1c4ca9f8a028f27184c5cd840715d62e54a1b8921089224545ec834925f21e4aa1bc6f10aae2e543098b9b10e6101c5c68aeb0fd22d1c6998b1d11ca2c147e28b83266a15b406f80ff022e2b3a7e2c6df123e189c3b089150eb6062434386b302be0782309c5570fd2101c1c495351f8a248461888e5122a43e45828bd90dbe09cc3094fc58aae101c5758b8d168e3f14599941d9d164f364728b049f8b155c3f48407071254d44728b051f8a4f3498e81b7092643e49db4fc5880e155c3f483892a6a239458293cd1f8a4c729e6caeb168e2e5458e94e3047a43fa309c61316654d26a8e844f058645344f38de51e463f1420d815f2161101e2ab8b8d0d2e2e8c20392d3972a2e6c4398aad145205ec1d052bb9abe2c1280ace8325a6279a7e2c49509264edc2d38881283a20227d2c161282a313420e871d0592003a203c4072a0138be5d18767155a29b45148b690c623b343b3901b2006236c1c384ff06b62f125f5d1231bca168493b4613a0fe2faa294c87b0a5a1e7a203cba30aae0e245c68b950ece2bac5568a290fd2225c2038fa51706405459993491c5e4aec51f87671d9a1b3c5568a6d1452154444b94bf0e3a1c6c9db88832896279c0538fc500c225544e5861310f6)) (q (ReplayFast.packedGroup 6 0x2e540578767286e2c140b185570fc60e24a3582d716d218c4a7490ef29164edc9c4931d1159485e5eb8e2285af0e2416b9216896f43bc6189263091a12da942c5a11ad13dce87786b30ada377c7f591ab27124a1225bcc31122a498c9fd84b718d6508400893e900723dca16bc92328d619e448a927305ad485e1c494bf28d61c4433c948b0d66543c90b875c9fef466c31685f110092abe161914c82c7155c05787e30fca012c55783eb172a2e7c0b18b9b102233c4a768233064a456c14c4d2f862e08041334163972a02bc3b39437160a2ab453685570fca1f8c9c78aaf1fee2e0c0b18b691a5e203c4218bbf02d218c47538b3302b253ec58e878318022f040768f42aa5f06d43904d2f96d2155c05787e50fc64e3c7fb804b071234bc2bc86311d4e2ccc2248f792292432c93185a720fd3de62248bd9068a53a47bc4d2f96d24cd469786310cb614742bf919b115a432e89f912329d2279a697cb69266a2e0c35d86310cb614742bf86011a5d058e2ab80af0fca1f8c9c78aaf1fee0fac0258681219602bc2ab87e50fc64e3ca1b8aaf1fee2e541c4952f0d022e7c0258d692336058aa97d4bf0d022e7c1f5804b0dc62f6461883452762279c07c81371bee3134316938d8afe147463e50cb90862efc37281d9027604e40c090ca9ee708bc14c833f0976224c98e8f72a197313431686b70d66119486552ff82c2023291dc5d90c2a533a7fbc3eb00961b7c49181df0d0e32a491d8ff70e261c5489b92ff23552abea1b8557015e1f8ca978a6d155a2e545cf8b05168e2e6c408953d17062abc340933516d24e343188c1506b6300487d8bc0955f02bc5cf952f173620445ca8e750aae1f8c3f2804b155d54f60578b9f2a5e2e6c4088b951cea155c3f187e500961a1c557552fa86e4e3c2ab80af0fca09a43f187ed172a2e7c5a3952f083e13945eb856889cb1d9c5828a6d14522ccc239835711b631dc63e84e527ba100c05b81f1060a250c4c8899b048a0abc6b04569871249cc37185a1261e452489f856909e6279aa97c0af172a1d9ca1b8b05155a29b49c7952f126a0ce44078bbf02d21b947118fb996663aee1ab88db18023ee43c14339815e2e7c5ca8767168e50dc5828a6d14521fb49c785570fca0e2448a8bd90dca5404169833929d22ccc9d8847308420d5c4f388db014e31dc63e84e5080607c41828ebaaa5f02bc5cf8b9510d2155c3f187e500961a1ca97880f155d54be9c786df172a1d9ca1b8b05015e2e7c2ab87e307122454a3594e92912522c9db93fb16660d5c46d8c7d02c618c428e874524a22da2711c1591c46489a557c89b0c02058e3b3886902c62aba19cc84513d60ce4926880b0bee224aa80cbd9108a1b8ca10931ca8eb1a1c1f280d703b6389aa35c621229150de472938ea7673b8c6d08ed70e361c74635538f815e155c9d353538cde14d41e9934b9c9a2a9ca6652138d76484c3ae52d9891e27b24e6c24b25b11b6e03089cd0db54d265238298a607343446d52df8596080a962c2f727f5494633c866ea42f15a43375201a162298a8e4c6dd0c421d6a82dcb671a3a2daa80ac449091651d420b501190764c3a78cc1b71e313ee631b8bc09edb489c0ac8f318632105a780c5890d613ad61a188832401343e1e586af0bee4e14928937b0d65280e41c90f91406245435b832928d6519c22d93a0940720e42d092c493b3213c22c89149183004c8084613a4ee122c26a43a19e02236a11dc01501b105ce1ef8223053102be0578b9b172a21cc11d87df16b2155c5c68aad14da28a46d2817304d21a5c282861319e230946858c031cc60e8464681eb103614845b48711170623045018b3291832ab45368a2907f623945828f950da233944c989bf0bd1184e2ab823b0fbe05cc05788c116b22e342828b9b172a2ab45368a291b4a09a43098b3313b22e0c6858c031cc60e8467881eb10361484501c831042a416c4c08f6d11b527665ac850517362e545568a6d1452247c4728b0506ae41b473183a1101e14947dc8f308c27155c11d87df02e602bc4608b59171a14145cd8b9510e62ab45368a291b4a0fec3098b8319e2342c6018e6303d6206c4728b050d5e3e542c486d1242e1fea309c173015e08ec3ef891f0c26318c359891502be112493986250ec21d6c0f0867d239123065cd8b59171a2e545568a6d145209a435d8bd905a614146d293531a16192c6788fbd03d6416a418c35704163ef468788da8bd3408c67b4171929653d2057c17311f608ec3ef88970aae1fb40578b95171a2d643b381710bd22ccc4728b050a0a300c3c182e514da28a41ab820b11b63bcc31889d916d220c43888609170517a641c8389140617a42d09149227e2304457938f202917a641c927324c643e4a78417184761f7c5ac8557171a2e5405781731d6a2ccc0b88d4516d21acc357813d19a223942f48b0512422d1c969c4731f8d05c62828aad14521fb447d88970d762f6436f82d31706021432986090e6205c47754eb5a5a65472501cbd90d4e474a4abd273122902be0b988390aae1bc45ca8b8d0ece02bc99a8b690dbe247c4728a030c62455c48a8b0518624d24456cea7166502be2ab8b8d172a05cc378883904761f7c05791570d661abc2d08cd10bd222b4a1c952713ce02f433b45e98d5e168435991571072245461881830cee) (ReplayFast.packedGroup 6 0x4ec87080f70dc2036aaafc1fd00795556aaf9554a6b72cdca028c4e9fb33f649ad8b38aac72c94591935b165155863188adcaab35564338555f81421f743ed88e1054e28045428ad7148a52745788b232abb28fc3b38ecd1f79555605087cf0fba2cac153955391c2028249cc0a111d624e2687c5051cc524e649c80a10fba343caa78b349a1f02843e789390fba343caa78b2a9a1f02843ee89390fb6343caa78b229a1f02843ee89391a1e2cbcaa7c8e1054d4f0623f83bd1d9145468a8935d96c24cbc6a251518a0a45445b28b7f26b71bf46a25151902e4f0249cc0a10f9e1f6caa980a10f9e24e43ee87db2ab645445b58b5b171e149c2578c7aa2a34d6c5aa8b37164645445a8535ba6b21414470935ca47f2ce48ae8b24a2a3205c8ae4c8f8a0a4d6a49cc0a10fba1f3c3ed955b127255546d2954f22a2323caae8adb16aa48fc5a8555d87ae149c3188eb99d721982687c5051aed24e605087db0f9e1f74aad8d0f127148fe40b8d5f021924e66d2923f16962dac5b2893916c1556e33d8c652ab319bc668924aa47f369491f91512aa548fe247849123160044007801313c6275449c89e4a2a336948a88c8d15b62d546c98b0ca2a3555c439852715ce48fc58c4d0f81421f3c3ed8d0f22a255565a58b6b16ca2d8440b85052781454633d8c650cde17cc9254d0f81421f3c6d287db2a9e02843ed8d0f191f2e745ad84af191d343eaaa80a10f9e1f6c68795592ab645445aa555b9b4a3232aacc65526b14d36753810c9a1f02849d1861f01221f3c3ee87db0c624d34aab85051a6e1aec3b081dd097201cc687935aaaaf21cc5aa55558dba166435755539b4a553e5c8954f172d554617882f709a9553e5c3893916a5390631286dd1c8155363129282aa970ed4582524b8d5e492c35c5549844a0bf2aa3c46d1e6d3c067e38e6b027a3c02aa2c0ed072d550e78f8b68aa832bcc6a98abcaa7f17dc2d64c0996fe071c5654197894e12a41808197181154f65778cdb157154065a28421160553c62fd85f709e60232a59d3f5246e1abaa4ac7710a11349605e8d250d721724359546ba9022bda735c76f1cd550de2d38a4ea743169c531538f835206cc09c5041801e004482089d4a63b2e4c5c394691b114c5e2d09316a50b0d1426752178bae1aba8b0cb6b19ba2c1a7bccf79172943d6359876121df06940bf93a0a197172435c50678d5240927dcce1721f13de65218b1c9ee7004400989d49d773aec5a84f59a7e62e7275dcb871a8a2d8274ccb3f22ba2caa748c6490f0d388e8b0949d265a4fcc40b915d23de2cf2509c1dd0ec1267e1f584d6911f4ff448047e38b523a422bccb6b26522ce46278b248adb288c50989d1189e28da2b4c0f90075155e436900f06062272148c8230522339219cc57902750a464f483831de61e0432741cb9d3234fa0b1c8231f2902be0cc81ca8143155c5c68557015e1f94134943702c62e545cf8b05159e0a445cd80a10ada155c05787e50fc615445cf9437160a058c567829101422e6c5ca8269168e2e0c0e383c110222ab45368a29019a53b4198856902363c0c87a40a182c62b3ca1b8b05271e1b7c057855705222e7c5cd8811172a21a43b38a6d14521f941348339014115b62508b8310222ab45368a2919e253b4181888f14ee0cd47ac899c8ad30f040428c0119b63e145e082d791b242ca050cb690f0613fc16b863119e253b460a903d06060d641ad80a085af2e6c5ca88690de20b5c3574339a9660b5e2c4912685232e540578163159e50dc582938f0aae1f941348291177e211437282d700c605a44078767155a29b419c8fb8896f1d9c4cf433982b24a0496386f1163a0ce481e8b688673313435b907f20cd0b5e3f68b05173e2d1c16b931d16650b5e5df86e5242d0a4619c8389172a02bc3b39437160a4e3c2ab87e50ad212dc599948b0aae02bc3f2938f286e0b5c1c483390ad212dc5998b950ece2c145568a6d02c615b414881691d75267e6008bc10f0512de86585a9096d15b60578b9f104a208c2b4833909420e2416b8b9510d21d9ca1b8b05155a28a40b1938f0aae1f8c2a887e504d21954a5f84b716660a44037816928c201844ac89bd133e43bc9db8ea705fe18d419a8c7d1146177c2974291a71e02bc148928518610a462ab80af0fc60e24a5f87e51ad243bc2d0946100e6078c7b993b7068a53c4a4a8291099d12de86585a1096d15a60b18acf06720e245ca80af0ece50dc582938f0aae1f8c3f286e317b21b947118f7918620d1406e8b332762522c1ab86bb155a29b4a5f856d13ce2c7405383b7074202143938bc086730b5c3f680af173e2e54a1b938f0aae1f9413487e3126a2d1c19c841f0ad21392711c163159e0e245ca80af0ece50dc582938f0aae1f8c3f286bb0dc62f6437280dd1c4630c41a28f7927622ccca358b1d0ada522e9dc8b688adb52fc2b689e6a8d70d5c06683b720c115b6082856d0d5202fa711c2d70fda02bc5cf8b95286e4e3c2ab87e504d224d45a383392a02107c27242d7972a02bc5cf9437160a058c9c785570fca09a43f182d7177e2114a358b69177e05a440786df0e4a1d9c5678aad145223ec34b863129162d1c22d8e231159522e3b387830a0e0f040668cdd20ba1b6aa35c7ed160a1c4433c951d197e2ccc5a3931d8842139216bd38f0dbe))) (q (q (ReplayFast.packedGroup 6 0x2e3c5588a71145a3d4c9958b5b1a3646648cf880f104a208c7de91570d5e45249a585a728c2123c8c54fbd8d763ef29a9d3b916d53f664708fd8a36f531c3678a7328b9450610386831d9255627ecc0d90d9e531c539958c9ea719fc338866f26a6041c29c8535091e411271ad35d1d921b3c71a8d1d28b93b26345804b2332467c2c34e358d9e2d84563932f1ea535f679b83f115a11e563678c4f1cda2c2c7648ad881b303643ca8b8516522cf42128d7d11c22bec71a8a2f158a3e2c3418b130ce2037c6894d7d8f2a2df45bd876716522d7c31888e11d4e2bea3cac8e101b21e546be8b351692509458392ad0d6536a6a3493cc9afb238406c8cfd8d9e52f20c0cb3724ae2d0a06cc79511c203641d883ed07ae0fbc8ac8181170a2dec5948afb14be2b820c0d1bf030233f43388feb0d6533f633f8cfd0d9e568a0c0d59f0d9e568206cc79511c2060406c8b7b16522df457d958b16bd231e3b38505238636a43c18861228103663ca818111c203645968b97170e51a457f8b6306ae18c48314181840e249c47c867f0d661abc96c8cd10cee041c8d6806f00da387c24791ab0b4e17dc2f5885d1191036610388e1021a0364a4e835726521b3cace926881b3249c47c80d922c2225c0c08a01150a56b459241819ada043206cc10d0d1656e46b69562817702ec0c080d88f2b35f449386bb1fb2231c3ca4fd98d764f32463cd7d124e1aec46388e111da23bc08695590cde19c48c6853524961724377818f031657141538e27236e39b47ec51b78ce204140838d1f08d63f66a5e93d91691231e6be89271cd21aec44b820711da238447791992b5e46dc49382a71fb2012c81985830c3a231c2a782a3003208ba901c357214946deade9203160d35f68db88e11afa081c47c86bb2a16571415383f107b656d26bec6bb279a043447086bb1afa1a0ca8595c3ab865716a5e8b34ab8752f45a4942527b1570659b8abd2b7f03346c34d7d821a238435d8d7d2b7e542ea858b84ab7f56fc59295631bf256caadfcfd91bf256f6a5e95bb96d633745684fd99fb256e65b593452b6f35145ad51b7821a238410395b707da0f5c1f782a7236e2b5c55d88f7161156de47088f92b520d2c8ac8d7d91c21aecadb867f0d06553c6be55b7912e553c5008a85164a2cd45958ff3165156d673694bd15a22d2479b8b06ab67337455d55b1963e2dac9a2935ba07a2b42502ca0515123fca7eccfd926b556be5008a852b5e2c929e6cb2d279a2e5aad7cb352b5b3fcc59555ab95c22dfc6c98b12ab53569cad486eeab4f175cad355a98322062c26c55a78b9e234aad2c42b1a95568e1538d7d9afa2caaad0c2a726d22bc466d8abaab3f2dac8df8b8f2b3b1d9c78f559b9bee04c2ac9d3452715554e5698d3915e5081e05088dd040d54de08290e2a4ab49549b65207aa6e0a9c56b8b0922b25324a524f5b967e2cac57e8b7b1eb62b1a8acc2a7165935f6153920715ae2c8c55d850522b223643254d5990223562103cd7d2aa62bfc1038d7d165a0284acd9593170d566e6be8b97165a081ca2c8b92a097031c8255599a8d235b2acbd1ab001e061a6bec0a111be35f2acac9290d12077c1f79253012244daac9c7d703f1562610581969afb0284ac487e1040e35f4aad95912aaa564cab986fb821a1beca635593a41252243154fd59a3a3f545b35591aae639d499c8b8917162d447278b60a673416c68e933918f535f605095890fc2081c6be88f12ab1563eac194c126563474996558da9825172ac5c767277155ee68e80f115c535d6a638d1d16a22c545b0957b0c6211fc2938b15153a297450c82711ae94b6635986af19a24f9287ad5550d66522431590f5011e4b62ac4c2072aa6561ea5293db298e561668e94c4ab074c9cac0c8ff265555fe18e8266aafb21a45d0557b90d22e2aa2fc09128bd55e649484d0aaef2cd45c28ad116922c1cabad4251e6d55ce5d08b8f16b62dacab8c869238536366c68afca2c34584568556f8bae217a6bed35d1afa2e3aab6cb8f27f23002ab5c34f09ad4f1600893c4aacf17acab2c5c50c555016a0288fe9aeb35d433083930f4955562d086dd0d5d35f65ad85051af93dce0078f72a98f531c598535daaaa4d745a85555a0b634745ab93371a89530e5c58b89265a35ca103c20701422cb43ee87db2aa6530caad82a6a9872cb457f80a10f9e2e1c3ed8b530a0a1f745b182a719e62b2449c8407a9862cb2103c20701421f3c5c787670fb62d6c3ee88e127f2300a103c0a10fb65554aad87cf0fba101c50c8a5d16a22a745958ae316c218c44708afd06ae10ac6c88ac712722cfc1df88db013e0e0478e8771040d24e6ab294ae880f02843ed89392aaa556c3e787dd080e554cab38ad716462c8457893c90a0a0efc21a901aaacf1f749fe8fd514af2b7459c8a5715ed3f56318876726993a465078abd14862ae2203c0a10fb6556c3f686971d2228045428b2526d2291459185271eee23842038af09d231d9c05087db2ab61f744708fd515b62bd41ab842b042235b474883849fab1f747ea94af2ace2b7458793c1158152be49287db0fba395c1f781df0d1204e43b19137036652ba7eac7dd2aca559c56e8ac11faa2bdaab4c3c31a95559e3b387dd0a0a559c5078cf315a5559e55b8ce3156955961eb87db0fba395c0ef86890272) (ReplayFast.packedGroup 6 0xd140b9544d86ae51328e0c62723813d2612e8f489a27128468949d9924227629b2c5f926c948e60499238a10316cc840511b834a446a320c2fb0c8146061f59180a8c3026404d84aca7b30704398423f90da08fc3d0522b90da0c2c3d04eef90d62eb2758c83721f1036646e80d8985b21a468d88250c1e30b44188a3d14fa2bcc55b81c711461cdc39a8603065a3c0c915483190d21d9c68d8823104a14146168c031dde3ac441853c1a95a2d3c59b8af51e6e2afa998d33116614df65be8b93172247945a951d58ce2475433b535d95f62adc84e8aee9d874dac5b38acd266e3b0a9a6c67f0ce253fc3375331968a11cc9b651e59022346a8e2d5ab16f946e64698e390c5143d64b9814c81b3237c06c5091a2fa0a8267dc63119f53cf623f842b12061b6436b8f3ca0ef1a2c8f24fd58d1235d2759c4251d653ef634483e911f13cf67cd8c1319ca25cc4c991c49d67313c35d8f3c9aeb0fc447c4d139afa0eec55b4cd39612350c55d49fba1220e120d1c5270c62236c1c28d450cc21dc43b980c703463aca1f1d467218a202a184c18b0371036610380d906122e3c1f1867b13f624a490688e111f22b4408683d707da0334602cb1f15da4fe460249fba3ea147433d8671171e2e5c10389fb08da556a4fdcc7d174111b6492862713f623e21f1c30916d618c45cb8b8f0ece4d3459a43d191c22c1a19bc9250d0a23e47de833686130364103846d07c619ec1848929241a238447c83d707da46e2184c0d907c611b49be83d114322e2c54e8b3f084a50bc627915d0d761b6436b880f1caa204c4149157291255544ac946120821acc4cd82ff027a0c221e8c3e301b2556c2368fd507c603648fa85350a7219ec33880df08da081c6698f8b07a204140838ffb208a347c470825706260c64ac382a128c615ac9fa875d2a1e1aca669cd1d168a2c6c086873986ba344a37dc8e116050f8e23680d9040e1ce44948cd3170e2e2c59583e31aea238408695910df643d4abd4d7597162cac58a835d1ae90f8e5c589290d0a23e41f183ed2b09334e236937d040e036439c920d08da334c5b1907715922d4c282935ca41b24a434483ef11f141de49482070d0a23e41eb83e307da0fbc8dc4739a0ee2cac59f942f189e1aec39c810ca38b0d746e188db08063eac7408243242141de236937d08da334c7eacb9316823a46410915c9a2b0d741dd8d1499a711b47ea4ad59a3a4daa1e8c3db07a2561a507c51d0c0215f2236c0d9124a48341d8846d07ae471c1f183ed07de556c8df8a0f16562bf483b8ac6941f46fc5078ad515e22b5c55d802b16452b56ace8af72b4a2b72507caff15ca2b240158b5288db483406c8925040e11b433d86712ab6189c4fdcfbd0ec61d6c0c581a703c111b606c920d040e11b41e883db07ba27ec5958af115ae2aec0158ad493f74834236927f07ba0f6c1e880d9141e2e1c5b18aff15ca2b240158cf316a613d434289fa941f483423683d127fa0e3c5078b3f14b62bf452bc357145d283e906846d07a20f7406c83b1124a081c507810d066e334a507d20d08da0f449fe83db14ae483423683db01b21a141e883dd076224941038cd3156e2bd45078ad288db036490683b108da2cac9b48b2116123a441f483f115e246fca498ad69d232c945968207157633ec56acb230d0a0cda236d20d07622b545a08b1716c611b41ae8bdd15920fa41f8840695ab483456a8b3f162a11b41ae8e9107e2290e5218ae29d230ec45b08bdd158d2b5606c920d1d222b5459c8425238a0fa41f88a56a38b2c3c1ae8b39084a2b0451793c115ee0f9c56e4ad58ece18c456a83e9237e236a7dec9250c4e32943ad812d23892b561038ad5066f249431387630eb6062c9fa81e10122023c19b88d311a220f444a4e9181b2483449282070d0a1a247de8e9116722c3c212835d266228bc1f38af69d231a143448ad5ab3a46fc1ae83e7161a3a4456a520d81b2081c9068b2b124a23e43428b230a0a19ec592868915764d76679810c80570f0c015520d81b2081c49288f90cf648343448685009e2384086875726ba2e1c5648b6318a22d4a9aec10d08560d5c9ae8ac71b222b8a9aec10d08560d5c7de935d279b55a456e535d819a10ac1ab8cf318261e041c2475786960a8415181fd24b608bc26c82f90ead4cc658793c115b9483606c8207124a23e4344867b0d0a238408693fd06ae4cc49068b41145e2b22998c10d06ae23849fe931d967e28bc563520d99a63ef41e08b39118e2cda669d3fd19a5452659c8abd18a22cda669c35719a63ef655f88c7158138d63188d069afb0ecc1db8abc9a1b429455d4795965a2d0457f92031591036606c8d0d1fb236a47ec91410f2a2cd45a494251c6a561c6be8b069c6b0f441f394ca8f2b3f648a094c70f2a561c1ed83f124aa34747ad479587620f441f387949a1b3ef410380d92282343449988f911c238d459a8b8f1692509458387671e6e4d4c3418ad09c6b238410380d92282343449988f91c6a1a0c7ad810d1a3a5304ae14e3581b245044709587040e38d28a0d33117093f661f183ed270134366868fbd81b23d4e98e8b969b1748346c54d0d81b223849c08fd9166a28b45388ab1171e2e84abe8b070ece0d5c9a9914115a203347a98b1f076e236c1d089e90e4e084c7898d0c9ea7036459a93531742)) (q (ReplayFast.packedGroup 6 0x55ecad0959f9b4a567c5b58b1f2b4b0d5478f559fab3e568e9948cd51671567e318959f06aa2c5c58989fd15023fcc58a55a1a73a20f470b92811c923db2acfcda511b555ee8c5800f22e2004c00888c1254227544d889c11fe5558eab18db283cb07940c48f6caac7203c9ce5559811e057c35986b90b92392473486ef0836063c61e950fa91616b400c82cea91716a41658088a85f416c5b053cda8aa2c7a814c689226d3d5645188230c213746a298b3e8e871d0c0d18b0511ce2e545c68dd111ca2e8a6e8cb6917062ab45148ad59a3a3fca52dc2a3053e0c441334743821a068e34b81a30de213945b48a29155a2e5459986310e861c5438993b70142296ca4587670ede2e345cd88e317462b545cf8f3d03f22c747aa906895ab24ac1a188371106232a52dc4e516662da43188b951d4e1d9c3b88773171a238c5a3847308420d5c5368aad14522e8c8ae8c4f0b861b647df95688e8713945998b952ab2543c272c1a309ca1d0c52d8b2d0ece520252dc7130e2a1bc452d88dd1ba22e5c2159029172624044108ad4a05345c45b189290de20da4acc8343159240f458b83d711be123c6d2874909ad37466e888df1d731d9c46a8b6119ae2d426e8c92906d21a143e781f914e70fb46e84a5b91ba235c389871514b62874550917116822e5c17f949b189e457436b86d91f7e53f44ac899b1d01296e378876714b6237c5b08d4516a1296e52d88df0ee61dc43b388d706d22e3ca178b3f153a297450c8b8b14e610ac2808fbf2af5296e34289250fb623e446f83b10ece235c5c78b3f153a28649018a5b1d27431c69047438e863a4a56ac8df170d28363ee8d748e87068c27287130e2a1bc43a18b252486283446e924326d22c941b48ad51646149c78f91bf07ae123c75c4ad5966a0da43e79562941b23745068d451645283659a956316422cd464e880f17711d0e46e87428faf1a14814474386ae068c27287431e3e2daa3e7d5990fb656823a1c7150e261bc450687cf0e862b540fc87d727722d823a1c929241a07e41f688f90e861a1402793b925420cfc26b8c6b05412b561ab8ad511b51f3e1b48a0d2b324f34ad18d452b3e1f3c3ed8b50ab3f5684acf55a391be2d82ad0c6850c4e002cacec04d22655666494920d03be0fbc34495910fba395c89b813b027203dc8d580db0686123c85053cd88560d5cacc87dd27724f3456055998ef610ac1ab836927724a845609599009e1d5c9e655998d0a3274005880f1abe2b723abc3ed0eae002a506c35727722a445068a5116722dac627847308421b5c36c88db0c6e18d43228fbf08060e144aa81ed127d327649287db0c4e3272103c341040d139627288dd2b3a2cb4acc8b96ab3b1d9c46e94810ece5672acfc8df1d75567646f959c9c03249c1f6834b1c761c840db8e00ab3b2e3c9968d6ca903237c595546b91ba52726dac8d11b6a232a272c4e51d272d8c9dc8b2c89cb0da4272948128d63a4aa40d4812772237459a956391be531aa40c8dd29024da4a4e8cdb1576558cac8c3ef0d163df2a40c8dd277252045b5558b80d20ea2aadc68b00961f847428721036a06ac6f755378c8a0e02a8bc86323c9458e00780130022278a799d0d5219127ee1e08ab889cb13944fd8bc591ba2cd24fdc4e511ba4d4a2acc2f3119d139647d84e51642527466a44e586ae3c7c47d9329189e2ce2103c7dd1195068e06c8207172a556c272953713f62e7c59986970ece2e343b788e317462e6c5b48631155a28a41b493871e7a2c745e281a3101e304a0d1c42b1c82044434b8631155a28a479e8b1d07a621a41ab8a6d1e662d6429381a30f4a0814119879b053e13d402085589e67455c0ef83d30d0e012c3ae8e271952186c07d80b9235648bca254e418d76240a5e2c369270e2ccc6b695550d76455ca4486b300d241a444993b72872054c81b49fb8ece2e343b78b9b106e24ac59988e3174610ac3b9877106ae2da43188a6d155a28a41b48eb3159e077ca8b8b591c82149c04f8bc522ae1d8428986010f3608144fd940a978b1aec9fa864d1f0a0b4c5e24f01868a08948c04eb3819a33cc8b1838489cb3acc06c8f332ab63acc06c8b33168e2da45ca82072b163c04272558d8d0e07543af44e5973e2ccc210836901e21392780cb9f0dbe2ccc5ca881108e63c02ac5c6df08420d5c48f88c716b2189c517875b0d0e2b3a759c0d917463acc5a355858a2201caabdc6d72ad13ace06c8b3308e60d5c7594e318d0e189c718556999ca255449b8985018e0e041c283bf042d556e06c8b33172a54dcaacc767171a238c5c18f5f174554de06c950fa9162cca640c6231901542e06786d10c9953fe74794af179a3c0c067864ca95f20941098c0087fb204c1fe51dba3b608baa56c0152a6d4efe38e93bea193026486452878e4a09ca896c633250d1136226912c97cb0e5c07780ed17c90a464128290a1ef0f0487b475792561d5a61ec1611879431e01a90c69d4300dc7505015867e40528edca4723b54eb64728a6e9eef14b47bb5375a95e4832277c54309dd471e2459374a2bf06b49d649ed811e27b2822c0132089432600f90c8900320048af455b9256156a820c927238d2f461658bd081e30da4078423f8ee608fa75ac01320811d263a48eb48ac701c42b142d992560b629d9c3cf2765280e4908a0282e7) (ReplayFast.packedGroup 6 0x217c2e885d5051d56f69c494f8a8d319c48c6955902114d767d28161189a4d7438e9469001d4d760b08c4d0ce22f8caac8e6f9c92392c9fd91aa95bb307446f88fb228203ac56e804f281e56f473788f511e24efc165801529ca448c403955f0b4e224c9a5c315054139be00a80eb26ba392c9a592d90e361c742a48e6ea6970b2c1ed934b049a4aaca31871b250156f6a6694cb1f4a058462688f511e256ec52d8a4724b64532addc1050926125467083aaa81f23ec2d4940f1c96455c35b94a302b20b2440683212b6b1054ac9c2fb08d1532ea668fa502c231342a4866f0ce61c748d5946985924e248a6935b85f62fb256ecc1d11f6237c8a080eb0d060fc49ad8add28ab4d749dfc80f1a214d761659123100e169c6688893064253e43374c9781fe325a9adc5a9281e392c8ab86b70652528c6fb81e5026a19b452985d50a352b7656e94cca0b71a0c7c58ed709264efa60ec8df01d6416c46e9141171e2d245cb8b07145a2ac45388ba129962bb4abe83bf1abe203c9878ad1019a30745ad92c581d6503c9ad82cb29ca448c40382310b4e4b14449535b8cfe53349a693bf09263e92987cf8b01fe0f7476b871b2556438a82dc8df01d609a482d88dd22822e3c5a48b97160e28b45588a7117422b44abe80cd078243dc60ec5051a36194c3688c1d0521454663583aaa0f300ec01e83aaa0b709a408883f111ba24cc5c78b97160e28b45588a711742379c3b3957d16b64504659c5050c1e346c411882518061574105804519663e5256ec0f902c219cc6268548940b135c268818903c503ae08680eb16be23745b588df16c228148f78b64940b03ac502905b16c6237c5b087670e8641e458783552b6a2b7410883b50741416e07588df16c22d8c46e905a81d7238446f88dd2b2603ac7f9cb8717222e5ca348cde81d7564c50280eb11ba237c8a886311fe62bec5bf8b1306aa30527f9cda5261e4d6c3678631112e1bf46a28ff32b2251549ae51518e86281407595932b7a237446f95bb170a45445a755bd89120f5c1d483a72b2201a49a1841d204a397c6b555bb8e862a7c502559381d6237c46e90792b26043431895bb16f6440458955bb940a03ac46f88dd20f2564c987935b0ece1b3c318810d112e1bf46a28ff32b225152adac8dd124e0d2c3ee83ed1c0256a471792810d6601c4036883d088a057c9ce88d309b23384314922103c5564e57f8b87172e51a458b86312b75515646d83552a793fce5468a091fe54d6e3678a1914ba2bf458a83550dfa3aaa987c631268a4d6cac89592a0f328143a1848907ae0e9c1d4953b00de01c441d930f2626282c97b87dd1c0241e2075c8e101d54d6e9ad8b1e81d7237c50288dd228203ac3a195b50d9e18c4a2a8aff170e2c5caddc35520c55156a2a95bb17162aa45128ff2ab771bf43678d1d1432297457e83551d5556d646e9141153f0f5c63a80df1e8503ae46f9141140a1d0c5cb8b07171e28b49a28ab114e22e84abe8d4516b62a7c9e6903d15a203ac57687e12b5f556c7644a9f87ae31d406f8a9eab5b1b3c69650ad91b6192c1b0835f215928164708a04a82312bcad75311970e2cfc5719411171136ee5c58b8716f62e3c5a88dbb1711404616595ad26222204008815f0836404489055af972e2e3c5768d33163d56b644182c926212fb642f956f17d9503e2d48d6929d2519ca079198ab570c5c14d55a386b23aa2acfd025059d55ee23a832d095553fe66e8cf301c653fa809c52b202508364a48ce5008e083413d550fa61204daa7fc6cd1d5147fe0ac841c9d270d541d98e931a99281646f88dd140903ae37e86310cb614ac29694af1fde53fca858f432a523b2c4aa8bad01d624fa0e1c6d103861cc25f2c35508f20ecc5f250f9865a2272502ca0521f2447e57f8afd23fe2c1a87cca05228243e45b58b97169228b45388ab1223e2e3a994c5a90a29447e5d08631268a43ec32d852b0ece400c46d94af1d1e447a87cd1410d9e43e466a8b3ea1f31b3c87c8cd5168143e668e95ad20b5392e734956e99b3386c8129191017d281646e810d265223740868e4b19b217bc2fc85f50de2176c44b87430d2e28147dc90f902b2203c35b86bb263e2e5c93495bb1b662d6c3ed868b0afa4e2e27a8d34940b36945028b85172e2d245168a71156249a42578b9d21f618c460a835906b63a3c32d852b127e270c4aa859110361fca502d5bd2b6a543c5024e4b91ba04347259329a6523a9659c8cd516d5392e46e810d19b21d0c8cc8e2f1d4a225cabd8b85172e2d245168a71156249a49a28b9d0c62305487d835906b63a3c9c58a9f0cb61f6c30e80df0a3a14ac2c0857d127e49fc345895507522b442188e4aaaf7237408695bd021a56d4abd8a05940a2cf2abdc10d2b6a543e66a8bf327e538be2d38e2f1f713a9666c80930122237408688970e8612749a181591f72567a66cc8dd0e8633643908e5f1c3606c40da81b71c92107481286b708d201bc0c680bf2a1d336646e810d112e1d0caac95ab2af60bfc24995a1268636947bd95a316d62e145cb8b49145a29c45589269268a2e7457693f90c6230541df83591a8a196c2958d0b1d4a33643c355a3ab4656bcadecb412b7351a466a55afab5e56d659f932d19a956bead68b3d16fe2b8440b901eab5b433c50255ab8e862374aac810d112e)))) (q (q (q (ReplayFast.packedGroup 6 0x4882903c67f07b62df49039195231a526608391aa9bc739c40848de28f2b1b3c3ca5471945a2b445838b8f28d32d245588a7121ed1ad647086b4a783240c4808f59102e4cb299fd3e50d7130ae3678d110e5e1cc44078601038e4a4488146b59856237c08188dd0d6a04348b2cda522ca2d0458b91ef172d45966d28a0722ca06048f7c355086a0ecc46d95371205459658a8b0d1cfe36ca503ca2d24d22d2458f8ab114e22e7423c835507660e541d088db0482084c7798d0b140d40e699f91ef20722cfa35ac7dd11ba03ac086906d0de21c6c38e93b322ca0fc456292550d694ece5a095b9172d45968b2925511824d8e9ce9257901e4c7a92ac6cf19aa2cdc59f956322dd45969348b5b23161d9c28292dd068231ac14d82050f0d41b6ad091648d6b013c5688b0716920f0435a4ff3962a2b1c5218afc9857237c08180eb07b6465446e88e116fa45946158ff2a0b747bc5c84c2b81d6481c06f810307b6465446e88e116fa459461588df20b641b2903cb7d07b630dc33b91d50752093435c849518d605849b14b7d87b646545be942aa2cb38bcaac8f64a1a72e3c864cc0316b5416e82d90c90d9e40e2864cad1022e2c1a836cb7b170a2d3c92b8b7e96fb0f6c8ca8b7ca0b72d240c0c181167d40e647f8cd5267e205c57e4c2b87b6325c82d46b58d6a11e481c8c2b0e6140e63678ad1160e462c1aa90ff0682354c119820505393cce337867115ba14e4a3443c78cde19c466883c6958b2cf45c28b13158a290c57d4d01862e0c7420a4c2b838e2adc66a8ad094870d5485246b5963e2ae435a8aee8f2b3354577457190a630ac78987670c1e435c6a7850518060b842ae873506061b4413590c912a50d4e2c285830b9a18b2081c3530ae2040c46f88e1240d11c659f8a4316290d4e2b8810301d611c433f88e1237e27f492a8f3311be3d6c1a983b10f2a379a1a9d1bf06a631f428e867301be34047dbc3971f6e5262799cb29167a2b1457d8421145d27f66fc879591ba24ca238c8dd0d2e040c06c86f10ae211c446f914104d223844fe92550f2a0d4a238c2690222237c47091411b761fb423849fd971627f45634c2da7822c8a604cc09168527f659f916516a10d4e1a98b408f2b27f45908795166d27f64fe8c2d278132ce5bd8b81169e33ac5bf49fd90d22c8c4fe8b2a88e311c45908b41168a2cdc59f879590622bca238d1bf08e22e1ca4d8b93162e2d4c57f83b30a0a183c39a855d0c123cca238d1bf0f2a2cc45c594712a022aa45348a2516362d5c581876707661414612906d21fe11c41858bac8f2b46fc4348cb310a61e5457a8afd13fb141430786090aba0b8486487348f2b11cc434842125a6100c3ca8cef0e7235846f483b3038a02c486981968f2b21a458a8a4113fa1e545864cb390d228045228a8516462bc459587958ece32ca2b8c10301d6237449995c7207223849bb85710f2a237cac345718cfe03fc1ee93b30ce615c447c503981d6572434195c70206036437888e120715726ae38e570206036437880eb11c24ecc81c55c791ba24cc075810301b21c7438d83db11be4df48228dbb04a20eac07f804f074e0c6418983212712203414c82f90d5a2fb29d9d3b301fe0f74a568186ab7b33841a855bb854e2c8281cd331054e2ca45908b2322ca2aea1a9d49b15922bfc79b8b2c820703ac08188dd06a619fc60ec8df1b752a8681c93e70d9e30721a9c8dd02060d4c46f932722822a846889410a8d33fac8dec6b9237a1aca550c10311ba237c6dd8551228224cc1348df9021a2a8401b93271a222e3c5a48a2d156243dc5684a178ce24634692946886a7040c46e8933111a03ac47088df228236ec9be930f06a61c6c1479327142e3444ac7cb9d160e2e846988aec86a719bc338934d0a72041c9558011058a095c20a835306454df61ed8de69b7736ecac78e7526f93b3e0e3873498132dfc6048ecf0e692df638d871d0cd2338461b4aa184d2238473a8da52b7656f42a88aa10f4e31f401a8b4517022aa45128b0321ee2b32550ca1d14c22a845be8b41159243dc57f55bd8f3e4df2addc79f170d4cf65c88b011abe2b9a50bcb3f16f62bf4563933d0466285c08b435385e60d4aa15c71b0e3a50aa8cac4932329532e4088d3899f30ecc67c5455844a1e6a9aec161261e041424980bf082e063406e4d0195de2c2c5898117157130766a78d0116a52b76337867109e20f1e7f586b882072384081428f892612548224103851e237c60e88fb228203ac081867f26ba2b74a6683c729964d74338918d28d203f48d5940f1c961abc40086b2a81f53949fd92c585ee08c21e3c0eb0cfe4b1472595c70ce2463435786b3020e20048d54103851e237c60e88fb228203aca2a940f0206533447a83c729971c6c38e8011277e56f21e3c0eb1cde53941e382311cd24b62737ce4b0d661abc0af85a710023d921e3c2cb1fbe448c40383a70b4e0c84449410381d6237c60e9455281e0a3c47d91410d9e3e940b08c4d021a23d42a495bb02061bc44818435078d040e0758161189a4b6433b81031cdd515646f8c1d11f645040758add28aa532aae3c71b0e3a5364ae2c2f90461570e3378cd10d5d2b7646f8c1d281e03aa147cc1d11f624cc46f80eb15ba19fc6fc8de707b6503c9ae8e71059651a438d871d0022092ca3182032b7a) (ReplayFast.packedGroup 6 0x39a447088df0462002400a8a65091a122c132820308261ae48ea8cd102121a0c3374a658ada237c68f818111ba238435a80eb25b21aec9a193e50a3a471460e905b170d28865108a65154a257a56eca1914ba2a744af400991ba03ac0c092d91cd215b40818add091a122c7b282cf0012277c8d8853f267d00260b0800922992b762b688df1a3e060447088dd0d6a040c56e892701d64b64734941516fa4d0c4ef815927ca1bbc29f80130686569c4798a07238d30766148a2114ca2a945c48b0115ce55745aa4add91ba15b460e4a0b8bae216a4efc03f007619da2b6c8dd0302040c075856d0cfe39bcac88a0b0e361c7485f89df1b5239c2505c671231a2b747f58a0b2686005424681089cdf03ac2b6867f11ba347c0818e6f0e361c744ef88e111be411424582c9232654ec8be80710b4208c440592bf0baa52fc9c94e6f8cfe19bc33885390a6a282c165930d11c2237c822848b281e464ca778dbb846239f2505cffb01723e942458c3c8adb237468f8181020603ac46f8a0b0ada1c6c38e90bf13be23843ca8da98022122c96e4795a7261a0c3ca49df8e3a1c6c7d2848b001d1e564e989d51466277c84c89e08adb03ac96c8e690f2a15b400c82cb202238bc118854904064f9413280091e6115b6075856d0b4220ec99f92bb007d282e46e88df020603ac6d488dd141515b6075856d25b1347e47080eb020623741f6818111be347c38d871d1cde36ec33f87e11efa2234822848b067e46d492a82c5049643b292acde302c2409420e822f2b5546d602591810542291c0fe91649b770fb46dd800b06961f74341804f05420a8c6358ce1062e092c8b2d25b082939be0758d1f0e3a1c6c46f810311ba0fb40c08e6f0cfe1f846f38f7d22824114245833f0592464c20a953b083a45f426485a11bee0a6c83b94cf040a203c68892549cdf03ac68f871d0e36237c08188dd07da36a4005834b0fba42fc341804f05420a8c6358fa52abd36a638e871b228241148da848b23264594a7c4d1f91be03ac08188dd07da060473792d91a3e36a2737c8df01d6040c46e83ed030219fc3f0918d1efa19c47648feb2686123424590449a3f03ac08188dd07da060496c8d1f1417237c08180eb141639bc165912317d6201c2d3848b112549b605f844701b949565838b1f06aa2c1c58f8ad123970edc6a951b5a282411424582c91f4a53342d48bc7101a459640788611a222e8468d8b5a9b5336ec68fc92706961f74ad44b7d8122023c0af80890a2a0b3c2e48e60941703ac8cc818102064b6472594e9299a1e567d28161091a122c6268f648adb1bbc0ac86b923aa16a401d418191c2040c24488dd01d60f5c63a81071c9a0e9c76b88df03021c6c33694ab22fa347c18883172326105420e92770d5a377c27984d70a16249c6dd41818302040c24488dd11be0f5c0758ed718ea041c3ca8a17074e15b49a18ddf1b76249c2698a07883e4f023cac67f269a46347e680108adb54ec03885a12502175c8918a0a830303ac08183d718ea041c2448e4d074e2df48ca8aa719c2523c2d1853f0d721abc0ac88dd0dde173c2e985d70bfe294c446892706961f74469410381d6060406c88e111ba1e5446f810d0e3a040c2b68da51c46281c6d4456da37e1a5c3f6856d22ca2e5a2b6d31f297a203c35d949d2a4e1f8c73694fd0ada0a949368806a2cb49a4a128b3516922c7c3b384210766341c31b8f1d1b3a435484bcfc72b12100a3cac8dd11c204340c0879526ee56ec867949e83cb03fc1ee81e48f2b237446f88e1021a03ac0c080d90e3a1c6c1ed909704a20e9c3ca83ab01fe454671195768f2b425c3ca957724ae4e2284bc49b29553fce1a088fd84a20a823cac0ff03cb454476b418183ca237408688e111be06049d988fd0f2a1b3c66a8b0b15b22cfc1aa8211076a3b3e3b383a091fb2d248da90968303237446f88e1021a040c0c087db01d619fc0f2930f009a45948e586f12856124c9ae92550a6a16143008ecf27824c7c21a88fd1fe53b3e5c28b491d9e2b4292ad1871ce219b4a3b51cb91be238446e867f269a4634aac92ab29b2291c8e58230a2cb30aca159500a0731b3c81c4f319e62106a85fc5a92946220c85f5097972e2c1c5a48aed163e0d54836c23d1a4106060f2810301d6237408688e111be06048b2906d0e361c7435a879524aa4eca0c0c8dd11be23840f2810301d64c3c50b90970302238446f88dd142e043421a93c0a12f238446e80eb20da1c6c38e8c2b2856528c008800f11ea41e2615c49325b906060c08b4095c3234c464831506992b165a88b532aae2b6c6998b0c942f2b445838b8f15da00ac5ad4795967a2c4c57090bd15f51ad65c78b5b0a0a4d1a0f2c8df01d6040c35a88e10aa209a461588dd021a481c50b871b0e3a07945628795145a49a4a348ad083cb19fc47083f10096565c1a081e5244237bc09d831701f24c6406d4a1791ba19fc4708a17231a19bc33883f12ab214d407c91ab1ce20d0412592208f2b369436787951fe72cfc66f8b428f2b1b3c7f9879523de425a9b1c817160130ae07581030fba1ad433f88e10aa2237c13488dd021a481ca4d8ac52a021bc438d871d28e230ac9b1916eaa0356848c686712ab246aaa4dc8dd0cfe23841f8804b293656848c695592b2d526e025871b0e3a565c96e834118d6)) (q (ReplayFast.packedGroup 6 0x53326c6c0710dba4a0268fc04b07e2061a67fc00911ba237c68f8cff051e522435d8de327e933fe00488dd04c6152c46f88e1268605646fb8cff1b1a52242d386dd27ea498cac991d29b1b41141649193082a45f49ef4d1f80122374131854b0d0a237c4708d1f051e186ca4485a70d761b749fa8a6328422fc4407940f0fc2161402591609a3f237400482630a96237c47093431bee33fca07880f1fbe0ebc68f83a699ff1a143f083db1ef623e41d494890eaa41dc034454b91ba237c47080090f1a152c37887130e2a41146c689d7264e37824ebc49323260b248be8c85075e0e9c1ee8e588a97237446f88e10a964c9c9a0454b8012237446f878d11c233fc4eb854b0a9a511c8ab49d7a80236aca158a05284a146c164885f05f20bec5299395229a275a6d5d41527ce36ac4f08de51d06511c8be92bea8035004a158a05284a146c164885f05f20bec529914d28c95006a0a93e71b5627841658e8327ea511c8be946299ff002446e88df0f1a238413189e10dc24fd41619447051e33fca0a95930f2236eca005447a7ea0b0c37086bb1bc6169c67f959310154bde97b8e17101143b68768415083a0bcca23534fa69e527e2578b9718f62e3aa34d469101e5084993549b92521a14539920d2b39523e310874724ee0cec7b68072a863291c039943127365334a069044a8ef2fac81e947193c62b42a34c8ff281d514e3ed8df9052646dc46888d30636511681a95b4a4ab42c492a849ca85f1f6c6fc8293236e220c468542b8dba1684a6990b1093a0c64406513fa27e1f8ca6854278ede1fd2847cb8f17422d245768d591739281624e871502be423c50294b2a84b4e24a10849d27ea1c54940526da4da2c7aa11d3271cea503c4809397282610d4aa98b02a827514c5a0540faada2e5a936cb4908f249b2a06c61b0a6646c49c153e78e2a1c9a9efd415012636ec04592bfa57e4ece52591ffa3fe1e429bbd1032542458c53f91131f4e03a406683b7008604629b9d37317114dd69ba871520511d5e49287dd0eae3f54027535d96d656dc5cb4ac5991e2b129a3c3af00d2107299ccb4115b22d0c6c98b0a991f323c9ac526f96a62d2caab926ea3ab4754344875aa647240c21a9322a6531bc438987152542458c6a29170a6472d0459c8b3723862cfa98cd1031f4e3dcc8b1802b14fd4c561a682e905e61052988cfa71ee651148b8530f85f208ba96cd3f528f54aeeac99350a573023c049831b22fa107420a829d02b21e42936cb6b284e2c1a92ac31311a1477641b939ca3ab1d84a8886b2a38b2f8c16282bb28f6022a8dbd16f2542444c8818d4314fd46d640994ec86770cec3095159925248341f781df0d1244dc863c7e7052e135a814c3ef03be40a275cc2c3206e202a6c6c83117d618c46c6835511b63ae45a08b8717762e4a85fc3db186e31ac1d4509199f620c282dc92903be1a243af4cfb9b4a4c9c67d8b87199e2d4a67dcbeb13c639d499c8cfb16a13f661f781df0d1204d27a9c631161d39be3c686bb0dba4fd493b8cff1bc750846e8c80f11fd33fe9fa8aaf1bca36aa5f5d42f16c528ee5f19157299a00243c6953b17d637942e8841f0886508c34489e31b1a28de1aa8cfe93c72b245668d1d158d27865f186af29124a046d5801117a24fec17b94e493af27845118a3313c6006c4d889d7147628dc4e088690a4e18c46a690c70f4936ee2d4915727ea19048e94daba99a16a48ab86dd0a36298c52994f10a9936a66e88b409a3f0f740344a05a8420b0c320841a90634f3458b478daae62e5a393c29102be5054a4380888523023c048932884c7057c24a902527ea1e32081d32726222e2a075c0912ab10026075810300120364378871b0e3a237447088310cfe0a4449387db04c6002c8ac940d054e0d0ca4f949d15ae2c246c98b2f11064772148c67f11be238408688dd1fb2411450293810fc23d4c9c08dab22824f348db926917420a4463e804b0a3a0d4a148ca2d24d22cd45588a7117422b443b380cd076e1c9c8688291096d281633f81e5091e0ea41d3866d04a20c44026835311d62812418c8df11c2043446e80eb0012036438e871b020620c4552915926ee0a9c5008a45150a52745918ad72aba2caa552c92707da002c1a587dd0d0636d4027909084c7249c1eb81e504c62a8667092b89063237c08688dd0012450441886cf1ea635b4a634831972e2cd45c78ba110622d6a532c0cd070915b61db839484c70d0c2478a0483030c7c4064009820603ac0c08d1f11ba15b4004867f04c61c6c38e88e111be299449395910fb601345508de300220b142458343082a49dc2228dbb1c052a8638e871b002e058400791871e6219b49364a65a38a4c9c68893e684c703ac004867f11ba15b468f818102063ccc33786712b2203f446f85390a6a34948d59327299a122c1628415083e24049f340098ada237468f8181020603ac72b80090de21c6c38e8a65124e238446f86b51b52098c55080172946122c1a18aa5064636d447888f3238e135c93b84470822078c2ce80db026e1adc3369314954b0c6c60e4aa18a922a945504da98d6a004424582c5183b281c20a4aa5924e05840078f3109160d0c223841d063636d447888f30ce6135c07c81e29543274c4f2941313ad29969ef93e715424c8a004c8dd1a3e060408180eb25b2) (ReplayFast.packedGroup 6 0xa3c0818929040e463482091c92356122c17742078e2219c414795c319a21b749fa92770e9a1054244848b078e3d940ef85ed0ec5040e004817b0e2219ec33888df040e040c3ed846c820705ec004867b0e22081c8c68671051e46ac12b91f50a6a237c470810d11ba040c98590b106260cdc799942307e71f841f8917e866f3634a01942114c601b4ac98800820720c43888671051e46aca0a8dab13be22346d282c521da092c081941123de504a147c15f03664d0a12bc8e111ba4d3490381072556536452593b30829081e0bd80090e2247d428e867b0ce2237c470810d11ba570c66886bb0dba1b849fa86b90e9a057c10383c704ae36ec97b86b5120610d499c42578d72057c9a792011b55081e004817b0e2247d466886b902be19ecae193f50e9a1b8435d851d0ce2237c46e8f8b03c2081c49292f70ec6369430f8f650926105420f8903172e12bc3cf4207801205ec38891f519a21ae40af867b2b864fd43a686bb0ce2237c47088dd040e0a3c5f883a5275e293ca31932711fe33fa103c8dd0e2247d4668867b2b864fd43a686bb0a3a237c47084151b56107c9938905293d05ee46f88e111ba00240bd8929040e095c37887130e2a0cdc34287cf10624114a47949b11e6471c93b86dd0eca077ca3b433791be043419b848b1ee64a848b891130c62440219bc8df11c2237419b87572b321ad498c92dd15890cde3c6883122b22fac81e89e284af05ec004892911be238446e82570d0a29cc82091c905de123424590450c361d6c35d946927e90bbe93b9343282a0cdc20a815f02b2223442a943084af05ec10388df11c2237400482571cae1ad41779375158a38bca01883d066e4e742469376866f3634a9d42ef91be05ec10388e111ba095c35a8e57001220c4aca8cfb1cde0bbc2468a3a84af05ec10388df11c2043446e80090eae20c41aa8257091a27b4177ce6f13c1095e004817b11ba237c47087570f1a0fb4103934302be05648ac825724ee01cc1a2957884af36348484207801224a424483d718ea0e9c12b82070e261c54a55420787ae122400489291bc2081c0ef8687239249dc2694257862e0c4420e84d703be01a2103c3d70912002449488df11c24d0c6f08df7241a077c3448939218e04ea0bdc8df11c22374004854b124a095c389871502f6081c34287db0c4e23e4899925505de0fcc09687d720ce4fd2177c7db24aa50bca29420782f6002412b854b11be238446e820726521ad4562939d101e385c480841f1ed9081e0bd800904ae1c54389854b124a237c47088dd0fba36ec02791b706820bbc19b9255261642c4312829d040e0be442e433786821f7446f88e111ba4ae44f29035040d0bbe9ce82c9101e385c9368dd7244d05ee00482570e26152c492817b0d0a1f6c31388f924fe44ca0bdc00904ae1c4c38a82630de2152c34b93291856237446f935d11c24d64647817b16a5098e5028bf284af152c46f88e111ba00244eb826304ae0bbc56286b485df095c00488df0a96098c46e89d7124a238408687dd1b76013c19b8de31cb21aec37093f5068e4c8c43088cb05f2564c177829d0836057c9854e599b761f7449286b302be544424e930b0ebe0d048f54de39b761f7449288df11c223749a1815f02b254444f291b70c3e47543b193f511ea0d1c15182f91c7127961a092b91196380c95d885c866f49a45ad8b6b118e2e5a12bc00911be152c13189d7124a23840868de304ae187c19b8e590d76279272cc61f0126249435792090bee4ac24f2d323191e555c5a9454da72e240a19bc8df11c2237450b83370d1242ba19bd26916b6366c5b542638fb60cda12bc8dd021a237c4eb800904c6378c4f28493282a4d0c2a589250a9a39646f0951100d223d43b1875f075e189435582570a3613cc01e4e599bc6237c46e810d13ae002413189e509260f741d3823311be23744708e59191e49ba72ccda524d24fe486949e58026462c7b9916f0022003c7d3843513ca08441df88172039378e00482630a96249446f87dd140a36ec19b8bf30c3e378c0b0951100d21d8461b86dd27ea093428d834729e223426f1c6b30d724fd41a38caa9bc3562c9a14bf3a35642fa4ebc54b11be238446e80091c5e36344eb9403058620f48e98bc7273a201c232854f10c247045f98dbb0d6a4c440af86b308361aec6a44dbb924a1f747ea4bf39c5e46dc0af94b30d660b0c35d926d1a92106a4ebc8df11c200246158263002646ac670854f0a3242fc1d591c107ba4c622a5c8df11c2043446e80090a961c4c38a904513ae2fcc6f08a0587b646524ebc8df0e2a2374389904511c2275c1648a05285650948588dba940b105420e81590d521ab4ac9913e8a97237446f810d140a152c6f0c83106aa27b66d28f1f17d5152e502888d0a96237446f88e10012098c4f68493051e5034a11800911ba237c147861b0d0a1f846f081610826378ca6685f3049a1abca3193f49bc31acc35c8cb70be615f24f6c00911ba098c46f8a05111a152c9a1941513da37826f1c61b0d0a237c9c184650d5648242be4de1821a237c46e88e117e733fc993810328262fcc99e4cffa64e503a4f6c3db1ef627b4553940d2999281646f88e111ba002467f8d8d1b562814a1283211b77217c17d8a63100320047984dab9b1a4d0ca0a815924c636ecac9879129ca))) (q (q (ReplayFast.packedGroup 6 0x4cac7ac94db29861da46a689fa8827169c6b840eb878e23744eb80eb01b2467c5e388df264e37043e4932b08261624a61958329823d643b488650fe5104e06c87cb11be104c3d687ab0bfd37068cc919f01b2081c12b824f0d5e1aec5d895829ae322245fd441391c21abc35c8e690826373a693c5f70be634aa647c2bf0835275e0758093078e0364647848913ae17dc12b8cff8be6424a4ebc0eb01b223745e386af0d7239a40ac816100e602344eb850f0a8213ca5e3c0d911be2f1a647c0d9078e03ac46e88e10126024424e88df178e275c0b08be31cd2392485a4bc79c66169c72586ae8e9b432c6b840eb878e03ac3a6848d091600423a6c8dd01b22f1c3de87cb01d6323c00c80d911c21d34a73823100e239a46934c8f81b22f1c3de87cb01d6237406c88e10e9a0044a7395c513ed2f1e1e388dd01b228ee60e848d0e9b2384aac40eb878e0364075848d091630743a693e281d7237406c80eb0f921ef43a687cb11c228ea3a6c0d90f921ef446e83c7191e057c0b084130e9a455c7258bc6991f03643e487bd11ba0f1c35c86b30b9216a472586ef2712063c61e80890e9b277c3a640eb91ba0f1c06c8c1d11c203aa60ec28f18d62fc43d949e186422242400c865224d0f1e06c83c70f862784620880093c30f1c46e941501b21f0c4f0809101262214103825719461ec42a085ed011a093c1008df1083a056460e892724ee485c4644c1d8f864c546e088e12b252df69a2865b16d5278606c87c31003200460e892711ba505406c87c313c22fcc5d98e6916fa0a3c00985370686221c6da480181b21f0c4008c1d9986505c008480191ba505406c87c313c22fcc5d9880109e2145435c888702b21ecc37783110bae173c4664bf3807a00fc3db4bb38d5e1acc0af828f09e200fa4f0d41513ca21fc70b8a6702b230d2400c8dd1cd203643e187b70f62221c8be82cf02be23847248418878f036440088dd282a0f1c4f080910a8a19bc33b868302120f5c1d388df11e2096c8cc94f10f61278606c880111ba0f1c47088df13c22ecc9a1815f27c6539c1628259082a107c222823118324f049954bb381b223741e3941511be30744f0d41501b2323c72586af22ae1ff474189de878f036440088dd282a278473483c70122024c46f8bf313ae2ecc10387cb0f920d3c6f0914521360fbc67dc8eb09a12ece00c8cb711ba37c412792770b9e37845d8c53b249d275e06c94e123320fce2a08bb0878f278406c880111ba50544eb88df176600641e387c90a8e37842368415063622421e3c01901b2237473488df264e1aec49c84e50a8e1ebc44883151cfa0c6c1e38415088608c41f988ff2b612ece4eb80d911ba50544f088df264e1aeca708bb30f9256025d9c9390a3a14dc67f932b19be530a502c3ed04a60cfc14d49d793c2036440088dd282a1c9c5028e4b13ca27dc3e489d6940b23743de89e5107e54ea4f0c80101b22f8c5d989e1140a538467d86ae9bc72e747ac88fe9bc3281c9954cfb812617dc12b85990be634ac3e5927722721ee25d9c80111ba2f8c06c86af0d6616240af8bb327c633eca7085ad11c2539c12c807111be08c48ed8cc10f9605ec5fb88611d9214747618cff224e36aea61926899ff2dfc8158b6499f74714a3d844508292ece359815f100223745f180d922ae4a042228de5007a00fc533808b0f6e4fc43de874c9003036446f880117662374a0a8e4b233233fc04885451c6619bc33b8cfb0d0604244788d2899ff036440088dd282a237c8cc8bb31c96323c67d88e12ab239248d093e299f739a4a7092d109e61724377908d21e5323ea0a872713ee30ae009801113bd2ece5f186af0d662ecc2a28a050bee4f9469589de97672f8c35988e111ba05640af8bb327c6471420a879129ce3076968866f11e224e25d9c6b302b2057c3578be322ae16844ef9263158b1e44a7348019002024c04888df01b22b143e4853b194617c460e88dd282a2ecc00c8bf7196e493a5d9d1991765307640080d9158a1f2412b86ae958b200446f80d911ba2b1435d8bf32b052b1647088dd15892fce71995311c952b1646f80d9100227849958855140a145c5f1808d158a4a542f985d90d62056403982bf18392b1606c8bf714774c9c99594c3280a14147864a05812602448d886ae93f72bec5818af51ed247924f6cafd06aa2c524f0cbe31112455c741808c9003237c06c88dd11c25054aac89e10f9220047258e4913ca10549f18939058a442a400c0d913c21f249a1815911ba2384aac941510024f8c49c91c50a6e00fc20a879123a1278646e88df13da1aec72589e12b0527b646e810d11be2004993931f26552796a0a872713ee004c008803f0f192786a0a88df01b21c9c4fb89d780261d3249cc7b70f620c7c44849058f96094c3db4801a82a237c06c872722ae1d343e4878d007e1f3e741888b00211e36966946c8e9b151ca36888b22c62304950918b1ee61ad63678d9a8a97224484944e58f66096410094f324bd0f1e3e4910904b60f1a236c7b928da0804a7943c789320e9c44883dd21c90cde3b48f1e85df2d849978c6c851f1edc8be87b082f71f2c2a38bf702f5095e2fb85f30f61081e3d985fb0f6d05ee2a3803d0f6d040e68989fa81b30024086810309ca1c4406c410391be238446e800902f61c4433d91f50ce2) (ReplayFast.packedGroup 6 0x6d40db8cd89cb323fc4818821272d391e39092a7051d377628a83c701d6036449c8ddd011e397c3a68c1d190a4b426eec0d9078e03ac9f18dcf82be06dc6e0d59f0839145606c83c701d61c541478c1d19fe363446f85149b1b222c164880d190a16a401f4cff8e2a41245e7c00f17e5145606c83c701d61c5460e93e30e9a1454763908e97630c5418887b28e9b0c5c18d87b28a2b03ac06c8715078e4f8c60e828f11c2094c919831b190a00fc29b831b22ca2f3a1e3c8dd01b203ac2fe85f90f621f2c76094eb012602441e3841304b612743a643c781b2238407585f90bfa3b043d885f50e26024c04888f1078e38cc5318e4b0baa4fa41f99392878f1c6c3898093012221541c483f31cba4fa47348e49059e4532075c0eb01b20f1c28a87c3124a221430f825711a2232417a84b894cf347c5814879a64e3c342828bb9166d1d366f8841f264e24048474515878e03ac5d88cff01b22ec43e587c91cae1d3407583c71766145446e887911be4c9c47080910d761b749fa9277057e1054244902914cd347e5c58acd15d200ac5ab4bb181d61d3406c83c711ba145443c88df264e238400c820704ae483412786af0d7632dc5d88a6791fe285a3a6c3c701d6299c3a68cff8d5e17ac904474d878e036453387cb01d6237446f88e10a2a1d32533c0d901d60f1c43c88df11c21454049809111ba081c127825b093a299c6f84bb38a8a47d25d8c61b176121e606c80eb078e145404988dd10f22ecc3de885507120fcca708161282a1ae424485f719fd2ece06c82570d5e1ae436e8161011a150427987b10be22b1446f851a958b483449486850b0a29cc026487981b20f1c47080eb0a2a237443c87bd10aa0e241f994e101b21ef43e588dd17c61d3635d874c90f303ac46e80d9078e238428a8091040e095c35786b90d761b740b0808d155e150427987b10be221e446f874da7da1d3243cc6bb04aa043c12a810d11be146c34285851a3e21e49368435272e2ce45a18b0b0ed256924f2c78906ea236a43cc2550096279228ac5a7111250dc25cd3f50d5d0f1e07580d909721f0c43c83c70032330c008815f23790f1e06c80eb097221e449287c3078e2fcc5d992d90dba145493b83491b82004c2468cad1bb9145607580d909721f0c43c83c717e64b645628dc10a2a368c27891c11b1937063e1808f0576307420a4d8d958a036425c87c301d621e41e38bb30d762abc46e88e10f620a3c3db888702be237c20b810d092a097c6dd926d120610d4ae09396958b036425c87c301d621e41e38bb30d762fcc96c8aaf11ba2384492841f05e619044658887002614540af84f126861edc24a825f1b762796481926c90f321fca01856f858620f4403446d80320054047848d112211b22a5c1fd03fe1ecc4f084148973152c00c80eb11ba12e406c88e111be4c9c8de815f0022539c2b787cb0f9223ac479823100e20bdc31591c724121aec47f908e8adf00648de815f0022096416294e711be238446e8939183a139418a841510f20bdc494920d04620fb415088f90ade013a43cc019178e16b435786b90dc2057c562454b81d6237425c80d910f21ef442a87cb11c20f1c11694e1155e279496c8071273611149f1815f29f6152a557d2d123e927964f288788a970f1ca7087cb0f7a238411688dd10aa1ae435984f127ea152c15d9355083127964f280d911c21f243e58e57097203ac47588f111e6494c5578d8d1bee543ca884d8da6863cc40d493e2955f2abc6c6934293cb03643e480eb11ba23845e3862b083e12e43de87cb11d623c4479920924a64fd417689e5155e10746c6c3a728f2057c6704aaf93c2124c0d4916c90f312e407588dd01b224e447083c725a200fc5d984f10a6e1b749fa8515011e307455788df10aa3634494939b24ee21e41164d8d81d623749fa82bb0dc2105406c87b311c2107c3c88bcf13ca0ebc1d383dd24592f3e18a92b905360fc40274aaf85762384188825d04a6237c42a822d05fa4e6c533c41f13c928ee5ab886516a9279651d874dab1e49a225cc0eb01b21d3425c87c911ba2794a0188eb11e2494c0d4801129ce0be44fb4a3b94ce28ec57e4a6793f628ee6ea8bce93f72cfc58a90bd15c5279639387ce89731d3416580eb11ba0364a01810d13ca11ac60e8495091a057c359841b0d76107c17b8203049e12e24f2c72713ca0be4a73474d81b21d343e487bd0f9603ac46e8d8d28062384315806d13f62abc06d8a3b14ce222c95a8fd926312abe5f18aaf001e19044fb4a6794762184445918b22de004c7d38eb51a72006a51dca670b52298a4fdd40300da238446e808f05224f9c0448c3d0352037447586890ec51d3607588dd01b23634a0188e100da27ec047829127ce022461e81b301ba1d343418c6493f73074a0a89e517e621042d480131116298a3a6c0eb11ba500c047829127ce022490f8c3d155e1aec060841f096912e64818ba122d22bb45a483b31db512d64818d2d16d50f1e0b0874d17c503ae06c80eb0f860f1c51d80150032330c4fd8091110a31041038ca30f62093c12d8201252a395c24e810f11c2249c46884b9096a12c447c841b2b361a3a6b8c7af11992f1e0378e4696272cf458990ff15f528ee06c80eb0f8627ec44282570f621ae42a092fe93f703ac46e83c701b21f0c51d49d7ab06)) (q (ReplayFast.packedGroup 6 0x2ed45bd4f6d9a222d22453c017114d3d9628e8d7a914f14d44534f53844a01ca37fc6ff20f93cce8cd92e2884754e45438bcd0846129a786c7bd051d3b260198d9e9d8f1f2c3564ec189a2135c93b928305f606242334db787be0cfc1298db6981b0e546068c6c9d33094c9194e83937214ba3dac7cd0f6939be84d84d48be717cc35c4e5f8f8a0282238c471165539766118b8e9c97089414d45f38be613c48de4e4587d63912724c2b50fed391e5d08b0308562cc2712c5bf0b721cba6f0cb9d0ed22e3a6eec53709e5373e02685809b6f1f3414d4dab876a2c726c6d1570d5e1acc2d081531c2e50e26c2c3cf0751348e1a28e2499ff0d1c11182a299f72c045834cd9868e0a8c17c88cc99a7134ca4684d6998705748de427f868a133c13f82fc97eb4c9c64293a91b6e2fd474c4c8597422e748938b8e97db513c5944b2f96022ee46098b2096032cd47e38b4887e70fcc0094aa583a63612533cb9b171a205c5d14a0784a64b9a4ebc5370af923ae92585ad237a01bc8d647b584a61ed243cc1c509511f3e27887b08f5356f48be934a8f2b145412b86b88d5b222c88a46a98a8e0a3a2b9c25507b615968c18dc68a972bc46698b2088db2c845988ad7165e4b8459a43c784ae13c414743898f9609541ed92330f6e2fc46e342c591162032075c0eb078e1c5406c83890f860b1438e8e01036e057c04791cd08da21fca43909488db03641628389078e023c07587150e3a057c0db87c31c024734236851511ba12d470d841d11be107c10087b70a8e56449e095b0896b023c6e0446d8f86006412f87b310fe37021e3c0d901d60e243e18515078e104e6618010878f0b1406c83890f86249c0758515051e0f1c390866711f20f5c46f853d154a150c60e88e11c8e1ea43ca43c78a2a0f1c0088cfe878f221c1a18cb51c061d1c309438981d60e240db815f01b20b140d5808f078e1f2c81288eb11e655aa1e3c8df01d60e2438e88dd0e2a0244378846d082614742a384f106521aec1e3441381d60e2438e846d036e057c209948701b223740da87b10a96022464280bf1c36200c060841f0969152e2d484f309ca0ca2236c0eb07121c7416281b702be104ca4388dd036a11b404480bf1c3654ec060841f0b4212d619486bb09690f1e1e38ba1171e146e5ad8d7b17090f1e1e38d8905dd13962e9851a88db104c2d480eb0712036416281b7065214dc27985d32a75104e0758389036e057c38e808f058a03646e0808f0122224400c846d208e1392208c2e9059d0e26162838911ba03ac06c854b0aca1ef4760841108260042208c0d901d60b141c488dd0a9615943de8ec10f921044460916d2316004c007916310c23ad468d801a882323743de8ec10f9653ac2fa85fd1c6650dc12f880d1bea2fb424483d7082233ea2b2c515183a0a3c39085430cce3e9473888df1d8200422a5c0d911c2237438887130a961f2c3de87c91d82395c67091ab26323bf4814454b8e26307414787cf0e26363467f438991ba03642a587bd0f921f2c72b82c501d623841c4801511d6043447888f30aca53ac389871b04b6043c6d5818713ae560c53395611a623d622b2d3e329ce4b148e3438981b2152c3de885507121f243e582c501d615cc995856529c20584354871b27c6281c79846a98e42397c6f094eb258e097a2b2c01707e6004c2b292d10e4115ce06c854b0f961ef4470822d10aa1f2416280eb0e221c4c9f1848b273615cca70854712a232122b9d3f5058a0364075871327c6152c3de88550712005c2b287ad09e21adc0ac80730bb21d1c16280d901d61c4c9f1848b12521c442a587bd264e1f243e58e570de2525c08688f32052347c26b832529da15ca2b2c48b12a213cc356859d1cc1152e06c80eb0a2a30749f1874d190a2ec414782c511c2152c00c94e704b2107420a88df0d521ab493b8855258a0fb4150856502f6145c388862f0bb1152e06c80eb0a2a30749f1874d190a0a3c01f8ddd0a6e105406c82c5241a238420f844511be08bc50293a9142d0b1607580d9058a1f0c46e85150a96006466180110e2a057c0db8e1b290e23847248bc71a45152e06c80eb058a1f0c28a88dd11c2152c43f8f070ade4c4c0ac88790e2a3972569cb4908f22c7a529cb0f1ea6196a43ccc1d1b1a497a2a5c0d901d60b142a5808f1b9d152e3e188e10a2a237460e854b17e6003c3d4c74d1909152e3e18515183a005c0098ddd110e1d345d8892511be511446545158bf217f43d842c591ba0b121e3cb6726d6196a162c3c701d60364470851511be0b143e587c90a96057c0db948715a5152e06c80eb078e238428a88df058a1f243e5810d00223b0443c42c5858a023c0af81b7290e224427242c5983a0044a7382c51d8247fc2a5451581b223841e380eb0a2a1f2c3de8e8316023b04737815f19b202242d483291c9620141c487a914a539be00780131cdd3a0e06c85150f7a1f2c1e380eb16023a0c760c9f711160b2440686ad26b63cc2741c7152092003c737d16f22da462c7d3801b10c23ad469c4b0181b214543e487bd0f962384569d08f27524e5c43c8b0316022bcc6ac8ad290f3423c9d48879272d377639092d1051d145628a83c701d603646ee8e6f0e420a3c60e8fa525a139be6ee851501b22384075815f1cbb06dc66c8bf30b520ca4724841699b3) (q (ReplayFast.packedGroup 6 0x326e3e685110a16023451149e791ca32243a1807309920fac02587cd25de46dc473916d13ce288e044803d1446006c92f82a11d6a2184192889c93cf23f402584c90f9a1a1c4738f331bb91d0e26487cd1f39132647288fd0d161a04644868701ea0fac64d80c111ce37cc0e989e72216449c1a59221099202fc3a1816718ea34044ef474382c21d0a893c8e711fa1a2c9d349e791ce23f4345868713ce442e3ef80a120fb2e0c5cf8b7717462e34654c8211bd9279e07a83eb193603046f981d3191244e402588fd0d1632a410d907d05420cfc4f385338a1614cc009507d81ea0fac64d80c11be6074c6449139009600f4285907d18d614ce2999168a0fb23f4345868701ea0fac64d80c1195209f42648c892272239c61f84d113be24b418f8623119a20ec9d244c999360304654827d01ea0fac6f98c892272239c47e868b0966132461f89df063e380c9d34ca981ea0fac6f9838d098a460264dc8fd0d021a1c3458b69174656b45c14c8981ea0fac06b81d91be5277e1f5804b20fa0a824e6c3eb009633fc03983eb00960d2c31192210b02142c01e48fd81ea0fac0258137195223f472280c101aa074c47289df1912273464d910b229a44fc00480a1224d45368858c8901ea39140e9804b07d61f3447391b70026461a89fd13f224f44cc2c183530b9a33fc039510b81ea012c1f5813701aa277c72281d31912273464d88e5018223f4654803f0a6e13c48859127227f1f8408f512781ea391402583eb026e035465488fd11ca277c64481d3139a326c01f853709e2442c0099069037644cc52d88e70c02088c03986231d121cd48a0510b80120284357919d2265326e33a85351ff532264ef80f51912442c4ef804b01ea23f46548c9b00120284893834500e618542cc942d0b0d449e88580f5009632a41f581370012028406a88fd054246040fe803d044614cc9788072a21723f402587cd0a76161430a80731f3b088c1a2918099370da408688e501ea012c1f58137018232a408fc11f1705277e472804b13be3a143ec87df0f9a1f849d34c999a3a2dd24efc0f51c8a074c02583eb026e03546548721139a3e7402580f51c8a074c65489de939b086c4e6801093bf19cc39048fd87d6035c113c1d91c4d05ce5cf8b950c8e2e6a07bc17300e503d607b80f5044d0e2e087864c844f1f843ec87df22c9047e08791590c99043e319863116b903de07a811f009603dc04880fd11ce043c00c9188821f047c1f580f703a6389c07a80fb00960e2c52d40f781ea047c1f5804b021e44fc47388e1044e46ac29c8533224e005407b88e504ce0a841a593a6844f047c89f80f507d6012c19f91810542086c128910b01f214d433689de821f03d408f83eb0096035406b811d193202e411385830a6614d48d5810f067e23f264cc0190436239c64c8011224e14e48c342278172142c9418073068a453207ac11f07d6012c3e691b701ea46ac29d913f0b0a03542f88c7318e2043a07ac7cd07d6012c977811f01ea06cc0e980891c4e14dc06b85850b061734941928500e5047e1f5804b044e1f34977811f012246848d89282823f012c1f582270f9a46dc08f81250d021a1c34591ab0a76326c94191c522fe0e328e2d2830f9a46dc8d5853b11ce331c087801711ca146426c85810c3a24b264dc2270f9a012c64d916ca36f094c19f82a0a36303d4044853725e1468608f82270f9a0fac02592ef024a0e348a291ab01ea06cc04484cf0a6e45fe13e87b6a2db14ec8b4c6150b01326e08f822711ce1f341f5804b25de0494343868b0a1615842e9803b21e602f44728c9b071a45148d582070f6209f444293709937119420f86b71746469c481422787d6047c473868b1936089c1c68457274d089e3458c9b044e459647293a6993704941f5804b06961f7c910918103fa4534941821b044e1a2c8b2803b11ca142c9d3804b0fbe188c64d8580a2cb089c34583eb009603dc47293a70fbe188c64d821b044e16042ea88e5274e0d2c46682a1063e099a8acd1a70d7a2de28a6d1450542133c1d28266a28b024c047833f054231ac267513f87d6012c71385850b0607642e69139a5064ba40394c9b87d6012c89c80f90a7214d407e803b193646aa89cc3eb009644e4150918103fa442c6dc80f704a246ac2999126a217099c049808f221544e6470834b11ca239c9d351278076043c88ac21b049a0a7a885c54f002e043a879c0f503a637ca878cdc704aa460a876c5f10bfa1d8a872c34d061e0c4c20a50d381f24b443dc4c2b8ce203f461550cb89420da4a5e46678e36199c49c4bdd8e3614f449c49898c2208544c489ca86bb2c2c55e835d17b90eee1dd8ace98b320f462c88ca9bd7186c6f550c780264f1285fc81d103e2552842c827210917a64cb89c30bd142d69fe8af0933f074c4cf4d0d9a1a2bc2857cdf702693db67b68b3ca12b13c42a34bdd97ba2ce2425c84b119933ee7118cfaa1271eec3d8506f81fa41ba615c00f185542460608df2a11f21b47ec508d8402097a83ed18103fa099a838cb5b23ca2e3a7d2c95519ca24fc7d280ed1f21419e0a68408a08f0bac16748158662205444e4fdf90a6315444e889b20e22a1a7ecc243201d361612a92e694a303ec6c24037806e00cc8788a509f4b257449b80ed1f0d3e2e12782069ef72d642828b8c976b) (ReplayFast.packedGroup 6 0x44009800f007e00e47fd9163205a23043ed91870b0a3f0430080d923762a5a605cffb22c60044009800f007e00e481691ab19c2302c33f80d90e3e19d26fdc6fd1bf53fee0088013001e3fec3e180d9152e237c4ea90890c661414362864a9ff73fec4708a7e9ff73fec54b80130022003c46f89d5179e45c43b3878d222641e63198d4c9ff70044009800f007e33843db80d8954333840098011001e00e46198aa1021930ce3ee8c3295432a840758a971ff641e490091630022004c00786330f1a0da401c877b0a0a4c6481488c10d7a192a8c5c7c31e0d41e67fd91630022004c0078fa706d200e48d588df13aa00ac88183ef0d06061a7fdcaa101d62a5c0088013001e00fc01c902d2b22230438f91030d7a3374950867f1ff52a863c691130026003c00889d11f4e0ed446f88dd13aa297c8c5478d80260044007878d07ae41e23c6c0110026003c55083db235633846078a7f242e440c066916f078200fc01c878d2542487c06c9225205a19fc38f866ea44b3e9c8d58ce1181e29fc8b18d832401487e0088013001e00fc67087c30f6d1e360088013001e485c88191ab19c2303c53f803f243e1f0c3c6521f8022004c00780d9152e33743629088a05b1a14816521787ba2a82904c3b306aa288a816c7db205939c600780111ce1481e313857ea403237c7b94bcf8022004c5e751ff90d2228a8f5c06d058649328edc841244944fe5c28d71227d318633c8c60a3ab064437651d1948e27ac14c51cda21624645bc51599b6a456495840f981fa03e4209803aa39319b40da828ea38b19fc8d8c53d0f922f263378515051e06d43394431877e0ccc108847906aa3484253823511b610c42198fef07061dac5e451a195ea1c9455f8c2d01d63c145a6519d96f235c46c55191a4921eda8c4cc2f1ec603f4959517f974e150c12a87c1040e36149188bf3093248bca4c512da26602447428cc78eb61d8c0c581e090eb17ec2c2458d8b1a21d43f94c9b92521a1453949b78c66428c47f864b05ce05dc2e08ce5128a01844b589b713ba44b48bf80d106e6326c66388daa2ff000c05690630a1144b6319864b0b82141427b882f1936034405680ab11b61fbc8964c9b8c9617047c28c9b126d179600180ab225a25c42f28592a2d31bdc397516590d2323437e88d519ad456631480710699453637b8b789bf737ec733505989da416289fcad116922de40e386f70e6144a620d8415035e42c284fc547252a024c84f4e6d9cda510a73fce7f163d449e5b78b79102e2dca729ce5316b9442e5ad8505171d43ce3128ae0a13f2214958507d8d8a2d227edd23f16d532d65d88cb49f83424c4428f0c9f3b1c6484f4f4581f6073c06b813090d708f4292886b0f493ad68bb947f0701367e8129191082d365e23c8cf899eb037c09a4a779046365a4bfcfc119e90c9e12a8c18839314842928bae8333183c7ed8735033225fc0e4897d179a209419388a485bb1374297426b9802227453b82dd04d651ca6b8d1a716f21af45c24d019dc60eac1d487190e2e31aa66cc8db20060e1c1ad893708663392663d0550eea20ba64dd00306b220bc644c77711b5288e21a838093cf2e4c4f38b1b0c72440408649e78de60fc47a283dd0de61c943a18b931a8a34fc5ab80df1bf21a2c6f781a9097a079a3a1c7cb0ae5132612b85ac83033d1c0c042eb928e26f43188d3f0cb6367c0018530823f3c04ac2403d80960fac8db811f0d021a1c01e411f8b0a4e3c29b92a4807b132402583eb236e03d43a1879719c2074c01e834523020bdc26c403d81ea1d0c11791810962012c1f591b70f2e338424682cd0366074c09880c1035e06dc2648df904aa09fc08f803d031e14dc79986b105d5047e06091bf035e06dc03980db002e047c474924d171a2da419b8b9a823f1ebc79985810baa32dc48a86b1023d1e5e150829f068a08ba3a1cf01139a012c47e84c91bf20fac8db89e724be074c0d9848d036e06bc04481310f2e1d0c06080730a221e6c81b91bd05d5279e78089cd009623f42648df907d646dc4f385810a2201cc01e829f20fe1e5a01ecce10e8600f24f3c9cd07d6012c3d78bf105420a7c24683450f2d27366398ba709222fc23cbc4c91bf2012c47e827f07d646dc07a849f03a606cc09880c10112034c03988e308ce136413e879725ce278492285a105d5132613f804b07d646dc07a84bb097a0a848c08ce1271e06cc24681b7035e1a2c34386810262431449684c911c608ba47ec5370a1a1602264c0c100e201b411280db002e491c2c087af249a16b435c82eba2520e2a13fc04b07d646dc07a834b25f6460467081d3099201b417c82eb05ee089413f84d9271e06cc09880db248e23f43d7856719b123f62c088b31ce5132602580f506960fac97d9181049e13240e98cc7236e01cc11787432abe14dc286858111fa267c26c81b3031a04c247ec8b325d51d0e1f580d321e5132603780710c4608bc28888491ae2160207ac3eb009603d464484c90f9a46dc977874300e623f41a592fb2302279c67081d3026203544e685372abd279e311916d110a175446648fd99121d0c039804b09921f341f591b713ce0354879800f22da174c47e86870a76239c799868b11ca1454357907c93cf2394644874300e613241f5804b0f9a4bbc8db8c9b11ce45b44f385371445))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c4f0831511c203ac3908bdd2392013c24c82a107da1f3a1e3c59d078d32ce9938cb327aa4ea46f0909b963e50246834cb392024d12616cceb1859302626c84d10352426a5afcb4b16c22d7c5b28ee916cd0d761ae8b208f9f39b49b68f5b196646847748c08878f0f1c3e784c8a6bb150c3d843c78bee2244a9f808f078d099618e8264a6b72aec5918ad700562caa9acccdb26ab192c3c68ac685db0d241768f18a69f02440eb871924a536a66d48b48a69b20a4827534b99b62b429a1ccdb15794d065a48ad1163e2c1c5c2954716694cf60a8841ca0e352d45d08b9d20e22e1247bcac315f22c4447b8ade9a27344c6be8af2a673093c60c4d8fa7a622440488d8ea6532c9c55d8f0515e133f65a48cfd16794c8e18c8fd1212a0b1298fd00d15694c6e3738c30a63304941d653118c662dc2985c63316dd4bfe3198ade93b301c403686eb13b14bf626281d3246e4ed297dd2e316214bde1a491b8a5d31af448c52e396de2b7c57c909915853dae048808f112902fe05f80889dbf3dac57e4101830a105a01dc10100752d8e5b1870516e111c676f8b6e880f46fc2388406a5c30c7c18888caa5bb19fc3e4853d13324b662fe916ea3cf494c037818b23cd4b560ef892b09b14afe481869f083e04f420c52bb919a131c46452b995ce205c57151578bae19048ab52b3899e4f0c94683a69ecf36f422c8f66a5570d0c97e52a586f6193a950c1df252b1a1c3b25191a3221ec2940c45724ff248c48a526f85e20d32931c55f2635497e2fe8720869f134c26c8313069d493e2fc81b5001d159612a87c70ac949261ec92d4a48f006476252379102220c0074329a46e0ca266cc3bf04221d9c6af878720ba0e0c2e084ff11b23362884c0151a5244242fd8890a48306a40d383ae9bab240c3628b751baa2dba3eac0910fa948fe5dc8b3a89fb24ec27e8bcca463201c2fb880a9c872224721522f900e20342e585aaa45706dc00750cd87a631d2666c4932199214e048809309350dc63b384ff0a0e00943198c7710d231f446d952103e625c434e8853016a178c49f89971386164c40894ed17f233345fe436d83e61d9c36186c704d6255481f898f0f0e51cc1b8836c84d752bc412826a86db07cca39835506da48ac122519d96ea46745b7522d91b6300c1ba8650a44f2d5c6d68b8aa44b106c20a81af0939472e59c8b0b207a2af28abc41729de061403950c1889210526cfc35523952f8e8ab8be30111032e6fb8d9e818b18cc4ff864b013e032c06290c0a43f0b2c20d4c3d9d6220dc8ee856f100a201c007931329162f8ca8e818f1879284e4958a129dc31dc4770521789664a8a3d4c351011e1ea2900d3791745096612c8e7d0f6546ae2a191718cde1c5c8b7c673239219ba8b1c1a70eb945564328acaa23b0be411551138a2a0a3a881c0931112455286ccb7b0dee2dba844c63316de2dd48ce8b4ca10f06d489b5045891a10527fdc8891116003a140c7b105021ee27fccd3716b13f8692083191f8312340074fa796f21c145b54f739ee63e9c268833f04fa1ecc10388909f4f06a49d18c1c9ee71364269827d223a1eca78ac6770ce214f434a4da7836e369a4fcc92303ae27e4269408d90ca2e7a045c7c706960a6a044c089011a022c0074f0d90fe20ec4668ee58b8a2012738c83b0c4a23226b4d277091a13526a0c1df0d0e3912670c2550f8e32c262bc3ef189b1a0c47c4c378d0603fc3398ee50ce1303e3628b769817221c442800e97e71d843af86270d252fc67fc867697d3248c61884d2979f31342d3871b0d5e06144448e33149e3ee45df956e954314ec7394a9792062e8a545c2e9069d29fe00c80710baa491200dc6870096006a26ec93b1eae137432741e780963b8c07f8d410356079a519c1b720dd27566c2917f04aa2e9c5f881b30755274e35f88d511fe1fbc34e49d18f861f2c0fc49c187d6315a4d8c92911f1230659d8fe115bd11c646d876708e11f56049849c8f1b141455f435380962a2a0ccc6d70193207447f403f9c4a192a01ccc3f054d00be2d088430dc6280c6b4401b8c4e1f7c2c2400f801e4eda009c34b0fbe3732007c011001e004c3c6801b11ba2fcc46f94cc8037006c479878d00260044007803911c2237446f90452b2e1f243e59318803723c40098011001e2fcc55092a100362304318868522c645c406c8a1f152d006e0cc91630022003c009878d003600fc8b88869001e0044009819922c600fc0179170807f1f245f9402f805e2a8431892a0805f2a8495090130dfa0664008800f00261e3400d89c1136200bc8d58ce11eee197c01f87a117d228cc6078a7f11be27547899003295e3a9c46d89d1016630dc1d783ab126e3e9c24483b107ba3394108916f19b20324881403fa2c61c9455092a10f1a0044009800f007e00e44d8802f235633843b387731ee61f541a9868b220634f4a7f8a33181e29fa0cccaa12542004400780130f1a006c0cc916522e10666008800f002606644e987cb17e50666008800f00261e3400d803f1e1a27543078aa1254227044d8802f0c62141437e908704e23a3c78a8f4321b20662550caa111e22a8433d88c10cfe458c5e780d9152e18cc35e8d3724012a860098e708f1b302c3c6911325420044009800f007e00e47fd9163205a2a848b788c11f821a2c6fd91029f83) (ReplayFast.packedGroup 6 0xdfc48089030702082c2e1910502f24c0a333c4b916362c0c5a283b311be2e2c46e8ba1086a240488291ee8be708448028579886a0dfa2b6c7c90a7a38da25cc3dd0d063b8c5d4856d1c9a12e22b6c6831752151477181b703c9152e95b84910f6e444c1d2929c89734b44336849887e706dc60e435d86ba1c941f888df17160f1c5ba863307e61f844fe8de7009625fc0bd8b1b22022e4a1f9c3c716ea1af446f9226878f237c06c82d102122f3c763800e86bb0da43928acd11ba2e84a608f0516ea03aca2e431593ce2d9a146d2470f2d08be987822f00e246e213ecd1315722bbc1e08b0a82bb0a8414f9247068e08ba084c0d90206057408488611d320c52084c0d90f96040c0ae817b0e8623846fc810901d623741468dbb04f90c563e5817b19461ecc3d8824f0a6e02241e387152ab5057606c87cb02ba3a6463980eb01b21f2c081810906ba003c1f988e111ba1e5409e831487e71f2c1f886891faa1c4c12b87950d5e492c9bd875502690d7608183f101b21f2c048835d0d1236ec0ea871511c224e42f981ad215d0d7606c810305a2057408487cb01d623744708e6d0f661ec4119851d162640ac2bc43159cda33ea0aec1090206036407588dd10c205746dd88e118160a34168c68301fa414a146ce230629057606c87430212040c1f880d90f9603ac0ae8fd504fb39b446e9327021a2fd45978589027a1ae439e86b682bb03ac46e8933189a0572084c10301b21f2c07588dd241a0424341810d00164c9c0bd9535265505ee96e8c70821303643e58103241a237408495af11ba040c08480d90f96483446e80eb02bb4caca61932702ba1da46f1415d96be34443188e9d16522e041fe8b7e821303643e5920d07e203ac493834b2b52380435786b3222e32ac877800f035e2702081c0d90f962374470810902060fb4493834b222e05740bd8c9b1c0256a435986af1bbe32ac26b81af001d05ee00587570d1d057606c91170e860d2c49383ed00161f2c33d867f188256a4027800f1b6a30cc38e87af27ca1aca081c10901b2040c1ae815d13324a5c38e8c0a82bb036447081030e8604243e5817b068205740bd804f04fa0a34084834101d60d1c168835d040505ee027835d11c2036408181090f960a840bd80191f16104c38e838981d623d4475867082f703640bd867b0e22319425c8aae86bb036447081030e8604243e5824f04a6057213ec0d911c2040c3a181090f960d0413e829f049e057606c80eb11ba0fcc62092d102ba45ba13ec10901d6036447081030f96237413e9233116a23e40aec67b22a1040e47080d90f9603ac46e815d009e040c1ed82551942331492382f1045d040e0818af11dbe2bdc71a8aee820739b41c491bf06ba040c2a580cd1d69152e5658abf158e2b045118769102e141431889e486bb2c2c6be835c82bb2374470810901b21f2c07591510d0a249431388f90e860574605871507121d6c35d94bc82bb1ecc14188d08213238406c80eb11ba05740848743264e2f741c4410982ba042447080d902f619ec3888c6509732ecc692417b91ba03ac8a8415d8212005447080d90f9603ac1f6815d02f6152c25c856d05462814027800f0e3a26622b6c3ed002a238406c87cb24b608bc03680dd23ee30740f184ce82f70fb43e589291936013c3a1817b0545152e47080d901d623743a187ce8973042447080d90f961c6c2a2899917664af425c415d867e0574494810911c203643e580eb11ba1d0c1f987ce8973237499580d901d6151412b93e50d621aec9eb43f3802a12e400792a70a2a0fca25cc71d078d0e266f0909b1669057619f83ed021203643e580eb11ba23e43a1815d09721a3c659841f071246648cf83c7001e14ec10382850b0112e600a8667078e003c95383f384ae4cfa1e3c0170122330a1c4c5150e4206dc0d584d282bb0fb43e588f9002e326c33d815d0a2a4d9449c415d868a4fd464d80170f9612e4359825702ba1aa20bdd25b1ee5042607580d907122414919823311c246fc46e810915a22c7ca1a856d160d0426075810901b224149198253185a05ec82483890f961ec427683f3078e237499388e10a962f7449481d70972410c26b44b9868a12e22a5c0eb11ba0fb47ed888f0a95241606c8109185a05ec1c480eb11c246fc46e93270f9634344828253176214dc02782a1053a0ec41f682051cda5504a1493a9177242d2686c0d90f960f1c0759049112202448d9438981b21f2c1c48c730122023c4484c2d80321f2c968935d120a1edc12a8d8e82f7237408480d911c21f2c0758c2d0a6e4cac3a1817b196530b63db82550f9f32cc0bd83159bc22cd49a98b0682f74c9c0bd842b23e505ee55d8af1293a4da466d410981b2237499388e10f9603ac0448f8b049e2fdc3d98891062a278404787cf021205ec29e810b093232cc20f8c2d07da133c6ef91bc985b46fc7b6957727fa34320bdc8dd01b21f2c7c5824f0f66224418a886111c203ac027932b05420fb483893311eb630b49f9410981b2022412787cb02f619ec60c8c65009e04241ed82a082f703643e580891f1603ac0bd810b19361264736942917bb223c2a58b248f9f03643e580891f16093c3d98891011e278446e932711c203ac37887cf0e2205ec0858c9b093239b4a14888f27a91f3e37880d90f963e2c12787b31122)) (q (ReplayFast.packedGroup 6 0x2cd43628b270e222ecc3ad91e70c5617149f04a0195e2136e5908bbb178911b65788b290d762cb426d8b250cf623748d58b350d8a2c9c3888c651766037c47a8b2108da2c247368cf888db2cb4082810704b6104c2b987b310c24ad423648f58e2219ec49494a70ebd136e56b84db0d1228045908edf15e22aec0278655165a2c248df83b701d2237c47a935b051a08cc1cc4a0189b61a247b644db95ae18c432a8af1165a28045428a4511ba2cd436286d90dae2c9c7ad8b211ee62e945848e6d237e3a741d98579046607ac762847709b643547d24f7396423db65788abb1a86378a7add20d125223e446f83ed26b52b5e5788b2d0d0a237459a86c5164e3ad45928ad71642483464d8abb11be378c9e48d9e95af2cb434288dd166a1b145938eb5164a2b5c76fc38f1bc53ad629e9456974b0e3c8738de316492b5e2508af1161239b48df83b321fe15e48528233040a2aec85e8ad707e22e92596c8df16593a765848b211cda43fa74cc6f70d7a18cc1b8864a9b1f03344ff4b2d81b22c9c5968abb11c218cc74c8cdb15e12cb606c8b270c662cac6c78b2d0ece23846a68af09b1f3a743418b0907ba2c242f98d8e9d3b2cb406c8b270c662cac3b38b25021a35346f14e998d8a2f12726c20b1a4a400a723c1df07aa135a711c825041e3cba2f2c6330d3e1a742f2814b00fa164a700c34b0c4e1f7c00988d31072211c4278c63197a284c0ee85fd1e321354190800e9bc7237459a810d11be363c5848de30d761b1459380d90e86388c7008b2107ae24a471b935b0d0a3e0271bc92901b21a2482d8f8303be1c4c72b813b0eca5594a204e239612237459a86c5164e03643a186bb1b1e24943e18e2307ba1a2447c4e238f86249408688df009a4d6c81686850c4e1f5c29d875b196a06ac9214de3821a56cc46e8b350caa4da446f810d1b1e2c241ee8de32975380646e8b3511be2cac0868bbb1661378e59589291bc6531c6cd8b2d1f062c8a6f1cb2b2b2234dc5914d8f96122ca468988fb1666237c0868b2b293a432c5908d8f164a33740148abb0a0a2c8cac891af1a21363e08688fb293a2ca446f8b2b11c21c7c55d9329019a03646c391c516451c7e1ee84b90d0603fc76b80d90ce63b8c2fc81b70e3d06fe38181be9afb1f044e68dc4936f26dc4ff41e787b21a040f34d6586b6031c1c14d2591aa23641d04d13966a23745994d0d9322091a27ecf4f0f0a1e0c10584fc9a0319e48b84cfb8aa6192a67acb850c1e2e82135c05f04d5330e00c90588b1b0d54aa2437d91ba0df225ac76f0b1905860ad84b482ab0da4086408982aa02220a7c14f0111056e0ad8088820b041404440d381a6022206ac0d50111036e0b08088814f029c0444017802e036a0b2c01702c9005600a8164821700540854cb39586428c5684c95a0fa2cea626c6bd27b130b68a18b5c97eb2de45c286f316d52f7657c81f9164d2e4e0c4817f243d2e2e18a8acc96bf1b1466e4b2f83ba3f8a589cba1062a2c0c5668b1b14862d12557c63316752896164832294472e145a481c715a128163678cda93fb1ab448e49e7a86a50a24ebce4d154e0222194d3f506510cae195889c82af055c04442c58ce219dc33c85488023004416382c492ff14344eb495f83be1a1c3ae491d801e222465147e38cf2325205ec489218227c422491c709a2134c70f8a8b05d201cc63a8aa7017a0224167911b108654c43f149058bae134c268818b05ea01ca475d2cb25d50c5646e83e901b22dd45d086c50c660c545ab88df1a6e2e2a0c3ce57295a23840c3475981fe0fbc68045f381fe340218ac3e90be60fa45c98315163604341aa88df1716199e3b38bfe862b043446f83e9062a0da4345866707de23745d0875911d64dfc63a80df17023d0c5b348eb87d21a2c33388df06d20c543ac8b6707de23745d08b8b172624a40ef88eb298e122495983a709ae111494648eb8c7222d63b38ea68f2b051c4af475987de237407f8c751a024e0218ac8df1716199c1f48c9b17020d7418a475599aa2d1239cc3b906aa524a333d005168a0fa44708b03086a03648518b748be703645ba45f183f204321f4c10d07d217cc48e8ba10cce24a499b8b8107de2d9ca6080291a5a13d406088df171614145ab868b0f923d0c63680df0a3a04d43d8857d03a617c414745f39aca2d141b483e90be613d42828b570d1623745d0893321762dd407594a507e21d0c1a9804b16361d6497692088be7199c5b386310c96193c06090050d761dec5a2836907d223ec362893316ea1a240758b31294a27441f881090e861ab4a448b1b218e1ce40ea8cf487d3199c1f483dd11be3e0c9b58b8b16ae141446e8ba111c21d0c32586c516ea03aca5243e996361e545a288df17161d541d883f107d22ba458183550be51d56802866711be2e2c7c18b570a0a2d9c45a86890ea922d658d879511be2e2c5a288e111f22c0c3e583550766524c57447958cce2d9c1f788df171623747c18b570a0a1e54470920d16061f2c5748e57076a1f3e84180c11b051e565d0875580522e02354c2110f09199e8e288e109722c6c58186670eaa2ba41da86a88eab1f2c1ae920d17011aa646f8b8b11ba2e8425c8b1b16060d545ab86a9087a391c8058aa914d22894075850516ea1b1431991430ca2236c415904a8d53402c5548a69144a) (ReplayFast.packedGroup 6 0xa9c704846d01d6449a2b5c66b0ad50e261c48aa11caa23ec61b8f49075e40e47c04c3795420e2408383af0f5a09541d4808f0a8a19ac18985511caa39cc1eb8f9d11de45621c4ce5511f640e455092b711f6151482c800f092a19ac18985511caa41c412a904b186e45641c48930a097041c82550718cd61eca82cc66b04ba1ecc72a88fb20731f0c533438991c21ad41c48ec49fc70e943dc4b558e2e1c640074aa19caa19ac47d916714cd19ae47d8a671caa302c3358a1f020e23847628f9d186e0e24236849507520f5c86793bc8cd719ac73988e11d8a38dc7578c370caa395444b88fb208618c43678a0518aa00dc82c466b9caa39cc4708ec518160c4c2a886f3277a10d43a185511cae19ac07d868907ba075409c46f39caa1f0c47d81870eae483440b815526e519ae2a888fb159619ac9ad80eb2146449a189ce5516aa0c4c32ec88515410c4e5aa865d062639543e286f30a6e0a3c73988e11fc630dc153846d092a0ea41eb90389fc740b4838804c9d3b23ec74e46f396aa23ec72a86f31fc6299c838c92507ba3e0a7f1c65d1caa1f1461b8e7311c20f7476283a90712307424a846c9ce723ec53346f396aa23ec56586f314ce3f8c50f8c3711c2415c76246f38626013472a880f11f6189c3798a67193a1a14492800f206606ac98085188de73954189804d11f6299c3138685124a1bca32ecfe311f60c4c72a87c5101e39cc28e853b0a6e41c4026806914ce197464e86850c4e249492786f3a06632dc3ad465d81be287c47d8c372a5e46f489386f30c721972838c0fb0826507a739cfe3062639cc07d804d11f6037c50f8e5520e240b4533507191f641d4893904314cd39ce72a8c0b1ce53f8e72a87c50a7a34a483881071fc541c647d853d0ce619fc53343139caa23ec407831307b6299a2b5c0271ca90c4e12a92610f8a371c62281b3001e302c1898ff30f6a15ac466505b8e3a1c6c0074b91919638e444a454d970e205c5c84389a50e23ec5188109224d061e0c38acb07de15320c3c18711c20e24996905a8713410c98541879caa203c0c387c30712289a0c3c8fb01b2449c362930b030e2b2c470905b99b63b122a6c18702221534344932d1caa2a7450c8a5d112e23ec8219059936e449a2a6ce5511c21f0c47c8925124e4cb42a6418791f636940c38e7f01b24c2c6a688e11d89061e47d80d9224e1b140c38b3f20a7240c756c43524c9061e47d83dd01b2449c5c38e552b222d540c38a2b143d061e7568e5501fe061c6dd871e9d5b1a24341868b01b23ab2821c8e101d604247eac2a708d9289e4958c0b144e3f521c4c3891caa24ac40788e1241a3b14565904316aa326c820801d0c4e19ac46986b5097e386a821ce5511c23b1450f88fb0aa21d5c33586b501d62d7c893466b9ec24ae21c4ce55125623ec4078fdb208615142a18fd503ae412c07e81b30cd62b2c3b1875f0c4a299c47088f91d8a0ec41c480cd0dda47548bb81010d69412e47d8f9d14cd410e47d880f1caa3f6c8fa8a669fc7302c9ae81049fb724ac38b87191fab302c007834311953e062a18545020e104c0824c8986be322276fc3d91dbd3dce339866f01fa444a7b6c5cf0c513d6e88b800e81f3150c2a280f89e97302c4664edf81fe311261bcc3716f53aee40f881715b938de32a86fd1c6d05560aa8a669c6f4cbc61bc81716fd2d0e343910c943f2d9440b8b6082ab055476f92b9168638dc993880f1d8a0ed473f8a67124e287c3e18db9181623248f487b10bda003a50fcedf1c6e2d0c99392b91d8a299c49383b51cfe56445aa8e57186e0364893810f0d8a34dc5b08a1f170d2d565aa881716a13ab67568eba9dbf2d0c71b93271bc22e3c74e93f914ce56448644c379a8e3d2c61b4e9d82aa299a700c48f0922003a5a1cb4315da38045a44b43a5722d0c59f83bf24c92d0e95c8817168638061df8e009c6f3a745658e3725713b169b18afc9d3b2bb45688e37878638060868a6695972b2c40b8ac69bc724ac94184d309a20774689c34900e534063e2861d119105960b281ad00290596a5081ad02c931c68a18b72978b15143374bb7868e47b22ddcce514ee084c3c544fda3060e9a0b8c05f0b8616ec27e8f1102e12c9633e8b24974b21fc596ccb118b23d1a595c7c7069644ac466892b1f852ca64888e00964f077c49589c0964b0f542f94b2398e214f496c8bb6964314f46804b0988da2cca578c48f28f12b5e313892b196a302c6514abb84aa37141e9918293630f5c4d8446d95762cb43de8b2b0d6a2cc42368d891a252aee4708ad715762c24592846d19ba2bc2584cb2d238a237c5958ad7157611b459188e12b7e2bc256bc10d178a1ad459888df16562b5c5dd8b2095af1ad446f91af241a23eca9a46b58d6a2b5c59046b58d6a2cb43e188e1124e002c57888f911be4f241f783d71576367c58446b58d6a1a14345867f16522aec592909d1bc51ad65918b270d121a0c59294811652237435a8b34964f2aec59188e115e203342368d8729012b5e46e8b3508da128447094bc940306cc08544db83fa08a2236c46d0e4a51aa236c8e116521aec5968af108da1f0c3de87cb0f922cc45958e5714024d6c26d8a458d1224a482d81df07de04e43b28e37036a17bc3914a01965a11b43e487bd16561f0c5988b290d7619ec500892911ba))) (q (q (ReplayFast.packedGroup 6 0x2a5455680d919de03040668a75202e1a241b483e914f2297c74583b1076a2a24540908326c226c21f4c7cb1b7648341f48821111d33be06c807900ee01d402b809900a60154215835707020e1484d8a7511be2b741088a790f961d0c9068a8119de2a2284dc0d907861a3c53c907d8e862a020f7c77f03dd26ce1a1892b03be4b5426b8641258116ce038806d0dd91386270869d18da16cc75185e30a1226cc298502d871a239c115500587b201a27f6c9f7001d3ef606e8017283e0ea27b4c7bb01413ac675891dd001e123470d87269eb31f1c05046f58c0e1bd43974f2d8d0215fc2c3853d0141313626f85928df31be462645e78bc6179c34e4f2b930e085a0b1c1630109383e07f83af04ba383c0074ef1a8f252dc1d44e0f8cfa2a8268fce0121bd175e00c85d69a2b0bdc0c680729987220c40382bd262532662388ac7162a40f45b04c7196922b4458f8b6b01d241d45bc8d150de52d8e2388b630e0a32645bc4b99a28243645cc86f7229a315668e8b70871735c41c54b9996ea1bdc5c04b6797162dd45af8b6696ff18842888586941f34d427a872f141e31b25b2cd3518aa43f431d8f852b463aaa598ceef100d2c666b6846c95cf03f47ce4ad783ae35a2535c7c90d0a049c313959111be2b140268ad70a6e161c65b8a6a8af748341f781df09ae134c98282f300e606440c68765210615ec72b4a1f92520a9a2ebc807101617dc2d54519882a44a4912831d0f65101e20a8181892a124c007412d83f211b2094c6850b0e16142768ae6824f1f6c49286270252049c03885d515c1049e0948a1f0d0a1f6c49288f90c4e049c3eb875b025a07540ed8e85205a003c2768c9d10921462093c1290d0a1f6c49288f9143e0f747de862711ba237c65b8cc309da036481691d5024e04b43398763080e024c87692b08253287c34287db124a23e431388dd238240cc09687650ec617e446f85d7025232d4958800f10fe1c54376806d206a2b82094c7db124a189c34288f9143e40cc09687650bae237c8e087630bf2049c09483dd1f7a237406c923d23aa1bb4036818515c208c481a84070a6a1c6405f800f24aa521c0c09490880f043c3918e1b080d175e03885d715c1287e31389250fb61a14026902d0b0e13b450f8ae791be146251dce970d39039e07380e3175d21965a58d3716c11bee432900510ca2e2c4708f69019a1bec58d8a3b01d627fc68f4a3b97160edc1aa80cd1fd91bee43288e11cea1bec3a194a48df728ec1eb8e7513ea31d424483a728f2096c4708f6910ca39d437d886111be2e646e081ad194528ee4328b8b11c23da47959203086a2cc407590a31a3d2196707886511ba2e7473a86fb10c228ec5b2810d11be3cb43d88bbb0a3a3cac815920d16fd28ee4328c7115ce383c46e8b9d1cea1bec43088e109723bc47b48b19147642f4795920d1eb131c643288dd173a237c993810918e13d667ac8d8b20f9383e470886522aa23745ce8f69019a383c3628b7301d611b446f810922ee0f0c573507d91be3cb2707c86511ba2e7446f93ec9a3f2dd44328b728df7237437d4b99862a347a5c4c6bd244d1bee73a87bd0df61f2c075846d11c2383a37dce750f7a1bec5ce8b7317322e24838c6c51b111beea6f8e750f7a1f2c796886515d2541437d4b1796821ce458b4e9d8cf6469c47086831d3a040e8d380090d76040c8384d8d8f963b1c43f8c4120b6363400741038f96237c88b8c410206416c007887f1b1941c647d91a701d611b4a6088df021a5164996505981d6553c236504b90fe201a81cc09327313e663e68cc49f03164c34e4c738f9a31ca777c74d23b223325e1c6bf178530be61786810a7a3f243df80fd0cde17f49664ec581d241d274ec2a70de539fe5ba8b8b1e0a2c0a707c1f91c1d21b64368eee9ce7107c215841508d93956190941a9c6f075c0074e318d8a313a062c6c5018938860668ac29c1f04344744c8b81fe351c6178e568be317c4236415d91c20f6c12a815c986f26544ce487590ea2252578c7db0c4e1a1446988f91c7e44b24dbc6c5136d2b2e02591150c4e1a1c718858709da0354a0f813695431c648bd4a1f80de18942e9901882ab23ec53388e11d8a23ec533815501b2449c6d286330d8a240c46d837313fd1ad6495834b0a9b189c8f643138d96383a0c3c54d02ab23ec72a8a670f861ad450f93bd02aa2b2c906904282ab23ec1898e7f14ce287c9de88e11d8a0d5435a810902aa4ae47cc8186943f23ec53386b502124ae41898e7f1d3a42f476246f381d611b235ac8fb224e1ad49de86f3159623ec53388e11d8a0c4c73f83b706aa061c06686c50c66354c3c086508de723ec1898e7f14ce39543e191270d6a4ef44708ec506aa249c9068c571ae2061c087877c8d6b3a7485d8ec48d1f0edc8ba466b891a38822b5cc0b0f6215147ad43898c3a003a189c8fb14ce15ac1eb8af10ad60e2433583130aa2395440788e10f860f5c49388c911f21ec42f6800f0de636e4347456b91f6299c47d856b02aa4ef43358e55101e23843e18ec5143e1ad423982a7124a232c19290b6943f287c72a87c30cd60c4c2a883890ad62a848f4800f0032203c24a87c323d24c546e088cb035a322a550c7c30a8e1ec250fce550f8619ac3d88e5511c21f0c2b58389143e23ec18985510a3a150484f89251c6e) (ReplayFast.packedGroup 6 0xbe4417904b155120be3ca8ab1084e026c04e88210f66218444f47f1906e412a3dec8df15591e5646e8aac8dab21fc41c8807100a232c4648c59061e17ac2e2834d001e30c40398915030a2f845d2442780f201dc03a805700a601542138add155a1a6e08687c30f9223745548a8d156220842828f108bc3041c95a45038f724ad41d544278f7a2ab2204ca4f220510165bc8e0b16d50e962f08730860f075c3a9923727090b961f092d485b71c54389800e855f0b0c20d422f868a01ca0cfc3ed124e0d2c3ee8c3311c20a8c0fe822e82df19e475a4051813e0144609842b1206170c16d82e500460c1c447835714da2d1c23994fd190607b40b7895919ca276c45b82e50efe1fc441740b78cfa5352028c09f060e29b41d282db0046223c2158c1312060b942e1819f00a253f40f680b70422441c3f882db0046304c21589030b860b944478ce506ae22da05bcc130856240c2e182db05ca008c4478955013e29b41ab81ef0d3602dc46d405185b6008c609842b1206170c172888f074a067c4a289ab013e0444250835708fe01440f783c9084e0e020cfc09f060e2e7c21588fb06ae0da41fd81690daa05bc7068b83080a0ec449581df08d6334a05bc2db18260b9421589030b86223c0118959133625544c2894512f20d5c10b8d09290602dc0a6807b033e0aba1d2c307013e2e7c04f8f6f013e2b3c7b0809f159e140c1d288fb06d20fec5758409163a0edc347440992560f4c204468f813e45d4567450385b6008c04f888f08560d5c5368acf0d1e2ddc7b08aeb0fa61f7c3e38b8d16b22e54109820b1dc21d9c46d85030c7e3adc4cb895529061b2c68b468f9ed23d649e58b8c874b24ac30f83a5013e29b42ed809105b6008c183888f0856304c481880f0b860b943478b770d963af43ca8b9b220e48dc10888cf06962baa347c80f1ed202847198154874b187c49582db040a027c21588fb06ae0da41fd8acf019a3644347838115d62c741d8834b05460a6c469804f04aa203c52f8907074a303c3f181a2930f04c409a86871cad120e0ef83e925a910261a58e0109ae297c0eb86b5001e013c7f943e98c3e38e44688e3b0c82019a16dc35708560e140108307111e304c48185c302f20fa43bd848305b62514883897911b61fc42018409033e02ac851814c85b70d5c2158385120605e46098d9d013e0b6c7df8409033e02ac3628a65029a25dc4d4847f08e6261a557c92b1c8d261e02883c889070d5c21583850c8a240a240c105017d0fa61ab842b070a240c3228357182605543f6842b070a027c5c6842b120605e460985c30042223c1ab900b200625144ac89791336520c36283e8860f3ecc44b8c1310423e6c2158e0512061204078848302de513418381ed2172265a241c0231826208421589030b863e6c702888f06ae25144ac81ef12f2261c4cd88db042e0c1c05b81ed29090fa6280842b1206304c1ab8645018e236c0a6819f07d1120621589031826170c7cd888f06ae0e140108179128a25644bc899b0c8a031c46d83e90902120c740906687d353f464183e91d011a6e21589030d96304c2e1888f06ae1a6c55742af855e53f2183c42b06ae1014a268307055d2abe0f788da94bf13449828ec0943b1b145b749f394da28a45d740a39192232c3d987b10c3e189c5d880a304bd23063e9912a8f2b027c5148a6d111e53f464182b102861e5234dc69b0c7e07b4a2641ef85ca4abc0f743f38a2a0fca1f4c07b0299027e04f83e91ebe3dfa1f4c09f07d251644f98927013e516446089f391f653046b648c186ae10ac50e80d928b22abc3bd809f085623ec1fd8c132782203c2b9c87f165a201a04fc3e91252287406c888f08560d5c1b488c111be297ca2c8aaf241a23e4342867b0ae627cc51a878d159a2afc56087570c6234d455a809f0c9e236c36c8f11018e41322b9c8c112520d5c2158aaf11f219ec34288df06d203343478d9115b215cc3ab8b1a95b355847a08ada955f1f0c3e58b8b1b222ba252fc3e9143a036446088df06d2297c3e187cb2989297e49488df08560d5c90688f9158e1a143478a651b22013c58a820519422b8a460c42b06ae0ec41f683ef07022abc0668f2887d3287406c88c1085623ec1ab836907f633f47b89459168a1f0c4928c1f11f20ec41c08a5f019a2b641f48abc983f1a1433d86892291287646088fb143a32546b64a1d943a3ec2557c42b06ae0e0452f8eec943b28747d98aaf241a237c3e18b6f28b22dd2557c42b06ae2b0c3478d9116221d0c56f4a1d943a3ecc7d64a1d885623ec5578a1d14c22dc49839311120e205c415882d111e10ac1ab8ea720061dac3bf8eb729063e349024aaf918210ac1ab8d1d0ece236c0878aaf0c662dd460f92ff00163a746b64c1f84223bfc1c248c1977211cc40794fd054a3cac60f877b02aa128421583571ebe28bc85188c120960362460c42b11f623045b68dbb1965307e795889719aa11cc641816f1772170c1ab8fbf111e3dd460f895913b620bc3f688df02a93dd679584a108560d5c7af8f752136237c98e509b9b763dfa7bac3bf1ee93cae66a8473190605bc5dc85c329fa0d5c7df888f08563cac01080ab12b233944cd89731c6219140a6807b1d02236a795c381070a0efc1e0802303da2e2c4ac8bbb1e5533be3e3912a911f35b436786c51532)) (q (ReplayFast.packedGroup 6 0x8c40a780eb0e3a08b404d88dd0612146c93443519af62d6a184c46d05a3027c0864277970a36245bd422d83ae08b2118c757033d053e0a781d70e3208b633d892924a5053e46e810d11be0272081c4c705420a8c127925a80f31f2c0bd88dd0e86043446f8ec717ee3c1c3d88889001e45bc33d8079013b35c48449358813704341ae8b8080f330ec38e8feb186a446203ac7cb00ea1edc119874311ba2384783809a80eb23743a188e1021a237c3e5807500f202746588233020603ac936814f15662af459c8c9519b9053e5878ab916be2c42081c46d1cda027c58f8ad101062daa04ecb1318e2027c379809880f301d476387cb0a8615140bd800f009e01e404e87190cf63e7488c81a7049e494c4778350813b1d0c46e88e11626237c04e8d711cb244fa04ec0eb268252e4081890280f33b1c007874311ba1f2c43f8cb1049e44647ce807901d61c746c6945b092e4c5c18486ee80f3237488c8f9d10fe05ec470810d1ae244fc03c867111da02740a78e771c2e485204ec0bf01ba01bc3149257119101e6470810d11ba478c0d880bf01962c6203ac51d0e863b1c3e583f100ea01e43d98233049e02746dd822d26ba4a9c34182d101fa19c40d881ab017e04e406982851cee3c3491e422d91ba025c1168b3920562cf2116c10d039f027c66a846d01d6469a04ec8dd11c2026e58988dd11c2043446f809b01d611b404f8b49163e0ecc6d8409b81322d245598b1e80f3147446e88e1021a237c43f88891626003c03c8547013603ac2368e6d013e025c5809049027a30d204dc4050133396464a8bbb1439025ea048b7c80f3237434180fd11f23e74499407587e21f2c02585370a7601d443f80778f5e1ea203ac04b07e21a2c3e58ec7123a4e3c6fc88e111ba237c3d9824f241637bc09b81cf03aa032c4998e771c2e11944038353218a3e5a02bcca916a101565b58bf518d9012636b8e8c803f014c00f894d0091014e556823100a6036454a40538f2a2ac41168a91013202740298a990dfa1afc399405380ea01dc02a807900a6015c1188ee7045a2a445568705012e1a146a28a8c812f09dc556809714f21f7404d4277955a1e54558807500ee015403c805300ae08c4773809714f209dc54083db11be23e456e8925135109de13b822d1d8a2a4213bc795156201d403b805500f2014c02b82311dce2ab404b8a7914ea09dc54c8dbb11ea2aa213bc22d15222ab411880d9152a02748dd409b955201d403b805500f2014c02b82311dce026c04e91fe845b2ab4116809714f22ab451083e714fa0ec43bc827715112886556823101b22a545108a990ef22a2446e810d1562297e21a8c2694432884556807500ee015403c805300ae08c4773891b124a2ac455488df1a3a2b72510caad00ea01dc02a807900a6015c1188ee7012e29e46f388df151a2b7406c8a9513562a6433d88f90fba23745548d1d156126ae35e8dac8ef32ab403a807700aa01e4029805704623b9c04b8a790f2a2ac43bc867b11be002c56e89a99a3a2aa23bcc7951562025c53c8aad0ef22aa43ee800b124e315c33f88df009e067a3bcc779155923d668e901684632ab4086809714f22ab483e879515622ab41188a9501d6027c542423184622a4447a8a890f2a2ac404b8a79155a1f2c04e86c519ba29d490691bb153123d63ca89a9156108c6556809714f208c454c867b0e862a044708a7d0f2a2ac44d586bb0d8a2a5463280eb01be23d47368cf9151126ae556809714f21f2c1188a9911c229f43a18a810f2a2ac45108b2114ea26ac5464a21955a483454489a9886a0ecca3042318f2a2ac45568725046226a24d5caad00f201dc03a805700a6015446f810d2b7e2b724d4c79515622ab404b8a790f9626a454486cf00f201dc03a805700a6015446f800b15ba2aa45918d8b151926a63ca8ab1155a23848678a7c92bf24ac26a88d103ae187c00748b783aa1d92417c34b105d227e59486b4905f0fac91047bd811201ca3c9c3a7200a0eba34dc1df07a61a1c3ec8d410096389c78080fb16fe01cc0c6818f228a003c30d8e8512bd1a661e6825525521f348c144278fa631fa04bcaad045a04342138aa9202e01d403b805500f2014c02b809722f23b9a213c07500ee015403c805300ae025c2138a8911be043456e80d9152a18cc3628d37151a564466d8a74884f1a640864277886a5182114d5510451025e5568097045b2374558409784ee29f404b87931531025e02a807900ae01dc0298075045a2884213869b0d322a2404d809d012e2aa437d88a08d371a6454483c314ea1e4c54c920d0d36405a3c9c6cf0f25025e3e180970132483453a80cd02351a6621a83bf28c1109e03c807700ea015c02988df1d7509de4708aac84632a6475787930dfa3a74548422d955a23843ca8ab1013601e403b807500ae014c04e8055045a2aa43de869915b908b61168795084e09a443f882f046209dc54e88370f3648a4783874d100a2eac10085c724c648f44668eef1d620d24166488f9c3e0592118c82f045a29f4213826900f201dc03a805700a60154447823115b9223e43f88370f363c1c5d5926325763bba417c05500ae01d403b807900a61fc456e827794fa08c611882330422026c04b82768463109c658422d84d201e403b807500ae014c02a8a4b0f7a2b74116823103fa) (ReplayFast.packedGroup 6 0x3b72379cdfb156d1bbe6dd9591024d1b567528af68d4f2bd45ad8cd5166d19ae57e8b3f19aa2e3a314caff15ca2c5c5cb45eb83aa2494344813911f222bc0da876286cf00c41b345a5a29615de5c785679bc2442c3c3454782aa23fa28dc8cf25820d32273c6871b9d0c8e45d832288e30eac50083a6881351bc59943e78fbe15f21e3cb33172a2e3458e87671a0d0e163e689fc86bb074c07e813486a7122c20c422b950608aa1a8c07301ae40b2187c0d50ad204d217ac30f15150bbe201840b02da3eaa176c48b1bf909f626c82f5069d09e60ef8b42806300c4536423187a627520c3cdb9006f302c94c40358f9a00ce29e86811ee500c601b88e1030e29240188a3911be09e452e4031830e00d451a82ed14c200c401988e10e8628f413e8f3e830f0bb453082ef238a00d40278a4d11be0d4447087cb07da08c446e807911f229a453881870df619ec68d8a5886a328e446f8035146a238451e83c31ff900d61768a6105de00d401984b90d0623845208a3d06aa0ca451c83b507310ca63e58d7485df237446f8a7105da29841948a69124e23845248a3d05de29541a88a390212429c6c64351924e292446f8a5d11c209e651e8035006209e2177c2ef14be2962194ca7111be297441082ef1a222962177c925123624a45348a711492237c52e8bbb11c228f2176ca6d2a421d9c7d742cd8e2e3fa2146c3d9192d068e02986bf1bda240c34e869f05ce16dc0b691068143214c24d83212645027616582c302b605442cf8072812f023c0488407244900be41c88dd12422394582822d012e2e540508767013a245435d81a3005e17243738ef7100a2e0c31988810dee22b483f841704ef04f44b841a3924220e446e88e5160a08b404b80a1013a245413b8805101648dc1668bd9051a19ac17681a3249632ba166c921107223744728b05045a025c050809d04ee201491b8b95122a1d9c77b86330d760b346a68b1c859b36e466d8ace84ef025c46e883912422394582822d0142027448a86bb0b1209dc77b923d0c660b346de8b8305b71bdc34e42cd924220e446e88e5160a08b404b80a1013a24541a489d9060e189c9c284d5246e11ac0db8da7092232949ff4277924220e446e88e5160a08b404b80a1013a24545ec86e51f72330c14686a70692003c656866b195e068a04bc9211072025c43f880504ee24542e482cd1c662f6436f86290a450b3641c887f100a248413b89150b92237404b8b2b15d6201c5ac822d11ca2c1491e87b90056080418b8acf04be36e49db85a50bd6507c291928b1e8d09de04b887f107220145958e5711ba2bac4038b59045a24844728b05089230c422c845b1e8e167c2cd85c5119e1ee41a184bf098a00ac2a382cd001e2b3c55180fd026108b647d9268814323744908839045a245413b80a10dc62f6436f92f684ef237441c8921045a245477b863304ed0a3649088dd01423e845ec42778d763fe2116c8dd08922ccc618828d1dee18cc4728b05116a2e5204ecc311072237431188e3171a027457587df2221025e43f8096813b084404e88dd08922ccc1ab841f045a2da41bf82771b550a363718a0284ef30c431188dd08922ccc1ab841f107236441c28acf01821a0497e8cc8845b237459983570caa550a0a7c7df2255025e4908096813b248446e8ccb0ece1da45ca8b9b012f1f1441c912b0da901e603a80970f963b1c48e822d11da237c46e810d11c21d0c03c809d193609dc075814f2ab646648cf835284ef326c08781d320ee03041c5410f9ae2043ca9e916106aa418c64c422d91ba01d404b8c9b013a1d0c03c88e1021a237c6fc814f01d63a246b88577071638845f39161039732a464c414f88da027c4f3409d812e01d41f687cb10fe3df44938f070696159c468409780ea238446f87cb012e21fc4938f0706961d5c6da85ed11a1025e3e5807507da025c494920d009e1d0c03c88dd11c2043446f8ec7029e08b40e582db0139072e0e589e6845b053c03a80790f96237c04b920d0e86237408680eb03962dac8858cf315a1072e08781cb16ba1b1443241cb83961b1466e93548397394c69f414f80ea0fb403c87cb11c2237c04b920d009e0a341198743021a23740a780eb08e23e9c5b38821185a1c147298b1115860d541db8398829f1bc403a83ed00f21f2c47088df012e4834027828d049e24a43a1810d11ba3b1c236809d029e222412b8408829f003c0eb814f260a134c2359429085637520a7c62b0ec21aec8ea84d308d635b4a14409d851a093caaa809d1112003c0eb8329068a136492d82a2813b1ec49d0909514c5025e03c810d11ba237c04b932f268a3a2499b882101d6304c23640978f961d0c03a84a100f2027443087b10a3a01e43a188dd021a237c1778a5306aa025c23680eb021e35c48318054812f027c04b409d80a6237408688df013a03ac236809f145a29c458f926916d650245c29353268a2d6c801902b1a7e542c2738cf501da24dc5d08a77113502760878e891ae20274979864d239a044418a8025176a033c481843b0396219203cc07507da237408688df1d8e1f2c0bd807918ae4834341892701363dcc1e3851d0a8a35c400780fd03a619c409a80c12112053c20f8e1b08da09dc215835124d1053e3288903221501e63e5817b00ea238446f8ec7009e01e428e8545001e)))) (q (q (q (ReplayFast.packedGroup 6 0x1894494809b15be237c5b78af904224e1491b81d71ade135c1f788f685db49dc41d848d091612c491b8ad684eb238457c8ef716f205745b6809b15be237c5b78ae915ee2c4439c8275101e357c5b887c3241a4b8a13acef716f2238457c8af70e722a7c13a82ed0fb909d677b8b7911c22be457b873902ba2db45748925153e48dc43f848d03ae2dc426a832504e91f7604d88e115d23bdc5bc8af915ee1ce40ae8b6d124a2b5c192827516e21f0c3ee80a284eb238457c809b15be2bdc58883b511be2dbc108823d04e92b5e9c2861f0c4a2b5c0074af782ba2db4574892501362b7c46f8b6f11c22be454f8ef716f2223c59d901f101e2bdc24a8493246e003c30f856f0a352bde4928de5082a105c16182c921ca2bcc13083af035a48dc629800e95e71f0c43f88ca95d3238457c8ef716f205745b688df16de2dd45dd8b3b12522ba4447c3d718ea122444792c695d305745b68ef716f2237c5b788e115f22dd45dd8b3b15d211ac57888e10136237c97d4af19252077c8c74ae99dee2de44708af901362b7c46f8b6f04222dd44108b11076a0d5468e8b7115d215b47978b4c95d33bdc5bc88e115f2026c46f8b6f16ea2c440ae8b6d17762cec4948d1d16e22d740418ac3241a077c1f787c909a6395c2469028953f043477b88df16e62de404d8adf2a0a2dba506c09b15be237c5b78a6b0f862d3490687cb80562b0a39ccb3b11be2dbc04d8adf0e722c421f6c86f11dd057677b88df16de1c945bc8d7107da1f2c5ae87251d122de46b8815d1622237c5b788e115f2335481e8b3b158656446d780288f971c940ae8b791ae22c4404d8adf11be2dbc470810d06aa08441da8cd516761f2c3ee8ecf16e11f76493809b11be1f0c62b92fa8f972de46b888df16de0fb66c48b7482bb1c9404d8adf11be2dbc0ae88dd16f235c438f8ac3021a00ac5798b4d07ae19fc7be8b75236231520aecb5d0e4a026c470810d11ba2de46b882a708da2a7c66a8b3a81373bdc04d88df16de2de46b883ed16e205745ba88210f96326c5a680791a1e2dca3e5caff167605745bc88df086a37520aec3ed16e21f2c04d8d7116f2237c4708dbb15f22b0c3ee8e9d0d0a2d74027815d0eae2c446a18b3a8fbb0fb45b888e115f2026c6b88dbb16f21d0c0058b1115d22cea1f6c09b1ae22de446f8b6f1a3a2dd43ee89251b7623845618af9019a28345ae8e9d001623e459d83db07d9283604d8d7116f2237c5b78d1d16ea24944708af91b761e7432a8a0d169a326c578880f247d283604d8d7116f2237c5b78d1d16ea36ec56188e118a22be21f6d2091621026e46f8b6f01362b0c1f68df9169a141457b8ef7233a283434192f295ff238457c43ed87da2dd477b892716762de466a810c87db3bdc1f64af791ba026c5618dbb16ea0fb646f8b6f1b122de204dc10d11ba2de457b843d15e60fb406688df16de33747c286531b0e2d744a68b4d0fc205ec6f38c9b16e2249c62d809a95ef23744818b7895e7033459d83c1086a193446c838095cb13c45724aef94964d5a574ce2124112b9629f94ce861b07cc0fb830c95bb23b44c7824495b30754905813295ab0ef45ed4acd986249fa560cc3126652af6955800e9573213448a4ab78122023c2a4801904cd2ad608290e293b726b4406483390ca276c4194ab191122032379caf315de1bcc57b4aad849e491a1d1c3a3017d2aa66208c0b23d2003a54ec1c114052a663b788690f3e178c73546fb8cde1514929408d8df602324b3c09307a638044b34a919522003a54ad1211e612a4624a8dc0811b02345cd4a8d9b320eaa545c81f103a1e52544caeb2a962c72543c1c503822a1687a87949507236c770877311fe240c34e891b087a10ec2db885295030d5489d8c870ece1de249bc93712f121e6219887894fb135c17a841c94f341c45c34a7791ea1e5253ac8bb0f2918a63148b8694e34fec9124a6d95ca347457149f396c62faa029c05313e507be02981ee94d3014c883416380a63a6a018c0530062058a532c03116c905c6018805302e126de0188053136d039e018805301cd16ee02985ba90db00c4029886c84d7014c13544dd806213721b6c03100a60db2531c05314ed298602980311f25297e018805319b10726018805303910316018805301890bae018805305d529760188053207d10c6029803108612966029947294ab00c40298fa4884700c42114a5380623f7a526c053217d29260298ec8948300c40299568947b00c4754495380a6254a51cc0531dd50836029820c946b014c5f24a2180a63cf250ec0312159286e0298e92940700c40298a868db7014c36d44b780a600c425b4a0180a641ea4fec03100a643da4f3c053006254b24ecc05300623e524eac03100a63ada4d4c03120a921de018805310ed2586029803124b925760298ad492b3014c935444180a6110231fc0310c7d255601880531435253601880531781030e01880530185251e0299030928b00c47ab494380623bca4a0c0531e0524fe0188f4e8d8300c4360493b8062250a49bc03112812476018893a923700c449f48f5806224da477c03100a62eb2476c03100a6258245dc0530062257245ac03100a6251a040c03100a60202456c05312892196029895880c3014c030485380a625523d4c05317991e560298ce48ef300c475546fd80a6) (ReplayFast.packedGroup 6 0x4f6a194c9d101b1067e02a8a0f0e621a2c69d8ad080072dac5d0805511be2e3c00e8fa70006067c3f08c9b170a35c474c8b970e862c7c81e8ad10d16283a0cfc003003a2dac46f8b8f15da067c5cb8f0f13962c7c1eb8a8d01be41d20cfc05511c22c1c0cf8ad1019a000c3e48b6b003a015483a838b01d21a144d88b1e833f01540018fa716d61a2c0cf83290f9248345c283919ae2283a194cba111be2e3c63b8b96833f000c02a801d16d62e8446f8b8f0466067c4948b851d322e5c3e4913d0f6d067e119805500060fbc4708b0715da502446f8b8f1f062e5c3b3823d163e49c4753846c82272c7c6f08d4c80eb056c20b400396922dac5d088df080a000c437852d0bbe178c5cb8c8500ea3b44576400391be2e3c5b5801d033e50247d38115080a14745a48ba100aa154451681130f5220941988329172e1f2400185311372271c6828d3911422bb430887250d7a1cc44998df91445000e202940911be2e3c5168003000a13fc3b5839109b9044e46f8b8f16d600740cf94091f4e04542028ba100aa15444dd8113104a0ca429884ff0ed6193c1c8c9e507a10ca65d08a2d2afa09ac63b419f8a0e1b0c69a41158d8e19340b5869e822726ec5b5801d20ea037c2028b4928122e8446f8b8f145a1e540898ad1033e2c7c56980ed01de26a45018d0711b635342208391094d044e3ca8f8901c6280c47789a910e211ec46d830d14ba193c08a81130955067e02a855111be2e3c1ee819f172e14c43a188e109fe1dac992419faafa2a3202ac8e1160e015419483dd11be2e3c2b38e5727f215dc0cf868301fe3b5c5d48ee307564e3c8f0419f895e067c5ad8b6b1f4e35146368b970a3a462a2bbc8df171e2d6c576819f003a18cc8858a2d17423fbc3c384f91c461db42bc864e8acf015419483dd033e00745ad8743172e159c3e58a2b0d1217cc5b545678652067c02a8b5b1b762e148a68d450e3e2daa257c8e111be2e3c2578b9d27f21692257c0550e8601541ed88df033e00745ad8b8f172e12bc5158b6b065203fc546432991be23845838a0d033f015446f8b8f11c204249fc856711be2e3c02a810915da2384075846d160e067c7458b48833f067c194805507ae036446f88f10aee1c445508bcf0cde38047a483a68aef03640cf83290f8624a402a83d711be042472b88e101d6285c0ef8a451b7215ec09c86dd256a4e84700432991be015408488e1241a285a0cfc05520b204263a180d880ab238402a80eb08da0ca454f868902120a9a02ac329153e1a24341934516d6237c5c78b5b021201546a2851d172e1f2c47087c327f23c1c2bb410996b6237c084804f0cf61f3c89f819f0f971f2c5d047cf8f9e274646f8ac28cf71f3c084832911be19ec4e88ac316f127465688b1f1d8a2daa3e7c10915a2237c8858a1082130ca45ad86890d062dac9a281091a8a2e5a084c3290d121a0c46f910b281201e446f81091ae2192a194c8df22162d6c5c78a9f15be1f3c576832900f22e74084801d19d62e8449292e917091f3e56f8b1f11be2e3c516810d04222ba43e78b490aee27442188ba093a31f0c6588233076a0d5469047cf95be2a7c1f787cf124e1f0c47c47cf93a203ac58f8a9f021a0ed45d08b5b0f960fbc46f8b8f04d2395c3e78b5a93a304341348adf153e11b47a88b4907de11b41b48a1f13a223e2574c8df171e08441da8d2495bf2c7c0868acb81b2007431988df171e44045cb4a9f91be442c5688a9f14230f440668a10953f043458f8ad111be2e3c84c8aed153e2b0e03c8108953f237c506cad1019a442c5064a1181b22836608801c93972e5c7878d3291ef41cc41dc61100c2272a3eec1b718d51ce639c8b488f972e146b8914d1a9d05be0b780d88e7303acaba846c8bd70c5c84645599d3e134a004c0090ab23a222ebc079054d002674480eb11c2002403c8fd48af3031c0678a768ab3237c82145499276343228dc39318f10efe3058952865715242fd8804844f0fac113417f826605fc05f42ed84ce34bc4418806834b14ec30e858482bb06940d6813881870a7c17882a081371f7c565401d818611b404d8adf11be2dbc77b8b79003a2cec4708af904220d5c1df8578803b04341768b7502ba2db400e8a0d16e10076061846d05da3bdc5bc842b01362b7c46f8b6f04222dd40ae8b6d0ece1f2c58883d7003a300c5a642ed912e2384061809b17b909d6438832a818705745b6809b15be237c5b78ef716f22a7c4708af904ea0bb459d873917762dd4492901f101e030c24a8493246e003c30f85590a35030e1768b3b02ba2db477b8b7911be2dbc4708af901362b7c5dd8b75203e203c492873904ea2f1c54f85eb15e6030c03982c3204a2f542eb81651106436a061cef716f20bb459d8a9f01362b7c46f8b6f02ba2db44708af917762dd4492901f101e09d439c85eb15e6049c5a682111422060ca438ccd04c20e9c1ee80c3158517ae179931508d2060c66642ed84ea107c04d8adf11be2dbc4708af904223bdc5bc815d16da24a422282ed16ea208480e83b107860ed45618b1124e212249468e4685db09d4223927702ba2db4494841f11c22be454f809b15be237c5b782ed0fba12fc2f58e711cf21f0c3e5834304c249c458847cb84220d541da837e8bd7026c00e8e57169a2b7c46f8b6f246e17ac3e547dd9076)) (q (ReplayFast.packedGroup 6 0x3c2ea8c9c824f00248e28127021a18cc85d838a824f1a143ed892511f24df41eb8126839f23ec00488e101d6007436281cf19364714130911e839f002434291b1021a03ac00e86c511f6073c130ccd51b51073e0048685244603ac00e86c51252072c0b28d49039e0fbc1308feb243e105c20d82c31fc10986075801d0d8a18cc00486711f3a1bc4007848b05924afa0e7c9290d0a23e48e381cf1f3a003a0e7d1c727e2003c6fa8cac82cb0f5c244888f07520e9c2238165290e333413041cb81d600743628546833f0f5c244888f07520e9c222844702ca107418b8d6a82f700940108650821f27541b340ab8d9e321c0e54009815600240cf86cf021a0b4408790cf08da03ac00e86f70c66043446f8b3f268636b438f8b3716721a2c3ed8a0e821f11b4075801d124e223c20f90a28157067c00488e111be0434367809f120611b420f80eb003a39fc31986f70d3e396409e92c680af353c5a58a6515e9002646f8008801702ac0b5814a801300240cf86cf001605ec00e80570612067c37b863309421b3c47f854712061a7434f85b70fda05b4173810f1b5a28245a988650ece26bc46d8d0706aa10fa02bc19f02f6007400580090d9e073c02b4309961a36b458a41cf924e1f0c47f8547101e01e443f8cb111924b847e1825f0402202202bc6f70d9e2e246a780568017067c004800a82f703ac23680d911c2175c821400b8d9e05ec005801c82f7240c07588e12971002e36785470fda240c47f82e70c661bdc34e869f0b6e05b4005810f96a228646a78a6880171b3c4818dad166e10d40864009861205ec0cf800b0012043c3ed80d9003a1bdc47d86cf039e1a2c50788e10da9073e0cf830902f6073c47086f28613237c00480d902f6067c005810f112e007425088e12b220a9c37b86330d9e0454621864d193223fc8518d5b12b2099e06689b683971cc40e389b682f7237c0cf800b0012036400e86330d9e05ec0e58ac711c2336c57e41cb833e002c004817b01b2007431986cf03962b2466d810c8397067c005800902f623840cf800901b2007431986cf021a4404a9e417b821e036400e86330d9e564447094bd0dee240c20f869f027a105c7988a330939043e06c801d0dee23ec36788df11c220c488f8355021e044418a8a6d076a29e468e823d20da23fc50c8903072a20a4413843d090a121c0b186c10e65043e47d86330d9e336ca3840098f9205ec0cf88df0016043c4708fd501d6007400487c90d9e072c34583151952283c5b0410f91be1f24005819f0d9e2384153846d01d6043c28e853b0a6e099c407815513ee32c443f825f040248ba133d02b1859043e78385468017067c36788df001601e42a3400b8016067c18480eb003a1bdc319810d11be23ec3678267021e20c45f583551502418c5c3410f80160c24075810d06d2237c47d9591021d099e005819f061203ac00e86f7021a0da446f87e10d9e073c34583f10096151c319826700320b2c8c3854f0faa4afa133ca5b24b64c3c5238a708017067c18480eb003a1bdc319810d06d2237c367867f06523c1466a88ff0a8e428c34e880f083e1624891826700160e2e5a08b0b22022cfa133c7e111f6278c6d483f100961e5c9fd8266865319fc3f08b228397072c76141cf833e1b3c0048cd52395067e46f81cf003a067c5c0907116f5073e0cf80eb17022dec41088e117d9067e0e78329003a067cac888e117ce27fa194c0eb11c211b404f8afa833f04340cf83290039073e4708afb039e2cf2194c0eb04c7027c236419f969e18cc3628d371efd000e46e800282270d5c5ff4109a63e2b6a02ac58f0b160ab453b400380aa000c08488e1033e044c3778a6b238a1d0c93641138212238458388df06520e2c131874300f2044a1c5c10900aa1bc44cc93448653042402a91c52811098e02a826315a21a2c5c2800311c22c1c3ed832916d609cc59a80eb07210ca61318ad1000604244708b0700aa237c78484b90225098e0cf8b8511c22c1c39c801d1ae23bd20cfc00302122384583805511be2e3cac8892715a247140668b6b02de4d140cf8aed27f20f0c81e8b1f0706235c1ab8b3501d60ca20cfc0550212000c8e2816f268a2dacac88ad10e8640f458f416f993629aa084c05500061f6c46f8b8f02121bbc3428ad111c20434066816f001626c4602416f8212000c02a8925021a1a143ed88f901b2007431988df171e2e5c3b3812707b6353458f410982122dac06c8b85229a35c402a80030fb6067a084c0d9003a18cc46f8b8f172e1d9c46d810d01b235c400e863326960d5438f8b1e8007015446f8b8f1742000c0b791c5172e03645cc8109003a35c447093f906e2308a084c8e1160e04245658b1e8213000c4708b0702de042400e8d710e3e18cc9a5416f80aa000c33f88df171e05bc00e86330716238458383b30e862e5c5508d8106ae2cd4911826287670154001838b11c22c1c64d8b4902de007431988df171e2c7c5698355076636042b68b968717000c02a816f003a18cc46f8b8f11c22c1c1c58b1f06aa0f446c08b9687a3471402a438b800601548e2805511c22c1c46f8b8f27f22e84576800302de0074319867f145a2e5c3b390031cba52bc7f784ff0af2297c5a489290eb20ca41e18ad0865300743198ea7070e2cd420f888e8007000c075832911c2) (ReplayFast.packedGroup 6 0xb9c3c443a59e720e9402384a504f514c604f859089f30d6c48d401d803a2dda272c2551c8638046e244dd900a3f0c46644cb914e15a210bc1eb042d12e63068c20895f189c33c8cc6808b011448e894a88eb0844828446d91961d144664435886a43fc1aa921a888318f446d443f87aa3bc2213c8a9115624ac4268c6318621ba40ee84d50ec20c840db85fd001d10164958e1915990fc61a5842687df189c3e888c887bb027440242d992560b6461886e70c4a21343b084c5119d0b6649583db05b2318c45f8dfe85b3189449582d9159a23149af43db9256156c48a8a1318c5027616482c3013a003c2cd92390f790f5e2e88ee4845f248c6188be909a2077411743d1924624543b081dd177d0ece2458fc087330d2c1ef84d0872320ac3d4438b9c8634ac7f18bf086cf188495043299bbe49e218ec78506330ddc480431596aa3fa2184c34b25a90b46076894682ef05dc5004265898a132c1c642638ee6246a130c3eb01a604c212fcc0b2451080e24784d483cb08743e091f8839f21fc46641cb836a458a0dec2c9001d010617a841880131d9c434878704f631f445184f500823762001c009000506ae28384ff14be52bc2bc419f848611d41ca419b894e066c25640f78c3e189449591a3250630e40d481dd18d603da0b7c67902dd062e0ef83cf08861224269892b256505be29e87c51a5246ac082867282531ad45938692824f0d547c8410da0222f8a084c58b0d861a72075c3eb1c7903661e586250c3e38046f140cb86965072064c6d30191028e0de847d0951027e48d89c28133095c84a400991c2002203cc331269900b603890f28013049c00488df021a00b434480791cae026449280cb025203643e188f907ba027c05187b30212203c18e83171ce6240204fc09901b2237c086887f02aa027c8a1846d01d60072084c7b30f62097c00c909e81b3002409388df005a01e472b8099019604a44928689021a23ec06c801d0d8a04241ee88f9025a151c0b792370126187c0bd8e1703b604ec0c7876482f7201c8ec88ce82df04b4391800f02de076c4418e1727124d9c403416f827643843b185b3031e1e3a096c1d501f604e2094c9250d1248340ef83ef027204a4096938f036a135c4629218825b0fbc0ef8925157a40a2094c68903be0fbc09c9083124a024430f902924321d942fa85f909ca063c2798aa3283d032e0048099124a049c03c8e57005a043446f8ae70196036400e812901fe04241f79083025a0596007861f0e2e4f1a096c1df01fe0d0c96a84d7258a063413283190406005e00b85688253032c06c801d001200b4573812700f2395c344810d11be19c438b81e5194e0426362863311f618a4353866b0ece141491640cb801200b45738099124a049c03c8e570d12043447d87c31882483447c9171183a003c1d880f9196a19c43a381330182032c8bb846c813301e4004802d021a237c18a8109025204b4573818b001e02641f788f3183a1d34739817b12010266004802d025a2b9c084818b001e049c03c8e570d12043447d8165013205bc18b831b033e434c09b8c65019600747d9846c833f0024016812d15ce04240c5800f02de0c5c03c8a4b11f6049c0b288df29ce5244a5c81551201062e38b8bb282f720844fd416f821a0264739810911be05bc480880f100e05520b7c88b2751026647d8009024e00b403c8109025a059409488df062a043424b80eb0131059672b86891252077c9a790830df604e46fb87170cda003c4a881651caa31ac3dc416592521a2420e857a825b04a40168315024e01e472b80090d12043446f812d02de40a449481df07de4e3c0ae8a7c825304240168315024e01e472b800911be0f742f8816f24e21224578908304b6111c7de4109805a0c5403c810d11be049c47d800901b21f9c906809880f3237c094801d2286237c0aa807902520074362802d001236ec18a83f10d1204340938d6d12063964236841f125248340ef91c715e250740b2848d052e40a4007871721da19bc6689184805b043446f802d0252007431986c50212336c563410991be00b4094801d2286237c4108129003a1b14319810d024e002485d864b0a0a2cdc3ab8b56805b0434093818b033e007431986c502f6042410881ab019a0f0c32889e9070e3594016843b14b906ae108817b157e1e347888651180613e40d5419f833e062a0d5c82d10561db42bc419f81d611b406c810d11be0024a2c8c13294a203c0aa89250f8615ca0c5c10d11be2b1c57180cd13fe00740758f6108d905960868d6d120611b420f80eb111d049e46f812682532b0c06c4127821a098c00488fb01d6049c094818b035604340e58c9b12521a144d8819f0f9205920e5c01d16ce41c464c41ab8012062c64d892911f6049c09488e101d600743628633241a0c543e4911f13e62fac53681cb14f2059468e93cd13da28641da823d073203b4541418b801223ec093812911c203ac00e86c502de1d54581416f81d600743628e58825303ac34286ef0c4e2494470812902de1d6c3b18cc70b6654440c581a9215505be34286ef124a1f6c47c816f11c203ac3918e1b03562f1c8ea87d682df189c0488cc71c7638fc74241298fb6189c0b79041158a17e4a4d412781d600740048685039e1bbc31389250fb6488c0938a732082013438c90330252))) (q (q (ReplayFast.packedGroup 6 0x246c4b04a1781be03fc5074a1186ae4eb2507cf430c19059e0d88166941b29bc3608867152528268e1860d201e08cc46e4a078c7e214a4deca6f0f2e1ce401386fa8b1f26f42c7869c93ab14ac63649bd91b625c41b189d491af14e433b48118da61a9c40882e68ff33f8c33b472d8da6204c353472b82aa4572200c8d911ae1fe420086a28b7316e40e0872d0e5623bc34e89a5189922d629789bb137a247411f88b493f7322460a83610aee0682052c6c50c6602924f9c1b1001d0ee636083b90df5097e635825e93db1b4c4f3cc15074927961ab838089fb1f1427e49e384b613f2261c89d0b7a228a24dc927001d076e0ed86e10eb9103e36f800f0c3e1d840ed8c63122a1acc1d4840f093506ae3d191d715ba000452441718d0e012c2bf8bcb0c42186c8e89273080d017646a84c280b7016c0b84025804a06aa02cc05d00b1068646c81a093a7150c57249d1891227421eecaab07b923ae50388ea8e470f3c7a246ed80da3ae234bc6970e451bae34b86ec8d6f1a5c37540158d2e00522d5c6970b55059e34b8166803b1adc00e46b38d66007238ed45b0039036e06d801c82af055c00e45a38b460072372c6e500391aae355801c82a7054c00e415982b200720afc15f003916762ce801c8dc71b8c00e471b8e3a007238ac71500391c4e389801c8e231c4400e46e18dc2007236fc6df00391b7636e801c8b4f169c00e46838e3600722ccc599003916a62d4801c8b43168400e45e58032150c8c844c391ae1a0a0b8c5bf02e109ae36285e480b30164135420d982e083211cc4850471040e261810293a30f54959403d8f9a00f208ac63302290b4607782d0890724ac24141878f8a061a4e6c06f165d04060c88100821318cc084457980e22b02010c0210af1025e822809689cf139c2be40e79896039a04dc3cf013523ae6c288ea93971bdc4e94023804629824e4c9231ecd047e3ec811e84ff1f3413f49b1804a29724d7c02314b126663438dea92ff009451e496b891e47f221fce01087d06963e281a492b31f3455d41ef804607ba4a8c08f2071251e1e58f3a926b221468049058c822412499c7bf12fd227e491889e9263171c53f492f8fb23c02496c3df227123f63df88fc8be719f42f949298f82273219dc0710675249e33c9222813b0b2c04e492589da498a47cc1a9242d23ce2868bca91e324ec89847dd9816009a061c04b0f9a030a35cd2590fba2372357c6af00391ac6358801c875b1ae400e424d849a0eb2474c49507512386a01801c818709547cc80c321d6371a46fcfe916aa094446ec0ff07b20eaa3acce750d4e1b4c5fc82e68bbf0b9c1d288690dde0f1c2b88635128a26744dd852f0bbe3f2a16ac9092711065e8df886716121bcc53786e90d8210846cb8d210eb2100c43c84a701620b540f88196918b1a9c1d28c7d05cd22ae3678d8a915315a45e946298ad218a2447c4210805000e0018f9e8253000c094486780065142418c0031511202600193348813000c20447eb80063c52029c00300a502de00180b6878f000c1e347e980063f723f3c00324011f960018bf28fc3000c54b47db80063dea3ebc00314cd1f3e0018f788f97000caa147c98006538a3e1c00327ed1ef600194dc8f2f000c9dd478d80064e9a3acc00327b91d5e00192da8eab000ca05474780064e1a3a2c0031e2d1d0e00191528e73000c7f247278006332a346c0030d190fe600183f88e3f000c49746fb80062baa379c00317051bbe0018a288dd3000c5a346d5800624d2348c0030d211b4e0018b9a87eb000c1fa43f780060fda360c00316391a9e0018b9e8d2b000c4964693800623a2345c00317451a260018b588c1b000c5b4458b80061a4a2a9c0030d29128e0018ace874b000c5ca42e780062e32149c0030fd50a4600187e4838b000c3f4410d853a0fac0274039a0d2123c01c40ab8006154c5c18ba30d9e128449880ab0de21bdc00e810d246e48040af86b90d66240c2d088031cd236549fb410d800612844988b831746154c055800317061bdc00e86f10aa62e8c3678a2919aa313c4818b05161210dc0869011187a39a45c68d5b13ce0bfc2c5800f0e4e057c148860c8157000c3678c4f1612071451487ed112e02ac00e8cd511fe240c6ab87310e5e2c144078437159e06ec25186010b7a40443d48a6905ce252c4e4877b0f0213d47bd83a51cbe52fc3408f2d15d6234c06a82931c4d154e0018b8317461b3c44b8b69266a0714a0c80030d9e28a421b902b0052389439785530bbe0e8a0d0c69d0d4606848fd41c5838a1cc2342c6391f1e1a7a04cc0990f611a0e3b5876d14a919fe3ef804b0d0e44ca1ddc003163a0eec5a3467b80062c746838b3282e7000c0b9466b80064fbc5cd463d8f36239c57743dd87ba201a314c0d3017d18360db81b30d724be405f458ba0b638ba087c0b50b1e162c08745f1800634f45b445598ab2135a0a6c07d0299175e0e28a9c83ff07fc82345b38bd620322d2c5eb25ca10622cdc091011e2a422bdc58909ea17622bbc58f0b1629da2b9d3fb1016201c91285f7080d15b643390f88acf3c4c3ca44419fa61cc43ca817908660e021d1c7a9228d056e4a3835b088104ae07f8ee30cee150c9678ed7075e126409583a302b63d222a7c539001d129606f8a9a85cf192c32988d50c6e03444b588ad05c6) (ReplayFast.packedGroup 6 0x1b3c345883514663b4c374426184e6043609f810d042f1cb4934411783b20982086c13f05ce08dc08b88e714de08b437986d30dde085c086860d101249a43678778821b11ac88b87c1188245fc00786c108fe2c24086824f02c305846e08543035a06c433b410d8f8230643db8543011608740b0408b86960434045421785ce445c4738a6f0f821bcc93486cf130a310410b800f0d8224a412a81071279261637986ef0c1a20243bc42178de61b3c1a582e711ce29bc3e08c41001e207c13486ef1206107c215843d161229342468985154a128c1db8d9f042e0e5208bc237027e0b9c4738a6f0f821ba408b80270d821ecc53ec2331565045e37482e711ce29bc3ce8c0b110a045c36087c910ce10d493441178dd21bcc12a8ba70a3a29f4584818124920ebc08b84a294fb11cc79b902b09463b7c3064237827e08dc37e86f294f3239c50b4a7392063ab43744a6b8fa62e4446583211c5108de09f82e711c604fc173822d046e298436983a514da29ac4738a6f00061a2c53986c109120f4c1d49195154e041c082814d1b82003c2d181590a7e1abc8cb84f294e71bbc60a8501151629c66f4894294d704fc17386f311c61a2c36788e70ea929863699007074908de09f86f3046e1bf617388e724d21f0ca0c423794c22c2437d86d3074a08b409f86f314d629b487484a3182a1bf40e18cf10dde08dc4a18a8b24d11bf631b86ef0de61c0431a87030dfa33c2536d3cf0c1929ae37d86d314920e92533c6fb074a1b0411e839511ce20c2530c13f05ce239c1534a5d80a2540a50bc7c312051da6372876889973b8c338906f099508b609f822d24d1277606d841c845b08b4374813f0de61b3c82945c38b86170469a483580c2277441a422d827e08b4584835724c908b609f8a5d045a1bcc1ea8489142e0ea252ec6c106aa49922f1c7bb0bc508b609f82e711ce08b252cc7fb147b1624357422d845a29bc34584a311b22814379422d827e08b2504c8d90dee1a7a4e1c3d50823336c251436f8912105493891c709a237c4208413f827e2364369881b13860d641ad8a0906e60dd41b780cf1362406a504c6f30c9a1b444d8864e93871dec9d687d68ed31b8c03945e988363cc40ff45e39b260e921bec08f03fe025a09fca590c62183440786d30ef61f5c09f8b0906fa0e9480388110bd21b042f18921089228cc87489f109121b943718ddf2755178e2f486c114b218d431b86d30ed204fc1be83a50006401c40d86ef14121bec765900f18f6246c4cb89c320462fbc2f18cf694131ba452c86310c1a0df400183a5147a079c5048688947b1dec3eb86d31036206437784a3147a4eb22f4ca5906fa000c1d2813f0da6206c2f4900f0c6a18dc00183a50da61bbc120891b132e408c5f785e31851296e490834b202a2e422f4c6350c6e1da4803881b0dde403c120891b0bd129667ff86d29493364c360437d8da6394436987690f961dec3eb88e506f9291e09580ff287605321bec77b10221f5c09f8b090da60df45374a45a22e124c12e83f9074d27660af841686fb206c40c86ef101e276425180cd147a1ba4490844914661b94371807306920df251ec0cd078242cc6a989e90f2a1e044a1864e93b31da437986ef23121a244ec86bb0da21e5451986451dbe338c37d4a3392425452511c14d110e47a2322c79711b619144f4894293b31dec3ed86890dde27641058f38942324842248a1f251224544428f6c86fb1aec3bd865320c21f6c1d8918918110cde37984a30fd6045e06f8116846b154c33741e38dde23bc02987a904163e3209fc6d30ef61f5c4088a1106fa04fc9d6414d8e361a0c007413f827e1da40a687cb10c21da440781e30ef610a450f86fb04223d8c3ed8786829b288c09f881b10321da4377833703c639447ff86370c6a08d41058f8d0816018445689c512f2053467b41e38de6078c516c6330d7a0ed4514cf050945078e23986e908d6078c37d8ed9094600ac34487c515521c6c08387ea866f0cdc3064a238566206c40c8769046910a637986e91e6e3a2c2518edf0df50ed64b782b19a6e1a2211ac6f30dde236c4a187950da23e343c089d8827f1e7440d88190ed21bbc40786c108fe2394537823514460ac446d86370c6225144a1896d131a1e542148f1d1b8628dc1da813f048e03cc1ce4a23846a29bc360847f0ed21bbc79290d111ea100c214879494331b0423f888f0dd108d653786c108fe1da437780010566082c6838633143208d450f86e90842358250fc92119dd08d636086fb106208d47434a19981606547c68a8508150df6369877b0fae204450883a500060df447286c10ed24344792847f11b6206c40c86ef14de364c37d8a19128600843ca84291b8628dc201813f09460ac48078c7b04660724344882f141928663b482b30c07082c12081fa86fb1dec3eb86d30ed2206c40c88111422000c1d288e514de180c1be88da92c30f0c251437d8dde1bcc3b4881b17fe206431a86310c1a0df401089430f2a1b4482f8f8c86fb1da4105837d1d961bea1bec2b312420d2c0f181fb04661fec2c4896083c70f4c1a5892108d60df426b806f24b20ea408381e292c30f4c2058403027a107c00e88dd1811180e53786ef0da61bcc5ff86e9054e3a9c239842125a618dc31a8f37150e1f2c25181e708061a2415882b30c06)) (q (ReplayFast.packedGroup 6 0x128c0ef83d51c8e4aac1a4800f08ce03ec70f81b8897f3acc6c887d30df504a620f892b1862189437387610eb6077c09484a31b221bea1f9c10d018a203c1f987d70fd2239453784bf0c1a18c439f844910233a9c584473f925624546de873f0e76156c1a485fd1c02135225fc92b16aa123c1a184bf239e245225fc8e514de123c1a18aaf09460334495841f089230c45848625102250fc4f243f391c6043434583f30fa21eec1d287d30df612fc062848f06862abc251892b101e28dc40880d90e7629bc1e18a6a946f031434583f30fa21eec1d287d30df612fc51b810d0e22123c1a18aaf0946546c53783c314d61aec77a4a6b94de299e251820122ea2c2251bc6890de212ca25fc6890de204345aa84b39a8a18321f9c0c5101e043449584bf1c021a2c1f984b3001e0d0c55788d301b21cec53782010c27014458444bf8c3e17f446444b3874a24ac38a87191ed618341f7848594561a221f9ca2707e6023c0d881b5187e126453791f11b8236e41d8868f16110806086892b018a203c2448a330fae28dc10089d9258e10540ac848500e60d2415d8ad7001e17f413044858912080420a89d912561894259800f0e2616643574201891224ac93b8625040210740af848500d21c4430986af1022166400744858c4a24ac1d483af097e130440884850ec10fc649583f0946f203c51987d7146627ee4738a6f0d16279e6c784a290230d0c18f88ce8c2749dc3128489125649c41d784c1180e19a43b045c38f76289a242c62518fe233c99d87bb1129080693b8625088a122449584b3059e12141008471075e130408581b50ec112ce1a1831b119d121622282cf16aa08043b084c124e1031640888e7018909862fb86ae83d70ecc26940c58b86043425980c51022238c345872d12561b044078a6f06aa27740f586dd0dc249dc0398349090a1eec3e983a50df608f41308394890b24ac71c88d307664d7a0f5c6c114de0d5406285c3021a12cc40888e30d161b4c396880f03d611ac2428613146e128a49ec15f0e2a1aca309c92b03be178c309800f0e2a27643b0862524ed184e0ef892b0686184c3128c07287a02dc4f345e38c3e1c4c3b04485818a1b040f58487090a11ac53785c3021a12cc40888e30d161cb449586d30dde203c20f843d151622ec2ed85e303be230c40bc9d9001d178e49585e3001e2a040eb83f709a5178e1a184d107ee445c53541eb901e043425985c310220314471868b0e5a27743608a6f06aa1b4c377893d083e10f41ca8a8b1e4a0e5c06f85e30946367c07081eb11e9178e49586c10da6077c06586fb14ce178c513815f0e2a205a4eeca6f12561b0441883b70fa60d2c2518e3907662c9a49ec3551256238c345881d103e28dc1c084a303be24f46a68631016e1834388875e927b1dd44ee4817891a06e2408c5c3018a12cc086880f0fae204436f8a328b871b4c06286c1021a203c37485c314de219c1aa88170fae0b9c3f488110dbe206440d891f122a107c85983550dde1e5449e894311b5205e36085c310ce1b4c3bd926714de0d5437486ef103e20743e18ab324123c9486e80cf14811fbe47387d6846f0ba419e9224818b031434586330d82238c47287e9142d0406461800e818b18cc25983fb0d82043436986ef101e0554396881f0d8a08dc37d8a7314fe2a2c4b985e3018a075c51389fa818b1b4c36084b307f618cc0aa872d103e1b1411b86fb14fe1bbc54589730bc629cc40b810d101e2a0c51381951912031425181010c1a1c1434f869d02961fbc8684101944e23ec7ed8100818b1bbc54380c50d110406246892b278e19f4312875f02021baa543c6c524ca2c84542ccdd0c192a0e36986c107f618cc36286ef13f727ec1d24a7f82aa08dc36988170d82239c932883106aa10f478d4a738d8a1b4c40b8a72942f3534537423794fe183439681550fa61b14259810d046e239c88b8c41001e285c540c7d312560d2c0eb8c7f1ad108de39681550fa61b1431984b307f60434369880f074a2a04495834b0d6a31fc5c89277118608dc0ee8f529503207c36086ef0dd2240c21c8a8b12e627ea53fc1550da61c1436286330d82239c53783550d3a1fbc46d45b1a50618949e344b3896616c43eb46fd876e128a2d8c77b0d162c24028926489e313c42d8459d8e221abc3598183235a31a433b84f119a215142d644b38dfa0434502892b0812203c51187e917fe1b7c48a8acd08b6236c318860d0e22101435786b3096616742cc91ad21de0b6444382c4944723ec9334a0590221cb493349dd8eee008237ec5c314de2c2437e88c180a21a2a37ecb090dd2170c537842110ce1b0420486d311f649a440c881b11821bf449ec20b1ac123061c08a6e8dfb29bc79280208b87239c47287d689ef04f4359426188d6135426881df07ed08de49580cb0fa60d2c460804f17220c7c14e422d8de6355c374413fa2761832086c13f021a499210bd191051e041c4a3410d827e085c11b813f05ce1eec369822d021a1bec1308b090b86310437984f70c6620d437e83b31252057c38d84c9875a1acc2e484c89253003c209874d13b920d62f28a23197113de17387bb0df6170c620880f0de649a437e881f103a0ecc3678a050c96193425184f5185e18f434481e909ee00822e1c6f30c1a18c42e1950b130a225c377880f0d76) (q (ReplayFast.packedGroup 6 0x1672015c203101e043448f8915018a1e74094802b089e0bdc22e82f31612238c53782e702661bec3a2854d0f8e0a6c14e83d9009d04ce74586e88057203c101810d123e04a448a82bb018a107c47d86e902f21894039927308be060c0c4818d161229bc1ab802b02661bec39c81a8826729bc0998dc71caa009a099c3570b8500ae53783570dd2189c34488fb026600ac1d5839f0b870f642c7ca2f09450e7e1d88a6f0df606a66a59268805729bc3ce874504aa0e7c4c388e3094600ac1734133875e0ea412e825507f2003c72b81330e8206e20bcc80f0406043448f80c502f2233c4698c0b0f5649043b081b722d505e6407810d0252247c1018915057603140bc8341001e06a40db81b519cd06a63b081a70352339a0bcc80f021a04a448f8203122a0aec06286d30df62b841a687bb0f8a22c404792c104ba0b9c34488191036148c0bc92d71fa105e647d87250dde1a5c4728a6f137a34dc6c181790db5148e3b0875b254604bc98c42bb8126187c44288cf11920bcc3e3834c840704a4062810d101e1aec101861f0a46247c36f86330576080449a82f08577043406282030a460e9436985c30dbe04a435d8dbd0b1e1c14306891f057618cc47d92690d1223941668a6f201a128a2c7c76f0c66236c4728a6f06b60d6431982d30dde1a7408a8576821318cc084858e8b871b4c1d2876f021a148c36f8dbd05a6247c10186bb101e1bc499d82e905e6238c17388190b8517de20a8b088b8718cc377858f12e22c2409e841a8403024c04888850f7649d48498d85119a1504100834c8a471a2c09487d70d7612ba25fccdd094512be47387c30fc10aee04887e301fe12ba101c10d04061cec39e86f10d761b4c377880f05761c445aa87190c66148c6de82d3067a233c60583a50ede238c25f82e68a47203c96081290fae1a2c3f392bf06364bd215dc6d3021a031409486e904061bc415d860d0c621aec37784c11b7a238c16982e70fd212fe40c84be898304a437480c509821a2a15dc6bb0dbe0aec1f7449980e201b437542038406126215dc68b189e2c240c0902502be003c15d8407083e1f82260c6310e0a313c58481811206107c845869e8933126430686310d76043436986ef0fae0b9c3f486df1b7a206440d8705097f12fc2c78b08897f03140c082772049126609480c5021a203c10187d707b636f448f849915423dac3a586791192233c1a381c489333fa436f8633123e0b9c35d84af05610fce4088a6e87b71b7c31986bb02de0bc63ed864a84c3150c279420391c604a435d8a790d15080665d82f10f3506463dd8aa882530fcc086892b018a203c0948191122a1a2c100876101b2187c5378e0109a60ec41ea8a66840304a4407810d1256064448a87d703be0804584877b24ca24ac48a88c0832304a41f9810d1256031436986bb03221b7c6de86330692080c0ef875309460f6c13084d10796336c537426183ae302c1d2876f09122c2408993ac840704340c88dbd06921b7c31980c50d7604a44958d1909b2270c53741918d7604a41f9810d1256031440787d703221fbc3dd8a271c02075c93c84d307aa0f2c2518a6f150a075c3dd892b02de041c65c8499197608a43cd41918fae04a4086892b018a203c0c8868904c212fc26088d317221d4c10144c186960d2472b83ef1a8e27ea25fc77b0fa6395c6a384a3097e0d241f792651b1e1a2a25fc7d30df61a2472b8d470946010c4959503019a0f0c4608b09091213540dd811a84c31b4c1d2876f0c1a098425f8861191912fe495852314560fbe36e86e100e5098649586250c3e1d4c70084d5069201cc51586e083231f5c1f9810d1256203c31387d107de234c1a181910c1a225440786b50c4e1aec2fd938b09cd06463e8892b0c4e234c1a186b52a3201341f7867910e904a61f9810d12560314407812904c24c6c3eb81910c4e1f4433c88d3098a1d8a0c8d31b0d1606442228453091f2c2416cc05114dd06460c882d91cae351c251931b0d1601cc36e88e708af363c53742d99fd20f4c3e986b507e2013c691807284c3031409483f3021a24ac407826108ae0b640b78aa90922075c083917f0ec230fc24c8cb90c4a08a46b342d988ae04a41f9810d12560314407848f05b23fa41e9834b09631ad40278ff31721123e24784b117210036006800e85b3098409480c51db2080416c445784c21dec094841f021a03143e987d10df6395c6a384a304022c2479a926485b32c2425186fb083e3cd4a814261818a04a41f9810d1256203c3eb82e708ae30c42028a6f0c4a075c0ef88f9098213143ad84a305b2234c33c80cd18161a240e2804f154e3d0492d8633053209848be412987e60434495880f0252187c2e184bf0f7a1d843eb951911f213146188c8105b250cc2fb85d88b87203c08681290122170c30681910fde0e940018a73146e4c6c3eb4a738c3e24ac71c88c906960d242fd80730dba174c38284e714d735143444a378fa2279664686888fdf043430f892b101e22142ad88c90f761f5a2e1c6d30fd21dbc2e183a48e7f075c6054129825229bc22b87ee897f24ac3b087bd098a35e2094c60d07e603140868129161249dc25f84a304021aec66e44bf8c4a24ac21f81df194a0e943b0868914561b72094c3690c1a107c0628e0107e60434495880f07f60d5c09487d7097e) (ReplayFast.packedGroup 6 0x1bcc43386c114de0edc25181df09821a9c048880f10620ec4037806d077e0c94471885b0d16148c3068207226e1a1c05b8689050a0e943e084ae850b1bbc5158a210dc21c4c2d38512840f0c9414b8285040e413c1d245618e0a18e429386648a47219c41886f311c61a2c3608a6f076e128c0ef867d0e2e148c1d2886911fe1aec3ae854d8c022282291c7c10a8a3dca1dfc6c114de0edc251883110ce0efc491845f88b603aa1dfc3b110ce1b040378a6f076e128c0ef84db00da05a41aa84c10d4e1bbc407883104d2128442d868b077e1f648878689074a21a47cd889d1136182c4a982430f4a0e7428e852701be183433e87170ce90efe43386c114de0edc25181690dde024c41882690942117c30684af13be0e9434488690a4e1e947cd889d1136090c1df44af8a2a22243608a6f076e128c25786872286118a257c88910ce1b0453783b70946077c41888ff0d7612bc3ae445f8cfa1c5c291888908bd148e0ef83a510d2484c47f44c1901e1b04418886707620d2c3e98847109220dc2608a6f0de60edc24184a289831b4c41887d314de1a2c6f684c10d0631041d280030ede23fc3f986bb00a21624289c6b102b22c2226dc46b08fe133c93b8b088983183448083792b5912be2f688ea88d3056435944638132293c1f786ae88bf1f0433e935d25ce093c9e8445d87de103e2d3839f8e261aba1c3c67d23550d362d086ae863f24ac618845b0892318c98d862527464b04915840485ef023c0498c1c859b23d453142bb8272421c3af415d81fa074c9c7815d0e3606e214ed1a51c89005e5518016852b1a0472280fd009645144ef800f068a45cc29c80730b9a1612145c681027637dc00e8465233615fa144c5a710090a1e41787df06960c7c4ef888504fd080e3ef834b012618747a589de83ff074c60541d1924636f43b241cb8ca613d49c641ad82b2007208bc04b03ca1f648db8725233624bc3188ddd022e01cc30a87252336003c31681d30b9e04c40608df70c9a1af400e41a98da61a9c6b9868a825b0ecc20b402380462812087c52b11e903163828108814749cc20b40818d8e192a015c6df0d5d0036a3c800c804700ac001810d018a04a4101812d11c6008c369868b103e043c7f484a3103a0e9437481a903964dbc1c78a5d0d5e16243b786ef035a1fec4cd8997060a07c4432898f0102091421c83c50145072e36980c502521ba4101802b074a04b408688e30d16008c40f810f000606a43b786ef151e2a2c4c981cb18be29740d641cb8a3a149433786790d1106b68118a5883531a2c36284ae821f238c34583a50dd20e3c36986ef0de21c4400190070c661b1485d89710d3a043c0f9936e8047183431880c5025200ac09688e30d161b4c1d286e9071e1bbc0018c15151e2a2c526898b137e008c306876f0dde33c4294901303e6091448d8305016641d467b40238c1a0e943748a8f0c62305440e881f185214ac4738a6f0f861ce41ac802106b6008c1c3412f81b61aca096c02b074a080c09480c5021a203c3eb891f122a04b4049812f0e2617f438b8189035104be30f80930122247c3b0875b2546049409782cd0d0e103c0d4c4850c1904b63eb88e50056203c08681290fae247c10189150352225409681898c4e233c46482f30fbe0d32096c02b018a04343eb81a9112a003c4078203123e1b4c48a83a502521ba40c4812d035a189423088c9092a0a5414383a6835b0bcc20f927300e606b40e581d1031a128c1418285207504b6407810d025200ac3eb8203123e24540c483a514de03140d48895001e1b4c20f876f0dd22e44467862524e62c240d681cb06ae128c144828b025a02dc46d41a98056031408687d7101e080c48f891505ce0e9409486d302460624472834104a2203c0918689123e023c48a841f0dd229bc0d481cb24e611440c08625229e148c1d386f107b2351480c86690c19072e537876f16120d5c0d684a311ba1f2a0d6ca6f14ae2c220d4c689123e107c46988cb0c4a0c849398b0906ae231c30692590b1d062648f82e70dd21bec0e2802d24e6117c5848e8b14dd048e48f8627258206242a688cf063e048a0c4c91f0c4e4b041a083110247189c48f88e5075e0e9c1fc8123252900ae0c4880f021a0314094802b0fae1eec0d6808f03fe06a434580910ef649942038612835b302c01391e9001e187c93788cc831300ac3eb87bb02520314407879b035a064415d8071031106b601587d7101e1a2c4738a6f0f761e6c06280911b4606b4914825b039506b601587d711ce29bc0d4868b018a0a743d780511612125420b81ad075d0a76015880f0fae1eec3cd80911b46239c537868b018a34a40e5c613011e024401581a90d16080c0628e1b092a0584357829d0c1906a601587d70f761a2c1018129018a043440781a911ce1e6c2318bc705760244047849505ee072c69481611b82183414e815e839713b449287af0a260ebc2b081ca85ef1eec0139093262a249446642bb8f76302c84991e9194626820d4c02b0fae031417b81a91816009c91488e709b506a6062812900561f5c17b808f03fe239c0d4429d8d8a13020d4c09108c611a40c0933c83131eec6058027212647a465193210a824a4a0bcc00f18163f42015c203101e043448f89150252031401586330c62183438886b31fd254443b0862524e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14458486fd10ce02dc41883b10c0a182c18c86c50dde01844e2868b0d8229bc1aa80b70dfa20c4134886709420ec440c86d300463c94a54859112a60c043fb4319887a1b2c18c8900870f1b643d443199032008a181c6a714de0b9c34588210fb60c6203ec06b0d161a24353830300fa06a66c482e680fb1a9c1c3860b0c0a1a2c3608a6f06aa1bbc05b86fd1062219c1d881a91ae61f84369843b087a01f442980611bd23b844e2863f1f0106a635383870c1618143608a6f0d161bf443386ef016e20c41d8870b035201f41ce824311fe240c4778829087a1ea21cec63319f61e9203ec77b074a1f0403e438794de1a2c6b68b090dfa219c05b8831076220646b986d286071b04537868b0dfa219c03586a7016e20c41d8807a80fb0e943458d6d16120d5437787ed103227dc11f87e111fe10ec21e8827115a01844bc807c847f087412792de80fb27141d2823f0162183431c869d0d3e236c2748593134601f4000c001029502c633e8b55016108fe37887050c1a19f4058c38727a101ee6b68b0903be0444134889b004620841738819103601ec77d890280f7226c0118d6d1612204c414882706aa1bbc250846b0766240c2ed843d0f5222b44298061114625b44bc89c512a60c0c03d839d24620b2c32c880511120e9411f8ee10c7e246c2c980b10d4519662c49239014e052c07986a30cb21a8240dc345088a0b0caa4481983be1cf41d98819088a4a1240cc1df07de20442d09277031a01ca408d467001e1fee38a86ae8e7b169c376845c80d71a2c34486a714de1bf443386f30c1e1cf403547ef93ee1ebc44483b3001e074c07e87e382be06e23d7c9f7155620142d385a90b420ecc00787aba4ee01d23a9cc1316110fb643883ec8e7b1bcc3458e110de61a2c35386ef0222128439e87290e0623fc413882902c51cf634586a70d123ea4379428991120a222b5c7c70ad513de1eb88048173077c34380b884ff09fc048820289b7248ca0e8915068a36f2233c8050ade0f5e2d0807286f72d5461542fb82be48dc1ee42f9850e053a17bc3d703a10b8e27b8dc283cb1e0c3c5876d05c626ba05bc0b70de6219c41886fd03ca117c26d41eb86f61e2205bc2f910ce20c437e81e508be1a2c1d881eb06960b9c49581df164e4b5417d864105ee02dc39e84670766192c36285e28e7b1bf41d8886710620794537834b08be4b5434584470c250bde1a592d50c8224ac59381df101e301c45e876524ee06dc45c849f05ee46a41d242f9876220c437e81eb03ca219c1a582f90fb5117e1a58c631242117a17cc04b0fbe33b417c82a28dfb1b0437e8a6e86330c643c5466d8e2e2f120f2c1eb03ca0b9c407866d11aa1cee3ed87828277077c33e813b03251b2645586f28cdb07ac0f2868914de0b9c40787db0cd904ee422813a8cdb4a9479740ef81de03b402946698c0a21bc44d46078de6202439a459d8d161bbc27086c90d96402c480879506ee41d43c280ed1351138647f868a857718e435e8d3f0c9a037c84842078ece0e920f2c831009607ac43383b1040e1a1c0c980eb03ca1e32075c1df12462efc03180eb121e32fc19f8b550575064e0ef819310a9081e3538a6f03d60b9c3608831040e1b4c3f48d4d0c66203c192c6ef0c6218dc31a860d006a0e9454c91a90f0a2004105809f813e4202103c86710621b040f582e7040e29bc40783b1177e018c42284e10dca0c92270c6f30aa20d54377880f0c661bdc35e8d81074a00d43068f85010a138446d432583b2012c353818d064a1a042ce828b22be174633686b2864b2c2437986ef0c1a18c41e38d070f9a33b47a186ff064a03b4452889d127e181c43888ee8b9707641dbc6e50319081e26d86f283cb00d402581df0d0e350489b938f036a079432092852add07963e6875f0eba040c310928510bd064e49182fb10b217440e8418d82b2487c0c980d30b52007209dcdbd124607444e685d100e502e60258e271c8a079405c853711e5005e340804b0b3a170c09d800f002e06348a241eb840e1b044188867076229bc1db81eb108e212434584a30b9607641a5880f1bae133a0f5c6c114de0edc2518207101e20c443383b111c619a434a81eb03a607640079037067e1a2c4808757083e0ecc26841eb91c619a434a868b14de081c4078867076201444808b09083e07aa334c8e30d161b0453783b70946081c407883110ce0ec40ef8669001e0cfc02889011612107c24584ce8cd3238c345880f1bae219c537820711c61a2c2e5880f0c5b29bc0288b09228627622e5c3b30c25170e07e859d8d0239122a6c5d10c550bee1a282fb2839081e10388e309b5144e0258093006a14e434089df0b0a0c942a644db901e1306688868a877f169c357420789821a9c379820710a240dc34586d3011a136c1d283bf0a25148e28e8d628a271dbc40788ff0fe61aec3628a3c89b7130481b86d310a21a2c43386c114de0edc25181df06aa1a9c0498091101e20c41d887c10a4601c41a28e4b05f6136c119824f099e23fc24f839d1c0a10f435d88310f821b0453783b709461bbc1df86c50dae144c3068387025d148e81b86d310a21a2c26086a700e6282c2e583bf0d4e0a5c35745138c620d540768f25191223d47cd8794895f18c41aa8d730db23c946448d3f1f3603b453b43bf8e260a5e3628d72840f) (ReplayFast.packedGroup 6 0x1f348db82891fee003c01e8aa4812b1bcc31986b71b0207640c783a51be600d406f80950c1901c647186fd006220c408f80350c1a18c443380b700d620243e6811700e21bcc02583b119da13340b382bb0269090e3f488da826b01c40b685a10269059e53786c10fd2353208fc11f10ce20c437e80b7006201ac379804b0d4e0e940b386f10dee202434086af2336171c2d0857f0a461b4a0b3c3a5023e219c08b86fd106200c402586a70d8229bc1aa80b70762059c3ec82e70cce0a7412184f50a16171c2ba860d1a060a5431886d3226e39141e3912324150a761d28a6f06aa090c3068631182a1b4c2d0923a852b219c41883b1097a133411290c10c620f1a121c3a500de01ac379804b0d4e09a4250865503d612f426682252182231463b82430482177a112cd2f2691047608e86730a3a23120f5c68100960a720b3c8fb24ce059c4338117074a01c403788310dfa00c402586c114de0d541d88ced0976131c26682950c1a18c432d8a6d078e147436984171bca4bc406d4167874a219c08b807100de20c437e803100961b0453783550762238c1738ced1b02131c2668639052a183208fc90b022f219c41886fd016e00c403586f30096045c2e785d3023e1f3401a8581227a183208fc1170dc618cc1d288fb0d8229bc1aa8d8124d1045e43380b7122a1124038806f10621bf4018804b0762045c27a811f0b8e0b9c0b383a503d60f8c40592451a5e2a8c14f82990aea131471341eb8ece008c3c1416785ce20c437e80b7009629bc1d887cd006a1834318813500461fa40f5864e822f045c43380b710621bf4018806b0096059c3e680350b02072630688091d29059e05b81170bb2162443388310dfa00c403586a7074a059c36980231cd5059e2c486f30b4218cc35e82da822f01c443388310dfa02dc018806b0c02466c30a85cd022e059c0e9800f28ce07220b3c5cd0062219c41886fd016e01ac8cd860100e20ec408b816703931b4c1d286a710c6008c44d4167922a1124038806f00960f8c40592451a5e2a8c19c829e822f219c41886fd016e00c4035919b122a112402583b10f9a045c09ac3e310163d1c14f41178dfa20c40188867016e01ac48a844916121bf44188031006a183431886f30d82219c1d88f431a0e037c08b87e880d7248c26d931b254218846184031816e1bf4418886700d600c411286f309b630c422482bd026a072447189310a2d04d643388310dfa02dc26d844916120af409a81df12464c6c61886c108fe107c53783550762072447187db02ce1d842e2880b054a100a0b3c67d0c66077c49184db263630c4224845b0e82059c2ec85f50b3e1a5c0db81b509ae0b547f380be85ab2a8ca3e8aac826b1bf405b886703be248c41884db263630c4224845908b60ec43af81d10b8a185c0e49467248a003c55181b50269072636988e303910af643388310dfa02dc26d844908b230c498d88fb11c649a43ed801100461fa43c1401185121684922801d0d5e06c400842258d4e00c403588fb0d120e7416a837b10ce20c4344839d0dca1b8c039834518621aec05b86fd07620a2411282bd001e074c48584d8844b1a2430786c114de0d5405b883110ce15e49268205044a218417387db11361df477f865287af0b0c8e983b30d5639821cec6f70d7a353a16ac725006201ac05b86fd1062219c1d8839d02da0a2416a862f122a238c61885a1003a1abc2ec81b1273d0e7603586a711f61a241bdc6d3011a479493442d58e4a243414488e305aa1f6c1bd42d5867e222c16a94f728ce133c2d081d900e50dee00781d306021acc0a681b50c1a1a343188fe702690c060d88153035e1abc94283d682db112403ec7af13ee2224022c3b3102d00c603588fb0d121a9c53786ef016e1bf408886c1106209a443383a50062248c379816d1612112403e92692a2e55c4369860d27f6011435e814d0d5e1acc2d3889307b90116250804485c3169c1d9407d91f629bc37786fd02221b04418826910ce128435d8301008b21a430782e121ae0dec0a48f851bd2033c03e8a1509f601142ae437b90d2346a180c8690fda008c68d414990d23e1432688d51a9e1c0c0a4416d8d12183c1d2886911f61b0453783550dde20c41348867094211fc44d80230fda37a486b82e10602102c201816d06f201f43668a150ca501f64a9908f106500c61d2806b0d121b045378355016e1bf44188867076200c420f8c3108b21124584807d26361a9c1d2868906f6171430b839d0c1a149c6b194cf0da50e760ef867d24a62d54388833f0c66135c9f589ec86f7077c3b081d1066b1bc433e84b28603226c45182e100460c0419a87ed186e0ada03ec5af0d4e21a437786f30c1e226c0118dc305c204f403e86e30b420072018c6a7074a21a40358a6f0dde02dc36089150d76238c17387db295e37a401841c98d8229bc1aa8e5105cd05266f487a10f3e090c0e4407d828e050c0a487a910a621b46f4891b0ee214843cf406b8d161a9c3608a6f016e1bf4418886700d601f4430808d10d20e9418182e7073a19f433686130cfa27dc1bd439d8d161a9c410860d0b3a1ebc3a943198cfa0dea181c7c1100a381c3cd821d0d5a02c404c407d80fa01ac34586890d4e29bc1818f9b0dfa219c3458a6f016e20c41d8805116120c6444d80230d8a206218cc68b14de)) (q (ReplayFast.packedGroup 6 0x335c32f82ab074a03b443f86d3012a1ddc72d80c91c2229da0d1c03110ce02dc418813f069623347e181d903461a2446a8017101201c430686c1100a1b4c3bb87750cbe09c407786af003a0bfc2f789f283b300c405b883110ce0b9c3f487670e4e072e1d28b2b1009068e35d813f0ef6005c40486f30c1a1b0453783550dde1de209fc86700620ec441886fd0612077c0388b27063e1a2c537813f039505861c987a6827f24ac36e93050bc60eca038c01710ce00c403880950c1a18e409aca170d810256345802f24ce1fa2038c01710ce00c444b86c114de1bf408884a105b22c2403880950de61afc30687050c721bbc37f89cb1bda38445e181a310563c9a04ac031016e1bf4418886707620c2459389dd081a0ecc91887e880e31b045378355027e005e00b883110ce00c41a58a6f016e1bf41d88071005e1a2c04a8135061205849c28625039749dc30941618cfa2c9c184834b246e220472a8719091a0d7433a93c7260a345455b88af053504d61d8886710621bf405b8031002e01c404a83a5005e1fb41a58a6f0d821bcc09a811d0fa60b9c0b080b70352219c018802f0d16005c53786fd00a22c24555856901b602fc06087db189106a62d4880482cf21f47ec41618d161bbc18987671ab6058441682130f0905861aa876711b628c4432885302c2266c31f887d0572180a0b0c1611bd904761a5811d119905863b3882b11b637a4503415d891a2a9209ac02f0de61a2c91b888100a2074c07e8b090766133c20f815d037204d40af415d8de61a2c38d81358d7e1f8208ec02f0d160d2c5378fc3023a01bc30c861306960ecc73b92371166267a08ecfc3237222cc402409586961f1c04a81039e0e3c3475f81ce80e3005c01880b70dfa20c443383b1025201c404a86f302062844345811d026a302c4438ded01fa12340a687e2826b219c418803100e2040c3e3813507663d6c0478d7f02c104d62a287b0823b074c2b5410390ce20c437e80b7006201c4584811d19de07fc081411d94de248446041038d820ec443388310dfa02dc0188071012a1f1c3698017069629bc1aa8cef11a646e44e084d918163f0c98285cf036e06bc47d86b11ca249a204ac7c706962c9c90e84831816395438c90c280e3005c53780711612014401888670d161b4c1d2876f0252238c39d926880e31b4c1d280030062219c418834b0d8229bc1aa86fd076201c43458921089249a426c84d118f60ecc803851d0d0619bc092867680e30e94018886702521b4c53780b700e20b9c68889dd0de501c63b7831c802f20c44338031069629bc05b86fd076209fc3ef8287105e053c01e89df23022334697824b2afe248410186230d16005c92d80510bed005e3ef892f00e6076400b403d83a6170a018c6fd106200c401e80710fd20b9c01186d3012a29ba01ec071011a008c369803d0d161a9c37e88310062012c43383b10fb235cc36786f303be1a1c5bf81030eae44dc93b848d0c59040e0ef8513002d01c601e868b0dfa20c4018804b016e219c1d880710de2040c35d811d0d9e1b14379881903be1a1c6a0915f0d65047608186bb00e21bc401e86fd106200c4433878d006a183440487051a824c243594103807a1a2c35381a900e200f401886fd0d8220c443383b1020600d405c880882071dec34586a70aa229bc37783a510d20d547cd8501210a240c3ca885306f226e44da81170cae23544a182410f4d01c63f6803d0d161a9c01885510d8229bc1aa86ef016e1bf44188867076201c432a80350f1a0e943bd886900a23e6c28090850f2a214c4b98993137226fc4da81030de61b3c3f0837906ee045c46a8635128609040fd87a7057201fc297411791b65254328410396121fb440c86330d8a3b84135864c80e300f434586a70dfa20c4018804b10ce0ec4306807103be1a1c6a09137036606d408b86bb2b1a0474173878d10421f34081862c823b00c437e803d0d161a9c53786ef016e1b044188867076202e41d286310d8a288440c8b08822f00c437e80710d0e20c402583b110ce077c89b803d0d161a9c53780b7022e208417380b928be35b458480a51031045e01e84e080e31bcc306803d0d1629bc31886cf0c9a0de4481403d8dfa20c4018804b0d4e1b045378355016e219c1d8806b0de601c46188a2305ce00f448a8117026a0474306863102ba059c14a83c7031a01cc94282c324620eca0b3c06b0de6012c3e6838503a60c0400e902b0a3a3cca0aec3b11d320e941c281d30575047601a83a50cce1a04025811d03b2089c722828b1bee174208ec681006a012c03981eb068a08949d8811d101604dc2d48568826b1bcc02586f10dee202435786b30d0205742d38df70996003c11393fb00c9045e51182e710621bf40188a6f0da6008c3f4809582ce1a9c3198324807b288c173886700e220c437e80b7006201ac02586c114de0d541d880950dca01cc1a2803d006a1a040f58225037615e410c81170de2132a08bc83100e21b9403980b710ce0ec437e803100960d14511803d006a08942bc820505ce0e94353868102ba1aec03586f3022e1ccc3008eff0395045e05b886702ce0f1c08b9231001d00f6433883100e21b940398345144630c437e80b7006201ac02583b10c1a18c40b393b1007a0f1c112811fa4620f5a08bc6e500e6024c1eb403d8096) (ReplayFast.packedGroup 6 0x1a9c37486d305ce0ab66ac86fa83d700841c140a98a7a19e477c93390f9a1c645aa91ab0ce61ed4a508105063642c420e408391ca008c1fd86d3011a0b9c3f48a6f0c1a18c435386ef0f0613fc46d900305aa2fe444e899717f901c64e3831c80b7238c35386890dd207ac173805b00e211ac3e4847d08e611ec584927d060e23945378083074a21a43b38c7b17fe1494290835906b6014a038c05b05ce1f6c35386890dd21bbc0f58071074a239453782ad0dbe1c44359813d25a62c24054829e855b1d9c434863311b6300c807835b06ea08441b68650853f1b7c17483070e221acc1df85a9089e0b0c0af800f01b61054190944a8153203c8d4407180b60b9c3ed86e901522c244728a6f053e01c43a3429f8dbe1c4495686b280e329bc319807111be037681784a2815307ac02d82e70fb61ba41c988e500e2020e04180a906f227dc55583dd16aa105c095927308a2037415684808107124c0c088890a8a0e2a038ca6f0c661b040388d4d06aa1dac3b686330c9e0c7c86a802080b70b9c3ed86a70d121ba437781eb0c1a016c23e847308f62c244728a6f010618c4015870504e222ec08a831f0b7502a65df8bd71bca105c20a815101121ffc164800f0a821ec43a18dc70525016e344860d05ce1a9c02d8083aae20e9202dc6890c1a18c417387db0d4e1bbc02d90751c16020428f864f063e02a44728a6f20060ce202dc1eb0d121a9c3ed82e70c1a0e7c472874700b6208c412860d14de18c4377872511f6193c06786db0c95016e3c186890c1a0e7c53786890c1a18c4679864f0946033c02d825507b2311414f83a680b71dac3b68a6f0dde1b0401880830b1a23d469a805b0b750e7e31886ef11ca29bc01587051c16045428f90030c9e0c7c7d1833991ea16ea015c6df00560ce438a871323d60c4c007845102b23cc21c9c71100550dee0ac807286f3222c444800d001e383c1fc810719cd0ce6445888906720dde38a800e86bb294c5018825068b20ec451402b8dbe0ce48f5802a8673222c4448335801e057c359431d94c60c7218fc6331e150c763088a0311490c4e5df84f6860f1c44015c6df005616842d4927300e604bc0ac921e83d707ac3694301a00e39ac17ec58905d107ae471802303d50ba6388802a85b73e24251423b847602ec81042d586b213e2169c46f20010afe3b58548857b056420b42bb9dbe128a15cc5551cc50ab62cf88048557168417d801c81870f64061429f81f6028204bc07324e60afc04b84150e221f542d686ae853b349c5584097857e323c04b80148537236435142998b460e7a14ac3b90dd10a2e49d89908497096c23840558fda008c37787f300aa1fd2121c53d0cf2221c3e2862726ba1ed473d858511520132084c109055a509a113cd0f0d1103163f688e30fd2090c1258b09044e0e946de82d30dbe1aec1ed86ef018a1832121c8e304961b7c31984090fda090a125c2270dbe18cc3f688e311ca1fa4537824b050f3534360427f8d521bea125cdbd109e247c47186e724e60e9436f86330d760bc43e28627126a234c1748406844f092c6de884f123e189c5db86fb0fda008c47188e5044d09ae4718db305cd080e1d282030497238c17387ed00461dbc39d4203874a080c3f680230496211c173889f0df623946af8a6e8497227c37d928111c6089e5378d5f05cd080e1d28227113e0134313891f0fda008c3b786bb0dbe36f498d855b05a60d244278f6b11c60b9c101874f0496225418d915b05f9092e17387ed004617ec2bf84f51cc5080e31986270fda008c37784d52582003c87686790c1a080c3828b0911b60d941b181150aee1002113c76f044e1a241358278844f247c3b782271862032c37d81df04d6245412588bf0c3e347c524426b83be1b7c4e4863307aa0f8409a424b8ec20cd43b2422783be21343738c07250228cc33e822594de2c249dc860c84331a9c7538b0911b634c41aa86fb13ea1b02101c60d0946122476286c08217122412d83a7075e0f5408541ff804607ee36981eb8d12343c17341d98c3e39e45fd82cb1726111c2fa90270ec1074e00c8e7917f601bc2d541cb8032024c89782ce83471efc29e919082c3128c7828a6e82bb1b741f79283069220f418384d8827f1c9c403411d85320a6c3ef804e81932784448831b1e4102de221807c808b27dc022409590c21a9c04688690f5e0e92018c017027e2024379883110ce00c41a58a6f016e1bf41d88095009609fc3ef828713be0be446689210c02188c3458051161249dc39a81bb2289025604a8017027e202430680310d821a240648861023a21fc0b083a4823b03244308095027e01c4418886700620d2c53780b70dfa1b4c094811d074a1f1c60587f30b12068c490868b00a22404584841f02b9068e0e9834b11a646e44e085cf036e06bc358411d819221843448095002e04fc404860d02c21b02064c689012a005c09f88090c1a00c405b86c11062219c064811d074a000c0b0c52702c2198a08ec1290de6287c26040c9806202dc4188867039604fc43380310d12005c404860d016e1bf436088310a4e04743e982e70a36198a04ac0310d8229bc1aa80b70dfa20c4433809511aa09fc143882f074a34bc60a88070da50256018883103b202543e981a2812b04fc433868911aa005c40486f30c1a00c453786ef0d82))) (q (q (ReplayFast.packedGroup 6 0x9c0a084951815050648f87c7004e095488b8c0b0f6e0ebc92487932482493c8128dbd0fc9044e03886df18c624440ac8f3102261aca04bc0090f92025c47186c111ca29bc1aa82e702860e943b381408287239453788390dd221fc041880716120a94447409791c61fa404b80090d8223945378355028305043068bff0285050636088e52b4a29ba04bc7e90012025c20481710c1a2ffc0a0417188123c7a04bc7e90d822394537835502e218345ff809682e3239453783550fd23c7a0a0c91f11ca1b7c38882e90d66051c27881410cdd051e2308ab88287247c36f871105d21acca868cd1015e050633b867d1fd5025e004891f0dbe1c4403886b309de056406d80970c4a1d6c3b0867d03c102a641c891f0dbe0aac4ab408390fe20e448f89f70ade36f448a92730c4a39c43e3817a80ff1d6c3b095130d6501c636f893c8013238c004405b8e223fa2012d25909260c5200bc6210a220a2a004c009004a005c9d680478dd20f0439c84a311be1bea00bc0250012239400b402585ce1a9c37486ef00b6020c00486790caa154439280a9071e01fc1d288690ece00945848c7d18ee14741198059015e18cc75388db14de3684023826906660a440268dcb1145011e1b2863310d231dc63e836d02850096173807f074a1d9c353855100e218cc4728a6f11b61d9c1ac8047004a3572023c38f0dde1c9437d88df0946033463b835b06b218cc43494af18fa0db42f38651008e2b74385837081530b9c35386e900b6002433c80830f921b040548b09081205041d2876711b62a6c63e863301be147438886748283102458486c1072a08cc252817281531b0417386a70dd21bbc02d8083001219542a880710c66051c05483a50ece53240b38c7d18ee37a446d90d106da01641aa85e702e21c2c34e897106e2138c0a082cd0f0505c63b388bb116a260427f8f228153020c004807100b61a9c17386c10c661ba437780a911ca1bec2188a6e828f1ba44308869074a23947ae8a7d14dd050e2f381430e16051c4b8414386ca0d8c56e88b5065a138c19c8143053502be388866e80ff01fc0b880ae82e731847ae817191162d52057c07f0bc2318203fc53d1fa20c6a038c307108a0a7a02fc4ab05be12a2023c32d061610cc19c40098106016c39280090dd21834584863100e2011c1d8805f00fe0e3c35382e70dde15441348077074a1d9c63b901300b214a446d8ea706c60d9447a893b1302271c4c88215048a30041968f5480ef1f34878405f87620b9c374840900620eec1dc88db02ea1a1c0258767177e0e943e6805f100e202c2328583246201da02fc9eb05420a8c1118f46808f1a9c3748009161201c4306863105ce016c2a88725008e01fc02f82d308424eb202fc38f0d4e183431882e70dde09a402f83a50ece31dc809817311b5017e13486e908e6183435386ef0f9a095406187b702b61474636870d11de22ec02f40478dd22c2423986ef08121b041ca88db1f6e399c0fa87670ed603b449f894b12fa011c0578549066634e43bf827a815f0cb4abd9073015d01c6353800900b62184434886f10e20e94106860d0c620b9c0b884090d82236c7db876d00e1083610693ac82eb0eeca3a83b882e331cc03fc8e50e8d01c63b580ee80bf260c318817514c6108c02f85070f06193c3c5876d127e031c10a402b83ea091a004c08300b6154439286ef0dd21a9c173860d0c6201c44728a6f00560e943b38c7b18ee404c294851d046628d4360817106ea01fc80187cb01c60d6c343891d131a09141998211001105c653782e70dd20ec41e0873909461bec025817123a213d42328783101e202a03fc6e914de1a9c3f685510e4a01fa0adc60d0c620b6a03fc6ef0c1a0e943b3852906ea404c51a8c77295e18c4801815b0f9611f41ad891d131a09141998224805701c44728a6f05ce020c02d872500561ba4306863120060bf407181110f3a1a9c2a8834500fe0afc1c780c30df60ccc108905104f60924023894f1321038e3068705094641d408a80cd19e6038c82e89b0857f18c437486ef0f921b0467c90ff0862353407682be85fb1ba41e087970e720bf425143458c1a1a9c37486ef0aa20d1423e84770e0e1b0425180c30df60ccc69c907306b90d162a886ef0dd21a9c306870506890dd623d832d20e622741aec82506710d1618f811506b90ce6261834482b723bc4d288ed0ece18c480188db02b60b5427f84eb0f0616dc2ca407185ce1a9c1fd808300b61c944308869074a00ac4728a6f00e208363cb873918e61bea038c60d0c6229bc80186a710d20e9443888610dd21544038847d08ee1c1c3608c730df60ccc1088fef20e64144106898b049101c630687050d4e18c437486ef0aa2045403842fd81861bea038c87110de0fb445d897500e2141c36186a500161942145c5a10bb1089645184c311ed044e389800e8107020c11286d30d4e0b9c3f48b09051629bc400811305f90a2e02d86e90fd20b9c04686a70da6008c2a8872506d220046ac8d0b05161e1218ec53d0f6a0c6e5aa8ef885172fe444d88150bba07b44c44225810623943f4822482e70d8c1b288f08107008c02d808311ca0c746d2831b0d4e1ba41738a6f02e60ec41e087970946465418a41738da60e94377826902e60c0472685570f060d541ad824509fe0a2a18ec0a90637) (ReplayFast.packedGroup 6 0x1bcc87d88db03c20d6c4a6878480bb002440486f105ce1fa4374800711ca29bc09a8025161211cc214402d8c9a002c4b8402582561fac52281071816003c7b185450469001e471802d074a01fc35380090de61bbc01287ed05ce020c02e86bd0c66360450480b506e231dc63e86510d3a3c4c02c81f30bce05ac271800680bb020c02e82e7005a0e9403f86a700121bcc37480250fda2394537809716121d1c2398f3718ee065c25181e70ae21a2204bc02d004a002436a8027015249cc04b86e5035a1ff448a40a9908616840428683299d020e01682e7074a01fc35380090de61ba401286f10dee1c0438188e514de020c5848085012e1b942344097a4e600945df817b00e50216371834c81071d9c23983570842236c31a8637295e31dc2018f13060a078a02ec02d074a0b9c35380090de61ba4377860d101218c432d88e50a5629bc87d94af1d1e214c16a8d80805b238c4728a6f05ce1e7403f86a700121bcc37486ef004a1fb401686bd0c6626ac78280830d12128c01a86fb086225bc360402d91ca29bc17386a700121bcc37480250fda00b402e802711163fec0a68097066d017653786e9161211cc2148196805b00b44728a6f05ce1a9c00486f30dd2009430690fb0c623d0c87e9003010a01743e4847301522c2202ecffb032a18c453786ef00ba02a45848fc71d4e3e3c7d5876b126d02a67fd888902be0604071405d94de1bbc360803106aa353486a805c810b009437480a908d611cc0428b088153002401288e50f3a02a453782e70d4e1bcc37480cf065a129c255841f084206ec0e38b09094647ac1db8312805b239453782e7004a1a9c00486f30dd21bc44048337012e3fec016409781fa41bc33b8f650d1100b600486f30dee202401688e514de0b9c3ce86e9004a1fb4054802710f22c2404b835708423f1c50690d506fe100c063958880ff238c03f40e3882e107493988030dc60072016c0090de61bdc40486f10dd200943e48473005a2c2204bca6f16123cdc2518edf0e8d020e31986f30dee1a744b889ab0dde183408a831f0df245a470587310c961bd47c78a031d4616e474b88db08f60c3203fc2e70d4e002437986e9004a2184434886f10e20e944728a6f015201fc041846b0f9211cc23e84791612021451680968107002401283a514de1a9c37980cf01061af431989ab1e0a1a7434484a30b1214f47ae8ce912de16ca041ca6f004a1fb40048083004e065a067c3a50dd21834318902b2006147415f87b9046611d43a240a994de0e9437480310e720f0437d874509461ee476f81c8812f1bcc35e860d0c62336c6cd82ea810b47ac18984510579020e0048025004e10a4584407f94de1a9c43788610de61bbc40486f70e06245c01383ed1612108425384a910f2108c44c87290a0e0212038c2d72a1500b6013812b11162224a4c87ea804f47ac18986e508a205643598f310299009647186d3004e0e943b78009011a008c35386f30dd21bbc17391e51532009432a8e631a161e146b18647284e39aca65889d102a07b416e85d71376260c4ca89a50f52250410a90232102033c219817c804b0b9c36983a50ede008c3538cf10eb253b468181f106620092013c8e300121b4c04680230d4e1ba43f482e729961bec3f985890fea1bcc8f286891cc61e1440a856d113613d427f81ed0bba00941309339014e014c4d8870321f50096379860d101218c47a190fb11b602cc4d840098012025c374802511c623941738a6f004e00b45848357084201c474586fb11be163a038c8e514de2c241ab83a50ece1f2a016c009004a009c4718839012e4e7403f8071123e2454939862502462d547f4802d0ec24a8c47c9241034e453c1d4828311a501fe004802510720712038c60d10724e740548027074a239453788e305ce1ba448f8915083e49cc3128485031248dc0388687116d01c62518a2f09460f041ac80e280ab084c51c402791ca29bc3748083161211cc1ab8142804b1b4c00480c50046247c0128b09004e0e94001807100aa1bc4382860d2a1a09ac34440558c661b4c3b780230dde042446d86c706c60d9402a40718da60e943b7800300462394537807105d216243f9407186ae29b41d24027804a2c243698027275a18cc47d926906ae3ffa013cb0900121b4c062891f11ca051c00488e305ce23945378097004e04cc37d402580121b4c0628023012e23ec47192690fd205041d28003004a01c409181f480e318cc4728a6f11c61fa447d92690da60314011891f0c1a470c344862700e2245493981e10af61fca038c8e514de238c3f488fb24d2318c4888169004618348e186890c661b4c3779007200607846af9427096a0d6c27a84ff13621bec15282a9123a1f7c20388ef1332056a012c3a511f649a4471891f00fe044c0b880710d122454312802d23861834388802525461d820a0c00911c61fa447d92690046025c0a0816f03eb333c34441e191b648d43c4414191c6239453787e911f649a4011814104fd07166de891302f70b0c2b9417592861e52091c6791542247c3138927001e124c0ba87650246318c4888dda82eb36f4489935082e7203c63187850f0605a44a641718dbe247c0898956805b0714016407f8dbe247c089891524e61894038807f0e26048c00740278dbe1f1c12a80270f6e302c27887fa8283)) (q (ReplayFast.packedGroup 6 0xe92013c03f0e8e1bcc35380270dee0e7431986bd02c21a24340853d027e3fec07e8672827f3d742f5880d0b121a7201fc8e30d4e001c09f84e5074a21a43798a6f05ce1d9c0a08085161200fc07f8039029a273a01fca6f027e1bcc00384e5074a0b9c0a0808516120d5c3b386a707a61bbc25181431b0218dc31a8147096e298c407894303d2082c4b58787029a13d401f89d7020a235c7004147819a1b447c681c30ca606fc10587010f02155c029414394de1bcc09f800709ca0e9417381410d4e21a434485531a36203c4b5814d0cde33444e9832a82831d9c00386330d7a199c7538a09161204f44f8413f94de00c4360813f11c61a9c1d2886906aa1bcc37782e70ece199c0058b0908fe0e5412088db295e3c744a18566827f00c453788e30d820d5437986a70dde0b9c09f80350d121f6c1ce800b161239340548f1d11aa250c53187828153236c747950b015104fe17386f30dde128c0668f05026a002c34487db1612393489a8d870c9e3c7410986cd02e904d607587cd0a7a04ce38d911282573804006412787ae169c376409d813a048e7008ef0813b26b4918829d223900f607f809d007a41a42a7409d8d022ea2042c007091227c493e90c105920274042411f800e0f4c224848913e2377c8608967250a2a9c167408582be05640078bbf00e620142fe8084822b2efc0b680068227001c22485ca8017001c224800a821b053408640eba67238ac1c28feb223201fe2d483ac801703ac03f93fb021a053470d925f001647ac189410d877e0cd2036c15f001d00fe2d489d309e5002e003844900da05640d6803f0b4e002a03fc0eb000e24245df901500fe06b42d3800e81d7001c37286e3177e01cc161811e804f001c01386e50dc6243c039828907ad009e003816d121201fc7fd802680d7001c1f5804b00d603ac0c941099542126a079c109000e0f4c49180f30eb61b9c117918d1c010426003896b16a903ce00383d30c361884700822e81e3001c07188890c3647ac0e840e3800e248c1d9927d218236f407140b987d602e2054c0a90c9d020e00389230892122405e90c1122a0f4c17a808281c701fc0de40cf800e248c36f82e90e22025c35985a10b523fd4063cfeb058900ae078802b201102ce3e68b20815316ec06389a88147001c36f82e90e22025c2d08ef90c5630c41e840978dbe103a041cdff177d01c6038800680ff001c224848d122a105c0a88bbe80e31c5404286b3159a054c5df40558b8e16aa012cee104c6236a005ce1b0e4100266a2863b12fd001e00480070016015403888e50dd223ec934863314de1bcc377802516120a9c1ab8ce1040e236a012c6bd0dee0fec37c8f850c66192c27f9003126e0092038c8e300aa001c00588390012239437982e70d8229bc37b86bd0c6635343938fcf0d390156471805480bf1fc488b90c480ab002c3f68007112e002447d86ef0dd21bcc173807f00be2c2423988e514de0d5c79b84a3012e01c439c86fb19c20e943b387cb03ce1a243ed860921f61e1c02a878280e3017c584842106ae11cc37987ed01060e943b388db00e243541bf8637212d025e00486f30dd2001c005807f00be2c2423988e514de3cdc25186f1101203fc77186770d02017c584808319a20eb409e92d28107017c0418b0880ff0b9c3748007001620e43f687c90d822394537803106aa01fc584842114320a9409f8d61216643546e190d12b1101fe003800b107201fc005800710720bec04b80a32712317204bc83905f649cc157803e81073384a8f405f90720bec02f807f8dc60aaa02fcccd24e6105c20d84950586003c03985a70dca06b201fc0850d661b94039402d8d9a00fa012c6330059002e47180090de6009417387e9000e0434374889700161af431986f70da61bbc1d28003182a36cc5048115016a3a3c32584b5284e1be439784ff074607dc15480528017002437982e700161af431986f70dde1e744728a6f19b6128c1da860d18da1a1480189ab1475002e35e86330dee1ba437786c11a0e2874326897712e21be40054025804a000c1d282e70da6002408686f30dd201fc46c86350c6e29b402f88e514de025c25180830de243ec25b40978dde071c1e080cd0152025c39a8a5f02360ae44fe40978e021c0c04b40a98782071c23d84a9086612da04bc0cd078227a4029405f8c6e18c446c80090de61ba43778007112e1f243608d33012e04444728a6f006233e487f819f048225144b6899d01e6070402f40978d82236437486ef09460eec0e38395033e017c1208945133901fe0128003074a0b9c3f486d30012043437986e900ba2394537828700fe128c04186830d72357c37d408381fe3d3433b407f8dde03340f08a5f0a0a27f202ec6f30dde18344048a6d1a7e3ddc0598e8f18da509c3f9852b03ee14c2012c7e9000e002408686e900ba18c430688e500fe025c58480250d0605340c08082812f29bc3798473054e3cdc15d407f94de18c430688d905ce1bcc37486ef0f9200c403f807121aa025c25191890d121f6c30487890f2a082c4a140978de61ba437781c7045a1914220407f8d8218c430682e70de61ba437887010e060cdc08891890fb601fc105878880ff18dc31886350dde2514029896d01e6049a02ec05d0fd20024086807e8107291c522407f85ce00244728a6f0dd2) (ReplayFast.packedGroup 6 0x2c4918083122a1b045df884506aa36040ee834f074a0fdc040868701e102060718889000e248c2248915177e07740058845069e0a4c3a185150bda0f4203bc02f14de002c0fc406b911653da02cc007121e4c6c491800b03be0f5426c84d305ea48c4700402f800e00bc02940278766003c0eb84d2803f239447182e714de1bcc00586fb003e1b040038053005e009c353860d10121d1c84e84a300b2044c08a813e80b318c41aa86bd073a3e140358e0880a729bc173800b0df61fa401186a8803f23944718007003e00bc53782e70fd2001c00f800b0df6084401781290f09007e47188e505ce002c37d86a714de007c306802700a5007e53782e700161bec353801f00a734c4369401f80161d1c042800713e204f437986bd18cd002e4718007001600bc3f4801f00a500ae81e84a2803f002c003802f0fd20b9c1e9801f0aca0e9200fc00707a6007c3068631001600bc369834b124221cc8e186890fbe32046188c9f09120162005c8e30d4e00ac1d2886905ce1d9c00f860d0c62002c01186d300ee020202ccb0911ca3a9c537400b803e183431886a700560e9443482e70ece1bbc003803f00ee1bcc4048e990cb6002c2958b091d4e3604537836506c603d448d84a31d1e403c02c81c310a501de00f860d0c6200ac1d2800700ee0f4c17387671246239405e83f281031bcc74c805c80a7007c47280530d8101de00f82e700561b041d2876711ca014e06e8a6e807f0e9430686a72ae21a22015c03f003e00ac00383d300ee27d458486f305ce183437786a70fb618c44728a6f06ae02a2015c2e7007e014c01586d30fd21b0400f860d000e18c43798f43043203a453780f5094500ae01f80530aa21b0400f88090de61e74173860d0dde001c3188f43207a196c07684a301ea29bc018835500d6002c584847f1a0e1db43b5893f12362634804897700560c14177406b8dde1af446d8ea30d39014e01f86f305ce1a9c34480531dd21b4a029c6c1007e01ac08886f30d4e1a24307801f05ce183437782690fb6014c318839d01da002c5848d0713522524a7a406b807e1b0400f860d094603a4029c6f3003e283a01fc00700a62564029803f03fe001c12a83d3003e18346608db91c02140c04b851d1c1500fe00f84a311ca29bc01f860c80a7014c040868700d5020604081fe81671cec1734081800e014c1f581df12460b9c3ed80810dbe025c038800f067e136426b80632711020600f860d11ca29bc36083551e3e007c30680070e0a0fac0ef88e514de1b041aa80311246020422480e309a622242358c0c8103007c3068631000e0fac0ef86c112461bbc3538b0908fe0204059941d09a6136c19f93a30a9a243c4fc849e8167001c618858d0b5e26a42dd40538d822394537801f00a602cc3f480ddab4a1832059c4a311ca1b04018801f0c1a0e1404880e3011752c458440538c1a128c01fc7db19e5007e47288e30166007c003803f1242117c070803d05f1007e01f805301ba03cc08c8133109e001c1a587df12423204618855101161da409d8da505ce007c251413b87a625ac26c814d1bbe1aca00fca6f0062007c3604133800e0d2c3ef8921190230c40a78b91122a3dac1908e6e803f09a4379801f0c6e0e94003812902662c240b98a5a826718dc78e84b6811703740454119800e0d2c3ef8921190230c441c814f222248dc6568f19195d03ce01f80070166038617387db0252398c36940dd80a600fc059800704061b4a059c0b3007d03160eb849109ad02ce017800680a702cc01f87c7000e0d2c4908053006a14f46408c31018a302c46887b5071103166568f190fd5022e5378a290de5007e0668cdb0d9a1b443278d9f0426253400f80e10231014e003803f06961f1c06280310166014c1738a6f0fb604a43f486c101ba117c5088b0908fe022a06ec007007e014c1a587c7018a1bcc2a984a31e0a1f1c88b8bc9029a150c3f58feb099102ce003803f06961f1c44f80b3018b0f4c76f804f198902ce01880b30d81022e3e38e8704661e24102808a8167001c01f80530da603143e3834b1242445c6208b55001e075c3b084050c4a109c4888d690f66257c584823308d63a1a029c007124221fc41c8cee807f2394471803f00a603cc06e80070166248c0ef813b0cfa136c9a78c3108b23fec17b40dd807e014c07980b314de028c3ed863301b903ce003803f00a60b9c53780f311be25ac25180cd02121a247a086330dbe01c404b800e821319e408440f385ce0e943b3803f00a629bc3609079019d014e07986d305ce1a9c0298327023d014e079803f0da61fa417386a700a6047e675868880a719e401a853d00a63be418e86730c662d5438b8feb1caa42a433d40f3807e1b4c17386a7023e33ac344867901e5047e1d2803f0da6008c53786a70d820d5418040538e22494201fc8e30d4e0b9c013808d0da61bcc8f28689004629bc003803f064e00f41d284a3023e2c241ab8d810c6e18d40a384b6807f1a9c1738027011a1b4c37991e50d121fa40118a6f00621b041aa8133074a199c0b38a991a9a0c9431b8635094600fc726870300a504ce17386f30d4e00d43e6853d09463c1409987eb1fd60eb42c48800807f340c1d081c31299009e471803f0de6009c53780070e8e43a45148084804f00fc37d82e70d4e1b04013813fa992)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8a04cc68f02d100660148071038e1eec53781c3039604040b980990c1a1ba425187151a861b040058018813305cc3dd8c0b03b6026437083ef109207e4100800e8133076c605813b03961eec389809883b7302c08087bb0c4e076c1f7884b067a0d1c98a865d04bd076e31381db009a23f40f841db9eb649843898299049e04ba0b9c10103961eec0fa871502be076c49e83ad0dc23fc470388490f3605cc783837c83b707540af871501221eec31386871266076c3ae88490dba0fbc812849503ee073c2d683ac83eb1eec60581f503f2003c09d86e107de2124100c33d11961d44466413b98161eec00781cb013204ec3dd8849176211b20fcc10103961eec30f871301321b841f78849109608040fbc2f3046d026604c86ae83eb189c343893303e319740f84101820200462468010820324ac3dd8c0b020207740fa410192561eec605810103eb212446488cb0c4a344a080c92b0dc2111c2f1810083e724ac1f892770195072e3dd87111882072c41a81f102be24f426486e110fe20dc23341f18f76097c49441cb8f7631043888053222e003c0af893d075a1b841f78e07109251520e3c02900e2070c0b486ef14de0e940e386e9039618343188a1b0d8207ac005c837010a1cf49ce81810016003a0e5c169038e1ba453781c3005201c40e581eb80462ee20e3c3a514de070c0148071024e1b4c001876f038e18344f281c70c1a049c36981290ef615440e481e783ce128a0f4c5110a1a49dca7d950902b2535c06d41e78c621dbc60a8cf319ba1fcc1ac835b0b7e137c4bf41c7824e04a43698711038e128c066876f284e1fcc15285890d5e1aec37083ef0c9a21242b188d91aa9078e3b781e191fe1fcc35d8a3c83a3189c33f41cb906e1cf404287110d660eb437083ef0b52119c1619237261a0b120e4c92b2a32077c13c87130e2a0fbc19d800e824f20dc39e83b3022a48dc49e86dd024e0fba0e3c7111256077c9e3867d0ebe189430f83ef24ee0ecc4bd41c3891e05a20d6c92b0fa60d2c062802c81e31aec02f40dd80a205a202fc711081e1abc66885a90cee041ca928104805b20dc078402980521bcc53786ef005a05a2014c6f314de05a436781c702d21bcc038802900be0a9c584805501b9017e0b486f300e2017c06e401982be166c00c84c880ab1eec43f87f1106e1ebc4028a4b04ae1e6c5d5805480bf0d2c3dd887f106e073c0d687af00be1e6c2af8ce8835b1eec43f81ac805301c401482a702d229bc37986cf0386071e66a86e883871bcc0b480dd0de605a43678b090dde1dec2808d111206107c21d81c2805305a437986cf0052071637480ab025b008c47f40298de605a45378071038a00a406ec1291a2100a61a586f302d21b3c1d286ef0fa61dec00486c106aa00b40148984805b225c78289b6805320dc014841f24ee0dfc15582050ba61e6a014c085025a487c341814d05da0ecc4418a2480131bcc0b486cf0dde1dec06e860d101218c43bc835906b600a40168008838b1bcc0b486cf0ea9070e44b87ed14d216f42e0872f0c961bc4319812c83831b1466e89b6822b0214a438807100a119c0d482c90b4e111c08a40dd906e206c244819701ba49ec91881cb24ed06f60cb80dd24f649dc2d1853f0a1e13ca06ec48921d20372096c085075a169c09641ad906e1372049c09311022b5a0bcc71502f1069e24490e9258e10546ef82f509a9067e129888b09160b248354197a19a25aca4c4075a58e16943dc8e4325924a9c1d9807482070d2c3e38102800f001c24c4193800e1baa055c0070155062600387e682fb001c3f0417b800e3b020bac0070fad05ce003879082e3001c3c6416f800e40d20b6c0070e3d05ae003869482d3001c3454161800e21720a8c00710bd053e67890230fe9051e41683908287021420b8f31076605342d383ac81e324ac91b88c91196187c078414185123fb209fc93d070904ee04c81ac82670d04236411d88f210d208cc5a91019040e407810302a9045603a800e822724aca998b5481e721fc31387c5166103c61a1800e804b18cc01240e387da2272070c0070de6506434540dd86524b1a067c809207a183205ec92b03be4aac18a40a986ae0d5458490e90d81028e1a5801312560f4c062811d04a245f45aa918c805f1e24017864c812f03fc8348314810b056470b82fa81071c4433c86272a1a1d74359892b2a21020633c86272a1a1d943a48b5480ef1c443384071800e1a4a031c41301b5016635785a9025d014e3888ef8807f24ac43f87c50c4e37347388c59068601cc1f781dd1426178c1bb402f8db226c200fc92b06960f4c06287dc8023057c005c93d204a0fba003c8e311ca001c00f8923001600bc37d8a6f00a600441d880310786128c0ef803f00c609f201fc0071b722c9402c8923017a0b9c0058915159a11641b38293007e278c7fd809924890046029802f05ce29bc00f807701020044318860d0146033a008c01f012e038c584835700161bec3538d81074a004440786a90ed61db41ab82111fde3b540f540118dbe01c47fd8097001e038c0038acd29ee0042040c01f012e1b7c038800f000e248c700808107aa391c18883a68103007c04b80e316120d5c00586fb0422354c2514077803e014c017863300ee2c2407180811b7a243c16192308103001c22482e714de) (ReplayFast.packedGroup 6 0x1b43a3816b0de605a4a0c841f034d01b637981690d9e00f4038877b14de01b402086c106aa2612036c03d00e21f0437981690d9e00243538a6f0462014458481291206107c07586890aa60e745e485450766105420b874d00d903ae0b48a6f00121f043798fc92672306412980eb0e5a22449e98ded0122095c3f588a729420eb2075c4a3070a3c1438d80ea825305a4537800900a22c2436786a7006a1a241ce8129026f1cb46884129833e05346e887ee808305a44fa8612807b01c43bd86f300121a9c5378169074a04dc004803d0e8e1bec1d2816b0de629bc0b481290d9e05241c78355047a0fdc4818395083e11ac26984d11bbe01020a4c6f302d21b3c0b586c11a92069a094c009007a1d1c35383a50df621a4038877b0de629bc3778169015243a4360823d04720e5424386cf0a0204a46a78701188e12e453a412990d23b2c6a88f9b210a1dc40108128807b002435383a500e21dec3798a6f02d200f409bc60d10124594093c6cf14c900f603886f314de05a4367803d094635b458481270d823c1400c412794de033437981690d9e002435383a50dde05240b48a6f0de61b3c00480cd06aa240c21d85010d4e0e94038877b0dde421409341298d9e21a425c812790d21e5442989b514e2045a01ec6f302d21b3c00486a7074a21a453786ef09420444280803d0d12183c6a7889b0e06209c41481630e6d00f60b486ef14de002435386f300e20e94054803d0d82154428086cf10d21dec7cd90850f2a214c4da8de91286236c08b8771004104561ea81df18ea10fc4e8927124ee096c36e8299283d03fe1188c8a81a7464c42b80a3805a0b0c1f7408f9f36421428087a8805b24f4207800e80530fac0ef8819108240dc1f7844703190066244819724f61a0c2d1853f005208d2005c37b29f5002600c803100121e74005816914de1ba44de8739078221fc60586fb0e8a128c0119249092a007e8ae8b088017002c00480190062007c37d802d00732584537402d803200c4004800b011e01c2005c0090032002c0b487c3137a21fc011890080170064004803125861bec53783c309460ec403887bb00162c2421f928b13c62214a0f85412125002e00c800900624b0c1534009803200c41d8800914de002c25183c307821bec374834b125601c40d683f10fa612c4495884902f6077470083e909b1002e01c860d14de05a40048019006200b4374807103d61bbc0b4889700a207040058b08805b00e4306800900e200b41d286890a4e028c61486d2814729bc3778169112e01440e08127161100b600c8031076200240388a6f02d209e435d80a3161210ac0168023120d00b63e8951923e200b2051c00900e200e40d881c8801300e40b48a6f0de618340049057094500260b4800901331f0c07040098072202430683a514d601c401c86f3074a29bc0b48019006200241538b090d9e02643698a6d06d6240a04cc89701460262004c169105e08cc67886d30012184a05ec4151b8249dc0af853301b5028e63781c68133122441b8115008f36e491b4039803200c401c8a6f008e29bc00c8031076224ac05e84a307861bec1a580c500e21f4c1f88099009e3fcc69180cd16aa003c03981b90c3e0fbc50940998c4e19e435a808901461e641f3403994de01c401c84a3013203340dc4099803200c453784a307861bec1e086e90de605a404c8f5f161100e60388a6f003200c401c80550dd202ac0e540558de605a48748a31161100e6379816907621b3c0e290e900722c2402a8272807303fc87480391611026624481bc811314d429c8e0124f50156146834b0fa603fc0a686771dae38042fd853f0bda233442481570c5100a629a8e1c803302640448019005205a453784a316be1832014c1c300320594014807103e601540694107a28605a2069c1690252450a04cc01903b605a2047c01f1256077c1ea92ab011e024421f408f8f76302c00787b32126187c12d85411192507c42480d3130d02260388165005205fc044808f013204dc1fc8107032104de04c8071005205940bf8089011e04dc0c8c6c102d229bc3748a43094504de24a917e813301c4014816502fe02240478098811301c43dd8c411816003c0c8828f183a104c7e4935d222e2ec43a68e5707ea04dc04c81f11092022420e41f18f762334492863c813329bc04c8b08826f1eec9ae867d01f204dc33880d3109211b20bfc07102ca0064014817f011e128c22b8168811f023c3dd8c41063105fe49587bb1882302c0078191051e30742098fc926ba1ecc65a8343222e4b843128e57109205ec85083f70cfa03e40bf4165803205a40b281db8f86428a0e5c1eb02d105961d281c3003200a403881650c1a1c1453581b182d21b143068a6f097e1f44313892b074a29bc13c951903be07cc0e5848d036207c4369802300063dac3b788c90c82076a0f8c48d0fa220dca4382290f36144428687aa8397546434387d10c4e183431c83a5005a1a5c36980230bf215f427a81ca83b7477c20c41cb82d21b14803865106e6241a0b2c029074a29bc0b481c3003201c40b289e6837327fc0b441658152401c3698837273a059424681b8820f041c47441c784ce27fa0dcc71903ae24ac33e80fd278e1d7c0dc8625030a064a0b9c92b2a32077c4618b5482770b640b4410183ae24ac31387190cf2)) (q (ReplayFast.packedGroup 6 0x252012c001002e00e437d84a30012006400a8031076229bc0e18489032e275c38b853f0cde03340dc853f0e2e03ac14c85a3111a501a00bc00900320e9400a800100621a9c0b481df002e1a24012860d00821bec3a3807513a2107c93b80290e5a2402020c0090d4e04440008031071e29bc3778169094209a41e4808f134d00960048015000200c404b8024802f00540ef80090032000401881690d361bec3a389d1083e49dc8518015074a00243538869003200040b480170e5a1b4c44e826f19e100660048170802b01c4000803100321bcc00483b10d4e29bc0b5801500821bec3a38039091249c463a843f28f2096ca0f85590a8206ec092812100861a24307860680871efc6e44015802a01c2012d0e90e8d008601c86fa80330e9437980090d4e05a40b88d1d00ae00560b48001006229bc00c80150c25006637981690d9e01543198410802b000401890e90072006437d400180121a9c53786ef02d20054038877b0042070c1fd80250c1a1c1414b86d3007a1b041aa8501000100f63828126804b00940e1802100e2005401e80090d4e29bc0b4811702d21bec1fd877b0dde010c36083550472140400087090e16037a000c7ed0d8a18cc3ce9143104e20a443288ad11b602944bc89710d3a3fec274819500022592021c1690d8a18cc07f8410804b070c01080710ef6005401e80090d4e29bc4fa86c1004a183431c8705008601142f884a307d618e41aa88db0e0a1bbc0b486c5228631b44078ea100f50116004816910c202340228303101e450a022c60d0e0a18e42f884a2808705a405c8b5f09450096537801503860084038803d001205a408b87c102d2067c11f80b113cd008600486a714de1bbc0b480210da60094306811b0df618c405e868904e2010c1aa8239008a1c3c0364043817a1a2400486a702361bec01e80150042070c36981690e4a29bc37784a10d82045402140bd82361bec012860d007a005403880090042070c3538a6f02161c3c38680bd0d820d5411c806c817b1efc2448115009a02f412e874d268d02f60f484890f7e442405e8e130c79042e012860d0236005403880090042070c36986a714de1bbc0b48e05083e042c02286c082171efc24481e92a122764525874d0216384c3cd411b804a183400a80090042070c36981690e5a1a9c53786ef13ea1b041aa86310a02011438788ff1e4a322436b8f9b14a901b637780df02d101166b986d7095d009601e801500e20024010808d03860fec36981690e5a1a9c53786ef0e22009437d804506aa08e42808d73236a1aec36b832f03c21abc43287770b12266c724404580a61a2439286ef02d2128436080ff0087128c06680431ae646d436c86d7065e1ea40e6811a804b1c443e089f5004a02447c5825709de036c1d640258f8224e42a184c902be036c007821d12a100860388015007a070c014927700421cf40224021805249dc420903707de009200ac0090d4e29bc3778169074a0054306863101ba2c2401082970e0a1b14369914302fa203c4138829087a1a7409387950b121b044df94cf06aa176c7708592804329bc00486a7002a0374584860d074a05c401e80210d1201b4084ce4f0da501b630686890d4e149c434800b0df600a408486c1047a1e92014c6dd0251002e34486a70c1a18c466b86f102d200a4036858b07de04a400580730d820774142929a825320fc2d0873d102100865378009002a05c401e855102521b4c0a486c1026e00820a4c3a52892183209bc6d3001205a439685510c1a1a9c1d288690ef629bc360869b03cd04a653780090d4e005406e8b090c1a18c41d2886902e200f437780950df6005c08486c106aa08f411c88db0ee629ec16887a4821349dc00582c32a11005e36e80168043002435383a50df629bc00a80dd1612183443481710ef600f437781691d96404c7cd8501210a008442989b505aa14241c08cf3083e128c0ef89d0812b01b41f7801724ee01cc012c1591e6200b200bc83f002d005600486a7074a05c401e8a6f0386009437d80150d120254084816906aa08f411c8501072a121c0b486c50dde05f48a1843b104e1e5443588ba821305a436090e913cd005600486a7074a070c0b8877b007a29bc0b48551012a04243608015022f1cb48a141098c6605a41aa850111b61dc43b981690d8a18cc377817d228610ec413802110a626d408b4015824e1bc433c8aa10ce219bc49381090a6a0b246668105080e060c00a412782d21b140be841f04ee4b1a04ac0090d4e21a40b48711012a03ae05480eb05c21bb2075c0a9088a3852012c1c300121a9c1d2886902e200f45378169004a03ac39686d30ede450c38881e081d7128c066816900da27fc05440df811e23ba054c71111c1009613481c300121a9c1d2886902e200f45378169015200943888029012b1cb40f186d2804b05a436286330a021bbc0be91430876209c46d885303de3594012407d8b521aba03ac8690a4e15843d280df046608f477e86c080db210440d403d80e21dec379803d00af202430681690d9e00243538a6f024e154402b403d801201b43a386f302d200f403886a701d601d4a0c841f026e1bcc04a86890c1e0e7444d880f00f902567e481a31ff612346f2407580121a9c430808d1f921a241ce8095206e111c0ac921f00ea0b241a940eb8012) (ReplayFast.packedGroup 6 0x1bbc0b486f30d9e0e94173808501132574306408582d202244b5814d017a187405c854680fb014c054829302620b0c03e84070a31007600e8131010902de06480b7005a455c1f7807d0765024e49580c9025e0494049418583b2074a0a0c13b0131024e0a0834b004e077470b80928193122c1648184801300240f240018192000205bc0b7000105760ae8000831f0994000418d8732000207bc0f70001062ea8d800081b303640004187831600020c2cf210001060e1a8800082ff0b94000417d861e00020bdd391000105de4a380008137026c00040d581aa000207ac0f5000105be496800082db1c8c00041659b6e00020b1ccff000105860048a0082bf548c0004159a53e00020abd28300010556954800082a7113400041498012256a0a1c00912c5050661c800082770f2c000413988aa000206bc0d7000104de5de8000826b0e3400040d180120342098c44b000104be22180008257114c000412984460002093c21b000104961ef800082430f34000411d879e0002079c3e1000100761f7801d0001028e40780f302a902160428f310146106a00ec085003900de00087c5006e1254528401d803a00b42d08a9482371c4435741178002110c0a14043800219f402180af07de151410f82590631041622e807d9112169c527407980021f1ca3a80791c2e01f2066c00112560d2c3e380f5164e0c2494186251c06569c60581b70f7902c638980cc8123000402a8071012212444a38de30076142c29b90648133000409588850a8a1c5c69580b1013204142cb8de2822b48dc70b88ce813f04543868bdf013d04563b3865b0a5a14ac04fc8db0f061fcc1b28363013d043600092831bc6064c70080d7246226b41c640a580020d0c1a4810907de0294aa687bc80830004085803d12560d0c1a4810907de01cc3f2806d098a003c2cc86b1008202ec816410b8002036449581df255604243b086dd07de4a0c1a482e482131c4c1bb40ff80024a0c8d1952327460c8471b40eb80022c9402686790202541c90380eb000e174c941819304563f12075c0010cf20404a838b25009a481c495950d18362d547008fcd1bc6142c55a40e1800219f40ef8b27061203840db849f250618944d98c0681c300042d8830881bf0004495815d081d02fe1d680bf0d5d037634180cd8b4e0eb41df80bf830a39da05ec0012932251a05cc8810015003600684e50525010e0ef87110cfa010c3ae95670d610116365804480af00041e58c3f28f201a4359871500ad02c600083cb075630fc33b84911e910296000892b07c20b940ef83430692178c269800f03661c5409887bd01ae1e3a04cd2b70ff1003600083cb13c6152c61f800d020a22249ae404380020f8433e81df22be010a04bc1a9012e01cca7b82c10e3a003a04bc1a902a6512c0ab409590fe1f1c231408f80020f2c03f8289024500d601a813481071a64000407f80020f2c1448e01128e546ca3c800d00d2096c007803b036a01fa03ec0010c4e1a1c47383e5009633fc2c385d502c101e600086270f8a1a1c1f2804b00364bbc0d2853700f2035456c407b839e0d1c43f88071e8e32c203ccc0b251e003a03ac7c51962096c01b8f070a6e00ec03a87150e3a03cc35980bf031e385a03ac00104aa0f3427e40718f8a302c5138dcd02de0d0c1a48073001e17548b6406d9256075c38a87e480cb0004009873f2a45017e77c824316a9015e927911280a3000402a818700a21a443e2854702aa1aec8a18abb009a06944a380692a5e1aca02ac0010f8a0f2c4f18f070cba00dc29b803b128d014600087c50796278c29e83270002310410b4045885e241a021c00103be0f8433e81388083024438980650d6100f6000892b079601bc0ee86e11bc6178c700403991ce0002018c009214605dc4ff402980021c4449581df07c219f40ae875e802b000400b83cb0029009602d802501061b8470b40258cf22a840578077246e14e429a944b0209008600080d912560f2c0628019901e055491b88ce802f000433c8aa12a0e02ba00ac15d00bd002e2d385fe80130da4000ca6f0002002439c86fb0062002c37483c109463b7c00b807080130024038877b00021ba4537816900161e7436087c9086900260388015001200040b686a702d21f0c3748a6f0dde002c00b86fb00421d1c19980e11772335485d808f033612b440786bb07da06ec0a088a30e2a324200bc00b0c1a04ec58486310031005600086e914de05a4005879d002a1b04038877b023900560388009002e00543a3402182d20004004808d0cd5005600086e914de05a466a80150d9e1bca00bca6f02d2002c00b86128033361412a8ba71b7e147471640179b0a2e9c6df917e801700240b88a6f00160374584801502d2000437483a500121a9c03c860d10d234743e18a6f0dde2a3c842885320260b543e58773148100560b480010f861ba453780091202335485d872d0d761c4403e87110152043409791db044239f2005c169013200060058001006201c400a80391afa1bea00ac071002e1834004800b002a00040188d7d0e8e00f408a401780160054000803100e203fc1188020801700641d28015000200243538a6f02d2005c01c86fb004a1834014868914560144584800b021100a600b8a6f002a000401c86fb004a183400c8031071e03745848137007a))) (q (q (ReplayFast.packedGroup 6 0x51c03088ef138a06742c9852b0cc900560b486ef000e1ba417380050c1a000c38286c5005202ac1d28d450d12189c00a83fb0ece1f7c8519143083e10dc21c880f105622b43e5929112f225c409e80b5082e052c0ca815b01361272001c169002a0fec00386e9074a0b9c3b380210da6008c001801b0df628fc766802902d21bbc36c803080370e941738007000a1ba400a80210da6008c00180270c1a18c43b3801b09463e247bb804b005623ba025c1690096151c0b486ef0dae0e1a025c1690dd227bc173402b82d20bfc08481e080370e9400386e9002a008401180050c1a0b9c00191c30d121b4c01381d10d0e1c4c00d40278c1a18c43b3805c80430074055400582d21bbc00a83fb000e1ba41d282e70ece00ac251802700421bec51f9529078a18cc3628ecd008e001423c823d00de1ea447780e50735001637781690ece18cc36280471d9a54a451f806f0f521e5442988ef12e626fc38588db12e2068405a8149000a337c2c9404790f6179c3cf4021804e008400a8007074a1ba417387670102011c02586c080df54ac0b4404b82d21b1431988ff105a236c868835f151e26c448c40478cf2048455091950935011631982f0806321944cd814e804b1ba401286f2804f008400a83a505ce1d9c013402b804200541d282e70ece009c37781690222225c4db402782d21c4400e86d30046000c0f0402585ce02ac3678028804305a437980070dd202ac367812c802b009400a86fb000e00841734025802a1bec00386e9161200943e740218dd22c240c481690dde0e943b38ecd0c1a54a451f86d90f52011c387870d11dd005658483a505ce1d9c00a86c1004238d43064021800e005402280270041005617380070062011401086e91612005401280470de200ac090840f0d5e1acc2d480690096003c12883aa809704840d7824d0e39011e0b486ef0c1a0e943b3915d189e20b441586d90f961e54636836506c6043a012c1690042001c02286e916120054012915d189e203c078404582d21ba47188b08806300841d280310c1a18c41e38631022209a41c7809b0d12149c7bb8d450e1e0b9c3b381ab0cc100c60b48021000e1ba4584842511be428c013c711004d00ae35d8188804f05a436086e91612109462786bb05c5006e31387df0036012c2c384ed08ca32dc3574021800e1ba458480ab002b05a4011915c800f0b9c1d28015006224ac01080450df6011c00386d3010a2922003c60d0e0a3514344892b010a1b0401580c90c4e04bc49580f32542546401380070bfa17d40c28e7700de060a042c12f027612240c39509258e134426989ad0176063a023c01505ce00c40108045008e02060b480738c661b141784047874a1bec0978173009a011c3698a49027603aa023c6790202189c097892b0192044c040800f0ec6001c29c81dd00e6174c9034045825e24ac1d280930196063401184a309120ecc3608085124e3b143064021806200541d282e70ece2c2431980210df6027c30687051a8a1a2402280a9008e19ea054c60d0e0a0e94173863309462754054865b0a5a54a483a8ecb01cd02a61d2860d0e0a0b9c4ea876710f621f43e5836301ce41d2023c62712564a840239518808b05a41d282e70da6008c530836506c628fc6bb80451361011e023813b125602a470b89050c82035c70081350bea276a054c13b021a1724402409f804200543198031074a0b9c3b3867b02d20b9c31986c5027603ac15840218dde05a400a86330d8a2c24018892b074a0b9c092834b013e18343828d4501521a2401080c5002648dc4ea8a6106ca0d8c48d8049120e01142168852813f027c054c63305ce1d9c33d409f82d20d2c092892b05ce0084062896b093602166d98688806305a4377801509420b9c379808507f634446ad882d0061021600a83a502d218cc58486f30d7e0b9c3b3890311b60ffc504402982d2337c3694015874a021400a801d0da6005c36080291b261bea014c01d00061b4c097892b05ce0e94092834b02be032c0c691c703ba0ecc08480290c1a470c34487df0d6a32ac11d86af0dba05ba014c16905ce249c3ed8d76802f0074097892b02760dba00ac085074a0b9c3b38b09002a1b0420480170df61f2c1d280291b261b4a014c47f00522b542514017802a10241d282e70ece1f2c00b8023002a02141d282e70ece1cec388892b0026543436e80fe802f00542048085074a0b9c3b387cb125604940ae80e10e22046c06f86b30b52031a00ac6ef161202141d282e70ece005436980230006005c3068631013d005e1738017044d005609d810b01b200f4495815d1c2e0054036811506960102042c6ef02d20b9c1d286f3010a1b3c4ae860d022e151a042c1690dde1bcc1d282e70ece2c2404286c1081202f42a880a90df608f44ae88db1aa21e8c31a80b910f63a0a05ec1690dde1b3c17387670d121f6c6d98c251ab634dca0c8167105a18dc21787a910a623bc4b48653037e0342054c6f301ea02a425140b982d20b9c6ad8088815305a437786cf05ce1d9c0b38ecd11b602240df89431f7622ea044c1690dde0b9c7da80870f2902160b486ef0de60e94173808902d2021437986cf0a8e04ec05480bd1c02220c0c58fcd062e046455a408585ce0e9404286891b6605d405c860d1012351205cc96b017a02a644080dc810b) (ReplayFast.packedGroup 6 0x5a400682e71042006a006c16900220b9c4109143000600440b482e7001e1a2445586f300120a4c5848821001a18346cd86bb004a007400f402582d20044584800905ce208437d82750d1219a4360840908fe02cc3b5876d1e5e03bc908826d072d0076009813b020a38040918056801b00440b482e70d1222ac379800916121bec00686e908e6109476d83b1052a0f142f984a2801b000c009801102d20b9c34488ab0de61c4400482931cae1f6c37d800d0bca007401586b30d76483a00ec013000619f40ef80f3008605f2007c01102d20b9c410801d2286003a00ec011003a05a2007c1690dde004458482e71042002437d87ed004618343188275001e1b04204847f11b61dac3b6908501123ed4043899311ea1ea415b80ed081648441cb814504de038a007c013027600640828e01024605dca3c824b00d2042400783ad0b5200ea00cc01102d20b9c4108018804700440b4801305ce20840298018801300e40b48009002e450a010c0130302055200ac1050025002600a87db0011007e8ae86e8801305a4173801704d223fc36b86d90012240200ac01502d2004c00b8d1111fe1bcc35d813e802b00440b48015003b1ba41738e91161100560098169002e005400dc0b7003334443794015802600540b480830d8200d430680f5094603a42a882e71612102431888db1f0e198464989b90092022200bc01102d2208401c82e6802b1e74009c003007205c2008c6a7000700e40b486ef00261b0400888970006183483a80e9136d000e0b480110d8a23fc0b4800300221b140ba8f090089004e00981070021004e0b480130dd2000c0ba8ce10156028c3ed816900221b1448c401382d2004c8a18010802705a4001817500aa1f6c00886c5004e000c0ba80550d120b9c008814113561bca008c2e700221ba400980170946006c00a80190d1200a4306801d003e00c437d40198dde006c30680170946005436080e900220eec37486311f12004c173801929622c2400e86d30fd2236c1b0835f005e21dc47a87f309c6198200cc1690026189c00187c50022203c0ba80a3003a01ea00ac01903fe05a400886e90006004c00a801900422c2431387c5004a13d4273853b030214dc0118901083e105c4ec8062804b0044374801b0c1a18c400a86fb003200843f480230da60e3c1738025005f05a437789ef151e06643ca402591b61e2432780ad0412050a010c72b02d100660b480110dd2004c00d8003003a01d45848021000621fc40282891fe205e400c401b8026000c02986890e22004437482e7005200660b4801d161210948ae8169000621fc05f85a10b4e203c40380971c821aca00bc1690026004437480030222005c30680190fb6006c3e4802510fe0074584802f054a0084403402f82d21ba458484250812100a012c1690dd20b9c3f480250dae1b644f786ef0d8218c4429896921a20344327401f82d20074584801f0043203c8ae401f800621fc3e380950266042200dc0170032004c00881ff0006047443f8ce1003a02c472b8ef1014203ec0ea816d130e0eac70b825b0352035200cc169002e004c00886e905ce000c03c80a30032006c36987e9003e0084012c54702d100860b486c10df6189c00187c50c1a18c437486bb0dae1b643c18649127a13d427f84e70a7614dc01090d1191227bc0174021840a2554a7380a6803f05a43958b08803705a4374801d003d00660b48003006e007a00bc01300220b9c001918900b619f43ed80af00ee15142a180fd01f215a418c87ad002e1b4c0118e62802f000c605801d28960b1c24b8322802705a40128011802e006c010860d0032128c008804f00261bec018801d03fd00c636083bd0115004e49580030f8e04941a580f702c623441f7806d1815004600c80210c1a18c400d8017000600fc3f48013009a01c4008867a8027006c001803f0032008403280130d6a04ac6058cbd00d900660b48021003624ac00180f3019a00c472b80a502fe04e40ab86250dba1ef438a8019022a07ea018c0f30c4e546413c89b30211008600d800300be1a2417380170fb60084014c6d30046343a010c0290df6000c010805f0d121c4443f80bf0b4e16a42d0815700561acc1f78349107a01ac0bd9385001e1d2c88c80768057128c7f586770a3a3f5a014c00300be0084027871112561f1c092834b01ee058c46988d107de302c0eb806680431c4449580f303be19f49e3875f0c4a0fbc0ab834925a9006e0b486f30d9e006c3ed8021004f34d4306402182d21bbc00d86f30d121f6c367801705ce008437d8e650da6045c584840920c63ce405c86350c6e082447a402182d21bcc00d80030206344200dc0170d820b9c00d84a3019e05a400186f30d9e3c242a3401b82d2000c3e286f30d9e03cc07a80330c1a20243188d2d0cb6030428e801b025e04d43db81fd2321006e0b486310d9e10248314017800604ec00d892b002e00f404c80d902164b0c1258041009a031408a809103fd006e0b482e700061bcc00d87db0042399436993bf00fd00860b4801b0fb604ec173800325863994369808f1c2e027406b81390269006e0b480510005005600181210ac9001e37980059a2205a2001c03902d21bbc1d282e70ece001c37480050c1a000c31c87050d8a00a43f680150df628fca948ecd008e450c54789710d3a)) (q (ReplayFast.packedGroup 4 0x17a41f780db053214dc0008280801f004c004812501ea1f340978165026a042405d83ad026e13242d183b2801b00240b486ef002e004400580030fd20b9c04683fd11fe20042da93a9010e2fe421787950566250a003c039002e05a48a1800b0022003c37482e7055a005c0b480110016000c009800d002a003c00382e702b2008438988ff10021aec2c486b100d233ac0618688802b000c0048017001605a4006800f0dd21fa404680150df6008434181e0802b000c004801100160b9c04694ca801f005c0b4914300260024001813b001a49c412d848902a604bc4fa9509258e0dbc17a89ad01b605ac86f91250269003600b8169228600e40048b090fd200340018009002205a4005808d0c1a18c41fe400d8022002c1738023023d002e3698009807205a4004800b00e5002600180130022002c344800d05ce002437d800f016e1ba403e801b0c1a11ac6cd86bb002a060414a802d1db6107c00e400f802205a400586890d920b9a005c01102d2002c83882e68017004400680090df6003c3748019003611ac00582951db6107c00e8109244a0b0c16583ef00b10076009888b0026000c4fb82c91e62046440680db0b422f440a8400b8026124c0c081090a76222430d800a803700440b480090df60ccc17380d310c2374a007c0130022) (q (ReplayFast.packedGroup 2 0xb9c3f4800d1612000437488ff100216d44f793a917f2107c21c82a510ca48944cd82ff056a32240f686430f1100060048169002e00343f482e70942000437d8ecd0f0a083c0058009000605a437782e719be4ea436c81608003005c0058011001a2c2400286f305ce047c0098003001204bc0078129024e) (ReplayFast.packedGroup 0 0x1702d2450c01c8009000605a4377800b002e004400386c1011a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473922 : (runProg 6 (evenMask 217) (s2473922,get4 s2473922 0) p2473922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h42 h44 h52 h58 h59 h61 h63 h64 h122 h127 h191
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473922 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2736,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1445,Z2011⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2835,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z3985,Z981,Z981⟩,(R u63 Z1549 63),Z2258⟩,⟨⟨Z512,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z512,Z512⟩,⟨(R u7 Z1113 7),Z4058,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u42 Z1704 42),(R u63 Z2390 63)⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4143,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1848,Z2560⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2764,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3929,Z878,Z878⟩,Z1482,Z2048⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,Z1587,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z558,Z3305,Z558,Z558⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,(R Z2433 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3553,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1354,Z4163,Z1354,Z1354⟩,Z1886,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z141,Z2786,Z141,Z141⟩,⟨Z913,Z3949,Z913,Z913⟩,Z1506,(R u57 Z2083 57)⟩,⟨⟨Z421,Z2902,Z421,Z421⟩,⟨Z1037,Z4022,Z1037,Z1037⟩,Z1625,Z2333⟩,⟨⟨Z584,Z3323,Z584,Z584⟩,⟨Z1196,Z4096,Z1196,Z1196⟩,Z1784,Z2466⟩,⟨⟨Z749,Z3663,Z749,Z749⟩,Z1387,(R u6 Z1924 6),Z2677⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3967,Z947,Z947⟩,Z1528,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z477,(R u122 (R u121 Z2976 121) 122),Z477,Z477⟩,⟨(R u6 Z1073 6),Z4040,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2359⟩,⟨⟨Z625,Z3385,Z625,Z625⟩,⟨(R u57 Z1232 57),Z4125,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1827,Z2485⟩,⟨⟨Z786,Z3854,Z786,Z786⟩,Z1413,(R u7 Z1967 7),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2750 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3915,Z849,Z849⟩,(R (R Z1453 u61 61) u157 157),Z2022⟩,⟨⟨(R u71 Z308 71),Z2844,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z3989,Z986,Z986⟩,Z1561,Z2268⟩,⟨⟨Z521,(R u122 Z3195 122),Z521,Z521⟩,⟨(R u7 Z1126 7),Z4063,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1716,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z673 70),Z3496,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u122 Z1313 122),Z4148,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1852,(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2768,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,(R Z3933 u60 60),Z892,Z892⟩,Z1487,Z2059⟩,⟨⟨(R u1 Z370 1),Z2888,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1008,Z4007,Z1008,Z1008⟩,(R (R Z1610 u64 64) u160 160),Z2306⟩,⟨⟨Z567,Z3309,Z567,Z567⟩,⟨Z1168,Z4082,Z1168,Z1168⟩,Z1758,Z2439⟩,⟨⟨(R u71 Z720 71),Z3583,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1371 u89 89) u123 123),Z1895,Z2626⟩⟩,⟨⟨⟨Z164,Z2791,Z164,Z164⟩,⟨Z924,Z3953,Z924,Z924⟩,Z1511,(R u42 Z2135 42)⟩,⟨⟨Z433,Z2906,Z433,Z433⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,Z1629,Z2337⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨Z1204,Z4100,Z1204,Z1204⟩,Z1795,Z2471⟩,⟨⟨Z760,Z3690,Z760,Z760⟩,(R Z1400 u60 60),(R u70 Z1940 70),Z2681⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u63 Z2811 63),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3971,Z951,Z951⟩,Z1533,Z2203⟩,⟨⟨Z484,(R u122 (R Z2998 u106 106) 122),Z484,Z484⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2371⟩,⟨⟨Z633,Z3415,Z633,Z633⟩,⟨Z1269,(R Z4129 u60 60),Z1269,Z1269⟩,Z1831,(R u57 Z2493 57)⟩,⟨⟨Z792,Z3897,Z792,Z792⟩,Z1417,(R u7 Z1978 7),Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3921,Z860,Z860⟩,Z1462,Z2033⟩,⟨⟨(R u71 Z312 71),(R Z2856 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3995,Z992,Z992⟩,Z1566,(R Z2272 u106 106)⟩,⟨⟨Z527,(R u122 Z3202 122),Z527,Z527⟩,⟨(R u71 Z1142 71),Z4068,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,Z2409⟩,⟨⟨(R u70 Z679 70),Z3505,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1325,Z4153,Z1325,Z1325⟩,(R Z1874 u5 5),(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2777,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3939,Z897,Z897⟩,Z1492,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u1 Z379 1),Z2892,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z4011,Z1019,Z1019⟩,Z1615,(R Z2324 u105 105)⟩,⟨⟨Z574,(R Z3313 u127 127),Z574,Z574⟩,⟨Z1178,Z4086,Z1178,Z1178⟩,Z1769,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z727 71),Z3613,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1375,(R u6 Z1909 6),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨Z190,Z2796,Z190,Z190⟩,⟨Z929,Z3959,Z929,Z929⟩,Z1517,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨Z442,Z2910,Z442,Z442⟩,⟨(R Z1054 u69 69),Z4030,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,(R u42 Z2342 42)⟩,⟨⟨Z609,Z3372,Z609,Z609⟩,⟨Z1213,Z4106,Z1213,Z1213⟩,Z1799,Z2475⟩,⟨⟨Z769,Z3765,Z769,Z769⟩,Z1405,(R u70 Z1947 70),Z2685⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z2815 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z962,Z3975,Z962,Z962⟩,Z1537,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z495,(R u122 Z3092 122),Z495,Z495⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R u6 Z644 6),Z3427,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1274,Z4134,Z1274,Z1274⟩,Z1835,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1421,(R u71 Z1994 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3925,Z872,Z872⟩,(R Z1478 u125 125),Z2040⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2863,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z3999,Z998,Z998⟩,(R Z1583 u127 127),Z2280⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3301,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1744 u106 106),Z2415⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4158,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1880,Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2781,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3945,Z903,Z903⟩,Z1497,(R u57 Z2076 57)⟩,⟨⟨(R u65 Z396 65),Z2897,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1028 u5 5),Z4017,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1621,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨Z1190,Z4092,Z1190,Z1190⟩,Z1777,Z2462⟩,⟨⟨Z735,Z3642,Z735,Z735⟩,Z1380,(R u6 Z1918 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2802,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3963,Z937,Z937⟩,Z1522,Z2183⟩,⟨⟨(R Z469 u106 106),(R u57 Z2928 57),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u6 Z1065 6),Z4035,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R u42 Z2348 42)⟩,⟨⟨Z616,Z3378,Z616,Z616⟩,⟨(R u57 Z1225 57),(R Z4110 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2481⟩,⟨⟨Z777,Z3810,Z777,Z777⟩,Z1409,Z1952,Z2689⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2821 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z3981,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u63 Z1541 63),Z2254⟩,⟨⟨Z504,(R Z3103 u123 123),Z504,Z504⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1696,Z2386⟩,⟨⟨(R u6 Z651 6),Z3446,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1281,Z4138,Z1281,Z1281⟩,Z1842,Z2511⟩,⟨⟨(R u1 Z811 1),Z3907,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1427,(R u71 Z2002 71),(R (R Z2725 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2742,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3912,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1450 u61 61) u157 157),Z2016⟩,⟨⟨(R u71 Z301 71),Z2836,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3986,Z982,Z982⟩,(R u63 Z1550 63),Z2259⟩,⟨⟨Z513,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z513,Z513⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,(R u63 Z2392 63)⟩,⟨⟨(R u70 Z667 70),Z3489,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1293 u58 58) u154 154),(R Z4144 u60 60),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1849,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2765,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3930,Z882,Z882⟩,Z1483,Z2049⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,Z1599,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z559,Z3306,Z559,Z559⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,Z1751,(R Z2434 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3557,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1356,(R Z4165 u60 60),Z1356,Z1356⟩,Z1889,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z161,Z2787,Z161,Z161⟩,⟨Z916,Z3950,Z916,Z916⟩,Z1508,(R u42 Z2122 42)⟩,⟨⟨Z424,Z2903,Z424,Z424⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,Z1626,(R u42 Z2334 42)⟩,⟨⟨Z590,Z3325,Z590,Z590⟩,⟨Z1198,Z4097,Z1198,Z1198⟩,Z1786,Z2468⟩,⟨⟨Z752,Z3665,Z752,Z752⟩,Z1389,(R u6 Z1925 6),Z2678⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2807,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z3968,Z948,Z948⟩,Z1529,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z478,(R u122 (R u121 Z2977 121) 122),Z478,Z478⟩,⟨(R u6 Z1074 6),Z4041,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨(R Z627 u69 69),Z3386,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,Z2486⟩,⟨⟨Z787,Z3866,Z787,Z787⟩,Z1414,(R u7 Z1971 7),Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2751 u113 113) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3916,Z854,Z854⟩,(R (R Z1454 u61 61) u157 157),Z2023⟩,⟨⟨(R u71 Z309 71),Z2845,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z987,Z3990,Z987,Z987⟩,Z1562,Z2269⟩,⟨⟨Z522,(R u122 Z3196 122),Z522,Z522⟩,⟨(R u7 Z1127 7),Z4064,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z674 70),Z3498,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u122 Z1315 122),Z4149,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1860,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2770,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,(R Z3934 u60 60),Z894,Z894⟩,Z1488,Z2060⟩,⟨⟨(R u1 Z373 1),Z2889,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1009,Z4008,Z1009,Z1009⟩,(R (R Z1612 u64 64) u160 160),Z2311⟩,⟨⟨Z569,Z3310,Z569,Z569⟩,⟨Z1170,Z4083,Z1170,Z1170⟩,Z1760,Z2444⟩,⟨⟨(R u71 Z721 71),Z3585,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1372 u89 89) u123 123),(R Z1900 u69 69),Z2627⟩⟩,⟨⟨⟨Z187,Z2792,Z187,Z187⟩,⟨Z925,Z3954,Z925,Z925⟩,Z1512,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u42 Z434 42),Z2907,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,Z1630,Z2339⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z4103,Z1207,Z1207⟩,Z1796,Z2472⟩,⟨⟨Z761,Z3696,Z761,Z761⟩,Z1402,(R u70 Z1941 70),Z2682⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2812,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3972,Z952,Z952⟩,Z1534,Z2205⟩,⟨⟨Z487,(R u122 Z3089 122),Z487,Z487⟩,⟨(R u70 Z1089 70),(R Z4045 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1661 u161 161),(R Z2377 u106 106)⟩,⟨⟨(R u6 Z638 6),Z3417,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1270,Z4130,Z1270,Z1270⟩,Z1832,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z795 1),Z3898,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1418,(R u71 Z1988 71),Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2755,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3922,Z863,Z863⟩,Z1468,Z2034⟩,⟨⟨(R u71 Z313 71),(R Z2857 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3996,Z994,Z994⟩,Z1571,(R Z2273 u106 106)⟩,⟨⟨Z528,(R u122 Z3203 122),Z528,Z528⟩,⟨(R u71 Z1144 71),Z4069,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u106 106),Z2410⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,⟨Z1330,Z4154,Z1330,Z1330⟩,(R Z1875 u5 5),(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3941,Z898,Z898⟩,Z1493,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u1 Z382 1),Z2893,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1022,Z4012,Z1022,Z1022⟩,Z1616,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z575,(R Z3314 u127 127),Z575,Z575⟩,⟨Z1181,(R Z4087 u60 60),Z1181,Z1181⟩,Z1773,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z729 71),Z3632,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1376,(R u6 Z1912 6),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2797,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3960,Z931,Z931⟩,Z1518,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨Z448,Z2911,Z448,Z448⟩,⟨Z1057,Z4032,Z1057,Z1057⟩,Z1636,Z2343⟩,⟨⟨Z610,Z3373,Z610,Z610⟩,⟨Z1215,Z4107,Z1215,Z1215⟩,Z1800,Z2476⟩,⟨⟨Z771,Z3769,Z771,Z771⟩,Z1406,(R u70 Z1949 70),Z2686⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 Z2817 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z965,Z3976,Z965,Z965⟩,(R u63 Z1538 63),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z496,(R u122 Z3093 122),Z496,Z496⟩,⟨(R u70 Z1097 70),Z4050,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨(R u6 Z647 6),Z3441,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1275,Z4135,Z1275,Z1275⟩,Z1837,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1422,(R u71 Z1997 71),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3926,Z873,Z873⟩,(R (R Z1479 u89 89) u125 125),Z2042⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4000,Z999,Z999⟩,(R Z1584 u127 127),Z2283⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3302,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1745 u106 106),Z2419⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4159 u60 60),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1881,(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3946,Z905,Z905⟩,Z1499,(R u57 Z2078 57)⟩,⟨⟨(R u65 Z399 65),Z2898,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,Z1622,Z2329⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨Z1191,Z4093,Z1191,Z1191⟩,Z1778,Z2463⟩,⟨⟨Z739,Z3644,Z739,Z739⟩,Z1381,(R u6 Z1920 6),Z2674⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2803,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z3964,Z939,Z939⟩,Z1523,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z472 u106 106),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u6 Z1067 6),Z4036,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2353⟩,⟨⟨Z618,Z3380,Z618,Z618⟩,⟨(R u57 Z1226 57),Z4111,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2482⟩,⟨⟨Z778,Z3816,Z778,Z778⟩,Z1410,Z1958,Z2690⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 Z2823 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z3982,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u63 Z1543 63),Z2255⟩,⟨⟨Z506,Z3158,Z506,Z506⟩,⟨(R u70 Z1103 70),Z4055,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1698 42),Z2387⟩,⟨⟨(R u6 Z653 6),Z3469,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1283,Z4140,Z1283,Z1283⟩,Z1844,Z2541⟩,⟨⟨(R Z814 u145 145),Z3908,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1428,(R u71 Z2003 71),(R (R Z2726 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2747 u113 113) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3913,Z845,Z845⟩,(R (R Z1451 u61 61) u157 157),Z2017⟩,⟨⟨(R u71 Z302 71),Z2838,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z983,Z3987,Z983,Z983⟩,(R u63 Z1552 63),Z2266⟩,⟨⟨Z516,(R (R (R Z3182 u61 61) u64 64) u190 190),Z516,Z516⟩,⟨(R u7 Z1122 7),(R Z4060 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u42 Z1707 42),(R u63 Z2394 63)⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4145,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1850,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2766,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3931,Z884,Z884⟩,Z1485,Z2051⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,Z1601,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z560,Z3307,Z560,Z560⟩,⟨Z1163,Z4080,Z1163,Z1163⟩,Z1752,Z2435⟩,⟨⟨(R u71 Z714 71),Z3559,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1365,Z1890,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z162,Z2788,Z162,Z162⟩,⟨Z919,Z3951,Z919,Z919⟩,Z1509,(R u42 Z2124 42)⟩,⟨⟨(R u42 Z425 42),Z2904,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1041,Z4024,Z1041,Z1041⟩,Z1627,(R u42 Z2335 42)⟩,⟨⟨Z592,Z3327,Z592,Z592⟩,⟨Z1200,Z4098,Z1200,Z1200⟩,Z1789,Z2469⟩,⟨⟨Z755,Z3670,Z755,Z755⟩,Z1392,(R u70 Z1935 70),Z2679⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u63 Z2808 63),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z3969,Z949,Z949⟩,Z1530,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z480,(R u122 (R u121 Z2979 121) 122),Z480,Z480⟩,⟨(R u6 Z1076 6),Z4042,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨(R Z628 u69 69),Z3388,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1829,Z2487⟩,⟨⟨Z789,Z3868,Z789,Z789⟩,Z1415,(R u7 Z1973 7),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2752 u113 113) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3919,Z856,Z856⟩,Z1456,Z2025⟩,⟨⟨(R u71 Z310 71),(R Z2853 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3991,Z988,Z988⟩,Z1563,(R Z2270 u106 106)⟩,⟨⟨Z525,(R u122 Z3197 122),Z525,Z525⟩,⟨(R Z1132 u151 151),Z4065,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1722,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z676 70),Z3500,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1316 u89 89),(R Z4150 u60 60),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1866,(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2771,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3935,Z895,Z895⟩,Z1490,Z2061⟩,⟨⟨(R u1 Z376 1),Z2890,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1013,(R Z4009 u60 60),Z1013,Z1013⟩,(R (R Z1613 u64 64) u160 160),Z2317⟩,⟨⟨Z570,(R Z3311 u127 127),Z570,Z570⟩,⟨Z1172,Z4084,Z1172,Z1172⟩,Z1763,Z2450⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1373 u123 123),(R Z1901 u69 69),Z2630⟩⟩,⟨⟨⟨Z188,Z2793,Z188,Z188⟩,⟨Z926,Z3955,Z926,Z926⟩,Z1513,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u42 Z437 42),Z2908,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,(R u42 Z2340 42)⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z4104,Z1210,Z1210⟩,Z1797,Z2473⟩,⟨⟨Z763,Z3749,Z763,Z763⟩,Z1403,(R u70 Z1944 70),Z2683⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2813,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z953,(R Z3973 u60 60),Z953,Z953⟩,Z1535,Z2214⟩,⟨⟨Z490,(R u122 Z3090 122),Z490,Z490⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R Z2380 u106 106)⟩,⟨⟨(R u6 Z641 6),Z3424,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1271,Z4132,Z1271,Z1271⟩,Z1833,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z798 1),Z3900,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1419,(R u71 Z1991 71),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3923,Z866,Z866⟩,(R (R Z1476 u89 89) u125 125),Z2038⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2858 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z995,Z3997,Z995,Z995⟩,Z1572,(R Z2275 u106 106)⟩,⟨⟨Z530,(R Z3208 u125 125),Z530,Z530⟩,⟨(R u71 Z1146 71),Z4070,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2412⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4155 u60 60),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1876 u5 5),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2779,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3943,Z900,Z900⟩,Z1494,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u1 Z385 1),Z2894,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,(R Z2326 u125 125)⟩,⟨⟨Z576,(R Z3315 u127 127),Z576,Z576⟩,⟨Z1184,Z4088,Z1184,Z1184⟩,Z1774,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3635,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1377,(R u6 Z1914 6),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2800,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3961,Z933,Z933⟩,Z1519,Z2170⟩,⟨⟨Z450,(R u57 Z2926 57),Z450,Z450⟩,⟨(R u6 Z1060 6),Z4033,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,Z2345⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨(R u57 Z1220 57),Z4108,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1812,Z2477⟩,⟨⟨Z772,Z3773,Z772,Z772⟩,Z1407,(R u70 Z1950 70),Z2687⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2818,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z3979,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1539,(R Z2221 u123 123)⟩,⟨⟨Z501,(R u122 Z3094 122),Z501,Z501⟩,⟨(R u70 Z1099 70),Z4051,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2384⟩,⟨⟨(R u6 Z648 6),Z3443,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1277,Z4136,Z1277,Z1277⟩,Z1839,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z808 1),Z3904,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1423,(R u71 Z1999 71),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2761,Z35,Z35⟩,⟨Z875,Z3927,Z875,Z875⟩,(R (R Z1480 u89 89) u125 125),Z2043⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,(R Z1585 u127 127),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z554,Z3303,Z554,Z554⟩,⟨(R u71 Z1153 71),(R Z4074 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2421⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4160,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1883,Z2594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3947,Z907,Z907⟩,Z1500,(R u57 Z2080 57)⟩,⟨⟨(R u65 Z405 65),Z2899,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z4019,Z1034,Z1034⟩,Z1623,(R u42 Z2330 42)⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨Z1193,Z4094,Z1193,Z1193⟩,Z1780,Z2464⟩,⟨⟨Z745,Z3651,Z745,Z745⟩,Z1383,(R u6 Z1921 6),Z2675⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2804,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3965,Z942,Z942⟩,Z1525,(R (R Z2192 u44 44) u171 171)⟩,⟨⟨(R Z473 u106 106),(R u122 (R u121 Z2973 121) 122),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u6 Z1069 6),Z4038,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z619,Z3382,Z619,Z619⟩,⟨(R u57 Z1229 57),Z4123,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2483⟩,⟨⟨Z781,Z3817,Z781,Z781⟩,Z1411,(R u7 Z1962 7),Z2691⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u63 Z2824 63),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3983,Z978,Z978⟩,(R u63 Z1544 63),Z2256⟩,⟨⟨Z507,Z3178,Z507,Z507⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1699,(R u63 Z2388 63)⟩,⟨⟨(R Z656 u142 142),Z3470,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1286,Z4141,Z1286,Z1286⟩,Z1846,Z2547⟩,⟨⟨(R u65 Z821 65),Z3909,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1433,(R u71 Z2004 71),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2748 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3914,Z847,Z847⟩,(R (R Z1452 u61 61) u157 157),Z2019⟩,⟨⟨(R u71 Z303 71),Z2839,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z3988,Z984,Z984⟩,(R u63 Z1553 63),Z2267⟩,⟨⟨Z519,(R (R (R Z3183 u58 58) u61 61) u190 190),Z519,Z519⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u42 Z1710 42),Z2395⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4147,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1851,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2767,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3932,Z886,Z886⟩,Z1486,Z2054⟩,⟨⟨Z368,Z2887,Z368,Z368⟩,⟨Z1006,Z4006,Z1006,Z1006⟩,(R (R Z1609 u64 64) u160 160),Z2304⟩,⟨⟨Z561,Z3308,Z561,Z561⟩,⟨Z1167,Z4081,Z1167,Z1167⟩,Z1754,Z2437⟩,⟨⟨(R u71 Z717 71),Z3582,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1370 u89 89) u123 123),Z1892,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨Z163,Z2790,Z163,Z163⟩,⟨Z921,Z3952,Z921,Z921⟩,Z1510,(R u42 Z2126 42)⟩,⟨⟨(R u42 Z431 42),Z2905,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1043,Z4025,Z1043,Z1043⟩,Z1628,(R u42 Z2336 42)⟩,⟨⟨Z596,Z3328,Z596,Z596⟩,⟨Z1202,(R Z4099 u60 60),Z1202,Z1202⟩,Z1794,Z2470⟩,⟨⟨Z758,Z3689,Z758,Z758⟩,(R Z1398 u60 60),(R u70 Z1938 70),Z2680⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2810,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3970,Z950,Z950⟩,Z1532,Z2201⟩,⟨⟨Z481,(R u122 (R u121 Z2981 121) 122),Z481,Z481⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),Z2369⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1237,Z4128,Z1237,Z1237⟩,Z1830,(R u57 Z2490 57)⟩,⟨⟨Z790,Z3896,Z790,Z790⟩,Z1416,(R u7 Z1976 7),Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3920,Z858,Z858⟩,Z1457,Z2028⟩,⟨⟨(R u71 Z311 71),(R Z2854 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3992,Z991,Z991⟩,Z1565,(R Z2271 u106 106)⟩,⟨⟨Z526,(R u122 Z3201 122),Z526,Z526⟩,⟨(R u71 Z1139 71),Z4067,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,(R u63 Z2401 63)⟩,⟨⟨(R u70 Z677 70),Z3501,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1322,Z4151,Z1322,Z1322⟩,Z1869,Z2579⟩⟩,⟨⟨⟨Z88,Z2776,Z88,Z88⟩,⟨Z896,Z3936,Z896,Z896⟩,Z1491,Z2062⟩,⟨⟨(R u1 Z377 1),Z2891,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1015,(R Z4010 u60 60),Z1015,Z1015⟩,Z1614,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z572,(R Z3312 u127 127),Z572,Z572⟩,⟨Z1176,Z4085,Z1176,Z1176⟩,Z1768,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z726 71),Z3603,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1374 u89 89) u123 123),Z1905,Z2639⟩⟩,⟨⟨⟨Z189,Z2794,Z189,Z189⟩,⟨Z928,Z3956,Z928,Z928⟩,Z1516,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u42 Z440 42),Z2909,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R Z1053 u69 69),(R Z4029 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R u42 Z2341 42)⟩,⟨⟨Z607,Z3357,Z607,Z607⟩,⟨Z1212,Z4105,Z1212,Z1212⟩,Z1798,Z2474⟩,⟨⟨Z766,Z3756,Z766,Z766⟩,Z1404,(R u70 Z1946 70),Z2684⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2814 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z956,(R Z3974 u60 60),Z956,Z956⟩,Z1536,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z493,(R u122 Z3091 122),Z493,Z493⟩,⟨(R u70 Z1093 70),Z4048,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R Z2381 u106 106)⟩,⟨⟨(R u6 Z642 6),Z3425,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1272,Z4133,Z1272,Z1272⟩,Z1834,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1420,(R u71 Z1993 71),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3924,Z868,Z868⟩,(R (R Z1477 u89 89) u125 125),Z2039⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2859,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z996,Z3998,Z996,Z996⟩,(R Z1582 u127 127),Z2276⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u63 Z3231 63),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1743 u106 106),Z2413⟩,⟨⟨(R u7 Z688 7),Z3521,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4156,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1879,(R u122 Z2585 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3944,Z902,Z902⟩,Z1496,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u1 Z386 1),Z2896,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨Z1186,Z4090,Z1186,Z1186⟩,Z1775,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1378,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2801,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3962,Z935,Z935⟩,Z1520,Z2181⟩,⟨⟨Z459,(R u57 Z2927 57),Z459,Z459⟩,⟨(R u6 Z1063 6),Z4034,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u42 Z2346 42)⟩,⟨⟨Z613,Z3376,Z613,Z613⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2479⟩,⟨⟨Z775,Z3774,Z775,Z775⟩,Z1408,(R u70 Z1951 70),Z2688⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z2820 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z974 u52 52) u148 148),Z3980,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1540,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z503,Z3096,Z503,Z503⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u42 Z1695 42),(R u63 Z2385 63)⟩,⟨⟨(R u6 Z650 6),Z3445,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1280,(R Z4137 u60 60),Z1280,Z1280⟩,Z1841,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z809 1),Z3906,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1425,(R u71 Z2000 71),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3928,Z876,Z876⟩,Z1481,Z2045⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2882 u52 52) u184 184),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,(R Z1586 u127 127),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z557,Z3304,Z557,Z557⟩,⟨(R u71 Z1155 71),Z4075,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z700 7),Z3550,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1353,(R Z4162 u60 60),Z1353,Z1353⟩,Z1884,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2785,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z3948,Z911,Z911⟩,Z1502,(R u57 Z2081 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2901,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1035,Z4020,Z1035,Z1035⟩,Z1624,Z2332⟩,⟨⟨Z583,Z3321,Z583,Z583⟩,⟨Z1194,Z4095,Z1194,Z1194⟩,Z1783,Z2465⟩,⟨⟨Z746,Z3661,Z746,Z746⟩,Z1386,(R u6 Z1923 6),Z2676⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2805,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3966,Z945,Z945⟩,Z1526,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z474,(R u122 (R u121 Z2974 121) 122),Z474,Z474⟩,⟨(R u6 Z1071 6),Z4039,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z622,Z3384,Z622,Z622⟩,⟨(R u57 Z1231 57),Z4124,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,Z2484⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,Z1412,(R u7 Z1965 7),Z2692⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2833,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3984,Z979,Z979⟩,(R u63 Z1547 63),Z2257⟩,⟨⟨Z510,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z510,Z510⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,(R u42 Z1701 42),Z2389⟩,⟨⟨(R u70 Z661 70),Z3472,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4142,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1847,Z2548⟩,⟨⟨(R u65 Z824 65),Z3910,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1434,Z2005,Z2730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473922 ok2473922)
