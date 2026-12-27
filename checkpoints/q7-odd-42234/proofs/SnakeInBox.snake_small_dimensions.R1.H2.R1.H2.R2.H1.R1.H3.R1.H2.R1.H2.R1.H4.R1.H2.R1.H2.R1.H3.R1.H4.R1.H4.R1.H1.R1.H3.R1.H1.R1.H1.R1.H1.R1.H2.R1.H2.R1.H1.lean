import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192090831) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187741) (lf 16107962464) (lf 106115557187741) (lf 106115557187741)) (lf 118761551593620)) (node (node (lf 647215) (lf 140754468700348) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 15033171973) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 139103053766869)) (node (node (lf 10268893331) (lf 3522841) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 1187926) (lf 16040452263) (lf 16040452263)) (lf 12101532530700077023240) (lf 9445746397716005126304)) (node (node (lf 12684861595) (lf 3440961) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (lf 5436465227) (lf 131957033337000))) (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3309933) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 15704457322) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311240331416)) (node (node (lf 663569) (lf 141304157438144) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 1187847) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 119307280507029) (lf 3309861) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 1187966) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3424585) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 125357211287616) (lf 12416524441) (lf 12416524441)) (lf 14966972619) (lf 131407411765419))) (node (node (node (lf 1122439) (lf 1007667) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 3219847) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12953575583) (lf 122610379350171)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 1106006) (lf 7315365933) (lf 7315365933)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 50031738740763) (lf 3522861) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 10201579544) (lf 31339638579237) (lf 31339638579237)) (lf 129207314784459) (lf 127558718357668)) (node (node (lf 1318945) (lf 3391829) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 138551887888456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132505178579145) (lf 13429788191944442740780))) (node (node (node (lf 630813) (lf 8523833435) (lf 630813) (lf 630813)) (node (lf 57728185999397) (lf 1187845) (lf 57728185999397) (lf 57728185999397)) (lf 106115691421857) (lf 68725718605901)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 1106046) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 123710025212065)) (node (node (lf 981871590655615122) (lf 3211577) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524836) (lf 102266661453876) (lf 103366442524836) (lf 103366442524836)) (lf 7315529805) (lf 66527500754985)) (node (node (lf 123708011454621) (lf 3195229) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 15704342614) (lf 68723839311931) (lf 68723839311931)) (lf 51132995625029) (lf 139104127590573)))) (node (node (node (node (lf 548871) (lf 131957436039342) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 3539303) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021045) (lf 15301656676) (lf 139100906021045) (lf 139100906021045)) (lf 52232641372183)) (node (node (lf 1695889) (lf 69826438225983) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 835589) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 15033573472) (lf 26941189365801) (lf 26941189365801)) (lf 128107668906183) (lf 7181475939)) (node (node (lf 14832378013) (lf 3391811) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 125356808634426) (lf 66524279119897) (lf 66524279119897)) (lf 5302214727) (lf 61030211084331))) (node (node (node (lf 73733) (lf 132507057660081) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 3309935) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 16913399932) (lf 1564735) (lf 1564735)) (lf 51133398278219)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 11274616839) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 119307280490633) (lf 3309863) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855234388183685070992) (lf 105563317338136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 86441664369572614550798358) (lf 3195211) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288604825) (lf 12885884992) (lf 106115288604825) (lf 106115288604825)) (lf 16040845519) (lf 129758144315562))) (node (node (node (lf 1122313) (lf 1666398938913718322) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 3441021) (lf 11745419427) (lf 11745419427)) (lf 1581121) (lf 122060556427418)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 8412634141899923931268) (lf 123160269275294)) (node (node (lf 10404369013426501148690) (lf 3309873) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 29140480991253) (lf 109962437656616) (lf 29140480991253) (lf 29140480991253)) (lf 129207314768067) (lf 57731273482311)) (node (node (lf 53328528777241) (lf 3539285) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 123159530176596) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 132507057873069))) (node (node (node (lf 1417361) (lf 8255135803) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 11274616837) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691323553) (lf 53332555767837)) (node (node (lf 117108525703317) (lf 3293461) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 11275477032) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 1946378261) (lf 3391803) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 12080300084) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 57731139051561)) (node (node (lf 8265006124671624773776) (lf 3375457) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860077) (lf 1032278) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545771588) (lf 9298240007368015970476)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 3260777) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 138553766936676) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755446259734)) (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 1966085) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 139103322218653)) (node (node (lf 18143619768329) (lf 3522847) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681342992) (lf 1187942) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 114912455598217) (lf 6913024067)) (node (node (lf 8117414157133615939732) (lf 3195205) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 12483231802) (lf 66524279021593) (lf 66524279021593)) (lf 7449731143) (lf 61030076801099))) (node (node (node (lf 1122437) (lf 9445818464107210014928) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 3391859) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956063) (lf 16912466044) (lf 69823350956063) (lf 69823350956063)) (lf 52232909905947)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 12482723847) (lf 1417261) (lf 1417261)) (lf 97926681079912863791333380) (lf 52232909938767)) (node (node (lf 7969822190145161576596) (lf 3506473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 119856968712216) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399019) (lf 13422477384) (lf 34638710399019) (lf 34638710399019)) (lf 53331750395977) (lf 59930565189709))) (node (node (node (lf 110512261243017) (lf 8121024568) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 3359103) (lf 31338833174565) (lf 31338833174565)) (lf 35738356162593) (lf 1810525)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 102814874558611) (lf 3277107) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 123156577386536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398212802) (lf 13208337187768711561254)) (node (node (lf 87046200935750735069642768) (lf 3473751) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 104466222637210) (lf 16107864148) (lf 104466222637210) (lf 104466222637210)) (lf 5704933395) (lf 139104127639757))) (node (node (node (lf 1679533) (lf 1711436586065690684) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 12482723845) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 68725718556701)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 12483436602) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 123709890961569)) (node (node (lf 4093911069) (lf 3277117) (lf 4093911069) (lf 4093911069)) (node (lf 1515671) (lf 12080431156) (lf 1515671) (lf 1515671)) (lf 14027432133) (lf 13282196222757233557544)) (node (node (lf 2885984291) (lf 3514795) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311925) (lf 128657491050586) (lf 68723839311925) (lf 68723839311925)) (lf 1531274456545656852) (lf 69826438324327)))) (node (node (node (node (lf 1204359) (lf 132507192074417) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3441003) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 983142) (lf 139100905971885) (lf 139100905971885)) (lf 119311307448473)) (node (node (lf 1187857) (lf 141304224555201) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 16912449541) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 9298167940976811278492)) (node (node (lf 10330428896601853558792) (lf 3293473) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783081) (lf 1187960) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 4228128799) (lf 3227975) (lf 4228128799) (lf 4228128799)) (node (lf 12416622761) (lf 116561118134336) (lf 12416622761) (lf 12416622761)) (lf 14027448519) (lf 109412288167125515646877738))) (node (node (node (lf 73735) (lf 9445818464106941382832) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 3539315) (lf 56627600613411) (lf 56627600613411)) (lf 12953575611) (lf 104576584825608357357895706)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 13422362631) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 69825364451359)) (node (node (lf 1269787) (lf 3244331) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 128653061865496) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115755) (lf 13422608456) (lf 34638576115755) (lf 34638576115755)) (lf 123709085573321) (lf 68726792429645))) (node (node (node (lf 237585) (lf 8389615723) (lf 237585) (lf 237585)) (node (lf 57727112241161) (lf 3473791) (lf 57727112241161) (lf 57727112241161)) (lf 11806208975238779502624) (lf 53332555816989)) (node (node (lf 83418980840616371454885892) (lf 3244303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 1106040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 1585320401323032608)) (node (node (lf 120407194820755) (lf 3473717) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 16107503656) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755211) (lf 66527500755045)) (node (node (lf 123705863954585) (lf 3440987) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 14630469718) (lf 1548349) (lf 1548349)) (lf 6107586627) (lf 132507057823917))) (node (node (node (lf 647185) (lf 141304224653501) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 13422862408) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 47830836387863) (lf 3408153) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023300) (lf 141302345441441)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (node (lf 1368215) (lf 138550545711156) (lf 1368215) (lf 1368215)) (lf 15906480325) (lf 132506789159081)) (node (node (lf 3422904355) (lf 3457381) (lf 3422904355) (lf 3422904355)) (node (lf 68723570810909) (lf 14630764634) (lf 68723570810909) (lf 68723570810909)) (lf 121510330671253) (lf 69826438324271))))) (node (node (node (node (node (lf 286725) (lf 132507192090799) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 3424615) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472891) (lf 15033368672) (lf 139101174472891) (lf 139101174472891)) (lf 120960574849172)) (node (node (lf 9961593105864873607174) (lf 1153060608667254972) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 15033475168) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 10671562903) (lf 3162395) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 12101532530700077006856) (lf 9445746397715736690848)) (node (node (lf 14832345243) (lf 3522881) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023605) (lf 12482953274) (lf 66524816023605) (lf 66524816023605)) (lf 5436465223) (lf 1925227))) (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3342701) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 138554169589866) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123159866572952)) (node (node (lf 1187977) (lf 141303352131776) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 1187975) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 69825498701915)) (node (node (lf 88520954912905) (lf 3162407) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 92369177608216) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 59930430971973)) (node (node (lf 4228112407) (lf 3457353) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703145) (lf 12885737536) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 130857723322570))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 3375485) (lf 96218610196643) (lf 96218610196643)) (lf 12819325103) (lf 121510733373595)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 90673421238059478307651620) (lf 14630469639) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 123710025195679)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 98967321215016) (lf 31339638579221) (lf 31339638579221)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 35736342749209) (lf 3424597) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550600218) (lf 13422805064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506252353741) (lf 132507057873125))) (node (node (node (lf 630829) (lf 8523833403) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 1187973) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744829) (lf 68725718605853)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 10200743953) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 123710025179345)) (node (node (lf 981886983952629915) (lf 3227961) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524820) (lf 105565196386356) (lf 103366442524820) (lf 103366442524820)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 123708011454617) (lf 3277149) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064504365) (lf 1966166) (lf 33539064504365) (lf 33539064504365)) (lf 51132995624981) (lf 9298240007368016167116)))) (node (node (node (node (lf 286739) (lf 131407344681134) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3178857) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 128658162139236) (lf 139100906021037) (lf 139100906021037)) (lf 1540282755446358086)) (node (node (lf 1302663) (lf 1720444884832075870) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 1089638) (lf 58827026554915) (lf 58827026554915)) (lf 5570617411) (lf 139103322218709)) (node (node (lf 18143619768341) (lf 3440925) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 15301640209) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125705) (lf 6778806339)) (node (node (lf 12684861589) (lf 3424579) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 12483084346) (lf 35737953443865) (lf 35737953443865)) (lf 6375989323) (lf 59930565173323))) (node (node (node (lf 172037) (lf 141303419314385) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 3342703) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356244511) (lf 1966206) (lf 35738356244511) (lf 35738356244511)) (lf 51133398278171)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 11275395112) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 119309428007061) (lf 3408169) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 109961363914776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829174300739) (lf 13134568226422340206660)) (node (node (lf 10805829787) (lf 3244363) (lf 10805829787) (lf 10805829787)) (node (lf 864792845361676440) (lf 138551351017536) (lf 864792845361676440) (lf 864792845361676440)) (lf 8781650092566125297862) (lf 130857655943338))) (node (node (node (lf 40134926082057) (lf 991336) (lf 40134926082057) (lf 40134926082057)) (node (lf 783718705347707014) (lf 3473789) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260921) (lf 999920078253801626)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 8412670170696942895236) (lf 122610177917086)) (node (node (lf 87421711769747) (lf 3162419) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286629) (lf 116559507521576) (lf 33538930286629) (lf 33538930286629)) (lf 981897982156300482) (lf 61029942616135)) (node (node (lf 53330676293661) (lf 3359063) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399583387) (lf 125358553464916) (lf 103916399583387) (lf 103916399583387)) (lf 5839167571) (lf 139104127639781))) (node (node (node (lf 1679505) (lf 2072701) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 11275378728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197744801) (lf 68725987057741)) (node (node (lf 117110136316053) (lf 3326229) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 113263121064070) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3440955) (lf 4093878299) (lf 4093878299)) (node (lf 12819308695) (lf 119858847760436) (lf 12819308695) (lf 12819308695)) (lf 13758980293) (lf 66527500509225)) (node (node (lf 8265006124671490523280) (lf 3408225) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456545771540) (lf 9298226494919463764140)))) (node (node (node (node (lf 1204357) (lf 132507192107185) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 3309929) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 15301853284) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534)) (node (node (lf 1695903) (lf 14093884496544365527102) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 1966213) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 31338296188951) (lf 3178785) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318524526761) (lf 1966097) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906181) (lf 6913024035)) (node (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (node (lf 11511308765289616048152) (lf 138550948364346) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 7449862223) (lf 61030076801067))) (node (node (node (lf 1220741) (lf 9445818464107210014896) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 3424627) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 50033349713947)) (node (node (lf 5570207763) (lf 3293443) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 12483354682) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 7969822186296669536392) (lf 3522857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3359055) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399003) (lf 119860189937736) (lf 34638710399003) (lf 34638710399003)) (lf 12396576851988690042896) (lf 59930565189677))) (node (node (node (lf 6198790635083801870468) (lf 8121024568) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 3383707) (lf 57727112241189) (lf 57727112241189)) (lf 35738222010401) (lf 53332555817045)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 1966087) (lf 12684992677) (lf 12684992677)) (lf 43435608825923) (lf 1585320401457348640)) (node (node (lf 120407060603027) (lf 3375413) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 125355600674856) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 87046201075363972919820304) (lf 3490135) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 855787295844155546) (lf 14228062292) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107619411) (lf 139104127639725))) (node (node (node (lf 918828892453732484) (lf 1711436586065559612) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 12483338298) (lf 128104984289447) (lf 128104984289447)) (lf 106115288670369) (lf 105180088500219139439820828)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 12885426193) (lf 11879702695) (lf 11879702695)) (lf 57729259987013) (lf 123709890896033)) (node (node (lf 6241394717) (lf 3162431) (lf 6241394717) (lf 6241394717)) (node (lf 12819161239) (lf 128654940913716) (lf 12819161239) (lf 12819161239)) (lf 14832771277) (lf 132506789388489)) (node (node (lf 6644080675) (lf 3375461) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311917) (lf 16107913306) (lf 68723839311917) (lf 68723839311917)) (lf 121510599237829) (lf 61030076833871)))) (node (node (node (node (lf 1335431) (lf 141303419363537) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3457387) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 16912449638) (lf 139100905971869) (lf 139100905971869)) (lf 123709622395033)) (node (node (lf 139273) (lf 141303419248833) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 16912523388) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 10330428900450345598984) (lf 3178789) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849705) (lf 16912449553) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 57731139264581)) (node (node (lf 6375612447) (lf 3342663) (lf 6375612447) (lf 6375612447)) (node (lf 12416622745) (lf 12885606464) (lf 12416622745) (lf 12416622745)) (lf 14966989007) (lf 109412288176132714901618730))) (node (node (node (lf 188423) (lf 9445818463007429755056) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3252619) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 104576584816600607743361050)) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 13422878792) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 32437673631771) (lf 3260715) (lf 32437673631771) (lf 32437673631771)) (node (lf 11289668610479358230546) (lf 16107372568) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 14966579351) (lf 3162451) (lf 14966579351) (lf 14966579351)) (node (lf 34638576115739) (lf 128656283091016) (lf 34638576115739) (lf 34638576115739)) (lf 132505178595529) (lf 68726792429613))) (node (node (node (lf 368657) (lf 8389615707) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 3506559) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238511067168) (lf 51133398294605)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 16912449543) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 123710025212121)) (node (node (lf 120409073901723) (lf 3506485) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447589) (lf 11275272232) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 57731273498697)) (node (node (lf 123708011454623) (lf 3490139) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026805) (lf 15033172054) (lf 35738222026805) (lf 35738222026805)) (lf 6107586579) (lf 139104396091597))) (node (node (node (lf 253959) (lf 141304224522429) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 14228168788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 47830836371475) (lf 3424537) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 9445746397716005191888)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954029718) (lf 12080627764) (lf 104465954029718) (lf 104465954029718)) (lf 15906611405) (lf 131957033566408)) (node (node (lf 6644129827) (lf 3506533) (lf 6644129827) (lf 6644129827)) (node (lf 95507501207548606221221916) (lf 125359358771296) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 120960776315076) (lf 69826438291535))))) (node (node (node (node (node (lf 155655) (lf 131957436268750) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 138553498501216) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573102740)) (node (node (lf 1302673) (lf 139104060407996) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 15301640197) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 10671546515) (lf 3195163) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 14630920282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 9445746396616225063072)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 31339638497305) (lf 119859250413626) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 61030211084387))) (node (node (node (lf 873787397950718084) (lf 141303419347153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 3162479) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 15704506474) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1794139)) (node (node (lf 1319057) (lf 3162371) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 10200743943) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 101715631349909) (lf 3211559) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 98966247473176) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 59930430971941)) (node (node (lf 6375596055) (lf 3490121) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703129) (lf 128655746220096) (lf 106115288703129) (lf 106115288703129)) (lf 14966972615) (lf 130857723322538))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 3391869) (lf 11342766243) (lf 11342766243)) (lf 12819325087) (lf 122610245001371)) (node (node (lf 84672462880915) (lf 3211529) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 15033171975) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 123160269373646)) (node (node (lf 10404224882845128286226) (lf 3211569) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 102265856147496) (lf 33538661834789) (lf 33538661834789)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 53328528793625) (lf 3473749) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178115550791936065562) (lf 14227783764) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506252353737) (lf 139104396091627))) (node (node (node (lf 9887797121271134814212) (lf 8255266907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347790445215167578120) (lf 10200743941) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 10201735192) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 141302345490649)) (node (node (lf 1286173) (lf 3277113) (lf 1286173) (lf 1286173)) (node (lf 101167217803412) (lf 109963242962996) (lf 101167217803412) (lf 101167217803412)) (lf 7315497029) (lf 66527500738633)) (node (node (lf 7084274890716363292816) (lf 3318163) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504349) (lf 983126) (lf 33539064504349) (lf 33539064504349)) (lf 46734814781461) (lf 9298240007368016167084)))) (node (node (node (node (lf 548883) (lf 132507192107241) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3211625) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 16107995236) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446358038)) (node (node (lf 1433735) (lf 1720444884832075838) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 15704342533) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 13745439023113) (lf 3522845) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 15302008932) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013061) (lf 6778806307)) (node (node (lf 14832345237) (lf 3457347) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 128655343566906) (lf 66524816023593) (lf 66524816023593)) (lf 7449731147) (lf 59930565173291))) (node (node (node (lf 303109) (lf 141303419314353) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 3482023) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956091) (lf 16912449656) (lf 69823350956091) (lf 69823350956091)) (lf 51133398212635)) (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 12080021511) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042086981) (lf 69825498701903)) (node (node (lf 6789122479188201341064) (lf 3424553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 116558433779736) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979639883) (lf 13134568226422340206628)) (node (node (lf 10805829783) (lf 3260747) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 12885934144) (lf 1531963) (lf 1531963)) (lf 1712209) (lf 1941613))) (node (node (node (lf 79791760533807327459983364) (lf 8121024568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 3506557) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 120960977551514)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 835591) (lf 11879686309) (lf 11879686309)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 102815008792731) (lf 3195187) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286613) (lf 11274993704) (lf 33538930286613) (lf 33538930286613)) (lf 1053955576194228418) (lf 13208364209916567371846)) (node (node (lf 53330676293657) (lf 3408215) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911211163) (lf 14227914836) (lf 105015911211163) (lf 105015911211163)) (lf 6107603027) (lf 130307900350669))) (node (node (node (lf 1417373) (lf 68726792364093) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 12080021509) (lf 97318121824421) (lf 97318121824421)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 113263053914246) (lf 141302345490593)) (node (node (lf 6241361947) (lf 3506491) (lf 6241361947) (lf 6241361947)) (node (lf 1564857) (lf 123157382692916) (lf 1564857) (lf 1564857)) (lf 14832738507) (lf 13282196222757368004680)) (node (node (lf 1335331) (lf 3440993) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 125358956118106) (lf 35738221977645) (lf 35738221977645)) (lf 1531270608053633044) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335429) (lf 141303419363561) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3359083) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472877) (lf 15704342630) (lf 139101174472877) (lf 139101174472877)) (lf 123709622493385)) (node (node (lf 1695919) (lf 141304224686305) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 983045) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 18143619751945) (lf 3211553) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 1966225) (lf 106114751783085) (lf 106114751783085)) (lf 128106595131529) (lf 7181459523)) (node (node (lf 2214846491) (lf 3342661) (lf 2214846491) (lf 2214846491)) (node (lf 11511308769138242289688) (lf 12483280954) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 100949364644900102929465414) (lf 109412288176133265261609034))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 3473779) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 104576584825608357357961290)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 12885426183) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 7969822190145161576584) (lf 3162411) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 125354526933016) (lf 3557187603) (lf 3557187603)) (lf 12175328519692063703115) (lf 130307766132933)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (node (lf 33539064487979) (lf 123158724870216) (lf 33539064487979) (lf 33539064487979)) (lf 12396644407632502292496) (lf 68726792478797))) (node (node (node (lf 7379382255801213173892) (lf 8121024568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 3408255) (lf 57727649128487) (lf 57727649128487)) (lf 11806208975238779568176) (lf 53332555817037)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 1966215) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 12986944728738600452128)) (node (node (lf 120409073885339) (lf 3391797) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 11275124776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 88521357631641) (lf 3359067) (lf 88521357631641) (lf 88521357631641)) (node (lf 103366643761306) (lf 138552693194836) (lf 103366643761306) (lf 103366643761306)) (lf 5839151171) (lf 139104396091621))) (node (node (node (lf 253969) (lf 14020088513050138345532) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 12885426181) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 105181121517887267174711324)) (node (node (lf 1237015) (lf 3293463) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 12886089792) (lf 12819243183) (lf 12819243183)) (lf 57729796874311) (lf 141302345474209)) (node (node (lf 4093878293) (lf 3244351) (lf 4093878293) (lf 4093878293)) (node (lf 1564839) (lf 16107601972) (lf 1564839) (lf 1564839)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 2886000675) (lf 3391845) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311901) (lf 14630715482) (lf 68723839311901) (lf 68723839311901)) (lf 121510599237781) (lf 61030076833839)))) (node (node (node (node (lf 1597575) (lf 132507191877809) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 3178861) (lf 125905424130211) (lf 125905424130211)) (node (lf 7084401006900703232156) (lf 1032294) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123159866671304)) (node (node (lf 270353) (lf 141304157569248) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 1089662) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 10330428900450345582600) (lf 3195173) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607919) (lf 16912621692) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 57731139264549)) (node (node (lf 2080595991) (lf 3375433) (lf 2080595991) (lf 2080595991)) (node (lf 12953526441) (lf 119859653066816) (lf 12953526441) (lf 12953526441)) (lf 16040730831) (lf 131407546245323))) (node (node (node (lf 319495) (lf 1007715) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 3449251) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 104576584825607806998102042)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 14227767303) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 50031738724379) (lf 3309867) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 10201530392) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 14966841503) (lf 3227987) (lf 14966841503) (lf 14966841503)) (node (lf 32439015923739) (lf 16107765832) (lf 32439015923739) (lf 32439015923739)) (lf 132506252353743) (lf 13429720636300764741676))) (node (node (node (lf 630801) (lf 8389615675) (lf 630801) (lf 630801)) (node (lf 57727649128485) (lf 3539327) (lf 57727649128485) (lf 57727649128485)) (lf 11806208974138999439392) (lf 68725718605909)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 16912539772) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 123710025212113)) (node (node (lf 120409073868947) (lf 3522869) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 138549740404776) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 106113677893785) (lf 3539291) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026797) (lf 15301640278) (lf 35738222026797) (lf 35738222026797)) (lf 102157552558725185994768402) (lf 139104396091565))) (node (node (node (lf 385055) (lf 140754468831452) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 704517) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 10256524826167014998022) (lf 3473689) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 99135754491495030974873608) (lf 8302034753247350751392)) (node (node (lf 10805813403) (lf 3375425) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 131957033566376)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187765) (lf 15033221216) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740) (lf 69826438291503))))) (node (node (node (node (node (lf 286727) (lf 131957436268718) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 3506535) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665309) (lf 15033417824) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470535)) (node (node (lf 1433745) (lf 1153060608667254972) (lf 1433745) (lf 1433745)) (node (lf 58827026571307) (lf 15301910628) (lf 58827026571307) (lf 58827026571307)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 711652314142883974) (lf 3244315) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 6913040483)) (node (node (lf 12684894365) (lf 3359043) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 123157785346106) (lf 66524279119913) (lf 66524279119913)) (lf 7449747535) (lf 61030211084363))) (node (node (node (lf 1089541) (lf 141303419347121) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 1966200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52233044189259)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 10201653272) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 119307817394325) (lf 3227943) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 102264782405656) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50032947060803) (lf 57731139018789)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 101716973658265) (lf 16107700288) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 1071986469458493610))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 3416479) (lf 11745435815) (lf 11745435815)) (lf 864796144299262110) (lf 122060556427466)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 15033491552) (lf 11611234469) (lf 11611234469)) (lf 7822338331541218279556) (lf 123160269373598)) (node (node (lf 10404368998033204142098) (lf 3260721) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 105564391079976) (lf 33538661834773) (lf 33538661834773)) (lf 129207314800843) (lf 61029942616163)) (node (node (lf 53330676293663) (lf 3490133) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124557991190806554) (lf 119860995244116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8265082710607389065360) (lf 132507057873101))) (node (node (node (lf 1286289) (lf 8255266875) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 10201636888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744825) (lf 68725987057749)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 11274616849) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 123710025179297)) (node (node (lf 2214830107) (lf 3359035) (lf 2214830107) (lf 2214830107)) (node (lf 103366241058964) (lf 116560312827956) (lf 103366241058964) (lf 103366241058964)) (lf 7315628109) (lf 66527500738601)) (node (node (lf 8264866511433774596240) (lf 3342687) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860085) (lf 16912449622) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293) (lf 8855504637150434525356)))) (node (node (node (node (lf 548899) (lf 141303419363565) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 3228009) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 15301804132) (lf 106115557138605) (lf 106115557138605)) (lf 1540278906820018198)) (node (node (lf 1695879) (lf 1720444884831944766) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 15704563818) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 31337759301653) (lf 3490079) (lf 31337759301653) (lf 31337759301653)) (node (lf 11215841098488869093392) (lf 835601) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 14832607389) (lf 3178821) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 16107651130) (lf 66524816023577) (lf 66524816023577)) (lf 6375989319) (lf 59930564976683))) (node (node (node (lf 565253) (lf 132506789224625) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 3359091) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 1032312) (lf 69823350956079) (lf 69823350956079)) (lf 52232909905995)) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 12080701492) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926090784102505085681668) (lf 69825498701855)) (node (node (lf 7969714099905612644488) (lf 3457321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827363070096) (lf 10201251864) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829979607107) (lf 13134550210374361710628)) (node (node (lf 12819112095) (lf 3293515) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399027) (lf 116561655005256) (lf 34638710399027) (lf 34638710399027)) (lf 53331750412361) (lf 68726792478821))) (node (node (node (lf 79791760605864921497911300) (lf 991288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 3539325) (lf 26940786663461) (lf 26940786663461)) (lf 35738356228129) (lf 122060489179290)) (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 1106022) (lf 12685025453) (lf 12685025453)) (lf 8412670172896167501956) (lf 53332555735073)) (node (node (lf 120407194837147) (lf 3227955) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638464533) (lf 119858042454056) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173263995074) (lf 13208364209916567371814)) (node (node (lf 87045020344130017658339344) (lf 3424599) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466222637226) (lf 128657088397396) (lf 104466222637226) (lf 104466222637226)) (lf 5704933443) (lf 130307900350637))) (node (node (node (lf 1679517) (lf 1711436586065690716) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 12080685108) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 68725718556749)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 12482723857) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 141302345474265)) (node (node (lf 2214830101) (lf 3522875) (lf 2214830101) (lf 2214830101)) (node (lf 1515687) (lf 125356405981236) (lf 1515687) (lf 1515687)) (lf 15906480331) (lf 13282128667113555558440)) (node (node (lf 2617548835) (lf 3490145) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977629) (lf 14630568026) (lf 35738221977629) (lf 35738221977629)) (lf 12544200348022960848916) (lf 1957999)))) (node (node (node (node (lf 1597573) (lf 132507192074449) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3391851) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 1966182) (lf 139101174472861) (lf 139101174472861)) (lf 123709622493337)) (node (node (lf 927837191354318982) (lf 141304224686273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 1089656) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 10330320810210796666888) (lf 3277089) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849709) (lf 983057) (lf 132503030849709) (lf 132503030849709)) (lf 128107668971721) (lf 7181459491)) (node (node (lf 2214846487) (lf 3162439) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 109964048269376) (lf 12953526453) (lf 12953526453)) (lf 14027448523) (lf 109412288176133265261609002))) (node (node (node (lf 1613957) (lf 9445818464107209818288) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3506547) (lf 1368103) (lf 1368103)) (lf 11732417495893935505438) (lf 104576584825608357357961242)) (node (node (lf 3422740499) (lf 3350935) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 12886007872) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 69825364451407)) (node (node (lf 7969822190145161560200) (lf 3195179) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 10201382936) (lf 3959840803) (lf 3959840803)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (node (lf 33539064422427) (lf 125357748158536) (lf 33539064422427) (lf 33539064422427)) (lf 114912858317001) (lf 68726792478765))) (node (node (node (lf 7379454313395251101828) (lf 8523849851) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 3441023) (lf 57728185999399) (lf 57728185999399)) (lf 11806208975238779568160) (lf 68725987057755)) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 983047) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 1585320401457250336)) (node (node (lf 102815008776339) (lf 3424565) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 128654135607336) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 1908841)) (node (node (lf 106113677910169) (lf 3391835) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466155389082) (lf 14228111444) (lf 104466155389082) (lf 104466155389082)) (lf 5839151123) (lf 132507057823949))) (node (node (node (lf 385041) (lf 141304224653533) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 12885991488) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 47830433718291) (lf 3375385) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 57729796874309) (lf 123709622460577)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (node (lf 1564823) (lf 12080578612) (lf 1564823) (lf 1564823)) (lf 14832738501) (lf 128108474212521)) (node (node (lf 3422871587) (lf 3424613) (lf 3422871587) (lf 3422871587)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (lf 119311307415701) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3195245) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 16108044394) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123159866671256)) (node (node (lf 401425) (lf 141304157569216) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 139271) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 1826911)) (node (node (lf 88520954929301) (lf 3227941) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 1032209) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3408201) (lf 4228112411) (lf 4228112411)) (node (lf 12953526425) (lf 123158187999296) (lf 12953526425) (lf 12953526425)) (lf 13893198023) (lf 130307900137643))) (node (node (node (lf 581639) (lf 1007699) (lf 581639) (lf 581639)) (node (lf 10846892702916925472774) (lf 3187075) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575599) (lf 122610379350219)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 704519) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 105784551419033653416149022)) (node (node (lf 50029859659795) (lf 3457325) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538930286643) (lf 138548666662936) (lf 33538930286643) (lf 33538930286643)) (lf 129206375243971) (lf 129757943210148)) (node (node (lf 8191210140627843104918) (lf 3375445) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665770) (lf 13422755912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123709085556937) (lf 13429788191944845393964))) (node (node (node (lf 368669) (lf 8523833451) (lf 368669) (lf 368669)) (node (lf 31338833158153) (lf 139269) (lf 31338833158153) (lf 31338833158153)) (lf 106115691421873) (lf 51133398294557)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 1032199) (lf 3288719399) (lf 3288719399)) (lf 56630151012419) (lf 141302345490653)) (node (node (lf 837756402579759250) (lf 3178809) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 11275321384) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 66527500755017)) (node (node (lf 123705863938201) (lf 3178845) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026781) (lf 835670) (lf 35738222026781) (lf 35738222026781)) (lf 1744981) (lf 139104127590605))) (node (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 1089622) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 10256777031044682629126) (lf 3490073) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226791) (lf 704529) (lf 12819226791) (lf 12819226791)) (lf 12101532526851584983048) (lf 9445746397716005191840)) (node (node (lf 10537361557) (lf 3408193) (lf 10537361557) (lf 10537361557)) (node (lf 35737953542185) (lf 109963645616186) (lf 35737953542185) (lf 35737953542185)) (lf 1695823) (lf 128108407095464)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187757) (lf 128657893703776) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315028) (lf 13503516619794991923246))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37d644a8b148beb17d434b498394ba115c45fc8bf130537ce3f8874c9be31aa44454def99961cc26f6cd2510e9310662089f69bd71d644254de98eae212a6f3c7f10e9d37961cb847e9bc70df44274de18ece212a6efc4a90e5537762ea88a69bb71a7c3234dd98f5e21d26ebc38d10a137561c888509ba70df44284dd18f5a373e44a887c9b9b0e6c1b24dcb912a221a6e4c8590f5e21c26e3c6691b8b173c2e88c509b871c243d884ad0e5522a652088a89b83072c62ccc59010536ee5888dbb124f212c58c48af810623644578927047d36fe3cd87970ab614c26dec0cd06a536ee3ac8b189b7303446774db787060cc41ed8350919323240324db58712213a6d9c5cb1b6303442f54daf866a229a6d6caf511362c526d5cccb0e55315e24d851c914f229c62b4da989ba182a6d3c37d07b211fc57a4da5949a333c2f54da387e221ca6d0c0d106a5310e62189f69b3f12ac39589f90bd1367604187ff11ba27945144d9b85120a3c31b8635027a050c297852918a1269e51f89a6884312542b584cc883f1084036841e99c7225c6cc8cd10fb6338a6ccc88110fe1a546944d978e0e3062697c5c31a5d334620b8cd09b27364c6cac68f0fbe21f26c9cce710fa21fc3488cd09b2331dc2a547eb8af601cc34887ea9b1f15dc2634d898aee13326c2cd850fbe1f846c44d8d94f21d8c5454d8b9b0a1f743ed8d89942a01cc6c3c4171101361643e887f082a28526c1c385009604726c0cd8117721da45aa4d818eb61d745a44c5f8d462fd250ac68718bd18be43a8a431182285451787950c5e21226bfc3a903c604d26bec61b0e0535ae209836292ab35ac4aa4d07831215ec6834d7b864a11da6bcc383109d268e51689a29aef1eb439e4d7589861812546ca8d0f5e2a126b9c2d300e532a6654874c9ae321bc6b7ccbd148535b666f888a9ad7291c4954d698d5234846b3cca30c15359651e89ce9ac731843054d6194a6272a6afcc9513e529d60e08134804f2a546ae839107120e3c5348a6d14ea009c5444977810610dc46d8a2712ed35764278a949ab708a46acc7750e7d355e3ee8d55883221fa6a9c4dd0e99354611487751a9f1f0c39f4d4d91da28fc4894d0d8b0a343266cc3a319b13396017802b19c9352e1fe836093cf0e8c192847491bf279c45bc083116e237a6a4c3e70781351e69b888a93ff27fc529899c9a8b174c35086369a2f345c2f849c19382291c4f548b9917226826a1c7fb1115350634f888e9a7f10244424d3d82ba0f5a69dc7d700e534e62098880926722fc499492d947a24b269bccbd13e534d669388729a2334441ac4cdb99963242013c37d14c2009c66d841110961d5c3ac8a85152208a46424d3389861cf2698c7db107534be3eb883a9a5b1d8442a4d2b88720f42694c7db1a0d349e6208956995332a45034d259882270a691c7070ea13486354888e99b7212c3ac8cda9a3f222c68eccbd13d1346e68588f89a330bfc04b4d1793861b6445cc8b913d934564e38873117a2932689c6570da53446685897e9a1f1ab436b8d0d8b0e222a685ca4712a934263af885093eb291c4fa4d078fba01ca47fc9f111fd34163f887549a071a24680c4bf0bf5240e51f890299ff223c2c9888c99fb020c0a388d7120b29044824cfb8a6e126267cc60b0b22222a67bc413072e11e267ac32508f933ce20483d099e300bc0158cef8b9617b2497c3e110e522ee45d892e99db21244a98a53145d33ae20183d099d312e42fd4ce78fc201ca672c6670be1338e349887c99c3291c5224cdf997a254a64fc02f0056327a66ec6a3111d336e65d8a8499b30c9423f4cd78a92193a66ac6770c91257645f895c99a70c941404cd1882a01ca667c8bd138d33363978ccb8bda27e64fc8a2d138933261aa8cc7938e33164f8895a9987291c4e04cc198d2256265fc8950faa21fa65eca5314a132ee11483609973195c4394cb789b61d3265ac7070e5d32ce51d892699630efc4b3c8c112cd32be016802b06a932b63b98cab8986148a654c4ff134b22f44d24ca78f9621fa652c4e30c16164c3a64ca3939e28f452b499994762662650c70f10911ac62e986b109c6182a64ec3971939327e2e685ec993b104c23f4c9b882621fa64cc4e30e1e1fcc3a6493b944e24ea64bc33107ce0d4264aca5313fd324e2bb8072992312ac3974c8f8e0e1cb2646c40f00e5322e43285cd109131de2b68c7699130b741484c87890a155c29884b1134e28fc4c74c858e821cfc2bc87d900e5320e15287aa99031c243d7879498ff1c243d78c4b0f2a31f65218c7b94a6285263cc7090f3531de2b7887c940b28b45024c47988e004263ac0c70bd531ce102874298e30f440de864898df05743244c6d89a216aa635c4a50e5531a645d89f898cf12ac2f44c658c1a17ac630cc611395318e2bd87a298c323044df4c4f8022084c6274c5f8d0a01ca62ec40d0fa1316e3d287ab05ae15bc0394c5991ae22ae03288ab1195315e452801098ab15243d44c5381a631460088c4f80ca229451f88c88fa7269c51f89b48fa31f4c3e88072989b0ff41e84c4b87e221c2624c4e90a861262623c0831152290446b4c4591ae020a621c86f188322e45244c3f892a1e8a61ec3a1026930ee07586009873130c61bc2290e8130d66138c0d0eb2305a619c033018205fc0af808500e5) (q (ReplayFast.packedGroup 6 0x3b2e0bb835291a301944f288d09d931acc763c5d30c153b160c686fc9d87195c5e34ec1906615d441c4ebf99c2273275ec1e108f53aee42b8870915322a400849939476264a75cc3d9079d3ade4db89919482264275ac40310fd3ace060817f01e53ac60ff82329d5f01440964ead84020f3a755c85b0cae21ba754c205046e09ea753c0510a4529165238a4510e13a9616383ce9d471fc44454ea1854a0f3a74fc4b70e793a5611b82809d130f6423b4e8795fa29ec1ce8bcd17a63a543ab8bd10eb21d7c7448bcb175e3a2c5b38e871d313a760d5817d03cd3a1e192805103ba0a0c3f282271d0d3a6e0e086d69d3336d45964e978c421bea74ac84b17a53a4e14283d69d23174c5e34e8f9136171441c4e8d89d212dc28f4e8b873a0ff465d4e89979a2bf453d875717a21d643b0875f17962d2c5d7832508ea10041ff87e51d0f01cc742c4c10e793a0e11b80f506f534ee1eb83cf0302316a3f2c7d91a751f8e3f180710fc9265e51f89969d031a044408e7f8c92191c16b818118ee01ca728ca4913da19b472888729cfb1af44474e7b8d2a1a4c0394e798d1e1a4403946a78d4e1b5c2c1860a9cef01bc038841c9ceb0d941b0818b01e1367e3838d9e9ce728c44244e7189e21b42737c21d0e7d32a60258ca89a33011468c4e6d97022dfc5c285cd18cd39ae2558e5a9cd30b3c20e4c8b8956322c3958c69146933061088cc11c2d399e38387091829235651f88d4998333041a84e65892a1532731c74d1abe1caa730c033031634a2707c8491c1e182a72fc033006e180a512ca3f144938165888e051631397619883509cb717a44fcc9f90e5d396642c87af10dd395e42b8df09cab215c43749c3947a270a4fbca3d13ed394e4e989f114b6222a47dca3d11f5393e7278a589c2b1c1c3ae8e14934328f44d04e5182e21b4a727ca050e99393642f888c9c970e7423f4e498fde1e92723c3a908e9391626e8e438c161d34720ca0513a138fe05480a3154602242908523096a13b2033cb191622019c7024e3d9bd22c62528cc9d1115273e51e89cf0c1502663f7888c80cf2c64033806b14a2026434d8cab995638de57c8e279c6e212a655ccab1c271dcc58a4cc584522bb2655c0a9014632aa578c4d10c15294658a80990db602a4052806700d61f545888b1915e2294434b4b058ee634ca578c8950e05294642587570ebe1cf42618af88133026458049c7938e33141a948d9885a223204ccb19160a02643598b2091831dcc41d46998e121cb22fac8d9010502664278b2101321bbc58286510bea1a2c57e869915ca186c57c837d10c2174c05380a514a228f44ec8a570c6e223c09c842908fa2bd41c188c115d929464e189cf0bd2182c4e5c4f310951a661c7838915ea2bc457645f586fa0264377806700d6194458e869b0c2e389c572838f15e9026658280a50146019c0358b090d2e1a642fa8099139604b41be8b2116322c0430c8af9162a218432885d30d42294444587ef1c26214e3ab88529c77020c46d8a2711e603f2528ca5714a228f452989cf13d2182c42a84f50da1272e58c8b210be6194458486a315ca2c0431185d31c7628f44f68a57139538ee05480a3139e182c2688de90a39272e43086a31c75026632880f516421a8c430809915ca2c042e9860d1632272c4e98a5313e227a452d8e3a813321843518aa1013219440848b011632174c30689cd1396274c5238a5313e2275c4f48a5b0c6e1b4c3688d2111162c540b381951a1a1fbc1778e1301061d5c46d8855144e113c48b81ce9c77029c0528d210da636d421481cd15da2bd4209839708e938e668e86d29c6f1d7c58849ef93e227ba63ecc7d0f2d38d61b382050e5938ce71586d29c630f644394e2f90ba0f9c439492f90ba24ba716c75f109538ae6b089e88db71b6c04480850d9219dc3654e2992ba0d42713c857014e029423e847f08520f644478e259ade21ca711c86f1c4335bc4454e1f8da621cc70ecce113d5386e387874c9c3304e431b4dfd89a237f2226c44d0da5385e1088c8e9c2b08443974e138152029c41c8877106938463d6872a9c1b07343694cf781a20d5264eca57140728f45014c6594b6333c2f44af1814e029464e48c1814a33dc57a888f085a33cc57846db8112021436486db18ca230458c8af51c1a213a707c9cd148e28c2630c5cb09ba12ac3058c610bd1383605280a306fa0e3c09a8ae491832bf45808b1918ca1a7c32888c115ca029c051884b109e1d5c1be838907222bb45748283162208a4702cdeb161923062e580a9014a028c09a812f07520df40638ae91bf226fc46089cb0c16214426887570ed63812705c38f109d22f61aa895b117a271c6fc4d639ac637e2701c21106b132d61088cb498cb03d457e8b010d3e194405280a31c062bb458c8c65018e03445728de3026d380e7058b1901ea2c042e5860d139623044df85e90936380c010810115ca38347078af909562c341b2822915d20e447044e0f8152028c0448aa309da146a706c0a901460df41cc885115d21d5c3b5852315f1380e05280a3010a2a8c70181069c1703d458080c718cb172c6324e098ed62142703c7d5162938162908af89c070e6c09b436b825e0dac09b4e018fde20d26ffc5cb0bd137f63f7874c9bf71d944254df98b9617aa6fbc1c50dad17d603580670be9) (ReplayFast.packedGroup 6 0x218c4308b849e473c8c7928beb0d662f6a792c6a30d522f62791cc0717d21a845fc4f219806195c5fa4f1f8b3616942904f1d854a34ea286c50d0a2620d278dc0ed08220d8a78ccc130ece2d7a78bc7e500e63c5626287429e270bf418082029e230a9476e87a49e1f3b743d14f0d812a16843d58a41054d39ce3b388549bcf16942d084989b2716942764d8f90b621645f84ceb8e1e379a56ecadd198330943d78c1295c306dc0af4add984a2b546094ad99cce1ebc3954ad58e121caa567cc1f0f5e3032565c0910d911b1e01a803306c91b1636380930d892b1e047808b0d912b0640a881f0f452aee42e885717292ade0dd8106956712fc28d4aaf8146015a555c4bd0a92180c3d18a410c9a1f346194aa78c0206342fd4a798db619fc53c4aa390b621745c24a9b858a1e92539c01f14e52a4e037815e95071d0c51fc1ff147d29fe1088c9694f318fc3418a4100e529ce0728a6386ca0d8c169822e94a70cc41bf821106a1291e2a4849894831e8c16587aa947f0b1c1164a3d841e323a51dc75d198128e644c8d92804b2a4c0124a3594fe28d2519ca77146528be54d8a2e945b2a0c5164a27952e289a50fca9d143d284653c8a10941f29bc50749f194ce27c24f2ca8b13c9278654389e093b729ac4ed49d794e6275a51bc43919d525ee531897a808300c4020432b806a363a04bc2f10655015e018805680a700c4029405580620152026c09b0099013e04d804e809b00e4026404f8072013a00ec01d012d006e00d80968033006404b402595aa009251acac1004928ce55b8024945f2b740124a2d958e0092513cad90049287e570802494232aec0124a0f955e00924f8caa700492796567802493c32b2c01249db955600924ebcab3004925ee5518024811b0234012408b81160092023c04700490116022802480830104012408f811e0092021c043004901964bd8064802325ec00848eb92f623aa041c9e5010522ce4f288b2935f27944d7491993ca246247ac9e511e923a64f288e8919f289c46748b5944e22d2458ca27116127565138a10935b289c4d64947944e251a4a5ca3b1295242e51d890a915b28ec45649d39476283a4b1ca3b12c5247e51d891e91e328ec47848e594762392463ca3b118d243e520890e937b290450f49bb948227824d4ca41135124de5208936923b290448e48e39482238a2eeca3f0bb9243651f890c92e728fc4b94935947e24d2491ca3f124523b651f88ec92a328f44a8493f947a24fa4d9ca471ce525065238940931b291c4eb4969948e25a24a7ca53129d165652985949223294c488498594a62752161c985058506a64c281a882f726140bd496f930a25ba480c9851201236e4f888da931727c44ed498993e2274a248ca2d0921237651688dc909328e44244987946e21224a8ca331091253e5178848929b28d442445dd937617724a5c9bd0bb916564d985948923263424849419312124249fc98b092124464c384908677254419d490f929a0cea486c94b0675242e4a7833a8587250416148dd927e0b0a0d4c9110351236e48781a882f724340bd48d3921605ea041c8dd0105233e46d808280cb234c03248cd919a019245ac8cf00c9004645a8010916722cc00848b191620042456c8ad002118be42c862e9b37219c6cd4c8b8e12322a731c7071cc5367e3ad8d9e9e17213c6014d07814a341a70bc38910a1362e44b8d8a98ff216463f48a5805a2292682c70f1a090c463ae8e16813f027c188430f813e0c3a0e7c09d039d074e04e81d283a302740e840d78056035a06cc02b01b108560168214842f00b410b40ff807603fa07ec03b01f908fe01e823e848300f412044e5807e1392273c03f09cd12c601784b0990f00bc64344af805e12ba026c029009916d605085b48b6702842d9404f8052013a06ac02b01a93c2642b8c4a9d63215c4464c8190b232026c7c2c71d610cae053832a9b1300dc6c74c89806e3622276c04709d913ae02384ea899700dc26540578082015a2e3c0a90b8d172605485c881df00cc07740f1806603c2079c03301e50ca60538328864f029c193432d814e0cb2197c0a7065d079605281e480a7010402941eb814a07aa02ac04100a90ace1598c8883cf02940f341078086041a263c037098d08d601a823483d302940f4424b808a092a266c0370999132601b84c8899f00dc2674233806a08ca117c035045d08c601a8230845b00d41164e9d814a3a72759c0331d6539962b58e64884300dc21048a58e0e1c443898011042e229451f891a86570b141954f07839a0e0422b4f05831e1a7403884269d0f10e47434f0380a204d2780c5470c8d3bfe2a387a899431c0437d81e30c4128c65238a3119413bf63e2887e9df7077423f4ef98b52166c41c4ef79066167441d4ef580a21482779c5470b55286e5168a1a9de3014409b4eef844e0a0a776c9a70a613bae3cf864c9dd30d444abca3d12ad3b462e98d66942f291c50b48d782fa11e2465c8571daa1fdc04188d71482232c76887b70f6a0192773c4c10e893b963e687a30ad61cf2771c1b707a13b862e98bc49dbf170c3804d0790fe341c4404edd8f8e1f240394edb853a0f3a46ac8d501053b6629d87a29daf15dc3a14e1b89ba386a76ac66d1da70fe44394ed190e221bc1fc83f70cd60192767c6af111d3b3606683f906a5))) (q (q (ReplayFast.packedGroup 6 0x212c6134f3d87c63c8e10683509b231f2c6c88e7b10f936463f0887f05a60b243a187a50f5212f42d18d90891b269c46443b387663cfc2468f649a9b39b46164c9f8b96295c52d89c31aca327c4a8448d891a30bc5af8e6d16f512367a88f231e7a12347bd8f8716ce2d0c5b68b7716d62dcc2e586531eba295c52a8a5b1aca26344f7860d109e18dc3698391071a35327aecf5d11153e1e79e8f23091a3dec7c38331178e2fc42e58f6917dd3e1e1988f3d0ba63e147b48b571cda30827c2cc191cda2d527c0c9ef0da112363ab848d10962dda246c7571f0212344258c029f031d5c7bcc84b17e9123619887570e32174c246888b1f021fbc7b48f791f07212c610448d8ba6295c52d89c31aca25444f7860b109600fc54a8bd30ca612327c0c7571eff212c60c4f798f961e8c43e887f18ee3de27bec96b13b2366c1df4f7b8f9621f443f873d0aee3de60c786969eef194c2f54f759a423c1c7b9c8bf14b93dc652b8a5514ba255c4b488bf1edb0d4c1e08f0708ae059c0578195028e035c47289069ed31c3c3f889b31ecf29544454f3f9eca3cfc5bb8f2b16ea29bc5768ce29ebb1fc45b84f3f9eb23cfc5f28e6d16993cfe7918f3d1ed2210c79f8b5b1eba295c6b2860b10961d245aa4f5d94d62ba4447842d168e2ac45ab870f16a93cfe7918f691e7a3cfc46e8f5d1cda297445f8f6712d2342c19885df152a2b5c7b6842d06fe0f6c783835307820efc72e8455027a050c0f8820d0616035c4708935114e1c541494f6f81d218127b6cba91ed72c6454b8ce3184d3cfe79e8f3e9ed30cc479e8f6916b62d3c2e98e0f13662954425888b0e962d527b4c3311e7a3d9c4d985d31eb93d9e52a8f3f911e10b4736888b17523d3c38dc7f118310ece79f83ad0e360ecc7b2cb791ec730b47b0ce6d16b90ece1d98f5197ca2d347368b6887670ecc5a18de116ed0ece7918f3d1e9a3d441d98f5f969e3d767368bf49eb710d42198c5887670ecc7accc2f1eaf39b45af43b387662d6c7aacdeb16a90ece2ef82111cda2a5419885d313662954447842d130e262c4c4894f12a627a41d98e0e9ea33c8c79e87091ea230bc6bc8f2e9ea31c247a88ae914d62d6c5ab8ab11e553d467998f511ea739b45d44f518e1239b47a7ca9716322ac461043b3876618327a6cb5111bb39b4601420f841e0f74186828911b93d2e0a18c509e9322a447780fc9e8f239446643b383463c6401f84331116164446788d511ce245c7a386370da604f41d94f478662196432a88c907c60d5c72e80ad070a035a797ca9d164230945588bac87670ecc0e783851cb93c9e3e28ba6945328a43ff4f198142027436b4ab19e761a5434987d119a221fa38dc71b08522ac2736c387109d327e4f7860b091b12343684aef896200444ca499791da03f2246c48d0b0617ac2f480cb09e215744cb4ab19e462ac479e8f19111e295c52a8a5b138635944f78aef1e5e3cfc7a385d30c16183464f8b4b1cda2f4a64fc98d193e194c2f586350bd21b44369816f015a12242ab84ab01423c9a7a3cbe51cda2d3279fcc0f1cda2d4a793c03f1e4e3cfc5a18f43866226ca797cb4f17ea39b6797884e95df2d446018f2f1e152ac67918b8717022e545388ab117122d845c28b830ca63c944478aef0b9a295c661898d1aca39b46ff8df90c6e18d427784a501a6032c7a14f45930a31ec6cd87969e633cc40a24f438c16183479f819d136605141998f41915a241a577cb81170e2e142e68f250ca62bbc55889cd13d62954305860d0da21b4c447888b0b06065c17788b7119e26e44848f410c6e27644e18e6d0bd213bc25685b29e83065c05a8167028923763d988dc9e4f27d42c48f3f13660cdc4568f27135623343ae85330f6628f279fc7070e1a3c9a79ec86310d22fe279dc87d1102105c3e849978962263c4cb88a70e26139a79cc4331c753cde4d98a549a9b065c09e8143039e353407e4f27807e162427380111335378e33288bd895a17a238dcf231e323c9438d8bd3152a300c5ad8ad7181e2fd45c88c2d17ca2ddc32985cd06623ccc45e8a5714aa296c4e18951131a27bc79b8df8917b2e447998ba90662194c1088b1715ae2c6454b8a951e4e0df41cf8b3d01a222f238dcf191e46378c38d4f19985e3c64425471b9e4a1c6c5e98a95152e2c646018b5b15ae2c5c6078bf5172230b45f28b770ca617341988f3317523c9c52b8a5514b6270c4a8898d13de17ac79bc70b0e1a18dc36980af02d2034445381411e6b244c0e74f279e660cc42e686530422223c445843508663c9c1c28f3513da27ac4e18d6512a226342f5860b0e161c3431b80af0b22311a79ac5cd0ca61b443698d0d119e245c0e7816702de18dc2f589c313b13c9e4478f3513da27ac4ab898d1e4e397279ac88f086610d419886d10da634340e08c4508f226a41ec8cd11cba154c4a98985129e18d438587090a653cce2168a5319be223a38dcf250e362d146f08b889e632414622471b9e56213c7978b5116ba2d4c5a58b43169a2d3c19885d30ca63cc452b89c312a217a438d884a9e63194c5358ae911161fbc425875716b23cc44f689c312a21c6c2f44f318da21b4c2d681c1106211e420b8d289e5f0e1c6f08b6e9e5b174c3064f2b909e3ca6794838d07062d0a794cb47070e2d8a793c3b30c6d294e1ed8a529e4b) (ReplayFast.packedGroup 6 0x29fc2198435109e2f4c56b8c0f188a1ab4301849b09862efc2d7900b0192012c80784d309f5402e06b80b3015a18345f24f85909e2c5a6aecd5d004e3e127e7c95b11fe04627c2d0131aba295c1f388710f5a38bc3358ed5086610d4312900b12b222ec4278fcf0d52395c3f788cb18423e1410687bb0576303c61387a5147e1cfc3ab877304d6012c5df4f8594ae10cc21a88ab188a350c7c2500b94ae25ac717866b1daa10cc21a833107ce39742f29005040e22ac46883c5188a24f435682931196222a6aecfcf202635748055013909e2b5a805ce2f0cd60f9c4388ed50c4a402a808c4c30bf5403e72e85e5201b081c628500b8d5225ac2168433086a0cc48008fff1156179415b8953078a35840a390098bae02d43065007897a17ea802c3310bca0d4c45a80af200724240a34fff94ae27b448a8fff1889400652b89ed1212240c46789130d5a3ffe68681cf0dad237646e8f589ffb0e1c6174ffb83321b4a7fbc84f185d23761d983ad157623747fb8f4c9ff3032c1ab4cb18bca0adc65889529fef0cc41f38ff38cce38bc5218967197a0f041df888d111e0ba47f94ff581a60d5a7f9c6ad0d5e3f2c7e94ff183e2085a7e5c6250cce38bc524895713860cc41f38ce51f960e1c56b8b17188a24147f6814701a60d5c2f58fef840e3f5a7f6c5d1019617aa7e5c6671c5e29244e18ce5149a27bc5218cbd12ae0cc41f3884f1cba3cbc2f2835315ae2c5c10380cb1f9523761d683b3157623727f5ca05129933e635d8cf89fd316443054d678d76359c6a148dd885a10cc21a842910d60eb446e8b5115ce2aa45ad8b470cce38bc5218a4d197a27bc4278db506fa3f4c2c348dd91ba10b42198435085221ac1d686671c5e290c5268cbd13de3f841be8387070a2b5c58b8ba91fce161e369888b0da207042c3847908fa23541678913084a05940e74fe78d522f927f0c6671c5e29344f78a43197a29244ab89c3086610d419883e71cba3cbc2f28caf06a6081c065884f15ae2c5c7e5ca6b1bc31ab47e54a6b91aa3f8462243b3876629ac6f04fa78d0221f44408fa71cfd37866f08b769fcb0ce44534fe3910221fc3f08a149bc32de45a18de115da29bc5b78d851e553f8646484a111513f7e15b83c49fbb1c3438588a89fb71aa47dd4a6b94d63d327ecc7f117fd29ae5358f629faf173c2e888a89fab08041534f39886a3ce27abc84f185930ce2e58be694d730cc1d98a6b10c630bc4318f5694d729ac7ac4fd18b962fa27e4c3550e1233b27d8c94f13e61cb254ecb21153a362c6154a6b9f923f445748a6b16b63ec47944fd38d522d327e8cfc9070e0dfc7db8ba89f933f244278fb796322a5c7db4883910619241ec8139078112862e784a10bd13f267e28fc90d523f3e4278be49f9b17a424d87429f9318947e3888f085a3f227e5cd0d0da13f1e7e38fc9909e2ea27e3ca5712ae17947978331195e297445f8a5512d210b41ed8fb908aa0f041df8e5d06a60c2c12e81f10196212c0a38ad7120e2424456893b1f7e0a4a7e2c84f16b53f0e06585ec9f8312ac2f84fbf8b9e1c544a84fbd85361e927ddc5cb0c193ee61ed81c708ad251e05781471212251c1874f2f86620f94069835298670ecc619886310ce2d7c6188bd7184a1a0443e8f2f185e1f2c1bf8e73182530ce1d98c331ec53ed60d8847a9f67007400c80449f5f0d4c0b483c09f571e5c2ad879a9ee3241449b8293078a02bc0a34f278f9e1d0a740c04b0a05397e3f88c1a98670eb46198a9d16422d7c5eb8c2f0d020e1c440887d1cfe0b5c7398c131b0a1f2c7d5841c986730cc5a58f710d522f12703c331085a0f6c7d74c338d02397c7d98c33070e0dfc58c8fb7175130ce7d98681110221f416b8e5f075a3ed4703869f1d021924323806b01122c646198e730c062c343e58e649c0f3ecc340887d1cbe0eb4447842d1e4e3ee47398fbb1c0e36127ddc6811cbe2c346c58c0c9f731a0472f8b191f6f362c6134f278d02220443e82d71cbe2bd420e8e7f0302062c32686030b423c9c7324fb58d0222041ec8e5f0c4a295c7b68957109e2ea472e8b191b0a08446074fb38d02220443e8e5f075a2ba45ad8e7f109e3ca47d3c41719a231dc2bc864d1f4e180a7d8cd8b16b13db652e88bf14aa25a452b8957066210b41ed8f6c99fb0ba467e4faf86a60f0422a8f0708ae02bc0b3830b01ae23942fa4e7f910239fc43e4f7194f62bf419886251f5e2f2c6c28b99085a0f6c1bf8f71111d3ebe53d8afd1e662e646c58bd09f5b1f4443f4fab8302062c32686031f5316847324fa781822b827d2c9b50b653e8e38b88a9188a10cc3fc888c9f430e1c7394f9f8cb622f27cec96f14b93e6e24d85ec8613194c2e68331061236c4103820d137e330c4c2894f13d618dc31a86d1027a050c247855518a13cf63348665115533261c385e586623cf21f1c35510861794397430981a233246d842c3891e29544c68a5d1b361c5c294852d0f1622a445388c9188a0f8c106830905853e662478f330e121c344548011122a26c40e786d50aaa16042994f978b9e17444534f958ed23242633c5cd0ca6319a2edc5db11591efe3df806514453e4e149893b11cd3e465878acd18b13e3e3b58bb69f1b1c547c5c5d913653e2611d8239188d3e1e32a8f658b621b427aec7d510613d461c3884c9e7f)) (q (ReplayFast.packedGroup 6 0xeb455d901317e93b0e6578387180632bc1be837f070e0e141d9825f1fce10cc21a8429075a2aec4358f2115ae2c5c5d48e2f1486293465e89ef0b0d1e463338ec2891f10cc21a833117a62fd47908ad7162e17343518e2f1492290c5268951130a32f44f786350c6e222c2c68791091e04f445b88cf1362245c29981cf0aaa1b52657cfc5195e3c2a4e7ca5709ba273a810d01b109932be12f83ad07662aec657901320393cd678c8de10da623540b78f34995f10b4219843508520cc41f3886b075a407432b8e2f1492290c5268957130a32f44f78caf1cba17941a98207109e2b5c58b9021202b405406486a31bc21b4462288ab115215542ec8634a0432ea458b8ad70d462cf41cf8586a03f062409b501d909e2fd280dc7570e7d404e32b86a31c5e40166b7888e98bf199c7178a43197a213c62f888e9fc315543684faf9fc2346e4278bd284bf097c5af8ffd1a3502d60ce80b5028d346e12f8ff699fb1c1c3ae872e84bf097c7a6495586620f9c71788710ace237449d817302ee3b3468d811c927719cc45a89e291bb08342f282bb12aa09aa12fc8dd0c4a0cc41d983e7075a2aec12f893b15ce29a467e8fd3111e295c52a895719c225a47178ed510e20f041df866b056e2334472891f16b63d961c48f6510953e1600d89da9ecb0adc7c280d706ae07c47b24f85801602bc1ab8f658e4a085a67eca6915ce0cc41f387931fa6223c52b8a5512ae33844b48e5d06a638bc1e083bf056a07c4057866b119a234445a891f127a242410b81471b9201f4149493b86620f9c1d68abb12760e1c1c28fe7111e295c52a89571aca25a41e083bf19c20cc41f383ad157638bc76a88710cd60adc658c625152a2b5c58b88cd116a2394484901b17c9252e00d8a26927700243c9c33107ce3eba004c62506620f9c6588a49148623ec4ab8967197a32bc72e85e506a60f041df8d21111a223c10380af05d21abc0a3890712122394478893b01ae03fc149879312a2252c0048cfd013a026c08d4cb18c4a0cc41f38e2f10e219ac6588f851eca223c52b8a5514b623ec4ab896913de32bc1a983c1115622d40579005136e239c03f819d032a035c36b811b009616ca7b2c6a914fa404c7b2501ba012035c0a38357033a081c308860d091622b27d7ced51492290c4ab89671f5d405676a8d271d9933f635686af06620f9c7b28a491486255c4b38cbd06a60f041df888d019233f27b2c6ad0d5e0cc41f38e2f10e219ac65888ab11a231145108f65111a295c52a895712d240141e04f6586620f9c3fc82e9077e1ef44b5895714fd32c61988cb09e8f3d1c06b49979cda2f4a12fc8dd075a0ecc55d825f132e2d6a79cca4d13de1b4a687c66b1ec9265e427837d07123f4c2168b4715522b9c2198435085221ac1d68d5d1492290c5268d65197a27bc425888b0b0e19ac3368b4d017302e46878591039e184430589130bae265a05cc42d086610d446788b7122e26e40e786d70b6613d4308860b01723ce26aecfd3155229a4573833107ce38bc76a88710cd6406c4458a5714b6255c6b289ef169a357447188ab057e40526aec8ef122a31140e78d5ca0371eb476a8fd3155229a457387ef11962d5c5a68fff11561eec5ac8b530f4a28fc39f877316aa38b45a44fff91de3ffc6228d650b224066308860b017203f280ac3572002035a805cc4110e1400605685d70c19357636b86a70b06175c07e86109427350c60c425f87660eb455d88dd022a0e1c5e98385167a3f9c2168ba9162e2b5c54a837d086610d4214833107ce21ac3b68957134235941308a43149a32f44f785870ca219ac3368a13070e2f4c12f821106ae24b606385fe84c30eb455d837d070e0e145e9876d1aca26844ab8fe7085a10cc21a833107ce38bc76a88710ca219ac13089eb13d225a465e892d111509861c28387167a2c5c56b8a9517a60984509c619177e284c555c8e31156402c10683569427245462281cf0b5e1b5a130c387070a2c5c56b8a9517ca097c10887bb06ae22ac45a8915188a239c0e780d70bae1a9a12fc38717a62c5c56b8a95181e405c80880c70bf62efc1ab849b04c2083412f88ab0a0616bc622492d875a2aec1f388710f5a38bc33586511daa2f4c3b68d6512ae2cf47f3842d17522c5c56b8a95086610d419887ef119630845f28a13181e24b430c87a50f462abc1428a3f0a8e0f143a181390bee192436481bb03ae04b2509c2110f760d5c45588b5188a239c2c880d7015a1842496cbd316322a5c6079017155603a406f85fb0f4a289c262829b00e51db659e8fe7162e2b5c58c8a95085a10cc21a84290c4a0cc41f383ad12d6292452b8e511ffe38bc438888b2002194433587ad0fde232c4558c21056e1eec1e28c0f0272051c55586490c9a02ac3d285a1144e0804150837b0206006a2d8c78d052504567c28d5d1492255c52689ef148632f44b38d65134224b408a424189861d1208ac3e706620d4c42781150cda05bc7f386d2822b213c1f38e5d040e29fc19883530bca32bc31281150ca219ac80a411595ae10b4219843506620f9c6f088cf0106311448b89291292284c4558f711fce1b4c368888b039e04542d887f1013e1db412082689abb38bc76a86510cd63e146ae89571342359480a50178bfe2f4a80acf85066232bc2f288b511ce0f9c1a980c71156) (ReplayFast.packedGroup 6 0x1f7c6734d85965a2a3e0f1839f08f100de01b8bf1151e361201bd0130f9600d401b87428db740fc05280a90db61c12824cf3b1f5a105473c503f814a02a438150358d162202818c03f0076183a817c55d1eb540b6135826705be027a813ce731819405603289b89feb0cc41f28ff4a027329c20b8a389fff1dac6eb4ff9870e0dfc5d44ff39cda309a7f8c1f505253fbe30a867720213f4e26e8fd18e9a210c3054fcd8716409a7e5c66d07d621ca085cd6513863eec0858df89eb3126c6ff4caf9eb232ba7e3c2e305da09a27dcc09f05760fa44384a2b886610d443188b71eb628ac1f487ff0f6e21c27d7c0fd0c193e6619c83c09f271c4c11c874e9ecb12547b1c56b0991161e21685869c3b387436a4f399e7238ba7b0c9ef0da9231e46388cc9ebf073406b4f5980123d627a6cfd117ad3b5e76b87430e7e20543b98c3f098d3cd62e685e89c9f1c544564d5d89aa1db22d8c6810bfd07ee0fd85b09a4f255c1a94cb184223fe47ee4af18b962bc262fcd271c5d2aae1c28da0923b349c1a948e98ff6136c7278d428f27130c300476d8baa182a247c02b005a0d5a174c133026a06140f4425f8b96182a127c98513d1059e216888e822b167c2a6405fa092191a004c86304be093c43588a10892017c5ad8c0300120e1408a8bd302ce2fd4247901282cf300c3338e2f149a27bc5218cbd12ce29244ab89c307ce218c1988167111e22341e083bf19fe1abc1748fca82cf2c5c56b8a951806218c198843508663f9c79a8de106ae17ac7f79028822b017c5ad824f04be21ac4508009070a300c22483e71fce04547908e2f1492290c526895712ce32f40b342618f861cf208ac05f16b6093c12f886b1142002460183851fce177c1f388630662045452b8a5512ae359467089691c5e3b543358261205632c41e0426180be097c127886b11422d6c004811514aa338460185df04c1045602f8b5b049e097c43588a10012300c1c28fe708920f9c08a8e2f1492290c526895712ce059e4f78863111e10cc21a888b162e2b5c1988f351bc21b4c1ab902911aa081c10689371226073c0b383c50e360a4a08ac05f04be093c43588a116b600241c2837d17ca300c336866b10c63f9c4478433086a222c2ef8b1715ae2a5422483e706621db47ff89571aca2aaa004cc0316b60f9c4318331001204545e98ff318bd002658b8ad7152a300c5ad844907ce218c198800917ea3c8435190131c5e10d42198a49148629344ab8985197a27bc64b83530bca081c80a8f34817322a4814405fa07e097c127886b114211241f3884f070e0e245738aa901722d2c3338e2f1492290c526895712ce32f44f78fd300bd02e6427825f049e21ac45084490bbe0e1c5348ae707120f9c43183310172295c52a895719c225a47178ed510e219ac3c9902b07820efc46688e5123e3d923c9c5df10c610d42198d5c81730e1c7e9838915522b9c1f380b91c5e29245218a4d12ae259c4f7805f90c6223c219843506623784368884b0da63cd481488d506ae247448989b5039e017c03081670b660f143b28ff08173218c4478433086a222c2ef8aa915ce19ac3368b4d1aba29245268d6513de02e4425411590c63eba004c5df10c604543c985df10c60454004424f9e9a097c4748b5b185a40d41274e078e860c2651f87a88587034c6fc424f849e097c81788e917a62c5c56b8a95185a2d6c52d89ef14aa263452b89571386218c1988f2f1c0e3d7c5fa85cd0ca60c244d986350c6e14940a1814105863e646108c0f0f961ea451f8fcc9c0f40bc127825f11d22f4c5ad8c2d10c618948198fc691d33d84736884f20623ca2127d02f04be3d8c4748b5b185a2fd48168c19206a218c58b8ad7185a177c52e88bf14aa25a452b8a0312ae0cc42f28c27112e2ea421683db1f72381c1e083bf08aa39741a98081027a050c103825d049e035c6758f92a09b1964826503798421c24607502d94ba22fc12f902d1edb10b41ed8f0691d33d848178f631b6a177c12f8e6d169e297445f8a5512d2295c4ab886306622d6444b8b471e5210b41ed8db707820efc22a8353057204f40a182dd061e035c47489489ec73d8c31285df205e097c81b8b5b1eda40b265ac5fb2022126c65a8c0e9edb218c1bf8f6ca06f39b46bc9036a09f130c311504d827a18da2acc6370ab218f2825c04b09fd41260db864ca08f073c4678916a08b1b5c2af86d2a08714943d1504182fe03040774ecb86623b2a817d02f1e9940fe7368b509ebf1a8c7af503d8f962212765c3e51d9540ee2b388aaa0731f2c3a14dbd86620f946de502f90c6097c8178b5d1fa6223c2169037968e40c644b8b58a05f097c8188863111e10b4817503586fe40b2818c6a9206140be736902ea067225c61350319cda2f92817cc2d205b309c44b8ba8a0570fa443882b7077d40a621a8433188928f63dd8a3ca04f10b4576425f84be32ba812c391109d408e4478433086a21cc43786d11bc20fa42b08c589e1718648084caf96ee32bc5a14ec38ad2171a657c84b0ec22dc2576c3e10b0f073422b43b395da006400e801b141d097e7ac825f075a0ecc55d886b195e3b0c5a88b4f0cae404c7178429086a10cc2168a43149a32f44f78b5b168e2d445a786a315522b9c1be83890b0d3b0e657825f07660e1c7618f0b18053f166708e2e9e17)))) (q (q (ReplayFast.packedGroup 6 0x2aac4a9895b12ba333c5278e2f10e219bc3d68621090f32f42168ba911362c5c56b871910c613bc2e2877317ca20c42e587ef0bda253c445848709621aec4c89028932f123c533842d08524124657899704ce284c7d08a8e94272e8444d908084cf0f9c216843310c60cc46da8aab152a2b5c58b8ba9181e254c4ae8267113632f452785c51c5e21c4328866f0ce21eec37d8f5b0d3e284a4cbc42d0852412465789971adb39b4547cba911362a3a6a6c3871c11265e2478a6707ce10b421a904910c60cc465786cd021236d40688aab16322ea44ae8053149e38bc43886510f5a18c46a68bbe891f299c8248caf132e123a65fcb3d1f422cd2135c42d08660e1465f861504d5265e2168f530852226c4cb8e6d151d265e4cb838507ce218c36686151cda2efc5f2804b1ada257452788711b0a23743b18c189b0b257452789531ac22c5c56b8a9518322556717804b070a218c3b18fc912a935b60258b1715ae2a541c283e7066236f42f28353019236146b68e2e9b0b0f9c2f28b1715ae2a5443186cd14ee21c46b6ca491486268465e8c190ec613746b64a778bca2c5c56b8a9510c6159c49d900f1eb630642e984d31acd123e533842d209232bc2478ff914ee2bd45d48b991ce62e846c28e09172d36163b984c3202219443468e2f0fca29243a28957040a325a247d049195e226c2168429091e29ec8408d8d1ce62a3a53dccaf2092299c2168433070a32fc53d826b84ce29fc6c28c0e84cf0e141f38863066225644a9895d1176259c5278e2f10e2159c6c28a95162e2efc607804b042237243b487bb04ce09ac7dc8943128a24d4455816d1fe20f126c2ce73196b38245db4a7b94f632d43288d1b949238ba65fd07717a532d61c2895714fe213c6074a7b8b8a0e1444d83e710c61bec34f8a7b12b2254c4ae8c69197a293c44588710fde1eb44188757109a32d460c4a7b870a346a496c3311259123e8248caf113610a42478d8514f632fc6c68e09151f2a3c59e4d8d86fa0e1c23c81e31679346e19883e7125b24b41a94cbf951e2caa53dc7730b8a226c36d8cad0062014c7d181e310761c14191868d0d1201ca247ccaf2092226c36d8109070a014c2478a9714f632b46c6884c891f0e1468d8caf2092226c36d810900a6299c247895d149e38bc328886307ce21c43d68631070a32fc43183e712ba293c4388fb11c5d3f2635890669f63194421684350d9a24b46a6ce6d162e0e144ad88ff004e012c2b38d8302e6074c60c89150ec623744554cbf909e2efa318c89b0db617143b985210e0a20ec418873f0b4e076c18e8323003608b2247ccaf2092226c36d810900a60e1453383e708520cc464b848f06a6081410380c7019232fc6a688df0c623e8c2ff86511c5e290c39f8757070a218c1988d61129e3ec4838902f1f9141c64268be4a05f1acc305803f09ba135426c8b0f01713f261c2884d17e93ec65d98af715722ee45d887110d6202e27d1c89b0db61f9434690709a9b0e1468d463191361b6c1f388630662237c2ff86510d1a1a2471787e500e6290c1918967197a11ec16c86f3050a20ec41b83c50eae1fbc426888b0c622fd265fc89b0db610d421488630b8a1dcc6568afb157a1cfc3d687c30fca41c465f8871179e19f40f086511492290c5e3870312a2261465e869f0e2a18d4445858d1f4532fe55e8afb11361b6c21488630f5a1f0c3f2907110e22f3c33e81e114862f1c3818cbd0bb21a7c454888b0fee40a2533d049195e299c65f8d4d07b210b443183311cda2ea420b8fb117a63f248178c0ea0eb2aac4a9907520f7172c5f250759b2e253a817c21116322a5c44a8d8b1e762fd461085cd0e12253c4f9895315562cf430d8f95177d3f2658c8a9714713ec658c8a9719c53e9e3ea887c9e9f1adc4454cbf997e35326b6c8630a0213fc686902e997f10b4214886306620eb47368ba91ada32fc5e94d6d96322a5c44a86150d163d3c7d38bbf17ca221c5fa85d30f5a1f5460782110e121da47d84a67885a10a48248863066232bc83d8a67152e2c646168ba9112a32fc1ec8cd10d1e170c3ed86fb0e0a1a7c23681e3106e2cf43f78d6d155532fe44a8a8f167a03441c28b19152e362c79d8bf51842173465f8c0f04223f22533c42d08520eb483a8db514ce2c745d58b3f1136015e0f1839f08fa0b3c212818f03161c1409b85c500ad299e1c38db51ce610b484188950db62e845438b35082a299c0f18e79210f170c3825083912a1b6c1c38db5085a420c3478a671a5a2e8a533ccd1006200cc533908583c60e7c09b50838faa373a83ac387085a10a47398db520ea225465f908197422a3c59a507191361f940f09070a0ff0c8c23d507d8b9a18da83dc42d209239b454b8b19185a2f4c6718ba8a0f302fc07750779ce62f2a83acbab167e226c5475073864620da656c5c5195941c623d88290e0941be44a8880a0db07c415a829283e707cc10b4cb199623112835c0d1023141a635d8be49f5f172c0658faea0cf19843318f5aa0cb290c4c28634a0c725bc5274a2b89b228aa830c5ed20bf333c4c3505d8e12254282dc1e30dfd36861c08da0a0b3172c5a550578a0e124c26448df8cee17fa35fc8df0d7d41563488880a0a7280c6b28fd2a0a3331c2f650499fe62d6279dcf3b0d22412281fcc691299404e0688d8299cf) (q (ReplayFast.packedGroup 6 0x25ec44b841310fe004c6948363031a2202135c58504d53cee0098f3aa1c71aa43684631895a12943184f3b91323cea870c7730049437e105833306a943761ce837a98bf317c64b50db8366041a7f8c8110e01332e3b484ab19963fc286cc3ed04260d62215c4dd0ba61a8430541a9828210ac0d450d7866228ea86ac6b9111d434e1fc80cd06b1434635d8d42a19f11e423a882d113943262e990c89fe308447f88845192143363f88e4c8e17127c385872ea19719ec43e50c98d661832863c1c11d5d4276333909d108e36c2862c43118b12a5e43086b3111d2a2e2e986a10c19004e0098a96950f199c6ff401380262a1c6f58a8aa187172c30750c18c8e425e2d487a28d8f06640cd888e8027004c54b403599c225fa018c39f03c611d200bc85d10e1005642c88728027005c00a80130062276c84b884d06fa0e1c3634033834e25da018c017002a004c0198a33004a0e743ba8030806700540098017006635e45074033806600d485fc39906c90b7e17582dea17b07dc0f7835085bf0b7c22a50bb8b0616d285cc6d90b0a16ca85bc40906cd42d625285e8a167216451850b18cba216c43950af8b9a19742f54f2387da3c8a15cc3ed06a20ae422a50ad87b20f42855c6671c5d42a615183d6a14f163c3a650a587e21152851c2a907a94036106900c89b31aec26c860aa143250c187509f911e33fc35f509d87e20344333835312b6255c6678a490bd620fc6d149c781a2271c6d94ff184221da47f8509b923a21c284cc7f711a9425e3b08a8aa12b225c43f5093930e2124667895d0bda0d543938850a1231a8c430888f0c6e10a4847c13907a135ee44b8d7aa11b12142984ffb9c620f424b8c6ab1ff50fee45a897107f529be20183ce8d8f1b1c537508b87fa0f3a844c863086a3b3a841c20b1fad420644c8880a0ef091c21f837aa0eb0a8c3d248d990c62362833cce110de330c4d9871f0bd140fe42b8da2806300c401a903ea0a306f40db83d2a07f0c94141502f9f2e246c10a500f8e161c344534ff1895632441aa884320a13f3e7e783549fbf04dc09981ad03d13f263e287a29f7307346d98fb193821b4a7d1c75101f23e227b8c4ad1ea712946284e09929e290a6c6c1c10da536162d0864c9ae706c40f4469984261a626b6c7cf0f9a01ca663c0eb06c532fe720875093ff27fc2804cb189c2138c6234cad8832106c0394c9390fe21f420c841b1925323643f887d0e7e063c6b94c4f8816103473d80730af221f2547c1550c9929ee24984ec94ef0b2c1ea4a6787a20b241eb4a2b85ca07d41484a1384521cfa4ddc3f106fe08444d0c9f712ae1cb44aac84506a124b60d881e4922b155c25748ffa07e1caa46ec70d06662542318c20b189d17961fb87bb10e115563868333136513ee01f88ab090d13561a98cc70bd5123e1d28d4a890f163c135c1a71889099e064833506a5046678d8c8c81731cdc39c857c80af299c1f3886b086610d42149049066232bc1d6848f083e226c02b80b91cda2a5454b8b1915ae2c5c607821104ce32fc30d861703c60e7c5578bbf17a611f42558769059e0c74212818b025a03d408181010232074c4f989530afe32c439742679cda303c1f38863066241d413540b9875a21ac20f889b085239b454b8b1901722cf430d861703c60e7c5578bd308fa0b3c18e8425031e062c09680f50206040408c8a431c5e19745fa81d30b7a1b0465041d380360074021411997a62f942e58bbf1ac2183c26e8c1881732c5c54a83e7085a10d443183310d9a0e1405c80d11556254c4ad895d12ce333c47f8a4f1c5e21c432e866f0ce21eb42438bbf0096360c08c81d31226245448188ab016a3f7a05cc385162e2b5c54a83e7086610d443183310d9a2f4c30a8bbf17ca012c1338a491486255c4d08d6512ce32f464b85e506a636f410380c7019224b45fa86770c06126c05c84fb1a1a40a47ad8f71115215542ea8715127d02e626a84d90171099e0258385162e2b5c54a83e7085a10cc21a8863066238bc438856704ce254c4ad89671ac232f447f86311b06046c06680c911ba174c49686b3129e182c3898a2b111523762b386731276277c15b8903016a0f12318c17303a6244c48a88d513761aec26c8ec70ce5099e43183e710e238bc1c2833106a636f40648a7680af18c48248caf075a299c435848f083e226c36d842904ce015c65f42678c620eb4533886b091e107c8248caf04ce29ea318d049195e0eb4533886b091e107c44d86db085218c47368057167918c68248caf075a299c435848f083e226c36d83e7085a10cc21a83310d9a042402988dd1b6a03445558ad7162e254c4ad895d1ac223fc5278e2f0c6219443388bbf1b0607040e986ff12261a7c46a8be509b2097a46ed049195e0eb4533886b091e107c44d86db0212014c1c283e7066239b45e98cad177e237452489571aca325c1a98207018e03244aa49978d6e350a4aac8df17ea2a545f2892d8ba640ba46ecbd3125a254c6b0886307ce21c41d6886b083e226c36d810900a62f4c6568bbf00962c5c56b8a95070a1b345f28c190ec623744aa492d9c5e0f9c3288385125918c61f3904910c632bc71788710ca21eb4318448f94ce0f9c8248863066232bc2478997151e36d45099075181d2a3e21684291ad9284e2ef83e710c60cc40848db501a2) (ReplayFast.packedGroup 6 0x2960448087010a01a473683b28147389c57c8dbb1a662c32035cb150152029c8978897107501a68a88b1923362ba4034838d15e901a66dd8b0d00d6088c71e806880d701ac7138af91b762c344bd84b71c2501ae58c915123362ba41c88ae506fa02940518101229901a68a8837d1b762c34034806b06c21cfc209912f209e1fa28cdd15106fa389c57c8dbb161a029c05182290eee0a0a709d1911b762c347138af91c261cf28ccc01f044639d28cbc6670b96455a6e0c1c71b8142562099094a32b330c6ff5193947e0f3a8c8d12f1629413e6dd8b0d0f5a1f2c82751458c22328c69040ef803e03ba897cdbb161a1eb43ea904f924e2c727acc02102bd249e58a8b2100ce2c2458c892715fa2c043338dbb161a02a40518e5522ee44bc52484d10c3a270c3b98f590a3932ae42e83e72135249e58c8087010a022465583b3124e36d45724e378c06413c2ff4cc58d5a350a493ccc5124e36ec5868e37043a25ec06f9145109d38de49383a1124e36ec58680a7014638dc1414cab924e36ec5868229195638fe07583a706c932ae6dd8b0d1c7e32aa8c7c39906c138fe0338dbb161a413c6dd8b0d124e08a43a08e378eea2c52662cdbb161a12f44938e370eee1d0471f861915ca36d4662518d87ce21c2588c3a306c1249e574892716221d8458c4c438e0e310a8c5c1ff045d462630c85fea30f03ac3015185854a1e928c1c3a70c3203ac778518188ae1174170830ea2ff263431a517d8ffa3ac41759170a2f7389444651798cce39528bbc6a90b96199c3058ebf1ca945d615d82c108b945ce2b385610db145c6383874ea13b0e0484e516f8f5e1c246e4872d07b208141b0516d83fa08ba8b5c38d1ce545a652b8d651f75459e3e28884a2cb0a0c14081fd0465457e3e2887c8db70bb4622406796321b6c0338afd22ca44ba6d6c5d30d6636a236dcdad00ce2bf436d861522bd459630b8e0b15c9458e44781a30c1945861fa8da78ce221ca033c0671b4e186c8afcaf91c4f389c58c515d8cde129c2f44da7a25e2c6262bc49b0bdd019e0338b208133419c258406781322c0405480a522ba019c380869f0db6172c52b89c31aca183430584d10b962b942ef80a901462c64310884f1096043c3ab8c570bd9019e0338b1d10ae457457280a7014a194458c809914aa3384705884f1b4e21ca04cc5df22ba1b6c3108b19162a019c58e885715ca029c0528e0b109e212c57a837d0eae11f474784290131457658c8ae5109e0e3c6d6515b81f21af43064fe98b263fa267ccd61197a33e28acca571115455e52b8a55138633846bb85e8a2ab21741f088709beb03c41b340679bea019a702c5490c8d019e0338b150faa38128a9c76510a145464278b1880cf21f433d8066a29f07143694d39912e34e28a6c0dd0259452e3e28dcea29305741ea51478f5e1cb28a2c0a501460df4080812ca02b40542d95143936e16ca8a0ca0514b2395a89fc5cb1c8944f61ec8358806b00d422b513b82ba193289ccc9d1119310e33384ab1b3e1cac41f8c42a26f23ec063811ca26b0cc41c28a3aa267174c79b8a96867722c419d513189361cf26bbc49b1aee21ba897cb11109602a405180890eae1d7c53d8af8a25b03ac2ff512b8e5e21141aa4a7b8a4229ec29151298872449c0bf8c4ca24f0e5c1b15125864a20ca891c409079d3d8e61f8f62a24317ac1a1884ea23f0a943d4511786ca0d840c59116a23b0d8488dc405080e01ca88cc36506c21cfc3a0818b0af2445e16b80729fa30f441eb818f059201ca7d1cc951ac23f4430586110ff6210c2ea85d71f453f4664a8d611fa144564c58a5aa22715ec0c780728bb717642ed5111931a218431a907d111e16340cf80af02d20bbc46785f5188a24244568fdd028a0cdc4d9510fa2161a4473c8d29221b102c43f4f318c7a18d40cf816d1e61442e440887d081a34a2884c7d108362202883c6030e760d9a882c9f712ae255439751038b8a185437d4ddf8f72377a4b9c3e707ee10dc4b988c8a203343c36886d30b5e05c462c4f4590ca3d1287fc897064a20ea87ec88d19fe1b1c1718c44a1f7171444d87048e6700bc0168732a1f3019451187bc9b0b361432450f781a636ac4e08df8935b14cc4d68908a1eb2b9400d801d003227c26d5c1cb0cd21b4a649c5131b111db62558daa8907120c3b640138026324a627c013189d04660098118995b004c65641d38026074a673c01319cd35b60098d6c9f5b004c7d64ab180262ac2646c013191939fe0098e7e9fc7004c7f14fb380263eca78bc0131e2d36460098d909e23004c7884f1d80263c72046c01301192b1e0098ac69e1f004c7874a79802629e2045c0130115010e0098042811f004c047404580260112023c013008d341e0098d069cf7004c73d47e580261f9273cc0131cf134ee0098d3a9dbb004c76e4e75802639d26ccc0131b311fae00987ea9a53004c6944ce38026338a51cc013147133460098cd09b17004c6c54a1580262852642c013190901ce009807298b7004c62d47d180261f4262ec01318b943ce43086b3111543c62b5854aa1df06040af50ed855e0b62875c68b1b9d16162c28024a1d30b1c15350e78826062444045858826225c2c287dd10fd161644b84131102004c2c283a312f6225c209887f1a521f540c6822f06cd43960c481e68b0b))) (q (q (ReplayFast.packedGroup 6 0x482643e920920dd48ee00c801d143d48e62d481bd0606006a91bc91f119948d62a491c2a467061c0f250bb8032006c01240ff815a03fa281c4ff2176140a918c073245f13142fd522d99c23aaa915c2cd065148a630b91cd0bfd489e1118364a44b2abc09a51b38d8646ca911c803063620d268fcd1f0da948862e58e0ea1331fe484c521f8fe21c3c580521d81ce0d8a71cc8570cce4874439884f0d52112c2298e391a41487633388570d52290c5268cbd13de213c690844f0da5486e32e863a865b0254049807302c2151c90c832d0fc60b6290cc82d103e0b6290bc411081e01ca87ec6490c8e05542a08072a0770fc442b89811492295c85284571e12368c15d90fd02e640ea76dc40b1db524b6382892d0df5485643f887d0d2632b2909c3c707860cdc19c83eb07d23142908c7f114a233aa907c68d1db9483610d8360a417220443e92098fb632b2676ca530e0e33b2903c2a1003548161228780a40720ac37f520187aa06d40b051ff8886006a8fec40107fe01ca8fdc88523f310348fbc40b00e547d6440887d081a339a8f9c52918b13c566738f14a21f22548874c7d8e1237243d78c7ca3e32d341c68b9aa3df1acc72251ed96e22f345aa8b3723062ee28f5c8011006006265cc7a30f520bf44008f84954718945518cb8a3d347a45a98761181147a63ac876716a9479e608876716b9444e601865317e9019e03391129fa3019c7e8511d80ce4472887c067221d442e033910aa233019c88c4f3b80ce3cea009c0670025313e0338c4e8233019c08c4cad80ce32b2673c06719cd00de03380369adb019c6b64fad80ce3eb2558c067156132360338c8c9cff019c73f4fe380ce3f8a78bc0671e2d36460338d909e23019c7884f1d80ce3c72787c0671e1d006e033801a8033019c00c401d80ce007273dc0671cf51f9603387e49cf3019c73c4d3b80ce34ea76ec0671db939860338e609b33019c6cc47eb80ce1faa694c0671a51338e0338ce29473019c51c4cd180ce33426c5c0671b1528560338a14990b019c642405380ce014a02ac06700a901ce033807298b7019c62d47d180ce1f4262ec06718b9479616083faa3c71c1c3ac872aa3c3019c341867f00e5477e0c38cc6a3b30e6c07591d88277233409d85f4a28f1c248a3423385a608ca8eec38104cd252e033801d1295476e45488ab06662bd288bc0670452284c3a08579222d446e033911aa3b3019c66383650232475e169818f084547563338e58a3a7019c3e887a49fe3203c7f84f8580ce00747c251d180ce32b43ea8e849dc706f477151cf8bfe180c30a84c8a39b019c344868d00e5472e4488c9d22e1472633f864ca38f471c618885b17f1471e42b886117ed471661488571855470e3d487a305fa0a9a8e0c0670036006400e89d6a37f0bec15351bd80ce1a143438cad1f594426033910910f946ee0c68362a373019c3ea8e85191946de03384c320221cf43a08aa70af60b540394e419c8218428dac0230a8a0aa28d9c0670a8201cc33e91b1829e19228d7c021020d3c360d98f0ca35b06140f251ab837a46928d4c65d1ca9469e3848dc90f5e39643fc872d1bbe05e415e88b51156278c62286af0d7219ca8d2c1b50c91468e0aa83d4a3431d645b8519f8ef22dd28cec7f116e536ee3bc8dbaa33718542e286fca3231de441d518d864611fa8a8c067106620c419185c31cf23344443514d9492270c6ff512f8f5a16b441850158cce1aa463085cb10ae295c52a8a5b1386359467089ef1bfe37e43058e5510e6438c256817509c61eec80a4ec38b2e3b0a711c8571c4543a61628326a1b702ec0a2507791b235bc8aa4f8d89563e32827c9b314aa224a710c8591c423962826c5a5010d411e0fc8292a0571af444781a30c253f5626e87f11cc53f2e8aa8fb39ade059a6ceccbd130a223c445863505de16346ce4faf89563e4626e8f8d8eb6398a7c4c56d0a993da62e58f339c1221ba791c06d0d393c36061815e83a7019c00c81d28f231e445e4865d17d53b5e2e7820b18a538f6210864f0c8e060c2bb869c9c4f07347d88db09c27062c2134df380a20a0a6ddc05105013466180808580ce02124b9c3f112e5015e19e805698871d6c6214009867a002256cc78315b11a663d98698900f019c0bf8072900b201404a880692e70fe44b94cb181a23eba02bc24d00ad2c864318f328c6300b43184b1d807e32c258cc85d20552c563e18ed6961b217c7b44b09807a3e22580c75f1c892bf604e904695f32a247c8416790c6059a57ac37f1e452ba642e8fca95cb21a48264aa190ca3e32530c5a91e1928f63878df293cb21748c649978eba28f2135c0a104d525ee4308996890f00fc2434927873a41da48ac485122907ee15b81fa92030be47ea47e983fe43a22ccc51f0b32148a054c0670036006400e89e4814b019c00d8019003a28ca051c0c321b5022606f80c4810f019c68c408580363eca034c9011391019e0448087010a01a41d980671af22c62035c4031101019e58c8e2715f236ec58680a515d21ddc0338afd2322028a033cdbb161a389c57c80a515d21ddc57a806700d62c72053c20509361d12033c9270f5a019c58486671b762c347138af90eee0224043808500d20ecc55080a9014e29844278b01162a172c41a87ef1642395c42b86a914ae327c4e183430bd5) (ReplayFast.packedGroup 6 0x192a8ced19d16e13f566078c21185a2efc5f28c190f5e3f52985cc1318622fa45e18cc1183a398e26e8e62a6130e5c53153078852126c3ab92aca60b02543645303a54a17fa980d267254a237a97ec6e30dca20da196c32d02cd397e72f8c22a5f74a64973c50f0ae2171a954c40311091bb6376842125ce4aa2968cbe50fe244fa95aca55111d4aa615586ed256a4b5c21092b708521d5c21c92a90c8e4bdc00e9254a5534b5c24d875725a21a7c97b801d003202944a584cb0ef24aa41c68f84a5a3108432352b588861bb2954d2d725a2213495446ed88424adc97886ed25f6111c95a8a930c8e16a497e92ff8eae3cfa97ec89725ea117c44352fb88424adc214875725b24ad454992f70c8d2a4e00e80191526133297cc33109ba488297bc69f0d824a744478a5519c2212c5e98c0f184230b48ea8c02a5eb225c41b4e75a1de2212376c09108421bb432382f50606025497887571cea3cfa979d2f310c6217c5c652f3972a219c6124e75906e225436446ed88420aac32686470dda10fc73a52a581824b3273ac091012a108432692f30a2a144c32392f1113e1b24382817d03ca057c78680c106da04ca376c09125e6145428982f506064bc424d88370ef210fc3ab842925a64b6495588a1254a1bb4102884d06fa4bd409a8a63018239d297ac0c3020e4b3409b4add95ba30c2979c4cb099e008454952f18a1e15c4267450780de01c421142ff8a0e124c26542ab85fe0aac8d591fea5df27dc39552ed843e0b6217fc2ab2356006c17d808705fe1ce410152e393ee1cba196cf731f990bfe96e809105fe008c00f926702be4b3403792cb09910bfe1558023065a4b8c39c82ff0036056c0de864b1cca150415284c70f4a1dcc40442ff85fe4bae14f8202a5c70cb4155842125c606f48ff52e9959e30a2973c88507921932972d2db18254b8e325815b23fd4b5e94392d6a5b72d7c8b58bac865b0aac96d8739065a399496e801b037a4b748d2801aa5c32aec4318b92a5bf4a3c44752dd86060bec3d2432d865a4b7c0de92dca5bf192c0a792dd8036021c17d8202a5b7008c266842100de0cb296ccabb25af49ec61852d5913620da969cd37185d4a96733869f0eae4a9439789f3197a223c5af8bad22d630ba952d2a518254b464f98cbd111e4ae64268c2e865b0cb495bc1bd036a192a196c01f256d0aae19692b90556144c049801f1b0a4b342ff52cfa58203b410f8072a59b05fc0af42ab81260cb404a801f259a1ce496785a10b521e8c15552cf9e02024c04a801f055736140af806d05560dd2966c093065a008c00f84c900de057c6c252cb8a2617fa95dc3311a914ae6011875725764ae429c84c725931dcc79f52c7826604d40c280f2a58b1c3c3a752c397a2172c5f152b98eae4ae479f52c1a42e4afe1cb8360a57b2e0c2e58b80a573024c19692bb0046007c3b992b9098d49fe93f8bcaa5770cb40498421003e008c26692b980de4ade0af864ca56b1084326432d9b0a0f34196873906e94ace73392aea563137451e52af8e5e2b645b9821116ad0cb66c283c9110a10a424d8757065a168488f92ada53a212c69b52a99842303c56c8c2ca4f7215c42f8c2288cf119c23288368b2f0e94663432da4f636141e4888502aa0f34011801f0852126c3ab86470a72151c2d18597099201cc289877925521bec44d832d043e4aae9559296a55301cc24d8885085210e44508837059a4a7469b92a925574a9c69b52a99ba6447269bcc21181e306461690cd1a6e2b62952ce67254a212c38dc71b18414a9e7948854a54b223452b89f725471cbc950c84b181d4a7e5bc8d7917554a764258c2ea5370c9c94cc8a1106d4a5e6178b5f18263e845bd529586c20d9c1cd80f0a52730c45f386a918094a069408bdca5232ff43548bdea51f30ac5f186a918014a3642f92109ccf399c605870f18114a269468be8a50f215c42c8c24a4f749ec39c92890b424a1c3265289a4f61ce4944528d980e2a1c5eb52898c924a1e1e6837586ea080a93dc0231b0a4a2429c86450b2e132428992870df61bf4235927aa50f36141e492890a8e2214214849b0eae30a45678c2b17c630043549286a5172f943548c02a51336141e488850936447c3238c2908521a7c3ab8acf250f30ac60f8c0d238a1c244478d370e554a16442887d0806228a941c66718014a063548bfaa4ff199c5fd527d86c20d9c1d380f0a4f719241e48885113d49e62068072a35b19dc88186150b8a226c46f91ad0df949de03985411e1d468e88d91a2a4eb13742e584f9134a261a939c06f00e2109282ac75910a128e644c9055147134261c48d08a4e308ec937c7f50e9d48ee00d923aa10f226c843526d863249ae21f847c9daf32447f685f11dae17a2934ca15082a1a1c33d8a370872056c23b847b073e079a933cd851cca1932932c6811fc621f43e58ce70302062c6c2864d1cca180a931c8011006074a930c83710620bc41628775064d15a6259851d0ad2126292fc073242e48726bec5c51af949763ba9116a4b7014430d8136a4b30ce44a75257844a0da27a5c13d1e95495600c8024a4a70f9c4f29063078149461cf837aa49f180c09085faa49b1b9436f85faa4970c6413c524982060dea923c5490f4549161f88456a4870e84557812ea4830bd441b523f830a079a91ec5250931)) (q (ReplayFast.packedGroup 6 0x3992920c9f721eb2b647c14375982e1fc460f436b8d8216aa155d2a7262d04661b5811905560dd499350a38886428a1bac4950f524b7461f83cd0c9e06f41ba411982324bfa1bbd2e913f61cac950411986d61254155811906ee47842f98119260a0dda2f9c29d0f510dde2f982ab02322854343867b0aee133c28a851325e20dac24984950ca2362c2058443004211140f4801d0eae21fc40a836d06ee16ac09a869f01e20d8c4258bd317ca2ea46018b771f722cf22f9c2ab06d6125424d87570be6193c1e68c5521e946fe2d5801ca1eb10a495646df840a4a522f9c36b25e204640de85f325ba30fc400801c8be706f4214875725ae4bdc36f801c86d704642bb875706d63cfc233c7750ef213221b5c36b24821df4261878086d70aac21c811924821a0415585f92556130c33b91e10d0617cc3ab88a1237e2abc214844503d20dac991829d08ce1ea43d2854723d6029487a8e0b144d4c7e8669290a37f025497391bea5570aac21c81190aee1324287924123c21a042fc86770556126c3ab88a1237e4c7c214844525560a7423387a90f4a151c8f580a51f0a27848b58a26a63f478488d8a93058e087c99983d4a48304643ab8eb1191146f614c80249dff4b7414e87a50f52151c4044d4d879a193a530c1b903a51bb650a840b1fc50aae08c924125ba0aac01186ed14c206f400e42ab82323bfc33b82aa992716a436445f38be6324a155d24105561ce408c91bd098617e43ab931f1a9a4d0e3ba8f3ea683395c5c1531f86da0d928dec7390aee1d5c6c487770ee64c7c9608463114646f2831c85d267a418c7175335972238bc5bb51bda37a1a72376c0210a921bb2920c2ab24824c9e25b9326a65319f40394c3398662f528d2c9c323494b265e98b9118422f9460c8b770b9637fc387833120bd495692a8873185a2de46da8b3ea4ab290c65e884b111a30ba231c18d08c5490677f9329055535366578b91168a2d846a68b7e9dff0aac08c87571d634b246c44a2f84060232231c18f06cd0dd62d4801c85570aac08c83750c7e4cd40de846323c219dc0de846714c21b22231cc890046298400e4375855604642bb9057145e144c28a850f1d6219dc34185f90d02478425a837508c6024c048933f10123ef2231c89d08c60c0c2238467004a00642a3877d0c9e0c7c1ce8f0d02663a7423f8ef385921ea2233c29b1dfe006a231d2dd24a90dd68f086810cee1de4231880310020dd422091c100364c246574375a4824cfc14d8375043e32bc5c48b7d172245ac5a244639de63ef499f9241087e41cc23391c108c60d8c657533f837206d4062808aa0c7418c1df533d87ce0f845b152559de63ef492a5339971224bc5d05307a42e0d8a155c11905564c163409306a483111c45091bf86064902517c5771eca28bc26450e1995e212c5c842ab823210849788c8900420aac870864f037a28548df801d088e16a497f92b786464bd28dfc67b037a4c1272dc5cb1cb527ee4fd8ccf234b212c5e98dff17c9438608c8c8925e210a43ab92d921c206f48d292f70039469696c86df8eae1b7c802c84b18591b7e17a8303012a06f434f865108521b2436f883725d221bc8028c2aa1c30464758c421191228be01086ed8c9e0aae0c181b502bd04663ab82ab0dda0464517873925ba3ac425e91ab21c24cb49a050e1a5ba31bc87e8649011e0a741e487a505b220644044eb18dda28bc96e811905561d5c75881bd265a438425b932ea1c33ac40de86ed25ba0aac3ab93210f4616a47b1c01d13ad3ac63768a2f02320aac7028c6f1ec52a4e88d8366945f28bc8d5811915264ce499686ed05561d5c75884b5265d3ac67b2864d079a1ea2549d1ab02321bb41558e0518de02340478757267d28be08c86ed0556108495b913b0c8e28bc3d185a9003a1d5c9974a2f860630fc04641199526438425e82ab23561bb496e8739098a0464530875713af00649974119a5ba10a432486471e0204e40af854713ae01b40c091bf110a1e9451787ef10ba111c50f811907664aec4b48a551d6143863768a9325ba0aac8d281bd14c2007400c90e1266d46963768a9325ba0aac70293370ee646940128f019e02006299bd321266e131a7b1c64721c24c82549d33905561bb454991ab26764cf400c8d850b524a949658f62a67b4ce415586ed152646ac3ab933d096a4d06047933f9096252a99ecf650c9a057c03691c29ec73d8c3d1533b8c8e19247b292a525954ce696e86ec9527108495b9335152629843234a9388422a4c326533780e2470a99ac3030f454cce0ae932ea6633274866532f9096289a996c0190b4244ea995cc6f261a191a994c4c3264f10a43ab9322a64b10a49914119872e04641b04ca998422efc60c8b5b17ca2cf438787f109ba32a2684cc2f17862dec60e8d0916811bb637684290eae4b24991c84b262d4c862b58495098d4c7e4259049a0922dda98ed21706cd4c6e5c88b7706620f0298cc2d900e54c5e6178c21177e2f9460c90cd09ba327451e531586620f6c1e04f3797a62e446108be518322ddc19885cb0e1e3cdc8665313975a2dec6bc8c2ea62341245ba43ab825e0eaa376c6ed24ce0f244429306a5c74b8c52b530f914220dc3bd530d9cca125404746ed8dda46ac983888524ce21f495284630b62144c7b286470dca4c142235303a606) (ReplayFast.packedGroup 6 0x275c9738a1125823e143d2930121c21b243244a11942222849ae49d7a182275c44d92c11f0a1e9498090e10c924b6c83982c906461bac23d52db854e4c2c18e92fd0bfd3e1640191eb00363e141d98e6d144d275e8608a110f4a4c0487086490dc617fc96d89d68dc71b94371935ca1c34d8478b829725ed3ffe0a986489423200c8f580a500363e144a58fff1421056606192072182131497f87750e721d5c99b92e702b24b048704159a66e017c3ba87730eae22849ae87ef1032056498c9340a6bb49843d2415980be1fbc3d081592683192434f929d1be2295c6b28a0310962efc60c8fd317c9056620f818102b23c5c045935d01d64a746f88a5d117e212c5c88b5b185a300c5d48fcd167937c66f888d917264d045c353378d86192474481ab102a205c380520781864bfc3b99321266e1e8c3d4880100be481a98cce89029e1e8498c537986fa2134613537781d217fa9bac0e9245143062a390c0a6e70a5c18a82d8a12f151c84b5371970e1aa45c1536f96f60e0c5d6536d859e10929b5c5470d82191a517c7a51a3228bc404536997322eac5cf8a8717354d9e0cf814685270f141e082e70525470642e91c0a6cb159c87c536387e22df28edd1db1889235e0c088d6a6c301b40a9808d054d4c8e5ed866717894c2623b847b07523a7297dd237042902fe05f8042a5d3199c5fe52dba3a6150498087a5052e4c2a8e9c7a305fa1ea26e9c247060935ce10c820295bb02444044ab782b2022a539cc4113c9030e06192fe8b6308941b0412f8b463992061c119156e4c8c09784670ef201bc2b584cb2696193496d888519c62b840618a731ced04be097877f0a262adc991915f1b16221440a92fb097e16c4656818b083a0b248e94ab7825e04643ab8ab715ba15dc64485f923c24ba4233832321c2485c6b98815072e11da6b9d0e11f7a4c2256ecab7025e1d5c6b9805f0a8210847b284670a262b7440c87a126be43846e985fea6bf076c87d4dd381da039490b807325da022a56ec12f1ae6017c7b285130a82119c21087571d1219242ff86c321c203b40728adc9ae704bc6e984670ef201bc038856b1ae64d2a931cf9d077d47061f383c49ba704bc08c87572382200c8f588011a32498c00d8dd3144d4cee1be837aa38304bc3bf850f0a262adc97d84bf0f4a17fc96d854726024c2c14b82c5058e470496a92c1195d4c0690387a4a5f710843d14ab7825e1d5c55b8577191217e48f092e90992119c287930125f64cec32187a1268a4d74045810501894d7610f820306de0d9299dd33b0116056432793518376031299dc29b0f514bee45092faa603228497d880126754bee54d8836956f04bc55b84670ef201bc038856b09964d2c32692db00be2b8400f91eb0f4e0a9c2ff809506364bf497d451580be15040488e890c9206ec36180c50a2a4a6a744c14f02b22b7628a8072956f04bc3bf85130eae3a2425f85ff25b62b7455b87ef0f4220549a886c3268a039456380ed260201ca9a8c4bf0eae19249a988070182022c9a29301843e080c11b884b1722303c60c8c2f175245c464e88d89be32eb45cd8b9f25c237c255bc757156e1b0c9809345995e4a9c5c84add825e1dfc2898e890bfe4b6c2a384bf0eae2b7499dc80323d63e144a58dd701492b763d29301240e4c2c14b8adca61701cc15380e301194c0607680e500e63ef4519ca3313b6375c51352db8c8e351c3264e89899a108403780710c8e35ce3268ae1003e470a56ec0191f0a252c1d98fa113c12ade324933b100e030428acfbd01150ab65f08bff26663482097c2ad2646373c156932326a22adc28987790a2a04643ab93231d12108432684cd00de2b84060801f036e3c3434f8add0d920254125837b06fa362c4428d7307b2212c0978b9118062ea459e8167255b3dcc2c34e89a4ce16c46a3c1b725492b766178c13172a32bc69c92da956f0ab4991935102323d9426484cb0c9a01bc4428ce315c23c3473b80c114e71dfc1cc90bf04e20dea156c1190eae4ab453982ad0a26143c3bc849b0d861b0455b869f25e62b746078c21185a306456c87f11a8d2b7697486c326024ba436186c11cca1334326807100de2b8478692a525ee007c1178add11360c7441b8d191ba7374c1bd4add8a0e21341be83691e512ade91d8add18d2292c6188c25185e304c94b92e51b920e5c44d831d1d110ab69568a7325d20464264806f00e21b0473286c309361d5c3bf864d15c23c3497b801f124e0c6c12382ad060a1fbc9a6930a94e74ab408c875726b2144c287877909364d7425f929d156e29cc87091d922592ade6e98b91268a0e5c6574a73a1c229cc5638ab706f607f41b285f901da2b84933535d99121334210864d00de01c45708f0d036e007c36480950b52092c94d837b26b70e5c870535989361d5c9abd29d1fab212c7ea52ada69e4d2c3bc92ad11364ba49a95355982630946188add18823962956d34b1c7a12fc3ab90e1242e0e5c95685f906c54d4e289850f0df54d4632392ad08414c0e32586fd03564c0a955cb89085a2e828d6d12d0c8e4aac8d6534f89361d5c94e934d90964d129a5cf6509924d262bb8646a68f2e4c2168baaa68b2e445d4842d25a54cce5c6842d17494c9e1088b78a6471a046445305863a20da97bc01902bd4ba633b8c88a55b191c99d92ab8126))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc1698a2e915f06cc11a80c321fa0a74324815b0c8e151c08c8757079e31bc1ff82d306de3c74789801a899727d467e436fa54e289a11ad2ff261e07b41b780c3036604643ab91bd0d3e3ea4326805f046a376c1268779099622146718c4f079620544169159003615fc8b5884b15ae2c5c6108ba918324c5c42f842f086222bc908516b985e4dbc426515984860c126edc235018646f41b781b30eae221434f849b07b2100c94e92a716ee30845ad8c0f22b2306211ad2ff06de126c3ab82350ef24d5a247c84b1a1108d61b781b3018646f47d4864d02aa017c9878e670232126c3ab877f046a0f3c7568a3f0532376c03986c1097e4b94950916b2482212c5248c21180647545e9423589360f6411a8249891e4a9c6108dd7185908d67d4864d07b2055402f849b07fe08d403984bf252e1b0412452979cce4b94950916b1096375c61051bda5fe030c987836f036604643ab934b0c8e4cac3bc852505320f3c20583ff252e4a9c5bb8c21185a2ea46078c190fe231fa684cc21185a375c607436f818606cc24d87570e724c3c00f92ff0eea1dcc55791bd221e2214205840d1e2e4c8432683cb040618741b78379258e34244258ca8a37b1ce498792ff0eea1dcc06181b302321d5c8de8fa90c9a017c9c48299079e0b3c1ff82490b3616a43609298a713055478b93858d3e4cee98c929ca37b4b5c0f683ad0c8e4cac2928e6505620a648de857f079e08dc1ff92a715ae2c5c6108c2f1752306498b870f086210bc67587f10106280449e8a1705221e6a995c6470c9215ac993c15500e54c3e06181190eae4cac7d4930da2764bae51391c910994b9e89d8024a393010c022933aa37b0a64101515984223fe43f8885f220a4562138c271060945ae9938b5c9d4b226c6504dd5942e1e5a4f8c29900e50bce15283d68367030c08c82f3036615dc2fc91e104e7446c7528a928367030c17981b30a2617dc1398f65227627c26c4c3fd0b2d27c63ab877f13e2086c99749f1a17e1dfa14fcba10f5e2e92139c739098a2a4a0d9c9f105e617fc07280ed018604643ab916b0ad6191c56380c305e61d5c08c8d3f225a17fc07680e513e236248b5856b0c8e472474e84bf00aa1dfc02f85711baa086c14f85a9036609cc4f3836104ee4c3a139c77f07fa0d74987827306f545ae88d8073079e37d614c932e9bab46f4262916a93e30bcc06181190bfe37d4072912d25d627c47b2877f00aa4d2c02f86c1053e02341cc92e6853f086c00d829f04860c6c1e7835d04f127c62ff92eb01ca03b48968757097e1de488d8073079e0a6451389f11baa276a975cdf501ca03b48dec77b097e45ae88d8073237a0f3a6fac0e501da36263ab8739098a447488d807306fa0f3c14c884d144d0bce061811905e615dc6448d8922361dcc1e8815d270928ce1b3812b06c10bfe3338bce85e728cc06192f109960464986875705fe4bfc3bc82f29baf2b646208dc8891f303c5a98dd717410bce69f849b22761334997911f00e201bc8b5848f1a7e447c97588a109364a8489d82f31bea4a52179c01b1bb63c4c17988369beb0f6488f929d012a4a6c3f78df5185a2d7460d8bab071a41526fad2411bea295c5ff8e5717c14bae049809110164a6a972d2a10e5e212c4fd8bd3185a199c6014df5a48229246e442ff9466133403880c31a7e132c08c930d2276126c3ab82ff0ef237d4975916ba5ae399c102822f03fe0f3c1ec83fd25424b9439789f318d232f452586470d3e222c8b587f11b92306a8b5cc21174a45ac5ab52eb8186046498692eb22761d5c32386c104924cba972d2e5185d37d688f932e85ff030c08c930d25d628cc17f92f122761df4012911f043620141b58df4a5d7056c361864a9beb376c12190ba9bb74bac00d4a338e72030c08c930d22761d5c97f87730eea131c037848f1bb644ec88f8a328493006c14f82490405123e1fe848f1be94e1e88f808f10131e8c8e98808a70b1ce4260911b15260f3c1e891bd100d4c362b5842122361ce41e783d115260574403829d05324c329c1cfdb17bd06ce0d981069597025456553819116295c4e185eca6fb024c95252e998821caa941c15917993ac65e89283185105669748c1a81871d5c061815926fa1a04758537d82b215dc32880c30e721d5c97f87730eea36242fc867710964df45c8537f99d630829becc03185e30b4657931d17523f9c7d9cfb3125d4d8e55d8872a6c324bc6b788d8a6872aec9a0c873267a2d846d18b7ca4c74cf49b18b6082b3498c0618159110a4d046f48c2f0eae309c6c58f84a4c7030c0ac8757268621f4442934107b21ce43ab87811b16205456087a50ad64c8414282c9195a3c5c0c086490d3e4a9c5c88c2f16ee2ea4431842d0662498c0b353418eee13043b98cad2621056606192ff02b24d043ab87390ee61dd4262936126f637a497b537b985e2d7c7a88b7aa6c34b04903d20725394d7630b912ca683030c97f877302b21d5c9908ddba53a376c98ccf7f109630845df8bd317ca4c2e3f8870f227d4bde5c88b5b262e015c5bb52db911e4b6c99952e7810a074c1bd52db8fe22842903c84b1f0b2e447c29316a1c32e4c5c3866717013e162168ba894232e2c2168ba2836706ec0d949d7a51630ba0d9c1b30c95056606192072182131497f87750ee61ce408c875702b2) (q (ReplayFast.packedGroup 6 0x108436f8e3d0cfa01cc2f984cf0ca2046424d87570ef20eac8fe8323113611dc1cb900513f64acc95043ab836600942bb80c30842133436f8e3d0cfa01cc2f980210232126c3ab83ab22360f3c1639294875740144258d09062f2ea41f88b7681871d5c79f81b3004a2c5433d8317018612dc30e85770e72008c24a8a1500421a1c36f864f02be024c0488e7503563c3408c8775155e092c1bd8ea101e60eaa750ccad252939d66c58cd10f02202418f90ec9cb741fc0394ca9a29a24ba61fc87320092c563ab8f3f062e030c24a86df0c9e0084012818302be06ac0d9857700e612dc01187390ca204643ab8ca9162a30fc62a87ef10320b2423d9005109637d66178b9126c22ea2654c64f0306057c0d580910aee1a74039865109364bcc157920711360c8c23e82d906fa485c42892c8862f0c5c97f436b8de611ea18bc73903661b7c01285770ee64c8426380210926193c0c1815b00e60dac18b840b1fc620ac40a824924310dae39c911b25290c5e0d98773264200942bb86df098e193c0c180730be61dd439c86510232126c3ab900519520c5c3f78df506d63dfa6facbe51e5241c21b5c36b1402330c9538dff17a50dae7c18e1b10962efa18bd2d7036600942bb86df0c9e060c34e807302b6124c32881190eae0c5c1b5801d052a0c1416c823707b221cc5248a03254e30649bf8c2e86d716f41b54317905e0c5c8df4ca98aee1a7403987730eea126c3ab889b064647f423d847703c60df495c88551951119e3838d5283671d5c0d98f3e86df43d42f94249852a46fa0d9c0250d02396c33b91e10bf2194424d87571bea06cc25a877f1faa125461f8c550be61fbc16390bf1cea212c4eb41b39bea00943408e5b23c215dc08c849b0eae030c0d984671d42299c0ae836f05320f3c1ec82489d43478414e91bc9beb00943408e5b0cee478436f86510232126c3ab8df5092a12d4327877f1d423f567ea93549d430c8c62a8ac105924c226fac02523c215dc08c8757018647f41e883cf02ba37d2118d1fd053a3a8411890ee9cb7009434091e10aee194408c87570e72130c3ba84bd018606cc72d90ef237a4b5c80283cf07b221cc5248a03254e30646178be5177e4ac461051bda3c21ea487ac64314cd43be19191fd05b1396e25e91e10aee1d5c14c8fd102ba4baa720d1fd07a5374e70d84dd1c811b7e97f802521ea1a1c50a91bd21de374c32085770ca20464010849b0eae47547338a6725e6212c5e98be52592303c72d8cad0dbd47563ab84b71b16299c90350f5804a46f48778dd30d3e194424d8757200a475495089fb21e947563ab84b7267546f687780250d02374c25a84bd26b145ae3208a6723c126ee4dd8a48a1df374c01180250c7e15dc24d8757187e315484b91d30fde123c877916b238601b4164869d10124696560887ea2d71a7c328829d142a4a7480288571116469452b50ef9ba6009431f91d3212e00740d8848f187e1fbc62a869f0ca204643ab85f923c21a0414e82c9058a0b1c877889d08f639d49bc8368a1df374c012863f23a6425c00e868118aa478416382c505920a7425a84bd0bf206c461f87ef0d3e194408c875715821dfc23d90bf1ceb39d46168b7917563c4e1c1884c9ceb2aec9a18a43197a212c4458c2e9ba70094320857702323f44061448f8d821b0c00e42ff85fe2ffa012c025092a123c3234515a4061bf2247c025092a008424785150c9a017c73a4ae18636374a28ad2ff02320094247849500be08d4326802121de2b840be8515269e1d5c8b590cf1e261de49ad516b91361b0423d831d00393c4e3bf8ead864a0e7423a4ddba5b6222a65ccbd3158f44fc5f24a2f96ce08445a5448f804a12543268155091e2b1c11a8757145e12cc25c8cb8996732cc11f4cb99cce1a7c4258c21185e30645df92d117a528be01284950c9a0554517848e958f12ec517d1f71109123e0128495046a126c3ab8a2f07b214542474a2f82321d5c94e83cf050a145473392d709361d5c6f48c2d184230646078ad90f5e1fc44f98c7b0f2d283e2e58da884e30a5413882d8915f0b141e746e38b3616a441b45158eae12dc25e93848a1f295c3878a031aa508d602f90c123a60072012c23501860464457850f004a143c08c80c3046a22bc65c92e70232030c51788ae8a1f04640618235115e32e43ab8ac7141e04640618235115e32e437181b30eae1dfc28785149973447c32282f28a2b313c2b591f9189e19141eb829d05461e84039840103160dbc28a932c941f08d406181190eae3a845078ac788ce15ac9864a0f915e08d406181b302321d5c50746e3915e08d4061811921821b8c3ba8ac7004b313c2b58c4f0c8a0bcc1eb829d054601cc0c5802526a24cb2371c739115e08d406181b302321d5c3718ddb141e0a947568202941f28bc89d805f1972289c7a88a0e9bb708d437190c1115e030c08c8ac7901228be32283d08dc722bc11a80c3023228bc3b98c4f0ad6191499082f3189e19141eb86e3053a06ec045807303160312371cc4f0c8a0f5c14e82a30f4201cc996840103162b1c37185fe989f19341e587a8945f22bc11a80c302321e04289850f098247e486088090c8a0bcc86083d7053a01cc20081870316227c3828ac726a21b22457c23501860464323864921fa15ac2a3829d115e119c1e7829d02b6) (ReplayFast.packedGroup 6 0x1f2c1118cad0a82470a05cc0b925fd46fe50d8a588173057c65c87d5017246fc8ea87430456088c50a91c3207a150465651d59bd2057c3ea80b91b161dcc3ab8f84a37f057c8de87d50172362c3ba8757268946f63ea867b1b9d057e6f4815f184d30ee30c8c3aa147040402143b195fe2afc35f42518e221d320afc757253a0ec43e1877302be32e412887430456088c8e185410a9201cc7f18de917a630645df8b91144e054c07080c501ea0dc45f2836309ba172c208818f0c1e2ea43248d650d3e295c0b350719c5a2caa7f1c0ed20e109460af92e107621f0c3b9877519721d5c6f48c2d04a22efa639cc55144d294645b89b909fd09465bb8b9106620f9c5ad8c190f061c6402b8fab12ae280c5f284dd18e629445bb8b9106620f9c58b8a95111a1d4c52a825119c225a41ab933516323aec0bb936498e7255c6398c969f5725ac52b83bf111a3bfe1428e48833706940cd4ebf87ce0cc41df4a83870e0e445924a518fde2a0c3d2419b8336046a27fc4ff0a0215742da46df8d7a224a1d8c757253a1d5c8028a5102be4b643b98cb90eae37a454a8ad7162e30646108bbf17221fc4387931717ca386c5008a0519c2285c52c888b21a21a7c94583b117222c5c56b8a9526c63aec32887ad0ace1edc7ad867117a63354301864701ca1b7a1d8c3e907d60ec47d58f5a9d0710a47414cb98e6a0092528c75702be1dd43b9937b10964bda402ceeb07a9057e0af92fe8e6f0ffc16583ce82bf02e439b87350f861dd43b987d90fae1f940aa815f0a2f47f4695415f82aa1d5c28b815f22364c941e8415f8d3e0554402815f07a12016033818b0c064c649894781a6de213a28bc1550a2e118c32445178eae057c28b46eda3c2192228bc15507a2019c324436f9d7e368a197d32d18dd06ce5e084dd17cd02e601281b301721d0c8d2832f0a2e428c1b78a15207a1034039854122764e1a1b7c2d31dfe0dbc81e45178eea205451f87a4865f1bb443e40b98172294461543058a4a1e6a05cca5106ea06cc01287570e8637a460c8c210e1e0c143bb821d044e2efc50a887d250a221420680730172289c637924d0d3e32e2182cde9036600943a191a514a220143c08a3f060a4a1450a82d304423f8c8a488a30a2e289a182d1a5147e19ec43e888511321034205832f00e608b42df81fd0afa14e418286e9888a47fa05ccfd10a7a1ba405c4517947e08b416991490a2e453421e843b0039294652887570366362c6178775004a1d0c8d292a694a306cc88787730eae46f460c8c21177e1fc442f928b14a22f92182c3d7060a056c00d51bd8eea06cc0128743234a362c3ab92a6a34b34fc1158a14a327190c1ea514d845a0b4c8c950f5a2360f42876d2dd037a3f52851c54909321e8c2d38808a0ff35c44465071a3c2180a7e8c6490c8e055429e80729ec719442928646989305746378a6707a2193c8f08f7f031e15b434e41b383664bfa322cf7f04e1145e624808e86b71bec23886fc84e31c0428b86fe836706cc7c18f230eea00947e886451faa056c0de81bb05e6092c13883d106b61d0a138c1bd0e8628fc138822c8c8b3f440d98f830eea00943ab86450e86088c1258f63037a06ec771835b86b60dea7b1cf831e463d8a82bc3a524bd19167c18f23150631543d4864520ae06f41eb5057803600641d98f5113b53f460d98f831e461dd40128de91faa415c3a1822b1fa1415e7918f831faa1d0c0ad8a3f20ae08b422282f2a0af0b4c1ea4fd58032252a7e8c15b21fa193c2a084451fa13e0e40190749eff19e49944f238a8e20043d14ea1a0820f5a0d9c1b31c7939d621c92509c7b37a461741b383661a7c96b87730eae37a460c8bbf18422f943f88a5194a2386a516c6770bf506ce3ab929d03661dcc5164d0984561d0a58ac5fb0c0603ac3114a2d8eae40146f48c19177e30845f28c030fe2143e2878e5693f71ff446a41b38366009433b8cd518de191c2fd86030c2e41046f486df8e8608ac11188070a7a289a267c7f11c850dde0388f2283671d5c94e81b30ee61d5c6f48c1917a62efc6108be513ae4c2a155c6a91459092685183d0836709243b98775004a06cc75285c323fa0aac9938648862741cc03941b384921dcc3ba80250eae31bc3a186470c9205540d9822b044601cc29e932e836728fc0d982d3084d0abe0ae8c4c849319e433e80730eea009412491fd05571d0c21c822b232509263ab80250eea1dcc33c867d049201ca138c2d307a509263a1822b147e0b4c0d9c3cf02bf10a41554119983228f461040c3803a056c32740258eae3cfc0d980c3084200942bb84cd0dbe0ddc32780210d0e04640af8091142a19441248c5505924692124c4cd0046126c3ab8e67055e27ec1248013195a486410292a284934bcc42592c8823306cc0618421004a15dc26686df06ee193c50a92f120ae046420585f302b609243be88050b5600741898270849306cc0618421004a15dc26686df06ee193c0ad8a1508164bc482b8119049221fa1d5cc1916b6303c70a8b768493205412483ce86ef00942bb81b30186133436f8e3d0cfa10843278021099e144c978865109360eac0af809303561c0c1bb8ac110110dde3ab8e6706ee1d5c9aa889b26990eae01285770366030c36f8e3d0cfa01cc210865109361d5c2f98e6706ee00942bb81b30186))) (q (q (ReplayFast.packedGroup 6 0x16cc36386d48c8b0aac05c877f1bd23064118864517a62ddc6168857181e1c1c5ad875717ca172c51a8a5713ee265c9508c3e946b223c51a8057172130fe5bb8c0f18321c1c58b8ad7152a295c52a89f711ba254467083ab066a369c7a94a358b8a4bc48fe8a35111d191605c8de916b6303c5bb8211185a30643ab827197520c5c7fc933b17a630b442b8707162e2b5c54a8be50b9630fc42b870704e2295c6a18c3a84e3255c88288dd12a20d64252833518a508c64eb869f16ee30b442b8b5b181e1d5c2e292f11ff6226c96486450fde200440182311faa2e440ed83e700ae09c46be865124a908c682382309ff72f4c5bb8c2d10ae1c1c58b8ad7152a1d5c5d483171ff22f9435d86bd0b963fec61fc66f2542310461f4ffba676084442b87071876255c501910512a20d6496c84a5066a034c8ed4c3b90ae292481d894b885e4312155cde9185a215c05c8025181e30643838b5b162e2b5c54a877f09de1d5c4a592cd187628b459e8c0305562e447fd8be5219e295c52a8a5b13ee280c67089ef132e4b645749207254637de03288ab137237da903c7fb09c61d326fbcc450b6637da867cb5b185a2cf4601832d1752485c42b888f08520e5c78d90cf06c6079c0d692cf01224cb27fdca2d13ad0aae96688570e0e4bdc21482ab111e295c52d8a5d13ee35944f788bf132e3fec96d8ba89ff728b46018c3b167a177c58b8a9509de0e2c0e6845707ea2f94369904510da0194903872a85574b3497b8a2d0556200440184451fa9252e6f48c2d0172303c60c8b5b0efe1d5c5e9894b1ff64c145c8930b180641a442b8b17152a13bc5f290151a861c1c601934d0cce215c58b8ad7152a222c44787fd261a292452689f713de4c62985cde9183202e4607877f12963fec4eb5069932e1eec834530587fa4b6c97b8c4d079e15049a7815b05463c8c00e52db9e46411e21d843d1fa93fee2e2889b1ff61b0c3608fd510064c127fdc5c525e2485c44d864525920c8c400880325b63f524a5cbd30f0630b442b870716b62c5c56b8a950eae18945d4933b208e252c5c88fcb02ce3ecc3dc8a5714aa19c45018065119a26c45f28ffb0a6a16243fd874c9ff71c1c2e589b306720cdc45684a509c224fa4a5cb5b185a2ea499d88570e0e13bc3ab894b1806199c9a6935525ee01c42a085c126161fbc400880311163f5452a815b19c23fea985c8a126154d563338857162e2b5c54a8429111e295c52a8a5b140633844f792d922c2019445589b921da15fc9a8c44508863f52876cc450b66071c36a494b8b8a4bc497b894b0d8243b2823d0470b824bc44eb534fa23e05745135047985a2f4c82389d6a69b1ee49509069988245e2823c69f26761e0c42b8b1715ae2a543ab894b172210b41f0932f0ce219bc455934514ae295450192d920d2411a9a2c42d10ae2c5c56b8cff111a1ff462286bd17c94cee4cb8c4125cd411e4fa8969132e2344455893d188a06841e1904707814cbe5c883e10f06215c3838b1715ae2a543ab862526c64d845248a430b261ff44fb92a117ca1af42e58c45129e26a419c83370a6a22a458e84a5127d252e88d932f18de38143238a270a8e0a947c183d502b6252a997cf7f053a31548a483d5144e190c88f50fda3c243f2976c29b25d94cb6125837a9f432d847d08b44a65705542008d2aa59747847f180ed25954b1e8fe8439258d4ca67f18072a64f47f496352cd8f8e15042e084bf0cfe15f28fbc6a915fd464e3248e0523ee180c74492cc946b10a496342ab8d3e446c8c98e0518de43f47de82ab1469464e8f0829d23261e9a0f2c6150cee3354881851526d6381440f8815113605f40d58025153a079498085fd01be011a8b3d1f922cd4c963e285410b821a142be53198da61b4436388d5136a16cc25685610e554c5e2e0857ca4f34b1c76d9278a61f32b4442530d95d23d6a985d29b106e0bc43d353099dba0c4a97bd11b258f0f441e78155258d4bc63e3802525714bae95088aaa5cf1eec1f98ebaa5cb215c35686af188a22ac33683f510e54b6e0ed8de4a5b308ec3fe9170a5a3159c39552c98b8a226c32287c920e5191603981e10c894b1e14e8072946b0a747de8c5514694ae63e385410cf215f2959cce113ea1ee48f185631ca94ac67bf90fca55f285487e514b8cf6452a953c5410af9369e1fc8da6a54719ac3dc886e945b18545164e118eae126c7088024a3170b1c8c550c5a2c24312950c4ad0f721caa904c67b112a482294cc58b2119123642f888b14aa285c6708a5713ee38848a38ad91b9232042b182bd02f21624246908ca52f1aa45a8516f93ea33848b7448b8b1e181c24584e4921f26a449b890ea35b185433b91ad0bf5494644d924d83c635f2920c403110d36be6d78354a27b1a043018885018e44f290cc1ab02fa0792487c90f001a14c43ca879b0f6628aa903c483132a12ba901c89b145f19dc88143b58f5e27d46708a17255e451c72c8dc9145e0f643cb85e1050a26cc1a283b516c247fe21c83ce9ec7285c6708e591ec6320254eccd50b8a185433b91030a2a207c0d5817d004a079428d81230bf9214e1c6838f1645057e5c587f1171902e605c815f153a02e44298c2aa3ef039430148538172214c61751d5a3aa47da429c77516be2eb41c688529e273c4c5d351f78456285481e51d585a6) (ReplayFast.packedGroup 6 0x5ac8014c738bca2322629d1b1187f3c8c539ca7300352c860119234953b1bec38081df0c4129ce4019300945f0e8c44d8cd9145a0da451780f094a7152424c8dfd1e1d0a6e038867719aa381499b92a5239d086610c829b05b12016112832100da01c41d1889b242e2014516937306d23c040784a41844a192406090be945f076c37991eb25a928b61d481e308fd208e2a48a40901b2e2c4978ba2900b226c0ed8cd88c8b15042fec18d00e5121e2a48f231f06030a1d5c2ab0a821ea2155d1a300e508c6012823104e3170c95c4231846209d413b911c83cb101419081e48463446c95881e5853a089416c4033817237a460c8c0f16b608c43d6881f00661f143ee87db1842285442f87f103ca222c52b89f706222ddc656888083cb00cc11887dd142a1f1440f8de90172442c32240338462207c6f480b9181e1dfc3ab8625185a00cc1da869f055628bc4eb40339bd200cc5c88c2d017208c44068823103e1eb45ad8c0f18322c5c54a877f09de1d5c3e48edd0f8e05940f28fcb17520eac6018caf04e2070424392cb17a5121e42b870722f2199c9a69069148629344558cbd13de26dc36a8d430b650eae5c88fcb17522d6c60c8f7f03c243ec30d8b3d04e22ddc1f3913484e310446f241e582ca2e445ad869f04e24b2c0f28cae84e330b45e989d70d3e2e4458b8a9525922ea499d9155265e290c3378cbd11564d12019cde9185a02e45ad8c0f0efe1d5c3128271076a0aac2438449006509c66f48c2d04621eb45ad80b9181e30643bf87c91dba1f1c13892cb16ee4cac18885fd175109c605c877f1832303c5ad8c2d0756059442b87ad0e0e2c5c56b8a9509de1d5c5e98271180645e4333934d20d229245218a4d1156280c65e89ef136e4b646a18c3e89bf066436a4271817230646078b5b185a0eac0aa87571efe12349958b77042209c4616448da23620121d5c15502ca1eb43838b1715ae2a543ab869f0dda2f4c9588c030d5a1abc8bc934d20d229244558a0325b23112118cde916b6306405c877f0eae0094118848d1842217c3f883ab172219144458a5d117e137c3408ce3110a17ec5d48a2d07b218646018b3d0716161a26fcc2110be30643f8888b14ae280c08c89f716b6484411c823b1722303c2778bd31b86243c5e9885f0fe2222c52d89ef14ae270c52c8b1715ae2a54590820f16ee48246018dab119222d44668f9711ce2c3419c88ad094a137c2f68df701a919165c88b5b181e1914487cd8b1751191660c8c210fe2236452b895714a619145bb43ab9bd230642468c210fe2217c118802516b602e4607877f07561a046718d3f145a2ddc94582111ff2222c66f913c875737a460c848d18421fc442f823116b602e43bf8757121e4844445823b0472295c52d89f712ae280c4f781190756225c2018887146b2854191926887572f4c6078dc316b62c5c56b8a9509de2ea48878c0314e62ddc1d582111ff21a642528dab146a23242f38dae94e7300c5e98b1715ae2a5469f8651142a0ac451acdab0da222ac2c189b721d9243e6f48231221e275a322d20913ad12361188d8b1bd202e43bf8231091a00949928b5b181e2ea43228b911642059c5bb8a5b241232b4987887f13de300c3288a15102a3ef44878e0d1679243e1cd836306c203741638c728c8b02e43bf8de904620094992864524f206f42218f231fa919166f4823101721dfc01293251a9a49e2246d14b13ad08c66f48b5b0172303c3bf87570c4a30b411883b50d3e0aac243844900662e442469203195d123634f91ad13ad00ce31283b50d3e306461087f10e0e0eb47b18032890f18943ab83b50d3e308460c87f11ec6280408c928b09a22a721dacc1918421fc442b8b17152a12344458c9d02310aae5e980b9181e30b461087af16b630643ab82ab17520ed45c8848716ee29cc1884487952a2b5c58b8c1918421ebc3f888570e0e18941cb916f1402295408c92711f2643342438fd7034e26a45f28b1d067223fc4a884ad2532286464043b5975230645ad8c210fe2215c38383ad00660ed41cb916e8067308460c8b1715ae280452a811924e243342c78032855702e46078c2d18421ebc60c87f120ee2e4415583110bfb310478442ab81721d5c31283ad17ca30646078c210fe230b499d88570e0e2c5c56b8a950d761af42e582ab085e311449b85fd05223e4c0fc90b3140117f63d7879718fa28641fa89f725d50aae60c8c210fe230b442b8c0f0e0e2c5c56b92d3219a12b452b8a551406254450b8ceb24e23e4c4878c44846337a46168857017200945ad8c0f0efe0aac5bb8211046219146299047172232bc1f383310c2a19dc51a85fd14ae031c4ab8356a08f314c05c877f04624b349634c5381721dfc6f482ab16b6303c5bb82310c8a00945d48b211722314c7fd8acb208e1b240de815b1dc6299c8f084270316180a823c8a10a8e20042dd86e30f4e0b1494d4ffb9a9a31247a9880110063f540ad8a670dd93d4e78e9247144d353622284431faa151c4008d4d0f4d314e0128a2c8c8b1a7c0f289d6846337a41558b77185a215c05c8c0f18321c1c5ad8b1715ae2a543bf84ef0eae2f4c11886451806199c9a6906918a6270c6b28a0325b22f942e590151fb6182c7f688dd111e068c58e4c5390ae27b45248a571daa350c445806511561ff44dc8c3f988a)) (q (ReplayFast.packedGroup 6 0x2b2c63742778ca2478443987c906420f6410c4111821a37a46168857055e05ac01987790172222c44787ef085204440ae8c4914ce2b2c8f0832f0ba206ec04486230bf5044678e8f53144e1f2476e854923c22a3a086c75700661de46f48bbf02d630b442b8c190172303c3838b17152a0abc2ef86250d9a0a845f284dd021a2e440888a5714aa27dc4ab8d65140633844b48e111bbe348c6a982370fde337c4fe8da90c222ddc99a884701ea24ec765816d06fa3524214837a8223222c44781670fde10a44a08ba8821b00cc3bc8de9177e306405c82af17ca137433b936b05421d5c0b58c0f0e0e17441e6810d14ae35945018d231aa61bdc11b87ef0c2203d49a88f1d0bf60dec5138277189244ec69d879f25f904365bb84dd0cee1b3461688570e0e23a458b8ad7049a222c44787ef0ffa10a42fd8617091a2cf45d48317070210c446788b70106278c4dc8949122225fc4cf89cd09fe36a43088111021a211c8c087bb213524463668c2d10ae177c31289f519c2377c6d18f090ce61eb40b28ffb122201ca520cd2301ea08dc86e4a2f96c2059c5b149fd8cee17ec30180ed1dba01cc8c9891186424bf237bc54914a60554341864c8137028404d8aff09ba14022e8c0251eca2a3c76e43cd83ca0f32246c325113647f423d86f703c24c221e6d1e125ee0aac03983cd1fc6123401242af8f0605ac05c80330ef21d5c3128de9152a2b5c58b8c19181e2efc6168bd30e0e215c47482af16ee17444e6891092830e7419287790542226c23e847703c2076c0f180732612015416985bd04f2091c042491197a624445df45d189561c1c4fa8ce119224a842f28da70416232446689a71f2e14d44d98335115a135c4a042af985a2f4c3bc8bbf055e27f45e9870717221d5c3bc8bbf10ae23a44fa8ce12542337c4fd8857162e2b5c54a888f02ce10a49868ba90ba2300a157cc2d0ef22efc15789fd939a2442157c7570ef22efc42b870711d212ac4fa8ce119224a8439582bf0f5a0abc4fdca571aca24465078be4855f215c58b8ad7152a222c44787ef0ffa10a48628f53055e2ea2410c20b052520161a485ec8ba30a842e846bf99be4c322e8c3250746226c90b84768543170c978423187fa2c420b5c0b900661de43ab86251bd2303c5df816b184208c41508bd28b1f1a6462085e4854330643f88c2d177e3364500829b9c362f92118cc1918421fc46078c2d0f5e2c5c56b84ab18863e3469b8ad91cc6163c0d389f30d7e32541758cea82d737a461688570d3e00cc0b5823116ee17445c88331053647843768e050c8e04e42a0854700e6053c0a98fd5144e200c18d82a122b230fc21487ad24a50a6e05c869f0535174634f90fd0f923fea118c16b0d3e00cc3bc80b90462478470286472696150499442319bd200cc34f816b046202e414dc7c90536275a138c66b0f723952118c1e521f905ae6f48c2d10ae02e46078c190e0e00cc3bc8bbf0eae2f4c255823102d62ddc13885e50f764ba2138ca9515ae2c5c5c8833110ae1c1c1388a4913ee270c4a88ddf192217442e7820b115a233433880d31f8109c65c8833107ce12ac38393630cde09c439789f313fa253c4ae85e306ad09c658b8da7152a232449a890306620f9c25587830e0e2b5c3128911041626fc7cb895112d60a4c0d08fc3028d05ae6f4823117222f4c61680330ef22efc05c8c0f18322c5c56b8a950d3e09343ab8625067a05ac60188211bd218943ab8033049a02e454a8ad7162e30646078779177e30b45e9823117220cf40b58c030d3e2014590827082d712ac383934d0cce310c3dd8a2f13f6292452189f71386280c4b3816a945f12ac3838a5714aa27dc4e18a0312d205ae648816b0bd109c60128f7f04e120166f48231185a275c158833d172200cc3bc8bbf0172303c5e984ab10ae30643838b1715ae2a5434f824d0eae18944028a49148627dc4e18a0312ce377c648816b0bd22544338833725f505ae42b902f0b9e07bc0f891711112164c90981a102d52016112832100da0ac419e8b910ef22efc5e984ab10ae2c5c54a824d0eae28bc7028805175229048aa9161144e1ee446881ed1f7a24843f7821525c62362118cde917a630b40198779177e02e46078c19162e2b5c54a869f0eae08c45bb8dfd1806314c410c81f10421f2454e8edc98a7314c9584dfd89561c1c35686af269a199c6218dfd0f7629244fb89c31dad37f642b87070bca369c46488d50ffa37145008a551bef45c4175888c9b8b12ac4fa8cc31dad314e2438b7700661de45df80b9181e12ac42b8c190e0e2c5c56b8a950eae0ac4190821907fe2ea46298da3149227dc4e18ddf1dad36be2f885e901a63712629c4870ca2199c6378c03144e3ef461f8815102e056c38081af14cd08c66f48bd3185a00cc3bc8bbf0172303c60c869f03ca08c43d68c432562300a118c0331bd208c20f2c7c903c927ee42b86ad0d5e2ba498688c913f6223210cc29d22920864513427184e201cc6298fff144d244625587071b4e082c4648f97134e253c19a88a709ae24442c5853484631a7c11889d6945f1944718892f145e2ea26a6c4050b61337e3dd83e91d75336667089f50bbe1a7c3d78f630e661fc43fb8b0f159a469c5dc4cd5844a463a54ecf7f153905ae42385d1205e07bc0f8917111121ff41e383bf119e) (ReplayFast.packedGroup 6 0x36c436886d90d56073a901c7cb0e7d47ae35591db838e1b4a8ddc42f0ffa22427a0ca9515ae30645e98c0317ca2ddc5d48c2f13ae172c19883db10c610b40b38a5714aa296c6b2895112d227bc7ed87110e264c6c6d580b520123d028d8c6a904313c8e3e18f22a35b02bc14951a78f961cf489ed13d0e7d3e7621688d91f3a4c528d1c8791dce32b28cec56f0fcd464e16785c790763bdc2e3516786a60a844a94f699ed21f546465159851e36fa8a5c229231d37762eb8ddca233088c88c51498aee1cf27a4ce2f1a4a36ca184cf490f861cf439f9321061143b621690ec9e931f0c39e873f2642089c10e91c2834b13742e589571aca25441ab8a0f0c1e1c4438980cb034a3d2289ed321226b474c3f487a8a25f3dcc6904feb8b961c1c7f550ed87c20cc4876512d89a216b428c50bf8e520d5a7f5cfeb217d43b61c080d11a4f349c81d50cf82ce336452a50c585a601ca85fc5cb0e0e253463484ab0eb6119c93a872b0fde44ba85dc2f7101503c6060817f01e131d64238c7506c54276692909ca1371c1c2559046a10715ec2b9883aa0b310448dd5047a0be17a2817c2d506c1400e7f58d5295bb024c56e47ed8af61fb24ffc9ff0e99278600c89e09fff26244c34cdb89560d8c1b080c7040a336a7fdc1fd008935a626e8d689fcb41645a64fe394923aea7e1cbe90fe22f827dad19d16f53e365e787f117ad3e1633c85390c8d3db616682d308f53da63ef868510f93d9e3338f689ec7168c2a64f53845242fa7a1c41919a93c0681e864905a606040394eeb8ac64b4276bc383174d3afe0ef86fc98ab0b1c62a4ea3844e3c9a744cc5b0592108a73fc1af037204d2731c3a3260d318e2a08c629c7b007485d4e178cce2f32433c85d1d7d0a8643382a09c230e1c53f49e1803600744f04dfd83c21c026e3c3a908f9005e99e8016846b152411a498393064332318c707191e18c43954dc59b6a2cda6e1cb751a9336d459d4b2796c20e245934d3790c63d9c66cc8631e85314e7ed8be29887280c6754c3f908e17aa588c24504f12a764518880951f03a446f4a538fa22212520cba307062dc2513c863085a0f6c1988faa93fb055477582aa8487090c92549fb854a080a4a0c383164906160c2818706c500ce3ab80331e7d246e730887c922308dc07a890f873a10e41bd48838166035a415c3cd1825207e1fe8d2a902f304c60e8deb185d1bde30c912c8c7f1d5c70b45d180e6089496044ff9f2e4964453448787122d021f1cdb516810f366f58c1c806700cc71e43c9853a0f521dac59b0af90bee0de8fb4855f0bec1e842a18662253a13bc39d24d904663ee8415110d043629282850f3502e68fe843b08f502264fa8d0b07c626ca019c0b90eae00cc3bc80891cce37a460c8bbf18421fc413b810d0232338c34080891bd200cc3bc80b90eae191c73f8f65103e3e1434086490c06030444285fb0c8e34fc0ad840b23f20f248208fd10a72493c0958a271faa090c1bd4119811237a46108c190fe200cc3bc8bbf0172399c3ab811904ef1a7c10c8a571406354c5f241198eae02e40198779021a02246f482af177e303c5e984ab1842217c60c8b1715ae2a54733824d076a2e441508c03079a295c52a89f71406370c6488ad5023233ac0f787b309ae09dc10a902f12363f944d943cd879a2e42150cbbf17a612ac610885f18322c5c56b8a95112a48245bb8331079a295c52a89f7140625a41508ad502321eb426d902911050f363f888d9121d0ed60198779011237a45df8bd3184230641da89d713f608621dad10f02190abe5e98bbf181e3064328867b25160f3213bc331041637146e389b28433217c7514089821a00cc3bc80b90eae1f1401282af1bd230646078bbf0e0e08641da8b9110c609dc2438a5714aa29745018969117e17445bb84ff17a6338c4428ba91cee21f4301842d262a205444a818b0272300c0398a531eda3ef45138b3d017e02222e8c7c5004a4c3c884882b254d13fe198848da0f62542243c3b5091909de340848717a5086601987791bd22efc60c82af021a09dc5e9821913f612365c88167121d121e32883cd98c22f9210cc219255d0ed63e28025076a459c0378071254e205c93b43b5942a18fc2f9432f85922212157c10d1bd2452c94542a193ea26cc841872e84330c843e284870816086213bc7c5004a1a043248647110a381443e86030a8220544038e8908164a920b5cbb10d522ed2088c0a1013a1b62086c0b90eae18940b5810d1bd2303c1da8c2c821b05ac05c80330ef21d5c1578de9152a2b5c58b8c19181e2efc616870710ae23a40868c0302222e445f284dd05420cbc52b8a5513ee35945018ce112d209dc7088ddf1fa6184466f8ae9162a1ff44558b77188a067495d432f89ba215c38388e9162e2b5c54a888f02ce10a413b8ba9139a280452086108543137432891e105620a8452b8a5514b635945018ce113de3f4c30893630da61ff40cb91008543137442b870711d2222c44790890ffa09dc46789cd13d623cc68786d3203207247ad427793ea33846ef86be822337a40868c030eae00cc3bc8bbf02d630b442b8c190172303c38388e9162e2b5c54a82af0222295c52a89f71aca280c6708e111bbe1bdc13b8be5162a3f4c6d48d5d16ee1ff42eb8ed50bca233446488ad11aa07b40c98a27065e)))) (q (q (ReplayFast.packedGroup 6 0x11f2723c1d71c8d4ba66108c0f0f5e30b23b3c7650ece2d22971d1fd079d4b6e0e58456a5b32a4c20282c707a946fe8df879aa5a7024479b4e2590ae38944454f379e6e0f5a968c29d0f921e92966c29907a94b2e42f8795237e3932964cbcb17ba304c940825ea57747f423c52b985e20f3a95bcc17183e4abe3878796a54f215c4478d6f1d7545ee42b917aa5470c9c16282cf079d4a6e3e18f82a5330c8477b4315862a02e2945c29d1ada1ea293cc0a30c9141fe42b907ea4eb1b1c22b52718e820b5439e4c498186056c62482f30115030e0488093018549b606883569f1b3e345e65269950a2b245858c5886370c6c932c24705010abe15783d4a4b320ec41882f7064d4276333909ca4a71ebc5b9509da13a40fa2e4c5210a3e15c42e44f898c9e3e24324524da66228f28dec8850afa47e28d2c6d71a3a08628b4c687142a339c113873e923b2474439505fa0be36c289dc5470c99433e8b48218a0c724543984d638b96358a818cc6300e53fae3eb8e849f7301b41158c84943f44ec50f4fb78ec644fa7d5d11b223a0d8c11580e700e50aae3e682aa9e831f2c8d280258e86009439f4f198d52199c2e5903f1f72292452689c31aca27bc7f690311fb647ac78c8e3a9e6f299c154425189c20942780c9ef21c538c60e486d28fdb071c36b40c38a92030a1bbc3770fd93686447888b08521fbc78e4d779ade3722658c85d10c630c2652c667198633846bb8a8684a7330c67089b31c6231d20d2c8e101a900de01b8bd318322e440d286c30d823f540198ca504a61c1c3878c0f1842309c494c89b063a1f0c401883284a730bc431803306622f9460c848d143229247db8c2f0d861b047ea869f185a309c1f385cb19b227345078bbf0662218c4a7895314aa280416d8ad7162e2a5444d831d0b8a3a3c41d87ef10061eb44498c2110ea1e5c21a866f0ce20a2414788d1119a3d6c49488f109c6481c658875506ae094c11f4ca5806e06945c88bd317ca172c60c869f1b421c1c3888713181e32946178ba9085a0f6c1988ad7162e2a546168fcb1f66059c2b3867114ae29544ab8ce112d22c644894da1985e433c5d44af59946283a355cbad1b422d02288ca5502cd0c262ba85c8809317542708e0e806f00cc60c81a50d5601246138707181e1c3c6108bd3067a226c3e1803712b6333c1848be5167a44c46dc40379842303c3e1889b1722189401b8c2d07ce0cc45e9833d06122cf40688aab06a60d5c5ad837d040a0c943a282831076144402a40498d5606940248c0f147230b457a8c269dff0c7c1138df295eb2f4c5c8833117ca172c42e894f12a626fc1f38049181e1aac0d28033067a226c57a87c31dfe029e0688db9014e0d5a77fcb3d061349341844af597a62e441988be50b9621744a88a57129e290c60c8ad7162e2a546108c2f07ce21744388da7219a43443db87b51eb5012635581a5172200cc7db80488db7286c4a6404986623064616885d07ce309c5e98be50b9626cc4e6894d140a253c47b8953137e226c7f58bbf249a171459e80d1155636e46d9835306ae2d6c25686510ce20df410287270db60c9438080f70506070402481168d57069460c8033067a1aac33d8af50e0e1c3c6078c21240640f473b8f0095eb06943558af5181e32968de8c2695eb06943558b9117522f945e98c190066309c33d83db0662172c44a8ca51fd6253c5df89530b8a368437d861b16791aae3558c26944f130403946ab98321aac3878c210e0e303c3898711185a2e445d483db06622f4c56b8b17152a1f0c57a8c2f144e255c77f866f0ce2244a77fc42d26c23bfc8314af58f862e4401981a5185e289c4ab8bd3162e2a5456b90ed167a3c8c198833d05622bd45908b5b09da0c2477ac61b0b8a3bd2489c8c9119a229c48f80cb06a60d5c1bf82168d571aac5d440b5921202d2355cc2d17220f6c42e8bd317ca172c198894f148621c43d68951067a30bc2168fab1e6d06965e98b9118322f9401992531e82309c2248d8b0e0e303c3878c210f86300c56b8a95185a199c1f387130e221c1c41e83310b9621cc7a48a49149a270c4f78a8724aa3fb424d88a70e8a244c4c782050d5615740d284b0a4a72f4c5c892531e8134c62e08d30a4ab034c33485eaa4a7300c5f285cb24123edc6164f41867a18947a08b90a223173488848cb8ff2232a831c33d20c544ce4309132a3731dcc8dc51d18ee64742233c75b08cd486e2e6921aa253101c8944d91a4ca36426cac8951aae39e49054a39913228e46ca8cd0a0473c648115111805644426cec8611b39440678c91009297215c4a54f7d90ca3df27d5c8631f5527f64fe8072a0c70cc48314d6789c6359a7cec8631f39493e33b9302a2fb1d648be50f78cd243da2c7c8590b1d492e3ae92d8a1df01c4877427380e209ca923c70f24e131f642c8c7c99bb218466e5243a48604c290dc85b2435454644d915099570cc46554f7b9b223dea547c617151d48d63ee92b6a3830cc48e050e790ba4aea235c46b21cd00de44c80368233225c08c52138aae4a62908c3971ad546d604a91b4a11b155c84650f1892a43c2033c2d700cd4826198866710ba38247174ca590c630ba36dcca5162e2b5c54a8205041608441098b5b1156232419288a71be6138459e87510e9a183c07c86da9be70ea46f946ab8b96) (q (ReplayFast.packedGroup 6 0x12ce11a8a1e81333384661885b0b9a42c443785e9058205d42b288c9116a019447389951446450404c80d5068e12cc28489b2813300340588098a283330c2e685e90aca216c4c684ab093a1ef425980d5016202bc4d9878b243512ce66185e90aca3fb425988a69f033e0452d4fe3a282354a4d0c9a11fc5451e3518fb287bb0f7c1ee4ffba32a2732748cbdb0b962f22742c6a91a42328c12f4e318d66097a6b5cd6b228e2f12660ccc11861384e5f68bf70f5e2fc26b5d1471d21349e5d5865d173101a6034811c99f7299c70983d083d3061c0d581e8946747e41e84a278b6201ca4cdc22b00e51e463ea8b048b9308141ac430d9b060c3406688aa8b0b135c26d8c468ad31964718451f8f222fdc602865317a9144e43f887d081639e2284d00f0e2a1ef2259c55506661ef438b89b286f30fc4693431980ce4852184c4bf0c0909d60dd86c8848722dc4cd85cb1f76182c71d800d09cd049e77f8a26824312dc28e411f80e6339c74240458b92090c30c811f008a104c18485130a12048466a807282430ea46b5892701ba04842c2812708260ea494a827508ea110467d801c8613011420985c90486186408f83a900a20c2418f831900e60de406e81210b0a011c519826d08820dea1bcc3a91ad50c2602292110b9237cc11280730752014414080450826090c06e81271ff64e742b48046808b49f402240478966007427493a2808b01140638378808b0ea42b8811f00a20ea402381c1025a037418484d11e7e17241d483250ef236ec0228df300463fea184c2430c32186c18440478486186430d851f09a2011c7a9830986122f9461bcbdf1bd62f72184c30917a630b460189d70cce358a184c3090a0b2f2c238cdeb17990c26425937b0b960c244e68cc30bd64a0c333875918210c26964825f1bd61aa460e40478486147c28285090c360ea402880dd024e0c2461b847104360d7c02384e9003a15a41408325113a110423c456984da15a2238c4711be5147e28f8d7f8eee4bc228fc2431afe049c06e85c90c32186c1d480510a3e11c41408df303fa0d7c022889d1bc935fe12186190c363d4c28f83788b93047c1d480e703ba3aba2b8c777222d15a62208e468a3f1de401992568613047c02883a9025a0c649ce835f1be501161d48051260e01cc1d48051064a17046dd851d09660112121c11f075201440998d7f273e3c0c06380eb03820c242b482430ae200cc28f4571a752147e53d851f0b9215c498380728487047c7818051075204cc06e856903ae090c9d280468ad34e9c028939f275600cc2b4831f00e616dc29c93490a4515a608f8051075204cc01980dd273e0a046f981fd008a0894274856900e54eae184811f1e06070402883a90266037407580c71afe4ea49d592f124ad4eae1d48051064a16ec1408df30a4207f42748044a4af300461a9256a7531d5c3bc8c0124af212c5e98bf517ca444c92b86a11f614e9e02893a724fa3c7a9d3c051023e3c0c0eb8d7f0d91090e10d824300350c2602883a9023e04cc06e80eb273e04842c28f0303ae0c2427493a5924e0072184c0510752047c09980dd01d64e7c0908585082635fc2e884b30a3e146c3bc85b7061215cc44253a18af61a5a9cfc3a901ce4bfe0ee8ef0823f047c93ec77925fd4996274851aa4af451c9d085eaa28f17342e58bd88243086c209927c823f040c09083a900a2047c92b926503a613a40809146a4cb0ea40289264823f04841d4805101ba039c08f93a5017e4e7c28f84e903a6499618c9264a74b008c8a3539f817e12cc90b8073063e4e7a9d1c5b70a3904860908f5302423cfc3bc8378a7431e443298bf6a73f0a041b98474a73b025404883190502021c23a52578752014477885210a3e07742b8921724ae01ca8a3c0431d83086c122827e86f30ea4028911706f20a04238c3251e7d0de61d4805108e20de4096447187520d9413683631cc6445c02881d708e2091c04285b7228e14742d38ec11e7d451e2bc883b1e7f30d479f469993ea451c105869919c21c2472c8dc91dd60d141fc89b3119a176c49d539b8b3a16a4381480f9b32203c4424cab972232ac5bb4c559ada1d0c1158223238615b40394b2198aa2c829b2d36517a52a6e3e48a9b10654e66115873ea72f16e47535395828e0a4a9c9c7b50f6e23329c8cb4707222ca29c7c2230e7d371e0eb8dc6a71b0a3c1df538b9312183a7c4c15b1f114e260a381f107894e1e631869ca70b30d4425537f828e0f129bdcbfd1bd62fea9bcc2290e894dce16382a8a6db08a41d38360a18700fc01d90c3157d4dae6139367981a1d945de5365977e12ac6075363990a089c03943dd87ba22aa9adc03b1c754d660cb8e3aa6af11dc23e91fd242e0b5c0c38424976b2ff43af8bb4a6ab4c0c5dc876518114d3e9848c16a69b0b143d3534b904e0bc43d25345a3d2213299ecdeb16dd4cde6f58db516694cc61d0805106354cbe0288a7a9daf3b5c5ba4f0387523c0a996c2230e854cae2b1855d0da14ca6029851ca64b0bc43f450fda5a243f298cc72909f13c9e1158f26a61b37744d940498e220122985d3670789416e30b905aa6131d7c5de4eef863e3bba983c321044a0a0a982c5ad1c010886110873ea6071d643af8bb6a603339c039888505a61cfa97ec32105060b5441a52f1874e445a975c47926da) (ReplayFast.packedGroup 6 0x20d42378830839f1eb40e785410ad62d5c3d78b53076b00cc39e41cf8f5a191c326805f0d92166c2d483cb0afa1e9c2628b570f5e2d4a0cbcb4307120b3c5a88b5f1e5232bc5a28439169a0f642018b5d146a215c8fe855307fe22bc354838314d22b9c554859114ae29546b28ce11d763b543d68919119222d448b81cf0326065c3068ddd03da472429e8fd109720ed4364491987b22d7c75d87ad274a2d5c2a08c4e8b23215c3548e571a424edc363843712f223d448c8083039e16447288d65203128d642b8b4d0d522b9c5548b4b1fca199c4398a49148638c452648af859e2d445af8f29168632bc5a28389169a1aa45ac8ae7155219444578b5d10ae28d41ec91fd10e619fc5248a43149a2d2c7f28e319386359465e8cf913de3fb47dd93b726b21b4a51acf29059e32bc5a284390e6e0f3c51f8a350aee212c3ab874523d128d679482cf195e2d1421c8d2b02aa2d643288b5116be0df45a686a900e64c9c1918b5708ea070436989e9197a46c45aa49cb897a1d0a39bc57b00ce1cda457c89714690b3e5a183891e520df4167889b16b10ca623a88af25720ca2167cb591646078c93589cb059e185c8e6832308fe11f40338441003216f43718702859f2c8c0f189cb08be0b3c5a5445fa31a39e2167cb2303c6272c3288b4316ba0b3c23c847f085210e41918b5f168a3dfc7178b4f148632f454b8b4c859f2d7459181e324d6417400c85bd139619441ec8067059e10a422f8b5f25aa1fbc8bd42cf87b22d7459181e316862b9c554847d059e3dfc5a785cd10b642c45218b4d16be32f471886b3276a2a5a82ecb231396078c5a18ae71552064c220940d08f211f45ae83d9059e3dfc5a78b4d1c622d7a4e5c1e324d62d0c82e89cb00321104081847906f6489430d8617155e04b49e5c18b01e6007c125522583c643ec9124e318d66174c42b865d2162292452189c31aca32f467c8fed1f764edc71d49cb96ba078c5348ae70b7a502438287011692185c34f86c1169a3f945a58b4f16be471c32e89cb13b2292452b86370c6a21cc72a8a97276e156c0cf89729397270c6b285e9139638c282ec1e324d6503400c85bd0e0a1c0430b869f0d8216842d48fe5169e2d7c430905d08f24f2c20187db168a1e8c1988b57161a2d5282ec69f085210e4a07888f168a1f543e28a5706622d4c82e8b56a31b10548c6540f910e117c371540d83c611049e5868f0fb621f2935c31d24d5502e4a789f3137e32441a785eca813078c30d8704a80f1c4c4d981f70ea1372e3458dca92db0f1c4b6863aa80b104ca01c899110d4e8644093a110fd3e067c08166a8032da43548b7aa03f039c80f53ffa22a18da9fec32710694fee073919587360d8a62ad1951109288e51187c0849309243e59109194e004c0c78c5481c3038404553f98fc24e629fbc0f106c54fd64cd8360a7e731dc9f8c5771c0d25b64c5896ca7174e2c4c352498742492206cc2331c8d02b608d811d015a0362992c831106616f487893250f4d4fbe4008803003146ce8d9805ea0cb419443744a39152128c45553ed9bd6306a9f5c7a50b461ea2854c44321514fa60498095088d3ec60e68fb0935b16044d64e23961a307a702c6a31c451cde1e88737030601ca071c0e3011531be7028c6f01154f9e7598cfa83cf06140f353e5854a0f529f1c7fd086622329f0c65720ca3aaa6fec89b1bf93e2e3888f8aa46711849194df59bea30b2918d1cd24614f7e0d686fca7bb1cfc39e822b098a01ca9edc0ed0d1a17fa6f6d0af0cba37b29ecc43d079d4f5e21e8018a7ab30bc5f289db17e902360398697063e28b2045c08b01194d9e9b3884a811f0e8c78d9217144d0236047808d00314f4e2bc8602a7a3053c32653cfa3fa10f423d528983c6186c7814d1b8bbe21ac60392572512270c68d53cd8e021bfc2e286208dbf40a436f8c44a79722646688478a79330b47128c2ea78f0b1419453c581da01ca9e1c761168d4f0630d80511c794efe3ea8d5aa77b03ac9ddc6170035437e54b8ca321913d1e105800b21be0d440ba8f46a7730e646a68e7b1a7d3b463598ed0a76f222c177888ea76b1974214819f08f218dc1ec898b149a42c267ac3a919e94ece49b88a902860a4a9d8c7771a654ebe2e99002a3df17348f753ad8a26339c348840d1101133e35984ce991b1f2c43e873d0aee32329d5c8810d223eb29d4c5790bf548062fd85ff0af2201a231c4092402448a124c40910fe22046538ce70fc2060c231822304914e9e3518166a74b1edc1fb8ebaa7471ed472a539fa65617a29a4c38d1a594a560258a509fab1d844254a3190ca28c2703c7cb1c0d006600c8fd49ee710248a54cd39faa334c4278fd49c7b17143bc852099db0c943bc8e8e956722347b990a493c30cc467649dba1921acc72940a98d16457a020c5bf1565006e34585fe8033007400d801900820214427884b06fa1d5c66980a5071a0e0c05489db07661d6413f822913c1334e425875706fa007400d80190082021405487611c7a334c4ed52838c2a1a2c8084efd912e3bf293ec5d50e2a26ca195c617200d025e195809704f1495e5eb86671861486e06785eaa2232184888888aa20f03b488351958aee0d9c23185f90d2d45062d385209de714b43f987948a13019c0c78508943f019c0c787430a1315dc24a8ef300e5))) (q (q (ReplayFast.packedGroup 6 0x479c4255253a4a62dba9accb390f5e2cd29a5c89b242e11e423b81e126130c8c03952e1864246426e0c6d10da615846e050a79a861fec85340a9912a02a2969c20b0e5d32de3fd8cb6a58f1ae4218888ea213078c44d8cf49c670fc485847ed8d5e1fb2687c6570d4238cc21543199a1e0c6488446b189ba174c4cf89cd0c1e1ac407c8a50a57326fc2f549bb9376312a044c20b01121552865c1e3073e11f2792cabb25e62e5495c92c721963c92963c7c5171d4ae643192e1112a2e3a2c9c59305c6235275bc4b11d6e16ca92dc39d08ed334e19285c50ef233b441d87c50faa1f7469487eb1bfa078417dc5a905f611ec1818cd2a2fb0ea492d514fa56645f462c4e7d886239f27eec6af229d02666618099215d022641f8843108e0222251cfdd0e5a1cac10584a2844348c411080de8297010c0a580c4a00f185c2ff900701bd4ade27885e8a4af1c1c48c406980d217aa811c85720453ba60158ee8a28b1aa48a24ef390c64f8a17bc70f1de5057617b934a81cb055c969408b81ca022a0a8c1510115052e0a5808a82af055c04540db81b6022a06fc0df0115037606e808a81e7057404540c18182022a055c0ab0115008601080f282c300840b0401f803e0582083c01f020d48e65968b3121622cfa915c21d04f209ec3bb8054a3eb21343b08b58a3b7194c8ed4d7581d21a346ba4c3d80a230f2155c03305561f0c3e787cd184e47d442751f3a4ae301a71dc6671b610aae3e587c31e060aac55d87cf1ada1eb491591f315a62c4c6148c2b1802305c5c78b7517a23ac44f28a49148629346da89c31aca32f44f78fed27c642246f08e3b18a547ce8f08c1716ea36d459d80e9231247ca915c7c3184d3c0e3e1922b1e0546ce7bf91b2a4573fbc7f55225982e47ce984884a9e0700cc3e587c305562aec3e78d6d0f9a1eb48f98c29184e305c5c78be3258647d49888b7513ca0e0c1c4833114922e9c59d8d6512a2078442587492612183c30d80f51e0547d61be91f5222e2d628fac38d07222e9c82b8b3aa3e71f0c8e4c84f184d054e0a9808aa31b4464658c0e106c52aee6588abb17250aae3e182ab184d35c642b888f0ca235c2155c7c305562dd43e187cd109e0e0c9638ba693fb062423d46e985e648e464143ab8a8e1ba2155cd6d02aa1f3c155879f0c9e1f3c6b681550f9a446c1578ee313fa0062155c2ab075527f684b87cd1ada446c97b89fd031a0db41b151218b9633e217ac61b18020bd45f15025910a1d141ec85c89fb3078c30d86fc8357309c0d58b7508260d844258c3504524172231d02516b10b160c68e7b0d02039416384628357309c423884116262b4c1988335171e100c21c8a3714de04e48c68899180230ac8e4865122420b1414a8475038206ac74e8019021215fc5f1928f0da627b44f48d65197a18349db8fd9111d448632888471082285473d8bf317a21a8c83e89d9138644828e4c331171e46346158899180210e45378403184e22148e487cb2709156631e85590a6547263d682851082307c60b8375256e286c52c91b117c5463621c840300d6443443f45b1874616c2886c57b08f211dc0c482d100e54396366928ea0bb2d643b08c1685eb1b347f586191d62471461492c317a213bc613810916262b4c615928f113a212c427837d20ba26fc52189e90bd621cc36980c7069a0f640e08b751bca0da423c804505ea48aa82eccbd1ac233e472b888f276e097c7ed81a30e96090a81dc17102f21b4a7f5cbbd184e38b460b4fd9834638ea7e8c6b315ea2a5a7d6c4dd099f174c38784ce9b9b03ac6e64e058cae38127aac14118b13ba631b863502d212146284c5d9a1e102c62e8e7b10f9343e44086951f5925ce3548667150e26fc66189c3197a27ac524888f276e343c439897112e534d669a83509c6340ec1f88ee89b3303ac7ef4d8f97fa3f646034d3d83961b5a683c47f08ee06bc8724cbf83160b4c1af841c989f2e9442f8bac969b2dcc42f8b7a9647363c5918c228fc347d473d87e122192c8e4328bf694d3031c7a94a358d4608624d7c52d23e5246e19889869233137465f8da8915f1a3c66845ab9a0e11fa08cc07100da1a5c08c459b96922d346d48b548b233664345891b003511be049809110150316062808a85f3060c1e84105972a0cc45bd4043820a010a167c58b052224f44d780830d72484a0e7c1e3113611fa0cbc7731fd504061678101195e2d12080c197169e0b3c5a88b4307120e0c7948ae715520eb421c8b4d0d42174c0808a6f16ba195c0e789eb14aa1b4c2c88b5e839f216c670898d10e618dc1ec813907a504061be8b4307122c8c794843902022d340cb8b4f16aa0be40e782a5040211ba0e7cf290872065c5ac82cf16860e24591837d039e472217cc2f9054611be1bd8b5701ea2d7c43287f113b5073e5aa8b4f169a092c1bd80f502062d7c3628e2d003221845a485bb09d2276c3f787f10b5615145ab4101803e04040e74197859e2d0c1c48b231e520df46578b450872065c00f81011a7a073e1bd82f90495065e1678f29195e2d1421c8b59032e34ac1e78155147e073c425802523d1073e3f28f5516a5065e45782cf16a22d7c7948b43195e2d141c48b4d0d522d641ec840123fa100c5ae8a35032e073c75d8a43149a32f44f7884b1cae1b5c3ab87ef0b5a0f2c3f291e88797) (ReplayFast.packedGroup 6 0x1dd48924f55952a2b5c04d896910ce439c146813d1ea93e6e8598c189c5f1dd41928aa1873a0a0a547c96915421e345474afb8c56176c0f891c0951f3d2c1e241f3857e48dc0f94a5f80fa051a45ccce1207e25a421690e702da3c242b3885d066200244d986cd0c5619ca110c1f315a64c345f1409b962e017402c807700f2016c03a809b24d201e403b807500ba016402d8deb15f1026e52f8afb1a16338442e83e7066238bc5818b1f13ca21cc3d6865104422c1c54f809b151e325a04dc07900ee01d402e809d00b2028402d838915c6462457b8aff0d522be436b875f1172026a54fc0c706ae2a3e10280248443338442e83e71c5e21cc32889e50f5a297c57d8b03153e0e2457180330c2e0cac547822111bd2a7e67089e50f5a2a7a4ffc4dd0fe227fa717cce113ca1eb47e28657160e2c4c54f838707060e245738af315c61dd4192889b21963bdc9da4a9f9a16325c102902094bf33847178a5f0b962bfa52fc33107ce197467089e50f5a2c0c6858cc310ba26cc52f80cb06ae08143908b0b00663e6c3a24a5f90ba0cc44d98ce113ca01dc03a805912d2297c4838939028e07ec8e04a5f90ba0cc44d98a9f14be49c44568713161d49c63888b0e83e71c840f95169898618543004e818aca158c43a450380963a0428185610abe21d27fec89915610ed61da8c2e99730e6c07843b5876a213a50ac0551ddd0ed66178a15076a2dec68d803326de0aac612857b00ce0df48b48cb91efe47847fe4cb9876a2dec68d803322d232e49384ffd97ae30c46038c2b0d3a0c940c4847508722e5460e870f1e9a482250ac3b516f6346c0128227142a30bc0198cb90e79346e7fe8b5e876b0df41da9431045628540198d1b285e019c8a45431a8620da21dac18d286608ac039857b0aee0ed2a19c37d06c250c60338024a85f346c88d8067242e475c0124d1b86fa0d8a65cccb906fa0cf41c4838726de2d045af8d1b17ae47843418227190a30aa68dccb91a363dfc77f942d9786212c3af8c1c9a37177c2bb849b186230ac34e8325031e062423a84391a362e521f2c3e50525476e2a09326907f330c6708da7107e49528c3cfdf230d1a9635291da8e1b1c3419b894ea7a3063c0c593d10a920312018d3b5006113ee3da84faa4ef0b4c0c58072852f200c3d2829724ed44e692587fd085e44e2943c7b9250e4a82a14cd6f2351509632e86b31f65505e2df912d8982148a878cdff09361b44896825e8fd3480c3e591350e7a43c426084b7012a1fa4a0b541d888a006208dc1cd0716046a358c4dd12b2342c50292790d61506e0ed93cea82f1e943d485a30a95504632e93e38d6638929c6c3cf088a110c00c535981f203dc6234ffb9ff6097a983c0dd01894c0e73e8ca322b5491621881c3248906a607c81a8a50f310472a4c718eb23072559cab3055e192432685a100312ace0ad8c7086ff0dfc185842f0ff22aca7a7d2c711aa42647a75253a08233ea8d6c6a91759441e06b800b235940ee26e8b969fbf39ec20c8e7b04560d9c73d822b0d2a339c2fc874298ab1f847ef8e7b0d0221dc1158c550e853f7e69f910719cd3b3e33188cc94c30c0c5304d99850a0f52660ca552361036643592e910d603646604bcf8ba61ad407c860c8133197404c4bb788ba0c1c41b4acf874e366214fc4311d9d036606c829f1fbe2f3c705935920762edc567884b109e1d5c8f4837d0706494c8ef94111c724f8a8efc0511d82171430d8ef50a46124c06e90a302653f7e06c829f20762edc567884b0eae47a4427837d071e0e0c9ac92530c323f7a8c1c5a710153f7e8c1805101d6477c9838fdf239a4d7293cc75105da1d3293ac43124e940ee277886b28364ba2709c39b198d00d601a887281b321ac974942501b24c0a546c0df026503669f1884b285a21ac6609417282213bca128a8d283a2b3c8f48759064a302c58587b70432213c52d837d13de03641ec886d2076438c36988ab038226dc23a85b30afe4ed206cc86b285a47a4a12875919825044a0b8c0b043229546708acf064a1d5c94387ad10e6194432b8e1301b220d42378c9324f2202c2d18646a4f34cc493c892681b32a34a12875918161edca0e8b0b285a5044943886b1982505c10c8a5519c221cc33688ab1192195c70991e9109e295c52d89ef12d235941be8ac90eae2b3c3d685ad0b76170436b81c1285e206c06c93b51d5a03d48fe860d0c2250a44238ddd09c640a49c6542f864a4494a13830308f9464644d8325232150b6435942d282913ee3db8219219a13ec51e542d959e226ca1287ad064a4644981d303109546462e291909da7198c769542ba39a416a40ec1db113620742e193cea8532e343d78b88a83b1ee43da8c0a86df174c32b836f0c1516c60478e63031a1a7206ccacf064a21ac3d692e9006620d406c9359073a2b3ca0e8bb70b8216ec9da8db524a6485c4f385b1030a01ca06ccacf0f5a0c944938033106a21ac974839d283a2edc6f98dbb0b7609149da8019008a0362a13c8331dee202aa12cc090f5e3052a11c04b00d150863c38634a83f0c8c8e6541d89de506e42594199bf64c0c6045411a8222feaa0bc6a928224a02a0ad2e9282747a442554118f5e2ffaa06c61b21f5458e35e9162a7c72f843d78bdc979f2f3c3d78bca976f2eec3d78bb6a76b10fc2208018a3cf)) (q (ReplayFast.packedGroup 6 0x2aac5e9838506a6031c8b48bbf0096099c766820d0b2a21d4330855f17ea2f942ee8c21183218fe3b1870f13fd17763e180248b2b1eb439f420d8422083456b86cd005a33848068a5f127621d45f2927d21f10bd6281826912c621ac19e83ad16b6226c1ce82f48a0709a44b186cd10d60eb427e884f11360cf41be82f5020113f60598ce113ca0afc42e83e710e6159c016809b12d2342c1988e1100ae0e1c87383531d9643e42ee85e30e2109a63ab82691ea218fc55284db00662cc226dc0b319c2279415f885d07ce21cc2b3802d01362bec76742698eae02cc016809b12d233844fa885d07ce0cc456b8b3d00662fd41348b5b0eea1de46078bbf1832084c1058f8b0e0e26cc6ef85db1e9624e446682930cc63762134c0b300662fd43ab809b1a16338442e83e7066208441c28c0f1d9a099c3b98e4f177e30647408661009621d42b0855b04d2136c35b87fb0b2a267427e4269816600cc685833107ce08446078ce110ba2fd404d83851d9a099c727866110ea1ed4106802d15ae081c60c8f8b115a24e44b482930282229c4da88a90ee62efc0258e810eae1b348148b09188e219c16e8269126226942814e4f95ae00b48068a5f9f1630624b1c89b0b7a258c52f8ad70afe024c059802d0136338442e83e713ca21cc3d68567057e00cc5fa86631eb63d5461090f927de084441b8ca1864a2d6a52fc0b3005a026c670885d07ce27944398567057e00cc31f8aa516622a3c33190f9119a084457d49638b7a226c059820519c221741f389e510e61eb43288ef710620c8c40085a901b237f44b1874500e6130465049638b7a226c4b18ef70e8a0c8c26291cd1bfa01ca4b1c7d90fca47346fe4929805619bc2f18e4f119920e609681310c362aba389c1e303f6073a388c62b12750bd619293b508fa46240ed91910032015418d41fb8b7a3bdc41c8ef900ce3fc2059cd0b06620f9c1ab802b1cba026c4b48ce110ba2794439856702ee07ec38c80b305ea22d487c890911ce1c441c489b30f1a0efc1e2819f015e3ac40a34711866202cc04d8ce110ba0f9c43989e50ace342c1ab802b03f61c640bb82f51f3643e22eecce113ca25a442e83311366015c3c6886685eb342c19883e706ae338442e887302ee279472e8969056e2c641e2819f015e177432e926d028e241c4b182f5185e10b438842f59a160cc41f3835719c22174439817712d2279415b83c5015e2c640cf85dd0cba051c482926d0cce177c3db82b1016607ec17a8e5d013621ac19e83871b6e04043ba871316662ce491c8b291e4624a48d980188e2710a442e83ad0e2644245d68ab520522e6c6b38a108e27199c2ef885d10d6301c562902902b2359c99145dd9a160cc41f3835710ba25a467089e5056e0f1405781391632067c21487b703f621cc0bb87ad05ea031c72e886b067a0eb42ee83871b6e0e2408080d711c2240c0a3862515461c4c5968b992212147a4efc89b21951c4e3ba83ad0e7e1cf410e84bd018a428c0218b3316722ca49f7889b26491776685833107ce0d5c42e896919c2279415b83c5015e2c6443981771cba30bc5e9842d0bba035c47189610e23015c1ca45dd85ea33844f287ad03f62c141988969163230bc2168ba90866342c1f3835710ba0adc1e280af0272067c05980c71cba0df404d8109070a01545ad8e2f0eea087439e831b183212f44d987130e22311c062857f00860062059c1fb1a160cc41f3835719c2217443981770ca227942b387ad05ea031c72e809b12d2178c05985dd056e2c641e2819f0c56051c483890311ca277c06b867302120e243668bd317ea00cc80b8d330c45177605985e30e3205dc32885670f5a031c015837d116a43e4473878301ae04241c48381070a2f4c5d48b5b064a1dd430185ff0986015418d94271136188a0fdcd0b06620f9c1ab8ce110ba21cc0bb89e50ace00ac72e809b12d203643c181fb0bc602cc52f80d70712043c56b8c2f181e17944688c19127a31cc1e091c105263d6c00781f50ff6177431293d49b0b4fbc3d245dd8ff62324421893b0bba33142718a5714061d52639c8b51212194409c862b1276051c5fa86cd032619246c286c894bf338442e83e710e627942b3809b12d20cc447088e7120622d42f282b71632304c1e284350c56051a0fdcd0b06620f9c1ab8ce110ba21cc0bb89e50ace00ac72e809b136607ec1c480c915ae303c8078c7283f7217419889b319c2279406c87831a160f9c1ab887302ee159c015809b12d2297c5648c1321f20adc58c83c5181202bc3898711116222cc48488e7127a07ec758d0b101ad297e670885d07ce21cc0bb89e50ace00ac04d8969066217942aa88b511a22424473893d220e0a4c32e8a5e85eb0f9c6858e5d184e0e2459d8db7174e0cc41ab8ce110ba21ac4398651067a4c44063837d261a3ac40f18feb05ea3bc2986c5ff0c323faa91bc6cd1275297e670885d1b4e0f9c43989e512d20cc42f180cb1366051c0cf8a5e83f710cc21a81fb26fd297e43390e714be07ea57dcce110ba0f9c439866313ca159c04d896906622bec91b5271a0da219a91bc1f313652a3e04d8ce110ba0f9c4f288730cc62a3c9c94e4f9c9e26ca547c567013625a442e83e706622a3c57d89b2951f217438b87b7151d462623b927326ad311e56b8a95188d408626186029f8b) (ReplayFast.packedGroup 6 0x4a6c04d923b0a8210f49934177985e0aac4154147828e198c33088d0828f21cc43783f50f72234205ec6151a0502ce03991cd1a01026e88f84b2810f1f943ec9374800f0f9c198833d1a1602f4617800716be346c6578e1106a6304c0638087013636f47978b4117ae185c8b48aaf2109026e19e80bd185e001c65786cd1a160f9c1988d1b06a602cc5af82071992384456f802d0136338442e89e510e6159c45a90f913c62a3c33980cb1251021e19e80bd185e001c65786cd1a160f9c1988d1b06a602cc5af82071992384456f802d0136338442e8bad13ca21cc2b38177116a43e44f18a8f078a19cc38a8912800f02f4617833d000e021c3c04007841a093405e80b3005a026c4b48ce110ba0f9c19883ad180e2a8c4f28873057e159c45a81f3121226cc1108007001607c49854087817a30ac192820d185e02cc04d896910ba0cc444d808706fa0e245a09109276a10a4389886721ce00cc0f882b517f2050c17a4087817a30ac61780b3040a342c67089f510ba0f9c198835309fa051c609855f017a30ac0a38c130eea0f9c42e89f519c202cc1028c2f1a160cc41a984fd1786031c44d8325041a0934016809b12d2330c0f183a922121c4c13d8429010e219c0dc81f1056a04c410b861712422f5c7a6915d11a1051e05e83e710ba02cc6158d0b06620d4c13380af11360c94106809b0426082c17a84db16820ea40a3910889b70cc442e809b016602f4615820d0416342c1f3835304ce02bc10982f513ea33841028c2f09fa0c9408484da89fb031c19291910ef21eb46f98875168219440688bd722d2185460986050936478c60e42679a160f9c1988353018e083405e8c2b185e02cc04d896919c227d442e83c1238210a40f882b522122d0413380d117ae0bd427e919122d218543d68c1310ea307432891e30a07126c30244fd88524424192820509b7015455042f5849a2b7c01689f50eae00cc3ba877917f2304c5e18c1d114a3e2c6ef8c5084d3185487d420d817a30ac61789691a16338442e83e706620cf44398ae902da3b2c60383c107124dbc2149109168102f6670885d017a09341348da709b502f610680bd067a3caa134c20d19c221741f380bd10e627943d680b312d2342c19883ad049a136c336816d1d96198c1e091c107120e0c5ce81f116522e6455a8b9f0c2e2e6c13482f52555136e67080bd13ca21741f388730ace02cc15f802d013625a419888b503e624244d98221086a10b455a84db000e002c9c4422199c221741f38873016625a443390e703e218ac003420d99c202f44f2885d07ce21cc2b380b3057e00b404d896906622b5c5d4842d10ce439c0f8816d11a222d44648a2113c608344d9862b1f2e001c12688b8841b0afc390878d0f79051e38993b4817b001456b820d016600b404d896919c221741f389e510e60afc2b380bd028e219c0f88221049a084487c878d078b02cc0168ce113ca21741f388730ace0afc04d88c906620cf454789b3195e3e5c91b422199c2279442e83e710e6159c05982bf005a026c4668ad7066207cc57d80071365051e059802d19c2279442e83e710e6159c15f809b041a001405e88b512ca239c08484491a160cc402b81f3072a0d4c4d985e3110502f661389691a1621741f3886b06620cf41d681650cda05b47658c0307820df444d81e308524baa002c20d016608144b48d0b19c221741f38331067a21cc11080050cda198c0b68ecb09fa0f040808429064a277c5f580331be601ee5da884a800b33844f2885d07ce21cc2b380b3057e00b404d8969066222d446688d11212247c49e8503001209340f989b3000a136c003800b03e20efc1e28435028d001e0598ce113ca0afc42e83e710e6159c04d802d11a224f4466891f116a24244b48331042e372414980bd028e01f40cf9270800b21741d6800500f6001c5628217154637249ca4503816600b467089e510ba0f9c4398567057e026c45a890911920884106896906620cf4366889b03c613f40f9884f1366040467a842910ce439c0f880bd0c5624ec0a3807b1f2d088667089e510ba0f9c4398567041a02cc016809b06622b4c7f984db0442140c2ef8da703e64b0c4d9450398022fcc5698ce113ca21741f388730ace02cc15f87ad005a026c4b48d0b06622f4449d861702da47045f181f104d2303417aca9f11bd09a615f802d12d2338442e8dc90e420a4c4d9893d0bae175445942219fe62b4c26d8ce113ca21741f388730ace02cc15f802d01360cc476a88cd1192247c134820b044109a65f987ad040a0094606420d841a3524613420d99c20f9c1d6820d04d2002412682f50a062a8c56284da8a0736d459842f5841a09a40048ce110ba0f9c43989e50f5a02cc102803305ea140c74c82410abf015471745038cce36d459942f599c208344f287ad10ba0f9c439865101b208d4134800900660c942b380b3057e00b4102809b06620e7413d8245015636d45528b33166a3b541058721119a22b44d985d5165d09a6670886b041a279442e83e710e6159c32880b3057e1eb40168205013625a41988f21180600cc8558ed517a6234449e826916b607cc19289b3073a0a0c13d8055048a090460792e90416372411a8293015631ca134c33d049a32ba106c0b3013621741f3833104d2140c17a8b3d19c208141088c0f1a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ae01d826a9587001458e4abf80763f5a55ec0051e792ae601d800520512ad6002803b1eb524ee002893a956300ec57e4a6b807600145354aad8076408a008c03b002122c601d88b0915300ec4544aa9800a00ec7be48ad807622b2453c03b114d2a9601d8005188917d601d80050be92356002803b11a922de01d8005116d233e01d8005119d020e01d8005010522d600288b491a300144684065800a0192466c005119922ae00288aa919300144644aa18076327a54fc0051611232e002803b11952a3e01d80051b35297e9f78f0e94432e7c8d68b9a93ff32742334971a2c638ac4b84979800a00ec42b8d670d661974879888f04324edc96388b7136225e46b1825f1ff62734252911092f3001401d87070d66197442b874b09c24a1c29990650c6a1eec4c58a4d1295258e26e8d6292631d8c6a9492987fa4f6219dc03b06751d9e3b38f8f16a5244e30d932891eb47349e291ce91bf1de428c48c7a43a01ca45ec0dd06c522e617893c69167409c5ac48a583c6503201dc03b159921a64008f1c90cf08a48c7885d8eea08a42088c84902f1f5c773403b80762afa01fcc5b054a3a2201dc03b15bd004e11480130e8900f612082271cf500ee433885d1586174c40b803d007600fc3598613139a27446618ce1140a34145688ad70ebe1d843ac8ad315722aa456487c314262c145568abd10d22b6c8dc8897109e0e0c55a486990c2197442790af069a21ca433c84b15ad217656b884b15ae21745628adf007e00ec35486111bd62b2401e89d1140a341456882ab15a63c8c40b875f0ec22ae45548a13155a213c6da8d7906fa2a9455a8051064a4ed471793310032075c0818e471d5e065c93b485d95ae2b7c40b803d007e2b4c7168ab910ce2af442590c3109e1d843ac89d115522b245028d0515a23c0c8c88a1310b9219e56b8fef1bd62b2242ecab507062ab240bcde915ad1efe2428991135212c43d785328f7b054c0624781a8022db23a7c7570e7a30d20a6c2a5053a055c0a6853f00e51c86049938c806f1f1444b8c9b16ee1d3c390803710fd1d3e3e288971936303c43e8ca7191a33443ba856d27e11c863e28897177e21fc44b8ab117a612ac60c87070f8a326c5bb84031722362c1988bf50b9a21a43a78721064a253c5ad89f31c291d3e2018b9119a2362c5fa8869112e2ac45e985cd0f8a326c5bb83310956306438385c32226411a390c00508062e446688d8b17ea21a444b8ab117a617343e28c9b16ee0cc42a983d918321d6c25587070f062a5456b92f5185e1fbc66c894f109228044f9896f196e1d343a7872f09ae07bc1098f4b276640a41e0403799a2225c3e285c12372303c60c803716b61de487f4037985e365c44b8ab119a2100c2a983d90f062f940028b9110c61d74108833117a62a5443585cb091a00dc4a78cd912d62fd44f98953139a2804359872d1fea2aac1ab924b240e1efc06582b71f760efc0d1935a8e2b1de489247138cde22f2014c0050052231c0274039800a00a401c8c58800b001458b467399a221fa2f1c5bd1df21bea2b8c5bd003113f6344908687c73f7c30184c5195a0d9a050c32501410b2e8c88cd302231f6c66840a1875236ea03cc40300d61cdc43f407782a201ca03ac8990806144c39b888080bb0b2c900405b83c60e7430d8777251201447788eff0206505c039818b031a4e7400c85b91e3e3f62002c005109d01661cc8570800b01e403b807500ba016402d8af910961d5c0028af307062bac1be83e315ce37ac88b8b0a800b0014589409d84520f12002c4fd02222bac1c48ae3000a2c6c44b83e315ce0c9403c807700ea017402c805b10961d5c2f18af726622be46f58b0b013a1f54a13409d9ed23dea002c4fd160e2c7c8fb84fd160e04445758b1f013a028436b88570712112403c807700ea017402c805b13da27ac4f48d65000a32f4447888b086e2be457f897911ea212c3a5901882232c3c58f83e315ce0df427e86730e262c6c42b8b0700f201dc03a805d00b2016c0888657160600cc88b8deb24d1044627e8b0706fa0f8c573811113d633846f5887316160f6465d4713864a484420988971af611fc220923e8ce70f8c57380450ce513f627e8ae307120e3c5758af316260f8c573807900ee01d402e805900b60c9444d884b0eae2be43ac8b0b045234bc96047118eea34ba339caf71096178e3af8b0e89fb2c4c1be84fd15d60e0c57983e315ce157e192889b22124ed46f4871289fb0f8c573855f09fa2c2c2eecde9222d157e1f18ae70abe1de4589455f87c62b9c8ef8b1289fb37ec57b44b381d638fc112922887c72c5c03a807700b601e402c805d1faa2be21e2c413257d0bd625a85fa852f3db41164177a40605dc9fc87cb0e7a44d43f4856b264239ec98741779e82475204dc2c91cf1009617a8177185e026c415821d0049026e04d8177185e4a7463880251825026e6158177013644d42a0826721820f145bd82f5185e0c941f1806d044e0b4c14b8c13003231c48d58e47090f121c42643e396f605dc133823500e6054c1f184b31682136e85180c4896736d461743e3985e036c1f143c585ea05dc6178c2b1ab620aa17acc2f16be3f5460e4267876a205a110d0b90da508360ed86f327de4b52103c3a5039d07ce2a482350be63dfa04dcc2f185605dc41583b51e46) (q (ReplayFast.packedGroup 6 0x270c5438deb1096126c5f6875704c22fca1fdcbf51492295c439834d067e37e44df894f10961d1c72b8bf885bb270c4a883431bf10ae65fa8b4f109609763b08bee832b3ee492c417582ea0fea0b7c3db06620e0c52b8a5514ba255c4b488bf1b6e0d4c42683bf262a115c15c845504ba05bc16e8195128d35e66bc8bf488e711b42398368a1db1d645f650e98752036c09650e783764f7a861c5fb0bfe12fc0718072a1830f8c2fb8742a1731d7c70d4fcf8e0e348c93c8cb281ef0cd407b80c91f9d39462ff85fb01d213149804aad90ae27b45248a571ca21b444378873155a158456b509f898a461a554c86512a22aa2723cbd30b9a28c2429c37d222e00364299390800300340008e46a13321bc43991610582159404c432983c60e6c1fe843908f2226c19445dd9832213c1be8c19071a17745aa5091a322442431050258c06031c81250818ee6130c30a85c520a2148c1138052a0a318548e69010a09b16dc99880188cb714a432d86349df70ea477d5029872e170c2de93b52695409e44b839f08bd408e91a8e78a03f0c94516482788ea209c23c50179bd6305280ac1cb1c3d403e42b89fb11c640fc52689ef1492255c1f8900f00160ccc1a98e0d01ad403e81f8a43130a215c4478431276e0fc44fd85f5120a176c31b8f97123a403619a81448483089c1204ff58cd64e8a7f9d3b712ed3fc60e1843113053fbe45689aa9bb31acc3838c951ac22614564924b240e456c31a84e11bb13f660c687049faf1e9487488368e3f0764081813486ab0d544a9895b129e333c38f85ee9efb1acc65e898519f227ec31b89050289391e72384b099cb199c52b8a5514b6270c4f78ce51ef93e962e68a49148629344e1898513de17ac31b8e0d1b5602bc06a4fa38d4632f44c2888f276e331431b819f12ed3e6e09c8d2a9f2f02bc0b481449f1f24145524f8981a200ea7bec6d3039a00ea7bdccbd130a42427b8c3eb15693da64318339077222a444986b915493d6e297852905122bfa584c9cd1aca330c52b8dff0bd612945844c9f94ae327c52d4f5582ae0f427a7ca55131a295c4e1865f0bd605a431b49fba58e4edc552424b848a27ea0e8c24b03a138be56f88c8922f3434717424b919e245a0fec1fd0495125624a873c9e971f5c8a44f47926e2a927a2c0cb01a62bfa7a0cec30f4d3cf685480189e5f03a47974f3193ea1cba797c3a925fd3c860be80c49e0703a40c48ef0959f01441d3901f159d3ba64688948859b01441d085b70032091c1668073097e148c2b985fa951b040c61e45b780a20e842db80730b3212d4166824521462a32166c27f059a0a022dbc4bf0b6e148a773cf1f04ea1b240d881349d9f0e847784ecd8ef2477a758d2d50b7a170ca0d8018993f270c6b28c9e89f7491c27d4e99914e3322740c18d08360d8a659ccb30be92b964c689cc8ad32b94127856882373344a0140ff839a0e2c08d80ff023926be1468289135d39768d7808a9c9f26642fa4e4780ca265271fc1bd209938c68c587aa9bb3376429946958d2639ec43d9192807b1ddc34a8ce7007938be46a8fa49c57022c2ff487790ee4ddc3e84e158c06131490b4e11882642026eec6930fb612fc98b4d079a52221c73d83231a0d37664d48aa49b9303ac1d3822906c9362e2628d8a8a0316242c085009b831dd46dec399222d266e4cd92c09a1303b468480729b7732fc3a14daf8ee60902517ca2f16f53676262857c9b37186430246ed8dda006240bc2290732205c88e4d8b8fae1d12072c21b0461030e6c580e50186152402f91e1053a17cc16b90509b170394011815b01221bb62228f368a9b0364437420182b6024453383d11e6e4f4421340e582b60394376844514cd039607281bd037645ac681805e81cb024c7c481bd22d6017c2a6806f02b60f5c07282011dc6056c9338603037606f46c5835d06f5362e0ad92670bf6180c0dd81bd01de04ac1bd4d1b985a37246074d0382b60f44533854105e64f440394cf581e61932669c2d3043e0e6c45e4cc98f6e1ed44644cbb8c7a18e42ed86591199327e4f790f08b3b16748a04c8d91622422639c3ef25b531665b485d316d52bfe45388c8895712ac648872b057e2bfa628c8d51191051e8fe8476800b00140a34c47800a311a04cc00521f100ee01d800501311ac6002803b0d61311601d800526b113ee00284fa987700ec002909e963f00ec0028dc0963b00ec0028f4e935f001401d89ae8947001401d84a28b27001401d859292ef00ec00289769637001401d914e962f00ec0028ee89627001401d8e3092e700144b942cf8076001416743dd800a0f72587c0051e8d1b7e002803b0dbd2c2e002803b2019161601d80050b092c2601d800522210c36002830c848700ec0028242960f00ec0028f7086f300ec00283788d33001401d8698960700ec002929495ff001497d4afd800a4e4a57dc00526b52be601d8ddc95df00ec5774af78076001487644ff807613fa35fc00500761afa318c005007618c21fdc00507f52bce01d80051875252e01d800512952bae002803b25c92946002803b14a12b9e002803b1b5d2b8e01d80051e952b7e01d8005213104ee002803b02752b6e002901495af00148f24ad3807600146ce4ad1807600147984acd807600147a245db8076176a564c00500763e8a562c03b2201) (ReplayFast.packedGroup 6 0x8655d8e8d1af200841bb4a478546474c2bd8e4086ef3a3455d8c2d018a0aac87c8c4d148e213a155ccd71a061b0484b82ab06ed008655d818d103e335c0108c4d21f21d943609386903f30b455d884f148e037459f838f103e2eaa523cc2d16f239b40808a4718513a3655d8c2d0c9a150455991fd22364a7a681d1c7186249ec6168f2323ce30c493d8a47907a2aec8e3805f27de2b8400c8c1b1e46291c6084c499dba20c2523cdeb1859017e60d8c2d088a030c0ad8c4917aa0f441798a670d3e1b0c0dd8d0327a22f9c02f8edd00e615dc2b98a47109e097c1be89d106f6281411b87a30fde1d52523c03309a206cc52388df0a3a0314094861e95c30a8c2218ae0989f218431e4143952a2e446108143027a14a2223cba90eae1d845a383a100a2029473f8245043a09fa052c75717521d845a3933100a210a430d8619014a111c5be8bad0b762e7c5108b9b17321d5c62784d10e961474448849b14ae270c9b487d51d19313e5d68c9b1d0a02347918c4e9d1b1d5c268874b0a3a224424d84c114ae47e44e188850ca237fa223c75726620eb42234e7f8eae2e9c30d8a21173618645cc8ba3092612dc260936301b6052a249cb9f04c21cf45d68ba5189e1f5410c919717550dce028933106e639fc122849305d204d404981d514f617049b144938206124a73fc05104fe0dec924821d0927029474690a286e74cc40288e7f014a0ba42dd859906e61484249827f043a428a880c619236d43ee1c18db5165131562048c54a1871d6c92b50bd89ba174c707508790c610b47ba4cbb95c61952288c0070a21195665d86550c7126be3cb89af0f29413635688e8958b3f74562501d82820f0a807c4dd19353ffe0ff93729e8f3d1c1484f798ec64a327a8c57b27513b662e98fff0c193b462b586029af319fc8f091fd079135ae4d18b0299373b4454b4bf79db201ca5facbfd27062f325f9c15107a92fbe4bd89fa97db216c1f88da31c4a387c52187fb039632f4807844f111d2f1e0e3843108ad2ece06b83568a5314bc2948afe973b39ec17a4b8586420b6239dc3d923f211742a981cb11910f8e30183e3098a1cec98740779e3a34ec3e18c9b00ed2dae4559142969f1f0c3d28b050f463b0c93043fb95860cd41fd4b31847e07d40078dbe857310248c7408d97ea02345ce8d7916d640741c6838f169e2cc45fa884b0eae4bc415c4a27995a4fec51349fd873632b49fd93f487974cac25742f99fde14c212ec885079e0a7473d4119866a22b2046cbef023210e45f983cb17ee35ac08c808d112e100c9d082f900d504665fa8119178e2fb208ccd6b07962fdc12e8b85011a32bc7a88bb30eee1fa45f988970faa0c9408c8715284e34c41818cd100e627f44434f519c5a2fd26b5c3cb1ad62fda77ec7a31d8620d2727c61905e9097612e8f7889cf393c2734e2b88263bf26b5cce317e5069e0d181a71f75326e88d84c50e860d7c30142f585ea430a120c77704812fae17a8e2a97b342f46594811873633cc07890b685732f645f6408d97ea0ae40468b9d1af2326c5b542b997ee0ae4427408d811a2fca1fdc5d713650446038806f0c2e48c2046c111011a0fec408881311361f6c6948cd10d22078423d87010ecb0c0c0de85a9003102365fa8d6b16d602345d99191169e0e1c428808d176646445f5408d9ea21d945fb808d209a2fb2046c89b1ad62dac5fa838707122d3c598910903c602349da940f1dbd41368a98bf49dbf226c76f811a8ecb2fd45f6876520993d465fa8f510ebe2fba7a8d08714722fda388c3250e2101de3d1807707a13af62e28773106120be03b87a2822304441fdcbf707970ae480e4111822228e45f6411182222fcc0a6889b079620bc1fd86eb105211ea417c3cb17e6226c0888bf52046221c69481e108f211ec1be83251ce62d3a1e5cbf311362fd46b58b6b19a2170c3ed83cb106e1d5c1928f51169d053644d814d19a21a3c2e187db0e0211b441b414d913605341fd8d2910523af21fdc5c31136454408d882f06d5053644d9023110e37f4694407785460a740a680190a7646d403b411197ea35ac5b5901d07f60e1c1c48bf7169e2cc49da811117e5023644c868b0d2239e434784150119044644c83250b7a4b54088901ea1f310ec9eb50ed800e4ad2843cbf5209b0ae44264d6b9ad60ae45fa884d04bb2fd4826825d169d41365f98bf517de219c8764f2f864a0e8c23b4e118f7222aa6dbc0f11a5535ae5fb8c9b9b2a2fca0f3c8991e76326c70882d50fd506b61cb93b508ea079c0d6809103fa0dea5fcc08f0d1240a45f8889b210e1bec0ed8bf908c233a4122810706f533a66748e2a97f3023c1928477276a4ea43714bf183c6185c27e92170b2d2fae5a7825d17e90ae65f582b897b32f645fa4beb97e60fec5fa8beb176637046fd8bec97d70fec5fa805917da2f665f78bc78eb23de2567ce9d1d592a3602289478c322b3c37b43fb97ea2dac1c1838707122d3c59883fb173a251c30c8f2f151a2c8c5f942cd8c323cbc54682cc964718643bc904c951b075c546494797de2fd47168bb28abf0bac659451f8e5a0d2c43843fb8a3e0fec5f7451f97ea0e245988387169e0e0c5ce837d17e6157c5fa43fb9ad62f645e3886b17d6147c1fd8bf116461c3c16e8a5723622fe21fdc86b238e2fac5fa8bd907f6))) (q (q (ReplayFast.packedGroup 6 0x22542258018802f3ca43bc933100a229041be80170066062438f85c51dea22541d9844b8b4e16944188f5d25fa1bec3e287ea83132d8c1be8f29002e2904019936f16da50045b48453076a29b43ce818916ce2dcc2e58219219e2c3452b80b71aca112c12f445396d22db4a008b6300a21de45b08a2f10c610b452b8a5b1aca27bc6f58b6f0f3a2d9c7428fbb09a203d42908c3d0b5a3a6a019cb7b16d218645b385cb16c6186c5b6878114da04242778f2900662dcc5a68219219e2c346b38a5714b602dc4e18d6513de097c1da8deb1b5613842258b61066e22a445388ef11c203f406a91eb0fda17b43328eb688971f54270877926620eb419d81ed0e7a065c39f84b723f24d8c7ff8bf280672d8c794837d00660ed40c4c7c500a21de49018261032e087425b91f926c6428c44280db031204b2019c7c516d218645b38b630c361e043bc8a2f14ae35947dd83b501ea480c0cb87e9043a2c849b180db0f79005e5b1876526de005c30d861916da114c5b44017802e4dbc5b1844b16c21e84216808d152e2da200bc03326de2d8c3b28f290ef24cc4520801716da0ed45b487c3160a114e71c8b66889700cc9b78b630eca007479480510ef20df42298b6d16d23b9ca008e391cae34845b387ef0896113c70f83d321fa0232229c03326de3ca43bc933100a20df438f85c51dea114c5b483b325fa13a42d2859d08522a5c958808c8f4300cc7948779266201441be87a1145e1a7c3c0871f0b8a3bd41d9852309d2167c7c28f23249e13323d0c765003a2d8c5208a55002e33845b693410cce19441da901116cd005e2298f2916c60e3c5928a4106fa295c52a8a5d1386338445f8e2d16ca014430d871f076616e45b1838f164a186c794805100662da43b2837d26de467c78f93970a42126c274859f002e320c8518133018e037c6778b668b3b0df478e90a30266037c9f3401796c62d849319343085a005c32887ad0df61bf444f81c1106a0c1c22c44539e522d8c1c78b2514820df47168b6500a2186c8cf871f0b3a0eca019c7a11f6a00cc04683d316da2dcc5b1876514824dbc51a86a314b638944f784530da51e860198fb50f4100ce0198b748f432da45b1838f164a2904794808d18b22dec5b9870f21e61acc52b8b011aca2d94028861b1d92134471e8b7480672dcc5b18765071e2c945208f2906fa4dbc7da87a100661eae7168b64806700cc0288ef50b8a186c53d85230d82167c2d392fd1efe192c37e817d00e6130499e47a196d22db48d88e3914ae2d9c50190b9076a2d943cecb050986186455387e48ecb2de4616838317551ba6431888e899301cc070931d1cc608ba226cc03185a2f4c3338c2f152a00743c18be513ae172c1d58fb317221134046864107e613242a988c91832359c3228a5714aa2b6c4e18ce121322a1a322c29f276e2352320c5cb0cce21cc70f8a49148607340e389c31aca32f467c85eb0c1a4004284d3b715f513263338a9508920c5c1f992f70852223c7428a5714b6270c4f78a8726561b44278858316d511362e58667185e1e0c672829f111e13245698a4313d2113443944c98cce30bc7d98b9119ca223c21490f30fde36849db85cb152a359c5f789791e32238c6078fa50f8621cc01090ac891f2a146f58a88834318d431d81a121b50f4e5bc865716d90ed64278deb07062dba1d5c3f520290dde3dc922d27c227ac7f042ab9e5a174c05b9009130e262c31b42678c061bdc264423581fa138445888f284031de499741f38ef2014430d8a7a837304f446440c387421de40288ee680bf30b46108c0f062e375a021cc2d184231f4607403f8b7e1472012c3350a51007696b801d238d008641787a4803b2aec00e802101e60a9401287ab075634ea012cabb003a056c01f4021957600740ad81550a9200843238025007f4fbc8e24025904640c2010cabb003a055432082351dba471200ec01d0042215c6178549004a193200ecabb018600741e883d527ca0a745598043007e017a021c1bd0372193c32280c4807f2aec00e8ab310ae099a012c3b5105500760618abb003a215c012803f1576030c1558abb003a215c012804318de44ec8548019037a06ec1004043803a215c0f9801d10ae30bc021802526dd010e0618abb07fa00fe88d84070a8200fc6318cf4803b030c55d8c2d003a2eac7ab838f07062cfc5bc82ab00864c1a00ec0c3157647f42a08c830039010e55d80c3055642a4021801900be44ea155cc8307560bca061cabb0186151c3d0879d07ae4b74a0e41f3985e0ed46098c711099030e3278abb01861fbc34f85a90dd233d43288f7f23c21d941e883d9279209d4062881f10ae00947828bad109e03741c78b4081870a741ea82d70f5100862a480210c99017e6148abb00be3b7468190750031017e55d818f03060abc681801880432aec2a4802117ce15240118651157620f4616801d19ae2eac34f81f3018606f40d881bb17aa382c1e88201167e142424c84d11ac6213c063837d071a04b45ae805f1ea601449b341f399ae2aec0f9882314f23dfc15586c883e7324c7bf848f03e60a7416b830307a500860aa815b14be30a200ecabb00420ddc6bc801c86ef44ec32690f923b5007655d801d06ee43e46818c2886ef2aec6168c4d16f236d48518b3e803b2aec2a48cd7055606ec87c8a470039) (ReplayFast.packedGroup 6 0x2f4c1db8b91180630bc3518ba91842217c3d987b10e122a543d684d30a5a222c52b8a5512ae285c3cd862b0ca219644428d3f116a23441ec8b7711ce24f4148800b066607c41a883570702035a315cc210a5a1a8c42f888b14aa263431a85518ba62f92269cbd3076e2e446018c2f0d462ea438c92e918421ecc3d88a950f5a306410c8a5b14ba27bc45f84d3163d072e0e581c718a1134e5d48a950ca219644428d3f11a222ac1ec8b7712922a9421881c7178e11647fc830e877b1c6c61743b7980630bc5d48aef185e2ea421683ad18061a8c38c92e91842217c3d987b10e122a543d68969131a2c2c1db878f16122adc328862d110a0f641e143b7985e2ea42168c030d462a5461087b10f662c2c4488a57142e26344b483ad0e324ba442f8c270e121eb43cd8b07051a0a3c32886591976195444288ab090205041de83b7154a18ac269857f195a2efc2a88ddc961726344b486a310be1fdc3fc87890f0e2c0432c88ab154a05046278847078d2ade31b8ab7209d2c264238633078d2c1e3cd8635051e176465d4b0190be1fdc3fc87870c72050455dc13d18a124fe42f8789203a2b7a269c7b10f6623344558709077e0f043c7828d051e050457185db154a127c269893e8c5730bc5d48b91085a217c3d987b10e12300c54a8b7706622aec5808969077e4c543c4862b209d2c066178ba917222bbc6014abb885a217c55d8aef94aa4e9a55dc33112d226341df9315151e0a3c2ec8ae2956f2e4419b8142954f21944c68aa70a5e18d2559c4e1094a3fea553c98d136641f419b8ae294f3194443d8c7494bf3ec46ff4799942e2634423884510821e641de863a8fb31c3c16f926e88a71f642298a478fca2c123ecd08120a21f646d74a41867a0e240cc8007167d28be2e68e0921612166198916680672e6c00b8f2917462d8c1c48b29174e21641be8a2f172e1de402893c10c3617142918a7b0b4e13a46c9803325fa126c5d68a471482297c2db91cd1d7d297e5cc8d271ff5290630d80511482148a523cb290b8a186c02887790a461acc520ca4100e6212c2608759174129060ef867d0df928be7168ba28b23185c2c8485b8ea249e4659800b15f5216626893c120762e6a365c6b310b1001642d800486df1a841b740038666000a0d0c84703410eae33683aa855b4bcc15641a9838606a2010d1850041196e432865a8d8b01b494546258c4a1b2a34dc6250d351a5e3128696803f189400f41618c4a05822a7c6250a9d152e312854a8aa318942a841638c4a058a326c6250d890236326808c8c9319240464a27956e0232079c0f30119054e0a9808c8a87150c046467f8cfe0232341c68301191a1e343808c8c87190c046414f829e02320aac1550119056e0ad808c8d031a04046453d8a7a0232342c68501191b0e361808c8d831b04046467d8cfa023233dc67b011919e633c808c8cef19dc04645478a8e023229cc539011915262a4808c8a83150404649fb90d6007476a487390d6007443949af90d600746d143778cd60dda42cc5d316111a6642c869892e721944d7436f90b60dba42bc85712e5000e0018b0e834321040d049db90c227ea399c85f1639128e39984a29227216c83246bf84e21afa471d2f31bb5238632b9146916321845f7489f8b9a3d3a426c3e91ee120be1d18bf88b6f18642db41a98d6a06a2411c38124891b7e43186de8b2322542c8481f85ae40ba247c48f152902ce30a80b2902f1dd49b143e39fbe0f8a3f5c55d1d6d196e2e6865a805700ac7a247e98ee6205a3dfc5650f7d1f3e4898518804f009c62247bd90c24b1a3d0c39b1d9900b60168b0a88bf226422f41278eee049a3c0c86113b500be0178b068ecb186c9cb464f80e24b62325c02f15dd191e1cd8a268b3b0e64760449380ce4432229c6191ae90b2e44c82ca85ef219417b43b38eee3bfa020c61500810dce3bc9330862b01c418a42e98f9e4e6213fc4ef283107566388c2e83a72ed460141af948230620cccb27172106269b78c2e820306bc919408582022d6a00bc01707062e8c00b8383010a38b45cb4121833225da06dc64701190296325808c810b005c1c18f29010a1de45d340859e52005c1c18389165202941238245010a040c0e990a309d201445d385bb0a3a12dc0c44085802e0e0c5d38085002e3ca4052824507060e24594837d012601441748619173228845cd8deb1742124c25b84c126c60ecc06d8f20810b02947948247010a005c1c18ba71e520294122801707060e24594837d1bd6212c5d08e7f06e5029600b83831e520e245948a2117360df45d3933102420dec21480a500324dbc0ea8445003a1d948768b7c814b0df4794801707060e24594812106f62e9c028809305d209fc052884a84ff005c1c1818882432e9c998805104fe040c0e985bb0312014410e90a309d2048200bca410f562d8c1c78b25002e2dd2223c64f011907561c18ba307060e245948f2906fa4dbc7168b97006618645cc8189020628842ef85cb03aa295c6b28da910962e5c0198e7f088e112e122837a83ab1dd45cf91b1174a480c130821d03aa3d2c77284bb098215ac3f791a719ea43cc04641d58eea480c10e82610faa040c9b181d50766469c30e924323f2063444243b3896e036c75740338ef200cc1b981899bd62e82019c7792662014438f85c51dea)) (q (ReplayFast.packedGroup 6 0x30641298a551613275c10c48f3872e3c6c4cd8be511a7306433f8f4b160a1d5c6178fad177d13fe61687ad11e60e5c4228841152a30644338b5b00a61a745e9919911a6266c90b81652252449c63a8cc9172203844df8337090213fa469cbd3167a2a545f289d70c3e234c5df8773160f170489648d3908e21143b1891912c6137411c80cf0162234c7fd469d872e1a72479c3971806199c5e9869d9e36266c26285fb160a188a131c4e5185a21144208003181e300c6108b7706622e4421c8c2f04c61a7432b866717a6232c04683d70c921494142869f18321c6c8df82188d3b098c2728b7706622e446178c2d167a11244238003181e300c61088f30d3a36c45e988cb1a5619241ec869f0e363892465d0411c6d1a764208c03152a26fc66189c3197a27ac5248fdd1196275c44542e18a4a036a131c4e516ee0cc45c88c2f087230b46138b3d108e21040018c0f1806308454a87ad0ca22c1c5e98e3b137e271466189c3197a22ec4f58a491bc23f7400a8da711960f6419f83451992393469583cf11aa060c74e82db05d60b8434e8ead1ffe15dc5ad87450eae098a583c65116ee0cc45c88b3d0892300c3d688f3058f10e433f868323fa145c03983cf058e0a644e580f291e730bc19a8333066230b43db884710822a54351887f0a5218d44c689eb14aa3f746f08ff3111d234e24e8e9890ff30b442388411da60fe452193c90cab2614a1044e58f5a03045c8833116ee425461340c1880640cc43f400b908e210435193ff1115000e3d6871925d2309c32a8b9116121394423865500063084617871925d21ecc3d88c03152a1eb45d480c111a60ccc19a814914ae29744e18d65117e2c1c1a3834301a603445e388b511e603f40054b07980617ac334802f0bd9234e38c92e9000619545bb88d317222ddc2ef871907360db45834b0b8d0a01ca469c65517221c6497487ad1a7e30843d887b30006139406088d3185d2af61ea82af1ffd234e204865118ea26fc0ffccbd0293433460c40c1972230bc38c8c2108522c2c0a48b771a7e10241cd912319e6060c1b0836323163ffc0ff8647012203040b0868482932ea44238c03152a0ccc19a8431085e2c3c0e588d5119e2a944648909157a495406983ef1986270c46989eb02921a8c6d54b0f90be1fdc356888b14ae29544e18a1724aa2344464893d114e0a442958c7896172ea4218842f0852177c4238b910e32217c6018a95167a2c1c5bb80d106660cd40bd8abd0cd22a9401787f70d5a4e020bdc431085e389c0bd86a30d5a3e3c0a4417b81a20e040e68431085e389c6d880690d5a272401c83ef02f52c1e204912319e603c41b183670732462a272c00320f630bc60c871925d219540018c2110be309c3d987090f5a254452b90cd185e300c6108b9118321c6c58686ad0d5e1aa4384885f136628044a88a19160e2c245d4842f154a17d449b899916160a440fa800f1a0a33ac3ad84e496172a944d4885f0e1231e46df800f091228f4682875d19652c2644b8eb4960f300c35185cd16192bfe717888a95df217c14f8adf11192b2e44b92408cab275c32a489190fe21f43428cd08cab1c649748c210f66000c3d687b1184e19544488c18956f123452b4891985e41ec586465586622ddc84a8c2f0e360cdc19c8ba911b2296c4f789d70ca91bb6334921a8cab30bc5d4842d1832308442f812f98062a545f28e851b56138457f400b9fb62f92001c719184e4ba45e98ce30e324ba45e98c21185e217c6138c030f5a2ea40018681110a0f640058b91085a30648668a5512d20d7430185ff025e023409c931b195a12fc32a8be486bb30bc5d48b91085a308460c90cd14aa285c4b48a5714061c6c1ec885f0e121964292850d0f3617ec146828f06ba19242d0869f185e10b46108c19219a297445f8c0317ca2b2c316880b177e186459e81cd0b0e11648d2838b060e16b45ad877910690d760c58b9107b2217c54a8139254a3c341e0931b032606d419c835d06f608dc6828ac317c9196606d8d47011914367d48e6526fa1922097cfa90ad63d940978649261e14340c08e6880171a0444283d9185e300c69f91f900162cf45f2807d0cab2efc316cc2118321c6c4ff91b080fb1864680400b975230bc00584290c5601f452b462b980630841dbcbe5051746c460c407d82121a046018a0300fa2f920f8cf371596192203ecc2110be1c2460c871b2362119c52a8bbf142e377425f85250c061e6c8208e9280172ddc6018c21185e217c7ba8be480072ea438c92e917a630846178c270f661ec460187ad0d460edc1de800b085e224452d89ef051601f47068c2f0d462ea4217889114aa26341458a5d117e285c52b8c2110be2cf416d801917222ea45e98c21152a4d44314810316ee000c1be8ff906f62d6c5f282450ba63864376407d980630bc3518ba9085e224452a898d14ba22fc52d89ef142e295c5018b9117a6217c54a809309a62cf43148b7700060df47fc8b5b183201f45df861916461034781888480fb119c5f2400392ae1c240018c73116a233448485db03e201f2314c4091c25134e5d48e0d18050a2e61786a3085e224452a8a17131a295c5c88c2110be2a5432886591a7e22d44668b7712121964384807d0c5223740f8c02512a101f603e879b0516176c32a900d12a1002e1de871925d2) (ReplayFast.packedGroup 6 0x2d6c0018a950306094c60c826b07da0fbc131426b871607344c18ff1085e0ae44f4897d0da645d413589bd0f810ae665e8c95122e1d8c2c28a3c84a72ddc5d4838b039a2a5418b837f135e00d45248a43149e10c447d8cbd117e343448b845d061a2a920c1cb3d1752300c0e68c2f18061c6c4eb8d1e82f71eb42a985610ace156c3da8c2d23f2221434086a30daa093c31a4069838e2cf40608ba9043a2d6c1c58c03039a000c6108bd300d22ddc65780d1030605ec2b085670aca345a0c1c2bf058234448ba417b985e300c5d4909d066a211c54a82630cd205ec1294069984e071c5e98b3d01822ea410e8b5b071630bc60181cd108e000c6108a95183201a44c190cd0582295c52a8a5b14ba270c67089ef117e45cc22d830b03061bb413141838cce2bac7064069985e1c6c60c8003181e1654115833d038e2f4c10e8b5b01822ea46018b3d108e21046108a950f5a10a42168b91030630b415c80690936012c5df87730e79060e69f8cf30ca204e40c1800b161501a6218842f085a0e2c0e6884710821ed433382b900d2033c0588cc915fa243446a8993001e07dc3568f79096116560018c0f038e2cf40608ba9043a2d6c1c58c2f180607344228c2118321c6c2ca87570ee62efc025887f11a630b4477cfe317c9234e6178ba9085a2e44214881109e121fe4c190cd07b2295c89b836685731edc3da866710fd087661781c7167a03045d488471082000c6078c0318422a543d682b9184e1edc3da8775043a2f4c84e866716ee08a460c8745093621fe2f489bf1986270c65e89eb14923784315c94b219908760018c0f184e1eb46ad8003181e0ae4613862b0eea03041268ba9038e2cf44238c210f5a2ddc18b8333066a0e046ac821d044e21fc03984c50e7921fe3da87b718062cf40e68a9502ca332446888a7129212048c080e302a226040628d6501ea2f944eb860c8c572e441988dc116ed0ae60e380c10006303c3d68c2d057218ac5c8833116ee08a47ef918f218248bc656462b985e2ea43f08c5511461dd439f8b3d16ee0e043ba82271cf622148fc84c5204a160e4a98cbd0c550ae60018c2d185e03045d48c03038e2cf40e68847181e2a543d68bd305722ddc198838101a22e442c18205044e21fc44283d923f20d642a9895b1a16333c4bf925522ea098a43fc6511c4e1a8c367c6871615160e5bb8bd3167a2ea4601858313ae389a2c1c6511ab24a1215dc0f301190ae60e38bd3000630b461780c11752300c59e81cd108e303c54a82290e360ae45c8842d11b23d4c8c78a5714ba031c1ec8cad138622fc22c85530bd60aec334826289e33154204836306c203c455e41c789e2071c5e98003181e1eb45828c2689e32f946018c2f1fce211c6108bbf05163062250d09f13f90a2e4e791b084a730bc4238c03152a05241318a57138649520e3cc2f0212094c0e38b770006275c060884111a630b44eb8be50212211c60187ad1aca183405b828b1a7e13c432884a121c50a2e05b80f518062f941458c2d13ae177c0848ba9181e2e442168167073627f42508a5d1b5622fc6168ba9181e2a546138263277e065c15d82c10c3a2abc53a845889e335943058583138634fc32885e9256e120c3f541c78006275c5f280c11752211c4208c03038e26d450e8c2f05161f0443f88bd14ae29744e18d65117e182c2c185b309e24adc2f686cf068645d243fc335185e12844eb8be51082300c3f6887f1aca234e52b88bd8e36222a43fc3350666211c54a860b0c1a03f447788a909c23062250cbe5108e21044f689e91aca32f467c91630a110a2e2b085670aca438c4e08dfe838f275c0608ba917ca300c87b83350666211c420800318422a54453828b07da0aec61782c712fa128421881c708b1128647680fd15be394c7ed42c7997a33e4322428b97ca300c54a8c2f04c615842b384a11382438a131c0651445094e4eb8be501822ea44208c0318422a541d58cc904a60fc43208c2e84a72ddc333884118420e6c617887f1cae1fdc32240c18006303c6108263058e03045c8828b185a2f4c6178c030cce0cc45bb839f0672042442388451082094c43f89cd13d642246f08509908e21045f289d70a121832145cb9106622ddc1cf833706722f4c0848c03152a104c90883c513fa031c11188bd090222a44778be513ae0a2c29e86850cb10a2e42388410ca637e44df8d61130a3eec31b819d01f903061638bd304c6300c61087ad185e0304616866717ca0e7c145887f908e21144208a5714aa270c67082530bd600541a38b7689ff1c6c9e442c7858e000c607826309fe2e44198839f16ee331c0758e1489ff30bc163826318061eb46c48b7706660cd47f3862b14ae29546b28ce109fe4aa461644ff97ca000c6078c0318422a543d68c2713f62c146648bbf1aba229a163c2630006303c3d684ff0d0219fc1638b9123b20cc45bb44ff84c6000c6078c210f5a13fc5c88331073e2ddc663921717ca234c61344ff8ca2098c42388410006303c6108a950f5a36245bb8333066a2f944eb84ff146e30b461387b7160a21fc5df8cc90a52229c31a8ae51ab913fe09c8651180613fc61748f38cfe1a0c039822b21de0a6454989cb011513fe38d800a89cb1a8c5564263908e21144208003181e30843d684e5185a309c131839709fe19444798bd3185e)))) (q (q (ReplayFast.packedGroup 6 0x3bdc00387570eea1dcc47c8a0114aa30649628a3d16b62efc4498f9304760e140258d83033603242c2414f972230840a7837089b7226c2de85a31bfa0c4a1b8c89b110e30b41b880190b7a37f44cd807316ee0c8c00384771dee28041ce877318322d6c5df870f08b724c45f243719136076c23c8371037d053e5c8814f09b6116c61744db8032058c2de8dfc88b7226c4438c2d03b611e438083970b8a2ddc5df8007139a2f941f7cdad1831053e44d83ef03b6053c72d43ef913600642de8dfd00e63d648398f6301b50c2e001889b18421eb421c8acb25d230b43db87b5185e1c6c22d84fb061634ac1e7815507de01cc19182951d6200642d485a301b50fbe1f78b77159630b422484db184113ee1f78b77159630b42248c2123fa136e2588b5b167a0e1454a819718322f945df870f09ba1d8c02589311402281c5048d0b134a24cc825849b0e8608148698ee9205912c644d871088b71eb45658c2f25d2000c44d8c2108b647f40cb8c1917ca2efc7d687570ec632846974301863a0c0441b43f18e1e0fc224bc31d05fa20da22dc0030f5a2b2c97483ef185e1c6c21c8c21079e125c192845a892f10e444d8477073a116e51f873f18322f943ab87730e1e174c35983f19c8a2efa1f7c43911360e5c1fe8d4b08ee08ac111831d0552422a1b5c6790cfa4c2444d8ef7107643e41b543c782b61b0c324430d8b7a1b04380430b82b60f42160d10f00050afe2e288c085732cf45e99423177d0ade3ba889b064a076c69793ce84fb36cc5bb4115892e0452131c69f0c9104f62e682630cbe04f413e896b13b20f1c3c7863a84fb17347df89510e2e1e343c58ae312d909ae33d887c84a73654613424f8e1e13749c5423d9136407c3ba83251f8a0154a13830104f908860cb8fb924bd087632985cd20bd085e4eb8bbf217a2f920ffc635049e1b4a001c003185d047e25b811f038f077487441838eea39ba07fc775284e20cc18182fd079d01a645b8c4713624562001cc2100d2000c5e980ad98320026387885f091a295c58440038006303c6018c210f5a00240568c2d184e03fc5c8871b160a2efc5f2817b98321c3c8d88fe314aa1d8c0038b5b10ce2dda07fc0ad185a309c0048003181e01a46018c210f5a306438d80ff17ca275c0bd8d8911e61a720bdd1b114aa285c6708a57140635946078a950f5a2ddc4fd8b0d19922bf449189a715f2274c0bd8b5b03061dc426e8d05122218420c1c70f10be33ac903823d166105ee8d88a5714061c3c498817a82930b9c7a340ff983230b46018a3514aa154485940c1897a1cf2056cf6b0013000c6108069015a306438d8c03038e296c4f78a5512d2295c5018d650e1e30b460787ad1fce00245c887e111462c145df80c1110a47e42628be51aa61d5c39e40c1977e1a042158be4801330b45d4885f181e1eb421680c11fbe39ec5bb83db00120efc01e8227050a309c5c287750d2903065d4842d185a303c42f8c03152a1eb4442887d07b2228c1e083bf160a0a3415b8bbf018215842d7826302da2c7a060cd3d1f02159c13140ad9752000c60785df00d2300c6108a950f5a309c3db87b50182194443686570cda2334472891f01fe07340c18b77029202b460c41838212060c0638e3683072ea41c0858306a503fe2ef8c2110be303c6018b3d01fe2ddc60c870f038e295c52a895712a2001c5c8888306ae0d4c1028ff91396085c0f680df01e6136a060cc21184e2ea40018c0f18061eb40608b3d01fe060c5bb41c79fce08620c1c9af148632f41db40ff960a2efc6018c211b922d6c60c871b0ec61c3c47740c198421ed43db8c271752000c60785df10be01a46018a950f5a0734060833d1832052407f83f5015b05ec0568d5b16b505ee5828bbe815b1edc3da88cd11ca012c3b180ad11fa23dc5028cbd09f505265d4838b1b822d6a07fcc191752300c0e689831752300c54a8dc116b610c4217885f002a29344f780fe81832ea40e68a9516ee0c5c1c08e1f006a247435786ad085e033462840698006308406081c7167a30bc10e8b5b00d2060c0ff8ba9180607344238841181e2a540a4842d085e10c45c88c5502f630b43db822101fe27ac670801515d60fd457f40ff839a088436c86d31bc2245c3548aeb0bea012c52488f111f603fa110ca5514b633844f78aeb0da5052619e85df17520e2c60181cd108e21046078a9502922e4462a817b185a1edc01a83f5119a232403288e515de26e452b8a5b11f627bc056804b0441052660181cd152a052452d8a5d13de22fc8b9826a83ff071c59e80c1175208745ad8c2f0006300c6108a950ace094c5c8842d04d607fc4be426b871607348ba8aed08ae0f7c13142538006303c0e38567030601a459e80c1175208745ad838b108e21046018c21152a315461687b710da19b44648c19185e2ea40e689831fe210bc46a8d6717c9060e0018c0f00d208745ad8c2f01822ea460181c7167a073442388451082308454a87ad16ee32bc1998335172205ec0c186511832096c129869f0d46232c324425b87b20fc44428c2c84a70e2c3f8821913063fc452b8a5514ba10bc47d8957142e22fc8ba845d04a6033446688c9115a24d446a82910a561e6a129c11d04b60d620c1cc211806210442380c11752071c59e81cd185e01a410e8caf172205ec5bb83350666) (q (ReplayFast.packedGroup 6 0x10b46ca8b7707b60cc409e80a70cb61e344ee896f077d04060488bd317ca172c32880751752000c6108a9525d2303c81b867b1cf21ec43d98c2f10ca1acc05382c1172210b4553833106720cdc52a88930f121fe43fb8b0113b227744e1896f02020f0c49f81b88203172c1ef83dd119a00bc55288e50bde06a406a40a790ca25444ec86370c6a04e43c3904f085210b45338b908123000c33b868b25d2114c61083bd17ca2efc4328c2f0d66222c52b8d6507dd01d61de800300ea2f4c04891cd06461a2c974868d0cee30843d68be50ba630bc359819b06020b4c642409180ea2f4c048800311361eb482d8b3d06160404053843f276a118423485bd1b964b5497487ef0b4636740a740a7800601d45e987ad21d6029a08dcfad17c9029e0538c21000604040ed8c190e1e01d45e980911136416c1858b9117ca046c00c831d185e11dc13b839716ed046e5f280a71842000c974810103b63064387807517a6024444d905b06162e4404a8c2f04ee2ddc1cb92bf1e5e449c0fe82231cba0dea053cc210f5a000c0808c190e1e01d45e980911136440c5df846d023620ec96a875717ca029c2d18c2f1f5a036a08dcc210006306438785bd014d040603a8bd30122000c44d905b061630843d687011dbe16f49748c2f0e360a0444d87010b7a4ed42e1905b167a11ec18e814e80eb0244001889b0bbe040403a811b0e0216f49da8479073e4f3208dc1010f5a000c44d8075110e4ba42ef809103c60c2c5c8811b087e4ed423494270b7a1dcc74b411b83c2177c08d8b772052266c0cb8ea48237308460c870f03c62cf444d8887185a177c00383e711f209f437d909116b62f942e5811a84fb078c59e81e10382226c2e285c3177e01cc809832324b62d6a03ac1010bbe000c44d8c210f5a194413e867b1cf221942e68323060215440e081e3167a13ec23b837d073a0e5c5ad8b7701a20ae43b98c0f04220d541988075172113ee60c870f03c62cf421c8b9109f636545bb44fb8b9a034427d4551800609f473c83230cf6173432881011136308423d8de508fe10e45bb839f17222cf460c80d10e1e13ee15092b88603226c41d8ef70de60c0213ecc2d25d2040400187ad09f62efc6108c190e1e19445f285830aa21d5c3ba8b5b0b2a1fbc40c89311402330c13e8439185e2e447d680070cf219f44cd8b7684fb226c4ef8477167a0e5c13e4595913641cc6178fad0b0b19e433e80728b07226c2e185bd0de64ed4756847b16b60c8c3b180730cfa3eb4617455198322f94610870f113620ec4188325063a1fbc5ad8763101630bc2a88fad0cf913ee60c92e90122000c44d8c210f5a17143b98ebd10760c745f2880b24a22cf43f787ad232217143878c2d0f6a1edc00e8651152a15fc2d38c2f0f9e154424d81650cfa37fc66488ab0d6626fc4818cbd1ac226144498bcf055641f455c814488b714842d38a7a85f701547778072829b464402a831b284d046e068838510b104062ef80910006226c3d6845b0b7a046c17d8ea50e024ba4928810108da3344698814d26a6168c2be411b8f5a000c22d811b185e2f940c78c190e36154427d88af25d115462de889b1dee20c419283230b4e2d6c03986790aee1acc3e78fb7177d13ee2e587570eea1dcc5ad8bbf126247bc500867923fa485c5c88cd916ed046e08d8c2088b73084140c0a702371c3c60c40a797ca046c2e580a682372f940488003113630845e98c2f0502046c2099029242e103c97490510d1221742628bbf0e022d6c60c81db0ec6180c7d692a50c91046e5e982811722000c5f28c2f276a2ddc08d868b04ed046e5bb8bd305022e443d6800317ca30bc9da845b023609da22dd0eb24e50a060488003113647f41ff868928560c2a13bc71b1832000c61092e9185a114c0038bbf140213746a989311a0a1d5c5ad8237073a0c9488480550501029e2ef8be50122000c3d68c2f014e2ddc2099029242e4ba438d827705f7226c3808ea508da230213bcc2f1136308433c86b3033634bc418831d1015029e6178be507b202440018c210f5a029c5c891fd08064ba4258871b16b609dc59e830b01a20e1432886790aee36cc35989c9033625742e4874484ef170c44d81e31afa30643808bbf0ec647bc33c40a7867a2f941ec93b50122000c44d8c210f5a0eb419882a1137e254c13b92e9014e2cf40f1839f219649ac1918019084a040c46b81be814f029c555877516b509de2ef83d9113633442e1868f0e021bec0f19091167a2aac5ad40918006226c3d6809125d209dc44d88871cf21b8436e902306460bea180d3b508f509de668868f10f902460018a39185a09dc3ab877318321dd45ad845b185e1c6c5df8003087e0c744ef8b3d0096024404a8c210e1e1a7c44d87ad17ca1894498913f0c7e374c5008bd30b5a03d433b830106160dec5c88397000e2dda22dcc21177e000c6178be508b600647d686c088b73eb436142779842306413b87f1185d09de3d68003113614ac9da8c21185a306438784fb00320c744ef883b0b8a40a436e86eb177e2ddc185827717222d6c0038a0108b514ae2de85a9106113ee6108c1911361b0c2378c2f17ca3f1475e8b5b07e32efc1b8c7631f59066e3ab877307e230620a7c89b110e30b45c892f318422a540a78429276a30bc2de8dfd0e02266c0e0846916ee) (ReplayFast.packedGroup 6 0xb020eec7e503ba100441343bd863e0b5c51643b180a21ddc2dc861b1de23c7c762437f882e3bea1aac53901b50c2e2c283058a8e0c0636080da8587150406d42c1913239e4382429182aa0232093c051096e071c0934277867a0e1c0424257803a3384520886f16f1066e0cd810d1b86309a0cdc777187104363bb9100805b43e41e840018002309a015c4e1114d00561c58385175250145bb40018f5a000c03a801504ee04340008bd3185e2f9460c8453177e137434f8dcf185a30843878ba90e36086452b8d65140624c470d8b5b0eae370473782c101822e446d686110d8203cc07a935119f60312000cc2f17ca172c3d6800300ea005413b8dcf185a043434f8c210f6a1edc00e871918322ea454a871b161a0c1410c8a5714aa35946708a17141e45845df8cc915fa17143b98923134e00ac00086e51d7a20ec29590ba8057274c5f2870f152a1dc4675920704a207dc11f88ad05ca02dc3c08dbe80032f9460c821914ae35945078bbf0ee617145d4830115e22e44126821914ae35945078bbf17522954670916112ae172c58687b50f6e1c6454a87cf0a4213040298109000213840fe8b77062e3fe4199802b066a00b41ac4001843229546709161199223b452b8d65141e172c5868613000202dc21880fc821b30843d6800300ea005413b8dcf185a1ed43db801d18322ea4617871b05862d6c180810d03362f4a086cb9117ca114c5df84dd0ec60a44086419b96b630bc5f28c2d0f6a1edc00e8c190e1e2a54182819b04ab24c45df419b803a30b46178b5b06022e445f287b50f6e1c6460c870f152a1eb427785c50ee6095c26884e109c61f3c0cd849b096e270c2468255219a2954670916115fa0c2c456833501564e3c5bb430b8b9607b415c865d0bd109565c88c2f185a1ed43db8a95085e10c44a588d51486332465e825521e607b415c4257952a306400e8c2d0f6e1ed45f28c2f060a172c3878d0504720c2c0cd825709190c2e6178a95003a30b43db87b5060a341411c85cb0d762c3412bc25700010c165028a0314b243440cd4257985e10c421785cb185a1edc00e870f152a09546648d6711a909566178431185a007433883f522c24f8c9e48a4b0d76286c06d8149060900063da87b7219a493452b8a5514ba270c5018ce1117e34148b0825504ae08e466490a508aa243443680b1000217ba180cbe518321c3c54a83e1085a236452b8a5514ba280c67088bf12622efc2298bd3091a458419c83371992229c12884e11a0a095412b8454858730bc6168ba90f5a0b0c2298bd306020b045c843018eea2f943f483172822036c737849505710b0e6168ba905822e443ba8be5185a39bc6ad83170202030424a8bd32822036a080cbbf17ca040415c42c18eea236452a800714262dda086c70f0e9a49342678a010852285c1e7810d01b50ae6079864885232e443878a950e9a49345008a05140610bc2188a1714b24344879819b154a036c3248bd3126e14940c0879b052207b4079853d218a272a0cacd5b0b8a1dcc0ca429b9b5a2f9213bc00325d2374400ac003002a19ec3458bd31cf23084617865100ea2ea460c871b04ee0a063598be484ef1c3c1588a95029e06e68878b90829f173442f842d112629544c6865b154d04f609c83d4802b01d49748c2f002a000c6108c190e36053c37786f5037209dc09e867684ef000c6108075002a4ba460c8c2f0e36053c37786f503722efc61687b50f6e15fc5d48a9517a6066c6b2827717ca09f63598a0e84ef2a546108075175200542bf8c2f185a1edc3da8c1917a6066c50189c30ca21c6c6fa92e900061b3433c858504fa09dc3ab829a84fb30b46178ba9152a2ddc18b93c922f610bc21883b111aa0b0c66441b9984230643878c2f0e3630b43da87b700ea4ba400180150b7a15fc3288ba90d9a2a543d684530ee62f4c6fa819b138606e433c858504ee2ddc18b93c922f610a421893e704fa10bc1d88ecf1b662cf213ec85f0afe02545d48a950f5a2d6c1bf92a30762235441a85cb1992169c0698c570a3109de328822b0e822a4c5f2849b018e172c2f741b98ca237d45e98773185e217c2bf8095012217344a881b90fd20c9c41a85a70a42146402984c103fb0e6c7d541b9985a30bc5d4936110be2ddc18b903f066a0ccc9e4917b14961ae42178a1b0292311c297879a829f1c3c61687b50f6e30bc2de857f012a19445d48a950f5a053c5e98df5033635945018be503722efc3b98ef703fa02449f192590fd20c5a0fec7730ca2161497092a3085245ec7dc8316837324c46a98dad16b61d5c94c85848337292452b862a829f19dc229813d977e2f94080c5d321e61acc4e740a79aba2efa00ac015185d0246038806d0d3500560488101014e30b400e8be517a6194403a8ba90006308409e86790b0a053c81f8015125e2ddc1ec8b9104564d4454983611972299a0a7c0751752308400e8c2d027a053c35d86bd1492270c0cd871b1be9066e54a935114ce056c00c82db052a23549c68cc922360b0c5bb414f985a3ecc5c8935114ce056c00c8295271a0f6427f413d8b962a543598fb317224d4409e83d907ea33240a78a55131a423c31b414fa76e1cca09ec6b327c6005432a8a42814f1c645e98be50b96194403a8ba90006308454a886b112a19ec73c93ad185e21941588b910d66))) (q (q (ReplayFast.packedGroup 6 0x27b44f4852f0a5a359465e8ec9146a4edc2734253967a300c5df804b0ed21b4c4f689f711f604740638e3482c7058c613422f995a10243ef84c5041f36ec301417f99d201ca0b1cd9502c603ac70984a1195a2f941628bbf181e300c3168c2e82c7309c59e8c0318422ea402c8c2f10be058c1ec8409172210b42c3912f17c9058e0b180fd181e13bc6178c0317522cf40e68c21152a22143ee8d290fb60594076836706c60e645ad822f2316008c0f68be513ae083c5c8910b101e20940bf420f82ce295c52c8a5b1aca083c4f790450dae23245b58af90d4d05fe9c683d522460554214854f0c9a31b464d4163984230bc6018ba9167a073402c816307b210245c8842d130630620b1c623110a34a407685fe81fb1f547ef930f07c62214037807106be3c5a02cc37d01fa058c006825302fe09e402c84ef00de07ac19e85df001a093428d838f0725146e59a8deb23d90e4e5d0835d9bd62e8a13cc69300aa188c58a8ce91ea21314122821b0b3a09e43bd882d2429058e0bf869304a601bc1be8dcd01d618a4709835d0436180c2b584b9214603140f4812d04de0dec99f93e902c61b2406d435d82fe1a4c07582c501fa427c3b3884a86132eb41c68b5e858b12fc6cd4253a77a365407e8253071e2e9a129cd95167505fe07e837d195a384c1b1836101da01cc112800c81fb2ea4162837d02fe03d41848dcd0c52384c1698b91195a39ec5f280fd22da0dec214935d00fa3064617825318062efc43185d31ad103f618480eb1c2637341698e7b17ca106c656862902122ea4162817f01ea0cf412686f704360e4c301895f097223b405580c501fa064c0b1825286132ea41be8b3d07162d6c7a18309195a01cc076836286130df45d48b3d07162d6c7a18e7b06ba0d8c28d840906122e421aec06f06ba2cf42948d29184d14a65d4838b16b63d0c73d888486bb10245c8852906ba12fc18445299cc2309a1aec409172232fc1ec806f06fa2ea459e838b16b60b140bf8f431cf6044c617830910c610b45f280b31806275c6908a5b14ba27bc45f86d708b216b4183857d10fa228c3bc827b106a091c12285a3011614fc4054309975230bc2168be5185e2efc5d482c51832403c12942c589422cf41c58b5b1ea608a48a580ed1e2a32b20bfcba9058a05fc5ad838b167a37340758e130c320b4c6568e7b061105fe1628c0f17520df47a18e7b185e146c5f280ed016601cc0bf852911461f6c6ee8885277215041ae4529910231dc20486588a370d8c30184bf19590b161628be48a2714f404542c5985e2ea41be825302ff1e0486f8429085a2e4420483d106c60d840bf82c514a61c6a129cba906fa144c0758b3d07162d6c12980eb0d02188c58a8f650cb202346a692011a7d144e3408c2f177e303c1be83630bfe180c6568f650af2023406d887d036e1b946498c030f4618b227ec71b08ce3062244c1e30c2e13f21ddc43903c6432c30b908509fa0c8c403851686072294a0f90ca85fb1f9c0398e7b0bfe062c44242d9908e0eec31b416190ca1e0c0008a950f2a3d6c3cb414f97a61734432878300022a544a68951209e286c4ec84350f2e25cc32f8a8e828710b442f8893029e29541448a17255d00c660c801517521fc4387867b0d162f4c2e68e790562194442f878300022a54018895112d628643ca92af0a5e443c5c8842d029e0a3c35c8142806339e43ee88950a2639e45c883311aaa2dda00acc19002a28e45df8c0f0fe21e0c0008ce317a63ebc5f24015983205843c1800100622cf400a8d29082e41ba00ac2cb16b62254a028887159628e400a8b7707b22e4486b8c0e82c3306401882cb00a62d6c2e2889510be1fc43c180010e1e2a54328867b0d1639e445790230d222f4c15883230fba11bc2e6883b14721d5c60785290de2058440582db06060bf416c8205191e27cc65e8c9518f6253c51e8f930f2a4abc17b84891ed229bc5c84161981e2f4c2e6885f0fe21e0c000870f152a15fc2d3851b0936322456a88ff090205844f98cbd192a31ec9258f93255e3da451b8b908a532f4c2e6885f0f06000454a847b08522f9421c86b31722224c8278339066e295444f85290f3100c60188bbf0dba2292018c8950e1e217c3478cd1203e2d6c6718bd303c61fc43b186dd110e1a7441485bd00611b760f190268d3b1a74380468f99c62f4c0f188950fb6170c3478edf280a5024565869f16ee2efc5c892f917c91a7634f8ac68ceb19d445a89e28d2b005c42743df8a8e036a0a1cb91184200043cb828d0f2a2a544b9852d02860f7c7cc8c468cd31dd49bc465b80e6415c1b186211fb1195633c8585242e0c8c3e4820d08fd09ee13c827b0ef20152321d20d011518fe89a865906d118ee2a087a88c57008462645f382aa172478880f28b9315243d145af8f76084c396459584e231046ef431f91320c7c45794090b7e33422c1c29d0be643e43218e408aeb151c87c45518a8e1b14185451fa3fa3d5227fc9fb0cda387227dc69f01b5125624a87a2863f22645168887063e39e2267c7a325a212562a0807288c3222c98286d0887f1974186437f864a34a444b837e87df01443bc916505aa0a0a160c1e305821f8a1eecfef21190d2e7b389f519c226cc2f2887104e227ec2ea8065069626542578730877b27d4670851e858322641de87e70aea) (ReplayFast.packedGroup 6 0x4649d38a5512d20efc14287a90f4a4fac40a80c10e7a13142a5411980b2025c5d480ef003601740f58d9111461f2c340903d183239dc10784bd185e2e44216886316ee0f6c3e58bbf18062f9426e90871a42451459e8a5501ea25a4657931b0eea205c09c8e6f01d20312077c01b012e300c61781eb02561a8c430805d1b22228c60c87cb177e01645f284dd0856326c6b2842914ae106c0778da1023107ae04b8c2f00b22ddc5d480011842217c0f58b91066210b460c871b11b21c3c7ce92cb14ae254409c85250c661a0404641eb812e30bc5df801b00ba1f8445187d518321c6c610870f10be00046018be513ae46c41458a5714aa174c5018a170d02354c49887950eae2d6c29280c11cde0aea09ec9351191048e09c826282331fbc20591f9081a3c5c7728775229903f6199811880fb0cc42ed8ae312720f94466405d80ba0164989405d80b2025c5bb8ba900fa2e441ed842d10c60cc400d8c03181e01744eb8be5195e059c7ba8a55167a25a498d81390246186434080fd011a19242a386c904ea06c461e412582720bca03ec05900fa4c4a077c88f0852097203ec01b012e300c607805916ee2ea454a805d17ca275c0778c5d0256228c430864d0ba61f140928a5714aa29746b288dd131a22fc60c8707027a01f412d8b3d179e3c1c764842f07f504f662e86511cf621ec31b829d0279049600d8c5d11461f14095886100b2223c6d0842904ba3b6c8fc840d10f6393c0f58b9c81df025c00d89d717ca303c02c8b7717520eb402e8001184240dc42f81f114ae29544c68a1701de174c46e8951066a04942178431056614bc2968c468567217c56887f70f29049602c8b7703e2295c610885f17ca03bc2e98951066a2ea446e8a5d117e295450b89f700022a541d684ef0bbe1c6c3cb87950a5e22b44538939131e0acc48a8731068a0d0422a40ef94ba22fc52d89ef0036275c601805916ee2ea454a85df10d61a0403e8b3d0702073407784291e0e31cc09241f19842217c00d89d7117907ae25f85c103d617dc301412587da049203ec61900fa17fc8fc80e907c503be095868100b20b248fc840d097e01f4301904101de07c2164c68107c605541e84283810628a2095c68118ba228c3e2888505a247e2094cf650cb1049636990450ce9017602c931300ba049402c809717522ddc5f28c0f17220cc421681239b2e44ca02ec05902461a04092805d003601648af87c5110a1a4420e8e6905920b4c2c386030bf6188c094812b18b620541418caf0d2a2e42092c05905fa04949898e7b0d02006c4308097177e2f9460185d31db630642148d6882474c4c00d809702462efa17ec05d0036016409287c5110a0f648fc82d10d2a2ea45df8c2f16ee2f946078c0313ae21842e982fd018e180c24d8c19085635a43838d672186085c4e68431085e07dc659834909950bf65f285d310c2006c4eb8c0300b22ddc5df8ba9183210ac6b487071ace430c10b89cd086210bc0fb8cb31a163fe470142d18a820234101c5f302b64fba092c01b012e2efc617812397ca303c3168c02812f006c02c869480bb006c02c8695184d006e00d85910036025c02e87d521d502a65b98b6516d22dc42e986b3243d025e44a868b0c2a15e202ec0590036443c05492f30d16025c5d48c2f16ee2f945c8903706620f6c21681232266180c7b2805c812f016400f884e80bb443c3458059011a41bc87581810fba107200fc033071e250200dc68b0406185402c9283003617ec25a801f00ba2e448248ba9185e2ddc5f2833110c60f6c216812301d2037c02883a10166091404b8d7282472ddc0638b3d20820e041a98953197a2a5c131888e80bb080c941805916ea30d4789401f8d1618542fd84b5097e006c94191f9110a0cbc2d180e901be15ac17e805d003e0b5416885b90d82036c37e8115024a048c2908b110ef90cbe2fd84bf0a9e41042b54203984e4d9c34586930c2e0cac9dd8e510bf6037c07487350e724814918832f04051a4e02c8b7521f6213a02ec88500ba4e32348c18b03021a3e3018f65011917de442840d23f241042fb9079215246f429d8019088a06fa314c3830065168e62e807d10ee47ea2c3cf650f5115e62e2892d0e0a061c837456ba3f20bf453b88848a9f41042a7818b081603bc5ce454f94a64f940368b9c8a5302340db851ba7de1e8a273c42d26e2238a250d31f11c503f607e85fe883743cc44586a317b510663ac8c12853302347d48648803f0a649668721003d0f8e54e8d2911090d9e18c86d081fb196428685fa80b303f402c884e86331a843518be8858b1a8c4714253a6d62152117c5430601058e66e8a9717b503f602c8ba902c60c6407e83d9081221ec117887904a632b418c887b04f22cf45f284091722106c20c83d9185e0b140598c02858b10b443192ad1a4109e607582c484a7094c5c88c2f085a218c6018be51a42297445f8587167a373407586031eca44d207ec16301fa094e0548c2681fb384c59e8ba9180607340b183190f062a5461788a30f8a03f44428c0f0ca21a0473d88610d4633545ad8c190e0e1d745f285d326061b4c4f689e91aca32f46ec82ab274e01847be416382c61a2c6018ba91cf610647098b3d039a33545ad8fdf206e303c610868110ca19440008059185e1a8c12984ef17ca174c98186d303fe)) (q (ReplayFast.packedGroup 6 0x2c43ea87191a7e1944343868503fa01cc59e84f1045642dc40888d318321c6c06393510e1e4b2c5f289d712c615fc6438a5e802702c401980131096213c3ab80171b7a0c22009c1e925e6004c058803300360b0c2e683530d46194c425884f002e0a645d282c51746295c5868761138630fc5348b4685331d5c38c838d053236f45ab42998ca61a8c14c4353806602c45cf884b109e1d5c00b838d1b7a2d42161c2c3173107a6058803303d2213c00b8f7306110ab64c688650b9a18d40d7852f01fa241a0f4c3ad0026062c05887d50e3200cc15685cd06a6194c0f48ba5182a09fc52b89c30bd2213c9a4849b002e19a45ab427f8ca61a8c4308cdd11621ef448281af13d61b4c227884e835f173466181ae83d3194c35185cd10c207a452b8a5514b6270c4c689ef0bd209fc42541e98d4628d45d181e9109d0d4e0588033173e2ff44279349002e3dcc5a842c990c2106a156c0b1031600cc00d8bcd10961d843af8b4b175e1fa434a416f8b9a33743298c64802702c40c58033002630945d282c926660ab45c692f302de2dcc42793bf071a2d5a009c2c900261c3c41e80b1006630745d18b8b14220e0c0b785dd16e10b2601983530d29004e00980b1031600cc16493bf0d290b26184884e802700cc009869482d72e7c5cd91b11745004e05882c9006605ac5108b9b1746172c90f8b9700264f0c425416b81620b241a9885f03161f54019801b0706295c425884f071a05ac1ed8d5b1fc90f6e1be8d65138609d43ea895114f222141ed91d10b350f6e3ea8f530cd2143432c416ba5221d7c0b58013252e47c21c1c4e709410d4e0c580b10faa3dcc69f868503fa0be6006884e8593006c5cc803301620b0e5e686951c164d247168b2d169635fc5d740b1806602c4601801b17a60b0c6178c0f00062ea432985cd0d46308442f8a9518321c6c51a8b0d1b3e002c52b8a5514b6227c05d89c3142e27bc6f185e905ee4abc35286d1094a2dac0fc8287188d0b0e0588c2f18323084019801b17a60b0c4238008858702c4617871b1832303c81b8c210066006c0018bd30577217c6018a9517ca275c00490cf2362359c05b8a5714aa270c6b28a171bc6097c957879509c207e417c40b1816220aa0d2c4e1158622b414687f5135636fa058c393034a218415d8033003602c45fd8bcb1816194c427884b053317340f48a5714aa296c4e1898d13de17a413fc6350da2121429684f70fd502c680b801b0576069443085051c16173438482b30ca6213c6fd838303d2295c52a8a5b113e270c4a8898d13de17ac07786350da202c429685b301aa23ac4dc41e98ca61734430888b111e1ef40b387f7089e276c369890513da27ac4e181af931a17ac7cb907c834b0e4c73382bb031600cc00d85051c164dec427884b035e0df41c1875723d209fc9aa81e90eb22a146058b3510be08645ee864714ae296c2e590cf0aa61f6c34289c31aca25444f78d3f04be02dc6d58b8909c20cdc32588a7034a17b20f4c18b0066006c60a8b3710be191c0288bdf0fb61a142e08d3f110a28444718e8514ae13446b2851d17ea108414c80f50cb207a475742bb85661aa40198bdd1bd64a42159c03326f50a966f58bfc84eb482c6ab86ce82c31a1416141198f961e943d18a3f264240e204dccf114f900ce00d818b00662ea46178bd302c2026c60782a51b2a2ddc5c88331085a046460c87070f8a22545f2848d0b96295c66c89e1139a2d6c16482ba82c300cc617818b00362f4c5d482a51722306438d82750502050e2e68c210e1e10b442f8001152a050c82788930cbe0cdc19c8a55142e058213acc210e3600c40008d9516ee0cc460c870f085a217c5f2848d0b9625ac50c904f262a1e5434f81390a4a0292135c9f5198626cc402873083131d6459a403383160624019809b8f8a225404d418980360d4c5eb818b112a0f943ea826b0b9a443c5ca92f3184a2eb413a8189020a2dec1ed8c1d0e1e34b44a78b5f12a621443ba86ab0ebe0acc5e143e586a6062c6098c1d1b2a062482a43e3866a00bc402872e86a7062c44a83530faa09ac13a884b109e3cac3ab801f0c520acc05443bf97ba1d645ef4353831600ce6ca835317422e8c019905486a7062c6ca81af909e0ed40d7409b90fa026c33d432f8d863612164c8610d6609f44498bbf0fde17143bc8830813736543e28895221e329c43e809b1cee0b2473c409b912a457c04d93aa85fb46845b742c985a64fac3d48a1f0a950aee44a867b22bd0ace2e28ebd00a2186c22d42a5a21e062a13acd9503173fac79f91c9184e3b5c009800d13fa1f7c260874f1095004e3bb8f530452452c0c591a319ce004a11fc5bf098208fa131c8610d6e162431a405997a62f942e5805884bb2b0c55280bb1352156211fc5410af907de0fb823e84b70ccc659420f8c52213a0f8c9f5198626cc4028c9083d71b0c00c412b82a6192208cc8631e4903be2e68f9e812f1f4424a405d854a3d5202cd15b167900f62cf80a48037017400d80ef007a1f2c6c88b05114500f604b805d01de3064617805916ee2ea400d800118421c6c42f870f02322e44198842d1f3a23649658a57195e2544292803d204218cc32c411980ba03bc00d87e10f22228a077c097185e006c601805916ee2ea402e81eb0f96364445180ef17220cc41ed8863085a) (ReplayFast.packedGroup 6 0xc44b87d50b8e15cc7d3412fa6aa212a08fc12f16e500560018015184103760ed844108f90276001889711221f7469486cf1b0d025e87c847a80d7309c019cc2b00064e1404e803324220f144fe82230fbe037425d8de90e7900ce04e93850066000c0f38249073e30040d5818b0f964c4408f87cb00d605dc00187cb207a334420a84170a82025c4048add19260f7a129cde10da21b4c48b8061156101ae3e5800300d61b3c342816e8493079c04e93850d023c2c7f541e7813a00cc00181e718022f4435185cd0492307c1cf81ab161a305a124cb75013a4e143e5884b1cda2d649a7811f80060ecc3bb80511cde1cf408f84b72145079e5ba81e703ff09dc42741e7a70a066c7f5417382e62ac20c5cc1721ca4b0c711409d96764e140018dc3013a118a0bbc6cf0d0e1a147519321098e1e8c4048add0b523d64223416f8b06151c362414384ee39ca097c38916710466596838916cd03be2e686531ef503561ef864902b60062035c0030806221452982910a8e1e7c87c8a6e80c72a0c0424033800628e40578c2b0066018c1ba8e67186a000c60692c317c62dd460b8c1f10be01ac1be8277071206ac59d9003177a186c160831e80d72f445ba806b183d02c65b385cb16d101ae001825300d606ac1ce88b2815f3cec00140ad8b9a3b82035c85f1ce61c245ac9093018e034459d81e322f9018e00181e7078900ce0018a3900063ff461a80331132018c05e8cd12069018e6158c1f17c62ef47d68c168067000c44c868b00d63ff44488a39206a0b5c8ce8cd10cb24f4a00dc6db0f2d004e66181af1fda3232008c20b06a1002e50784830c95000e00d80330316000c005801101aa2ea46018bd30ca630bc43086a300c6303c05688610d464e9c0098b90815b17343e28a5714aa270c4c685e90c6a126c292873d0eea381a009c7c51116223c3f78429002602b2031c5cd185e21845bb8c03152a1e0c08c806317224e9c1988a551b2e26ca031c65310c21a8c1d6806314aa296c05880ae80c70eb432985cd10c21a8c3de93b7111e02bc4bf89eb1bc21b4c368864508a2245c03180ef137e3dec227873a815f330c7f680ae8233194c2e688610d46319c4df89c5198632f463489eb0f7a4edc6f086d31f0e2b4c0e587070eb6084c64840d5802204ba057ccc30b9a17a42528555191a06ba056c0211465004e0cb8ee50eea0462008c003015a0924005801b00222f4c2e68c2f10c200cc60186530d462ea40c58013172205dc9d38ac114aa14948bf40ad8022303c005801b00222f4c2e68c2f10c200cc60186530d462ea419e80030f06004c5c893a71f02295c52a8a5b113e270c4c689ef0bd617a46f1907d0c6a134c25280af0b0214cc06a88eb1361004e005801b00222f4c2e680331806194c61786a308123dec4df89e90bd6134c063919516790046001818b0022213c1848d51105500460c580030f8a0044425884f0eae0d745d081770e7a214c69f857703f90046427838d0016000c3c1818b0066006c008801316a2354415940138b9a21843518653002610b49d38f81109605bc52a855d09ee263431a84850b0214cc3e985b28027194c35185cd10c2004c52b8a5514b6270c4c689ef03d217ac2f4863520fa1a943688485135a3e5a009c6530d46173443087bd19ba4edc445827f089e0a0c2c681fe80232d2c6a885048017000c0c5803300360044056800b002632bc0a18b90802702b43e287751cde469c901873d032e44d411384b7102e151c3438153110a004c93b823582961b220a1c01b0316000c00880ad001604be019869480171f1412481770ee62b042a09321261e3c9c00540118006062c00d812f175230bc5e98c0f015a2e44431842d00222ddc198814318321ba43838ab6828704bc01989d6802304bc0c58003015a2e446078c2f175200cc00d8c190e0e275c0a18553085a1ba452d89ef14ae30644318bd318062a545f2848d0b963a146b48d6706720cdc2708011137216cc3f686d7039a1ba452b8d651832218c5e98c03152a2f9424685cb1d0a183419c83370469050e0978c2f0316000c0568b9100662ea421686e914b627bc3e28cad261e194434384d300e62cf41cd836119a6152489a412f8726050c1da81430316000c3e2884f071a0e3c6f58b53166a191c34285410a5204ba0b0cdeb1711050e01986950316000c05687c5109e0e341c78b55166e191c038854110961d5c9aa80510b3a470a097c6850f8a058498740ad8f8a080c056868505a102b685491f907a20f54222829d003201cc2a386870521004e0b0864900171a1c039400380263084019801b00062f4c6178c0317522a5405686a30ca617340058b7718321c6c51a8143161a295452d82ad016327bc352400b97a617346018653185e1a8c610885f18321c6c3878a3502862c340058a55172204e450b84091b321e5a056c0130066006c0018ba9016230bc5c8842d1842217c5e98c190e361c3c8668a5714aa296c50b89ef0f2e0a3c144812f108e02b2097c9d7138630642168bd31806254419c812f03d319949cf40b180263084617885f0066006c0018bd318062a54058871903d22ddc60c871b0e1e2f944eb80092362172c52b8a550516359c4e18d65142e182c3ca84e1190e03f46ff89ab0cca14c20f4c0131842062c019801b00062f4c6178c031752))))) (q (q (q (ReplayFast.packedGroup 6 0xc158858516b62e441be8c2d0892226c21c919119da0c941e3839526ae11f49f7856f038200f46104117802a37b201ec7ef089200f447d811701ea243c68c85a901b500f600a87bb1432295c64092af211a484c143807f086e224a00ec003002a30643ae8b5b185e17143838c2d152a00743d680010f721c8c8c885ed17522f944df89c31ace0e0465e8a4912962cf44bc903f111e186c9e082010406194434f803c803b005400e8a4910ea19c40178dee803b27dc4e18731003a17aa044c003002a0cfc1a18341066a0ccc423870717a630b46668089005e1eec80586308113000c00a8847068607fc6164061800600540578c0f18321c1c5e98b77185a018404487bb07ee084c1a8895912a6255c634894f14921cc42f08874811301840578c0f17a6079c044420d864a0ea41f741e798321d745e98b7700060054616821d185e13bc60c8707152a2f9424685cb1ace295c4d9894f11f2273450089bf22c61c4c455802915e62a945d487fd276e223434f82eb24a21d5459e860920d501860018015015e30646078bd301121d745ad87570b8a1c1c5bb8c2d00c21eec1fb82130bca29244fb89570e620d6424d80d1167a186c7534061815e2ddc60c8c0f17a602243ae87570006005454a8c2d181e2f4c0308847185e30645f28d67049d018600a8333108e01846d3867101a6079c106424f80060cd4199884716b630bc6078c190e0e2f4c6168a95005e093c5d4826b0bda270c5248af30cde40fa135c00317ca211c61785c517a630b454a80c701a22cf430d8051278208041d081330a46134427480f5099a183c2a98d6515e5093e001801506660cd401783311722211c5ad84ef113646441928439073a1eb4865935708fa09ac59e8553038223e40688029023902265bb8089181d09263379286843b00541fc867101a624720f3c01507f219c40f385ea842f0fdc10989a0841b349457341ff9b4e19c46d241f187f219c406984d483cf27244e1895d14920d6439488748113000c00a8be50b9630bc60c8707185a2a546b38089139a280452a916303aa23540f3848d129e29244f985e51b4e4a8446441e78b961c1c54a8333066a2b0c623860f1f9e129457d821113f236e20eac0150ffa37da044c01513ea330c6708089136617946d383e28373019446489b9114e16d424f84d709f1050e5b38143023102be057812e829f055476e8202815f02a40578c09029e4cda057c0af025d06ae001900482ef00540f840af815202bc0a7c84f028718a413b92512782028471f9108815f02a442587591b8902a617e884a813b226c192839d01ba09ec9f782470ae24b5204bc651087d01ae00a9060806f036c2a482b88067100404b401d8ce200ba00ac01d000700dc0018a390066309c01b8d95002900ce01b80151b2a00ca00ac015015e000c00a8ce3006500560358003006e3cec00a4031841a11ea00ac0a9181e40dc04e8c2100022f4c5bb801516b600dc00185cd185e00c40a18385167a22945df876919160d0c3b641439842173400a8b5b000600dc01881b904220cc415089f312a63e5467b8bbf114a2cf2054c09d002a02a40a7814316bd053e0548c12828702a400a814316f5041687c801903b611e2054c037002a000c08281e301522d4c042839f08be22948a98b48815300dc001810503c600540548b6f04ee0e7c22f88a5196902a601b8003020a078c00a8e7306fa09dc22f88a50151041600a8063268902be0d58c2680f3053c6104037800601ac01b839700f2000c44b82751a724254740857b0d2d01e60018413112e165c78d8d06806f01ac0018ce3015e300c0358037013a2f4c3298be50ba62ddc00188970faa01e45c88331020a30849798c190e1e085c82387732261053e60c871b0e1e053a057c06b006e000c44b87d500f202ba082c003112e0054653915f27e6334203cceb5000500de001806b112e01e401b8015195e3e845c440af802a32bc0ff8b60806f000c035803716ee40dc617806b0006225c0578b9100f310e403c40af85062f942e98c030d4601ac00180371842217c1988cd90542246c4e689bf1316338c5e9814f015e194c10e8fdb0ff21fdc0658d4502822bea057cbe50ba6300c7bb8bd2802b000c00a8a39000601ac00a87d50eea43fc44b832502ee34c4339401580d6000c0ea82cb002a02bc60e8e67185e304c5e18759013a36545f485d300d6307426e8c2f184a079c979824d020a2dec5188851275e09241278a0107121fcc35a885a83ab00545f4801500d6000c192839d185e304c60e87590506301c18c88970ba607547338249082637940d58f2f08d62f5c9da8d2904fe3bdc3bc8bc2849301ac0f392f30ba630746178003064a225c0828b7b1db2383c07a84dd10a2249c5e183890ef22d041bf942683ab000c1928897006e38ac1248b7b18264fbc0ea84411b8e121a141c09d00d509fe001841319b5005600a8de900d6000c1ce83250006225c13f8cd10fb6420c43e427f8006225c2d54249815e1f140018325112e20dc38a8ec31f91079e001839d080610e46bd401583ce2f4c0358003006e40dc6078c1900060e745f285cb00d600dc610885f00ea0c9444b87f11f5e00545df89d70ef234c46688d7b08fe10a421c93b5209e2e4477b83311a5211ac5bb41e780d606ae6718002831721843598ed882ef) (q (ReplayFast.packedGroup 6 0x4eda2d1c00319f5167600a91448b37000c619459180064d5a2c7c0151239012600a80488b1b00549574589802a411a2c3c0151949160e00a90028af700546d0448d802a12322bcc0151ad115de0018e888aeb00546d3457380064a4a2b8c0031cbd15ae00a931a8abb000c870415980060562149c0150525156600a92de8aab000c6f8454f80064d1a283c0030a0d14c600a92208a5b005468f4529802a40aa290c0151e65143600a8ad089f300548b044f7802a455a278c0150d8d139e00a90d089bf005446e44d7802a179226ac01520f9134e00a8c4a899b005447f44cb802a3efa263c0151acd12ee00a88e88947005467f44a1802a378224ac0151541121e00a894c88f700544c3446b802a2542231c0151091117e00a894e88b700544d94455802a383a228c0151a4110fe00a8d42886f000c54c4427802a222a212c0151119108e00a8636883f005431a441d802a18f21e0c0150781106e0018c22882f00544494415802a223a209c0031139103600188a08817000c616440980062eaa201c00316f10fee0018b3e87df000c5ea43ed8006306a1f2c00318090f8e0018c3087bf000c5e043db80062f9a1e6c00308490f0e00a83c2878b00543cd43b78006107a1dac003084d0ea600184228737000c6084383802a21ba1bfc0150f2d0dd600a879486bb00544384353802a21d21a4c00316b90d160018b9285d738142c7870704e239644fd865111a222ac49e82d70d3e1ab435780db154a14949658c8105d6310c50c42d7802a08649468a55145637520d0c0150e0e0cc400383e71476280452a89a1214e33ac0ea9089041632ca0cfc0150d4632f444789850f721eec32b8065069e26c4552819f05ae3e8a0b4c015116a242446686a30e0e05a44f58a0114aa429c0ea888f16d6137c5524169802a264c38389f502d23e2c4d984af25a6176a0b4c98d1a1627d40d08347068a245489540c9800600543838b77185a2a545c88331000e0f9c5008a55214e075484485f501062a94472893d01920d244388cab13422924521906d12a2259c8e0816911050d2600a83e706621eec1a789fb0cda290c48e8d3512ce05a441040c9800600546168b7717220f9c54a8349069e21c465589a11492032410989f709450d3e3dd8e10869300541f383310cda033448e43418cee036a141d191241e0a0a14cc89b05310c7e0a782fd0aea023217ec2cb029e47f41e842f1829e0b2c28b42d7802a176432b85330c710b2e33f87c705a10b1600a86571f450b0e0a78d2a85831a7c22342bd802a2912159c65111490ab627080fc854b4fbc5704299a5aa3ac42e182a325c50a4600a87bb10e20af4396428b802a338466f87590e0e429c9598b1b156a4352143c89b203e12248fe42838c2a33b49af93ee84ff226c9f78831106616f404e42758d3e440a135c0150ba617542eb86771152440c55c8d4084cb49444528303239a4ed43e483230dc5093e101883084731e9454d883305e20c9a0c8c1910dce1922106c01504161c741a28af91365080e76187a283ff3d5400c41e78562084c86c91cd12aa031c281873082ef0784019413381be1812057c89b073e078c30b926b061a1c7c00c409f82f21cb477582bd1275027618e80188113005493a401d803a3cfa030c00318510076044806118320074617844917a62ddc6078003002a1c1c6168c030cce2a544eb8be50b962b6c6b39209111e4edc4b889768113000c0308ba9003a300c6168b7717a6199c4d78a43197a113461083b7185d01ae0018015185e300c61689d70c822f92030c12f0a0a000c427801d00c2304493f8bfb16de013c6048c13002a2f745fd8a852502212c550888b0e961d1c9104061809a0f34427801d0152005c13b8389054a013c6f580150cce0c943bc8b3717be4a4410685cb20ce27ac52a8460809f00543338343067e345461f404d80064fb201ec003002a30b48058730803b02bc6078c190e0e2f4c5bb801d177e4d943ad803d009a41ec00a940a809b306400186cd152a30b4617907b002a1d6c3838177213607c44a788ff00d6267c500866f13e61eec0658cb71922082c0dc403d8eb61c1c5e9804d007a30ba026c84706820d0c666403d80061d6c3838bd3108e05dc5008cb7133e0cc45c88c2d152a00f4665876d0bda33345ad87ad00021eec3dc89c3040a2bcc5d484392212027201ec003002a0cd419988470eb61c1c5e98c2d152a1b340698349068e39ac882866f149217940dc401d815e30645e98b77181e30bc030801d20f6000c00a837d0e0e2f4c5bb8c2d129e27cc02685af0079013600180150e0e253c4a98a43185a1d745ad804d00d61c8c3938f0906ae2ea41ec83e711360c9423b84391721013600a80c701a22cf430d8051278204cc2688be501ea4e2a01ec003002a30b45e98707129e26fc3898953148627cc4d98a01125613bc5bb803d00d617ac328804d062e42fc438404d86fa1c1c4528b3d070a2d6c3bc919119da0c943d687ef0e5a3aa48b8403d80061c1c6168a9501a60344065834f11561cbc462894512c2179c017804d207e0e549258239013e099200ec003185e17142778c190e0e2f4c6168a95108e0cc4199833506820d0c19f8b9101121d5c3ae8b5b003a1eec6f784a501fa229c4ba89ab1186257c08b849b009e00f45d48381167a186c3b28200807b) (ReplayFast.packedGroup 6 0xc64278c2f17ca00c4613801d0bbe213c5bb8a9500521b34607840b18421a6452a807d0e3643ca03ec029113600742ef884f16ee2a543668c0f0816308434c8a55140219dc6108c1909fa086413a8bbe8063213c6178c270052226c3c1884f17ca2ddc607840b003a3064383803100fa2e4409d86b30ba605a43308383122629242ab92ee82d3213c5f2801d0052303c5bb878311363064018807d172204ec2e9840b042e1c1c2248a9502d22d6c1088311134227cc1fc8cbd192a358422f88cd152e139c0ea80fd12ee13842944169909e2f9400e8029181e2ddc3c1889b183200c403e8b9102761acc192820d1dba07842008e4a827719dc18f407d8816085c3838a950662001c1f389e5140229544d08a491486481c0ea820b13ee11ac4b3826b0e5617542eb8bbf095222b449c813b052500c64278c0f18321c1c3c18be500522ddc205801d0f5a1eec3dc81690d66174c03e81f5041a2d6c108803108f617944c583d91f36108a018cb5b04222f942e986b308162a541998335087200c40fb80fd119a0fe433d8a491486255c88289850b8e380a018c89b239a0c8c1ff8030841b213c5f285d3181e1c1c014832523222efc72287ef08720a620facbe50ba61acc20587b90f761eb460c8707152a19444368663069e233449281f516b608440fb80fd1c52118a0fbcb5b1832226c5f28a95090213840fb8bbf155e1c2c1dd89f315922cf20fbc89b0c2a440c2e2826926be22946c981e127de014c020831283eb2f942e986b30e0e09348c88bbf1232137472282ed03ee115203ec5d30d661c1c5bb840b152a2e4403e83311a6e198c89987fb156905a6427840b181e1ee43dd870700521b345bb801d0bbe19dc18f8b910662001c5008a55240e07540fa8b5b042229fc02b8c5f12a61ba40b4845f0c0e1d420fac84f181e102c5bb801d005219dc18f8b91000e280452a81d50e0e481c4cf87b90f761eb436685df064a46445df846709ba1fbc3a892d50b5a05a498c8c5e82d3102c5bb8b9107ce0cc454a893b1d9605b44a9896708be47042b585d50bae07d421a8c4680fb2ddc2058a9517224cd41988c5f1492290c105846b12ce176403e4029909e309c0b48029109e30bc607801d08160c5c5d48c0316ee2a542ef8c190eba083452b8a5514ba255c67088bf09ae09c44fd835d019222d4392894511ce0d441ac9181066a3d7a106cc190eba2d6c2058ba918062ddc54a85df13ae059c20a8427172210a43f7871b1e3a2b840e5865717d9072e165814f0b46299c1e88073031e035404685490a8e08d20b4c029081a213c2058317175230bc6018b77181e2a544eb8be518321c1c0b48a5714aa29745018ce1117e481c0648bc7154a10bc3fe82df239505a63838635053e16a40b486450bea16fc26989a112862924527821304160c3c50188bf1f9e11742708ac3039603f42eb866b0a41067e167821882d31ee43dd87ad053e18d48dd84270c8a072c55287ef1192032427f8a4f0b5a22fc5db4029909e00a461340c989ae09c44fd88aa805303244278b77003a2f944eb8c2f1806303c2058a950bbe3064383875b00520004610871b2362388452b8a550cd619b44fb8ce1142e191c26b8c8111920194106899520c500a60b48b910eba2d6c3ad875717ca275c6178c0308162a540d087bb0f721c940cf8a5514b633844c689ef13f600a454a88c912062e445df8be513ae300c20582cd05e22cf432b807f01ee0514340419f88921054214819f05fa27ec33685d30cbe290a0b4c75d16b61d6c5df875717ca275c6178c0308162a541988007139a295431a84150b52109c16686bf0e962cf452486110092255c013820b192d03264278c27109e2f944eb8c2f1806303c00e8b7708162a542ef8c1901920eb40b481a118421c6c8d88a5519c20baa0d0c3ad0892127c5218cbd082a10a417e86570341127e72a8eab0ca20c7a0b4c3ad0892102c54a800102d2290c65e84150852067c17e866d0343174c32f41698816000454a89fb069e1ee43dd83ad0bbe10e40cf8a571aca0bc432b842b02d221ca0cfc7b90f7623243d783ad089218d42d488d509e20bf4687819e81932ddc2058b9101921ebc0d0407f80fe07145b586d4833f0d3c35186570f721eec31a85a916d6067c55289e9093d1a164f68a570c6a16a45b58aa5093f13c436a425393ee377c396872b119a082c24f85db01fa11aa00ac01504a5006e00a801a8027005400941af802a06ba0d2c01503490b6600a82d888c30054826407d802a01f2163c015058d0d2e00a834a877b00541de4091802a1182001c0030121097600a825c80d300540344681802a351212bc00304ad19ee00a8ed28ceb0054517467380061a6a334c00314811136001844c8c8b005432243d380060f4a1d5c01507550dde00a837685570054155405f8006017a021c00300850b7600a82dc8ccb005448b465f802a3e8a326c00324a5191e0018d1a8c83005470f454d802a153231ec0150e1906ce00181b28b63000c2d84035802a00d231cc003282918de00a8c3a8c6b00546624633802a458a318c0152271182600a93028bef000c8eb429f802a0a7a2f9c00323e5179e00a8e848bcb005469a45e1802a39f22eec0152241171e00a8b168b7f00544dd45b9800637d22dac015271516be00a94068b57000c9e445a9802a))) (q (q (ReplayFast.packedGroup 6 0x1a65e98c030816199c60c8b770022112403483ad041a08b661080750e361c3c8bc907f1496290c50d8cbd06fe18d410c82e70d5e25da106cc1900171f0c1928c030816199c54a87750e322f944eb85cb0196295c52d8495138635944f78333066a2a1c0f4800a81970eb4224820d01220b144f440699806102c3338c1916ee00443ba8b91266a0cc41f3800718be2924525858f14aa081450d80cb211218d46a78c210e361c3c51a90cd099610cc034402d8f0602642b085650da217a434f85cd0059085e1f780071701084e3e1820c8423330c32e8db30075083621c81ff029e1fbc28b84270a820b020ffc14f05e61e943d184cf0b920a8c2a3840103fd00b60a784470a8e00b2014c011109e102c5bb8c2f180630641088caf172208345d4840d17ca00a45f28ba918062ddc20587c3160a2d3c5df8801100613749a8836f029e0bcc0e5420d909e00445bb8211195e2e445ad8c19180630bc2058be513ae079c61080750e3646c43878e0514ae0834501825483cf2d6c3e181e7160a295c5df8d65140610ac3b18fd3063e1fbc34184ce83cf1f0c21381e70829084660c8c03185e102c1018ba9081a2f940eac1d5005330840008029236107563e193b103a9080e1268c19180630bc54a840b0e32080c1d68be513ae02f461080750e3646c43878a5714aa280c6708a1713f63fd49d2815106fe22ac49a8a0d14560b5c68284dd0ee105464fd8ff502a1080e19287751832300c2058b91000e29545f291b11cae30843f787c3106a4ec4101420d8ee6035a0fbc68300e5079e2bd84290fde4b44010822d1e2e10041e841d58eea1f0c130873f049e39bc06084c5044e4fbc03980e3029505f61f685730432106a0b5c16b1749055e341867f00e505469d288c881af34cc0cb87e502aa145a062c439073a1dd40ee8e6f0182428c06f80c50e7a05442628816817b1dd43e182611cde0304262881702a2145a02fca4306a500c668c813a805335bc2694011805200744278031181e30643ad8bbf0c2a1d745ad8c2f16ee102c02f8b91012a2ea418b80bd0002308438d804309a631fc5248a43149e27dc4ab8cbd117e079c0448427219a162c0a48333002102f6205831717522ddc6178b5b0c2a017c5c88c190e0e2a540cf8be50ba61acc10080f7167a055c26992a7149210bc21889571aca137c8ee8ac31d91025644d9191064a0e7421c80bd0b21017e2e2840b152a001c1f38a5503aa2ea444d8ced23220e743f78427084a1a7c21484930df500c64278c27109e30bc0188a950816303c5bb8ba9062e075402f8be518321c1c5c88029003a177c0cf86b30ba6025410081f716b608442df863126761ee40be8663069e233445888e514ae29744ab8a0308d622fc7019207066a035c4118aa483ef213c5f2801d00522a542058c0f16ee2ea418b81d51722017c0cf85d30d663064383824d046607da100cb91185e102c32891cd10e616ac3e4829d1492290c3f787fb0ffa1e9c2358cbd130a149419a850d082907de126884f17ca00740148a950816303c5bb8ba9062e07545c8805f033e174c3598c190e0e07dc59e820102ae2efc26e84bb1c8a115448c86090419080626992a7149210a44fb864d0a061caa0abc5c5033e1eb41008093088a439c3268605096a12fc2a5911f02ae0312100c7790b8a1eb49f79185106a0c8417a41f7803a00a44278a950816303c5bb8ba9062e07545c8805f033e306438380f7177e06c43d68edd09a6085c0b28253149106c600e81b1088a040c0ec92430b4606dc010881b0df906c69f782a500321e8c0d88f651edd06c69688bf681ef17143bc8051040216dc78f8ebe812b213c5f2801d00522a542058c0f16ee30bc0188ba9062e07545c8805f033e174c3598c190e0e1b340c38b5b042216fc99d87b902fa194404a86170c2a03da0bec8730bca29245218333066a255c88289850b8e0d6204ac84f181e00c45bb840b175200740148a95185e0c5c0ea8b9118321c1c02f818716b616fc3d6819f0d9a025407b85c5220624b4382817d036242a49f78fd6812b00740cf80950efe084c9f78238812b1714881870503b24fbc3128837012a16849a68326830f2f940cf85d3185e1acc60c840b062e2ea45bb824d03ee061c119c6170c2a131c59e8bbf0c121374722891908aa08363fe825a83ef19448e685ab0f920a747244187849a2f940cf85d30d663064205831717522ddc0fb8b3d030e2efc26e84bb1c8a182448c845519360bbc12d41878b8a1de4881892d0e0a05f40c381b107a24fbc21488310f5a4a9a0fbc1f704260a941064213888a040c0ec92430dfe06dc2d1420da7de00642de87050df6077c2d08f0e83ef17149e091030b4a08020cfc67703e9017e4278c1908160c5c5d480290d9a2ddc6078a95003a177c0008c210e36017c10b89a10d3231fc021820b12fe280452a87d9033d07d61e3814f060a3cf20eac331000e10b44bf8a550dd242942128b130112164c1718211042642820dcc43903c612241cf92ba81ef2f945df84dd0ba61acc108870708162a5459e804b1c8a2b2422a86b101ee1fec4f9899d0666434c4cb8ddf037105a66d68bbe80fb00741438677078e0c9421c839d08ee05a4487807d04f505a61e38247048a006479b822f01e504ee192839d276a432c13d837b08ee037403ec1070465) (ReplayFast.packedGroup 6 0xbdc1ba87bd04324334173852f0c4e17d407e862e8027213c60c8c2f16ee2a542058089075a006c014801117ca1acc2e980b917a619740128bbf09ba283c4b18ffb139a2744068849d131a281459e841f015e14945ad87631f5a16bc61080130f86064c28d402588162f4c32e8c2f17ca1acc44d8b770ee6045c59e80d11b6600944df87c300d226148c881db09aa04e40a441178ee6171444d8b77114a49440f180af022e10f40db814908de04944184149887a1dcc3e182f3052e1d1426084b70a3d045e92888a50c361dcc2e28be50ba630bc359889b183201a43128c2100021c6c29585a50a32126c08b8a55082e10a4092c39f0925045e2058bd30cba330c6708e470bde0d1c1a940bda852109a05cc01b109e2f942e98c2f0d66306404480290d9a00442298bbf09ba063459e8dad139a27444c688bb1346281405c8193056e10f45ad876300963eb482580bd1842126c28087c30e861074092914c8173114c5df8c2f18322f940c68dad13a2268c59e84dd01722d6c3b18fad2096308424d84390f8605243a188692299009620590af137e31ec2e68c19152a3084000871b0e1e045c22f837507ee0fe41998024837b1dcc2e2861b03e64f0402883a10b4e505c97e807303be0ec20ddd3ef25a102f6581804b04763f1c3a940b9913612c405e832523fa06f434681e1017206ea0dec4b10fca01cc113823c83770c943ba84b11136006440b85bd1df237f20c6c89b037105de6618f89215d05269f7889b003243e418e81770fca0a62044c01b109e102c5bb8c2f1722001c52a8149109e2e442058b77000e273460c8c2f0112006c014818d05362efa0c6c1db11362e442058b7707ce0cc4049801108a62f4c5f2865d138e2cf4452925103e6000c0dd81bd073e20e423c818d079902264278089172105265d4842d152e2f92044c0110052006c5bb8089177e102c00389cd18320a6c617408988160f9c1988c19185e1b343b9845317a6197404480691842000438d80790e1e18ba08ecb8b0ebe2dfa057c89b096247f480f40338cde1ed41a9401b80520044057801b075a213c2058b77185e30645e9803317522f9403a8c2100021c6c38784d31492292c521848d143632f4199858d0bc2139c2128149050a10a415883cf07ae05541da40758f86053c2a88f8326a200645338585078d00ce057884f17a630646178b77003600a4008816f184201d438d80330e1e2d6c5f285cb023a2efc55784dd12621d8c7218a01140e1a7c50b89890b1a183c14280f523fe07fc1ff91fd0c4216142e1835a823b2f4c5ad8be50b9605bc610870f00ea102c38c84ef0b8a1dcc0f88b3d00a6034411688f9139a2804119851d09a2182c34f811d147908ce26084b723fa145c8ff815513e203ca08ec43903e21dcc44d875504b204740e08197279a47f439b836a845b172c3878cc3142e42cc6dc8db306ea0ccc19a8563090a192a10ecce1142e0e0c1ba865105c107ce2e281f283ff10e444d81e3073e39d4935812d279611e20f8c89b24a2078c45286c10d86161418a801882df1f0c2a890f903fe4fbc1e3867902de1612019c4b10eea00cc8fe867d0fca0daa00dcff7015e00a43668011109e102c54a8b7718322f4c5c88331000e27345008a55011208b45df8be50b96137426c81f1043a308403a871b0e1e341400d845f05ca0a244df86df22ba22aa0e8c89b0eea0c940e8421d80221f0c5bb8bd3045a226c205800714aa087421287ef1f8a1e943d18a3f26421d0a10ec89b00ae2d6c3ba8325073a074606e80688113102c0038a5512fe0f9c1988a951752087457b842d11b2022422b84a30ffa0742116c40b07ce0cc460c820d17ca308403a85cb0e1e123442c8a4901a20d4c1598b3c841b226c3b985c50f8601a439f81db0d8611047b685850e0106463ba80ff8f8644f413040af8052004422980af109e102c5bb8c2f18322efc5d4831701fe067c5f28c2100021c6c26e870f06ba29245218a4f12ae280c65e88bf1a0a24c404484e705be2f6207fc40b062e2ea40088453177e30645bb8a950cee1b345c883b7066210b40038b1306f225fc4cf8a55040a031c852808911b217fc17186370e36185c26e87c301fe406c11641538ec21d7c5a44087810e060c80340ff8eea19dc3e1826103060304262881701c6054c0c885fe815f00a433b801108a6226c057884f1722102c5bb8c2f18322efc5f2800709ba267c500820d16b61d8c51e8c210f860c1407f822d8f862d6c2298bbf0cee2cf4825849b0c061d0c8208a3f065e1922057c677063e00cc2298aaf113608b433b83c700320c740bb80af0872226c3f282330b86131424b8ea10c0508ce8fe8073052a4e32116c6770b7a1b046fe80db0fca14e426d40ff8c2e416c19585ff0d8629cc06f4033864a12c444d91fd01fe1f940f0830d006508361928775096219dc229839d00d6078c0f082fa80d7226c18693b508f901a63e1827e805b01ac5e94029802200a40348caf109e102c5bb8c2f18062f4c333820d17a6300c2058667183211241168c030816199c5c88a950e3208cc52b8a5514b6270c670883f13de45e443983d907ee00b2119cb911806102c3338c19042718d422482130b9a1a8c32f84150b5227a44bb84f10da501a6014884f081630bc6018bd30cce01a4106cba9062e113438d89d71c49)) (q (ReplayFast.packedGroup 6 0x275c5f28c03185e2ddc54a840b002213bc30c80211ff22ea418b8b5b06e6030c2888b91005230846bb91b0805300a452a8ce1135e194432b80d480531c1c008829f2376105421f857b154a17d4214844f0396032432b85d31492290c526846b130a27bc07e841f0daa149c332402189de303c383801d180630bc5bb8a95081600440148085195e1d745c880170c7230841de8cc0802f112438382f10342195c2e982c50f721eec52189fb019221cc342833f08d5004e0098b710f5600440098b7100662dec6f58b6f00c6005c3ba8b2516d22db4a00840314da011c2618261023e3ed48d88a5714b635944f7802100a22a2c06b40518022005c3ba8b6d02261b4c1e980d68043004403187750986098408f91b114aa285c52b8a03033201442e980210d0619fc3f2824100e50086387801106fa0c9401087752022408403d84d10a163a543aa407b89862c143d687e506ea48f40714051a362296c4f78a55142e295c6b2870f098e2c34306860b22b602dc19b81131a260692023cb6916da50042018a6d002e1124058861f0232199c4258aad193e359472b874b0c1500ce3d58b7b1bd62dbc5b68011002e11243b9910109de2da4a00840314da00441be80b116ce131c333884b155a1d844e18d6516862a1c6fc860d0c16120c3f580c701ea1d2c863852c8027004400b83890126004c5978b3316822cdc83886a9002209dc1c48a6507f61dd4019811f2362295c52a8d6519c219a44fd93a51fea233402385d301ae172c08c4047961a0ab4305403389de1aa4008838914ca0fec13b87750e320c9422487c3160a04642e5804f0cce12542d480cb002a0662009c0930e32004413b8389002e04440098047285a09dc1c48449020210e4743807b006615cc1ed83ed07be106c2cd921e8067013c333803315122f7c5dc9291182a212c42b849509e6395c8bb87850a6100ce0198a550172212a019c6671986338450b81730066026c4398285069a37e42f585f117c22ec47e188430b9e129c0a883c50ebe1184776404780220df400b82770126004c1c481110c3a011c3e18775064a10e477e93ef0206075c924813504de1cfa023c0930026004400b838904ee04440c840138022005c1c4827701260444048801307c630746038bd70be63d34612804f0e1e11ac22f8a49137e21cc1a685ea8027004400b8093012209dc050823709de0e240888719002615cc1ed83e507da0fbc0be85710836166c52b8a5b0e1e2c344e18a0313de1d541998343066a07a4270864b0bd9004e008827706e6005c050824501260ecc04882a9046e0144277838902221dd4192837d002610e474381dd008e05cc4f58a55024a363c1644047879e3cdc8fe815b008e03ca019cce11d7221ca009c0930e3200441c480170892004c5448bfd17be2f349488b8b02b2013c24a85a90029004e0088389002e11240098a0114aa045c5408bdb170e2ffc7488bc9098e0f9c38790cd0542290c2ba93a500662ad208bc635022e3bcc84485f51332047435491b105fe005208ecbe1178a1c3c68282190916482208bcb8323622e32009c013000e2e1c9b88b8d257a013c586409184ee02841228775064a37cc02883b3071204443e1809107c630746038bd70be62fa47a68117029205cc18c89cd13d63eec12f836701ea13442d681270a39045e5f483e3048a24045ca811d000e48244258319139a1d2412f40918f8609dc3ba83251be6014405083b30712044438c8117086e15cc1ed83e507da0fbc2cd8091075a0524329821314ae125442282dc81230fbc21b8245064a24041a2811d0662194c425849521e602443a38cd913d5045e3e1878309de0e2413b81110eea1c641928387022e2a245fe8bdf179a4a440278667109612543b78e57012216a450589e9144a17743ff411784ee1dd42248117075a3a1c0a4865d02e6273452a821312f60b240b18bdb0ffa069c4bb41739986026c0bb41498466098208bc7c304ee02841228775064a37cc02883b31202212c08b8331000e27ac52a811d059204940b187470e962f6c5e488890a61049618c86570121047631d913500e6152485181c6822f1f0c13b87750e3229c45c18b8726e22e042ae804f092a161c4f5809082231124062879d015650b4080c0891096074c08e8007139a27ac52a908901722f7c5dc9291182a395c2d487f70bea23c480c84f521c605cc36b40b98ebe2ec48d88bba81571e740628775064a1f0c13080c10e7e060c26290a301be089c40b8927054e052c9f78f410035024e00882770712005c00e812f00524cdc59b408987da38b41ef40298ef20b32010c2452455006e3e193ef106900560038a5513d63ce427880148027085c5b34011803600a40088089109e102c5bb8c2f1832004c5d48317015e1f0c5f286b30ba600845e9865d282238cc3f78a430f462614292841e80432ea42058b77185e2f942e986b30f860c5c1d68453177e13740558021167a36b42638c9b139a35942178d0b131a295c8ee90f30a1a1fbc8214021888a024c20583170c2e0764081924301d2168c01081110fde01cc2d586c50ca20cac2a540ab97ca114c5df84dd0ba61acc3e18f83075a06ec9f78019239a46143d1857f0a4a15142d080ab020236b464d87fd139a263428640af98322a542058c2100021c6c38784d31496290c50d8cbd0b1a) (ReplayFast.packedGroup 6 0x2dd4003884f07122cec008805b2449001e0048b75000e00246a4400780124c440048b750012300400580070022213c0048c2b244a1c64004810d1d0e013c4258c170cce0024548928f17c6125472b874b0e8e14c2003c011001230ac0848015021a001c600401580124892003cbd1171e199c00390ab139a27ac52a8a49094242242ac89c308663fb457d8c52802300249c2400b80c20026008837d001200545bb800b167a0e141c08b5b17520c9444d801d03a212c43ba814d11361f942c881e1276a07ec23f401d801200545bb801100162cf41c08ba911360e145ad8be5183230bc2058c0f0e0e007c5df875b003a308427e8fad140201f40038198803b303c008837d11360c9406e8be516ee102c9f7801d000e2e4421c80210f8e0a6200ec4dd0eb6007444d89cd140236b46918677046e0c1409d401f803a2ddc0088b3d07022ea444d838516b60c945f28a9508160df41418ced232218543bc80951842066419883e7003e178c32886770926174c35984291551007e008837d11360c9406e8030801700545f28c19185e2ddc20580090022002c7fc8ba9062e2d6c00f81bd177e13740128bd30b96131c0148c2100021c3c7848a4914863594501848d197a14a468283330abe4332014cbd3177e1dd401489cd04fa01d407f4029952a102c003821100ea2e42012c025015e19dc04340258eea1f0c06081830e7e037c1139228803f00545bb801100163fe45ad8be5183230bc54a840b00121b3400e8c0f0bbe011c5df875b003e308427e86991401007e00a8c1917ca00440048b7700163fe45ad801d008e2efc26e8c0f0eb61c1c30b840b062e2ea4617801f1722061c0cf85d30d66080425d81b10f5a3c241de92a714922804217843109be32cc691401f8e0e185c2168331000e14448998a010d3e1af435d867706823f3c7b2854903da04ca005c01517ca00441be8009003e002c0128aaf00522f4c2e58c19010a2efc3b184dd185e2ddc20580331842000438d870f147a160c500833f057900ce5e985cb09ba00441be800b1136078c935808516ee1f0c01989cd14aa097c307827d0d3e03d40b7883917223acc02b84250fde1e8c2a38019276a06fa019ca950816001c108816f172100a644d81e324d6185c244871f026e006407485bd27361f94189402580220df4004801f002a2f9460c8b770816114c4528bd30ca2172c0128b9107ce00a461080010e1e0a8402f40298ee6186c452845303c601a41068103000604c40cb85fc804b002400f8453002a00940f8401f8012078c005889b002a2f946178b77081600441be801d181e185c0dc8b91000e280452a801f177e2abc3bf84fd0e3e04dc13f80e91db9007e44d830324a200a4214869f0e36105a00ac00900220df400a8b7b16e22da40198063003e0c9444d804903a212c43ba811f1f6a008402890cd085211f423b859103c20f348c88a1480a300441be801f00c60c9444d84b10042074408f840314ae295450190b916ca114c8c881430f5a1f942c8825703c2025c9da4033802a2dc4004801100663ca402481bd0f55012600a80a8808f185c0f987790b6e1a3407b4033802a2dc4004801100163f5404240299136099200ac00900220e2413b862900162cdc5a08011071209dc314800b165e226c192837d002a0744258811f0fe200843348a0114aa42e48668b2b085216448c840218872051a00ac011071209dc314800b002737ac59a400b91360c94884901f03c64ed40fd85bd0eea007430b939b0e0a019c96a40098022004c2058b77185e30646018be513ae002459e838507022d6c5d4801504062f4c06886671bf23d244df8b91197a002c8d88c20802b2ddc008838117520e145ad8c19152a102c00e8c0f0e0e00543ad84dd0c5a3f8c25d87fd002e338400380c917222a9417881c51a1d005e4e68a0114aa1844691841501ea08dc21490dc802b303c38385df07022ea454a840b002a2e4400b8c21000246c452a8ce106960cfc32340158e0e0cc400383e7009227ac52a8415087e2ae435f899114920f2c4fb895708d6175c454820b0e620d5c066834e8013004c5f28c03183230bc5bb840b002200840048ff917520c5c2068b5b03aa00b2004c0210026275c5f28c03183230bc5bb840b002200245df8015010a32bc3b1802918421c6c28740299722102c0f38bd30cce283c6518212802b306426e8c030816005461080010e3645dc0bd8bd3018a2e4200ac4dd08920424601840b01562f4c2e5866712c6002c2f384c7069a034c5c8843508662ac432040098042004c4eb8c03183230bc5bb840b00220df400a8caf172210e40ee8b0517a6199c0148c210e36002419f8e248053199c3b98149042605cc52a401589de112438c810913ae300c617840b049a0434050839517a608dc4b2866713aa1dc49468c2100162e441f380150ffa16aa010c1090026275c5f28c03183230bc5bb8a950816004400e8c0f0bbe1c1c0108bbf0eb613742ca862d08c23f8c3f787fd005200cc7fc8ba9062e2d6c1b7851107562e44570804714ae29544fb89571aca280c67082911b52348c45a88c9108e175c57c81ef11ce2eca023c4150af610a40e5403389ba300c617840b002211241ca824d195e2e441788d0f0242326a014c95f12c223540648a491486359465e861103461052010cc0f003a)))) (q (q (ReplayFast.packedGroup 6 0x347098dcd0bee141c075837d14c6008c1334033800e004c427803307da0f8c20483e50a9e0e3c1fd808907de0f6c2f3884b03661d646bf839a8113001c1fd8947011100ce009884f06fa00cc0038013109e37044259355151a02fe1c9838f03122cda019c84b016e00cc5248a431aca32f40148555008e2ff45e68bdf1c722e8a023c7590e964b22019c0330eb2011a052d3ef1dba20da035c007011e1a2441783251136037403586e7014a249c1aa8018814b041c05191af017e3b44052408b93ea31ac04540d78e0e390c27184e1011627345008a550c1a45c47418416811727d450b845b0e560dd419c833707b9017e02f80068027001c00983ed109e022c1fd83910692219c6f5839a8117004c0448095000e01148f481aa8083001c814861500824734344840f26964b0489393b5043e17e4932808a8083001c44d910300c2008c6c98041242e4b3c89340d5914a078c44d8d7d24d603740e7801900ce1b8a00fc00717e2485c9a58673276a039c9f5918b06d1004e00f80ab003e004c03794128193001c049809711360c7419180850b0a01cc9e680c308da006429c93f70149028600386770c2a01842fd85ff097e4b3a049c0072052226c0f1926b010a1c0433c8585242e0c8c10340858d8207aa00fc00710ce004c00f882b000e219c1928049010a212c3ab93551d1e1fbc0508deb1796024c5ee40a1979a2f7c049c6b3017902160038867105e1854097401f800e004c00f88671055007e003884f06fa219c1928049025e226c67691910fde0214328801f092502160038ced0fde464444d80710ade02147978301276902161ec8ebb148632f427d842680e3025c2e880068027004ca0980a10155004e00388671056001c010807110ce0334224884f26f60c6432b8085091e2ab461b80ad002603544e18d65140615a48648113021e1b4c85789eb13d22f2c5e68cbd05150216003808f109e0df478d807110ce0c6432b884b186e1d5c9aa85d30b82021473380d90a9a1484702922d1486057c52a898505b2058a042c0070cae0c9476e80c9276a20d43f782c91c4a296c1ec89ef1b1a279a038c07101ae024c04280ab8122212a043c0070f86021c208905906c602ac07040d780e2504a028c0071dba0142063c0071e36485c960807306c6462c19182d5043e06b404593eb0a861534328865880e3001c433937b000e219c415800710ce04bc0038867019a213c1be80d30c3e1de40638c3701ae150403840d78d52038c5248a43149a270c6b28cbd13de395c7c6866721e101c603883250f8e18ec89a890104f5031e0038867019a213c1be80d30c3e0c9490b80c701c629344f780df022a108446f85ad0b764ed406b847481c703642a6917908e249fa063c007242e219c069861f01c615242a3842109da4ed446f8f2f104a16c406340e3800e485c0718659224d038e2d8800681bf001c90b83630b62196206bc1c10dae1b64354932281ab05845c540d3800e023c33f80d10c462c5409485fe81a3001c047867f064a12fc30180d306be09ec12280d10115034e003808f0cfe12fc301864301a314f432c40cd800e011409740cb8ee63a7a064c5bb100220d2009c013166d015e6708056816b22d405a40b1800e3c9c68481f70c0501ee33180b08013198c33088c900f60022063c0070746485c1b080ab0436089426440c5800e473413c80728187226c0ed86c32799030600380eb0c321e4a050c0a1010902e630184bd214502de92e800681630fac1a940af800e1d5c3b08dbd16b100762c2812b00e5006e00385c50ee61f0c00e826105d2065439f84b700e6088c070830b029600640ae801a8137026c04940ab800e152431f406f800e40a41cb88670ee6025402980ab00de10448c6934b096e4ed4274851c8157001c433809500a61dcc814889b0fca266c75e82bf09820c7428e826123050276003889b072e40a478d87e513361314344932d0c0615f404585370e864ed41af847908ee076c04e40a98122028600383971e36291a01fc03f012f001c44d839700de078433e934b061a4ed201fc00710ce025402980970ee640a444d87e513360afc75e867909820c7401f857d0b3e202a04dc00720520e5c78d86770fca266c262932d0afa144c3014087800e021c4cd40858ee6025430f8053160e001c04a80530ee60e5c90b899b2582463425b85230b32021439e4097800e0e5c3b9911905d209840cb8073096e485c6584095800e0e5c3b982208127001c1cb8f1b0fca266c262867f160a2c52048c15317721dac5aa408780e235b42a091c2810b20a40d640258042009203ec0070cee0d042a4854111ea473c3e48fbd011501ee19c88a680eb001c9ae80610b8a185405992ed125a29ec40a857680d3159c04c40638d3e3a92030c0070c2a2faa02fc615105d016e0038677060a4ed41cb8f1b1dba4d2c003867f00a1015e33883eb10e501462a08659226a0d92027c021216205d48574049800e40a444d839701ba1eb406c93ef106d011e93f933880672ff470b880c8063001c112821b239a05fa014c4191839009632b84e480430cf400340098cc2198c4648ae30041001e0048c2700122dd4003820e804324d4149401f885241fa00ec6790f9a08fa00ac69f04390046829800b94ae109a003c009184e002460b8b75000e09dc8fa40078012) (q (ReplayFast.packedGroup 6 0x2f940be8b3d181e306407f806b01422d6c5df8d810096016c61080010e3613f47c88a01140e281450b89a50b1a32041468501211a26a452c86de802f00c40068029181e30bc60c8c03002e01445e9866701522b6c5f240a9801a037c054814f01fa06345f240a9801a00a460c8c2100021c6c2a690cd149610a450d83cf050a1632028c017008b049c06f84391a562b3c0c34017805200c40068b911806112460c8c0f0e0e30bc00b8bd30cce01145ad906917ca275c2e58adb004211ac26390890b52270c6b28339066e29ac3768508808b00a40068c03002e2f4c3338b91181e30640228bbf17ca275c6304045801a00c40148c0317a6199c2248c19181e1c1c6178045167a2f944eb85cb15b6008423586e902160ebc3204017801a00c401480ff1806303c6178c19021a005c5ad875d01522efc0688b3d17ca275c31684dd00a22b2452180c681a3003407f810d181e046408e8be500a218b2054c00d181e2d6c3ae80ff021a300c0548be501a2308476e8051023a047c039918b06464fac0c240518cfe0142068c02902623302054c119026619fc08e401781fe023c33f80a901a600346078bbf0eb6300c383814b1fce2f94095820509ba126c7988016815303fc02280d08063003454a402988160036006803100520be2018c03110961d5c0a4400d82de00c4425800d269e066c82e400d815200c4014800d019a0be205fc0ed0fca050a054c0311096003408380a920b900c605f816f006202fe427884b005202fa066c0cd0eea04046c587e501da048209dc14f01660b2c2068b4f027611149f7416f801a037c0148db702dd036606c8602816702cc070814f079202ca0c6c42908a103ce10485db08bd03960c380df0cee068c072818d01e608bc87c4031801a00c40c341a3855e02143244193a11a0dd200ac0150431054e1a78aa481ef0b2c0a7811307aa0f448c5836d01ed017606f8153087a01720c3c0df23fe462c0ac417581be0b0a0b9c43b054605d201bc0af012205cc071803701da064c7718073097214fc6f384990d920184275415b88720632018c00d016e04340ad80df005210e469580a321ba09b423b84751d3a1be40184029909600a461a934f030e41720abc0e10299036633f8683024203640394135826a055c34740078cb6001a0d0d32d000d066632a8006832b18ac00341938c86001a03bc077000d06466a88006831f11cc003418d9e5e001a0c4ca8d000d061e6bf8006804300845564185835a001a0c1d029000d05fe194800682fb2fc400340e581ca001a0bdcf27000d05de4cd800682eb422c003417399aa001a0b7d127000d05ae01084aa82c71fa4003416190ce001a0afc4b3000d0576010833a82b708c40034159a57e001a0a9c929000d05461748006829b384c003414b9b9a001a0a4cdbd000d051e9ed800682874f74003408f811e001a022c045000d04ee87a8006826f207c00341358c9e001a099c6f7000d04c68b78006825f0794003412d9a9a001a095cb15000d04a61398006824f36240034125a6ba001a090ca93000d047e9608006823b485c00341198b2e001a08bd199000d04560108ad68227446c0034111a252001a087c0211215043678d8006820f3a2c00341019ab6001a07fc397000d03b6076800681d703ac00340e781ce001a07ecc4d000d03de1b0800681eb008410a40e986d2001a071c363000d0386202800681bf0ff400340d98456001a066c229000d02de1d18006815f0e6400340ab874a001a014c0af005202ac00383a7016d031600387c31f060ba49fe40b38b0a07d2057c029001a02b6003819703f90226003867726b901b60038dcd1c260b4c20380c4809b16045b540298052504a023c00701d6186437b86010d0619fc25a80731526087c079864e805301340978095025e001c044806d128e13bc0848505091e212c01d83bf139a295401480ad02c60b2435986331fd20bbc023824281130224026c04d073502563d080068113001c04487a1025d0226044812e8123001c10d824a8113001c03689470ef20dcc282884b077e0254014840d011202442a64095a4fe1d640ac4091948632f49bd8e3902d50226006814f01120f44214844500324fbc2dd85471062111c04687ad0d3e35c2044c007001a0f6488d85c1001a053c3e3854105a220c422386510fde1a7c712406d800e00341fe806d26da0ca40038091001a0ff4036936d01110246003806d001a0ff49b68095015502262098007074a0ff421c8477117247fa036c0cd2825008e003899b00da415a006c023001a305c057884a804700349c24013800e078c9a5807314c2039c41c400d8026213c01180b306120224003884f01b200341be941310961d5c048876122323ee42e2861b032e2d1c5a28073118e039c0ef818f10721bf4851869f01961eb47e540d996aa0e345d140c1800e03ac7098dcd05a648a205cca0510b502ce009884f06fa0304059884b0eb202dc05c40c1800e008c427837d0f4202dc09740b9966a0e3c5d040b3966e0e3c5d14033800e12cc30a8beb27b6091410d80b3064209ea011c013109e00cc011808988120e341a44023909e004c019830923e2008c4258089071a1d845d14089968e2d4471c8b4a8047001c427800d06fa03ac7098dcd05a617dc1d48185004603049138aaf017204b2011c007109e) (ReplayFast.packedGroup 6 0x345f285cb18321d743838c2f04922ea43188b91002e1e0c01585b91f6624bc3fd86bd1492292c52188b7091a18f44d883391586311c29a84a5092100ae0068029006230643ae8707185e09245f28631267619c4455802b00331af435d8aa4801300340148c19181e000c004802f006a2f4c0098ba91722005c5f2802b0d3e01149b280550c4200643288ca8803302bc18280db0c92152490c80a30a2a010418d8018808b00342e28779008a19442c285b90f920c8470040458ef21714057830501b619242a480f10146010400c92231dba06040714041815e06d42258a26805700a4006803117ca30643838c2f02ce3f2c7d98a570f761ee43388d65091a232412f8339066e00aa01ac029001a2f4c6178ba917220f8438386750cba17348588339066e16e47d98a490ff61ff435c89c3216a311a017c00d00122f4c0098c2f00062ea45c88c1917ca003401485cb021209346078707012a2efc3ad84dd0492131c01386bd006a0cdc7e7802f00ae280201ac00d181e1c1c24380b90b6900be0068031181e1d6c383816b1abe3f3a013caf502cd00260188029001a004c0018ba91722005c3c18c2f085a0f8460c8c0f0e0e009c5f286b322662a5c7e58fb3066e295c52a87bb0ca202bc6b289690066029c0044027801a000c5d48b91002e004c6178c190cee007c0578032803f00345f285df0d9a303c5df801f0d3e01f43f789ff11b1007e0148031085a0f840b38fcb1f66295c52a85670f7624ec6b2896902da36a442383c080270034018802900062ea45c88017185e10b41f08c19181e1c1c601844d00262d6c3ae933b0c62007c59e8fcd065a07341c5898112fe00d44fb8ce11dd62baa00fc029001a2e44617801701d6275c7e58fb30f5a194409986031eca44d40a54017801a00a461780010e3641da009c00d006200a41268b91175230bc601840d085a0f84607870700262cf40e68be513ae11447e58fb30756296c52e87ad0ace1eec45589ef117e25144db86d708b216b4183830f1076020417187571fc616ca009c00d005200c45c88ba9185e300c470842d07c2303c3838189177e1d6c2ca8be513ae114426e85791f960eac52a859d108e1eec05a89690781000e022889b0006004c02080df01fe10e40bf91ff1a5611dc23c918b01e2063a009c0df1136056a001c00d0052011400b8c19181e30bc5c8804117a619740248b5b17ca1acc6308bbf003e000c014800d185e2f943598c19181e1d745e985cd0cba1c1c59e8ab3005e390c271804b0026121c0c58a051f26009a025c4332496327420b402f801a00a40188c1917ca30bc3598c0f0cba2acc2e687070ff61ff4009848d08be062c2c489d913e603e425684d5132e2aea009c029001a1acc32e8339066e009c62390c9028227344c684d4800703fc2e2889b2812035492880030025007e006803100523064607875d17a6173432e8707185e308400080790e362b3419c833713e6290c4cb8ad900f600ba009c0ff003e4fbc400881302061104009837b0ada24043d4401f81fe226c00f8edd0926019c07393b501d21684718401f81fe007c2b687a2809300340188029002e01045e985cd0cba2e44022889b1832303c3838c2f016e0c945f286b318c22efc02480dd19da1fbc9f78ab3184201e45668339066e26fc52188ad0e260d4c03d83e9119901060068045002e30bc5f285d30d66012c0068c19181e2d6c3ae817d00a62f9444d870701fe060c0868041177e1dfc72287ef18921c6a025c00d002e30bc0228c19181e003419280b71136060c06e805f021a2efc052875b02363082022c0290062003400b8449181e30bc601804b075a037c0228bd301de26fc521917904e21eec02740259aca0092025c00d002e30645c88071001a00a4617844918062f4c2e686a3181e0ddc025407f93860092038c01700e200340148b5b172230bc60186a30cae3064607870700fe2cf40a68be507b2174c5518a49148611ac65e898505b2114203fc00d005200c4607875d17221a8c32b8707011638142138e250f761ee452b8a5514b60f641f589f7140626344f78159119a492c7c9874d040a176c1318cfd1ce201fa045c00d006200a45c886a30cae303c3fd87fd01161eec3dc807f011a1ba452a8a5b19c227bc5628aa2811b00c40148ab5109a0724320408b801a00a401887fd0ff6303c3ae86a30cae1c1c755922d1492290c52a89f7130a422420a8c8f05b203cc2fa407f801a00a40188c0f0f761ee40458a5514b633844f78ae900fe054a045c02900621ee43dd9089082a199435f8ab5149a07247b04071801a005c60c800d1722112404785530095016e0068029185e308438d8e20809700340148031185e300c3518657181e1c1c5f285d3004a131c6b2846b1d8e0aac6d4833709c2229c45489b5157216cc2288d1d06cd005e00b804b00b601ae06f80ff1a56024c07880e280b700c400680291722012c5e980171832303c3838c2f01fe014461080010e36016c5ad875d17ca172c06b86bd0d76022c5008a55249633ac12886df153e26a419c848d099a28649098c8080b7003407f809317a6303c5f28faf177e464402d80710ade01ac49380a3011901ae04280da80b7464407f81370b09014607f80930306025c44d819901860324052404b802e226c072800d002e30bc00680291722))) (q (q (ReplayFast.packedGroup 6 0xf8438c87830f8606445828b5b177e24c4422892f22aa2c641e0816d00d10066014800d006230bc5c88009175210b41f08be5000630643f7871b0f8606443d287a3160a2d6c1428541177e02c43b184dd0936003c0448677167a412c4cf899d12d22b2409183c2801f10345a74009801a002460c801918421c3c617871b00022e440078c03001a2f945e985cb000605845ad8c19012e00fc0c18177177e19e43b180631c89006600680190fde00240018449185e30640288031005200345f28bd30b96300c4eb86671cae008427b8d650ee6283c5df40198012000c3e187a30a8203fc0438023022d0016006802917a6199c8bc907f149610a450d8005079d003e006803100521c3c5e9866722f241fc5258a43143632f41bf8635051e0ee455c8abf0a41002604d8002800b0a141bf4003801a00a40188c2f1832303c3838003175200241d68be50032174c359800517a6197402d8783003e2d6c3ae933b0c62092401a800f14ae29546b28ce1131a46a427c84d5083e0d3c0328aa51362067429984e10c25003e0148031001a19745f286b30ba630642f08a97116217d44a589a91492290c246898509aa107c05d8533001e043a00fc029006200340018ba9000a303c5f28c2f00321acc5e9865d00b6113460c8c61177e00241d68707003e504487980bd07e60fd452b8a550f7222d46b2848d131a242426a80bb028a025402c401f801a00a4607800317ca30bc00c86b3000a2f4c32e805b0f06174c00483ad1752306438387fb0ffa007c59e86090d962acc46788b71d9224244d8874b035e092452a8533152e244c3dd802e803f00a40068be5185e00643598c19181e00145e9865d18c22efc0018ba900b602542264005801a00a40188be5185e006435985d300120eb40018ba91832303c38385df003e3084000871b00b6086458686630cc2295c52a89f71406338450b84fd25ce00141bf837500ca248449e81f90a5e265416b84af0eba03d4398401f806200345f28c2f0d66174c1d68ba9181e1c1c3c1802b16b61d74318801f006e43cc52b8a5514b6280c235898d12623e4c128874d240e2efc0ae825d00da04fc07d8431167a070c46d4037801a303c015801f17ca30bc35985d3175200f401b8651239a038414e83d5079e04e42148423222a2a5a01ec12502ae473200fc00d181e30bc5d48b5b0c622f9460180290d660eac00f402b801a2f945d48c2f025e00ac0af91cd006e43cc52b8a0308ce2efc0488060806f0034014804125ce2f942e987fb0ffa00dc1c1887307ea00f201bc0290062198c33088ab006d01060068be50d6629245218d65197a15ec0308168806f003459e8be50ba600da01ec00d005200c459e8be5069e00de3048aa480570034014803117ca1acc2e98c0306ee195c26383ab003e10bc3fe91bb22f615e452d83f316d63c0200fc0290ba6131c32b86b306ee007c91689cd13d6295421591eb0cca438a00fc02900621eec58f88c9058e27a200cc00d00522f9400483ad00062ea460c8c0f0e0e30bc0158bd300663084000871b003e2d6c3ae933b0c62092400c805b0d7a1aec01e8aa4803300a401886710086234449e801905ad007e0068c19185e303c001802b175200240198c2100021c6c01b8be517a6172c3838041167a1824263803d003e2a9201ec00d00522f4c2e584c7000230846078707135200f4021854d1492292c4e18a1b032637fa021c029006219bc33888aa807b00a4006800118422ea4607870725ce0fcc5258a430086286c65e82b506ea0864909803c803f00a416d842f010a007a020c00d1832000c5d48009005600cc0008be5181e2f4c617871b1f5e2efc6108095006f00345f28bd30b961c1c15d4033801a02cc226402b80520034018800917ca0eb40018ba91832303c3838c2f0bbe010459e803316b603dc3ae933b0c620e2c61080010e3600ac60180450d3e086401b8a571fe227dc04f805a808b00a400686770e3600046108c190e0e08743248a01243213f48cd8bbe806f086416b8a57127a280c64c8082806700345f280091832303c6178037016619dc610871b001a00a40578033177e1d6c2338131140100de014800d185e000c0048be500822cf45d48c0f1806275c0e683ab015e04b4022805b059607dc01b4045801a00a40188be518321c1c328866b006e3084000871b0c5a46c48d28a5519c2285c973804d06e900de1658113006d01060068c0f011203ac0238c03026a2efc0a7862c806b25ec3fd8a5714aa280c4c682630e9900be0188029086219742e6894b154a2924521834f1386261406785ef083e3f043df402b801a00a40188c19181e1c1c6178c2100021c6c01584311fe21abc83f817905ae19ac09e402b801a00a4617871b0002308460c8c0f0e0e00ac2a6805b1492292c35689f714362a9456c837513524232015c029006219b433588d1115624f455286ad05ad007e8668013843a2952004c00d005200c40018ba91832303c3838c2f172210b40048b5b0eba4cec318802f167a2f9400986b3152e3f2c7d98a5714ba1ee43318a03035222ac9038aa480270034004802f00a62d6c009800317522e4400b8c0f185e30640158bd30cee007c18285c50c2a29ec0a38edd125a20b403a402f801a00a40048b5b00262e440018ba9181e30bc5f280c117a65094015c0290062) (ReplayFast.packedGroup 5 0x3af487c846908ca16f429d8006801f0034014803101be11245e9865d0b9a0eb46178c030d4603bc4df8a4313d207a48bc90b10da605c408a400b805200340048005000630bc60c80cd16b6005400680130012000c0668b5b000a30bc60c87c3160a2efc3b18be50d661374005800f0fde0042007c00d17ca4b448e680770852326a005c00d185e1acc3e18b05177e300c007842b0fde35940054013805200340048003019a2d6c0028c2f1832004c00acc2100021c6c7028c0308a62efc1b88be4801300340148005185e2e4400a8bd30cba00245d482811f650026014800d000a000c6178c1902c22d6c5f280091842000438d8e05180601bc1f84009805200340028c2f17ca1acc001801517a619742e68c190f8600245df827d09ba27347fd898d0936107c0bd81a10a4a470a004c00d1832000c002801500de00342248c2f001200340148031180611245e9865d0ee6098424d807f1e6900560068b91000630bc60c801500322ea421688d914ae29545018ce112d2005c00f8be4803300a40068015000a000c6178c1902c2004c5ad8be5184200047028c0308a60fc200ac00d172200140018c2f18321c6c3e18b05177e004c5d4842d201e2f92009c00d00061f0c5828005185e3064224809d00130034014803117ca1acc2e98bbf180600946d44005801a00a40018c2f18322f94004801517a6172c00c8ba900663084000871b0e1e00143668013177e1374263801b16b61d8c498913f249a280450386bd085e330c67089a514a2457427c835d07e600e200dc7750291004e00680290006002400a8019175200cc6108001185e1c6c60c870f000a058c056801b003a10a42218425010a004a00ec11307a20554078812900e5006e2e287730fae19e426080cb03421f3c6c982b8800b00346178c03005a0f640024019801a00540048c2f1832006400d8c210002003438780df000a01ac601401b82ea002200cc00d0012000c61787ef0e361f0c08884ce802b0034014800917ca000c6178c19019a2d6c00c801b18420004387801d177e24c45008a0514b2005200ec773098602fc06c401b8006002404d813a803300340018009013630bc3f7871b033e003a004c031005200345f280030e3230bc60c8b9100122ea41f0842d00322f4c00b802d0f0606445ad801d0fde23648bd907714ae29543378671140633844b480991632006c4228254803b00a40068b9100122ea400c801700061f0c1f0802d17a62f946178c190f4617242a0801b177e4c84013817b03421a7c00e4019801a30bc5c88009175210b45f280031832006446c8a5714aa280c6708969002e007e00680290062)) (q (ReplayFast.packedGroup 3 0x14004800b17a6001c0078be50d660004006802900621b345d485cd03222d6c0088bbf0ec609f426e8fd1098e27344e88431085e35ac01d4011801a00a401881910f061acc5d4865d0b9a1c643b985c5032e054406280730fde0594a0890f3017a0fcc52a8099131a156c20f400f801a00a40038ba900162f4c0028c2f18061134351800180021c6c05e4007801a00140018c2f183205845ad800718422f941f88029001a0014617800700021c6c7028c0300de000a003c00901be002c00280030f8605cc007889b000e4fbc400805d03b62074771810501961c0c0558620800f226c0b987c301be1e8c96881951d62) (ReplayFast.packedGroup 0 0x200346134001801a00a460c8c2f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1510,(R Z4143 u56 56),Z1510,Z1510⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 Z297 7),(R (R Z3207 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z3923,Z1002,Z1002⟩,Z1640,Z2361⟩,⟨⟨(R u91 Z503 91),Z3439,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1155 71),(R Z3996 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1824 u44 44),Z2485⟩,⟨⟨(R u70 Z667 70),Z3616,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1387,Z4079,Z1387,Z1387⟩,(R u7 Z1962 7),(R (R Z2698 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3816,Z878,Z878⟩,⟨Z1530,(R Z4159 u124 124),Z1530,Z1530⟩,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3313 u124 124) u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3940,Z1043,Z1043⟩,Z1698,Z2383⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,⟨Z1202,(R Z4014 u127 127),Z1202,Z1202⟩,Z1850,Z2548⟩,⟨⟨(R u7 Z701 7),Z3654,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1409 91),Z4095,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u71 Z1999 71),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2925 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z924 u27 27),Z3868,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1566 91),Z2306⟩,⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),(R Z3960 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1731,Z2410⟩,⟨⟨Z596,Z3534,Z596,Z596⟩,⟨Z1271,(R Z4031 u127 127),Z1271,Z1271⟩,Z1886,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z739,Z3708,Z739,Z739⟩,⟨Z1451,Z4111,Z1451,Z1451⟩,Z2049,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3117 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z966,Z3900,Z966,Z966⟩,Z1616,Z2337⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z3978 u127 127),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2465⟩,⟨⟨(R Z628 u69 69),Z3582,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4049,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2656⟩,⟨⟨Z781,Z3743,Z781,Z781⟩,⟨Z1485,(R Z4127 u107 107),Z1485,Z1485⟩,Z2122,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2857 u115 115) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,Z3792,Z849,Z849⟩,⟨Z1514,(R Z4147 u115 115),Z1514,Z1514⟩,Z2188⟩,⟨⟨(R u71 Z303 71),Z3231,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,(R Z3927 u115 115),Z1013,Z1013⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,⟨Z1164,Z4000,Z1164,Z1164⟩,Z1833,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z674 70),Z3623,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z4083,Z1391,Z1391⟩,(R u7 Z1971 7),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3824,Z886,Z886⟩,⟨Z1534,(R Z4163 u56 56),Z1534,Z1534⟩,Z2281⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3945,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2388⟩,⟨⟨Z568,Z3505,Z568,Z568⟩,⟨Z1212,Z4019,Z1212,Z1212⟩,Z1860,Z2560⟩,⟨⟨Z709,Z3663,Z709,Z709⟩,⟨Z1418,(R Z4099 u124 124),Z1418,Z1418⟩,(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,(R (R (R u57 Z2929 57) u58 58) u59 59),Z141,Z141⟩,⟨(R u91 Z935 91),Z3876,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1587,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1742,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R Z606 u5 5),Z3550,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1277,Z4036,Z1277,Z1277⟩,Z1895,Z2597⟩,⟨⟨Z752,Z3715,Z752,Z752⟩,⟨Z1457,Z4115,Z1457,Z1457⟩,Z2061,Z2783⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3124 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3905,Z976,Z976⟩,Z1621,Z2342⟩,⟨⟨Z460,Z3418,Z460,Z460⟩,⟨(R u7 Z1126 7),Z3982,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2469⟩,⟨⟨(R u6 Z638 6),Z3591,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),(R Z4053 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),Z2663⟩,⟨⟨Z789,Z3758,Z789,Z789⟩,⟨Z1490,(R (R Z4131 u107 107) u127 127),Z1490,Z1490⟩,(R (R Z2138 u44 44) u58 58),Z2803⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z3797,Z860,Z860⟩,⟨Z1519,Z4151,Z1519,Z1519⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z311 71),(R (R Z3236 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),(R Z3931 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,Z2371⟩,⟨⟨Z532,Z3467,Z532,Z532⟩,⟨(R Z1187 u56 56),(R Z4004 u115 115),(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1838,(R u57 Z2502 57)⟩,⟨⟨Z682,Z3633,Z682,Z682⟩,⟨Z1395,(R Z4087 u124 124),Z1395,Z1395⟩,(R u7 Z1977 7),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z895,Z3835,Z895,Z895⟩,⟨Z1544,(R Z4167 u127 127),Z1544,Z1544⟩,Z2289⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3951,Z1057,Z1057⟩,Z1716,Z2393⟩,⟨⟨Z576,Z3514,Z576,Z576⟩,⟨(R u57 Z1223 57),Z4023,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1430,(R Z4103 u107 107),Z1430,Z1430⟩,Z2022,Z2759⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z187,Z187⟩,⟨Z953,Z3880,Z953,Z953⟩,Z1595,Z2329⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z612,Z3559,Z612,Z612⟩,⟨(R Z1291 u58 58),Z4040,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1904 u69 69),(R Z2618 u59 59)⟩,⟨⟨Z761,Z3721,Z761,Z761⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4119 u56 56),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2074 57),Z2787⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3180 u58 58) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3911,Z981,Z981⟩,Z1629,Z2348⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3988,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2474⟩,⟨⟨(R u6 Z647 6),Z3602,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u123 (R u91 Z1358 91) 123),(R Z4057 u115 115),(R u123 (R u91 Z1358 91) 123),(R u123 (R u91 Z1358 91) 123)⟩,(R u70 Z1944 70),(R Z2673 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3763,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1494,Z4135,Z1494,Z1494⟩,(R (R Z2143 u44 44) u58 58),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3805,Z872,Z872⟩,⟨Z1525,(R (R Z4155 u115 115) u124 124),Z1525,Z1525⟩,Z2264⟩,⟨⟨Z315,Z3306,Z315,Z315⟩,⟨Z1035,Z3935,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2379⟩,⟨⟨(R Z551 u44 44),Z3473,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1194,(R Z4010 u124 124),Z1194,Z1194⟩,Z1846,Z2541⟩,⟨⟨(R u7 Z694 7),Z3645,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1403 91),Z4091,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z1991 71),Z2725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3841,Z902,Z902⟩,(R u91 Z1561 91),Z2300⟩,⟨⟨(R u1 Z383 1),Z3333,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3955,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2398⟩,⟨⟨Z580,Z3521,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4027,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2583⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1439,(R Z4107 u115 115),Z1439,Z1439⟩,Z2042,Z2770⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3110 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z961,Z3884,Z961,Z961⟩,(R Z1611 u64 64),Z2333⟩,⟨⟨Z446,Z3385,Z446,Z446⟩,⟨Z1105,(R Z3974 u124 124),Z1105,Z1105⟩,Z1751,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z619,Z3568,Z619,Z619⟩,⟨(R Z1295 u58 58),(R Z4044 u56 56),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1914 6),Z2649⟩,⟨⟨Z772,Z3737,Z772,Z772⟩,⟨Z1481,(R Z4123 u107 107),Z1481,Z1481⟩,(R u57 Z2081 57),Z2792⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3199,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3916,Z998,Z998⟩,Z1636,Z2357⟩,⟨⟨Z481,Z3433,Z481,Z481⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1820 u44 44),Z2480⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u123 (R u91 Z1368 91) 123),Z4061,(R u123 (R u91 Z1368 91) 123),(R u123 (R u91 Z1368 91) 123)⟩,(R u70 Z1950 70),Z2692⟩,⟨⟨(R u1 Z809 1),Z3780,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1500,(R Z4139 u127 127),Z1500,Z1500⟩,Z2161,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2836,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3787,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1511,(R Z4144 u124 124),Z1511,Z1511⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3208 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3924,Z1003,Z1003⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨(R u91 Z506 91),Z3441,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1825 u44 44),Z2486⟩,⟨⟨(R u70 Z668 70),Z3619,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1388,(R Z4080 u107 107),Z1388,Z1388⟩,(R u7 Z1965 7),Z2700⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3817,Z880,Z880⟩,⟨Z1531,Z4160,Z1531,Z1531⟩,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3315 u124 124) u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3942,Z1045,Z1045⟩,Z1699,Z2385⟩,⟨⟨Z564,Z3498,Z564,Z564⟩,⟨Z1204,Z4015,Z1204,Z1204⟩,Z1851,Z2553⟩,⟨⟨(R u7 Z703 7),Z3656,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1412,(R Z4096 u115 115),Z1412,Z1412⟩,(R u71 Z2000 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3873,Z925,Z925⟩,(R u91 Z1571 91),Z2311⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1079,Z3961,Z1079,Z1079⟩,Z1733,Z2412⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,⟨Z1272,Z4032,Z1272,Z1272⟩,Z1889,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z745,Z3710,Z745,Z745⟩,⟨Z1452,(R Z4112 u127 127),Z1452,Z1452⟩,Z2051,Z2780⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3118 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3902,Z973,Z973⟩,Z1617,Z2339⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨(R u7 Z1120 7),Z3979,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2466⟩,⟨⟨(R Z630 u69 69),Z3583,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4050,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2657⟩,⟨⟨Z784,Z3746,Z784,Z784⟩,⟨Z1486,(R (R Z4128 u56 56) u107 107),Z1486,Z1486⟩,Z2124,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2858 u115 115) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3793,Z854,Z854⟩,⟨Z1516,Z4148,Z1516,Z1516⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z308 71),(R (R Z3232 u59 59) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,(R Z3928 u115 115),Z1017,Z1017⟩,(R u1 Z1655 1),Z2367⟩,⟨⟨Z528,Z3454,Z528,Z528⟩,⟨Z1168,Z4001,Z1168,Z1168⟩,Z1834,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z676 70),Z3625,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,(R Z4084 u115 115),Z1392,Z1392⟩,(R u7 Z1973 7),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3825,Z889,Z889⟩,⟨Z1537,(R (R Z4164 u56 56) u127 127),Z1537,Z1537⟩,Z2283⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R Z1054 u69 69),Z3946,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2389⟩,⟨⟨Z569,Z3509,Z569,Z569⟩,⟨Z1213,Z4020,Z1213,Z1213⟩,Z1864,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3665,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1427 u124 124),Z4100,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2005,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z161,Z161⟩,⟨(R Z947 u115 115),Z3877,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1588,(R Z2326 u125 125)⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1743,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z607,Z3553,Z607,Z607⟩,⟨Z1280,Z4037,Z1280,Z1280⟩,(R Z1900 u69 69),Z2600⟩,⟨⟨Z755,Z3716,Z755,Z755⟩,⟨Z1462,Z4116,Z1462,Z1462⟩,(R u57 Z2067 57),Z2784⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3158,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z3906,Z977,Z977⟩,Z1623,Z2343⟩,⟨⟨Z463,Z3420,Z463,Z463⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1797 u107 107) u115 115),Z2470⟩,⟨⟨(R u6 Z641 6),Z3593,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1354 91),Z4054,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u70 Z1938 70),Z2667⟩,⟨⟨Z791,Z3759,Z791,Z791⟩,⟨Z1491,Z4132,Z1491,Z1491⟩,(R (R Z2140 u44 44) u58 58),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3799,Z863,Z863⟩,⟨Z1520,(R Z4152 u127 127),Z1520,Z1520⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z312 71),(R Z3237 u59 59),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),(R Z3932 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z533,Z3469,Z533,Z533⟩,⟨Z1190,(R Z4007 u56 56),Z1190,Z1190⟩,Z1839,(R u57 Z2503 57)⟩,⟨⟨Z686,Z3635,Z686,Z686⟩,⟨(R Z1399 u27 27),Z4088,(R Z1399 u27 27),(R Z1399 u27 27)⟩,(R u7 Z1978 7),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z896,Z3837,Z896,Z896⟩,Z1549,Z2294⟩,⟨⟨(R u1 Z377 1),Z3325,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3952,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2394⟩,⟨⟨Z577,Z3515,Z577,Z577⟩,⟨(R u57 Z1225 57),Z4024,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3680,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1431,Z4104,Z1431,Z1431⟩,(R Z2034 u56 56),Z2760⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),Z188,Z188⟩,⟨Z955,Z3881,Z955,Z955⟩,Z1599,Z2330⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨(R u70 Z1100 70),(R Z3971 u56 56),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1747,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z613,Z3563,Z613,Z613⟩,⟨(R Z1292 u58 58),Z4041,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,(R Z2619 u59 59)⟩,⟨⟨Z763,Z3722,Z763,Z763⟩,⟨(R Z1478 u125 125),(R Z4120 u124 124),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2076 57),Z2788⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3912,Z984,Z984⟩,Z1630,Z2351⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u71 Z1142 71),Z3989,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1802,Z2476⟩,⟨⟨(R u6 Z648 6),Z3606,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1365 91),Z4058,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u70 Z1946 70),Z2685⟩,⟨⟨(R u1 Z802 1),Z3775,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1496,(R Z4136 u56 56),Z1496,Z1496⟩,Z2154,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3806,Z873,Z873⟩,⟨Z1526,(R Z4156 u115 115),Z1526,Z1526⟩,Z2267⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3310,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3936,Z1037,Z1037⟩,Z1693,Z2380⟩,⟨⟨(R Z552 u44 44),Z3488,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1196,Z4011,Z1196,Z1196⟩,Z1847,Z2544⟩,⟨⟨(R u7 Z695 7),Z3651,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1404 91),(R Z4092 u107 107),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z1993 71),Z2726⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3854,Z905,Z905⟩,Z1562,Z2301⟩,⟨⟨(R u1 Z385 1),Z3335,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z3956,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2399⟩,⟨⟨Z583,Z3522,Z583,Z583⟩,⟨(R Z1237 u27 27),(R Z4028 u56 56),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1881,Z2586⟩,⟨⟨(R u71 Z730 71),Z3697,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1440,Z4108,Z1440,Z1440⟩,Z2043,Z2771⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3111 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3885,Z963,Z963⟩,(R Z1612 u64 64),Z2334⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,⟨Z1110,Z3975,Z1110,Z1110⟩,Z1752,Z2462⟩,⟨⟨Z622,Z3569,Z622,Z622⟩,⟨Z1306,(R Z4045 u124 124),Z1306,Z1306⟩,(R u6 Z1915 6),Z2650⟩,⟨⟨Z775,Z3739,Z775,Z775⟩,⟨Z1482,(R Z4124 u107 107),Z1482,Z1482⟩,(R u57 Z2083 57),Z2793⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3200,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,Z3918,Z999,Z999⟩,Z1637,Z2358⟩,⟨⟨Z487,Z3434,Z487,Z487⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1821 u44 44),Z2482⟩,⟨⟨Z656,Z3613,Z656,Z656⟩,⟨(R u91 (R Z1369 u89 89) 91),(R Z4062 u127 127),(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,(R u70 Z1951 70),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u1 Z811 1),Z3782,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1502,Z4140,Z1502,Z1502⟩,(R (R Z2164 u105 105) u122 122),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2853 u115 115) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3789,Z845,Z845⟩,⟨Z1512,Z4145,Z1512,Z1512⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z301 71),(R (R Z3209 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3925,Z1004,Z1004⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨(R u91 Z512 91),Z3443,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1158,Z3998,Z1158,Z1158⟩,Z1827,Z2487⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1389,Z4081,Z1389,Z1389⟩,(R u7 Z1967 7),Z2701⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3818,Z882,Z882⟩,⟨Z1532,(R Z4161 u127 127),Z1532,Z1532⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3317,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3943,Z1048,Z1048⟩,Z1701,Z2386⟩,⟨⟨Z565,Z3500,Z565,Z565⟩,⟨Z1207,Z4016,Z1207,Z1207⟩,Z1852,Z2554⟩,⟨⟨(R u7 Z704 7),Z3658,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1413,Z4097,Z1413,Z1413⟩,(R u71 Z2002 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z926 91),Z3874,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1572 91),Z2317⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3352,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z3963,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R Z601 u5 5),Z3546,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4034,Z1274,Z1274⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨Z746,Z3712,Z746,Z746⟩,⟨Z1453,(R Z4113 u107 107),Z1453,Z1453⟩,Z2054,Z2781⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3122 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z974,Z3903,Z974,Z974⟩,Z1618,Z2340⟩,⟨⟨Z457,Z3415,Z457,Z457⟩,⟨(R u7 Z1122 7),Z3980,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,Z2467⟩,⟨⟨Z633,Z3585,Z633,Z633⟩,⟨(R (R Z1319 u89 89) u122 122),Z4051,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2661⟩,⟨⟨Z786,Z3756,Z786,Z786⟩,⟨Z1487,(R (R Z4129 u107 107) u124 124),Z1487,Z1487⟩,Z2126,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3794,Z856,Z856⟩,⟨Z1517,(R Z4149 u56 56),Z1517,Z1517⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),(R (R Z3233 u59 59) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3929,Z1019,Z1019⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨Z529,Z3458,Z529,Z529⟩,⟨Z1174,Z4002,Z1174,Z1174⟩,Z1836,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z677 70),Z3627,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4085,Z1393,Z1393⟩,(R u7 Z1974 7),Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3830,Z892,Z892⟩,⟨Z1538,(R Z4165 u124 124),Z1538,Z1538⟩,Z2285⟩,⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3947,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1710,Z2390⟩,⟨⟨Z574,Z3510,Z574,Z574⟩,⟨Z1214,Z4021,Z1214,Z1214⟩,Z1866,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3666,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1428,(R Z4101 u127 127),Z1428,Z1428⟩,Z2011,Z2753⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z163,Z163⟩,⟨Z951,Z3878,Z951,Z951⟩,Z1590,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨(R u70 Z1095 70),(R Z3967 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1744,Z2435⟩,⟨⟨Z609,Z3555,Z609,Z609⟩,⟨Z1281,(R Z4038 u107 107),Z1281,Z1281⟩,(R Z1901 u69 69),(R Z2615 u59 59)⟩,⟨⟨Z758,Z3718,Z758,Z758⟩,⟨Z1468,(R Z4117 u115 115),Z1468,Z1468⟩,(R u57 Z2070 57),Z2785⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3178,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3907,Z978,Z978⟩,Z1627,Z2345⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1798 u107 107) u115 115),Z2471⟩,⟨⟨(R u6 Z642 6),Z3595,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u123 (R u91 Z1355 91) 123),Z4055,(R u123 (R u91 Z1355 91) 123),(R u123 (R u91 Z1355 91) 123)⟩,(R u70 Z1940 70),(R Z2668 u56 56)⟩,⟨⟨Z792,Z3760,Z792,Z792⟩,⟨Z1492,Z4133,Z1492,Z1492⟩,(R (R Z2141 u44 44) u58 58),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,Z3801,Z866,Z866⟩,⟨Z1522,(R Z4153 u115 115),Z1522,Z1522⟩,Z2260⟩,⟨⟨(R u71 Z313 71),Z3304,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,(R Z3933 u124 124),Z1032,Z1032⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z538,Z3470,Z538,Z538⟩,⟨Z1191,(R Z4008 u56 56),Z1191,Z1191⟩,Z1841,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z688 7),Z3641,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1400 u27 27),(R Z4089 u127 127),(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z1979,Z2721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3839,Z897,Z897⟩,Z1550,Z2297⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3953,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,Z2395⟩,⟨⟨Z578,Z3517,Z578,Z578⟩,⟨(R u57 Z1226 57),Z4025,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1876 u5 5),Z2579⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1433,Z4105,Z1433,Z1433⟩,(R Z2035 u56 56),Z2761⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z189,Z189⟩,⟨Z958,Z3882,Z958,Z958⟩,(R Z1609 u64 64),Z2331⟩,⟨⟨Z442,Z3382,Z442,Z442⟩,⟨(R u70 Z1102 70),(R Z3972 u56 56),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R Z2459 u64 64)⟩,⟨⟨Z616,Z3564,Z616,Z616⟩,⟨(R Z1293 u58 58),(R Z4042 u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨Z766,Z3733,Z766,Z766⟩,⟨(R (R Z1479 u89 89) u125 125),Z4121,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2078 57),Z2790⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3183 u58 58),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3913,Z990,Z990⟩,Z1634,Z2354⟩,⟨⟨Z474,Z3428,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3990,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1805,Z2477⟩,⟨⟨(R u6 Z650 6),Z3609,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u123 (R u91 Z1366 91) 123),(R Z4059 u56 56),(R u123 (R u91 Z1366 91) 123),(R u123 (R u91 Z1366 91) 123)⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨(R u1 Z804 1),Z3776,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1497,(R Z4137 u124 124),Z1497,Z1497⟩,Z2156,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2895,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3810,Z875,Z875⟩,⟨Z1528,(R (R Z4157 u115 115) u127 127),Z1528,Z1528⟩,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3311 u124 124) u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,(R Z3938 u127 127),Z1039,Z1039⟩,Z1695,Z2381⟩,⟨⟨(R Z553 u44 44),Z3489,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1198,Z4012,Z1198,Z1198⟩,Z1848,Z2545⟩,⟨⟨(R u7 Z697 7),Z3652,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1406 91),Z4093,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u71 Z1994 71),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3861,Z911,Z911⟩,Z1563,Z2302⟩,⟨⟨(R u1 Z386 1),Z3337,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z3957,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2401⟩,⟨⟨Z590,Z3524,Z590,Z590⟩,⟨Z1269,(R Z4029 u124 124),Z1269,Z1269⟩,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3701,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1445,(R Z4109 u56 56),Z1445,Z1445⟩,Z2045,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3112 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z964,Z3886,Z964,Z964⟩,(R Z1613 u64 64),Z2335⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨(R u7 Z1113 7),Z3976,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2463⟩,⟨⟨Z625,Z3570,Z625,Z625⟩,⟨Z1307,Z4046,Z1307,Z1307⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨Z777,Z3741,Z777,Z777⟩,⟨Z1483,(R Z4125 u107 107),Z1483,Z1483⟩,Z2086,Z2794⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3205 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,(R Z3919 u107 107),Z1000,Z1000⟩,Z1638,Z2359⟩,⟨⟨(R Z495 u27 27),Z3436,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1822,Z2483⟩,⟨⟨(R u70 Z661 70),Z3614,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z4077,Z1375,Z1375⟩,Z1952,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1508,(R Z4141 u115 115),Z1508,Z1508⟩,(R Z2165 u105 105),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2854 u115 115) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3791,Z847,Z847⟩,⟨Z1513,(R Z4146 u127 127),Z1513,Z1513⟩,Z2181⟩,⟨⟨(R u71 Z302 71),(R Z3210 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1008,Z3926,Z1008,Z1008⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨(R Z522 u107 107),Z3445,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,Z1828,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z673 70),Z3621,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,Z4082,Z1390,Z1390⟩,(R u7 Z1968 7),Z2703⟩⟩,⟨⟨⟨Z35,Z2900,Z35,Z35⟩,⟨Z884,Z3823,Z884,Z884⟩,⟨Z1533,(R (R Z4162 u56 56) u124 124),Z1533,Z1533⟩,Z2278⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3318,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3944,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2387⟩,⟨⟨Z566,Z3501,Z566,Z566⟩,⟨Z1210,Z4018,Z1210,Z1210⟩,Z1857,Z2557⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1415,(R Z4098 u56 56),Z1415,Z1415⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z929 91),Z3875,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1584 u127 127),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3964,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1741,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R Z602 u5 5),Z3548,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4035,Z1275,Z1275⟩,Z1892,Z2595⟩,⟨⟨Z749,Z3713,Z749,Z749⟩,⟨Z1454,Z4114,Z1454,Z1454⟩,Z2059,Z2782⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3123 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3904,Z975,Z975⟩,Z1620,Z2341⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨(R u7 Z1124 7),Z3981,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2468⟩,⟨⟨(R u6 Z635 6),Z3589,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4052,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2662⟩,⟨⟨Z787,Z3757,Z787,Z787⟩,⟨Z1488,(R Z4130 u107 107),Z1488,Z1488⟩,Z2135,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z3795,Z858,Z858⟩,⟨Z1518,(R Z4150 u124 124),Z1518,Z1518⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R Z3234 u59 59) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3930,Z1022,Z1022⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨Z530,Z3465,Z530,Z530⟩,⟨(R Z1186 u56 56),(R Z4003 u115 115),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z679 70),Z3632,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,(R Z4086 u56 56),Z1394,Z1394⟩,(R u7 Z1976 7),Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3833,Z894,Z894⟩,⟨Z1543,(R (R Z4166 u124 124) u127 127),Z1543,Z1543⟩,Z2287⟩,⟨⟨(R u1 Z373 1),Z3322,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3948,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1715,Z2392⟩,⟨⟨Z575,Z3512,Z575,Z575⟩,⟨Z1215,(R Z4022 u107 107),Z1215,Z1215⟩,Z1869,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3668,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1429,Z4102,Z1429,Z1429⟩,Z2016,Z2758⟩⟩,⟨⟨⟨Z164,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z164,Z164⟩,⟨Z952,Z3879,Z952,Z952⟩,Z1593,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z434,Z3376,Z434,Z434⟩,⟨(R u70 Z1097 70),(R Z3968 u115 115),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1745,Z2450⟩,⟨⟨Z610,Z3557,Z610,Z610⟩,⟨Z1283,Z4039,Z1283,Z1283⟩,(R Z1903 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z760,Z3719,Z760,Z760⟩,⟨(R (R Z1476 u89 89) u125 125),Z4118,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2072 57),Z2786⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3179 u58 58) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3908,Z980,Z980⟩,Z1628,Z2346⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨(R u7 Z1130 7),Z3987,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2473⟩,⟨⟨(R u6 Z644 6),Z3596,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u123 (R u91 Z1357 91) 123),Z4056,(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩,(R u70 Z1941 70),(R Z2670 u56 56)⟩,⟨⟨(R u1 Z795 1),Z3762,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1493,(R Z4134 u115 115),Z1493,Z1493⟩,(R Z2142 u58 58),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3803,Z868,Z868⟩,⟨Z1523,(R (R Z4154 u56 56) u115 115),Z1523,Z1523⟩,Z2262⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3305,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,(R Z3934 u124 124),Z1034,Z1034⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R Z549 u44 44),Z3472,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1193,(R Z4009 u124 124),Z1193,Z1193⟩,Z1842,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z691 7),Z3642,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1402 91),Z4090,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z1988 71),Z2722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3840,Z898,Z898⟩,(R Z1555 u27 27),Z2299⟩,⟨⟨(R u1 Z382 1),Z3328,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z3954,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2396⟩,⟨⟨Z579,Z3519,Z579,Z579⟩,⟨(R u57 Z1234 57),(R Z4026 u115 115),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1879,Z2580⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1436,Z4106,Z1436,Z1436⟩,Z2038,Z2762⟩⟩,⟨⟨⟨Z190,(R u57 Z3106 57),Z190,Z190⟩,⟨Z960,Z3883,Z960,Z960⟩,(R Z1610 u64 64),Z2332⟩,⟨⟨Z443,Z3384,Z443,Z443⟩,⟨(R u70 Z1103 70),(R Z3973 u124 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z618,Z3566,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4043,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨Z771,Z3735,Z771,Z771⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4122 u127 127),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2080 57),Z2791⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3198,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3914,Z995,Z995⟩,Z1635,Z2356⟩,⟨⟨Z478,Z3432,Z478,Z478⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1811,Z2479⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u123 (R u91 Z1367 91) 123),(R Z4060 u124 124),(R u123 (R u91 Z1367 91) 123),(R u123 (R u91 Z1367 91) 123)⟩,(R u70 Z1949 70),Z2689⟩,⟨⟨(R u1 Z806 1),Z3778,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1499,Z4138,Z1499,Z1499⟩,Z2158,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3811,Z876,Z876⟩,⟨Z1529,(R Z4158 u56 56),Z1529,Z1529⟩,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3312 u124 124) u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3939,Z1041,Z1041⟩,Z1696,Z2382⟩,⟨⟨Z554,Z3491,Z554,Z554⟩,⟨Z1200,(R Z4013 u127 127),Z1200,Z1200⟩,Z1849,Z2547⟩,⟨⟨(R u7 Z700 7),Z3653,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1407 91),Z4094,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u71 Z1997 71),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z919 u27 27),Z3866,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1565 91),Z2304⟩,⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),(R Z3959 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2404⟩,⟨⟨Z593,Z3531,Z593,Z593⟩,⟨Z1270,Z4030,Z1270,Z1270⟩,Z1884,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z735,Z3707,Z735,Z735⟩,⟨Z1450,(R Z4110 u124 124),Z1450,Z1450⟩,Z2048,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3116 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z965,Z3899,Z965,Z965⟩,Z1615,Z2336⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u7 Z1116 7),(R Z3977 u127 127),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1758,Z2464⟩,⟨⟨(R Z627 u69 69),Z3581,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,(R Z4047 u127 127),Z1312,Z1312⟩,(R u6 Z1920 6),Z2655⟩,⟨⟨Z778,Z3742,Z778,Z778⟩,⟨Z1484,(R (R Z4126 u107 107) u115 115),Z1484,Z1484⟩,Z2117,Z2796⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3206 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,(R Z3920 u107 107),Z1001,Z1001⟩,Z1639,Z2360⟩,⟨⟨(R Z500 u27 27),Z3437,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1153 71),(R Z3995 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1823 u44 44),Z2484⟩,⟨⟨(R u70 Z664 70),Z3615,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1386,Z4078,Z1386,Z1386⟩,Z1958,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1509,Z4142,Z1509,Z1509⟩,(R (R Z2166 u105 105) u122 122),(R Z2829 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
