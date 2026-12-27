import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2464016 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277113) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 55531042021443) (lf 811075)) (node (node (lf 810733705035423890) (lf 3506535) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446957) (lf 13758980291) (lf 110016382146554406048989228)) (node (node (lf 10805813403) (lf 1572928) (lf 10805813403) (lf 10805813403)) (lf 12953526453) (lf 123709085573321) (lf 9445818464107209818288)) (node (lf 11476967587) (lf 9298023808194401697964) (lf 68725987057693) (lf 3211529))) (node (node (node (lf 630813) (lf 3424579) (lf 630813) (lf 630813)) (lf 3020251173) (lf 125908377247941) (lf 129757943210180)) (node (node (lf 31337759301653) (lf 3482023) (lf 31337759301653) (lf 31337759301653)) (lf 864788446912544936) (lf 6241755205) (lf 139104127590605)) (node (node (lf 2080595991) (lf 1917034) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 1744981) (lf 68726792364093)) (node (lf 125905692565667) (lf 12953575583) (lf 139103322218709) (lf 3162391))) (node (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 113812943986883) (lf 128108407095464)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 5436465223) (lf 909391)) (node (lf 8191210140627843104918) (lf 35738222026781) (lf 118761551593620) (lf 210014909087838)) (node (lf 11342766243) (lf 141300197744829) (lf 15101321375) (lf 3178789))) (node (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 128106595131529) (lf 62129722712165)) (node (node (lf 10671579283) (lf 116560312827956) (lf 10671579283) (lf 10671579283)) (lf 103366241058964) (lf 16040714439) (lf 141303419363565)) (node (lf 106113677893785) (lf 106115557187757) (lf 119311240331416) (lf 3195139)) (node (lf 97318121824421) (lf 5033730115) (lf 123710025113761) (lf 3326251)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 55531042086981) (lf 1876069)) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (lf 11216124835161333678124) (lf 129206509461699) (lf 132507057873101)) (node (node (lf 10805813397) (lf 128657088397396) (lf 10805813397) (lf 10805813397)) (lf 12953526425) (lf 132505178579145) (lf 1007667)) (node (lf 29139809902627) (lf 9298023808193998979228) (lf 12839492374438441746460) (lf 3260685))) (node (node (node (lf 1679517) (lf 3227973) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 1026937276964839618) (lf 1062977070777794724)) (node (node (lf 10330428900450345598984) (lf 3473779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1080969475564863656) (lf 13758980293) (lf 1957999)) (node (node (lf 6375596055) (lf 2064508) (lf 6375596055) (lf 6375596055)) (lf 94905178124557991190806554) (lf 51132995510293) (lf 14020088513050138345532)) (node (lf 125906229469349) (lf 1581121) (lf 139103053717709) (lf 3424537))) (node (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 1646665) (lf 61030076801067)) (node (node (lf 7969822190145161560200) (lf 3441023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638464533) (lf 6375989323) (lf 131957436268750)) (node (lf 53330676293663) (lf 68723570860085) (lf 6375923735) (lf 210014103650366)) (node (lf 1384489) (lf 141300197728441) (lf 53332555735073) (lf 3211559))) (node (node (node (lf 10182981046451145187346) (lf 3490145) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 1515671) (lf 53331750412361) (lf 132507192074417)) (node (lf 864779649745649816) (lf 103916399665309) (lf 14832722075) (lf 3260675)) (node (lf 128104447385737) (lf 6644359235) (lf 123709622460577) (lf 3309873)))) (node (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 117111478853827) (lf 1603340847750594596)) (node (node (lf 1252017190694215698) (lf 3195245) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 132503030849709) (lf 1679437) (lf 130307900350637)) (node (node (lf 14832345237) (lf 128657893703776) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 1080978823360118984) (lf 1666398938913718322)) (node (lf 55528894308389) (lf 4362592287) (lf 16980386013) (lf 3211535))) (node (node (node (lf 647199) (lf 3424585) (lf 647199) (lf 647199)) (lf 90673421238059478307651620) (lf 4899528771) (lf 196819963920422)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 3959840803) (lf 14832771277) (lf 7584210991)) (node (lf 12819112095) (lf 104466222637226) (lf 12544200348022960848916) (lf 140754468831452)) (node (lf 1026919682362613922) (lf 11806208975238779568176) (lf 6510338127) (lf 3195163))) (node (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 1477220814650114056) (lf 130307900137643)) (node (node (lf 1270046982769172498) (lf 1245208) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 11363464594523139899412) (lf 14027448523) (lf 1974385)) (node (lf 53330676293657) (lf 35738221977629) (lf 188022797156374) (lf 141304224555201)) (node (lf 26940786663433) (lf 7121298999747529801888) (lf 1585320401457250336) (lf 3424553))) (node (node (node (lf 117108257235091) (lf 3424613) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 6241361947) (lf 128655343566906) (lf 6241361947) (lf 6241361947)) (lf 1368215) (lf 62127843418185) (lf 141303419347121)) (node (lf 2617548835) (lf 106115557138605) (lf 122060556288154) (lf 3350935)) (node (lf 8560118005452542083208) (lf 13624729795) (lf 9445746397716005126304) (lf 3391797)))) (node (node (node (node (lf 11275534473) (lf 3522881) (lf 11275534473) (lf 11275534473)) (lf 1053944579064430763) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 86871620378770) (lf 3375473) (lf 86871620378770) (lf 86871620378770)) (lf 106114751766697) (lf 7315497035) (lf 132507057823949)) (node (node (lf 2214846491) (lf 131956697071716) (lf 2214846491) (lf 2214846491)) (lf 34638710399027) (lf 5704933443) (lf 1007723)) (node (lf 95119098552483) (lf 12953575611) (lf 14832803997) (lf 3326223))) (node (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 598087) (lf 128108474212521)) (node (node (lf 119307817394325) (lf 3416479) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286643) (lf 15906611405) (lf 7449960527)) (node (lf 14966579355) (lf 104466155389082) (lf 121510330671253) (lf 139104060407996)) (node (lf 3154452519) (lf 11806208974138999439392) (lf 6510338079) (lf 3522845))) (node (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 128107668906183) (lf 1071986469458493610)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 13893198023) (lf 13577312605488510795824)) (node (lf 106113677910173) (lf 68723570810925) (lf 119311307448473) (lf 141304157438144)) (node (lf 10920724719606218145828) (lf 9445602264933327044768) (lf 123710025179345) (lf 3195179))) (node (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688745) (lf 1486246156383649867) (lf 68727060930637)) (node (node (lf 4093878293) (lf 116561118134336) (lf 4093878293) (lf 4093878293)) (lf 35737953542169) (lf 12396716465226540220488) (lf 132506789224625)) (node (lf 3422871587) (lf 139101174472861) (lf 53332555767885) (lf 3514795)) (node (lf 58827831877675) (lf 46734143692867) (lf 7181475939) (lf 3522869))))) (node (node (node (node (node (lf 548883) (lf 3309881) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 46734412161093) (lf 811043)) (node (node (lf 954848893111279762) (lf 3539303) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 129206375243971) (lf 110016824881924623227781164)) (node (node (lf 10537361557) (lf 1638472) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 132505178595529) (lf 9445818464106941382832)) (node (lf 11476983971) (lf 9298023808194401697948) (lf 68725718556749) (lf 3178765))) (node (node (node (lf 630829) (lf 3457347) (lf 630829) (lf 630829)) (lf 4094009387) (lf 954875284611965122) (lf 129757943210148)) (node (node (lf 18143619768329) (lf 3359091) (lf 18143619768329) (lf 18143619768329)) (lf 1080961229026328744) (lf 7315497029) (lf 139104127590573)) (node (node (lf 4228112411) (lf 138554169589866) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665754) (lf 51132995625029) (lf 1711436586065690716)) (node (lf 125906229436579) (lf 12819325103) (lf 123709890928797) (lf 3211543))) (node (node (node (lf 1812111379) (lf 3244369) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 13423403202) (lf 131957033337000)) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 6376005711) (lf 909359)) (node (lf 1318945) (lf 68723839311931) (lf 120960574849172) (lf 210014909087806)) (node (lf 11745435815) (lf 141300197744825) (lf 123160269275294) (lf 3227941))) (node (node (node (lf 46732801155093) (lf 3375457) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 128107668971721) (lf 68727060930667)) (node (node (lf 12550660251) (lf 128654940913716) (lf 12550660251) (lf 12550660251)) (lf 846777897163456660) (lf 16040845519) (lf 132507192107217)) (node (lf 123705863938201) (lf 106115557187741) (lf 123159866572952) (lf 3219847)) (node (lf 128104447402149) (lf 6644342851) (lf 141302345474265) (lf 3457325)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 11953868503918762827842) (lf 59930162520101)) (node (node (lf 1677910035) (lf 3457387) (lf 1677910035) (lf 1677910035)) (lf 11216124835161333661736) (lf 15772278987) (lf 132507057873069)) (node (node (lf 12684894365) (lf 131955623329876) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 132506252353741) (lf 811091)) (node (lf 55528894275619) (lf 1564735) (lf 12839492372788570325020) (lf 3293453))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 1026937276964864197) (lf 196819964149830)) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959857203) (lf 14832738507) (lf 7584211051)) (node (lf 6375858207) (lf 105016045559963) (lf 1531274456545771588) (lf 141304224653533)) (node (lf 125906229502117) (lf 35738356260913) (lf 139103053717661) (lf 3490073))) (node (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 44535120453701) (lf 109412288176133265261609034)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 6375989319) (lf 131957436268718)) (node (lf 35736342732825) (lf 68723570860077) (lf 188022797254726) (lf 1720442135247568958)) (node (lf 26940786663461) (lf 106115557105825) (lf 1585320401457348688) (lf 3227943))) (node (node (node (lf 10182981059645553156114) (lf 3514795) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040452267) (lf 8560226109437932765320) (lf 59930565189709)) (node (node (lf 2214830107) (lf 105565599039546) (lf 2214830107) (lf 2214830107)) (lf 12819161239) (lf 62127843434569) (lf 141303419347177)) (node (lf 1008894837821505688) (lf 139100906021045) (lf 14966939803) (lf 3285391)) (node (lf 128105521225897) (lf 97322144410151951708749891) (lf 9445746397716005191888) (lf 3162419)))) (node (node (node (node (lf 145140366901257) (lf 3375425) (lf 145140366901257) (lf 145140366901257)) (lf 129205167022243) (lf 125907571876035) (lf 1603336999258325028)) (node (node (lf 10268893331) (lf 3309933) (lf 10268893331) (lf 10268893331)) (lf 106114751783081) (lf 5436448843) (lf 139104127639757)) (node (node (lf 14832607389) (lf 131956428636256) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 1080987069898670284) (lf 1024123)) (node (lf 55528894341157) (lf 4228341807) (lf 15101304989) (lf 3244303))) (node (node (node (lf 647215) (lf 3490121) (lf 647215) (lf 647215)) (lf 11879686315) (lf 4899528771) (lf 1612349146315407398)) (node (node (lf 119307280507017) (lf 3219847) (lf 119307280507017) (lf 119307280507017)) (lf 3959840787) (lf 15906513101) (lf 7584211023)) (node (lf 14966595743) (lf 104466222637210) (lf 1531274456545656852) (lf 140754468831420)) (node (lf 1026919682631049378) (lf 11806208975238779568160) (lf 794719) (lf 3244315))) (node (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 1477224663142154248) (lf 131407411765419)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 14027448519) (lf 62129722499121)) (node (lf 10625612834976808796184) (lf 68723839311925) (lf 1540282755110715414) (lf 141303419248833)) (node (lf 31339370061861) (lf 9445602264933595545776) (lf 1585320401323032608) (lf 3457321))) (node (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 1663051) (lf 68727060930661)) (node (node (lf 2214830101) (lf 1523770) (lf 2214830101) (lf 2214830101)) (lf 104465954029718) (lf 62128917192781) (lf 132507057660081)) (node (lf 2885984291) (lf 106115557138589) (lf 14765605018) (lf 3416479)) (node (lf 8560118009301034123400) (lf 111063963566275) (lf 9445746397715736690848) (lf 3424565)))) (node (node (node (node (lf 13423018121) (lf 3547567) (lf 13423018121) (lf 13423018121)) (lf 1053944579064422562) (lf 117111747322053) (lf 130307766132901)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 5436448837) (lf 132507057823917)) (node (node (lf 2214846487) (lf 1867876) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 5704933395) (lf 1007675)) (node (lf 99517145063587) (lf 106115691405487) (lf 16980353229) (lf 3195157))) (node (node (node (lf 1695919) (lf 3293515) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 5302181955) (lf 132506789159081)) (node (node (lf 119307280490633) (lf 3441021) (lf 119307280490633) (lf 119307280490633)) (lf 31339638579237) (lf 8707854109071898132676) (lf 7449960495)) (node (lf 12819095703) (lf 1548349) (lf 120960776315076) (lf 1153060608667254972)) (node (lf 3154436131) (lf 106115691421881) (lf 778319) (lf 3178785))) (node (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 119311039013061) (lf 129758144315562)) (node (node (lf 10537361555) (lf 102266661453876) (lf 10537361555) (lf 10537361555)) (lf 103366442524836) (lf 14966972619) (lf 1657386792661942320)) (node (lf 106113677910169) (lf 68723570810909) (lf 123709622395033) (lf 141303352131776)) (node (lf 10920688686960707141640) (lf 9445602263833815416992) (lf 141302345490649) (lf 3244331))) (node (node (node (lf 117108525703317) (lf 3408231) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 113813212455107) (lf 68727060930605)) (node (node (lf 6241361941) (lf 123158187999296) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 12396716473473078771788) (lf 9445818464107210014928)) (node (lf 3422904355) (lf 139100905971885) (lf 68725987057749) (lf 3547567)) (node (lf 58827831894059) (lf 55530236715075) (lf 6778806339) (lf 3178809))))) (node (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 55530505183301) (lf 7181459523)) (node (node (lf 954862087519248530) (lf 3359083) (lf 954862087519248530) (lf 954862087519248530)) (lf 11215908654132681343016) (lf 15772262603) (lf 132507057873125)) (node (node (lf 12684861595) (lf 138551887888456) (lf 12684861595) (lf 12684861595)) (lf 12416622745) (lf 132506252353743) (lf 9445818463007429755056)) (node (lf 93469629776035) (lf 9298023808194401632412) (lf 68725718556701) (lf 3195149))) (node (node (node (lf 147339658756124) (lf 3178821) (lf 147339658756124) (lf 147339658756124)) (lf 7315234859) (lf 1026932878649893058) (lf 127558718357668)) (node (node (lf 10330428900450345598996) (lf 3391859) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1080969475564880044) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 6375596059) (lf 1966192) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550600218) (lf 51132995624981) (lf 1711436586065690684)) (node (lf 99517413531813) (lf 12819325087) (lf 139103322218701) (lf 3277079))) (node (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 13826064583) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 7449747535) (lf 132507192090831)) (node (lf 35736342749209) (lf 33539064504365) (lf 990910679573102740) (lf 210014908956734)) (node (lf 11745419427) (lf 106115691323553) (lf 1843297) (lf 3309861))) (node (node (node (lf 46732801187861) (lf 3408225) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 128107668906121) (lf 62129722712141)) (node (node (lf 12550627475) (lf 131953475846196) (lf 12550627475) (lf 12550627475)) (lf 1564857) (lf 8781650092566125297862) (lf 141303419363561)) (node (lf 123708011454621) (lf 139101174472891) (lf 14967087307) (lf 3227907)) (node (lf 128104984289447) (lf 5033746499) (lf 123709890896033) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 11953940561512800755778) (lf 59930162274341)) (node (node (lf 2080579607) (lf 3539307) (lf 2080579607) (lf 2080579607)) (lf 97318524526761) (lf 15772246211) (lf 139104127639781)) (node (node (lf 14832378013) (lf 1736788) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 132506252353737) (lf 811059)) (node (lf 29140078370853) (lf 4362592315) (lf 15101305045) (lf 3326221))) (node (node (node (lf 13691617436) (lf 3375433) (lf 13691617436) (lf 13691617436)) (lf 7315234853) (lf 1630279) (lf 196819964149798)) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 15906480331) (lf 7584211051)) (node (lf 10805829787) (lf 103916399583387) (lf 1531274456545771540) (lf 141304224653501)) (node (lf 810742502202319010) (lf 35738356260897) (lf 9298167940976408625308) (lf 3522841))) (node (node (node (lf 5570224147) (lf 3473749) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1477224663142154308) (lf 109412288176133265261609002)) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (lf 11363464596172608782356) (lf 7449731143) (lf 131957436039342)) (node (lf 53328528777241) (lf 68723570860061) (lf 188022797254678) (lf 141304224686305)) (node (lf 31338833174565) (lf 141300197728433) (lf 1585320401457348640) (lf 3309863))) (node (node (node (lf 86321931657363) (lf 3375461) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 1946378261) (lf 116560715481146) (lf 1946378261) (lf 1946378261)) (lf 1564839) (lf 62128917192783) (lf 132507057856721)) (node (lf 1008911880453079196) (lf 139100906021037) (lf 14899970250) (lf 3293443)) (node (lf 6789194545579406164104) (lf 13356277955) (lf 8302034753247350751392) (lf 3195187)))) (node (node (node (node (lf 145140367032329) (lf 3408193) (lf 145140367032329) (lf 145140367032329)) (lf 837765199746654370) (lf 117111747289283) (lf 13134568224772871192612)) (node (node (lf 10671562903) (lf 3342701) (lf 10671562903) (lf 10671562903)) (lf 132503030849705) (lf 5167996997) (lf 139104127639725)) (node (node (lf 8117414157133615939732) (lf 1835104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845361676440) (lf 1080987069898653896) (lf 8389615723)) (node (lf 10773132750418941878306) (lf 4228341791) (lf 14832804045) (lf 3260687))) (node (node (node (lf 148439304618014) (lf 3162443) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 5302198343) (lf 132506789388489)) (node (node (lf 88520954912905) (lf 3375485) (lf 88520954912905) (lf 88520954912905)) (lf 11289668610479358230546) (lf 14832738501) (lf 7584210991)) (node (lf 10671579287) (lf 855787295844155546) (lf 121510599237829) (lf 140754468700348)) (node (lf 1368103) (lf 11806208975238779502624) (lf 6510338079) (lf 3277083))) (node (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 1477224663142137864) (lf 130857723322570)) (node (node (lf 102815008792731) (lf 128654135607336) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 14966989007) (lf 1657386792662171728)) (node (lf 10625756950164884652056) (lf 68723839311917) (lf 123709622493385) (lf 141304157569248)) (node (lf 26940786647049) (lf 9445602264933595545760) (lf 123710025212113) (lf 3522857))) (node (node (node (lf 117108525670547) (lf 3506533) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 58829174300739) (lf 62129722662989)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 62128917192777) (lf 141303419314385)) (node (lf 6644080675) (lf 139101174472885) (lf 14899822746) (lf 3449251)) (node (lf 8560118009301034107016) (lf 1613893) (lf 9445746396616225063072) (lf 3473717)))) (node (node (node (node (lf 13423149193) (lf 3359043) (lf 13423149193) (lf 13423149193)) (lf 1417261) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 6241787981) (lf 139104396091597)) (node (node (lf 4228128799) (lf 138553766936676) (lf 4228128799) (lf 4228128799)) (lf 33539064487979) (lf 680003) (lf 8255266875)) (node (lf 125905424130211) (lf 106115691405471) (lf 16980353181) (lf 3227925))) (node (node (node (lf 13825851550) (lf 3342667) (lf 13825851550) (lf 13825851550)) (lf 12685025453) (lf 581699) (lf 131957033566408)) (node (node (lf 119309428007061) (lf 3473789) (lf 119309428007061) (lf 119309428007061)) (lf 31339638579221) (lf 1695823) (lf 7449960527)) (node (lf 14966579351) (lf 35738222026805) (lf 990910679573102740) (lf 8255168575)) (node (lf 1324083581899038754) (lf 106115691421873) (lf 778271) (lf 3211553))) (node (node (node (lf 46732801122323) (lf 3178845) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 128107132035269) (lf 130857655943338)) (node (node (lf 12550643867) (lf 105565196386356) (lf 12550643867) (lf 12550643867)) (lf 103366442524820) (lf 16040714443) (lf 1657386792527724592)) (node (lf 123705863954585) (lf 95507501207548606221221916) (lf 123159866671304) (lf 3162371)) (node (lf 10920724715757726105608) (lf 1597507) (lf 123710025179297) (lf 3260715))) (node (node (node (lf 117110136316053) (lf 3424615) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 13893214411) (lf 68726792429645)) (node (node (lf 6241624093) (lf 128655746220096) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 114912858317001) (lf 9445818464107210014896)) (node (lf 6644129827) (lf 139100905971869) (lf 53332555767837) (lf 3383707)) (node (lf 58827831861283) (lf 46734412128323) (lf 6778806307) (lf 3211577))))) (node (node (node (node (node (lf 141841429446674) (lf 3391803) (lf 141841429446674) (lf 141841429446674)) (lf 102815948431523) (lf 55531042054213) (lf 7181459491)) (node (node (lf 954862087519273109) (lf 3391851) (lf 954862087519273109) (lf 954862087519273109)) (lf 11216124826914795126824) (lf 13893198019) (lf 139104396091627)) (node (node (lf 14832345243) (lf 125358553464916) (lf 14832345243) (lf 14832345243)) (lf 12953526441) (lf 123709085556937) (lf 1007699)) (node (lf 1351717) (lf 9298010295745849426076) (lf 12839366271999003951132) (lf 3244301))) (node (node (node (lf 1417373) (lf 3195205) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 1026937276696404162) (lf 129757741613220)) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1080969475564880040) (lf 14027432139) (lf 9298240007368015970476)) (node (node (lf 4228112407) (lf 138554572243056) (lf 4228112407) (lf 4228112407)) (lf 94905178115550791936065562) (lf 46734814781461) (lf 1711436586065559612)) (node (lf 125905692598437) (lf 864796144299262110) (lf 139103322218653) (lf 3408153))) (node (node (node (lf 5570207763) (lf 3375445) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 13826056386) (lf 59930565173291)) (node (node (lf 7969822190145161576584) (lf 3408255) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286613) (lf 5302214727) (lf 132507192090799)) (node (lf 53328528793625) (lf 33539064504349) (lf 6376022087) (lf 1720442135247568958)) (node (lf 95668787273890) (lf 141300197744801) (lf 53332690051153) (lf 3162407))) (node (node (node (lf 10182836931263069331474) (lf 3440993) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 8560262142083443769540) (lf 62129722712109)) (node (node (lf 837756402579759250) (lf 1474612) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515687) (lf 1712209) (lf 132507192074449)) (node (lf 123708011454617) (lf 103916399665325) (lf 14967087259) (lf 3252619)) (node (lf 128104984289445) (lf 5570617411) (lf 141302345474209) (lf 3211569)))) (node (node (node (node (lf 13020446866) (lf 3277119) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 112713432342723) (lf 1603340847750594628)) (node (node (lf 2080563219) (lf 3178861) (lf 2080563219) (lf 2080563219)) (lf 106114751783085) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 12684861589) (lf 138552693194836) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 1008921229322191048) (lf 679987)) (node (lf 55528357437477) (lf 4362592303) (lf 15101305037) (lf 3162383))) (node (node (node (lf 385055) (lf 3408201) (lf 385055) (lf 385055)) (lf 7315365933) (lf 43435608825923) (lf 196819158614054)) (node (node (lf 119307280507029) (lf 3449251) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 14027432133) (lf 925807)) (node (lf 10805829783) (lf 105015911211163) (lf 1531270608053633044) (lf 141304224522429)) (node (lf 1026915284316102818) (lf 35738356228145) (lf 1826911) (lf 3162395))) (node (node (node (lf 5570256915) (lf 3490133) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 12101424440460528091144) (lf 109412288176132714901618730)) (node (node (lf 1270031589472165906) (lf 3539327) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11363446580124630417428) (lf 7449862223) (lf 131407344681134)) (node (lf 53330676293661) (lf 35738221977645) (lf 188021991850006) (lf 141304224686273)) (node (lf 31339370061863) (lf 141300197728417) (lf 12986944728738600452128) (lf 3408169))) (node (node (node (lf 99516071190675) (lf 3391845) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 8560262142083443769480) (lf 68726792478797)) (node (node (lf 4093878299) (lf 123157785346106) (lf 4093878299) (lf 4093878299)) (lf 1564823) (lf 53331750395977) (lf 132507057856689)) (node (lf 1335331) (lf 139100906021021) (lf 14899970202) (lf 3326211)) (node (lf 8560118009301034123428) (lf 13624713411) (lf 9445746397716005191840) (lf 3375413)))) (node (node (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 125907840311491) (lf 1603340847750348836)) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (lf 132504104607919) (lf 6241755211) (lf 139104396091621)) (node (node (lf 1302559) (lf 128658162139236) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 696403) (lf 8389615675)) (node (lf 10773348923201055662114) (lf 11732417495893935505438) (lf 16980353237) (lf 3293455))) (node (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 5302198343) (lf 132506789388457)) (node (node (lf 101715631349909) (lf 3391869) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 15906480325) (lf 909419)) (node (lf 12819095707) (lf 103366643761306) (lf 119311307415701) (lf 1153060608667254972)) (node (lf 2751782947) (lf 11806208975238511067168) (lf 6510338127) (lf 3440925))) (node (node (node (lf 84672462880915) (lf 3424599) (lf 84672462880915) (lf 84672462880915)) (lf 7449468971) (lf 128106595147973) (lf 130857723322538)) (node (node (lf 10671595675) (lf 1376296) (lf 10671595675) (lf 10671595675)) (lf 103916265447573) (lf 16040730831) (lf 1657386792662171696)) (node (lf 10625756967207516225564) (lf 68723839311901) (lf 123709622493337) (lf 141304157569216)) (node (lf 31338833158153) (lf 9445602264933595480224) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 117110136283283) (lf 3539301) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 1486230763086635074) (lf 62129722662957)) (node (node (lf 6241394717) (lf 109964048269376) (lf 6241394717) (lf 6241394717)) (lf 35737953542185) (lf 12396644407632502292552) (lf 141303419314353)) (node (lf 2886000675) (lf 139101174472877) (lf 1810525) (lf 3482023)) (node (lf 1400875) (lf 42336097181763) (lf 827491) (lf 3506485)))) (node (node (node (node (lf 368669) (lf 3391811) (lf 368669) (lf 368669)) (lf 3288703019) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3457393) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 7315529805) (lf 139104396091565)) (node (node (lf 6375612447) (lf 131957099724906) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 679955) (lf 2072701)) (node (lf 99517413499043) (lf 12953575599) (lf 123709890928845) (lf 3277077))) (node (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 647239) (lf 131957033566376)) (node (node (lf 6789122479188201341064) (lf 3506557) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 5436465227) (lf 7449960495)) (node (lf 14966841503) (lf 35738222026797) (lf 120960776315028) (lf 7449862207)) (node (lf 96218610196643) (lf 106115691421857) (lf 15101321423) (lf 3277089))) (node (node (node (lf 29139004497941) (lf 3277149) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 128107668906181) (lf 1941613)) (node (node (lf 102815008776339) (lf 109963242962996) (lf 102815008776339) (lf 102815008776339)) (lf 101167217803412) (lf 14966972615) (lf 132507192107241)) (node (lf 123708011454623) (lf 106115557187765) (lf 123159866671256) (lf 3187075)) (node (lf 10920724719606218129416) (lf 4765294659) (lf 141302345490641) (lf 3309867))) (node (node (node (lf 117110136348821) (lf 3457383) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 129206509478091) (lf 68726792429613)) (node (node (lf 85837127663781805736280084) (lf 131954281152576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1405158271937216536) (lf 123709085573325) (lf 8892402629997261095088)) (node (lf 11208532131) (lf 7084401006900703232156) (lf 68725987057741) (lf 3178761)) (node (lf 10994520702001000833058) (lf 55530505150531) (lf 876643) (lf 3227961))))))
set_option maxRecDepth 524288 in
private def p2464016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101c2994aed86260f42575c191059d2ba62a5862b10b321fc42c4ae7956e1d02572c6ad15962aa2571c8cb0db6227e450889e95c30e343a14adf887227e256ec66115412b6e357843915b328d43a04ad78c6a1c123c9c793006921a6435886895ab1c543318722953f002c0728a9e92eb25d43264ad3830e1842568c71706921c9a3e9c7170fa52b3e5188862959b263445a4acb8daa230e4618ac9918a2262563ca3b0e4d2b1651d8740958717343938ac1916e219255fc6ab0bfe18aa555c42d15550eb61d685cc957b06444c34aa98e322aa255dc65f0c1d2ae627a85ca937b26f44524ab7919221f6457887c956b0c24063485381e617323bec43909ea152c429877d10c6172a424c855117222923b9c8490ee621942e649618a2e10e4203854b12c214aa427c33b0e4d1de63bc884f154d28ce5198aa6933b06444ce4ab382a21732558c2830dad2abe35486fe955b145c2954aab8d5218aa554c6ad0e812a9e28b852c954b051c2e84aa38b221cd2550c5f90c212a7e247857494db29b420389aa9033233c1d9877b8ef6206254ec8c30efa21b43084a9b8d6e18aa54cc5b30e812a5e0e586d6926b24d44384a958d6e18b2549c30107b52a46202860e8ed714743af458b804a1e243b5885f0b152a3e2d7856c951b197c545c74d0e612a2618282de950f1d3439d4a858cbe15dc39c4a838afa2a0628c851b128d29fe2fc866b0812183a53ec7150cd21c9253dc5f914f319843074a778296017c0524957800e1f243b0c8b30ec11f860a787cb92ae00d23b8c7e108ee1dc441e4767806a1e4c3b387cb037929d6327864d093211da539c05f0599272e03189ca8f071e0c0124a718a2e29be031852c94db101c3074a6b855e1d7a4a6c9ab0c1d1d7e3af894c94d310e42a54a67917e26c42964a6586a61c9a531c063059929863078937926e21c252fc4070c1e21cc2954747871a1d1a41ac8b110690e0e1f784a908510e061c180270701270e3a78a5d13661a744e14a5d8e6a1ccc2d589e09403142c50049b386f226ca52cca590b4a1a843984a59938a296252dc1650b4e17ba52cc7310e66169c4d94a57896a108a52ac4b50851294652686a10d462942529ca4d0d3e1a74528ca49005a293e1bc8734949b1cc439983771491292e17d8011015529262ce895c948f0c4c0b380c6948b156c2f94a3986ea0b723f8ca390fe1290e32f86209483107c2a24a3f848200b24cac9950c5528f63918a3b934222d251cc8b90f9d28de2d989f3146b26442a54857915e215a519c9610a9528c64628852945f0a0c0ef4a2d931a21b2407c143018d0e5e01a83970f2a225c4074a2b835228a631b8622944f17fc512c4390c55288e2cb8738944306a431b8a1f8d0a188a4f2c4c313c926e618689b8943b0d7c16d4a1b861a0a7c1e84799806a1dc43cc4a1986920c8a50bca0b0e81285643c88c510591dd63ba85329427212445c886494230dac39c4a0f8d3200b23eac77b0fa9283636087408fa322bc3e84a0b934221b2504c9ff0e4d279e4f382d2940f230c3be886d0c25281620f862094071a743824a018d321c124f0c69d13c127fe49a87f2932b265444049fd926a212a4fdc6af13f317dc31549f78bee18ba4fac5f70d5e18b24f9c5b30e8927c63a089ef9342218a4f6c9e30f4d27ae136803c8eeb212c2e9877510cd257e4af88c293d310b431549e793c620524f2c4c50e81278e45c87f090df22e443749e18d3e00b23d5c86b0f55277e35b863293bb106c29d47af91621eba4edc745099e1d0a3d8c8b30f6127564ea87ee88f711ec1f949d98a9613343a049d78d661d024eac77d11861d124e9c29f07b127461b58332939f0b6431349cd884200b24e5c5170a5d1f4e1a187268eef1ddc3e949c986ca0cca4e3c4150a752716351802c938716a439848b7917222da4e0c9a10fdd26fe2d78744937b1dcc43d49bb83520b6a4dcc29f07b526de2c6856e8ff31dec3fc49b58efa230c3a149b386ee00b24d8c779109d26be3b9886f0c2526b630989ab8a5e21ce43988a1109926a6427886b0fed269e45c8848934b268441649a392c61fd24d0c8c51185267e21b862a933b17dc309499b915a1f2a4ccc321100b1df440249978c6a107c238499588a220ce3bc883293271a34399499190ae22bc46446b9887e17fc35c862a8fbb225c3ee498f85560d24165498d918a21e24c5c4b5005926262038612930f17dc308498586e200b24b7c4ab12dd260e12581fe93030f8424a8477081a25fe41a88b1104925f63128623096e1a6c016497b8bf2198432649798bf219a432549778bf219a449f864b12eb22d4442c8c5110925ce2fc864e92e312b411c802c92df12b4398487f914221fa49dc93b000d25b602c852c92d7061c3134969866604fc2b7496781ca15ba4b2c4010c1d258e3bb887292c3257c42947638ec601743b0800692bf1df44234945800e064c4a2495d8b3600b24adc36f1285256632b865d048a12b401649578f22255601289538ec61e124a8c6ab0c59253e3af805d129b1d74003494b891a196a4a4c065128f001c4a2c0250eba22c43c149438d2a1a4c016494186be0cca49fc3530e4924f6220848707e524ee01a876111661e4249cc791006924de39189358eea22ea499c3ef0ca924c618580c6925f01f42a0492d83521892495c1030059) (ReplayFast.packedGroup 6 0x6dc49d44ef89de172a5fdc8d717ca24925fcc28307612fde1a28bf5831a0b2a430c28310c12fce14186da97e320d43c143e98a2e2324466884b10ae0fa43f64bef90d2172a5f6c9f317522fae3bd88ce97d317fc5f3c43915d12f9614182f707612f8e46488c7119e1fcc403877b17c30b341918ba9076603ac0218119019e01a43ce87b297bf17fc35b8bdd90362f6e463874097b310641f9433f872a0e4c3e5423197ae24820c7c18f067e09f40fc823097af2f442d585a917ab250c4d9873287d321a42a583e90b952096206800710550fa61f4852d0a560174225849b10492f4e155881a846319b41184bd18e621cd45e7c3791285209620688250c061d7a5e6c39316192f2e40d88c697931dbc3df4bc78556269c4f1881b059e2c2c2fd85fd00ca01741a2875f0f062f162bc8bc3881214aa5e0c7bb02a527561c689d511230cf444844df89aa137c2374bbf84262cca5dec915124a23442e685cb029a051c276c4f309da1f2a5ddc45b08be1bfa5dcc07f06e60b725dbca0f005a2ed62108626976709ac13781849763084c5c3865690d72e1c32a465d8076136c32e886b04292ebe26f84db07e52a5626f844694b317fc54a49c98d56192a48cc13901cd245e2fb86690c1d23162fc860e915f22bc48f8669123122e627186cd116700dc2e148b18dca1bac32a48af8cc619cc48b48ad883212342a1865510d615cc347892a914f235c47988e7114e246a455c541022214ea450c595114122a61198656914f0d2438b8673114627fc39248a58cae189c42dc18110b5228e0c8898e914315942cc886b0059225e16f82dd048206ba448c2ab05ee0644165486b8caa08e432e486182a20bf41dc485b846a06b241dc18f130d20de3a88a5890230e644e442a584be0a92012c8110049001e4088006806b218401a476d90c21db2411c86110751e2644b87888edf225c3b74769912e1da23b2c8ad0ec91ffe45687fe8f8722b43e1479d915a1e7215ac8b3056920864598890903f22cc41b47d991661f623cdc8b30f351e5645887948faf22c43eb47c791621f1a3d0c8b10f411fb645787ec8f6f22bc3db481b917222923dcc8b90f71201e45c88068fd723143f54797918a1e5a07fc81b01fd202e40d880a8f5b206c3d6481d90d6216a1f5c8a107d508c645082308e2322ac38847ed914e1c423f5c8a30e211f8e454871087d7208c1f547b9903e0faa3dbc82107d51e5e40e83ea856b1fb415a47958fd60ad2118c7e3046103fe3dc80fe8f1b1edc07f40358f2e00d23c4c795006900963c680248f0f1e1c012476f8f120092003c76f000d1db63b680068ed31da400347658eca001a5d6c4b900592c462fb8b1094a71d3c52949778e2a25da53bc2f914ed1d1e38d874697571aac51349df8bfe277a52dc75114b52d6e389893e92f31c544bc4b47846a2d6a4c1c30d168d087e10f8982962712a4589475d8bee18043018007032e1d7445887c0854b08cc1524ba982a20be41d94ba7822616b40158388974b005c0634ba3891615b25d0c48b0cb52e7e2f885eb02ce1582461c8c30e852e7627184d50e052e6e37e84d70e092e6600b846e972f122c272488b9142222a5cac01701912e4e0d381f4972319442b94b7985961fce45787f2910f22e4443479182020f523c2c71316f61af401a879111661e145bc86710cde00925c7c41307e52e3620e8628971704e41994b898a1617c25c3c6890d1600b25c2c9430e652e0e10583308f1f1e3c01a4b818472085a5bfc439167d2df625a862696f716041ad872696f31c94391835b06b215fc0124b778b721d125bac05f06b60b325b9c0fb05991e2e01288610f152dc6385860e96df04442f64b6d8e2a2dae331872496d31bf4259870296732ce436a4b67955228ec56a4b6582ca0f5a5b1c7130e491d863b0800696c30a144a9c02512a61f9a414c8ad10512d7e42088279166209a5aec053020602125adc18103652d6600b80be96af060c1984b5596062d4e46186d696a3061c0da81ee969f08d41984b4d8d6e1d025a5c21306612d262098620968f06a450e4b45825a04040b54b438ac217aa59fcb3f0c552d060fb833895931b5443ccac910f12cfe385854e967b1d4c286870296771b5c59cc725116e226a59bc41d0c412cd60da808905e52cce19c8331020a25623bfc0350f1e1dfa507c69b141d2cc633085f9153a2aa2597c029004e1a92596c5970e6a2cae2b7856d048a04144b7802c95ef22ec433858115ee1c9a594c5bd0e892c9e384870d15ea1d0a592c283071a0ec2591c5ab0b5200b2590c5a50b4e00b22d8c5b10ba213042a54b1f805200ac1bf4b1d89ea1aac58dc6630da92c6616f82db021e020a52fc5f714bd22964528710962f067431149958022265258ac23d06fd268e0c889a3157926f621c8711137a18aa3c7c8b10f1d268e4d182ca96270fbc2474b118c5628b43074b0f821e2782424c7111092152a586c03501221e5444b87a496170aac1654b098a5621ce4398612960f061c4c3409d813a2a9a582c7150cd21c8a581c71315312c0638987228ef3018c3bc88be95ff1c8c4fe852a909722bc4254871915e21c257ec85b10d623343a047a9915e1ea257acaf511952bee389867313f62b343914af9917620c6457883095ef03d42e64af590fe18aa579c7190e852bc6354865695df)) (q (ReplayFast.packedGroup 6 0x240417a8393072a0e2c15583490e3e31643f9883110ae115445a88bf134221a426285770afe1604639890d03ae06441688c7180b214fa22ac71305ea0bec4868c5910ae20c43f985b3071a0e4c1ca82ab06922b445bd87250aee15fc22a886510c6201c4d08c710e81115617d88d1121a1154639c559120631cc636c79b12aa31b463ac18d05a131ce3de893902a613a42e8445585f6075c0c8867f05a225543b787bd12721e7c0a980690a3e16c20ebc90d1236113c63480590a76240c16883f5031a075c4aa845509d224e2638c71306921c9432f8ad10afe15dc5bd890d18b2215c3f988d10b660e344808393072a0aac3548785124231c448d88ad0ab2195c32a801d03ee216c24583270c4e032c29b856f0b8604f40ad80be98e3064433f82d112aa1dbc49c879f099a01a40208550915b243448d844f115a01ec038853b0cae003c21082090059316646885b3071a0e4c1ca838b05560d2440488bb11922bdc62b8ad10e4a1d0462c85770afe197c354878512aa2484112867f064e246c06580cf115a15bc2b9803f0cae136c0078183041e0bcc04a803c98c7191c100442f98c622ec3f988bf10d222d44d0880510ae20c42174c6f883e18a2217c34905560b34217858101e6319e2d985cc885f0d24585818905560b345fb8c670aee15fc2174c6787260e541558349184224e460685b31699318e5688b7b0aee15fc63187f31062215c217444f8a7e2432217c2ab17ee1dbc3cf8349059a01644aa88a307260e54486891b127216dc2a183f5083e240c2748c6d00b60044633842f089d31b60348c6b808e01042a64c6398c623241a487250cbe2b442bf8b7b07260e5463587f50eee16cc58186a90f0a2484636818d0cfe19ec114891b124a195c42d86230c6a077c008890298db23241c9839512aa283449c4c6b91922024568857f16f60e4c1ca82ab06922c2c5fb8c5d031225543c5832712721f7c2db82010f0a1d02631cad10afe0d243928b7b18c531a620f853a98cf2c2c5fb8c658312251a631c5b310120e341c983950556316462b895517ee08943f783271462033c630c51f0092153262fc4190a7531761558bf7059a1dbc0218c5b8f6a033a62bc8c910ce1ef462b893898b3232443387b50f5e1e243dd85b718af27940a985d098ab04742e64c3d8a4e1c4c61e8c4f1229192615588bb116a1fcc3f6880506460c840be86490402007c0c680cf18a701741684c4985560d2462889db1192231c3f988b7100e30545fb8ad10646160c62487af0f05314615583490f121e3c3da8c5115a21c942c185850f0626665fb822513321fba628c2ab117622d43f9880518920c8a627c57b15a2313645a89a113e5312e03282d098930aac60a82cd00ba033a623c57b15a222ec3f9884b05560d2449c87b11882033c622c06505a214b4621c1891799310628d805d0a5930f62938713187930fe43f87e293b316ec4ec4a358b7628d45064c3d91ae24541c68393072a0e2c38f83170af62b4445a88bf134221a461d82f505f624042d984c58b9a1d042e58143098a0f541ec878f047a1eec1c380e902a530ee2bd8ad1117e21a445a89a111761fcc4258393072a0aac1a48b0b182a2fdc166818900ba30d4610c5b7184130d63c78c351271149e29388e69217165c39887351216241a61cc2b30ebd30de39a87330d46292261ac78307fa1d82619c225064d30c62fe85fb0ec130b62d98c188a4f24542938928984b300c5378bcd8a32146c3b04a4f8306085247cc3951799149e47c871b11ae149c17b8901055616cc6128741149e294c5268925128630ae3568920984b231c595cc290a2e17dc40d4527984a235c615838b072a0e4c59585270b661d0461686b314a62492616cb2b18520aac3c78c2d185f1fbc28b85f70fd530b61558c1517ee2c2c16787830676018c24888d106120f541e98161005a08fc5264c2b965627cc293cc290556232446388710fe62f1c29382ce9853294448d45278e16149c30a865f1499309e39b856f0676032c1914c2591ae16cc61243fd8a320ff42954c25982e1d14611c38d120130864f285ca982f24043eec8c90fe62fdc60a82ab119e1dec4638807071a0cf460b83b106460c8458582cd04ee05cc02e80cf0f661ed43b287dd183a080260fc05d0a5d293e2ce8a4e89db1b5c36a827909d9307628c86050fd9306e10486569833145c2a64c17867a05241d94c1585560d1c609c065059923e638d88f91251304616680ed0645303e32684990c9d30363d887d904020c9c603c043019d2f8e3488626965b004422a48f9965a23e25f0c67509e61b5247cc8d30b6623e2596c59711ae2cb417b89010462241c5288a530b5e246c492819116612cb646b85970e622f845f185af16592f8e3a2838d120208c45298aa91249185e0c8861697c3165c39a833b119224243f9890116162cae52881911235242e1bc89b312de12dc2b98c070a852426467877b118e201c46487f305560e3419e8be0920f1cd4595873091f30aac484890714a223e41c6833d05ee2f8c3a249098322275447c8a5312162cc44848bd597a2166c2ce8bd49817136c5894c09980a0c8a603c0531231301640588ce978f06445e34c038afa15e44aa4bf785562fda600c2cf0e16149c3094a81831206345404bff8a32146c3af4ae58cc213d45724bfd8372) (ReplayFast.packedGroup 6 0x32d61a58cb38cf61c9204ec8571096027460c4a9793ea19cc54b898699630a24114834b0e4932be31a8a0495c72b8c3a14cad81221532655c2fd02a20eda651c6770dad324e30181b70c59323e1f784a90849321607588e698f332742a14c6d871a31e2560cac10b9d1e8e3d18ad097832f042264b7d96fa31b263ac4f309461b52636c6270c461b9431a8933084510c62188c1098c7165c29f4c51824a3142630c17d18c531663f982cc98af0194201833e98a7160c2c28bc9067d23e60c88c5318610d161558349187a160c2c2833f068a017447c8c1895d71e2c3ef834905562baa627c3490e361fbc3fc89a111821d0456887250d66160c2c2867b067d311e1c983950e36321c19f8ca91819095e4ed87430312049412b89390d5a324a324c2ab116a20141908257064622ec3f980350f1224e43ef87b50c92146c5e680cf0312312a4ffc9ff15a1310e3c58c5d0fbe318261ec2fb14c530ee4ff82cc95d7263c61e8aea95eb1b0421b8af51419305e20f8540982314742a54be583a61b6a5e4c27f0cf61b5a5e3c6790da92f06518882c95d70c9c0c482008fbb10b4276c5170a95133617d8a7317ee255222ac33d17c910be1c68744868b0aac1a28c7483af13642474119994615b2075c1d709da1c7c3ac83a911ae046417d80eb121a24542bd8ad1117e21a445a89a1100a22ec3f9884b06921c6c155842f0e8a1d0c191832113b616e412b8c46885f245438d82ab072a0e4c2d98bc118420b442968c43190d054e342862081d7235c2768119122a0bec2d9852106921c6c15580eb1192231c3f98857116e201c5688b7b0afe054c6448c570645054e27688d7023203ac46388b7122a148422a40eb91ae13b40eb871f0eb2046448a82fb0b660ea41a4842f15a222ec45a88bf0fe62014434871b0e8a0e4c1ca874105562f0461085cd05a2321c3c78189031a1f643dd815301d60c9c35b8200885f075c276871f0eb2235c08c82fb05ea24542c0857f0e3616cc3a28393072a1d0429083a906920aac62c84cd0fe6215c6364119922a235c38d8119085e313c4864119922a046446b442f8e3630ec21741198a421c6c2178c110a421c6c217811889db245464784ed11ae24a43ee82f70b662434480871b0556232442b88c70a2e152c40d8bdf087217dc490890312360fa43468577192e26cc20e84850c4e216c32d4a8180ca2a9a3eec1d7191e13b449485b311ae1c6c4868c170e9e2494155871b11921fcc60a8a810fba2fdc4668869118e201c42b85170a9630645e38bdf087e2bac48d89210aee15e46018c970f06321c19d87af189a0c8a540c8cd10d223243f9884b00c60b34167833b03222f2448d8a8114de2f7c2bb8c9712412a06540852309e6172a5e4c5330a5e15e454044ed8b6613b25dec9210bf2246a575c5cd0b96046c0a984f3179124261c6833d175113b649481d7191e148446b890912021d3c4928bbd11a2165c465889f119221f443886af09da2bac48184f508721b6c0e7863095d71564429c53b18d20fd44ce891a89db234429088c90fe60aac575890309ea10e446487f317ee233443488cb113e215c42984ed0ba2046c2a84aeb8ab214fc634805915d6246a484c71b05ee2422276c4ed190a12942c54853919a21a446487f305560d1c5b9885305992ef60eb8c8f11ae148446688691196227c46487f310e2231c38d82fb121224043a7892511ae165c40386af124a0bec5fb8a730136148438d82ab177a32ac276865f0e720cec4d98323092231725dec925013600bc0a38bbd0ba213cc2c54cab924a14841ca8393177a162c24884a1094a26cc27686170e721ab448d868d124132a627886650da9329e20f8562994b00442284ca3827215ca650c1530f7f1e243df4c9f8ba212742e64c9d8206014c0404b7385562dca647cc8f1229326e38d8c998d5e1d0264bc68d0e712dce1a38b72992b12944aa4c938fb20802648c68d0c4d29ce155834714e5323e0eb85b30e361d043a2838d125224043a78c8d8d5e2492645c32703ee195a644c34b0e4a08941904c87872a0e4c49c4c858b9a172c0a9849f179120ee33f883a99070e3463d41d783ae239a640c74507260e5439387230b9630841a5849f0f9531fe2ac8c6898fb129c2874c7b868631e60a883b2978330842e6878f01e62f0263bc10d019131ce51d8744989b048402480ce987b048c62e41d783ae24524ccc2ab06922b4439284a513321fc407880fb06460b343f9880893db0aac1a48ad10e4a129429387f101ee03ec5ba89ed01551fc62c3876f10bd149e0c68bf704521fc40ef41d7987a149c0eb8c4d11ad31860178200989b0aac1a48713189a0bec2d987451192231c3f98857100e0c8c19088b705560d243898ad116f61c942bf822518af1e1c3b7879d0f6a315a626c11918230aac1a48c1082333134155834915a21c942bf89990b661d1446488c7119a1ea43f9880710d22c2c1668323064225543c1876f0312010c62e88410fae1e7c01780310242046403482010cc61744054801109f1315e6308069019e0b4409081890aa215341f3876498232dec45d88b50fe620146084999855626620ebc1d711ad1e8e45f88690b9913be2bf84ee899b1e8c62b893910ae1334026c5510a96013404844c5926a1c920ebc527062e1c4c61e842f121a0bec46885b3071a))) (q (q (ReplayFast.packedGroup 6 0x31341a2c4390a9d062626683490e360aac1a388bb116a1fcc40289a1068a263c16683231662276c4868189024a0fdc49c4347868e133639f84cd05f623442ad8557120624342dd8ce9117622f4425889f1792314c5568c57154d133639f83490556181c45d88bd116a1fcc44f8805131e0b345fb8189099a243461e8c1511a2156c48185bb188d13362dd84cc8c0f1c6c30385bb19d1181e2e2890d0aaa155c48188d1002227b20bec17d0c0e24942d783490e360aac2de85bb114e22d440289a106461d0c0658649136e2432453ccc705f623440b383490e362b443928cb50aee19e433986630bda246c49084e7134a16144aa8ae28c0f05f449283490556181c45d88b50fe60d143b1c2cd19c22432303c925068f0d2438d85c515a21c944cc86790b0a0d143f785bd06921c6c1558c4918ba3024598434586921c6c155880513420c8c59889db18a105f64928345114e22ec3f9892505f6234445388b5100a22f444f88bb071a24040b3873f0b5e0d2438d82ab0b762be457585170fd605f436a86790cf60cfc5f2834682fb145c643884b07260e5438d82ab09ce17b42c9858f005a087458d849b02fa14c460e86070ec52c6e64382ab188a0cfa0bec7b10556008424d853100ba3034067817d064d2bae486858d15d52be61c689010aee314c575c5ed09ce2bac48d86730da92bae4d28b1b1241229e1a4871b15a21c9465a86730cc62484575891a868b24941a4871b062e229c1a287f911822b443928cb50cc62484575c577071a24042d789a50b76339a4d2c90d089e15bc65e8c9d02ce33221a2c349131e06241a288b5100a0aac166805917ee0e4c1ca871b198a243460a805d0b76145c64387eb181a18143b0434597ee0d2438d8ad10e4a2dcc33c85bb067d074e11883490e360aac64281d3124a0d143a288c9118e1fcc42b88b7100e2b443928cb506420c8c33c866301e21e0c3d78aeb05f623442ab890d189a30621a2c34505f623442ad85571206243428b8c9b1192231c42b88b70a9610d4674434586921c6c1558c8b131e0b340c483450aaa155c48188d10022133435984eb086a1d044d28452899b0e4c1ca871b190e0fde3c983490aaa155c48188d100b613343b2867909e20fdc3928af916592bae0788349131e062462141d3990a08c449283490e360aac2e281d30e8a232446388b7100e2b443928cb506420c8c32f86790cc607dc078878312421f5c3f886570a2e196c26e87ed02fa22b610082490d99074e57582fb11a20d2438d81d30fde1fe462789a111821d045548ad10e4a1aa449085770cbe19cc45641d387260e5457582fb06921c6c1558ce5121a145c64d88c9118e232c42b88b7100e227c5688725196a33a42c285830cc61acc3b7878b0f6a1e943ef8cad03a60b42656c51700ba32b20e9c2ab0312074c10086db064e1304626855299d31c6c5688cb519cf16142c1833e99cb2bac1a4871b0556148417d88d1198a163402c807b0a760b440c38191123632f4210802d19ca231c45b87250cbe190c3114ce592361d0455486a912421a444564aeb86921c6c1558c8b059a2fdc67283450e8a23244638857116e201c5688323121a16142c185250f0615343d78c4c868b0e4c5fb83490e360d1446388b7100e2b44392890d0b0a160c3318aea868b1c6c3a086b315520e4c1ca898f03122fdc1558349059a321c6738855121a30541a28c0d15a2202e40588c099cf0aac1a482cd116e201c5688b731819322e1a4871b05561fbc3fc8805134223043a2874115522b443928cb50d521acc490865f0cf20cfc0788c8a99cb0d241558ce3859a338602c8cc499bf14bc66ec9b10e21336e0b385ee94c70be45314cd9848a0dfa66bc45707da1092571c71b1272321c5714cc58b1a14fa661c87d10ae32ea56ec19115b92f464d4852e846308c446b490b97a2169c66b473794f6095e5058aa8846308c4663871b0556095a118c73719862494494871b0556321418b890b046130a64b187e2921716bc2c88c291216243428b8b9f09ce2f4449086ad0bf219843f18bfb913e1b525eac06314952cc638d839316571ad43a149c58d42271252dc40714f5253e0b3830907a9185e08485f48463294448d81911662240c528891b03221c6c1558231121a145c2038c9b119221c442587f30fda331430b852f068e17ec2fe8677129d1cde5fd8cc30e360aac6428317165624a42d78591121630a448681910a2e1cdc2ad88d105f6018c16787ef0fd617e45ea89208e6f064452d85ef0bd6059c28388d113660bec0318737059e250c3f789210bf21faa66bcbd1170a33561bb8b2099a7168439a4cd189360cfa667c1df03ba09341444ccd8bfe206a595ccc3124a24a438d8c99118e0c5c155871b12162cac4864ccb89ee312e0128844868f0aac1a38c4a929f253c3c14cc5881219d430b483793260de441b4cc38e360aac6428cc3198e095e662825712493316663892512021c6c1c68cc517d61d12664c5570b1a15b42f6848b090a1442663c2f712012fee4928c230e361abc3a188cf0ef62fea12bcc2312022fec19e8817102a204c3f9880713422fdc585832304ae0c82662c33d17f1330e3a88928998305dc1004cbf8aaa32f62c68c6897f7240419e8bfa997710e465cc62b0e16152a641c2fd19052b8e35a827915c532de2c0834d0e4d) (ReplayFast.packedGroup 6 0x213c19945b58b6a31521aec76f101a0d72677c365066133b61af833099d71c6c1ca8b7695471d445514ce9876e03d41d84ce78936127455640f399ce0ecc07b80f3154d339e07e80f9154d33960c58bcc868f16ec1a34ce38ea21cd2670c1c3073e0bca668c2110cad2b8638d8ae099931c4c5324cc1827e04e419a4cbd97fe1f040ca45fb8bf617f43af4bd18322101c4c482cf0e162f42658c283195b1c4c3578b3a99370324062812f02d91df628b877c991705443b98a7098e318bc0468bfc98bb102462bc401128d314e3f588b498a3136c2b94c4f826605b25d6c24317592a860c98aa098931a44347802c988f01f416e4c4590b218ba50aca1508a5310e21e843f127530ce1bd837d0059262e399873106f60df44c54c2f8e661cc43118113147d30a61b6836f164600b425b8730982b03742b94c0d87da111a604c8bb10e2183a5fdc4c908f12fde11c833697cb0ccc11b8338979304b42f64b8184a605dc0ff4b1b86660cdc1348b8095f706a43114af9956221bc44d4ae390e21fcc3088ad98e1a0b2a54bc13302d129ce24a840a93db30a4307499983522546348868f05b60b7c4a7c10f005925162fe82ad0fd921e60c5894490a70d6433f8724906317f4156881a8b8f1c4c33985f70d5e21e43a18741025620c42e3862b16222bec43d887d094221bc45b889d130e1c9436a80fd04561e0c4f2878e8b8f1abc38988790e8620c43a085f70ce6171c44e889b10e222dc4c3860f0e461c9425080fd0456214a2e3c7130d5e21e43a084cb08721d0c418812b0bee19cc36a878f107e253c3078963117a1c8c24e85c709ed253e265849b0b6613da43cc6af0bee1c4c33988c9118e232c438887d116e227c4c3860f13ea2a5c39187250dae08ac0b884a1049a03f44aa878b0fce1f141428b5b0329214e4aa876290631abc3398259049e27d43fac8790dad1eee16689a90a591eae1878a1c8ec7132c324c12b1271149e02d82af05990f8e29f8541022627321a2cbb91309077e31c801708d907762ff895083a7186c30e84ba82af2b641a4871f07260e541c584cd0556321418b852707021d4c0ee8157123606441a288d10ab6155c0b38309003a240c48683d9080e08f414b8387021e02fc044809503be00f443687ef097a074c30943458da2246c1a4871b05562be44f64157862e1c7c1c087530716055c468855b0aae059c184801d07b208f414b83870226043c05f8095007a14142df8b9e83bf243428b890314620d120abc349071a0e5438d82ab0b8a0bec3fa8063187a1fbc3fb87f9100a26c43d588c115a21c942c185850cbe0f8c48180111496029c0ab87bb0f7a1ebc4aa8c4d186507762668c85062e2b6438f852707021d4c1c587630c922b642668c8503ba077a324c4cd190a0c5c56c871f0a4e0e043a9838b0c921d8e4cc88d08c931334642831715b21c7c29383810ea60d241c68393072a0aac2e2809b003219240318c3d0fde1fdc3fc8a310f56230456887630aee16144818a4b0286055c2f787bb0b5e1e3c21a84ec8c9313346428ad905f60d24155890d0c9222ec3f98ce28c93026c00c890d0c92240c2e288308ec70d24266871b190a2b4439285770cbe2f22293cad90692133438d82ab190a1d8c429852715f2246a429c38d0716214a293c349071a0e5438d82ab0b8a018c61e87ef0fee1fe44d888c115a21c942c1865f0a4e0f8e4d0838d12021d4c304871b0892143431a86fb0a2e1aa429787eb0e820f8c20685bb104e321a0eec349071a0e4c368871b055630f4480891b0fde1fe40ee8753134223042868ad10e4a15dc2c185850cfe17ac19f85af1419214e4808753129d149e29389028ec72b642668c8510a61d8a4f6c38d07260bec486855503ba2f92429c38d12020e2c3a9894f0feb24342e2855512061fd43fc88c11063004417d871b13d91fd600882fb14e62fdc3fa883115a11fd61a48bf70e3617143fa8725106322ec45a8831134210e457147f597ee12943f84763871a24042668c850ea60e2c58d894f03bf32142668ad9071a0e4c368890d10a61d8c0eec2fb06921c6c15587f50fde1fe43bb880511822b4439284a51206246c008819114fa19fc0ee81df19621f943f387d712aa03c466083268ec70d2417d876290a7214c5fd857711762b425fdc2fb0fe62f96451891a90a72f943fa896310a52f9617d8be496371334642875307162c6c4a7c94f11a12f96155834918e20b3258dc90d190a133404d801915b22c6c3fc88c115a215dc38d83490e4a197c5e489030e360d243fc88c10e4a2b441c683950b8a3384293c2fb0fee1eac00884a5149603dc0ab87bd0a4e25525e4c7530a1a18d423785f50e0a1bec270815f165b0a5c01e4b1b990a0bec56c83490ec70aac3b14af9985e30f2575c5910e612b8e38d845308a227946684ad9871a133449489a594a624024ccc16706120f6411e83870226043c2fa80c90a1a00724cbc50b0be923e614e83d6914f0a7438046498a1a265a303c74d0e6913360be88d687ef05cc1108200868f1acc21a8ad884632fec45e417582ea065a0e9c8f9127106262e287f082fb08c41a4871b190a074c492817d099a062417d88d10ab6155c481890d0b7a16ec1a388b50c9226d21a3c51706921c6c1558ad1196a16142c1876f12aa1ed449c8b311192231c42b88070646)) (q (ReplayFast.packedGroup 6 0x15c2370c6e10dc52e2e09f8b8a9c6b14fc2a18555084938ce2cf85a3005938c63a48ab71b6d38be2ca85729c5b196c32a826b0429328e1408ca29c57166c2ce8c331709358e6b187309c53044416e4bad883e31a4310862511562eb26c2c87f1196220440e86af0b663614534485990b21542244c00d0912085a713c0d70add389600580989bf704d46fd4e23821205a2710c13f1c35387e06e83369b9f18ec6e74e1d8aaa14342f64e1b826e15ba70cc13f1c11385e31d870496431bf437d829d0a162c844d9873a9c2b22ec4258aac81f315ec2d989610a2e1c4c46488c7119a212c42b88b710d22ab4553854b16021c9c69f840901f210fc33f8c4a98fb134463e4e1395c228ec6d04e119036231c3a54e0f8e2a2b145824e0d82f60802705c5bd0e8a049c2a94b1188721adc5884e098b7e00f2703cda11c0b28ec2174e03880e380621c8b109bff145c6fecc530e4537ee02a80e69bf317dc3074df78a32062c4a44df589a2129c2894c3f870615d42b68107096a16b255fcc3f157d1dce0a8877314dd34ae03182f91a5537ce08783889783145c21c840709ea2f045344df1802e07d26e7c01703e52a86137803c82af0adc0ab417d839205f2075c2b701d51b2e3368aa08d931b2401d86ca82af07240ab49d58e36275257fc71515fd133615b84cc99131c5c6444b7d8d0a2df25efc71917bd35e62fc8d78885f1c6c2174bf585ee2fd265bc717196d32d638b8cb48cbb138c32e4a9b8bfe2a6a670c7171b9d31861838ce094e70f845394a4f844a3182133c267149d350e0c08d4289a711b4269847097a301545e84def80e2015a6f6c75b0e691eb63d688509bd70d9439a4de9830e0fd43144de7883e150a58cc00903462c6265cc5b30872113465c882c8fc305243f04cf586ea33d26f2c9a71559378e589856c9bc3216c1984ac989ea1aac5648baa9bbf16cc5544ddd8aa226444f94081801202026edc00b01cd376638b834919f5329e2a18ca70a7d375e2db8a0c9bab07040f64dd380fa0c4416f4dd186060b6a6e7c3490e49373618682da926f17dc49b4dcb830206ba4f4c9e908d1372603e85429b8f084c32b4b71934e21bc5b84dc587660ee412782869b8717f40b8861092af255c0de4dc186ca1ce26dfc30105c52dc65b8852a9b7b2b1c3a14dbb8af62c026dcc229045e0ee22e9c4a5093e174a6dbc5f70c5933f617c8cfc9b6b19a42fc8a7d0c220cec0c382da9b6719dc3c14c199192215c60c4db18d0e1ce2461c6ad11862ac26d7c6870e6136b600480e69b571d14093854c9b530d5c6d3c5850e4d100e2c184030a5536961fa8530982309ec6084a31811a16f42a649d9946226844ec4a2f80220bf45174da391921d02521c8c9118e212c45b8a430a55368638b83430e49367e04182e08987130c26786d49b3b12342b64d9b8d9a195a687cd0f0ba136660a385cc9b2f01542b74d9581ca0cda6c9c6690c21312e62584f894c319cc5304aff8cc62bfa6c8c87f11962c0a6c7c51717cd363619d82d29a3f347c1d94d8b81ca15ca58ecb1d0af6226c45b8ad494bf2adc3a149378af6101c52f860f0e0e24da6c4c7a900b202aa6c3c2ab05f6268a6c2c7070e81290e1fa8a430e45360e03e853e981b11bc60684709b030e646bf8103128135fe18082dc9afb0a7c37e4d7b86d60cc26bcc6610c9535de109865a9adf0b7c16d810f1add35d616d8d7386ce0da40164d7185be0b6c3118625021e12dc6b7c24500592cae1278b2a9adb1c8c3938679069a1e0a6b5c3330672044c11b802c98e326345188cb90a961544360870b0a3a147c6384cb9931a28c465c4d698972044c0164d679aca169c59089e106da1cca6b2c7350e620dbc4f04d6392860df439a4d618a86187c1704ad990e21fcc56c86129abf14342aa85ea952319f454840f589de172c2e684e901ea1f2a6aec74313b6047412889389ab714343a985f49ab3009444a868098a331442b74d5780ca354c5098aa69aab13cc2bc8d3e9aa7053c2be85cc9aa3117c52b4c1185021f2a1efc3df182134ee03181511a7634dc0558c251a9f1e0400a4d4d8ab202026a5c5590181352608280e69a8f086c1234d458b422a2a6a1c2350429192626186489a8316f41c887489a7f16cc2e54d3d8812100443c490b8ea2242a69dc18b055a0b3a69cc30705e527fe4ff898e97a304d404c46e38dc617c24d5c40713562f4269bc34f03260b4a69ac35b00be0b4a699c5bb141934c642b8c2c9a0b071c1378d049a5f0f541e886f70ea92f460c88bd10e1a2622696c6b715e534ae0a880a499fb15ec67e870f14dd34a61c887ca9a4f15ec5564d258ada348e2718654823b047408f87449a430a0c1a98b3a9a3f22dc40a4d1d8612059c1e84d1b8e2a1c9a68cc12b072d345e18182de9a2709646894d1582f205c41654d13849a0ec2688c5d3098613e2687c6d3077134361b582e0999b1c546664bf5869e2fd2685c57b15a1342610883389a0f132c3154d0584ce195a681c3530761340610b833698cb06346324c1386a2304a21ac5bb086a152a67fc6ad15e516263b7885f0b1133f61a980630af60b343fb87f3136222ec296870714c933ee61d872499f31af43c74cf793ca13da67ac74f0e6532ce1ac8cb289e313c43e54cf3959a2962678c5830e450eee16f83bb05c131561f08476901b) (q (ReplayFast.packedGroup 6 0x24926f1cf2b1bc60e9a47fc921120634b421c8ab7153523de47b8bab11fd3cae01c8b131dc93b5e155833d06452f2e48688f31242239c15585170bfe2f2c696431581820c521dec3bd1d460cac76b4f298eb21c0431e43c187de003a1dec3bd1c423c4439c8ea30e623c4c1e08c6308be323c2b685db1e4e0e9a588c91b124224a448186691621225e18088969e4f00ec2e14f258bb2176c3804f239e263a8a780cf01085d378e01d8de29e43015404c4f1f990a23ca78acecd0a1f1174257850e9e070e0412343bd877a0e0c7818f149e3b1adc6c74f159e2a3c7278dcf1b00793c561d183bd87063b9478683f51e2a3c741d3803d0ada16bc27183bd14f323c41c58a78877b1d3c78c83bd0e753c761c18ee507163b7401e856d1e3716bc2df8745118e22dc486891b124224a471c89149e331d3c3804f179a921ce278ac03707063c442b688f10b5e098c138803b1e1a0e2c1fa8f1514f32ef43a288c910e2246c4908a79124923c638d871911e13c56380874d0b853c4e0298ef69d6f243449485171d6d3c461fa8ed4915f22bc3924f0f8b8e2492786c45d095e10aa785c02900560e1276cc45707da109a10cced90432388477d4f09833e091a76cc2191c4200f413489eb1db218740c24f058cc63382780cbeb190524764578f0512393b6677e80371db200340048ea301ce3bdc0148ef508493b6610c800d1db23c0430e8f09007a038c09f85711626121410984230cae18d43664f0984da3c1e10681849e033b6410c83831e0204fc77d4f05924619844934f038e720cac2b94f018ae2038c77dc3a300793b6610c8efb0c3a3b645898efd007a04fc77e8e1b00793bfe389871b11e9244e3a287430d5e244a77ec27104d2195a76cced91dfe04fc77e4eff8ae2035c77ec03d13d609a40c24efb801a10a41c180291db13b9e3a987009db33b64772c13f026e15c276cc0091dc9086676c8ee70432117c01c800918a23bdc29f4ef99dde01fc0cf802c9def040c073421980723b6401d80091dee187477c84db09c6195410c4ef9974600e401d800904333144073802704320bb2742c6431cbe0c1c0c28e8503d93bde01c8ed9001a0024212802901ce314277ac45f0a7d3ba61558a1891c7238c5d588de9dcf3b6401d8039001a0fd4774861d1dce11f424584d109b6108c22f86390c6a0e9c7778ec3078f23b42f583c70bd93bce16d82e1060a388a778c0c5018e04240424eeb8bfe18b2773ced91dd200e401d83a70c3a0fd4773856d0b7e138c32a8eeb0c72107477788ed1d8726cc39c48ed9d8632144764eef930a3bb618082da91db145c4764eeb801a108c72f818500560862773c0391db23ba400680090c6a3b9c2114ee99db200e41c18009001a10a4773c0291dcb039c2b94ee38e720f043984ed998a20cbc76c861d05d93b865de88d49dbf10e454d48d58c26245c471819111a93b66628832b0e720e2c1fa8ed909b635dc5054edd8e261c644914edb861e311a76ccc51065615b42458ed787ea1ce476ac38b1417248448d89291a5a282c48b4ed38d6e2482768c61312353b3e1508ecd8eb21c02765c2db05c20c1404149138b66244a764cd8517553b1e38c8e689d8b282c6ef4ec392523ade4928921121a3adc48a42ed85da0612760c5b3122930ae61586d69d7f1ce439883650eb53af60e081849d770b6c170831101053ae649389230e6e247275bc57b15fd3ad61b7802c88b7116c25784229d6716346af85550a1a1d4c6628e230bd93ac6016848510d53abe6b98e1e9d5b00a401583869d57221c43d4ea983721aee35d862c932f1d4c4cb4abf8bfe2afa753c2931bef0e7c1ec4533931231042998df70a553a9652483770b3a1644408839901c60f4c1eb830902d53a8e6288b130ae53a862cb8c370e621a344e28105021e31442b98b130a853a7e38086fb04be08cc31b82a09d3b103c23584a707e53a6e01689851ce529162868a449d330acc3f54e97834a0b8a57ccadd0cc22be2405c34919c2202c1914e9586120bca749c01b03d93a460e182f29d1f150c057853a9d1b176c2eb853a9d17123432a4e8987320cca743c2630e0139963988e650c0d3a1614c82189d071f0c3c34e81891a38b273fc283167539f608581689cf700b473cc4210a7539de2ab8e330a7d39d636382950dfd27c64f885ce99f31afc67c4be98d6e2fa2739c07905b939c637b86eb048d26161b989849abb15bc2b680dd192b121401640f786a61c4c40b88bb1192340c1d98b5b14ca08a46ae80f719292e0e1b68b829adf0c0c6b74a978bea2a5c2f54e6f8e661cc42d48c329cdb0ca419282b105660d341a589469cd706743124e698d6e2b9c52c4cab850632aa733c19b05b5399634e8c329cc7232446388870fda0c743264e61841e00f272fc1c10c8539764e287389cb71bd42f74e5986c60d840164e578e7239561b78e5386da00b2728c7350e620dbc4e24bb5938a2ed26b3c74d1acd393e2fc8a7d0cd225d2726c6c51c971b1c01e4e498caa196c1358e478d8a00f21aec22f06b939162cc85950059390e1828e3b80fa38ea066c787019a1e4a6c9c5f91b2506ce12081b29c830be42934e3f84860b825fac76112aa0ab45fa4e3d83522bec31284b71add38ee62382df068a090408983849c7315ec5824e379286195a371c36f06da0cac0168a49090a) (ReplayFast.packedGroup 6 0x322c46845d7810e0a9c1f783f50bae15d4197894b1da93886272803c9aa3061c76545d7854e3c3410c813f0bae3bf472389328baf04fc1c58edd0bad0a9e0438219096a15dc15385971c8a354470d8e21083e2e9c6394e2184320a9c25a8d511c36165c7874e1b8c6e18ec2124d519aa20a9c31f841f0c85298676e8a609aa3021c1cc8219054e165c0438e1b083e163472287591c420e2c1d28d5111fd388601d850f1d0d386e0438399043212d4212845d054e39142cb858d010e0fd43ac8e8707160e945058d5184163d82690cd731e8a08d40cf8bcb066d31ce4908903124a24a456a8ab5959a2eaa153c219010e12d452a8a570c3a18e431a82a70b2600b455a8ba79dfa082c5cbc6570cb6122c3664ab58b223b8c4dac3990787098c49442a794aa12d41fa83c3136a3bf46a882a68dc70cbc2ba42a787320a9c17786e30b5a2e9c06e8111066e015c109800e878712d432e8d750b5a262c1e1875a936b0e643ad8eb7124f2924450c36d186d1b8e52486e30416091a131c92111ae249448088e70e2a198c3558d20810f08640438efd04c600347a8892684c7086404382630b1a2e5c09f88a105db138c2e14263843231cc04382ed1dfa187425a8a5708ba18e431a8d51136a164c2c8802d1e623bbc1318ab49aa3159432a84e30d9931ce29a8d50972f021c176861d043212d41fa89b5083e14e47228efd156a3c7c31b85151ebe110c01e8b970d52240c492891515ff13d465c4ab585ca0b7a4dac61d096a295c31c86351e623bbc32e875b136929e64798ad111cd26d671585ac924f002c2468e1a810f0bb404383bd882638621ddc5930059021e1dd808704320bb430e84b507ea295c31c8635077a1644798890f93163bbc3ad43bd91e23cc42d7857707160b9416d82df067601641de89270a2e243a493cc73109d021e10c8087001629e2491c51715fd244e48688f31242239c28b8aad0bfe0aac66e490591c62396393892891c726d445a465d82221972043c08707773ccc17643a791c62392136c923120a2eac493408785da187410c84b50716295c6a8846108ba18e431a80870b2209b452889b307860b6c798426d91e21d6c4c58913119e1dec47988d7124a240422a88e6810f12d41dd81110b5a00b41318eef010a021c02881671569098e3ab85f30262388c1d3826d04d2098c123838100de23b60c2800e877712d41fa88ed0b2600b471083bb1e6138863ab85f3026205a41d38a8904d2098c78148ed8b5a23b432ec11305c10ef649487271176212c298890c85db0ef410c82ed0aca3cf409f8e211c8a163409f8f630cba170a710ca55001a3d3a176c3bd043212d466b8e2108be118422e8ee50b1a166429c85971c8a10441768f591ebf00e401b8f5f0d9a306a7acc7551eb209c41d3803d091618fc2ba8299060e37ec0628b4507b63d9611b865a9ec708247b0cba100793d6677e8f5885db39142cb858d0c763d8436386c505da3c6e1d0803c85db3c6c7af820905da067c78f4f61972e306c7af8f1b073e00f27afc13b026e3d7602b800e9eb32e5c01e48dd86920d0c46e4f27930a0b7278dc3a70eb23a1e1388e86877b08641de8f118b2e3c42710c4b5191e38842124f19830e184a53cc3ef1c35298648d892914c224921dec21907ea0e0c7868a5500160ef478d8575027e16bc5248f27007a0e9c2718a79053a3c62793c591027e3c9a7a9c87513623d26556890c9e370864786838b1dba3d2409f85d79e363b74494826304e200ec09f85af0aee0e2c2e185d70e02247463987229e930864772c38314aa38860058e1b8aea0ef6083813701cd086610c83bd1ea63b9477e8e1b0832388479d8f549c370ef47728efd1ea6086470d813f1e723d24209800e9e93386c09f83bd1dfa3cd47ac4f459ae60b82772cee51c423d4c70d8f451e720ef410c8f49191e15cc197865a9eb736747aac967001d3b967a983bd04320e0c7728d8b0ada3d547acc6551eaf138c01e4f5584e224cc0074f53877a3bf410c8e1b1ea304fc7a7c65d00793d3609f803c9c370ef477e8e1b1e972e8c01e4f3f9e6a3cfc2114f498822003a7a3c56d0ade323c7898ef49e8b3bf41de4f4391e62404473842f05563d0662c88c89e1f246c78789289e7f00ac7164f3d84e21952795cea31797039400747f5956e34b21e3c2830d56198c3fa43bd84320ef41e38bcb1e560e2c1d188ff08263cee0078f39807a136c6c54ee385ca35d25e5c967078215b21e3cbcb1dc60f1a782c8f3124224a44928f0511cd0f1e1de83c71e67107c70cc38b11fd0d16180834505b52656490890311ae23442ff86b70872265258ec90d12422c744944be98a2e2fa21e3cbcb077a18741c583f5073e0f1c47f8639083a18d47778e18878f3cac30e856d1e663cd431a83c69e6f14542724e199c3223b21e3c3f51626134479a845f0c720f1a79ac4a907de108a799ceef060212a416f8f130ae13cc647984cd11cd378e4c282e097973cac1de861d071623c41d3803b1626378c2d78bcb0e7215cc19d80cb1e260b9416f8745118e201c797c8f311ce0aac1914bcb9e560e9c01d8b130432098c13483bd0c3a2f2c20c8421001e3cc4172857305be036c7974f3180ee01d4797c3811e5b091c0164bcb9e560e9c01d8b1311e20ef430e838b05ca15cc78982df17952c764818915163a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc65c4f598eae257c47180550c3a021c32188ed08423c2c7b785111eb214dc2ab8f5f0bba00f47ba856b022a00b4102828d048d3d7e3ab856f0be204042124f598a7e17d471180b700e202b41798e5f001d257e47180550c3a0fd422f845d083e18e420e895f1ea33bbc798495f9ea23b044af4f518eae17d42f585c11de63cc2723c23d070d23b679a84231e7e195432d8f75005200247bc80390d99238e47180550c3a021c7ac8f510c860c1c7af8ead1c8e23b42458655117215b2723c039006e391c366856f0cae04f411b826705e53d6647180550c3a3d643218f5f1d5a3c2c7b788ed91da3a4e183803d0386318414980931d253dbe78585c11c8e15ba7afc9851a2e12a47ab4f5991c601547a8c639083a26147984f0b8916366e2df856c91db23b4730800e91db195c55088ec91c70e0478580550c3a3d4447184230c86345c7ab810f00ee122c1c282371ede366a471c41f11e624a448a890d124a240438b838d0d5e15ec471884e92bf23cc4948915121a2404217895f1a4d3d461c08f0b0eae015430e8f510846190c68b85371eae043c03e848b0a222a5a7a8c3810c3a021c22f845d1e6617d42e085bf02160e1454b823715120c1432b80ad15420bca7a3c3210246033a7a1c6db04521b52100c327064609541004f158e2e3c525facbf512711e4608287909dab036c0074eb387a60f5c1898b4497933a0c0ca40559ebe3b5402a8eb3007204645898485191e1ce44d9845f08ba1cc43ad85c1179215ba759cf5f1daa01547598f591ea21ce43988f4712160cec2ed85af0b7e331402c8f57021e1214647802d1866118411e8241046e18fc71b8aa103da0bd47a14f519d663d7c76a8429070600a401585731ea2039a7acceb31ebe3b5402a863d1eb2106c7b0c7311d861d6a028c051001d3d6676a8f609a1f05446874eb39ebe3b5402a80871d663dec2df8b130ae63d64214803d005200ac31f8dfb0e621ce43a8837f06063a427accf590bb61cc27bdcf5f1daa3acc2d78055010e18f431f845f1eb210a41c180290ae637ec4788bbd0e621d6c69c82a70e8206d4464887d0c593de60738e6109c615c27bbcf75090a2a6432b82051ed53dd632a826b0cb53dbe102800f1ecf06fc0c24f63838609ca7afc0551e1d352e0cc818482db352c062831302d9391e01b86cd189d386e01b86cc9a03038400748a9926a338244bc1a505b510963ab85f1025a05a2060c4dd1625015604384251daa030470d863b005212a42138f030ae63d5c39c89c3123201546808b1e81830304320845f084a3b546d78a530e721b94454841b18c630cc087837f046e38da212c0c1010e10947af84b514aa14e47228e471c360a7478f8985112e1b9418083d2912f3c7c60d88969ebf10940608f5f023212141c18c8f1c36117c7b186e90ca63dbc78f8f670a7d3dbe0af8d5a9ecf01fc03b8985005a3c240074f6381823d7c08c8c8f08be121470d8383189e15bc7b3853e9ebf03047b78e1b0c7600a401584a91ebe3c0a602cc0506413c561a483269533398432b48a987061952212c0c1153212d452a85391c8a391c2128e1b08ba3c544548f630ad2194c78f8f73001e025c02b4f73833e061417382de9ec73d8c00780e10aea3dc609e80569ec7082432d48a98eb222a278ac7591c9a22a645487009533030454c8e1b0c7600a401584a9084e3c0c2b98f57023224640048e4d0cb2085429f803b052a3c9478a4c4f81ae03847b14a998182190422f8f61083614fc7ab8f6f189e1aa432986e51ee2170478f8077001e01fc54c802c9ee3106c2b78f331256014c0078f1f1533067c0c281b511e6246c4808db7156e2b8247dc8fb1dfe2a62627cc4f1ecf17047b38f1e9edf0304320845f1ec214fc7ab848b0836392c32b8e611ed63db6102803c9ed700b47b4c075001d3d9e03f80771ec7285c0164f578ada3d5c2b94f6188520e0c014802b0ada3d7e2b989191ea300247164c4f8ade24ac0298a179836003a060ca171daa2a2c50b8ed51d663d4422f863b08c2021c76a8f59070615cc21480291232014c00481391bf616bc2e1803b038e0bcc17a8a530e72313c19d80c111e6245448088d1085e2fac6364f599d46318c7abc1391e253d4650b8ed51d66021c6478425084e15cc0148739138624646fd8b1f00a6340632083031a2e078c1794a179a020fd42d788f11236248449489170d6e285a7a7c3011e3d3cf61fa8b109a033c44781863b1a021d4c7238f329a033c0c61f841b1e3e26141808d010a720b72799c45f08ba17aa759c56d1a020e0a645cd830ada322c7594f1187ea3b8a781cc8f084a3b9625a856c9dc723cc480838d141523a60c888e89dab165c52a4e87852e1c02723c58d14a934062b68f47191700e4589491f90e20ef648b8920854f1abc35b891e843316fc2724087854e08640438c8b0779248e4868921124a248c49442ef8746340210cc087054e322c1778219082218f2645c3ef0cb63bf4499832f0aea04fc7ab421984320bbc2bb83f514f73d4c48d892114f6249248ec91d1ea6183c48d42ef854e0fbc043821905de39142eb82191e220bba2ebc20b0cb50bbe2eb8087043229242ce8591096a10ac230845f1e1a0a9c1f683ef0aee294c1b683a300160e940b6803d0e661b9417282ef09ca031c2d7808305ba2434480891511ce) (ReplayFast.packedGroup 6 0x9ca46cc8e911b129560f3827294371d4c5cf4653910e1932221c207005909861098338826b01240438261026a12d429c8e4503cb35cc5a78f44826b0124130813508be14dc0f28c8f1b16110a22dc35f1db5110e32084430336003a221cd170c81079630e84211e8904d6130853f00ee003c0248261010e28446c1853f00fe01dc52a844308b612a42b68e2f168a106c00d8641023212bc329819b1c96138c09a81e514360b6c0f58f2883cb19041af82d71e52079417944438ca618742108bb71ae6110a329c6531c2929561308049010e14fc52a80771b06388c6118c8f0c82006c78181190b7e003c725c19b007a08340df829506620b5c0f64c238a7e01dc03f8c229c47295403b807f1c2b18f4611c41b08b5295603b807f0ca7108422dcd73005a110e19883c1840e003a130c049010e098425a8a5514ae35cc19980e518450986329845f0aba021c02483c11b16194c22f84270c3a116c221800f1c4609842b64cf385c202f416d42618b7e176c13044438886362c3218cf3001e388c70a4de38d562ac23d5c2a9038a09ca329c65300923c3421380870782378c725863b0f55244648b893514f91eae50883f51b1610a40078d77005600a474287ab142235dc783875907ea246c6c5826112223b2a130c03d19722ecc130870092230cec6bb803b1d9e1aa4494891f1db2232458189109e0f00e401b86cf1d9d3bce48d86131ea62434494857b12293b6648f88bb14f9392e6f180491422021c1e08d8b07ea003c6bb8eb69bc7194c0248a11010e0f041fa8e231c9639246f18e859dba2ef40c3891b0c2621b44d0856d0b5e398676987409bc7012404383c11c46362c2b685bf1bc5392e02480870782388c3298ed91e1a362c31f800f1aee066c70ac6c904323852711c0e30b8215c270accb9037e00f2566cacd16d532e6783803c8ca7012404383c1197218d43298e059b1633ca6f1c00f1b3f00f410681c503091eae1af87ab1b3d32e60248a110c3a021c1e08d8b1846190c2118983005212bc75d833b19722c74679cd77001d32e63ab85eb0b5e16fc63182a71dba1d0446488c710fa22dc136892516d62482631c6551eea1b32611c61d083a35cc19980dd1d950f0625483831ae6187419883331e8a03944958207078104d609a8098916700ec459490f8e822324425852e91d700e478940558a2e2c22024c0550c3a0124475859714ae18e431a8f310b2212d44874a8f8ef61152475c049096a15dc02a861d11d618d431b8a570a72163454788f2980b29644904aff932229a2547c915125232146f189010b6623ee70287d291df10b454d48ed8e261c9a475c049096a15dc02a83f5124a1abc4758a571206163448a84f5122a32e448148eb924a1abc49488f30c3a18e479888dd1dde240246ec7d314762b823aec30707a50386389872711ba236c53288ea816338543e940498092015405887310e7203843ae891512420fd44768a530bb123b635b890315fe24923aec7510bb1012602a80b10e621ce4070833b11de072431b88ed084230cc4d9875b11e6240c49288e712021c6c35782ab071a10e457088c9118e1fcc42b887d100e289479783210e16032c2b785af0bb6154c631804900b20b44110875c91df1cc439c80e1067618743218a530dca22c432b84a91e6a07dc11b8c33176e04142b785af11e6239c480871b071a0aac602842e81c318e420e863518663cc2058c05501620384477861d0c6a18dc21083451dde176247ac5571b0523be02a80b10c6a038479a8653951e1786490890317d224321a2c8f311ae23fc0ab88e682b3198c36b40b39c4617ba058c15901c2015430e80870bc2194c47785d9060e0d14791853f11ea1d542b180b1012602cc7538e85001d23d62ab8f211d450d1602a80870c3a03840ac85e10ca623bc21085d9068a34e40da892119e63c12477c4430d923cd421180290bb223bc6fd857291df0c1c2578f3518c234e40f2803d04323d5c3aa8d171d5a0f4a329c6430bc3056407080550c3a021c1fa845f08ba107c31c841d1ea21d5c75b85eb0bea16fc7988ef302162a5c54480ad060a01bc179800f038a00f22ecc8f3184623fa0acc0e102b104d609e81350ae1056601c8b130231038602a8e6112be10840ac861d010e03842ec8e4b0cae2a6447785c30add17664af85d90ea6392c32b8a9911de15bc32988a7046e0a742f083d68ca708547b582971e4a14fa2ecc95f1c96195c54c88ef0ade176429f8f77007917662ed85d90ca523be76a8f6d176d143e06d856e81c30154730895f0842056431b861d1e7e143c0708eef1e3d038679f81190c6e18d43ac86530d521ba40708f2d11dd194e74f865681c30464354865301c223be2b785af11de232442b887d1976240a070c381020a03845db800f1ee601f447788cf0ef623cc46b8929122a240464188d091df23ec57088f5160623ba79fc5c10ade313c09686e50dce17c2730c05502b218d479a8f3f0caa196c36281191cc13cb662780d70ca63cb27accd2f03d60f5a749c07b0a7d349603d8e7692bf122c6924205840a238e147824682b3238c02a861d010e257c32188ed1eb20c1c2108e930eaa34bc1e98293053200b43c881591ebf314401e4e938c863c2c7b78e93001e397c73081849eb33d644af83f51ebd348e2458d229ebf240c48a892509ea)) (q (ReplayFast.packedGroup 6 0x21ec4d38f4885232484513890284333b740708119096a01542ba81070b5a00b407183ed0aee021c1488219007a080c1398247036a0cec39388bb10fa301210cc50504310a4637c82911c41038608c85970aee021c1fa80e1158a18f4208804916962ef453049959aa2175a1e0c2031c41038608c8597158a163472285390aee0fd41e089950822190458883ef1266252c2eb86a9046a345c76080e0932b04642cb8ac51c8a021c1fa804916962f94072800f040e26525a5ce45041636fa1e0c1190b2e2b142c68e4500aa021c1fa83c107de10442ba864116220a744a588b1046e3aca1e0c1191c8a12d404380491cb20ccc19880e5078106c672c820b169606c465c4ac58232165c2bb8087083e10640248ac51b7e3b74494833106761c9c45d887d12063b7c4904dbf9c8a196c6a8c56917c932e614e8e59048d2b1620c8e45096a081c5e58d6a9233396419a485994262ab21deca270872216202ac11919720154562857707ea0ef453d477d922a2434492877d12050ef648c841302320ef456280871aa21764562805502320ef42c888b3010e12d448c800d0826354410d861d149226cc12382990c853546524856717c9015608c83bd0b3a292465c8ac51232159c25a8577010e002c1fa8dbf177a2f94478890d1226246c02a8c331aa136fe2098a5317ca17621dec11919722b1448c85af0aee0fd44948dbf12363d4c1de4dbf8826178265ccac50232165c48c841108323cf2562c919001a04642b284b507ea24cc4a58d231eea1aa447b8ac5197238b401382370b5a318c6a4c8b10e6532e62d785770416292449487130e8223244258f48958b04642b28d2318c6246408c85651eea348c01e85971296391411a8233046e082c20884190a7204cc49986a90b5e15dc04388b10c820f5c68b80e192521c4c56280e0923304642b384b5010e35ac02448fd840e0ce247bc5bf0b8200f2471c8f711f9083672c88e30059046610683ef023215b220bce5b0bd9046610683ef0016105c48c857302323c5a4afc2951ec5246610683ef0ae6105c00589190202109c7ab8119010e0fd44af8e2f19721d5c31e845f08ba10442fa8eb69973002c48c8101004e35240068cb9035e36fc7984cb999721d547ac4cb98b7e00f41498cb89c5f021c106841707de046421385730016352448c810112be3c4471c8d2f1c5e18ec7a74e398ea616fc59683d69c5f1904711c29f19730c1c1e848e19b1e2432469c8e10322234a12bc92112362494330825698471ce420a8e52882f08341f7857301ba32e420b84271846103c20a8bbd0b5e24844818f1d1219308e10683ef0ae603746118cb8882f105c61142579242246c4928257118938561b088e38406238a65cc20d07de109c1fa8cb90676257c4884cb9810e0cc40fb895f177a3b741fa89291242246c48b86690d6e21b4442864c9767145c53441e38406078c1234b5784660cc252ac4d509c61c024cac9950661257e20984191c5d23663a08921120622be46485ff0ad721f451244278232257c7ba803c85cf109c2b582610672082c108802d021e003c7b88f38841b0b9c1068049010e22bc52a88d90232392252ac20d115e257c1738049010e23a663188d98ad60cca457c2e7041a01240438427095215ac13084270ad60ce4457820b027a003c016810f00ad22be213856b0672084479d44278ae60cb432d42e7841a01246ae820b0ade038c2b6848b010e0cc44b38241001e2efc5d9803c841b083470a816f05ce012404388af0b5e302c2b9811911b223a40e4863b084e1ce44e18c29065a1b9437b891f007a12f4490890111fe1c641c783910ece39a248fc1bf04e523a646c8049115e0b9c09a87390b5e0fd419d836511ce248446b88e91235236610682e707ea236431d8b1091b30b9c09a8049115e302c2b980dd023238545de808707ea190452a833116ae216c1038cb9005a16fc20d8ef31236236448f88bb1242245471c890c94ab0fd44cac33b122122be0248e1505ce04d4043856d1cbe11cc103833106da0d8447389211252240448d86b712ed0836173863d009238540438995181615cc08c80dd041a1ce4043804905ce385431e8995181604642b980dd041a1b2431f832d1d7e16fc01e81bf14aa367a106c5af07ea3b7475c8e23115e0cec1988207041a00b401e841b0b7e3ada711c8b513422d3e1538740932b18fc72f82070382352a488c9211252244448d42e7809204d41fa861d1c2a002471186370c6a00745a78d670e720db41b78bb71e6a15cc19681850aba0b9c1788ef113292d3e30e8e151c4618d40248087169e302c2b981191d0a081c198823d06c2367c26a84e30b7e3b32742c0dd176e38be2d785e0969f3b740b783170ada397c2398b13043a081c5a784bd066206d41b08921120223fc2ff8391071e296435b803510f61f7c44381ff0c9d388e0248e150c3a04d40438e231d7e1ce41b68e5f0b7e17046cf4e238c3a388c31c8e2f1cbe16bc605857301ba00b421085e09cbf15b42b784a91c9703740164e2f9cbe2d3a711c643083e10747118c0b0ae60374016820706620d841e14e238c860fd42b780dd005a081c19883610eae3ccc75b4e159e560122611cc230059368e55486ad16a5308e1b68738969f081c0c249758e2a198c4ba8b6a91d3064466386b70e322b646d141e383c6) (q (ReplayFast.packedGroup 6 0x3a342d788e082770384005862704361874364864304e63afc5248241034230dc09d875a84e7086c42d85910e621ce43a8836f06da0aa401681ad0a0e05fc25d847d04e623a61d28efa83a72c7424085df03a504ee42d81ad0482365449e813b0ee30e741cd803c8c3b03846b386351242240c35b82e78e323b0430e4273867209cc491421b942206ac52441858ad20cda09dc1ad04823782070c00b01c2086c0c2813b1a46124c17346cd9ae60cca249cefd1e9906166bb8213030a12142458657034200b436680dd1dfa098209dc2630276003a173cd2318c612342b2848505ce23a209dc0e50b5a259c2ba8ba71dfa1214245802d027600f2131c48d07e619542708c62830b35dc10981850916195c13786cc843f28f43a1421b84c603841538edd062e002c31381a9043616bc5a788c9118e232c43e8887113e235c49289291242015464986630bfe368c325864d0daa087c25f849307ca1dc210dc2630016189c0d181ab1dba038449289291242198c4948ae7001e2c74573800f0aee086c2b4872307e622ec216887d00a92d2e722854295cf039410d896684c7098c31c80e115ce2c4676e85af169e232443e8903124a2eac4904ae784c618e4070800b15ce189c0ce8b1112ce003c58ec56f0ada0374240802c9623391447e8b1c95cf098c00581a70c4d26d62bb899d88e615b22d6c0e512ce2f9419985751c8a23f408984ab0b59098e07089b5133a038413181ad02de216c1538edd062e0cc419d88d7124a24a44908b6b0cc617fc45d88b5167625d443e89a104fe09e40ff8055169e1d0c3ec8762958b39142a18d4d0a752a7e47e80e684c7216c120892904c629861cc8330927b24f4007499d8016189a48ec8b716d50b562f583cf0bd9039e2f884630bdd0386070891111f218dc005891d007a038c09f813d04c2071c073833305aa189a073c13f0c4e216c07381ac85ab0b541794933861e3a6a48ec0e1122223e431b800b007a267431381ab126504ee09d891c933b23e4488803d0c4e038c42d899d035a0e94130499d84820cda499c0e31aba15d424283a51ad524760888056922723f46ae49118d8e334247ec58f077523e624586c50ca9236664e83388efb0e6474a40e181c216bc76e86351206248435b861d95ce289a177c58d0a75038607082ee8a2b06ac31344e58a76150c03e856288bb240c49089150d6e10a64578b0287831b0c3c740e181c2002c2c689b712ce15b429d85430aae3274146c6270356068c146892a85df18d417740e181c218d4486890312420cd67608be885df3b744908ec10d6e236210dc575095635cc08cc2ef0665038607086350c6e002c10d8a1b0a16396408c8e4b0add0c56453802c8437038431a86370016259c313856d0ade037410d81ab034600b4146c481001d086e42d808704820e220f1c0e512810466313839903563782070c00b0c6e18d42c7859301c200b2073c2410669038631381ab10b60904043ce190661015654d8920809300f40718574801703840248383023212d42148055062a15d42ce800b0aee0fd404380e70072078c6318a7a83c703840248383023212d42148055062a15d4005859d010e039c01b8a490aee078c4a582371a91078e214800d07ea2ef410d8f5303c6262c6198e71030e3b420f1c8f11225021e07080490706046425a8055062a15d45248f0d19ae021c1b685d701c60f0431f86c909ca00f414681e2878303840248383023212d402a83150aea038c524836d1e1a335c04383c10e6510ae46b891b133a239a1e0c6e507820cc218ac119096a0384024842900aa30fc2c983830aea002c215845f1e1a15dc1fa831501ce00e409685f308ba22c4631445d977a24743a98ee2862b01247878119096a0384024838300aa30fc2c9802d0bae10ac2bb808707ea18ec18a8e59053a1d4c1e9830112523d4c770891a862b038408c84b500920e0c2148055187e164c01685d70016021c1fa820d1ae60cc411a8eca841b24a4488813592020d4c4734049826a012408c820d0b22104c0708577062a3b043be431581c204641068591026a0124209855d096a187400683ef1492002c2ce80550aea039c01c803708ba04b46fd80870c6e00740e382f30a2a021418a451598663b2a22eca531366190c63182991a8d115e47c802c841b04d402483ef00aa15d40058119020e039c01c84130aee08346318c72841b04d402483ef00aa15d40058119020e039c09680e1096a00b4209800d0c3a15dc043820d16fa24cc4a586a90dd208dc1eb8219925223cc46e8900841b15d408380e7006e12d4016857707ea23c410d85d9053a091c4c28912826b086430e80e100aa046425a8087026a29242ce859106da30dc3ad820d0a2a115c22e89950d9229842098a9f11f9145679a84230a2a175c1f686c90aea1394491c0e3007904d608c84b5010e04d401680dd1ad504d610c80550232021c491845708ba2654364813514c335442724135810e046410c89230826265409a8639004e187402a84b5153e24a4131820d11fb00f407188fd001d248e0708119043215dc1fa8f350bae248a148c5e507ad086630e80e100aa046425a86351e6a108c1f68575020e038c016821906da30dc37a86e5078239c210cc0e10c6a3cd408c84b500aa108c2ba8107005a175c30e857707ea24a410c86a90522) (ReplayFast.packedGroup 6 0x25ae1ba893f8356292464b48ff84821a340d18c33099b1214716445581c2028402b88f1054e249447989210bfe11541d48a510ea2245426681c90c72240c27a88ff1192231c465887d110e227c02a8a5919521b6c7a18433086e093414287e50f8e20d40de847703fa193a47fca510ea223c4456cec1169d133602b8455099a02840708f3088ab248407088f30142249415388f112020e3457088c9118e232c467887d100e227c3bd805514b2115447388ad0c7223fa456c901124a015c1a2864311ae0a0c36b86db0cbe139c261833b18660ec41da859b09760bd417e81430e62120431388d10eb6068c16c855b11c2030a22ac2ab1dae0cf422a832111ae094c0bb81f90c7206f4481899b195210dc06644cd86020dd416d861b0356292439c44c38e7230dc2c8875a84e717042b740e180ae03844e2836f01ba028434682a70cbe248438c85ff066e0ccc0fb838b0c9a34b40c1c88b1195028602b83450d2e038405081830c4e06ac0d18a491c5a325c0e6c4851865060e02b869701c2294c31a85d88143015c050869701c218dc78f40a18d2e164454540878b0a160c3c14057868a24fc02b8087060624f2043c0570c72240c0e689250d5e021c47989291dfe0d1447381830872028446488c710ae21f445b8807144a18c430181b5115a0e2c179808916fd028602b863912060d140e68929010e23cc49286af127e239c21c81c91dfe1d0c5708b311a660e546438789006a20043f4827306920aac3578b63195a22ec14287f310ae21f4113898f05a22cfc05082fe84e7197c33d86790c4e25540ce81a701d23254716418385ea0c1c4808ae104e6231a02bc08711e624a40e6892511ae13344738183119e1dec02b82f5060224041a18b2480af060c467877b039a021c47984cd11ce235c49f8925068a130c13186270356068c716800f090a00b403980db05ba015c19d8373012624044688283071a0bf41d84183927e073404388f3099a239c49286af1dfe0d143a18ae10e820e2c48085af1d820c0426182630c4e060c0d581a305e623f46cb800e927f07344928929010e3bfc490893f0c72240c4b581a906060b6c19d8acd175525ae4818921124a2ad4782495190fa2eaa49fc1cd1252021c77f88f3099a239c46b8643124a248433185ff0d5e24fc480830112a2231c45b888715aa2dac3258577067611cc7ab82dc92a3112449289210cc617fc3578b4f0e862cc46ef8d331d8216f465f8799121a211428b831b10f6226c64980550daa310c67b82b30b0637f218dc8b7110e0c6c5b5493f868639fa456c8f31252249478288e714f232d43228ce11dd213c4252865f01e207dc32b865b0f16122c3ef88ac925f1564497493d8352266431348e18126003a261c61b12a10ba6300862a838b130c265889d10fa2a6a0c1cd05030607145cb427393c622dc670898f0cbe25aa0e6c2730d0a18d40438345039a189c0d581a31c5a1214246802d114a243448188f3001e036c039805701120ba416e84390a2e0dcc089854f120215bc42b85af119210ba452c07f169507360438eff04e61a1431a86370da20d1449481cd120511464a5800e839b239c47982ab0692235c322860902ae22943f9887d0872238422888e711e60aac1a487430c62231c0e688b7100e0b4453c8c8916c603ec471c4a51ab123863f9896b131d229640488c906421d0c0fb8af0823f04a408f461d80b62ff20c1c1831a0913c61a482ab0641114635488a4823f047c054442588a2114c24d84fa851b16f43a54273925209cc0438edd0c6a0d14490890311e61adc2ff88ff144e21ec43f88b7110e232c3a08d330b5e3b0418d88f311da2d8c2bb865f094a19c419f8585121a26dc2a1856d00ee0a3218dc34b069a0c6c607833e874f0e2c59a43458c32002a139c0870c6e18d41a2408781c2197c30d8273010e1a3c62480dd074e17842128639124a24a446b8901026a32c2212c0dd0bc20e9c074865f124a24a448188e7120204d4357871316b632b445e88b5050209ec44f89a10daa350469984f0874f03746b9865d04db2e4419b408784e6038430d865f010e09b431c83a7005212b425c84b31242235c21283011439109649289010506368c2d78ec1084a15c21d3c6a71ae635d411c82e5066109b676e865f0c8635bc6e884ad09720cec2b685af169e2324463887d116e1c94136427f854e1d0a043c2731dba038430c865f074e021c31c83990c3a1a9c0148491095a12e46c58ac5124a24a449088d711ce243428b856d0b5e32646d18e6917be2324463827f036e0abc43e88b700aa2b5421e8585128d18761b082390661021e13980e1010e1a9c25684b9162215b21e1c8c708e6221c32543a79dba09cc070865f078618e404386a7095a12e42b685af169e2324463887d116e09b4471893f074d021e11c8245010d10963ab85eb0ab61092139c0e10c321a1431a869b04e6283a2f0ce591d1109ce13985af01ba178470c83328bc335a408785430bc109ce70c8272855339142b7427381ba0ccc6b4856e82773ce44b340e18016038409d8627043609cc15482630c3a292464b836f005a1214702461d84822e9c4ca8c96855318dc372885b0cad09ce493873083a711cc327413b8c3a0a9c070800b0c4e24842ff813b0c7206740d3890314921cc475f873906de00b40e9800f12ce)))) (q (q (ReplayFast.packedGroup 6 0x140c52a865904663b3a54fc6e30b5a24bc36286c7007a038c5f282a8925f2efc745800e8dc70e941d1803d09161b143718658920b002c177483b8b5e040476041b1825a239c494871300ae246c2fb88d70c821124368890d036220ec48a857b1b6a364c482884b10ae21f45d3851701f230b42a58c41128a1d140938c42920b1c4c43388bb11922dec5068741004a2554361884511cb24e427c811d0b9d20ee09680570c8206c4472890d11ce24a4389891b0bee235c28b8169119221c441d8acd120905a63a2816902ae23ca482c8e7123617dc46488c710e225143f688b708560abc5888c5682d3143461b8e5902d21d12472c05711ae246c46dc8e7032224a44808135198e365c48689290e2617dc28b88e50e2617dc46d88c9141a203246dc7f315b225143f682d308020abc4a441b19d8216bc47389290e26235c48d850d186e236c3a98b7d153e1aa436286c7036200f4479815f0692055c0738577120906c63b881b091b7243447389290e2617dc4808135198e16ec2de851711b623962c18acd126a239246dcd9703221c4c2fb880d0fe621f456c87ed05a62e9c20082af00ca2fd2406c713117603dc249c38f15a904b6494871300ae002c48d85f711ae190422486d109260d1449782ef11a2245409688f3101a236c46488c7119a21c443e88b710d220ec5d38cb719322bc4552c02512aa21145524c998d8210fc3154aa5927213e455248db91ae24a446889151e0224044c287130e8a0e2c1808bb91a5e0b740b5812f1df200dc6a8480d85de3b02096c3450e2617dc61f838b025a1d1446488cd119e21c442b88690ef620ec46d880d1201236e1778915125e2344290844905fa05441d983570b9a327c390802511b6183a096c345187e04b43dbc6c50d8e0e9401e44939252015c48d88d70c82243424987b7193223cc6d889151b261c4c22486d101f228342fb89151b6a15ec38987410e8a1b0c65888bb117e21c44348cf69b63015c48d864109261edc7604d93907619fc6d84c9986be20344a0833101c608445f4c8f90079203647c87708f6f14343a987b70b8216fc01e86c71d0d1ede2868c37130a1d4c54f8b7d053a1b143638be90079124e486864512521c4c2fb88d71202365c6c9849311e6381c21788fb0cfa2324463858510fa00943c3883d0f6e11e426386c10c551ede2fb851710360acc1588765080210f43db449391ae24a44808d970e2617dc22486d1092624542bd8db51b7e30fc01584850a12326435486c50d8e1d0401e88c701c622dc4064c998eb232626dfc57b0e260e2c3a288c9118e233443e88b710d22e9c6d4802512aa21144a584bd11d1252e49c84f90292173a249c50d186e30fc4a585bf0925364e6c98509186e3b026c9c929121a364c7604db58cfa2b346d8c9351b75364e2d78d970c8a1c4c4a588f3071a0d0c46e85850b0625546d388c9118e21f45d385bb1b25369e1c6871313b61d0c36185bd1271365e41d89351809364e437880710761e2c4aa87df127204941928e0d0645237647983430c8a1c4c2fb88ed11ba22ec45a84cf0d8621c456685bd0a2e24e43f5881f05660ac423c8761188610043db494b9ae6252c4b38d9d0ada003c24582131222248c19b494b91fa082c4a58d95066e003c2b48d769b1b39146ae4d6f84123c226a8c1c705e5353606e83631d11352672288a500fe3bd26a3ce5907322daa50bc8a500590d1634484850a12106c2ca84ba830b15bc6ce83450a86313c77b416987162daa096c5af1ae604b46ce8967142e3572096ce450416061432c41018aaa16344db8d5f082e3c2c6ce86eb0dca1d4c080812d001605a454c8d298a7a01c6038800e9a4739546d84d058d0e1214284859b097533de2e685cb023a1e3c41f84f90812127c3074cd78a1212ea668cb6b17063ad265ccc330e7132c665b833e995320fc27c4c999d9e1c0412f8658991703742f04c73970e0c5261fcd7316d70ccc19880dd16d530de344800b1695303e5668954980b19fc1aa8b6297e31c4c2db85b9127225542c083570e4d2fa60af8a92974f06e43618db6972f12943074b7d8a1a1d4c54f868b114d2a7e0168165153d2dae105802c96971a24242858f09752cfe5248d5c966b16443a68dae964b121425d4b1186b6369a578c57f0cfa1c8a177c55505dd2aee1fa8abb00152b9e11a8dca95ab36a46944acd881219f43074a8f8b221d3473244c989923152535c7190e82231c44388b7119221c47078d93122e29f44bc84a1045603f42638bf118a9291643788b71b69000e40f87d9000528f62aa858d191614ea4cdc75302ce29124cac3650e7524fe53582ce923b165c2a1873900b2363215ac12d020205a2001c2b5000611dc325864f0cda2e0246dc3df1056102a46ac75311a716346af45238cd221bc45b888711aa364c5828a7d11a60cec326852303ee206c15f831d14c2236a47fc887116e2c144da8978898726dc28685550b1a357c20b86eb025a0404005816908d202d429e4455918e398c48e434580ee150a070c36b1ba1028647f893e80af015c1a280a101c211543468627124a23cc35784c30c7206740d389031c5a29242428c971d8600b4480810f020a2b842a1856f119224342d7898f90ae2eca261c8f311ae130c485896b1909130e47989250d1a24042618ae1071a23fc4678a8f11cd) (ReplayFast.packedGroup 6 0x19f43c5816f18361f143548195140e2b82080c90d1252000c31d890300ae246c2d7810111ce14cc48a883b06531bac376868b06522e1a41dc83b122514ce20385f70b6e16e46da857b126e237433f88bb10e2212c29948dd8e2617dc4298b110f061e3c36188d510f6231c46dcdb704b21d0a46ac40710de269c299483b8092239c001863b1206015c48d84070e2617dc10e829b03320d84480883b14ca22ec438884b152214ca41dc0490aee15ec4b38915001e306c37786e50dce038c2f8813117c904064868929000618ec4818057123616bc03381010cbe24dc48989148203040400140678d16019a1e0c7130b6e16e465b8cb10f060f043a14199841636540cc800e825b04b4016883b0a1f143c0074797880e17dc588818b0f062ffc41a87eb055e1d7c2198bfb0f2d04062d781011d81132e2bb884f0fa6132c48048d386ce225a454c4ad0ad90d2e33f834b16c522462d786b711fd1b7e0d28dd0865323f436f40ef8e1e146c65e817102e636dc39f86c306520c843c480ef18b521ae42987829077389c377c8f90b9f173c01e46e3801a3a0236fc5eb0be2058c2b045cf8d8e2a62265c75308a226e2215c48d07e62aac4354209805616344db8d9d1e7e3c4c71a4199833208241234205834a00ac4c2842b040a3d2a261c1a50ade014c68b445182be17947268ee688770c4c0b383da88571d4c0af89b88093123447c8911009109b6242865a83633abc016410180160404096c50b1695040608081e703d635d2033c3670536019a080cd731226019e10581a5048d000e02b891b11ae019c32f86eb00061a1c34f869d1242292438c86b702021d044648871157a239c61987348203000c033869f14921a1c37580571aca1142001c0670dd6015c48d86411252040428185af0006234c7604101825a23cc494805700ce1b7c37786eb0cbe235c48d864108921b443458b870d1203a40808e07120209b448a8c850362050c2158d49121910ae38985f71b7615ec6da8d93116a22fc4aa89a110d221042e78a0d09f109b64798e071202235c47e81651ab6156c46881b111ce0d246c341b186e62a4a080c0e911e6235c2d781b11a92040464241b19252243476085af11e62df44808d971b42237445a8583134225546d3412d9252015c46b891b0c8204b4281800309860ea4265412d9252019c32f88d700ae246c32086d10d162e1c344812d1a92239c6a68abd03622402096c0570c82246c46b8929025a03a4389865f0bee1124486826d122a36ec2bd8db51b2622ec45a88bf12aa21f44d0886910822e9c50688e484db015c48d88d7125204b406e88fd027e353446d413f9ae609b2096c0dd01d2197c2fb85af0552243448989150b6e16e46dd8db51b2622ec4aa887d174e24e2033c8d700ae1904005812d027e248438c86b7085623cc2288741119e1dec033859713861ce429d890105de0cec2ac891511a20bf4636406792421c6435b8741119221f402a887111ae39a40db81b911e6246c224890d14fe269448687190d6e1d0446688691192212c46586d113aa063c4738a8f122a354c3c1876f0f0e2ffc3cf8bdf05661d94200843b0a5e2a94033445191e6235c48d89a512421adc57088c90fe6224422888e6885704fc49086b70e3204b400588d700ae246c320842b0b2e270c50882ef11ce3b040c88cc70e82270448e442b827e248435b8719025a235c02b86410dc639a43a081b9036e232446688710fe621f4434805508561d8e3a783650e76292414e8ea48857243448d8a7f11ae112436889011ace245441d88e70856064466386cb0802354c3b187830a5224fa41dc915121a28442bb8a49043a1d8e6a985cb12aa1304420894a8dc704b46b38ec088a32a3c760413f825a294c02b8641025a148c0058d0511ae246c480813f11e6275421788e7119a2a3c6198cb90e6621a448a857714921b9460d84510a7b2acc4684451860a0b7416d806f046a114209fc0570c8204b40058d050a7a334409f83a317d114f609680570c82002c68286e319a1148e59a8ec0825b235c02b891b0c8224a409685030b5e000c26183a9099623cc29188d51909148e2d78a3d1d81132e28185af12421adc2fb831711fe132a261c5030b5e248435b88ff10f60154760842d0985140e49086b70e2629ac3a08ab700a9000e4868057123624a4490866911ae000c480850311e6148c47388a91579148e49086690d6e1c4c2fb8301148a21ec46380551d52324c6968763179a04ac40f8c43056627b43f68409099222244bc45039202235c49086b70e2617dc18b84cb0a460c0452244cb924221ec46380551d5234b42658d188007015c48d8929124219a435b8e1311e6000c1a2cabd036324d45ad400380ae0c5c48d89210d6e24a46cb87130bee16ec2de851700060e3c49c87d9036207fc649817b199a21ea0d8c6690c9a393c444835710e2303a001c9210d6e24a4389891b0bee282c69684091192231c43e87ed110e29647548c93000624e20b4c42d00a904b6494871300ae002c46b891b0c8204b44738191036220ec281834511e632141a482ab0aaa16340b4853d119201643f982d0868b140c02b864103620d146a3450380ae190409688d71236239c0d8883b001624044ea88f3120a2a7c45985030b8604fc0718b8b17ca39141c4810f0a85140e3ac848b0d8a)) (q (ReplayFast.packedGroup 6 0x101c49087190e9a2a3c47382ab025a2324463887110fa201c05188c500aa197c21b8c87184d04b635b8ae113490486001863b0092240c4868921066a359c02640f5921a240c48d85770b220396760896081b70aac0c588d51506206a04fc7191699012602680030c76015c343800b01b6246c48185f700920394479871b013e03d446488c7119e21f4403877b025a239c090890d13861ce44808b1f0e62150c1c68ed70dca1d3408780cb122a00b421589091836003c46880511bdd04b6343800b1972358c37a8b2482430aac08dc5170fd903d6072811a813f165c07a890c8093000c31d890301b6013404f890d00920ca408dc8f3085e269207ac57712c101260248b3e81cb1a1c00580e51a4600a40158b250dce3ac2072ca490aca175a06dc5230099028e437881b19ca184a024c29b0d0e01241b6819880cf29242cd8066813f1a1c00585970ade15b439c8d9d0e62150c24286e51256313c1b68f1280cf30cc36f404d80ae036c026891b0a0624a2026c0db00ae000c31d81e31236240c49485f70e262bd40338915013e23cc21c804d01ca2324463887110ae21f445b880701462aec5488cbb0aa20d2c65b84e50d862554473893902423ba2072c4390e2617dc57a8745085e0e2c051890110aa21ec2998550809b10e42bb8e45043a013446488c7119a215c43e88b710d232ec2a888ed0b9a1b0c08d80f4809b10e438985f715ea1d043a28ceb0d86028c3c4885510ca1e9427785cd009a053419f40a390de22dc5488208813f019c48a80030c76240c06d89290e26015c48d85f715ea078c04f88c9118e21c442b887d116e2aec548832f0146139465d8a690862239c361851f16f6214c3c387830eca1e3c0b78117001e04ec4598966814715dc72287270d160a6c19d8198813f019c494871303c6036c001863b00ae1d043a286a90716027c07285ad17ca22cc722813b027e04f46f785630a75027e5df892f001e1a2c5c3848d1c8a3052033c0030c76240c06d89290e26015c48d85f703c614842e2812d0872019c479809f1192231c43887f310ae21f445b880715762a444fb8a25036a1aa41a5818514d215444738a790e1e02243f88b7301e20bd450c838b05e5027e3a08745085e1aa41c584cb1201019e001863b1206015c0f184390b1a3c2c09680db123617dc09f8067013e232442b887d13ee289419781b50d52154404488e9177e14ec179800f03d616b46c58b330ca23c9204fc8e7087216342e289290e2617dc57a81c90da21d043a286a90d860e2c29d8557040a2344480813505f20e443c48799006a217c42287e9098620544178855084a29a42a880a3013e1c3c6e2867f19f5130e2e289290e26148443788b7152229945ad85870cbe03a454f84c3005914ce4fb8519811206d469c41858b1a14ec2a1807f170e00b40c284c385363c92197c48d085603742cc8572827f002c6478c15170d019e033813e840b0a7c3a98e5907ae17a40b28c72827f391461f81b1005a0cbc452813f0015078e32280db00ae000c31d891b120624a448685f70e262bd40f188e7040a215426144cb860e0a7c31d812d0ea60f641e9816502be059c0168c730036090428281ed038600f2261c90d07832ecc4814205880e17dc43788b713122b344298b1103161e0c3c3883517fe11e440d82af0eca10cc3dc41e39252243431d890303c60f0448685f711e618ec481871315ea21bc45b8acd06960ca43898745085e0e2c6588901040a24520f1c9290c76240c0f183c190aa2eca0f1c63b12061c4c2fb8af5080e21bc45b8989159a183c116865f03c60ca64c788c883c71c4c3a087450d521b0c1c58ad5125e078c48042a983160802107c2c30a5d0816096820484130d2c6584205853e0c343a9898507a504b62858c3681df0d7c6e640db80ae000c31d891b01b603bc49041018d9624d442940ef8d6e24a4481889110f6289a06dc9290e2616bc00180ef0202239c10288f3055604b472282a91b3a15b40658485091600b406b80db007a003c3638295041e247c377838b0cbe202a096c0570b5e04b2102c5af1b1a1a2c54f410181de16bc001863b00ae04047228d9d0ada3c0c2428a168203000c2d780ef0202015c096c68b04123b02092c57f0cfa2c02080c0671b1903be494871300ae246c2fb80030c76240c4868407020203bc473812510a619fc604412591e60aac38985f7024a22ec438884b0fda2a444c4851b0a32062c3b287870b0a0194577412591e60aac1a484070bee23b42c181250c2621b443b87eb0ff21494168412596221e0c3eb87af05560d2420386450bee1e5c0c5884717fe1fb44048201024a307c06740ef820223cc4868929000618ec4818057123616bc0e482b701de245419480030392015c48d863b120624a4486810111e60adc07789150b5e0814371812c81df101c2fb8db50af624dc33f84c3078222ec45a8871109621f440280ee8987101c2fb88c9118e21c4425887d100e03be4c480ef0a5504b600588fd0259081608089291d82087415b88f3000618ec48180571236243420387130bee16bc0e48205117622d4438884b10fa2014548898901de14ac3f6858505622f22077c713197a14640b881731b6e1cfc2678e6d024a03ba102c29b043a0adc479863b1206243420387130392132c6ce82051202130c6d08da9001e) (q (ReplayFast.packedGroup 6 0x16f42b684731af22224446884b0fe621f44a2877b01e6390402a834b13e901d600189250d5e17dc03388e70986015c31f81c900ea24540cc865f12861a540748461179e04fc479871b1d8217643a0851f0a3a23244658871113e261c5f08878827f167409f8d5c87cf17dc1f3446191ce24943ad890108c21bac4794461928616740d8c95b0e69066603a84c30006002c0d881990b2e150c75f8ec3090a3d5a0ccc0750006249435785f700ce239c261890d03323afc23043e7930e34f430741b180ea000c49280670986015c31f81c90eb62404281833b0a660f9a0ccc075121a002c00189250d5e17dc03388e70986015c31f81b1033211864798ec10a2e17620d8c0750006249403384c300ae18fc0e4875b1202140c131833b07cd01d600189250d5e019c47381e30986015c31e84ef0cbe250c3778555198a0bbc4858c9d00ea11842088901136e003c0d885af15c21d24479838b04c11bbe4a180e90cbe1714468871f121a1bb448589008ddb018c2fb8517129a102435786ed10aa21ec44d8a3113ea1b5c12682810f0632643c746ed85f2018c4d389e314e234dc2c446eb867a0f9a277c4c30b22000c492806700ae18fc0e4863d001613bc39c890b067639541f389008dcf207c32446e38aaa33141778c9d1d450d2e12c8c4284c7166c72a873283c7130c02b80030c7a18fc00b81e306260d2c492826312423b04289c6610e322d3c7348da3119206d413a8871160e07b2131c003124a1abc2fb806711ce015c31f863d0986078c1a58ec104c61a4c4a185130ab2243428b85d9191623ca289c1e30986019c47385f704c6250c0b0859d0d2a197c02b80030c7e18f41a58ec1124a1abc189801703620324063874100b201ec383871b121a2ba4479894d085a35741fa846909aa04f609e85c284c7015c001863f0c7a130c1a58ec1124a1abc00b800b0a26156448685170bb223cc75f819986ca292414c82630331144e76089250d5e144c29d890d0a2e3afc2f4c8f30bb31c6c2b28bda8a273b0449286af122a15dc2cb859b1492243428b8ae9085a11a42738df50a2634fc26b88650cb2159410588f28b5b07dc4bd45658e362f4a1a5c3130b221d440b380e70b7e1704753803c83c7019c02b80030c7a078c49288e71202248438c8661069624542b28559121a3b0412b8b4f0a2e23244668bdf10e221a415789871aa634f22b2c34b000624940f189210cc20a9c02b863d0c7e005c0d884479d82027a1a5c003124a078c490866112020a9c02b863d0c7e005c03384c30b22156c0d88ae1013e34b447985af07160c2c2b283311caa141c1a5872d001612ec22384688acb1c640fb82a5168e25ec0f68889036a09a643e8a5883c7019c2618057000618fc0e4863d124a239c48082690676078c3ad83e712b614ca1f3c6af0bee239c479871b071a0aac57088c9118e21f43f6880713ea27ec1f38f2f0642013c0bb825312ad14ce72a85238b361cc20f1c0170ab6148c0f189428a47164435785f7001613bc1778e55121a23cc38d82ab15c2146608d88c884d3000c48084c304d21d6c28189430b3a1cd2281c733098509a600189250d5e015c31e863f002e130c2c8855b04d2197c4a186950a0623cc57081b19192232c438887d113e06c2281c0dd1aba16fc2e0803d04220cda134c4c303d3164439c41e382c6043c18580c883631b5427385f70d5e2aec4f4416992861ce2033c4c300ae000c31f806706ea078c55187390a660c341ba82db061a066c0d88a3880cf000c26180570c7e09a4033830302d21d6c39a873106d630cc256852303d105a602b80030c7e249413483030986019c49086610e32240435785f702d20dac4798ae11192231c43888870c22192c0c3847303d33d5c16f416980ae000c31f8dd10006015c2618739165e1cd449289210cc218f431f81a503d205a401685db115109a64808003124a1abc2fb84c300ae18f431f84cb0eb61644281802904d232e4479865f15c223244388611030e1462299cdd10a47248438c865f0bee061c308886d134222b20b4c5f7030e0694308802d10da141c25b898d02d211a20d8c3750e721a4c4a18695036201cc7ab848d001d06c606e8b910361078e2cd81e3149114661be8dd084d31644014802719a206c46ae826911ed111e23e8481088d140e2c8894300161ce42c88d6318661cb4277c5071649132e7158d628987015c0018f0e8857084c75e44258586184a1cdc38b0a310426084810b05b90d2e2c785070bd50cd65878730865f0c1c1cc82f28657011c03442058ab2360a0f5c02d03c7069477741bf97fe3a643af418584160cda09fc0dd0ae6136c09dc771066504b6134833282430aac3f540f580b22a9a06dc47303ee193a051ce5907360f5a026c86f13c6300440d40498012020a001c057000618ec0248bbd1206248435b80db009a028c4e185970092000c31d80570ada241c64786eb0bb2165c2b7854300a61ce429d856d1422038c1b68e550656327458e847d1d1e02f4007803d037e0bca051c04912421adc001863b1206015c5de80a301b716bc04f856b1191028e02b80030c76013402480f51206246c486840712421c645de81c9024223cc0518915025a2324463887110fa29fc4c488c500aa29640b8866d0866036c0ca8cbd0f8230e440d412d825a23ca051c903121a) (ReplayFast.packedGroup 6 0x2d2e1ad87f095db056c5764b3f9242246c3348928967339641984b21829e0eca58ecf4506ce08d419b4b098e2a1aac59c4b078306193a563c713158e1d0250cca1906712bc6105868b0cad2b5638c8ad495df1ab438c86610bf22b56325818315e52b4672c83d4958b097c19842a18bfe1932147c7131b7908f61508233047a0cc2051c28f01452af61058c490cb52aee755864a843f1c4c10f4aab823a0eca552c62504861882551c06305a10a5614a8a9f838607ca096c12d066d2a6638286fb04ca0a82375c57b0dd633223fac7f515352a0e3308ab094ef1ce425d8e5493df17444f7809e94d730ec3934a659832027a519c5171465294634c8b36947b009c0d5897c946f35cc6ba82dd035601e4016421b8d1a086c005c6270016188a51ac2ad104928665f2821685d310f4174414d8afa05342e64a17829217424a5c84b0f521fcc4a54a158bee145c574843f10ce22744648d5511ba35043c78ca30f05282e3a2874107161aa45df4a07947629f2501c6db0cea13da4fec6391c7927a669888c8909f269c45b881b109e1bb24eac30b1d212726463842e9093147421e884893830a640d386b09373018c4e58de905a126de44587e2934b156c2868b98931f1e0c3c3875f0f86017416682d105ee065a4b6c7b51899259e2848a0292c301942be852c929b19dc0c989868f0b1afc3c244558cc6115249fccb5127d05b600b816c91871984461436986d236024a5c2f91a750c6e389831a89271c4c24944558e3a115249fc7171ad905b62ac816c91871c644614937887e28d2497c57d1aad05f615b817c82031c5408041e58056079248fc7151c9d24763a98b2092270aac6ec490985563c52483c7171dd113263a88a50892b12542644905860228e2244c03b091123fe24a8c54906f1d4441b48f9848a35a20ddc9550f0624e40dd875e91cb0aac2bd871718a62b42358c3131be118b6346862283771ac40dd862c91bb0e3c361874891ab16cc04f48ad80860802454c68d0c42202e4058622914b1cb45c68c32912312b4352488d859a019c3f7487983fa29d241dc1a91ba11dae28f876a9033068c6b847798ef22b4237ac38d0de9202e79a87979eea350c32d477f97d627ca37ac34305561bd239fc60d05a11bd617c80630ddf316407b408384ca1b3a029c0530206020a376c70f12da0b72375c9fd19f918f62fb84070c791b9e1b98e288dc73b1456e463d99ba14aa2a4c407161114ce12182da8a370f541ed839f0545144e01c8e1a8a07285431544d189a2129c288423184621c8a278c17f001d13be21c8a36898722ec5b14465847609041eb4247834e091a230c2ab157d109e2bd8dfe870b1374247434b8352345a177c37b0dbd095e2508b968497058c2f641e38c0210320ccc1a717c504fe2ff89c88243256411b838481cf0c3479340a585320f4203ac71709e1019e38e812080af05942f84055891a109a00ac87f113e1ac46db824d0dad000e02b891b0986015c001863d089218fc0e4806703c6249447388d10d5e01d4490871900aa005405283a90a3624347608257013e0fd44638543110e32746bc84730ae5029602b80030c7e18f422484c3124a019c47381e311a201d41778055002a2cbc49081c90eb62404052890d0e6a3b041228257005a0dfc1fa84ad1b162b12052c91502a20be433080631d82027c6d188c9118e0a043d4834b0156300c6a74015922a24843308719039215dc2cb8a49002a13ba02ac07503c6019c2618057000618f42c886e30006249403a89210cc21c64357806711ce015c31f81c9121a04fc1d4805504ae39a404f8da30812232446388cb049a21c4443889f0d9635e436a8285097e315441187e880ab130c09f875103c6234403388e7121a018c2c88003124a01d449086610e321abc2fb80570c7a16bc0e280e70286145c4a6840900aa222444e88c91af225ec36b86d50e86315412586e680ab248438c85f710e21ea443e87ed130e015415d8549014904fe0f188d100ce239c4868063098616442e2800300ae01d449289210cc217dc38f863f0392240428b86ed129a100409f81988793206469642ef8006249403a892103c6234403388e70986015c31e863f0392002c177891508c20ea4281851b121a1ce429d873107923b0423285128a37245433087191d8239a404f8da311920934438884b0d96370c1428c250fcd140e1d48921039215dc2cb8a4909df243410e85b30cc21c64734809f1b462324126828510e2212c3f28dc317fe29ba230c057000618f431f81c90986078c492806711ce01d400582ef122a2484330871911a211243ad89010e6200560a882f90d5e15dc2cb890d00c60d2c3d3886510f6226c4638d2b015617344fa86d7184204a400a824d0efd0d2e17c886f134e278c5b8898714de310469e870f18250bbe49086610e321abc2fb859105de24341a587510e7626cc1b28507097623cc23982ab1af22224445888710e21fb460e88cb1136261c28d8b310e821d0c36a818b0ec219221a5c8d105de243403186af12020be41a588f305560cf47a08ae08697240446882ef121a018c2c885c51242198438c86af0bee1c7c28b86ed129a10040cc87391caa141c25d84731af222243d4887d14ee152402a41998a2e1c647348da317be093415682af12ad04fe1a8851705f2248438c86af0b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4a25cc1670ab617b2086c39906ca37ac39984b907aa0f4c086823f00592a2603e8a8892b728241b6895b16461cc2504c7350b562e12165ca09059503de07b835316f1326e03e8c9a9a0b053c2e84cfd821e090416c837e914339444508b22988b19ec1aa8cac94bb10e46228a68866b29742d08335153d025e04b800e95f32be4473482383fe1f7c411849496af059c3a983da94a318d45284ac58832189a151c3d116ae2b141514085821e021400481c699f70a5c6fb4cf78fd621b44238989059214ba679c1670ab617d2678c603103605e43174a878b422a1a672c37518ef1d4439d46ef8dde10ba4f4c9e91bbd01e603c8c76927f0e2c4e8461d80f20c1416e44ab8cba1a346b189931316044c255407380e6003a0a3c05305b902a617d80a9014e051c30e471185e20b6a035c93f0e21010605480ab008201aa1ffc76107fe255225ac4b50a8133761d18d088397253433b81ca99b72d7422f416b821205aa66cc213066d015e3a9805699a30efc73e4cc5883e2fa265ece331cf5273631186210356273265bc07f0b4614fa65ac30d1772261421b4cb1896e150a253c4a70ca90e7672c839d07ad2e960b3855b174917be2f885ef0a1a1582146cc87051a24e2651c75113660f52639cac7125108ce11982a298b701fc0164c598aaa31a259ec55b002e2cf230bc617152d30be34b8a2a97df155c54f4beb8606234c5918a1084bb1d0412e874493a70c4c4e94b998c7228122d3caeb138a169c1b7873497231a343988621096a30ba5b4c4b70a751a8e29d853f096e24aa32ec36b0e661cd44c989c50d46041c32e81a302312d66338835916c52d363378b0096972f6c2954b4786d620ea59ec50d0c7611ba576c29f0c762cf2571c74317d6340a54fc5a10a7d2a4e2aa85a118d1291e013820b1c6d181628e8605103527ee21c8d8513f528e62ab8c5e854b2d1c15281ec93d70184296489780fe35823d6c8f90226189c25a83ef1eca00b2377cbef11991b2e38986af0d6216cc3858ada8d63364451244c395c6130a278cde510a911ee2d989f3132213b2236c7ad0155117e5f28df3066511662d08b4c886f225c016440f8cea36ca178c1ab00590bae34b8cae8527061c169427d949609f402f8954844f10cc21b893a8397261c36b8dc3044e072c5e441e786a61bba0f0c8f91cdd039e20d8544817322dc5b140ad805a271459b409393d60bac2ac809301ce0dd40f0845f08b202b436f802c815b0c4c51c8c6100de02b400780b906ea0c4c76581e707a20e8423d803c83c3039c1ba89eb05d615640498313002e103c14c8293005a11b403780ad001e0bc467981e107420bca236c3131471103e073890513d61ac40d2802d0626005c0f980e706ea0bac03780b909e20f3c23682f081cf000c07342f1881e00f422086ca81cf0bc402c80e685e30bac2ac855b05e210b44868929122a3b042bd8a3288db078423642f185e20dc631c8b9085e30bac52380b900de27ac2ad8313002e000c1b881f30d6205fc16c82f10eaa2a4a523c00301cd27ae049831300f205845ac446d87422bb21b8c29f1e1d0bc61898017173200b400b850908d6103c00742eb81262e94175815b05e10bae1b8801705d6000c2368299005a13f423e8ee508e111b6049801706260314001806f05d607cc358817f001e06942208e9d00590dc600b83710006137a1b8c01701262e940ad8a470b850bc6630803c85d70c4c03c81dd82c22e52057c92503ba2482049c003012502b60cd83751d75024e04a80af0626005c056837105d600f4220809305e10bae1898017153d02b60578313002e01bc03c80ad13d60144175846d088200f454fc293153d27ae00682f085d701442078985005a0a6417540a5814a00b2365c4fd08d502be18980af069627ac36582e306ea3c3a4f5c29f0c761ac4365c1a9015e27ac3658f0e93d702bc48246cb8c76039a175c1f305d60f421e7c03b006e0a4c0f989eb07a10dc61898017172a11bc2368161095e261474b802c85e3003c0b6c19b038207c2073c313002e0b7416f80e7033605b40f98293079602fc04a803d0126003c2208e9c82db0c4c00b816d05e202fa0b6c31305be07840cd82dd06e60dc41af80e7147238f400b816702b60f3c178816d038600f427e86cb08d613845b48f0e8d970fd41c184b71c5a1c1475b45f390de1b2c45b85f9160a29f412b8b4a89af135c27185f2922723cc48988e68957312431381ab034638b4255802c98af30644864c558356188a531c2ab14c5314e33786710f0d313e27b86d4989b0ba42064c3b8cf233c261cc1a30c4524fe40e854e810f32d4043893e986f250c32d4c27819e0c9a612c235042d307e36b86d519ce304260cc903080e246a607c97d034e00b2604c3d307b239644c2824502160e1a5b8c73516e21cc2600c6f104be195a5fdc30b002e0a525fac01718192fa631c8e6a974b0c4c5d24be38346189a539c27502b125fe539897f11fd2f8665c8c331c7d2f6e250849b0b952f4e00c846a8c1b18342264bcf83562f8a424c60110912aee2ab8cda8e2b17fc38a86ab0cc62aec5d54bbf8be2155c15a4b9385322e4a5ccc29b034a07d20d0c1a10c4525c64e2802d0e720904311432d865a25c439c4b97853607d412186fe97230c4471e4b7d87aa391c1ec4b71965e33625a6cc290e69) (ReplayFast.packedGroup 6 0xfc3e24097856e0724642400b808605f438b83490556000c04b88d1116e061c0c8891b13c630f448682fb059a01645eb89030022149c5ba818d064e1ca424e800b12420cfe2ff850280171a1400543278cbe188a0c6c191031a171445b8c650fe21ca43028d58812f000c193871f056e0c5c46b8753060e025a193c0030a0a1d4c0218187116e1c5c1a48ce10e4e197c2bb8b9b0df60a7436284e31ac2015c1938629005a10745cf43278a0a1d4c1938b9b0c520a742108e3300ae00b2193c69b141e38cc02b40c3817e030c2ad801c812f0a7c69d83d91b1a057c6ab803d00360a52023c50517361c0c5ce88f90dc1010e4f182ab06920b440be8807116e1c5c6708727094a03ec19f8609008e010c3b78d590f6a206c3238c068087278c155834905a222dc38b872701f633845858807044a322419381230086025c55180cf0f661ffc1c6844e8b0f1d4c695409793c60aac1a482d10e2e201c45b8ce1044a0c9c0218c890e4e03ec585890d071a025c034879b0ffa113e0ab82fe812f19cc45b8ce10cbe0cfc65782ab100e32241c689010726278c1a482d10e2e089419380430196048c023805916160bd404d82fb0036235c6c58637033a188414a84191036180c300893b1eba12f404b803c808f0cfc4f182ab06920b4445b87170e4e03ec2bb8ce1094a197c3398059161605f44038525008e17ec1128c89064e048c06787b30f5e1e7442e80690b0e026c2e2890d0006113c50285628bf7011c292860901f615dc252865f00b20bd43b78d590f3e1914034809b05f20bec486890111ae0a7c31b85430a7e107c00d82951a9e1d4c2b1433f93c60aac1a482d1116e1c5c39380fb19c212944038d610c8a17ec29280471236214c3c587df0f8a0c8c4848201067e05dc319470b9c9a195a319c6c10e161fc46eb843f119221f431947c58ede1ed42bb80cb0fe2033c2e281170ade31442e145fb93c60aac1a482d1116e1c5c39380fb19c2129440d87c500b6246c2fd886a8f8b1c5c155881b116e33846b0864513c60d24168872701f612940be88070f8a35641128c89064e010c30186010ed21db43da87df149d1f1645b871706921c9c07d8ce1094a201c155885310621dbc3c587b50f3e1f7c4568c27040119ce492817d862e0adc45b86d119c2197c339871706921c9c2bb817d0a4212946598b6d100e278c155891b1e622e6400186231b02061c22782d101f61dbc3c587f10f3e1f7c2e28b91115905f645b86d1121a021c3eb87af0e2e2c441a4872719c2201c4f182ab02fa1f14168852500ba309c40d8a4f06451f1645b8ce10ce61c5c1a48727094a32cc5b6880705561dbc3c581750f6a1f143ef881b032e364402781731e8d309e45b871716220d243938ce1100e0aac292805d1036033c0918d86949f0e4c1ca8a4f184d361e03a89071b0e293a6cac3f700e9364638b834905560c8c484825507ed36361e98ead181135f631b8d7c9b1718dc14f830703e905d61168e8302e9301e19083270246301a075c8b71992201c1c6890701e22d6c25280eb0b8a161a6c3c02f019d360602c82d1030e002a281c4390d6e140a0bac60b02e92f5e20f85550a8114e63a88bd68a6b0c1402943e38a7214d41f14aa586ea3bb2383c9a7116e2c4438389608d4f188455286a69723026c2b14a579ad237224e7c41f1ad2150c03f89c5139e1cea2fec5fd05621faa3d6c68d13262e4464887310f5a18e452b41b183621cc24a7c241129d297e5d386c3071e297a571c67d15c62b326bcc5071aab10742384a35919a21a4464885710962ab46aa83df188228d41f44d7180fa0f8a1cec15f07390236474833081170234045893a89e313c42764d6d965226445184ae3926a2c024b4c969025a3d7a4b4c0e312d11afe38c86ad1af10bde17b8277071e1afc57143e385be06ac1f182dc915b01a400088ac9ad32c8c1bd8b2303560b8459181ab0b56271429c8626912f165c508889713890f1e1e38baa97f30bf45fc4d6583ee0cda6b1c8c711a9358638f8b3e99370ee413a870096ef0c4464d49a587222dda0b6c01702da14342ad89a508e20fb403788e10189096e317825b0c552aae1c88aaa9abb0c146234d1f9a3e1c9a6adc0710189355e3a9829f0a1a385a6a8ce331575353e37e8b9b0d9d352614e8e329a87156c6ad4d3d8b7a36aa69dc39f1e3534e63a9898507aa0f4c0b28d37853a00b2698c29b1c2d34be2e585cd093e1f82683ca0d0d82341a4cfc6c1133d274e0b3875313a5285e2dc8a1693af16ec4eb45118112154a0f0ca0903c2358a059c51100721354059404d831601344184d2b82ce0c241ec4c818b2e3d82267c4cf04a21e3a5afc40d16be13e2594c3911651317e35a838f0e8530c62dc8d98809b1c1c385870f00990ffe61886110c1e062c1ff41a1953e168403d8c5f138a32f40d0807081a7025c0698f5c9803155c29f8c5f00e11c76225852a88db11b429644618e2632020e5c02303950c6e356831a84cb1c7423040f98b8e03e206fc5b31bb901de1328c00801f01dc00740d981b2003a069c0d3001d026606f800e80db01b4007406f80de003a01fc03f001d00260048098948301ec2d18a409263005c4984d238d96240a68cc57b14dd345e365891496a72cc413c8b529a1301cc16e4b85833a3d9a5bcccdd00790a4e39c86290676)) (q (ReplayFast.packedGroup 6 0x1abc6614b758e360e345f649c98016272257ac5b715e906060c08c248cb319640ff4b6d8952150a30fc14907220eca034c06905a1033e59180ce850b150c14284210c3e32e2379c6850cae32bc32a8c7d1d3d187662182af0de500160de8177000a29d221bcc330c3a10da388c305186618743884b6997b6102a5b2c7b108ed0f46157876484670f541e8874f04652d8612c839689e713cc5e34af79ae6108431382d90a85271e31886030ecd265e2ab83051ae1033e0678af6915b033c456491d860a27440298d0c8de7147c40d44898ea62e244834123853e048a23fc50d0c6a1bea06ac0d50ca906963a981a513661694285869d0be20f2c38041a58ea6069423f89e10de62d9223fc50b0ea6247448386f9052106963a985910e76015c4f040d58422082c06a803d08fe12240d244a78966129a027c7511366328c1e98165009d05ae14f830d07a504be33e8954806f0c0469d83d102d604bc01b817f05e508ee65a859f146607c43a989970bd6057c11d83bf138e070400482f2938f271c456423b996a0a7c1e98d3b16d229520f8c1670aae0f3c4c28eda810f2cc43c7808683bb2d1471140798126156403c820482b715640ee81f102b608ea5abc2590ecd2d4e30882c50e492a6651e8a98969b1b5c63a8b60964318e45d64b098fca0a1a189c31300da02fa57bc53b0a7e106c7b54971850a14dc31347238bee27dc12d876688c314fc29d807b084225c21aec71310ce22ec4648af70b961c8c3938461093e0d7252bc42114ad2b3e39187271b5208bc2518d589573059c182835f07320f543a982a2956f355c4e985608527150c02c8292954718d420f85550a1a29f423881a7003129f62aa8e3318d1293e72a8591192d28ce180850b0a0a34ec69c443b853e10ea378c3d10de20f5246fc57f16991efe0a2839107911ec63b2883882bb0a0462240c782ba02540634617919a21a455c8a3511bd12be3d889388167185c25780b28133026419941558f7e0552500ccf90f0525d64f2878f1951071e6748cca82ff05fc0e349699252248449285ff0d5625d21f7c3ef0c41252617e81548cb31f6449c44fd80ba2522269cc7d0cb112c61b2859702d203744b440039386249426989c31236000c25844d3920614e44fd891483bb01ec0ee44b18a721a3431084211901077618981dc80f3005c188807916ed07c600b830b03e600f40e181f1005a106c23884b10a7508ee04a893083e7005c18584fd005a134c20881f1038223846ad41f183e208ec0f944fd883613f423849fd89be04f42e18133018d26ee1858b9482db18ec0b646b58d6a2d4a1cecee70a0a142c1ce803c931715fc2c087ca92fb1d7c3d7411182220df416e4907936631da2d5ce25001d149631c85ab138a1492456c00f0a7d1cae3958e931285224e2a1842113091ffe1ba8ce28b5316a434e841b19ad131e21087fe88a7131c25f845290d718dc1818e3c85e30bc4777451580fe1454016485f99fa189a42ec63518dd1e6e21084ba8a8b15642a2424d896e187c77741c58bfe1c6435781c50e822324463887d110e18ac263813e82b317fc38c86af049a232c67f8b2b04aa1e6c0ac424d8d5e227c43f86d7049a2962400c07f050917ee0d483030bf635d23ffc6990c5103be0cd80ee8f8b358439147c3925229f448d47b38482067c182806e8f5f19c433787828f37194c44d44b59b06116c03e84b51c751c5e1a88b20880f101c4c4860f045a2f22381ce5907a51b8655b8ade8b6b2b3c2da4681887228ca339c55b17a5191e7198c5b1c6918ce18689ba84bf39cc016406f80de0b72119c25f0465182e0b38d428c0b06a46e8863703520dcc4be45fb8d322e32293c1a9131618a2292cc6f034e2c8a109c6b70fea0f9456a40d58426082c04c80d5090600b2281c583178512762828b9d0bd5113e282803c879f167c4cb41a18aae0682142cd690a86108461982e084370a7c1898dce834b036401641978aae39dc03d8cbc831b08e4351418982ce0c1c2ad8639174a005c5ca89c1012a35e4016810f02220f3c01e850109be12e20bec30313f905d60d48aa482e7198c58441238c6e2802075c07d1ba6069473b40cf882214ea050c62d0436028204bcb2b050901d668885cc80ab0c3c5ab404f853200b2021c02d1c662772017ca0f0d363492005c8b70016338438b83490e4e1294021822d02fa201c1558901071a01d4483817301e21e2c3b787831126217c027881b17fe00bc0e480ea809f08b430586470d01002e0be800b0086201c45b871706923384393822d094a013c02a807502e6025c0e481911ab2191c02188b719c21c5c1a48727094a08b43c182ab056e206c6428bff0311025e45b8ce10e2e0d2439384a500860aac0ba802f1035015602188b719c21c5c1a48727094a08b4005804f0ede20043cf809b0752278c155815702ea0bfc166881b0a4a0caa027c17d124a201c4f1871706921c7c15582b7062e03a42c080f116e6245419182f50ea6059c1c58b7c805f010c45b8ce1045a1c5c1a48727094a1e2c3ef87870f861dbc3da88070556065c53e8201009e033c01781231b29002e0be8925116e1c7c0058ce10e2e0d2439384a50aee010c116865f030e201c15589150006342c5bd890d0f161f7c04b88d7053e0c1c0fa81ef00360704637891b167e062c53e80550402) (q (ReplayFast.packedGroup 6 0x211c15883dd037d034648688d11d82157c06889030c6a14246aa40d18e1e1c3452e8681087206dc030804501a213c211ac30104690afe18089150af6243411acbb905e2108429d8caf0ac5076605289290e1a1c24060891b122a248447382ab11e60e640ec82350af624341278573067215bc23981f70b5e3b4c583809e846b076405288e7055623cc49488d10e1e030448d8921046a29bc486824f1d1215bc19d85af1da62b1a127cc9d194d08d63848915108e269c42589a110ca22ec61887851d821d020ecc0a511ce0aac479839912522174468870f0e12030448d8915124215dc11a890d1a32211c42689a7109626843bb8865117630846188d1b16221e1419d82b9057e1ebc5798e890f1e2d1412c824f1c46076446b423591ce0aac479865f04670e642ca85991cb217840168331046a081c088cac5179503461fc897c814b030448d865f014a23cc15588e706020dd439c81110b360bc2052c3650732204439c8331020e2d14068859b014a08ca068c3650e661d3c39c8811020e0e641988301060e216c4ae82071796189c31184130c85030632f8609167e198429188f30ec60f943878523018224843048b3f0cda19ac32f80d1095e0ab41578d2d1192212c2fc82c105860af40328c5d15b117e648a852d0afa317429744af8c122cfc060852311ce12bc47988e70a42182418282e50bf112be29188f30c122cfc32f8a11124219ac33680c107ca03442574181866e04b40c044af86d615dc3768847086f268469640d191e61824490838b095e03444738a1106d60c146bd82db15ce166c21b40d192021c3c48a82ad055e0e441c788510fc21e3c3c489390f061ed4601896100ca0d4442580d10f19214638c86bd0b6e1d0446488c71096221c4b0878b0f061f7c3af81ff08ea25ca257c90107220e3c1c585210e1e23cc3048719122a23442fc88e700c60ab415780ff180615f449c8c5d0d7a16dc48740ff87220e3c3b980ff0b6e12bc06840ff80c605441c8838f0ee629bc2db88510f960d4407f45f986d635ec4e8805305ba0b841818ae687cb030428b8609167e148c49087190cc219b42fc865f0fda23246968915124223cc7698bdf0b6e16e42fc8719103621ec3f688890ec624041c789390fb20f940ff817714b10f9649c881f0e3217e44b98a7507ca2a6a500ca010e81265638c89a519f21d0a4a3c74f1329148e7608609167e248433680c10cbe19ac3308523128d27ae17d88d0928f145c5ef45238556239c67a8ed305620acc4808ae1119a21a47608522916715f44f5452392020e34490871909b7245423d8d53087a251a16bc2ab11ce1ccc2918c328183182459f8661121a270c3048b3f121a248438c8661122a197c48085970e720cec50a88f3071a34b44638807022e150c29f80c10ae6032c7978c3308362d0208bc90111e60e344908d2d118e221c40388c910fa3b4c19d87190bf23d5c23988eb0c9e14ec0fd81fd022e15bc26d85af071a248469688cf0ef624544598a410d9e240c2ac88d102a231b41da89ef05fa09d427388d70c761bfa08bc10f11e60cec38c80cb1e2637ec1918f2f022e04dc15982d705e606d462189de91d7302c58988eb0add030660584a9191e03042b78cb91776041458a4a158b2e1ce419d89151422395450a88d113ba2d064818a4192423b4c37088d493bb15644ee4a15920228541c58abd1482232255ec915154723544904a418136165c48a887d148129f650c88b30add290649087190bf23b4c46a8adf118e240c44385a9083611cc2a1864f193a2d0250ac8e7122a248438c8bec93170dac6ae466192422494330891a911b2ab45098ab290bb248433189248d7717fc68986ba8d371a6c5208a0f195d1a6e5518a7d0d36217236ac6210c4e18e442d44f58556223219ac6d7093e1b6a12dc55706690006317825b0ece000458644698b1a15b2151c19d0855077e2ad801708d2077c2838501054a3954046428b842202320e5c5b31429025e04b828a803f007c0e5414f8b02053a118c3990545088e0158be081ab371c06a4173804e2af20acc6630e3e1aac38984f50daa226c4438159113226843a085b91bae0a840b98223131608c257cc71f0e262dea50ac6af14290a8e18482a2861b1ab457c4209824a082211dc30d047507ce2ac81f2851b1c6c14643358e9a0cd2299c2450a65010e2aa8042896b18dc60742859ad20a1224dc49b16bd0c3e18784b48bf718d42fd46738ce6119a0b6c30502d92c760158b1c886f0c1421b4a418ab229024e0c63913812f1e31d8bfa814700ac0514bc38d223152098c13119a12e960e082f2915732bc20f85591156283a0c1c2a7124a248448d809f0e32060c4bd4acf8e361d123d2c915125224342bd87130c8a1b447608517029e23ec479872706aa1e942488783126e2e7c46488c701f2212c45b8acf1a4d2e7e4d2825d0f1d1c9e28b857b0e4e2b0c45d88b502a20524425885713422764296854d18d62e7612e8b0c8f4b15ec1d4813506aa30fc1c5874508f62324466884b10d2349c5ed85cb08961304625414f86ae053c5614769812210f43b487a4972318ec5fa4b8d8c76005c2ad8c0c93fb0c2c31d801713f9247e4948921123e246a5c4c50708d5035606a86568e271c4c494495f84220e8c4af4b7d8ab22eb244bc36b112d02ce3ab80b296ef) (ReplayFast.packedGroup 6 0x24a2055c2fd0d6e027c1e487bf1192231c467838f0f521fcc443877b1b720ee4055805f0f0e1e0c3b287d70f1e07fc23a864e815702ac0ea82d281a3248448a870900de240405288d1008a038464288f300c2239c15782ad11ae030448d80d101fe24a4450875b0da2041c1a78351037d041e17e815107921efc1c7810710c6204c2e68db90c9220843414107934226344ba8227153503fe473890105fa0544331813505ee332468f88bb116a23041c887a913421dec4f28975077209f449c40d191a2240448a8151122a3b4c76089f080c3197c248866f052624a2022c0a511a201bc48080e111ae0bf448a815101822484486804511ce321403180d100c2127c25284a30ee90346116822f13ce36e2030c0d10da2245448086eb055e1c3c0df857d00c1034648a89010dd624a447982af0e1e197c4928ebf0cce19942bb806181fe0342022c06f0182246c32f804510ba1d6c1198928808b1b44052890d11a201bc48080e111ae0bf448a81510e1e03044908045079234b411788c9118e2334467884b116e21a43bd85d3076e09dc03088b3037d01862bd8bf115650116060891b05ae06ac15b80a5121a038446b806f12022454468870f0e12248432f838b071a23cc0308929033a01141fa8011120618d4310406194222744083895c808b0e441c7838d05fa0544387857b08da018402287af0f2a1e3c0bc85b71d8d0b5e060891b014a2344037890101c2235c17e891502a21c344908ed3064e18d4481801105ae0f74358892887bb24041c688f3071624741b442d7879234b419d88c91b120b820cec6710cde15ec16b40e1814a234403789010e1e1c24060891b122a248432f80e110ba19c43378637033a2434375857b11ce06a431483f505af14ac42389a71096268443288bb184208a62498d2c833b030448d80e110ba197c51580c11236038442e82290c6e01bc0e48901014a234438789210cbe239c09a82ad055e0be4514819d034e0b5c01684210c410b5e33786710cc62454468815101d21ebc3c5875f0fd20f746e28f6901b2205c7ae885701123b042a6422991e60aac43588e681c3029403780c11236197c49480e1045223cc15588e7035235a46e889711cf230ca114c9011142225c3ad86370452131c149ce55144508a646888e705f218dc0d38b230e72395421082930fde268455e40e1818224a40378901122a029446881510e1e246c32f890d01c2239c15582f900c623cc1148187034e292475f87390da20cec72a82d309221fdc4f189b1102a25846dc81be8453239c48688d1120224541148ec10ee508a62bb8a291d7d0386052890d018224a40378901122a23440a8870f1236197c0d48ed301c223cc1c68ae10696374446488cf00b20cec619884b0ef60ed4248852d045215f416b81bf0da21d6a1b4c89706d60b7416d8053030102961b480a5121a01bc060891b0cbe32bc42e875b125222845cc89cf1e610da648a85b30e1e24841318902857f295c388426395fe2352119c65d05ae23ca068c9290e1e245432f82ab01a21b4469681bf1192212c4b040d191e61d6c1318ebe814b026c05280d111ce0304760806f0e120f944948ec101361c3c48d89150cbe215c2a6804b046628441b48577057e34fa119c04b0112245411989291d82148404d89011236197c479838d085e0c1438882bf119e354c3bd83fd0da21d6c16b43fd9252240448d8925037e30bc5288229045e157400e880f07690da642b854b0982212c508865d0aee1d6c295871d0da20f7c24d40d181823b0403789010e1e1c2448a8921125e034441f888f03b208cc34183691cc22324467884b10ae1dec2a584c109f2112c38e852f0b920af46dc4369855e0afc7608709122a285c1b4885707cb23247304369855e0ab4387854b0ed2153215fc70f0e12219c43188571342276469e82348467127c25284a310b234fa0ecc6670cca1e0a068cec100de240448a892f055e0ab43878709018224843af80d1069e08a40ec881304660e440a483b484671e840488cf915fa30b20ecc9a113b22e7a068c2ab11e624a438489150cbe03440df849f094a0ff45098d3e837f009444a868281a31b4415b8ec1122a3afc5548577037d0296760806f12021c2448a8921029e1ebc05283530e4d0296473857b0e122484182823316061af45cf406f8182246c49080a501a20764479806f1252243448a857b0556239c18482b301361c3c3868709109e08cc42a886519d6308411ac70f0e123b045ce854c80df23cc15588e706120dd44828aa50e22068c03784810b363d5a0ecc0d1121a029406089151242197c76081d9125215ec18488d504671c3c38687091192231c42588b7109e14b468d82c111cd0766384891b06ca1ccc39c874f0aee166c49287111552239c0dfc617089228d2068c0d10182246c05281bf11e60aac18488e7188e01f444941bf81a2029448a865f08b6239c15682af0b662af446488c710ae22dc0df8dc1125106fe060891b122a248432f885d15f232bc3d7890308621d7a068c0a50182246c32f85970b2a08cc4798e430556239a052c70f0e1a1c24060891b12420294494885d03b20c040688577037e243442788c7088d06fe1808bb90b2a0bc2068c9290cbe0afc180870d0e12181446b8019046a243458c80d105e2261407483691afe1bb43d788f300e6)))) (q (q (ReplayFast.packedGroup 6 0x197c02081a50bfe09bc1e5822d1dce0a4c04a422d924201042ff850501290696098890d04de01043a98abb042e248432f85f10912141459f8ed306261d4c2f885051a76142c55d88d107ae0a5c06b413184de01043a98521026208b40d285f10a0a34ec1ea83090bdd0696098865f00821d4c116873b167e14841378167042e23cc0d2839f1a760f146a785050c6a2d0a0d2c1650a4206944738a3305e2294450d41a5924217fc0b388d10ea61cec494852100160d243d3833f0bd62adc46b851703490cfe0b388d102ca050c3a9850d0a16240c0168bd5053a1d7446b422d808216444948b3f0262010432f8353120624842ff8577070a0cfc1c386a90dd2289443d89a7045a0e64479800b0b1e164c17888e6845b1d4c2c383d311a20c0411643878ea6229c47e43858ea6142c28285e51a760f5c14e83ba867f1d4c38286fb052e0cfc3674353967e01043a9865f0a1a18d423f8705052e1b3c32f833f8b260e12193c01b172600b216bcd5700360a546a741a580c60bec27a41318a4209bc02087530cbe0c9c282833f05ae286c2f88b3f133604c41e589b312ce069479984dd09750cfe32f8041064e0cfc0898ed3070a0d4c66a8b3e870b1d4c5cd829d0b1e00b21a9c5170c6a240c512887b0b1e39644c288f306831594473433f8bfe2482193c921062717fc04ac3130a2e0252189c26f00821d4c4868313064e0dd45198985167e167c21085f102be150c789856e864f243418988f30082239c19385a1044d0c9e473890d062623cc32f8041064e241c11343279a8a3ab2189c26f00821d4c72c83610b3e354410b42279da6010459f89290d36002c1138902812b148413780410cbe025447383751466261459f858f05af1d4c2f88a1b07962b5a04ac26f008202544798e5905ae163c10b42d78a161d4c0b3858f0be1025615b833b1a7609bc02087531242197c18b82ab00ce211c3f782d7167e0c4c4688167061234ac67d829d007a0e1c04a879102810c4e4dc8c3d0c6e235a16bc52106761d4c4d9850b0b4a17c42f58167156e234461e88d684df01043a9865f04de2bac59f426f80821d4c32f8a4d12520b5c31a86370626235c769890300820e7c14b858711a2004449085ff0b5e1d4c32f8a251b1e0cfc1de887b121a139c044858d04de085c17988f30602002c473431391ee010216bc9210d6e197c0208753023e34ec49089290bfe170401e82970b0e1c142868a330baa240c473821711e6002c113c87b1449047e28284e30df5035e3a9873b125223cc478892101ae0e2c69d850500ae17c41788143078a239c5cd800b0c6e18d43d3887b118e3bac54d88d712061d2c64981b905f60044525811f00b6089a06bc75301ae15c4138803d091e057c1eb85f10df20fba138c7530a0a137402b831481af1d4c138815f01ae115a138c753007a141402b802d1bb6229c1c2856c842f01043a989210cbe0e644a38b3f125219c43378ed305ae09c4744833101ba085c016829d04060e7401e84e3052713742b64217842e239c4a3892907520a4c49042d7842e239c4a389290752248472c82938246235c46882fb0da2294448185ff08720044512887b1102220c4f188330faa32941fa8627030e34d44a98cce82471d4c091426f852e09bc380426b852e09ac380421787321d4c180835f143a0f4c0d581a3052e085c676427d8b1e164c69b827c8523014c024811884fb1d4c5cd87050ee20a4213bc5050b7e17c2138c0e3066508ce2c88a10845f143456b422d94e2239a0ebc3f103ad08962d7856e83ab24545598900837f294451e8e9a833b16740164107882602b40b0831281ff18dc58b40e18c6e353c37e827104d60cc2060cd6b0c46189c0718bcb0ad218e41f68f37007902ae19d833d1076239a022c799127620f443c404192420104022890d00c317fc38c811b1192111a022c061008a24a2052c2550cb101d620c862080c3018432f807506ca288a03ac59711e60184060891b122a248432f8a4d0e9e1ce4492837513663214210853b00ea23444ee8ec9120501d604d8b990ac50186060892100820114769891511aa233443488c7100e232443e85ff1252246c32f85b300c223cc450875b195e01be512890280c324a42cb8901071a24a448d8719122a197c39c873106761d6c19183210da232bc0fd82251206018424f84e9037e03c469740619a0a1bbc25281be808b2174060891b0cbe32bc22e40418182248403780a511a2038446b8045015603fc480891502a21c2448d8041071a0e3c1c888f3112e0184494867100ea041c43288b71a362fc41ab8a00820f05446334075918e233445b886917e21732020c2b70a42240417e891502a21c2448d810711e6225c03089290cc619c468f83570f0e1e0c012879d132a211446488cd0f5221a4020801100e9041e48a81511a5a233446788690ef6174c08340ff814a2344037890101c2235c06089151242129407f88f3071a041c21b8812820f0bf40a88db9195631ec1d98341037d03fe060891b014a1294055804511a201bc48080e111ae0bf43878709122a248444b89290ce21c842c08783120205441e487bf071e034649b878e8157030448d804501c2235c0378901122a029446881510e1a1c24490865f11ce321415682af11e60184068857701fe02ac2d7824f0add03fe19d83530e72) (ReplayFast.packedGroup 6 0x2a4c2928de700b22e6449686250cbe27140c38f690342248449288e71d8217fc3558719169e232446387f310ae221c325847317b20b3c216870f0a95068604180ab0a4a379c31c841f125a32745cc865f1526248449288e711a224542ff86ab05f2240440888f111aa0f0c2b940ab810602ac0d08de7193a18e420f8b990d4e12b42b941a18c7206845d641798aee16340bc41a18aee15540bcc921124a24a47608b66815718e420f892c810718e45be403b8cbe010401d866110ba24a4055890d0b421ce404184c912020a9c49087190b422a4c4818a27087221fc3fa88cb071a2d3c47985af1caa0dbc2b6856f08fa1204071832d17962e1401e40838cbe010401d866110ba24a4055890d1242168439c833b09922404153892511ae0a0c32f87190b422a4c4818643144e10e40d0888310fe1fd4468877b11960e3c1c880830772275c3c7814b03b1036e21e875e8157197c020803b0cc221744948921124a02ac332817911d223cc2c884c91202036c39c41798cbe010401d866110ba24a449089250a2e02ac26489010e321b2435585ff0cca164439c80db11e63954119836d11ce04a44818bab08720d1c048cadb10f61fd44de80910b7a269c1c782ad055e272c1fc893a8253107428384bb09021b5419c80e3179600f45f487aa81b71c6435585ff0a2e171457088c9118e232c43e811b110e159444f8bab05660ac447389031866107428384bb14b20ba464c8473000e1db432788450f9a07ec27b8bf3037902ae01d80ab0cc22174494804101b604a2098c765108504a6280859111e6197c39c8e55083a11f453b40db924217fc01d82a7008202ac280851710ba24a4330865f01b613244808ae1118e15944738cb9083a047e23e84ba81b700ec42e8131125102ae01d866110ba24a449280410cbe02aa068c5910ad902ae48184bd0072145c29089210bfe1aac5d5843910fe2ba446585af0122164404d84c90e7215844808e7d15c217b447984ff1ca9024635585ff08722ba45d58881103a153c094887f11961c6455f804b09922c3462f890081070bf417d890119ca239a01fc0ab14c500ee0208229007e00ec486869b120616bc4908ed3115e027a01dc5170cbe010404a803b04522a2c494803f0b5e248433786710e2624047698bdf0526027c46488c710ae22dc4438bb31b52240c3d7850d0c6a1f1c41a80d10122176c23f8705023e020a068c5ff14b232641748179037a094c53a4091813e232442b8bb3120618d4286890104de1f7447981c9013e232442b8bb31206240446388b71b521fcc28b8bdf0cde19c4339846f083a006404d8091087a085c4738135198e0ab427e82af18ca0b4a048c09f118e22dc6d487af0f42232442b851717be154c3fa804b0722024201fc9210cbe010404a803b04522a2c494866f0ce21c4c4808ed3047a09bc068803f12190346479869b120610e40ff80da807f24a433786710e2617fc149806f0e2624a446b826f11e619bc33885ff0cbe143431a80d1085a10f421f867302fe104c08d81d31a5a231c45b8da918a60bdc3b282af007e30e447341d391e624a4338838f07221e3c3d781d305ef05bc7aa40d18e2624a4338866f0526277c0db80d10fe90a4e43f887d119634cc0bf40d187220e3c28b89290ce21c4c2ff81d301a21eba0e9c39112521c4c2c283571b5231cc45e85bb111615b405281d284df17fc57088c9118e21f445b8a2512061a6c486811b1b520acc15887af05d21d7a11ec65f1252240411e88f30c6e2c5c7aa83ef0ad908f631b8ae1118e002c57d88e681b717fc31587f510f60e2c443833101b615b20ffc8f30bfe18ac3fa887b10fe21f41c78391110e232c699817f127215b42b7890d0fb211cc082864f03fe05bc5e58481147e2b12116ca2b0a1a18d454c422980822cfc01d8a8c844f15ac48141a58b8217ba06bc0fb0b1100ee0208591008216340208921012a035c59f8ed3034a178c2f3803b1206248404a890101ae12f449486710cde24340bf887d1da6289a01dc9211da624a43378671012a2cfc02080d70a0a12f42bb89010d3618d4486821902fe212c2c788fd044e239c09a828f07160e4466d803b137629c4468403b8e3212f401d89010cbe235c17b823d0f1e1bfc28b87af09c201946d28466844f15dc0d586251e8a0fd402c85170a61085e1828a36834b17fc494866f0ce2141425e803b0aee240432f858d121a08640bf887d144a240c31a8b9b0c6a15dc47e8d31047a0e2c1478a3d026905fe45d88c90451035e06b817f026224a44868577012a240402089210b1e23f40d28cc91a361f4c473833b11e606ac4748f4505b614d45f241a5812a24044908929034a16ec2de88bb1096085c7698218842f23a45f280e3007a0924101878f011a1ebc6b98a8111cd069649488fb11e623a45f280e3007a080c046833b1da631ca0bfc0410b222cfa098c5910081035e2c68040812b04c448680410b1a04c4486826f00821d4c32f8abb11a2085c0d28095073e34ec1df83c50a0a2a1c7738b3f0d5213743cd80d6812b01043a9865f149a02544908041034a057c2ff8131121a09bc3a98abb042e23cc0bf803d052e0f4c113830111cd05fe04a892100822cfc0d2815f0bfe04c4486826f0ea62aec10b88f30076089c47383011dda05ac6bf817f034616ac17940959242)) (q (ReplayFast.packedGroup 6 0xcca05ec59712b6052c3ad40bb8b9a327c2c540b7831a165c06780b7016a00346d786870e720f141bf8b15046e090417785430a76158c05d80bd12b21b940fa8f1e831b02d414240cf8b2e02dc067814b8d0e1ce472a8119890a15cc085c39f01c63932067c0b5123602dc06789e11429033e06e8ea30a8614ec03d8562816f165c05b80b50eb6033c5048731078a250a067c00d16e102de05a875b12b6240c492891b124224547608ae4816b02d412d80b5019e02dc34b8d44819f1d342d08555021502de05a80b7191e359c2d0800d0ae6181c6a281050d3e0dfa05bc0b50b42150c2d08607161e351205ac5a1023215540068a93153e14ec20880b511e63cc448088e705561c6c19e838d016e01ec03880170616010c0e082a51a9502de473805911a2327417c82cd0fde26841128744816b16842aa853b0822106c54f8a931caa1ce4067837d00e207841e1818d048608fc28085bf0ada17b40eb80b7016a11bc6ea863e819f14ec20d80cf193a078208cc00d1202168408c88f3071a239c19e871b124a240c0a588c9118e201c79780cb0ade16bc5bb414b924a1abc57041198b42046415f818e8233249448185a1123604642ab8bef0a7601ec1fa84590d5e380432f803b0e72308c17041198b42052c0d78739165e046215fc557057d063e45085a10296325c39c818f079303744e2418d8e72063404643c5821e041411cc543191e15ca0d7c95b0b42052c0d78168823308e401584b70a8632740408118847300b411c8337011a32740738e3486fb256c4ee872b1cad0dee55888d685df323c32d42e19caa12141e28d7700e10afe29d84610842186472b410b8a1a2a5c2fa810b0c0d078672a83c317ee1ce2067cc9d03c2043c1b68081019d07860b48cd9004e033a0d7cc1501ba323c746856e831f15bc7518e8c8297168472a83c912de30a463c8572828b05140a54117822e14fa09ccded13c21ce208bcf5711d614ea073c4871b350036073890102720784006833b06d630cc39783f10e5a06bc61981e10e5e045c468836b11e60df41bd833b031e010c48a418f871a1c6c0c7411780fa045a0d7c1e1035e12147ab83c4835f23cc1c6871b122a27cc467877b18da2344544807d0a86323c3cb400d82720afc17785a10e7205a464b86950d2601fc17082dd060606bc0068e3485df1d6c0f042bf8d0e288a09cc59702720afc03e898b1aba265c4798c331236045c547840a857f04e448088d1057e0bbc1bd837d0086240409c88d1057e0bbc1f8891b06d623cc205c90312020a9c57088c910fa0fb21fecc8f1ead0fc6619836b0d4210841f7c85f0a850bbe1f78bbd12360a9c492803b12420fc4479838d15c2230c46482ef11ad0fc648d82a712421c6449283f111ae2a0c46183f991360e2c44385ad1af50fc618183f105b90fbe1538925007620ec54988d712062ac444e87d1145e061c4008e5c857f2a3c09cc13900fa357415f8c33022e0a16142890285df21c45698dd0827304e446889151202039c177836b11e60cec1538c6d102626842d9874685df37b409cc8d1122a248448080e70e3204e419d836b11e60e340c7c77f18d904e61778139123611243688915120223440a889210e721a7c4f080e900fe0b8416e830311ae06bc573816f1d82063c70f88f2831f10bc46488cb119a215c0c78869193e17443c18c4b0ed616c2177c90302720a1648d8a41122904e634b8d6919720a1439c802900560b645db411788361512073c90101ce0afc46882fd11ae0d2c0d4883b00fe2ed461940e7920204e408b88d705fa2344544807d1aba15641208c331646039a08bc13912360bd41778b2307de01fc021802d07f21d6c34e85a90e722fac242811687f31cd44b7836b1ead0fbe16e8543083630ca0e6c481001d04e648d890105ea165c09c807f00fa234417e88d707de2a3c49283f111e63d5c1c6847315de24840e6816887e301fc2cb836b11a608cc39a83bb005a12b420a8e8d0ad90fbe03e85970ac613946478f570ae6234c3518a108273165c481891b05ea0b7429f85431866323c25b85730ada1cc409c85db05da245432a8a4087db3b4c56f43cf82ce155c1e743e58c163524695414b829630421e4c3c5193a15cc2b784a91d190f1629f85430bb612a42b643c38d4a00b4591853f021e1ce21dfcb8b1c110ef62c788fd130a0a74345845107b507be0f681ef0c76006a1ddce67001d0b8e3cb8f5705c50e7e06e8e8b17622f2a1c3c67f032618421c2c125126a2a421a9cba1067f082c2eb87710ad2246214cc48b0ee1091e14c83610416091a196cf75007a17042b64313891605cc0e942f795f2160456042cf992a1952162c65515e23252149c4eb0d662b2c4eb426f8f6223fa11ec5f70d5e2f72114c42710de22dc40d88530e4a049457c851d004a0b14415840b0c2907fe43788b716a50586507816106c61bc20ecc0170c7214042ad8b9509be2dba0e9c8fd1e1507461b08363197906e6242856c82f30de405640a98156107c490803b124a234446b86ab05f6074c0bc84c9122a3b040e288d51d8e368c46481b7037207443d4887d05d2022c054417982f2150a0e9c0ab11ae00ec4908059034213240bc8c588343249435588d1122a3b040e288d51d8e368c46481b70372029e0e887a910fa029c174808a8157107c66286390156) (q (ReplayFast.packedGroup 6 0x20ec1d883b311a230cc49b8491028903ce0028139000a02043648921001a240449282a70bfe1c6401d890d0c121c7c04888c9118e232c467884b0236221c44f877b027e2ac446b8b4711ce145c22485c5126e26044e58aad0a5e234424b805900ca0b042ad89bb0b12050c14083b881af1a3431c8b37149d03466738cca819f2c2c31c8116812316442d3827f0716033c50881e906da3954283841d023e04a2024c507083a2c92011c12b16c1001604084490b8a0034002818f12022494486891b11e6145c6468ae11192231c465887d113e008c46b82830db60cd42fb82e91926326440d84f7056604c2011c92515c2232c44f88c910fa21c4463891b089207242fb89f505d2007c64c881b0aca0ac4159875f0eda1f0441f87cd032a06f44c3827b140500160028081124a246c64680490046232446388cb119e21c443e889f0ef617dc4fc89f5085a06d404888e71236240400682f505f2331c46888d7002e077c15283f50706183c32f865a812321f448088e70bee326449289f5036a27e42168871129a215c3f9800d121a191422485c5012203443848c1303ea06bc13a828311ae02f4185801703be07b41fa8f18817b243428b80bc81a321f42fb8c9901220ba44fa8871129a145c418818d02360e4415787610f9206f4141813c81230e3c13d8ce90dae19dc0d7402391ce00344868517123624944808005010217dc01182f505f2331c46888d70ab6005c0638091097a16ec64c843f11d200f444089d5103a1442048c081000a0bd42ad8017018e035c663859108921714006809110f627e44fa842d036a077c1c180d1182a16fc4a18c6281233504322886f13c6024438480f281af164412480d711b903ce4a682f5006a1e3c0fa87cd107e00841a8806509ee0b440c3818b037a27d443e889d0db609d41d781ed0e92070c06bc5af1e95024662f818c804717dc28b80230b7610fc57440238c8a071c38484490b8a1c7c107881510f6226c4fa8023071e09ec6898ce9069e06ba011c7091a8211242e2878f00461d241c58b8301ae21dc3fc8c13081e2ac436b80910ecd035e3c7883f0bee164422485c5129a07d401080e909ee250c01686db0a0e121425d828307ea1d9c0b8861280471e3c384873d01e6035c0eb8023109a258c0fa40f3982626a4079420f8bee350443789a713c6253460981f504f606bc44e887d05d2083c20486750c1d083e2c48c41037506be19a81ae83eb24e43c78955081e10246fc41c78bee350428b8c5f13ae1e3c3c9818d10f6226c17480b70fd6211c3f78c1303ad063649c881f0f2617dc28b886f1062206c30e80b708021ee4307849908f104f636d8335038d0126002836b0b2208cc0b4869501ba04f409683be800b0014478800d177a0a9c480803b12422494486891b11e60e3457088c304262324465887d0236005405782b10566255a002c049001a1714040803b08922ef44808921124a2434153891b11ce1c6418681c50a2e001446488c7119621c40c6889f14fe210c62740059242145c49282a70e3207146a08c5f127200d43c9881f0f9a063443d80af0ece00144a28888831b21bc40d88c5080202da048c3ab1a29012600689010076248449282a712361c6404888d70466164402440918e32230c1fc8de280932cbc0248891031a061c4c3886d134202445a7418d86d60632024c36b04860124111418d9a1a012616d83110091035e41f818c81030034040890101ae249435789030d1a243428b8439027207a40c788a911e60cec1a38adb0c860e3457085bd03922c9c46488c710fa201c67886310642094c3b341e190de269c40d820f1311035e006890d1206145c48d8c19124a171438f86af15be380c43d86770cea269c55680d70a5d075e2078c1e835f332c36d418f8e3623ca0c6c40f09ee304436e414b92860b3a09ec59101a212142468e55005a3d5406e8cd882731a34189859103d20cb42428e5481032484040892512061ab448088f315c2254446440918b5e0342040c9251206003448689210e32145c1a386ad0272239c48080810bfe289c21c8090819f271439680ce827302044818921087202d449f87f4817b28c446840b5879208ca040c00d1202246c01d892112062ef4492890d18ae1c6452d82a70526145c39b8a7b10ea21bc53685bd01f626c444d8c1e809301240298b1a801b020405a80bd001a1a347508caf0eb5003604080bd001a240405a803b12423b4c2ff813911e60e3456a8c8508e614947ab8de68273020405e80b511420bac3ad40bd801a240405e80b5010204e4750875b0d1a165c64b8b1f07de1064479838d0e36239c19e868d1206245421c8b7513e6037c46888c70112201c6428f2f0c6e12d40658b1700f63d7205ec0b5017a04e648180b51da60b9c49041338fae1e0a08bc1870c5902ee0658224816f0ab41e84081801a239c480808111e60cf41c6871b016a245405b8ec1190a10bc5f688c711a2201c79780cb0ab2165c08b85730ade122c2e1813d026624c2040c0b5017a02dc0a588cf0ef6233443480b51d82245400688e71202148438f85970272234417c815101020e2c5d487170175052e4908719016a3b043a2838b010102ee1a780ba827315644ee853f1caa01ec09c4081817a165c006814b1caa0dbc20d89dd0a8632740408a7c8297165c09c80cf81ba) (ReplayFast.packedGroup 6 0x23cc38d85d90e8208f447388c91196233415982b1012621c4425887d113e21a43b288d1178a36dc00f814d0f0d000e49280051206000c486808f122a3b045e0414b82be0e841ec4149938600120a2c77107ad050e44386be821f045c79840ab827202aa083c107021d030600283991022037409586c9138a3afc524859b0ace069c70a82070181043e346810f028a00143468c9713660ddc1bc84850296318c28982ed1745008661085cb0b9a25d40108ca0821f1a34002810f1492166c09f4107800a270431c8017162e1884083841311c1038e00288110256037407189c51d7e29242b48203040e00f45e58441171d04f608b8005060e050c31c862d034e292409e41438d1a0014526801b0286325c0a2ca490b3a166c0cc8f3508461954631851309c6376c2ba4143800a26cc1bb83cd04da1214133879703d904fe19f848b02e504f60bc8c9682731a340028b99000504c6002837500fe165c0b4412b800a0e6467741298b720e5a08fcba3124615ba08bc10f000a16742cd8943005a082c1a9410f800a0d9439c8169182a122c328877119dd03ce258800481af0ff429f404f800a0c1c28085071a76013a050caa90d7e16bc4ce408f92160012036c5910ffe0012020c0050ea216846f58539149a13246698245112226cc7ab8cb0807f26dc326400d807630aa003cbb307be2092002c041007e00140068007011e028478f808f0d0e18dc58b88a90c5a18845288797034e104c25a848b0b3a3b5439c806d129e033e06985c281431a1c25580a10c6a22c42428f3519722f3c0ce4007808200fc0068901121a246c04788f30e360e3400388e70556033c56785f70a31033e0028ec0800f00fc020808f11e6246c48086d1000a00342fb8ec1019e12441c68acf119a21a4464871b121a245408d851708f613bc49b82b3056210f4003884509f2285c2e88151159e232442b871b121a245408d851708f6153415982b10ed1033e01f8041011e23cc0028901071a2b3c46688690d0e30cc65c85770b3a075401688d1060a0b6c3d9848d0f2d023e343810b011e166c08c408f99ba39541998337074a082c01e802d0916167460a406d816a06742b74041800a0034020890100da23cc1c689210e32243476985ff1a5a232446388cd110e21a432681fd03f2023c760884b071a243448a87ed0566136c062c579169501b64908719000a0034020890d122a01b430480c511ce3b4c2ff8ec100c2235428b88c9118e098c49b884b10ae221c2a5864b087a260405b8aad107215e423b40c5924200fc002800d0082243448a890100da1a5c3048a110aee16742cd8217005a23441b481ab1a1a24741ee8ed300b223a42ff8ad51d821a0425e8981111901b64908005001a2434036808f8e1e0182036ced312362ef44908005001a0104486804b8e322454760806114ca235449b804b1192231c4258857110e2f1427682a10c9610f40bd8b64807f00143ad808f00da00fc002875b011e1a343988993022612ac0068f31018a0dfa05ac59b0371023e48d85f7191a00344868925000a2454480803f0eb63b0428b8ae9099610f421f88e7125e17640e588f310e2212c4a68bc50f0e02dc11e80b51172033c46588cd119e227c434877b011e0e441c781f4811f249448d800d121a24040e5887d13ea06d442b8c2d0112239c4fd890301ae234404782f5198e0bcc46b88e9002e122c5d182a50b3a30da047c1cb10ae30b428b884b178a21c44a6887d0bee03cc0a48a17011e0edc36983e681e730440dd83b70db6172462040d79956252a067cd4111ba07d205ac71b016a23ca062c2410f5902d6523814b0b3a06c201fc0050eb600344808925121a02d449085ff0e3200ec48a8ec111aa2b2428b80c5118e240c479803f068102d6002800d016a2402065c81f11fd02d648d89210bfe00ec49289151d82235476381831b461cdc46388cd02ee0a0443480b4818b1824728865d0aee28d447340b58e32243448a8ec10a2e27a46a9881b00963172036c9271ca100160028b35000a0034486890100da23cc4908ed30b2200ec54788e7055617fc1c687190236145c40488891c223b5c32585af019611cc2b840ad890212ea048c5c10e150206071827280db359c002403f92421c6401d86af016a235c558889b1132221c4d082a115e62b840fb838b1af623ca002c0050102003406782f50122035c3468901124a2434479818f071a1abc3a188c91196233c3f9889f0ef603cc79888e70c7200fc58b862d0c4223440d384130ab6005c05688e100da0312079c68d05ea02d446b82fd0506234436d871109ce00a42d2841d02d232445f184bb06760b6424183b511c2050c06140d7801a2404492890d0076248415388f30a2e2b8446388cb113e035c47385ff0ac9035e1bd80b58c720d2c0d4883b021e22944e285268123033c002808101221a3406b823311ae331c4734091819e0bd40028081120200ec49082a70d9202d447382f9198e234446b855b002e18e46bc8e550e3202440f488c7138a221c06e8d65054102d61b582db016a0602067c0050102240449280f311e6063c08b86af15c223243f9868d11e616440f48049067630cc47380cf1e61045e48088f3071a00344868517124a00ec49082a719fe232446388cb119e221c44f877b0bfe0a8455885650236235c473831d06e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9960028abe84c70014705425f800a37f212dc0051b5109160028ada847f0014521423d800a2caa08ec005023908de0028cb284670014699422b800a214a111c005068d084e00289ec841f001460e4207800a24da0fac00513b507b600283e883d300143f141e1800a1fb20efc0050fd5076e002881a83af001459d41d5800a27ca0e5c0051419071e0028740837b00143a141bb80061d5a0dcc005064506c6002874a834300143a2419d80061d520ccc0030eb106560018928831f0014192418d800a0c820c1c00307010606001838882f700143264179800a192a0bac0050e51040608085f7024a2c1457c85770f1625543ef81730b5e16dc2dc856d127211cc56a897904b209a44444173800a027c76388c71702194a076c0050bee0aac0058349134621ec46384c31a0e29640478ceb03161d9a02dc003000a17dc473892911e60aac005834910f6231c683808f19d61e4c01a89390f3a1f7c02d81730e4a244c26188bb116a0fdc3f68805121203b41954173800a0d24155867f025e2be42c088b514d60b2c40280ed0551016e00180051252239c479834902e604bc3928913098622ec02d819310e20ffa097c67f025d05ce00283490556160402f8a6a82631634234811f090a04c209cc75302710536036814d053215ca0b4c38b029b04640368e590665052603685e1023316543448118828b01b474441438b5e15d209ec5770c1504e6773839d0a1604c61088b388257001433f87250456184208bc75308760f3c72c41158ea6393437d86fd0a0a2cb2087c5af1abd0436002851d0a3e16343b08d5f190e26fa085c99b0c160f947198d3b0d160a7452a41078df603ee63e865481e704542ee856e8133026401e40e981f603f416940af82ca0052027c7530612059c2ab8cfb04ee031c01e404d81fa184412b822b0fe1004e00180131e1d01060028aaa8027010400983a9121a239c48d8003000a17dc49489150af63b0428b80f9126e23943a2825d072e16d469e40418006240400989151252239c486857b199222d44d087a5154500960018005122a24a47608726803f000c0028929098a1852009c91b0bee243447380131206315c020801f0a2e001467b401f80061b442e289290a2e00142fb804f0c7a02ac3f589ed003e20bc43d858310da19fc02e899f1312062c01240418bee2434020870f05760af44d64041800617dc486870f009e21ec4cf882f055623cc49486d1009a26ac536852f135a235c32f803b0cfe19f44258187101a24041cc89d3008101360018005055e0ab438785f7121a24a42e2806505860b042a48ad90b0622ec429802480272434473891b009a02bc28b8003000a17dc47389290fd621b41c38003000a24a448685f70fd6211c28187ef116a21b440d887b0f9e112447386d10026007c296857701d204d439f872481d30bd42fb860b11a20bec46b863b1aae2bb414f865f0d5218445a88db68027000c2fb892900ca018c02e82c912aa184c3c087e70ffa14a462e801319920bfc5d381b70512076a057c003000a0ae415e82bb055e0ab438785f7121a24a44d680af18ba19fc26283e6815f000c002870f057a02bc494404d921a239c026891a81c7160c57140c1800a0d6c2c2806514d502d61ac8193098502be588858514cd02ae1ad858500ca1eea026c003000a145c2fb8929126e013442a887b118e34f4047878f0156046c3f588bb10da214c5888acd0f0502ae28b85f7055a0abc621893b0a9e1c8c2008b0d032221cc4e5408f800a1b0c46d404d800a21bc4d388b7009a206c4298b11055e3174212852e804b00943c188450ebe13ec1fd8433089901b606e8b870215013e00281e080831d4c14f8307029607bc72681c3089e3b9a00fc00519bd00561b18144800b1c4c001c005003e132400f806d003e000c0a480408007000c047801e8007005448d890d11ce2ef4492800311ae248456e886d110a1c64153897b03ee145c00188d715ba21b4033812b11e5007e00a80ab124200ec00f804f000a2a940d5890500b20c041ba800311ae249452487391d821a84763825f1b46073c0d040ab803e013c002896b1549007e00f89210076013c48a8003124a2b2448180e31e61013e48d8915124a00140278aa5030e02ac01d8921177a2a746ef40ab809e000c0028aa515ce04ac479871b030e241448d89250d5e01640028375122a16cc3a088c910e2212c098890d130e2a14553404f91ce246c48a800311ae249400f86e31241007e08780038006005652980048007007c49085ff000a000c0ba88e7003e0a9c00a890d0a2e132476080c10bd1007e00180150d1a001441b8107027900560018139124202ac48189251756361402089148007000c490803b009e246c29089250082245476089fb1bbe1cdc0e288c712fe050a001c04f124a1abc48d81c9000a0ea40018539122a3b0407988f30e361d0446488cb10e221f444f8db7015e197c4a1801501d217dc00f8b4d0c1d02be2cb80050e7226cc24280b5083612ec26a8c62809f2494357891b0bee243428b811700762484025890d1236249435781170076380c48189210e32145c00283070bee07243a8804f021a23cc2c8806d19e6239c155856504ca00fc42a887b087e07f40fd80bd0ece02ba08bc90d0a2e2494357891b0bee0014001808f122a3b045748117087a) (ReplayFast.packedGroup 6 0x32941fa85430c4e327442d80910add013e2c6814d002a1a6c00e875300ae1634040803d052e02bc02783990ea6283c046850b084209ac46c8542811b396401682030119015e2c685050b7e015c2b68a0f08fa09c2070c557157628e429f85c10b9e01c200ac29f02461d4c72c80e1141e059413b8014824b0a7c31b81230b1a1a6c18380f702ce059419340f78ea609dc69d83d8818b1a1408a4025804a2432022c08f01ee0114642819511ce2454486857b0252243448a81950af60ea40628915032a15ec47986090276231c46688b70e0e21a46dd88ed06760d64092413b828623ca022c0f7032a2454486857b008a04a6480813500063b4c7608ac6808b243448a81950af6239c04783a9008a0c5c00380c59242025476985ff1b76087c45e88b5111626840bd82cf013e095409440078d0a24540ca857b0c123b0428b813b119223340f6884b10ae21a415682af1a4e03140034045922a06542bd88e7011e18dc4798a7905560d2400589ff117622f414988c7030e222c02e8ceb059e287c4908ed30bfe34b410783930089049636886451ab2127c2e585af0249050e342813b8732026403686a90bc2071c2428142813301b413086570caa0b14745821109160d8c04c412580da15d4245813a81ef023c0ca88e7122a049464288f302d224040cc80f70de61b1436388e900da09840674169811e239c0928c8511e6245476080d512423b4c46a85ff119205a411340d58d0a035465788c91206215c43e8cbb029a1aa42cc82c481ab1a140e380d50341049648a819501f624040cc8107820e03de490803b01ee2352083c6851732041a07dc915032a03ec18b8ec1024a248404a8ed311aa17fc46388b716b206443eb817283232be446f819081f70a7c31b8915032a23cc00588c711aa2c0c49086a90d0a1bfc5cc80fa8327166401641698c6a05a206ac27b07161aa457880d5035a2edc1b18332820f18dc34281530c46041c58b80750842069c726802d1ed2034a0c8cb590f0505a65028a511916283a06cc399060e18dc0b08b1700ea23840388f5d0c42036421084b4824b18dc3428153162e01d421084b501b21782011cd2d013e008c52c4117916a05d2089caa1014103de51d8b5a816b0434479408f84d2023c0ca891b11ce240409a86d101ee02d44798021021a004a087c50d0c76005c5c881f309be092a086c58d020102d60ca8135120200842e288e71236004c290803b12423b4c10680b5098617cc4bb83210316205443d88c70d760492080c08100da3c2c5bc40f78556002c1c68815118e2b3c68181bd01ee010426782510322064c58440cd8732059c1e7830915a1025e00981170b1a020414f8399060e0f4c066832f012e07ba066c0810386070401e8a1901ce2f2a050c29f060e34ec69581ef05e60f4c0a58097801206ca047c3a900421714473891b032a004c290808f0076248405a85f31136231c0668925054e2aa418886d70b1a16f411e878f0fca025c56e886d110a0282066c0210ea6004c29088e70b8a246c0ca89210be6231c43d858d12420fb404f810f1205023e13480210ea61914473891b0026040404788f30b1a0532047c195016a17dc155800b0692338443d88c7098622ec45a8c99011e062c43881e1100a0434307851d0a3e240c20287650fb603341004101832a246c33e867f0bee00842e288e7002614842c6814d11e60aac005887b118e3264047811311ae0644451815713fe1fbc567810103be151c3174113923606544738013004216340a688f3001621ec463808f0bee3264417867d0cfe197c2e28521053e355c4818adf08721aa43178ee709ce040430689fe8203065447388f306920aac3f88b7301e21fbc40281df1212099c28e851f02ee0e5449d4021804209a2067c11900da0a945f28333005a044c08f8573091a122c0674021804206640ca813512022454473891b1d8217dc08088c9118e233c43e88b70ef63264076861f12720e3c3618d131c6104062fb86d1059e0b0412e810106461e4c1a28b5b09861f9445d88c10326062c143887d0ef61c8c1dc843d18861f8405b851f0afe097a092c823013d040633e867f0cbe0b0416788dd038e0c8c3f089390d521e0c07682f71182139c3bd8c9a81db08ac0928af912a9016e0a488f2804309a476089151236004c47381950a42008418b805b01da248476988d5118e22dc08040ed81da2c042bb814c81db22d44d081690341016e0a4803a8043239c0ca88f300b619a40764005800a008201fc005007d0c960028af48453001411441ff800a07fa022c0050089000e00187a4864700145cf414f800a053a106c00304190c86001891e8167000c059431d800a185a188c00513ad0c3e001830e861b000c3e14305800625a2177c00515850bb600287c485d700142fe4097800a025a173c00514690b860028d1e85a7000c59f42cf800a375a165c0051a790b260028a5e858700146b642c1800a269215fc00508f50af60028b288577001462f421980060862035c00500d50aa60018c7284bb001412e42a58006117a06fc00501bd0a860018c088533001461d4293800a29aa144c00510910a1600282a084ff001413f4281800a26f213dc0051415046e002811a84eb0014277412180060482139c005162109b60028b4e84d3000c7874267800a3cba100c0050401)) (q (ReplayFast.packedGroup 6 0x3c2c05040178026239c00a88d105f224043a982fb11ae0a7c57685550c76005c2c6849c802f005417a8753053e052c089400791ce06540028015000e331c48088d7003a005c4818439005e243428b82070082248401d85ff16b622ec45a885710fa046c4d0826313be0ab45ab8d2c808318dc0428056805f1634017401d91ce00540038cc711ae065400285c50026246c290805f1206007449083ed0be621ea00ec015000a239c0038cc711ae004c02f89030872246c0ca8901016a155c00589c910f616bc2de85bb0b1a11a43918c8f091a05bc6944007802a0bd4002805b000e018400e8063121a145c481843911ce0654020892100763b4c2ff8a9b0502019643d82b90171010648685170872005417a80070ea6059c67d88d711ce1a140328855118e13b42a785af0112010406188f316ba055c0de86a90caa122c01e8d3b028101960ca800b008223ca031c75302ce33ec2ab83cf018e032401e807b0a0a135c507831480c3001402d88e7032a1a6c305890d0aee145c03088f306920234490803b0bfe019c08b40618122001202dc00502ce001c3a988e7032a005417a80131236155c06688f3001621ec463805b1206007432083ed018e032408a807b170d016e3a983e51336016c1c585af1da606c202fc557013218ec0f985a3021d016e3a9810a808b0e6438140078ea60a7c4e9843b02ce34ec02385050c6e004c2ab84d70bea23e47734005802a065447389151d82001446882fb05f2235c480804501f62434031857b154e1de442388f31342001c551404591ce005417c890105f6235c0ca80131236011421c8a41009e002c02d404f90aa21ec463855113ee0e6c0d04045923617dc29082f91202065402288f30292248401d88d5118e22dc11482b9061901162fb82ab00160d241448865118e06840e58c870412209c45d8b6910e21fcc0f0851f0ec2062c30a82d100be04ba002c91511ce065400a8045000a331c48081350332235c0838024800b0114760891511ce065400a80051206013c642806111e603544868bb31322050a027c915032a013c030c9211da610a2027c4390752026c48a8195009e243428b857b0d02001c15f8207058e01944798395072632841774005808a3b0448a88e7032a005417a8005190a23cc1cc8161195e24342bd806912423b4c03082b9158d01a631a8070800b11241d4809b1d8224540ca86d10106086c48681b50af63b1c490800711e60d2400286c30551011604d8ec1122a239c0ca80150026246c29085f7008a240c21c838514820c9435886a90d86023c04a8cc7120204d446b89c9029e23cc4af80751192231c43887f310ae21f445b812b14d227dc3b787830e1e147c3b581710f3e01a204ac01507520bfc0e48c8500b5023e3fd87fd0f1e03b445d88b510ae26842a881270341011648d80131d8224544738195002a15640228cc7120204d446b8bc713fa2724479808f1242281c46a408f80ea231c45b80a280eb068413d838b019d011648d85f7002624544738195002a011464288f302920b4c49081ff1ac501c60608152809f22ac06c8637053e1a140a980750c4603fc21088e100e2069c25a8c61042a034c72684d3007d011631d815a807f1a1472686fe800b002c46388650f46047400240178c6a14342ad8099167a005c18584e11af22e5c016816303b10056022808f009e00fc18b819511ce243400a8901010a248401d8ed30bfe2d6c45d88bd116a046c44589a1055a0a1415e8233037a02940fb838b043a0cc419c80dd03010216342806d06262444474803d17ca23f40404015809e2434473803f008a023c0208921012a3b4c00a85ff0a2e0314481801d08722894574887b110216bc443881d050a153c0fb808914c202141b08e590ac223f428582d4818b24340208921012a065430484490a1a18d404888d1003202fc43d80c111de11aa060c41d082639642f08a6101ba110c5e540bf8a2e17fc4d38887199a272c5388179055a0abc25083e1104902ae45b8887160226d40bc40a3999215dc08f40998a1a2e32042c3990ea6059c184877d19f602fc04283d481231d4c4cd81670c1616fc2e088fd014600f2020c68506261dc404c8e4d0102163c09f88fc802b048c31b80151cb2164c507827c807f013c02285c5011e0654473890d11e60aac005885510f6231c02080911206145c21c84350156030449080951da617fc4ef803f03be094c0fc8847051a100c4aa40af8ea618dc14f80ae8183023c34288e7121a02443a981950016231c06081bd0d5235f432b865510b63cd431340c18ea6055c46b8637053e0c1c057c14b018901060ca800b118e20541a482ab1202030437a838d15c201041d981f50d860552048c19506920aac0468921012a145c2ff811b09ea22ec0318175027a2342046c7530c6a143434280c50c46057c2e083a108ca23f42f840578d0a202c0a9404f808a023c34d804f032a240c09a8057021a248401d8ed30bfe2d8c2b588ba80af0654480808f0d36240c473858d11e6060c155838d0016079c41788c700b22b8429f8ed30aae10e40468056805f00bc07f8c00811b18dc2c6868502a603fc03a8421096a3da476a80f30a7d013e022858d011e1a6c3a9804f11e606544738903001610e4417887b024a2a6c49086851e16038402bc68511ae1a6c481858d11a2) (q (ReplayFast.packedGroup 6 0xbc2030c005060218d440c8bc302a629440168413130a342202fc005060218d40df405d800a0c045dc8a0f05e210842ca8caf09c9016e2468ed480af0014180802706e6042441d851a808f00ac62484cc808b00142c68469091a12143238e350d16306c007402f800a23d400e850d0aaa010c6b78a97181a1b9409040218b5e286a00ec0050aaa22b2009c585069a23b2006c00506022ee45c3858d1e1634ec69c800b890a3d5c3cb82de800f0adc002c00b121a003400289250d5e001c48088e7032a057401088bb117a22d4425889f13420aec6a081bd06220ebc3c783350f061614540400b91ce001c480800d05f2234466388d7000a24943578269032a002c0dd801d1206015c00988c9118e21f445b8a27199224842bb82a318010036006890d000a24943578195000e04d448088e7004222ec45a87f310fa268417482bb1a820c443c980b702360b34301805d0ec900860ca800712020014492815d0d5e171c09a88e704b60a640228787002a23243f9887d05d202dc08d8603131d005615d8d41062224e2006c005124a1abc134800b000e06ec02b8013001a231a009c005000e071c2d7858d197e15b42b784d1177e17aa006c521000e240447381950b8a001445b89e316b6332432f885d0aee003407483130082061c0408d9f02223372006c195000a2494003890111ce22dc5ad8679199205743f8400b800a09a40ca8007026a24040128005124a1abc48a8195000e04d448088e700160be446885b3158e016c691400b800a24943578915032a001c09a890111ce3b043658b03158e240c46388cd119e016c45b88690ef623446878b5a800f008400a800d000a24944738195005e234400388d700c2243428b8047120610e400588f3002621744908bab00ca0992005c2070d5e0aac005828110aa21ec46386010c062dfc598808a808f00bc46888e7002a003400388d700c22434002892500421824224804711e601c404140478a2e081c35781950556002c3bc8855118e160c16581bd010e321c45d88271096046c0f189ca805f00140108015124a06540b3802f1206011c798823106763964011885d12422ad45b14047805e240c21c8005124a026c3578015001a239c0ca83a90392018417f890d0ffa200c28b8045040e091445d88b50b7a21f44d080350c6209640de402f802a059c00280210ab6062446b8f3104620cec72c80150a0e001449286af004200340ca858f009217b442e89210b5e075c0e78ec6804300141344015922a0014492819504d21abc2e38015121a3b040108b02802b001449286af122a065476086cb120606544738b03118e002c47988b7001a001400a80070152235c6a3868f1731005620f805b00bd00364738005124a00bc486806711e6145c3578269002a06541d4800d120610e411182450b7a011c42e892117561fd443d8397110e095414240479a8e008e2c780228027011c47e801300471a3c2428313065900364738005124a00bc48680670d5e09a400a83a9089201ec490808300ea235c18881c7037a008c2de839710fa09e444e800c81072484002819510ba11244868517124a1abc30485c511ce0ea40c488d1017e081c42a889b118e02f40de8397047a095436c8305050a0d6c1ac88891096034203dc8e7000a2494017890d00ce23cc13480151a8e01262c7804880eb001449288d711ce00bc486806711e61abc1348609002a065446488c710961fcc43e88b719260ba411b8273053213f43c38829016e103416689cb067623440b3823080e3011c47e80491cb200b406e812d00810126347804880cf0654155800b0692231c00b8b310622021c45d87f302360b34300860300ba24ea017c005124a1abc134801511ce065402b8061005e019c42e8921015217fc034c903144a018c43d85af0155019e02b8005124a1abc033890300c616bc1cc813080cf001465f8268805f0014017406180ae001413489250d5e065400e890300c2163403185af0ada15bc23980dd193a1c542a189210842011c0164063998623240e340618aae1abc0ca839900c224845d581d110fa347444e8a7280c3011c0cb4057800a2494357826911ce065479888f303920074005890310f6231c21c8a25002e2cc418889c6808f1a441234021832a15ec002892511ce011c224831c802b00843048915000a249447381950d5e015c46b8f311d821b2c58189031192231c465804710fa22dc44f890d19260ba457c823709e6107c3c187870ed602dc666892100be15dc02d824f002a22e42b7405f832a0aa4580833b0cbe1b54530405b8aee31fa02bc005124a1abc0108609122a239c0ca8ec10d962c0c48188c7001623cc023890d010602a45cc8c4906c603742cc8c150ade122c3288cc10b85011e2bd82e6808b08dc14c827312a901060408f0b007900be2ab816703a208c200ec5551641005e2de8395159d00561cc8b330416004c34785950842121425384ba8027392c2f0400793d6239a002c01505ea0014473800711a20bec17c88d712020a7c3a98013015e048c31b82d70ea6283c15081651a76011c1ed4013800a239c00a800711a20be4480875305f6235c0ca891b002e240c00983ed10f6025c00588f28027246c00a82f50ea60a7c0a588e7032a3934009800b11e60e6402286890271004e21c80130ea621ec4fb858d036a) (ReplayFast.packedGroup 6 0x23cc4808915071a0d0c48d85f700f2240c1c28ec103aa10e413a8e07029e231c06f870f0cfe022440381b8801706544908ed31c1d00260058009001e004606380d31d12015402980cc801f06544798009121a002c48d85f701a60034490803b1da6003c46b8517014616f42dd80a110f6231c5d38a5905d20a345fe881f0566046c1098889092a25e2007c0d300aa243448d8e031206355c0078091095a01ec6308bd10ae5003e6ab80d3022a23f2006c0d300aa052c030875302be021404b80508013002c3a9800901ce049a004c00b032a23cc0a188d11236034c004809511ae240c008800d124200ec76983ed1c0221ec440887f110e20cc142897903f6114c47f881f11960a32005c19512362454005800f121a15ec07c80c7009e01b407780d0809f0654490803b1da60bb469688bd0716222c198803783ee0a12007c00b0202031c1cc8e8903ba049a005c19511e624541d4891b0bee002c486857b001e235c6c98ec10a2e03e400381e1040e33ac12e884b10ae0acc1588c35116608d2007c195122a002c486857b11e6246c00780e51205003e0ca8915121a15ec1d4891b0bee024c4688ec10a2e03e400381e1159e027418c82ee8017065406989151236035c02788d7006e240c04688d11d82290421c800b18e222d4007408d81a6035c48d80f301ee002c52040379236034c06b8915013202344908b87001603dc07d802d15ce0a745d0803680171654005408d832a043c6b1404f81a604742ca808d011e246c48189150bee048c2d98109030e10e41fa89af009d02360698093011901fe20f80c900fe283c08f4023804603141d183a5062600f2062c0eb16d50106011858d01d60102015c02b018a03a207fc06d017e04640cc86f30f6e045a064c0ff0a8502fe05f80c900da061405f40ef87160752073c0c70b1a04b4077814d1796039c3b8412d825a23dc2b74077837601da020cf0b0516010209dc8ff02f1033e08c806d01d60cdc1998ae705ca033a093c0c714c22b9c09340b3818e051200ec0c1016604ec0668f5b00fe055c5c5802d082a120c5d783f30b86007422240ff8b2a166407f80c50059044e0898e45047100165f1800482bf0ef4002415b907600120abc3bb00090556510800482a72bdc002414d82d6001203cc0790009001e003835c806f00dc002414b946600120a4cab90009051e4cb8004828707c400240ef81de00120a0cbcf000904fe1268004827b0bc4002413b8dbe001209ccd7f000904d60038406826318cc002412f8bf60012095c17d000904a61f18004824f3bb4002412597860012039c0730009048e5448004824332dc002411f939a001208eccb50009024e0498004822f1b3400241158a660012089cb1d000904461028004821f2914002410b91a60012084c4e50009041e49e800482070794002410188b6001207fcf45000903ee777800481ef261400240f39db60012076cb19000903ae6b9800481d335d400240e19032001206cc9990009035e5dc800481ab260c00240d38602001203fc07f000901f603e800481a3250400240cf85b60012066c2dd000903261b38004818f0d7c00240c583560012061c1a9000903061818004817f23f408040bd800a294410b40b9897e312a05bc00500fa156410285410b3216542088d21005902d60b68004816700140cd842a80f723dc2b64027800a0bc44c280270b2635fc495807b00e502be28380290b1e09b42d784b8815b00141788027126502a6002807d1aba2a241208e76800321fc0004043800a03ac2aa88ad196e07040cd8043053607ba028ce4d170e1c02004c005196a167c11d829f0ea6052c07b85dd0012318401e847d0ad900260048bd11c4a01445b68570814321bc4b280a0814717dc574843f087a028442a887b118e15346db83a703610286437888703b6183c0bc82b3056209ba04cc0050ab20c3a04bc00500aa01843a98297053a23dc47e802d0bde02141e5803d08fa051c2b84095800a16342aa801d0a7614fc20d8ef880ab0014519875302ce33ec47b85f10b1e23f44c2829d00a9024603081eb0009011e002868500ca0dcc37382dd008e01ca005c005170e002a007c00517722614777802d05ba2b9c14e8243033e00dc0078ba1090e0bb42bb8f56811f001465a8595011a158c06b84e4811b001465a8595053e106c2a1808f05b207bc0e0808d001d023e0028cb50b2a106c2a183bb011b12047ab408b8c6a2d22009c8b7002502263b7896c810f00145e785150326150a042c75302be0692041c00500fa156460b4081800a265c0d4817d0696189c29b80b280ef0ad42f8407591fa143c016403f800a143431a86850092054c5e1822d0c46104c01681a300e6074c069803d00ee00fa033c005009226141788d7f0b26040c2b74039800a0c045dc803905e10176033805c80731084015868f008601d2014c58f005200e203dc07b091a3d5a03dc22504d9011e002848d05c500e60238485007231246314039807216fc6d6857080eb00144e686270352190a038c005084216542a1853b140a2f8c23180ad001d017e02f8061800a1d4c180802902ca164c69c82771a75017e002860500be0064030863514661d4c50782f1045e11fc2c7841d052e2e2425d84d90d9d019e0028a3306022ee42c68a0f05e210845f184bb039a150a032c005008e)))) (q (q (ReplayFast.packedGroup 6 0x32fc32f885d0092002e07b80d3027204f405680fb1a8e03b43cb848d00e5001e0048001032a067448a82690d5e0ea402b813d001624342bd8ec10552001c19d884b01ea04e2005c19500020024134841d122a1abc041812b00e2165446888d70cbe1a3c760854316aa2484136805904f2071476388c9036e073c053400980022492002c195121a24542bd8ec1004a0eb40ea40039d8214f448a4001832a002c006890d0a2e00444808003124200ec76985ff0002240c21c8207144a363c3fa887b0b7a0e3c4d388b70806096c5b183550f9500060ca80010016003400889010006248401d8ed30bfe002409780bd000a004c1c583a3001d004e075833301ba014c081802c800b143431a86990b1e107404580050ce62a547aa4009922a009419d80088023003400580130036248401d85ff018e00240088914803702cc0054013801600043548ed30d0a3534162400d832a002c000800d0026248401d85ff00d218d403f40138002002c02e80fe801b0004005805d0d523b4c086800c8017065400086090da223cc005890106860e34009890d00660094322801b0d522b841478e131192231c2c1858510fa22dc4038d59191200fc386806e80370654479800b1202004c01980010d0a0d0c012890d0caa3a2c242803f12063cd40288141000a16bc03a401391e6002c480838d0002004c57088c9118e21f445b8807006606541a186090da219143428caf1206289438687d31b4232240dc80f111c5004e0ca88f3001624041c6834300021aa4769868502aa195c32a8caf11ae07dc2428903010e10e41fa800d015216344688ca5105e20b44038c710176063a006c1990de5002e005800d124217fc769803b11e6004c48a890d0a2e0004030805f029604f4481858f00422f9a006c01b0d52002c00083a9001a06544868517122a3b042bd8b03000e08fc42b86350781006e00580010d0a195424280d3008e02b40764009832a24342bd8dbb043e22f41c5888b00120cc2009c1950bfe24342bd8dbb043e22f445a888b134205ec16781fd063e321c5e6825e80170174000400983ee05ea000c19500020c5c0048901123617dc009890d0006248401d8ed3003a235c6cb82c901c6006c00585bd0b76007c49c401b832a161401e878b0fbe006c0b9401d9236002400989010002000c490803b1da6007448685170bee00bc46882c3040e007c01a8938803f06544868517040e00ec490891b0bee207c00f803d05da22ec45e884b111604ec556403d832a160c2c28954803f065401d89211202246c2fb8c0506aa22f445a8321111626841108179013e125400f4035832a09241c7800f91ee003a017c0091202000400980030076246c4868ed31c06240c49080b5003b243428b85f70095000e05f80028027065400083170012240448d85f70a4200bc468801d11ae033c6cb82c905fa248401d8ed30026245401e85af013e00d446487bf10e20134005403d832a1634769803b124217dc055856f10f60ad41f68e1d120500d604f817311921f7c43e86b900690076000891b003a02fc2c689211da60654060804312062b7c087887a803b06540048001005e2344480891b122a3b040a8814f0182042c01e800b0232064c00e403d832a17dc36885770afe0074490803b1da6290446a89ef118e22dc4438c05017205e200ec11901d60072017c91b015201f405b89150226240c0368a408027065448d85f7124200ec769801307221efc2dc821f01fa05cc2bf813280270654769803b1242246c2fb801305da002c45d88bd0b6e21c44458939122e032c0bc4013832a16042bf878b12aa1f7c49c85b702e5003e69680ab118d0006000803d0032235c0078009120223cc019891b002624342c680451e1614342aa8c0d02422e1c54b86f7005d00f600088d7001e002448d80a9121a004e0ca85170bee038c48082c911e600cc3228013043223ec3e986c10b7a22ec45e88b50f32046c175883d0566310c49d847908020faa009c1950bee038c1648d970b0a2554009801b8b7a16ec49c4001832a246c004804f00022434007890111e600cc00985af00d6315c00d8561007a15dc058403d81823c2c2b6856f091a0ad45e8841700aa0a5401e406b8a1a18ec035857711fa0864345829b155d01ae31d850d01823c2c2b6856f091a014c5e88055007a39d45c38105019901560608137174a3402009c1950bee10bc70388fb119219fc33e858510ae046c3c184ed05660ac406d4001809e24340078009120223cc0ca85170136072448d85f7016a240c21c80e3040e01442de800105621c8c02a801310f5000648d85f703d200040354055923617dc09a8a2d0e450146194842e809f002448088f30066003c2c680450182010a022c5210b8a246c481804f0b5e011435486e115c1013e0ca838d068610bc70388fb1192231c252867f0fe2215c40380f114d21c3c0dc400f832a002448088f300660e341a1891b0bee2454001800f11ae365c164804f11a2320c780815105fa205c40a82e110e222dc12b8bf0809f0654479803300fa3b0470388fb0cbe15dc0888543191e1e5c0914033832a00ec7698e12801f06540e488f3120224541c68343123617dc368800f11a2054476081d51c0e23ec0a788cd119e129433f895510d21dec3f388410ba20ed4143803304a21ac427c400f832a) (ReplayFast.packedGroup 4 0x4ac46b8023032a0024480828311e608641a1838d15c2161401e88cb119e1ef444f877b035e0ec41da8031129100160018cbf0015000e2248003032a2454003890d120200346dd88b5117e26844348004801b00240ca80071202057448689150d5e002c30486791d822c0c0a788c90f0e212c43e8829189a349a001c009032a2454357800b000e240409588d705062d5400481950106234446b891512022c0c46688cf10d21dec001872110c1002e0008268800f065400080090016248442e800712061abc5d5800d10f623cc44380c7006e2982006c001032a002442e8921038a17fc21c8bab0fea0c6c43d400b832a00040048269000e002c32181251206034c07086cb122a23f401c890d0a2e09142d78f5b0ade15b402d8064801700040ca800904d2030c06a8007120603ec0148d16800f00040058269000e32fc069800f001a031c6a6802b052204e2006c001032a00241348007197e034c00780ed001a002c490812b038a235c2ff890d0a2e171422486af11e6115435a827f004e005c3cc831b0922211444d8c4e801f00040ca800904d2001c095800b124217fc65f890d0a2e1abc0a480ad11e61154057400b800209a40038001009203dc0988cbf00ce04f405680fb0016015c00c861b027e176c2ef8470801b00040ca8269000e)) (q (ReplayFast.packedGroup 3 0x240c0038901000a23cc007892100220f1c46b4011832a0024000800b0006240c00288f3001e24840ac8915028e1abc00380c10186056c08580e91c66054c03184b3095a16bc03b8574801f065400480031206002c3658041122900160ca80090d5e002c003890106860e345708033119e1dec002814711a2004446b80c101b2003a008c00917f22402007c001018202040948106800b00240ca80031a2e240a001c0090016001c48086af000a2434001812b11ae00361418ab11136226445b89a1032a002400386af053224040ae8cad06ae255400a4003800206540048005121a000c2e286af0892002c003885d0cf6) (q (ReplayFast.packedGroup 2 0x6f40bb8391014900360ca80010012000c42e8005121a1abc003800d1201000e0018915001e008c0054003832a00240018d22801f00240ca80071202000c481800502ba243435788f304320d0c1c68ae10b06161446488c70f06215c43e8807176610e42dd85bd164e18c43c78253031900160ca80090006) (ReplayFast.packedGroup 1 0x48001032a002c00389010d5e0014486815d001e0c5c001885d1242071400688d70182030c0ad80e9067612445b1830502fe22d443e89a114b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464016 : (runProg 6 (evenMask 217) (s2464016,get4 s2464016 0) p2464016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h45 h52 h58 h59 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u43 := (R (R (R Z4129 u60 60) u107 107) u124 124)
  have u109 := (R (R (R Z4137 u45 45) u60 60) u124 124)
  have u51 := (R (R (R Z4155 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2464016 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),Z1701,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z468 u66 66),Z3791,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1178,(R u109 Z1883 109),Z2776⟩,⟨⟨(R u70 Z661 70),(R (R Z4099 u60 60) u124 124),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1402 91),Z2042,Z2909⟩,⟨(R u65 Z824 65),Z1529,Z2345,Z3352⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3625,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),Z1736,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z530,Z3830,Z530,Z530⟩,(R Z1210 u72 72),(R u6 Z1923 6),Z2796⟩,⟨⟨(R u7 Z697 7),(R (R Z4159 u60 60) u124 124),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1450,Z2117,Z3178⟩,⟨Z878,(R u91 Z1566 91),Z2367,Z3422⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3690,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),Z1773,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z575,Z3879,Z575,Z575⟩,Z1275,(R u7 Z1965 7),(R u63 (R u51 Z2823 51) 63)⟩,⟨Z735,Z1484,(R (R Z2167 u105 105) u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u91 Z926 91),Z1617,(R u109 Z2412 109),Z3488⟩⟩,⟨⟨⟨Z434,Z3756,Z434,Z434⟩,(R u71 Z1142 71),Z1841,Z2754⟩,⟨⟨(R u109 Z619 109),Z4052,(R u109 Z619 109),(R u109 Z619 109)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),Z2887⟩,⟨Z777,Z1509,(R (R Z2273 u107 107) u124 124),Z3319⟩,⟨Z978,(R u1 Z1647 1),Z2470,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1710,Z2541⟩,⟨⟨Z474,Z3805,Z474,Z474⟩,(R Z1187 u8 8),Z1890,Z2782⟩,⟨⟨(R u70 Z670 70),Z4118,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1407 91),Z2049,(R u57 Z2925 57)⟩,⟨Z847,Z1533,(R Z2353 u45 45),Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3635,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1744 u66 66),(R Z2593 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3839,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1215 u72 72),(R u70 Z1938 70),Z2806⟩,⟨⟨(R u7 Z704 7),(R (R Z4165 u60 60) u124 124),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1454,Z2135,(R Z3183 u58 58)⟩,⟨Z886,Z1587,Z2372,Z3434⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3708,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,Z1799,Z2713⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,Z1283,(R u7 Z1973 7),(R (R Z2853 u115 115) u127 127)⟩,⟨Z749,Z1488,(R u43 Z2188 43),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z951,Z1626,Z2450,Z3500⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3762,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),Z1847,Z2758⟩,⟨⟨Z633,Z4061,Z633,Z633⟩,(R u123 (R u91 Z1358 91) 123),Z2016,Z2892⟩,⟨(R Z786 u72 72),Z1513,(R u109 Z2311 109),Z3323⟩,⟨Z993,(R u1 Z1656 1),Z2479,Z3550⟩⟩⟩,⟨⟨⟨⟨Z161,Z3613,Z161,Z161⟩,Z1045,Z1721,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3811,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1193,Z1905,Z2786⟩,⟨⟨(R u70 Z677 70),Z4142,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R Z2060 u72 72),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z860,(R u63 Z1544 63),(R u109 Z2358 109),Z3384⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3654,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1079,(R u43 Z1748 43),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,(R u57 Z1234 57),(R u70 Z1946 70),(R u51 Z2813 51)⟩,⟨(R u71 Z720 71),(R (R Z1476 u89 89) u125 125),(R Z2142 u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z895 u66 66),(R Z1609 u64 64),(R u43 Z2387 43),Z3443⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3715,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),(R (R Z1823 u44 44) u52 52),Z2736⟩,⟨⟨(R (R Z606 u5 5) u45 45),(R (R Z4029 u60 60) u124 124),(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R Z1294 u58 58),(R u71 Z1988 71),Z2859⟩,⟨Z758,Z1493,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3306⟩,⟨Z957,Z1634,(R (R Z2460 u44 44) u64 64),Z3510⟩⟩,⟨⟨⟨Z451,Z3778,Z451,Z451⟩,(R u71 Z1156 71),Z1851,Z2762⟩,⟨⟨(R u6 Z642 6),Z4085,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u123 (R u91 Z1368 91) 123),Z2023,Z2900⟩,⟨(R u1 Z795 1),Z1518,(R (R u109 Z2326 109) u125 125),Z3328⟩,⟨Z1001,(R u65 Z1679 65),Z2485,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3619,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),Z1727,Z2579⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3826,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1200,(R u6 Z1915 6),Z2791⟩,⟨⟨(R u7 Z688 7),Z4149,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1429,(R u57 Z2072 57),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z872,(R u91 Z1561 91),(R u109 Z2362 109),Z3390⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R u51 (R u43 Z1754 43) 51),Z2689⟩,⟨⟨Z566,Z3875,Z566,Z566⟩,Z1270,(R u70 Z1951 70),(R u51 Z2818 51)⟩,⟨(R u71 Z727 71),(R (R Z1480 u89 89) u125 125),Z2161,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u51 Z905 51),(R Z1613 u64 64),(R u63 Z2392 63),Z3458⟩⟩,⟨⟨⟨Z421,Z3721,Z421,Z421⟩,(R u7 Z1127 7),Z1833,(R Z2750 u125 125)⟩,⟨⟨Z612,Z4046,Z612,Z612⟩,Z1312,(R u71 Z1997 71),(R Z2883 u64 64)⟩,⟨Z768,Z1499,Z2264,(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z973 u52 52),Z1638,Z2466,Z3519⟩⟩,⟨⟨⟨Z459,Z3784,Z459,Z459⟩,Z1170,(R (R Z1876 u5 5) u45 45),Z2767⟩,⟨⟨(R u6 Z650 6),Z4091,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1387,(R Z2034 u8 8),Z2904⟩,⟨(R u1 Z806 1),Z1523,Z2340,Z3337⟩,⟨Z1013,Z1695,(R u57 Z2493 57),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1032,Z1704,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z469 u66 66),Z3792,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1181,Z1884,Z2779⟩,⟨⟨(R u70 Z664 70),(R (R Z4110 u60 60) u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1403 91),Z2043,Z2910⟩,⟨(R u65 Z830 65),Z1530,Z2346,Z3372⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3627,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1065 6),(R Z1741 u66 66),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z532,Z3833,Z532,Z532⟩,(R Z1212 u72 72),(R u6 Z1924 6),Z2797⟩,⟨⟨(R u7 Z700 7),Z4160,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1451,Z2122,(R (R Z3179 u58 58) u64 64)⟩,⟨Z880,(R u91 Z1571 91),Z2368,Z3424⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3691,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),(R (R (R Z1796 u67 67) u107 107) u115 115),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,Z1277,(R u7 Z1967 7),(R u63 (R u51 Z2824 51) 63)⟩,⟨Z739,Z1485,(R (R Z2168 u105 105) u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u91 Z929 91),Z1620,(R (R Z2433 u107 107) u127 127),Z3491⟩⟩,⟨⟨⟨Z437,Z3758,Z437,Z437⟩,(R u71 Z1144 71),Z1842,Z2755⟩,⟨⟨(R u109 Z622 109),Z4058,(R u109 Z622 109),(R u109 Z622 109)⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2888⟩,⟨Z778,Z1510,(R (R Z2274 u107 107) u124 124),Z3320⟩,⟨Z981,(R u1 Z1650 1),Z2473,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R Z1715 u2 2),Z2548⟩,⟨⟨(R u43 Z478 43),Z3806,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1189 u8 8),(R u109 Z1892 109),Z2783⟩,⟨⟨(R u70 Z673 70),Z4119,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1409 91),Z2051,(R u57 Z2926 57)⟩,⟨Z854,Z1534,(R Z2354 u45 45),Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R Z1745 u66 66),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3840,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R u51 Z2807 51)⟩,⟨(R u7 Z706 7),Z1457,(R (R Z2138 u44 44) u58 58),Z3198⟩,⟨Z889,Z1589,Z2374,Z3437⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3710,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),Z1800,Z2721⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,(R Z1291 u58 58),(R u7 Z1976 7),(R (R Z2854 u115 115) u127 127)⟩,⟨Z751,Z1490,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z952,Z1627,(R (R Z2456 u44 44) u64 64),Z3501⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3763,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1152 71),Z1848,Z2759⟩,⟨⟨(R u6 Z635 6),Z4077,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1365 91),Z2017,Z2896⟩,⟨(R Z787 u72 72),Z1514,(R u109 Z2317 109),Z3324⟩,⟨Z995,Z1661,Z2482,Z3553⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3614,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1048,Z1722,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u91 Z503 91),Z3816,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1194,(R u6 Z1909 6),Z2787⟩,⟨⟨(R u70 Z679 70),Z4143,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R Z2061 u72 72),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z863,(R u63 Z1549 63),(R u109 Z2359 109),Z3385⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3658,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1086 70),(R u51 Z1749 51),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z562,Z3868,Z562,Z562⟩,(R u57 Z1235 57),(R u70 Z1947 70),(R u63 Z2814 63)⟩,⟨(R u71 Z721 71),(R (R Z1477 u89 89) u125 125),(R (R Z2143 u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z896 u66 66),(R Z1610 u64 64),(R u63 (R u43 Z2388 43) 63),Z3445⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1122 7),(R (R Z1824 u44 44) u52 52),Z2742⟩,⟨⟨Z607,Z4037,Z607,Z607⟩,(R Z1295 u58 58),(R u71 Z1991 71),Z2875⟩,⟨(R Z760 u8 8),Z1494,(R (R u43 Z2196 43) u59 59),Z3310⟩,⟨Z962,Z1635,(R (R Z2461 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨Z453,Z3780,Z453,Z453⟩,Z1158,Z1852,Z2764⟩,⟨⟨(R u6 Z644 6),(R (R Z4087 u60 60) u124 124),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 (R Z1369 u89 89) 91),Z2025,Z2901⟩,⟨(R u1 Z798 1),Z1519,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3331⟩,⟨Z1002,(R (R Z1687 u105 105) u113 113),Z2486,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3620,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),Z1730,Z2580⟩,⟨⟨Z527,Z3827,Z527,Z527⟩,Z1202,(R u6 Z1918 6),Z2792⟩,⟨⟨(R u7 Z691 7),(R (R Z4150 u60 60) u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,(R u57 Z2074 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z873,Z1562,(R u109 Z2363 109),Z3413⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3668,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R u51 Z1758 51),Z2692⟩,⟨⟨Z568,Z3876,Z568,Z568⟩,Z1271,Z1952,(R u51 Z2819 51)⟩,⟨(R u71 Z729 71),Z1481,(R (R Z2164 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨(R u51 Z911 51),Z1614,(R u63 (R u43 Z2399 43) 63),Z3469⟩⟩,⟨⟨⟨Z424,Z3722,Z424,Z424⟩,(R u7 Z1129 7),Z1836,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u109 Z613 109),Z4049,(R u109 Z613 109),(R u109 Z613 109)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),(R (R Z2884 u52 52) u64 64)⟩,⟨Z771,Z1500,Z2267,(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z974 u52 52),Z1639,Z2467,Z3521⟩⟩,⟨⟨⟨Z460,Z3786,Z460,Z460⟩,Z1172,Z1879,Z2768⟩,⟨⟨(R u6 Z651 6),Z4094,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R Z2035 u8 8),Z2906⟩,⟨(R u1 Z809 1),Z1525,Z2341,Z3339⟩,⟨Z1019,Z1696,(R u57 Z2496 57),Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,Z1705,(R u57 Z2505 57)⟩,⟨⟨(R Z472 u66 66),Z3801,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1184 u8 8),(R u109 Z1886 109),Z2780⟩,⟨⟨(R u70 Z667 70),Z4111,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1404 91),Z2045,Z2911⟩,⟨(R (R Z840 u89 89) u113 113),Z1531,Z2348,Z3373⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3632,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1067 6),(R Z1742 u66 66),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3835,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1213 u72 72),(R u6 Z1925 6),Z2802⟩,⟨⟨(R u7 Z701 7),(R (R Z4162 u60 60) u124 124),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1452,Z2124,(R (R Z3180 u58 58) u64 64)⟩,⟨Z882,(R u91 Z1572 91),Z2369,Z3427⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3696,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2700⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,Z1280,(R u7 Z1968 7),Z2835⟩,⟨Z745,Z1486,(R Z2169 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u91 Z935 91),Z1621,Z2435,Z3495⟩⟩,⟨⟨⟨Z440,Z3759,Z440,Z440⟩,(R u71 Z1146 71),Z1845,Z2756⟩,⟨⟨(R u109 Z625 109),Z4059,(R u109 Z625 109),(R u109 Z625 109)⟩,(R u123 (R u91 Z1355 91) 123),Z2005,Z2890⟩,⟨Z781,Z1511,(R u109 Z2304 109),Z3321⟩,⟨Z984,(R u1 Z1653 1),Z2476,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R Z1716 u2 2),Z2560⟩,⟨⟨(R u43 Z481 43),Z3809,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1190,(R u109 Z1895 109),Z2784⟩,⟨⟨(R u70 Z674 70),(R (R Z4120 u60 60) u124 124),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,Z2054,(R u57 Z2927 57)⟩,⟨Z856,(R u63 Z1538 63),(R u109 Z2356 109),Z3380⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3652,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1076 6),Z1746,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R u63 Z2808 63)⟩,⟨(R u71 Z714 71),Z1462,(R (R Z2140 u44 44) u58 58),Z3199⟩,⟨(R Z892 u66 66),Z1590,Z2381,Z3439⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3712,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R (R Z1820 u44 44) u52 52),Z2722⟩,⟨⟨Z583,Z3885,Z583,Z583⟩,(R Z1292 u58 58),(R u7 Z1977 7),(R (R Z2857 u115 115) u127 127)⟩,⟨Z752,Z1491,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3304⟩,⟨Z953,Z1628,(R (R Z2458 u44 44) u64 64),Z3505⟩⟩,⟨⟨⟨Z448,Z3775,Z448,Z448⟩,(R u71 Z1153 71),Z1849,Z2760⟩,⟨⟨(R u6 Z638 6),Z4079,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u123 (R u91 Z1366 91) 123),Z2019,Z2897⟩,⟨(R Z789 u72 72),Z1516,(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3325⟩,⟨Z998,(R u65 Z1670 65),Z2483,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3615,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1724,(R Z2566 u58 58)⟩,⟨⟨(R u91 Z506 91),Z3817,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1196,(R u6 Z1912 6),Z2788⟩,⟨⟨Z682,(R (R Z4144 u60 60) u124 124),Z682,Z682⟩,(R Z1427 u124 124),(R Z2063 u72 72),(R u57 Z3110 57)⟩,⟨(R Z866 u2 2),(R u63 Z1550 63),(R u109 Z2360 109),Z3386⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3661,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),(R u43 Z1751 43),Z2685⟩,⟨⟨Z564,Z3873,Z564,Z564⟩,(R Z1237 u27 27),(R u70 Z1949 70),(R u63 Z2815 63)⟩,⟨(R u71 Z723 71),(R Z1478 u125 125),Z2154,(R (R Z3207 u122 122) u125 125)⟩,⟨Z898,(R Z1611 u64 64),(R u43 Z2389 43),Z3446⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1124 7),(R (R Z1825 u44 44) u52 52),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,Z1306,(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64)⟩,⟨(R Z761 u8 8),Z1496,Z2260,(R (R Z3311 u124 124) u127 127)⟩,⟨Z963,Z1636,Z2463,Z3515⟩⟩,⟨⟨⟨Z454,Z3782,Z454,Z454⟩,Z1163,Z1864,Z2765⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z2028,Z2902⟩,⟨(R u1 Z802 1),Z1520,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3333⟩,⟨Z1003,Z1693,Z2487,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3621,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1057,Z1731,Z2583⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,Z1204,(R u6 Z1920 6),Z2793⟩,⟨⟨(R u7 Z694 7),Z4151,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1433,(R u57 (R u43 Z2078 43) 57),(R u57 Z3123 57)⟩,⟨Z875,Z1563,(R u109 Z2365 109),Z3415⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3670,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1097 70),(R u51 (R u43 Z1760 43) 51),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z569,Z3877,Z569,Z569⟩,Z1272,Z1958,(R u63 Z2820 63)⟩,⟨(R u71 Z730 71),Z1482,(R Z2165 u105 105),(R u63 Z3227 63)⟩,⟨(R (R Z919 u3 3) u27 27),Z1615,(R u63 (R u43 Z2401 43) 63),Z3470⟩⟩,⟨⟨⟨Z431,Z3742,Z431,Z431⟩,(R u7 Z1130 7),Z1837,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u109 Z616 109),Z4050,(R u109 Z616 109),(R u109 Z616 109)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64)⟩,⟨Z772,Z1502,(R (R Z2270 u107 107) u124 124),Z3317⟩,⟨(R Z975 u52 52),Z1640,Z2468,Z3522⟩⟩,⟨⟨⟨Z463,Z3787,Z463,Z463⟩,Z1174,(R u109 Z1880 109),Z2770⟩,⟨⟨(R u6 Z653 6),Z4097,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,Z2038,Z2907⟩,⟨(R u1 Z811 1),Z1526,Z2342,Z3341⟩,⟨Z1022,Z1698,(R u57 Z2497 57),Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3591,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1035,Z1707,(R u57 Z2506 57)⟩,⟨⟨(R Z473 u66 66),Z3803,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1186 u8 8),(R u109 Z1889 109),Z2781⟩,⟨⟨(R u70 Z668 70),Z4116,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1406 91),Z2048,(R u57 Z2924 57)⟩,⟨Z845,Z1532,(R Z2351 u45 45),Z3375⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3633,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),(R Z1743 u66 66),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3837,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1214 u72 72),(R u70 Z1935 70),Z2803⟩,⟨⟨(R u7 Z703 7),Z4163,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1453,Z2126,(R (R Z3181 u58 58) u64 64)⟩,⟨Z884,(R Z1584 u127 127),Z2371,Z3433⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3707,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2707⟩,⟨⟨Z578,Z3882,Z578,Z578⟩,Z1281,(R u7 Z1971 7),Z2836⟩,⟨Z746,Z1487,(R u43 Z2181 43),(R (R u63 Z3235 63) u64 64)⟩,⟨(R (R Z947 u67 67) u115 115),Z1623,Z2437,Z3498⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3760,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),Z1846,Z2757⟩,⟨⟨(R Z627 u69 69),(R (R Z4060 u60 60) u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 (R u91 Z1357 91) 123),Z2011,Z2891⟩,⟨Z784,Z1512,(R u109 Z2306 109),Z3322⟩,⟨Z990,(R u1 Z1655 1),Z2477,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3610,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,Z1720,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u43 Z487 43),Z3810,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1191,(R Z1901 u69 69),Z2785⟩,⟨⟨(R u70 Z676 70),Z4121,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R Z2059 u72 72),(R u57 Z2928 57)⟩,⟨Z858,(R u63 Z1543 63),(R u109 Z2357 109),Z3382⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3653,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1747,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R u63 (R u51 Z2811 51) 63)⟩,⟨(R u71 Z717 71),Z1468,(R (R Z2141 u44 44) u58 58),Z3200⟩,⟨(R Z894 u66 66),Z1592,Z2382,Z3441⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3713,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),(R Z1821 u44 44),Z2726⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3886,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1293 u58 58),(R u7 Z1978 7),(R (R Z2858 u115 115) u127 127)⟩,⟨Z755,Z1492,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3305⟩,⟨Z956,Z1629,(R Z2459 u64 64),Z3509⟩⟩,⟨⟨⟨Z450,Z3776,Z450,Z450⟩,(R u71 Z1155 71),Z1850,Z2761⟩,⟨⟨(R u6 Z641 6),Z4082,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u123 (R u91 Z1367 91) 123),Z2022,Z2898⟩,⟨Z792,Z1517,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3327⟩,⟨Z999,(R u65 Z1673 65),Z2484,Z3563⟩⟩⟩,⟨⟨⟨⟨Z187,Z3616,Z187,Z187⟩,(R Z1053 u69 69),Z1725,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u91 Z512 91),Z3823,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1198,(R u6 Z1914 6),Z2790⟩,⟨⟨Z686,Z4148,Z686,Z686⟩,Z1428,(R u57 (R u43 Z2067 43) 57),(R u57 Z3112 57)⟩,⟨(R Z868 u2 2),(R Z1555 u27 27),(R u109 Z2361 109),Z3388⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R u51 Z1752 51),Z2686⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,Z1269,(R u70 Z1950 70),(R u63 (R u51 Z2817 51) 63)⟩,⟨(R u71 Z726 71),(R (R Z1479 u89 89) u125 125),Z2158,(R Z3208 u125 125)⟩,⟨(R u51 Z902 51),(R Z1612 u64 64),(R u63 Z2390 63),Z3454⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3719,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1126 7),Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u109 Z610 109),(R (R Z4045 u60 60) u124 124),(R u109 Z610 109),(R u109 Z610 109)⟩,Z1307,(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64)⟩,⟨(R Z763 u8 8),Z1497,Z2262,(R (R Z3312 u124 124) u127 127)⟩,⟨Z965,Z1637,Z2464,Z3517⟩⟩,⟨⟨⟨Z457,Z3783,Z457,Z457⟩,Z1168,(R (R Z1874 u5 5) u45 45),Z2766⟩,⟨⟨(R u6 Z648 6),Z4090,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1386,(R Z2033 u8 8),Z2903⟩,⟨(R u1 Z804 1),Z1522,Z2329,Z3335⟩,⟨Z1004,Z1694,(R u57 (R u51 Z2490 51) 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3623,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1060 6),Z1733,Z2586⟩,⟨⟨Z529,Z3829,Z529,Z529⟩,Z1207,(R u6 Z1921 6),Z2794⟩,⟨⟨(R u7 Z695 7),Z4158,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,(R u57 (R u43 Z2080 43) 57),Z3158⟩,⟨Z876,(R u91 Z1565 91),Z2366,Z3417⟩⟩,⟨⟨⟨Z368,Z3689,Z368,Z368⟩,(R u70 Z1099 70),(R u51 (R u43 Z1763 43) 51),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,Z1274,(R u7 Z1962 7),(R u63 Z2821 63)⟩,⟨(R u71 Z732 71),Z1483,(R (R Z2166 u105 105) u122 122),(R u63 Z3231 63)⟩,⟨Z925,Z1616,(R u109 Z2410 109),Z3472⟩⟩,⟨⟨⟨Z433,Z3746,Z433,Z433⟩,(R u71 Z1139 71),Z1839,Z2753⟩,⟨⟨Z618,Z4051,Z618,Z618⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),Z2886⟩,⟨Z775,Z1508,(R (R Z2272 u107 107) u124 124),Z3318⟩,⟨(R Z977 u52 52),(R u1 Z1644 1),Z2469,Z3524⟩⟩,⟨⟨⟨Z466,Z3789,Z466,Z466⟩,Z1176,Z1881,Z2771⟩,⟨⟨Z656,Z4098,Z656,Z656⟩,(R (R Z1400 u27 27) u60 60),Z2039,Z2908⟩,⟨(R u65 Z821 65),Z1528,Z2343,Z3351⟩,⟨(R Z1025 u5 5),Z1699,(R u57 (R u51 Z2499 51) 57),Z3583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464016 ok2464016)
