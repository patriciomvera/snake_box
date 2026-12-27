import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8523833451) (lf 286739) (lf 286739)) (node (lf 8560118009301034123400) (lf 98967321215016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 69825498701903)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 126456722931776) (lf 106114751783081) (lf 106114751783081)) (lf 120410416455883) (lf 7047258181)) (node (node (lf 6241361947) (lf 3227961) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559979) (lf 138554169589866) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743) (lf 136904835899593)) (node (node (lf 3422871587) (lf 3514795) (lf 3422871587) (lf 3422871587)) (lf 1144019871287689374) (lf 9150593986187843240088) (lf 131407411994799))) (node (node (node (lf 13423149193) (lf 140754468700348) (lf 13423149193) (lf 13423149193)) (node (lf 837765199746654370) (lf 1474612) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 140202833862863)) (node (node (lf 117658348609682) (lf 3162383) (lf 117658348609682) (lf 117658348609682)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 13208364209916567371814)) (node (node (lf 14832345237) (lf 3391811) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 6107586627) (lf 7181459499)) (node (node (lf 125905424130211) (lf 3342701) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421857) (lf 122060489179290) (lf 132507192074449))) (node (node (node (lf 13825851550) (lf 140203773386943) (lf 13825851550) (lf 13825851550)) (node (lf 846773498580123812) (lf 1572928) (lf 846773498580123812) (lf 846773498580123812)) (lf 57729796874309) (lf 1585320401457250336)) (node (node (lf 119307817394325) (lf 3424537) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 57731273498665)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 118761551593620) (lf 8389533797)) (node (node (lf 1324083581899038754) (lf 3187075) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9445602264933595545776) (lf 68725718556749) (lf 1007667))) (node (node (node (lf 29138736029715) (lf 141303956250817) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 102815008792731) (lf 3375401) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (lf 16040845519) (lf 66527500509225)) (node (node (lf 123705863954585) (lf 3473751) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 136903762043093) (lf 69826572574767)) (node (node (lf 89464347826477860678582280) (lf 92369177608216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 111063963566275) (lf 139103322218701) (lf 8121024568)))) (node (node (node (node (lf 1335443) (lf 8255266875) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 109962437656616) (lf 58827831861283) (lf 58827831861283)) (lf 954875284611965122) (lf 69825364451407)) (node (node (lf 954862087519273109) (lf 3383707) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030833321) (lf 138551351017536) (lf 132503030833321) (lf 132503030833321)) (lf 129207314784459) (lf 15571132612)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (node (lf 104466222637226) (lf 139654083887216) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353737) (lf 136905372803241)) (node (node (lf 11476967587) (lf 3391845) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 52233044189211) (lf 9372026984762366017710))) (node (node (node (lf 147339658756124) (lf 1720444884832075838) (lf 147339658756124) (lf 147339658756124)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 31337759301653) (lf 3293455) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608782356) (lf 125358553464916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 761933) (lf 16040927463)) (node (node (lf 2214846491) (lf 3342661) (lf 2214846491) (lf 2214846491)) (lf 68723839311901) (lf 51132995510293) (lf 15973834954)) (node (node (lf 99517413531813) (lf 3441009) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744825) (lf 68725987057755) (lf 141303419314385))) (node (node (node (lf 3422724115) (lf 141304359002337) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 1785946) (lf 3154468903) (lf 3154468903)) (lf 12101532530700077006856) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638497305) (lf 123159932829786) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 66527500755017)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 52232641372183) (lf 8389533741)) (node (node (lf 127005338443943) (lf 3416479) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 123709890978005) (lf 1666398938913718322))) (node (node (node (lf 46732801187861) (lf 9482770506747171569856) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769480) (lf 7181475939)) (node (node (lf 120409073885339) (lf 3162411) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 128658162139236) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192783) (lf 136904835916005)) (node (node (lf 123708011454621) (lf 3391835) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 123709622493385) (lf 69826438291535)) (node (node (lf 92919941079177) (lf 105563317338136) (lf 92919941079177) (lf 92919941079177)) (lf 46734412128323) (lf 9298167940976811344076) (lf 17249018041)))) (node (node (node (node (lf 1122313) (lf 8389369917) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (lf 1026937276964864197) (lf 105784551419033653416149022)) (node (node (lf 1252017190694215698) (lf 3293449) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1080961229026328744) (lf 119860189937736) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 129207314768067) (lf 15369535652)) (node (node (lf 10805813403) (lf 3162431) (lf 10805813403) (lf 10805813403)) (lf 104466155389082) (lf 1080987069898653896) (lf 9150666052579048063144)) (node (node (lf 29139809902627) (lf 3359079) (lf 29139809902627) (lf 29139809902627)) (lf 35737953509409) (lf 122610379350219) (lf 1974385))) (node (node (node (lf 13691617436) (lf 14093884496544365527102) (lf 13691617436) (lf 13691617436)) (node (lf 368677) (lf 125356405981236) (lf 368677) (lf 368677)) (lf 1035941177416278210) (lf 9371950412022486253726)) (node (node (lf 10330428900450345598984) (lf 3277077) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447589) (lf 136353669906516) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 16040911015)) (node (node (lf 2080595991) (lf 3375433) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 12544200348022960848916) (lf 130857655943338)) (node (node (lf 810742502202319010) (lf 3391859) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557171377) (lf 51133398294557) (lf 1153054011731804368))) (node (node (node (lf 5570224147) (lf 141304358772929) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 1917034) (lf 7449468967) (lf 7449468967)) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 7969822190145161576584) (lf 3178785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023593) (lf 131956025983066) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 62129454227529)) (node (node (lf 53330676293663) (lf 3391829) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 1540282755446259734) (lf 13429788190295175299116)) (node (node (lf 126455515504802) (lf 3539325) (lf 126455515504802) (lf 126455515504802)) (lf 5033746499) (lf 121510733455565) (lf 2089191))) (node (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 138550948364346) (lf 62126769446959) (lf 62126769446959)) (lf 58829979623499) (lf 6913024067)) (node (node (lf 120409073868947) (lf 3309867) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116998273120665752) (lf 139653278580836) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62128917192777) (lf 132506789404873)) (node (node (lf 1008911880453079196) (lf 3342685) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691405471) (lf 119311307448473) (lf 140203907735787)) (node (node (lf 97318121808009) (lf 119856968712216) (lf 97318121808009) (lf 97318121808009)) (lf 55531042086981) (lf 9298167940976408625308) (lf 141303956185273)))) (node (node (node (node (lf 145140367032329) (lf 17181941948) (lf 145140367032329) (lf 145140367032329)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 118208171548823) (lf 3244301) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 128656283091016) (lf 3557187619) (lf 3557187619)) (lf 5436448843) (lf 57731273482311)) (node (node (lf 10805813397) (lf 3408193) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 5704933395) (lf 9150666052578913616040)) (node (node (lf 55528894341157) (lf 3506535) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238511067168) (lf 122060556427466) (lf 7584161873))) (node (node (node (lf 148439304618014) (lf 141304358756543) (lf 148439304618014) (lf 148439304618014)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 53332689952801)) (node (node (lf 119307280507029) (lf 3227927) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366442524820) (lf 123159664394326) (lf 103366442524820) (lf 103366442524820)) (lf 1695823) (lf 1908841)) (node (node (lf 10805829787) (lf 3490121) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 119311307415701) (lf 8389484645)) (node (node (lf 1026919682631073957) (lf 3539315) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 141300197728417) (lf 68725987057749) (lf 9445818464106941382832))) (node (node (node (lf 10403094675) (lf 141304224686305) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 2080894) (lf 12819243183) (lf 12819243183)) (lf 114912455598217) (lf 123709622460577)) (node (node (lf 50031738740763) (lf 3309861) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288703145) (lf 125359358771296) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 57731139051561)) (node (node (lf 10625612834976808796184) (lf 3539285) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298010295745849426076) (lf 122609976533143) (lf 69826572574823)) (node (node (lf 31338833158153) (lf 3441023) (lf 31338833158153) (lf 31338833158153)) (lf 97322144410151951708749891) (lf 139103053766813) (lf 2039929))) (node (node (node (lf 117110136283283) (lf 3260675) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333678124) (lf 117660629778496) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 12175256455500821782594) (lf 106993846205060452603936802)) (node (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 138553901154406) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 114912858317001) (lf 128108608430249)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 136904298930329) (lf 132507192058031)) (node (node (lf 6789194545579406164104) (lf 128653061865496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 53332690034719) (lf 8523849851))))) (node (node (node (node (node (lf 548883) (lf 8523833435) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 1376296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 69825498701855)) (node (node (lf 810733705035423890) (lf 3482023) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 132503030849705) (lf 128655746220096) (lf 132503030849705) (lf 132503030849705)) (lf 129206509478091) (lf 6778560549)) (node (node (lf 2214830101) (lf 3277113) (lf 2214830101) (lf 2214830101)) (node (lf 105016045559963) (lf 139653681234026) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556937) (lf 136904835899561)) (node (node (lf 3422904355) (lf 3162467) (lf 3422904355) (lf 3422904355)) (lf 9371810785588751483038) (lf 9150562459341049888920) (lf 140203773485263))) (node (node (node (lf 368669) (lf 2089087) (lf 368669) (lf 368669)) (node (lf 1053937981860438178) (lf 102266661453876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027664488512367419458) (lf 140202833862815)) (node (node (lf 1253401) (lf 3211535) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 117661971955796) (lf 33538661834773) (lf 33538661834773)) (lf 663629) (lf 13208337187768711561254)) (node (node (lf 14832607389) (lf 3178821) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 6107586579) (lf 61030076801067)) (node (node (lf 99517413499043) (lf 3285391) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744829) (lf 1810525) (lf 132507192074417))) (node (node (node (lf 1204243) (lf 1153061708313116862) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1638472) (lf 1433647) (lf 1433647)) (lf 12101532530700077023300) (lf 1585320401323032608)) (node (node (lf 101715094446217) (lf 3490073) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542185) (lf 136353804124246) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 66528037642343)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 120960574849172) (lf 7584129101)) (node (node (lf 1324114368627269666) (lf 3219847) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 9445602264933595545760) (lf 68725718556701) (lf 811091))) (node (node (node (lf 46732801122323) (lf 141303956119745) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 120407194837147) (lf 3408169) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 138553498501216) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125297862) (lf 108807751488355205487820872)) (node (node (lf 123708011454623) (lf 3490135) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956091) (lf 136904298930391) (lf 69826438324327)) (node (node (lf 89464347826477860678565896) (lf 98966247473176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 139103322218653) (lf 8121024568)))) (node (node (node (node (lf 1597587) (lf 8255135803) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 116559507521576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878649893058) (lf 69825364451359)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (lf 120410416439491) (lf 15571132580)) (node (node (lf 6241361941) (lf 3506491) (lf 6241361941) (lf 6241361941)) (node (lf 104466222637210) (lf 138555109113976) (lf 104466222637210) (lf 104466222637210)) (lf 1008921229322191048) (lf 132506789159081)) (node (node (lf 11476983971) (lf 3424613) (lf 11476983971) (lf 11476983971)) (lf 35738356228129) (lf 51133398278171) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 1720444884831944766) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 117659824472116) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 31338296188951) (lf 3326223) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 126458065109076) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 131407277777063)) (node (node (lf 2214846487) (lf 3162439) (lf 2214846487) (lf 2214846487)) (lf 68723570810925) (lf 1531274456545771588) (lf 15973834922)) (node (node (lf 125905692598437) (lf 3457393) (lf 125905692598437) (lf 125905692598437)) (lf 106115691323553) (lf 53332555816989) (lf 141303419314353))) (node (node (node (lf 5570207763) (lf 141304359002305) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 1835104) (lf 4228243499) (lf 4228243499)) (lf 114912455614661) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3244315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279119913) (lf 125358956118106) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 14966841503) (lf 3211601) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 1540282755446358086) (lf 8389435469)) (node (node (lf 127005338427555) (lf 3441021) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 123709890977997) (lf 2089209))) (node (node (node (lf 10182836931263069331474) (lf 9482770506746634698944) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 8560262142083443753096) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3195179) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614182553) (lf 131956697071716) (lf 136901614182553) (lf 136901614182553)) (lf 53331750395977) (lf 128108608659657)) (node (node (lf 123708011454617) (lf 3440987) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 136904298930389) (lf 69826438291503)) (node (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (lf 55531042021443) (lf 8265136760400524181660) (lf 16712016089)))) (node (node (node (node (lf 40134926082057) (lf 1711436586065559612) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 105785658228184424664121374)) (node (node (lf 1252047977422446610) (lf 3326217) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1080969475564880044) (lf 123158724870216) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 981897982156300482) (lf 127558718357668)) (node (node (lf 10537361557) (lf 3277119) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 5839167571) (lf 8855486620552901755048)) (node (node (lf 55528894275619) (lf 3408231) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238779568176) (lf 122610379350171) (lf 7584211049))) (node (node (node (lf 385055) (lf 17249067247) (lf 385055) (lf 385055)) (node (lf 499757) (lf 126455917625396) (lf 499757) (lf 499757)) (lf 1035945575462789314) (lf 1843297)) (node (node (lf 10330428900450345582600) (lf 3326229) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3408201) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 1531274456545656852) (lf 7584178277)) (node (node (lf 1026915284316102818) (lf 3424627) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 141300197728441) (lf 68725718605901) (lf 1153054011731804336))) (node (node (node (lf 3422773267) (lf 141304224751857) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 1966192) (lf 7449600047) (lf 7449600047)) (lf 128107668906183) (lf 141302345490593)) (node (node (lf 7969822190145161560200) (lf 3211553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023577) (lf 136354072559706) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 62129454227497)) (node (node (lf 53328528777241) (lf 3424597) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401697964) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 1384489) (lf 3359103) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 139103053766869) (lf 2089175))) (node (node (node (lf 117108257235091) (lf 3195139) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 139650460008506) (lf 35737416605737) (lf 35737416605737)) (lf 50033081278531) (lf 6913024035)) (node (node (lf 837756402579759250) (lf 3309873) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 128658296356966) (lf 1531963) (lf 1531963)) (lf 12396644407632502292552) (lf 132506789404841)) (node (node (lf 1008911880453079192) (lf 3211615) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 140200686117051) (lf 136903762026649) (lf 132507192090831)) (node (node (lf 128104984289445) (lf 123155503644696) (lf 128104984289445) (lf 128104984289445)) (lf 11953940561512800755778) (lf 1826911) (lf 141303956054201)))) (node (node (node (node (lf 110512261243017) (lf 140754468700348) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 86871620378770) (lf 3260685) (lf 86871620378770) (lf 86871620378770)) (node (lf 3557187603) (lf 131954818023496) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 61029808365639)) (node (node (lf 12684894365) (lf 3440961) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 6107619411) (lf 1925227)) (node (node (lf 10773348923201055662114) (lf 3309929) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11806208974138999439392) (lf 122060556427418) (lf 7583965233))) (node (node (node (lf 1433759) (lf 17114718431) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 1585320401457348688)) (node (node (lf 119307817394327) (lf 3277079) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167217803412) (lf 125358687682646) (lf 101167217803412) (lf 101167217803412)) (lf 5436465227) (lf 62129454243941)) (node (node (lf 10805829783) (lf 3539273) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 121510330671253) (lf 7181475885)) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 53332555767837) (lf 1153054011328954544))) (node (node (node (lf 10403111059) (lf 141304224686273) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 105565599039546) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 9445746397716005191888)) (node (node (lf 50031738707987) (lf 3162407) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288703129) (lf 126458870415456) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 66528037642313)) (node (node (lf 10625756967207516225564) (lf 3359063) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9298023808193998979228) (lf 14430036119) (lf 62129856897103)) (node (node (lf 57728185999397) (lf 3473791) (lf 57728185999397) (lf 57728185999397)) (lf 13356277955) (lf 123709890928845) (lf 991336))) (node (node (node (lf 99516339658901) (lf 3326211) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526761) (lf 119859653066816) (lf 97318524526761) (lf 97318524526761)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 2214830107) (lf 3473717) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665754) (lf 139653412798566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132505178595533) (lf 136905372803301)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 136903761928345) (lf 140203907735759)) (node (node (lf 8560118009301034123428) (lf 131951596797976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 53332690001999) (lf 8389615723))))) (node (node (node (node (node (lf 548899) (lf 8523833403) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 954848893111279762) (lf 3514795) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 132504104607919) (lf 131954281152576) (lf 132504104607919) (lf 132504104607919)) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 4093911069) (lf 3359035) (lf 4093911069) (lf 4093911069)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (lf 132505178579145) (lf 128108474212521)) (node (node (lf 6644129827) (lf 3195235) (lf 6644129827) (lf 6644129827)) (lf 1144019871287591070) (lf 9150593986187843141784) (lf 140203773485231))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 1053944579064430763) (lf 105565196386356) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027736546106405347394) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3244303) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286613) (lf 119860995244116) (lf 33538930286613) (lf 33538930286613)) (lf 6241755205) (lf 13208364209916567142438)) (node (node (lf 8117414157133615939732) (lf 3195205) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 1744981) (lf 109412288176132714901618730)) (node (node (lf 125905692565667) (lf 3309935) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389105) (lf 53332555817045) (lf 141303419363537))) (node (node (node (lf 1543675923) (lf 141304359002361) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 1736788) (lf 3288719399) (lf 3288719399)) (lf 12101532526851584983048) (lf 123710025212113)) (node (node (lf 119309428007061) (lf 3522841) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 138552827412566) (lf 35737953542169) (lf 35737953542169)) (lf 7449731147) (lf 62129454243913)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 1761367) (lf 7584129069)) (node (node (lf 96218610196643) (lf 3375485) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595480224) (lf 105180088500219139439820828) (lf 811059))) (node (node (node (lf 29139004497941) (lf 141303419248833) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 102814874558611) (lf 3424553) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288604825) (lf 139653010145376) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 108807751488355205353373736)) (node (node (lf 106113677893785) (lf 3539287) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 136903762043081) (lf 69826438324303)) (node (node (lf 97318121824421) (lf 1245208) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 139103053717709) (lf 17249018089)))) (node (node (node (node (lf 1597603) (lf 114248139091603012690067514) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 117659019165736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276696404162) (lf 69825364418639)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607913) (lf 116561655005256) (lf 132504104607913) (lf 132504104607913)) (lf 129206509461699) (lf 127558718357668)) (node (node (lf 6241624093) (lf 3522875) (lf 6241624093) (lf 6241624093)) (node (lf 855787295844155546) (lf 139654620758136) (lf 855787295844155546) (lf 855787295844155546)) (lf 1080978823360118984) (lf 136904835670185)) (node (node (lf 93469629776035) (lf 3457381) (lf 93469629776035) (lf 93469629776035)) (lf 35738356162593) (lf 104576584825608357357961290) (lf 9372026984762097385646))) (node (node (node (lf 1679517) (lf 14093884496544365527102) (lf 1679517) (lf 1679517)) (node (lf 368683) (lf 119858847760436) (lf 368683) (lf 368683)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 18143619751945) (lf 3178773) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363464594523139899412) (lf 128657088397396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 15638257831)) (node (node (lf 4228128799) (lf 3227975) (lf 4228128799) (lf 4228128799)) (lf 68723570810909) (lf 1531274456545771540) (lf 130857655943338)) (node (node (lf 125906229469349) (lf 3482023) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744817) (lf 51133398294605) (lf 132506789224625))) (node (node (node (lf 1812127763) (lf 141304358904033) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1867876) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 141302345490649)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119897) (lf 126458467762266) (lf 66524279119897) (lf 66524279119897)) (lf 100949364644900102929465414) (lf 57731273269289)) (node (node (lf 8191210140627843104918) (lf 3342673) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 1540282755446358038) (lf 8389435437)) (node (node (lf 126455112851618) (lf 3473789) (lf 126455112851618) (lf 126455112851618)) (lf 5033730115) (lf 139103322218715) (lf 2040039))) (node (node (node (lf 10182981046451145187346) (lf 9482770504547611443392) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737416622121) (lf 131953878499386) (lf 35737416622121) (lf 35737416622121)) (lf 1663051) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3244331) (lf 120407194820755) (lf 120407194820755)) (node (lf 864792845361676440) (lf 136354743648356) (lf 864792845361676440) (lf 864792845361676440)) (lf 62127843418185) (lf 128108608659625)) (node (node (lf 864779649745649816) (lf 3490139) (lf 864779649745649816) (lf 864779649745649816)) (lf 11732417495893935505438) (lf 123709622493337) (lf 110620845065368920025317422)) (node (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 46734412161093) (lf 9298167940976811344028) (lf 16712016057)))) (node (node (node (node (lf 145138219417609) (lf 141304224522429) (lf 145138219417609) (lf 145138219417609)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 87421443301523) (lf 3178765) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080969475564880040) (lf 125357748158536) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 12684861595) (lf 3350935) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 6107603027) (lf 9150634525732254580904)) (node (node (lf 29140078370853) (lf 3424615) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779568160) (lf 121510733373595) (lf 7584211025))) (node (node (node (lf 647199) (lf 17249067231) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 128654940913716) (lf 11879686315) (lf 11879686315)) (lf 1035945575865450695) (lf 53332690051153)) (node (node (lf 88520954929301) (lf 3162391) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 15503777959)) (node (node (lf 6375596059) (lf 3424585) (lf 6375596059) (lf 6375596059)) (lf 106115557187741) (lf 121510599237829) (lf 8389533803)) (node (node (lf 1026919682362613922) (lf 3473779) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115557105825) (lf 68725718605853) (lf 1085498367650955440))) (node (node (node (lf 5570256915) (lf 141304224751841) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 2031736) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 66527500738633)) (node (node (lf 53330676293661) (lf 3473749) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697948) (lf 14967054551) (lf 62129856929895)) (node (node (lf 31338833174565) (lf 3383707) (lf 31338833174565) (lf 31338833174565)) (lf 6644359235) (lf 121510733455517) (lf 1892567))) (node (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (lf 58829979639883) (lf 7181459523)) (node (node (lf 981871590655615122) (lf 3375413) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638710399027) (lf 131956831289446) (lf 34638710399027) (lf 34638710399027)) (lf 12396716465226540220488) (lf 136904835915977)) (node (node (lf 1008911880453062808) (lf 3318163) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 140200686117039) (lf 136904298930377) (lf 132507192090799)) (node (node (lf 128105521160357) (lf 125354526933016) (lf 128105521160357) (lf 128105521160357)) (lf 112713432342723) (lf 53332690034775) (lf 136904835801273)))) (node (node (node (node (lf 11275534473) (lf 140754468700348) (lf 11275534473) (lf 11275534473)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 56630687899719) (lf 123710025162959)) (node (node (lf 117657945956498) (lf 3293453) (lf 117657945956498) (lf 117657945956498)) (node (lf 3959840803) (lf 136352864600136) (lf 3959840803) (lf 3959840803)) (lf 630859) (lf 61029808365607)) (node (node (lf 14832378013) (lf 3522881) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 5839151171) (lf 7449960491)) (node (node (lf 95119098552483) (lf 3391851) (lf 95119098552483) (lf 95119098552483)) (lf 106115691421881) (lf 999920078253801626) (lf 13577312605488242360368))) (node (node (node (lf 1695903) (lf 17114718399) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 57729259987013) (lf 1585320401457348640)) (node (node (lf 101715094462601) (lf 3375385) (lf 101715094462601) (lf 101715094462601)) (node (lf 103366241058964) (lf 126458199326806) (lf 103366241058964) (lf 103366241058964)) (lf 5436465223) (lf 66527500755045)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 120960776315076) (lf 8389484621)) (node (node (lf 56627600613411) (lf 3449251) (lf 56627600613411) (lf 56627600613411)) (lf 141300197630113) (lf 68725987057741) (lf 1007715))) (node (node (node (lf 84672462880915) (lf 141304224555201) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 8302034753247350751392)) (node (node (lf 10404224882845128286226) (lf 3227943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184565) (lf 128657893703776) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 66528037642281)) (node (node (lf 123705863954589) (lf 3408215) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 999917878962077846) (lf 62129856897071)) (node (node (lf 89464347826477860678582308) (lf 3506559) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 139103322218709) (lf 8121024568))) (node (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 123158187999296) (lf 106114751783085) (lf 106114751783085)) (lf 12175328519692063703115) (lf 6778806341)) (node (node (lf 1946378261) (lf 3506485) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124558541550600218) (lf 131957099724906) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709085573321) (lf 132506789388489)) (node (node (lf 6644080675) (lf 3440993) (lf 6644080675) (lf 6644080675)) (lf 864796144299262110) (lf 9150593986187843240136) (lf 140203907735727)) (node (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 69825498701911) (lf 8389615707))))) (node (node (node (node (node (lf 141841429446674) (lf 8255266907) (lf 141841429446674) (lf 141841429446674)) (node (lf 58827831877675) (lf 105564391079976) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751766697) (lf 136352327729216) (lf 106114751766697) (lf 106114751766697)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3391803) (lf 6241394717) (lf 6241394717)) (node (lf 105015911211163) (lf 138554572243056) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353741) (lf 136905372803273)) (node (node (lf 11208532131) (lf 3375461) (lf 11208532131) (lf 11208532131)) (lf 1144019321196232862) (lf 1794139) (lf 9372026984762366017742))) (node (node (node (lf 630829) (lf 1720444884832075870) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 109963242962996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 13745439023113) (lf 3260687) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782372) (lf 123159530176596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 630853) (lf 13208364209366475784230)) (node (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 51132995624981) (lf 131407411765419)) (node (node (lf 125906229436579) (lf 3375473) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389089) (lf 53332555817037) (lf 132507191877809))) (node (node (node (lf 1812111379) (lf 141304359002353) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1753174) (lf 7449485359) (lf 7449485359)) (lf 12101532530700077023240) (lf 141302345490653)) (node (node (lf 101715631349897) (lf 3162395) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023605) (lf 139652339056726) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 62129454243881)) (node (node (lf 12819095703) (lf 3457359) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 52232641470535) (lf 8389533773)) (node (node (lf 127004935774371) (lf 3391869) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933327044768) (lf 105181121531399715726917660) (lf 679987))) (node (node (node (lf 46732801155093) (lf 9482770506747171700960) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 8560262138234951729288) (lf 6913040483)) (node (node (lf 120407060603027) (lf 3457321) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184553) (lf 126459138850916) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 132506789404901)) (node (node (lf 123705863938201) (lf 3359067) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 119311441666201) (lf 69826438324271)) (node (node (lf 101716168335525) (lf 102264782405656) (lf 101716168335525) (lf 101716168335525)) (lf 55530236715075) (lf 139103053717661) (lf 17249018073)))) (node (node (node (node (lf 13020446866) (lf 2072701) (lf 13020446866) (lf 13020446866)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 1026937276964839618) (lf 69825364418591)) (node (node (lf 47830836387863) (lf 3227913) (lf 47830836387863) (lf 47830836387863)) (node (lf 864788446912544936) (lf 117661166649416) (lf 864788446912544936) (lf 864788446912544936)) (lf 129207314800843) (lf 127558718357668)) (node (node (lf 85837127663781805736280084) (lf 3277117) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366643761306) (lf 139654889193596) (lf 103366643761306) (lf 103366643761306)) (lf 1080987069898670284) (lf 9150666052579048063176)) (node (node (lf 1351717) (lf 3506533) (lf 1351717) (lf 1351717)) (lf 35738222010401) (lf 104576584825608357357961242) (lf 9372022478413690945710))) (node (node (node (lf 1679533) (lf 1720444884026638398) (lf 1679533) (lf 1679533)) (node (lf 401453) (lf 123157382692916) (lf 401453) (lf 401453)) (lf 127007486189767) (lf 9371954918370892693662)) (node (node (lf 10330428900450345598996) (lf 3227925) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608667668) (lf 131955623329876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 6375612447) (lf 3342663) (lf 6375612447) (lf 6375612447)) (lf 95507501207548606221221916) (lf 1531270608053633044) (lf 15772237994)) (node (node (lf 125906229502117) (lf 3359091) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744801) (lf 68725718605909) (lf 141303419117745))) (node (node (node (lf 3422740499) (lf 141304358904001) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 1884262) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 123710025179297)) (node (node (lf 7969822186296669536392) (lf 3490077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 128657491050586) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 66528037642341)) (node (node (lf 1318945) (lf 3375445) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 1540278906820018198) (lf 13429734147099646853164)) (node (node (lf 126455515512999) (lf 3506557) (lf 126455515512999) (lf 126455515512999)) (lf 6644342851) (lf 123709890977949) (lf 2040023))) (node (node (node (lf 86321931657363) (lf 3162371) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 136351925076026) (lf 62125695688745) (lf 62125695688745)) (lf 50032947060803) (lf 7181492323)) (node (node (lf 120409073901723) (lf 3260715) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120764072) (lf 138553766936676) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 62128917192781) (lf 136905372803303)) (node (node (lf 1008894837821505688) (lf 3277149) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115691405487) (lf 136903762026697) (lf 132507192090855)) (node (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 55531042054213) (lf 9298154428528259072156) (lf 141303956185305)))) (node (node (node (node (lf 145140366901257) (lf 17181941980) (lf 145140366901257) (lf 145140366901257)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3195149) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 61029942616163)) (node (node (lf 14832345243) (lf 3375425) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 5704933443) (lf 9150666052579047833768)) (node (node (lf 55528894308389) (lf 3457383) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779502624) (lf 122610245001371) (lf 7584210993))) (node (node (node (lf 647215) (lf 17249067199) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 131953475846196) (lf 11611234469) (lf 11611234469)) (lf 1035945575865442498) (lf 53332690051105)) (node (node (lf 101715094462613) (lf 3211543) (lf 101715094462613) (lf 101715094462613)) (node (lf 103366442524836) (lf 119861129461846) (lf 103366442524836) (lf 103366442524836)) (lf 990906280989769924) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 3457353) (lf 4228112407) (lf 4228112407)) (lf 139101174472891) (lf 121510599237781) (lf 7584178253)) (node (node (lf 1026919682631049378) (lf 3506547) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 141300197728433) (lf 53332555767885) (lf 1153054011731607728))) (node (node (node (lf 10134659219) (lf 141304224751809) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 2064508) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 123709890896033)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308769138242289688) (lf 139652607492186) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 13893198023) (lf 66527500738601)) (node (node (lf 53330676293657) (lf 3490133) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401632412) (lf 14564384919) (lf 69826572574827)) (node (node (lf 31339370061861) (lf 3408255) (lf 31339370061861) (lf 31339370061861)) (lf 6644392003) (lf 139103053766861) (lf 139654621610198))) (node (node (node (lf 117108525670547) (lf 3227907) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (lf 58829979607107) (lf 7181459491)) (node (node (lf 981886983952629915) (lf 3391797) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (lf 12396716473473078771788) (lf 136904835915945)) (node (node (lf 1335331) (lf 3342687) (lf 1335331) (lf 1335331)) (lf 140200686117023) (lf 123709622395033) (lf 132507192058063)) (node (node (lf 101716705222793) (lf 126454038577176) (lf 101716705222793) (lf 101716705222793)) (lf 117111478853827) (lf 69825498701915) (lf 1153058409375531192)))) (node (node (node (node (lf 13423018121) (lf 16980345020) (lf 13423018121) (lf 13423018121)) (node (lf 129205167022243) (lf 139649252048936) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 123710025162911)) (node (node (lf 117658348617879) (lf 3326221) (lf 117658348617879) (lf 117658348617879)) (node (lf 3959840787) (lf 138551887888456) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 13208364209916567371846)) (node (node (lf 12684861589) (lf 3547567) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 5839151123) (lf 7181459531)) (node (node (lf 99517145063587) (lf 3309933) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421873) (lf 120960977551514) (lf 141303419363561))) (node (node (node (lf 1695919) (lf 17114587327) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 1523770) (lf 12684992677) (lf 12684992677)) (lf 57729796874311) (lf 12986944728738600452128)) (node (node (lf 101715631349909) (lf 3408153) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163456660) (lf 128657222615126) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 57731273498697)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 120960776315028) (lf 8389484589)) (node (node (lf 56628003282983) (lf 3162491) (lf 56628003282983) (lf 56628003282983)) (lf 7121298999747529801888) (lf 68725987057693) (lf 1007699))) (node (node (node (lf 1220629) (lf 141303956250849) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 119311039013001) (lf 9445746397716005191840)) (node (node (lf 10404368998033204142098) (lf 3309863) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973658265) (lf 131956428636256) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 62129453998121)) (node (node (lf 106113677910169) (lf 3424599) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244527) (lf 123709622509781) (lf 69826572574799)) (node (node (lf 89464347826474012186542088) (lf 3539327) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 123709890928797) (lf 991288))) (node (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 125357211287616) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455107) (lf 6778806309)) (node (node (lf 4093878299) (lf 3522869) (lf 4093878299) (lf 4093878299)) (node (lf 94905178115550791936065562) (lf 136355146301546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132505178595529) (lf 132506789388457)) (node (node (lf 2886000675) (lf 3490145) (lf 2886000675) (lf 2886000675)) (lf 1144019871287689390) (lf 8265118743802991411352) (lf 131407411994831)) (node (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 53332690001951) (lf 8389615675))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c3944ce9932e1a7a673c8011051339620e8ce38a961a7c670c99712c1337e654882699bb276c3ce89ab935a26aa66dc4f10885336620e8cd7995633042a54cd589261cba669c6fd16492eae0d686ed0d1d255e4ab8bab055133461b18828999f1d6420e8ccd9842209a452c8a50071332e37386889993216c3db4cc797ee18f24bfc98112fd322600580f119113316249872899871ffc18e881291cf1ffc4734cc192b625e24e9c9d313aa269a65fc78d0e5132f66158812997730ac4134cb98c7a204c65bc9c712f532d63aa8cb38cde1a7a178c07905790bbe177807f05e132c60cb8684992720046494b95972a00e2657c6db0fb532b603382aa995713c431d4ca993b226564de8994994f065c1538ba5170932964ee8bb30a5525464ae89c9136121fe43f89509947144c20e83ef0a962d8c2954ca185a61f7a64fc3131025221644289571919307e60f8c8c993b055c31e4c9b8dc21f8264cc5130a55325e2788c958bea18ea649c757104d324636a87da991f0c4c40f4c8d8a2614b2645c6bd0fc1322624a85a0990f0d8c5e34c85908e206248ec847102d221e443891c99071074640c7630d3d31fe2fe882698fb1af43ed4c7b883a1a8a63cc6b90fb531de3b186a098eb1b5c3ed4c738a3a21ba638c5bb0a2e146459c4b598ba6205a439c9c310e521d643a83eb16b12d265a4803888f31c9424e847898df01941544bd380ce2f4a636c2c7052e0c541534895912a00a2635c51318d3019c2964c67859a1f7a438c29b10df21c44374c65883a152a631c9cf176614b2630c3251025317e03382a8841300e43b688a912ea2692103c2070412163c2c680d701b611dc2388b38905b0d8c416493d938224f21aac3dd095a103a1a9c35500560d4a62ec85b18b720645e58bb498b3141c3dd4bb586962ed262bc4b10d11315662a85e1102d315640b88190bc62ed2629cb7d0925314625a84088acb15945498563151d15962b285751571313e25a840e989b2aec35d8abc9897205c40c834916a1312616480130165311e6228a970db22852622c6bf0d8228225a8c5d916a1310e26d84cf0f7131063bd84ff0f7130fe172816b01a130f62bb8662984b0d1c15c48f7984a23da5bdc77916f530ee14683c098730b1c3ef4c378f7630d612d87b098670684345487f90fe25ec31e4c31838a07fa49bc9ad126d30be0d3868a985b08fc0184c2b973e2712614c759176d309e1898818984b27244714c238bfa2fe4610cb970a95257e4de895e983f2d8c2a5495b93aa256a60ec23f0575244e01c836d114e268c4894c1b869a206260cc41d0d3d305e19b85cd103930562e9881e977706b45dd48b5916a27044684bed897e2fb25e0c2d91781304e19882b691570b6414683be90fb00e443e88aa98230c7417d4991932227544984c0f92a227244bd4c0d8ed2209a605c33d103d3026078831091cb26f44724c07973e261a602cbb11709300e01884070d21220644088f8980322044a94bff8eb22ff6333869e97f7199c3ac86bb0d412fe62fe882a97ef2e7c4bc4bf597d622fa5f9c26300812d565aa89d297e32fac48c4bef8c822fb6260882697d7272447b4be9926626264e48988918726044614be7880214f2463c9c1118d2f960a58384899720ac265882897c700e406f88a31193270c4644be1911223d25efc54b0992209a444c88913a620aa5eec28d078d2f6e19e830a97b30ad43484bd7835a1c143454bd5880e00c25e9c5130a5d239e18b88129107220c4734bd19092205a5e7c7c911ea27544d74bcd866e20625e5c5e5102d271e4e489c697930dcc5974bc78bee20aa5e2c33d10312f0e0d6868a97830a341e44bbf90ae20625dec5c90b3523fe44388fe97771bfc3454bb98efa01025dbc88913a620a25dac34900612ece4428956976314bc4c6c98d135a25525d7c2ab175b255c5d5c98111f92ea64998ba7939225425d2cb6711f52e8e16c8ba1835a07ea5cfc9d513a52e761fc800e973716a440948dd937623725ccc2f9120b22244824939910a24e25cbc95f137a27625cac8a5125b26ec4964b938cde1f22302c51b0c0a10842a54b918b4616325c7c34710312e3646688ef934623ba5c5c297063a0a9a5c4c9d513212e1e25a8030970b0fbc3424b83857a2e061a28b7f868600c25bec4af102d2dee3bb804096f3099c0204b77841e0c325bac37b06f201025b9c9f300ce28ba4cbc9ad132d2dc602f852c96c322545b04b6f82460c2a5b6c30b0296166a5b5c0f10b352da626c804096cf220c4c64b6587de14aa5b1cb5512b52d863a2802896bf20cc40c4b5d8c562d6e314804096b321cc0034b5780c614b25aac889129d2d4e34886890e0606c25a8c5d700612d3e1a0833f00612d36244803096971e0c0204b4991462d1e0148875112d2d16132804096871d543504b418e662b7259fc87100c621be4378006967b12443974b3b80d22ce6003802910de270444a4b37927a27044a44b35867e207a599c48f166318a42cc4b2f86620c2a596c42709160f82595c007007221cc4e188a29653228c01c48819102272a593c3dd0e512c9620286889647294c590ca4f163f1b0c3ed4b1d94661b0c51b4b1b858e290258cca41162f0b445014b1594820b1c5104b1396262bb457b86bb16092c4e5898ae70d862baa589c6bd0d9e2bd2588c1130061) (ReplayFast.packedGroup 6 0x1276261849d08f522d645a8a4c92570fcc491892b10de19cc2124df18a961534261843b0c7625e45cf882b1bdf0da467c48b5949222d45014de992d2275a45acdc5148e22d45254de596fa0f8425a88169bb7168c40b48b58a2a0a5c2d28de912ba25ec2a5854d0c7618f425e812b1bb60b0c16488b50b1e25ac4a98de5119d22d609580d701b6056445a80909bb712f40cb85151bde19ac3368de5129e256448f88ff0b1e163467b80d701b612646ed4de58cda19ac333852b191a0fbc0318de49bdf065c28a8297119e24843e4896b176623fc2c7858d191a26bc67b80d70932019c18c8ded82b237ae43d88d49bd3169428a8297174e2fac4b389690a5632344d7858f0b1a199c335866d0cd20fbc1f8806900ce018c06c8de70a96256c4bc863b0c7a12ec0ac847b128623526f3c4c31bcb1094003892e9bc71f3455e4de18b6e377e1f8852a9bbb373452a4ddb86322ce26ecc8d102b1375e28a85a50c7618f45f6889b11aa056407d81030b1e14b46eac95312d52f861b18be1135d374e4648b289ba3374416882c71401374650382cb1449373e50182cb144137365018a211b970b2c3ef49af862a26ba6e4c8051006298a6e3c8051b4537166e28dc71592181c55c4dc78bee17f455b4dc595ca2b1c2fa8ad69b8708443964dc195c216a45694dbf89a613742344dbd89de13a45a44dbb88aa116c3da4db981020d1415c42d594060b544f24db78a760f742cf4db594a236ce39c8a4c9b630984132818c9b5f2bb439c8afe9b5b087c3954dab89b21ca26d4c7ff0ff629aa6d3c149013d369626e843698ef19bc63b4da3947e36861c0882a9b3f294c6498a509b3b2c0c39c8af09a27344c57e873915d5366e270878d1b3300ec3174d978ffe1fe45394d95829202826c5ca03059e2792689c7350e822ba2662ca4d137228825ffc541024214f24eac7fd0ffe298a4e4c291138708d439549b7801226da4e0ccc30e8228c24dfc02d01e526f634889838312260a4ddc6dd0fb926e60cb8b8a936f01e44dac2bb057208fc0d949b3892212242c8840b0a7926be14b82c3135b065c15349a389220f824c2c157059e0e6a4c1c237036126065938407198925d642e8c5492db1aec5ff491584aa362a014c9150051001e48a80069127245444948b3922a22ca01cc975007122464ba88909137268c44d487b934621ea43cc9a310f1250e4d1894290ef26ec43b49019376240246bc9bb11ad22e64dd88b8915f26ec457488f9376223a33cc9c30cf124fe4e1893e91d7270c475480d9382203244fc9c1113d24464e0891091d3270447448db9382236a467c9bd119d25a64e48d1287b327241ec4967939225a2483c9c9120d22a64ea88a8923f27544b3490d923e2432462c91f1189043e4c0810e92c726044b649479302258a266c9ad099920364df880c8f9326e43e44921936e1f22467c9b30f9122a64d787c8914f26d43e44679930a19e244fc9830cf113364a384cc87b324841ec410f919e043a01cc8a90071226e45380388053227c0144899913200a243dc89b0051001e43d800690f321e4003487790ee001a103c809040d329e36c8ca69b27216c625482d900a20b26a6c2eb1a99350e1758d429b231fe44144d49846e35225e6c8571799363e16e8c1299f712b467d4d8d833e06a41114d8b846a0a4a6c4c157058a0e526c3c1230be200bc1ad4b93803603422c1c6610cb605ac2c149b1939226c45c94d85891e1ca26c1c4e109a61ee26c0c7b309aa1eea6bfc7530f6535f6247877f0e5135ee24784e29af333cc5fb86409aef006c0694d75973e324a47cc9bd11f126760d5868a914727244ce48978ff2359c3b280391146270c44b873f0e7a00a26b9c20f04d135c639484ad0d1135be0a2830a9adb141c3304d6b80c202ba6b4c217061122864508038996710746594d678b7e0cb44094d658c0620aa6b1c065065a0aa26b0c10b0551357e6ae830a913b00a44ba889c9abb03ac0074d5b8b522a926acc6590f75355e09f83c69aab271c4ae4d538e6a2aca6a8c88d10e721cc00349279376249a6a7c94b124b270c4924d4d8e1a15ec3fb4d4b80b2044c0434d49831206da6a3c01b019135160c583089a87006c2bd80d09a8308dc1844d3f88061a4a346c1a10d1934f63b188269a77087c1844d3987f21a220b7c139022205ba69bc16301de053269ac733155934ce14687b29a63146c5524d2f90ca14243dc4d2d8a0a1ed2695c0311a53100c3444d2780722284445492b938224aa692c82907030d8c520437f870200ec1bf4d238d921f6a690c60f1055347e3e087c519d220a268ec5e70bca00c22f1c5e10bc600c268dc5fb0c8212f42a54d19805a00bc1a84d1785760adc08f80849a2b29ac18b8a829a2726c43e44d118df629325f4cbe90889343e141877d0f71343652f8a5d14c6342e28a8b649a130ddc0204d0784b21eca682c2590f6d340e14b8a3e9a03158429f4cff86ea010267ec6670cd22bca450c9c1114133ee1ee849492a31f244a8854a99f300e404888a7134622ea67bc297054d2636295898d0d092ea635d83ef08862ea42954cf5814a3232679c7f918fd22160338885139d33c610f872e99df30042954953937a254a676c4910e5115262a48446931726f44c548c1937a2302674cce913b532c633386c1196124d64de893499d7)) (q (ReplayFast.packedGroup 6 0xc6c03482a89c23127470888051cae2c3a708c49d1c22396452b4e63855203f417d4e61919223ac10682ff008e037a72fc01308913976373868a9cb32d6472c8ab09cb7056431f4e599b96282a708c49d1c22295a707c9df110e275c48389d911f20a5c1b183151c1d38467088e5796b22ad2708cb59141638442fe87cf15452f8e1268be29c230a5c2c38c4b14ee0d8c18a82c31c2220aa706c0471c19395626c8cfa9ca32fe472882fa893b12745104ddf8b5a377a728c90d13bd2ebe37486fb15b61d6456f449d893a39445d74e538b7616dc5a34e27852e389a728cdcb1405393e1e783f2974b2e941554baf8f9e295217bc5a50a2a0a5c164806718d2253c4ac891f11fe163c17b82a887af019c5d78c68800f0f5c5f086690cda21cc00388d3128a056431f8499097611ea726c5170a3221ba725c2e913c9392653f86e91501391e4ec88f9184e33da291c52310ed391616887dc9c871b5c3ee4e418e662c2271fc5f7149138f633a852112d138ee0ac86429c7306fc0de8b2a9c6f1f6c52a4e3589d618ea719c3e30d1138c662b850a9c5f286c70b8b049c5b09dc1c94e27863237e60ca82a6930b09dc4c24df7949217dc525476d8eda37d668e881699af148c29080d91655314e57e84f115311db640c823f04721a44395872f07fe136c629449d893a1db466b8a569be7144c4ec89dd12a6257c6fc88ce99af335c6f98b0d143e372c51e4df399ae37d46f98dc519ae37dc7134e2592fe18ea6fbc6b91bee1f6c51c4df78d7238946fb87db15c1389635c87db15a537de14b86b90cf6146c6fb88271c5a1d4c7058e250fb62bfa6fbc51b13b227744a9895f119e25fc2a587db156216946fb4e2d8d72209c3a98e251c521b9c71686eb0eae38aa716c7db160938ae57f8a99195e2bf2714c7db15ed3896394881710322df47124cd794b2291c6e28df319ae389e40b88190d1212d4712c1230bd5386e3d884e50885379e3e68a4e99af1bec3808de7145228bc5168e1b146e289c28985a519ad379e38086e90df6379c5528a9115a22b34711c513199d38865cb88269bcf1c0437486fb0a36379c56f8adb1be3333c5494de78a360a5c38086fb0cf6379c6f88e210a9537c64ae8947174e2774415882706c61d646f88aaf00ce16942964e218a3610745468a9b0b4a1d6441389d913ba254c467897f1bed37c64a3895b13ba25e4415882706d60da43ac8dd7155d379e28d86e90df62aac70a8af50b4a32ac4be897b12a6257c4b3852d0a56163c2c6806700c603646f8476d893a379c3b68a569c3f221c4ef4e1d999e2a7a3b6ca590eda288270dc6e90e0228cc20e8a269c3319bc672476d8eda292a70bc27705860e4a70ac6e90e022a5a709c2e90fed1db66e28a471be61db45244e1193b2275c4ef88f9120e221c707c2a905f636241ca80fb008e04a4706c0df00da22bc465476d8eda280a705c66f0ec625a45cac9d7104d1db628d82970a4a2e541b182c3062a2fe44ec89d713be23e44af88cf120e221c67b82a90a96153417d8d89032201141ea80d70ed9380e27287530f612e5628d8b9513b2257c2a58e0b083a1f347014e0b98b629d4704c4050e021a225cacb951055380e62d8a809bfb1bec3454de79bce380c6fe8a389c0f1bac3444e058a161eea701c8791b9a286a45ac51b149121e66e58a54893b293417988b5093a21e46f3ca3b1616372c50e487990f2379a700c36b06d22d226fdcdcb143d21e66e28df310f22c3461c8dfa90f321e450d8dfd98b637443ef487997c2316c6e58a86893b3714523849d14911db6036887911611276525849d1441169e06d8b38893b280c14b851b1be6169c3b68dfd161e2fe44ec849d119d37f614b851b1bfa146c3348817093a20ac6fd8b031a3a26bc47a8819123e08e42c68dff88da1cba24ec6690cda19ac28d89d913ae257c4b3849c8edb0a5c28d876d1bfb25a44eb89a5905629623b6c5a30cce205c3e68af88b4f065c14b851b0a4a37cc3b688a9124225a44a8897911ea251c4b189d7135e153452c813706d2209c264889b114222c446a85a70b1e18f406b89a48b4f0a5c2d585a7112a0c641568cf7008a0b24036476d94ae1db45f589af172a37ee62d8a8a972b316c1c049a585ee05641648cf68edb19a4336866b0cce146c6f9895d12f6275c2a5854d026e376c31d84bd0eda316c54589af06be23d4594891f10e601342c7476d86d2209c5ca8039195626943b64b9586d2209c2648b95084937e64bf854b1bef24ac31d4df5958628346e58a2a9bcf280463a8a389bbb23d44d74dd387e63436003892892570f5425e852d0a56018c21d849f1255298e14b8968893b163c2c680db10ee250424e854a916b37743e588b4925f1ccc58348b59b8a22d45328a5f14e6299c5118a6314c216946e48515125e2e9c4b38d0d0a5632342c7858d08720fac03480631bce251c4ad89dd12f220ac413863d025a13141298dd301b9379e2a5854d1bce04c44b480dd053221dc465492f94be299453185151b9216944ae897b13ae152c2a6863b0c7a20ac41384bd0256094c43e889b125e25344668df70b1e25ac4a98d0d0a5637d421c83f10eb213d26fbc12b009a03ec06e4df594be298c28a8a650b4a3434295843907d6109245acdf3116a28826f3c6670cda379a6f9c80510162b5a45ac8b51489) (q (ReplayFast.packedGroup 6 0x3a5444a889d1d3a22844cf860117de0bfc48689df104e225c3af874e97df23e46b185bd112a23a42d181910c6e233c28e8697948a3404523467991f20c7414b82a90fb2161c33c89cf12fe1a5c2df81030c7a23462fe8e848dc715842b989ee8d2f19e44e7897f138a2e7c48288f91c4e0d8c1b4836b0d2e1a763008e1117da16f46f686408d2f0c7447c8cf7032226e414b82a91c4e239444d8039114a2ca445888d511be23cc4cd888f168e398403681590b7a012c32188cf1b7a13ac3378279002e1b8a33cc31d11f233dc0c882970552389c1b1836906d6330c6b385bd1d2a22545a3887b11d2234c458815900da012c45088cf0c0218dc17f890b121a25fc4ef8bee8c6f1c8410640938b0e24244e589d91d3e23ec47a88fd1106230c34b8cc30b7a0c746b385870126209c2c38637181a379a31bc36906d6226c59488cd0cf1024e1b4836b052e18042fe863711362ca446688bb168e08b417f80df012635aa34bc5871d3e23ec44188f51396330c2de85a31ace2764484836306d20dac4688ea71d26209c33cccc30b7a0c746b3836906d60a5c5a38897032a08b43a6822f05fe037c02a8001000622a433c86970d3a0772753c36906d60a5c18e85f30c022ca45a3822d1cf60bfa74fc9cb1d3d3a963b2820c9d472ca45a3873d1cc13a863b182790dc71b8c0e181e09d3f27644848cc30b7a359c1b4836b052e0c7467b8e271d2a06445a3889d05fe2ca44788601041a225c4134e9d99ee389c74dc19116713a6628f804d0a993a5e1ff853c9d2b0a5c71382a910f6011c46680de9d2727644be88d31d262ca2468c9d912fa2334463889b11a21804749cbed02b21902139c27314b13a3e096863c84e7077c1798d9704e63a3c5254723852e272c4e288f9119e241417d82f9030a1c8c1068023032a037c03182ac9d230a5c18e889b114223347488cc30b82170c44a8b999c4e08b45cc88f49d230a5c4e589c511f2241474582fa9d1f16e466189c5173e20ac300860310520c7414b890505f2093417d89cb11f2254c2c38b5711362ca446680df00d20ab4296817b0d1d3a3603482ac9d170a5c72b82a900c6037a744c0691d070ab429681910d1d2d5e28c8b5684e70bcc0ef8d971d0609cc52548a7932e229a5efc60d17bd3a1e3a48894984318346108c0c84e7280c72382c90b72330c18e89c5173e273c4bf8e111396257c47c8953052e3a1c0cb82ad00c63a142fe851304e61532743ce850bfa144c31d854b125622a2742c7cf148d3a0e5018e831b962b82741ce471d030b2c52a44c18c7a209c31d814f09820f0c1e388a1047a23441ac80f902b1391e2dc8cc3139e25fc4e28b9f139623e44a9836906d60a5c18e8cf71cae389c154819100c60fa4708c6011c8d0fa645083e91651077e0ef8a209bf728dc3ac8a3287d322541f488729bdf19b433588729a3317f473341df9496077c52b4c279ca631a4347c5170a3221ca049c04d012512761f1868e8317062c110427386d637ba0efce11052e127413987bf100a287c0ef89ff0592019c61388fd1766376c6344c27984e0aa20efc80510122c0c50f87bf0f7a37ec5868c4b15160b0c6258a8b062a028c14b82f31a3210e43e68afb1d022bc40cb89af0d8223ec47e8b6711062ecc40b86850b462d441f883eb045214b40348063112a2264437888f037a005c0ef4e8190321c0440b868b047e2d4268ccc4b0a4a2a846538af11032346440b8b51047208fc59e84090d2137ee4028dfa84e709cc52c4e6d862a39b273fc513158d39de4ab8c8c84e709cc73b8e7f1436312c6e84e7f9cee09cc16582c318962a1a73ec2fb1cf703542cd4e79848e09440ee43e98a2e0fa42954e7784e639d63ef8a549c8f2fb431d4273940609cc1618c4b148109ce6258a031c8e09cc73b85f30bfa20941798753052e206440b83131a32176467b835111ea2fac11e8239120a246417d80d51cf21d4c73a8a850eae1cac5414e75872609dc73a4e798f661edc383850b099e168273bca0304e60bcc40c831319ee23d4738cb9f1b4509ce62582731b42180c0cb818f05e6206440b85d906a239c453f8e490d1539ce3ac8a809ce3206411e8313104a17f40cb87531cee2fac48c83931ce209dc7398e749cef206411e8313032a06440cb8753052e161c72b82a900c639c47398e7504ee1d5c3b083931232241c17d82f9171b037c5c6820c9ceb1f3c5604e738df61eca738c7cf1575392653f8e490df61d645424273989609cc1b58e7484e7161c4ef888713ae241c4ec82731481391e7388e471ce539c67388e7398963492738ca031ce618043018c4b13b223e472b89d7120e06540c882970b0e39dc1b488a51652206418982a900c639c47304e7793b223e472b89d7120e0a5c2c3881906260aa417d806301be232452089df110e0e4c1368b289ce7280c41389d911f2389c739836b104e312c73ac9df110e39945204e739ce6312c1c04e738b0e280c41389d913ae241c4ef888704e623e472b829710320c4c15482fb00c6019c06f88cd118e23440ac89dd12fe21ec2db863c84e723e472b829706c60c541c98cf705520bec17c826d04e6064403180df11df232c46688ef041a39c643b8e6f8a2e19d44674e6d80ce36245f882a89cd7003c734c2150e55399e289854c9ccb0c540a883949cb3144c4674e57852e) (ReplayFast.packedGroup 6 0x39941c982a919ee0bec17c8e2704da011c0c888ef1d152e362c38805052e294c6eb860314820d8c18a82c304ee20a41c987610eae246c48c88f9120e389c1548cf705f60be402380fd03222e326ebc8051b410c6618c8dd714ad3af648f89789c7f0b246378e27168d375e2928e6d0126215c4298dd71c7e27644eb89df11f2221c75e8ebf1d830d8c70bc3151c2d3afe42b8a409d7b241c402829715a22a141b1831505860e541c982a919ee0bec17c8e2702aa09b4023819100da22b4474886f1c7a083271fc8051d7a0d8c71f882a9d7b024c7368857100a0bcc53d85f71b45321e4028ad1190e2a1275dc3631055375e0498e6d10ae375c4ef88871d6629026ebc2c910a6215c1c08805052e20ac41484cb0bee180c53d8ad1062a3acc6eb87611236226c47c88cd18de0aa403080de8633295c18c85871cda1494402809310ae3aec70788289d77024c73688570b0e149440282f30ea63aec75e8e0f9c1e290275ec5d310562fe42f986e30b32166c29f853d095a0f74752807d00e62c44079803d001e39a467d4ebb812639b442b8a410ba6161c29288051c1e375c41580d50be6166a18cce6d0126295c42b8380815b0a5c18c80ac9a4b20146924ead9d5a166275cc9830e5d3ade4c1868a9d6b16ec0348c8c9d6316ac7584deb8e662bfa0acc63d0c7604ac0ac84ef1bd53ace1b18d89862a3622707c8050586383a758c0d70b1d3abe00984449d5b05142cf4e5b9b7a396a755c15911362352754c641094218f2753c46d0e513a96089805901053a8e402882b06c60da41b58297063624fc6ec82a89baf0a5c18a8d8905f6241c48c4d619482216c529493f852e358224dc93f0a2a375c4be897b12a6233c4b3852b0b1a0f3c24d847a9d431d4c71a4d618636358274fc1591b7a1902749c4a9168d3a465948e7591d60832736c879140531be14b831b18dd398e14b8e6c9c770be471ac2050e552fb66de8e3a863f0c7c11682f897330dac1b48b2889932fb4264844688df0d8c237409381262882251c82b06d20dac409863b1c220c7c2518b48898312ac285446f862e055c1ca4093812629620efc46f0b19024e501809303be13045cc8a4a9ac7271c6614b9985e6365c6db8a488983292c6b182c905860b2c160809305e6077c6cb8b99149216a466189cf12fe27145cf836906d60d7440782f309820e026adc5b91ab5358e5018d6314952f8e4838be29ac7024c17981df1b2e38d46db87df15a6358c6db8e63138a2e7c5fc87cf156d398e6db8525025138d671a88ff13a2391e66185a9149138d61b1836906d60a5c18e8cf71c4e0aa40c88a490b5217dc66189c5139e247c5cf897f1c6a330c4e7897f138a2e7c6ecce110c7a22840818dd89c6b26e403084998bee384431d8b29168e21cc24c85210b1937b608e80d29ac70a5c18e8d631b6e2a942dc8cc3138a24145cf82f9105220ac265824d0c063a426dbc5a90bee330c615882a9ac7391c52241318262013406f4093812629625fac6670d821a125f7c1331d292f8e023804b05fe25a412586368127024c5254273852e330c25482730ece041c0858d6317ea02ca3b3c5c510f625ba139c1951c4e08bc47b81e2812709cc0ef809314060a5c18e82f31b2e29143b382cb05922e6441589d913ae23e44af890705f60be44e3820501aa161c14b831d05e6365c6618d670b4616f41168a5507a614fc29e87cd0f9e36dc4f2805f00e6166c2cf82ad001e13640c7862f031a00ec0e743d387a61b8a5ccc5fd1d0a29523b3c8b70ecd04a609488b7852e0c745cc47678b0e0a5c18e87671396271447c8905173e0aa417d882b008e180c06f88cb115e234c03647678b0e04a614b831d198616f445b8767105627644eb89dd118223e4483897f19ee0aa417d82f9168e225443d8191008e3a544a588e9116200cc01a8131025201b410687350c8202c400984f487a7225443d8899118e22c474c806d01be0ab409881910aa215341e988769733359c4e589c511f2241473149b99ace22046b148d38c02180c14b831d0ece272c4e288f9120a2e7c15482fb05f220a40308be28ecf18043018297063a330c2de88b7168e2274594899f0ece20a44ec89d711f2241c74a82fa8ecf0a5c18e8767049a1d8417c874f121223e44dc48b7852e2e62049c0931405225e4e7897f0c7919e62de8e3489d722dc4698b2902b219e2028c5510a960144048409384e60bcc0ef8d97012613ac522836305920b041b4836b06ba0a5c18e880f05e60e044f285731d0a1fdc3e685fd149e225c4e589c5139e23e45cf897f181a130459485a30b7a16fc5a3853f032a017c15648978d7217f416489e50ae60da41b58297063a330c6b385a30b7a14f429f805f112e209c4ec88f9132a0ab40ca81d5168e1a942108b28912f1d4c44b875914a2294c3948b270df61c1c244840a8cf3190468d84bd0a3e02442a844eb83be0bcc6cb82731d02024a056c1950559024e73a8587012619e418e829711f20aa46b18cf7032226e471388e50fb20da41b58bef138a273c4828b9f12fe35ac41380ad1d2a225417f88e91d4a2282056c82706c60da41b58297063a16f4708863d0c7600e459480ad1b7a13ac46f88f313363a847304d6b86d20dac14b831d0c023a8a5f7c31d052e23e415480611ac6017c4dc8e2719ee0da41b58cc30b7a)))) (q (q (ReplayFast.packedGroup 6 0x2fb63998a5091ab209c649875915e5056e0ad8a028c3f187c30e804082b72fb446a8e0f100a0a5c0ad4093812637fa716c7331499384640283690ec220a26e5c93911f936de1f6844297db23547078dcb17da0e046db4e0d8692178a637c5cd102d235652b897509d51526014894c86370a5c18d8e8c82b7056c2a489bb150e0d8c70645499c1e2c1464d8a9a82b7383c0ad84ed13762a1a276c80506c637fc70f882a82b72c145428a9b0dc23912058cc6f0026389c402860f0c1a3844414876111362ca446a8e3f02b613b42a480b09c23380427684a71cbd36de5f589191b6d383e16582c3150d2fb66e58381100a383c3a987570eb22fb2707c82913be221c6dbc9bb1b6d2fb64dd8a8715fe2bdc4d78bed15d938366db83150127246c48c891711f2241c5cf8e2719ee0bec04982f89bff0c547164dd9935e2b2a6e5cdcb160936de54383151c5d35ae20e8cf58d3e1f0c2a5446f859e11ba65bc76104de32da674c5bf0642204a66ec95f12a633d47334cb799ba20a2643c2cf02ae0e625f7c673037a1a825f6c6eb1d6e1caa4e8c3dd137312b420549258e8a2d1a477cea50a8513ae2758a2091a71bac5924897912e330a45bc41d08851c8e47784428d3b1894020468f8cea21da20ac41511a118de3998b028b7b174c29f44eb800e2962264c1850c6d126e47c82a8800f001c52542f7913a23c418e829705ed093640288f511fe2e7c4e8882719861d7c094c5c10b8613aa056c74115b1024e2658829032204d41268b290eae39d2003ca03000e0c747368805052e024c09480ad1b6e29142dc8cc3138a24145cf82fb1056132c414813509330a5c4e2890505f2093417d89cb11f200e444d8b2911e2233439185190d1e037c0c88e8c88471a2c3488701081102b6056838083b30b2462f40ad90c202b40ec84c9148a294c14b831d1986272c47c89530c022e64741874919860dac034860106d2226c46a89cf12fe0d8c5f641d9900a0a5c16489b90bee0c740ec8cc31396271447c890517160aa4713842283b3201414b82c9137218042de85b909d62aba056c49911a6126c4e7897f100a27145cf89cb11f20d8c1b4836b03b202b46ec84c98b7229120ecc49b139e25fc40289c5173e209c14b831d139623e4482893512a622dc5f7869d004a01a415681db03b206440cb84c9124a38445cc492592a6249434788cf1c9e14c2264c805099214b43478b988d3b20141b1836906d61a74755863c97df2014413836306d20dac5578c930ebe2e6444d88eb11aa396c01187950c7d22de2df88b691a7126c4e7897f138a2e7c4e588f91c4e0c7414b88f905523a8c402882706c60da41b58dd9116f16f42dc8e010ebe2aba24dc36306d20dac4028cc31ace16f42dc8aaf0e92380443d875f11aa209c4ee897f1d3d12661b4836b063a201414b82c91372126c4e589c5139e23e4482891f173e25fc5c582a91c4e209c0c8806700c22abc649875f1732380473085b30931126e4028297059226e41b4831d198616f42dc85a9155e1cd43a48e01113a1d7c478882713b2275c47c890705ef2e2c5f7849a8253001c18e8805052e149417b8c870bee180c1c088d3196e22dc09489cb138a23e448282a91c1a0bea65bc2c31481234e4028297059226e42fb88d2990f149440283811b6e383c4154b8d8ed2106c6748c0c91a314742a542f79cda234417b490b8002011c056820c8e3f075c3ce46e38d8e379a211c1911ad50bde00382f70846275c4e38e468847108c40288270eb2379c73644eb8e923802211c0931cda218452943d3998632dc31d43198b52330a17bce6d012621841c4800706321c7c4ec89d713b6277447c895f132a271c48389ab12fe294c402831d0e92330c2de85a31ace161c292829705ee04a417d83d30a7e017c15681db03aa075c0c88de70eb21a94350879d0ce213a42788899125a21dc74c842285ef201418e87491986168c2de8d67052e0dac1b484eb0dc614fc6de805f05520ab40ed81d70f3a1d7c17b44eb86d20dac5a384ea91df256c498471f900a209c4308a5301f71d646f3402380460a5c08180fb055a126e17f819104190bde6618d6705ed0c662c38e6d012621842928007063a201414b82c913720c644ec89d711f2271c4838b8b0552389c66181290322017c03085a30b7a0dac1b48d011d2a225417f88e90c6e08344b487351582147474e43199cda001c04988610b0e2014413882b14a6324c3af849b11f20c6224dc2c917160644713831d052e0aa41b4836b100a26e45cc8dbd1c7e39842de8e2512150c661b4836b100a0a5c16489b91396330c17bc8a10b7a3a1a136c2c51cc5001e5018e6d01260c640038a56840f144c2a54007900a0a5c42b885304da081c0038363062a0b0c13b83931236246448b88f9120e2e7c1548cf71c4e0bec4158829099603f40c881350bee1d8406cc7571cc22ca2003c805052e29dc53d85f70a2a169417b89d913ae27744a988cf12ce25fc6348eb10b1a163c655846d01b6036453a871f000e2a0c53f87011d6e1cba17bc5a50bee201414b882b104e324c1b5836905ee1d7c24d8b28840f201414b8aaf15a22a1464385f70a2a16941b1831513ae241c4b382f9040e16341028dff15f909b62c38b8d13b2275c4ef8907110e09b47608a4084db23e44028297155e2a141b183150586) (ReplayFast.packedGroup 6 0x2cae20e8cb49377034c067813b02e126462898cd892172fdc65548eb82ae21fc63548dd807e0df244fc6a3011e38e2441c8a9138922060a7863c8f3719bc671479989b2167a3cbc0c90e3f04fc0b8471d8bfa371a371c55f0a7d1a96171869780fe0ae2308cce10d4518264c884468b671c1c2354565883e10845954547869a0d3c01845319032205c1a6834f170d13ce40c88170d16048c61644cd867e37d225fc50908d112661ed843688e71424332443b84d635fa124c30b062208e41ad420b861608e4188417f849205fc10544198f8a0a9a1f4c13f02d90f563368299119d0c6e336829912d10bde18e85af05522eb4296427385b6304a137c06105360aa2126c53f0a82048c5ea422b9b722dfa0f0c7050036119a0efc66f168507763048c0c83b70b2c64d41d78bbe176c01841d58f7608ec34541c3880e332a0c8c5e3102d06163038aba8253141c332410f8a2a163a07dc28b0f6d02c60018a02812705ec115820c806f1d7c20c8ccc806b1b3c3ed402382fa066a001c09309d626ec01a8a5300461d04058831d100a0a5c00189cb138a24145cf82f905f6384441484cb026a1d5c24c8b290a2a23ac46781850e920832001c0b1063a201414b863319861d2438f85c10b861cd443d8029168e2254466894d1d0a183c306851316521d841378e1113b2275c4ed8995119e241c4d582f905f600dc12480df0006227c363879d0d4a107427940b1900a18cc05889d701f620a2058c31d100a0a5c4e3890719861d2438f82fb0e8e009e08087668047294c01a831d052e18cc01185790ad6158c2ba8027059227b40588e651732272c4a988f902521d2474187471219009e14b831d06c6009c058888106d20dac18e82971cae2e2c1548e270322018c7318e6518020fa2058c60d098e12fc2b289ef0dbe004c0ec8dcb088d009e4f68aa3151a181c36f801304e6272c4e288c111f224d45cf80b0804700d452981c3063a075c4e588f9138a24144e781db05920da440289e50e8e1d2439a81d5004e18245cc8e0111d601a401180d7021d009e31981db03ae272c4e689ab138a24143a4874711f22094742860d004e0c6a0eac5f303a9009e1b5836910fa25dc4528297063a23e40948b9912a620143088513119e077424f80270a6239bc33b806310ed077618e81290e923a02013c0271ce9076e1b4880503ae272c4e288f9120a395c71387470e6a380430482f683af39943068e848387294c01a81c3059220942f9831d052e279452286e303b6272c4e688f913563a143038a491c9e172402f82ad03ae1e74272838110c6196a0edc5f3198607562d1838110c613b20e1c03514a60c7414b8a450386272c47c82a900be393c52486071d09070e4128369063a201414b863319861d243a38735038624fc08088fb11ea265c48282ff1d0a18345cc88eb041a06140bf88a90a8e1a9c6f341c38ece182470040db900a24244ec871c814f23144b24035863a201414b863314a6029c41589d913ae254c47c8995138e241c661874905f20bec3a387410e6a040443d889d168e225446688f11296036c2d78035006e083472680330ec2092446780df0006018c44f86c70d4a32dc279843b0a5d00de47c8191030a0ab429388ce806b00d401b890b01bd036e0808895132a201414b86331bce1d9c363875917de036a053ca53014e20144e28b9f01f6209a053c369063a201414b8cc30e921d1c39a80a70b6a37fc44e88950ebe23c441386e31bce27644eb8995120e2fbc10682ff01b7036c2c5886f0ce2233a053c31d0e6a1d1c3a48cc3014e0da41b581c30b86398c126887b113a233447888050ebe209c4ed89ab13ae241c4ec8995052e1b8c6f38bef041a0bfc06f8063055a07540eb86a5097a1e720e1c805052e18cc3b3810b02021b8c6f38759104e27644eb88f9132a241c1568bef05fe3a440eb81d503b620143af882713b2276c4ca89ab0f3a12f43528de6814f0da41b5831d100a0a5c05389cb138a23e4482891f173e2e2c1548e27104e324c0c8875f165223ac10682ff01fa011c5a38e6110e616cc66b81de814f201418e87350e8e330c2d1874906d20a5c0ee8e0110f6226444e875f11622374478882713b2275c4ed88e511f2257c4838b8b05520bdc0c8805f17c616bc43b806d0a4211cc46783d50ce213340e187990f360784053854f0d2d07761b4836b100a0a5c49f810111f623d44418905173e0bfc413875f0f2e1e4c748819102fe0772486c0691c0122064408e648e3f182c304831d100a0a5c66187490b1216cc2da82fb168e243459489df1c210c6e700831b03b61c7a740cb99052e3a247004e7591920a5c012849f0a62018c73080df030a0bfa736c73515fd1c7617c871d105126ee5298e8113762952732c1291985398e2e185c11c0137fe2d985b51c01317e66185a30a7d024e0498a0298ab2ecc49044ed82d6197a0adc2c518bd03662898a0a8127056c402829709d613b462a80d9160e2a241b183150586024a06cca5310aa31bc7428805052e183c306860714f60d8c18a82c31bfe246c48c891711f2241c5cf8cf70552389c17d8e111052064407e80d89cb711341ed840a996f20145948b99196d393e2e4853e9c7f1ccc55f44ed9c7e294c52082c309d9391e4ca895f1ad538fe0ad84eb18ab315452b4e2f975a14ba62ac86318a9)) (q (ReplayFast.packedGroup 6 0x17c27c9c4cf0956143a7c8c3550b42166408b8f8f896a17c27c6c15710fe31a274ec067058a3a720b9c17102e6046400d80ce9f17047c1ad4f8984be1caa391c5130d7610741f784f10e4631927c3c4371f0b119c23484b1081d3e0e7be8a4c9e1f006c101492f80360802495ccd913dd1e264978aee8f0f1f0c495436d864a0db2001c1d300051c761c4871c8163208c05840078542001a2f6c787007e1e222f4c5e9005a17b21b6c32d06d9000e411800297c320145f040b1854202c218fc7ff063d001e41180069c1720047054e198eaa386223fc47f1e1d0bde14b82f69d77201475d4cd9858a33626fcc2c31bf133a63ff8ce89d63202c7584e3d900e38f26d5c4e11b5532063378c8096571b1459541dd900607727c0c7cb14b1132611684c8831709740c54ed783123b5a7bfc73515e93df63a08a52925f24bc5804f7b866e20727bcc7bd104d3dde2dc8e3319313dd600481a71a2d3dce2fe841d088633d44984f718bee16a431d4f6f974e32627b6c98306113dae2fe8c929ed301fc7b3c2df05753d960d68f6385b20ada693c1890365005669380149ec315c429f4f5f8012021a7aec2df0ae201fc6bb4d51802a018c6a84f5b92ce16327acc337103d397e65e88288db31b6400982cf02ae09dc278864112fa239449a81e30d06397a7abc5b3093211a27aac22f04660e6a7a9c88d002d3d4633386a09d3706e40c64e43858a3a6a168c2d11c853d3e1018201030e06da7a6c853102d3d2e1288b289e93146c3038c649e8f00240794f45905604dc2a647938ff2253c5cf88270f261f6a194c3291e87170c4094f418b820fb429548d184e22342753cea70b193cfe20e851d12613cf64c184229e77023c307854c97bf256c5cf8bde9e7327644134f3793b2254c719852a9e6b021415e4f338922166270cc6c51c313cc63a18b38924b24945944f2f845e0e4a796c0f1061d3cae457806a9e5307440fc45498a9213d2793c94b09e93c964cb89db19e53c8e2898ce49e430c4c1574cc782ae331a78fc0f10b3d3c7665488289e371efc4134f1981a2034c02b80a09e2f13d43204f1580fe14fa789c469093211aa788c03911be0702787c3fd0e52137c1f04f0d862e28fa785c33d061126e659389b89e13277c44383929e0f0adc782c339067600c277ecefd0b32166c24780ef00823c0610e830904ce1caa77ecefd043a3c042cb848f06163c0e0a580409e031ca42cf84e11dff03bc0204efd861e165c397432190261d1c1908894913f0c2c1888123047200c228ecb8912b633d42a585510ed21f0c28e851f113d33d65c4895b19e93bee17082e300393be614d8b389def00742324ef592c62772291c7411499148629085229bdf259c401858d021e20ac2628133008e03f4129889b114a2ca446688771bde037414e89689de7205c2f18911867e2062273c98b11f21064342436d863a0cac1b689111129041633c863b0c7a139c0828b489de32944777c73514a53bb642d828d0f75091e41484cb025a091c5944eeb8a1221943324ee9805226843a74ee78cfe10623ccc7990b35303e0348ee5181e32324a1c47b12862332277c4ef0b6e3b32772c1550b7618f2764c45b18a1234613a8b4887970f2c4684c27903e0c4c1cd419980ce055c76481990166309c44680189dc7200c3038826810715c40414ee18ae2032a76fc4ad09253b7611e82929db719bc4674ed9869a347276bc23704413b5608c83c49da7045c07a4cd1868e3342768c2b9057a0b840d94ecf8c1e0d9c4174ecd8bfa18ea765c16d0cc139e62a38818898f153c263854c825f06fc73c86a0815f023c2a6812f015d0436289852f032e3b241f582ab055e0a6c086887704662262764c19305320aaa336c0670cd93b1e38487f697631e045f1466d8db20fbc5d8866c83330c8c0cc82ae9d8b107428d85f50a953b0e360841d07de3aba032c32d00ca0aba306c60d18193b060b183c69d47146c751466d832e19b43e28b849d6f1d8c6734ea38c0e153274fc5010f613a760ab80ae9d3716e466c87c718d13a561b28e9186ce2d22747c8030c0e20aa746c51b0bea1532745c4df10853a262dc8c989d0f1664741c4e10e5104b6096812f105539d63fd8812849f093c73a4e81830205e41534e75848a0e4a737c5a30cb526c63fd89b09ccb16bc3fe88129cc714542d7852c9cc313c43ce4df9864637e272bc845103138e62dc8cc29c5f0c8c1544e2791ae066a708c267070937fe10e8379062137d642a8c6e9b970c941c94dc7832a3a6a6bfc75719cd04ee09d80a09acb0fac43b4cd9864a019c2dc82a911fa23e45d989cb0a5a1efc630495780ce255c6354cd790c21c1c3fb466d832e1b643364cd190b62062666c5f7100620ac2c7835d01aa0c2a61dc85b18750e7615d839d0579225e0a7889685ef145417b490f8bfe3a3a197c87b121e0cba65bc62b0b310bde03382f699370dcc19b8308985b20141b58d648943127c2508c98820704341ca810702063232086c10d02123232609cc8f072500de30680369803217440d4be3843a1caa5d6c80519a119f65d389690cfa14aa5c3c7f918c12dfe045814f019119b61f78b8505561f0c717466b8e9a19ac3368b38926f107400986b900ce144c47d88f511fa24dc4ad8bb31186111c632852d189213942f985a3029e2d0e33087ef0cb9) (q (ReplayFast.packedGroup 6 0x367458750cf99e2167c18190cea1a31f6c58650cf903e36be52b87db1b5d433639c8aeca1970a3c43487b6a11300fc01e82bd010a09cc1c246ab807e1aac3cc83070f9a422434390c98e0642b2863cd13217540b6170902ca1772a7c85d8b06a18b0b8415b50c3961e2b142fe8ae2a137426c55d50c195b617f455e50bf96122b042fe8adea17b107455f4e199c322b1a85dcb0f158a2c045718af91e362caa85ccac10f372c2457a8afd216a1d8c3cd50b796122bd466f8afca16b2bd420e8a9a9c332a845848b031c322bea859c307215942c64008cde99fb33f4574866f15cd42b60e7818ca15742ac563508b8ff21fec58146aba11600f484486870d561e642028407060e0c0c074818d00621ab483e8241050e1c5a355d0890d0e422c355862509b242b43eb50af8fb639b67368b04a15b167c356830703191aae844908b21521aac37587d6a1572b947448ab48d5742a4343908b001a102435784ad19e216742f683070d560632854c687007e00342cc859b0faa12041838409214f063438281cea1131e641819089091e4262852cac30bfa2b82844c7990606207c84450a38d5a0632850c617213f1e2484ec81f102e0cdc436509b8bfa2b6284cc81f0f11425e2dc8ad8a12b0adc15e82df010938fe55d8e3f1581422e31490950f96422a84ad0930902407a849c59d0606207a845d08b0d0e424c3cc8405080e0c1c18180e90fa21c5c0c6803103da0902849d08b0d0e18a401f87d121261c140e7818d060e166a849c00d081212b4678908ca1232c2c847ca9f1a462be2846cef114ad3f4e7e98a368d5f1a1c0068409095a12c42ce84e3060e10cc357818ca117422c1818798a1171f44388870f21161e64200830701d200c40ce824103da0632845c355211333c43c4cd130f113f5651b8fd51469421e5768b050e822c2a842c4b10811420e074811f061d4206018907f89121ca27efcf051fbd41f6131838480b7050402d80a0a0f72be42d78acca0f3107428984431272248283bc1ad05b20afa094c865025141d625884b50cc941ce14686f304012cee5c28b570a662cec29550718f3233ec2cf506f8f6e1ec412a82350dfe0a3a4dcc9b90e5141b664c852b0a2a2ada835c3f508ca12ac1f0506980622e045a65067833e3eda832cbc3149930f62848c3ca0c70a7c45445238a46295a830c1ad0dda1a2a82fc1a9057d41763998a528b4f1cd452b40d781ae169a82dc73514a1416639c8a56a0af0d5423250559b6a295a829ca6b0e6a29b2828c895118e0372827c3ff0d11413671f8abaa0970a040fc504984da27da823c735158941168228b088c9b193432587b696f313840a58b78a08b2c0c3998af08f031e043bf8040a087235c44c50418e722b9a81fc4911fe940f636e8a14a077239c17d85a31cf540e600e8468852708040ff823b052540de01884070a790a4611d8290a06b15b40eb853ea05f40bc55f503380420342818c1af0d213f96216855c9d27186c7f24dcb85061ed26dbc51312a12fc62508db6969b01ec15c43958f560902123c59b0b3203a45a64107864a1fe448d89cb13b2372c1ca8c61045e091c0838e92854f0e4c5f882a69ad30cfc6b442d393ca0b4c52043e98cca0fa432d4ed990323b6440b502f8e6a2b0266fc76319be31da643c277190d40b60cf82b6a05726bc3338bce8437086c02050299a3a207a813c81f0746205a812c7a90cbd408e187814301e9408619a83330061407e5a7881ea03b1ce455f501b90b23bca797c2331e5d40661098308a02f1384020501585820aec6e74b9b8ee61dd402049d58b0e27545cd4f6180e63d82809d01314261b2c57350138d7a1b5c50a501195c21694569432f84660cba769c30f0612050c769500f9ade01026d0c9c5173e0e246d08a58a01b17542e88030a017067c0075009847e06da803c65f0cc612cc2865005822e3e7a801ca4f14aa400658f8a529adf052c6b74fff80160024207802f036d3ff64178ca91ea13fee2e8859e9ff33fe458787fd15ad3fe63fc880315a93fde58387f916113fd6397872904c208827f9c83d0e513fc612f82209fdf175c73c4fed82420ae27f5c85718953c6e4cb89db1332251c3ac85fd1e3631927f4c5fd199d3b1e17388611d8d3f9e006848d04453f9624480310b9e038c2cd4f9f82823e7a7f1c14b1fc3050c2cd4fdf81d20c3a7eec2170e5524be385892e9fb7006c78c4fd982963ed27ebc3171cc92d864378b609fab1ccc5184fd38e6a28d22c0c01b0b013f4613f87b699ff0ddc67f4fcf85160f227e6c14700b93f2e2dc85fd1946144c3fc89d913ae27744a9895f138e25fc64c8c8d0a96204c76683f1021210843a685489eaf3d5c7e4c1f700393f1e1758d769f8b1ec4260c4cf09813f0e04a800e9f8313ac5114fbf8f663ef611a828e9f7719443db4fb999ba18f27dbc1c703fd137626e8bf28aa708fc18441838306083209bc60f105604dc2a94fb58c2e01027d9cc2b1d753ec638385090aea335c32d82e905ce00742d9846907b6313a7d7c4af09293eb63a08a7e9f57299c0cb8a04998b33145014fa98586280a7d3c14706f93e962d08599022e03ca7d1c02b0be13e86536874114cd3e7e02d80f299b71b441f78cda9f3b1afc35d8a9a9f37356c55385af15913e6649a84429677145c0c98b3a9f2f08641844f958966) (ReplayFast.packedGroup 6 0xf7400743a3937e3f8c326881f20e2205c0f683a30b7a116c4e88fe10b31193632687889f573eac5114e9ba2621672326ce9b137e3f8c893838704ce0964894864d225d44c60f6853ea24f3a6c4df8fe3070e00fc1338259224e3f8c897405780ae003a897c53f03da41c2896c079001d44ae5338a7f15e2284c56c89f5222f445c75d5129807e33ec2cc51278d723d643db87ef1b5d447e580876315f13a6e83881431d3618a442088390c323d6488ec04104b2439e3db87889eb3115c258850a9d3726fc838814303da166425683dd1d3526fe1aa9101137e44748739093102e20e47ac885707093d664df835521ce447488f8f592126205c41c91011f6a21b288fc9bf06aa439c849881710724474880885b0709439e3c4809b137e447487f911f21160d54880882106ba0f8c35c87070e121bbc2088041005e166431284e1036617cc3f287b7051e363c8738a56a23b26fc1aa826704b2167c181881f22392c6e58d8a54a23b20843c486b90f6e1f946d750db8fba436a4dfc9bf2239449635c8deaa24713ac890ca6b14ce1ccc536511f86aa4404885511d86aa44041c3835522172cc402049bf937e442c62583a3103d442e1aa8599137e442c1bf4809901220144008a6a901329cc4048b02a237045440f510b9072205a4dfc3550b3e26fc3c441ed80b207b26d4cda914e220245804e6d9cda2c2a4dfc03b137e1c1c87f50e9a1a613ac8748a229fc320e41bf49bf881a104400589be9043115c258841083eb00b401783568137026c7f180411fc220847c481f490431a1c41041f59fc2026c0fa8fe300820de48388303103e33ec2cc85f301d2096412f826706ba0f8c88587cd22361ae488e87090f1144768458a571b3a20ac52689d91316437288dc7cd001a1f9488d902d0e26100401881a30481446e38387b70962102a885cfe120e20c0c40f90fe9fc3026c7f180411fc21a1c88550af8df64232848d0af212144660b48030a22f387c2375115905627644c586851499301e6038afe9fc33e2401d81f5001a002483880f303da00b474dcc83081507d604d800d1fc207d43438b7510420104077814b0b3a33ec244821f08121cac37586fd0f192086131845d843206320facfe1013600342078355081a00b40178cf108b611742cc814b00822fcc10c81f50e1a1c1c3c48c0b1d3507d60a5804106f20dbc10c8bf300121ae48838c0b010e06340dc81f50e16208405080cf14aa442616987dc904318542cf886d06062082883ccf121ff1ae46d74deb8fb62c146f58aeca117422c8834fe18136442434390ff19f63e24020814b1f123f84020511389d6433c53751119b2e2014538510d905620a485f875921813e261338f88a1ff43fc886814b2215443e52c90cf143629bc0018a38a21b1674071910b80822fcc12f818ca21300342078355005a43fa883c6af161d441643287b6a207280c64389e4a1ff43fc880c14b0286167287fc00901e6167a87ec03d21db00fc1c350e9800e29c4533873914d531ee35584eb1f4107b608980f2813700f404d803f03da0e1a3ccc6b90df61c0c2758a5d14e629845348a6b14ca29b420e8f1b19011aae2758a70844b2b1c57d8c7b154107b6355809b007e00f40048629166616643cc848101e600ac0898115022208940f68c8388b614fa608c297182107b6006840b0d0e320c3e887cb03da1c5a0f7ca33145628d45958a2683db063441b81ef03da0f241be46ab813600fc01e800d0d561a1c8748481091e136420486eb0e0a43b287dcaad1aa62aba87cc735161543de06780d10232021a6c4cadb14d22a045198d8913ed43d65368a85146e2b7c13689faa1db073c87650f3948a43c62898a46a1df2abc2898ac0a1db00240c68225005603cc2cd50eb8e6a2b72874c09b007e00f45988386a1cb29842898a5e8d57026c01f803d001a00242078355005a03cc3558386a12f425c55446ab8c52167204dc03f0d561e64183809b0d0e320e37f86e72159026e3cc8303103e1aac006835d07c61ae404d87070dde102c01784ad096233c459885990be61894641818f21a61abc8728cfd1316265434290e09907166431286ef09c217cc67887090e0e1e64181881f06ba1ae46418d8f14ae422c873d0d321c643964ec882aa1c7262c4ca90dd21c1320e3778cfd0e121c1c01f835d0d720a3c3db87f1056e434c357882b13b2262c4ca90e121ba2a7c5628b0119062be286eccfd21b943865748abb15ce2a5486fc41d190143763428739146a065c50b409b8f320c0c40f86b9013613646788dae8d5f1fe44008b00874b0ea41d287b685df0b6c34b409b8d561abc3cc830305de0c1c00686b90b32120426b848f0816116c378870b103e0f8c04d87d6a1b72bfc5768c078e722c2a04dccfd007e00f4004835d0aba14fc04d81cf00fe0634869818f219e2bfc5768af70d0a301c75b50cf9b9e1f72854cae90ec62b9a177c79901d200f4006862916621204267840b08b6117438587d305de213432d42ef80620dcc0b8853f05de3c6475281a31e0d1abe355800d0d5e1c1c37d840c8d5f1aac86786e70d5e42a431287d6a16737443f150a98d56433c00686fd081212b437386ff0d0e00fc859859c8d5f1bf4314877b21521aba867c6b906aa433a858caff21622bda86cc9d91316435e34287db15d9435601f90aca1a7))))) (q (q (q (ReplayFast.packedGroup 6 0x3f8489d8c99129e254c5cf8b89139607bc53780db14d531563ed913494df330c7e948dd956229bc57f8ac315ee28e42898c990cde0a5c62a47998242048c15e443187461a1c04d88dd0b9210142ea853b0a6a42448af91590dd20dfc87e839d086243b43cc515fa122026c46e853b074610142e486870dfe1bec0ed839d06fd076e2758a6f140a288c0ed8a5ca123237484887cb013645662e99146a2633bc488041ef83de28da880cb01153e2b1457c8b2b160d439e5c09076a123026c1d188dd199214ec2e486870d721bfc37d90911eb200fc1be839d229d4246806909106ea44c4873509199920df41338259106e1eda46ec3a30d0e026c35c88dc87532e0415b43a7874e0ea43314c7ba29629625adc18d001d2d2e52f8ab5016228a246ec4b5084638da41cc84b18950e8e1d1809b1072164446e814b070e052c5ad483990720e8c04d9091220214ec1fb8b4b22b2403463d803d0076051c0a1915b1cd21aa43c6515d8fb6421a8acc7070de21f5a7d3c4eb147d2d2e04d83a3212244041fb853b08ae12d472d8fa706ee0dd45a591589f4f403441e8fa69fe70c7418b8a249f4f39a47f98f890b2a3e9c8adc05d001d45666bd8040a2af299c4738a7ea2a31f7452a5091896a424241cc7d30746026c41c814b0b2223741c348398746026c25a8e5b1072116c2ae814718f73e241c34839896a10444e885d50a6a21021d1c09b0746172441c8c7b029643643e79150a2ab2e0415c515181360e8c2e990fe87070e0c4348d0584ce341263dc83918f633241c3509193a2424420540ad815a2b8a63dc09b007e33ec8488c7a81f7218407d4c7b81360e8c2e4803f19f600ec25a85d51072174c20590ff0e0e1c343f685a101e626dc63d50ed9082157467d814721d921062ae8f9f0b4120e604d83a30ba6172442086291eb220e2420c09b1082453600583dd16f121061d18cc9013640342e984b50816115c42090e706fa1e24898c84f0ef603ea873c041199300f40a18cfb0b41210604d83a308ae174c1338259106e439a1d1c09b096a0f8c1aa8821189e002c1d188410b9a16840a5883f199244963e790d9a1da18ba664c83f02962d4486c804107061384892828b199143662e68b510d7217cc0a5803f0c5e1f5467e825904be20241ae837f176a09040c790d121b220aa88ec98f17661f6c5588c991585210604d84b508221ae44208daea2030d54627909180162de61d185a090831c1c3c44839829620e4420862922390e8e08b814301e5026e04d83a3220242447c48b7907fe3f8c89f9027001d2de61d190911f12440404d91310296409c5ce91310746450c5bc50939e0a0af2848d0911fc644048989093204e0e8c04d914d07ee003a8a6c9d116f144fe5b5800ea263026c1d1910116d644c2848d09107452de65bc87289b57052c6d580409d37450c74d8408a2633ccc0075101a1263f8c1c383a31fc6424c5998040990716642cd89d103da320a849cf89074542461aa910111ba3a1c0204e9b805e3fd246ec2670e510e8e04d83a30d0e44c446e90911d36205c40f833f06820cdc01884ad212620e41c24e9b81360e8c46e8e9b07fe444e838910b81e2003a74dc09b07461a1c46e909122623a6c37d86e90e02450c8858041225e185c31290899de242ea74dc09b07461a1c46e909122621ae474d9113225e409c326800f00820ff42cf8307060603a4844803104820a2c14390cf1cd944be5b5864d0b31444e74d91310709424601f825f04b233ec78f859f001e0c0c07483fd227d409e02084d91e3d3a6e1bc8b5d06f244c45b5864d2215237646e902711ba44c41d186870136424488983ff080a101c8a88387007e003c67d914d1d361f3c317856b225d3a6e3748e9b0f9e15ac3cc51518d7245448a051539542348c57d51518746444c20383ff11ba1a1c04d86b90dfe003c8a6914fa19e29528a6cb8105e13abe54c8a1715e62afc75789f881b73adc5348297063a036a889d09111ba44c41d18687070e00fc67d91130df61c0c2cf81ed073a449c8a5ca21229302c451f5113a12244c41c3803f19f623741d1868706ba16642cf81ed073a444c8a3c6b92281449e7f08b0ea22736a435c86ff0dce444c30a8a59219e449a8a2c7db1615450e25683dd0811424646e83a301361ae48a18405080e41c43e8883d0f9620fc41b859919f6133c32680e7006203ec84851438d721f2c41f8599095a0f7420486fd22831f6c73648dd91ba0dfa89fc241006144f65388b0f016228ea89dca61016228aa89ccb0315422c245638afb083a144c337875519c544de13689fc9d5f10747575135961a2bfc54e8ac315ee3adc20e8ca91901237646e8841226218a430c8f591072205c1be82590f6e4232899ca7914ea2a045958a84a26300f467d9100a2530a5c18a82faa24f2ac45378aff15862bdc51c82970a2619bc6f48eb6a0a71aac88a8fd30162414a88ac4eb14e53f865818735161126fe5418eb7150123762cd85990286237467d43a381361ae44df8fe3074641c4078830301d2207c32685991fc20dbc1b9869d1b5e3ed41fdc62f001e138426983f707f600c43e687e501f6431a7f0c9bf0746026c83880f10c9a16642f98303103e03a41838fe306ba0f8c7f0838504b2003c1fd8031048243fc3e6818f21161ae48698cfd22293f861bc910a8c9b) (ReplayFast.packedGroup 6 0x2b745418a1708de27e23d6c7ad078d475e2b68f149c5338a43ed8aff153a2ac456187630cde3c8a8eac82b19161d8c8e44f6397023d8a8e9ca6d016228da8e8c25d0481473e52c8381147d0e8e1d18826a39b1d8c52851cb94e229942dc8a5ea39329a41b18a80a14b42945865153a2a62c3273fce7f1569471e8c88826a38b33cc5254c7f8ca20f121d6cc7f175a29c41d68a64a38702c451051c1975a28fa743c48f1d0d46fe13e82409d07123c74151bd8bfa29828ddca3d058e2a2a739ce73150946168c281eca32f08f41ac4e9ba286102474d87290e5e46540168009232e00f43c651b98c2a1f5a8dbc48f0c2e166210dd1b50436003a8dac72b168a2d6a85ed1ad14a9110e5798a9918a642f422151b38b36167c3148cfaa3630be409980de845f08bc3ce420d85fe0bec125820ca2ff1ffc8bf51af94c246846614cb78c5600f465b859b095a33ec3b880e2a307460c01851ad948646ae6918a4ea3531dc442148b79486292c52384f1116d469e5218c65149d22de52188b7149d46962dc8a4a9dab047c76a51a381ce003a8d0cab90b722a8a8cfc785008146768ca8040a3370f041e282e502dd38fe2898e3e9a6b34d4554505d949a417452851998b722b6a8cbc0f3043613842ce51958e5209843975193859a27928c8ca4f231f1d64529518d8f0a370a291c52314a5462e0208785231345f40075187958a2acc51d8bd313f93b8677080cf05ca05c28c2c03b0f1a038a8c1c78504221caa076c0ed001d46060d482b69fab2c6c7ea4fb58c363ed28bfc31d05fd45f610d872a9cd7052402e40e381c603b47354c7f951629e453e911118fd39ae7358030a2df16648b7859ea2f7274438a91798ede1ca28bbc077001d45d65628af918ca2a7a8b9cd03144145c655f8add19162fe28b7c14503d945b666f8af6a2d31d8c39c8af8936f2c6c510413b81a626dc09d80cea2af299c1b18a7ea21f27442058fd3896a16626bdca7106c62a22664c7631759322e535836315051f8e2e98c4e87f70a143db43078b92313a181c7e315fd09ae41a87b6836b0b4c64540dba2ae204c39c8d1481370f8c35c835d013612d406d81ef1af60f741ed9017199206d434383f907fe1bec37487cb0bda0fec015830300820e145e683330be2422c30b85a109c60c1c272824104d61f3c52c8ca9934a20a46548fd2934b26943ac875715e53f4e41489db13561e7457a8a9b158232cc57e49a595ea1d8c57e43038b460d748b2831306060cfc2d0908b0be6295c40989c5173e26921fdc5a306ba2d44018908b01d204842e785a12126449c2f9882b13b2275c4a989c71496295c7e98c6107f60dbc0208625148a3a2481743fb93ba25fc5298cab14e906d606d8d7b202e026c8b485d30f12036c0f78d7b013645a4806853b0b92405c664800d0e121f2c887838506660fec0da915f85ba0ae21fdc09b22d2403406d81ef1af6405c66483dd07b61f2c2e4910f070a1f3c2e985d5001a002c1fd915ea21f1f94887516981b635ec80b81ef013612d4208870722d21e248b5c33f0fca20628b4cb510f1135ee0f780db013612d48b391691af61a1c3748423201a1f2c8484d7ba2d2026c25a81ef22ce036c72d840f0816403422b86f521220de41bd8d7aa2d3026c25a81ef22ce45a434386e90e02108c2e485d30f961f3c8445169813612d40f7916722c6103a8b3c6fb0e0e102a8b2c25f04b209028afc5a1060e0c0c12087ad22bd458e2e98788a02f0f743978f89164e0c1c2d0814b202d458610b872ea2bf0e541208d050f4645662718040a29b42443c4513b8ff2295a892c6ff0e16102a664c14b1991443e01f8f591a0935ee02086290f0635ea876d10b061d43663b8872aa1233e2410b872b0e5e123c3c6505399e2003a764c25f06e201026d5c3070b4124460a38040874729443b18a4e873b24445a841db8426003a06dc09b096a0e8c34380db1f120e0c0ed81ef0e06108c2e4853b06fe0e747d341db9b56076a62ad13b158d2de62c8872909c21e32537c5351d910eb66798a60874b15743eb43838f9607be35c8e3683b7002c2488b7881b70e8c343809b096a168c1ae83e303de052c1c183f907fe29bc0ed86fb0dd21c0c1d283ad0c2e173c2e680410062097c12c824101b62e041bf43ad829643621d2c14b0c2a0eb41d2490b943e28f40ec89fe874b1c0c37d85f10242048c82982bf05ba0dfa0edca6f07460e0c1fc909103b60d7435c8c5483b729bc40483a307060fe40f7814b013617cc34385a306ba1ae4312861500823d6412f825903b62d4412088151a0a1f6c5868a9d160a2b84485882a83b707bc30a8a6f07460e0c1fc83a503b61bfc8a343a581360e8c1c183ff096a07bc30a85f1024604840a586250082099c7ac909114de0fe434382bf06fe0b641d28716a12329bc1d1809b03de1a1c25a86b90dce1bb43ea910f02960dfc87e8387170218bc12f82590482312e2e7803088633264523438383de052c04d84310b9229bc8928a6f013610c42e481ef02964364537809b086217242e9853b074610140f786870d7218947ac914102961bfc1c1839d03b529be41f81ee886307bc0a5809b07461a1c25a8c5108461bac38286fd107e10c41d6cb5106fe0e1c6258bb5075a097c12044318d72443c3eb86150f3217c20f7c09b229a10c206dd13d1696)) (q (ReplayFast.packedGroup 6 0x1a7437f86fd196e1c5c40f833f0682300c7f491430b3e0c140c681bb0be6296486790b08e2f072c3438b5b0d3a1bfc65b86fd215e155404d86b90e2e39542cf8ead1c52084c18483330fae47643128f5910d24402714c0e9180617cc8458e2908ba06ec8058aff22da2c32714c5f31c51402e6a590150fb932de8578cb70e2e18a430c88351afb3d6488047178b323fa467d821321a91a768578b5b0396155404d8d7d0d3a427440f833f23723fa234ec6870d721c5c3828f3f1fd217cc72a859f1d5a03a401884070d3a1174714c6251c52454a34ec1c50d3a1f5a7f4c5990b3612b407480309e7f1ae41098309066639b44db87dc8e2f1a1c35c871708063cfc72a859f01d200c41098309066642cc7364f3f8b32166c67d80e9007e00c40e78f3e9afb42bc5ad81cb0d7235f42cc8835102e45026bed1b301d21a1c2568cfb006200fc10990ad0e0a42f25add113215d1ab672a87188d5303bc18841cb839642bc35686a91b591ab60e590af176235f404d86ad0e3212b42cb830b062208e4018811f008205248ad47199e3e003a356d13f215d072e85785550d5a072c37886f313a2102c8388f1f005e06e40078719103e0c1485147198d5a43fa0e5c6ad215e026c5ad907101de03c43e8800f0e321be4887909f038e185c02081cb043207cc8ed4719a0e203a438c840100623d9e1098309067e1e225adc6ad215e1554207840d06aa00bc37c8f1f1d5a16640dc87d1001e42840e5c45d03960102356d0af0d0e2d6c838840701e203a401886ad001e3cfe109818c96b71bac85786e70d0e450c78f859f0d5a451c40f830516b53ce654c8afd1fd22b72707c1971c1e1d8c40084e71e7107ae0f582688b0721942c14eafa3e62aba6a0c95b13f3469c523483b82ae27da2c2c21f06211556857809b1076155425a853b201a157e7828d41212515562aa87eb0aaa1f3441d853f00f215543e7800f0aaa0f8c857883b1816157c78a809b0a7e482488785f313a21f2c67887890e121ae48698a4d148e416454c8af313f2285c79f8eae8abf1a1c20387ed1e0d15568578c0b1076441c22d853923fa2744205910f1e3e00bc258855f2016003c7568c0b0aaa1f442c286a90c5e00fc86d90cb033e3d9a865d0cb0e31436e19882eea0171c54829900b0d720aec16090da8abf20ec883845b215e14e48fe910f13a23ab478f8c0b0d72185c2af92050de645ec6d75205a41a1c622afc83b215e441c22d853923fa157c4e892070fad47f634384072125441e41d853f00f2003c857883b0136302c29f808100f247f490284ad220d47f6343840718063c148fe520d801e067c0e3845ca41301e40408401240b3c1401891fd83b60c2241dd0af013620ec25a8c4f18a23c1418580f1240915562aa8598a3c716e455651db8d5209a241dc83b215e026c8fe91da9c8b2bb45098e4514fd476e78f800f181633c482a5101808211746d882570f6d20ee857809b23fa3c7c605883b0df6414c84641df932a077a7bfc9d9132a440463b8f7e90771a1c857809b23fa302c41d8e5d23c6451a22ec45d008120ee34390af013647f478f8c0b0d72482437e86ff081200b401784b11e6a20ec907921123b61664312920d0f1e36c4007520d90d241bc86587b7241a003a8edd0d123b638a2908cf1f20a5483e857809b23fa482478f86870dfa10240168f35107647643eb4f35866209cc79a483b996e1bf420484b10d0e42bc78f8599107618a441a800f0f6e41bc020920d84ae0632905c729232a1e32904d0af013647f478f8c0b0d72414c8a052078c321662902c68708063c1484983090616076c58851fd895a0d54782868706120c2c84980f11622084c32650afa15e0ea43f1918503dd42be0f791fd075248148574d99807e3662902c70713a2459c25a87eb240511be869846f075a45c46d187632181480e8b7853ea15f0ea42914db38fda42bc11f82b888df295c4ef88871b6611ba8fec1ef0752103437a8707189e0e0c1aa8cbf0f110ea60f783a923fa48063f28b58a3ff294c5018e17148147f61d481ef0e0231448c2c7e5102d44e651f89a51a4a32064ec8a4f088724d44ca8a4b0886320489c90b5158144e649a88b69d3744e455a43a983de1a1c1c18e9b075214ec85786fb0b921c0c5109149222942be3f682ba87530ea40f787030df60e0c63d5089a2de41c467d803d03d90ea674d840703de1a1c84482dd0751422674d81ef0dd21bec1c19089197e3ab48c24cbfa32a3a1c65f508983de0e0c34386fb0dd21c0474d8407215e33ec01e84d9099e1f3c84485390fea0aea844c53f1e2a02040b6865d2111461683881ed0fd614fa857c48f0a1a1fac3e787e50fda14fc78a82b7010246141ab83e90b3608e46cd872a9d3707bc38086e90df60e0c6288e9b215d47ee5738a15150226bc51951f98a262632056c0ad15bd47de8cc8aaaa343468456251f594ae46968d28a44a3e72c1c2dc8adea333466457c51f1857a0adc17180849f673ecc47351ef9b2e204a8f6c8e718562eb28f5d1c3147947a66cb88131fe629cc5118b8714b5479e4098ff31446318452d4d159026345439a8a6d11ce2a128f2d0b314a9478e3548728a3c3349451f51df900a3aec7398826a37746ec3ee51dd81622eb451251db8be616628ecc6150b31332656d8a65199229f2237ca6b1602) (q (ReplayFast.packedGroup 6 0x42bc2aa883b19be3c44845914506120c4c40989cb132a42cc57b8b0d15862a7486f8afe9e2340343978e0f8b2a082a66fc28b2042090241dc3ff201a12d4109910b113d1c5e37d87070821110e0f787cf08851bde810830c888707bc3e584428deb29745328a5f132229a236cd1610f11110e41d81ef0372164c25a85a301360f8c35c86d916a217342e98f671b32003422184110e1a1bd45bc820b044e3fac14a86e9a246151c120818f19fa293452291f9148d110e0dc86d90ba620ec0f786e90be61c0435c85cd1b322de474d83e3149e294c22189d90aa6324c3de869c8db320ec0f781b90be612d466f8f7f1b321b6420784110dea2de470746d999be20ec3c48f7f037240347b383f703de1c5c37b80210a7614d466f883b0be6168c04d8b27167a3a0c3a98217047208d43178149027e032c7cb8f1116122b945788aa11516287c36c89fe9e230eb44ee897f1e223e8454f8cab160d3e868958fa10e823ecc5424f97878a1fc41df47179efe06e48068f6707ee337c41d86b91b363e5c67e90bb0d3a1ce438b8ae69ecf06e42c9809b1ecd3e5e0dc8591164e1cb410b90ae9eff337c41d81b90b223ed48ca878899bf20ec0f781b90b2217cc25a86e90e02337c6cd87291efe383c2044f7f8372164c04d83ff201a3d9e10590ae99bf07bc38086e9107606e42c885f3096a172430b84092416337a41dc1ef0f961f3c0dc81ef0df612d438384110b92174c806853b0e12164c04d883b041636cc874483b837207bc37d84b50e0e10442e485d3201a14ec29a87090042459c37785910be6168c04d86b9164e2cf47418ceb0ea61e8c10b82390c5e052409f80cb078a29641d689d913ba257c4ca897f148e290c7888d6b0c7a20ec5404f1195c629947d98a7c96832b645a08ade9d0f05445944b77867e2dda46ec7db11b939ae67588189b4336843ee8b0a9b43365c7358a73151636844734e6b9b461f744ec8a9d15ee391c5614e459c8a2c2c51d8a89058e1f72722cd9723d227145cf87db104e2c32720c593113d18561098310837306e41ee81ef230a18542cc4e298e722b7265bc56b16b5320604289b48c2b07bc3e586148c4b44cc54146158c2a06e41ee8ead1902072c0f78625007e1f3c31746258be60f7475680410c4a383c1ff83f7196d38568f18adc9c1f1f34893908b0aa627644ee897f0f121ae452583e307f2110c57a8e15155646646554cb78f9a431a64dc33105ba326a30ac1b907ba072c0f78c81196e1f2c30a85f30f12337e35c83f90dd23a6c6cf89d9132a44c265bc3ff0f11326e184825507810936810824d006132060f78f4d03de1bec0dc83dd03964152357ca4d0d5e295c87189d9104e45a45284c078df641525add0250cb92cc62dc8fb2860b4754413424d841e46fa10dc51318c907ae10781eb0481072e7568e87233906e60e590af043609340dc85990b3644bc7f484ad19f60c143e6833f047e459c01f90c90f1106e60e5918503711ab640086ac8f572004528471795762a545758af121c23c6c56c46ad9c822bc234ecaf316062a6455f8add15fa269478d8c188373072c3e590af0396093410d8e550b3e1ab418281b90f1217cc35c86870dd21c040c687cf037609a684590b7224e23547bf8a508373086c8578555039609343568e550b3e0c140748ead0df61c243779167005e12c41ad81b921aa2184880424d8436072c85785550136207c126912f20323fa2126ce551e3e3ab41268629001e3e5c020424d9caa3ab42f9824d0d5a0c2410c80410c4a185c3e6878921160f8c35c8701224e26946408826849b395475685f307c61ae437d87070e121bbc38c8309043201043128a57149e422c86990e313b24734413421ba15e09a41268b6b0b32166c12380ef047e123c10d424d84d242bc04d8b31049a0d0419f87ab00610936134809b215e2cc438c824d013642bc2aa84ad0b2e0d544e8902108b614fc08f8248849b026c85781cb0aaa1c041359143095a165c1889021042e1fac124811f049909a6857809b1a7644fc04d90af1a761a7438c41cb839642bc04d82690e2e026c85781cb04d22cc438c809b215e1a741344b3199e2165c2c247ab895a1c6238bc26b095a09ac2cb85850622085c10e8031023e003c73590268d3b165c18544cd823e0172135c59f060a1cba134c1cb215e026c2cc859b048e123c10b8309042e03bc5b5823f2369072e38b81cb04d62d6c0bb869d215e155404d86b9166217cc72a859f1d5a301c64d81d30e16103440f8c5d099a0c143cf87ab04d2010425c8625196e1f6c57f8a8715ee44d4400836506ce3c4466f4cb7a3762c32134c1c504d1326e60390af1662072c135869d0aaa1ae440f85f307c60c4c19b90d1216628e457f8a1b15da383c57b4c078d3a43fa601ce452166301a598d0af16b61a7404d8fe904260c2419f90548e2f1a743c4881f215e155434e8789066e1ae46014553934a209a135cb5b0d3a42bc04d91b301de1c5c135870b13a22cc4020877d04320714141826884d71c5c8578b5b0d3a072c2aa809b0e2a115c2a9891d236603a45ae877d04320c241fd835b04fe09aa1fdc77d109e0fea2a9d0af01363fa41098553196d1c5e85791b301de2d6c34e855501361ae438b8629008208643c48c9b18073f548a847179ece3fa234ec1cb215e155435c868716b6) (ReplayFast.packedGroup 6 0xd6e2d084af1e0a0cfe185830f04be088a14ac3e1001d089e11f835a83d7140402041db847e0c320dcc09b0f9a07ba08bc04101de168205bcaa115ca3984584409b81361f2c08b809b1fd6110c0ed81b9096a02dc208840f0f9e1c3438b83550b4217342ec8b51001a002c2d183e30d7207ac079803d0076482c14a82270dd107ae0dc809b022e45ac5a8409b83b602dc0dc84b5081e045c5a885a30d72026c3e981eb1bd62c9c59e823916bd07ae20883e30d72211c38585310751026e0ed80b706aa06e425a840f0886045c2d085d900161ae404d80f3007a07ac9058dea83d7076c05b8355037212d42078443022e168400585d9013603cc01d8e5b0822116c4208b510b4607ac59e82391cd507ae207800d07c61ae467e8227223a07ac2988547072a063c86b41eb9012237204dc1db016e0d540dc84b50886045c2d08b511042396c04d833f22c203bc1d287110bda138c020827b03d50e960ed80b706aa06e425a8443022e16840778b51067e208472d809b074a20621d4d11d0fb62bdc50d8aed196228e21d2c79f0749045e08b87cb0752076c0dc84b5016e045c38b840f00160d542218f910b42173c079803d241641521d4c1db037212d405b81170e2e0d542218f910b9e1b64018411783b602dc0dc84b5081e002c208845b10420d5422186b91f2216842e783a9022e03cc09c8663109a45721d4c1b9096a076c05b840f08863e442e783550b42002c208845b1042045c079803d0272198c87f8ceb2415045e0ed81b9096a02dc1aa84431f22173c018916121fd03165438325147102de06287cb0372045c2e681db016e0ea41fc8443018a17641ee85a10f9e12d438b8feb0e06002c079803b052a003401e8b510d0e0f8c90582270482151c88a86b92271045e06287cb037212d422181db016e0ea41ee83f9018a1c5c3e7800b0b46026c2d0811701e600c42f8803d0272482c2198863200e1fd41e1823d078d10ce4048a5914ae34544d289cb138a26545cf91c10c4909a63f587e5200d09361c08a58818b02dc1d483f9217902de06287cb0372026c1268b511ad2026c0dc824d16a2082c2ca80c5016e093422b844d03722d4419f8443096a026c5af830909c6083c13440b7849a06e45a880c50b9a02dc0ed8443096a026c8a184090a220f6c2d080ef067e2d7c1d2cda10611093605b81db037212d404d86b9228209342f880e9113d09362e78c030061031605b81db088606e425a80c50e02450c2d08117006245848b5908c839b3c148f840c5816e1a1c0ed8443037212d404d80c516a217642e6833f103221b412681cd089a115c60185ed074a09a61fc8c8904d107368a184090a2245841ed85ed0b42138c77f40c5837212d404d80c5006203a45b740c5816e110c0dc809b018a113422b8c030bda07341d2ce0f09c5073604d81b9018a0fe46018555088612d464481cc84d301040778615001d073638283f90d72003c109830920424792062c1db016e1ae48a19161228102de0ed8443037212d404d86fb0dfe1bf405b9143081200341ed889f0f52073408b80ef008200c43be827f1ae502de0ed8443037212d437e91430812002c1ed85a1022e337c34390931e0e021406280b70749077e5818a35170e2a0a0edc1db0f96076c22181b903be1f3c2e4846f0ba6175413490af00160f741fb85a101e600f490590c684d306e40ef846f0ba6026c6be41df83b606e42e4846f0ba6403422184b50b46026c35c86870e020ffc28890af180617b4845820b01e2165407787cf086642ec35584e3001e083c22e830903760c4c5278269102642fc4e581df14a11aae2f6843322b111be0ed8443037212d437d87cf22ce002c3838709004227442e485d3201a14ec2ea853501360f8c35c85a10d56422c3578f9f01e600f401d81391eb21e3c06580fb08dd1abe2af90d3149a291c52b86af0bfa38a2355c1db0df61c1c4e884430b4206e425a87cf0e12459c2e485d3201a14ec2d1809b164e2cf48ca91610ea61dcc3d18239046e010409c8f97057a1aaa387c66718311aae35591151b2e479c61583ac83b706e42e984b5013639140ed870f07ee42bc41d878883b7076c0dc8e450ba636bc87f8771164d1ea63bd88430f52138a6d7c09b037212d472285d3201a1ae4857889f0b2a45846d74e458372174c25a809b0d720ffc8578e45228220ee806883b22c139161ff855519bf1ae437f914e83b706e42e9809b03b6337c38783f7215e35f6788878899bf076c0dc85d3201a026c1ff90af0aaa300c79f910b0415300e707916083b706e42e9900d0baa14d422184b503b6300c72d8d7d07ba337c4204da1841e45626bec1b9096a300c2e9900d013642bc44f859519bf458482a4c03837217242e9900d088612d404d86870dfe0ffc857883b0b4203c4077800f0426063466f81cf10d200fc6be483b8b2a227a0edc1b90ba620ec2e4900d0a76168c35c81db18060fdc38a8daf07ba2c9c59e91610ea608e411b8e45057e0b0416f8da122124292722ce450fb64292601c1db0372174c41d84b501361ae48578555224a300c788d00d042e3c420edc1b90ba620ec2e4900d0886026c35c81db07ba0fdc2d087151b5e0a2c59e8ceb0472466a0edc1b9201a12d404d90af20420c2c18480f103b520ee0dc85d3201a12d42d1809b0d721a1c20286ff07fe)))) (q (q (ReplayFast.packedGroup 6 0x1c1c5218a4b075221043848a4b0d7230b43848a4b19d21d3435c8b650e96180c06c43a99496264c4cc8997138e25fc4ed874b234a0ea2420c9cb12be21045234c2d93ae30b2420c5fd108130b6674874d0e9630b206cc0d91419180e61689d912be106c3018841148d30b66168a030837199c0df91d508362d225b2cba7148a46945b251d98f9e07ba8eac69f0ed22d221d4cce90e9a0ea425151c19a2207ba1d6d1710ec60eb25c6c5fd1945262667e8aa71546297c5468aa9156a46f42fe8cf3171a275c4c491c0a2a717242b581b90a79171e5d385c7193143761f790dc996f17245de856b196e454c29f45c78b8e14ba8e8cf1d1831470667e8c19132e276c4148d9ca37f42a457851bd955a1d8c55a51bb932a46ea603cc0703dd4106579904115f146ee60c8a42a2b310cc8ac4e299c522b8a2e3c10b0b8d1e2e3c59134a00b166480285a0a37339645614bd98a862f6440f51b5822205c28d9c81f0b36467611f811500612f462e68bd098d329145108c6913c9466e83f8f3ea33328c43338a329b0b3614020429589be136c14a478b807a00ec3c551858866166a749c4331d2616628bed1af145545ee3c18d8486af1cac11c8356a2db04f40a380d0a2ab0b648aa516b850e0efa8b4c48901c5320e641913aa2cf1df41ba8842a2b3166c2a88660a2a704e40f6515180be3234522514f8ee2453a223c7ff088d453e7c490638e563b5c34845338cce1ffc2dc88131396262c3a589c5120a254c1f78b850a5614cc3a687c70a2e0bec17c80fd02f6418a71dc3170ffe241c71d5147952a2b9c554821b1575428e5468a8f144e144c851514594d2298452e90e518c938565558aa30e1e2a321d2c3a5092914a6294868481b736a406d90970e72385289fc2e5078d44ee2cd81ed0a8544e60e5800e990b321489c41cb8922072a80cc63b203144e65a8891c990b1dc43958239190914460158510a26b0ddc3158842a267211c86b513180e2003a897c1591ccd44ae10b91131cb544962898b949127224c494511d9f26143c26a8728a227085c7964b95900a2e54531c80514c5025e04b800ea20f15c429e4dbd86ca36f2880cb4f21ff175c40b50e995020b1c519427b922a09ec395872f09b61e3286fc80506c60c5414b84f6a1b747440e84cc9a37a332286bcfef102d43560d48030a1a33e7c007504b838a412a2e3c02912e2171a867c11902360ae2865c5cb0a06196a864c04b00d9431e2b88f14a0c72254726906310dd42ee3a99104a16f06cc0c48fd4a167107c1ec5027a04e0104007821d1e59064e0c98684a16309543db50af84be0c2a851c29711513eee14287751f7542861078308a13f120425b4dc38eea370a84ed02106de0f12638c2d9035207e2300ca971a7a2a620c9c2970326180463889689a7b200469e4f119b5a003a700ca65052e28ba6b5ca8f0bfa2a4a2a8c1390081014620e85a3201a08a402889d913ae27744af8995138e25fc6b5855123de18f43b5812b0209014620e87f90cce2e34413882b185a1dac4c4889b12ba25ec45d86790c7a01440a98e009313271c3a58e90927b288c75d8a24882f0fbc3338989138e2e143a5874d065a064c44a8899127a393423e8969053621dc20b83d89d231d347884b3b8a0e3a42300c3ef13122e9c59d43a98ff218043018ce91e2222541d4882885fb0bf42d0505981ce003c813c40f204d40fe006903ea04f01043ba917ca04b21945e0501994ca330c517419d833a0854120501594d2239c540500f891233c27e6c46f1f9a01027eacfd51f45402e248840f0886045a7efcfed00613f56244872e9f473f7c0184e458a0e39124a5c3390512252a7d0c21f001d252e10b81a9048118fe4a5863e9f3f33c469d848920413e5e3fc89cb020e190e1b286429eff23e4083463f965213d40a8863e85fb33c48854183920e1d3444e8b4711e22ca409a82fd03060bea7b3d0211cd53d6624485050802174425b4e619cc23f748064e6196d639841234f5180e6003a7a1c4eb14cd3cfe2a3881e981b3034700882a9e2333a47004eff9e0a39ae185830901d239aa750cd6916a13a460dc8e44837f06fc3b58f509cd7085c0184e61842e39a472dcb3d001d391624485cb096d0cb61968f429a4f08dc693464386523a420aac1550c85383e432816b187937ae09c8daf822205b26d0c53d0a8615c47524d7d8852003a6b9c0790a8534562448ff499bf2d4440f4cb1a0622d42625c61b0b35300e0d781a716a23fd440f84890a8d2dbe2e185c111292426338869e8a230204288444590fa253422244f79212276417c8ea11051111e18e829705f111162228447093e13da5afd13b238d2cb63ac8a4e91bb40342cd486d8f3e2a7a420cc651077144c52247a9892a3c7a3cfca8d0b722a4a38bcb7506111c463bd87b68dd308fc8488c03103d0e761ce88168db30dc4357c36f00811aae01e83848d0f302c0d78b508c4b3c1418546159e02403a2f6c49107c21ca426f920a8aab33c410f818d091e1cac132878c8a2340342a1448b8b3616640748485006111be0788b6b04160c2c2d0900d0866048c25785f088b72cb400741db9306076c0d8445785b641a2226c40f0081110e3ba8be28867172c625440f891e1dcc39443a98ed622821adc00901e22dac03c835b0ba206bc84943a5891601021cac02f1f45) (ReplayFast.packedGroup 6 0x7bc0288df500a207bc02787cf126f3fac37d87030e021ae449b8c05117244543ac84eb14c2281452e8a6514b610742fe84f104ee33d44d3879c926f1f9486b41bd934a202420d866f0f3627646cf8d251991013e0f780511bea07bc3e781bd00a207bc35c804f0e1a1c2452791730e26293437acfeb0de91c4e5368b0915ea2abc57588050cce320a027c1bd00a207bc3898707126e22e47f5804e926f301c57a4713837a01443898b7f1b2629a457d8ae7142a28cc8608be11501064e53f8a6714622bc45548ad913ea0d8c136401192a624d44af897f0a5e0044224413b8cce1d6449b8b4b02762ce45b087450e860fbc2788f7314c220145d689d913ae262c0c94b3994562ce4513413b952604ec55c4b6194ba2a3c6b5912496972a345518aa71e36385245cc4eb14d1223e0588af0854f199c5a58feb1f8213ac88a8a6121ca28147d58a6514b61d642fe827719c6107c210888f191e09dc16188b90b7616dc15348b984ee0b0c2fe866723f2303c1f882a791720a9c3a28e9491730a6c14c8b60911f0b0c2fe85a316a247e44758c0f04520fc444c888f1172005c0f188e311c22e9c5cf895b16ae3b3c0488d1896971e445a54c83958242fc85a8db6980f06f402881ef16fe1c1c5368b0915d628dc50c90ef100a199c14b88a911ea26bc7f58a8496ff01440f7871310a631bc0f780510e26214c0de88171e86168c88a84eb14c2297c52e8b8d14c906f602881ef0d7206f438691d9116e293a008cd190c82017c0088b7e837b06f452748b7980e435c7f588550dea299c54a8af121362aa455d88051c451bd652c8759116e298452e86f514c922de3ac8d2513b2265470a8a43126a0fbc45b4c078706294a59cc5fd0e4524de3ac8a7514f229f437acf1b0e1d06f60f780510706476486b8feb10aa294c027ca3f149629045018a4d148e1ae43a287430cce296452288050eb20e045d685fd0a263ff467189d913ba06f420f895f119e25fc68c804f1dca2ce21c1c85321ad01460288a4e83070b244f240518706014206cc05f191a291a028d1d903de0364381809b030601443048fa680a307bc06c87030306014489e818303de036438187010042014435c86f5126e320c5228a59180a31548a48c06926f45cc65b8a3f169624dc62a4cb7a3d6288a641c8630af205ac1749007007a3c62603c5131b2e288c51e8dfb140228945138ff3180e0d8c8f6841d13b2275c68f87490e8e170c4af8995119e241c44c854f17de19c417d804d10ed24de18e80b112162a8450f893713fd1bd688a84eb180a315453291cb0bfa1bd25f8c70f154124362d18433198608a44e589c512a624d45cf8c8d17e224344144c078eb24772602d1d31611263613181d092af2c1c3ac8b0e922b352410889151e5124ee55a8ac712ae27fa3cdd1bb148d1a764d28755160518262e485c78ad614f2294c1a70d21060e1c1818289cf182434f418394ae060c0288ef0882f36a489384170e6a106e34e8abf0f863ce220bcac121de42fc3cd418383de036402887cf03de1c0c380802101361fb43f585ed20621a440d38ff5091e12240c180310076003c867807501ce3c64115c09f00b9060e3c690628277144c1f7870f13261d143a185c6826f12242e5859881b3295c7c18051949e07bc3e58a5914ae07bc3e580d9196e1f3c02887090df61c1c51f802109d604dc5238a0313ca290452585fd222d04de03f82e30ae604ea028c1ef0df629340f787070f9e290c51f81ef10c2301c06c8cb70f961c2437d84eb05ba04dc52386b9149617f4028859b190616640b78143091208ac1e1413780fe15cc78a8db3201903660f78d1103de1c1c60380d90f9e1bec3e591110e121ae43338417026e060c5308a0514be439452e8a5b14463eac20e83ef0e9a0b0c192898d1842139c2e08f968307199c38487070306282453a90a31bba289a0c1c70908363fcc333885f0f961c6c35c83ef0a52144c8b98183119e41e42bc89cb09ca39bc8f44529941a29e451582c3052e329a20dca0b145229dc4d782c306c63dfa09bca3f03de1c2460380d90e0e1f3c3e59111082e1ae45218a470702199c42f87cb2222291441d91d10ea614a45018103883a0e044f28ec3126624c449d8a41174e2e7c5c4895b110e362c3a6874b020604dc20d452985c615e460283570b9e059c32f44178cce07bc38387cf16761c6c38480210d72161c2948a61140a297c8728a5d083a30844128a23082e24cc4ae8ec30a9e279c0458e4b02d615e4068482585ba2e045b245298cce07bc38387cf16761c6c38486b9185a20945048a8d2146289c4c389c511ea0a5c18e8197198614a41564825a2e61eb452381838cce1c2435c841d148a0fbc2898c21238222a40c1894f17a628023d6c85f0e0e1c2401082e902d615e406886631e32051c3d648118592329a0c1c51307de1ae4761893312622e9c5c4895b0e96326438781bf18ca170c4088825030547064f189e1052e065c4548987170930b616e8b81148630145234c2382d615e40688f19028e0f0a602c83b0cce29145b2c3ef05720adc02f818f180921060c3800e8f3f29fc84d8fb28a6729d43cf8d6b1f650ea61d4831706c6180c2998aa28c07107461143a994ee29e42dc8b8c81b307bc38391c123b20ea43e5911101b10ea65308a5f14ba29948e58b8c81b3)) (q (ReplayFast.packedGroup 6 0x1f2c027885f03aa38047018a3f072729045e18a591b2e291c5228513149e362c1c98d6b14a2290c3e28a030ec61b343cd439386c60c5c48d89d9072610ec4144e038af20b8c3fb42af80ce254c47c8bd3093a0aba0b3c1670f9628fc5208a4f1fe645cc6cb8a5906c6294c3ac8daf975a47b44eb85a3120e39f22cec6611b5e16720b3c71d02ce014247ec6890d16450c75c4167809e1f2c0ea816684eb0bac3fb41678936352c02d827510be15e43fb82eb0042032c0b3816101e61a24005914318a2166224dcd7b0b4109d65209173147e3fcc5228a591442126c4f241d590be15d4284865b03aa10ca136c315052e144c0ab8067058a09b40ad8e7706c20d7c47a88fd17d6256c4bf89191a360e6c59482751ca51c7638e8a569c031a243459143035e069c7fa4ddd8d121a2c8a181ab03423fd26bdd1430d1135ae4678d658cde29426acc68b0d12450c688d1951dae1cba38ec051009e1f2c6cb8a450e3a29948e58a7314c217f48728f371b4530f652085b911ce272c4a98c3d0d111c763e58a45149616e452088e7138a2e7c523871d14b131166cb8a652396298453991e90bfa39c44e243ad939627145cf83ad1cfe3b6c581492b9b2e329c65b892b1c0233ba495cd970b7224ac3e1868907c63112677cff314fa28bc24d8ae4996f27cc4f489ef13fe16e465b4ca7954e2a8c53b8ab5145227b41b18eb31c3e2fe224ec18f0939311667791e6987b0f8c218405180a2295a33ec5130cce19f2183c85f0aea1fdc1838c2c97e3218c2bc8e12976f0e9c27e804080a329340288f7c83eb0d5423083df09ae10da081c41309ca1182028c051009e217c0fa82c1148a040c7d882dd05ce0ba43e78a4d22e60d645db90e5144628144f3856314b92ede3338bb7151e28ac5f88a0c976f1ffc4534359957a28cc50a89f70cda2a5a081c7cf147e293c526805103ea2edc52386670ffe291442f804f0a26040c171917312d2264c1ac830790be142461e865b018e16cc23483db060d040e28987ff10be013c3e58103185b217c28486630cb604740b6803d1eae1eea5dbc05103ea29140278a4710be15d43ff85790a261f2c081ca59114e45cc1708a431406311408141f583ea28fa336c5130ac70b2433641f583ea1ffc2b14ba990222832341c067063a0a5c3ff85131152253c47a8bd30d060ab232cc28d0402080c0c390091ab20f222b1ca4f149a013c028885f0fee15e42ba801f04c6158c6229055148a291c4539173026e30b2131c28d0402080c0c381d104ca098c3dc8659078d229e333851312d2264c1acc3591485126e1b1849a8cfb229c1ac41f5949a01440278a45149e217c3fb85790ac62ea43e581f50b36168c52c87ff148e19f45204ba990be1fdc2bc91730f9628847f98a5913ca29041c0849a804f0c7c01382fa96ff1d0487749898d8a2a52028c7cb00a1225e72c89d890db2c3c56290c32249014652b80511f05126e16280670936041a028c051149519f6289866711ce47b47d989cb0ed21dac3078953119e2294295829d053e35921ebc5131d76045653189d680a3014408a8af915f647dc8e490151b2e27145cf8bf90f9e2af208ac7cf022907d666c82b9057607d48ce411594ae46940288791194d01460288b71022a0b0417382e914961f3c5bf8a570b720f5a08ac11514950d6633383ef0d7e1c3c7019078822b01443e7804f10c22dc408a8a6915f22aac57d8ae723ee28cc45c8abd052e365c289828d0cfa1ecc4eb875319e5045602788610fee01445b8859b0b32035408a91a106b215ec0b78a570b722624514435990da295a08ac8610fee225c5d4857b051a05bc62183c9078e04540a1835917e608fc0fd489794ae2e3452f8ab5154628a45db85fd112d26268e582971b2e16e418e8ab516fe0a341e3835d1ca121b64368d97212e16e435f8b7f13120a34244848f1c092ede5598a5f156a2dfc6cb831d051a204c3d983c7138a1d4c1ae8bb696e3218402782dd0f9e1fdc2cd85991ad62dc45c08489095634426b5c57f19b20ae45c084890a0a344624087b10f76096c3c74cd980b2044c0424b71857203040f68143078501465278a4b0f9e01423e3c7c716e20ae2664c5650a9501463c8805110c2168c653ccc9147d24ae4958b0f151627fc51e829719b124ae888879f052e24ac653479f945628ec65b8a24875314cc3cf86bf075133d65878a891af644da653cac521862a2447589fc9257479c4e588cf0a2624ac53c40518b461e4402887cf147e292c6538cc994b2332452b879f148e29047e5871c99932acc55a8aa314ee32de2fe8fb2994f29a457c8afb21823ecc5404b8d94b2290c5238b8d1499014682a804f00a20a341738c8f9906048c08e83c8990717c4603c4b30f752fc618e8ca687af45cc5bf84eb21ca288c7d583d713cd2ea63fb857b22e62dfc27590e5140a288c7d589e703060f5a5bfc4eb14bd01467d3804f072a0b743e787f71f2201442bd801d0aa217c4207903f0a0a10dc2324551868a3fb2028c7cf05ba0e542d180210afe41a4257907f081e46542d090050ea61544064805f149e29145258051188e2a543668a1280a3291c2898c8d129e2e7c5c4895b00a233cc5f88af080a3430c8ba404f83de0144900804e96c329845518ab914f209b44f74b39883a13c45d449a7a1ea2aba027c1ef0f96) (q (ReplayFast.packedGroup 6 0x1d641b1904915b51e6e52f8a6514c2439452d89e7144617f403382c517a63e344ac85a311fe3c8440f46f58d120f8c7f58805194e349412689d916c2254c5108bd313c90a9e21c87cb00a2036422f804f0dea06747a18c0511721aec15346f59f021f2c0288feb08be139e273819289ef201414b89a714fa29e42fe912489cf45cc51f8805049a329c8868b6113b2277c28988cf110e199c6c4427b927629b20fac2e303ea2d4440a82b9056e01c411b81a31cb506f6601868a833b0674344868b080606ac5a891b2833b0bac2bd801b1a9a3fac0fa85d716a2205413d819d223a245423583550e5d03663e780d8816f2b7c53690ef15822a1454d83630c0500565638afb16062a2c5728b0915421d5433786c5083a2cac2788e9b09ce26542fd85ff135202dc13b827100290366527804f00a21e6c06c86f5112e1bd402780510f96117c27b885710aa1e6c52c80d9131206b42a881bc931316648a18692912f34a479f46f5809e014422f87cb09ee215c42a86f514b2294c06c898903eb15ec2cc8f9303e91e6e02884f710aa1f2c8b98a590f36293c27b845f0f96014442b8a59134a34944eb8907049a0364404889714f228ac73d9128912f13dc02888570f96117c52c89a51a4a27648b98a451012144c6b546f58f9e28fc52387cb08be014427b88551012215c1268a59221a27644af8a53148a277c4438897009e144c37a885510ae290452589e5190e17f450191a7035a0b8415b8d3f0a8d1bd6404824d14b244344ef8887134a36246b286f4912f117c82e479b94d2299453090e50f351bd659e9173147e329c12688971a49036602884f710ae117c3e5804f0b462d4440a86f516961f3c626912105c629644d28d2513b229144a980d9057126260de86bb13112d2e37a805116a2013c5a58c4d835e1a2a5a5c4f700a2117c3e587cf0b46215442b9045224226945a5904d175b34944ee897f149617f431e89e502ae29025a5cadf150a27ec85f8cc717592cf655a87e314e52ce655e8c4d02762aea389ca6d052e1c4a4d3c363175a225e44b8b6092772a141b189a68fc72b1c4ff8a3d15162b941368b088deb01445a884f710aa215c22f87cb009e1bd43e79045147e269467e9173101234944ec88cf14a638fc69a46f5947e267427544f780a231bc028881700a2013c2eb84f300a2117c3e584f71fde168c7f5917319fa20248918d4d0f9e1c4c3f1893b134a2ce469289d9119e144c55e86f515752ce68b9871314d2299c37acf9d0de924ee5788ac715f62b9473f8b3915411f8e5558ab5237a2aa47ce8b4a89ef01442eb8e790b4601447f58cfd0f96202422f87cf22e628fc653824d16c2144c4b488a913ae253c886852d13fe019c51e445f8f96014402788531c4631cc05ec8531032205c5a88239167a173472887cf047a360421b87b30eea08fc3f1845f1a9a15ec0e787f708ce02f4061872f031a16548ad445f90a6205c40c8b51070645cc2e68e510f9e08f411f83130b46364c51f824d09d61ecc3a987bb08be0b045228a211276201427b8e1f12a61f0c634445f8fee117c1014e2380a2214c63780510706214c3e5804f1c463d347288e4b147d39462eb8b51103208f47194e4b9a9a13aa711c7cf1c4538ce3dd8d810a15388e028838322e61f2c4048d9310a6013c51f824d18e60e0c4298f4d09d6364c6538cfd0b462d4414488190f663604189823f0ea61e3c13281fb0582288470fc93b1052276447c88cf0552144c03389ee96c32d845154c73a1fe13ca028c7cf00a11d1e3668a1c8aa3154436686c51431154654d86c71411059e61781ad040607fc14081d0826f43ac56f405180a2013c0b3813705ba15444318bf10fee15d46398b810b961d1a639c2b7057206bc66c91848aa3295c5238f81009e01442a88a4518e6384c5324c73949e059c2a88a451f02294c48680a307121d648e289d913ae27744af89c712fe2dc4525451f8a3e31ca5b8c7490b7217f4674912e921b293c5298759238a27644ee897f13ca292c8d285fd1f711546027805102ce04dc16e87cb16e215442f88885896a1a2238ec2970a26330c79b89cb221a18344a988cf17322d5c338867310e512764428cc2826f059c028871d14ae291c70f87cb093a28fc510804f148a144c6cb886314b2294c8e182e70fee15d409b8de714861d643628037083a24348db868b0a1a06ac88c86609c3f013c3e4849d893a291a3e4cbf10702103c34485750a1212646219038893b28fc52787cb148a365c8b98a210a26013c5f8831d13ca2944033866f0f9222a447f894f055a12745e94ce78ec626c44eb8ce68e3b295c028804f0e3a1f2c70f8a5f14ca29847098a729c3f291c028871d0f96013c7028a451c2b292c709c5130b723cdc8c88cf29c0b2b9455a8a3d0b72330c4e589531c6642aa6eec57b1f8d1c760b38051009e1f2c6d7871d149d36be34483811f4e310e4308ec7051a11543dd471da2e61f2c38e8a6514c24394539879b94d617f4705471d809e01440b387cb0e391d1e6bd85988e3b13ac430828d05ce323c2cc8c43087733ec344416782ce295a1c0cddd11f909d62bc827482cf28fc520804f00a21c740b387cb0876365c5e18a59148a293c1c0879b053a0a7c5298a030eb21b1c8f68d1f0e8e1d242e1889510de107c523479b8702463c18b8dae8877) (ReplayFast.packedGroup 6 0x2ad45598315100a3ecc1b18ebb0952275c4838026802b184c00a8a4f0f8a1ef42f982a10cce19bc3e580bd1fd604ec5308a5f14ca29cc5338a6b239637cc413875914da1bec6d7413b8cce1f2c05e83ad0f7a17cc09d8ac715822b143ac8cbb235d04ee3de87c30f9602f433383ad054213ac52286730ce21f142f9813b12760ea438186f51c0a12746f88ade8deb1f0c3de8b0f1c3a2c1a24ec2a11c26381209dc13b15ca2434571413b854213ac09d8703093a2c3c583895713fa333c41389d91be6254c4af85b7230e34641f9808d1a1912761508e050b721c721d6c2a1093a1c1c1d6449d9b2617cc15083a90df60eb613684ea87532bbc84b9147063a35548f7426d90c20b9c1468d830c5e052c6ab413b95de425c24e89f4817b28fc3e58d990cde199c15080bd1b3613ac09d8abb157e1c0c34581939dae1caa09dc7cb054202f427587bd0f861cdc33786670b0e04ec4078193127609b43818d591e722c0a136caf10dea2baa0c9c2a109d61f8c0c9870304f504ee15084eb0f7a1f0c39b86670be609b449d824d02762b7c6f88ae48277199c3e187bd02762c3c3018a9e84db1f14150826d196e04ec67740bd8f9619bc33387c50f861ef415083a912e633f47a1870901790ea6150873709d61c243c3893b07520e041d68b011c722b721d4caef15e2425c1d48ad88f0f0a840c9892b18891cde52f8a7715462a9c55a84eb194e0d8c49d860315190e463338a4c82771f0c3de82a10b72479c1e989cb12a6257c3c3854a802b293c30985f3054200541c887cb027629845638ac1100a1d6441389d7138e45f47f58ac4827704ec51f44f78e023cda09dca450f960e442f98feb0a2613dc09d8adf172a2b9227bc95710d90e461c88a3e88370ba42bd8cd68723364c5228a471496295c09dc5131105005651f861318de291414b89050be60a842c387cb07ae13ac27b893b002a2a3c5608ac7157229e436284f10eb22ce440291df022a04ec18a8363126e27644ed89dd0a2e356447c8995135625fc20d8ca90d421cdc1178ee50c820e447408360802b13dc0518513022a2b945848aa1002a1c8c57889371ab124ee2bd801b0e1a36fc3178149027e350a08ac11523bd13de15087e312761d6427b4c73858a2792136cae315122b14583826d13f931be51f8613148a24142f982a10f9613ac3848c7307ae214c6a68c6f102d0f5e5448ac507ae2c3a639c297054231144b984eb0e1202f44048a591b46276487888ce988b33d45714c2985121eca4bbc15b13c925ce42986fb18e52416150880f120a291452385131106292a482c7cb188923d640791a1158e3ecc53c44c78e121eca1ddc3bb0f750d7e14381ab0f3504d62018030826319cc338866f0cce1d243ff8315052e04c42e0836106be23d41b18c2882631ffc18a82970a2631844e589c512a6257c4828b5710ee232c476820d0262037c09a854c86bf1ffc18a82970a260d8443d889511ea23e446688e910de24144ad89cb041a04c474c84c706bd0d8644a889910de235c03182a9055a0b0c0cd435f8ffe239c254829706be04d41b091288c27004452a435f8c2625cc4bb8b4710fa0d7c18f45bb80d216ec2964b958eb22e52664cde10e8a2d1c72980690a59331e28a8dee86431d241904c71803631c2658c82322192f666588bd88e1f1afc387469d8f221a723b6cb590ed9216642c8191983606420ccc2c50331190e3fc864299371f3485643218ffe0c8232cc8650cb132560788fcc98e315c47704c2188423082637c5cd1ca130462e98da08f5b1eb45f84c0f90c23ec2602c5bb181d000e1508002978f194c7dd4bad86de326a0dfc6c1037d157e017855e96c314ec8444b4b90062f1a59ec5a519292b9e3c28f1094630a1c638469d8d2a1a724f3c29722fd269e3ff8c109313213c8b349158ba614f245cc03f1fcd22de4119110912f0f7476f4883852e16e43ff888319851e6e1728f0e894f129c1f9471382a218e4664445f8bfe11260a8863c854f0d943b5882e83eb17f469e40d9808e0832028d173119d00460288df50f9e004205bca9314ea289c75989ea80231f2c02880d91fd6117c407804f0b0e3e040fa8d59054e02dc3898a6915562b6c55e91c921822a5c5738805089213c4289910d0da20fbc17189d900222772389c45f00a203647f587cb1f0207d42c3804f101e35641538feb016e139e52186c5116d112622f805101b23fac3e58f8103ea02dc0278d590f3502de5368af5100a02da153c4e701460a9c59c86f514d22aac56d8a332392430454b8ae7100a144c001910d09e20fbc36889d912a624d44af83d50a5e112420a8d508deb2ce43ac813b1552426c54a8a310a26333c53387bd172904ee7ce813a854f1c4c51b41f581b2117c028804f054e435c0de81f5009e014406c82a7037a10e47c087cb1fd6117c37a8a3f0f37293c1cbc24d148a291c3ac8d2513be221c4ee897f13b22eb45208a4b12be144c40285fd1a3213bc2dd854b083e27940ab8f3b011a293433388cf053a159443b8271113208cc1cb46f595be29b457a8aaf21de2b0454289fb217e2bac402866702ae3aec4ec89dd12a6257c467897f1bc2152c14e829f0c82346c20f88731e4d0a9e7c087cb00a2036422f804f054e09ec0ce8fa684f71a24345818f07c63fac13d879b100a1bd46538e731bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c1d68a42814b2e9c7bb409b835a30bc028c20303fe095c0e8402794aa009c0288a4f022a3fac52b8a470f9600440528d9b1fd636647c18a4504f61ae4380809b20c6105a13dce1514b102967f580a514ad04fe37d813e814b029400887cb0c5e1384269886104f61bec3d8427b948a1f2c13d870714960c162dc8b8c84f7029400887cb0c5e1384269813f90c21ec2052ca4510c21f2c7f582dd0022052c0a4813f07860f1c1898a4714ae0a3400885f30a26029420d8a4b004216e406491ef00be318a052ca4b0b7247bc4e589cf12a6257c4bf8c8d1cce18f405289e4822b0e2400885f3144628ac5178115146e1f2c51e88050eb2209c4ec89d713ba271c4bf8feb12be28a451d8b710b723ee208ac7cb09d61c241364051949e28fc028866f0cce1f143e187bd002217cc01383530f96045413d8a4d126e06f458183051ad6276213dc0111b36199c3e187bd0be629141cb8361049a09ec53e8a8b1512180c70987010a6509ee33787c5049a0e045728add15c63aec71d89d6822b004451e8a29022a13ac8cc8a35126e356449d827a8703295c022c6730ce2199c3de83170b72204c4e589cf12a6257c4bf8e89191a086c733863b008a12846e94353802217cc3e5835307060e04522439791ea2b121c0c66706c2292c37d8c3d14ad0d865778af114fe2cc456c4353945204544b9919880a3293c0288a3e827727644af8d1880a3291c5258361004e004452280510f960d4c289813b049a17cc1c08937037a20245298a59238e180c4ec89df12be221c5218d190116290488182e30af630bc1cb80711a72003a1cbc2b9019a0d3c38f4381804e004452280510f960d4c09d8d9b1b3229345298bed16f2466a1b0c0270022291402887cb06a604ec1b082e10022366449b81ad185e07440fd8edd056d0d860138011148a01443e583530276294c273893b072e29621a9c5130be628f48b988051bd224f209dc7cb0276004218ac95d055f2e9c4e38969193e1f1a0ecc5b90a261ffc47389cb139e254c4af88cf12fe3a2464683cb053e0a74772863d10de055c456806a80a300442f987cb02760e0c51e8a2b100a24f42898050827717cc52b8a4114b246947d94115947a28bc51d85b90f3d009e52a80158c26005408a8a3f0c32185c30d85f3004e293c7f587c50cce19bc5228f810276076415780b10e0629446bd920a855f199c3e187bd15762bac6678a9483b30a8424e81d90df60e0452841d9803e0a845778abb152a27d418e821b12ba2fac0ec83d7142504ee4318575077602c4098c2e70e1a1fda073c16b0af23c62013cdf50f8a1ef430c86170c3618cc2f98587004e039c0208afb15022be412191c91f6620ac2e085c313ae241c18f8447024b227447884c881cf161c2f986330c32009c3e187bd0c2e0a84333866f01ce049409880b1055e1c0c344914324162bf455f8ccf153104c601387bd158e2c245458b0f1542086c098895d138e0ca2092c125055e1bec1c08c8b157e04ec54c42afa2ae2aec54a813b90562e5c10d412595e22c0c37d838081cf199c2c385f30c66186401382a106a61f1430b861b0aea0f6452c91df016227644eb870d11f2271c483813b0ca6191c15780e715120c540ad89fd05d63f6a073c31d0d121a2c20183f9031e06ac0d082ad0062003c02f80e702490abe33986710cce1f143de82a115de455c53f8aeb13820c74196831f0b820d8209dc8f90e1a15d43fb8d4d058204ec5238a57063a0abc4f2413b95de0c7409d43d9875a010208acde70c26005430c86170c3617cc08a8a6121ca29cc02083d91fd6297c53082a1116e0f9452e841d22e636da1f2c8b721ca0eec5368759104e276468188ce87b329cc52f85871bea296c1218a71116e146452e841d043636dc610895d12be0a6414d8ba713b23d044158d3d06ce21f4594894510e611f41f283d88a3322dc15083ad14da1d64413805180a2276208ac0151bea0452176c2ed0fed11ce2ba8472822b184c00a811514ad0eee24e87070a2d04563ff82a10c36185c30c85f3022a291443183bb0a3219f430086830cb22aec3818c548d073534380888e8c0314643ff86010e061c3432c8aba8cfb218c5f8860105ce1fdc3278575003e010414083c717e6080232cc2970a26254420e90b5172a2a82300c7ff063a0a5c15080b11cfe2f3c48545198ffe0a5c5bf88a912d227144eb8cc3065a1d342e08741181a2c221ddc7ff054204545228297093a0eec52385131242251c10d85190df61c1c54a45198a2e144c490896912a2251c4eb841d228e2a843e486008a2f15d42848ec7098f0074789449d97e205ac1748579083612721ddc31d052e0eec3848707098e27bc5068811151d131e3ff82970a262544341841d13d50eee33d831d052e0a841dd804113de0eb4547801f07522ea21ddc7ff10c60a5c289867d115225a44e289d719860cb43a685a30b820eec6068aa08777218c2ba85091dd60eec66b449d8e12008478c43d78e120ea617386591d8d045614b86330b0e009c08a8ac714f22b144028fb306c60c542e085c31d7627644eb88f9119e241c28c85170a4e0c7c17c82ad113205ec43b41158a260a5c1eb87ff124225a44a389d7043601041d483ad022a29621d6c85f0e0e142461b43a994ea3aec550413b94fe056c4fa40bd8506131a013c29714ee) (ReplayFast.packedGroup 6 0x23140ca83ce845f074c289867b13ca019c162815718d62f4c2db83e30726346c1f28999118602cc00c847d111a0f2c7298635045e42fa1f2c5130cf606541f9892914b217f479d82a710f90eb625083ad12b223fc52b83250b7231843e08976875b12844f28e4314ad05ce0b98a40872f19ec25341739442292c1cb83ad0d8e05cc50143cf98d62f4c05985b708f905ce522851312be0e5c1d686c50d721e443e5810d079e29642fe8d190a96022c2098a4305d6006c2bd8d4303c211a40b98403007a143a1e7ca45072e0eb436286c70f96257c4608953021a19ec4f28067058a055c6358bd3016616dc23e849507950eb65258a45072e1f2c4af810d0a32139c33d85330a26254c2dd8995032a239450183e5058609dc5f785b7075a005c59f852e832b107c48440179116225400b819503c50eb64ca88f90cf60eb41f983cf12520a6c6fc802887cb26545018bef07c914ce4af8953132a230403382c502ae31ac74e8bd3016616dc04683ad0a66086c62485fd143d14ce23e8bef1ba5146652287cb12be139c0868a45072e1e443e585190a660bac381899512be290c52c819d003615ec68c8a51011631dc6a18173037600ec14945c185d6006c49d857b0b36016c06743e58a26254c33d852b16ae0eb41f2453390d63534521451983a626544af88c112a619ec4f28067058a055c6358bd3016616dc1d6847d09cf086c24ac5fd14b111f600c889307e50f964378923094d0f3e33d8dd317de280a1d6c41f079e1a7a1cdc95318d10e5e5228513021a1f2c1cb8a2f146e28f437d8973147616e479b8cf2872f292c52287cb021a0e5c1128a56872f254c40783250b723a241f183931fee2c2423e881287271bec344438d81d20c42112c97314a506668bd83e4821b28840868a4c82ab09dc36382c3180a144c4a988f912be26542a58bef083e05544ed89dd13be26ac4bf88870f3a13bc0cc8f2f1eaa37e41b2829b0e25066644e8895133e21bc3a8829b1c1505562108ecf054e209c2b28b290f822d5c6fc8e52821b0434520415382a618f2097c9d9135225f40978640821b291c0868a4e825f20bc1c6879c821b292c28c8a4509ce12543ec8027033204bc2fe8759180a1c8c08683ac825f089421c812e821b280c1618277021904be40782f30b0e287c1618277021a246c4be89a90a661c6c09785fb0bfe0e4c3ae8b290e861d143ca8e5302aa2d1a1c9c27705861aec3ce863907360e64189835d103e34ec8958b50825f0b0c13b810d12fa3014097875d0eb61d0c3a28795168e3a1c320412f980a0b0c13b810d1352065c33385130d761d0c3ce8ce30e8a13a420f8b47112a2234406839311c625744c9812f03c6399c594808f002d0e4e4b4831b10e104360cb85130d76254c47288f90e86043466481e300ce3d4a0ccca450a32139c0cc85c1072e089633385130d762a8439183930bf617fc4998931174e2e2466482251e961c3a2e0c93514860e4e20e8cda8333291428c839309ce12540cc8a59072f17f43ac8396814f3a740538e668a671a7431b85fd072f30141d6419988720e5c0ce81d3033227921cbc69d0c6e17f44ca86670d761a7c20f851312a616ec3d583968a330e4c529419d8e1a24ec0ce44e7892a1f6401384a1908a0e720ccc953118223e40cc44958726148a23ecc2b19e50f96020837b07c9105e5ba83e500820eee1dd80f11bfd0f9601d862b01de11bc2c2800f07af124408b43bb8f0a087457384910e610eb633385130d76338c210897d13b213bc1538ecf12490e5e333882713b2254c1ea88cf0e8a378477c43938fb2009c1c9885307390e4e5108a57148e29143e58a590ff2144c1c98a7f15b2426c84b8f8d18c227d44e589cf12a6257c4bf8e89228e152c31d83e30e0e15ec08143938a261fe43c8839715b62a048fb8c61139627144a983d5173e2f7c7448b5717f20fbc1b28392872f292c52085fd0b72144c3fc8c61139627144e7895312be0f545cf897f16ae0a9c31d87130c790e4e2fe85b90a262e1c4e589cf12a625fc6f08e8910ea18fa1b0c03b01de166c2d084af1b0e0e542f8830f0242325414e8495001a088a14ec4911f4104fe2ba87010fed0496008861705ba218c30c86fb024a1fdc700864f0c9604fc14283c704ce1ee209fc78f027d09ee13d8feb0a4509ee7f580110c36185c16e886304f6010414e904084f7291400886171fd60b74431861b04f62b1455d8041203a0a761428775178e0f245c08b3b0f6509ee0088617024a186c2f983910a2629340208a43050a1afc4128f230a0e42ea08ac115147d04963838380822b288408a827b024a293a13dc85521ad049614e866f072600441b08a450c3219bc13d8617072e295c12685f323be275c5208907138e1f1418f88e7062e0ca471d85c105f21e341218124872f3bc458043938022186430b885f0df6380c1c08e0107262c0214ec397002217cc1b086190c2e2914523908d0a26477c4ec895f0436275c4e3827b14a625a45208a5714860a7c14e88e706521d2438085c111321a24905887707c611b485943978022186430b885f0df6380c1c08e010726295a1c0c85f0aea14243fb8efb1e250d86008861914b10d4e3818bc2822b293c6fa8a470022186408a827b8ffe201458741158a46291400886190c2e186c2f9824d14b220ac4ec804112be)) (q (ReplayFast.packedGroup 6 0x140ce8383022e4152127ce2915b1067605781170fb2009c002819d049e1e2217ecb6b0567122c007424f867a395a0cec117015e1e240ce87d9004e001419e8c0b001217645a881a323e1067608b80af0f121f640138005067a045c0ce80f11e5a0cfc11b822f849e20620cec7d9004e001419e8117015e0674522822f01d247c40c78d271e160d746058819001e168c2ca8a4b0fd226d402f8495191a0e644a7895508262e7c5b383e107c60acc57d8af117ea287a159c9a5105d08be19f830f005e00ac69381cc833b1f64013833d033a431208bc7d9004e001411782a70f96045a153c21f08861cac3b9804101de0c3c8078f04822f00141178383015e1f64013844305fa045c078844d054e00f4180836100ea0e543f482b30fda444c185828f19063f8a1cac443089a00f4078830106c2017c78382b709120c4c1cb8f1e822f0bf43ec8027000a08bc2218383015e003c248844d1d5a00f42d18395022e06cc14785f31ade1e6478284b51346104c21a870719061fa44da805f148a0e662898c1e85fb1f640138005045e110c1c182e112960bf4078844d007a0c0414e8361218a3c1c02f8313091209ac1cbc5a3148a32344a989cb14ae29643fc8812853b03c401e830106c20ad47968d6f05390d86078805d1b4e3252180c071012a017217ec7d9004e08bc221800f10761244002822f07061f64013844d007a3ab408b85a30be635bc782907f096a1d4c4d18413086a24ec2a5895f12fa276452b8a4b0c7a33cc545815713fd08be3e5822e856703c478282b3091201746d385a0854f349c0d9823f1e5905e619e817904e3444c007422f815e1f64013822f0aaa1f640138005015e08bc0cf81a3216d08be3ec8027000a08bc15382fd056e0af41718cd9061e0c2c10b821d070a09c401e800f0f1a01d484042fd9e0a1224138800f01e21684741920a854f1f6401382a70366349c11f909106110a9e3ec802705c206a4138800f1faa0a74741862f241635bc2448f04853b03c4123846f0b420c042448fde84e3124465f85ed232a2de47c8422f867a435c117824f8fd20ada117c19d036642446b4419d835205e65a88c0a815f1f2c3ec8027000a067405786fb185e31340bc82259e0a00c4074833e8383144c52b8a51149e16e479b81f482f31a242568178833b1f640138005014e02bc37d840f0726110c34581a7035e067477f8f050062405c1c28d6f001e01d464a419d891205e61fe84b50e3102be00287d9004e029c057417385c602ca086c489232a482c65f8b7908fe0bf2059cf051e0e0ae40d7807b006102be52b8a45149e292c52c8a530b721fe428985fd199e2d7c27b8a42814f1a1c048c69103721a2a002ca47000a293a01cc3cb00330a646e940178b46304a002c10d0fb2009c0028017003200e43e58ae480731d4c3ac8baf0ec62b7c56e840f0d16110c394872b008208dc077829d21020d846b78149099900663ec8027021a001400b8a4500322a2451287cb0ea6144c33d8a8b0bfa1dac3fc87631ce63924541840f0726110c394872b014a01041f1895d024e0a74744854b0086253c34d8565053222a200cc7cb148a001400c8a590ed21dac51085fd0b722e1c47589cb139e254c4af897f16ae346422f8cf880331f64013810d000a295c00bc75312e6128400c8b09002e269200cc4a112e61d4c34e8017802e1ca43959143042e087c5a94005948a04343ec802702e627640028a7d00322a2467987cb1515006653e897309422a145458f6b0bfa2a0c41387bd002e29d43628f22802f1284380868b0d12100c3748b4f19bd001652587cb144204340028a4502e627644d4801700322964679874702f1006621c8973044a154427881790f3a09dc50f401782e6005c4ec80ae802f00140b98a45021a089400b86c71405005e40789d9135225f400b849512fa246c60289e5058a055c05388eb0c823aa404785a309d2234461340178cf6028c5018a59058609dc2fe81f51d9e209c15384ef0f3a30143e084e9007222844cf87511bf223dc00b4005944204340b9897d148a024400287cb0d8a089400c40af94b233cc52b40198a2612546328b6314ae16e474484410c7500163e5809102e625f448d8a45021a06744f28157058a019c0e985130cf61f64002894f12b2256c4628d1b015e02cc00c888b112222844cd86e504e20e641b28a58800b074c33d849518d616dc5e985130b76055c1628067014e02340e080b308fa001467083ca838322fc45e8beb12b60f2c1f98dd312520a647178028800b006423e888b111a001420f867111b62d1c3538323049e07020cec10d02e6276452c8cf303ea295c4b98a43033a2942048ca4502e6276404887cb14b205e62fe8f791e450246522810d03a605cc4ec89cb135225f43ec802702f2028c3e5822f129e2e244ad8a590a2617f468c8ecf0a96209c15384210f7a0242117c7d9004e0434522817312fa26a44e589d902f21f2c2898a590bfa3b3c41382a70f7a338c21088a5124e08bc64c852f0b46017c2e08a42845f05cc4ec85fd104e1ef4522851319c6107c1cb810c812300e444d86a111be22ec0e08001012105e60e983ad13ca019c1628157045e253c4ac8b89118a23fc0ca8e9d0166023400c888b10de19cc14c86a102f232b2117c9e502ae0b1403381d30cf608bc4b08965132e) (q (ReplayFast.packedGroup 6 0x291c52b8a45149e290c52687f9114e107435f8d1e849f03bc42f870904ea406c124c46f02bb02740a6815d0491091e002801110be1bec12386170c36093c25380410812125427880e919b2157c0188507186a3162278c30b06223c1412a8c588813186c37d885f05da192c2048e1109cf09643dc44a7849e0014123861b0c2e004437d885f1c06010420484959c22341a204d01b081203a434582271ed9102612485cf1af6167a127c011000a091c30d861710be0104127826d9c2202f2127c011000a091c42f86fb04ea007c30d861700820a0c62c826d01d2217c05e82610621091e00886fb000a217c123824f007e14041c28495081209f42198d81093708d411e8308892b140437d885f04ea0e6e13e84330512360213ec6611bd6166a127c0050022091c127827d08121254020839b0b96173c2198c89094d0e6e42f8b6b09360e6c0d381af0565083e5b58219041e0aca24dcf050676141c765449588121bec80d885f00820bb424d80e90d161a24113898322860c242cc86551a09102601086fb2036217c2bc8e03093603a402d8d4b0d16032c34482271306450c18485991c220e1412c86570f7109f600286fb10be09d400f80410506316413685cf01d2166a136c2830df600c405e81ab168a07f2127c85f0726450c8058c510812141c32d85790b39091e37d80ef0935004600287d9048e005408a8a2104f600143ec8015022a288416e88630022186c30b85f31fd613dc00f8f7504da093c522827d1012295c81784950a2642e446a89d90e6a108e4af84e684fb09f42118f890782133612d82550e55108e1c3878d13920f0213ecb8106863452123c005048e185c30d842310c6133432485cb0866010413e909c899b001421188631ef6148c002842310c63dec12385f309e2291424a908b14a623544ec895f099913de5f882e902d615e478c87030041039e17480e689e3108c123810d000a186c30b86af1ecd13a643182e91845108e00284230b9a10cc123859122c24232211c4230943001423e85228847001421184a12119139e5568af304362a62250c005048e186c0868cbf2286165c25044cd948e144c8d344959cfe3862211c8552202206a14ac01f0405091e00284cd048e001421184950b9610cc81090910866444c69d8294892b091c5b58f33092a0dc41b784e7008112565b58f3321a1108e002824710c604342118f3308121254247850d0cb61fac34444959e662dac8294423821a10cc10b909122c2165437b4247800a11f424a84230f12091c2e58433042e424444f85950e5d091e5b591b7048e0a540208f01047e1552211c00508fa1254211908c894f06bc0e64423894e0434002846f1cd63bfc274800f0b0a03a4113842289d31244799916108650a5600784911e66172c208872913460a5421a44e7891e414a266c47d2119128625084a79f120e12250c5851dfe082c5a94495800a11f401e80ef0b3616842e58433113e450c09e82690d124532245c0ef189511fe1eb80ef08de161400743d7807600f41eb447d90aa0e72226c2850f650f9603382ac879f006c3cd82011a92061c8048308875b0744100439ba3e203a41cbd0af061d0e563dd87b104b60a3a1c1c63d02ae27921b0c2830401077e84588291d6e077c88f433388d2119c258850e860b375c51f426d8e060b8404d424f8aa22bd450a86df152d07062d08faf0b3505660d586928113047c0444137933a2d42002c7cf000902be40787f9197a2d7a002ca470f960012034cd27061100160ac800505ba1f6401383310572017c0578d9310c201a45558adb15f62be48fb90c1191a07045d3835d12f622041e14069948a292c2898159000a0b743ec802706620ae402f80af10c22eb46c780691b2604dc14e830f061233641ae841b04da16e4646894f173e0c1412781c115410c168df8cf315e10a766c68d26826f0cc46c782a7026e44ac0d9426d95de2a7c127c6670d7e2d920acc7cb00d200140578d9304da41041368005015e364c0348a45049e295c6ce85b90a260c1420d91cd02b109b65278a45149602bc03480051b261f640138a57149a2184182841b0e0e16e4289879114b21fe40ac87530f660a2c840802d1ece0d747e58bf882b333cc1cd89d8826f364c430828d0e120b9c1368c8f1e66103c123859b066603bc81340af800a3fac2918069800a1f640138feb00d2363c19882dd034e06bc09b86fb10c22eb4057833f044a03c434483fd001d02be0d781a7081e0e4c057800f053a010209bc7cb000a01a416e87d9004e0cc415c8d8f035e3fac0ac90fb000a3fac3ec802700d2363c0d782dd06620ae40ac8a572116017c09b85b9191a253c5cf8fe10bfa154a0acc331021a39ac0188b1106e20dbc0908159008107063fc85b90bfa20ac0cecb5519190566247859e80d31f2c00280691fd61f640138159148a292c37d81c114b1056637d840f0726110c345815911fa260c69483f920423cb4020800f06e23e7a0acc8610df60a346218e310f7501a60028feb211a1f2c5228a4f14b2292c0028389033a0d84034835d0fb2009c0868f6680d317f42dc85131962180c4ec89dd1e6e254c4af897f0e02323468c8a27153601a4033874902b10d860ce87f914b10c062d080e90be106760028feb14ad045e0d690c4800b001452340af87fa405c77f4005815e) (ReplayFast.packedGroup 6 0x1a614981d10342351476e8202802300143ec801100d2005408a8a21024a09ea034c005002201a404e8d8f06620b7415c80fb039a007c66c830f1a4e1c2405e41cd97e213a4384802081f7217c16e80fb06e2363c27b81af19b210cc2cf9143072503ee1988b2f078605ac66c409d80d20044002901b10be02741b8836f041e077c0108a57048e01047da8a45039a1dcc07d8106839b073452c8257049e2942107c00510be1bec02086170452041e28086170f720a2c1d584330cc102760088005203601a404e803b093a041c0ef8495148a083c3a98775039a095e67e8a43149a0d6486e898717123064523420f802201a404e800510be083a127d0a90ec60d62107c285220a141c810909d0ca2195c1078308820f0a14002885f0df6041c62c826120420c2204ec011000a406c034809d04ae295c7da824f00821dcc6da4257800a217c37d8bf1003e02f447e878f0c2e08a626d8d81051610cc2cc409d8022001480d8069020e077c0108229048e3ed4237809d1a6e010407dc50110be03ec0dc84330cc205a484f8030848f1eb430d80e68453001480d885f17e23ed4237809d1a6e3a7c02041df90be1c241d48275003d041e002885f0df62fc400f80bd0f62141c8108f6d1bf902f642f82e704c63b1a034c011000a406c42f824700d2041c05e877504c2099c12d8cfd21160c2478285070b9609f42f981df0d7209c20efc85f0f7502f6002801110be091c05e810700d2090c80d81df06ba096412f87b30d72110c84582570a0e3c147d1822922ca063c52b8a5919fa29345218a45170a261c4c78b67173e2ecc4e6882b148e26fc26585130c1e0ca47a08b4884af0044002901b00d2041c12380bd10be34140efc00504da3c1428382570be6077c35c8be319fa422c138c2711b3a293452383a30e72108c4ec4271958a2acc57c8b0f153e447c79141df800a09b4782850703bd09b6185830901d203c469391f083bf001442f87b0820f01a400880052036091c083877520a907366238a4c820f041c2f98069017a008400880052036091c42f81df0ca2141c322864b039a00fc1768be304da002c3d4426d9b2a032c6a58087023e0e5a0efc1070be601a405e8011000a406c123885f0f62073635c8be32116295c52c8a43148a0e8c13689d8820f01a405e8011000a406c123885f039a0d7452c8d0509ca041a0e6c1cd00d200fc21a8011000a406c123846f04ae20840ef905484db262c4ca90dd21c1095e42f827d1fa210ca0e6c069017a0084008800510be341c0e64107948228847d48106839b00140e685070076406c42f846f0142095c2e786570caa021c06582ec84af166c07481eb806209fc3d941df9b5a268c00741cd90be1ee413f843304f9057612b87b280d302f41238011000a406c42f8fb504da05740ef87a103d60e14237827d0b96173c7828069039907ae0dc87a1007a093c21a878f027a0a9c59d89a316863c1400791130865077e0028011048e02f40ae8fb504da077c283850100823c14077848b061e173c2198d27042e32248f841df90be077c138838503d509c642f803d03d604f45a186630b96173c21985790fea32240e681a3190107ae15987b683bf0a9c59d8f050f6e402c138828e82bb00140088fb504da217c0ae81df0f420e1409e87eb0cc5077e0ae800500223ed4136838501de04f40ef8b43073610cc11e8235061d077e05e82470022001480d8fb504da295c52c815d070a04f40a3803d06ba1ae401085070916168c2e784330caa3f746448a43148a293404383ef0196438c1ac89cb13b2077a0aec0050022406c12380bd1f6a09b435c885f02ba1e84127827d0b46295c02087731486291452683ef21ba263c5d9843082bb004405e815d056600140f5839b800a217c3db427d84fa15e432d415d8022001480d8fb508de09b4077815d000a03bc2bc816116b6082c219426d817a091c008800510be0e6c1368385007a03bc24d878f07ae0a9c2068fe3001e39142198f052225126e3d885071e0a3efc187426d800a004442f80bd203609b21cdc0bd0022001480d885f07360bb41368385007a03bc2cd85a1086619543d887bb0f1e1c9c11e830e892b2b145598aef153e28ec50e866d13f90e6e05e80210022001480d885f0af2295c136835d070a00f40778161028e166c06585a30b96173c21980871912444c189823d0f661d4c7c087f91cbd09b613682b389360a3a136c7b3049e3604020424f807a11fc3c740bd8022001442f870904ea007c05e86170c360104141824f05c21fdc100864b04ca1ee2127c011000a217c3848275017a185c30d8041003e09b480d885f073502f6002801110be1c2413a801f2036093c01d8283017a0b84100820320fa07140d4846f056502f6008824f0076001442f826d0022093c002901b0506001442f870904ea007c05e439b85061c2405ec39b0179102644f859a873700ec01f8261168a0c4418481fd01d2089a127c0050022217c38482752036093c17087f707360e142378d170352067c159c43305650e6e077859b0866195414487ba849f0014008885f0e1209d412780410a020e6a127c011000a00f4127878f0e12217c2458c290865041e5238a57148a29045278a43149a2884083841d07de1afc7cc424f800a0044127835d10be1c24123901b1d260a243d987531f02)))) (q (q (ReplayFast.packedGroup 6 0x204288853f08aa1ec2114d00d0b22370a0acc7cb02b102fe1e280bf078106d680987dc827300c413f8dba81e70acc52a40e3909e0a140f787b2810701741768cd30105027e35e8a4c81070d6402ec05d0c320bb45de85690106016472740838106017430c85c90b3212241768bbd1e662ccc2b4918b0272038c32f405d80ba0bb42028523013e017417687cb0ba612547b087d114aa10145899108813f1f2c176805d080a1f4404f9087080a01da04fc2ed00ba027c20083f70106174c5ac859b01c6027c2e9859b00ba0bb4200911b0062126c079409f85da020c02e862b0c52467c1fb918880ef2c4c3ed405d80ee1f4402e804f0d1206d43e587d10ba601ce589915c80bb020c03b81b500ba174c0cc405d81061f442e882ed007e00ec1dd87850a1e013c039822900161f4c394809f086e165402e84608453020c01f803b07761e14114918880e7013c17685710a82118403982290fa610da0dac07701060bb43e58f330b32166c24482fd218e14446b980310862003c3e881a3042a1a448568f63149a29540da8a4e886300ec1dd80f285fb01dc17e82ec80ef01dc2c8900d010646345ae407780ee2d721adc7050d1901de041878506b6150c8b78489092218ac314807723110e968c98a2080ef01dc8c1435b8886020a0acc3a914a9020e1768083080a056420087890ba63cfa041c08309ce0d6c3e8804f0d110d6e3c4815917b241720acc2ed02b2101482e415989ce0bb43e582fd0ba639b427382ed06b60bf480680831c0e013c0ac8dcc86b7458c27382ed0b3630443c4433985ca2e4a17ed107094d020e273808308620d6c27682fd201a0ce427484cb08b6010217ec4e70862020c176840509da0d6c2cc859b01de0bf401783390996116c1d242fd8a520bf2265c379214110c63c480830ba6302a041c2ed0996101427380831de210c222dc03f05da101422d8689034a084c85344ed91a60bb2041c59b16d603a404144e986f603bc10544cba2c6139c3c482ed16d6132c80f44e7a11a20d45ac42199e0a0862252c4a5093e18ea1f0c42b07c1132e016840101050ece1d983b91e31020e29e80830a85131e1ba87851085129e477859a89431ca479991690b35127652784330fb5038e41980e28937174c59a438183de0e0224ac84b18b511764e8840b0e5a12c422e447d8fa2293a22ec2550f6911363e88b2288870eec5ae44358ada13b2219c6c30d922a6a144c2890352080a1d1c3a3149d10c62e98a5688471f6c3ef90e90d9229d41638a268823007c0fe440d804203221d4cb150fbd0e9e1838fe887471af43648a94873700c440f823f0d150e364c4878887031df4427844c86b309ec82a42198082086438b43298786465c1e34307834a1a2a176c7cb0fa242f2159c2d30fbd0a9e36d8a94852709043ed427d8da22bb2120ca430daa29320f3c287077e079c120426d84da293213dc84716b109d603c826284e30a243da426d8daa1b5c5044263a1260ce411b830e80bb14dc02e425784ae3c62130c4990665097e16189e084af05c408c811d0a7d093e5428fad151109264e8872c848f47ec534422989223e92113d0cf02e1083e259850e83ef1fe465e882683bf12d420841d5818e00720e6cbf110c615d42348131003904fe35987b4824b00fc355411590ae3dea086caa915762bc484d8206813b1f3400a40898d12207c2018b4e802b1f2c00a406990be1c2413a40158f9e004600287d9002201a400a81151442218c16e813f04f501a600280110aea01a404e8cd708361c1c28482dd0a2e185c60783a701110276002806910c600442ba8131013a363c19882dd175a0a4409f83c90572349c0b58cd9061d0276002806910c6305c0088575013a0dc41b7810d0082185c27e865b229a10ca086c36f10c615d409f8fd906de0dc45db40bd90c615d40988bf1098d02760348bcd013a1e240348005179a02f40868617008208746048f9f1cb50436002801100d215d443190cb1ecd0276002806910c600442ba81310e022fc400e80890c2e186c78985030ca240841e2830904aa0102044c57510c61c0409890cb20421a2418483f91e7901a600280110aea01a442f87070a121fdc04e80890702380c30b8c2c813b027430d813d0cc5022600280110aea01a4383885f0fee142408683070c2e3c4c044870703ee1eea086c70703aa185c30d83d8813b3844273838481130bb406384730b963902034c00500d2022429188550b9a0cf440d408980d2027404480110e020492044c0890009027604e8069000a0434136833d1e0a295c68985cb09123c7c8079138821b01a40088701021a04963458689034e06bc2018224821b043477f409d80d2001400885750e1a0b843fb835310aa02740448788813b01a400280110aea0d4c38682e10fee215404e878881f7121425b409d800a3bfc2e58489236e482a034c069000a11f452b8ef101133e241c290910866122a034c4a100d2001423e80110e020272034c06900221c0407d803b013e0494078805d01120e5a092c03b007e34e400781c50342117207dc011000a01a423e870101f6010430b846f18662e7422d40fb88fa186c0778248817b186c23f4069800a0044034870108fa027604e8f6d0d1502763458983071a089a034c701000a15d400d827505d62154034803b1e32194c23780a121ed) (ReplayFast.packedGroup 6 0x10242e5859a8483009430c805d038209043e8804f101e42343be8d071085090602e80250c320de4421877d044b3bc40e0ca5703332f44012405d804a2124426908c808b057c89f40258f960092013c79923e100963e98a55004e45ec022805d1a12009c02e80250fa2041480141598e922dbc190405d818a01743e88a4f004a013c3ef87db162a1b2c5e18a02820b213c8d4405d804e009402e883d020a123c6d58730820b2dd402ec02722f60174012802708fe0114020405d804e0114012805d0f062dd402083d701de16140078ea116d50176022802503323612013c05d02b204143e88026820b05641128105008a00941b981c11cd9056652387d1004a09040278105044a0114846815914ae36d452885130fb6293c33786cb1496280c51f82431106288213ec79b04f7061c0e84243851a2e8c61781d08483009408282250fa20dcc23780450486294c0f7884f10861dec13d868906e601741208331165e0c24074829d1e6909ee02e8cfb0b4216640748f8e84831f7c3ed82410582373c526828d18fa0f3c8c98a3284870414112905b06e601140128b010b4e2c1c0e0c84f10861dec02080ef0812070424285a08453037c17f422583da295210ccadb18fa2b620f6c10503de41545208c3914421f7c5e18b16826f04dc3ed41059072041452a41eb835a0b7c15b410583b2041452941d98fa22c820ccc0ef06f610242eb859a82a3063c04841378d9e2932095c6db0dba282208dcaeb0daa2a6a071c0e304fa2a72022c7cb0089044618b903a81f70d547c980ab0b021182071c6cf054d01163e98a4714aa1f440128045009e03142268989149e19ec3ed87df05661b2436582c1162a038c58b8a430137006c04d40e38fbe0b040ec8a74818b1f4404fca4f011331f452640458fa20174022803f004a0eec0f78089013e1a2467d84b50601027e01f843b0b3102261dd87db013e410203bc68b035600c2022c02500ee1df40f7804480ef294c02e85450fa201dc590802680ef29543e880770fb6031421986c30d96022450c40c595ea1b6c36e8a970112285203bc7d100ed01164238d07008902ae7c9905681131c1409b8088808b1df44238842804b2d74012805d0089009601287d101561e1407190028157017431387d1015617cc01283bb004e29145238a41147e293c06287db0fbe1a641638150818b081c4ae89c714ae469447340ab804a321401287d10f0a02ac35c8b131ae220d427940ab8fa20174313802507761f6c013408396321f7a012c05d004a01163e88014804b0114313805d0fa200940138083070239b2012c0450702189c0128abf008a2b0441c9046804b01141c087d100ba01141c482430be6031421c80fb0222046c56f8afd1d5e2c1c57a87db16261b2c50c819912ba25ec73382070c7a18ec3ef8421025602ac43e8eab129a009427a41998a262e9c4e389b1191a39d402f8313054641dc58e411b8b4e2c7c579411190720112041c84b06ea0cdc041881c81f701745568aaf1072354a062c7d1008a20e471580c51536348c57a40c58e6a423a022c7cb0c4e291c3e8862700ba03ec01380c5033207bc2f9811102360a8452287df0fb60b045278c7d0d9607640a88a4b14ae19bc0228a6a83b329fc5038283035a080c00d82b282a3292c52b81d9147d046e02e87d10c4e03ec1d4802682231f44313805d01f6009c0cc8105a2660ea207dc0c50872189c3e8819903de01743c882430be607ac0888aff15c22a1c57b8ab1161619bc3fd80fb1472041486640fb8b722bdc5618c611396273c4af91b912fe03ec103411183320de406286270fa207bc31583a9023604143ef87db0582404c14182b30142006c4978289040609740e28225061200b415a8796820b18ac3148d29189a086411240fb883e108414d82990aca21bc22f8151129216dc78b40c58fa2017431380fb004e044402e85f30c4e1f440cc80c5226603ec013810505421f6c0f68a4f0d922a6453a8a5d153e19bc0ec41ed95b61b2454941059556348c54640fb8332031489987d10c4e090c2f9815901f62bfc5708ac3150e2bdc54e8b0b0b72086c3fd895d12be271c4be881308be0c9c0824111957a348c54740fb818a0de402e86270fa207bc315862903da1f7c1608c2f022230241848311001e3c142c98e3107fa03ea088c37904ba09541598ba1022107b61d187da818b189c3e8805d018a108c01340c58fa2066431385f300ba29140f583a915fe2b845618af7153a2c2c062821b0b72355473a41eb86f2020c48e411b8efa0de40788c09061609546968f04822300842be8f1902e2044408d830a83331f2c3e8862700ba11340138b0515fe20d41ce90f882b30174522413988662a5c36d8af481072d442c98b7680bb017404187710f9607bc0f5900d0272213c13f413983d6403402e80830ee217547348ced027209ec0ac8199001e0d5c3958ed705e1066602e8083027209ec0cc41eb81062ccc09c81eb00ba1dc4250804082730bb402e80831eb204e42ea918282730bb4114805d03d6166c0418f330ee20eec01d81ed1eb214fc82c81388453020c1dd803b227607ae3e581ef010608a40f58b5c84ff0a2c3d941eb80ba213c1768f590ee20a141ba81eb0f72175476a854308aa14fa114cb5d01060174114808302b21f2c176805d03de3d643b8883503d6)) (q (ReplayFast.packedGroup 6 0xb9403d81651a8d09f6172801b05fa00ec028857b04bb07bc0b3828d00e5059e172801b04fa080207dc0510ae215dc2bd82e50036059c038804105fa03ec14081ef008208045a2825d1a5a02ac396908c82cf01442bd816703de01040ecc09500360b94064828103ca0ad43cd40cf85ca006c14480cf0061059e00d82e506aa01442b385710aee15ec06082fd01f6059c1a1870b019d059e2bb8567064e15c42bd801b03de033c055800f07ea16642598464819f006c2828465017f0fd40074051812a0b9400d80cf187e09fc19c805f00fe01c40a7815f017e07641ab835506f201441a28167000a07bc199434586ae025419c815f00360b9437c83170081059e0b383339e26119c19984b1051200c20b3c7050e161c341a14051812a006c17280cf00e2076419c815f06ae0d541bc80bf029e01fc02f827f187e003c21583df06fa0144386834480a3025419c801b05ca033c038827f017e07641ab815f06aa0de4007842b1e2601440b381a900621414291437d800a07bc2cc8f951e250de66be855c86af076404a8fe506f2076400d82e5012a033c03f827f187e0d5c00281ef06fa0a1c01884f909023f4c235437d86f2025400d8c3f05ca033c03f800503de01c413f82010f36061c00781a9084e41ac018437984fe006c37c842f08d213e4018835983520a1c3cd4357807e025419c815f05ca006c1ab870d1a9a0ecc1de902d07590d5e05f80950672053c00d82e5019e01c403f805f187e0d141ab8bc306850d5e172801b051a13fc100879b08d2061c213800e868702b45898342868b1ae4382870b015a0d0e3ed8ab115a62b0c80881410bea21fa0ecc0bf00360d0c0ec8dbe8687025419c815f00360b940678071187e0c9c1aa8d7d00360b9404a833902be0d5461f827f06860d121aac19f209601021a2c01b05ca025489880ce86870c9c00687d50f9e07bc028906b21a90c9e31680250c5d02fe193809506720d1c05f83af103102fe04a833900360b94067807100fe09fc05a800f02be109c0208281085210ac1a380bf1096215c3eb432780360b9404a80cf00e201fc13f80b5001e0d1c1938031035228c4143879b0df2436a193c3f508c60c86259881e84ff0b9403d824382ca35da0ecc7050e1a0afa04ac0950e1a07ba0a0c0b904fe14b205cc5150a262ada05ac19f068e425204ac09501720b9400d80b5007a02640af81671eba05040068f86828302e417280b502be35dc03d8099012a006c0b3803d1e2605040a3805703b2014423381a9056a0f7c01888ab09660c2c6889098816b02ec04a80b905ca006c03f807100f602d4121805703b2119c21480a0848700340cf8c2f18620104050842d1f09076602b83f5170200c41438242812b02e4172801b0df20c5c04a8041085e076403887d50141025637c82e50036419c05c8095028e057c0078d77085601ec234846709622e048b58030862f07241408200862310bc180c4f908c90a8e8738403175502e615186f9017202ea176caf915de31f458542bf8d721c2c8ae42a380360b9405c82fd0af60bb415182bf068e01ca17ec70502cd0bb6146870b05461e6a153c2e518490a8e0d680b90af60b9461280730e1602ea13fcf9b0b4a2b52121c3ad03cb00fc01d828104022fcc1df41d985ca006c6bb846908ce059425880fb9702417c01840bb85ca006c15c80bb04020edc1da8d4d1aee159c0ec87d700360b9415c80bb04020ed40648281184a455415d819f073e0edc6a68f5d1aee07640f280410ace028400580fb1b4a3a2a0f2c5770ace02543eb800f004a41ac1ed83df0bd2113c25b41d985ca0ae400d80bb04020ed40648281051a0aec0cf9155184a2f0c0f28041012a076400741e5885e090435b40bb85ca0aec0cf82b9066245546128bc30036079405d8ddd1aee15dc12187d103921ac435a906b001e08941c38041078e13e44338dbb08c9090e17282bb033e090c01d81d081770b9415d81e5033e0ae41a28343066245546128bc3003605ac0af83a10772353405d80cf18e2159c151827f007e09943eb80250c5a210a13fc18b008213e4153846509be09fa153c3551fea1eec3c442a385ca0aec0f282b9077230945e183430662062c358827f8e561ecc3c440bb803602ec13f81c90d6a010427c846884ff074401f82650f660ccc2ad843700160282121c2e505720d0c198818b184a006c6ee80c91aee155c2bb87d703a2009401f82650c5a1cac1c640fb85ca0ae41a18331184a2f0c00d828d076e0ed46a68f5d019235dc58985570aee03ec7fa914084831dfc3c44225812a057c6a341d9885641aa0e0c4d509c2198a0ccc2dd1b7106461a38bbe820f21540c8405d9b4630ac8f4404f8d2206bc0d38ff5095e00c2012c7cb14aa01748bd805d020e07640128619009e131c52987710381013e02e810703b2009430c87d10332013c5298771108607b47498f8906f907b64e187b2838344d402041998332105a083c025109a113202eca550382009430c805d04821f4402781ed044a1dec083884284831f44120805d0486009430c804114820ddc3c58163226a1f7c16083c70f4e0a2c8ac424383821f4401286190712013c52783a90fbe31f48328b168383294412081c100ba1cd4121804114a600940f7827e853b1cf439f889884ff14043bd87b08487009430c837b01de) (q (ReplayFast.packedGroup 6 0x40a4017850f1df61fb478940438d2a010c814807900e2003c0d1822e80e31a941fb84270a7a34740389181003a20643f2846680e30fdc77d84670fe22062021c6a500120ae415e85bd0a7e150477d8d1d0bce0fdc60d81a30fe2003c1308027807a03dc1154009867a2f1442a8857108a214c01380090016010c34a811704d201c403c87cf05723b4477d87f10fe600bc2a08275081603ac130803f070901c608b826906ba2f140bc884510ae215403882f100be1f3c0428262822f010c34a802700162f14429884510ae2154038833d022e067400e87cf04460e5c185881f0fca1f9c1c28689007a09846284223978a0cf4013805904450e864af89f880871f3c02142f182f2009c0048bc510aa0cf4768802f005617ac79f40438086378a131cac7156e200c55c8dc5154616940a0888912f1010e5e2885704c606740218a40833b009c5e2833d00f20bc415c81af0fe6347429f4043867a01c45e28855108a009c0bc8dc514b2010c42982f307420ae466c830b06ba06721d0c7e91789098e5e28855108a05e4013885310ae01c419e8ebf04d20d741318a5882f3009c0058009013a03d45b58f1f1ae605e472a4269804e002419e8bdb00b2157c76842639b8a010c1798263033b292c05c819d1491098e005800900f20bc415c8ed105c21fcc017823704c614fc0a180d501d6168c1c2803f09261cb45a08a5114a620047b589d713be259c4438269141e146c2c742698e66321c4fa419d90063a3c4ec89d713ba257c4b3897f0a96291477285a5167a117c2c7858d0c7a12f406e83d102ae232c4fd892d192e1092013c027181502165258a59148a29242d2819d1d1d009e5e2885310aa01c419e80f51da6009c68e8217046e0adc13487f10d264172013c027031208dc042812104471fa415c4085810a00c415c8ed1096a1fc434440f58ba60272038c33d10320cf417182b900f61a5c04e807107420adc0c4823710ae211407a803b0446003c018803d10a6121c39487cd0f1903d607a8397070a0c2a1d0c33d20463c2a1cfcb9f123e33321cec5f71d750e36252852a870f004c22243818a121c2c234437d851a1c2c6974379852e40aa1accea30c0e38821abc51b1006181c66743558b5e3cda1a2c7070f9a095a1a1c02f07290cce2ba8707097d0c8620e8f1b12d9095e2b9801b1a9a0bac12b803d00763c4c3d7892f04f709ec1014301824617ba17ec4b1096a1982176c803198e209a134c4b5057a1e6429d85ea82db1f3c5f8816b0f5a039c01e8268823b3c4c01e8dbf0cb6198c08e816c857f218c2ba813085471ff415142a78bfa17d4151ca5905330094524427f9c4a277213eca4f14b21d642fb8803104d09763fc87590d8a08642fe87c3199d09060a480d0844b00c4257853c84333c9460c420b8ad6393a0f3c31303ed07667b7895c836f39fc01280b882a729047868a5682870c3c18481431c2102e60a980b91545054e05c8d30828327bc55c8c9d14f104fe54485af14ed04d653b815713d904361058f8b061503ee5258a2113ca29047598a3e819f460401840bf8b56054a05dc8551de502d618d82990e9e19dc4b440ad82920c9a055c35f0269025621583f908c901ce00d82e5062e014414690730f36071c020815f00e602540158237047e06ac0f383c922da051c1b8837710b621942b885670192017c0438fff01561acc2278270815717c423284e50f4a0d743958fe321a636a46e2882b13b2275c4ee8953138e25fc0558ab302822b8a055cf9b2031025600d8051051a0b94839879b038e01cc01881b7012a21041fc8e06812b0b94037822480e700bc28281b7080604fc232405185ca006c04a827f00e61be418b9067015a00c4028828d20e61e6c055804102be032403880cf08562102055c5050eee1ed2028c0510ae202d4056809500e6006c17286f9062e15dc05d8071044a01041518d47085e02ac05f820101f60cc40c5810d0e5a1e22086c01b00e61be41728317017601c41128041054602d412040fb85ca02ec03882b8817f0ed415c40bb84fe02b4018807305ca006c37c9067017e02ec215800e817701cc172801b0df2419c0078051003601cc37c85710aee2eac05583e0816b09fc056803100e60b9400d86f920ce02ec1538071001e10ac1fa8464815b01cc37c835880e701442bd81ef00e60d1c13f80510ace15c42bd82e5003603ec143828100620a9c03880c1016a003c05687d710960ddc1e140fb80e60b94612879b033e0b9400d820100e60d1c02880c103ca074205dc347064101ce172801b05fa01442bd82bf00e502b61fa8041084e0c02039c07300be02ea039cbd7012a006c17280fb029e032403880510af602b4209807304fe0b94146870b125e033c3cd800d108102b607d814f00a215c42bd85670aee0434012825d03b20a3458980ad05da1f6c6ad8ab115a60864561425d8d721c2c05687db15622b4c5619011043317d41cc41d983b2059a086c5670ae215dc2bd810c81f701442b385710aee15ec172801b01f6104c229844f05fa01cc146810d109e343c0b3410d821a2b0c55e8c7d157504360868ab116162b8485285b9073104360868aa918fa2aaa086c7db0432144c086895d174e14b48fb85b90d7a2bba086c10d040e31f42fe8afa81f709fc13e80fb007e01442bd82e500360bf412e427f812a) (ReplayFast.packedGroup 6 0x14f42de83e320e2017c07480f101de3a940b8834504fa1f3c3e68a5910022bf45748abf15e60c8454c80a11a8509f613e87c10f7a1ab457e8ae9142e065c369868505862e921a2c407203d0b3e5418801151509f651a88011479097e5ac809c844f29444038a4883fb001452941f192ce3a9a0c1c183140506467328a44830b06144f4825f13c506160c282c9058a281a0c2ca25059e2802075c4eb1409009e20e861118c9001600288531db2009c5224005804e00140c28a44800b00143778a4f004e2914113827d03e200143848a03149228fc510880b06f23174520402784fa0014383870901d60d1401385250321009e01381fd000a1c1c384802110a61f3c0b582e901ce15e43d683490292108a013c7cb000a1bbc38380eb10a61f3c40b85a3004d0d160fe8853171d083e6ea858c83fb1f2c0028707148607f40f88a4883fb083c113800903e2001438386ef10a61f3c52088591b8a29641a28adb03fa2ae21a2c5250b4a342c4a78b9f12b60e748a2420f800a1bbc5278a4101d607c4524820f149a001413e81f10e12280c5108a591bee200c80d8379147d09f60f888b51d09096e45a8a46844f03ac526420f8f9e03ac5268a47000a1bbc527820f030a00140f88709148228845018a3f1492146c4058378841f29140028707148603ac5268853102e168c002870703e202e437783ef20da35044a741fd9bb6328a0f8c0050dde214c0efcb59002906465268a21140629144f2856314850616429827d1031057601e803b0f1d030607d8a5880e30ddc1e24027949e2e34525400581d6214c40b88190626048c3e587cd0f9e001429884b500622ed45a78239047e08f48b991cf0f761ecc6c08753004e2d6429a85dd1b8a225c0ae87f71c661cbc1608f8108b2202441881fd13b223e42194027896a077c00885090bd500163e687cb10a6205c40c8123000a00bc5be8c070bc2175c2f284b30f62096c038819100120e5417087f714b2009c1138175007a03043c78d110575009e3e587cf0f9a002442988170bae37242f08dc50322473c3a9883113b2291c4af895305c2002440b85e50bae02e42f08dc516fa206409185a30a9a152c04584131bca454412d82bb1a22067c0f8878f001e0324013407190a61f3c05c87cb1b8a168c0758071179a0ec414683b50fee29646e48de7149a45cc3e7866712422ecc4a38a450a5a017c52387cf040e1534209808b030a106c77b4185881a15fa038c123072a083c1a840058f9e1f343e58853102e2064091831301d600c42a38bb5169e08e411f823d239e45cc3dd87b31b021d4c00285dd0b9a142405c8f811b9205741a2807113b220c40c284110cce25a44c98a430e1e291a208cabd0c0e2b320c2c185159501c68b988f900e2091a1a2c069082105760ae81d10f1e003466a400590a61ecc3a987cb239e1f3c0758e33000a17ac6e2856f0fee0b047c08dc9106227644ef88f9110e10ec1a280fa887745cc219ca21149a26b450140058f9a214c5ac800481d71bec42980ea82bb09940ae443182d621941e444278dfa34a2212c28506ea0f1a1dbc7b5076e1ec21a4c3490bc5108e0b58eeb20650d261a48fce84ff09fc75d413b82763daa20bc07b1bd9102677a858c87e31c0462683e1069e0fc2027cbc5102e20642988123009d01d603a800e880b112c84243d18c420f421f8c2e316990f863808d2a87a3188c02043cf8d121a2c6888983077b225c26d872a87770c1c588427d969e214c5e541818cce0fac1f889950a2a200c5fd875912da233c413818113ae259c087858d00a6130c43b89410e6611ea107c7cf013a17a41de8845077600242d1820f148a37141f0420f813a17a40048a210f9a09f404e85e9077a205442288530776168c5228a4b041e37141e78a4307a2293a107c2eb0e1a006c2bd820f007a00fc1c28f19236a0c2a107c20f1e250f3e38d8dc5156e2ae45638a8f100e154c5fb83ce87eb1d64771427d948a02742f483bd108a02e46e288530776168c1798a4b14a629045248a4714b20f7c3e6827c87bf200c60289d913ae27744a9895f12ce25fc64c8b570796043c2c684ef08be18ec06e83d78976250a1deca4b148a02742d185e900120eec1de83df148a02742d185e907ae1f3c3848d4d0f96379c0758b8c87af1f3c1eb43e194960f7e5208a491442279428a8f8c87af292c52283bd077602742f480090b460f7c3e683d687bf35344f28a41144223ac52343d7949e29141de85a31486291c1e8c99114a50f3e6558ac0877b1f2c52c809d1bed0eee04e8bcd0bd10ee62b583af0a7e3a5c8bb43b3843e0c3a1adc40506b50ebe0eb9036875b1a2c34481af17a90e4604085df0a7d0e067648ff081c7038c3ed41f383e60f220fdca490b4a292a01aca4d006a294a08dc6f3051a07ea071c0e30235033e16c8db91702033a178c76f0f6a12ac394427b8a0e1ec200fc7090ae6007c13d820084eb2ac42d78ad284d321745da83c284c715dc00d838084c33a3c5cb8ea284a74034863422f904e094c415422b85ca2f72111c705164906765318a2082f329645208153239e3c248f0411785ba218c3fb40f79c06475c03f8db303ad03ae40b8689096a13ca042ca53149a1aec527407994f6376450740718722233a021c0430d2a40a401786a50a1e01c48c0801d10321f9478940718d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c1ac85ad0b622764046895311f2257c12c803917a5005e407867b002e169453d8a0f156e2b445678a2d13e23dac4ec895302aa2f4c56683e31c0d005e0c280b9155e29dc5568a0b14522a8c4f68aa5192609dc0ab83c90b5627744ef897f110e19044c28017064636f2026c09d015e1c0409781350872040c0a08a4514a61694567804d145905060a08a52820702bc380812f013a04d45298439020605065228add009a28ba09ac68b13061a241de872e820715ec04e80af1b8a1c0452c8d9f13b227744a9895f12fe29145238c9907c618ec0818206803327744bf89d912be254c64c84ef07962d5c00c8df2803b371405c801d026a2b2455389f3157228bc7718b5518d504d64138b55104e27644ee895f12fe050431e863b0a961394209846507c614ac09a4251979a04bc51f84eb015f1c0442a8975015d04be3808009025e06f4078412f8e021a2c3808d3900121c04626824f034e0f841a783f100ea457c15c82c114b2002451f81070f9e473c4028a53025e292c4ee89df12fe221c5228a4104a2169400b8277141d09466e28382849f1a2c6888689112e100c1fc803f1dae031a122c2e3002a094c03f8c1d0d2d08f6122874b0e9a226444e88f304f20c941378e8110ed08d603a915e823b141c08e41d5883a23ec5f5899704a208f20d8c6cd17d22fd20cfcf510a7d04762ed83e8818f1cac39784db092502be06180af1de6041c12740af8f9a030c057811d002902be3e58a590186294c3e68b2d14921f3c3e680af09ca067c5448a1d15f22b1413b86c7018d067e3e7819f0172291c0618ee30a460d54522419f818604767048522818f113c3ce40af8aea1fdc06180af018e196c33181d508d611a41ed811d09ae137c0cf85dd09e6313a0cfc23514ad031e2ba87f7033e007477d80c70cca1f3406181b11de6093e8a58f808363030c3e5857514ae06c426c81c1046b1ca477841b194ae168c2f98f8116be1fe44eb89c723d2204c77883130c29067e2ba819e815f15d43fb80c30f9608d4235801d1df6031c33286630b46178425785f30f9a31ec52b8f81005e02bc7788a21064a33c412781b10d1508d601685750fee12d483a865b07d2031c0cfcdbf023b15d43e687cf1e25030e383885f0a120d0c08e85750e0e217c3fb8509018611cc32d80c702c236fc1ec40c381861c1c42f8509000a1f3400a85ef00560e52061c11d0aea1c1c42f87f70a12067c2a080c30b65067e42f87070f9e1f3408e85750fee14243e583f70802067c19980c3018e082c81a8663046a00fc01d8630846b1ec40e084930f761e3c11a872e833f067c24c411d8a12217c3838575003a1f343e7811c809b292c52c80f1149217dc0268d75129d013652c867b08de028428a85f70b4a1f3c41389d712ce163c2c6847108ee291c09d8c991be6013400c4481949229146348c99167a15ec00d83e309ca11aa0ecc1d9040d11be3e6846e862b16bc18a8ea288ff11fc52943c987922e5c79d447f8eae2942237ca4f14a61d54528446194a6294465a8a4e88bf1dbc395445d80ea456a20cc419072e166c5b4859e883303bc5b6432b865608c420c40d980da000406c445b9e2a2c5222cc5b51131099e133891085ef28cc5668aab05ee27da22ac9f100ce2a92229c0b11449113e4e98ee28897217c2b587f68893280c3608de6888b1c1c28485750f761fdc7e4811c84bf0b7c12f42518d46094434f43879272276c306838688871524320443b87f61df428487150f6510ce2808432886f16bc1cc4433909e1c42211c7b31b021e3a208cb9719e5067e26f87b08237067c08d440d8c1e3d121e1c86517020f0c1e08169051600c21f9c3d1108501c60b18070871f1bcc1468d330f6a219426043678c160d9c415435182d6219411542eb814a25ea11ec41d0a3624cc4ae854f0c0a023c22241818ad63b1c20d802101cd05b62fb85a50a2a0fd44ec8953030214aa08ac57302da0bac60a85d3122a16f4901811506a206e411e868b0406006c4e8432f8dfa1ec2084c109071e0a9419743ef87e6353c27a43c986ce34821e2ca4d0d9e294a013c667004d0ee63fc84a282231ffc088405d9b2e017212bc41b04ad036e40780da876b1d047e543b18eea1172072c025197d038e3ec80e2810f186c7494011804a0042007c0e5001d01be037800e80b30164007400b8016021a1d3c9ed13e239944fe4379941e16bc505413f827e29ea1b6c5a508910d265688ad7159a2a4412e8ab6868b003421b43218bbe0ee2174cd8b14810b3e3038a46855741ec5554241879209041e142a786ba0f0a148c16b0aee197212cc2ab0a5e0f2c6e3424184b20a420b6c07d0baa14fa073c7cf05d205ac073824102d909f62fe85b91d12253c5d38953173e25ec4e5882b045e19e4409890f06d9097e03f89ba844f1c244308d3283fb279451082c5148105c652582a7148d04be6bf917081e303c404e4115823e08fc15a835081e303c45ac811516c21f9c2de411596b21f9c48a40f194a207f412f87e70ba614f41a28e2c81431efc1138025211620240028009013a03d408a825f10aa292c16780a10ac215cc3f7856f0f9a03c44008e190be616645b584a70c9a0e9c4e840f195fa2c0c55f8af31532314c4d285fd0d8a391c09740a1844e0094845880901ea0454167800904be2154525809d000a) (ReplayFast.packedGroup 6 0x2e2c49f8767053a035e25489070ffe0c7414b80d7026a25a2088c1850222067c4e387ff063a204c2548791120e2fac14b82c718da25a4154893f06563b9c0be88991dd219d439082ff008e21da088c09d02222a1a06bc7ff0cee1cfc06b419f804a067c53d851b0fa629e20cfc9c70ffe0c7440984a9016218cc012809d120e2fac14b819f04ea0b1c63682a9127e08c429381b6833f14943e980b10c66009404e819f138e1ffc18e88130952241c5f582c718da24fc11881b78ece04d444c419f95a6146c5614193909a210c67f84330a020a2c1d581d70cc1061604e8a5480e301c46da80b1109a0094411809d12ce241c5f587ff063a0a5c15087710e5211b40c987d10fa604141f981850be618841fd82850582225c322864b08760aa429e82e5036e115417b89690b1a199c2d78aa883270d7471a8446830b1dc4426810507e62f1c2124071816221341508071030a2942038c0b1109a01c41bb837500820f4421985010ef60a2c1d587b10cc2198c0eb86fd0d2229bc8a183db09c501c6058884d101e064c4c488430ef60104348868b109a058c17e80250f461e8403886610cc614d418041938162213431083d10efa0fec1428651078e1ecc16086b90d22009404e88970e520c0a0c2c7710e56260c0adc6ff1a65054626c88970d21035e4838e3d0e42035a09ac58b0a4205ec4f340b181620a62088cb1b0fbd035e06b82fe816f08c4821802280f3009403c8a588163358c2d48a4a813b3e0403ccbeb138e0c7414b809d016e15ac03c82a900be317a03cc0b700f20274088880f0a4615ac43182c10fee3824381802101ce060a03cc111013a02dc2b5807917d6271c3ff831d05422a1440987410b4629fc74b813501621c0c34581fd0342067a09ac2a11716063c345870308a5044603c8a41016e02742b58beb05423b1c0c081831716063c6fe8cc4816f292c05b8111026a063c6fe4135816e04444e387ff063a204c2d1809d17d60a5c67b82ad00be382415085430a7e101c2b981fd0df62184719828d000d044652689c7063a0bcc4ea8a49138e36d43ff831d1026168c05b809d17d60a5c17981cb02220ab402f85431a0214fc0dc856f081627441d8910f005a00bc0aa8ffb1d5a13847a382210491044604e8079031e065c075ca41037e280a05bcf7d016d035601980de816f271c3ff831d102612a404e852517d60a5c3e680b715b62b6456f8e090e92001c54987030f9e1a2c55c818f055a042c1ab8766816f1f344e387ff063a208c40985a3013a2fac14b82f313aa293470480070e061f3c1a481510a86101c1ff8ef1015e1a2c6cd8d990325027604e8a49148a271c18e8e6480f3241c4e387ff052e0d8c5c38447134e081409a82350cf636d403c845f016e2aac00a8667030a2a9205bc297138e2e1c4838363088e081409a82350cf636d403c8beb135e269c08084a9063e208c15082f304a6161c05b87670c6603aa05bc363120e271c11a867b1b6a094c14b8111134e03545c385a30b3e111c102813508be2fac38485f30cf60d8c1c4831d052e0a843e7872b21be3aec3a98b9b132a277c30d8887016e14fc4d9805f04ae056a05bc2f30ade15cc05b8a470e1e3622129c297138e2e1c4838363088e081409a82350cf636d42d18beb063a1cac3978773112e14f42a1857300be056e63982a880f30e245f589c7063a0a5c2928e3902b6399403c845f002901e65f589c7063a203c03c8ac900d20e9a11ac1350f22271c5c3890706c6269c08084a9052e0c7c5f5831d101e08d45c582a9113a063c4cf874f0e3636d472e82530a4a149c00a8ce70555094e4e381350f220a5c4838363063e2e1c25489a702022fac11a889d133e1d3c5c584470e4223640bd819b03a600a44b88251938e2e1c4838363134e040425487ff052e001c4b486330b16171211acfa9138e2e1c09a8235058a168c14b8beb063a27940348a45149a292c2b983191492054429f4235858a203c2928fa913ca01a48fa4135938e2e1c4838363134e04042548447052e0c7c5f587ff063a04d4023889d1132225446c88f1115e231c5298741046a33dc162806d1fae149c06f8033099225a211ac17b03362e1c080836305420bcc0e991d30e6a385c049891700661d845cf80df0b1220b209ac2a9055a0b0c0bd8a53113a1d0409a41bf9d8e1c24173828d0ae615bc14a41858b1625a20a8c05f02a20ab2011c67f004505e64ce900c815f02bc04841559d5a0c9c2cc41418bf20db209ac8d9033504be24485d704d504962e4848a820708fc08f8030815f06840d5803123462372026c0af104d00e60df876b06ca3c7200ec575022d005e00b908d013a00e400e8701185e1a2c34481af08060fe45c0823500610076380801c807300e400b804d14ad02be1678a48809b3bc43e6804c811b140c201846a809b1c043458689035e069c057840300620fe4092804d1e0a003c185404d809a005c04640af802a225c905408d947e005452c82e914ae2904529808d142a0de43ac91ec811b09dc5968178809b005c380908d00721f3400a868b0d12100c1fc8173018e344401fced7007e225a01cc7cd002e42343808015003b1a2c344898308060fe406340178f9e2964380812f013a04d423f80a1015e094433d8439017237140268185003a005c5648a11154e27cc55c8a2f16e6)) (q (ReplayFast.packedGroup 6 0x1a2c20381a103560c84018400180e229640008003138e1ffc18e802310262fac1508dd1000e01b40584001938e1ffc18e809d0046204c5f581d300022c6c49f4001938e1ffc18e8813095200dc1188907052e21ec05b88cd0001000e4e3809d00461ffc18e8813095200dc1188003120e0a5c5438363088e269c0bd8101113a21ec44a899f12de01544b4858b1c9a00cc0e9825080ab08c433f87210e9d008e01b89c70ffe0c7440984a9046202d4011805510f6240c458809d01460e245f5829710f202dc16b82a912d2149c8644055813a000c582890717d61ffc18e880f052e0a8417980f90b7e040449f8ae105f60b04432816b06ba0ca2011c389120e2fac4e387ff063a0a5c409802300aa16fc080893f05f60d740544055938e1ffc18e8813095200dc1188907052e21ec4668063000e074c05b800192d20184019800102f60be417f836b01bd00ce01b89c704621ffc18e881309522274478889911ae21ec4668907052e066c39c820d00aa037c01981330125018e01b89c70ffe0c7440984a90462225401180b5120e0a5c150863310ca05ac03680b700c625a46e7822b06ba111c4d3817b0b1639343b340b5813a00dc0c781ef0d1606144e387ff063a02d440980cd01aa16e463389f281ab319c4f640cd938e36d438d81850ffe0c7440984a9006e08c44838beb052e14948c982a9127e21ec44e88b111e2319c06c40b5813a29545f589c70ffe0c74409806d232602c649f80638ffe0a5c01b89c7063a204c25480b712d208c43198beb0552149c3b38061806e271c11887ff063a204c25480d708b1012e06480cd0aee008201bcbeb052e0c741568cf70006241c4e387ff102612a408580370cf6012c030887b1dd223344588185059a25a439082f905fe04cc023806301bd01b604e887880c32fac14b831d055a271c3ff8813021633dc038809d120e08b418f82ff0266011c03685af07ca037c465890101622c341b1806081632fac14b831d138e1ffc4098907063e01b42dc835d004633dc63680a9854202a46e7406d97d60a5c18e82ad0ffe241c4e3822d05fe011c18f813306ba204c085802319ee0a84179818518da0b346e7806d115a231c06f89d50153292c52083512325018643c82d680972fac14b831d055a271c3ff8813021633dc04e89070a4e012c030822d063e0bfc099858b01be232c45780a880c3012c293810b095221ec45880a8806f2fac14b831d055a271c3ff8813021633dc04e80370a4e012c03080a980da0b3452a4061938e1ffc18e8813095201c44838297115a22c4463887b0e9a08b418f8af105fe0dac2c580de806f2fac14b831d055a271c3ff8813021612a467b809d12d200dc16680610cd62bb201bc2971b6a1c6c5f5831d055a00dc52640639cca01b201bc9c70ffe0c74409810b0952241c14b874d063621ec44e88cd116223c406c820d0b5e0352011ca53000701c404e890717d6271c3ff831d052e204c39a874909521d0403185250222161c2da800319ee0ab402f8b4710f6227445888f101b20b3405482c9161a2bb46e08a1b044602d454e8ac30a3600dc5cc82608007044448389c7063a01c43c887350ffe1d2440984a90b6a227447880b10b16236414b89690046000c52c411180c614944e387ff063a01c440984a90e922fac15081850222074c16584eb127e18cc3b34111830a04fc4e387410ffe0c7440987490e6a241c0cf4063938e02740c880710f222ac40ac88e9118e1ffc1968b0d02220c74409890717d60a5c001817d055a149c03180d512d204d417d41918222271c03887910e821ffc3a4831d0e6a204c483813f03222ad4001819f82fa04044f380b102f6389c476417d938e1d043ff831d102612a43a48735120e0a5c43d889d016e233446c88f112d2066c058805502f9064609f89c70e821ffc18e881309521d2439a890717d60a5c1968159113a231c47488d90162035415482cb033600040bec17b236103564e387ff065a0c744098907052e149c031896901be04cc06a413f938e1ffc18e8071102612a43a48735120e2fac14b8cf7055a0b34085887b113a233445888f101b2149c031896901aa296409ac36906d6132411440d5888e269c06a84c88223271c3ff831d013a01c43c8881309521d2439a890717d60a5c2c38e650b6a09d455a887b113a226445888f10006035c67b82ad059a036206bc9c70ffe0c7440985b50952241c14b813501ad024e049844681631ffc18e829705f6279c125809280e3271c01280b100e206143ef87ff063a204c2d1880f058e0b3409f89e90ada116a06bc0b712d102d62d186e304e901c604e8a55016201c44e387ff063a02d406b87d114a60094524831d17d61ffc4e38749102624fc4838297095221ec45882a9113a23c473280d904de22645c5813512d205f443b8671149d035e42882a10582373c40980d707a20dd414083c702d6464a06bc5a310a200948c98a49086a064205aceef00e302c40128beb138e1ffc18e82970f22204c254811100e21c6c39f8db5030a06dc5c582a9127e0a7401489a1033e02d43ff829701ae2a9429380630d1e25a205ac73f09521ffc05a80d70a4e2a920cfc0b1022201c438d8db5030a067c0dbc84d05420b046e7828d0dfe10cc3d9877d00820ddc760419f938e149439f831d0ffe204c254863317d6) (q (ReplayFast.packedGroup 6 0x26047a487530821004e00a801d14a60e4c1ff8dfd0df61f2c001801302f240342758983060e08fc8768a3e8027005400e8a53001a29441c983ff080e37f43e580030f9e055400984eb130628fc3958efd173640847f1810c802702bc0d581a1015a165c018917722b500360018a4b0f9e291c00a8e091486379c20e801d14a61bec3e58a5902e21fe4337876303ea08644ec89d713ba1b344af8995138e228c4bf8a031d8a1054353867906a62924510817900f2359c39f889d005223c44a2817f0e4a11e423684b902a9000e00e8a5310be00543e787cd0026000c704850900d211146da87b10ee602f2001c0130072288400e8a5310be00543e78a471bce1f2c52c8a43083a0034344868b00060f8c20383ff1306280c366802714a21d8c65989931332027449c8a3f1c361a2420383ff004e1a2c42f856b0f961f3c3e6815d005a075c1d7853f21060464073402d8f961f3411f823b02860c241b78422804f1f3c3e680c70e5604fc5cd8037060e021a006ca4300260074529885f002a36d4006802704f607b401840279bce293435f8015003a294c6da87cf148e107401c8a210f9629643fc875317362ff44c989970002276c0928a3e801b15ac3e587cf005a00ac2ef8bff0a7e102c4e8811f0226046400681cb164e3fd418580e70296197a009c039144200745298633002a1f3c5238de70f96296435c87090df61c1c8a98a03149a36d45218a4904b6181c009818114822f8451f80270f9a03445cd402793723f740eb85c68027181c20e86671406065c0c189e5002607540d880270a3a01941f388e1047a078a01cc01d14a600542b587cb14b21fe43e78a471bce0e4402c8a4d1b6a199c01c86b90e0e454c5218a4904b6181c7a48ce512ba1d4c4b38729137211b45c885c68073007452980150ad60e4402c8db5149a217c07b89e50c661f2c52c87f90f9e291c6f387cd0896045c1708a41088a04742248a03148600c401c841d03da1d4c5cd8bfd024e26644cb838680b31bec1d6401d802a203c3e78a471bce1f2c52c87910a463824521825d149615ac00e8a2107220ebc0d783570122292200ec0150f9629643e78a471bce203c3c885231c12290c12e8a4b0ad61d643fc87cd003a292409f820b0c12454c74b840700ce209c2f9859b07760162033c80f1bce1f2c52c87910a4600543e78a471c12290c12e8a4b003a2924304840704161f3409f86c5083a27644eb899500f2118451f809102063bf200ec0150f9629643e78a471bce203c3c885231c120d5c52140158f96296440787cf148e379c3e68015148a29242d7860701ae290c00e852314a6005c38083f50eb20d4c4eb81f7144202941928a4b057e290200ec7cf0f9629643e6801501ae290c5238a490c0e29142d780b90ff2379c00e8a21017e29343338c2100ce292c1da8883105608bc0478913081a330448740678e0e005442f850900d2019c20981cd088901a6034841b018502fe06b8a430e0e1f3c3e58a590f9a00545228a490b5e02e43fc8f370f9e291c3e58a591492181c6f38ee31a7a1d4c528839307c61ca464c846d041d007606b8a430e0e1f3c3e58a590f9a00545238a490c0e29142d7801d14823ecc51f80bf149a109c1a981730186279452582eb193902fe6f38667003a29043e787cb14b21f3400a80d71486291452485af01721fe4523808f13ae0ed41578a4b05c2030a047c7f91842181c2d7882b1a7a08bc1b3887d128a023c1cc820703b225741f582ec811f181c2d787f9083e1d2c23d858d0e9a258c4e78642803b035c52187070f9e1f2c52c87cd002a291c5248607148a16bc05c87f91bce0e2420d801d05ba27945258c210266293433383b5055e0c54415822f12f6023c05f863d122633744e583b88267218438382dd0f9629643fc8427189a3cdc5c080311056457c08c82a681af1f3c52387cb14b21f3400a8a490c0e29142d780b90ff2379c20e8ca3043604cc0ec895d12be0fb44e3896713b2163c07e86070ff20d5c4098d3d01ad04ce20e8398824b291c0268cf3024a292a086ca030f9e291c6f3880f0ea61f2c52c87cd1c12290c366810d149605c4679821913b21f0c1d0410d8ad6171c29f8e97080e043402c8b11042606946d88c9a81cf0704318865e81a315e4010885f0f9e00143e58753007a05740b0813501a21fb4073865f027e3fe40998dfd0d12260c44b872e827f172400841338f96296452687cf148e290c3a98a4f0e1e265c4ed804c81cf1f5c2bc802101ce058452c85f30c36052c0a481451ff2032c08691cf1062276447c8995148e290c1e782470e1e2932068c16110be15e406881330fed04d60b0885f0af20b8c70180d102671e840a48662825320148e341118d962bd2085d131057104063fc82a281db04043ed8c750d721b7452680ed14a504060288a0281db109c074cc4d08ad037e3b98dac81b3142419740d784663ba206ac2a51025033642a81de816f468c8ad40b5843e085c6ae80e1090e00c2058c15f1f860ce2033ca4713ca291452480670c0e10da053cfc50e51028e2ed812881272dec6e5804080e30a34172892e80db0c2c007c00f0061018e37f8c5880c301fc7b481a9206901563458055189a1a24688824f095a450c68e8f3e80ab029c601403781da312a019c217061d008e1438030800f03a420c40038d12) (ReplayFast.packedGroup 6 0x4640ba403793ae259c4ec89530b6214b407e858e805f0d9c1178b28805b0ddc022402b80fa0b94121402980360b7c20b825e804f10bc27f8468803f2f8c1f9401d82420d3c15c401782c23f0c0654015976a3002009c14b09b9004603f82df035a0aea006cf05072d002680987da800f373c52a4005834e09ca001c7cb14b21f3c3e68de70006295c0028a530eb2001c51f800900223fac07880cd0ba62d6469287e50fce277c48a9203110e0f7400981bd001a26cc8874013947e3fac12680051442030408a91fe80131f3c52387cb14b229243038007147e379c0018a57000a294c3ac87cd025227644af89950012292c42a801314861074362870f04361184526876d1489004e0048a4b0f9e291c3e58a591492181c12d80070006295c6f38013020e1c048b9824f1c162942009c00314ae00143e78a470f96296452486070f9a001c51f812913ae096c6f38a4d0cce06740018a570012041c52540098006295c00287cf148e1f2c52c8a490c0e1f340038a3f0252275c4b389d912be096c5298de70c663b147588a43001229340098a21001a05b4522400d8006295c0028de70f9e00342b7834d0a8e34745f3400d8ade010a004ca490f9e291c0018a57000a1f2c52c86070f9a001c51f812913b2257c6f38ec5148618cc4ee897f12a6096c7048701002e29141a9801c800f000c52b800514a61f3c5238de70f96296400680bb1496001c52483f513b2257c00a87cb14b2379c3e78a470006295c0028a53001a001c52483f513ba25fc4ec89530f9a002451080f90176292c12d80131c121c0400b8a45003b07ec240401394a629340428012800f0d0407a80068027199c3ac880307ea27644ca88cf07aa1d140ca829b1e6100360018a57000a294c3e78a471bce1f2c52c800d0b46004c05d881f102e292c5a787e7025e29240fd83f5148a276429e895f080200567628a428027000c52b800d0b46379c3e58a59000a294c3ac87cf148e02840788a51009a27644ca8b2b148641741f08701005e0e6a006c00314ae0024510800514a61f3c5238de70f96296400680131492200c30383f513b2265400a8a511656290c05d8a4b20ba19ec7048019148900563e7800314ae0034009825b148e1f2c52c8a490c0e379c0028a5307ea27744bf800914420bcc3e6871b017645845258729179a482c0188cab1482135452183df148a179420084b6802700143e680f101ea0392006c00314ae00145298de70f9629643e787cd08da003400880f10912126c018400d948e292412d88030c0e10241fa40038f9e291c6f387cb14b21fe400a8003149605c40068a4d1b6a199c00980271492096c2d4801d08da225c2c6896b12ce258c4af88cf13ae273c7628bf919e6204c52182f50ea615bc51f8fdd17fe089200ec0031496009c52485a90f9e096c0098de7001a29343338db50f9629640b887f9148e007451f872f042e08740208127003e1ca40188753092e33cc0fb89d913ae233c4b3858f0e9a014c07f9050803f004c00a800d1b6a007451f872f043a010410f82170006292c0138a490b521f2c52c87f901c2007c409831306160e04520832514420204768401f8006292c0138a490b521f3c12d87cb14b200545238de7139627144af8b9f123e3b146668a430246047c2b7853e803b000c5258027149216a40068015003a294c6da87cb14b21f3c0b887cd1f66290400f80290e5d007e1138ec705ce0a343ba856f003d00a63e58a5909d6349c16e8729056e1d4c0f34027802600345268015003a294c6da87cb14b2000c52587f9101e1f3c5238de7004e1d4c67989d913ae26544e3870f148615bc01481550e5e168c8068813042e054c51f88610262335c16e84ea80530034013801d14a636d45cd872700523f8c01586a9147d00ae00a800d005200ac00e8a531b6a009c39384910f9e291c52687531bce000c52587cb14b233cc4ec89950e1e290c7ac89dd12fe275c4e387750cce05c43e680010e9a33a4510912d0102091401889e5034606340dd81cf0d4e074c21080eb02ae3aa42214029802a0074529800d1b6a009c39387cf148e29343a98de70006292c3e58a5919e627644ca870f148615bc4eb89c70ff2203c2d1859510260c4c1878a3f02a6000466b82dd1441009e0068015003a294c6da87cb14b2000c3e781710e561ca42448491004e00c473482370472085c51f802900560af42d184eb044e0172014ca3f14b244b47a88a2109d60274113891901f5009e00a801d14a600346da872909221cac0098de7149a199c3e58a5900061fe43e78a4701f217540138a3f0e961d3444a802902ee062428f802b010228848b984eb119e074c86f80ea8057150c29f856f13a100a62ea802b0442468c6cc859a804f398410f80ad22ee02da009c01d14a600346da840f003a294c0068db50ee61ca40018a4b149216a43e7825b003a294c0068db50ee612e452687cb14b205c43fc8a4708da1234241858d12ce258c3a589d7139e2fe4409835d1d220c4c51f8fdd01be01b2006c7cf000605c4525801d14a600543e58a590ff2291c6f38e09148600345288013081e1dcc524825b0e523d242d4846d1eb62572009c00d14a200745298393002a382452186fb0006292c3e78a471bce1f2c52c8e31004e004c1a98059189a02042ea8199072a1f9c29f40279492)))) (q (q (ReplayFast.packedGroup 6 0x23c1d2800b000e288400182c100da334c05680870e1601c400d828d0406061c525815b0f6a216c27284ff0a0a295c8fa8073006226340b283bf023e0cd46bb8a3f0ace05c41e9406d8006001c04783a5010e0b04385801b051a29340368f4e810f01c4385828d04ca059c3bb807280db1c2c13884ff00e6293c63e808e80bf057c5bd4023811e0e94003800300460a343858071109e00b46208b451a65013618b80ee807702940264023889a023a009c00b1496288400382c11aee351c2b885670116291452381710b4a3a3402f895d0112295c5d389c700d9002e047800b09fa004c04380070036000c2bb8c3f02d60b0401d80230132010414080c0804700ec0478013000e000c16080870016140c0118577003605ac0698c3f011a148c382809d03fe068402b408d800e006c2bb82c1000605ac78c808f0026294c005845103fe1f6c05286c30342293c21580b08077001c00182c1011e004c043800b0a06008c27e801b0aee30fc0b5803b0082026404680e7068a0742046c0070036000c2bb8c3f011e002c27e82c102d6004c0438503004600ec020808d0df2071c23380b107f200d2046c08f00262c8a01dc01b0076071478c852301d6025a005c3a50026021c003801b000615dc61f816b05820234005803b0502071478c83c7012e217429180eb88520272005c01b0aee30fc0b5800b0292187c78c400b8aee006c0b580d300160a44331812110ba039c0e8852306b63d7a073c57702d6006c3ea81c7085602c478c408d8aee006c0b580d301820a1c07385230e0a023423481ff08d600c40d083db00dd039e42e85e30cc9030610083c70e0a217429140878aee0b04003801b000605ac0698c3f028e3c6406080e708d2118c00587050c3a187c2918bf30502217483a808681cf001c00182c10a0613f4020828117e6021e10081f90e0a040c291885d010d002e2bb801b052211a423181210a761c140058c4e8183001c00d85770582000c0b58c3f028e3c64214842d0ab2025c0208bf30502412c10081a108a2148c42e866280270e94003800301d6383c131801300e1017e0478c790182023c1d28a45000e000c160805f09ca016c31d828d12fa257c10387db087a290c03884ff0a0a1e6c0398bb5030e263461d405f81820f8c04783a5148a001c00182c11dda294c6578a430036119420982070732257c02f897d0c7a1f6c58f814f014a293c6a3842f062e019404a80e68183023c1d28a45000e000c3ed8c9903b21ae44a78ba70826256c4bd8e670c76022c272843f1486006c2328eed011e0e94003801b00060b0452980a50d8603040328a4e81f73304746405b94a6016c07cccaf1485016e5228a53163e1f6c3678a4d00b6293a07bc7050d11016e3198f9309ca001c1d2801b00060b04032805b0182381a02dc5450c66022c02d81711cce257c4be8b3d0c76168c06f40c180360fe403380aa817f02fc060803081eb058c5bd406390ca018a062c0cb018a0362079c58d1d7a18f2033c16500cd0286376877903920a0c35b87b501421a22034c00300d20392078c12b14321b8454d40ef86220102075c3a506a2001a073cfc30081039658b808e801f003c6da405d8de60172030c06100f103862c385ea81bf167c52440dd8b32292206cc59b1491035e8858a4881ab164452440d18bb22922066c5951491032e0778a48818f175c52440c58c362922061c617149103062e78a48817f172c52440bd891e292205dc491149102e62448a48816f1fe413e402f900600ba02ec2d900b902164018084806f145401b40778dfe01da05ac49f07dd02a616380a8815f200c1b340ab8e0a02aa039c6f900e500ae2b8802a804f1bc401340ad8e0a0d7a04ac6eb012902961e2808e8147003c52c40a187b6101204ec3f903c1026e2d08a4881231ed43d88285004901d60188075170645540d94003800626da003c003000d0206001858280ff000c2be403f80062a1a012c00310d1003e047800f0189007e00182d314a9003e3b8802521b21ca4007884d003e056c01f810507e6136431183fb112e01fc4de403f8ee2003c426801f01361ca406c914f107e064c8a1401f801e21343b8872921b200948378501112e007c7c4804106f6453a00fc003001e1dc486c8729004a007c01f86b90dfe295402ccb190fc1003e048809b21b208743b88729001e0dec02084cf106e41ba007c0030122026c02c90d90ee236b4394800f0fa6027434486910dfa1bfc01081db06160ac4782833b056a12bc4dd80810af90276048809b21b21dc46d68729001e023c25686250751026e86c87711b5a1ca4007802506e6213c0ad8bc9020a076c0a840918ee21ca401290d9007e1ae4026403f8d1600fc344408f8006295200fc84d003d02260808a56810f07cc120408583ba00ba040cdad0e560204394800f0615020678284070d220ad42a1401590ca35b400a4063851a018a007c21d042e02d402084831172003a011c85d176a09a41e08169004501fe43285010a0e01045c0898906ea0a1463f407d82d615b40518b8105dd01e602880298ae200a4863406d81aa3232034c2df0e0a026a033c2e500de0322032c1a10dda3eda02ec28d07822f04699813d16f5016600180f280a70b543ef404d800638da023ca4f163e02245dd8a52808b1cac7de87b68087011c07e80dc8073) (ReplayFast.packedGroup 6 0xfe36586c9141100963b78bb10e52029c260803e8003000401240399b6a1dbc395872900721bc426090b1008900e639581ed0f66095414740378ede1cac37885090f6a13347de40159b6a1dbc00a40339b6a004652b8001811e000400c8cd10021007616d816500f6034a008c01d0002016c0768035002200ae07887da803b014c01a801100b5004e28a85a5073d004600083471ec900060478a410002012400840018fa20002008ca4d000231f423e40038a2a200c2fb85a500060d8c1ce827f0fb600dc4eb849f0882259c2c683cd097611ec59b84f4800716942fb85151006000c4ec89d713ba254c4b3897f00ce14b4295858d021e050431d83cd07ae010a001c5a50bee145440180af169608bc41380630716082426280f28003023c02d808f0002000c003cbbb0105000e00380010006013400880190026023c52c8a45148214544058a4b149a31f42fb85a5073a293c4eb876f03e1006602d808e8027023c51f80010006302c003804d00221f7c160801d01c212bc8bc809e800f023c00880010006001c00c83a9009e015437e8ceb0172450c79f90310025001e003808e80330004001802b00060004016801900663e245f24033969e0c3410b8013103d00660168b4f00660062015c0c700c1006601580d90027034401840078752027c0008003009a1dbc009872900321cac05c85471e7e034406a80cd000e002c10a823704220dfc15e80412262015c01c814c8007000c04740678b6e0e32031c5a50bee200c5a58085015e2324031897b0c7a0e2c3ef40638a2a2e9c03340378a2a2d2c2d28ca48007290401b800300931f7c1598069235900de001802f875241840414003811e29645208003100601bc0008791009a004401b8ad915522ba42d287df0fb6145401789d913ae27744a9896712fe14ac2c6863b079a11d422080b4806f2944008800100de000c4018a45194214543c8866900c616943ef8c91058e00bc4ec89d713ba00dc4a988cf12ce25fc296806d0b1a18ec024847509ea01ac459894c805f169428a8803104e20ac0578ebb0eca0e2c017863d119225f44bd895300cf259c2968043021d000e04f8a41149a019c031806f0faa00040088ca119220b443ef87db0566290c50182c100060b1c52886b921e6006c40086690512419c0388a3f1b4627644ee8953119e25fc6f0829f1dca1cec34088991e5614ba038cc0b067a0cfc0638b11057101be04f87d5009a05c2015c0c70055018e525804d811e000442c805a807f1bcc02240018076018c026800117ae00fa036c5151bbd018e047806314a61f6c35c80f10db629d43ef82c71786289a033c0111489018e071808e80c302e406f802d805a032c5cd4011811e016c008804d8fbe023a008c01f007e0184008804c807f039458c803e8023007c520801101c9016e00087de807b02e4397402d803236b406b4023871e1ca200cc0bb0e5100565d88dad0e5202f405d80b90db201048108d5e80271dfc0384007800e1ca2005c7291fba001e05c80308003000c003808f074a004c0118a53051a1bfc0008a59109e00b4427828d1a6636045dc4001800e004c0118a530dfe000c146800b00c618cc00087530f6a006452780151c61006603186330016001c009802314a61bfc001828d00021d4c3da84c10ec61ca45284015800e004c0118a530dfe000c14680010ea61ed426884d309f600f40318633001613042728a43011e005452b83a514420b043ea86b7148e332c72e807707c607a40b280b71e32291429a853901ba03247b8808b01f500060058a43011e018c00a8a57000e004c0118a530dfe000c1468a2105820064033835d1b22275c4ee800112fe348c51f8a4f0db20dc45bd87d50f6a0e3c52384e509a63b347b8805a8033023c1d2800302be053c0058a4300c618cc00a88230046294c0098007003246ac02086ff16f6028404881c30a1500660318633002a295c00380130046294c37f8003051a006452787770faa1ed4523817109ca35e2033ca5701120a3451083bf00ce0c4c319808f104e07dc4eb91a50002348c51f8a4f03864082033c633011e05c43ea91aa80c7023c00a8a57000e004c0118a5300060a3451083a50582292c05488650862018c1ae9021147e00044eb8d910ea6056a00ac823000e004c0118a530dfe000c146800b011e28841d28389058235847768d8100ce292c054816b002a10c2033c6331c61019605e80c301b90136521808f19222932015c0b901b900564328bb5066e383428390fd1a0a3c0c00a40238016290c657808e8033002c5218d23011d004e526800b14863244047400b8056023c1d2800b000e013452787d502e2291c37c8013062601b45298a4b0046296421c8a21059a000c1c4867b015a234c52280650112295c8fa879303ee32e400c8eb50ec21d7c0968eaa80cb0d2c695404d809a023a02dc5a301b9013603690008027000c04783a5002605940af800700360b0401580ad0e0a02ac018804d00b5004e009805b811e01b459140138026023c1d2800700061be401580ad1a5500ae047806d0069004e047806d14a604dc04783a50006001c0368a5300360b0438281e51642023c1d28003000e00ac522806d14a6002c525802314b2006c16087d500ca291c02d809500de019c009808b1f8604ec0208a510f0201c605e872880db)) (q (ReplayFast.packedGroup 5 0x360678018801322ac00c400386620062000c011001e0004026800a800300440028003000209b402c40018002000c0028009006e36d2005c005010500260028b19036900060028001000600e4004400380220a4c0018017013d000e0018005003d000e0058a59000a008c5258db50f221c6c3ef80031481002e008800b003636d400c894b005a02fc06f804101720032005c0050016007e6da800100361f6c01283a2801729643858005000236d400c801b005a009c00d802d003e0c3c1cb830b17ca0e1404d81470e4e02ec036800a804f087c1d9803d1e09008e00c80050052291200fc01900360c4c7828505003600b405c80610f62026c2d187530be607da002c0050032006c198802303d6007a002c0190046006c19881eb009e0b6c05982b9000a44c41fe8ccb007d008e01d8023009e016a011c0110032014400ec7db00460e8a00dc01b0fbe007458c401b8fbe007416a8019003a03b400d87d1007d007600c801d00c62eec591401d80760044007801b8fbe007458c80190036294c01d8bd701f10086361903c803f03b4015401d803a1f7c16a801d0036013c015401d8032007400d90610075007600d801d093a00647b280491701007601d801b80321f7c023801d163241843ef801d008e006c58c801f002e0a4a00dc0190fbe007452c8b19008e006c8308292803700643ef8b190de6004400f82c10faa01e45eb801b02e2010c8338289060a08844eb89c708be036a00ec019008e1f7c160806900660b54076801d00fa05ac01086e7004e30bc02a877716f600c42838885199602041fe81492262012a018c01902d60f0c018826700f6012a02ac6e710ca09ec00c86e701d1008600c87df00660b54076805a803b006401987df05aa03b40108047058201a402a807f003a1f6c35c826d004e30bc0188ccb18ae0ff4898810b01a6017c1db405580321f7c160805b0dce30bc0e18b8100a9016e13687da8067011c03180330022008e0118db48067011c03187df058200cc3b78019051a1bcc1788b8100de016c21586b703d20ada02dc28d0de60bc4032806300322e0402d82b680df006437990730512062c22f406d88ba0062035c77709f61ed2034c7d5008d019600c81c70235011e00c87df008e2c645dd809e800f001c00c404780321f7c02382d501da00fe01f87da808f011c00c40238ede008a031d0610031016e0d48074804f313400c401780321424378857705be006c1319067004e10ac0499131002d015e00c837d01ea409202ad04f0215013e0768018809b2eec00c4049880603da022c111143100fe01f8a970dc22852020c0c500ca0102021c1c906c1) (q (ReplayFast.packedGroup 2 0x25e431e80671cc60424732400b80360054002400780020acc0038005813e1f6c02380048013000415940078036000c00086f3001a0a34035800f0db22194185816f0011001609c801700420112000c001000e001401740018016001c00080170939001e01d8001800a001c000401797ae0062007c05d0031) (ReplayFast.packedGroup 1 0x23c00880030002014a001c00500c600d400280630012007400d8005000e29140018057001636d42d7851500360bcc05187df1496004c2fb894f138a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h122 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3116 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,Z4032,Z1002,Z1002⟩,Z1730,Z2390⟩,⟨⟨Z466,Z3333,Z466,Z466⟩,⟨Z1194,Z4096,Z1194,Z1194⟩,Z1880,(R u54 Z2553 54)⟩,⟨⟨(R u6 Z642 6),Z3583,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1456,Z4160,Z1456,Z1456⟩,Z2045,Z2687⟩,⟨⟨(R u1 Z806 1),Z3763,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1583 u91 91),Z2272,Z2845⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3210 u118 118) u122 122),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),(R (R Z4048 u27 27) u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,Z2416⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3382,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1269,Z4112,Z1269,Z1269⟩,(R u6 Z1920 6),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3623,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,(R u57 Z2081 57),(R u54 Z2707 54)⟩,⟨⟨Z875,Z3817,Z875,Z875⟩,Z1616,(R (R Z2328 u105 105) u125 125),Z2891⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3257,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1105 u118 118),(R (R Z4064 u27 27) u91 91),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1811,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z566,Z3434,Z566,Z566⟩,⟨Z1375,Z4128,Z1375,Z1375⟩,(R u7 Z1968 7),Z2651⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,(R (R Z2167 u105 105) u122 122),(R u54 Z2764 54)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3866,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1635,Z2346,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z424,Z3308,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4080,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1846,Z2485⟩,⟨⟨Z609,Z3508,Z609,Z609⟩,⟨Z1416,Z4144,Z1416,Z1416⟩,(R u71 Z2004 71),Z2667⟩,⟨⟨Z772,Z3721,Z772,Z772⟩,Z1537,Z2252,Z2815⟩,⟨⟨Z976,Z4015,Z976,Z976⟩,(R (R Z1687 u105 105) u113 113),Z2369,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3123 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4036,Z1022,Z1022⟩,(R Z1741 u66 66),Z2396⟩,⟨⟨(R Z473 u66 66),Z3341,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1202,Z4100,Z1202,Z1202⟩,Z1886,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4164,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2054,Z2691⟩,⟨⟨(R u65 Z824 65),Z3776,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2280,Z2854⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3233 u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1774,Z2422⟩,⟨⟨Z530,Z3388,Z530,Z530⟩,⟨(R Z1292 u58 58),Z4116,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u54 (R u6 Z1925 6) 54),(R u123 Z2625 123)⟩,⟨⟨(R u7 Z688 7),Z3641,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1497,Z2135,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z882,Z3828,Z882,Z882⟩,Z1620,Z2332,Z2902⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3293,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),(R (R Z4068 u27 27) u91 91),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1825 u44 44),Z2465⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,⟨Z1389,Z4132,Z1389,Z1389⟩,(R u7 Z1977 7),Z2655⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2188,(R u54 Z2768 54)⟩,⟨⟨Z931,Z3875,Z931,Z931⟩,Z1639,Z2356,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z440,Z3313,Z440,Z440⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,Z1850,(R u57 Z2493 57)⟩,⟨⟨Z616,Z3517,Z616,Z616⟩,⟨Z1420,Z4148,Z1420,Z1420⟩,Z2019,Z2675⟩,⟨⟨Z781,Z3735,Z781,Z781⟩,Z1549,Z2260,Z2823⟩,⟨⟨Z980,Z4019,Z980,Z980⟩,Z1698,Z2376,(R u123 Z3085 123)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u54 Z3178 54),Z141,Z141⟩,⟨Z1034,Z4040,Z1034,Z1034⟩,(R Z1745 u66 66),Z2404⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3357,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R Z1212 u72 72),Z4104,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1895,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3606,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2063 u72 72),Z2695⟩,⟨⟨Z847,Z3784,Z847,Z847⟩,Z1604,Z2304,Z2859⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3237 u59 59),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4056,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1795 u67 67),Z2434⟩,⟨⟨(R Z552 u44 44),Z3417,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1306,Z4120,Z1306,Z1306⟩,(R u70 Z1944 70),(R u123 Z2638 123)⟩,⟨⟨(R u7 Z697 7),Z3652,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,(R Z2142 u58 58),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z892 u66 66),Z3835,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1624,Z2336,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3300,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1129 7),(R (R Z4072 u27 27) u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1831,Z2470⟩,⟨⟨Z578,Z3469,Z578,Z578⟩,⟨Z1393,Z4136,Z1393,Z1393⟩,(R u71 Z1991 71),Z2659⟩,⟨⟨Z749,Z3708,Z749,Z749⟩,Z1528,(R (R Z2195 u44 44) u59 59),(R u54 Z2778 54)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3879,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u1 Z1653 1),Z2360,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z450,Z3318,Z450,Z450⟩,⟨Z1172,Z4088,Z1172,Z1172⟩,Z1860,(R u57 Z2502 57)⟩,⟨⟨Z625,Z3524,Z625,Z625⟩,⟨(R Z1426 u91 91),Z4152,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2028,Z2679⟩,⟨⟨(R Z789 u72 72),Z3749,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1563,Z2264,Z2834⟩,⟨⟨Z989,Z4023,Z989,Z989⟩,Z1710,Z2381,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z3206 u118 118) u122 122) u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,Z1751,Z2411⟩,⟨⟨Z507,Z3375,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4108,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1909 6),Z2597⟩,⟨⟨(R u70 Z670 70),Z3615,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u57 Z2074 57),Z2699⟩,⟨⟨Z863,Z3791,Z863,Z863⟩,(R Z1612 u64 64),(R (R Z2323 u105 105) u125 125),(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3247,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,Z2444⟩,⟨⟨Z557,Z3425,Z557,Z557⟩,⟨(R (R Z1318 u89 89) u122 122),Z4124,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1958,Z2647⟩,⟨⟨(R u71 Z714 71),Z3658,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2158,(R u54 Z2758 54)⟩,⟨⟨(R Z897 u66 66),Z3841,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1629,Z2341,Z2910⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3304,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R (R Z4076 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1838,Z2479⟩,⟨⟨Z596,Z3495,Z596,Z596⟩,⟨Z1412,Z4140,Z1412,Z1412⟩,(R u71 Z1999 71),Z2663⟩,⟨⟨(R Z760 u8 8),Z3715,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1532,Z2214,Z2811⟩,⟨⟨Z965,Z3883,Z965,Z965⟩,Z1661,Z2365,Z3052⟩⟩,⟨⟨⟨Z457,Z3323,Z457,Z457⟩,⟨(R Z1187 u8 8),Z4092,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1874 u5 5),Z2511⟩,⟨⟨Z633,Z3566,Z633,Z633⟩,⟨Z1450,Z4156,Z1450,Z1450⟩,Z2038,Z2683⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1575,Z2268,Z2839⟩,⟨⟨Z998,Z4027,Z998,Z998⟩,Z1722,Z2386,(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3117 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,(R (R Z4033 u27 27) u91 91),Z1003,Z1003⟩,Z1731,Z2392⟩,⟨⟨(R Z468 u66 66),Z3335,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1196,Z4097,Z1196,Z1196⟩,Z1881,(R u54 Z2560 54)⟩,⟨⟨(R u6 Z644 6),Z3585,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1457,Z4161,Z1457,Z1457⟩,Z2048,Z2688⟩,⟨⟨(R u1 Z809 1),Z3765,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1584,Z2273,Z2846⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3211,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1053 u69 69),Z4049,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1768 u3 3),Z2418⟩,⟨⟨Z527,Z3384,Z527,Z527⟩,⟨Z1275,Z4113,Z1275,Z1275⟩,(R u54 (R u6 Z1921 6) 54),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3632,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,(R u57 Z2083 57),Z2713⟩,⟨⟨Z876,Z3823,Z876,Z876⟩,Z1617,Z2329,Z2892⟩⟩,⟨⟨⟨Z368,(R Z3261 u125 125),Z368,Z368⟩,⟨Z1110,(R (R Z4065 u27 27) u91 91),Z1110,Z1110⟩,(R Z1820 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z567,Z3437,Z567,Z567⟩,⟨Z1386,Z4129,Z1386,Z1386⟩,(R u7 Z1971 7),Z2652⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,(R (R Z2168 u105 105) u122 122),(R u54 Z2765 54)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3868,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1636,Z2348,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z431,Z3309,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,Z2486⟩,⟨⟨Z610,Z3509,Z610,Z610⟩,⟨Z1417,Z4145,Z1417,Z1417⟩,Z2005,Z2668⟩,⟨⟨Z775,Z3722,Z775,Z775⟩,Z1538,Z2255,Z2817⟩,⟨⟨Z977,Z4016,Z977,Z977⟩,Z1693,Z2371,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3124 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),Z4037,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1742 u66 66),Z2398⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨Z1204,Z4101,Z1204,Z1204⟩,Z1889,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3595,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4165,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2059 u72 72),Z2692⟩,⟨⟨(R u65 Z830 65),Z3778,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1593,Z2283,Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3234 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4053,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,Z2424⟩,⟨⟨Z533,Z3390,Z533,Z533⟩,⟨(R Z1293 u58 58),Z4117,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2627⟩,⟨⟨(R u7 Z691 7),Z3642,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1499,(R (R Z2138 u44 44) u58 58),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z884,Z3829,Z884,Z884⟩,Z1621,Z2333,Z2903⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3294,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),(R (R Z4069 u27 27) u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1826,Z2466⟩,⟨⟨Z575,Z3445,Z575,Z575⟩,⟨Z1390,Z4133,Z1390,Z1390⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨(R u71 Z732 71),Z3690,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,(R (R Z2191 u44 44) u59 59),(R u54 Z2770 54)⟩,⟨⟨Z937,Z3876,Z937,Z937⟩,(R u1 Z1644 1),Z2357,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3314,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,Z1851,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3519,Z618,Z618⟩,⟨Z1421,Z4149,Z1421,Z1421⟩,Z2022,Z2676⟩,⟨⟨Z784,Z3737,Z784,Z784⟩,Z1550,Z2261,Z2824⟩,⟨⟨Z981,Z4020,Z981,Z981⟩,Z1701,Z2377,(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3181 u58 58) u64 64),Z161,Z161⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,Z1746,Z2406⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3359,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R Z1213 u72 72),Z4105,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1900 u69 69),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3610,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R u57 Z2067 57),Z2696⟩,⟨⟨Z854,Z3786,Z854,Z854⟩,(R Z1609 u64 64),Z2306,(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 Z3242 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4057,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1796 u67 67),Z2435⟩,⟨⟨(R Z553 u44 44),Z3420,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1307,Z4121,Z1307,Z1307⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u7 Z700 7),Z3653,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,(R (R Z2143 u44 44) u58 58),(R u54 Z2754 54)⟩,⟨⟨(R Z894 u66 66),Z3837,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1626,Z2337,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3301,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),(R (R Z4073 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1833,Z2471⟩,⟨⟨Z579,Z3470,Z579,Z579⟩,⟨Z1394,Z4137,Z1394,Z1394⟩,(R u71 Z1993 71),Z2660⟩,⟨⟨Z752,Z3710,Z752,Z752⟩,Z1529,(R Z2196 u59 59),Z2806⟩,⟨⟨Z951,Z3880,Z951,Z951⟩,(R u1 Z1655 1),Z2361,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨Z451,Z3319,Z451,Z451⟩,⟨Z1174,Z4089,Z1174,Z1174⟩,Z1863,(R u57 Z2503 57)⟩,⟨⟨(R Z627 u69 69),Z3550,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1428,Z4153,Z1428,Z1428⟩,(R Z2033 u8 8),Z2680⟩,⟨⟨(R Z790 u72 72),Z3752,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1564,Z2265,Z2835⟩,⟨⟨Z990,Z4024,Z990,Z990⟩,(R Z1716 u2 2),Z2382,Z3097⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3207 u122 122) u125 125),Z187,Z187⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,Z1752,Z2412⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3376,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u57 Z1226 57),Z4109,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2606⟩,⟨⟨(R u70 Z673 70),Z3616,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,(R u57 Z2076 57),Z2700⟩,⟨⟨(R Z868 u2 2),Z3799,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1613 u64 64),(R (R Z2325 u105 105) u125 125),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u123 Z3254 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z560,Z3427,Z560,Z560⟩,⟨(R (R Z1319 u89 89) u122 122),Z4125,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2648⟩,⟨⟨(R u71 Z717 71),Z3660,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2161,(R u54 Z2760 54)⟩,⟨⟨Z898,Z3854,Z898,Z898⟩,Z1630,Z2342,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3305,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4077,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2482⟩,⟨⟨Z599,Z3498,Z599,Z599⟩,⟨Z1413,Z4141,Z1413,Z1413⟩,(R u71 Z2000 71),Z2664⟩,⟨⟨(R Z763 u8 8),Z3716,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1533,(R u123 Z2216 123),Z2812⟩,⟨⟨Z966,Z3884,Z966,Z966⟩,(R u65 Z1670 65),Z2366,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z459,Z3327,Z459,Z459⟩,⟨Z1190,Z4093,Z1190,Z1190⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨(R u6 Z635 6),Z3568,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1451,Z4157,Z1451,Z1451⟩,Z2040,Z2684⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,Z2269,Z2840⟩,⟨⟨Z999,Z4028,Z999,Z999⟩,Z1724,Z2387,(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3118 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,Z1733,Z2393⟩,⟨⟨(R Z469 u66 66),Z3337,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1198,Z4098,Z1198,Z1198⟩,Z1883,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3589,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1462,Z4162,Z1462,Z1462⟩,Z2049,Z2689⟩,⟨⟨(R u1 Z811 1),Z3767,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1585 u91 91),Z2274,Z2847⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1054 u69 69),Z4050,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1769 u3 3),Z2419⟩,⟨⟨Z528,Z3385,Z528,Z528⟩,⟨Z1281,Z4114,Z1281,Z1281⟩,(R u6 Z1923 6),(R Z2619 u59 59)⟩,⟨⟨Z682,Z3633,Z682,Z682⟩,Z1494,Z2117,Z2726⟩,⟨⟨Z878,Z3824,Z878,Z878⟩,Z1618,Z2330,Z2893⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3291,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),(R (R Z4066 u27 27) u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1823 u44 44),Z2463⟩,⟨⟨Z569,Z3439,Z569,Z569⟩,⟨Z1387,Z4130,Z1387,Z1387⟩,(R u7 Z1974 7),Z2653⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,Z2170,(R u54 Z2766 54)⟩,⟨⟨Z925,Z3873,Z925,Z925⟩,Z1637,Z2351,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z433,Z3310,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4082,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1848,Z2487⟩,⟨⟨Z612,Z3510,Z612,Z612⟩,⟨Z1418,Z4146,Z1418,Z1418⟩,Z2011,Z2673⟩,⟨⟨Z777,Z3724,Z777,Z777⟩,Z1543,Z2257,Z2820⟩,⟨⟨Z978,(R (R Z4017 u27 27) u91 91),Z978,Z978⟩,Z1695,Z2372,(R u123 Z3083 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3129,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z4038,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1743 u66 66),Z2399⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨Z1207,Z4102,Z1207,Z1207⟩,Z1890,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u6 Z653 6),Z3596,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1478 u125 125),Z4166,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2060 u72 72),Z2693⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3780,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1595,Z2297,Z2857⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3235 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4054,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1777,Z2430⟩,⟨⟨Z538,Z3412,Z538,Z538⟩,⟨(R Z1294 u58 58),Z4118,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),(R u123 Z2629 123)⟩,⟨⟨(R u7 Z694 7),Z3645,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1500,(R (R Z2140 u44 44) u58 58),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z886,Z3830,Z886,Z886⟩,Z1622,Z2334,Z2904⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3298,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),(R (R Z4070 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,Z2467⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,⟨Z1391,Z4134,Z1391,Z1391⟩,Z1979,Z2657⟩,⟨⟨Z735,Z3696,Z735,Z735⟩,Z1525,(R (R Z2193 u44 44) u59 59),(R u54 Z2771 54)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3877,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u1 Z1647 1),Z2358,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3315,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1168,Z4086,Z1168,Z1168⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3521,Z619,Z619⟩,⟨(R Z1422 u91 91),Z4150,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2023,Z2677⟩,⟨⟨(R Z786 u72 72),Z3739,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1555 u27 27),Z2262,Z2829⟩,⟨⟨Z984,Z4021,Z984,Z984⟩,Z1704,Z2378,(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3200,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,Z1748,Z2409⟩,⟨⟨Z501,Z3372,Z501,Z501⟩,⟨(R Z1214 u72 72),Z4106,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨(R u70 Z667 70),Z3613,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1482,(R u57 Z2070 57),Z2697⟩,⟨⟨Z856,Z3787,Z856,Z856⟩,(R Z1610 u64 64),Z2311,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 Z3243 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),Z4058,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1797 u67 67),Z2437⟩,⟨⟨Z554,Z3422,Z554,Z554⟩,⟨Z1312,Z4122,Z1312,Z1312⟩,(R u70 Z1949 70),(R u123 Z2640 123)⟩,⟨⟨(R u7 Z701 7),Z3654,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1510,Z2154,(R u54 Z2755 54)⟩,⟨⟨(R Z895 u66 66),Z3839,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1627,Z2339,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3302,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),(R (R Z4074 u27 27) u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,Z2472⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,⟨Z1395,Z4138,Z1395,Z1395⟩,(R u71 Z1994 71),Z2661⟩,⟨⟨Z755,Z3712,Z755,Z755⟩,Z1530,(R u123 Z2202 123),Z2807⟩,⟨⟨Z953,Z3881,Z953,Z953⟩,(R u1 Z1656 1),Z2362,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z453,Z3320,Z453,Z453⟩,⟨Z1178,Z4090,Z1178,Z1178⟩,Z1866,(R u57 Z2505 57)⟩,⟨⟨(R Z628 u69 69),Z3563,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1429,Z4154,Z1429,Z1429⟩,(R Z2034 u8 8),Z2681⟩,⟨⟨(R Z791 u72 72),Z3756,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1569,Z2266,Z2836⟩,⟨⟨Z992,Z4025,Z992,Z992⟩,Z1720,Z2383,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3208 u118 118) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,Z1754,Z2413⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3378,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u57 Z1234 57),Z4110,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u54 (R u6 Z1915 6) 54),Z2607⟩,⟨⟨(R u70 Z674 70),Z3619,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,(R u57 Z2078 57),(R u54 Z2704 54)⟩,⟨⟨Z872,Z3803,Z872,Z872⟩,Z1614,(R Z2326 u125 125),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u123 Z3255 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1802,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z561,Z3432,Z561,Z561⟩,⟨(R (R Z1320 u89 89) u122 122),Z4126,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2649⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,(R (R Z2164 u105 105) u122 122),(R u54 Z2761 54)⟩,⟨⟨Z902,Z3861,Z902,Z902⟩,Z1633,Z2343,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3306,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4078,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,Z2483⟩,⟨⟨(R Z601 u5 5),Z3501,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1414,Z4142,Z1414,Z1414⟩,(R u71 Z2002 71),Z2665⟩,⟨⟨Z769,Z3718,Z769,Z769⟩,Z1534,(R Z2218 u105 105),Z2813⟩,⟨⟨Z973,Z3885,Z973,Z973⟩,(R u65 Z1673 65),Z2367,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z460,Z3328,Z460,Z460⟩,⟨Z1191,Z4094,Z1191,Z1191⟩,(R Z1876 u5 5),(R u54 Z2547 54)⟩,⟨⟨(R u6 Z638 6),Z3569,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1452,Z4158,Z1452,Z1452⟩,Z2042,Z2685⟩,⟨⟨(R u1 Z802 1),Z3760,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1581 u91 91),Z2270,Z2841⟩,⟨⟨Z1000,Z4030,Z1000,Z1000⟩,Z1725,Z2388,(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3122 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1013,Z4035,Z1013,Z1013⟩,Z1736,Z2394⟩,⟨⟨(R Z472 u66 66),Z3339,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1200,Z4099,Z1200,Z1200⟩,Z1884,Z2583⟩,⟨⟨(R u6 Z648 6),Z3591,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1468,Z4163,Z1468,Z1468⟩,Z2051,Z2690⟩,⟨⟨(R u65 Z821 65),Z3775,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1586 u91 91),Z2276,Z2853⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3232 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z4051,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1773,Z2420⟩,⟨⟨Z529,Z3386,Z529,Z529⟩,⟨(R Z1291 u58 58),Z4115,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2620 u59 59)⟩,⟨⟨Z686,Z3635,Z686,Z686⟩,Z1496,Z2124,Z2742⟩,⟨⟨Z880,Z3826,Z880,Z880⟩,Z1619,Z2331,Z2895⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3292,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),(R (R Z4067 u27 27) u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1824 u44 44),Z2464⟩,⟨⟨Z570,Z3441,Z570,Z570⟩,⟨Z1388,Z4131,Z1388,Z1388⟩,(R u7 Z1976 7),Z2654⟩,⟨⟨(R u71 Z729 71),Z3684,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,Z2181,(R u54 Z2767 54)⟩,⟨⟨Z928,Z3874,Z928,Z928⟩,Z1638,Z2353,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z437,Z3311,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1849,(R u57 Z2490 57)⟩,⟨⟨Z613,Z3512,Z613,Z613⟩,⟨Z1419,Z4147,Z1419,Z1419⟩,Z2016,Z2674⟩,⟨⟨Z778,Z3733,Z778,Z778⟩,Z1544,Z2258,Z2821⟩,⟨⟨Z979,Z4018,Z979,Z979⟩,Z1696,Z2374,(R u123 Z3084 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3158,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,(R Z1744 u66 66),Z2401⟩,⟨⟨Z481,Z3353,Z481,Z481⟩,⟨(R Z1210 u72 72),Z4103,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1892,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z656,Z3602,Z656,Z656⟩,⟨(R (R Z1479 u89 89) u125 125),Z4167,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2061 u72 72),Z2694⟩,⟨⟨Z845,Z3782,Z845,Z845⟩,Z1599,Z2299,Z2858⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3236 u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4055,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1778,Z2433⟩,⟨⟨(R Z550 u44 44),Z3415,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1295 u58 58),Z4119,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u7 Z695 7),Z3651,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1502,(R (R Z2141 u44 44) u58 58),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z889,Z3833,Z889,Z889⟩,Z1623,Z2335,Z2905⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3299,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1127 7),(R (R Z4071 u27 27) u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,Z2468⟩,⟨⟨Z577,Z3456,Z577,Z577⟩,⟨Z1392,Z4135,Z1392,Z1392⟩,(R u71 Z1988 71),Z2658⟩,⟨⟨Z739,Z3707,Z739,Z739⟩,Z1526,(R (R Z2194 u44 44) u59 59),(R u54 Z2776 54)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3878,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u1 Z1650 1),Z2359,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z448,Z3317,Z448,Z448⟩,⟨Z1170,Z4087,Z1170,Z1170⟩,Z1857,(R u57 Z2499 57)⟩,⟨⟨Z622,Z3522,Z622,Z622⟩,⟨(R Z1423 u91 91),Z4151,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2025,Z2678⟩,⟨⟨(R Z787 u72 72),Z3746,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1562,Z2263,Z2833⟩,⟨⟨Z986,Z4022,Z986,Z986⟩,Z1707,Z2380,Z3095⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3205 u118 118) u122 122) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,Z1749,Z2410⟩,⟨⟨Z504,Z3373,Z504,Z504⟩,⟨(R u57 Z1223 57),Z4107,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,Z2595⟩,⟨⟨(R u70 Z668 70),Z3614,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,(R u57 Z2072 57),Z2698⟩,⟨⟨Z860,Z3789,Z860,Z860⟩,(R Z1611 u64 64),Z2317,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u123 Z3244 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4059,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1798 u67 67),Z2439⟩,⟨⟨Z556,Z3424,Z556,Z556⟩,⟨(R (R Z1317 u89 89) u122 122),Z4123,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1952 u118 118),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3656,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1511,Z2156,(R u54 Z2756 54)⟩,⟨⟨(R Z896 u66 66),Z3840,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1628,Z2340,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3303,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),(R (R Z4075 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,Z2476⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨(R Z1400 u27 27),Z4139,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z1997 71),Z2662⟩,⟨⟨Z758,Z3713,Z758,Z758⟩,Z1531,(R u123 Z2206 123),Z2808⟩,⟨⟨Z962,Z3882,Z962,Z962⟩,(R u1 Z1659 1),Z2363,(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨Z454,Z3321,Z454,Z454⟩,⟨Z1181,Z4091,Z1181,Z1181⟩,Z1869,(R u57 Z2506 57)⟩,⟨⟨(R Z630 u69 69),Z3564,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1431,Z4155,Z1431,Z1431⟩,(R Z2035 u8 8),Z2682⟩,⟨⟨Z792,Z3757,Z792,Z792⟩,Z1570,Z2267,Z2838⟩,⟨⟨Z994,Z4026,Z994,Z994⟩,Z1721,Z2385,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z3209 u118 118) u122 122) u125 125),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1048,Z4047,Z1048,Z1048⟩,Z1760,Z2415⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3380,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u57 Z1235 57),Z4111,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3620,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,(R u57 Z2080 57),(R u54 Z2706 54)⟩,⟨⟨Z873,Z3816,Z873,Z873⟩,Z1615,(R (R Z2327 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u123 Z3256 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),(R (R Z4063 u27 27) u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1805,(R Z2459 u64 64)⟩,⟨⟨Z565,Z3433,Z565,Z565⟩,⟨(R Z1321 u122 122),Z4127,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),Z2650⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,(R (R Z2166 u105 105) u122 122),(R u54 Z2762 54)⟩,⟨⟨Z905,Z3865,Z905,Z905⟩,Z1634,Z2345,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z421,Z3307,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1843,Z2484⟩,⟨⟨(R Z602 u5 5),Z3505,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1415,Z4143,Z1415,Z1415⟩,(R u71 Z2003 71),Z2666⟩,⟨⟨Z771,Z3719,Z771,Z771⟩,Z1536,Z2250,Z2814⟩,⟨⟨Z975,Z3886,Z975,Z975⟩,(R u65 Z1679 65),Z2368,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z463,Z3331,Z463,Z463⟩,⟨Z1193,Z4095,Z1193,Z1193⟩,Z1879,(R u54 Z2548 54)⟩,⟨⟨(R u6 Z641 6),Z3570,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1453,Z4159,Z1453,Z1453⟩,Z2043,Z2686⟩,⟨⟨(R u1 Z804 1),Z3762,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1582 u91 91),Z2271,Z2844⟩,⟨⟨Z1001,Z4031,Z1001,Z1001⟩,Z1727,Z2389,(R u57 Z3112 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
