import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 210014640521278) (lf 548883) (lf 548883)) (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 9298167940976811278492)) (node (node (lf 30238247673875) (lf 3375413) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 119311039013063) (lf 15772442819)) (node (node (lf 1286173) (lf 3490145) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 14966989007) (lf 59930565173323)) (node (node (lf 6644080675) (lf 1523770) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 122060287959190) (lf 7449927727))) (node (node (node (lf 13691617436) (lf 3260675) (lf 13691617436) (lf 13691617436)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 125908377215173) (lf 6376054815)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740181) (lf 58829979639883) (lf 130307766132933)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 12396716465226540220488) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 119311441764553) (lf 13577312605488510992464))) (node (node (node (lf 10134659219) (lf 3326221) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 12027664488512367419458) (lf 1585320401457315872)) (node (node (lf 101715094462613) (lf 3342663) (lf 101715094462613) (lf 101715094462613)) (lf 93696104730989123407855638) (lf 1053962173398221003) (lf 108203214755541699262988326)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 5839151123) (lf 68726792429613)) (node (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779502624) (lf 8265118743802991411352) (lf 974899))) (node (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (lf 131954281685166) (lf 1035945575865450695) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3359063) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 14832738501) (lf 62129454243913)) (node (node (lf 10625756950164884652056) (lf 98966247473176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 103916399665309) (lf 120960574849172) (lf 9298240007368016167084)) (node (node (lf 10994736874783114616866) (lf 109964048269376) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 123709890977997) (lf 15638143161)))) (node (node (node (node (lf 1597603) (lf 2072817) (lf 1597603) (lf 1597603)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 53332690034767)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 128107132035269) (lf 59930162520133)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (lf 33539064487979) (lf 16040714443) (lf 13355938164155175485482)) (node (node (lf 3422904355) (lf 1753174) (lf 3422904355) (lf 3422904355)) (lf 4362592311) (lf 1777753) (lf 132507192090799))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 1026937276696404162) (lf 123710025195679)) (node (node (lf 963857191877664914) (lf 3350935) (lf 963857191877664914) (lf 963857191877664914)) (lf 101716973625493) (lf 113813212455107) (lf 1062977070778040516)) (node (node (lf 2214846491) (lf 3441009) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 123709085556937) (lf 62129722712165)) (node (node (lf 1315106069726666786) (lf 125356405981236) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 105015911309487) (lf 123709622509721) (lf 13577312604388730732592))) (node (node (node (lf 12013723795) (lf 3260687) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 15101321437)) (node (node (lf 101715094462601) (lf 3162443) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957911) (lf 7315497035) (lf 131407277777095)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 1531272257522516036) (lf 132507057873069)) (node (node (lf 127005875298467) (lf 138550679928886) (lf 127005875298467) (lf 127005875298467)) (lf 12953575613) (lf 1558297154224209946) (lf 1666396739890462770))) (node (node (node (lf 117108525670547) (lf 3178789) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 48933166964805) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3490135) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 1695823) (lf 128108608659657)) (node (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 48934106488855) (lf 1957999)) (node (node (lf 129204227498147) (lf 123158187999296) (lf 129204227498147) (lf 129204227498147)) (lf 6644359235) (lf 139103053766869) (lf 208915598770236)))) (node (node (node (node (lf 17717329929) (lf 1974465) (lf 17717329929) (lf 17717329929)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 6510338135)) (node (node (lf 10256777044239291965458) (lf 3473719) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 33538661834773) (lf 7969930299079227113608) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 12013838499) (lf 1884262) (lf 12013838499) (lf 12013838499)) (lf 34638576148511) (lf 53332287348809) (lf 131407411994799))) (node (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 2080595991) (lf 3391859) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 1080987069898670280) (lf 59930565189709)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 15101272277) (lf 16175194321))) (node (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446959) (lf 127008023060679) (lf 123709890961617)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841255) (lf 12249124497688531386436) (lf 1071984270166999238)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 1531272257522401300) (lf 139104127639757)) (node (node (lf 126456052375714) (lf 117660227125306) (lf 126456052375714) (lf 126456052375714)) (lf 12953575601) (lf 121510733373595) (lf 974935))) (node (node (node (lf 117110136316053) (lf 3195179) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 44535120437257) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3440987) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 7449747535) (lf 16175145189)) (node (node (lf 864779649745649816) (lf 123155503644696) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100905971885) (lf 103367511405016791359471638) (lf 7584211047)) (node (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (lf 15235326147) (lf 123709890928845) (lf 16980484285)))) (node (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 6376087639)) (node (node (lf 100615985504407) (lf 3359035) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 8560262142083443753096) (lf 128108474425509)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 15235080355) (lf 100067638165556) (lf 15235080355) (lf 15235080355)) (lf 4228309039) (lf 53332287332377) (lf 1080995317645164718))) (node (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 1008928926440472734)) (node (node (lf 84628054252200188107210772) (lf 3342661) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638441930775) (lf 129207314800843) (lf 61029808365607)) (node (node (lf 6375596055) (lf 3539315) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 5704933443) (lf 62129722662957)) (node (node (lf 125356406571173) (lf 116560447045686) (lf 125356406571173) (lf 125356406571173)) (lf 35738356260897) (lf 14564368537) (lf 16175145137))) (node (node (node (lf 46732801155093) (lf 3277079) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 127008023109831) (lf 123709890896033)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530086) (lf 15906480331) (lf 1071983720075411622)) (node (node (lf 53328528777241) (lf 3473791) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187765) (lf 121510330671253) (lf 132507057823917)) (node (node (lf 58827831877675) (lf 126456320278586) (lf 58827831877675) (lf 58827831877675)) (lf 12953559201) (lf 999920078253801626) (lf 7986667575))) (node (node (node (lf 954862087250813074) (lf 3211569) (lf 954862087250813074) (lf 954862087250813074)) (lf 92484965266054652776169490) (lf 114912455614661) (lf 15369789603)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (lf 12416639129) (lf 7449731143) (lf 1080992019110461640)) (node (node (lf 1008911880453062808) (lf 131951596797976) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9298023808194401697948) (lf 122610110881943) (lf 7584210991)) (node (node (lf 1053944579064430763) (lf 119860189937736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1017924579749298371) (lf 139103053717661) (lf 7986733119))))) (node (node (node (node (node (lf 141841429446674) (lf 210014103650366) (lf 141841429446674) (lf 141841429446674)) (node (lf 3020251173) (lf 131954818023496) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 9298167940976408625308)) (node (node (lf 30238650343447) (lf 3391797) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 128107668906183) (lf 15772442787)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (lf 864792845495992472) (lf 16040730831) (lf 61030076801099)) (node (node (lf 2886000675) (lf 1572928) (lf 2886000675) (lf 2886000675)) (lf 35738356244535) (lf 118761685827734) (lf 110620845065368920025317422))) (node (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 138552827412566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 105784551419033653416149022)) (node (node (lf 118209782145171) (lf 3309885) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995733) (lf 58829979607107) (lf 130307766132901)) (node (node (lf 14832607389) (lf 3309935) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 132505178595533) (lf 1062978719843958954)) (node (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 14564384981) (lf 13577312605488510992432))) (node (node (node (lf 10403094675) (lf 3162383) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (lf 12027736546106405347394) (lf 1585320401457250336)) (node (node (lf 119307280507029) (lf 3375433) (lf 119307280507029) (lf 119307280507029)) (lf 93696104703966975552176150) (lf 1679437) (lf 108203214782563297027211302)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 6107586627) (lf 110016382146554406048989228)) (node (node (lf 1324114368627269666) (lf 126456051843126) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11806208975238511067168) (lf 1794139) (lf 811091))) (node (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (lf 131954281685164) (lf 1035945575865442498) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3408215) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 15906480325) (lf 62129454227529)) (node (node (lf 88521357631641) (lf 100065759117336) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021045) (lf 990910679573102740) (lf 8855504637150434525356)) (node (node (lf 102816082665643) (lf 116561118134336) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 139103322218715) (lf 15571026104)))) (node (node (node (node (lf 13020446866) (lf 2072801) (lf 13020446866) (lf 13020446866)) (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (lf 11953868503918762827842) (lf 6510338139)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 128107668906181) (lf 13134568226422340206660)) (node (node (lf 4093911069) (lf 3457381) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 14966972615) (lf 131407546245347)) (node (node (lf 6644129827) (lf 1785946) (lf 6644129827) (lf 6644129827)) (lf 4362592303) (lf 53332287348821) (lf 132507192058063))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 1026937276964839618) (lf 123710025162959)) (node (node (lf 963870386017198226) (lf 3375425) (lf 963870386017198226) (lf 963870386017198226)) (lf 103915996881045) (lf 120410416455883) (lf 1062977070778040484)) (node (node (lf 2214846487) (lf 3457393) (lf 2214846487) (lf 2214846487)) (lf 7010609527555859234970) (lf 132505178579145) (lf 68727060930667)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 14564384969) (lf 16175194349))) (node (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 138554169589866) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 15101321433)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091751) (lf 5436448837) (lf 131407277777063)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 1531272257522515988) (lf 139104127639781)) (node (node (lf 127005875364007) (lf 105565599039546) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389105) (lf 1558295504352788506) (lf 1859763))) (node (node (node (lf 117110136283283) (lf 3227941) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 57729796874311) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3539287) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 5436465227) (lf 16175145191)) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 52232641470535) (lf 62129856929895)) (node (node (lf 129205167038635) (lf 125357211287616) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 121510733455517) (lf 25502392380)))) (node (node (node (node (lf 1245321) (lf 1843393) (lf 1245321) (lf 1245321)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 87421443301523) (lf 3506487) (lf 87421443301523) (lf 87421443301523)) (lf 33538661720085) (lf 8560226109437932765320) (lf 13134568226422339960868)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 1712209) (lf 130307900137643)) (node (node (lf 15235063971) (lf 1917034) (lf 15235063971) (lf 15235063971)) (lf 4228341815) (lf 53332287348761) (lf 1080995317913796814))) (node (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 1008928926708973774)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 129207314784459) (lf 1892455)) (node (node (lf 4228112411) (lf 3424627) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 1080987069898653896) (lf 59930565189677)) (node (node (lf 98967590576290) (lf 102266795671606) (lf 98967590576290) (lf 98967590576290)) (lf 864796144030826654) (lf 123709622493337) (lf 16175177961))) (node (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446957) (lf 118211393151171) (lf 15101305049)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841239) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 121510599237829) (lf 139104127639725)) (node (node (lf 126456052433063) (lf 119859250413626) (lf 126456052433063) (lf 126456052433063)) (lf 12953575585) (lf 122610245001371) (lf 974903))) (node (node (node (lf 117110136348821) (lf 3244331) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 99135754527527676485877828) (lf 15504023779)) (node (node (lf 102815008776339) (lf 3490139) (lf 102815008776339) (lf 102815008776339)) (lf 12416639157) (lf 5302214727) (lf 132506789388489)) (node (node (lf 1008894837821505688) (lf 125354526933016) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100905971869) (lf 103367511432038939215052822) (lf 62129856897103)) (node (node (lf 129205167022243) (lf 138551351017536) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 139103322218709) (lf 16980353213)))) (node (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 1663051) (lf 130307497681093)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 62128917192781) (lf 129207851638955)) (node (node (lf 12013887651) (lf 102266661453876) (lf 12013887651) (lf 12013887651)) (lf 4228309023) (lf 48933972287513) (lf 1974385))) (node (node (node (lf 3422740499) (lf 3244301) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 47834057990211) (lf 1843297)) (node (node (lf 84628054252200188107194376) (lf 3162439) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638307680295) (lf 129207314768067) (lf 56631493189671)) (node (node (lf 6375858207) (lf 3252619) (lf 6375858207) (lf 6375858207)) (lf 35738222026797) (lf 5704933395) (lf 68727060930637)) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (lf 35738356162593) (lf 15101272265) (lf 8892402629997261095088))) (node (node (node (lf 46732801187861) (lf 3424537) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 963883583378350274) (lf 15101304993)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530070) (lf 14027432133) (lf 1908841)) (node (node (lf 53330676293661) (lf 3506559) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 120960776315076) (lf 139104127590605)) (node (node (lf 58827831894059) (lf 128655343566906) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 120960977551514) (lf 1908953))) (node (node (node (lf 954862087519248530) (lf 3260721) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282405043) (lf 119310502125765) (lf 15772475619)) (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 7449862223) (lf 1925227)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 119311441649815) (lf 7449960551)) (node (node (lf 1053944578930204834) (lf 123158724870216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 9298167940976811344076) (lf 7449862207))))) (node (node (node (node (node (lf 1335443) (lf 1720439936224313406) (lf 1335443) (lf 1335443)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 1826911)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 128106595147913) (lf 8634112179769926238370)) (node (node (lf 1946378261) (lf 3375461) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 3422871587) (lf 1638472) (lf 3422871587) (lf 3422871587)) (lf 4362592315) (lf 999917878962077846) (lf 132507192090855))) (node (node (node (lf 148439304618014) (lf 3350935) (lf 148439304618014) (lf 148439304618014)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (lf 954875284611965122) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 3162431) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447589) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 8117414157133615939732) (lf 3375473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 123709085573321) (lf 1071985919098699946)) (node (node (lf 55528894341157) (lf 119858847760436) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 119311441764505) (lf 13577312605488510795824))) (node (node (node (lf 12013707411) (lf 3211535) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 12027736550504854511682) (lf 12986944728738332016672)) (node (node (lf 101715631349911) (lf 3408201) (lf 101715631349911) (lf 101715631349911)) (lf 93696104730989123407757334) (lf 5436448843) (lf 128108608643271)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 6107586579) (lf 132507057873125)) (node (node (lf 100617059360931) (lf 128655075131446) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 1558297154224275530) (lf 811059))) (node (node (node (lf 117108257235091) (lf 3490077) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 1646665) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558581) (lf 15906611405) (lf 132506789404901)) (node (node (lf 106113677910173) (lf 102264782405656) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 1761367) (lf 9298240007368015970476)) (node (node (lf 129204361732267) (lf 117660629778496) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 123709890977949) (lf 2072701)))) (node (node (node (node (lf 1122313) (lf 2072769) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 11953940561512800755778) (lf 53332690034719)) (node (node (lf 10256632915856673923090) (lf 3408183) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 6863008549520194945170) (lf 128106595131529) (lf 13134568226422340206628)) (node (node (lf 4093878293) (lf 3539301) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 16040714439) (lf 131407546245323)) (node (node (lf 11208532131) (lf 1835104) (lf 11208532131) (lf 11208532131)) (lf 4362592287) (lf 48934106603593) (lf 132507192058031))) (node (node (node (lf 13825851550) (lf 3514795) (lf 13825851550) (lf 13825851550)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (lf 1026937276964864197) (lf 123710025162911)) (node (node (lf 963870386419859607) (lf 3408193) (lf 963870386419859607) (lf 963870386419859607)) (lf 846777897163571364) (lf 129206509478091) (lf 1044961022799544484)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 1080978823360118984) (lf 62129722712109)) (node (node (lf 125905692565667) (lf 128654940913716) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299327662) (lf 119311441666201) (lf 16175194345))) (node (node (node (lf 801725406134829203) (lf 3326223) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 15101321425)) (node (node (lf 101715094446217) (lf 3244363) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091735) (lf 7315529805) (lf 128108608413863)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 12544182333624451366932) (lf 130307900350669)) (node (node (lf 100067236438178) (lf 109963645616186) (lf 100067236438178) (lf 100067236438178)) (lf 12953575609) (lf 122610379350219) (lf 1851570))) (node (node (node (lf 99516339658901) (lf 3227943) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 48933703852101) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3359067) (lf 102814874558611) (lf 102814874558611)) (lf 1405158271937331224) (lf 5436465223) (lf 132506789404873)) (node (node (lf 106113677893785) (lf 117657945423896) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 103367511432038939215151174) (lf 7584211051)) (node (node (lf 102816082649251) (lf 126456722931776) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 139103053766861) (lf 208915598770236)))) (node (node (node (node (lf 1638537) (lf 138554573062336) (lf 1638537) (lf 1638537)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 6510338127)) (node (node (lf 100615582834835) (lf 3522871) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 8560262138234951729288) (lf 130307766132963)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 53331750412361) (lf 131407411962059)) (node (node (lf 11476983971) (lf 1966192) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 48934106505241) (lf 1080995317913796782))) (node (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 128657893703776) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 1008928926708973726)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 120410416439491) (lf 61029942616135)) (node (node (lf 6375596059) (lf 3473779) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 5839167571) (lf 68727060930661)) (node (node (lf 125355869642914) (lf 105565330604086) (lf 125355869642914) (lf 125355869642914)) (lf 860289795624386718) (lf 14564368585) (lf 16175177937))) (node (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (lf 1369129474381430828) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 13758980293) (lf 1044962122311188646)) (node (node (lf 53328528793625) (lf 3408255) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 121510599237781) (lf 139104396091621)) (node (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 12953559225) (lf 122060556427466) (lf 7986798679))) (node (node (node (lf 810733705035423890) (lf 3309867) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840803) (lf 99135164195684672269221896) (lf 15772459235)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 7449731147) (lf 15638241481)) (node (node (lf 1008911880453079196) (lf 126454038577176) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7084401006900703232156) (lf 103367511432038389123694614) (lf 62129856897071)) (node (node (lf 837765199746654370) (lf 116561655005256) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235342531) (lf 123709890928797) (lf 139104060407996)))) (node (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 6376087583)) (node (node (lf 118209782161559) (lf 3440955) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608667668) (lf 43435877294147) (lf 130307497681061)) (node (node (lf 14832378013) (lf 3457387) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 62128917192777) (lf 1071986469458690250)) (node (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (lf 96111964126363120197550110) (lf 53332287234073) (lf 62129856946257))) (node (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 88520954929301) (lf 3211591) (lf 88520954929301) (lf 88520954929301)) (lf 30239992635415) (lf 981897982156300482) (lf 108203214782563847118798918)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 6107619411) (lf 68727060930605)) (node (node (lf 56628003266595) (lf 119858981978166) (lf 56628003266595) (lf 56628003266595)) (lf 11806208975238779568176) (lf 15101272217) (lf 974947))) (node (node (node (lf 10182836931263069331474) (lf 3162395) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 105564995961004) (lf 1035941177416278210) (lf 8302034753247350751392)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 14832771277) (lf 62129454243941)) (node (node (lf 53330676293657) (lf 3539327) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 120960776315028) (lf 139104127590573)) (node (node (lf 58827831861283) (lf 131953878499386) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 122060489179290) (lf 1908921))) (node (node (node (lf 954862087519273109) (lf 3227955) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550840499) (lf 128106595147973) (lf 15504007363)) (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526453) (lf 14027448523) (lf 61030211084387)) (node (node (lf 2617548835) (lf 1474612) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 122609976533143) (lf 7449960527)) (node (node (lf 1053944579064422562) (lf 125357748158536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734143692867) (lf 8265136760400524181660) (lf 210014640652382))))) (node (node (node (node (node (lf 1597587) (lf 1720439936224313406) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 117661971955796) (lf 3288703013) (lf 3288703013)) (lf 55531042054213) (lf 53332690034775)) (node (node (lf 47832447000599) (lf 3506485) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 119311039013061) (lf 1876069)) (node (node (lf 4093878299) (lf 3391845) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 6644097059) (lf 1736788) (lf 6644097059) (lf 6644097059)) (lf 35738356211743) (lf 122060220711062) (lf 132507192090831))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 1026932878649893058) (lf 123710025195727)) (node (node (lf 819742003801809042) (lf 3277119) (lf 819742003801809042) (lf 819742003801809042)) (lf 103916265447573) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 1302559) (lf 3408241) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 132505178595529) (lf 1941613)) (node (node (lf 1315079681447600162) (lf 123157382692916) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 106115691372703) (lf 15101272279) (lf 13577312605488242360368))) (node (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 1585320401054597152)) (node (node (lf 119307817394327) (lf 3424585) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730988573316399126) (lf 5167996997) (lf 128108608643239)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 1744981) (lf 132507057873101)) (node (node (lf 127005338427555) (lf 131953610063926) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421857) (lf 1558297154224275482) (lf 679987))) (node (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 44535120453701) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3473751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 8707854109071898132676) (lf 15638257893)) (node (node (lf 123705863954589) (lf 105563317338136) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 52232775720983) (lf 9298240007367613317292)) (node (node (lf 102815948431523) (lf 119859653066816) (lf 102815948431523) (lf 102815948431523)) (lf 5570617411) (lf 121510733455565) (lf 25502392428)))) (node (node (node (node (lf 17716936713) (lf 1974497) (lf 17716936713) (lf 17716936713)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 11953940565911115702338) (lf 53332690001999)) (node (node (lf 10256777031044749778962) (lf 3424567) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1482805) (lf 8560262142083443769540) (lf 13134550210374361710628)) (node (node (lf 10478020867438799962132) (lf 3359079) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584834534455804051498) (lf 16040845519) (lf 131407546245291)) (node (node (lf 11476967587) (lf 1867876) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 48934106603545) (lf 131407411994831))) (node (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 122610245099727)) (node (node (lf 963870386419851410) (lf 3440961) (lf 963870386419851410) (lf 963870386419851410)) (lf 846777897163571348) (lf 120410282221763) (lf 1062975421309026468)) (node (node (lf 6375612447) (lf 3359091) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 1080987069898670284) (lf 68726792478821)) (node (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299327646) (lf 14564384921) (lf 132507192074417))) (node (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 127007486189767) (lf 15101321377)) (node (node (lf 119309428007061) (lf 3391821) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 7315497029) (lf 127008828350631)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 1531270608053633044) (lf 130307900350637)) (node (node (lf 126455515504802) (lf 116560715481146) (lf 126455515504802) (lf 126455515504802)) (lf 106115691323553) (lf 122610379350171) (lf 974951))) (node (node (node (lf 117108525703317) (lf 3162411) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 57729796874309) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3391835) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 6376005711) (lf 15638257865)) (node (node (lf 123705863938201) (lf 119856968712216) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 103367511432038939215151126) (lf 62129856929839)) (node (node (lf 129204361715875) (lf 128655746220096) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 139103053766813) (lf 16980484317)))) (node (node (node (node (lf 630813) (lf 3162371) (lf 630813) (lf 630813)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 6510338079)) (node (node (lf 118207768879251) (lf 3178809) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782356) (lf 8560262142083443769480) (lf 128108474425541)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 62128917192783) (lf 131407411962027)) (node (node (lf 12013854883) (lf 2064508) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 53332287332425) (lf 1080995317913600174))) (node (node (node (lf 5570207763) (lf 3178765) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 131956428636256) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 1008928926708908190)) (node (node (lf 84628054144109948558278664) (lf 3227973) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1499191) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 4228112407) (lf 3506547) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 6107603027) (lf 62129722662989)) (node (node (lf 125356406513826) (lf 109963377180726) (lf 125356406513826) (lf 125356406513826)) (lf 1581121) (lf 119311307448473) (lf 16175145169))) (node (node (node (lf 46731190542357) (lf 3227927) (lf 46731190542357) (lf 46731190542357)) (lf 1369155862660497452) (lf 127008023044291) (lf 15101305041)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 3441023) (lf 53330676293663) (lf 53330676293663)) (lf 95507501207548606221221916) (lf 119311307415701) (lf 132507057823949)) (node (node (lf 32438747504683) (lf 125356808634426) (lf 32438747504683) (lf 32438747504683)) (lf 12953559217) (lf 122060556427418) (lf 7986798647))) (node (node (node (lf 954848893111279762) (lf 3178801) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840787) (lf 99135754527527676485861384) (lf 15369789635)) (node (node (lf 120409073901723) (lf 3342687) (lf 120409073901723) (lf 120409073901723)) (lf 12953526455) (lf 6375989319) (lf 16175145161)) (node (node (lf 1008911880453079192) (lf 128653061865496) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9298023808194401697964) (lf 122610110881991) (lf 7584211023)) (node (node (lf 1053937981860438178) (lf 117661166649416) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235375299) (lf 139103053717709) (lf 7986864223)))) (node (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 128657222615126) (lf 15906218149) (lf 15906218149)) (lf 125907840344261) (lf 6376054863)) (node (node (lf 100615985488019) (lf 3522875) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740197) (lf 58829979623499) (lf 125909316706469)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 12396644407632502292552) (lf 1071986469458690218)) (node (node (lf 8338730055520019054755) (lf 109963242962996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405495) (lf 123709622509781) (lf 62129454063665))) (node (node (node (lf 3422773267) (lf 3293453) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 1585320401457315920)) (node (node (lf 84122774184073) (lf 3227975) (lf 84122774184073) (lf 84122774184073)) (lf 93696104730989123407855654) (lf 1053955576194228418) (lf 108203214782563847118798886)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 5839151171) (lf 68726792429645)) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568160) (lf 14564270233) (lf 974931))) (node (node (node (lf 10182981046451145187346) (lf 3195163) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 131953275027628) (lf 1035945575462789314) (lf 1859683)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 15906513101) (lf 57731273498697)) (node (node (lf 10625612834976808796184) (lf 1245208) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 103916399665325) (lf 118761551593620) (lf 9298240007368016167116)) (node (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 123709890978005) (lf 1777849))) (node (node (node (lf 1237015) (lf 3277107) (lf 1237015) (lf 1237015)) (lf 12148170915) (lf 110514274869385) (lf 15504007331)) (node (node (lf 981886983818403986) (lf 3473761) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416622745) (lf 14027448519) (lf 61030211084363)) (node (node (lf 2885984291) (lf 1490998) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 122060287959238) (lf 7449927759)) (node (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 9298167940976811344028) (lf 210014640652350))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31065c187ea987f2e0c3fe4c3d8c8230ee3f58c39962223ea61bc2f901b130d63b58c338cd21af257fc07f15fd30c61338294985f03742e34c2d80fe160a615c06b056530a604e8b9a984f301c3e64c258e2e0cd2611c7270d15308657388d6983f114437785ab092d30762d587e29837166460cc15d0c81305e02c8298982b165c609c51d0c7d30461c48b7d181f0afc606c957111f24f44474c0b92ae244e49e89129813256c5808548912723a44818892980f00140038684980b238c4a38930980723ec3204c018faa14d421c84070ada2a8c2a44bff96e62fca470c7d911c12ff617f80da91c3021c2b7483191ae1f64043883111c215ba5fdc4070a912fe629a854897ef1db43fe4bf5885e124a5f9c5350a952fc60e486d897df072436a4b6382ba2d8a5f6c4bf0ba92fae25f85dc916325741df882f905e22c25f4c4bf0bb52f9e21c8be58ef61af25f1c6110ff92f8613782c094b329644844bdf85e609ec1564bdd8a3a1e825edc77b0d7d1016202868a97b314fc40b4bd787060b025eac72f0fd12f4e29c853b14f12f46331873108121a2a5e7c04f05612f3613787c8953f0cdc156481b9282206a40ec81d08022a7a543ca8700492f2e13382c097931c2438384c909492c6e02c8b1a978f06ec35f4837906e00625e2c53515fb01642a54a5d880e1a2a41cca5d1071206657e868a902f206440b4bc3887215b2491c059052d1e0e0128783109623d44914bc183b207742e385c501be038c251849f14f12efe1c28802919324fc464437987de1354215437786f2006c1bb4bbd831a0b3c1584bbb8fd6250c418895114dd0dbe02480a686db0dbc1b64bb989be136c3544bb78f1a071c3694b9788b22e5a5dac4e108492ece22b8bb10da2161c3c6878b014a00b25d8c00908ae1b445d7c6d50f1a07325d6cbab13f6169c4fb4bab8b5616ec50c4ba989c210aa5d3c995130a1b8c4c74ba594361b7450e4ba38ce61ab25d0c991173f1b7c4c24a998bde2a625cec44f0da12e6e2d285829733087c0104b978f161b425cac7270d512e4e32780d897230e4c59e4b8f843a00825c6c3890ffd2e2e33d86d0971324143b8883112a2201a5c3c1bb05b92e163f38b8395ee250a5c0c83112a22cf25bfc61116fb1f4c5bdc38910012de63088b3d16ef2bbc2b64b75927a23925b9caa30ad92dc64a988e096df2a743fe4b6d95ce24125b5c15301b1229e012839d109224844534b6988721af25b3c6750f992d9607c804c966313bc59848f784fa0d64156484d91ee2096012882510992d8e28e864496c31f2c38f4b5f81f21772414c8290aa1236646c894711f52d761f6845c96b71f3c3bf87fc96b30bcc3f14b5781f20cd25aac75700412d4e57b890496a3053c5a7c24707612d365a387ea96972bf45724b4988421aa25a3ca5911092d1652c88da96871dc45a0c6610d792cfe33086c0963f0e7c58f4b3d8c221f444004b3b88a21b4259cc7fd166f2bdc47c4b35848e00b2414c8db0c8e20a447e482d91be1fac416894c953b2a744a84b33910622b2598c4f10ff9220e4a38882965f18942c04b2d95ee1ffa483c947120d2cae3bd86c29117222c4a988aa90bb24fc42e4b29866e0efa593c80109f61ffa422c02501ce211442fc94110bd2c9625d85da964715b427c87fc96430d8c1974b1f85060b6a58ec42300412c6e29a854c963309ec17982da962f0cfc3f54b158c5e12e42ee4b138eba0082588c9471289209e41389450fd52c3e2d187e294eb29d44404b0d8c0a1602585c27b05de0b6a584c6310b0d2c1e3b486d2960b12ec2ee4b038bbe175a444c82f11110db61b68020960320b446f4aff885e160a57ec54d1217242c49688dc95f7237c443c903110d2be64a388d895ef254c4a84af58f960ab2436c93b10d92266418889895e711445764af1885e2bb2577c8e5127a255a222c025088a211c45fc93b117d2bb62d0858295d709ec17982dc95d309a41a1829495cf254c4874ae5880e1a3a571c6610d192b86091860109ae13943914adf8e761cf400c4add86d2008256dc5a30b012b6611381de95af1ab435584e30eb2008256ac6ad0d56138c2124ad38a1a2b12568c50d00592b3e0f98724959b198c39487069597198c39787049593198c3978a6b0e0a2b1e4a1891792a6245a562c24b00592b0e26c85da95830c7c2eb4abf81ee00b255ec1e306612aee33c87cc9573022c0448ab4956f0afc35f8891122b24b448a4ab5837e070452fca5f00052ace027854a956305e40a84aaf82460cba556c32f1557053c2eb4aa981f2175a553c507005920ae415890a954b021c1604aa3953a2382550c67b0f992a7e40d8002953b20c446b4a9b83661aba53bc003034a29da54cc5ed00412a5e1b38a72952b0d9c549c36500412a461448a8f8516002a546c71f0e4a0884545c4d900412a262598020950f2114542c019103a20e2541c76b0d7d205e40b800295031a0425d872294ff1a0453ec683001529ee02d8a79800629de00c8817127e20da53ac953111529ce3a98751004129c613e8359065d29be3e983930ffd29b639a8a6b869a1fa2534c4510afd299e20389fa94cb1f5435e4a63888e298625a83f894bf009440d89411089297640e8a5b908a009252cc8291291295e1f883ef0e39295604e858294a7106c2af4a5180e2157a527c1130041) (q (ReplayFast.packedGroup 6 0x1cd451e4d7581f6176a6b9c5930c8135c64b78087137935be6b586010ab535b620d800a9ad7157c090855a99cf028c16d4c0184be086c107871e97670fbc20b8b2a9283001414089409763314c3f3873513512d0e00e80fa96571c7449787669243063c490495392c20be44cc49478cea1c7c355819b12412506035893f85620abc49ec21d036924ee2da89398dde1f8a23fc5b70fc602746738aed01ae11fc2af4937850a0a1c005493589760fe2499c5b512631bd43f1492f8e3a08543924921842206ca481c67d176523d633e8bb091e7163460048ef8dba2d0a454c7cf165500664548018800722a4001402591ea009241ec9211079208e490882290432484410487b924221ea420c93b1081207e49d881e90d724ec43548579276215a428c93b10a1232e4a088ca90e3250443848a5927e2292437c93f10dd219649e886491db251c49844d1928e1342474c94711dd226e4a3889a9097254c42548b392a623b244fc8b3113d043e481810e919f240c479487f920623a23e4c9390f9121f649b87c890cb24cc3e4484b925e1f22424c9350f91134646784d084f321fc13c484190fa09e2087c865021d00964258024907b212401240199082006241dc83b0031208e41e80188007208c00148219042000a40fc81f000535a62728020959f1a0c5674c698fae31a2654c6dd195124ae3e8892a9a231f546884c6d8fb231b2608c7d31821316633e8c5896db19845b64cf18f8233c2613c04b184d32563708c949a871f4c6a14d4f8cea353a679c7d919e5359e3e88be296871f3c5a14bbd850a2ef2595c6691655341e36e8d0699f70a1467d4b2184fa2c825dbc67f176d359637a8c1c9ac70bf447b4ad984022b62664c4d5199135860ae82eb077d357e09186031abb007c1bf4d5b897217526acc4b90e45355e25c867b0f1e1c726aac4b90a2124b659b8644923b24b448e4d538e26176a442c93d1109354630c8a089233251c48c4d4f8e9a1c7426a86a89a9b05241974d4b8e8e1d240104d4983d60cb241cc7770ef220e43f348439086009241ccd431a8a20e26a3c21503ed30ce21c8c329a8b0d543f54235846e08d415f4d4387362b7e30b8800907320e456f4d41831e0cb241fc01911ea20fa69fc6190a7a15b269ec7c30d15312e39587e8925714746258be291ff24ac49688fe9a1b34343d04d3b97ee34e65c18c5e9a6f1984506481b9036000a5b0cb61065922de49d88b69a6b1f1c47048e5927a23942b74d338e522842698c043022601ea697c513085e125a696c197032a0cb2695c769085e1b42694c9510f45349e043896a9a4b2bbc4704d23866e25164a389450fd13486108832c9a3f1f5c0df866d0d7d34763bd87fc9a3707cc1964d198892160a649c28b1925345e224857e9a23344435e4c4987f6144c248490f9892243a68ac4b707f1344e29e8a089a231f0c2b84d0f8f4634363f48d0b9622249a684c41f0d512d5619a832d022a2a323b0c75916a91d7e3af801f0ec122ee49f88ba9a0f19843e787710d7d341613783930621340e53787ff1a030e144da4cff8fa61f444dd4cfd8fa2287267dc1c905c133e600e801b0ec50ebe0a5814f15b50eb61d78027075933de4a488fd0fd6042c3204cf5989629ba5f7c67f17dd33ce04385950ae133c63e28ca10ffd33be1d58ad299db17e42fb80208c1f183c32284ed0ad933ae00e801f06e9339e17c809d19ce0364674c4850b05339e08c817502861602672c14f0761338e28e876b0dc21cac3d04ce18b162fe266fc2b1055a047c03b4cdd93b60cfc4f7493192621f2255bc669156d336e203898499b3165c29b8bfa99af1bc43584cd5822a0082669c26904ce26ca668c05912bd333e0a58586999b001c0048c8a999719843318a42980b1f645e6cbcd180a2382421c93f108533261f784be96db1af45b6868a998f1f24602856c998b168c2ae4859804a0234424892110b1330e134829499831524485868e99231f546484cbf84ce2a9265ec72f0fcd32ee36e868a99731cd42038cb78fce32d65a2854891b724f446d4cb38b263062658c2830f99242649e890890b724f442d4ca199422562657c389195532b638d85dc9957099c63d82e5194932a639a8b4315ce1f9a463c93d118d329e2d08a68994b252444782c0994701ac157489591662252650c9150d792fae003804717d5327e38d8334993b012c07d4c9b8ce6325a64cc00708ae029c2c34c9784f61f3264ac6610e6a297263ec94718f9324e023832e992315b435e8c8f922a239a646c3f519170a343e64c898b3a1902643c6dd0f9e2d0c6058800982716446094c8598161ff2641c7710d79320613e8b6698ff1b9c3694c7d928a1f9a63dc34d0fd531e64ac87a718ef24b44954c758b2210e4639c51d08e5237e14087cc910f237c443829698e30e143ff4c6f8ee210e45bb87fc98db021c17488e10712224c1604c6b8cc61a32634c2c115720afa423c8470049319e37286a898cb2cdc3204c63900230341604c6191fa191a480c9031201317e39587e698bb001c07c8bea958f2b1c3834c5b89762a0419485dc98b3106c35486c907f1315e0ae88e1189e190262ac3370fd5314e1a187ea98a31c743e5832e989f2dc447c4c4d8ee21ff2573cae71285312e3d0895192a231264a98924988f1e6438e4c4584fa0cba621c07101b5) (ReplayFast.packedGroup 6 0x1aa277dc6af1df324843914de1850e1f320afc6410c7e04ac0af851b1bc13bde1c28ef586723582779c50b0c6d3bc61428eef8d061f32776c0df0b8d3bae0a4804c9dd33b742ed4ee78292176a772c15f10cf20f44334ee383961b62770c49b0e393b7e0e282d89dbb044c02180749db71ba459d484584d20a5c188830f00aa04d44224ed98e961fd243dc26910f53b5e0ea871e840b0d143f48205061d3b561cb839514b538461378e109da70e147674ed190020e541cb87eb0fce18fc73c8345099a2a1a767c33f1d9b05741df4947928e1f32765c0b30c813b265888c529cab027416f82db050a0a1c72a800a9d8f182c762cc531d872e0c4004ec1826200e40734ebf929a24043204ebb8b4a3aea75ec6050c2238ec4c44ebb813a0b6c5cd8285050e156c1f6800a9d73168c2dc896c9d6f26e44b58ea5140d3ad6210855a9d67150401c856e9d63106c2ad4eaf90c6039a756c12d0c813aae42e88369d531bdc4ca4ea780b60a6a752c5af1c713a8e1348e69052e01540734b238a7601542a54857922a2122238c61f164502de30f8b7716b502464c1897f05ee09a473c884314b6211c44b885f10ae0bb402c8e49053615445f9853b1d222624048817f03460c4c4c780e71aca05644c2864708e202da73cc6151cf10ffe42183ff14b53a864d7877113553a7e4d6876d135d3a763768b3a87ff20dc1ff881a9d37199c332881a9d3318442684e978ef628d274aca370eda28d2749ce491d2314e429d881a9d1f0fec3564e8d8cea1aaa745c6731c0e115c56a4e89832a07d2586c88d12aa0b04400807f16193a1e3178e85874a00b243dc33910f53a0e07383109d03027473e4e7f8c5e00b273ec5ad08a2160a73dc45900590ffe29c83ff0a9137ae11a8039062108d616082351bd6023a73ccb310c7d39de47d8c149ceb101c3494e738ee227b2738c9eb1c9a1bc43b889f09cdf28fc3b68a3c9cdb101c2a84e6b9bc61902732c5ab09312cce29c866f10c921ee02c8d6116660a5a435c68303d21c7a011c38500462002268c5350add127619c8157077d095e4c481a9810e257a011c957110a39a44ae882f12aa226c1348385067239941de8311061e330c14b8023006605fc073886110c621ac40f887b104606a42008257093a1cdc28d84d09cd309a41a08e6780b60a5a732c95d105e255444d8957110a09a41c2833906220c3c14b83bd0066039c1138dd29cc719d43a786ae9cc319cc37286aa9cbf1cdc28d87a09c27257441789551136255c4428269070a0ce47094e5d820a211611888449baf141c66444eb8a6e255c4aa895b11b6219447489010a92199433386630b8e171431f840901c613ac6eb4e5b8f0a1b4272cc89f12b9395e5198771146d39562c1858108ae114c31b8027039d394e20388db0a91394629c853b102d393e60a89789c9b27ac37389ec9c9714742ce863e9c93166457e4e4799a2152a722c9951c8730544c24e4185c60be4160897e9c7f181403f8ada9c7b151440f446988d2119c31f4e3b8b4a38e604e85809c6f19bc2a188ec9c6b146431f4e3387f638c635686a9043e06ca717c09d05b538b6524851d140138ae37386f11c2a147452248bb8b1614d44ab895b11b62dd445d88649c5323642a44e27920218fa712c77116723052711c1cd0012063456a4e219c42282c2c689fa9c43162c2c889f49c3f14d46374e1d95de1ff270dcb3d1ac23866417895c9c2f10e46484e158dce1bd44ff4e13852e0c446b083bf020600cc09480e700be21444304e1187260b02707c6690ef623b4706c9550ff9382e286845a9c1323844e34e078ce61b9c3684e0588360fe2701c6730d5138061378de4917724042b688bb0c7d37fe6fc89889bfb103400188b891770fa4276854b0a92015423384cb117537ee13488ec9bf3162c4c64ded8ada15bc6f6813111da0394135881f10c137de0958039020603926fac7d1140d37ce3e88a169be31f4450d4def8fa226226f6c6610cce377a45dc40d116a22ec40b866d088537ae42b88469bd30a140e74de79b22379647689549bbb199c33286610a922fcc20380551bb9378e0af8de19046219a6efc4f31bbb110c6edc0031181376620485489baf129c40f88cc9bab282c5048607140d374e42f8a5a9ba337445128619143137463058611142d373e13782be9b9b34046ca41e583ca1c826e5c55f07da160a6e4c5010a16125a6e3c00b07ea160a6e2c1f316a9370e28d8517150d121e243848b0f753706039836b055d36fe04385729b7b271439789c09b77052407e4db9828605ca6dbc2450492067a6dac1c70db136ce0f98d4b0e3d36c66a5871c9b5f00ac2838725125e07d26d6c50b0a0e0fe26d5c97912ea338c4b44da9829a02b2298c5010a61369e2ca88e09b4b142c2314bdb8cd21f3c5ed4da39b2a34046c887cf138536861c28393136934064008d911a01367e6c889c717ee27126cec76b0e09366e0a480fa9b33332c6cbc72f0d1536564e58b7d1365364e331868a9aef35dc524872f147d36463e983931001363e319850f0c6e009c0a687990d92160a6c6c50f0f32362e01386389b131a0c31ac27f0f9918ce31a80290c65361e3d687b30e39361634087cc9b0705340544d81829a02ba6bfc67d0da135f613f87cd03260ab26bdc2af056a09fc0da4d7992fe0ba44af4d778e56))) (q (q (ReplayFast.packedGroup 6 0x1a2c7a8c82b1e9f252c3f3490f8ee21b7439a82330456341c48787a29e9b0d0c57dc29715f6152a7a5c145014d3d2633e8f478cfe002a7a2c55d0abe048c58e4f439b822b72541c66915053d0635186a509cd2d6e30d8b5a9e6f160c2858b5c9d8b14345ae4c678846319a43ac61914350d0629b85c683c3010403a402584d23c5c79b8343132a3d041a08ec510ee16f42d388011e4e1ffc593895f131218843b68059004a314c43a89491286221444c829b03c20c3a762c5b1130d0d061a182691d8a21dc4008f270ffe2c9c3b4876d0ee2264c4c88f431292250c4428899061e0c4409a883d004a296c431887503c22ba414d834105c60154073853710ca3a6c047898e9d8b0d0c1348ec51d92255479387ff164e1da43b68771132626447a189491286221444c830f062204d441e802510a621d40f08ae9053600cc082805f05d63cfa0f0c17f040607827a1c67b06861fa43938735131e1b9c4a34f41870a3cfe40989829e7b2cb44a14f3b8e6a1e8279cc9431166171244fc89f129d3cde78b8f359016265a580cb0110f93cce331886492470bac4914f318a6a261a797c47d1e5b0fb4213484d8bbe1572311c84d0c453c4e4898b750b2a3c4a795c7fd17ee1dc45214307860e1ffa794c82b10913c9e1ca8f258ef21ffa589c75b16253c8e331884a9e431db43ff4ea78cd223b246ac01911a90d0613483411d4d3c7e394868a9db719cc76d4f1d896614b278dc9ed194e279278cc0590a993c5e011897c9e2b1644789c4390d7a1f0c2b64f118dd61f8a787cebd1dbe20dc786c73b0fcd3b7e1a387ea9d9b0a1476f440f881e22dc41d4ecb91fa33dc71a88369d7b0d1439e87e89d472dd446d84d101662fca740c95712b6236c5ba890117e63b2c2684e558b5a38e2720c7390f4538de1f78e1389aa109a655cedd0ac121b61c28ecc90cf10e4239418b831611ca218c43109391ea60ad8640846316942ae41c38bd21572011c023131905864338160812316fc498402384d2008c3f283430386261c62989491286253446d885b110a2dd444c8af7120202447638311061e200459e8b270ffe04d411886051312296c42f8ea30f5226544088983011a0b944af8ea512fd1ea64c5876901ba261c3b687711326264433d8f070bae17744c284d70c06165c0808b2301cd0246134839707260e541c2897f130620444ca87a90c0a182c30889891d4a257c02c859901220a5a3d4c7fd17ee30543b48771132626144c8867b1e0e1bbc4c48f0d0da1070e01187a903862654408898310ee200459e860513122b6c03f886d12be3af4655897e90db0bac76788399d9222b20e1c26910ee200459e8b270ffe181430b89890ef21db43b885a30afe2b6c42389931322115c03f886d0cf61f34024800b02f60a140e1897f058e20e4650cb11111921de76489548f53008c1cb8393072a0e144bf898305ee20444ca8ca112be16e475e87e30db6314c4a4894b1286221463b8af70ffa1ddc3b88843132221dc44b893b0dce0bb44c2898f15d2147439a81a504aa1ea2650c385130620444ca839312fe0bdc1ca8397004602c465086050c16185430887fb1316210c4c488770b4615fc56d87e31dfe028c36d85e70bd6314c0108075129607fc2af8c7704aa11f43d38cc38a3a2612650c995070a260c1c9897f05ee314c4a1894d15ee24043fe8e4b0ee2261449d899098731aac35786f508492dae5a38c5290f72d1c14b48558b121f8a422c77f086e32845ad44eb8842157a24ec53f0ad90fa66298c390c7d062e5b888c281bf168c047c6e70fc5008e1348997101a260c1c2833901be261c01186050c1618543088989011a257c2d78ea50b0225fc03f82e5161a0b04441889b112a39a4422895d0ffd0236175887a804720344c18339070a20244ca82691002255c4aa895b12ba223c44d88e9120220bc188830f1dee07544af8023131614dc07180e110ca30542e28bc10cbe062c4c2849b07d6264c40d88550e461d2c4c784eb0cc2162c4c8808f1c8224e2011c983070a20044ae882f1dee257c134833912aa226c187831112ae170c0468989004616bc17182e512fe3a9404e83e90c62005423fc0d701b204640ba402384d20ce41c2880112aa226c187895d105e255c4428cc3093a080c01143e98b7e0be404e8e811262160c4c8898f085e321a046cb75110a0ce4134858b0a6a15b475984d110ca0fa4098818b1036207c42a8861011a0b9475140df932e0c1406f86050c1618444c589890bd2168c56d85d70aba05140238edd00de03ea06fc547132e20344c1838510122654134880112ae25544ad895d110a2dd4480882f1dee257c2dc8e131316037c4bf82f908fe00544c2851d16d6262471d8e55013a160c1d78ef281bf09a419c838511360c4407180df061e0b946088cc3052e08bc0c182031c6d11fe2dc82f9127224c423f8991131e2624330853d11d9384e4ae882f1dee257c2dc826906720e144aa889b062203742a385c30bd2384c2ed85d70aba156c17283ef0a0e0194664897f1de2002a786c42f0b163c2e29a856c9e1314743b887a09e0f1bbc59d49398b7e24e261bc09d0b5e30da534c5ab14d12dae29e85910ade191403f8b6a9c6f017c427886f102e38dc0f04f05870a2002781cd9b0bb53c062da8eb49dff331476e85d69dcf3b9c2ea4efd8e8a) (ReplayFast.packedGroup 6 0xcdc0d082aca19b06340da50cb8e7220da864cb7509a1431e5c290c58c162df2861c3f308b943065ba895716fd2a963e986110b262a944498dbea17f0d3485ec267052d42ee29e861917852ece20d8bb29a2310e468850b9800a03ea85bc801026e15ba85acc7d11c50d461a887ea8807100c2a450b385f21f8a41ac251106937a616d8de905bd42c603f8b1894eb0ba402c834d04ce29d485450af80b20a72042c0850c4215ba238cb7115ee11c2856c3fb0d5142ae4ab895511b62c442a48b958fce0fec5ca44fb867e1fa2277c4ef09f61e82854c3891549429e25d85d49c2f1b843348e16a14b2bdc40050a38562010466f415582aa1902850c3f508b9427e1fa8462a13b03e4199509b8e5e1a3246ac8d50a41426646985209ea71cd47a94cb78e5632da84bc91512b2359a84ac6370b01424e5be909182ba3192847c3f1085529763718a5ca11b1b845ee508b81f2176a844cce3124e2c4462f50878a3a101c3d08f610d1542162038f52a1070fc4213508187e2408a83fc8ed111a2a9283ec53d1bca3fd283dcd2d039941e602487cca0ef0d347e34279904209e283ac1bb0da941ce06d80d9008202ba838c0710ab941be24b8f65093141b63a684190e3a14341fc506b873e41ac0898a70a0d70bbc157506984fa09ec4da9067867e26ca832c36304fa0cb2831c7290e09384e52b8e12a0c30b747f282daa0bf1f3c3ff505d82422ed40038076a0b707cc391505185620ab408f9050a0b309f482bc2ad20ab0d7c1b08020a0a709fc33c82b1055a1aac356811f09c6414611080209e4b08ac792504f85fe004a826c0f10249412e2e0801309252f162c78bc4a093233c4ad4e178b2a385a52ec72914b9411e2d1855aa08b139409180209c7b150c71e504384fa3dda452c45115e63a746bf80971e8d145647485c50682200427a81330066041411b883d108e296c431881f1d36039413a88ec880b1cfc202439d86860d4c1ce88a5106d042e71a863f0c8214540858a86a08319dc33c800aa07f329c579903d829a029a81dc27f20730a0400550358da640d436850378dda1e1465486d3206b112c0e4800aa0673f84138881ea063006448f8742a05f01ac03980fc9f073e0c2eb502d8b16016c3d488d917e53ede13387d91f6d40ae13382e5057d40a628d900aa04f047c03a4e938ed626b25b5c48b176920d61298a86893b0f7c24e401180b205745b580bb1d2620d400850258246045c198502389c6109a810c6190ff9407e26a84bca03b045407d501b8e6a2b8a80cc21103e9405e10b825ea02b045c07e5013836a0aca808c51d19e9403e29a8c6ca01b18841c68804a017184431f4a778812100453b4b6b834609ac14c40b9810e02e2574cb6b15d1402633d87911f55401e0a280a8a00b18645fb50038c6216027ffc53d1ffd40062898492970f01fc5c34fff8c3215ba7fec15d01713fee3b4871e9ff33f343e38e489fef0e345434ff58c3220027f9c53d0c0e15ba74cc7d11d313fc62ea8fef8a1e1c727f6c12d025e20027f5c2f5013a2c7a7f4c5a9165d3f9e3e78f169fcb091c0e74d238cbe1afc1968d2312213f8e58888ac9fc309cc29d88ec9fbf05f415f4fdd86c60aca7edc58f11c10d2629b854a840f0d2414a820707792ca64178b289fb307c419a4fd783e21c927eac24b07653f4e30c8ec318f53f460fb8332870f1f6413382e5070e022c1604e678696399a21ac61f086a15b27e7c13f015d3f361a68fcb80b20a5c4428fc9929231ea736c59b1cd920c629b858f178a18644184fc790f61fa27e2c76d15993f0e0e686d29f83073436c4fbf806603927dec7d30736020c1604fbb8c1620042e383811f7303741974fb78cc2331a53aca75052d0f1615883c505653ab63098eac9f6b022c2b748a1904622841ab4adf860203421cbc39715bd3ece7d983bf02122fca7d9c10d17e53ec62d685809f5f1da44024fad8c0e304a7d5c1f10e3d3ea61c482be9f4b2c447d287e69f4f1e1474e4fa595f223b434485489f47053c0a483309f4301fc0a980d09f3f394443481a69f3b026c0ba4f9b8cca199c40b4f998ee2343a7cbc7db0cb9299621c866914c93e563ec8aa49f27036c06b813f02e93e4629a8bc3189e30527c7c58b02ba2f147c6c8d90c813e2e377845a9f1331f447d4f879096250a551c58b0a6a23845518e489f0b19a46484f838a0e176a7c0c14302e93dfe3088dcc9ad3087c6b44bc38faa2f0a532c76b14c93df63a0834f0fd9167e2cf855c98d706946354f7b8e9e1d340104f7985fe3dde03882ae9eeb1f542b88f73991e1b027b8c6f709313dbe21e843f14bd3db61b8837300413dae44a87c89ed3138c0104f198a6a163c78c4f6781e2176a443c5350b1e0164443854c9ecb0fb4231422f865e084c19a4183845e060c0ef4f63988a0ccc1218d46994b0e241338ca514d53d8648389269ebf1f1414a4f5d85e62bac16c8041075602a27adc4c708153ca6794868a9eb3135c0104f558cce396e135886494ef068c53b4ca98cf6396a487c3530e821fa228fc66704d623b209dc7cf19521cd47aa813a88cf0bcc16c413b8ee21f3c7ab87fd09ee119c3ff890f02761b7433087350f42210c41288d111823d4c27b83df09961104308851e9eaf1cd45c2446788ce1cd47aacc7d124d119e3b886dd0cc21cd43d084671ea7)) (q (ReplayFast.packedGroup 6 0x2b761b58adc9ed33314823811f1ed12a262eb85d501e22a2235cc3890fa61ae48f951f785f2004a8fac5a30afd35261b28d489c53101c7149146a3e71ffc8f8c955162231ea642c77b190a2f6a74dc0e31d35382e3698e0b0da90c264ab8955123221941848706a3df004c24841ef83de00b28f6c6d90da61ba422d51eb8666051c07e51e986ba0d6c01051e78dd22e728f2ca950fe9127e24f8a86a3c70e7c16c51e181fa00840a3836523bf079c19651dd8a1e00b28edc7870f1200b2450c20d11414056199832d028e40528ecc32d065e07ac8ebc0f1004147562f585e70041474e29e8607178516962d2855ea3a301c48e7c11d0ab9426e331909aa39b087c15951cb8e5e3dfa8e4c4e309ca15828e3c38913e147162be8da8a38708748e0c12306f546fe110821f056946f67698fe309f5235631f87a911a9455e3779156a37729cc38f511d85ba1b5488e86d2a373342c3d051b7822e44ea8dac581236701040534d4d829e35328d8c7cb0daa35fc8d7c249039946b62f885f5004146ae143800515d60bcc020893ea35316445e151a78f9e1dc486d8d06a34b179c2ed51a3871220128d0c1cf05c1467e391871d048a07d2720c2531c81467638e87210d06466e12181f4a33309ec8cbc2f3055d465609082ae9ad3108475a86a90d5a35ac6b45193922a25643b88d66a32318446374c8f887216543ea8a65191e15ca775c7cb029a3baa8c7c6a90d62463633c81b2a31714141f984bca31312cc01085e501d6175a8c3c0a305c14616144800aa307009c015845b2303001c054513b828a44ea8bfc72b135945d60a79174a2fb1b94369517b81e20cca8bcc44d0afd45de3bd89aca2eb051c2eb5173829e454a8b8c6690e093efe2e585c5026a3efa8b7c14b009945b60e3802ca2d71844479858b0a6a1f3c4ab895512b6236c5ba8b1112022fe45f9856d0fce1fac8058409021a10fc3a088d4858f0e4c13782c6a2d314d42c68cb8a2cf024c00551658fce1f4c61f51638fce2e0c5be5161827626ba8afcea30c8145762df904aa2b71ef43718f52a2b307543835157891e124c2df8012a2ab16ac840514d98e22e0c27d4dc38b4e15fa5e8c4072299201e0e586d2840723b44aa8806821f30fc65e4053997a252c48e8acd1596250c4598c77129224244a6872f0cc63d4c5e8868d0f421e8c200817f0406145c1138dc314b621c44658e9110362b6425280e300a63bb41a3863d021d2db63bd8b6ca2a7189c016515189f6453e5c18f048f072bdc45988010ffa171411b84f50f05365e3318d96918b34f4462514d8dbe2db28a5c99b04de26628a4c4d7097d451e2c586070c7d2f5e1728bd6a28b14d47c3cf870fcd450e172897ea28317742ea811701f544fe00d8602a27b277439a89d6a277011c07d513985d20e0c7674c738dc6101c2cb8c72a26f1b7c36e8a02992b26bc4d089ab192a267a89ad135141d44ce33091329977198465d5135935628cc4f68ff912e93a4e4d78e93135544ce35e91318dba2652897c949118e11ca53dc539034629ea896c4fd0bba175408b84dd0c0513f627e84d30a5d44ae1bc85dd0baa44a608b84e10c05449e42b8c34a24b16640ae8f8d1c913ff602c82eb1ff9448e08f837ea2430cd40ca81ce8f9314d42c58cc70f9210fc21e889518d1062e2c585350dba10e4203851d03162f0a88fc495092e136c215511d82962b4a88dd11912bd4386124802ca15302942c05085a23225b2819c0990059377629a8ddca0371f04819439d869a0e727bfc6df21093d3629b8f4c9d670edc7bf4023851e008a707c7cf1c1d12a634084a89d170ba48544ca58fa632926ccc6e71d15339e37d8d98997f0b9c65f4c6b8dba406a5f2c73318d51e563e78be48f270a1c67345ff8f2600ac3ca45fb8bf600742ff4ded9d6637b2819c7c520650e761aa839ca10f1b8c843506d8dc6438278ac7d51e293d361348f4c9eff1f447bf4ea38b1e3a8a012c28f0049385e3b58e16895312a483644718fa211c2854c7d121513f4e3e88fd29e271f547894ca585ca32927aec2831eb93a2e76d8e8a97670fc45d950fd8fa243f2831c66320c502163e880849f531f4c7d44cbf8fb232fa88cc2eb1f9910d63e8843498cf1d5c6334ddf87ca377a6d7c50f1b5d36fe3ec8dbe97cb19a45f24a658dc2299252ec66314b940de33d9036a0bf1dec82f4ff58fa23fd27ffc7d11ffd36d633f8db4a0b71a0c82d4f5b87c23d6a702c6771c093a261208e88a1031414861469b8d36420280cc18f20313d2e0238f4aa22f125427f8498a22b32e44db4b9d973a00b2803c047200d444e50a8e991445444617c8090a21f0cdc886c04f055d442e00281af19bd30c61728c30a213073436a5107809e1542882c2890f99440e59b900aa203182c31f50ff95f2338287ec61117ed43ee2b990f995de2cf287bc27b013a0bc416e50f5800a01d2879c27b19be428c0029060a1e30d0c7e350ef80b20b9c14b50ed86861fa2875c389205543a60cb81cca10b198484250e7831e06d2872c3630fe934f657c89071a792f861c18be0a1c700140c68cde9a7b34f42a450e1880e3d4a86fc66702fa1a3286ec00700e9436e6058804a1b331043ff50d78b723c4286ac7d10c2214d485a856ca1a7198435f4ff985d63fe2868c27b08cd3a662c58e98a19f1cbc3318bd50d1a) (ReplayFast.packedGroup 6 0x1a4c4eb8a3f138228f451889fd0eda4042968c90515ee2004967c7d312fd4ade95b92bd8d064afa95bc0270de60024002924101f64aa400e929f084d1bce0fc8009256e4af433c86a5259a00b407b814f0bb2332425981f3084a1c7c37486f30f314b361448247259707b40cf52bda56e07e4004838107f61b6c1bc842920b617540a7802d07521bbc37b92bd25931814963d2bb258b332c4c7880112ae24243458d772587292c3948a4ca57b1fd418d85daa56f4adc37a92bca58320043ff83cf0ee24a1295fc24b04861c7a95ec00908560de400e92b2a5771f3c3e989c2a5731cac8a852b78012109400e84d525674acc95ac14f028e1762959c0051ae94ac6954855ca55f4aac956cf1713bd4aae78b89d713b204ec4ee52a9822603ea953d2730db61bc495352a38cf24a8a953cf17139a27444ec89db13aa277421c91930f294a964d589a3134e26bc8c98be6a5470a143e652a194963214523529da4e60f2e78b898083f307e41e58029000a3e0c07d811325394a7e245855ca53b1f6c2ae4be79356268c4d68a65133d07e60048be70cf21a940fc84ab187149e606b80d9023201ea8ffca3313b227b44d58ef512e9442e4ee89f1135e28dc04689789c2f284c29a8a20878f28443348a0e86fb284c4d78b1b12f107e65f386a50cf20f2c0158029001200141fd83b507620a148858c3905ee007400f80fb0bb2181431786270a1e1c740fc819f03760b5c4069273003a1bd400a86f1000a0e0436d927706fa0ab403d83c701ae03442c481531002256c4808f1724f227344e8929718dd0f1e9398f17139a27444ec89db252e385c4b2437da4fe0e0419b837d078e47fc2c4804f24e649dc400895712aa236c588929d0a9a312c29a8a1ea53b28446428a0ea5372b7494cc2ef05594a5e4e88535139d49ae245847d0afd442e14286a50cf200ac0048d570dd20724212819f003e07e21e3c37d078e03648854be7879600ac0148009000a0e041fd86db08560de4214801d003e03ec1d886f70dde1764302862f0c4e143c939919d199620349388d7724d50f2e1448abb079600241fd86f7084e13542ea862f0c0a416c7c1831b0fea2f9a94ac90912264a349494be78dd649cc66586f707021b6c40089571212244c949928d140a288c5258be7148d4a4e51e8a1b147627f421c8794a51b339c4c942fb85f63dda40cca3d0ef628ea1e5c28915760a2440c92831f060c6c0788327000a4a3431786f90916123420e855d0796008293fca0524fe2932948cccb1aee4a3c9398f2b12ae2424489868b147a286c51d8a6513f94a3e6bb8a45149228fc510926724e62db2946c28910323e0c18d80f1064e002400285d509561414213802123ea122c246855d079749bc1e5528b879e4a1c944ca230c2228e2943d2850276497692e8a1aa50b28cc3088a1c879f28843088a36879700ac014822304c20f2c1e7839f1ac641cc03a52838cfe1f3240cd26510314a0621c8a1ea4ff288c5258a39148e49f68c98a64a4f73e1451052798dce28cc71586449f0b291452492670ef63e1293bca45190a29226d5cdab12ed49d621c8984a4cf291421c8a02903300241fd86db08560de4214801d09b6122c246847d0dde206493352738f9e33f2938ca4d1446292c5208a390e521a2c5a990fc9997332c51e866914752066313862f20b60a242ed831b103249be0c987cca4d31a4c4c748198c0a0a2400291050cbe1fd4937807724b60acc93489b1149a288c5258a41142a25ec394853500b22062937c02b005249b41d98d811ac60c0403d80d6a4db0e7c40a52699aee0e04934926b9002255c484868b131d49a63df92590faa33f2933d05b0bfe1442932c6792209498e0e9819ea4c32d4c345525f8eda24aa92ec6111461496e92d925d12d6164c505525d8b16163c4b8525b9432281c2cc896ca4b3281c5108cb7143d495e92b87d90fae287292bc9bb0faa270a92ac4db0849494e13e8edca4a300842598db0a49f09f438f87471a9645ee82a917aa49b052c0a28334a497051402380ae858f1f4c16352498bd633121bec01d003e0df2923c01501b5491633985830b02142c85051278cd2449a921cae514f72c8c2a88a7b0a913f7613e8fdca4833e0c66485daa47f2fe42a48537142d48f613b884aa47740ec3e652398e561c1291bc04f01b548d63e582b0a46702842c3523180e21692452c37909251bb637688a4a45f1efc5fd522d812e013265ac4071969479e33991e6a45719cc3748d68a453052414183351a9a084c0fb5227850e00b40e59186a44b0d0c876889f913e0c4217ac09d05ea0b7a8bcc5a122f1488e2af8d6b00e9488632586490ab5487e8d6855d241201d26a3c19d1a8d41de3e0872b20ed3d3602c89cb1e9a27ca90ec4570015486e1d49219875600b290bc4570db1485614381cb074a461a6d6c39f065d13061fc8dad09813e367c6854a958b143c0a78ac4a427028c2c34e85874e3a12908c7910f1e00b2907c4bb233d45668ac832ca41b0cfc76788271159482e01084230ab5482600e81190a5a1972903c67d0015481666f920380ee006c0da52018b6646b42ae51ff835e0ac27a0c2b1055e24fc7a08adca3fb005406c51fb889a16128c4c629231147e659c8642a3e709fc0054cc78a6a1f44663425f8476097a3dcc2f5163d1ece3dc87b30445)))) (q (q (ReplayFast.packedGroup 6 0xde45d4933b800e4bce6ad85dc9d0f332c3f389491286242457b868b10321ffa709c90716221f9c78f4d5b822e051c07d41f983f23a1c6ad8e130d2e4afc979841b22ea4d1c9a152f39c261bd49a08d5b1d0e4c8c99e52e3a0aa0aca709d2e322ea356c9a08e13265a3a1c0fc933b25e54d1e996800aa5e738dc99e4e13a68218149718d5b1d0e07e41c0824b04860ea495f90091c264bcc95d87cb01f212cc71b833309160cdc2ae806900420d9437b89971002255458887e9132a4d1639a898ea6872aa4005534183f23a1c6ad933f9552429c00552e3a5c6356a99ecac525e54cd637b86ef0f314bce39083270bb5384e1258a570015356e8ba8e871c261a5c95f81f9233a4afc6ad529f829e46766d7802c9ab7356c0164e13a5e607e4743933522ea4ce48ce8007005a3e0c28792a9253e384a8cec1f91d0e4cd48ba919d2677104c005519d9c6e176c07d801d0036420c8cf4e139c26467421353398baa175c71b92a9253d4bce0fc8e87266a45d4015824b048608f47a08a571c2612cc005848b08fa1574954806b0082175c5768639036e204c40592f2a66b0de495a8f41005a17546d7850f211e467600f919c9e83092c0f2919c9d0f07e47a08e87266a106c99bd2e524814cd67a08e870d2e1bd499185db26670c943e653319816417a997caa925a21752996c02d0a0e422a982ccc50b4601042c152b995ba30ae1408c2a9e8709ec1778f4305593a1e95c8f410d4a3a1c37886e725764ca498283b50056332417e83c922e54c5e70b8535262d4cae95d880112aa2c443f58996a65325f40128980a44b09a491252e18b0e15fc2d78f4aa2e70ad495485da9d0f4ae41d293051e821a940fc86e70dea4b84743932722e64a9a993c2f704f60f2415652e18d2e4b82992c5330a214c8e26a83ef08494c864ec877113b94c6689d85d8a62b4a6c17784d526164aa42ec52b9a60a3d0434b83ad076200ac66492b90fea176c08a8de101f54ae60fc83ad1e821a5c95c841b1bc2002a979c06b00d20ddc1118020a5734bcc30283ad1e821a941c086db0de21b9c37a931524e64c6495c931d93be00944d852b9a4e64ae498e932110024c6c4ab858d0ad2244c4ff879514014c8693988012636255c29a8f8516ea244c2b68be7132210e401289cca63b49cc98e931b263f16344c2531da4e620044ab8b7509a24c6e4e8802513454c6693982f304f60ab419b9319142a288c5268a05148e14d42c68c6ea63349cc6208800a57349cc50889cf13c64ae450953178e56287a98ac62510294c4e046897aa5e74c1497983b0a623276c39589dc991f284450389b913ea283c4b58c8f14254c3e4f8908913d14c364f289e113da29944f853058052332495a530184d20ce418852ffa55a4bf401289db139a27644ee908913a94bf64d789ab133e269c84489aca5ef1f3c52352f593de417c4f652e18f9a175c2ea804b25a13d067a081f925c24902968c3ef00153d067a0917525a2490495487db03854b467a0917503f24bdc98092f5076a4bcc97e917525ea0ed40158639198a4c141da802b0c720e041fd86f90b46181480886db25fe4b444c08f170f7a1f4c34589c0a5ff41c42ae91b300d648742c152f590264bfc302917507020fec36d8e8725ea155c17b90111bde20044ab890924d206841e5930b84f60ac297ad17525e94c26984800aa5ff4bfc17b930b09161be2985c5d50aba0fbc00582872613010483052ff8dde4bfa8bbd17713554c1e177893ea60b11f42098aed26070104005530190224bda97fce370ba94bf62d892f4a5f701ac00552f98146002a97bcf4122ea0ec4979802b25ee192c97ad2f50ab94bde31c8cc525eb4aa492052f3805633242ea52f187da116a977ca4b25db1dec52352eb836e088a974c59714314b9e2ed92e581f2002a7a0cf4125c70de40fc85db25c303e4192906980160fc43e64f4186f24ad40fc90691e824b5640683b09e830de495a92bd07f61b6c1da83b125aa2d0c954802d0baa18bc31382f70dee1bbc9639273255609ec7a052d586f2176a963ca411496198c93852598f7e1f4492c506986f2176c834802716861bbc613901d0fe941a601383790bb62d0c2ea860507020fec36d92e120d20e9437792c6a553010c954506986f2176c2ea8027168612342458605048e0e041fd86db075a1bbc66592e30c4a49cc15b880112ae25544848b111e3e4b7496a833720d20bcc57591ab055e02a405e92dea5c74b0c1d652e1804e1bdc5a152df808e02a495480da9e3f29045258f1f14994b766bb87e8a5b7091c12592d98db21be2966c7cf13212d0e214842d000e2d0a95ec48909b610b2959c01d003e0dea379c47d07da10a20fcc1f922ea00b437992cd257a4aca966c6790d4a4b32959c6f303f245d4016924106361fd466485d50c0a0a241d4838107f64a0c36d92b2a5af242434552d59aee20044ab895512122c4434587e9256f27ac1a689a8a5674aec4cb88012563263c4ab890925191bce0fc86f322ea00b4121824b166a00241c092b70cf21a94210871f033e4ac4664826504fe0a1492085d52566037408a86050fea4b4c6da86f10b72168c96a8a051496291c5118a4d12f6323c4e452d592fa26544c9872b244a2602647c087191d4b4e2bb845aa5870e9440a52b1800a4ac492050119aee4b0c5204693a5a2) (q (ReplayFast.packedGroup 6 0x47746ad83f107da0fbc00481f907020fec36d8b6b0bbe17a42098cb104b6404496d802d1cfe33fc8348e8724fd41a66588fc10f9a143c9c3425b85a22d7c1f881f916d632c48ea855923ba356c004938107660d6c12d9369036e0db617e82ae84b707e45b591d505a22d7c1f88cb123ba356c9c083b304b60024003836d20d14e0611e87cd26d20db25b5c2d116be47746ad83f107de07e427083fb085a1bdc37786db00122dac1c08cb127164aec8089380a71732c4406836507664df49b487cc96d70e0454c802101e2048c2ee8fd125912d7e16881f909c24dfc5b58b5f0d2e1a943738c39268247525afcb6b03f213849bf82d107023cbc21584270bbe17a48ea86ef03d64d043e5868316be17342e891f506660cdc9c5538d875200b29c5d273132e31049604b5f8e42092c99a850f16be002a5b5c2d116d61a5c9b5538998be265273fce7f23e94e1e19285dca6cb0db43e64b6b83f213849bf8b6b05a20fec36d8f2f0856109c2ef85e90dde4d929c1cccb1292252c484891d0d1628f451f8d9d14754d9666590110702384c4aa938307524d949c2d27325814e0e95d93819d0e265a9b4c27d26d14dfe37886f7084d4df6121823d04450df61be8a20a6f71cac4f84fd187520a0c7e853798bba045c30151dd87e20fbc39192bf14ae0c9c2ee814f23b94dde345882b120e252c49387a3149a32f45245375a66617729b9c1eb0e454dc6288802ca6df287c3088a34a6db0ecc6adc14f1ab54dae54887cca6d30a240db53678f961a0c9a65365875639fc2bf535f944626c44e48cbf12f54b8e13e92e2a6834afc0f5871f0e4612e43cc529f829600b21e2c9c50e56271a1b6c323062e088a168c1f909c20b4434b86a506da4afc1e286e71872177c5c492bb07a20f2a1e2c009253e0f1299ec5cd0e3a143c3cc4b6b8aa62daa979cd6713a10f463e68d8920710f1600384bb25e50db616886a50d2e07e427083c507a20fb420a841b06da1924373814f0c724cf464b92a686db1b9c3788009000e053c3028687070218bc31287cd005a4d7c54c934106da16bc64b83a526c220044ad890126ca27d45058a131c9625aa9b2d10b26c73c5c4ea8c1513994d863df87cf141e25d4519936113554d7e00a86e70de21a1c3018121023a048c9af92ff051a1efc97b87cf186e0e9497e8a0f12ea28cc9b0d1251c994d7e64b82b505fa0eb29aecb3718294d6e2f28020a623053c3178b35005a092c36c448993ee286450f8a1d211228821e8c3c5029e07e416886a50d2e12242ef84210ab2154c37383d10c724a9c99e82f326150f460a7862f0f9a11742c182d306de0eb418083d3248d0ed69aa93110fcd0db61d683b506da0f441218222a68f285429a8a22878b07e49a383c4a6b3273c01289a0a6ab314c8f9c9af18be26b2897c2b3055a0bc403b4f438242048c15943c585a21a940fc84e10912177c21085590aa617a48f986e71e860eb499e83c508ba15fc9534f438dce108435283fb1e864a9c2bf8e39085e1b9c89792fea69342244e6512f8dce4bdc89787cf1c2a25d42ce8a32a25f1b9c36d87cf148a290c70a8a331c5644bc62f4f439e86205299ec0292691342e6858ce2a67727440438964a5732f9c4d7529b949628145118a4714ca29328f9c6f105a1467664e85dc89130b44352869703f2138461c43c5878a12248f94fe584f64a6a7a0c19f00153566178930a971324dc3e6448985020f12168c1f905a212240a785cd1e822e248ee8a5697130b440fc84890b9a3d040a78fe523aa35642f485df1712138421386f70c720ec40058d570a1e49cc390901925724aba7f2c4e11752423c004919c89132e2416881f909c23cbc99d848b091a122499e85df0bd615642f491d508261bdc7f28cff0dde4d5401480270296051c99a886b0016013414092aea6ab0eb48ea83b5049621ac9aa830107a641ca961c61122c93f969ac86ef2586092c99a83b11ab212e449b82f71fca177489d82dca5873554961802ca6b33bc49ac4d5983d200b43418d58a6ab4d541da530784f64c1a9acc14b028e002c143804ca6af237c0055355a57e3d0400580ad0f961744026535386860cfc4ce534d809a002a96cc9d7162e27aa5c4c2d103f22e240a785cd0c5e3d040164b8983f213847978b89091615fa5c4c4e1085a154c2bf42d183f21384797838107f61b6c5c485df0ab217a49a68605029e4b6431c802b0a1e0ec41da881105ee0f2416884130dde24dc93982af26950b461fd90830f9a0b4436c929124fd4b669a6814f03f22e242f485590bbe13841c083fb0db618bc59a802d04964d4c96183ad25b2104c37792bb269640ec17e8add055d4b66797908325b14d4e0fc84e11e5e2e242a985830dee204484187cd05a60eb29a6c1f9171247542f485530ab2177c2708f2f07020fec36d857f269a104c37b86ef24e64d2c40a82fd15ba25049a8c2b5269f06ac005534d83f24cee2708e372676109a9a5cf1713b6275c4ef872f1d0d4d2601583b4a68f001c1f792f29c2740447094d5b8052051c66485dc971307e427083790de62ea4847842d000e122c6ad8b890bc617740a793410c7200ac96a53418b061f34169880d0759322e7b68c8a971307e4270842d07f64d0430283810db61bdc3778ccb259a4d1c5268f1f1712291a9a3d01107023a1a9a0c1f9267b) (ReplayFast.packedGroup 6 0x9f4a0f533984fa1f3265bca45141e32dc52153158eda271a965d2cb00592d7e82d800a90d71c749e087988de709f426a837920aa1a941968c4525c603e452781e725a107d60fc942903ea2d7c3fa87db0fba2024405880d0de633ac21584270386096c377939b023e4ce4283802126a24e3c6c6863910d624dc0a690608de707d4a148b5f0fea0dcc7b684d5193a1f743e6939b282a48d20fad4290de64c540fa86ef1c6e109c270941b2562168ca0e543399fe0f2aa0ecdef0795506e3778e37084e00742708c9d2562155c3f09283127d49a64ab895512122c4493481a1055a0cdc3f453dfa7be02a223ec47d13194fbe6c9899288fb18444c441f5a62a1bcca14847d0dee4dfc71b801d003e138495885a30baa176c7738d9b0c720014613802b0f0e07d29a8d2bb0795362e0158d8aa5634e6c2ae5291a4e64ac45f193971b461dec942447da85211f437c528f817a0f6a943d27f251e4a1c94841f583ea1c8223ed315285207e49f7847d255e49cc95d926b05ee4e3a23ed3ef0de61074a1482fd15ba250423e855926a2475223ec6f30916157423e9426a83304ec4eb53efa62a2052958d2b1132d11f6379841d09161574039802100d611f498a942926724fbc6c493a0a7df002c6c6886aa62b1bcca1484890b62213498a86ef275d4ee60e582d8a62b1bcc2d8884d2852122498a86f7275f38dc9cd5387872625fa98ad4290df24c5437985b1109a01aca148489283a509a379d42907f61b6c21486f70dde1bcc9c392af0f7a4bdc3e78a451ea628ea9c3c6f3285210a437786f7262b4fbca0d46f3a85210a437786f7091610ac00e86f306f22ea49d785d50bb64ee46138d9a9e5725244a1890915ee4e1c537898088cf0bf41bc83fb163209ec23393df0376433498a93ff055a18146c69273066e1c74963927725ba250c57b8f2aa75f50a421486ef0dee122c215801f003a0de495e8ba903f2204c95993af28324f0e0c981b4a75f2ea41bc842b003e00749598263283206d40c7818d000a1c8c9e193af0bfe189c126802ca863255c4c88473918e244c4c68473285f50ac3ca542da4ce2882a15c98508722622a14c6e70de21a5c91d8b892845509e9cd9241199200a49545425804a25f2a11d2bb2651508681d82ac988f4f047f88c46a83f1a5c3e6541d9b12002aa0dd2732651506664e939b0565505e13d82f326161f34a0ac193127d504e6c492fa998314d42c58cc0a5d332743e64e219c4227dc9748a06a8230be416d540f85660ab417f8076993b176c7738c9ca29f453c58b45698a6a15a42a4540d962e2e0c638540b8ee231c2a04c7eb26a6266c63d89caa80f4d4c1c8899aa80b1fac3f38cdd0e56277458b89f0a8073c1473987fca80331c44ce52db9466275496d89e8a7ff09ec71790f2a7fb27341c289e0a7f7287c5fc8a10a7f320049fbd1dd0ef64f8a9fac58127e7142c22e53f1a1da26aa979cd9f25e6276a9f7c62524d54fb64ed8bdb13b14fae4ee8025135d4fa64ed802513594f9e023800aa2ff45fc4d753e5a50a4eea9f1c9d9070a27b29efc14d27bd4f861c489caa7bf05142ec53dda77a1ff2979cbf713b92f8e5f18c7125e627529edc11119394f661a18a6f13313fc625c8ff0a7af0964111453f83de14fa7f7c4b91fdd4f5630889d09ce739cc4f85281822a32727a0c4b90c4e175229fc71f21c23d02189c31106260e0c29f89e488e7290c5008e2d250211ca9e9ca3316d227ea9e8ca1d11c225d29e7ca1f11c225da433cc5313a10e461a689ca871f26dc4df89bb0a3a219a189c31106260e3c1c881dd14bd4f364db8bc31385219e4db886713854f2e5078a07141646a44fa53c9a78200b29e2d3c5137136d60168db500154f1e0e080891edd4f161c189e2a78718a49d753c18e3a091439153bf93ae29bc4e053bda7761dc44e38d9113b94eee4ec8d9113854ee65d4842b06f2007400f85db1dce44ec6cd80050b06363431c93b78e4200ac0fa5399944628544d88b1b12f54ce62ea84b90aba4ce49cc93b5804e1e629d9c9dd18a626ba9d8c0f500154ebe2ec865d027a03ea9d6c9c10276271a9d5c13b13e14ea65a98d96a72343b44d3425b84b649049c8855ca74f142466453a58c52454a9d1c9cb071226ca9d0d3030b0507a634181e90e452f8e4f28be313d14e7e010939d80d2002a53ec5830f9a028c53e539b8baa4e442ed53998bae293c021886b0015452e669914aa72f287c51a91dd16794e5616c800b038a00b29c9c39313714e460a492a8a71f18bc3188793005a3b34005538b93be0e4c4e44d97a70e0e4c6cb4fcf81b625047e780d69b2f365c4eb5387a70e27026cbcd9713b54e1e4e28dbd1b254e060e881fb04994dd64eb838513d54d964ef838513e54b6e3bd8c70a3bb276c1c289ee96bf17a45d444898bbe2ea2168c0050369096e2ea93390052332211ed2d90fd632f466e41f987f607e427082d116be0fbc1f891dd1ab6096c352841508361bc43738cb10912006c11e802d07662034301862726e941a683487710eda290a834ca450ef6292256fd2b915ce47ca11ec23d26c9122600a92bb000e0e0454c802101e2048408e85e50bba4b8c302880112ae255446d8b11131a265c8f98c7b1d0e0e84016862f015e2b7c92d8c8f17f21222743c95b1202278c4ca8b6b982a278212dc2d116be))) (q (q (ReplayFast.packedGroup 6 0x1f3413e947125da4e0c9f787d310563d3c4e4442987e2002436d84150dce507c65885ff03a209f419492bb049a4e0c127895508522c444cb92fd1c9a1faaa35c60507de3b9c016850f0c5e51eca32c3f107da002420d841319623f0437c4c03a8de0df41f785db01e23b9c781860507e21bcca35947d005618e4a32901107e20fb400383fb0db632c43e6827d26d201ec9a18411002a1f6c3ee85831e96036c0a98c0328fe51665258a05142a2904a2c8a38a8ff51fc7a893eea8ff28f44e0876d22c9300e5248a03142628dc51f86630b2e384c601547d8c0a00b4287862f28f70fc4658947787e20fb40048fc128ea255c4aa895b162224044cb947728f340443f354778db626341fd84151c4211cc5228e15182a283aa35d46f06fa0fbc2ed80f11dce3c0c1f886f307da00241fd86db0836104ca358cb1005a143c3178fc1250d51be1be83ef07e21bcc0fc8f03102651baa39c90912261a2c949546f87de3b9c313802d0c4a176c078860507e20fec36d946f28e551d69399442a8e718146588cff0f9a09f49c19471a022255c4aa890916224fbc5208a3f147a26a49e189eaa5932644964898f132e04ec8e3546f87e2002436d84150dce106465885ff24e60744010938320d2078c4ab8959049a244c63b824f253626543d1946d8e56264aa35c3f107da106c2098417004251a60f186f90f9a0c7c9b4822328cf08fc11d86d8a8cb1a9420c9343a3d24d0c01051d78c6239fa781c37d07de475c37b86f1000e3c0c3ed837d07de0fc437991d70de2096a946c9df25ee3c5a619d27318664a544ab93f89e0710b400e8f02a3af20248eb51df85fa4d428ebc6f106fa0fbc1f886f30dd618141fd881119621b6c4c78997251a24144158af7129632f463c50db931e4aec4cb929512ae1ff463c91df23ad30ce5258a05148e288c9b2877b21b630ca5a1cb430bb5518e2d8825aa8c3517c4fb859b12d9517e2c6858f12d1517629a89889ac3292c4f78a3512ee26b466e91dd1ac11ede3db865ca7f34fe43fe545b8e525166331876d210d2a4e3fa84171525515e4d68a1113de28d47fe8976a85b08ec11153d7a0aa0cb29e4c35b26854e0e4008c7917ee471a9a1c1e327ad4bb64f58b7d1381477e8bb877b148e0d344f651d7a86a4bb27f8c535178531e64f78b7d13891bce7738ff1279114fe005835b1a350df60fa83fb0db614fc8ef833706fa17542eb932f23ae2b0424d84d519920c849418365043a4dfc01586f32022265c9c192dc8de71a5c931437da3be14fc0fa86f303f218146eb908b0bb63b9c078831f06424d0c40683650fb61f74404880b0f9a507c7c0865f00164a0c0cc85ff05b20df4317802d04c60932461c9af138e471c4f882e5077910a651a8e2d149241a463c87fc86fb4aec1b2802107f61b6c05788c3085201ec24680d724b62644834898f130e262429a87fd12ae242446d8b7512262194345837d09a2434c15e87291389230e95d83fb038610748139073001a514ca1688c2a8ab286c51f9293232628c2461d2bb148a28cc50e89ff282a14742c890a5118611daa16d0690ffa255c484891325261e546c987292859514e5218a01143e28d4524906923262da2a24c21d03714d0e0fa91df0a7e375c2ed831f066e5124941860507f61b6c9a1941f2863332c8348f1f0ffa4bdc3e78a43286a28ea78fc95712aa242458892dd1e3d4d0e29f81f50de6477c6eb85db01e24dfc00f881106fd49c63978992a4c732c493151df8a7e07d40fc87f524e24cbc8eb828923bd49c66eb85db01e23b9c30283fb0db64d0ca2482891a5a0cb40f381ed033a00b4285850f0c5e189c36c9273286240446659271261f4c3c3f35431a4e600841fd86db0dea108c710906928621ff2a24cdd725cd4d0e6eb8ee70c0a0fec36d86f10dee1bac9738289065a07b40ce802d196218bc4cb899125764a544ab8d1d132514fe0fa934328922aa42ea85d715122b0407b821d0972002c341853ea89307e40fa944925ce07e40fa9449193e514654787cca8972a3c5b3534383ea07e468d944b26854cd63cc93350dce38daa27c3290e45512e0fc81f51a36512c973544d8e460ca43e6544b8ba62a3c1975449a0b6174c6904c9f8f96174c64f4d1b8512346a690c2891a41511e4c8877b13255116523928d1475510e83487fca3af17542eb84d523ad51064e2838913dd50fe07b83349a532fdc3b68d28a87b142c28786d8a2db0a2433f916d259550ee0f3819ea733099c4bf530fa0d230fa610d29b18424e628c8ca011492464451a4ac78e562b1c6254e4d8dea1bc4343834d1c9a4c3c4f051c7a38e271aa0ac9ed0712270a9e1c34d18954e3e0ae89749a4307cc19a46f383ea07e413e86f3271e13842ac91d520aa3484971538f8de607d413e938f282a122c2ab87e1084e0ac43e6801f278550560fa86f304fa157403594390de61574035800b07f607d437990e5271e07e42ae94151c6e416c13e86db267206741968337131e264ca1a8996a82b01ac0399414a8734a0c0055437901e1be2a0ac27d083a415401091df00151bce3798ba90dea2ed2379c1f503f21bcc84590e507f61b6ca0a842b0852007437b86ef0016416ca1b83370fdb332c808898f0d1620ac4a587ed132d50de13e832d031e503aa1acce714b22f52a0dc0f70c521762a0ac1f5271f) (ReplayFast.packedGroup 6 0x9642ee825b09c23cbc8fa801521064dfc2ef85e923aa15642f5855303f21b6c52b8a8127824dcc3b487870f5e084c016913b027a4e3c0698dcb1472288c3088f149b9749cc5f1895712aa244c4c4898513222c4496c8d878cc22da265bd273251a50245c18be297fb47543f687cb0d064b9411747eda6e617446c3437d8bba0df4117828b25a11a4e37386ef0859122637886f70859096612d85cf0b9a181427081f907f61b6c5fe84890c4a18bc31882590d261bd4377908f005a21ac3f68cb7101a1f346cb827b132a4aec665898f2706255c484868b1b731ca44c94d97a59a0f2a65bc603003604840919431258a4b241798d7a8fdb1fb455e8a988fdb1b6c301811d024640943f68239271d1a4e12c84890c6218bc3128bfd04b6173c2e6860509c207e41fd842d0d0e1a5c35286e7283e00b443580150d262a642f7880d157a3e0465b8c97186e4d84a21895b120244bc9f54cb7932a4aec9c1895b120226144c68c15130d1a4e37386030242048c3498cb7192e0ad417e92768d27048c08e9025050608e495d938f288625545888997131a393463d8e8684b3096c2e781f923aa09642098dca84b3096c2f491d50bd6154c244862517fa173c2e684e103f20fec36d91731e5e109c84191d70b06001c00487cd27821be466387dd102a497c40a8259198e40443028693066e2b741468ee30ed226546cb87bd1c26249c3d0898f1ea628e428e8a049b2f3c5c9f487fd13ae198c78f4693a02218141ed82231b72068404e869327161f9c52c8d96a4bf47a41985259939a27544e78f9113b11fb64c7901119961a2c415894b065e09f43f6899723e60d3465e89ee98674fbc4c7448997fa096c2e784e103f20fec36d84891532178c2f4932b1b1600241f88c33085a1bbc939933d24b207f4406826119830f2c7b6822303422634665898f130e33044c452598c0a08bc1328991130e262429a8e0f132544be9b193589867096c24485e917fa1b9c30286f50db6178c54c932b07e2362c99e8e2107f62644239895728e912265fe825b0c0a13840fc8c330912362c92c842b211e10b430180090dde006c6c6933d03ee409489752598912362c12d84e118663cbc5fe83fb0db615648ea932b00120fc4209925927524c347e09465282e497c4cb53a98912096c8ea932b07e22ff40fc8a811fde084c107863902864e3c40a4f0397c625544ad8b1112023c0c9d48a051446304c52653a9931e1f9c89e8735229e27c28add3a91be21f445108a2322b627da9d4cf1727d63c0c4ef89cd13a244f4495538f8fba0f6a92cc48904b64754995841318662ff430286db24e6363492c8ccb24fe514c834810f28aa28ea995c25b0b9e07e46e5525984b6173452b872103d607d2244cc3317fa096c2e6860509c20fec36d84890bbe0fc49d2842d27821bbc66594751c262552619cbfd04b6173430284e103f21a5c37386f5186636346c5871d22e61094a3d912ea2e7096c2e781f9083647546e5c1f51b0f0df4547822e9867192412d4bfd84b6173c2e684e103f20fec36d86f10dee1bac9bf8f2f210610b400a80070aa617ac2ac91d50bd2177c61986311cfe372c9e08d8722e6505c40880a71f022ff28b9d28d102250241e589490f9e2424a224d8783c6265c1988337131e50d44c94c3384b61bc427086f7085a17a48ea90830dd6173c30281f907f61b6c6c39173102230ca8b9c605196208bc13e881121b5361e12d86f109c21bdc84185cd1b0d3c569398be312ae256c5ba8913120226244c28f030b223c54320938f13d93c0e51c89d5229e27a2663c24504821b625f3c24128592af61b28abc86fb0a240f3833484b70df400383ef07e210a412d85d496871b6c37c925f16323f023dbce2113be28145238a231472272450a84390c2209bc66344678b621eda214c7f50bb63b9c3e6831f2039096e2148f030c0a0df41f783f10de60fb4004800703f20fec36d92590056009c12d8be70c7245cc5a1848b0dde160ca1892c5013a4b2440a827b05ee119c00d8077127d4b26957928d0f9e27641a189aaa58b4aec96289972752510a963d01128b229328b9c3ef07f61a9420a86e7083232dc8b9927705e64ffa93bd2bb132e4bcc4ac8c77131a26046d0932b19ba0cfc4f889ed19c627828b9c2fd15ba45ca65bc6e725fe4a343df87cf1c2a28cc5078597196d2f9e12d925907de0fec5f38b430dde189430286db2736204c9649475282e51c25a1c027168549a6665947297cf49641f883ef0012001c20a86250db61b9c409860528ea255c48992730bfe176c6cd801b03f6098c12681bb03a249dc9f68c97004a2f9a12dc3ef000e106c12d841b28c5496630293a5261a51bca3f912f8db60feca3e92c70012001ca3b912f0dde073c93990d1255544be1fd92c7202210b4710925f003a007c92c827b05e606d48979269066e1fa44a4890911b64fec5fb8d93147d51fe3178631005951f600486e7039e1054a3b90d1254d51be9d283ef000e106c12d546b8fa23c5a92fd01128d63c5c98d93e927d6273492f89d4a8d71ef46f8868b1056252c3e889d121da268a986c50f0f2d096e2ed8ee72736096c6cd901d24921f8400d8d7b28393d3e314802c9c9b4ce497e4c03a61a27ba214cc0328de0df41f785db1e0618141f886f303f251ac214860507e20fec36d90111962)) (q (ReplayFast.packedGroup 6 0x51ee27686bca8ef190431f8fed108623442908409099a1a2aa39cf6d0fe951be46885209cab18144f489b512ce184472a89e4926b1a0449a54698bc2139a611ca99151107d636d83fb184607d2873c21121cd3fde1a88ff6a8cb102439f868aa8c718444c6456b920e2c4486744f789ee15ac1f38440a8b304f40888170a88b2c4465e430992aa0c247815435814611240054bdb948a2f6c52454319d0a0b6aa16c06b0ac150a6a1481b115323b62a14c21d0e9619d40d78f6d0966467aa00ca990fe94ffe5248a351c5a1e829fdd40113354fde4ee8a6f138d4fb631485d6a7af24744ac53a9a7f231c496d937b8c2227929bcc675097644fc85393778bba045c7bd536f812a002a984c27b0d5e0ac433b867926114d8e351874d20a14d86351874d1ef62b7403682b489df13bc27b892912261e52241c587090616027fdd28b23aa32aa7d5c0731f55227644e8957061e1ffc0ea8ffaa6b70d0c134830ea697076441b534384f6325c33b86790d324c2491a4c339866325a995c6a103e94b161a18bbaa57b47a46d652ad90021ff48e3877128294a5663b8ce2a52319a43b58c5f22ca3e1c4a4894b128614e429d891318ee2bdc5ed84ef0ffe0e6c55a4dad850636b2945d1d50bad4a1e25f908aa4ef03c41bf51d787f2002a8b9c26712f9456e19284b50bb91fb633a821d26821fb476c50a595ee4294942905f26dd2afe1448335049a2afa84ec28b2139450e87281b1153144fe25d83f90e3a1434435512fa0b607cc0cf84b90e3e09243cc50db970a1ffa7d5d1d50ac1196613e80f90cb22aa2795c44907f13c7e2eb85d501e212bc0104f1581f22aa4117832f0bba47546f4812309ae180a531ca6300153c0e5888c4a84b3248412c81b29d0f40943014e138f123eaa6f4c5e126b5372e8408586998312e43c3871c86a70d4c3f54cb783624b8a630c5e725c530ce9099040984308bc8ea4b43896a00b2443c01f227d19662ee84d720aa16a66228333048607da245c21d06fd096e2ee80f903ce078c005845308e5096610e833084270bf449f41f983ea1bbc12d84e10d2617ac3738e3704b21774245913b0ab2109c00380fb027a009c014908300123cbc8fa85df0bd2475437581f907f61b6c2d48a5715021da4109820f271e19643de8cff1be2505c4ca915b1ea64a2232ccf03079e4a245f1895516221f9c39a92d88b531bac37786e70f2e37bc7e08b43282e4ab2245c1f504b6138434986e70dde420c3e68e3704b2177421380090bd2475479786eb07f61b6ca268cb128d24da418f832920223f041118769049e12243f38a4b1482198c9bb4489929224246194473805a03dc2ee442ba4ba4bb20fec57f0b5232620fac659101a09640fa825b09c211cc216842b24d612241bc85dd0bc617bc54c8009000e423c1fd86db24e6122c07d8029004e21ac13081fd1981122e12c81f504b61384239842d24d649cc32c85e3101a0de42ee85ef15321234245908f07f64dcc07b8cb1199605d492587dd0f9a0364132925b130e262429a8b0117f1196632c81f504b61384239848908560024003908f06f209640fc83fb0db644ac2ee85e5227603ec014802710d6073c3ee881305be265c8348f2b047919660fa825b09c211cc24492bd211e0de4797825903f20fec36d912b0bba17946e180f7004249cc9b985ff0a2200b40f185ff2022332c70990691322244449386bf0376093412793770f4628fa239c25b0cb2178c0fa84732852105412c83ed0bde0fbc2ee913b0b0e1384244880d000e03ec0138261001200a454c86a50d2e07e41fd886b03fa088c19b8f6d24e64a94a0f8c8b1bd2099417182f9110d2f9e3088a06910f3c5c9ac89d1110e2592461cbe7039d196612d84e104b207d4239942907de0fb420a84890cb2001c34b85dd022e03ec301802910d6204c4cb940520d249cc4a4894312262bdc6018c71130119666e193788ca3282c28e89f488e71bc4352869703ea096412d84e103f20fec36d86f518720054991800707da32c42ee811701ee00849b98adf0ca2178c40681750fb61f7497090731c4226444ca86591c42263495d84730c22255c9c14659932228644fb89e512da11cc28e815d18c1194608b800700f617fc01080150db6180c6e1924b118647a49a1802d0a22144c328865901a64e3c4ca824f184232dc83487a6996f249c5888c5f13252b7e82a827d281d230e2ff800903a2001c03d8dcb0a2200b40f1824d049e265c56f8bfd1292253c489882f1806450c1a688c3077a41a465b8d0e9b97005428986510cb2034c4ca8dcb18432854610945f1445372e95d8bfd1292252c4a1891318ee2bdc60190690ffe1e8465bc3890e5627125fec7eb0fce47cc3d7834d26f51ebe4d68c7b13dd07d612c825b09c232dc79791f50bbe1ebc2f485eb07f61b6c5fe81f5000e0fbc1f884130bba03ec014886b250d2ff612c825b09c232dc79791f50bbe1ebc2f481f907f61b6c5fe8ccb1c262554945947497fb47545fe81eb150132de12d91d504b207e420d81f506fa03e40058289283d1ebe12c825b09c21bc479791f524e61bdc8418e370bbe17a48ea85590bd607e41fd86db0bba1ebc6e5913b10224a4458c934b27ee32da6e5ccb11022372c726d2e304fa08449eb4dcb931e26244cb929521b625243088cbd14691ebe37886f71c6e) (ReplayFast.packedGroup 6 0x28fc5068a3124ba286c4e087710b1614d46c891651776255c4ad873d068e2dd448088e129912a96a5594ad027628dc1e79547138d119e4c889971ea21bdc5fd84672aae204437886f713021f3c00a8f172a863f3c4c489851b4210e44bf898312be26341378d7915493f3e03882ff0b723f3aaabc5a32a652fee4078bfaaaab21fc43e55538b1a16544b54b4b880e0abc156804f03422d2aaa8c18d00152fee37887cf1ea21bdc3ed88112a662fec4eb954f93d649748a74bfb8dee1bc43e795491e2e550c5fd554d93c252648a7554b8f9e54ec19f838516f248f45034b798f9e10e45bc553b93c654ec4f2554993a2273c4e6953b13a92fee37b879b17f627ec4fa89f7293226dcaa3d16b1b212fee4c68bfb12aa551a5fdc6f71c4219843e78bfb1e633cc44c4554792fe2e444c44bfb95f223b41378bfb1371551613d8e8527290dee6c495432a8a42042ee85d5022e221c6a5837b036a2bd48cf5533aa661602aa1c2f32a8555166c4912b0b0e4b8449a91b70bae4c0c25988870c06048c6bd55439b1209eca0b953d8f9a418434093029ea326444cb880f10221bc436d8f510f9e54f411e954192862bdca9fd3970ef62f8aa9ed1f5085e08f44a489130f2a264a82fcea521e53d4637886f70f9e54dc36d823d12862bdca9e8f5114024ff482f4f518f9e3d444ed8cdd146a477491e553d947a4dd482f4f51880e339e3978f5119cd54ee30888f2aa732be45fc5537942a278c4e78a11141a54aca9b4b6da576263c5b68a0113c22734a9695378e5e45325b6c98f1326101c95d872f16d94aa6708897e9eeb001c05344678bbe2c0c2d88467255215722b8cf750ae206ec47182d904ca23b29c9d393139d54d62d38b2f2a6715fc84091b6aa6324544ac87feaa5f1dec50f552d8ef62802a95c77b1421549e4899526aa532b2c4c7552796d226128dbc5d5236e1772a63c05b298d245e3d189171249227e137833f09f60e0c44f55258eba06b4357552395321fbc0d886aeaa43142425f538180124e045a1551f943e3e544bb551d946a05744bb551b99f21fd2a8cc029000e12d407d85dc99ab087466a551787063e52050c4832a2e028401655179e56002aa8ac9bf137226647248962aa2726a433089aaa3af143428491d6aa2337a48c485d497d7011c5f585dd09ae175aa87d0a7110e4ddaa86c21115014dde25d90a726ee483aa85cc5f148554263e58699055953c633a94f09b3b19a46ce55078bd647547bd8e6304221c7aa82c4b9125d540e21f8ab9887a2ae2a80c1410296036289ed13d25b153fe2eb865d227605bc7a5513d8fce1fac89e8735067e27c2a7eca4529f728eca7cc7350fcd53be70b94ef138d53de50a8a23178a26c21ffc1dd07fd53d6a43800a998319d466052a9827a4aa2a79c4d70bb953c638f90190d5d1ece1af87b2a8cb352c660523d8cc21fac4a4890928ca250c44c88db0b2e101c5728f7f0a9215443a087c70a720c44187810502fe48f276bc33f1622226c27d830f0e4e3b5aa77c26f11d953b665e8a22a9cb53944fe4c218b9e3082a75c007097d53a64438658a9cf158449f82b1035647527efcfdf1f3d537ea6f8a1ea9cb28ec5068ff11435538e4ec89d1139a4a5c5e154e1941e281c6c389f4a9bf27bc51a8977138a057405c54dd9b8a002aa6dc1eb29a91bce34084bb0de553665208ae51429535e3e68cad81f232b484e54d58e3e1f2c19a4fab80363eaa150c2a11b09534e32094caa9a3288c4f28b1713a145be8b78a04a99f286451189d11d9e2792a66c0970015532e4f48b1713a908a648a8c770eea434c11487a2a993057c26854c780aa29daa62d39b0ac1376e6ed8440916322c482f54bf8a6a52faa61cedd0ab953060f5909ca97f37ec70654bd8976002aa5dc4b315294f56037884c9aa703c46a9917aa5b74f5496d54b9895612bc23154b784f638e487b8e2f0c5e18c459a522d81f20a2c91654b5a37e4752a59c13b146d52c60f9819e8237046408d82ae9a2f345c81d540b92ca259ca058978a95f25944b38b1712f552b6509813b142952ae510813b144548f641b8e51247a205aa54c74720b51ece0f381ab0f6550ee144943aa94f090c19754a584d2212aa51c1e3065952869208560a93f14d44dc549d800a01da757cc071d070a2c3e64821953217342e7829386ca07ac9b987cb066500de33087ff12ae255448488db1226226c34785510a92434c01b87c70a723abc0be88210526016c4318e82a937275413489a6a93327dc30889faa907266c782899c97cb0a0c1cf8a59a3d24762487cbe514b2243a916c0652459490e39f87e68467101c33086150c2e165ca418f7f04661d044a4890911b6490a119c661121e351441b88430f025264488895521a608cc3ff5499880e241c57c92429d5f1f1c29d8f9f02fa05fc86987fb0f020c54187883d020e3aba907c0090d02483aa4bc681097624baa4ac9d9162e27b28b7c9cd162e278282dc4b320b53c561458f1522de00b2a49c681097633047098472a2f709f48bd8020a90b1ea431f8a8509da234e4699484a92308bc945548f81f20a2c78a8b15066a5236318948b83e200b26e2c68305123712a44d05b1a3612cc8f4548785163c527fbc38b1fed521652d852102ae190aa41c73f1ea25192a40d1d515113cae34084bb1e5551f613e905523b1))))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c76755a1942a25ac4f189a128123f8c77b47b7a4e65664aca85890f6e16fc759559d939625943088f8e9d673acc4e48a23251225ec4f9900f84de403a759d54f1b423accace914f162e18444a7896d2b3f20bc1748eceab3b27948b58b909d6726ec4da916b1d65566e33084071d511edeaca95991b4248f452086610f6d48f6aa6954f2a761b7c91e5599942a281c4f195978c22453aac9d59313a156564ec8a47250a453c4f6559393be275c4d989cb2b2345ac5bf5549aa92275a91ec33f24792e865d0898e860f28544e78bbb1371028618380a10bd21f6c2ae85d70ab6044c0fc8a73284d563e4e88a0714322794046896caabf26a439489aca217442c50940a1860e202c18380a10dea557ca93556981464182a93d27307961bd4710880d0de24cac36d84832a46264496dd06924e655a4334952712ae4e0c68192daaa471d2cab25503aa461fcca844483a656562a050c3071016120c95d80a1079553864f589d7135228345188973297f0e140465499935628cc4ba89ed28ab4f8c0464eb7939e268450589e31d6e31c470c8ef697b7236c4638b75120215345ed8476a8a727344fb9499297d387e5038a0b23265382241ce1f0f36028418386f9090646fe405929c8907120c2d580a3236e15fc1f9850500160a143e68683237d4ea678b89d89f431f3c1e54ea99602152270fcea9060e202437c4bdb9d321914027800d1f4102860508990871f4ea495d828f101a202c710838f13fa49745068e1f14350e3e95d8771041627444e68bdb13a9082e3b886611c42340c4ab8b751226538435e86bf041652644fb89b72a061342105c8c71212101c572838f0d16082c0be826f1f3e21929d4c80913ba28fc50186611012284c95d94ef1442238c2c68ff110160f3a541d069199649cc147945528a64ea4541807f2b1e1ca47108c7112ae25544848b7512262464a7086bf159a297486f81d915c652644fb8f9f0add563e4e889cf139a2754ac4c61103154ea63b889e113ca27a45edd1931b0d028618388090df202845ed8995101a563c24185ab236e15fc1f98505237f12fc00e85ed2276175a82fc21f237e56241564bdb81420c1c405905f1caa2f6a82fc27b05e60c1c40486f90f9a417c24191b703260fdc38a4e55a4e62024834880d05e61be436d89812b2202c472a8ccb0db631c44ab8b7512261afc0dd8aeb00fe261c4c690c99d32262272ad273056e27944f189e913de39549d4858b1506255c03f90c8ab23260487981a124e6260c4c7899318e21ca44ab890915c52f6e183880d0142202437c86db13ba284c4f88a490f9e41a4638895716ea244c5ed8795037610bc57595910b5615faac8c07f14423a644058a3681430c1c40480a1101a2654aa1958f930249ccac6c983131e3cc44bf877118e21984700558b85e64c2464b5589808a01daac3cea512e90c1e1838990ab0b291c50794fd1292250c5ba8af719fb28cc67e8a1d25823a64858c3812161215e79889851312215c4c944678faa2622183c30708ce26043e79424ab073f9c4cd48578cd2215c5b45581a4e6388478b93eb263627543089258aaff04ec5098a0320d22f42abec407140555eea55813b295a280c9338bd0aaf3175c2ea908125c154e685385d50f9a4204341921300154d0e3e79342a52b29045028a232aee54e20e8d011258e1f9c0e8894b147e27f45189295147955de3b88a4caae71dc451f556f8bba24bc02580fb276b00a49da555d947225ec4f989b126ca02329dbc683236e161c850850d276d325664a89a8a9ef53dc4bd555789ca1d9a9a1d3eb132e246e09d898e860f0c1caae932b2ade1f7418391d52aba4cac0d88e630dea555c31a8fab2686119c36d957300d6002c33b95190d5e11843938e05093626544c992570cd236743b5891b2a4f549c4c4557592aa24646ce46358cf218d2ab9c1b1246a46fc357557187b62052ab7c7db0ab54c2634c869526114de62ef85b10ab54a4633a950f07a10c1e4cb830726f2557437a84670db64d0c61ad2bb20d24a444098dc3085e26544c98c35122a2564ab6cd0313014a4695d89952ada27d44e68a01136e1cac1379290aadb2654ab5d56b13254d0eaae82f326850c1e4cb93792aba1bd4233898524e62604834899528da262418389929f0b38847c290692ad21cacab3956ba1122632183c66914ca244448a8b111232256462583070e0d34469398e2120d23e14ab4872b150601fc68889fb13ee2e146b34a8395d62c640dd838126622a0a688c72b20d2388462f91b9129214745ba89131a222862ab4d27328a6287c3e191909f0b38845108e17079e3e129bcd55d08ce4de2ab3d49922ca26da9bcc67526564de41e855658cea1abc89f81af26ad558e71089dd1442385c50189c7146e0e4c5bc55618cea325a82fc2f320bd557e3ed95328e2b4c0c49f41d1827652b47bf8a0281431be42d5857f0892113468b848324d6550c6c487cd236e02840e893030e2a1c6c10983ad049a098c10b821905655576aae8996aa731f54203858d1b0e54e4488555daaba263a2b8cb1900fe15c28dcd1b90fcd5576233955b82762652aacc07f03762bac4e45419a8322772aa3ce212a8e27f451f8a0d146249747c88a1aaa8f52aca56813b14060f3c4794f51947e28f45188a1b1a7334e487e4bfb902a1f3c1db9543154a) (q (ReplayFast.packedGroup 6 0x2c5c4a4954111b61d148568bf8ab5b49cc44e8f171c4227544e894090c2225245ba94e2ab5754fc51a8ea712a9568e43292918cd2264a8cac1af15a9335699188d5a7824064391489d8466028423292732b46261c44e89d509960bcc13d911119a9132e4e886110b16272c94b89b31b9a458c4ab895512b642ac46d8b751622240433a8ce10ada1fac80589db099610fc1a7872b11a9227605095a3113a372e2df82ff0fc52276ad1889d05e609ec66accd5232a175a66ec9e5136a14d48558b90913b496c050823324e6568c4c3889d1b422624960853512aa42ac588867528092276ad08cdd143227a44df8535067e0e0c6e5951704de197c334888f146a1d1444e4cdda5223016ad0925b2a8253443f58b170a6a33744da86690c223012ad1d27304663c5c4e789d513a2272c4cd94090c22250c7c78af712ca44446d15599ab32282a7b8d49b26a627a47b889a6ab4325c44b3959712d9567e17f80909d1f0684747559d8cee1aa2acac11d02a1564ea8b897091174f144dc89e312d60ba45058a0713c626e44b58ecf1116545a119c233132d3f2e1378fca8467263c1198990aa2f09bc1749516846708ccaad5587885e144c2474233901e08caaacc13f02e1470617282e712cd46562ee888709ae47048ca8602aa9b276450789ed1356569c4ba55498cc2263a9a1c6e113f933f613789b51d9e258a119c23319fa551c9a19085a92a42129a1c9972a8e52cca0c9343226b0b8c17f913499fb08cca598cfd102952ce51c8a31296628caaa3c2fd05ee4ede95d92ae99fb08cc05093b713b229145238a0f147653f439a89491286253446d8b7515ee240467e89ab04d23774aa387bf25763924ac355478466291c5078a3b29fa25245ba894315ee028467e93a89bbb49cc50e92850b1614d48a2856d1cf2377267eca4519fa1f8c2c485ab13fe4f9683687c3197133f667e93e4a76f1f3c11992af04664edcaa389df142a29045119289149a55dc33085350ffa255c5ba891310ca444c683826f2ab14ede11980a10fc616ac0e893b72af209eca9c53b79b1202843f185ab0466221caab920f00160a043e693b709ae180c56e9194aa8f08cc759954724b65524ab98a1b12e64974740ce811acd552611994191d6652ac09d861122d62feca2155478466551c05094ad8b7e1f8a759d4ad141908ce40882331d665254aa4898ca92b0b8c52393e3292a568c5888ea50b5e0bfc95d914b161a270aaa4c7cf132e08cc40883cb05c60bfc89a8980aa6f16ac7a58580a26b260c58b894f105e3b4c4af4eb3846620443cd9273210a3acc4c64fc990ca3f22842d2732b293ace7598f172b26560a759c2f305fe3aca7e5cfc917af223c5eb4f7185d63f2a6e5c26f11da22347454233931a20441198dcb1ee227645238a0f13da4f8ca4a89ab04d2446458889751d4a16bc95d89c305ca2c327b8c7cf04660f2a6e5c81124e6372caca4dfb9bf625526e5c23310221e6c05087e324e6261c6e585bf29c219848429593133508ce4088233226a291c9f1949512862bdc59e8f71143949be0ee8f9ea26b08cc7b89134a47b27848e589ee99ab2e7c15782b1256633527b8c0a10fc616bc2d58f712af144d6939881104661e6c05087e32a9a3acc7b8c5d7173e505a6e5d23d2a912e7e021811300ed08ce050888710224704119927325ee4aec75282d12812252446d87cf22690b4617987e30b565672119c81105a208cc4c64b6d8fc6162455942d1814256549d482d10fc60b8c17f95a285a327b444391c10fbe16ac2d795a312ea567417489c28467260478b82d1014208cc3f1857f110e20448e0904f2a66345c2248ba91ee2137430181211e8649bc809437b911e4aa2119c2d1110e20448e087df0b5616bc1bd89cf13be275c4e691cb1efe276c3938b6d0466266a5b6d20f1b12002c14082af0f9a4c0c6e593b686f73c5c408888723820b443ef85ab0b5e56746d0837b14824b644f589c112e6567c4a7437b86f6265a28cc15d1b4222bc47e895710da0f0c73c8647072e340c19d833d045a1464543437b85a20deca9b4ab384ca1f1c55982ae86f7204444391c10fbe16ac2d7959d06f62e7c6bd8b6d024201dc21780410b0d567613d82af024201dc003921301461e4c22e8aeb048e00a41d8553785a216ac3ef881106f654daac9d5a113a2277c94b89d71396162c308916b28121ff459e89490f020e3446d8b751eaa2c8c3dbcf6f0ad90b463cd881105a2568405087b71d661f8c1798f172b0656744e84eb3ab42564c92d8eb32b411ede3cd881105a2568405087b713a2277c4eb861122d642cc6d147b78f6e56a617f8f168f6f02843f142d1ab421f7caa687b713a2277c4eb89cb12ca18448b58f8f1b9a0b44a4147b7ab421edc16894e10cc24212ad3c26922314216aa78269210a4dd2aa7c9a31362565c4ce42d1910e470413d82af055a04841688076aa9b16fcaa485bf2479552eaa6954f0dbe552aad0d599139d08ce11989cf13be272c4b2940926272d147fc4233ab4208cc4f99365262508ce13494091292236ca9d911912d21b7c119914eaa7727844b380591cd94dd6511928913e63e3c4bd5085a81225244328535210a279291ed5992a7629049ba923caa775664a9d8a23251256964798a04aa77553491e83852a75568e4ec8a47146627b49f18975292a) (ReplayFast.packedGroup 6 0x6fc16080830102070469e84f307c2297a55ccd0312b624044ab891316ea223c55c89e92b2626fa55cc5350c223a6480586410ada145c55c815d11c226d255cc97512c625cc36e8ab921a53a4692d8a0b140e278c4b58a110c22424487e4e81946e27c44bc83cf212231c2734c5ab0b0250d42bf4e1f8466202c6cb4dab93d227bc1bd89e09ac327c41c2910a9a4f16bc3f14d0f8466202c9a84d0ba4e63c5a61aca0f2a56283489b8e1e986735e44c1437b8e52421a183c80904650a6eac789a284ab349c5034233814208cc14d82550b4e204c3f18581101e0b8c03f830705e60dec33a95351a2e1f321bdd2bb20d22604681837b12ad0c1e14d8233014209542d387e30b020c1c16480a317af41043e64ac78f9e283c4f689ab148a25d4521887980b241da183c29b04aa169c2c0807f0466028440787e31026370c18386752a6a1f34024828d03221ab435584790e9e37a4a7f4307a576452c171931d27d64fa4183872b1396266c65289b2860f41a495d8ac71a063a4c8a6895717ae0f1212ac255060e15ee17b91de860f095414d8233014215ec82787df0b0215fc183912d2a6646dc7328d17089a2d9c6644307932e0284119829b04aa1f7c43c858100fe15ec17f82f305c60c1c6194879aa1e21e2619d08504a90c1e4c092bb158e26344588306958f36844da92f5181a3842458cb171fc63b4a2bdc255053615ec3ef95328af7205414d85ab0afe112411980a110f215ec94648798b0219d43a287cd0d5601240c8800a8af7095414d94950b0201fc2e188791d4a560c3e78023139e27542bd88b090f34aecac18f17139632bc4d9457b8b320c1c4b24255932e26446b0829b0466028443c8255112e1f8c563827b20c215ec6194ac79022359461a889d930a1b844ca4879932e26044c880a104660a6c6b28255102a3374433c9930f9e1deca068982860f1f3c4b395ab12ed0956946829b0466028443388111aca358483483b70fc616bc2b2830725fa22744ea8a3329362eb451b8a3506861f3c370872b0cd2312c5638d0f129207740ed81d904aa21947488878913b342c44e89d89ac30a6c11980a11aca19d4a8787cd15aa0644005804b00922c5422e85869a174bf41da89491296236c63b8dab1c921efc0124307814208cc433829b102235944e78a0f141626844fa8a1306861dc468586752a1e1f3456a819100160a1c1834d0b9426284468587ea90cf0a6c11980a10fc616bc2c48d650b86219c40a9541116255744ef48b1aa9a22c44ea8f7112e122c63e794091292252c4a1894d129e236c48e8af7120220bc73c93f91ac2185c334877b27f622c44e58ff912c922c657b87ff294a0e5429c8a5b11963a440ee8bc8913b27749a489da90cf0a6c11980a10fc616bc6b28a15139e283c50589e3134225ac9a9815d05d62054aa083851162284214dc89d1026265c4c480a10466227414d95b110ce2f6617e898724e65584834898d0fc6162429a8d6716db42ac4ab89550cbe236c4328b1118aa2db2433c0a10466227414d95b1130e0bf427b82ed10ce27542c5861116df024492c4867814208ccad889870a6a49cc4338a33138656cc1378b910cbe3792433c0a104662274ad8898705da13dc0589273076e1dc4ada895712aa256c5ba8b111202219c4c642ed93ba0bb452245418a822f6244bc1af20a5219e75e858b0c223b7ca6444f78a6a49cc92d84f713b227544ee89b312ca18443b88d250ff913de92d853509ee28cc4e1928527a22bbc5c844f7a4b649cc17687712b6a255c4ad890109ee09bc4b189bf0c22457a27bc9570a6a219432f90aa85db14d451b89c7079e56cc1378e0f0cea292214dc89d10264a3444e80a104664b1493982f70fc616244098811056e0edc5b78a1d140e27445108a191346219c13483430ee225244a1894d11b622144898af712024b041cb87fd1e4e39e476a8843108e225c45f829b0162444417689f71cd2147477286468537286450385c112da119402c8e4905361f0c27b8e9102fa1b0a5b7c89d04664b14409881116de4444ac043e993fe14741f44b6f913a0284962927305ee1f8c2c4881310222dbc4d089a712c23a843088e8096df22749398813102256e44ec89cf13aa4a5c4ee89650c2239243b88b6eab73227493995b790263c5a962c89d10264b12ad7c403106d4b164cb8233014256c496286752b5e273c4ea89d12b67162c29a861121564ef46b352c5a2964b14ad989d8a58b56dc9628a1cab6f41a4ada895516224d52adacd6714de26faad9c9d513a24a5c4ed86111c1d4b164dd89a32a5e4b12ad8c811113956be92b8f16913b265c4c08983113a203c9398991281a1dc44ca55ad80b2163c46d888516363a3c14e55998b7a42ca749c9af1d2626b4395914caa8319d43a2953f8d521aac9918ef8a9c747041748960913b265c4c888152b5a49cc44e8e210466028466e954113aa2744308953f15de538aaa0c0a104662274ad68cdd24e65664179827b0fc61704aa08986ab571deca065541a4e655044f2952f2819550693980a12b5619dc33c95410fd656bc00555ab8a6a49cc71090ab2a7d566666e8e212b32301450c89bf0a6a09bcad54cdd8cea1d1435486ab264606c40d7919e980b301466e8988980b1f2c33a86770cf2550460287eb00160bfcad7c337215b018c1574cdd99ba))) (q (q (ReplayFast.packedGroup 6 0xda21dca0f1416278c4b586510ee205743238b3718e10e3e119800d01420c1c40581dd1c3e02041bc95432a6616bc2c4828f101a28dc4ee8a13147e25e4501840713e20e1452291370cc21f3cabc89c7153209bc17485191d5207fc484888f1fbe2b921bcc5ab0b021f8c8db904f09fa0de424c433d80b2101c41443158d02429c25d920f0f9a17bcab7420ba7fa27ec4f0899f011a25a20eed27304660034406830701420c54710860f253a077410589d9141e28cc50e93e3250a27fc51d833d0a3a14d496086e3080e0bfc4ab8bdb12b5082e1838233001a0c54050860f253a550c40681dd122e0a3c939820b0dc20e3a105c9fd226e082a19ec30704660034406831503ba0284307929d08760cf248bc9cf13aa27444e6958913ad077671081dd1489183e33a874b0d523354355431581424a746e580a10466003494e808108ca49cc406830724b60c5421d833d13b227544e89297139625944d987710c2234948d1433da4b649cc6d0833d2582283c50e92851386255c29a8b7527a110ee0508233001a0204aa1433d8ee2496c9398d0312ae25644ae888f122631dc41782d10876279450c89bb174a286c69e826f1a3e397c330833b067a2f4c432443b8ee22ae218ad25b24e628dc4ee8a451426385c51089f112f20f3c51f866102ba3c144ab895b11b62dd443289011bb215b413a82770c8a183c21e881b213107ee6b089dc810319d43a594290d55003611980a1101600340408ea50117349c95d82ff0795020600682331016203418380a101020be43f185890b7e41a457a81fb1996022c169ca3b141e0b2651981c1948a290c1bd89fe8117077404581c083f709ec44b9061012a410464b408b83ba41a49398ccb186a022c50f8a1914360dec4fb408ba4e6077461a808b20d231c44ab89130a6a464453289fd0dba2a0a0eeca3713ba385c51089f114060e145bc41c193aa27444ed927d1399022e4f489e52326300a042c38518e239649804081a4e60204119880b101a0c1c834808513b2283c51989ed143a29149f192851486270c681858b0a6a09bc4ab895512b62dd444d89011d3215b481487a9011602242eb80dd06220c5419d81db03ba20ec543843b103d02160068d0f010a567c1198307101a202c710889d25b502160508233060e2034405800d1a1e265417f94ad1c420702006c0810466202c40683070bfe0284042800d0aca175c2ea8e9109360adc05d807f2276011c052801b022a41043fa87cd192e1c9c164828505a60b5449b87e31aca07ec5a18589049a093c8348b1b1a1627644ee87cf122d342e68587cf2931342e6b090691a16245c51989ed28aa26aa48bc9170ffe255c4aa885b12323674a2b4917a3ba4ff46ce86e1122d342e4ba89772aea502a58dca0f0f9e3ada05dc58122aa161a006c085010208cc405880d060e0284939925b1c123a0468589d9139e27544e89297139627744b289db1336184487e815d00b20bac637895712b6273446d885b16ea240458d80bb0ada19141fd800d085e4002740c2f304f61f8c2eb85d5192e2e7c27e930b055e1a7c7b694b92095342e119880b1a153826119880b060e3a044c483070466202c939880d1b424b044ab888f05a225fc5ba888f101620344af9517010e3a644f440fba4b6385c5108979079e3822042c08101f602142eb8b9f282e3a42749c3f70d093a46a9b9578810b03ec040808505e609ec2eb85d50f9a2e7c1fb868503260ac2042c2331016496c9398ccb101a0c1c8348e811a06255c4aa888f05a253bc04289eb138225cca8b8a1a810b340c4ab895913122dd429a80849d03496c4ea89d1252e27744b289b313b6184469290fc810b02149428dffa7a2270a69ec9e5143226ec4b682e910d9021648988ef0dba2dd429a843f087a2194137827504ee258c4e2881b010a1ca41148a5a85a3281c4f1896b2a2e26e207dc081046620341838af50bae175461382d1003644ec07d85810b0e00a42d590c295eb46fc11942d181061fd408a8374810713643b140818466202c406830701422a643f987ef1c3e020417f82d11a4e020c0d88af50d55020e041898085a30bfc3f98a9904f61f8c15682af0356030c8304083a0d249cc6658d0312ae261c0418a1d138614d413788648107261c6ff82ff010652b40e0d2db0dba4d0a041d06924e628dc4ee8a451426385c51089f114920f3c2c58c711c1e255c46d8ab28103387c11987ef0fe62a642f6880b060e028404081b10d561ac43e58677055a0acc21280130fbe2e7c2ee84fd1992141424b40819c3e08cc3f98a991016203418380a101020b444c090692576368468189571212244c041898713223a040e085970b320afc4b941c19a06255c48989091d0207044f58d3d13dd0706681895b1202255448c89571226332c14781ff16660702740ca31146a34f652e82be96670574323851d131e0afe477842f0afe16ac4c241c19212258c4bb897304de1ca456686dd10ca49bc3464083a0d2340c4ad890112ae223c4aa8ccb146e291450989f112f229244e3859902ba09bc1748b331fc2190415f8fbd0c2a2ad2040c7f30bde202c4068083130241a492d92731d020204748408385e609ec3e682af180e01da040d2731b42340c4ab8955111e244c48c8ab9143a2e9450f89e5137625b450d90d311de1ca4831826f05d2) (ReplayFast.packedGroup 6 0x5584521944320d20c2227bc9d9138638049dd42ed801a18142b882fd101a204417689d1139e27544ee89df16de162c92c941917e21bd427b42ed901a204417689970e7309ec0068d8d101a49cc6c582fd0c0a1ce451094ab0ee2286c3fe895516221f9c3f58c5f0e4e0cdc50f82ad0cea421239cc80d0e722fc45ec86db18092fc637a8bd88e732034939800d0c0a2feca21901117090bb64068997131200344088d8d101a362c3028739130e14d417686db0dea4cac71089951f0a53c43b88c6f0e4e559a176c53524e62a9471082ed0ee231bc3fe8e01136d2a96acf84f68e7349cca598aa51d66270429a826f1bca2e422b8c9a30faa0f2a265c4cb13210cee3338f9b103e20dc430833b1d823412265c5710f861ef432f800d0c0a119c33086690e7227444cd89cf13aa275c4ed858b099627743b88c6f0ffa273437a80812156277a265cc9709951ce62b886610f8a1f0c3de800d0c0a119c39c8bf1102a263ca93808127f2568c4ab4c05aac2344493f4bf18f7a3c5a39cc6610f7a00343028d8b19ca2fc440489871caa1bc439c918718091ce639c8a22980b1ef43308e55131a1bc42c58c05132d3956520914f13d52fc63de8809236115c64c885711301132e4d989d1139e27543ea89cb252e0034302879b1012277c6d1838922d62de44eb86f1099515c6233898717e226240068d8b19ca15c46c6910d12fa0bcc8688b19039e00140cc8195177a360c03680c30fc6205424191bb1ca944364d789f1146e2c641c28b3d00fe43e64ab907d96ea3a625f8c989131a119c00689870ae243e429a907d1b4249cc30285c30b164434a938081132a2fc49568b79016e255c4aa895b111e2dd448c8901130a264c2b68e4d087a444c4c1959f1af231a44bf511384ee09d4137881f102e26d446687a926962f22886c467001a261c2b892730c0a563493992ad29de255287cc53524e618148a58de5290541f62b88814912725cc44989c0a01f25fc4af889391c2224ca8b4ebfaac2550a559caf9162223b462a8ab2979b057475f4571801a20246c58ce524e618148d88bcd163201fc2b88a2314724d9487c91128ae32c6403f90d104f60bcc93987390a6a403c710856f11c62c448b784390ae21b6c36f910d20f9403e37b87e30b7e428c0c681ce979b18145e6900f236f0bfc852c6f72959403e6d0900f144628e4502853516f1403e39c90a504de46da5e6d25b179a288c4f989c9201e25ea5e6d25b2b421ce429a8bcd236f453c4da51b1aa9e269a8c3c2f321a2443644b81ce88cf119c8868980a2bf19843e18a1b147e27f42c68c6ea2ab2bbc61a512d8de25502886c80f2185442e32790728d731ae47d450f18ee2434e3708b68a14b14d443e88ed10fe255461a90a4a18749cc01250a59e0a278284cc7c3149a31bc50250918ee222ec3fe5085a0321c7a83ece211482552c518446788ce26425b7c9dd13aa162c4ef8b6f283141de75f87e6a0d72d143f3446788ce008c4c0505d8ed60dea829c985080e4fba822c00700120a32814c4df0a5d407e005900d882a38c239cd14f13c9069639c81a515c5145629b851482af1f540ab43098e560c227f1c2891fc53f2e3e98fca9fbf1b9c7ef4e298b1638a207fc00501fd02de3ea80b69ec700147b14ed58d2e3b52746c14f1d190a4e3a982929b0f1b7c6c34db388ae36ca800c68126cd3ff629b85ca97e31e6c5f84bd3862a2f4a7f8c287230d2ae61b08ab880230bac00847c98fb21f22691c7cb1a4512265d384889fc74a0c93143138f8e0c4a586c7d31619322e54a8c8a9fbf1bd49534d539aa6008278ac0f91e293ef693990a49c5314d47144c6f8fa231ba7c8cc9b2b152de62c88b7881ff478407f4f718fa241f27b4c5971f2102de21f80b6908b1f3c4224f63850e55a276ac67326113af6177954484531b7411441fd88ae07f275bc509266916a613e85a89d23051496f4e8d804e48a2740c121241139660489246990b1f3c6424e4d8b1640a253ac7d914e9387e13e8f6284671f3c11941dd8fa20772708c6752a0d361e3ea8d869c13007c7264dcb8ab2509a6d9c67d262135862a393169a7b0a249654b698faa2da2692c5991ff9347600491b09a1f09a48784d0b8fa6468a66ac7d1201916ce2d993d499830bc4a5b4c678f9e347261ac58d1fe12fc6359906897b74cb45544bd384423da25d2c5371c912cce33f8bf0963716448e94af58fa6384255cc27b20d52a0e0e58e7a94cb1a0c6d94917876e538a414c6792a491ede2f4855a8eeb142c969463d8ab2417228cc67318cd10ee18f9280871f04f49ed437987de407a18ac221208906f6542883714b606f440b43078e963a320abc1570c7a1eda15fc61302ae19020dec775037a1afa119c38b0f0220120eec6111a3900de3a28cc0801b02841198307001a203440581dd1c3e02046c483792a6616242d787df2a8655e43f987ef062a0e3c4c68037139e272c4b289cd13ae002c0ae84070a3a0a0415f40378466003440680a1060e202c70f808103ba36241bc95332a8655e454c87f30fde0c541c7898d257616bc2c48da1087654cc3ef85af0b1200dc4f689ff14764d5c4ba84070a3a1f2c0ae82bfa21a20a201bc7711a06255c4ad8913120200dc4f58b3312e500de3b88d0312b624044ab891303fe170c36e82bf11de101c60a84370c2e)) (q (ReplayFast.packedGroup 6 0xbb43088771205a062c0ab89131a0e06ec5ba8e9900fe223c36e858b0cc214d43088771192210f421f8c69002225fc4af828305f20b7201ec03d132931a6133838905ca31a266acc071bc1004646d885b110a0042128c2510f452e0663d8b831acd20764a487e68f9312ec239440589761c9211acd210015055e330858b0a6a1b74648843f11fa24a44ab8e4d046633544218e41106d04de4439556807b20243cd82ed046a00f44d589a31342269c4ce89a9136245ac5bf8b3d1ace26641c09177050612e40ab908b01f2357c197403d880a49cc09b803d140d04de11a92730f9214d409b89eb146249742c58c7b1f1e25244b988db16ea3384a72856d07f61bdc29385bf085e123a09bc4e924e61e6c1768305026e26320abc4b90f0e3614567800a826f14d42c5813713da31ec4a4894311b63d5457b881c826f162c0ab916b167a3ab409b88d3a0fa23f23e4c23505da283c50589e3141a353c5b784b90f0e0a0c5678d850016422c07c8d5f18f60cbc4a18381170108d63cd82ed046a18e46c58149029a053c5ea87c9133226ac4d189a1134e26744d4959113611f2617682351b1618e40a4814d029e2f54093860511a6291c52086610f9134461458d4d045e448c0264bd58506448417048d391a6281c50c89e518f625244a188db15ee3fe45be896d13760a0ca0848d3a4e61e6c5ea853511a627ac7db8a3091a714d47c28535060a19844698d2102ae27a472a8d11137d055e29a858b02ae02dc8b58b3d1ace08dc6f388a697ab49cc5078a0d0cc22f546908b6f1a230a0c8d042358f360bb411a89ab134626844d3899d135226c48b58b7f167a359c4cc83810ed245dc14194871b8a1a3a11ac235080b10145204a7b85ca223c5ba838720560b049e3856c880b28545238661080a1f22347cd85001510169448a3914464dd447982f9214a281211ad2731a22380401eca1d1432279450d8c7b0cc225244a1890911b6223c57b8ff912da00f44dd82f9214a38844fb84070dbe3dfc202868f0e8229ea01ec26707120b9472a8d4305821ffc593803d0469380668892730a6a38044f58a3124ba3ede2c5912518f625cc4a4894d11b62dd44808ce129ca15b431f83fb0dee16fcac34e018a6a49cc3cd82ed1c023e1651989ed0b1631ec4a4894311b63d5457b8471103b33845918b3d080e0e2c40e4e018f3638044c64efd90021ff41c08ec18ed2371272ac2671f913806330861111a6055c8b58b3d1ace0e043b48de7290e37144da800b050636126f3cb3d0c2223cc29a858b016e19841338fb710ca212c35a839911fa2414a3b41578c22162c29a8c7b1292250c4a688db16ea3d5457b8901164608cc31f81570c8134461768a07141e282c4f18a0d1a9e2dbc1418d8523e22cf46b383810ed2521ca6e4c0585f242925eacd111a9e234e469834d180a28d45ea8c66980b31ec4798943180a2bdc1194d4f9416278ca958a11069a359c5eacb8317a9234e46989e89a2327ac92e8a3d23e2319a602c5350b16184405b8d1104d609b440e88d3980a27ba40ec6110b1614d463d8949129a236c4808dd919c220744694d119096383c4a187ae987351144aa47c9944628e45238a1513e62724944838905ca099c3e44c05a2d60772600c02701ee175c2ee84d71abe221c301833302423c545f884bf001207da5f8c4bb03e6002a5b7ca071416278c50a89b923e22dfa35dd4ab143519ae9d689c8878f26044be8b6f1016264400692730c4e18145f88669101e500c4ab895516ea2c4433582f3172a0f1c6028c352ac2287a1e3d561078d19ae5f8880f001a1814939940312aa2c4433589e5162e288a335c9970c0a500c4aa8b1112ae2dd44478bfb0cda19ac4da89f10d76022440b8f0e8d771f0c2ba86bb058d2fee5888b1697e3003493986270c0a203ca01895712aa2dd44898b1117e20bcc5ca8bfb180a30d44f28a2314420cfc27d8c4b0e4e300450f4c05940628144f0833f09f6312c3938a011803559433a932310d52fee5038a1321e227d25f8c80f001a18144c389890a6a49cca018955162213dc4da8bd9962e27225cac5bb12612dbe5b789ed172a202c5234b9594760034939860522a21cd44078a4496df202c00692730c0a203c4cb914f0e734eac4f544f784de379a265caf916222e5467043098cea3bf2176c467001a181426582ed0cbe1ef43e187c5101a0c2427b8a33141e2874523858b0e722be45888fa519c21f9c51d83fb0e4e1aa43789565154b542c522473991c6255474c93bb216220022b8c72b1c5646e227bc4cb08ce0c2417e82ed101a197c00686050cc219a46c584f71446285451c8a411496162c4088d8d21321bd444b8b6e89ef119c26582ed06121984006860509ee15c439c898713a227544ee89d70b162fc492c45718cd219843e187bd0cbe15c44e889cf13aa2f644eb4571801a36344068d8b0cd21f0c3de865f0c0a15c45528a211376287c3b891650e4e3fbc43594f114ae1c7c259901918712a964c3800d0c0a2f644df8d9112ae2dd461a89fb0dea2a925ecc00d1b1a362c302858b17b2558c3b88c6f232256ccab3932b0e4e53c25ecc6f52b652dbe6008daf1a9e18e456e814f02860f6a2b8cbfb199513de40884ca86130bb43de8f1713350bb6006860505da283c50e89d9135614d44068a4724e613dc4089585148a) (ReplayFast.packedGroup 6 0x3a4c29a8ccb051e2104397873f0e8218444f78ab311e645ac47188fb046652142b64841a4e614d44f9928914964bbc05b87fd1c1e1ccc398895712aa256c5ba891912023a642b687a9007610f441d8837108223240c48bc89d2714d46658a31148220648168d669bf306643e6468f8d1e28fa468c3210bb63a4c3e6468f947628c452089fd211228f2041c093106649cc041848fa966404483486110ffa255458884638fce265a041c68f05da004413e8363010600142f78a990356503a041c8330d1e004417683631bf226343088093130e162c4c78009000a49cc665827d21ca1c9c67c940f034206ac0c7917b0106419427184df07024ad41d991210056255c231890916ea234434686db22ba123a6fcc68f00220bb41b182f31af91a3e3478814980f0aac199468fa4e6024c41982ed002209f41b18f85180e1a141fa84f901ee03c4a0790e7036a419400f8381130e37e487883b3131a00ac297910d0d1d44863088520a21b26344c38535209e1f7c3ee8991092e2de44c250f19066024c176801104fa3e14603836309f203c4a0790e720ca0e044c39417009e37e49398bf311ae2bdc775d0690ffd234629a856d0d1a499c36e882d8dc627fa347c93f009e18445f988d715ee1486834880489f309f42d48333003e006c8738ade81270bb400890f1012609f434181f3221a493c3c3802d01ee0ccca54905481270044176827d1f0a1a3c2a68d8b21e20bb4008827d106620247c295430d1e1e6c04991db0a9a181407c83b3005a2f6c117832f0a020c5412e83370f76448437b87dd1c42148449f804f105a2fca049c54d0c0a03e4939827d024e024c6a68eeb24b60cdc82a804f0986448427c853517fe2fcc21c88d716e237fa2a6c0f9195a3fe42ee4521948e569452044f9a4e614d42a68bff17e613e446b8af916e223ec6ff878110862344290900b131944be1d5809f16312ffe29a8bfea243282c4f189b9142a31045bf454d97e6235c46d8af712921fac2a6409380c6024c0265113866e3102886c78903e2493a2a6c9f30a9a2722878c2ed00223e1434086831aa62052815d0e7036a087484e4d5386c6354ca60800a9aa72a6487287511aa53ace7598a0e9ff312cc82a4ac38ece555c5614fb78976311c89f93c1267a44aa7c2c2ed267200426d2c01d00361d92419c2ed00222aac13e8f851f6e1bc4419902b1b4a3fe433c904101f2196411787590362221c1af917526fa2f6a6d4c53518ad196613e865901f236a42d482a700993fe613e90851ff200240d78ad7003a3d0c1b080f122f631140f683b3005212fc95a4ff9a10a3fe48255085803606c456b504ba0aa008407885a89b4b40ac0088f851f6e1bc4176889720fa007c7fc86770fc6170420f852b2096369432c800aa0fb09f482a9059055e06c45cf85a89ff31d5c7fc502b930e3edc17680111ede1d5c37882ff112e3e144198aab24e63fe432f87e32b3e16244c6853512fe40ac4f68a4716fe40b65598954a057260c29a838916fe2de44aa8ab314093fe63548f8f89aa3e3a419c6f105da09f417988970fc632c433b88330b823fe40d8869f0026418480390410b52196482a8da50a56124a7fcd0591fdf1d5c20f8cd690671bc41798897196209f441990609f93018c0054fb785da004455588149f1f106427092e69f0b004464082ec9edf0bfc73844a98cea1d3425993c110d6311c99e84a90bba03e45af4e7184fa415482c82af036201b40104e418cea09f40d781f3225e1d3c3a6917a9bfb19d41798de11b0a2054378889700152aae13e836317e237f455587ef0bda17bc54c9143281e416407c909d0fba2c840f18e1fa6da1ac2555c36321ca2c4c3ad875d01e245ec5908e1f03da2aac1d94dfd97e20d8c13e82f30906225c1569143162603c470f4bf18cea1d2c8a189478d5e07e435547ed8ba20cc2008c011131110fe710911124b500460088990806f09ac6fe4011931a0bb4008843f0fda261c4a389f3133a162c3b487d50a6a1a1c30887810ef639cc73889ef0cea1d1401b83091c261c7438f84cb005a0fec471812717e233842b6802f11ae1adc7b7826b1095251e4c382ed002210fc4a387690efe1e046a791771d421d141848a571c032a445b34d4f8c22162c63d8f8f1292250c4a688db16ea2bdc4808b231d322df415f8858928f0bb4008843f0fda1da4abb86f125de19d43a289468fdb1da440490690cea1d2c3f6871d0e3e4c8c0f581f315351fb63a586750dea0c1c3548415083e1fb454a9400887f10fc4c64c91845e07da21fc43f12ae359a634d18f0d521ac410e8211105219dc84e800a97030a0c16c4ae5939244445024a7b8c22468a2a6d289234510fe4c1897d131a153453d86e1130e2dd444788db0faa14d4008858b0c2215b421f843d18d22b945e2895e94f726344c38b75002229ec3088c3494f72d944af8ae50a6a162c4898d1f04ce1f5453d4b6591b62f1253dc611071229ea572c985222225fa419c09520811ae65b2800a8a9b25f42a6898c86131bc4184454d9702265c23bc8091329062e078833482b3099c17286b91ca900464be898f0022260a0abc1590c8100f64ab892911fa00f43224011931200444c8403d900a0eec3d3400f880e14d448488db118e2dd478c854d08ee10c402a800f10663e6c40b81a315c900464c6803d130e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca44e34aab9556322c4c34aab98d219e433b87cb1556208400885af0b56002c6d485ed0bde2a645da8a95162642743ed82110d6136a607c8aa9211618bc2bc84bf009a007403e4d258c8a2cdc6334c8b98d219e433b87cb15562084008800b01f2322c302862f0c6200b46ee92bb1d260c0c49887e31b52491434a807f0fea0cdc685895712ba216c447882f1a4a26344c183891af20efc160815d04ce2582749c6770cf2002c07c8c8b0c5e18c401687cb012e49140268d650dea03346d4908b199213f47324ddd81f2210405183a9009a0cbc08f807c9b532a643f981e3213934964cc89b5137e34944b14d0b8a4250542908c672881322e2bf858117d614142ee4c69930e00443e6828b051232c4555882118d216bc2d580791a1618c40bb8a9128fe322c58985ef1b51322e30292bb08522a642e78abd0702322a685c5ab2af217b43ed8e3125a210942ee83ed25c131a60088cb125761f341458289155620846ee860528fe342c54c85cf157a31a41c083031262322e290895b120239144c64c69802220845558cb10f9a0a241458ddd0c0a342c2f78b130016322c37a841518d1342e3e6828b0512002c65892bb04ca2aac2148b1301e2176c1f9858300fe41a44bf89831a160e244ab888f0582379e172897c9917005400887cd05160a245558cb11bba51fc3028265104217b42f78a991916173c03d8f8103c60cc472c80d307020b8c03f898d257614844ab895b111e240416089c7182a26da214c4290fea12bc54a4ddd801615fc2c08d3907da0fcc04d8e310baa17742f78d3102ea1f7472c4da986ce41326c6c6a90fea106454a4d398afe16041f98c6b9e961772623d105001520864108c0f8fca20525e4c21f03712de62bf90810ba92c0695d8c41255929fe110837e919308845614821802220844cb484185063a9417c8e2f0c5e486a410c8210f9629fc07c8841162a0ccca468cac904320843e648418fe62a54259908a90672cd416e482185120a2c00584bb104229cc3f78f6690431bcc4108c5a8fdb16bc752809d196218bc85085828e67446c4c147318cea311c13c85da8d6f1fb49b9401180222622252cc0f0ffd0e7643d87ea85db2c0472440b7973e00ee8738332802300ec408801080770e7400882fd05da09f41ac82af009e00ec40680b71d6652cc2c58a3b148a291c39a906b17e502de01d8011073a203475994b30b160bf4176827d06b20abc0278d6303420a3c1db8305016e2fcc46b88dd11b62bdc4158949091e31ac3f3873f079e25243f587e70b1633dc450448faae6359a1cec03b073a49cc247880d00210e7601d8011101a52cc759899724e60bb41ce85350b1649cc25289ab147629144e182670e6a3e943f388e311f625544a488db1bb912969d684a5147e26bc8b58de71acd129630887710276359c4d4826711750e7640694b3076e0c1415b839f05060bdc58f8a5900fe130c2c586111d32238c5ba8b1111fa255c67b87e70fd619046b38b3d11423fb411b839c80770044408898700220bb401d8d6303620bf413e8359055e1294939804f131a162c5f988d715ee1ad63089442894b0d6413e84a923b2008452783a307420484041802c887b1844400815f953a2fca041c4b90bb500ee008881100760044406815f0106261a0afca33148a290c69c8a4681070044406803b24e626342c585350d0e41a430887fd12ae255446d8b75162246a404187eb23e62fcc14888ba8107184429a89b11496383c1338bc515ca25ea01dc98700220bb425491e9101a49cc01d86750d0e057c51989ab148a270c523928504ce2a8c45d8efd12ea4e14180838123b20a2c048800b13fe020c60a87271f11057e4c680b7002219d41db82ed02be0e0421e948904f2348221ec011076e19d405b815f070249cc176803b0d0e12a48f491d904ca0a2c21e84a50e4e020c00544a58c22162c8a290d50d6e459221ec611133242444e3415f8c22162c29a938516f2255c4aa895b2156236c5ba8b1112021bd45f98e990fce267c501805b00b21cf40af427981e23dea0eec301012106262ea85dd01e2180a05bc011012720344cb40838976316c6c6871c807719d41cf828305ee36146f082d9001634b4a44835d1ef500464c489871066004404188090f36024c176827d060a170c01d8997016e27b451d8a430312270a05bc997131a02dc17f823304f21f9c4a18af70c22077463c42798e5e18448b58c788467162c4f589c124ba36a44b9403b8022020c404809324e614d4419879b19960bb413e830505e600ec5198a470b161ad201dc2f3056e170c4c69273087a332c147858b046600ec8a287e71292236c6708bf30802013c01a893f02f609e221eca310b163a4a0c4d2850e5e458a05bd2570a6a332c2c58e930e6202dc55987e712aa252448488db17e6013c15881a103121a3205bc58b24ae14d44f99289149627245bf92ef016e383c4ab895511b62dd448c8dd90ada1c1421e84a520362332398d2570b163a4c29a8ccb04661cc43978611205a31e2398c58b0a6a27cc9448a4b16fe383c399873112ae25544ad8b75120215b43d4843d203620ea35acab311c6255474c90b11679062686a86b51acd00ee93985352512292c9778e0f03ba255c4aa8b7512323a642b68707007610f40c48278846749cc7498233146a1cbc51c4233a4e6) (ReplayFast.packedGroup 6 0x265c8988605228545260059145812e160a8a1c98312fe2df44aa8b11226731ec4be5131802216bcabc857f0b02221c84080970136476c00585dd0d0203c49284d198016029c68c512193323e7c4b1511f8fd6250c57b81c0a2374b842ee511984fa3614886cd890f9a153400550f196222c3286fc267069a0e241728827161934e63d78cbd1a7227aa858d53b13d541367778a9129ae002a777c2891ddd3e7e9898c7a875b27044b983ad1351384e91e89ea9a731f9c63d87af0e5e26a20e0c1c1282a2002169c57f0b0234e422682d2990f0c245b38415152131ae63589f50b3225a2635c5970b3a25aa616c57f0b024204635479f8cea0c243a293231c265134a3f85dc8787282c4f48a39137e25c44d383ad84ce44620e0cc6718f102364e48c7b1331022e04683ad131a022c00992bb0022070400686310c5e1814826935112b624044ca8991130e26046d0898f190e10bc60a89850b56160c57180a723660dbc00287dd127d0eb60458013011a4aec00881c1001a18bc302904d12b62574480882f26a226544c883ad0b56359437a82e3102a02044c08da11326261c4c18ae3085e29dc4af898d0b320574322879f07852b8e24b849509b614ba1d6c08d257607040068605209a255c447898510420044045895918ee4d4448989910ee20eb417190df15c64cac6168f9f0e4e559485850df93221f7c1d650b1aad6265a7cfc7a10a3a2632571d2bb10422054040898113261e542178ae2875b022c00881c1011a003430292bb209a255c4479351130a256c4808913075a2054616d32b25762084a9187db1302264c3ca8983085e35e4571cc2d25510eb63f18589131a260c28e864503eb05744af408b802216bc04692bb03820034302808b26a20bfc3f189950db60a3c82689551232255c489890913221dc44c089871b42263c8d3866103ea264c3948acd12fe2b8c86f81d91f3e13da0facd89131e23bc330842f03ea160c49a94cc8117070404692bb0116567c1e5408b811a070400883ad0df2022a298c2ff1a4d0eb604692bb03820034302904d130a256463b8821002a14c400885af075a18c485882ff102a1f8c99586352a46540c4ca85ff20d2263428e87a10f4e1c9c12787f528e60dcc1b884e702ea4e0406d930301b142c604681c126a142461608af527c142264ea8a0b13d225c44d38339124541369de904ca0d721b44b0504d9a024e8c4024fe1a9fa291a674c9e312d60ba44dc420b84162732555cfe113dd07ee5188a3713f6297451a408d902a0704008808d0b5607146cb827b05e643cc0fd87cd1ec6505c0c99202838b16ac04e82f91a4e33a482e408d838a00440e0800d0c6218bc3028aab0b5e15e40468d25a09a2baa555c015038a070400686050022417404682f303f6120e37c87e283f70bcc24187e2811b2aac81681fb011a283c508896b0ca227d40ae859d1a494176660809d05f23d8c93c504d966a2c620e2c01103820034317904d2a860714816c9d51fce28ca0e2c1c100220034317904d2a862aac0e289869557272c7f389ec838b004455581c1001a18c4a3f81c50c5e4134aa1808d9f4202320e2c5ab013a0be42c1902d1ec611240e2800aa09b19d43a587cd1bc221ac14294bc955707040088aab2a86365a816c2dd05be1f2c14282870762090c1258405001502369f18975135602344ec4aab801a18bcab086750e96183c3e6886b26560a142e686af1536087476c4821913a2642347c01129d255e20e0c1c110290b4e7a582c98bba45242eb41d19d66332c34781d120d20b220e0c8211556004475781c10b56261c83482d31996263c4c68993132a41744c242d399960b4a7f0ca352a3a38b43224f8993d628c451f8a3d12e627f40ae851d1a492bfe1c48a7689f341a451d89eb147e27044fe83890dc213e2131c5d50a2217b429941c190422aac00881c104c64aec57f86050c62029c2c1842f131e36ae8348d0b12ae244c899899095ff160469c8f4b014e17742eb80292291098e0e08aab104217fc008828319622bfca3f83a91f0a15f4008947f0c0a004c65882631b561f747c04f859b8e06641704f81892a0fc488f4dab87521f8c5c086db0376264c642899091a328ec6428a3c84c741a4008947f075218bc3028cb10506332c37c90a10fc6160c74982cf259a264c3fe8955123236ac3fa836504c609340ce88d09b571c9c3f8915895ff32c4141857f07ea002c0cc819d15fe113490d8abf065a08641314aff8b020a0c37c8b790fc61fcc166832c94ef4cc43ca433d946a26b4500951d12ee38b42cb833c89f328ec51e87cf2a621e520e0c98710422aac008884103822bfc30288411b5629dc13e83631f020ab427c81b50b9e087c8724a7792fe260c6f38a769b570b8c17f898314ef263c53b8d93a262264253bc98f12fe4aec6658d0b12aa264c7f08957110a24244ca872912fa1a346c982671cce29da57fd2bb0afe11240058dab15fe3e061b18d7c9b574aec17f8aff92fe3e044c141c1931a4aec4c78ccb174e1be43f1906905fe36a46d583891f0218146858957111e244c0e0897d0d7a2bfc5e54f818712160403f8f81179625f27c0d069111e255c3ff4dab999636ac4e24e939532173c3f981e3066536ae4e089c3137e271c82e89b69b5327c46d589ea9917557c4d74bcb85ca2f2a634c9c1138a)) (q (ReplayFast.packedGroup 6 0x4433a87cd050a0184ab082f7075a00343f18e310af24c8ca3f83a505bf0b7c12082490e490eb600883d70c6218bc3028cc10f1237f41d68061102234648088e13a5764c3c4cb4d198b56359493281dd1a320a2c07c802d1bbb0f5442043d7802233042d58789075a0184169857f0b02204404d844d08922fac01685ff00160e840f68289065a1f341eb8199157d34e6a958a0e99830eb40308789198218144088d25a576510c4ad8901131a39144c34cdd8b5e15fa573cae70f29330603088111bfa00441d69579110e1e2403081d124ca1e7c6608677001603e4a4385dd0742135c0fb91e92139330693287cd04fa06cc355932b15351e7e27287648f130184408801100c237f43c4879f19ba18c430285ab075a3bbc0058d1928fe1a0425d81dd03e24f0439287270ed2265c69c8ddc8f3f16ac2bf8581089a1124777800b2606523c1d08f148f1337f41d6806100221e7c660878919ba339e777800a99bb18c43178f2b291d33060088ce71dde33043a3949300151e7e6fe879f075a01840088eb319ba181431786311dde349266ec79f1bfa3bbc66e479f80220eb46fe92650f3e12a45b3828b198218c431780611c263cae1d0802c9c2700441d68dfd24ca1e7c2548b6705163304318862f00c247a401681f100160cc425d85cf0e6133060088cc12af137f640680609bbb45944e14c1785ce305a692d4b3005a0e840f8948f00161a0425d8a810e4a1c9c3b48d25138645945234d259a4a34e68b2866a9a4b29045268a050cc2421a66ec01122560eb40309579026e33740058ce7a91e03e41d183a1162a00b266ecb29227d3306301886781e252f42ee43ad80c20e7c406828305ee00447178013170206ec3c98cb12082066400581cf1b0a0fc41fa8241065a0cdc40881d129663acc2d58e691f02124430286db0a2606243f5894d120218fc2cc8977190a25d20c4d2f72541022e04e82f9106638ba030c061001a18140458011031220241d68cc1180e26444c08867132d330695d8cc10dee00544c2898d19ce31ac66e4ce78b5e0bfc6e6895b12022554588895711b6265c4c689870b2e4b64a69840702a648dc2a84cc18a6233042d587e32576261c6738cdd131a44d42cc896499cf28e44bd859919b9330695d8cc10fc6162466ecdcd12b624044aa8b111306265c4c68c87990e52ba660c9971982272c89a89e899834aec6e6899712b624044aa8b11131a44d46358965190f0574a694c078de219d43a28cdd0f9a1aac2d5829f12610eb6045818910120044030800d0c6218bc30282f3075a301c6658c8721e6068469285790fc61b6c37b8cc113221f3c9fc4cc192ae25544848b11047a53648b74c878b5e3302603c27b05e61bc444b87e30af241821d6c08b04f620246fe9542831301846cb40a38b5e4172030c08b01461bdc00885ab10121f8c1d692bb00c209f482782ff0f9a06247c0844d08920f0c1698eaf132e1a143028631005a064c6038337223d301e13e940f01e221021e1c27d0f9a3bbc00580f90a9a18c48e2802d009a0a9c420418985fe09f42d586750c6a19dc169800b0c5e18c407c802d108241541528fee80c30eb495d80a3011600442d586f70fc6202418183c300c2265c0c48605038225545888d38831316ac37b87e3101244ac2c0857f019211342248e650a5612fc0c4406190121bdc2d588270c5e18c40309265001619dc8064061851603e404b802d009a01843b088411abe122c8458cc919ad2106a538332904f16042bf809708921a3e8208c468787004405185ab01161bdc3f183ad0606202495d8c871dde0f0c302862f0c621e24005868f132d1e2634084bb28fe1e247eb468fa91e00b41c081f11002444c84e44d3866e209a1e1d12b0b023caca6643ad8022028c2d5808b0dee1f8c404828319620bcc8fb83c3075a3e04757844d0892002c90d819d065a3e146af857d0baa44ac25f84d31cc90eb614186770cf20eb21e1c28300223bbc6c283ad9cd2002c6ee947e8147022c4048841075a004405180bb04fa1f344cb868f180e18141e189e31c2627b2603c0111d5e02ec13e87cd185a2ca434281930fbe337a594c3f707ea446a347c68f0c0a0f0c4c1468f8cf21a3c8204841875a004405180bb04fa022c404879f1dde361488c86050c5e18c44cb88411416278c4b589b919d200b4005815d07122df40f8895d16524272420c3c313da27844f5800b108200b21e1c98d18d60f0a420cf7f23b607c4393909d0e673fe439043c392fe424c4af43ad8022028c04588090b5e0bfc3f186db0de20eb44cb8987131e261420383c319ce290a1e1c98f130a49c47bf43ad84fa3bbc6c28fc9127d02ee13e87cd10820bcc7b190f30326002c33b941721ce2e7c60340a38116202439980a30786265c4c38983209a25f2051c733075a022c4048cb1130e004405d89ed13e627844f791cb014627aa05dc011132e437c4d5899f135a472c4d480a38cee19e4005915d01f2028c05d85dca1bf2634826cf9f12bd1cce4c1808b1012004442089970b5e25fc86f897c875b022c898898700221e7c40491590786265c4c191430c0a55e46af83ad22421ccc4d5899f209a3dfc39394928e67099c399515980220a0c6c28eef22b24576318862f050600b46ee800aa2b300441418d852a72357c8265131811620240088eef1082) (ReplayFast.packedGroup 6 0xb7e14192650f9a418433b9007005a176c1d48841097e08bc16f4ae78cea32c2351c0111016059c314860524e616f4398801515ce1a8c685899512ae244c6018aff05fe442a57fc9551622255c48992b92786264a573c5bd05f2193c06c809503891cc65b38eef0e620a2ca5e4a8b8af22a2c35448bda93e26ea0b3c0111026059a35dc6bb1439215e13390ee8f9325d44bc813b12e51ebe1d18f2a84f3429c5548b5f04f2176225ac4b518051ce60d88ade8d47288c5238a4d140a27cc52586a3139119ae6f48a88888312ec8538de9062a4dca0b3c011101649cc0b38eb302d61ce41de8441202211847758957130a20844c7840724d1110622083bc88c350548e383890cd51106759816b24e63bbc230828b01f2521c3e68381195a153419b8441009e013403f87eb1292250c484888f15ee32545e58e730ffd118600586810976429c2f0842d165624d48eb84608e731ce40b3801110163acc0b5927320d240443f3894912262084949957b13211ce6008880b02e11b063ff895712aa24245888c9514d61a3e39c89ec8cd704ec4f5417185063614777800b01f2521c2ee84b92435059e00881710bc21a3c0b386c10f5e0ecc0158c5d1016499433547af8d820e0400881710bc2202c347927324ca1ebc775895712aa244c5888c03253631ec95c47af85e63dbc83e46c180221a3c405948724ca0714335c00b0cee1f34132827d104249cc834866b10ae5052335c99724e61b041e289950cd61cac3d74789a82a471ca208ae718bd1b0683487ff12ae25544898b1118064a6c25aca6b257105c655481c524ca4cbc2eb80f10baa2aa40b38011015e002c33b84b5095e3c7c3e6852d0af209f47cb8d31002a05c42de87dd01ad1a8e21c86e115fd071693281c519611a3e008880b0cea1a3c2f28de91ef64dcc9a09265097653d2347d0a715521a3a2bcc6ad043e1aa20b3c01110160d1493981671d660ef40b585791aee1f9c335c9491286244c57b8c030cab41a45c6457b81ee4fb22bcc029004e004440583e90af20d1c2f085e51bd23bbc0f5800b213a3c5482a807c8af30044405823507d2059c759816b068a0ef401480270b7a15e46f48eef03d6002c84e8f1500c60cdc02784408af3050401492b51e3a19720b5ca47148244dc0b544419d6611044f289e113e245a44f544418fd62524484822d19290ef633589c2845b099c172839c82d74a5452341678022202c1a280f7005249cc0b58167045a0ef41c0898320d211021dec0f7290e02ac0a886550bad08b6008880b068a05ac01480270f3203dc093863b07d2074c11a8381289649cc4c18d790cea170c14481f31c821c7c199819f0e4e0cdc0d086a3132e1fa44a48943129e221457b882f255a1ffc59383bd1d4208b46188623137256b44b1423587d203dca43823487d3009c01487c882cf0044405816b01ee00a4939816720d20fa41c0898308831ffc4ab895512262c4494d93ed0bc217946f48c7b0fd6317403b92b9066e09f40d882b287d3202c1a283ad81ee521c05581510cb6175a1a3c0f70bad059e01480270f3203dc254834702ce05047bd94db004105ae01480110b7a05ac1a38015075a54040a582ff01a63a0403d8aa90bc231721d6c01102d603dc4059487208216f400a85d70bba1f3493285e5264609f403d8e310fba036a1a3c029004e1e6407b8675095214b432e85e51bd23dec0f5934129a90d1607b8283075608bc6f493ec85bf00741bf41d1805230020e2c6770015028e5d893b2802300441d6800d0c6218bc302806105be028c2d5881103a237f401690110ebe551c3f181f91c2607147b183a500263b340058449092213f429784dd003a35d20e8c0610022028c1d683468147018440882df00c2028c40681d081470eb416f800d0c0a3494030880d05be00441d6800d0c6218bc30282f7002a3d8c05183451d7a19dc64b4345a5fe40b494687cf18d64bf452283e913b10b7e00883ad001a18c4317860500c2159440682df0b5620441a38eb32966551c3c487e325761b6c95789971b1215e46c287cd127e002c32f804f2742018c21793dd068a255c2cc891312ea320c4bc43459d6652cc95d8344868f15ec6b242df80c22044030880d180e0b7c95d8011075a003430285651d6652ccaa38d191b12330463585790f9a197c410893f009e265c1a2ce451fc21fac3f39419068e0d149ee866b09ee255c4ad853911b6244c4808551099e2a1441b88bd1ca206fc68f86c10efe11a422045798f960a042bc800a998334646038061101a00441d6800d0c5e16bc66087cb0af240ea7c2c9ab136245844d44e45a576250c57b93dc9a3301841d6880d180e0b7c9db4cc19b0a1f3422e86832291301e1d680111982301c8964cc18cea1f3416f8061075a00343028cc105fa36241408d19265655947bd86a306d60ad409094bd273534660088061075a003430282df0cea1f346608d190502362417e862f0fc615dc00584bb126a21ac20c86a715ba0ad431e939a9a330bf4693932b26c25592660d2bb26b24fac78b902d27ba4d744e642df80c2203400883ad001a18c431782f705be20443c4c02d074a1e4c766800b1b0a1a042bcc4bb1f6e04dc64e83d7803a006c3b342df80c20bdc00883ad001a18c431786750f9a378414283d7265600b400583a5097624d42be82de87af))) (q (q (ReplayFast.packedGroup 6 0x387a1d6c011101610441d684a920aa1d9c00d94c1159112a62f084b32836422c7ea83b3159e090c00586810e490eb613e83ad0d061a0400580f90a9a189c314802d1faa090c3998840882319d425483ad0e9e37a48bd81f10e26506c1d94347868a062c939801108222ec419b836320aa0d7c1de8997068e263c96e894315ee149632a81ec868f17844cb84b32116149439383bd08c20d1c3f4860512863c7c57b800b1d821ffa292c4b32116416c379800a88230d140c58167082214922b3c6ab0d5206bc0d8841f209514a633487068a4b09f4008959f172a110400280f9045e1962220c27d17ad1046254947c868b062c00881670b7649cc40582f3068a24c420883812a8640444cb8b851dd5104600881670b760bcc3f18931101609f416c82db176241541af85e10a52433485182b1012a02f47cb8627005a4e546418411095e1d7ca3443ada57e4d041d98de90c522a221a3c4611719062e939801103160e0466a834710162bfa1a3c0110316149466a838124e6202c1de8eb3132e1aec29a8c07068e159c2208ea11ce629ac1338949111e21941d686611321159e39392bf0cbe1cc40f687351caa26ba1a3c6050a6a0e0493983b3005203dc0a58799068e37a40f58d2308821f9c7508e731292099c6578de7069a236c442888f1f8e0a542b38bf9298e0eb2691c7270e3e197c3e590010e620ccc02781ed0e6a0cdc11689ae99ab14940c58381002249cc405899717fa19d41c08cd50496090c95f87250e4e1d3c7bd84bb1bd203c468c8337171a18145444cd58cea0ecc3148cd50e9e54425feceeb12aa2c445fe4d19908242748c24cd5a68237a42bd452583160e04008927307560ea44058cd50022059c68c880b0b76062c1d483ab070249cc37a8ae7132e004c775895516221f9c4ab88db22fe00b4292849907f6348c3958a1314423c644bc4d239422287c78c89769a33059c008818b07520eac1c092732222202c66ac02d0c4e05c457fd01120d2265c220c7ff12aa2c443f492b703da09e61a6897c83db4eac4f641d384ce37920c5c1d304f207b49398aff1d660ef44cb84610d7614d4603860503161102603c3bd132e11849568957132a223c1d6873502762e344f6834d13550eb64f58a3b02b226a20c5c1f1290e062c68d832d00161f2c25d8c5b0e4a1c9c3b490da8317521c0f8818b062a2a04673418ba90e429c560800b03161a0c6db8dc483a709e40f6816724e600444058eb3077a074c4cb84610d7614d41d6844199963bac4ab917310c90eb61308c95005a189ca4383ad0512346c0f986830316067a1d6c5250c4e002c0db84470d02429c6aa84411bd21da40f582230ffe1c9c5c2427983da00440b3927304f2009c60380131016320c83483ad19aa02a21d6cc83202200ac00885bb05060b8465881bb0482427c7c086db0759320e14181f11b0a0cd407c8ce6980f0a0cacc82f910161b6c16c82db1d9a06ec120809500163614658901120d20eb64cb8d23132109e614183ad10160d140168627290e02a413c82e0875b0a0c17c82d904f3073c0c6819503323f8a0f6c01102ce16ec37a880b1906004c13c802b20de195c3268aa903d909e664180111016059c37a82791a32074c1d6802d0c4e521c6034d1990160d140e29153290d09e6008880b04f133064f289b512ce32b629a8fda875b202c31483ac84f33254016862704f1325631482349907004440581670dea320c64a802b195a07b4003828b01f22104117833506fe0074618cde9097e30c20f6d041203e0a240f6832d066a062c0788a7f0d5532b6015867503e232b41248cc1203e2d5e1458b569983330468d4cad83e219d45aa828b19593306144818b1a7932b60f886751b8a1c949688e30992b44440e986f51016320c0168627290e301c13cc4b904f2179416f8de8980f41046568cc1180e105420f86a7192a002a603c6ad1c6224846034cc18d521aac20a892115220cb2656ccad0d5a1aa46d2848a995b105420f8a910016062c3558c95a8761d920c5c9210316122a641c62901ee521c2bd90411bd20df42bc41678022203c0b34c318642176a603c28906592ec613e8c45065a03c407c90e7281d2e364008b5f97061fa256fd00706692b2610f8ade94db3c540054731943627ac4d485351ca91a8e6f48f1e896b021c4b34483943e27944d18a1b1592288a233c0091c610f1e55481ed03c63c7c00541678022059c0b5c46710260f1a0b3c011102600440b5864902cd0b7e33a81eb1ef61c8a0b5c1670c0a0b7c25a801110163acc0b586a30d7614d41de9273255a255c5ba8fdb0f920bfc2de84828d470ef47599273255a1aec4ab89550a6a24245888c9504ce21948af89ed147629b452244b585be059c302927305061cc457f8eb320221aec0b59443096a255c4aa82f312122dd44898b1110421a8c867929295ff202c0084731850600440b386271b0a486c6588c9f0d064b9a351ca11148630d450042df82ce181493986a305be1cc4647944312ae2dd44ca898928be14d46ff8c6f130912d6a21895712aa244c58884b485bf00440b386a30c960b7c17990f30fc61a6465842df8022059c4058ae70c0a49cca21895712264a6c601895516221a8c3148627257229ac39382df0fba00440b382830c4e49943e6867715fe12fc84581c495ff007c0d98f8f0d61) (ReplayFast.packedGroup 6 0x282c50986512015098e8088857085e112c7108263258e3d442b38cbc95ff1b9c35586a910ae0fb42708a91001647a46a04a8983da0034007880d078e04dc11a43c7901a08d47bd80f1204a1c4c2ee41ed801e003455480d303da2bfc00583c70ba9298e51a8a1f14964b0c4e245d1a58e3d4480883370fd6159e4a1848915ee14fc2038a071416284c87e8a108a7f27dc4fd8a0321fa28021e3c02b0a1212ac2828b3323d241ec36c4263878e28420f6c00f155200342ea85d701ee07b4016826316ed0f1e51a8a1f21aa292a131c3c7101a3c7c1f9835b10ae0cb437393690ebe4f220f6c00f1552429c29f8a88801f00340f6800f14c6098ca43813722563d242e88d570acd2d0e14492828ba300340078263290e3d240f6912b14c604dc11a8567a20a0df6443800b243a0fe426b8603204a331c0fb4263801a003c53181ed0bda2a541be84590afe161c2d58c931e92098a1bec5ed06fa19ec2b3437d953217b435b8cb10f9a31741448a9105a648741be85d094c72aa42eb8f4905a71f346588289243a4b82007c00d001e1f2c33e867f001603e4a438aa9045e2a62007c00f005600a40f6800d16861bbc2278b9d0a062dbc169948714c600245d4915694c744ac53142d396de0034007802b16861bbc169825a8857283450d8a3124ba26a445d842a846728341198a309687003c0f6800d16de098ca438b4308aa2dde0058a9125052d0e0f68263005600a49b58b4322560fe2131c00d005600a42f6842d0f9a0a241458a9123ae11545a1826296df003c57f936a965339d45004aff805600a45a185d49593269c4d789a1133e3a7c1bd488396de268211ac235201200b2007c00f1029215e36a86d104921e5a413cdc50f131e44016400f801a003c360c67b01a617b42b3cc5d1e91034e0068aa91e91003e0068cb10f9a2a4400786ef00f7112c68e400f8ace1adc00687cd15220a2413285ef0bda31740f68a95176201ec6588015085a1b042e8842f07e611cc2ee8027249605d43ed80d31326215c441800f1305174654c86b707f2174455e87318f2e3f02360c5670d6e003454c87cd152207b49b48cb10bda2a543c48d1d08e610bc0f187310da61da411f898704461c9c36087328e63078c710823b04461c9c3988e95104e2316509876d1421209e5d389950eda280451e8407118a31ca398c9830d8326344c38e2119fe1cc45108e170d82271a398ce2119fe262439885350d81159e00688270dde159a560c6d3038e0654a1f802c904f209c0f68ac0958f1b646da8195287d2b0600a8aa9001a32c43e685d70ace099413e8ac10fb603c492587dd00f61fd406b872710af215c53dc99311071db44ca4857930e260c4c6899319fe38844ca89890e6214d45bf88571e66255a35bc5ed152a2a642f78a7303d61ada360c6110d81215e50d925d138231b44b945678f9a17542eb85671521209e3e68c2315821d4c3fa47ed8eda0dea3c4ca9907e617443688abd0f2d1ce64f1873393d627bc3318da88e6326e44df89b7138a27043319086801f33fc7108c69001e288470b8a37079e1b065bb8a7a801f322c71086c10e52284451a8a1f140238b43088a7b0dc6003c4ab46c1941a286c518925d117629ea32acc73140117965068a1b24ba3c2a2f0ca7318b5159e1f980f70a9b1b5487086d083db003433986e703da32c493287cd0516002c90e8d1c83db07b440a44a98896105449a444180124cba0f6c00d0dce19cc0f6825b082200ac33982d30ba9104628485050da10b4e2f68a95196241ea12dc6d30a1a1b520f6c00d03da1b9c339825b153215e420a936a84b7175c0788b130d521fd420f8a9483db003437381ed001a1b9c33985ed153232c43e68579084a4bc468e41ed8ce62aa42eb80f116261aac3548d8d25e2554436a4171869a260a0b5d52d13fd059e0f692b68177007c2f08a88801b0044409801102ce189400685a70b02370c405880f02d609f43e683f502e2113405d92bb04b60ef44cb82d3075b263c2928c3913250b4e13e910c84b71f345b38beb208105c60088625001a09f46e185a716f242042f085e51bd2177482a80f9269e503a0b5c01102ce1894006880b0b4e16046e1816b1d663e1412d844d089205c42ff8eaf00160a243e6819d0332493401682d307020ea495d8afe85a70a2455f832d066a086493b417180fe3bbc0b8800b26064aec1de948f051603e404b8f152382099c1c0884105820cdc446888310ae0d1a12dc16700221894006880b1b8610bc0b585a704b60b4c3f690110df21f8c4c7899705c62b1cabf899085a7404475992bb077a0b4c95d846117f90b4e97782d284b700440b38625001a370c84085dd01f2169c5bc8de904b6202c0b58eb3085e3bbc0b8800b25760ef45948a810e4a1c9c3b482d32576118436042d3940a291c5e88a4082d718946e185a724ca05ac41384491cd2512c169416ba4ca18944058dc3085e169c5bc90810bca37a416f85dd01f2002c82083ed196215e495d86db132e1e245fe4167802205ac008881302cd0d1e3e4897a82cf0044407801102ce202c1a2c9970317263caad899082cf062c1a28347075a059c008880b0822369422090550eca1ce410a909c888300440b3818b068a0d1c1d684110bc21364845844088231bd413e85670cf24104acf8b9501f219641af81b11082)) (q (ReplayFast.packedGroup 6 0xf1c373875f03f229849b544739cde261c80889970fce2524484905288771ffc3e88482878f003405d802b04b6093e65881cc846b12e43c795051bd2175205dc00f101e02ea0f6c1eb0e921c7a0f1c2890012001401383a30f2e2b1a05dcb770175034e84d8b288177003c40580bb001a07b4373875f267207440db800b046a034c351801f27920d6c01680f7257a078a11ad21d1b85034e007880b001a02ec0e8800b03da1b9c99c81b70ebe404437786db01a61f34141899703c603dc194802d078e37a4111824f132a1f9c4a58c77129224243d18e6f27de261c2038234878f3c7c2ea822307e6519a0f1c1d100161b9c99c81b710161d7c2ee85d707e637a439881e326fa0cc2069c00f1016003405d86e720221bbc36d83370f9a0a0c18f8cff0bba126c4cb87eb1292252c484891d0956034c4c78acb288107b605d800f1016003442b933903a2487400583c707da0fcc2258de908e617740138a890bc215e43af81ed036e4f220f6c00f10161d7c00686d3047e37a40f1933925d600343698769004e0cdc21d81ed05c20b6417c91828bc3078c99c823b039638c4808875f036e2e9c11193c9066e07b44cb87eb12922424255ce6f27de261c2038a03046b1db450041ed99fe261c4cb80d3238e26244c79169130902ee0068b430175034e4c787ff12aa265458887350fd102ee00680d30dce003c40580bb0cd607b411a8aa9298200b418a9008846b1e2400584bb165507b61f4945081a7003c405800d017619ac99c801b03da009c1f48c9500163c540a583a300fa3fa406941ed9512521c11a800b0e9e12ec01687911655034e006800f101602ec99c866b0036034c67f81eb07d23254005838129820cdc546876921b2265a069c28301a62a2411a8a7f23b1034e1d58c94801f00340698809001e19fc33d8f4901f22aa40e885dd110e00ac25585e083a303e40f68aa8801f003406986eb001e07445db86c10052096c0e4881107651b0600680d30dd607441448809001e2a241d186c0867b0cf450a4603803a357219eca390b16288a0e8c00d01a61bac0e8878b08221b442ee845525c907460698809001e00343758a8907460eac07b86c10bba0a2c00583f31a39034e00680d30056074433e867f0cf6002c07c8aa90bba135c19e88870bc3180c0fb812321390cf606981d1001a19fc33e800b01f21774282850909fa126c3398aa9175219ec3e5865f005600a40078381101a0ecc9098bd70dde1b1c3ee91ab05ba02546f78e210a7e261c19e8cd11d3d0cf6a2e8e210e662cb44c7833d0a921784203872914052f5e1c086d705ae0b2c02687e322ae013c2c4853f930e51746f78ba7130e152c46b88dd15ee20ac29f8b2d1cde101c9f78bd193262f263948994965b2cb446b4bb1860224e2536c4b914d92dde1448affa5060032567c6630eda1782558ccff20224b1c7a887e71286122457b853f0ffe20042038be71d2929b63c78ace83a344140e8456783ce0cca0e8c00f01a63a0c3e6915b0015034e00681d10cf6159c06980f903db53cc62e41d1801e1ebc0f6800d14da1b9c0e88ab10512002400693390d8245b40dc801f110e2fb2558c00d14da1b9c0e881ed0512003499c86c1005a45b45e4900894db003c0f6800d15120e8c40a408d811a26d2360d3391801074600787af001e4ccc0069339001e07443608a3d03da17742eb84d7110e357c25f8fd107e6098c39846c1801a1b9c0f6800f0d8203e4193800b214e04dc54046c1801a1b9c0f6800f0bba175c26b84bb026e180c95f812114d907460f6800f001a2a24360885701ee4ce40e885dd07e62a42360c0f70d812a262a68b3515a61b4a360d3390bae17746af84d70976180c00581210516210478a41ed801a1b04007800d168607b251ec24b0f2d178638293d70ffd07b674187cd19620c942eb85dd0bde07b400583f30e62092c131c2470db107b62f0800a801f003400786eb1012521c1318f49172e2d0c40881ec84c7003c4049487001a1bac7a482630f161b4422a8c4690cf101c4fb4655940e282c4f18b7f1371098e4088809290e003437581ed00120a245db802d01ee08bc1978335031e065436a845b04c6048c2eb426386fe434413182ff01562ac2131d0a519bd07b64049487001a1bac131800b078e07b41f984730bba1e3407886d30c0608ec27284dd0f750f1e2ea85d701ee15341bec3f30015098ea43823510ce352a0f6c809110e003437586d50da21e3487081f701ee4ce46af8330801f0034007880d290e159c0f68263005211642bf85870b5e32c40534263801a2d0c13142d3946a292432a8a3c84c70034007880d03da521c2b38263078e44ac1be82d30bad0f1ea43800d046a04dc2ea90a70e1a5372131c80d290e1b9c93282d3243a175c1e3885683db0034007880d290e159c0f682631512441457f4b6f889e455a57fc567001a002c8958a6188aa2982544c02b110e1b9c12d8a890f3e1aac354818d09c207dc7434a898f1e371470384550015159e7a4800c84c707b4006800f101a221ca438a890f3e2bfc13180090512159c377845b0ba22b1c19682450f2d159e144800d101a221c3cf8aff15821e5c6db8245065a0d640dc426395120034007880d290e07b4443879f15fe404400582630dde38849638f510fce250c4a6848915ee240429f8407140e) (ReplayFast.packedGroup 6 0x210407c802d2356202c1d4860316ae08bc61842d3801e189c00680bb0f963d2407c802d1082003c3128cff001a02ec339867b0c0a0cdc405823fa0221cc203ec00d017619cc33d867f0cfa1f2c32f800f0c0a08fc216842f0a16002c016863901f211442be8577108201343f18337009e0a9c08f88151d260b8c03e908b0116126c967938312ae0b4c2558e9e85a74e0c4ab88c705a6255448c8705191612ae4429399052d10b611f800d017619cc33d867f0cfa1f2c0078263005618bc280850f001603e45ed865317522f5c1d9423f801a02ec33d867f0cfa003c3128627047e116c131c263166a28f436b426384c600b436b800b067b09045ab4263a61a09145ab800a847f003400780bb0c9a1924313867b0cfe19f43e585bb0fc6202c005802d01f2422c4208dd7097e126482786028177023440880ba83c7009c33540bb801e02ec0a780f703c63484006808d101a18a411f86e70dde1f34145800b09760cf477386c9110e555c38e423f801e023405d8cb1029e03dc0f18d2114e2003411f8b670516002c2f08d1c847f003c05d8631011a32c467f81e3101a18a40148605047e10b4217845b07e63b9c44395570e3a1da4131442d801e02ec658814f01ee078c690800d004e442219ec4bb07f2093c773423f801e02ec318808d196233fc0a780f703c63484006880d0c520534302823f00160a2c0268d4d14b208bc027833709662b0c773871d175213743b49157085e10ac50a8a23067a2ffa215cc410ff9098e71089970ffa255c4aa8b7516220f1ca7c85e4849f1384216423f83c612ec00780bb001a02340a78ee701ee009c22586d507f213848f492bd20f5078e00780bb029e18c4046800d047e009c014879700120a240f18f8b158108fe006808d001e02ec0a7880d028618c43148027047e1b9c37785d11f464e3c10781f6847f003c05d8e8d001a009c014842a8177023405d880d001e003411f82630dce1e241278a6d0059093e006800f011a02ec406823f04c61b9c3c4802d101a1b9c3c4824f2879098e09b854d119218e211fc00d101a189c11f86e70f1200b211fc6271512209c31384ab1e9d02ee046880d001a2d0c00680bb0dce1d7c0fc90110dde023400786050ba64b1c11f8a91001603e4351862f005a098c1d08841242a10bc5ab833703aa1fac4a4894b12861224463891d15ee0b4c34987bd0fa64c5438346938ffa2fdc737957d1189098e13186928d4718e46c585d1287a36b40e6423f800e2984016823f243a18e2349ccc716ad174e409808c847f0e8466383f90ba612bc92f40bb801a2d0c006800f026e2a24016843b16ae023440986c0811b003c00680bb0dd6202409b808d00120a245db802d0c5203dc0a78d4d1a424ce46af860317d10236006800f01761bac09b88090c0a4ce411f8785195207b4369842f24a206ec07886930c5218c4351800b0976112c773871d1c42357c3938d4d0506220c67f808c885327cc1c489c8811b02344ab8955111e2dd458886b70fce10a2046c749162202343f38b7d13e51d2644688e30d6e2df421489e921aa279235bc9bb117a15b2349ca89095600b211fc00d01764ce4404800f047e009c31480f70d46002c34983f31dce221c6af81f71f451a4e006800f017608fc0138e8d0dd64422214c9b121d627ca11fc6eb026e2a2411f800b005a10ec5ab423f8dd604dc003880f0d8104de285850f0da102ee0068b43001a04dc74180bb001e181499c87cd1962099411f80270c5218c407b814f001633fc35b87970d263f0437386ef085e0fcc77385ed152a3e8c0ea84288d6f1adc5924693826e32c405d823f001a009c215c7971f8510a671093830856255c4aa88c716ea24641e38fc505a70b4c50843c79442385c2b6423f801a003c741823f001600b44058639243a36cc6638429157a0cc454c83c7152910a60068e830b9e174c21483f908e7138c34943c7895e176a11fc80b0d8104de0068b43001a4ce405d800f047e1b9c3a483c70f1200b407b86a3001612ec77381370e3a07e43648934878f1d24006823f0dde1b9c36d9339001e1814808875f03f24b1c23986311d1a0f1a239c00d0176003c31c802d08e6232622b936a88e7003405d800f0c0a331c1318b5700160fe42e98331066a0cdc14187e9259e11ca3a4c00d047e1b9c05d800f0e923d3c3c4d0090f2207c439285d30976232468c4749801e1894006823f0dde1b9c36d93390c0a32c41e3ccff12fa265c23992dd256e404453589e3078e4e0a131ca3d04c51cc64cb84730fd108fe11f88148d8318e490e854c8d4705340a78d108cd72a44329cc91066908fe00693390176003c314854d15123d3c255843b047e2d5c00585e187da38c2255c79103e21c945ab94bc847f32c4808800f0c4a181467f847308c508ee11f823b0da511ce4a18af7270510ee12082450da502ee007800d005650f43e68cb121d1003e007880f017507460e8800a8177003c409800d017619ec21d81d11e9110ee007880b001a02ec33d8673202219fc33e8029005608d400580f9290e2aa42ee83810766126c284850509561b6c37786c7235611cc231894315ee10ea255c6d70596194c3f140bb801e203c05d44839352286c4e08cbf12e50f1e808895528e22c442038a6b13c102ee5bb80ba846b11646e140bb801a02ec00782351016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5345ae91f49f1746cc053855d000e17dc2134f6b8abe488c020800715b64fcc2c14f65810e1f642c98ff2900b16e440247378e6e432a1e9cc3707a638ba7acc1b1004110de0c68e0a886710cc21b8a5e9e9f31ac4fd859b12e1121624280149e6718ac8fd4f2b9f3619bc3a1451f8a3e09ac3a1867111d93c7e027893e9e3b3de403887f31eda10742b14f19818643445de893e9e2b1b6c5d385bf16b139be73793be9deb104425f48c1829a18e2412c825118214d4268856d10b200042214ecd889610542494d0980422c4c6844ec18f960fe2223c449088e18e275ec54b1d5f14dc29a8a168dd319cc37486a89b830bf46e04e9f80e60bfc2dc91d101b52e6613e82af20b201cc5cc4cdd8ce61b9c12d8cdc9d2b19d43a5860f1d2a1434364879921024f0274ac6750e3a1c7c1f993230d5e48ec4904e939b9a2e0ca044e87936643b44cc4e83832e1f2c12d86d30f221c34773802c9cc719d47bd86af036206bc7ac919e8be717a42f98e5593a6182c4ea4e51aa1a483a722cc01208e0032096c62f0aee215a095c12d02560b02720c62f08a2215a5fbc6630e5249845fb4d9b936a27ac4b3826f1b35387e27d89491326263c4c28e13921229726fec04d130137760d886aa82c304a408181609b6b19cc91d4db39e86503a6d4ca151426283465f89f50dc646e26cdc9e513de1f647ca86631ed53636173839c9aeb03dc16447598eb21eea372c6730dca1b426b6c8871abf555c9074d5d81363ec26aac1950399350650589e313423bd44b54d3d83d61c82698c67f127d34967d98b1115f214d46ec8f7d0802208c41d885320360b047ca808900b91cb6129872d0f45229645289ee9a4705744b440b9817225aa533ca0b14ce28c2688c67322f922964f08a5d13d5184e3098fb489fb13f44524cdf87e6450266ec67323d9335637386730a99330e8b489e099831f6c8fe488b939e222c50a43c7940611a41e34cbf8ca2284a61aca33141627ec61a8a1883f707ec5054cab94162fcc50c42e985d2177264cc241065932564cb873513291416022800a85d314141f982c88173057417480b8992719cc3e64c27984e2762648c27d1841320ea398f6d239931ce0ce87cc98db292c3318a4098bb06c47314c5b8cea15e2623ccab0bad310650c8d87146130e633c81ad0d5530c658980210fea08743554c2793560d0c5234c23984e4074a8d8d9a81eb03d41644c078ce6104466486a91b4a2a2a600c6a103f12ff611e899697db4e444ea4beb80d62dda5f4c67d14c200b25f3c67317b7106c932945097af17a42b04ba98ce61f343738b4326722a361458a8c877f01ac3e69283240d056e0ad83be96ef09f4971835f04220cca5abc6e317b92cb61f98d7e9653330c3d0445b88b61b42592c00b0cfa1f32565c9411e912b261429282958f1e84661898c9587401c3294ac19eca2b8a55ec68100152ac61418c208f131e244be4a8d9ada38c2116c34d045921ee1a68a6b04ce0b9443d4a6d82ea04648e74a598cea35a2528c7351381232694591d52985220e0038009051a3612413c00b100b01942af47ed8b7241c403882ff296a16e417f8a5103f21f8a3c4cd0f13011d2671b87210e6338dc34d87248e131a6c0fc470588b61532351cad51c6206cc00f84248d27288ca8b897a8cd710441f9854c88e7003423981f88c53115c66e8c988ba7481449f453f93a2273c94b89b31fb62592244ccc113c50dee32587e2867b1c9c3549010854f1e44392423f85fe24e205dc11b02e901f6331837a809b003400780bb0cfa19fc33d804d01ee053c0f1404d80fa204411f804d00fa202400686eb017619ec33f867d0f96003c153862f1e9200b41d49226854f18e46c5800b0a02143c07c8bdb0ca6221c12e8fd1062a1eea026c07d102208fc03e8809001a1bac05d867b0cfe19f43e5800f1e9203e4216802b0f1a362c4208489009a1b5c59a833c809b15f42bb804d054e1f8a244c6031abe4a1a131c67308a216ac7c085830fc60324009423f901e01f600680bb0cf619fc33e87cb00fa08fc1cf82f72772002c07c8652847f08fc03e800d017619cc33d87cb0cbe003c30282630dde14fc3178f4901f200b4420880d066e404496387eb1286122457b85d30ffa1a4c73788c5149241b4500453f801a098c377823f00fa02ec339867b0cfe19f43e5800f1b16002c07c865307022034558426380fa003405d867b0cfe19f43e5800f0a7e18bc131800b0aee39ec07c8ddd0fc514fe11f800d017619fc00786391b16142c28782d3839a1b5a11fc81300fb003405d800f00fa1b1c7a4823f05a618bc9c68ff085a701f4169823f01761f2c006867b0dde19cc7a480f90cfe003c6c5865307021b1c8d5865f0fba0b7404a8995130e38844c7853f0bca016456489ac8bcb25c44b487ed12ed08fe006807d01760b4c7a480f90cf619fc3e5800f085a362c42092cf047d174e3e989b9138e26dc255d06d138108fe19b800d0dde02ec33986c50cf6197c0078605047e0d8c25583810fb6160c03f8a7b131e261c399897f100a264c4ab8ac90ba3223c5e544ab801a1bbc05d86731e922d5c0ea80f90f9608bc33d865f0956422c24d8a7b130e1ccc4bf899307121ffc9eb870889572a646af442d8766194a169c00d017601f436386730cf619f43e5800f0c4e0b4c7a480f9005a) (q (ReplayFast.packedGroup 6 0x1341e8813912922ff209cc997027226021e8c67b07a104e64478565130614646bc833f162e3e3c4588bbb12861f4c1378af515ee22648a78139164e37aa533ca0b14ce3d3c2a44bd98b8a14fe33d87851dc113c66148bd90a7e01340078809101e20442fd8dd1191a13c450d8a0712da26ec11f8b7d1c4227dc729895689e32044007853f009a203c6e8880917b2323467f8d25137227044e48963137a162c11f8d71136e2cf46b384071c5208dc1c684f119c2210c46d8ecb12923df2692c80f001e17ec1478b7f0712255c4aa895d11b6223c4178d7124b625ac4b9897b1af22fe4692854a9ae3256c48089551622255c5ba88db101e003c2fd86eb05fe08fc71080150ade15b4320807f085e054c65480d1009e262c1a48a1519bf283465e8a10991b0a3c4f9896713d626d44f189e513ce08fc4f0840719c2235c46d8af719192f6629f804d001e202440788110bf6374414780b11852222c4f989b513ca279c2448b7b96ea255c646488b8162496c67f815d0c8223e457b888b16f626ea445c15d0162496c32088f915ee23ec58888fd11b608cc62b89b9139211c46ec8f7d1fee2cf229fc8091022203c7988cdf047e33fc614853f12ca259c4b6959712f514fe28c8d711116184459e895712aa2dd4588853f09123f6c5ec4d71944627944e88d791161344e50c85351415337e407800f0dd620444048cb51c4233fc4c685190c222cf44ab895516ea2c442b6842f195225fc11e8c6d09ee277a65ace211436281c4fb8cb529a131663088b3d15de3c2a5dbc6191e152ebe4da906713911d5e199832d028e3f523aac381065a146235bccff1372281c12a8a091ffe2bbc3ff45fb9a263abc50345199b424e8a195cdbd13910b166e7933b05890aa65138a2f0e5e28aa152ca05080e2902046c9bd0712279a007c00f035e398404687ab0dc90236217880f001e06bc73087570eaa1c9c375889705fe0bcc171867315ae09fc7a18bb7001220443ef87ab1a2206ec0ca808d1b3201cc662408d9e86023405cc0730ab9023633986ad07f62b548f3898d24b633fc152808d25c603a46e8804f06560e04400895712b6236c42d8b751202154435b848901723062152d25b19fe3ecc6d082a51b9e26d44e491bd12c50a9667f888d111e2c444ab87e725123732007c6730dd63ec4003880f0a32003c5ac82f3054a381c688903508ae0fb422a81cb0b820054354802d1f161d82152c80f1f621eac62c400f9f622ebc22b8fb1175e0fb433986eb0d521eac68881cd004e06ec3b08727174620242178d710a32203c4088cdf1e220b8c17f82a50552362c0bb85fb001e265c3f38f8f1f8225222fdce2119fe17ec09280dd1f86288c50c89e51376431c50b4baf8dd62eba66fc80f0dd63ec46b885190b821f7c7108cff000e19cc40886a9175e00543b087570f5601b47b78d11039a009c6c580af01a2054c66f8dd1131a190447c8fc795ee3732689ceaf1a2535c62258bae8a33203c7d886730dd642144088519083600843548d6b00e63eac3d585890b461f7c2dc85611ba2381c18a842f17320abc13d8cff1b9a255c4ad8b75120230642b685730a7a35c260cc96d143230644f24fc39316186429e856d11c623a42e34fc199fe223c5ba8fb712ca27344e8929719e53ede6d08dce975f19cc5d786e49f6b278c0ae896a9f6727444e790d513bd3ec633993569f1f26fc4da89c912c622c44d9432b86c20caa75dc62d0b4e160262cc7850ce61bac35493a70f1a1e2c84283ed082a106401686d5002a00840e68b5905e609ec08d8ebb18b2240c052814f16313aee04c8eba9f1702640b18ebb80da034262ccc59082a1702614c80f13192d7679b8b5d005246ca419c2f91c763aec04e8c29050a142c1d788328723343c1c88fc69c7f08bc891832e991b25244788d910a7a171c2e28c698fce1fac2648107114117465be83890ba2255a457c9bf0c1626f2455c8ab15ee22bc44787d31b9a38fc8484a77a70631e43e989c7136a26cc3b68bbe9123160c2bf814d1f15220e7c791b2877721041d941e98db6202c40681e919da411c6628f3700de019403f802109c6105c0fc800b07763bbc2f9cceb0fe90eee95d8ccb0be60eec64645f3a0d22244447891512ae342c30291f5085e1af4a0a87fe877741a495d8c691b76220c4928af7077507a695d86db101620342d181e90b0615fc03f8097013618142f990691a16255c4ac888f18ee31a46468dbb1107220c4f589a914ee27026ddc9a713d229dc4df4c8da38e27c44d78bcb138d220e4418bdc98d3267c4f089b714ef0e245e5488399161ca46349441179627ba2f9c01b14e617cc0fc87b68be7006c5398dbb0c6e141c149888283d3007c36d880b101a168c21790811e5e201482387b70fde17cc27c81e926e60fd400544f9a576332c83484f914ee0eee3fe87ff077627a430589e694ef255c4ac891318ee1af45228a3313fe290c28e87290f410eee1c491c7288226f44db8c69137e182c28e8d29077647e22b3c2890acd17ce00f8f2f208e1fbc840842f25761b6c406888320d23234004845d0a162b6c03f8a77199617ca53bc9cb13de29dc4f645f38be6255c44789130d7a50544d58bcb138517ce3fe8c710be53236646800a9107220c0f4800a94ef368453b4ee9838617a47744f378b463cdc56d4f8f8052) (ReplayFast.packedGroup 6 0x13c34881a1056108ce3058a2e8213182c15440c3801e20240fa86eb1e22162440788110186042450589e3142a281c298896b02ba190447d8b11162e337c29f89ce8213030c007880903ea1bac7888589101e2044084823313d228c450c8bad17560a94a6589d51292453c46d922e854b1bac298880f001e28c40fa804d0a7e289451a8537197a2d1453342338dd62044007880f1e2220240fa80c3021216241198af911b623ec4a486410c7e1f9c26682a529a214c46438982854b1bac408800f101e3c4440481f50186042446d89490fd6083419b858911ae22cc57b827d009a0abc15285310a7e0aa421e85370b8a128465e86ff13d63fdc401443daa3a27ba152c8db12922be447d8a1b183253b40368063143e3d241be42338dd62044007880f1e2220240fa80c3021216241198a1b054a09f4026923f1d7a101c02789f7055e08fc19b8c3b18310a964f289d129a2453c4a687bf120232d411f8c1884671bac408800f101e3c4440481f5018604242c485310b560a942a88233009e255458887eb066e0abc13e827f050208f490e8ca8854b0a9413e804d08d6101c4f58973087a289a235c9e112d227e421ec15d0692190402788fb09a60aba152c2a5080e27844b48bcd22dd0a964f58973179a4b62119c5310a9215443df8537009e20041c082331b9a09ec58c90d10f262ef42e9423384fa013415782b1011a0d7c5f181b48213162451c89f31482288c29885ab12f62814152815d0c8223f447c88db15ee48bc2a48f050a6e277c0268a2e8187003c40481f50dd63c442c4880f10221594119823f018628e44f98a1514824d1c50282a50fa2338446b88dd15f22bdc5b888b3105623ec7828f0b0c7e277c217846b009a32a45178c6d14961ff42e286ff0d15030e408800f101e3c442c481f50466263405885650d661f4406189491286253446d8b7515ee240473c8d67167a08dc1c081090caa09ec78c8b1882133ab432087d11e1633845f98469021220941c48ee481871f443758811001e203c788858903ea2024119823f131a030c11e8ca9085e10f48b792d9229e278c785840721fe238a21ec56513ae27344e79297080e2dcc67040c38dd6003c0fa87eb066e203c78885890466263413e82af009e01b403180c31e920df421e8cde86fb32a43c28a6506fa36c221ec7d10aca2fcc5ff843d11ae10bc1c08af7163238a2119c565001e20240fa86eb1e22162440788110b8208cc344888b13d226fc13d87d1229e27545f188bd1292236c78f8caa917b203c0078a310dd61f9c65e8727146a402433d8785206e44bc5ce488b8dd62044007880f10123c442c481f504661a24147888b12ce27ac4da89e30fa224f432081571d4625244ab87e70fd63b4439f88a091172044007880f10123c442c481f5046615945bd88bd1116258a5bdc6eb1022003c40788091e2216240fa82330d1209ec5bd864102ba25ac3e8914f12ca2f645f1c67f039244745c04bd98fa209ec6c1893f1632013c1c0843c96f707d4007893d91f22bdc47d8b1104f61fac59e833707020ab48688b19031a360a344c97b147227cc4e48a1502ba09ec3e8864111fa236c5ba8bf31e16013c217930b055e2fbc49e42338aca0adc119868912f636844f946898fb20adc2b2828f131a1a242448b7b13ce2dd402689571b991a263ec82b717c6373c8b18b7f11b625ac4aa8ce10a6a1a2455949418fa243ea0fac80f03ea263222dc381188907d678885a3131220444c186eb051e2044007880f1e22202486b85a31282116c5ec8dd10b123abc0fa86409d5f1f4447e88f916ea2bdc4008381163201fc7ff898a97b326346e8858913162f644f289bb1832394e59b90c497b333fc6e8853d16f62f8c5ba856d085e38a44ad89010c8205745ec89629c5333fc3fe87691e921b425f1c8fd12ae19045bf815d12c52dee29e89f312ce26d45bd88e088b73c442d190d70dd61624404880f001e204422d8be30ed21e14714867d0f9a09f413d851919fe1ffc4aa8b111326394ca768a1a9ca708f4a5789f31b422722714c9411bd52f8e4a08be31bd734940054be38b46002433e8d7f0da60fb422a8fab17c618e43e6827d23392f8e4a085a3004e073413d8deb0aaa539a22dc00f12823c442d1893b0dd62f8c208cb2d1e8e104422d4be3801e126c7888809101e20443b4878517c624ec71b827d29ce15546ec4be38b4637bc5f189551232264ca9489969bd74f7c95a8b189b0724fc02085d299cb09ec1798d8b19ca434458c81c90e2a001c6c14dd984fa1f347a4942d1c6e422a6e7c4f116fd368694484f116f936665bf8c0d2a2d35c657b90c489e3255c4478b7509e134d636887b1092d349613f9282991b01aca1c4bd996fe18444ab8bbb911e2dd44af84f19a6a3a2a195c80902731bac2788531102230a409c832b177514fe33d9338865720444c1800f0dd614c4195896312d625cc4b7860b218a14dc86389550e4e1cbc4748bd912ed0cae3758531101e003c0ae8c8d137222bc4de85990a6e190447d8b1111d21f9c2e287270a7e0caa646c15d0dd632345068a090c164314863895b0e5e24045088641195211446354c8d82ba166464690c5131532364ad89010c822ff6305898a977725ec4f989c9142a28bc0ae8599164f182c63290c4827330a43758811101e003c278853111ea))) (q (q (ReplayFast.packedGroup 6 0x20341548abd1ba233fc61d802703ee29cc25886810e3a1da43fe880b131a255c46d827d06c60bfc157806d2086013403183c7055a063c108880d055230ec01381f714e6002c340802121ca1384014880909621c743cc8c610fb61aa44058abd0bf63744027803a98c3023c8734c3b84fa03f442083b318892af613e82ff055e018c0369043009a16bc005827d0f9a371c340809b01fa16a21e3c27d06c630ea154c27d06c60bfc157806d055a410c0268063157a202c4068c6d1ba20aa41e390e6957b09f41b1906506660eac07e43c784fa0d8c17f82af00c601b4821804d055a39c40d781b11626002c87286770832135c35486e724e6418404c80fd188a3f441c08faf0e390aa617f836320860134405880d04fa0ab4157806318da17ec6e8880900da013c4ab895b11b62dd448082a91ce2567c0d78b13087e002c33b84190d521b9c61a9273279641842a8807f078e15bc60a89f68553202c4c688090552265201dc03b1412285c2c58bf285530d8c17f9043009a262c17f83632086202478a860b04fa0d8c17f82af009e0ab40268c2d101a202c55e8b7d18c20aa47fa838121ce4192154c60b18f20aa46368c87047e38844fb854b11b23052643d273189a2872154c60b05524bb411f89b717b32f6460a4c79940e26e4636c5af0a6202ec04e84850b0531863df85370bf620044dc83811c5d2af613e836305fe0abc03182ad0342255c484803b0f8614dc506868d1afa1f3455e8b7280772554474827d06c60bfc15685c701ba00ea61dd1eb20c930b640689829853168c22886ef194e2ffe6e48ae297df439c1564be39c962f6646c8cd8979b271452e89c0975b05742ce8646975714c42d780bb013a12142c24b7b93fa1ca45004b739a6628325b8c74b0cea3bea5b4ca730fe92c9e73c8ee50c812c2e3e88fff0c323872579c53d0c3231ba532c08721823a624efc2672aa924f600d81eb23750fe62ad85cd07f1247e908840491bb10e48c988ee917b142c2268c2c915f157c2708cc491172d1463d485b8afa05342a6485384f60bf48688b0b0392360a28ac5150ff920ae3058c148657030c179832a8273168c17f8e9f00e204e406b80db101a3e7205dc2ff04f630dc717814101751ec62288c1f1e0e140c42b47858ce6381c3a1d1af0da9147e3e5905525c6293c19988410e22351a148c4e105663d0c2ac85fc821b106c2b083150d5d00065888af90a6e1fac3f38549041a043426788371046006442988b9123e1d0c000805d0522147c79588ec8003000401a8fa508191d0e57c85370a92133c474840707fa1d0c28f805d006a00cc47687011ff9147e57c8549099e2c8c28f88168cb333142af84230c01134e46f86352672002c20d8e631d610df62d190470aba3cdc5ae91b30c6215fa162ce2712b50aa64e192bb0ee2182c3fe42a58ee21b842c881f50c221f0c637423d98024de20fad09716d104e62dc8e9f0fda48c483884e10c0104262d8884c801f1f9406182ff05e6003c4088139047a30a4152810903ea286c4f589731382164c6e742a585fe0bcc17186b30c0a182c3088ca71e36285c4b688b113a209f499c92830cf619f400582a906be19620facc2901860bcc17f8811021233fc0fa89b512c626ec0ae85930c8223ec47c8b1115ee32f415241f581860bcc0848cff18521f9409c823d0b6a413c17f82e3101e1bac40881f50fd632f419b82a512ae256c42d888f12021ec433d87850da606ec1be851905890df62da80c3209e0bfc17982e3101e003c375881109a60df23d8c43d143e35cc4bb44d384fa001403582a90abe157480984e1099b006c300437d84fa3d243698d3508965544159804f00e60df426942a590021ff46e68c7907021da413e867b1b8a36149ab41f59292250c4a68b7515ee24045be896713ca164c8058d2f1b7d042661480c305e61f9409c823d209e0bfc171880f0dd6204460f8ca708a22bcc81f85270f621b5c0a69305166a18dc64881f51286042457b8d94847b203c4c68811001e030c17987e5027208f415282ff101e1332344c3370855133629f86891056259c4b78963099a25da415c82b136a22bc4db8dbd02ba167483b482b8d12262c305882b218a260a415c95512b62c444808cbd087a3224500468993d625cc4fe8a27138205742ce8b268cab3d944b944d3943e25dc2c994de899b1cbc86342a9a05630aa152d3390cfa09f4941800b1bb201ac8158c60847b030c17987e502720bfc171880f102226340fa8109130107d600786eb10221f9c11e8727195219ec3c283d107e61c72084c5191286253c5888af7105e2cf467e810912da3ae45868962821314643f28ecf299e26d42d18b0c8187203c37588111012030c084898d03ea374411985310c1625bc4f382a913a507d640489971022260c08489810dd6003c4078f1103ea030c4c686150c2e0a9429885ab130e170c2c48b17070a0cfc4a4894311b62bdc44c82a912e625a4203922f0a92154463887c70a7611ae1888e5d061d0aa600781f50dd62c5c4a18af71292236c78885ab130e1624195827b130a263c9178e6d18e2013c3b4893f1a62072436942a5901e11f40614109818607d437588091e22203c007827d009a374429885ab0a7e042451c82a51415042608482330fce252448488db0c1628244fc8a2712de28ac73684070cc6) (ReplayFast.packedGroup 6 0x2be447d912516d5313e4fa8a091416281c2fd8e211f5a313c5e148ff91fe18fa655c9af12c2269c4ce899f175b14745d64c9184ce0bb2647c60b22c932262f5800c990716c4615855d1d624e7260bc267182d059e1a6816697472dd446d85fb1c423af49e54b458fce1f865a283488d4b09ec1799061004e052c0e790d089c719cc5d186ab09c641420b9c5af0fc2168c37390f30d4a3e4208dc11b02e5093601681c703de1e441264c798cfe071c6db86d298db19f422b8c3b8afe18ac42dc58310b615fa615d1ad24152c7635586a903622c725f7c0730bea15725f5c02d039a50f25ccc21f03692cd609b854c9643182c5054b159462182c5134ac1997e18fa55ec3a30659299636891d710ad22fea808b349127487436c878b16691e36369825b0f2d1e2e0a78cce8eaf03ac2ed47018f1a1e2c01646c1962a12e431785d5022e1e3c33d8d57125e519453995568d3f53e495b87ea8d3b4e6c92985da8c9706ec25245a98c16350c085c291021514867fa8aef1ffd147e27081230c0113b6744872488b727cc4f1853708873ce43f34363829e357215fc7c3162223a43f387010b890af62ea8ee70c961b02154d1d529890a463fe8237100102e628e91b8816f1bd44998421209e126432b8f0080ef55244324047943627ac44989d680770d8c13e880b101a202403b8005000e02dc3598047017200ec0358291055e404c179904f0fba1f7c00f855f17d6109c0798ac102bf00ac1d9403b808e02e41c08c2d016e1acc0c78077000a2024406880b007609f41b182bd009e2e7c0208841057e1f340af82a9076600a46a69233078f16042d590a0855300ec4058077031e02dc02382bd000a2e7c15f86b32a850846203896882bf09f435982112a86057a023c18f00ee0014405827d0552011c5b382be808f063c15480470bf6202c01d925b016e1acc9398dd106c609f4009807710122034076804316260abc87282f30fba1f7c2fe84dd09c212645b38c8f1042342c93d895712b62dd44808e431869011e01d836304fa004c154818f00ee001440587cd16ce0afc076804700862c4c1578fdd21ca1f743ef869f0bfa137424c9244857f09f41b183330b52006c15f40b7831e2024406880b007609f41b187cd016e0aa43398b6713da25d45078a33145241a40ae85990c16190447d88f911d22bdc1a0880301ba116a05bc0b704fa01dc3e6818f000a202c01d8363185a0a4415e804f173e019c19982bf0b5219ec4ba8a0f146628a40ae85990a6e182c7c642bf803e08542fe90e4857b063c03b8005101609f41b19013003e006c2fe8c82852302e403b818f101a202c13e836300d630ac2d183af282e439c1d983330056011c84a40b7816e2622108cdd124b617ec5038c1911fa23e446d8af70a962004027919719fd02de03b880d016e0aa4148821113d90aa603b827d06c601ac61582af03621f7c676855c85230d8c13e803b00ee02dc0028291055a0abc0d88b9f16ce16a2148c03b101601dc05b800705e636d414842118ce6237a05bc80b031e01dc404880d00760d8c61680b9070202da0c7c077000e00140268abd1552422ca168d531bad02e603b800504fa0d8c59080431c12404a05bcdd1005e02dc003800504fa01ac61582af20260bcc00f821f04222ddc3ab80dd01e60ecc01584bd0e4226340c782a9145a25e405c89c6855343f44aa88e9131614f42e3418f92ee28ac4e280b98b2614f462b40b7a4b626342fd827d060a02e44b78a0914ca26f417980b681731f447fa895712aa256c5ba88e9120215b44c387a9228e0afc2e385c50c8213b407283e502ba21844bc88bf1f5a110a03bc03b04fa0d8c05c818f00ee02de15680b7055d057e1488dd124b626340af8a09142626e412a87711615057e15489bd02be3fd2154ca6512e625bc4bc91a70cc23dc43b882bd16150a46154897480ef063c05c804d00ee4394404880d04fa0d8c1798291281e007400d851f0f990aa650e8a0f13862994519429184fa0d8c10f90e7036a41941998757078e00240c98147003a33e41d98725005612f20c7c18f00ee43943ae874b06c609f405c803b173e2aec2d4418f84fa01dc8728fdd0d3a1f3205cc07721ca0d8c05c8b130eb601cc5cc8fdd0fbe1a9c2b140b9831e01dc14882a921ca202405c876309f3138c2ad40b9817229ca154c27d06c61f7c5f74291985a063c03b90e510122034405803b04fa0d8c83283330702051c14882af173240bc3a884d909c6175482387b70c0a362c31c85890fb616d41d9930d0a1635f43e6800b1eba35fc32f81bb24e641a42908fbd12ae23e4489849105523e22248c975148a28cc5b189fe855344dc35f429184fa0ccc3ef81e78ab615742718a4e831f01dc8728809101a202c01d827d06c6007c00d8753042a1d745cc906506660f1c00982f30fba1f7c07b8f4b0f6e0ecc3e6908300563d245608ae32576263c56d842f0c0a36aa03bc809101a202c01d827d06c61fbc55e901500ee33b42fc85f703d608440f38013055a0a4400582f30fba1f7c61d86b10f9a00a46a683f50cfa14bc8fa849113222e84a1584f880ef36cc0c78211001601dc15486770f9901de005807700420abc80984e10fba567255ec5e900990aa600d8121202500ee13e836305fe0abc03182ad2086013403683c7031e002c10880211016)) (q (ReplayFast.packedGroup 6 0x6840238a3513b6287c4bb8d991389011e2c48a7712aa226c023818f13ba34144e34047808e275c18989c0831f255c48487290d2103e62f4841b084619cc7058c310f9a065c077800a817f20344c1899308ee202c0c785e9101202fc2d185b901f22f5c6238edd1b163e0c31c9175051601d481381e900360cc493281f6851717a4002828a83d301d4813951a81f302fc2da87db0b72168c2c4880b0bd2203440483fb248203c407c80f7155238dc2ea86051b1618e4986850b105a49cca3a895712b6242448081e8905b2d0c6bf800a83d312444168f88817f202c2f4880d031e20242ad81c307f6490407880f71dba05d45548eb7017e07a45a9482d8e522fdc65d882c96a74aec4c7872912fe26441c48cbb16a63baa0f4c2f919621f8c06c848d0e1102fe0e1818f0bd2156c9208edd017e030403f880b01ee2034078817515523adc4be83fb03d230dc3f192730db6263c4c689890c222fda0f4c80920e6349c0f4897f24d618142e84eb78bd2156c92080f101ee203440581750386063c76e80f916864cbc00586050cfa104c1f68cb1166a1f7400a80d900fe25f44bf85d18fa6174201eca4912ee287c5218a011c5a41a430886e11e2600f2554c42316264792532c00b0cfa2f5c53283f30d390a2e07c828b15523e0c6c5863922ea194a3dec333108207da255c7bd0fa626dc4e384ab13913a5640789948d1b3d843464e6383422b523f0c7e118f5363e1c98ec69a3331ac7248549042225ca5f3c9ab004a2762347c68f13e51cf62cd8984869f1cf41a78f9892470d3402c89230a9609a42cd89cc96e3257c4be82eb1305183e4f1896713c2166c3074a2b93c627a472489668337066c51a460f93c6259c4ce8f4d13cd066e5158a108093202433a874b053e1b9c024800d03361f6c405860f0e9619d48408b711d8a1c72307c57f0b0605346c786370a0e1c720cdc049053e19d4404803b0fb63a545b38c970afe160c140903c80930a7c373874b1012168c5b38049208e3dac6b5803b1cc50126373867508363cdc024800b050a066c05387230e3e009c75b429f8e960c1c68c860f0b461f8c5b3829f0322141454881c317cd183e33a874b0d520c1c307932300763be268cc6750e961aa4183841b07de183c01d8d189e3327b44ba8a45141e28cc78c89ff1eba236646c8bac922f245c8e0899c9ed3182c6334a2b92ee28ac5d289ac9ebb25d45198e4913553d0e3e78e249e7309ec140921d0e852296339867b1149127e250849e9e631f444f24f2b92ca16744ea4f1f88723dcc5e14f1b9d722642590cb2114113c665148537141d3c564b5853712dd321650e8c85143d22462bf8583112205348d9855e9df7240460c4ed1931614dc4c34ecf87263e52766caf7131a2cf44c44ecb934e266c835899c9d7350bc4c94ccd80c2176c2eb8507097e19f46664d9b9b36272a757c389130539c68928974813f027c0054e6d931a39764c1897d1302257ca5f89869c53287430c8a2890eb21d45134e278b561bbc2288a690a1e216a70ec0dd06611cbe4c9872f131d376614183db04be083c196425f8506097c16c4211842225aa6e7c9951302264c3b68c709a8f1db467a47438e861b4262bc27f1a8d181e3038c56927b4dcc49e850906f1371e0098bfe858b0b147824dbda1f243f26dbc197250536ce0438b0a9b43181c7b44d958fc6169c40a43d38b5e0bfc13d8c37013a0f4c05d864f0b012ffe5ff857e95c716ac37a8c1f08a23b6c2818ae29ae7002433c91949acf24047214d638c163892691d0490b892ff65fe898c85e3348c4f0406380c60bc4157406780ce002a6aec75d1bb911e623c92549aaf0bfc2de808e9aa7143c31c4d4d9d9a112c29785031c0d351e13e828125a2467a68cc6751df134264a887fc99cf1bd46844a8b8dce2a2a547cd191082066c5474a598b6a29625f3c6750d521aac46a892117570de4284871e951b19d47778a8d16cd2e665f38e3096a31f8c37b881488cf096c36a8e0b25e2119a365c009000a554436586aa917b09ec17c8e2f21ee2d445d5478b8b7620523b9c6dd0ee651ec3d043c392f2271c51080870b1e14820afc02902bd0e864d2899d1332268c30c916283e709f419941b584fa06d455081f2836b09f401581f110820cb41d4824b1e960e8415982af1dde1f341e181b517321a042d1801f03ca013425e43c78e3e1c9426c84bc878700ac13e8eef0f9a160c0da8b990d020f0c00f84bd03c90e8613e88410086361467341f384fa07cc15682af21ce0cb41998147117a00b20f9c3a104fa0bcc66790e703e60acc3e6868100164c0c021832f1a8e00b40a783c70f15351e01483b2917b010c0898b9f01fa168c317954323690e8613e8d6306b20bf487382af065a2af4199839f074200b40218113173e3d2c07e85a30b061b0445e41d383a62df2694c34d215d2f06270855e919b0ea47ec48738b720bfc03880d6881300a401583b0830b19842008409122614dc3e78d070ee223bc43287fd030a255447489190682171401f84f3103e21cc46684a70e5234a45668bc115b12b065608a0a9a6b23f447d88db16220d2488787ea9a67280c50289fd027627fa697cc1b12c1342e52289ff17b228ea67eca0319b228fa66fd12512d9333e199832d028e0eca65ac77120412a8e4f2899d136a2a8c4b34b6b9c92) (ReplayFast.packedGroup 6 0xac16941ab8f96099413f903b04f61d0c22581aa841709fc79c418f901200f415180470096178c1ba4095854600f4023804b00fa203403185e31012003402686050c6218bc016809505e6072c8d5827b1592174a04aca7712ae256c484890103f631ac5558641031e27c40ae89788097018c02385ed0bc617bc54c8809007a003402686e70ce61d743548c3900261f340258137012a215c57183ed1769012e02583ed2a32215a025cef50016012c2ee40959b1604dc98688570da60fb449b81cc80fb203402385e30516018e4068095008e2a6401e800d00fa0dc403187cb215a3d22031c047153201f41b8803d001a02546be85e305561f3446f903b0416093c03185af243a15fc2e68ec080c7202401e800d008e2a6403e820b06e21f3413280630bc60aac02681ab8356261a105c6e71ab906ae67f8981017e14d43b1818f092228fa05fc9f7143628641058a1e80c709ec5ef806303562c9203ec0470bc60aac2f78a99101200f4006804d017e1e5c03e86e70ce61d743548bb507da215c09b951880fb38841c7807d146a38b49cb9103143d0e3e71089e3140e32fc4e78df50cd6282a03ec38f00fa27c44ee8a3f079e385c4d78f050cc637ea03ece210eda1ce403e8a3113fa275c92e851d058901f63b68e210cc601f4a29899e80fb198c03e84071a26526c754438f9be21f444fb8a190417516c51040bf812a011c2f182ab101200f4006804d079633fc2d7808f0fa617cc4e24095808e178c01e804d05f20bfc07c4047901602fc155801509b202fc01e800d009a02543e6827b008d025617c87cb1e92025416d82dd22ea091c96a404789b200f40068ac9017e0be40268de1071e20343f180470baa04dc15e40479012082c023438f89b200f40068ac91bc2002c3e680bf05561e5c17c804d08e629843ed92791182175c1c78e908f2f0be4006804d101a16bc04e8a55117a349c00a92790d8a378226cc0bf055600f4006804d09b21e5c3738673192614c48228ad503221a8a3cbc03d009a02fc40688090556264c4ca818f974e20b43cb8b73031e273a416c519120a2bdc2f987d31e411e5e4c28a5d131d124628c8cff0922198c6f281968ec738844f78a3513b638b450f866b8c220b122f9c9c11372271c4df945b136d13664068cff017e0aac404803d001a013425f86e70ce6260478b82ff1ae6023c3a188df1b6a0fcc22a82bc897f26044c78cff130e14642488197130a255c7098992892333fc52489c7079e385c33184f6855700f4006804d047e24e417c94330547202401e800d0dde29a41318e40832f3c849cb40bf807a202400680bf101a202c0cb82a3000e40ec15588df0cbe001402685f30b121f6c3ef893f27362e7c2eb86050a0e12fc26c87f5066e12444c08a771306255c4ae8d79121220bc0fd898f130e21b42f289788923004c28c8263092213f22f9c013007a013428c8809001a0dd437782631f02496c248ccff085e261c208c98d18b226221bac995130a261c4c7899328b62632189c9c7179a26da155c005009a0bcc6c18b1915d645d45a742a390162034145c03d009a39b2105c4d90be5065e405880d017e00f4006804d0ce6378446f87cd0096176c2eb8ccd1bae0074545418f942632fc4dc88c519e903e696783ca817f00f40068f49017e0134974803d001a03e43738f49017e063c09b85d4831f202401e800d017e03e40c780091e92004c00e86e7101614bc0cb87cd183e064456a4197817e175405f880b1dce18e20c7c6e71e92002c77385d5166a04dc22b880b0c7103e640480bf01f233e43fa81150bb503e605f803d001a013464e8b25017e00f40268c9d15fd02fe404803d001a02fc02384af001603e43fa804d101a063c67540bf9012202c406803d001a013437380bf032e2f44a70419781f200f40cb800c83d336e44c740bf81f200f400686e70dde1b6c405880d017e065ea3984af1bd5063e81d928281f3202401e800d0e4e136402386db0dde1b9c3b18cf90442202c3ee905f101a02fe01e804d29c20f2c3e089870416101c9f7890d111239748444047808e2cb47a38ef4810b115c6bf40478a121e5ca9080271e9219aa01ec8090bd202fc406880b185a011c3db904717ae16242dc87db0b6a4e6c24d80850fea1c9c01e8b130eba01cc0348ffb0c0a362c986841120d251d44aa895b123224045559171092100f62f480bf008e2f5c9cd80850fea13643db85b9101200f476e80f903d100f640480470f6e16d42dc80bf0fb617a404287f517ae4e6c26c8763043e1f7c393849b0b12411c616880b101a50b48288d7d17be299467f8519131e26344ca8acf0079021602387b70b7216d42f480bf17ae4e6c3ed90471016203440487f1010a1ac40c7942d28e60a8c257800b250626444c6898f132a261446e8988831f17a49cd8edd03d233ac07ccf8329d5021608f821d05560dd2023cc2d017e202c2f488091b9649040e18cc501ba1f6c3ef85b5008e108c07c9273031e3db4042418f8bd2490407c927301ba372c3fa86a7056a0216952898120d20212023c0bf1b96070c2da85e92482202471b8ee70baa308c2f480bf1b96070c2da8e370baa202c6628ee70c72142c287880d081213a430292410b72401c3ef87db01ba0fec6168809026e35fc32f87cb0d36420c7a382db0fea00bc19b8ceb246a)))) (q (q (q (ReplayFast.packedGroup 6 0x89e33a87270e8a1d2c2b8804500fa0aa4373898d049a089c4e7899b12ca1f9c2cc80591292236c2768550844f1c9c3f3894911b61c9c3a2804500fa3c5c3e8899500260aa44c685c31ef604044a58943129a31dc44c890104fe25844b5896d044e2b8c4b4427f91b61c9c2b8874b0e8a011403e8f170f7e19d415486e7131a093413f89a10b321524276cac91c6509fe46d80451e2e1efc4c68e49130d093621d827f13663a1c78b894911b6093213fc7d31e2e4d6413f899b0fce166402c894911b622142a88e8f182d10ee98e87d3139109363df87d32a2901f6154874b0e8a01142b8823b00fa275478b87d30fa226fc1318a1884772ec440a407d85521d2c3a280450ae21d3c33a86e700fa0e54544802d087608ec153824d09761a8a1cac4b90f1e13b412d407d932a01f41bb89890fa2184478b9359139a132c73b4377a63a1f4451140eb9ef603ac3ab85d70e1a1dd470342278b2e147460a8b230c8e185c30a83770ef20e543d2822726b50dde52d8ee510be0e14073930085531d144ca8f7b055200342dc828085531d2c3a280450ae21d3c7bd8727001a475403c857d0b124ac42ae88c91d6a4204034860506ee002c93992a327ba255c4aa888f162216cc154938b26bd0aa615493f08b673cac4e6457d8e961d1402285710e9e3dec39391d500f216cc2be947f1dfd15f69398be71e0215f43b88a392512174a2d9c74f0ae201e48ea874b0e8a01147bd802b1e0211741bb8d8b0b6628e49448a472aee174e5118a052132464c86945b38e9e15c403c8f7b23aa175c077800b2546037439385b313b226ac4e18393244916ce3a7857100f23dec8ea8f01008a1c9c2bec2a906fb27344ea82a513a10dde2d1924906fa3bc49d042a98f9e1dc478082a912aa25645888c7721da2fb4846899e85531ff453786050bae3bfc07780952546002a13fc961004a259203cc4bb08360aa2022c74f1bd215c47bd874b0cea01e407785d711be1f3402288130c9e0ddc09240798e9e37a433a80790016429c25d93a519060034373843b054d01e62be807904fe2d9a2bec74f1bd21d3433a8a4f021200343738e830f9901e63a78de91ef6176c2eb8f4123121c343028625005a4a8c2be800d0b6601e4084457d8012071c66e4079809e1d3c6f48f410ae21d2c3a2872700f23c049bc92f11c0e204c939857d136226748a8899a8afb49cc9ee8cd30a32063c4ab8391111e4d7a2b8c04d1ef603c43a791d50bb612ec70044d9805a1e3c5ce43cf8aca18ec1e744bf8f960b740cc90608923027417c80151ec602ec93c43f98c3245547fa428180de17ac2ae40af80e20bfc2dc80151d3e310c439813f09220fe40578fcf0502108c7bb8b8f0561124643982ff0b72310c09f8805246202ba242c0711ab1118671b8bb320461c72208c09d05f20a0c52a8411090a349a1b9c3731af5104616d80d901ae54040378174812f1bbc73e8063012e3d221fcc2ff0b5e41c409c865b18850ed62d783010fc60e94047880d04c601f49168b4326d648743148e7f07f2331c0fc891f0ebd0a565a68294874b3d243629144853f0a7c01e43698012115c3c242878dde114459d86d50ed2192a131c2f90b5e38e452a845904c6053c14387cb0115098e3c98262850f16bc52a84591c72053c0458ad3050a0a1c44942f586d60f6a131d21d0afa33ea0e2c7cf0fa2291451081898dde01d6131806280d722d445c886f1086205c00c8ad90c1a15147764041801a1f8c600855b23aa157c01e823d0de22054499801500d61b6c03a8369008202847ef860528fe3dac1d28c3705ea054c0dd81c5076a06220e2c6f11286253457b89012886190c3e78e2a80832c7c02081c486d31f8c3789069146e28cc51c8a35134e1cac3e7802521b627541c0835b196249945c086950d32230a03ac98d001a30042ad855f1ad6264c95d86f120d200348ea86db007a11841b48411122a087410b89590d6a510c3ff860507020284a43938f00ea02f456d898888c31bc436d8a470ae22912208d2bb0de241a460086db001a00f41b489151226256449486b528861ffc30283810142521c1ad926500ea002c33b86af04364e3c05e8adb24fe27dc67183ce86d34aec006803d132e1e542178369132a1cac98743698c0a18448fa898880d700343f18c010ab647542af803d08221bc440a86db00d60da40d890692a120ab45ef88f70d5e09fc95d80a1132a1c9c005860507f24bcc217895712b2244c63b898d0f424ffc3ca8e2a8823003411e9436871f47542ad855d24821074527437580e23e4a169c5b516a10aae74b8a328517319c14587948547404466590691a6607d44958a4482cf11840b38b8c8517181421791f4849f1f2c6518f4883571c0436b418f922e258c4cc82eb136903d61c4899c812b26fc30889ba808f011c2ee92d1244501f62d7809b2005018e7138b3a809700f440a4047800e00a407a403d807a011c025807d101a018c2f18809001a01340c786ef035612fc04a87db0b0215fc7a582e883570bcc13d8ac90ba61f3436391aa831f018c009803d008e012c03e880d0bc62024006804d031e06ac3e68f49049e505c5ac8ce523562e7c2e086cf09fa1772127c04b008e17b401e8809001a01f402685e3101a063c0d587cd211e4a0c031925b0a3233fc4c384bf082210bc8ab852f0a06) (ReplayFast.packedGroup 6 0x14bc5a486b1003e46323eac7d518ce255c5ba89130ae62e1c454482d8cee4bea402cf370abd1fee0d08bce89e32dfc2c9861109e1061630585370dba0f544ab88db030a15223cbc8d5128d1e4e2dc87e28eeb16ac0098c1f0dde11445ff864d1b851dce0e4809e8ec71de41c587fe8ebb185c0aa400195f200041a4474f8cfa19fc98147458d8a428239ecf7b16391c560a692108daf1cac3b680b88d9f0adc45541598fae0562248c26309210a1e3e982868d6b4aec6d546a7827645aa2d9c5650b651a863ea8f1e8d3319843b9466b8c22250231ad2bb27b9070695d81c0894b1f4c2524613926e29f22d6c7d32121161615b8fb689ef1f4c27b443fa0761c521eac7cf19690df63e98d8e85d709bc76742cf85d634a215ec7d120090a9e3e88bb6850b1f6430941e381e6078a0d2c6dd034909fe2c590d481fb1f4481040ed85062332005c0ed001503ce079800a80cb019400540438086002a017c02f0015001e00380fc8157001c0554005800a03f2053c005014d02a600280a8849b2eb44c241ef8fd625ea0cfc44d0b5a16120b7c95117b904464d18a1712da01645a2407d8b2a2bca03cc07d0bde1d2c4cb86750e8a3dec022807900fa05bc658811104fe1d3c393824d0afa067c0f7424da4e64c6c1538619134a00944e941ef800a16c42fa859f049a20cc8fa921f023213fc154419f80f20a1433a87451ef601f40b78cb10bea044413f87270c0a0a9c12690470c5a18ac3538f3703de0b3c0cf42a7a80e49cc5af825f8ffa500c990416f82221d143a5881482231d143a68f7b00f201f413f874f05ee204c2f7811102de09362d18d6b0d421f8a0b7d2731e2e4ea41be93ea80fb1d2c03e899682230bdc1cf92bd23d2044412f83da80fb09fc4be80790e8a01f44c38991132a1bd488880450e961d1439386750f9e1dc4012824d02de0b8c17b846312be260c4a48059069a236c442829d1d1e153a126c5371962274a0b7c6f51aca2e5421f8dd121561ff203ec9870e8a208400a80790e9601147bd87270cea01f4126898b0fce25245ba816f0f9e0094658898082df27fc4ba82f90b7a05bc61b80d9143a01fc2c68ffe849b1c9c02280590e7a2d144c5407d8fce25244a588db18ee01f405880590be60d241268a2c80fb1f9c4a68901129631dc11b899500fa0936514866b144908de4b48971054e393a03ec94911b6040417c807d102a05b461b80db087e013c1a4407d932a2534480894315ee25245ba85890b5e49cc9c28dd1186a1ff411b8c870d3239e46a78ead1dc901e615e85ef0e4e1d1413f874b257618d403e82bd132e204c03c85ab1aca07741e6824c857b18d4409874b132e1d1403e92bb008a09fc3938f17057a0f545c288008cd73c244fc43d5808a3dec6e885a31ad61a845468e5480fb4aec02287450cd601f41ea82bc8d332534480864113190f56409863480fb18d40ee827f0c6a0e0437a86990cd601143a587450e4e19d41ea85bb0b5601f234cc74d0cea47a434c43d58cd60e0431a92bb04fe093203ed25b00f9093637a874b0e8a1c9c33a893107aa204c78b824d0d33346c34acb67201a2a42126c24d13a901f695d807d132d19ae2f787451ef618d440983b7008a04043a5872710424aec3358a4d148e28bcabb8a051472182c6848bdc8cd720844c68995130a14743f391b9128625343b887790eee1fec57b89011386190c6a18e4b1dc918d63a587270e8a193a075c635132e260c4ca92bb12fe25f45358ca5069a250c03f8b8d15ee18143ff8adb01d5193e4ca86352576265c11390da8c9703d44cc463593060e244bf46298266296a306c5971309181e4f3853713c517ce6358f4f141517be37a8a588bdb41e405545e394d625f22e9c5930c0d16ce92b8dff279a15bc5e1808712d115f62fa8c828ae30e0c90644ed8b32257a254ca15139e25ac4f1920d14150f0e30c89bb07122792154c7df0cb909fe33a93390e9601147bd874d0e8a1c9c13f80730552370417e8add04f60ad495d86a70ac235ac2fa85a31ba2265c5c293dc855309fc7bd874b0e8a0aa440a439598ee2b1a154c5b117dd0a367fa898884ff1d2c3a2872704fe09ec95d82a90a320a32154c2a90e96265a154c27f04f601143a2872705510af64c8898d132a261c4c28bfd1c490aa695d88130fce250c57b8bfd27b90a9e4b8860b12dd09fe3a580450e9a1d143938675054e4d8c3f1858904fe2b7440982af009e325c4cb87e712862bdc4a488db25764f745908ed10a9509fe15387e30b12365440a8b9504fe29345118a47145e2bcc502427f854e365464b92730a3209fa153c2fd05e6146495d828d932e09fe86d8995044f1dc44c840eb8ee238a203ecdd10bf601e49ee90ab272501e65c2938480d3284c1e18a2c808b1d3c2b8804500d201f403c801080fb01a402285710e9e3dec33a80eb0dce01e446f839500fa0bf404788970016326c25d84a926ee0af42e080151b0218e40a1812101a101f63a58745008a205203cc67500f201f2075c67501d612ec9bb845728fe03be66382a681d719d403ec7cd0c6a40e2034c675055201f43a7857100f22e248ea80451ef61b9c78087cd072a3a0c14680ef00d24a2c2ae924901d618e203ec07d05521d2c3a280450ae21d3c39386750dce0e544c6824d1bc2089c1bb8ac9001648749bb863119a9)) (q (ReplayFast.packedGroup 6 0x27c4484862304f62d642d885bb13c622943e6462396ea223c302861113d211044e589b504de188c4f1853510ca197c39887e30b7616f44f0896719e6021c2179075058d1cc617182ff05d6259a311c9b50c0a18444f4844113961fb44b38c3305d5110613e804d0212177c9bc8b0325061104021443b9c621ab4354818d0f5631fa086c7cb021a40ea1b8cced06e210ea250c679105910ee2fc8ced162606c421d82b30f9640ec20d86ae887733b40d885f916261564357882910590f4e00f875b15350e961a689931896252c48e89430e5619a46ce898b1da212842518af70f9e1d8c425861d04da09ac52f437b8606023a0e3c1350b4e071c1bd86490be217d456d91f503c23cb42af437ba08e0f4c1f6859f026a071c213801d21ea4c0c79b8ebb1cf614148118e3712fa204c5b88adb1d76411c1f6859f009e202c311830306f61b149b5843b13020e94687462390162a0c17083a915a6090c4cb89810e42245c68743d3826a071c2cf90471016204c2d38dc30b060f4c315862d003a047c01691b32106188c42d83448cb704ec4c846239dba013c5b886f91dc6331c3c88a3d0662265c808878887a7437487a93a0874b26541d28a50844f1b14113424ba3663dd4213855e838f169c09a81c71b86160c315862d0c9200b42cf91b305e609ec5ac86f903964ee43a7824b0db1071e40585a7102604d40e38b590fc60b8c1e986230be2196c398905503691cc62d38b5910160ef495d88132022263c4cb8525970a149232dc3bd130214644cb826f0d1e2fec5864623a08e2d742cf43d38b4e071c636903b07a632342cf43d38b4e31b481d85f1084e32342af41c78b4e04d40e392210abe0f4c44986f887a7169c8da80290e8a1be4113c4572475071e09a8f2f07da17c426d903b038e18ac3a287cc838f169c5f7881315b655647cb41358b4e071c17f8531026a41c491880710cb619242f88e591e5e47d209ac1c70b4e202c4098995026a355c00a83d31302188c95d8519044e265c50b90d88c470bfc04e8b1921ee102445f43d39aae202c4ca83d31902265c303d2bb0a7f25fc757906928da436a09ac80b132e188c13181c70a6204d436d82ff102626544c789870e6a013413e87e71292242446d86070a7e25fa303c9e10c0e101c73a87fb0a9d14fe3e987e712862bdc1c48f210a7e264a311c1c70df214c209ac1c70a621be40e385311026260c131880b13021b6c4ca85650c7625fc3e9898f130a265c4c38c9513ba227c2039151229a252409a87770ef2242452d86231d361a2a0e3c80b1026071a0fed0691005071e0e380c50df2098c0fe898108b725fc1d2c0eb12f907f60e380c50df2098c2d383a5002a265c22d8a49013625fc4c185a71bce07f4808873083fb4dac90887cd08ae07f436c82650c0a06ec608445b818a071c37c826312fe0b8c2d380c5038e1be41d2899708b640444c18731946225f222dc2e304c6169c9b58eef0f9a115c132857f0b061814312862d17d603049088cc720121c9436c87270e62126c0dd85a51822116c4f341c79016265c2d380c51026202c3f19599132a0b8c4bf897d038e260c518c267071243c453541c7a68a265a075c7d3004903164ca85a7149e204c405959901d619cc61d8c6d08b214b451880c50c9246b42c0807f013653340168c39035a071c393916d18fe14643b4897d14ba26d44f987d321b529764c089971f9625fa062c80b0b4e1f8c3398c6d187611641718813198a0314027806f00ca18b4615802d187206b43938c7922da09944be8391132d28c652785a7132a5664075867318da1a8c56a81910f99193e08f8330818b169c2c080c5055103ae2d3880b1026508c075862516f2177c00640eb81d6193c3938a310cea54fa075ca8d146203aa527c5a7002a202c40987dd149201fc04e8a4e94b308541984a4f8dce265c4be897f257632bc4c14a4997261602518d46d132d285e19f8982940b4e64432424b84964a7a4fcc53d13b5277639a84fa93b71f6483f452d977214b24eccaa5148d1c1662f8a1e8bc3119c4ec802b004e071c38285e119a92766711846693af26044eac97d1bde00924e9c99d1e620092464c67b19611dee29e84430e063e1a0fac97f004716e417c881121ae1f8c852880f19961b6c00a88c9130a27544e989ed13de27a43bd87cf004607d44c0841113c927562dc82f90fc61b6c8bb89a71356560c0fa84111345274e3978a6b1292244c2dc82f90fc61b6c4c88fa108223ae24e8c07f15e1273e3159178939b18b485449b389c2420a4cdc5a305f20bcc7b5496583f24de24a0cd71128524e607b8a70923f1f4469f42d796664be416b867d0db1245e4078d76921b0bcc06148f7981a2e4246fc00d065601341e548dd8c4242da466c27b2861232603885b91d3e203c7c942ef95720bbc1cf8b1f14e2230e46181450009230e9f38145000d187630e838d1001230617c8938915701142be8e510d5522a62d584511026371a2e9c59727c915f633d8b88890b1aac58e81b1035e15f206bc53d0ba50266179893b04f616e403884851ef2005406b821d1d3e310c04c802107b205d440592b291130bcc13d81c91111224e13d8ac90f9a19f497d488985b22bac0a580a890e7203c3ba486f8b724372436c6ef00c512462d784909067163457946b1a5f23cda297c4212052) (ReplayFast.packedGroup 6 0x37442fd80130536289450589711432269c07e8a9d17890a6e4d887fd153a0a6a4d8c7d11e6237d448bccdf13450a6e92d87fd12ae256c5ba89011832190431f856d0a2610bc24983fb0a923ed2064c6730191065e040880d10160034026867310da26044e98f17070a1f4467f91110535020637a803b032e020401e419780761bd40cb865f0f9619cc33c880d1016245c5ac82f320c216242d5807f0bf63744939825f12ae2dd42b78988922f26045fe897f1da213da0cbc6f5032e1ab420a923a832f1bd46ae8ce7003a567c00981af2476202c6a6880d032e09ec5ac82f30d4a41842d59180832f202c37a803b119a567c0098917032e260248bc5ab08922ffa0cbc51900d2496c2fd8dd119fe065c4ab895b16ea24042448dd1201e3062466c675060e1d2c46a86a906f2107c20a802b2032127a462c2830abe126476e85271c7e03b490c407b84f601ec81d48bfa1c6360a1d3c2fd074e23148c088be918b09ec17e82dd20c2063499348bf815210fa452c41b1c01224e2ae855b00de29cc549485b80e20432416c67b26d51fee3fd898090531d347bd8add103b019c1b647fb86860e7232dc7eb0c5e0d22125c5a323ea160c0a6824a8a1301942ae44a5828e001224fc71f0e46142425e4387869a18642154207a4360cb20cfc65b131d04de09b8547033e081c09b8547033e29ec88885bf0dea07741c383c5137a26d4006804d0ce6023c064898119fe45321c3c7d3132a04dc2a3819f14f644442df86f50c0e08fc339808f0192264c3958387009a26048a689d2870f1cac4f384a50741081e2328ae5145e1f4c006804d047e4c7209bc997026e081c4098387132616fc4ca8813222225fc53d849f130612963e983891e7a4f0a24fc0b712f90e1e4ca8a7b222226e450889e30fa61cac11dc38921b5081e2d28a0a826f265453d91110c76169409b89b9142a2824508872b191d067e2328537040e18ec305819f04760e1c5728a4b148e0a1e1338e0e840f26543fd820718be250c57b82bd050e0e1e88892bb132a077429f42878b7e1bd4339808f01922622103d59f0ff614dc53d91110dea11945728a3913621f4c409826713e610a417287ff094a255c4aa895d037622144478865162223a4753882f040e399c5e5865f13b20a1c3c68a23044a0e1c0448025093d1fee4ca8a7b222228d452589c510261f4c4f7944121b20d344d68d570a7d067e53d91112b3e26c44cc917f191d04de11d800c819311443d88857019204dc0cf45a58b4a077440a45a59266205417e80130a5d033637a8421161e03342d24773847e02ba16cc2f722ae2dbc2258e85126e4ee416c82db0ee600b23d2c5b524551e7e4fb8a23140e32e450d4789815e267a3b1ca19137e28944d3857712e11d6e17c87928e771ab40c68e308e630c043c946a18602349a34bc0852475191e2d18cc51366157a31ec6110fa2402c320879d1d462072316c339130515de29e82e704ce276a1b4ca03148a28b41b48a208a73013c13e821288eb16547ff44458a7a369a1ffc4070b3615221bac2ff0b723a7c1ba43698a7a1a8217ac4a10d2e157a16bc893282d05ce1418d8519623bc499f92e501da176c7c1802d22ea327a097c5a71b86160c3168f74825b1b9c1b4411b93021faca02833706da4d5205ac5af0b120034339886d05ae02d40b989491296250c4a688db118e31dc48e8af7120204bca368994816b103c2d1804d02e62534480894315ee252c48e8c771292231c46d89810b4e004435982d70fca16bc2d585650b12265405a86e70ce604b400886730dce01340ec8c070af236943cf811b0bb238c489d8cfb256a42e208dc0110dce0bcc08d8d94816b1f945d3872f131e02d4108875d05ea23146d442f5880e28043b6805283b31b9c701412f809a260400886b30aca0fec4ca80b5932602d44fa89690eba1db42a485510f861efc29d80570e0e39e479381d907fd02d628e863f0c8e04bc4af89870eda18542a485510f4a1efc29c80b51e4a111423a41738b4601344c085a700221f942d785ab0fd61f9c19b872705ea50149aa9011023646640b986730c7a1aa217ac5a3009a169c008867b05e9103e4c585af12be26542c485a30b5616bc2d382d7130a15dc28e860b220223f447d88db162223a43f587e729f2083439d8ed1066e171c2e2810707c2103c5d28349009e46644be462f809e1cc22bbc9870a6e152457c88fb046e182c725899486d7147488042f58b4e168c00885770eb615f444388ab1abd0b5e2d3898c82370bdc08d8029014a233208dc27b05ee004408d82d71d0a4ee401642d784f60bdc026802b0c5e11642c390a3202e0bd416b85090bb22e7c89d836b23310bd617b804d10a60bd43738c07263115de2d185a700221d6c2bb879128fe429c2be475b8b46169c008874f88e615f422b89348aef19ec36980850da207242bb8a832762175a3a2c67b0f9a40ec10584bb08ae11cc7604731866e46622e5c5cb1082175c55385da8b9703dc556449f893e172c2e280e50c36374a311c59521750a8e5d382a2856b3b7471f410d821a06c47a2855f055e106c81d410d8562043415a45bb87aa302c683452f88421bd42da8499092a13fc2974439887216546df44419e6227944f886050c22187c31089e9101627cc22089cb0b7625244ab8f2710863c3a2ddc61113d2))) (q (q (ReplayFast.packedGroup 6 0x29ec8088f51021e298a0e2d13d1706373203dc995038a1bbc03d81ef04272a8453d41ef838a019c11f877501021bbc3c58cff03de084c16782bd130d0b3e3fe808d0ffd0af64ab895516ea2c44119873508c508ce43a8973138232b450d421383de33fc02689812ada255c4aa8b75162211044ee898e83df33fc50a89f312f610a44e48a230ffe021c2c789571616223c51795171bf907164ca89971322019c48d413b8d7621d47148619027628ba040c81300ce0204377819b901a0d12064d4b3162a0e1c3058233027628a2040c067101a0bf460e80810fc616242df80c9001a3acc1a385fb033609ec1d390d1117e2c620cdcdd10d7649cc1de88e111c62dd457c89571d7a18d477e853881930bf460e80c9010104de2158996819301ec550408194f6019c40682fd01022ec403d8013019201344c081370c0a4a240cd895514de02544448853260e360c74283c9173e2bac22782ad219a13f444385d8826f020453d813712aa265c0cdcb1128f104de3fe880319fe046e1c088528193019c0408bb124b6404453d85fb1ba2265c0e287e71292250c46d8af70a961ff40278cff1112084a040c00d1ba249cc8088eb329661aec2c5930f148229345178185148d019e37a8081032e032409b819b05fa359444b81ef0bf6019c939881324b63744a3a895712aa2dd458882bd04f61a941779061230201fc981856f0236288a15ecdd10bf6265c92d947512ae25545ba8b1101f6317c9e789c480cf065c0cd82fd1aca07bc2fd86f5112e0204064813714f619cc409808f00ce496c6e88cff0f0a1ff4217847b12ae255419e8b75162215b43f38a2283df1bd40cd819705fa225c6b28081019204dc53d800d009a19cc409808f1302019c3c2842f08f60cf453181ef1392293450a897b144628e40438dbc83df33fc0f7898d04fe261a0f7c9bb0726436a033c6f500f60bf427181b100ce1ba416c84df0ec9066e04080c9026e004c0cb819b001a01341e282bc8337020406481370026065c0f783c5059e204c6e881c5074a066c6f941c5942628446fa8d3a833702040648137002607bc1e281971026496c1678a7b03360e9407e81c5143e1cac08843a594f637440cd87fc83df02044cb8081032e204c064813703de359417b92bb14f6066c5fe87fc870f28b43058a3683df3744a3a819b92ae255446d8b112712066a064c19703de19d4064800d009a21b415ec9811bde56da064c197019207be33a86f505fa225c0f780790d561aa40d8841f082a315c56e881d004107be37a82fd112e01ec04781ef0f0a112c23d88290dd107be37a807b05fa138c0d88813011e019c37482d9090240a43c78e0680cf1bd417e8897083e105456e802100ce4662064c675032e1bd41c38bb103de0bdc0318813283a2c7c06490070e9a4af20f7c197176219d437a88a919fe56dc4c092650d29065e37a83c303de0af433a8063032d0e1e37a837780f2032215ec08103de0f0c14d8013078a00344be8997132a260c1d2899083df0a6c1e18b7101021bd41bb8a7b13ae013434982cf03de26bc4d189a522fe26b45c282bc859f28bc5268a2314960af44ab88db29ed07be16781ef145a0e1c4f841ef83de279c4f1896713de2f1454e82bc83df0d341d2870514222824507872b057a19cc0f7470598f625244a18af716ca03f44b742cf8bf6288450389e512da0d341d287eb143a252433988850e0a3a3c167469396e21f440e28f311bea288c4d18a1f10f225b21bbc6930dea19d41bb800d0f6301344554377878602043d8898106ee274c6f7931b004a269430c914e8f6319d465886928e0b236c02c854e83df255c4aa8b110fd207bc50a95ad14451a4e1e1829b01020c0c5ca8814819319d406443c38536004c04086f50f1622ec53d83c3001a01341e2898119fe340c4ab8955111e2dd4588870508821ec434989c88f630cfc62589928883003422084888e0b25e44f889c72a2e28821e1c8bb0dea02043c5829b00260f0c1e292bb132e14fc4ca43c58dea19cc3d843c3917629ec37a80810f160a6c1e18a2f13922854511897b0b1e36ca1e1c08105361bd43c5806919fe22ec53d83c5011a1ffc4aa8b1113161864382408d87860232034d1c700d10f1645d808105361bd43c58cff2706255c5ba8955162212243f383c5071201a462f8a1112ee32b450f48bb8dea02043c588bb00f62d9a4d8cd51140d1e2e3c58b58917719d403c86f50d561aa40d881af1362107c010841502be22ec82a800b188922ee95d80810cea01e437a86ab036206bc4c088bb132e260c38f8769281926c6006837910d522ee4c08e89233643444cb8983132a4aec24fc9910ee2503214dd59f05361bd48888081026e025c24f844b1c0233fc994449f8cea1e146db86d48537020409b81978cea1bd403c800d01931aac3548921083e105424f40818dea02040cb880b101a26c414d88bb222203244be899117fa25fc7688287132503266b286f5019122ee4c3880b131a2ff44be89831da244944af429b8dea02040cb89b114f6202c406829b10161bd40408197136222ec4c649b18cea0c1c3a589210d522eac39148bba22233fc2df81971016374440686f52706255c4ad88db16ea24044c38989093b33842c583fb0c7e561c785403792b624044ab8b7511b633842c58e4d093a2c8c01b88ba8537) (ReplayFast.packedGroup 6 0x33400946558caa106c4cd465593364a8c358416f82de3da2318c67726de12fa266c01f0999141602285048b0f19d42bcc0450f2d13be97d855c895f1e3c392449d87d22c3a231c51d11fe2f7212dc02b0f9a43a412d443b92da27945b189f68863164c4af441f944e19544e0436f86de26721f4c80d06050f6e9be94a286df26644de89a286ab25c450c89bf010e36ea174c981057b3bdc4af40cd819a14ba151cd93131d035e4ba8a2901ae270a10bcb7d1305083e8628c0d1f5107de00d8759042e2b5a0f1c673087505a67ac8fe4829f2e5c3808807005904fe037812481ef05341b740cf8cd21dc43e784ef0ffa255c4aa891312321af42798d9c812b0a0c067802c808f009c07b81e3001204fc023827d0ca6053c2ee83f70f99011e09f803d027e011c0f1800906aa03dc0138143012a18140a78e8d0ca61f2c0b4895516220e1c4cb416999fe07049c187fd039a1bac5834095804e03dc09f8143008e0af41aa81e3001200a42eb85dd05d217ac66483f7196233fc0b489970e5e0e1c4a180950b7205e40a8838121b63ef43b48a7b0dd635fa04ac38712862bdc3978cff0abe013c0fb8095135a27145bf887b134d07de0e093830dd61d0a0b4c0ab0b72032c40a8f111366265a0a1d47f05d247d209fc1e307d212ec3408ee723aa07ac9b982211f45033e1d58652808f078c0048355057a03dc01383a3127210c432987cb019e0a0c2eb82e90bd2050c0b4813f008e161c40885b50fb61d0c1514143874624e407b80cf0bae179c92f928b041e10c401485dd19920d6c0f1800902a20f6c06587df008d032e06580c10abd033e21883a31272078c00480f70286118c773841f095e15842ad81f723d2497c00d820f21ba033c1ed446383c600242188e8d02860e8c07b80270ca61f2c49c8355057a17a48ea85eb0bce0d6c92f820f07b61f7c874814307b618c40138463271e20443c644638602204423d82a3a9660a8c35d44318746078c07b84bb1dce46948ea81eb24bd0e1e39787e683c703dc1c385d70bd24a2c548822f0746078c0f5882306be0cdc15e83ab02960e041d78eef19fe4d3402789970fd6250c57b8801012a26b44e2822d16fe269a1c3c1e31522053c0a68c21070e3b9a0f1ca9101ee00a46ba814f066a31cc0f1438781ee0cbc11784b31a420e1c01041f78012009c8ea81f71dce15847d184af152a047c8f4837e86ab03dc013926506aa47549458ee7029e0e6c2b08431095e12ec01081f7023e3e8a218d2651c02078a1cdc41b1c0249021aac0f706aa106c5488e011ab608ba1aad26501ee0d5411787cb04fa0964357822114b10d5615e80f700520e040a783ab07460ebc2eb835519fe17a437386f50de24ed47088d751dd6265c7de867712ae250c99c8913254a31ec6014355805215e462d86771ae90ae633b867908c50a16480849c83031dc459c8e4a80bf151c2da85b912d225c42c8805f11c62dd458888fd12ae1fac1a985a880bf099c2c8839b0a7a10c421a8ff3050a017c4aa895b162224046a283531c6a39aa02fc08904ce2cf414886950572211c4428851103e06047af829906aa017a34ac8fd0d290e6e29e8f7111da21941cd88e311f625547b2869493b716940334947928e27da0adc34b02b526964d1853d1349272e40487e5148a19844e549d99a6e283a27ec4fd143923c6478894912ae171c2e28d9118d1274e408807a939728fc4048a4093930e240438a750a4226921fcc3891312262c4c283f9130d188e4d189a512c2188c4cf443992be099c4c7866111da238c21c8984938b288c11689a280fb26244c58991132a257c03e89848b2b27fc50e8a2912ea021c2ca8b0a82771aec30c813b145913c6a59868f0d7613c41a349bd89e225824dcd55b131d26ce39787e71312250c57b9463038126b69bd89e892f720bc765496f9236255a4a3c9e109e225a248dc91316ea10e46c3897291ab256c48088bf982626520c2c58b030922ee3b4868891571bc43b08b1c8a2b100428a459fa35a167a454c8c30b0522261ac827d055d1a561488cf7164d0bee44482fa8b6f40ec2db8694911340ec34ac0710d29221e3778879976222a2414c7e70fd617142e3820d0992041c8184823804e00a41038cce88530e242148cc313d520768c58b2a846753e411947e98ba626da3abc75713911e2e167804d2ad91ab635683ed15a91d96a7c89fc8eaf44544e0474d8506478a3a5c015101a0dd238ac5b91c7630dc0a18a6c8e0b09f45ef90d1031a073c0158241040d1ba6209855a8db3115c0974307860e1b646ae874b0d52235446684d5264633b4a3946d997e250a234ac4130abd1a4e33d84570db215fc38a85828c1319d46ee45d58cf63e9a2bdc68109761bcc9b98de88a7312ec548443388662cfa282c675128d13f63308a1a89c719d45c444df8f9e265440889ec89034754610822f1e962b6a23dc41321ba157a231d2e5066511062ac85530219107e9978dd70bb5105628b86090c7d0f1613d8aa0878709ec94c43a79dce18e42ea42758cce09d442543a5904620ec431881f07c23efa1c3c123023e1d5c25d934c85b34ee481982da857b177c2bd41c3843a047c01041918cea251c72882bd0f9a064428281c310290af633a894711aa12cc40a87db0bd250a43e68c310322006c0d941efa5ca176ca5d85ca821f)) (q (ReplayFast.packedGroup 6 0x15408786f70a8e00344c5860b25761fac14385bf02e20a144c4437785fe0ab20b8d2bb100205c48db864a850f151c02a800d131626343f5833700c20e1c13c8233021e1e6c30592bb24b627a41bb836f10023bf413e83810eaa0cbc0f58b9f202509e602a8811021d01863f2872d0466263402a810f0dee1e6c2a3800d1316182c95d827924b601841b7828706ee368c3fe8801038209f43b48381061201e433a860916aa121c0f8825c86ef151c4ab895512b62dd4480848906c719040ae8000850f151c92d86f7001a262c30592bb050e256c1428efa850f368c64081c084f3043c37b8547001a262c30592bb0b7e567c4c48285050d08ce4c68055021e1bdc3cd8547001a262c30587e504661a1c39683630a6209e4143c377038109e6305853712aa2c4447487eb074209e44f6899d050e20a21d0c99918f626d21b1c7e504661cb46b28303131a0154087879b00c2151c006898b0c164aec1b18981229e260a1b1c60b060a09f41b1895516221f9c3f5895f12b624044ab88db0a6e166451785491836133c450436396ce0702119c98f00aa26444c680550466043c2a3800d1316182c29b866106c620441d084f71302260c86290c712aa1cbc5888c5503690e864c680550466043c4088c330a8e00344c5860b0fca258c4da8f8f0b32057460d8c3d11f60cdc58881b5070d0d8e330898d00aa043c2a3800d13164aec40889410df908ce08786f70a8e00344c5860b0a6e4aec40885311322263c749866104661e043bf86610c163a4c29b83631002192c0b887eb140a25221b1c60b0a6e255c4aa8865162223a413287e70fd6490c2e3820d066e0374083832f10822a141d9812714b508ce305842b0ffa0cdc4ab895510ca23a413285c701ba0cbc42083630765043e2a38067031501563f28055021e204451c410f8742015437787e50a8e11f467f84cb021e01ec33d89d7009a1a24227844b04661ff477e87690da60f1c0f881cc8467151c4c683a109961f9403d89d7009a33fc23e86ef12aa08cc58885bf132a53e41428a1a8d1319ec3a186d10daa0a240ca87690f1e43843448abc8997204402a445184fe04421d0c0550fca1cb202ac6ef131a151c02a80670ce60cac1d0847d19fe2624749858b0a6a132c02690ab11c6262c3fe8d2b054d0e8633986ef08a23b6c3c286d50f561b2a02ac6ef0a8e01d437786b308ca26343f2854708fa33fc52e81c500f601344c4898f132a262c2fd858b29f21cd44a48443074209fc02a8b4494bb33fc3598547065626244c78e930b1614d4026898b0a2a0a9c2178ca90e5e0e1c22183a1168a252402ac0551eaa377a087c7e5021d250629b894112ce32444da4a59944226ec50d8f571b2108ce2a3895712aa2dd4588823301f51bf63058961133226747298c1a80c31a1c4c6854713d201844c585370c1625044b38a2b136a166402c88d711b6099c3e98b4515ee22cc4a482ed0ffa1bf44144941851e31ec4a0912093d30a3c4c6847d154631ec7cf9121128627a44b64579808a15e499181d892171d1400647b183f6242c53340b58dce19cc17b808f081e1ec405a4a519322182c3e78e251309293e3058c651b2129363eb959a925b282c590892d218923664d389af12c2267c4d089a911b23362525c5f312d225ac4b98f152b35292608c8178948f03f44c44a418dce430a51cc887102928de026807b13ad14563e888e316ea2be44ab8bf90a2a152a142c957050a256a518c769171629ea517c95511d2255c46d854b020a171a516c61d0522296a514cd4b03d64b9439080ed097200b2513cb31108651ba326cc29194e193460f40a78afe160c0a680a691ef23dc57a49db833232640e748499a4e0c0440a40618dea018433980628e5b204c40889da8dbb12f439046998b7e42ca1efc7d70dba24444938b411a3e1a646ed42298fae1b7433088ed1092449c43e8f291222249c48e822907be233c68f86990e5a175221fc2411aa9029e0538f75087d289639381d894472d0c33986e71731159e3e58566942b49cc67f8b4305ee0e7c6588b1f05064ee433e936f15851dae008867b009a1dac58290a7008a1b9c89486a88ed735b48534115822a230a2e5c27d1301159e33b92e52921064602281908a7327ec6208a3281e317a45b480f11ece14e42e5445388a634520a2c5f9104e03fe2fb8ced0bd22a5407f856681b304f40a280d88bab1dac6ce85291cbe1e8c0358f5a855b09f415782ad21ce07cc4118b9f022600140038fc8829316d41418d850baa184c778844d1cd24be431b802707560522317c62f0fd50a1646d8b75050928264088b1f0102275a441d047110633124f9c5a3208e35ac30049e995ee2dfa4d9c3f31365279e88880150e2a124232bd1f709fd126640781970dea16d421084ff0932195c82349bf82ba30f24dec809019a065a0a4c14917a926ce229886a886f3b0454843cf8ce610dc3554369879e0da24d6c6050bb2374223ac087111e2dd474589e108ea279a441c8831e6d266e1c9898083630bcc0d8905692732b7c58c4937866a090432948ff8b46195443d86770836325c7b5487b926e4be483046a5a5f61a948c044ff8842125424c84ff213e35a242dc4e11e5e092a403c79700ca19dc54d47978b720bfc42d478d802a0dd23acc5b50b6e3c7234acb2913290336404880b0a5e) (ReplayFast.packedGroup 6 0x1f9405a881480c326343f285470fd60cdc00b800d131614dc305806100ce3e141a392c918f62e9434788d71b5a22cc61740618a8e00344c5898d14a2280c4c68547001a262c3058537132a305447e88db1e863d7200cc98b132a08dc3058ba5182a267a00bd2cf0a8e00644c5804d1302003400b832b1e2d005e2a3801700c200644c5810b009a260400686730dce1f9453d8085067a4e1c86d40858a8e00644c5804d13023c5c4c6808508fa18142a3801700c200644c5810b14f6003437387e5180e01344c08d73025a1e142128bb508b2130c2ec93b1005a089407c8a6f12fd03e630b861512aa2c443f387eb1dbe083454340858a8e005c030898d0032262c0858a7b001a1b9c0268981010a19cc3f280f925e610ac4ab8955066e0d0c46d8b1123e61f9ca02820b067a0bf415783fb220d042e0068673009a15e207ccd9f12aa42ac5888d610fcd02167108c6b0a623c5a00cc061002e26343f285470a6e02144ab88db00321b9c339810b215603e4710884918d500664c6808512aa2c443f3860b0a6e23a42e284c90fd608342e3810712b624044ab891300c21a1c95d80f902aa0f8400c88b9081a165c60a846922022914414846f0f290556042895711b6263429b801702a903e6042895b1202255c46d89550a6e018400b898d01f20556306854881f31bc43cd8b110fce182c29b88e90b8a13243f5820d0b8e041c393868707f60f8441b80191052335c354885d11720afc0c98677081a21940178597061603940aa8000810b2634305853700c2005c07c808525761ff40c683490a92013c1fd8279061220440e04279a5761ff43b492ad288618d433a80790d5e1c7c49082fd111106362cb827913fe1dc44088a02810b263400b806101f2182c29b86870a8e1b9c339810b0ffa1da470386d3085e1ab40c680850e4e07641fd85490b2e388463586a104f1021630582910ffa200429b87e7088609fc4a48943129a13d445989010b8e04cc4218a5b116a217c0428d91050a153c2a5828787c2131c2cb840c850b00cc08280e4810b1da4359860b0a6e151c4db89bb0b2e30540428549138e1e0c01783fd06561c0c40d8e5b1331042e03086730dce26343058537002e151c3e989b70b2e15241fd86a90e4e1f9c4a68901182a271c19581e281f3182c29b86870a8e235c57c88db116623ec4a485c50b8e1f9c3f580dd0e4e0cdc07c87d3257626dc3738673182a1aac4e3882906561bfc9ec880313020e04490833081f308342e381070b8a132440087fd052204cc27a8a8680c3005c4c6810b01f2262c29b860b050a4aec03089b71382270c14385970cc23dfc36f88d711b633dc422873f0e822bdc4598a8510020a4431485c680c326343058537076e0ddc4ab895512b6236c58888e912021f9c1c387eb0b8a171c26486fb020e08340308cd913fe20fc33088a310ca13dc133835686ef2634305853710021ff46c883810ed226041bb88d711b622cc4a485c50b8e1f9c1d0838686ef263430587fd10220dda1d0c7eb09360374393833718a10dde3058d0b0ee233f2142c98d01f2262c085801710220a12143c9b719b22702142c2850d66182c29b87e5095605c408787fd05221bec143837719fa271c46b8d430f050dde3f587e7041a1ddca7c8f0d138226a46a18d45150d0a1e3058949129a236c4808e4319f90a163058537076e1f942a3828f05fa0cac255817110020e0414382851286253445989010b8e305406e89b714e2266a142d4f905090a1e305853719fa271c46d88f0850b1fac3f3820d0c1620044fe89c10b2e16a41c985cb1a6905c64ab895512b6236c588890119fa30543b2410f94f630fc1c340f9802e26342a3800d009a2604087817101f20cac142890b14f64fdc53787e8850b151c00680f9065605c4087804d1302005c23e8d9114b226dc8b489c681f3151c02680f882e3043c2a3804d130225545888ec90fce1cd40b8899904671f4c78b4171801a0cac4ca410f8a8e01344c0800d002e26343f289fd021e25544ad8b111d9224041c389a90cf60cac51f8c150c0a1dac91d410f93821f4c2a3804d13021f9478b804d130227046c88605001a0cac737876b07a1042e00b8985131e263400b810b1316043c4a68901128622644a488db0a8e013428c89810466174c2cb922f080e39e4ab683970a9215443e3853b02e20cfc2354171931a151c00b810b1316237c4f8410b846614dc30592ed04f2165c66c88d715f2236c45988fb1292171c32087e70fd605c4094820d2576042a13cc9b7218a27820b8c6b30a8e53e465e827902e2271a13cc60b0a6e1f4c6a190c50f06278446b8cd884671f942a389551622043c4c5805509561f4c95d817186560e82087c5470fd600340269407065644f202ac95516220e1c37d87eb0fce08344ad890111d2255c46d85370c1617142e384c9020e018466c89e1229e01544c0406193fa305481840558a8e2554588860b0b861fac19b895b1202255c46d8cd913c20d3460d899f06ee25a200bc98d0a8e015400692bb1316182c119806104f2005c680914f13ca27b435389ea802f09e4030898d00aa043c3cd8547001a262c3058537257611944c081711292250c4a68af7116624043fe880105224bb42e285c7282a13d4099866114b6219442f803f01ca005c0818a270c8505c613c8233131a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc2c485970b322d444b484911c4100ce147860b00ba20043fe82910c3a1da408088fb0c8239e41dc88470fd6214401941018c1614dc58888e915661f9c1c385c50cbe1c9c770405d92aa256c480836280ab0bcc48685370de22d642c48b6d051e182c8a7898110020a4430e83810e0a0cdc3f5894d006624044278e79108500ce29b89491286253446d88b31202152c2e38c1b0f5200cc02e4001931a031c073898b0c16453c29b8053002e040402a8687000231ec1a68949128610ac46d8af711660a4430e85c50b8e13d4423883d116e218c14287e1050e153a000c6f10c16453c4c0879b056e02d44aa895b1202306c4a98855000102d614187fd16ce45da02ac101131a031c073898b0c16014c00b80b52a2626a44d5813306a2490c7be8a8502221b6c37b899f00aa211451641118c160444096877f145904ce4a4894d11b6240466c8c1b133e30144b040b5802e263406380e71316182c8a78981050602d2080c017131a031c073898b0c16453c4c0828300a61bac080812d100218741c080b502021acc00b898d01ce262c305914f13020a0c29b80530f3626a40998c1b11f623e45888cbd0f0504ce3058537056e151c4b089531c5e230416d89a31c4201fc28a8e98825b182c4aa895b00aa2c44480869918f634ba088c60b0ffa10ac4ad8055069a240434c8d2e8203014c3758017131a039c4c5860b0a6e0adc33981010ed21ff421590ab069a16242cc89531e21040633980530dd6005c4c685470dca344421781c90e760fb423c86a303ee3a7488881b324b63984393845081cf014c2a388de818f014c2a380c711be262a063c0530f36263429b860b018e0c140738af7116620043fe8291072e17142e384f501c60c3452d884b0e060fac3c1866d1035039e00b898d0fca235c4a187eb28120cdc13d80e6818f26343058537002e0adc3f2898100c20a0c46b89430fd60cdc063899d01cf0bcc157804f0a9616242cb8b5113c1031e4c689430fce151c3f5820d11f2235c305853700a61e6c00b8ba51456351417c90a513c2165c20180010c8225547f68de280c32bdc459880100c21ff205ac60b0a6e1f9463d834d1292250c21588db15ee22cc40082910c3a17142e38fbb070213d406e86031086296c11788b510be232c010828502021f842a780e50b2e0f84263826d081a3c8c2534061852217142e3813309ea229a029c0170a8e014c23e80c7001a262c2fd80e700c225540888b1111d20a0c3f585c7066e3ee2030c98d002e014c23e80b5018e039c0308547001a17ec93994750ffa3a840968c5315ce2602096c949129a236c4808995182a1dc44ff91111eb901862a3800d0bf6262c93982b70fca3e1435d8061021e162c232812d0ffa0a440b889491286236c5ba8471132a2e9446e83d5104905c63b487e70fd6314c63d8727066e26047398b611a360bdc3a6815583e2073a096c95516222654a7c80368237256c4808c1513ee00dc4cf411180a6031c93980b50795031e06380e7802e014c05a87e524da275a063c0c7002e014c05a89d701ce0bdc3a686c71961039e4c686ef0dce014c23e8547002e1f9405a89d7009a262c0b885fb1c421acc15b899501ce1a7c3cf87fd052225244a1894d08e22dd448088dd182a18f441240c78fca2054029847d016a031c33d8673021e28544eb40c7802e1f942a38053016a0bdc08d81c903961f8c2c480c700ce2ec451b8a09131601fc096809f08961b443b48b0b1442044439a8a1a825b2e7426c87690e5e2c2c08840c7802e151c4c68053016a11f417b811b03921f8c2c485c1132a039c78b898105061ee416c936f018e11546ec88bb0da1046e5c089d6816b02d402980170fca151c03d8e210236255c4aa88db16221f9c3f58727066e46645ef804f0a963af46b0804d1ca215f208dc0530a8e1f9403d8e21016a005c13d847d131a265407382130ff9039e3f285470f7e1f443cf89f7182a23f447d88db162215243f383fb144902d600b805308fa26343f2854700f6039c05a899481cf151c006847d002e255c4aa8ba3162218ba05ad273270a1ff41c08771163227fc50e807f11a63052030c7e51a6605c468588f3091d014e00b854700c2014c00682f304f61f9403d840f16b21be4042ced50f99014e00b806105e609ec4c687e50a8e098c51c85f3016a014c4c5808502e234d440a863f10a60e041e48803233226543ce804f1689014e00b82630a8e1f9451c85f3131a1d1453d8085070e2e9c397894d132a118c480898f12d228043ae8052816b005c13185470fca28e42f98061131a182c4c5804d0e8a260404283871292039c46d87bf0169039e3978a7b002e151ca0687330236436a05ac5470e8a29ec02689810c2e185430582f304f615242a583fb009e466419b87eb12862bdc44c80b50ffe0e0458c90d1277202945de8be925f102d63e087f9061e0c44082803301ce218c42e883d03b6075cad78a0080c3005c4c685470fca01844a4894d11b6240405a82631472006402689811e2e1efc4be801704c6151c3f28a390be6391a07cc99f00b225a205ac06112862bdc4a488db002e26342a3800d1316265429b860b016a3d743e78c4c816b1f9440a8feb1b2d028e9668f1680c3005c3f287eb0146018440a8feb13023f9c61340a3802e151c04283870cf632c40518980810b) (q (ReplayFast.packedGroup 6 0x10a44db41d78a8e2c443f58337055907360d68cff026603e43f2854728c207344c585fb0f3e1d5c30c8429100214844ab808711b625cc108923e839b33fc09981110a8e01344c08519039a1cbc53d8989229a30cc29a8d9a839b03e40d68133039a27044db9169137507364c18547009a26041378519035a04cc0e687691dae2234619895f1f2a26220e6c26f19fe151c3c5914d12ae1cd444789731d16286a099c133035b04444ca413380b6064c0b886e70266082c3e64133931200040c98cff01f2016c0b88d570a8e044461985350266262c026810b1302146453d8d0312fe255c4aa826f111e2c4443285ad2a3e3c3c338866f0112205a099c5350002064c67f80f900b605c46ab94610dce04cc30c90ab04fa37320c9cc9700b5063602d8af91622196a0b8c9830222265495d805b022214fc640849f130101a629b854728c201a40eb8171143a0fe44dd4171a57618642d98aef255904ce67f854700b603e46b981110a6e42ac3c5876914f631fc0e6824704822d5428c828c825f160c2c0862b214104b643a92ec80b7016c088c80f0001016e096811100b603e40008547025e04cc026898113ae26542d388130c4a25f42bf8b7108ae15f43978d0f1c3e01644b3413381f226140968133029f166c4af4133931614dc096805b0002053c4098132829f14dc4d48cb9135d04ce4ca869f197225244b988db15f904be096805b01f200042a387e5001a1f246998f85131601642cd88130692222c347412d81f20004088880f026a2654409959900b61be40a789d68223000440980eb8002203c4be805b01f2151c000899501d604d4088804d025a262a088c0f90002016c4be80eb026a275a075c547132a063c088804d1302452c07589c112c61cd402c8390822303e43f2800113161a7c29b811112922c442d388db216204044db89630b361d5a02dc0f9026600042d3880f026a016c097881306f504be00080f90266016c4078135284604bc4ca88130c0d04be407867500f24dac4d9812e8267000440789890326016c09980f90a8e05c40c6419381f24c7c4c4418d932a03e44c5899115e6261202dc133131603e40c686e70de206b402d899f134626bc41989aa80b700040c686e7035a49cc3788133131603e452089951026075c63d89491286236c57b861d00b6064c4fb83d51c29064e2c6898880b714dc2a58b2300b6064c4c441d793c2279441989ec835b06343788133131603e400085470fca204c09a8b7112fa06b43078967050601645b381d6835b31ec4a4888511b61bc437380f9035a0a0c5b38a7b12be26443e781da835b14dc07c892312bd0636099898b031a25f4000880f10261f946ca82e32b3203e40d6802513020a0c5b38a7b12be076e29b805903ae0d3463d839d21b210ac4a4894b0f8a09b4135838b071a186c46d891d14b60d242a7881b0b360f8450192391401075e4f089f103ae27ba0d6c001101e204c3f28d9505c6169cacc80f90a8e1f043e78995035a01643fd839d05062d9c1a689ef13c2075e395859b168906b64b38975069a19cc6368e630529063600088132b320adc0998b71031a25f20c9c6190fa22bdc4598471145a171c42f80e4831b06343e087d11e623f344b6418d931614dc07c818d0326259c4f28619178a018446b41938a6e31ec4a4894311b62dd457b861d032601645e2854b0b3627da0c9c5370a8e25b44b495531fa610d47ff8b23071621620c6c98b01f2151c3f283051d92183c4aa83852b4e3fd44b641338002151c099804d1302203ca1241718ce61b9c2f041338a8e003437380f900021f940998cff1026203c09a83031b2904ce0008813101e151c00686e70fca03e40858c07000256643398def0b4e2cbc312857f18da365411a86ad25f214b40d68de90bb2516415440f98a8e000407c880f00cd04462e18111133a268c4b089990b1e2722088c11112da259c4b183891fa5044602c811118f608b44a48b65137504464f28831136903e6000880f0a8e044407c8981026600943e78189132104ce2a387e500f625f2088c7e50a8e01ec4eb80f98002204c000880f031600043f2854701f2203c03d804d131604cc088812d029f0a0c0a74111935e04444f8414f8a8e01344c585370fca1a7c4a18af71166262430c87d11fea03f408785c50b8e0e043b4867b0936037438e832f07ae29fa099c0010fca151c07c880f00f601344c58995118204b634f894315ee262430c821712fd044663d894911b6257c5e2898881f3000440780f88203099c1c482e5161903e62a381890315039e19b81b4818f12941994075962e260a031c54724b618fc60c851317ea3c2a02ec95f0ae2260a02acc7b1305014e20f8a1a806702e44c2400180021f3c4c88033131a005c02988110a8e1bac02a826316e201d4031867300ba1814305890313162b5402681a113025024a038ae912f6253a031c01700aa098c019898d00a6000440887bf0a8e31ac031894911b6152c68c80f9245e26a2031d40911920e1a02ec01700aa098c02986eb0066263400088110f7e151c339814f00c631ac02e83fb0a92235c46d88b312921f9c3f594090e4e0cdc02683ab1cc2262c4908e1d0b8d017637581e280ab37bc000403380021f3c00b8053121a2642000c0531022014c3cd80170fca151c4c680c701ce262c00082f300aa) (ReplayFast.packedGroup 6 0x324a063c80914f600f414187f50e4e031c0ea82418e0e264a063c0c7065907be3e683f10ab621bc2b04129807a1f9479a8dd124e62024a21895b1202256463b8955123223a440686330bfe262c53d828300761fcc2fc85f701fe1f3434283f507ee0904199884103aa025427485110a2614cc2da847b0eb6265436d87a7131226344c7853d0c86397c56685c713de04a40f742419316037400385c7104614f40ea8a21143e2b3450d40e790122654404803b04821fd41b3824701ce0912123c80914f61f9479a82368483202453d87e51e6a090411b824594f6291a120d0471962420c20b9022846f0e544ac423584ce3dc210bcced0389084e3b7825084230d2c14b403584f60b748719060806300d401842078b4213aa100c7ef16c207ac67641f786b209f480941ab88b206aa07fc5f901fd07be081883483c7199419d41c58dd207120f0c6e909dd04561418207022a0cd20edc32d066a0d9c46141d78506091412480ed065a045417041cd851252c20e2c55b0aba10749cf41bd808e1bcc54892e5066a3e0ca4540f18bd203c454881ee836b004c37a89330b6a108439684ff092a0c0c224923b094213aa0d6c7e51e6a202429785b508420dc42ad41a787d224ea077c69d01dd03c62f480f10fe21bca082cc7b168e04120a7c34d22a210ac3be814e820b0d3414a8ae9053a1f1c3e0826b0b8e1714215810509ea053a0c9c4a30ba903be25d867b214e15846d783ed01de00b20c6d27313ce4aea012c0251e69060e33c87cb124206cc15c84cc82e32644633899282c3260c07c87e516fa0a3c78b898110020e04097828312fd053e63d8943116620041c68291069a28b4423885f1c7a171c142814e825f0ad42ae812f0abd053e1ce826d01c904ce01686370b0246cc7a5855d0abe147c420412f89c2180408b8aae825b24444aa828a82230a0c0238eef23b605cc6c28c8914524752080c93323ee126207cc025130502c65298e0080d304044bf405795de247a012c991004a203c4dc402580a2203c2d8805713221f3c012898100b6262c5738a7b00d23a54058899281cf331471d81e115b502c69e189491286244c57b80fd13120a2c75a882080d3203c53d87cf004a260402d898b069a16c48d68c7b21b210ac0ff894912960e341c586050c32186c489891d14b621c44ca8989132615fc39586690a5210bc0c186c280af014440792bb004a260402b805b8b62177c9bc839b1d624994972405780a2203c95d802513020d342d8898b00ae17c42fa91ad18f62c0458886050c3226242bf81012316271c16f853e80af25fc116804f0ab901464c3800181f2000402d8111016201442de82ff0fc601a402b867b0df101a600080510b7a016c17f87e3102602c43398ed502e1015e0888a7b00b6014417f80b10f96151c397805700d2003433f867d1f9234c2034c00100a216f402d82ff0fc61b6c07c8111026a2654058865f13161f9c07391b91ea6250c2368af701fa27da02bc72f0002044453d80f900a204d440985471be227ac8a68981009a21d40874051800203e4058805100d2262c2a3804d130219ec099805702221cbc32f881302c204b4484868b080e280c70f89e0825b2524069c4fb130501a6099898f026602c4028867b0e5e1f9c4a488db0259015e088813301f22e9a028c133022203e45d38111026603e43f28d330f92166c2a3800d131601a40c68955122214dc058865f025e252446d8349029e100c2a4805700a228fc0698a3b13d60ff40c987cf16b618740de412f8a8e00344c5818d1222016c1798537022203e43f28d3301621f2c32f87eb070e0cdc3418681055e2d2c9818a3b15d61f3cab98bc680d3151c006898b0266044402d80f9034e1fac1c3812f066e0bf489e81b500d1069e95d811102661f941de8547001a262c29b80f91a661f242cd80b10cbe25244a188db10ca22cc1a4814f08061524137827304e2015c51f80d314760e944f586e10327094c1a7412f80024aec088813301f21f9469987c90b36151c006898b0a6e016c058865f156625541de87cb0fd60e1c19b86830d020abc0278b9f26060d2446b884b04de260462283811fea1aec2d3812e8267151c07c805b022202c4339800d0cee19e409982f310f601f2099c0b10ce6000440981708163000440980b081cf151c2fd80e70fce1cd45018a21080e302407e40e79292250c46d8af7247e03f443340d390260002058c11100b603e43f28547000204cc05885a7026a039c4c5800d009a2cbc31289810afe08d45d3874508ae29ec81d816101a625244ab92dd14de0cdc5d792f923323a04a4e40d38e5e01fc088805b01f2151c484888f01a6068485182e305e62bd418941618e5e27ac70f8a3e81cf03e40888001016204d409980e71292236c4c7812d81f2261429b8111080e04b42a4859b12f1053e3f287c907fe34ca073c05b01f2044400080b1026a04cc3f5838701ce44f2096c537029e32e2058c1930266016c00081ad039a02c42de82ff0fc61b6c096897f0a8e000402689810a32262467f805b051e03e431d898f13061cd41378535067e27748a8914d113e25244a1894f0c3e18843bc81611212226413a882f10860c3c1e0898510d208040d38e74825b04b44c4403180620b02096c98b00b60bfc67f811101f21f9430c81c503ae25540968ff522d2))) (q (q (ReplayFast.packedGroup 6 0x522097c1170032067c3f28cb10d060a0c6c280bf011606ac0ab88270ab604bc7b584dd09ae0eac1d4863308be05220abc7e50116067c0d581170c06006465886830506361405f85a30b7218cc22f81a30ac23b7415a80ed06660eac016871b0e2e055a0d1c0190b72168c1418d8509ba135c0d187df050641820d1d007013e03b40a4d1db26e1045e00c87e519621a0c1418d85011602fc4c5814924e611f40d18d6f0b1206bc2dc81b10ac2180408b8123269a0cbc03f83810a4220040c28a1883630a0ca9e41af80321f7c6b741ab80320b4c2da86f705f247dc46241a38032067c3f281a30506361405a808b084e4dfc16985b50eb647dc09783ab0752476c0168527092e1eec8c58d3d04b9052600c82831b0a02fc04587e502921ac44f941a3816a00641418d850fca022c05f87270e8e352c3f3894315ee068c0a4902313e5068e1418d8524e611f477e88010f9a002c1c087110669067e05a80bf2a85055e2918510816b2b9c0458c0f0fca022c05f801902ae02d44c641578de2108449985b523ee13fc732852b13e502d64c5860b00321bc43ad879b017e055c2d18b59033e02d43e784df12ea27fc4d5834d0b3a26fa0cfc955162201544be40b58de22d644c5860b00321d6c05f81610169055e4c5860b00321bc43ad808b017e0a0c939815705e62d6444b858920c201fc3529007055e0d8482a87610846158426e81850ffa20043b483810f7624e411c8652830b255c4ad8b7512023fcc60c4157817e49cc4c5860b02ae260c8f8817082af0064378875b135602d4577862282ab49cc4f28a1d2a5e268c61f8a6a817f091405f414f929225345ba890102373ffc60c40bf8116006405f811b05ee204449d88c914f600ce4c68ba70066265208dc2831542262c04580bf02361f943f3894d1202250c00c81550dd61d6c15b8305030a11f44c6810591662bdc5b8810513ca3cc429e8060820b04144b08cb3134504160828def131e068c4c9895f1312053c2c98156830b0064375875b0506168c09786eb00322c3c1d583a9059606ac01641558fca022c40a411b81161f9448682ef102904064c58b0b1311022e0458101131e00642d886e716b2288a080c81301f2046c4be8019101e204c08082f30f2e05548d68c83035e4164211904700f90556141801f0361046e045898e822b203c43681c6817f2324397408b9d2a022c79f8687033e1cd4343801905ae1e6c4c58989012a232453d409581fa255458885e281170064141880f132a16c44e686870f36071c4e7808b002600fe326819e8033006401bc051132d00663f28f35131a261c00c803f08ee20243f28f3514f600ec026898b017e374493987fd132238944c48185006e046c03389a8804f00a40138094817f00fc02680be807f013400c85fb0fca3cd4406803b1012262c573803f11923bc40eb81150d32374493989950026496c4c6898702aa39cc75087711ce105563fe8b3700c7018c60c41158fca3cd4406803b101201344c582831c4204541c0826b1ba20554290805700fe499c830877105f23c6208ac809174e1f9479a880d007601344c582831ba249cc0aa81db022a2e0417c82531329045672b8e21009a0a0c0dd81cf005607c408a8b5505b6197c17c836904a71dc478c41db931605547108b0b0ffa01fc4ab82db05c22dd417c81bb29ca26542dd8f1883af013400c8ef111922b9c141876903ae073c129826b03b60b82135c7e51e6a3884404804d0bf6262c1c08dd1100605544ab805716ea499ca728c35279606144c84253809a094c0ebc3a903ad094e01f8699002600643f28f3524b61da40268ef11192073c1298381075633bc0168dd10a06200c249895707f6236c91f898684a70a0c170804d0506076e0ed87170f9909263e8880911fa23e45ba8af7123e1ff4123c42f146105565108a191436281c5ec89f680af015c7fa403f85062a8402680190bf61f9479a880d0076262c65886830d021f746e884bf007e01fc9b7838124b6148450c89e5122e281a01fc04d0506076c0aa8b808033203400c803b048a26f465892650cee4be443d87df248900662b287e51e6a2024026898b003211940c4824714f6332c4c6860b049205ec4c389910a6e1f3c3fe895712aa244c43288e90682171401f898f1b262d0427983e51bb5092600c8189048e16ac3f28f35009a39a46588e8d0d0a111c31b83f114aa14048f74247803216ac0c4804d19623bbc3408e6925f2184c2268247004e0eac0798bd4848f1f9479a86368033091c3f28f35101a124401d8809009a262c12492cd131a182ca21895712b6236c480898b0c1617cc00c8ac084930134124424799620a0c55081fb0fbe091a128c2371329092605f8986848f3bbc340887a83f732c4777868125f24fd430940bf8002265c4068f351316151c05f88c10dde06246e88001132e202453d8f35002626344c480638a8e496c3e880fd12ae256c46d8b7512022fe41fd8062817f151c0008997048a202453d880d00763cd44c58733017e098c46c8cb1132a197c0fd8bfd0002265c404898b0a6e2654000899710123cd42a38b6b0f6107ee2f28972817f00044cb880914f600ec1828f350a8e262c29b8dd11c4202fc58587d101fa255c4aa8a2f1212236c5ba88e903f633f4153811b0ad233642e385c5080237b44cf42458506) (ReplayFast.packedGroup 6 0x6c23d808b0cf219cc27586f525ca0ad427f83a90285022e011808b0fba02e2045c005007a265c011801905e60be42da838f0036022c87a810905061f342ae838712862bdc4a5891d033a06645a1817b0e5e07fc32f8047060a0cd461082e1065a401c10c9179131a2afc0168769044a05c430b861514b621c40ef82408173001401e89970046006417982f90b6a0e3c00d808b21ea04241c3894315ee2d0c8fb838124360b346e4858124e611f4400408b80460bcc17c80190b6a00141c7801b08f647dc14187cd008e1a1497286ef045e0ea4166802d269a3e0c2ac91168047001401e828300321f3401189330b6a24ec3f1838f0dee007c3af896505a60e7c3a691e913b5008e141800500321f3401185a3161e1c24823855f1ad6475404580b907ea1b14850850b10f61be475287b321e902e600c8005008e39fc8fa83a91561022e33c86730c6223fa011c019000a0a0c3e6808b004619e43398677097e010498180b90aa64cda05cc005050600643e686790cee4b9401e85610bce17ac8ea92bd16ee20543b08cd70916060a045c5b126f21c243f14023800a00f44cb82830f9a008c33f867d25ca022c1c0809f870e3b344a1408b85064ee43294023800a00f44cb828300321f3402384bf01160e045c081990d0a46043ad80230df1022e002803d132e3ef44a18386804f048c1bf4005931600641418005132e202401d808b0f9a027c464867d14f6031c4c4802701da033c585807f01fe3b7405c87f506660cbc10a8fd0817302e400289970032027c013808b0202262c40488c9018e3cd431983651326263c10b8ba71792039a080c005132e022c00c82830f9a027c33e80b90076009c4c58809119229ec063898901da033c585807f12be3cd44c686330b6a25f43ef801910122e9c40688c905060b6c1c080e70e4e1fd419b8e1b130503fe00c82830f9a15742b0934d0b6a1a6c3ef87f506360b6a076c5b90a11009e0028997003217e479a80c71ba2202404f88c914f60a0c04587cd0cfa20344c589890a7a03f44aa88e90b8e0374013817501da0be49b780650b720352076c005132e202400c809f119229ec06389891e6a263467681ff13160c1406780be818f001400c828301161f3404f867d11923cd42d180c6819f001400c809f1192257c79a898d0506022c3e6867d0b12164c4c480c7a5f22b6c2c18e8d1de502fe305853d01fa256c46785c50b8e240458586410c7e040c6fb84c51d55027e05c808b000a265c40688091e6a262c00c8283017e16242d185b91ba2033c04f87f319da07ac6a48333070203749c2895512b623a448085c70a7a306204fc019000a265c141808b017202fc2d180cf1b0a3cd406387cd013e2da43fa939d0d36158204fc019017e168c00289971e6a022c05c80c70506033c6c2845f0fbe16e43198589152a418403f9007013e4c0c08080ed005a15843b484ad09b61442067c01905061f3401d88090d0a04a40f783672a3502fe00289971e6a022c05c80c70032203401d8809050606dc37c875b019e361405f81fb19da15742ad8edd273a4c0c0768b6923420cdc1c08319270a1d244ab895b0ed2244c48085391956260c4c48e1b12bd033e00c82830f9a00ec34283f11ed604a42ad40c780320a0c3e6880d007620242da81b7042e006c05f868503de11ec2088128817f0d943a981eb04460f6c13040b9800a265c00c82830f9a00ec33980b9019a24cc2da86f50cad02e600289970506006404587cd0ce6203479a80b913ce23fa05cc00505061f343398b671e6a374405c408b85062aec04540b9932e2024a3a89571226208478d40b5946a28cc50c866927a5022e5a180051e6a262c4c6860b132200144cb880d1306022c00289970076262c40487cf017202d4a2480bf12aa241c4ac8c77123223a4030817b1e6a00642a3897d132a263c4c68771034a264c3949063019e084c0b7819317ed02fe34181cc816b255448c8019050603fc01d87f5016a1d4c34181b9039902e677e9442816b332c00c828301fe20243fa8cf9018d022e1418df880d701844cb880911a2265464285bb132101864cb88090545001605a806115ce0bdc58f874d073e0a0c00287cd0cee4f9c49b4005832a34b419a924d06ba0012030c0b5102202d417782f70e9a06ec58f80bf01161f944c580190a8e0324a598f8500c22c3c36d81050e5e332c53d930f070e26544688c7d23721efc3e789491296250c05c8f53124e255428b851b0886290c484891d11660f847ad87a303fa3f14487909b045605fc03541058506361477792f880c30bdc58f839f076e1f9414182b7060a49cc35d810f0a7a361403089430fd60cdc68d93e71b5902d604587e5102a02d404580bf1316006415b8305022e07d408285a3131a182c09787cf1476046c521412f8fca1cbc63e895511f61ff40b0881922ee046c179843d12ee0b4c320859d02d5046e65e894315ee05c2082c72f170a11f4939872f0fca262c3fe880105560e043f381051292253403f8b75120204bc17982d302d6046c2c8859d12d904be4c592730ffa05548bb8ff30b120582082c47d24e61cbc15b8b190fce250c4a68af712021ff408282aa822f02d405f808b0fca00641418d85033e32c434181170c0604bc20e8e3709b61ac4319845f02920cb419781f127ce46820a4c3ab0752)) (q (ReplayFast.packedGroup 6 0x2fc0f5800b004202e492b8b670642404c32f80f1131625fc076855d0b1216c42da847d01eb26244be853d13be16ca078c1f103d6011ca4091d5005a141c7c192e70652361205fc0191b8a02fc06487cb080a2a42064cd8525ca0cd205fc0191b8a02fc06480db9b0a010c19a40c9819202fc00c87cb04fa2a4439283ef0ab616e486e8edd0c9d032605f804f13160064002897f204a156406d8021019208845398d4b1ef60cb419889970c021f2c13e88c31dba1c9440e8813173603c407a80fe819337145b0871f20aa2a548f487cb0d02010c71f40bf819202fc06dc4e509ae1c8205fc0190192409405f880d23d218041968b610b622a446a58bb30abd03262ae85610b6a22943a440bf804202fc9b591bb03da2ecc2b0855f0b62180205fc019004238243e5867b0cea352406480558116180200cc00500320c9419381471b0a3bbc972804300162d9c02a8fd5019202fc53985f702be1b7205fc00500aa057c05f40c98aba15842da8748817f01540028019064e0c946c28eef25ca010c00581471faa036c4cb87cd0cf62d9c18d897f257602fc39087272392008410f82b301163e14064816681b7352c390815f017f12f41bc84d70ac1015600c83251dde1f3433d865f1b0a4b944c58b6700164f9c021831b070200144bf880d0f5e0db402a881101073e1411a86ba80ab168c662864701723ccc30040199dde0062011c97d21d6260a00cc019000a020c02a8d850d020c8c01183af1faa1c941f783f3096e411c8fa86490c6d008e02a8d8506460c5c13286810106008c00c898b070200144bf830501b620244058dd1132a057c67f880112aa25644ae88e918ee20bc08080bf0fde33b495f871f0e4624f401687690f32126c1f9812703b217142e4853d0a8a269450c8a1b13ca0b94107815b0376039436a885d0db61bbc39b8b28817f202c0028cff1002256c480895918ee25544748957111e22146c282650d0225fc1828b690fea3b6400d8727024a04fc027818f06aa120c1b782970532082408187250ed202fc2c4821716ae251a05fc0bf1831040e24d83ef0b8a156c29e8589183104060a08a6d0b7205da06dc0551b0a0c8c3408381000a265c06d87250e461da43938cff21b5036e4cb80551b0a0c8c3408083004600644c58381000a25fc25883ef01b635bc6b5855f009e03fe24d898b01e2268c4d286191a463fd2078c49b01f208b44078a8b13d627c44f287350a7a186422140db800a33fc4cb83050b1216c42dc847d10023b0c4ab895b0fce223c480872706aa1c7c1b7876918320d4c05f40558106008c00c838115224dac06d871b066603c402a833726d619ec32f800512fe20244058a950fe6135407693850ac2063c3b18957009e0dbc44290bc81e32a449b580db0e360ccc02a8a950fe6135482340e7845a260a06dc0db26d62a44041800502be01541498ced01ce00b40a59001273a29cc5b483190e41039e1218841152e1c8202ac083000a057c9b5867b0cbe3804548802300320e044cb808b01ce01542d183af0265015695d847d0ec63b0c02a836e81cf2a44002806501da4d34266814b004e0eea045c08b132d036e9b5867b1522020c1c080050ed21c5c7ea8333075e4ed419b8809132e33fc86c408381b60f2404140db901a265c3d78019131600144bf8d850d0212dc19187250e4612bc3b487870e4e01e464780cf902652ca041c00512fe1f4c00c880d07461ebc0118381152238049b583330cbe19ec0f587110e36020c9a6807f018e008406780ad0b3e20447c283470192099c1738c62819f0c042dc88130f2605b46b780db091a109a063c0b9015a16e45e080ec8173168c457408393160e049ce930300ca008404185010a1602e48d68555274218ca05cc4e70aae4e8404fc8130c65020e56d88111f0a0d1c2bb86ba804709f46c2802306b2504c1b6402384fa36140028eef26723204a09934d0296008c7ea808303d60c64809408383e61c848e4905480471c6c0f9905509ae13542b04019800a011c01183b30032090c0f9905509664692011c7af010612e42f391d50bba47a40f58ac506661f2ca8240199dde03c44cb8047070200140af83b31faa008c2eb85db097638049b580ed0cf60064045c0f9101e3e1200cceef01e2011c00286390032220a011ceef01e2265c002897f0fa6177c8ea949726d62a3c33d8337062a1fac0f289430b9a2bdc400847d0b462b6c2bf94cd2102006618182d2800b0a0c00c8005004636140b9857d0bd2177c2f3811117ca2052011c00500320a0c01e802305e60bdc17c809f056a022c11791d52941022e002803d050600643e6808b0172008c17b82f905e6027c15a8647200e0b840cc92e507e21f7c2af409f80460bcc002803d132e02e404582f905ee0a0c00c87cd008e0e041d4802d013e3b74084864708fa031c3ef855c818f179c1c39083128625342af8af71202162440087d11831027e01e899702863e0c2ef809e8173022c01182f705e6001401e8997050600643e6805b0ce61954063838101723ef4952894300a9031e33b867925ca194c6c585668173001401e89970032016c14187cd0ce6022c01182f30caa19dc33c92e5008e0e041d482cd1f7a00b49a689431f0615649ce87610fd6335c19b81828117008c8fb82f905ee0bcc002803d050600643e685b5071e) (ReplayFast.packedGroup 6 0x304063ca91184a4daa060ceef00f2015401080b900521da4002897f1b0a1a0420b84b104fa10dc2298a9b27824374217844908ae00b404d8adb0c0a1f4c3fe89571742244c4c78b41132102fe0218d850d0212c4a27405580f23bbc2d1801903d601542ad8cc501b602f63e58a9107de4dca02ac0190b4601e405e836503d6007c02a822f0f962a449b98a8107e61804324857e80ab00642d18079017a0d6c1b2835f03d6007c777831f1b0a2d9c064882d00a902f60f5832d06621f2c548937315020fcc45440798b4600a400c800512fe1c2c04f870f0e1a2f4c3e6933926d60cc4017802114e6352c7bd821b132e01e405e84370abe112422b804f1dba071c2668f850b9e2b6c07380cb251d02f62d1841307da071c2bf85cf099901e62d1855b198a104c1f68edd038e160c06080bd2ae100be00d902503cd00a600c80051b8a02fc0f581f100521f2c548802f0b4601e4393809f004235ac209841b07da160c2bf824b029a01bc1188ced07f6265c3f38beb132225244c78ba10cc24b5a04fc4e509f101e638e8a57096235ac010402f817e00a4548827d0f9600646e280f103d600bc03c871d14ae2a6c25883f3004235ac2d885b50b7211f44c5800512fe1f6c6bf898912fa495c29e89830872035c5194079817e00a4194831d15221f2c00c8dc501e207c40028079005a03d41f680c71016080453986330ac2027c08c85ed02a1031e0148a9101ea0fb405f81f100f200b401783290f9600646e280f1000a031c2b0855b0b6216e42f68a490235031e0148a9101ea0fb405f81f100f200b419487cb0032371407881eb000a46b427280c7004216e408e812681eb02fc0f88079005a1c4c393802f00520ca418e8a9104fa1f2c00c8dc501e207ac0028e051d82104c20b8021020a265c2308117235a11f407a41278bda046a07ac0f512fd045e08b8163027d045e2f68117101e157408c811b8c66054208bc5890b62155c23e812502a633fc3f38949129a044644789010c820d52082c029152202fc3898e0503d63b0420b802107f607c403c802d0e4e00bc194831d0f9600646e280f1000a25fc3f28809101608044d68cff0c66027c2f68151023215742c487db1a3a26544c78061255a255c4848b750d1632ec3e193d0813f16e4449407980f21c9c0178029152202fc0f5800512fe027c1f6856119da46b44cb810388fa03d68b18982813f02fc389802915221f2c00c8dc501e238147608413082e027c3f280f508c1027e4cb8f35101218cc9924079817e1c4c017802906520c7454880191b8a03c44c5800500f2202440582010ea226b43198cff013e3b0428884130a65027e21783ed08aa156c956858912ae2dd448f898880f302fc3898727005e00a4548827d00323714078800512fe265c04f8bb3086e115467f8079027604060b38f84813f265c02787270f96262c4bf8db1024203d404f80ff938a279207ac80f0f6a18cc288409f885e0fb42ad8589216a247a017c0bf00520ca4548827d0f9600646e280f1131607c4002880d132e204c23e8633005e16242da85b90bda027c2ab90dd0232054401684b70e3a10dc39380f4813f001401487cb0032371405f81eb01e22a44409802f0b7217b4319832903e2027c2b080ff0e3a12c425b80212b2a00b207fc0191b8a027c2b0800500521f2c05f81eb01e22a44409802f0b7217b42da85890c6620344cb847d0652262c0f887270e26139421b8021023a054401680f588aa262429e90b50b65027e014809f152100be406802f018f156c6b784e509ae1c7204fc80d005f20445d940298032371405f80f103e207ac0028d850f9a2d9c33d871b01ea0cbc01480ed005e13bc2ad855d038a420c26d93031106117c07f860307b2027c06340ff803237143e6867b000a00a46c280ed017e07ac01781c51106117c2ae9303273a2d9c2ad908309b603d438d80f103e2202c406863302f2031e2888151005900be00c8dc51b0a00a407680f5017e00143e6867b0e36197c078898b12fe16242d185b10b6a495c0178809007620344d692ad132a25f44ab895b04ce223c432890106aa14f421d402f8b62168c4cb847d0032371405f80f113161f3433d800524ae361401480ed01ea197c4bf802f269a504c71f83b7018e262402fc5b1010e017c4b040c78b62168c2c48100805f16c42d1847d0032371405f80f113161f3433d80050b6a16246c2802901da03d432f802f16ce01fc05681270202001492b897f018e14f42b780ff0a42239c13882bb07120e64a0a891513d6278436f8432818f279450c818516f900a600c80f5065e0cdc6e287cd0cf6197c6c280bf01e2262c0f881eb024633b48d68021132e1384014802d018e4d3405c855f00fe459c23e85890202053c3f54101932e11f40029257131600644bf83b714e204044d189a511ca23c2080c267131203fe29e95550add031e05f80191b8a07ac676899701ea0cbc19b87cd0cf62d9c6c2800501fe25fa014c0191b8a02fc0f58ced132e03d4197812300420cdc3e6867b16ce3614002897f0052031c07fc04f2826019471f88111f0a0d1c1338d8c818f031c9a640f5817e001400c8dc50f9a19ec32f8b671b0a03c44c581eb12fe002c02183210042404c05c925701fe46b4270847d0abe16242da85b901e903fe00c8dc50f9a19ec0028d850086)))) (q (q (q (ReplayFast.packedGroup 6 0xc0a011c0b1000a25fc3e9800b00a6203c53d85b1011a02f43d286e71026023c18180c508ce0b3c0dd8957111e008a05ec053022a0256058898b0016203c53d8f35011a204c4c48095130502c6029880f1016002c2ef937900b62d0c99793370ebe189c33e83ed03f2215a046c053001600ec13e8997011a16c405e80b113160efc42640bd8e4e1cbc33986e7090902c6002897f011a00ec407800b14f6265c8b2808d00a600143b98619016221cc4c440b19312014c046880f000a1dcc36c8db5038d0236029827d011a0d6417e824f0f9902ae3058c7d1c19026e393872f0dce2c72046c03b132e003c40a408b92be3d944c4408388fa111450c40798b4602e42af842707da092a037c63f0c821474178405596ea015202fc949111e00140c7897f19fe3b0c05f82670c95015629e8f6510ca198c4bb4053930e00044cb880d1306261c0008997000a25fc3e9803b009a262c29b830500a6182c017897c80a7261c0008f35131900e6377881110f1002e01c8f350002002c4c34039801600dc01c800b101a00ec026800512fe0c144c187d3131625f4768802e8073002c0268bfc805f099c1728b7d0ba2074c608895712aa061c44288e90b8e171401c813107d6207c430828504220392014c03b12f900666688afa80170154014876900323bbc037802f152238049b5800b00864b9433d8717065a014c02f880b235a0d6c704808a80bf0cdc00292571ba2017c2fb813680bf2a54300405380523bbc037802f01e6476c9b5867b0086380402a800512fe03b42b0855d0b6216d4213801f00a600ec0fb84f080a73bbc01780ed00de010c9b5855d0b6a0154972802901e616c46e8856107f6262c002867b24ae476c32f8e010ed225fc029880d059e16544ab889d132a231c4c6898918ea2612029c589132e020c35d838900bd00be0378d8506521a04017872309363bbc06b80dd00a6262c02a80290ed2001467f8dd10b9241243fe405380de36141948681005e1c8c1f785b10abe013c058402f80de3614194805500521da400c800512fe1c9c017902514e601e4046881300a502364cb897f00a6042467f9165011a436a03cc01900de3614194802f204a09f453989970e4e01540148769000a25fc027855900f2014c9bc809a80a7014c4cb40799026014e23e9164805f361413e806f005e15842ad811310dd00be393806f1b0a0c7c13e8eef00aa00a400c84170826106c1f6802f14e6352c010821b00a6157402790dd00f21cc4409938f027a02ac003407984fa265c777805500521da4002897f102a33fc07f8079008e4cfc7a0802d0c0a1e4408040539b0a01540148769000a16c42dc847d00a502ae6a9933e80a7265c4bf87db1a3a26243f389851322246c4a4402f80521c34393806f065209f402a8769003200144bf801b1ece00bc07485b10b72476c67f8dd10ece20343fe895712b2223c5ba8c7706aa014c4a38b57132901be0148019018e361413e806f0e1e0cc41108315152e02ac20b841b0f561d9a055c5610ab6047c437406f803200a40638d851dde01bc06080bd0abe158406485b10b7202aa05ec417017a0082055c5b50b12035c4c5805508fa001434085ed1b0a09f401487690032154c30084cd153612c49e08437085e33fc05581530ffa255c4ad8b751202247c3208a1881833bbc00c8029018e035c4c5806f1b0a09f4132868107ba0154002804f21ba16e405880cb08fa030406d81eb03e21c6401084c3082e10dc54d850d085e1da407887310f5a1b243cc40f192fe1f6429e89970ffa255c4aa916508562dd443288e9041a4adc2ba85c70cce02240838a7881b71a04198872315c20fbc2ad40d781e22a02060c0190b720304065c89301931fcc67681eb0661030602a8dd1000a33fc6c2827d0d0200a43b4801912fe265c4e2842b13ca1ff419b873112aa0cc43d68b1103d62654a7c80211436105c54d40b19b0a09f402a80290ed200144bf880b0af6204c04dc0ff00f3262c0028cff0c3201e44408af70ff901e613e800512fe3cfc6f38f3f1e6a09f4002897f217e25f2037c0190052031c6c2827d04ca1a0477780550ed200144bf8079009e047c090806f02320cc40de87f50bda07c438c89970136104c20d8557015633fc058802d02a2181440987fd031e255c442897d131242fc23a8966817f3ea416184b513c902c628785030cb902ae23e876912fe33fc319815123b600b43c787fd0b2a1aec4b78d328137006401480c71b0a015421b8d6b0a1a16c408d802c80f3006401480c700f20fbc38c90250ac101e602a8005003200a4063868100f216e42f685b10b123bbc39180f11316361418e93c104fa1da44bf8cff0c66374404d87f5024a15840a9841b015605943fe89570222256a055c9970b7216c42c4876923b600b40bb878f076e1aec02fc05f1615026e2a9811d086e054456840799dde006401480c70d021c8c07893c1003601543b480051ad61574058841319da46b408e847d00f233fc319815123b600b43c787fd0d7652cc46a8d3280f3361413e898b00aa00a4002807f015611f43b4924719fe0c043fe89851312255c585888f0b2236ea02ac02900320014777805500f2002c06340798b4635ac00d801d0826106c1f6824b0b0615fc140806f2402026c287863680ab01e477780290032015401080b9017e) (ReplayFast.packedGroup 6 0x1c011847d28ea2554588800912b624040029257021e304c69d85a5140100ce4068016805f204c00bc01713050026000800b00122842016c5b500cd00ae3978c7c805316d437a84fe802f001c4c48305000a25fc0058017132e00f44c58023000e495c79a8dd10a7a00bc0144017800a25fc1c483b7005625545889133076e00144bf83890056255c4478b750066011c005872f0fca008c3cb81b5076e00144bf83890056255c4478b750066011c005872f0f2e244c011800724ae005c53d8821007602d44c4847d00aa16445dd4017800a002c019872f076e25fc1c4802b12ae223c5ba80470f2e09f40038017005a0edc002897f071200ac4ab888f16ea00cc023800b0e5e262c40780050f2e001c026897e80ab251c4fd404d96ea022c4c6404780161cbc000800512fe0e240038023009a284450785fb1362056439589a11426011c40793ca808f002c0118d39009a001c002880f2b3e496c35b403b80b616c4489800512fe001c011800b0f2e02dc75c859480670edc002897f07122e14015402d808e1f3493280ad0cee1ae2015c023000a001c92b800b1dd60704407847c802f01cc25088aa800f002c01194470056260c00b8809132e002c003872f0046001495d823b12fd00ae4088016804f202401b4017804e260c019802b000e002c53d8027005a265c01d898d007a262c0118061002e00144bf860b132a25f44c990c50d6a174439489d1046d00ce003898e805b002c003872f004e008c002897f257614944c7402b804e008c0058007000a25fc79a92bb0759005e00b8037130e2634026898b0a6e008c003803b004e002c665800512fe4aec4be860b03a6260a013c80d00460d14003c007004e007600080928013317c5094007800e002400bc0511e69002600e8009000e00140158809132e005c4c3402b809a262c011800b000a25fc01b803b1e321f5c4be8267130e14dc4c6895f25220bb200ecd650012001c0028303007600da004c00903ba00b2004c007003a00242d7802b132e00cc20c8a9124ca1f34a669244805b001c002959f00a6265c0758986803b203c14d81348013002400e802d0067001c406803280a72024033403380163dbc026898b004600144bf898313262644768897d131a19a43eb826711da25548624009801200b6003803680570004013c007130d00262d78007101249940048677299a0a6c9224009962600ec0268a9b07a60d942fe87f4800f008c00580050b46009c004867708363ac46b5855f009e00b43cb8e310dea1bc400a80c5006600ac01e8b13101a1f7435792bb000e03641d78258800f008c002800b12fa00244bf800708fe096403f83811dd6255c4478bcb130500ce2af801f013e201a015c7970046002c4cb860100820c04015402d8b46009c20d855f1ad619dc99c90dc804f4994013402b800a25fc073897c804f009c54885a3001600ac981855d005a006c09187bc805b00ac98180b9004232dc01593030172008401685a30abe53345488005283e00ca021c0f912f900ce2d18b0f093a0c0c4098658805b00aca6693030b46157405c80271522008c0058005008212045bb83cd060500ae0138a910b46008c0028adb0b064d3428592fb00ca117406681b4804f168c011926500864f9c10388048047008c39380270ce6014c5ed81d8804f008c046800b000a25fc182872f132e3cd4404803d101a322c4c5898d0c161f4c01380b11311009e029800b00461cbc4cb80270e4e1fd42fb85f9101a3cd404680050b462d0c015855f005a1bbc3ee885b002a3e4a016c5a30abe127404b8647084e0fb43a1402b80a62d0c2d1802700461c9c3fa85f7001600f404680050ab200b4548814500561272016c67d08ae13042bf402ba7421b149b540278016008c013872f132e20240f48994804f008c393808d00a619cc3d286e703b21aac211841b038608740d991e9152a0f3c0138cc48047008c5d48052804700144bf80330fa61bac0118053001601544c5804716862044015802d161e18e40e88053000a25fc01987d300aa262c02380230dd620440168b0f1012265c23e87930e02023433e86d30376017c3f3402d800a00cc011881112fe20244cb86eb005a23d4081402d800a2044046830300a61f7c023800b0dd62d0c015802d0e02202454892e5151e0b2441387cd0c06362c3769082805700ac12d87cb0cfa4b942164055811e00cc40489970fce2524375802300aa0edc04a898c80ab223c0468053001600144bf830312fa263c587826706aa01544c4409580662044002897f011a00cc4048997191e182c04786eb00a6002c181897d13de2c3c133877b1311023e0198809132e1f9c4a18af70dd6008c029800512fe1cc44c190c5131900ce0058095007a262c0198a7b00460234029800512fe0c1467f8dd10ffa256463b808f034e1bbc398898912fa02c629e802f130502560198023001600144cb847d19fe043a019c00b004600cc4c5803d147202540468053168606dc005803d0ebe011c2d18005076a01e476e91b30286160c9e4845723aa4cdc2ad40958066262c011800b0095023e4c68ba70d2900ce0058a7b0046023c4cb8a390065023e029808d000a023c04b81a6811f00144bf87d3001629ec0118ba7131a182c12887fc8047008c339800500a6023404a8039901e071c49d8039012e)) (q (ReplayFast.packedGroup 6 0x22f401d881512fe146437c803304de00344c5860b1b46255444d88e900be29cc4c385370b8a13dc24d865f10d61c74391850f1a2e07548738a9f061d003e0178005001e202401680430ed229ec33d805d00aa1b9c17f805104c6012c4bf851913161f4c3058dcd12aa226c02b91bb00bf006c036837280af00144c0897f04de075421f90e7061e485c19b942080ab003c016804300ba1da44048a7b0cf63c1c024805700aa1f6c3ee804b131600bc63580051302182c4c3853700de23f447d88f911b623a457b854b0b8a3644027849b12fe4c2c630872480bb1da44048a7b0cf61a5a021c02d00861b9c339820b1925015e2d188090eea349416b80791122115c97d4043801e2024021899480ab11dc007404b8e8a00f2021c02d001e00bc00289810086012c298823f04c61b6c4bf8a6f12aa25644ad88e918ee240459480550e8a262c4c3860b0a6e30541a084f71dda27f40718f9b0e6d015601e8b7316f620ac4c5404b808600b400788090eea015401e898b101200bc005800513021ce41c2860b100625440254055805a003c4048775008600bc635800513021d144c5860b130e01bc47c8af7177e259c4f08be313d5010e016800f101200142d180510eea0154021867b078a1f3444886cd041501560028981001e00b440480510eea00bc01e898b0c16012c4928af7177e260a025cba703d22ca2016c02d1311003e007805a808f265c0178c3312fe001402e8980807f265c000800b000a26049e284a8805b00fc01b8565007e002c02a880900961b9c023802d0b81012e4048995007e261c02b86ef00aa012c009805e8097012c4c5802f0aca00fc005805524b618444f589730492306a02fc04b1316159401f800b00aa496c2fd802f0dde2024308856500161f4428a824900c6091c2b64047808e1f8a02bc565007e002c02a925b009600bc308898700de23f446d923f19b6263a02ac7d1007e002c2b2823f1c420bfc025898b005e1844002898100aa1464680852112b601fc480864102a6330401f800b0aca08fc710804b1316001402a851900ae10bc2fd8981005e18444bf84f70cbe1f3468e903a80ab202413d8aa1007e002c2b2823f1c420bfc002804b131629ec07e8b0b12ae01fc5ba8aeb1632247c0e481cb08120ec400a842f147a54040a087db01a235fc7e4404b807e0cac025805500b5012e01f832b0016205401786110fa200144c0800b1a02256c480895716ea00fc025803d0cf6159411f87d1065634943e6903b00be15947108743085e3c2c560405f807a12ec33d8473126a298436483a7125e2a62025c03f06561f44005802f0c221594002898100be0154680804b12ae2dd407d405f807e0cac02dc00b102901561e2803c8097256c48089551136255c5ba888f0aca00fc005925b0fa2170c0178611000a26044bf82d10912000429a84d1195a39343d4899709ee02240f1803d0cbe25cc3738306808f00bc002898105c60bfc179897f035223da01fc03f008e002c0028051009619ec69287cd207601342f48814809b12ec77380ee8097002c0254047800a014402387d9009a25fa028c0990ee5011e0178431009a011c0d4897e808f011c026c27b19260b5a023c98b005e3fcc4758895000a26044bf8c3317c2260a021c5a30cf61a4c91d403f9012003e00789968077002c40480090b562d4201cc27b127e1a9483040338eb21d2a015c62d15f50096004899513060bcc00a800b017626440028981130a257c28e859d02ba1f3c3b88c7112b62404322860517fa00440508b0e801300244c84023907247fa004c00b130626340118809132e01443e786f1161e00144c0800b2b5200144c080231012265c02885a30de22c3c171800b12be3b4c4568ec9001225fc5ac897c804720244cb8001130e2644404802317420094015812d1d7e264a015c9971d7e00aa017c00b13190096005800912fd008e4be8809132e005400580051302260c76488ad1e2e0e143e792bb0e2a47fa005cf350002261c407800a802f00144c0897f04ae2bd2005c0051302002c2b289d50016260c01180170f2e1f442b28005130216c44af80250fc62d64171897f05d6223c4ab8dcf0cea2fbc39e40258dce08f403e400b8016260c01185b1000a260479a898912fa00947648068804b16c44c4897d004a1b9c3398c6d1711002e011802f132a008c2d88005130225fc3e9826f0f2e30cc79a8983067e0e1400b898900162c347818992805f16c413d8b5905e60212011c983132a005c0e3800513023cd4011898b13121f4430c934522a1008e00280170b6221342ef93af26f1005e79a801700460b8c01740239e6a005c011802f9276062a011c00513023cd44ca8a17000a008c179897f05fe005c4c08f35006600bc4c440338046413c00b803f1e6900be017895f131e0bac65089dc805f259c4f582eb0e6a25144464023802e0014011893b13ae00e48fb864c80473cd43f280f91f09005e2d88f35016e1e94021400b901e169c0e381350cea002c5f78c2b2ac21cf462e86e711061f74220400b800a4ca2004c7d7056e00144c08009186602bc78b40098b4620244cb800513020e4c13782b7161a3b2400480af12f90026002898104de1b3c4af89831012265c002898122722632003c7d7156d001600b8811000e00bc4ca8989131a00bc01989970016) (ReplayFast.packedGroup 6 0x5c131895f000a260413480170006001c2a3818904c62dc40178c6b0002265c02c800f0032262c29b802a80331d3c01e400f8032005c0038001132e003c4c5803d0cf615f436084570a9a0294584400f800e005c13185470312003a00cc01704c6001c2a381890002265c373829f1316000c4be800f805e14dc0018b71000a26044c182690a8e31ac19c8018800f261c0078991002e000c01780051302098c003899712fa3b2445682e91305001e00b800704c6004c32685a30006008c0128a7b12fa00bc4c5860b130600bc002898105d238645df40258b4619ec5508b8908ae1a4c16a85828047001c001800b000a00f477487b7032238da007c7cf001d005e4c480051302002c001946a802326242c88024800f00144c0800300163c5c00580071012265c0008003000a26043e9897f002226844f18df51d920e1413188ad1a8100463e9897f000e1bac4048997000600bc00289810eb62dc4008899d11622582008c0070fa625fc0028981005e20244cb86eb0eb6260c76488ad0579001e00580271012265c00180051302001c00787cf25764f8c4d5875b0045003e0058003001300141e540078016000c00289810dee3c5c0049272800700bc0028981001e000c17f8007101242944cb80110002003450789f513c62c5c4c5894916ea2c6c0048a06800f000c00380170eb200ea00bc003001e001c17f8091002e332c017800b000a2604006898b130e000429b860b09ee25fc45e806b28ea06ec4ab8aeb16ea01fc8644007930a003c008800d1316000c4ca802f0016001c01684912576358c4c3402d8022003c006800b132a00cc017898b1b422622008c00300161e32001c011132e002c0078003005a002423e8017000a49cc02793f90086264413d895712aa244c4c9803116b216244c492750fa900c636d86f10ad64a4a016c01100b500962c98968802300140088017007a262c001800f101200bc95d89950c16260c7e388f9049a257a008c00f132200bc00b803d1316182c001800f1012208400289810f9e500c4ab8913004a3ae2001c00300220bcc4998053006d0046001800f002220240da803e8023004c0018047035a065a001c003000f003c4c84003801e005c665802f000a2604003898b0006151c0008537132e202453d801105e609ec01a80611b0605ec87190d10702052c1d882250c161f3c12f820312aa09dc67888e90682171407083e509e6297a008c0071316000c29b801712fe1f5c0078ccb000a2604137887d10fe212c4828865125200044cb880914f600bc0098061132626544c7912701161ca43d0868b085e16ac6244007802e003c00580051302004401e85b5132e0b4c39782e305e625fc28c804f04de2c3458880d28007000c4c385b516b21b6c37b801714f60bcc2e1800f199600bc00580050c161f3c12f895712261afc35e81bb085e2bac8688409029618dc8fa80a90071000e002898112fe09bc0078017199611940178c331306263c4af8993070600b453d89951b261ca400381bf13f208a42a1854500060f7c45c890712321a2c7ad9062805b202402340178096261c016802f09da003c025800d0092005c0168057007e0154006803f131614dc0178005130225fc13785192576182c27b8a4f1002272c4ab895b11b6223c480854b0a92161457a812b082a00c405983e3156a25d2024c02d00ae30ca00bc05d005a012c007800d00ae00fc00580491ba2005a02ec00f009600344c5805d0a6e00bc0168c6b00ae00144c0897f04de017c4f689e1149a27aa02fc00b001e00b4025800d000a26044c5805712fe09bc031805d00be00fa031c9750fae292a02fc97f000a260429b802f101209bc4c887d700ee23f4126899480bb012c016802f18d6003c0068057007e20244bf898b0016278c4b58a130ca20574496403f932e00fc0008ce880af012c0138057001e012c0169561005e00344c5860b001631ac002898100ba342c3e7825f12ae256c46d890100de33f202eca0f13c6284c32887cf0589015e007804b001a00dcaa18055800a1bd4466404b80ae003c016804b009f002c02a404b809616d40168005130217bc02b897f1866013c1378809132e14645868b1100e9015e02585ef001e550a027c02d009616d4027903b1a2e112407b8aec809f012c2da8d8903c23614a09893f00b60014016804b002616d4007802f001617a43ee898b25762ffc3058991085e097c4ab8995131e244c477404b805a003c0278809009601246c486f92a8601e458782a125f5015623e8016809f003c00588150012012e005847d001e00b475f8017800a30cc00b4043800a003c00582e305e6002423e8017802e30346d1403b80e216e417f879300160dd400285b7091a3ddc15891c30ac500ce5078dd5189d00b6007802f001600144c0802d2b3e1e5c0c6810b1316182c019802d0f2e261c002802f001e002c016959f0f2e042c4048995031a262c305825f1ace256a019c033132d00b60079543005900ce000914f13c500b601680051302002c17f800f0066265c000847d1b462554588805b214a02bc58b89e28067001428c897f001e00b44c0800b05fe00bc4048033132a4e14006895712b6262c2fd8dd111b6240427b898709fa162c60a852117e619044c2807f009e054c2df80d4805b00144c0800b05fe003c01785310b5e))) (q (q (ReplayFast.packedGroup 5 0x11f458780a117f90076043866a800f000c4068007006d00660418970800f003400340178d1a2f72003c0170006024c00c800108ca000c40881c7131a001c00c80051302000423280031022071c78b87d312fe098c4be89950002147400289811d92249c47d8465174e257c4c78f3b0fee392a00cc007000600144c088110032037c17b845a8033000c4088017800a275a003c007001b20440014007800e00140068019003a005c05080230b0e173472240238336000a00ec00724e60034000847d003a008c4d189ab054a26ba011c003101a265c000800513023b2447d89550c6a008c45f86ba8047001428280451ca2138a00ec003101a265c00289811cae269c43b87fc801b003c001880d132e00042328005130218ec00e800d28ea21dc952400d800e003400084650006168c00b86f9008230041808f6a802f001c001800d000a005a00ec007000618ec00680050c0a11f40508017961e0bdca114007800e261c011800f131600042328003000a26042d1860b002e0bdc4068811132e00744d58a451d92147447d8e4b0c8625d40a9809d23f90076007863b000a3e8200bc017000a003c31d897f13162604009899706fa560a00bc00512fe262c0078003130226ac1be8092801f00644c64009930e001e00e8002800326140038003000220440334001800e003c00480170002008e93980051302006478b400980062044040400180060bdc4068001018601ea000c003101a265c0008019002e37d400440199026000a007c007002e000c002897f19fe003c00989970002283400c880f13a64d6200cc0070002281c0028981072609bc001847d14162e444ab89551212223c5ba8b1111363b2476f82052486268441d883717620bf406188b724b625ac12a8a130ae62384163873507ce1f0c2a0840b02fa1a42007c97f0006003c00b800d0bf600144c08809101e265c6e8800113b213da007c80d001d005e001880d03122044007c99700023aca003c007130a26240018811001e004c001872d0689004e4068002801f221c001400b8b46000c17e810d00e62c3c17a84d30081001e00180070016204c4fd400b8aca000c0028811001624ec17e89d68017000c40885b500160bdc00282fd2845002e0018931101a033a003c003000e0bdc4c288110b6a24c449d819a800f18440018005130225fc3ec8007101a265c1c9880112aa2c4476487890006204440689970b7218ec0028bb103ba4aac62a82fa800f000c4c2880d00062044009897f0fb218ec2b2800700520d12003c003000a260449d82fd1e2d000e003897f0006002c00282331301001e001800b000a2604051800312fa) (ReplayFast.packedGroup 4 0x1a1c3718735002e19ec00d87cd1a4a25fc81d8cf5009a12ec3b485e71655005e00b8003101a265c39a80010dc6002c0068a7b1256287a00dc007078a005200bc003101a265c39a80010dc61474003800513021db43318d471a1a005c4bf833703420f0a00ac0151321002e0068003000e002417e800108ca2c3c012801b00161be200dc015001a00945228003000e00244098a33101a265c17e8b0f0db6008c00080050dae290c00d8021246225d472588fb11f22c4457b94f92776558451d401b804a000c00380090b46203417e8b0f001a204c0008465003e006c2669071110605a437c4021804a000c0038009001a000417e8b0f08ca008422086f88043000c00380090b4620344cb8813002a0094519800d148a008c0009071198a25d40398e4b004223ec2118b1129f5009600180070012168c17e8b0f000a014406f82d7044e029a011c0090006001c17e80050c0a003c0118b0f23ea182c4c582270141008e001881308f9005600180070012204c0008465004a008c4c4895f002a04e2011c025001a265400180070012204c000802313161fb4152897080471acc0128023001a265400180070012204c000853d101a31bc2c889710f2e52ca012c6b3001a000c40980010f9e008c4ca81811319008e3028003000e002440982fd000a)) (q (ReplayFast.packedGroup 3 0x54028800b0002119450c8a2100220daa007c01b00260074009800f001a29ec00b898b0016000c4068997202233fc0554013801e003453d80171316001c00a800b0026326c4cb8cff1b6a007c055401d800e002416b8014802f000c409898d001a2654001880d132e00240008465000e0054005800d002e007413d801b1b8229ec010809b1936286c5d3892a803b005c00080070012001400a805100161194008800305fa26044bf83930042263c37388970e8610bc4c4801d12bd008600a80090006001c17e86731595007e00a80090e4e1cbc20d81d8802f000428e8003101a265c00680070012001400a80511302) (ReplayFast.packedGroup 2 0x1e25fc0018009002e262c0038005002a01440058023102600044c083930fa620044ab8b7500320044007897f0fa60034011800513020e4c400895b120222fc0004011801e25fc3e9800d000600240038813004600144c083931002256c48080171316)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h20 h46 h58 h60 h61 h63 h64 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,Z2379⟩,⟨⟨Z477,Z3563,Z477,Z477⟩,(R u121 Z1252 121),Z1830,(R u121 Z2531 121)⟩,⟨⟨Z633,Z3762,Z633,Z633⟩,(R u124 Z1420 124),(R u71 Z1993 71),Z2706⟩,⟨⟨(R u1 Z802 1),(R (R Z4034 u20 20) u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R (R Z2219 u105 105) u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3323,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1733,(R u63 Z2401 63)⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,Z1298,Z1866,Z2579⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R Z2034 u8 8),(R Z2750 u125 125)⟩,⟨⟨Z845,Z4052,Z845,Z845⟩,Z1562,Z2251,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3380,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4151,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1768 u3 3),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z556,Z3651,Z556,Z556⟩,Z1345,(R Z1902 u69 69),Z2618⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u57 Z2080 57),Z2771⟩,⟨⟨Z916,Z4070,Z916,Z916⟩,(R Z1611 u64 64),Z2271,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z448,Z3445,Z448,Z448⟩,(R (R Z1214 u72 72) u84 84),(R Z1797 u67 67),(R u57 Z2490 57)⟩,⟨⟨Z596,Z3716,Z596,Z596⟩,(R Z1374 u123 123),(R u70 Z1949 70),Z2653⟩,⟨⟨(R Z761 u8 8),Z4016,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1513,(R (R Z2168 u105 105) u122 122),Z2801⟩,⟨⟨(R Z1027 u5 5),Z4090,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),Z2357,(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 (R u124 Z3301 124) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2384⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,(R u121 Z1260 121),Z1837,Z2547⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1433,(R u71 Z2000 71),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z809 1),(R (R Z4038 u20 20) u84 84),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1541 63),Z2223,Z2836⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1743 u66 66),Z2412⟩,⟨⟨(R Z522 u67 67),Z3613,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1309,Z1879,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3828,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1471,Z2048,Z2754⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4056,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,Z1571,Z2256,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3386,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u128 Z2464 128)⟩,⟨⟨Z561,Z3661,Z561,Z561⟩,Z1351,(R u6 Z1915 6),Z2626⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R (R Z2138 u46 46) u58 58),Z2783⟩,⟨⟨Z939,Z4075,Z939,Z939⟩,(R u128 Z1617 128),(R (R Z2300 u46 46) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨⟨Z454,Z3488,Z454,Z454⟩,(R u57 Z1223 57),Z1801,(R u57 Z2499 57)⟩,⟨⟨Z609,Z3722,Z609,Z609⟩,Z1381,Z1958,Z2676⟩,⟨⟨Z771,Z4020,Z771,Z771⟩,Z1518,Z2179,Z2806⟩,⟨⟨Z1037,Z4094,Z1037,Z1037⟩,(R u1 Z1656 1),Z2361,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R u128 (R u124 Z3308 124) 128),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,(R u63 Z2388 63)⟩,⟨⟨(R Z500 u3 3),Z3577,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1275,Z1847,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),Z2005,Z2733⟩,⟨⟨(R u65 Z826 65),(R (R Z4042 u20 20) u84 84),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1546,Z2228,Z2845⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4140,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1748,Z2421⟩,⟨⟨Z527,Z3619,Z527,Z527⟩,(R Z1319 u122 122),Z1884,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3835,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R Z2062 u72 72),Z2759⟩,⟨⟨Z889,Z4061,Z889,Z889⟩,(R Z1584 u127 127),(R u124 Z2261 124),(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z425,Z3415,Z425,Z425⟩,Z1172,Z1780,Z2472⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,Z1359,(R Z1926 u46 46),(R Z2641 u123 123)⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,Z1497,(R (R Z2143 u46 46) u58 58),Z2787⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4080,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R u128 Z1622 128),Z2311,(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨Z463,Z3519,Z463,Z463⟩,(R u57 Z1231 57),Z1812,(R u57 Z2506 57)⟩,⟨⟨Z616,Z3737,Z616,Z616⟩,Z1404,(R u7 Z1968 7),(R u124 Z2684 124)⟩,⟨⟨(R Z786 u72 72),Z4024,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1525,Z2194,(R u63 Z2811 63)⟩,⟨⟨Z1045,Z4098,Z1045,Z1045⟩,(R u65 Z1676 65),Z2366,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3318,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1097 70),Z4124,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,(R u63 Z2394 63)⟩,⟨⟨Z506,Z3589,Z506,Z506⟩,(R Z1293 u58 58),Z1851,Z2571⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2022,Z2742⟩,⟨⟨(R u65 Z834 65),Z4048,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1552 63),Z2236,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4145,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,(R Z2433 u127 127)⟩,⟨⟨Z550,Z3641,Z550,Z550⟩,Z1328,Z1892,Z2607⟩,⟨⟨(R u7 Z704 7),Z3841,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,(R u57 Z2072 57),Z2766⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4066,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1590,(R u124 Z2265 124),(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z437,Z3427,Z437,Z437⟩,Z1191,Z1789,Z2476⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,(R Z1370 u123 123),(R u70 Z1941 70),(R Z2646 u123 123)⟩,⟨⟨Z752,Z3884,Z752,Z752⟩,Z1508,Z2161,Z2792⟩,⟨⟨Z1013,Z4084,Z1013,Z1013⟩,(R u128 Z1629 128),(R Z2326 u125 125),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3546,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1237,Z1826,(R u121 Z2523 121)⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,(R u124 Z1411 124),(R u7 Z1977 7),(R Z2696 u84 84)⟩,⟨⟨(R Z791 u72 72),Z4028,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1530,Z2203,(R u63 Z2815 63)⟩,⟨⟨(R Z1054 u69 69),Z4104,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1687 u105 105),Z2374,(R u63 Z3230 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1063 6),Z4109,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2381⟩,⟨⟨Z480,Z3564,Z480,Z480⟩,(R u121 Z1255 121),Z1833,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z635 6),Z3763,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1422 u84 84),(R u71 Z1994 71),Z2712⟩,⟨⟨(R u1 Z804 1),(R (R Z4035 u20 20) u84 84),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1535,(R (R Z2220 u105 105) u123 123),Z2829⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1105,Z4130,Z1105,Z1105⟩,Z1736,Z2404⟩,⟨⟨Z516,Z3603,Z516,Z516⟩,Z1301,Z1869,Z2580⟩,⟨⟨(R u70 Z679 70),Z3824,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2040,(R Z2751 u125 125)⟩,⟨⟨Z854,Z4053,Z854,Z854⟩,Z1563,(R u124 Z2252 124),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3382,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4153,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1769 u3 3),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z557,Z3652,Z557,Z557⟩,Z1346,Z1905,Z2620⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R u57 Z2081 57),Z2776⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4071,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,(R Z1612 u64 64),Z2276,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z450,Z3446,Z450,Z450⟩,(R (R Z1215 u72 72) u84 84),(R Z1798 u67 67),(R u57 Z2493 57)⟩,⟨⟨Z599,Z3718,Z599,Z599⟩,Z1375,(R u70 Z1950 70),Z2659⟩,⟨⟨Z766,Z4017,Z766,Z766⟩,Z1514,(R Z2169 u122 122),Z2802⟩,⟨⟨Z1032,Z4091,Z1032,Z1032⟩,(R u1 Z1650 1),Z2358,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u128 (R u124 Z3302 124) 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1076 6),Z4115,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1715 u2 2),(R u63 Z2385 63)⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,(R u121 Z1261 121),Z1839,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3780,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,(R u71 Z2002 71),Z2727⟩,⟨⟨(R u1 Z811 1),(R (R Z4039 u20 20) u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1543 63),Z2224,Z2838⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1744 u66 66),Z2413⟩,⟨⟨(R Z524 u67 67),Z3614,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1312,Z1880,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3829,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1475,Z2049,Z2755⟩,⟨⟨Z876,Z4057,Z876,Z876⟩,Z1572,(R u124 Z2257 124),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4160,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,(R u128 Z2467 128)⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,Z1353,(R u6 Z1918 6),Z2627⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R (R Z2140 u46 46) u58 58),Z2784⟩,⟨⟨Z942,Z4077,Z942,Z942⟩,Z1618,(R (R Z2301 u46 46) u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z457,Z3491,Z457,Z457⟩,(R u57 Z1225 57),Z1805,(R u57 Z2502 57)⟩,⟨⟨Z610,Z3724,Z610,Z610⟩,Z1387,(R u7 Z1962 7),(R u124 Z2678 124)⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,Z1519,Z2181,Z2807⟩,⟨⟨Z1039,Z4095,Z1039,Z1039⟩,(R u1 Z1659 1),Z2362,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u128 (R u124 Z3309 124) 128),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,Z2389⟩,⟨⟨Z501,Z3578,Z501,Z501⟩,Z1286,Z1848,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),Z2011,Z2736⟩,⟨⟨(R u65 Z828 65),(R (R Z4043 u20 20) u84 84),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u63 Z1547 63),Z2230,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4141,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,(R Z2429 u127 127)⟩,⟨⟨Z528,Z3620,Z528,Z528⟩,(R Z1320 u122 122),Z1886,Z2594⟩,⟨⟨(R u7 Z700 7),Z3837,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),(R Z2063 u72 72),Z2760⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4063,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,(R Z1585 u127 127),Z2262,(R u128 Z2896 128)⟩⟩,⟨⟨⟨Z428,Z3417,Z428,Z428⟩,Z1178,Z1783,(R u128 Z2473 128)⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,Z1360,(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,Z1499,Z2154,Z2788⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4081,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,(R u128 Z1623 128),Z2317,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨Z466,Z3521,Z466,Z466⟩,(R u57 Z1232 57),Z1820,(R u121 Z2516 121)⟩,⟨⟨Z618,Z3739,Z618,Z618⟩,(R u124 Z1405 124),(R u7 Z1971 7),Z2685⟩,⟨⟨(R Z787 u72 72),Z4025,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1526,Z2195,Z2812⟩,⟨⟨Z1048,Z4100,Z1048,Z1048⟩,(R u65 Z1679 65),Z2367,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,(R u63 Z2396 63)⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,(R Z1294 u58 58),Z1852,Z2573⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2025,Z2745⟩,⟨⟨(R u65 Z835 65),Z4049,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 Z1553 63),Z2238,Z2859⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3375,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z4147,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1757,Z2435⟩,⟨⟨Z553,Z3642,Z553,Z553⟩,Z1333,Z1895,Z2610⟩,⟨⟨(R u7 Z706 7),Z3854,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1483,(R u57 Z2074 57),Z2767⟩,⟨⟨Z898,Z4067,Z898,Z898⟩,Z1595,(R u124 Z2266 124),Z2908⟩⟩,⟨⟨⟨Z440,Z3434,Z440,Z440⟩,Z1204,(R Z1794 u67 67),(R u128 Z2477 128)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,(R Z1371 u123 123),(R u70 Z1944 70),Z2647⟩,⟨⟨Z755,Z3885,Z755,Z755⟩,Z1509,(R (R Z2164 u105 105) u122 122),Z2796⟩,⟨⟨Z1019,Z4085,Z1019,Z1019⟩,Z1634,(R (R Z2327 u105 105) u125 125),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3548,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1246 121),Z1827,(R u121 Z2525 121)⟩,⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R u7 Z1978 7),Z2700⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,Z1531,Z2205,(R u63 Z2817 63)⟩,⟨⟨(R Z1055 u69 69),Z4105,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,Z2376,(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R u63 Z3236 63) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,Z2382⟩,⟨⟨Z481,Z3566,Z481,Z481⟩,(R u121 Z1257 121),Z1835,Z2537⟩,⟨⟨(R u6 Z638 6),Z3775,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z806 1),(R (R Z4036 u20 20) u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1538 63),(R Z2221 u123 123),Z2833⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3328,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1110,Z4132,Z1110,Z1110⟩,(R Z1741 u66 66),Z2409⟩,⟨⟨Z519,Z3606,Z519,Z519⟩,Z1306,(R Z1874 u5 5),Z2583⟩,⟨⟨Z682,Z3826,Z682,Z682⟩,Z1466,Z2042,(R Z2752 u125 125)⟩,⟨⟨Z863,Z4054,Z863,Z863⟩,Z1565,Z2253,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3384,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1152 71),Z4154,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1772 u3 3),(R Z2460 u64 64)⟩,⟨⟨Z559,Z3653,Z559,Z559⟩,Z1347,(R u6 Z1909 6),Z2623⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R u57 Z2083 57),Z2780⟩,⟨⟨Z935,Z4072,Z935,Z935⟩,Z1614,(R (R Z2297 u46 46) u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z451,Z3456,Z451,Z451⟩,Z1216,Z1799,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3719,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1376,(R u70 Z1951 70),Z2674⟩,⟨⟨Z768,Z4018,Z768,Z768⟩,Z1516,Z2170,Z2803⟩,⟨⟨Z1034,Z4092,Z1034,Z1034⟩,(R u1 Z1653 1),Z2359,Z3158⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 (R u124 Z3303 124) 128),Z141,Z141⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1716 u2 2),Z2386⟩,⟨⟨(R Z495 u3 3),Z3574,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1263,Z1841,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3783,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,(R u71 Z2003 71),Z2729⟩,⟨⟨(R u65 Z821 65),(R (R Z4040 u20 20) u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1544 63),Z2225,Z2839⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3337,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1120 7),Z4136,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u66 66),Z2415⟩,⟨⟨(R Z525 u67 67),Z3615,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1317 u122 122),Z1881,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3830,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),(R Z2060 u72 72),Z2757⟩,⟨⟨Z878,Z4058,Z878,Z878⟩,(R Z1582 u127 127),Z2258,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3390,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1158,Z4163,Z1158,Z1158⟩,Z1777,(R u128 Z2469 128)⟩,⟨⟨Z567,Z3665,Z567,Z567⟩,Z1354,(R u6 Z1921 6),Z2630⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,(R Z2141 u58 58),Z2785⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4078,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R u128 Z1620 128),Z2304,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z459,Z3501,Z459,Z459⟩,(R u57 Z1226 57),Z1810,(R u57 Z2503 57)⟩,⟨⟨Z612,Z3733,Z612,Z612⟩,(R (R Z1400 u20 20) u60 60),(R u7 Z1965 7),Z2679⟩,⟨⟨Z777,Z4022,Z777,Z777⟩,Z1522,Z2191,(R u63 Z2808 63)⟩,⟨⟨Z1041,Z4096,Z1041,Z1041⟩,(R u65 Z1670 65),Z2363,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u128 (R Z3314 u127 127) 128),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R u63 Z2390 63)⟩,⟨⟨Z503,Z3579,Z503,Z503⟩,(R Z1291 u58 58),Z1849,Z2568⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),Z2016,Z2738⟩,⟨⟨(R u65 Z830 65),(R (R Z4044 u20 20) u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1549 63),Z2232,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4142,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,(R Z2431 u127 127)⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,(R Z1321 u122 122),Z1889,Z2600⟩,⟨⟨(R u7 Z701 7),Z3839,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),(R u57 Z2067 57),Z2764⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4064,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,(R Z1586 u127 127),(R u124 Z2263 124),(R u128 Z2899 128)⟩⟩,⟨⟨⟨Z431,Z3424,Z431,Z431⟩,(R (R Z1184 u8 8) u20 20),Z1784,Z2474⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,Z1362,(R u70 Z1938 70),(R Z2644 u123 123)⟩,⟨⟨Z746,Z3882,Z746,Z746⟩,Z1500,Z2156,Z2790⟩,⟨⟨Z1004,Z4082,Z1004,Z1004⟩,(R u128 Z1626 128),(R (R Z2323 u105 105) u125 125),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3524,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1234 57),Z1821,(R u121 Z2519 121)⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,Z1407,(R u7 Z1974 7),(R u124 Z2687 124)⟩,⟨⟨(R Z789 u72 72),Z4026,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1528,Z2196,Z2813⟩,⟨⟨(R Z1051 u69 69),Z4102,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1682 65),Z2368,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,(R u63 Z2398 63)⟩,⟨⟨Z510,Z3593,Z510,Z510⟩,(R Z1295 u58 58),Z1853,Z2574⟩,⟨⟨(R u70 Z674 70),Z3806,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2028,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z837 65),Z4050,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1555,Z2241,Z2862⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4148,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2444⟩,⟨⟨Z554,Z3644,Z554,Z554⟩,Z1336,(R Z1900 u69 69),Z2615⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,(R u57 Z2076 57),Z2768⟩,⟨⟨Z911,Z4068,Z911,Z911⟩,(R Z1609 u64 64),(R u124 Z2268 124),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3441,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1210 u72 72) u84 84),(R Z1795 u67 67),Z2483⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,(R Z1372 u123 123),(R u70 Z1946 70),Z2648⟩,⟨⟨Z758,Z3886,Z758,Z758⟩,Z1510,(R (R Z2166 u105 105) u122 122),Z2797⟩,⟨⟨Z1022,Z4086,Z1022,Z1022⟩,Z1640,(R (R Z2328 u105 105) u125 125),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3557,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1249 121),Z1828,(R u121 Z2528 121)⟩,⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1414 124),(R u71 Z1988 71),Z2701⟩,⟨⟨(R u1 Z795 1),(R (R Z4032 u20 20) u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2214,(R u63 Z2820 63)⟩,⟨⟨(R Z1056 u69 69),Z4106,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1695,Z2377,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R u63 (R Z3237 u61 61) 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1069 6),Z4113,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1707,Z2383⟩,⟨⟨Z484,Z3569,Z484,Z484⟩,(R u121 Z1258 121),Z1836,Z2541⟩,⟨⟨(R u6 Z641 6),Z3776,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z808 1),(R (R Z4037 u20 20) u84 84),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1540,(R (R Z2222 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1742 u66 66),Z2410⟩,⟨⟨(R Z521 u67 67),Z3610,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1307,(R Z1875 u5 5),Z2586⟩,⟨⟨Z686,Z3827,Z686,Z686⟩,Z1468,Z2043,Z2753⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4055,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1566,(R u124 Z2255 124),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z560,Z3654,Z560,Z560⟩,Z1348,(R u6 Z1912 6),Z2624⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2117,Z2782⟩,⟨⟨Z937,Z4073,Z937,Z937⟩,Z1616,(R (R Z2299 u46 46) u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z453,Z3472,Z453,Z453⟩,(R u57 Z1220 57),Z1800,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3721,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,Z1952,(R u124 Z2675 124)⟩,⟨⟨Z769,Z4019,Z769,Z769⟩,Z1517,Z2177,Z2805⟩,⟨⟨Z1035,Z4093,Z1035,Z1035⟩,(R u1 Z1655 1),Z2360,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R u128 (R u124 Z3307 124) 128),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1718 u2 2),Z2387⟩,⟨⟨(R Z496 u3 3),Z3575,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1269,Z1846,(R Z2565 u58 58)⟩,⟨⟨(R Z656 u46 46),Z3784,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1450 u61 61),(R u71 Z2004 71),Z2730⟩,⟨⟨(R u65 Z824 65),(R (R Z4041 u20 20) u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,Z2227,Z2844⟩⟩,⟨⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2419⟩,⟨⟨(R Z526 u67 67),Z3616,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1318 u122 122),Z1883,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3833,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),(R Z2061 u72 72),Z2758⟩,⟨⟨Z880,Z4059,Z880,Z880⟩,(R Z1583 u127 127),(R u124 Z2259 124),Z2892⟩⟩,⟨⟨⟨Z421,Z3412,Z421,Z421⟩,Z1163,Z1778,(R u128 Z2471 128)⟩,⟨⟨Z569,Z3672,Z569,Z569⟩,Z1356,(R u6 Z1924 6),Z2636⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,(R (R Z2142 u46 46) u58 58),Z2786⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4079,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,Z1621,Z2306,(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨Z460,Z3517,Z460,Z460⟩,(R u57 Z1229 57),Z1811,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3735,Z613,Z613⟩,Z1402,(R u7 Z1967 7),(R u124 Z2681 124)⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,Z1523,Z2193,Z2810⟩,⟨⟨Z1043,Z4097,Z1043,Z1043⟩,(R u65 Z1673 65),Z2365,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3317,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,(R u63 Z2392 63)⟩,⟨⟨Z504,Z3581,Z504,Z504⟩,(R Z1292 u58 58),Z1850,Z2570⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,Z2019,Z2739⟩,⟨⟨(R u65 Z832 65),(R (R Z4046 u20 20) u84 84),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u63 Z1550 63),Z2234,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3372,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4143,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R Z2432 u127 127)⟩,⟨⟨Z549,Z3635,Z549,Z549⟩,Z1322,Z1890,Z2606⟩,⟨⟨(R u7 Z703 7),Z3840,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R u57 Z2070 57),Z2765⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z4065,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1587,Z2264,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z434,Z3425,Z434,Z434⟩,(R (R Z1186 u8 8) u20 20),Z1786,(R u128 Z2475 128)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,Z1365,(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨Z749,Z3883,Z749,Z749⟩,Z1502,Z2158,Z2791⟩,⟨⟨Z1006,Z4083,Z1006,Z1006⟩,(R u128 Z1628 128),(R (R Z2325 u105 105) u125 125),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3545,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1235 57),Z1825,(R u121 Z2522 121)⟩,⟨⟨Z622,Z3757,Z622,Z622⟩,(R u124 Z1408 124),(R u7 Z1976 7),(R u124 Z2690 124)⟩,⟨⟨(R Z790 u72 72),Z4027,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1529,Z2201,(R u63 Z2814 63)⟩,⟨⟨(R Z1053 u69 69),Z4103,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1685 65),Z2372,(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z4127,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1731,(R u63 Z2399 63)⟩,⟨⟨Z512,Z3596,Z512,Z512⟩,Z1297,Z1860,Z2577⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R Z2033 u8 8),(R Z2748 u125 125)⟩,⟨⟨Z840,Z4051,Z840,Z840⟩,Z1561,Z2250,Z2878⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3378,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),Z4149,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z555,Z3645,Z555,Z555⟩,Z1344,(R Z1901 u69 69),Z2616⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,(R u57 Z2078 57),Z2770⟩,⟨⟨Z913,Z4069,Z913,Z913⟩,(R Z1610 u64 64),(R u124 Z2269 124),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3443,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1212 u72 72) u84 84),(R Z1796 u67 67),Z2488⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,(R Z1373 u123 123),(R u70 Z1947 70),Z2650⟩,⟨⟨(R Z760 u8 8),(R (R Z4015 u20 20) u84 84),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1512,(R (R Z2167 u105 105) u122 122),Z2800⟩,⟨⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),Z2356,(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨⟨Z474,Z3559,Z474,Z474⟩,(R u121 Z1251 121),Z1829,(R u121 Z2529 121)⟩,⟨⟨(R Z631 u69 69),Z3761,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u124 Z1417 124),(R u71 Z1991 71),Z2703⟩,⟨⟨(R u1 Z798 1),(R (R Z4033 u20 20) u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,(R (R Z2217 u105 105) u123 123),(R u63 Z2823 63)⟩,⟨⟨Z1057,Z4107,Z1057,Z1057⟩,Z1698,Z2378,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
