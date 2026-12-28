import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (lf 58827831894059) (lf 125907840344261) (lf 108203214782563847118798918)) (node (node (lf 954862087250813074) (lf 3359091) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080961229026328744) (lf 5436448843) (lf 7315742797)) (node (node (lf 10805813403) (lf 139650057355316) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 51133264076821) (lf 16175194349)) (node (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 96111964126363120197550110) (lf 69825498701915) (lf 3326221))) (node (node (node (lf 630813) (lf 3342667) (lf 630813) (lf 630813)) (lf 7315234859) (lf 127007486173379) (lf 57731273498697)) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363464594523139899412) (lf 15906480325) (lf 132507057823917)) (node (node (lf 2080595991) (lf 1523770) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 53332287234073) (lf 15638143161)) (node (lf 810742502202319010) (lf 7084410014100092207262) (lf 53332690051153) (lf 3244315))) (node (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 128106595147973) (lf 15638257833)) (node (node (lf 7969822190145161560200) (lf 123155503644696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091751) (lf 13893198023) (lf 61030076833871)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 4362575925) (lf 1558297154224209946) (lf 14093884494345342271550)) (node (lf 127004935774371) (lf 12953575609) (lf 8302034753247350751392) (lf 3506473))) (node (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 58829040083011) (lf 61030076801067)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 12396716465226540220488) (lf 140203773452495)) (node (node (lf 1008911880453062808) (lf 128657088397396) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 864795044384964764) (lf 53332555767837) (lf 3227907)) (node (lf 57728185999397) (lf 1663171) (lf 13134550210374361710628) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 1026932878649893058) (lf 108203214782563847118569510)) (node (node (lf 87421443301523) (lf 3162487) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 6241787981) (lf 62129722662957)) (node (node (lf 10805813397) (lf 116560447045686) (lf 10805813397) (lf 10805813397)) (lf 7084382990303170461848) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 10773132750418941878306) (lf 139653010145376) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405471) (lf 69825364451407) (lf 3260687))) (node (node (node (lf 1679517) (lf 3391829) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 1646665) (lf 57731273269289)) (node (node (lf 101715631349911) (lf 3473791) (lf 101715631349911) (lf 101715631349911)) (lf 101716973625493) (lf 6376005711) (lf 1080994217999302828)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 103366643761306) (lf 14564368537) (lf 25502253116)) (node (lf 1368103) (lf 9371810785588483047582) (lf 53332555735073) (lf 3211553))) (node (node (node (lf 3422773267) (lf 3473761) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 119310502125705) (lf 132506789388457)) (node (node (lf 50031738740763) (lf 131951596797976) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 35736342732825) (lf 119860189937736) (lf 35736342732825) (lf 35736342732825)) (lf 4094074909) (lf 14967070875) (lf 140203706269886)) (node (lf 100617059360931) (lf 12953526433) (lf 6778806307) (lf 3260715))) (node (node (node (lf 10182836931263069331474) (lf 3195245) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040583343) (lf 12175256455500821782594) (lf 131407546245323)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 3422855203) (lf 1835104) (lf 3422855203) (lf 3422855203)) (lf 35738356244511) (lf 6241820701) (lf 3350935)) (node (lf 89464347826477860678582280) (lf 55530505150531) (lf 130307766132901) (lf 3359035)))) (node (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 1630279) (lf 131407143297191)) (node (node (lf 86871620378770) (lf 3219847) (lf 86871620378770) (lf 86871620378770)) (lf 3691405347) (lf 14027432139) (lf 7315693613)) (node (node (lf 14832345237) (lf 125356540198966) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 14832804037) (lf 203417570787378)) (node (node (lf 125905424130211) (lf 139653278580836) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117047) (lf 140202833862875) (lf 3227925))) (node (node (node (lf 647199) (lf 3539285) (lf 647199) (lf 647199)) (lf 11611234469) (lf 48933703852101) (lf 62129453998121)) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (lf 103366241058964) (lf 7449731147) (lf 62129856929871)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 4362575931) (lf 1008925627771322520) (lf 208914457788476)) (node (lf 56628540153895) (lf 35738356260897) (lf 12986944728738600452128) (lf 3227941))) (node (node (node (lf 10403111059) (lf 3228003) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 119310502109321) (lf 16175145161)) (node (node (lf 87421711769747) (lf 102265856147496) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813353) (lf 53331750412361) (lf 132507192090799)) (node (node (lf 88521357631641) (lf 128656283091016) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 53332555817045) (lf 1974497)) (node (lf 819750800968704162) (lf 6644342851) (lf 7181459523) (lf 3211569))) (node (node (node (lf 99516339626131) (lf 3309935) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 6241361947) (lf 116560312827956) (lf 6241361947) (lf 6241361947)) (lf 12953526455) (lf 1080987069898653896) (lf 62129856946257)) (node (node (lf 11208532131) (lf 1966192) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 123709890928845) (lf 3547567)) (node (lf 8560118009301034123428) (lf 55531042054213) (lf 129757943210148) (lf 3522875)))) (node (node (node (node (lf 11275534473) (lf 3457353) (lf 11275534473) (lf 11275534473)) (lf 1053944579064430763) (lf 1468229558850871362) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 14027432133) (lf 132507057873069)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 1777753) (lf 1684415537855905846)) (node (node (lf 99517413531813) (lf 131957099724906) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 1008928926708908190) (lf 3424537))) (node (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 99135754527527676485877768) (lf 128108608659625)) (node (node (lf 7969714099905612644488) (lf 109961363914776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855638) (lf 14027448523) (lf 62129856897071)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 52232909840411) (lf 1720444884563640414)) (node (lf 10847144907794660253730) (lf 11806208975238779502624) (lf 15101321377) (lf 3227943))) (node (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 120407060603027) (lf 1376296) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 62127843418185) (lf 131407411994831)) (node (node (lf 123705863938201) (lf 119860995244116) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 6241869901) (lf 3162371)) (node (lf 1384489) (lf 13624713411) (lf 59930162520133) (lf 3424565))) (node (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 4093878293) (lf 125356405981236) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 1794243) (lf 13577312605488510992432)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 995415378645057692) (lf 3195149)) (node (lf 8560118009301034107016) (lf 112713432342723) (lf 61029942616163) (lf 3309887))))) (node (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 125908377215173) (lf 108203214782563847118798886)) (node (node (lf 954862087519248530) (lf 3391859) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080969475564880044) (lf 5167996997) (lf 7315742765)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 12953526441) (lf 1531274456747122756) (lf 132507192107217)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 96114251527134608856825886) (lf 53332690034719) (lf 3162383))) (node (node (node (lf 630829) (lf 3178833) (lf 630829) (lf 630829)) (lf 3288703013) (lf 113263121064130) (lf 57731273498665)) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363464596172608667668) (lf 15906611405) (lf 1080994218402152652)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (lf 104466222637226) (lf 1549287205720621080) (lf 15571026104)) (node (lf 1026915284316102818) (lf 9371810785588751548590) (lf 53332690018385) (lf 3277083))) (node (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 14966972619) (lf 61030076833839)) (node (node (lf 35736342749209) (lf 139650862661696) (lf 35736342749209) (lf 35736342749209)) (lf 4362575917) (lf 14832853195) (lf 17114718431)) (node (lf 100617059377319) (lf 12953559225) (lf 6913040483) (lf 3162411))) (node (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 58829979623499) (lf 13355938164705535475786)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511056563710617518104) (lf 123709085573325) (lf 140203773452463)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 6510321741) (lf 3260675)) (node (lf 89464347826477860678582308) (lf 1613893) (lf 13134568224772871192612) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 1026937276696404162) (lf 108203214782563297027211302)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 6241755205) (lf 7584194637)) (node (node (lf 12684894365) (lf 1490998) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 12544200349672429617172) (lf 974947)) (node (node (lf 10773348923201055662114) (lf 126459138850916) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200686117051) (lf 69825364451359) (lf 3293455))) (node (node (node (lf 1679533) (lf 3424597) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 44535120453701) (lf 62129454227529)) (node (node (lf 119307280507017) (lf 3506559) (lf 119307280507017) (lf 119307280507017)) (lf 103366442524836) (lf 7449747535) (lf 1957999)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 15101272265) (lf 25502122044)) (node (lf 30239321546787) (lf 9371806279240076607646) (lf 53332287299617) (lf 3277089))) (node (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 119311039013061) (lf 15638241481)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 104465886920854) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 14698504347) (lf 2089201)) (node (lf 127005338427555) (lf 7121298999747529801888) (lf 7181492323) (lf 3309867))) (node (node (node (lf 10182981046451145187346) (lf 3309933) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 131407546245291)) (node (node (lf 2214830107) (lf 102266661453876) (lf 2214830107) (lf 2214830107)) (lf 12416639157) (lf 1080978823360118984) (lf 9372026984762365821102)) (node (node (lf 3422871587) (lf 1867876) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 105180088500219139439820828) (lf 3449251)) (node (lf 89464347826477860678565896) (lf 55531042021443) (lf 128108474179749) (lf 3391803)))) (node (node (node (node (lf 40134926082057) (lf 3227975) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 56629748359235) (lf 130857454854342)) (node (node (lf 100065759912082) (lf 3375485) (lf 100065759912082) (lf 100065759912082)) (lf 3691405331) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 14832607389) (lf 126456051843126) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 14295802005) (lf 8523800679)) (node (node (lf 99517413499043) (lf 128658296356966) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 123710025195679) (lf 3277077))) (node (node (node (lf 647215) (lf 3277145) (lf 647215) (lf 647215)) (lf 12684992683) (lf 57729796874309) (lf 132506789404901)) (node (node (lf 119307280490633) (lf 100065759117336) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 6375989319) (lf 62129856929839)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 1794139) (lf 2089087)) (node (lf 56628003266595) (lf 35738356228129) (lf 12986944728738332016672) (lf 3309861))) (node (node (node (lf 1237139) (lf 3375461) (lf 1237139) (lf 1237139)) (lf 4228243495) (lf 128106595131529) (lf 16175145129)) (node (node (lf 102815008792731) (lf 105564391079976) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 62127843434569) (lf 132507192058063)) (node (node (lf 123705863954589) (lf 131954818023496) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 6510321755) (lf 1974465)) (node (lf 1035923583082487970) (lf 5033746499) (lf 7181459491) (lf 3277107))) (node (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 2214830101) (lf 1474612) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 1794261) (lf 62129856913489)) (node (node (lf 11476967587) (lf 2080894) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 123709890928797) (lf 3383707)) (node (lf 8560081976655523119240) (lf 55531042086981) (lf 127558718357668) (lf 3277117)))) (node (node (node (node (lf 13423018121) (lf 3490121) (lf 13423018121) (lf 13423018121)) (lf 1417261) (lf 113812943986883) (lf 130857387475110)) (node (node (lf 48929945346069) (lf 3473789) (lf 48929945346069) (lf 48929945346069)) (lf 11363464596172608782372) (lf 14832771277) (lf 130307900350669)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 53332287332425) (lf 1908953)) (node (node (lf 125905692598437) (lf 139653681234026) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 1144037465621381278) (lf 3490073))) (node (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 99135754527527676485861384) (lf 16175145191)) (node (node (lf 7969822190145161576596) (lf 116558433779736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104703966975552176150) (lf 14027448519) (lf 69826572574799)) (node (node (lf 14966579351) (lf 125357211287616) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 1558297154291458122) (lf 1720444884563640382)) (node (lf 10847144912193109418018) (lf 11806208975238511067168) (lf 123709890961569) (lf 3408169))) (node (node (node (lf 46730922074131) (lf 3359079) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 8560262142083443769480) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 119858042454056) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 62128917192781) (lf 131407411994799)) (node (node (lf 864779649745649816) (lf 123159530176596) (lf 864779649745649816) (lf 864779649745649816)) (lf 864795044787683500) (lf 6241869853) (lf 3187075)) (node (lf 26940786663461) (lf 1614019) (lf 59930162520101) (lf 3473717))) (node (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 129207314768067) (lf 7584194667)) (node (node (lf 6241361941) (lf 126455917625396) (lf 6241361941) (lf 6241361941)) (lf 12953526453) (lf 1794195) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 128657491050586) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 1008927826794610844) (lf 3244301)) (node (lf 1400875) (lf 125907571876035) (lf 61029808365607) (lf 3350935))))) (node (node (node (node (node (lf 548899) (lf 3506497) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 125908377247941) (lf 108202919607636519910162470)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 1080969475564863656) (lf 7315497035) (lf 7584194661)) (node (node (lf 12684861595) (lf 105565330604086) (lf 12684861595) (lf 12684861595)) (lf 12953526425) (lf 1531274456747122708) (lf 16175194345)) (node (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 69825498701903) (lf 3211535))) (node (node (node (lf 147339658756124) (lf 3342673) (lf 147339658756124) (lf 147339658756124)) (lf 4094042157) (lf 126457260597442) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 3408255) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 8707854109071898132676) (lf 1080994218402152620)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 15101272277) (lf 7315628093)) (node (lf 1026919682631049378) (lf 9371810785588751548574) (lf 53332690018337) (lf 3490077))) (node (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 119311039013063) (lf 16175145189)) (node (node (lf 50029725442067) (lf 126454038577176) (lf 50029725442067) (lf 50029725442067)) (lf 104465954168982) (lf 16040714443) (lf 69826438324303)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 4362575901) (lf 14832853147) (lf 17114718399)) (node (lf 127005338443943) (lf 12953559217) (lf 7181475939) (lf 3195179))) (node (node (node (lf 46732801155093) (lf 3391851) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 58829979639883) (lf 13355938164705535475754)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 123709085573321) (lf 9372026984762366017742)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 6510321693) (lf 3293443)) (node (lf 89464347790445215167578120) (lf 46734143692867) (lf 13134568226422339960868) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 1026937276964839618) (lf 131407277777063)) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 7315497029) (lf 7584194605)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 14564368581) (lf 974899)) (node (node (lf 10773348927599370608674) (lf 128658162139236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115691372719) (lf 12913153249393756454942) (lf 3326223))) (node (node (node (lf 13691617436) (lf 3473749) (lf 13691617436) (lf 13691617436)) (lf 7315365933) (lf 48933166964805) (lf 62129454227497)) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 5302214727) (lf 62129856929895)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 15101272217) (lf 208914457788476)) (node (lf 56627600613411) (lf 1581121) (lf 12986944728738600517712) (lf 3178789))) (node (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 128107132035269) (lf 15638241449)) (node (node (lf 10404224882845128286226) (lf 98967321215016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 53330676293657) (lf 125357748158536) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 999920078253801626) (lf 2089185)) (node (lf 127005875298467) (lf 4765294659) (lf 6913024067) (lf 3457327))) (node (node (node (lf 10182981059645553156114) (lf 3342701) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1450033) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 1946378261) (lf 105565196386356) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 1080987069898670284) (lf 9372026984762097385646)) (node (node (lf 3422904355) (lf 1884262) (lf 3422904355) (lf 3422904355)) (lf 35738356211759) (lf 123709890977997) (lf 3482023)) (node (lf 101716168335525) (lf 46734412161093) (lf 130307497435301) (lf 3440955)))) (node (node (node (node (lf 145140366901257) (lf 3342663) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 56630151028807) (lf 130857454854310)) (node (node (lf 100066162565266) (lf 3391869) (lf 100066162565266) (lf 100066162565266)) (lf 92484965266054652776169490) (lf 14832738507) (lf 132507057873125)) (node (node (lf 8117414157133615939732) (lf 128655075131446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 119311307415701) (lf 8523800631)) (node (node (lf 125905692565667) (lf 131956831289446) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 140202699612367) (lf 3211543))) (node (node (node (lf 148439304618014) (lf 3359067) (lf 148439304618014) (lf 148439304618014)) (lf 15906218155) (lf 44535120437257) (lf 15638257893)) (node (node (lf 101715631349897) (lf 102264782405656) (lf 101715631349897) (lf 101715631349897)) (lf 65425170161703) (lf 7449731143) (lf 69826572574823)) (node (node (lf 12819095707) (lf 1572928) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 52233044189259) (lf 69826975227999)) (node (lf 56628540137507) (lf 11806208975238779568176) (lf 12986944727638820388896) (lf 3326245))) (node (node (node (lf 1269907) (lf 3391845) (lf 1269907) (lf 1269907)) (lf 7449600047) (lf 8560262142083443769540) (lf 15638012073)) (node (node (lf 120407194837147) (lf 109962437656616) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 123705863954585) (lf 139651399532616) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 53332555816989) (lf 1843393)) (node (lf 1035927981531660455) (lf 6644392003) (lf 106993846205060452603936802) (lf 3375413))) (node (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 4093911069) (lf 119858847760436) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 1745091) (lf 62129856716849)) (node (node (lf 11476983971) (lf 123159932829786) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 1008927827197329612) (lf 3227913)) (node (lf 8560118005452542083208) (lf 11953868503918762827842) (lf 129757741613220) (lf 3309885)))) (node (node (node (node (lf 13423149193) (lf 3162443) (lf 13423149193) (lf 13423149193)) (lf 3288703019) (lf 127007083520195) (lf 1908841)) (node (node (lf 18143619768329) (lf 3506557) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782356) (lf 15906513101) (lf 130307900350637)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 53332287332377) (lf 1908921)) (node (node (lf 125906229469349) (lf 139654083887216) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833775) (lf 1144036915530023070) (lf 3162395))) (node (node (node (lf 13825851550) (lf 3277149) (lf 13825851550) (lf 13825851550)) (lf 12684992677) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 7969822186296669536392) (lf 1245208) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93696104730989123407757334) (lf 14966989007) (lf 69826572574767)) (node (node (lf 14966841503) (lf 126456722931776) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 1558297154291458074) (lf 1720444884563509310)) (node (lf 96218610196643) (lf 11806208974138999439392) (lf 15101305041) (lf 3424553))) (node (node (node (lf 46731190509587) (lf 3408231) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 1008911880453079196) (lf 125358553464916) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 864795044787683484) (lf 53332555767885) (lf 3195139)) (node (lf 31339370061863) (lf 13624729795) (lf 13134568226422340206660) (lf 3506485))) (node (node (node (lf 810733705035423890) (lf 3482023) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124826914795126824) (lf 981897982156300482) (lf 7315742821)) (node (node (lf 6241624093) (lf 128654940913716) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 119860996096146) (lf 13577312605488242360368)) (node (node (lf 55528088969251) (lf 131956025983066) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 1826911) (lf 3260685)) (node (lf 32438613270563) (lf 125907840311491) (lf 65428391780423) (lf 3375425))))) (node (node (node (node (node (lf 141841429446674) (lf 3522881) (lf 141841429446674) (lf 141841429446674)) (lf 10994736874783114616866) (lf 954875284611965122) (lf 108203214755541699262988326)) (node (node (lf 1252017190694215698) (lf 3506547) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3691421747) (lf 5436448837) (lf 62129722662989)) (node (node (lf 14832345243) (lf 109963377180726) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 1531272257522401300) (lf 16175194321)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 69825498701855) (lf 3244303))) (node (node (node (lf 1417373) (lf 3375445) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 126457663250626) (lf 62129454243881)) (node (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 5436465223) (lf 1080994218401956012)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 14564368585) (lf 25502253148)) (node (lf 1026919682631073957) (lf 9371810785588751483038) (lf 53332689952801) (lf 3178785))) (node (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 50031738724379) (lf 128653061865496) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 14966972615) (lf 69826438291535)) (node (node (lf 53330676293663) (lf 1638472) (lf 53330676293663) (lf 53330676293663)) (lf 4094074925) (lf 14967070923) (lf 17114587327)) (node (lf 127005875314855) (lf 12953559201) (lf 6778806339) (lf 3244331))) (node (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 58829979607107) (lf 13355938164705535279146)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 123709085556937) (lf 9372026984762366017710)) (node (node (lf 2885984291) (lf 1785946) (lf 2885984291) (lf 2885984291)) (lf 35738356244527) (lf 6241820749) (lf 3326211)) (node (lf 89464347826474012186542088) (lf 46734412128323) (lf 130307766132933) (lf 3178809)))) (node (node (node (node (lf 13020446866) (lf 3342661) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 1026937276964864197) (lf 128108608413863)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 7315628109) (lf 7315693645)) (node (node (lf 12684861589) (lf 123157516910646) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 14564368533) (lf 811059)) (node (node (lf 99517145063587) (lf 131956697071716) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372703) (lf 123710025195727) (lf 3178773))) (node (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (lf 11879686315) (lf 48933703852103) (lf 57731139051561)) (node (node (lf 101715631349909) (lf 92369177608216) (lf 101715631349909) (lf 101715631349909)) (lf 101167217803412) (lf 6375989323) (lf 69826572574827)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 14564270233) (lf 208914457788476)) (node (lf 56628003282983) (lf 35738356260921) (lf 12986944728738600517664) (lf 3195173))) (node (node (node (lf 1220755) (lf 3539297) (lf 1220755) (lf 1220755)) (lf 4228243499) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 1712209) (lf 132507192090831)) (node (node (lf 10625612834976808796184) (lf 126457259802696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187757) (lf 1810525) (lf 2089153)) (node (lf 127005875364007) (lf 5033730115) (lf 6913024035) (lf 3178801))) (node (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 129206509478091) (lf 130857723322570)) (node (node (lf 4093878299) (lf 109963242962996) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 1080987069898670280) (lf 1974385)) (node (node (lf 6644129827) (lf 1917034) (lf 6644129827) (lf 6644129827)) (lf 35738356211743) (lf 123709890977949) (lf 3514795)) (node (lf 101716168319113) (lf 55530505183301) (lf 129757943210180) (lf 3506491)))) (node (node (node (node (lf 110512261243017) (lf 3424585) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 1468216364308684866) (lf 127558852591782)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 15906480331) (lf 132507057873101)) (node (node (lf 1302559) (lf 131953610063926) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 990910679573102740) (lf 7986798647)) (node (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866551) (lf 140202699612319) (lf 3227927))) (node (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 99135754527523827993837576) (lf 128108608659657)) (node (node (lf 6789122479188201341064) (lf 105563317338136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407855654) (lf 7449862223) (lf 62129856897103)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 52233044189211) (lf 69826438225983)) (node (lf 10846928735012546469922) (lf 11806208975238779568160) (lf 15101321437) (lf 3162407))) (node (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 91277957943850287122169894) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 106113677893785) (lf 1736788) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 6241869909) (lf 139654084690112)) (node (lf 1035927981531652258) (lf 13356277955) (lf 1876069) (lf 3391797))) (node (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 129206509461699) (lf 1941613)) (node (node (lf 6241394717) (lf 123157382692916) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 1745043) (lf 13577312605488510992464)) (node (node (lf 93469629776035) (lf 125358956118106) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 1008927827197329564) (lf 3178765)) (node (lf 8560118009301034123400) (lf 11953940561512800755778) (lf 1892455) (lf 3277119)))) (node (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (lf 3020251173) (lf 127007486189767) (lf 62129454243941)) (node (node (lf 48930482233365) (lf 3539325) (lf 48930482233365) (lf 48930482233365)) (lf 11363446580124630417428) (lf 14832738501) (lf 132507057823949)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 48933972287513) (lf 1777849)) (node (lf 125906229502117) (lf 140200551833759) (lf 1843297) (lf 3195163))) (node (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 119310502125765) (lf 15638257865)) (node (node (lf 7969822190145161576584) (lf 119856968712216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104730988573316399126) (lf 16040730831) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 128655746220096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 1558296054712582170) (lf 1720444884026638398)) (node (lf 100616656707747) (lf 12953575613) (lf 15101206689) (lf 3457321))) (node (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 1663051) (lf 61030076801099)) (node (node (lf 120409073901723) (lf 125355600674856) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 12396644407632502292552) (lf 140203773485231)) (node (node (lf 1008911880453079192) (lf 126458065109076) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 864795044787617948) (lf 6510321749) (lf 3219847)) (node (lf 31339370061861) (lf 1630403) (lf 13134568226422340206628) (lf 3359031))) (node (node (node (lf 954848893111279762) (lf 3506545) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446912544936) (lf 1053955576194228418) (lf 59930565189709)) (node (node (lf 85837127663781805736280084) (lf 131953475846196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622761) (lf 1744981) (lf 13577312604388730732592)) (node (node (lf 55528894275619) (lf 139652607492186) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672799) (lf 53332690034767) (lf 3293453)) (node (lf 32438747488291) (lf 125908377182403) (lf 61029808136231) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d5e026810301052d560ba832296a7154c3934b518e2e06d42e786028fef139c2e043838d6e1ae401a87f707052d3e35f8738969b084c1914b4b8cf62582566c19d0f19216e566885a96931be45a3c729168b285c43b4a41880217ba352c32b064604144e446a18d422902351c6a300561a925a1c5c30e261ad43014b41838e0b0a59fc62d154d2cf6147837706292cee4d9873b16730dac4824b3792161c544b94b35839a0b2a1d2c41f0c2d0e8e1d2803707452cce44c88470aca1cac07a85ae9663108c25d84c90e112cbe1318216965b137435686250cf61bda595c2af0556043c03f4b29871e02341624b2792560cc449f4b2585aa2c8e1478365056d216628d88589107220c3884b21832217c258fc51b15492c76144828712052c5e0c28b1715752c6e2a683e108fd2c662e185c513251e0e4478782962f282414d4b1587b211fa528c60114a21772589c28905352c4633e8726961f09e437f4b0d8c3e1772585c2a90be52c2634283f1160f1c9c582ca390a0520ae446882a960718ac39389a70bbd215e44688568f3322343cc4afb95f622a2580c3090e452bfe13c83ba95fb19143914a378d0a28dc5688726902f223440b4afb90c2180257cc5c30d0a26fa44ac89711292bde0a685b495eb2aa439c4af383821852578c6ab0e752bbe31a8614912b22543934aed86821caa575c8a90dfa2ba643e887a95cf067431c85f295cb0dac39d4ae38cf22b8a27ec009001a13f2571c5c50bbd1e1e3c3803495c328a42d7484b909a212a56fc67b0e4d2b763ff83b695b727843324ad982f2177a56bc32d0e552b5619b872a95a71ad439c4ad193f2224a567c70f0c0522864508acd914621d2565c07901812b2652b872a958f295c39c4ac58b5e2b0e3958ac1942e211255fc72305e21d5a55ec28705351dbe3b7884a957706144fa4ab983b61be24ffc9ff00692ade28e8ab5829a16ba559c065053d2ac60d88602955f146c26e85ac955b0adc555c8a70fc722343f14aa9914e217e446885e90ff061414d8a0913ed1dbe54b876f10fd07a613c81e8954f09e437c4aa587e2140a53fc2f314fd2a8e3578738954313ec0714a9f839a186a523c1cd0c2d201e0a68a468ee31dc44034a9d8d7e18024d3c9a710ad2a6e17582aa9533137437b4a9789ba1bfa54ac6bf0c052a4e1b282b8952319f4394467f8b8a19fc1f985dc951f0cb4155475d91221d724e1c9c300692a36114822307792a2e030829c95130cbc1db47778eee0092543c0650a0926fe1f885dc8eb71d6c4df4a85913a20bc282487180ca0a7242cc5dd10b2140a364c0350d921e2c41f88709507119c23189ba95030dac39f481d911e20721aec3d9092610321adc35d004e0d6a3b9c72b11261dcc45089b294ff071c0fb4a7d893a12642f74a7b8daa072c30a4a7985da0b0a53bc49f080d29d64a3852b12d129ce24f840c94db29b453988d50c5a2532539c6310c56237a538c96b0c3e25b2536ca6d131d29be16f8013014529b64a9862f11c91cbe3978a6b912622063b988810e2129a620f861294cf1b8401e4a6580ee15cc28b481990fa2062531c6770bdd298611e802c94bf0dc439d4a5d8352079252dc1a9058d29663938a57940e224a52ac71514a70dc439e41eb84f207aa528c9f910a5293e01a83810fef1e2443787f6949b06a43044a4b89c61292511c4a914451e361a682aa8ed300d43b4878c94930cdc18a4a4789ba16ca414c829112e2112522c7130d8e1ce2521c2eb0e45290634f802c8f7b22343de4a3f94761caa51ec4030bdd28ee4d387d89473269c4154a378d6a28d62e186009467170c3034a31870a0b12517c1c70c2928b61cb832494571ce4514ca071085289e132803c944b1f5c3ff4a2389561ce23ebc8970fad215644b88548f3721343cd4a21880617ca305c6bf0c151f7e3ef88a30ff91e76447879c943f19545054a1d8e7a12dc39d479f91221e7a50dc4050059286617582c48f7f0cc4395476d8eda1efa50bc8971129285617282c4905f1dbc4174a138a0e216642c887d1059284614f8a0f905e21343ee4a0d912e20a2505c2ff0e4528264e987da940f228c4504a058aa61caa3dcc88b0f71280e18987e98ee61fa2500c7c110371dbc40d49ff8f0e204e445881293fb0bac16347c98f4621bc3e449fb85120cdc14d49f99146216a4fbc3f10bc127d62e185de86af0d5c016476b850e228445387730ed61f543fe87e3053a0edc04c82b8840b091410249f3879e120c23483f7103a223c40549f18be617c425086a1005927be2f985f10942101a4f6c4c913bd27ae37184c9007927a6109867493cf171433c866493cb0704320861693c7171433e866293c3224c431c8a310c5277e134803c93bb1ab44c149db87360e6401e49d99182019447b486190fa21824d5c9ab000d275e02b850493ab058409f49d38eda21624e8c1b1056d273e2fa85ef0c9a06824dcc007030e26e24e6c4fb139713e400749c98ce219d412089c7892e00b24e2c6df0dba00f24e1c7850ebf00943af877893831ab430149bf8eb2001a4dec05f00ce26ee00389b9804a1d644478776936f228c3ef49b5869a0c924d9c71506ee1cea4d8c685135f0d0439449ad87e2252a4d5c0350eba22443c249a98f0a00d24d3c76b113126961ec866e9347071c30b49a1831e0aba4cfc1030059) (ReplayFast.packedGroup 6 0x33c02f82a0989b0a2419b8c4f143a229c45287d9142e1f346158c3115aa0c542b38c4d0f3a1dda627c289066e1df43c187a3189e2b5439485670ad21ddc501cc310442280c3ea4c4f8512226444987d90fd20c54626c28918560a7402f80ce9897017c2824c438b0a310a1f3c78307ce26a2537c8ff0d6a23ea420c8fd0d5e23fa1f3c77707ce1d723eec5c90b8e1d723cdc6bf130916363b488410b1916a63ee879b105e1f6c40c80650a3a004c1f88aa514de16a421d4c4987c617ca623c175042928961978a24988b250c1b2891887cf0f9c2814c43944616b2620c3f10bc930fe4b886af12dd30f635a893c8f93033c3e48206987724ec60986450d6a250261cc98f0d5e263261bc93f0d5e250261ac5c512dd30ce18282f1116530c61998181162530be37c86f704de2ed2512c06516f6289414e4c2d865e051c1db4c2b85120cd4033829c98531e7c3e282070632010c0674c278c6617c2343c68709b61bda612c14f0b61308e0c285e497d722b43b888a50f9a229c3ec828906d60cbc5f54c1b98360c52610c5cd0b9e26aa60fc6cd0c25307635789b298371e2c456455d8ac215743af4c1987a20fda60bc3f1182b20ac2814a1180ca28445434c13927618d449e4c1189ba14842d64a878a3a2a1a20cc3cd0831303e26e86af0ded10b6216842b0b59135e26b85ac981b17cc2f7823f0341302e13c83b4981309e44264c0783622a52602c93105e2241a601c99909ba2542600c46b103a1dda5ffc84b0b592ff61b5893497f71ad45158aae97f30f8c0bc85f297ef0744006817113dd2fd63b888ac97e719142f84bf184f20b6c1da4bef8c6a192c4a74bed85a227425f5c29d062a2dec1db80eb00860464067806b0f221e825f4c37705712f9e452873897cb13242114be38c6a184a5f0c279152d2f7e13786fc97bb0dec1bc89c297b7032c4dd4bd98f221dea41dc27910752f5e1fb8007101d2f565c58bd38fd622925e8c14f0ece1eaa5e7c00710292f361f98502979725bc36b896c978b171c5e24bc98f4e053a5e3c5510b5a16bc511877d0f56053c07580f30a7a14144158838978b17244d54bc38fe211aa186c30d0a7922161978884978325cc4b48bbf8b02259a5dec28f056d2e3e59c8b8e977712f4263845a97730d9419883b4976f084c3524bb589b613544e14bb392de25c44b686ad0cc9112e225844f0e112ec603d835905592ebe48a867d12212eb64c4855312fd2eae131826702ed2ea60e5861a974f084c34c8670974b1a643374ba38cea214410a4ba19192231459688b8973f05342d84b9d898e109a54ac5cb0e262a525cdc9850aa625ea5cccb8f16722e2c3898912972f0dac1bb890496731cf45c58b3897232e444cd867d13212e565c58917154624525c9c6ad0cc52e464cd8b8d13212e3e48d8a5512052e362e285dc96fb2df44cc867d131d2e2e38a83770e792e2626586ed006e166a5c3c13b01212e1609d809493bb27744c24b839706233c16b88ae97070b8416a88b296fb19ec342898c9653228c59486851302154c4bb4b63922222344744b4392ce2c5e2a98968906b20d458b87269653228c58bc729066e23dc2a988f491472b5439388978d0a23e2448c3370d0a223451d8728911f19bc42886a8907f05cc41f488d830a27ea445c2af055a08f40d14835906a1c9a444c527110f18fc39148858512220e16d8185053521f61b282d5076921be29388698c961c8a428c66f046a19d241dc717107521360a682e1077920fe11881a090770a3c1b282d503620adc41bc7df076920d649285531245207e1438b7c8ff7188c58b460b8e26182a012c7fb0049001e3fd80068f6b1fec3da4035907e00d23b2c83f0ec91df6437877c8ecf21bc3b3476390de1d8a2eac88b0ba91d8644587608f63222c3d8479791161e5a3c8c88b0f211dd644587749013224443447f19122207a3e2c8910f891ebe44887ae8e33223c38c47c3911e1f0a3dbc88f0f6d1e0644687808fd7225c44147d3912e20da3e6c8970fd51e9645188348f1720243f840ff909a03fa3c4c84d1075095e43e82568e33222438c4711910e1c423c0c8850e21175642885d4852b1f4c14a42578f9a095a07fc7a501fd00d63c580348efb1e2401a40258f0200923bdc77b00491d9e3be8024800f1d9c00347658eca001a3b1c763000d1d863b08006946f187c51b476b85a61daa1c1c6b5070521fe317887e96071a145814a518b86294257cc62515f12b3638a8b628c17172c3054abb8c3e2d0a1d2c63707490bbe1778b288f1b188c55d42f785f61e3210ec2f71599081610e8204962b124c58a4b818c9a1c8a5bfc18f0332085a3acc5c30b9a173c003818b0eb2223c3d64b7d8e1e0a440c485de96f7053416e83b696f3044c2bd8b7780560d825bac8a10e752dce23c866e96e310ac37b4b6f88f21b643374b6588f21332433c87d10cd21960d484110c2d1f6644687d88f0b225c432477996ce1b1401a878511221de45b286830d0200925b6c69b0cde124c2f74b6b826e0c9234cc6970d3200b23c1c78300692da624985f496cf15941a4872a96cb1ca43938349068e158c0124b6386fe2d862c3873c96bf01841a4829c96bb05cc191477f804a20fc3bf40dd81ba003a5adc67b0e512d662a9895890f721ec43e8848968f2d1c37b475d8eba001a406c8911019)) (q (ReplayFast.packedGroup 6 0x7864d486af1515077e50b87e0802b236419b82890fde00543d389570abe2b5444987e9140e0c5439e8a1d0e76049414488930fd20c4c12880350efa1f2c3d1866083bb17c42fa864b080d06ee51d8ad4802b0dac00a893480470b7c438401586ee1d4c00a8023186617544ab858112e20a2419b8ad511321f6444987e91136219c574882b0e6e16141bc837b18d21e1c3cf81bb03ba017c03380cf0632077c346827503fa1bec3b085a30f020f4428141df85122b5444987e9066e0dec033858518d21e7c2c0805f019e0c6444c889b10ce11840b7878083bb0a840f081df030a141428c85a30a361bf43d541bb85120cdc2c089fb053a30c4615817b00be11820a7ca3b0539008e14482df18c2160419b802315aa226444d88930fb2219c3f489fb053a30c4419402385120b7c63087370b0a158c2af85a1066a258a00ac377066e120461981dd002a154c4498a070e720a2444c889d10961e943f4836b06f20dec0a78bc70a32146c2aa83110f0214ec2ae888d07aa197c0118bc318d1053e39c87d906d60de41bd896315461aec291401583ba22744258893140e1ce43f488990fb21ef41b5837906ee0dec19b8289029e007c0118181066617545e4895700be146c3d48c690ed21e1c090879f104a1dd43dc85b1019e005427083190d6a09d437981fd037607923d4c6bb12e117562af8956829f077444e884b1126281c39c8289066e22643ec882b0baa255c0a7802100ce0a840c287a9140631a462185191119280e415880d0f02306428447a98a3614120a7c73905120cdc3ec836b06f20dec5018bdd0a3215740c282a100be1e043ee87a918d2053c25585b097bb315c09085ae8abb22342ae87aa9407146c26b8c5a8bab15942ea488d8d761eae4c7886912a517562b1855f17ba1aec4b141dd86d60de41bd833715aa2d9c39485630abe154c4b1868d0d0a2ed45ee876712ba1aec3d58739114e22a4455885f0baa2ba44258c710a321f6c39188690dfa18d44a281dd12be1054304448186f20ddc1bd833705120b7c6308a031132224c44e87d90fd21e94503884b111a27ec14e8c310e7205ec032890912c625741788aa30d761ad46348bdd12be30a42ac863509022bee28c872294070a2416f8c6106f20cdc56a87290ac6157c2a989630cf61a345ee877f0d761f2c39c88a7114a1f643e689fb14062ffa3f7c7ef180a2faa363c6c7082a2bec5224beb89fe2ff43d3873d17d613cc49b47ef8fde30162798bc097df09d434686f88fb71874391433598d22f7419a82750d1a1f6c57486fa906701640bd84608fdf13cc5f78a210e721aec39e837906f62a8c27987ef075a13fc19b8c051132224c44e87d90fd2212c5a185238efa31a441987c50a46324c0904c0586162b545b388350ac61a345ee4a218ea625c23f7c75305be32544488a210fde2fbe4528a1716862b523f7c2df11220a24630873d0e722a8c35d86b5191e2fbc1bc837b05120b7c6308c910fb230c45da87ef0aa62ca656a8ac10b5928861d6830b0e3a0bc451088a7114a1f6450b89fb106a2ca40bc86770be128865c5890d1222154c56a8899113a1f6442589fb182205e45108c04992b0a2416f8c6112fa154c3d38ad506f60ddc1bc88991126227448b87d90f4a281c42582f118621ce464789530a421202649c01f051203cc07582a117ff0c640bd82068a4716c42d784dd0a452fbe28c85210e462fbc4a647ef85be27ec0bd8c31066e0a2414e837906f631846348bb5066a30a42b18bff0fdd32461bc837b05120b7c630833711322b5439487830ac61a343bb4c8f8a4e22244348c8f11221ad44c54c8f866e0a244ca898f148a1fec634868f0d221d7a512c2dd1449323626e86b50ded30966458934910f14bc443455d93521df42ae87ab18490cd616f833518621d7a645c36b17e30cbc5f84c8986d61cf2643c1451385321625d84ec990707343bcc4f509ee003a199c28906661de2640c6950bdd31ee41f86728aab155463d4c7f86d631f61978b7a97d70b6c5f54c7b818e14f2612cbb5184931e60e7861a98ef07241614c758206013403e4c738f9a1ffa20cc0130872106421d4c71829e2ed42d94c6f891e1d7a545c7c5040d0cd61448335151528961448a2498db07ec3384c6b86721ca4110831297bf1af45ef4c6986f60de44d444b5944612d421c4be9851e2fa25e2c36b18cd0c4644c88930f4a14f429d80cb062212c45e2878098cf0cc40a683b696b3157c5ac4c658aa6259a5e4cc430b5e1e0c0798bc88903160462185ad13521d7c240853a8f4f154c2c08ad514ae1cf2090c14f0f061e9a023c121008e033a631c1b10c11280e0918c50907b0a2419b8ad50e52123c501856b01e203ec18a829d0fb21fb22b5c56b0ece20f2630cb6714762d7a501c2891405317e44e884b0b5d135e2b184d698bb269c3944c5b8ebe315c4d4477983020a822eac3370fb22c4c0bd888d05120a74618837906f62b545b387290ac631443b3877b0eee1e4c3e1878300d6000c3c08c5506321e2c4568739148a1de42ea446186f20dec14483370b0a1cdc3c389a90ec21d7c61484610d0217443314c598a5222f262bc5851886288c2b18bd10b65315632e820698a705ec4dd4c51851230c414e876700861e8c06746618512226444987d90f021fa418a831302de1984103801f0302) (ReplayFast.packedGroup 6 0x43c4394cf7855633d61a98355005933ce15782ab0be217cc08784a110e7090401647698ed221ca678c641141533be17f8301003133b63c488aa937f19e44df44d78946044c01641c5838a185207ac4d70b5a16bc26880f5138533ae39d8a1d023e092c4d4463d8c7a1aa2674c6150c2610740e6800e99cf00944368692970f014c5c34ce5850e0b3c15b4ce3829615842d74ce185860b1c09c809095c7117457184588103013c040483b919a23ec47488ff11da20ec47543d192da248438b83d099bf0abc0278b2a99bb09dc4e14cdb8226041c193438385a20e0a204c4a108113366249847c99af08e41414cd58d0a27d2669c231042920f6254883c99a30ab415882ff0345333e1a0873084f70fcc1f5827a8f4701943d141bb837627ea62bc6db18ad333609980908f4718bc1f88a130f45329619782890ff501861a48061054527de0e9826719491e8e0c287a30e1e27da665c26d0769296e0428a5a9993157c543465f8c82197a663c6dd0b2a1d2208fc11d023e1cf2662c037012120c63b88830998709940e94cc184f20d045a44cbf876a1ca465dca170ffd094e1298cba997b05ac0b2829a9977091c1da4cb985261faa4ddc041137532de1f289ba996b155c3954cb38aae1412658c279195f137437e433d867a0a6c656c223076932ae2af8ad4995308441954ca78ffe285c5764ca584be19c2651c2110ce9328613483a8993f08441cc832a993b0d041b88287059e229c45687d90fc61dc414d82b71937076c629c341076906060c08c5295130b3c1b28a88993319043914c9787d61d8264ac34100ca157c14e87d911322bb2649c263065532463428730853f019414f4c8f830a2c0a3d1c1850f45321e0a7872898e3074430d4c698b021cf429e836318c3030c1924c5b8ace1c9a3f9c7670fe60d2a501c065140530b61a6832286d30da46164b6186f62d8262bc2110ce131561b882b68bb3285c3938a0d0fd617642814c518c2e1b540e845a98b8e17243ad429f830a16a414f4c4f83ea07e412d82828f470fc43d1829e989b09e40f14c3b8d6a2d22619c71b0b8130c613c887c985306143168279137220041da4c1b818202f460cc12d02b92ffe41485ae97fb185430d8beb8c7e108a5eec6550e452f2609a83a0826304c40ae4bc78d3a1a6c0164bc386022dc603c82ac95c70f7c25d842695770f5c21349b7864a08cc1954383850e187c2e1878d0ff606c4429834113f226dc30182bb024f0adc093838295730cc441d4a8b833a17c2528c34105b606144dc4a378c5a171435785dd141f2cfc4e0c85510ed05261a2814907791f5615c87d506de1e0a4dcc8570fb2177c387829a8fa30bac4fe82c300960e5404844df872e0c8a1fac48307e9122634e869b05560abc087802c84f705fc4dc42258b920a2c3f540fd8d0a170c30f87130d6a09ec39d87390252283c112860114a228dc42e885f0916215450b887913ea1ca437b80fd04521ddc5118782844b1ad4389827b0e76283c39c861f0b861a14112887910ee215c50b89f50bba1c9c394848b01fa08a44e0448185d60b0a112c6b50e2609ec39c84b3044a1cec50781290c3e170c34286f70f061da44118815090217744e9889b0e4e12242d084de890312cc1e6841684f71ad430f85c30d0a229c45288a910ae217c50b8ae913ea177455d84810e4e1ca437c822902ca122c12380fd0ebe1dfc3e887b304f626bc0c442258d6a1c4c30f85c30d0a089439c88a71152215c5748b710bb9089611286b50e26187c2e1868510f221dc43a8857142e281c4fa85dd0e4e1ca439d822907de03f450789c18ebe2702112c6b50e26187c2e186850dee1be426c842b0bba214c4e98a0711361cec3938729141e270407e82250ebd283e35a861f0d0a094c1248abb10b61be2501c3370aae0a745078504938312cc41ec12913511f5615c82530575197e0e382f303e9016602c828d053916ce2e589c08ad7162452241e18d9a18520bdc03111b104960b3821f040d00c600a865f12e22f0c01882db15c500ce078856a8063078419b8289006205ec0f081250ffa1f542d98032824b2b542ab8a028067078456a85691122159c19b87290cee155c14489fb02f22a2c09283150f1622b439d8755127630ec2f84031806200cc2c48c4c83c30cdc144859f178e20f40bdc89911261f643f48a0713f630c4189831506f21cec0bd812503c120f655c883c978f162450e8a5710792f0e3aa8bfc8cbf25c432f8ae38eaa24d255cc58b0b120cdc1448ad5067214dc2ac855b062a1d7c3c589a9115a0de2545c337051231346288c1b06f1280e19b82890fd2281c18a8379143a0494627488d8d0a1bda438c8930f4a14ea417c78b113d1c46417871090670b7443845b386d616ca3d4c62d0f5120964d9890a8fdf1304211465f85b6197a3d5c75500291ea60c28ae28f47283c283477d8e722a8c35a89928eeb208c26f437986f21af439d46618b8a220232fc36b0b662fd439e45b3865e302a2d1c63b0e4515761708bc48833148420c452389ba148460884d70b661594643433986721a34394448195761a1455c89f4802b005447944618c6a17c21eac2e1029a0eea1e8c1b1177906b62e781ad0c050cd631b8a3c8667212c2d84015802a25ca188c041010d05be0b78c5483fb1f6414e41e58a5e21a200ac01512d1))) (q (q (ReplayFast.packedGroup 6 0x389c1478289121623cc175875112e21a144b581970bea144c1574e2792ce156c2ac88a50f9a285c4538313062a1e0463581fb019619743bd896f0ec219cc33885c70b9a13144b5896d19b2389631a85ee9c47285c3df4e218e66259c4b48bc10e7a229470fca1714092b8639984f312ce14642928c5912d22f040a6855315c21cf270ec67912dd386e13c83d49c33063c15547a78f4e384e3aa89688f4f13cc4b384f709ea003c2c0873d114a285c2a987a711e60bec70982ab032e25ac3a989711c2f1a143934e158c2a2f9430b4e13865a13cc5028966861f229c45287850f020c3c33243398f9a1e2c452889f06f21cf419c872b0b1615642ad89c2841f083c01e4e118c36185431b84229c1f01ec1584e0d86a20d3c0164e0b8c6e29a2704c9e90ce2090424b86a89c0f1714548867d15b538163708749098e186a656c385058508a61148cac83570b5414881ab18a91fce11687f29c070c8c192820b01b600b230cc41f0c3138060858b709a43171469041a5847a0692441c70d110537fe16e80589bfb067454585f3094221ca6fdc99d06e225026fcc23d1bef044c1af4df5978a37ce65d8d289be3157c5884def8c7e115c22a852f0031364e16386171b2618526f6c19d055d37ae5a286f69bd30e6419182630e912dae09e8b6a89a3105426884389bcf185c3098de584ce07426f1c5710ae600b26f0c6730cde098c10a4ddf84c208526eec2eb0559376e11f802c9bb313041ee847c9baf190430a4dd5801602426e9c6e30e91369e0998da69ba319ec47e4dcf8c6618526e6c5570e4d372e31b86149b93036c19447b78f6e1eb26e3c39f073a00f20dac1b1036a06226e2c34304ee0ed23b2c7650f650226044800e9b871c9c38a8ac69b831c9c52b8a549b7f03f447f4dbd95ca1f1652b8d288cff07040fa433b839e185207fcac7162101762af8b111136219c4f389e311261e94574889910ae227433e85c51a1a19fc2ef86f70df20fac0b3821f09aa09145da89a90f8a1fc43ae820508d2032c02e85550676169c07f4dbb8eaa23da6dccd291b6f295c6444db58d7e344a364ca070f4a1cf439c853b04aa12c43644db391d60a3c4744a93859e2a4a6d8ca6b0e4d0e0e496892711a224a41c1890296c72d8c4674daf859e0b6c467483b91da23ac198883a9b5b04e41d04dab804e15ea44bc89711fd36a64968685124d369e02880e29b4b23b447488b111d6368e16b836518cd368647f88f111f62be44774d9f9b3a257a586c5c31619367647d8983199223125accb5912b6155c4ba44478886111c2524d9b897212442764bff8a3a05345ff8a868387070c1614d9985e60cac0ba81d29b2f116422d84990819365633b866f16f9364e09c89ec9b2305e437347fb92d624d44b888d906821a1416d87fa9b1f099c01e4d8d920a32544594d11992a22f2687cb590e4d0e0e342838299ab1884687403183b200c264ec6211a210a7e16f829e946f19e451b417b8e6605ea54ec71519391b9e30f8cd48dcb1c4c54e45778dca00ec37345758aea00a42bb4d0f8b86343a68ac62b1a2930a616d8c2880631ccc0184d8b8d0a2d226adc62b1ab50a7e317829e82f70a5c0bd4a038512280a681c5c51a05315638a8c54994b0b6c6524c9585ba325254ec5cb153926fe2e289be99fb1afc67e4d898dae186a1fac3cf07e905be110816e988f097c6234cd382e6334a534ca69007933360288ccc9b0f0bd40f24d85865a015c1564a5b8012065c59541e78f321ef40508a5b03cd360e1a08abd859e2af26c0c1d10c2d35fe2c085530b5935f641f83229af70f8423e4d79872e0b0a03ec00900f935de5958d250012330a607c631181d35d619b8c869ae70194169829c9ae30cc46184d6f86820dc43b58a54948b161452242fd85fa0aba6b6c3370e5135ae1b88ce49ad318d43914d118b8634426b3cae9161d359665d8c309ac705cc0d1427d837e0b0a124c3b7077a092413e4d6187be109a6afc00902e22caa6aec2870575356e1f88d598abe34326abc3430e511da62e481650bbd1b2e3b486ca9aab2b2439d4d538abe1c9a6a8c0911985353e29485a29a9b170c3014d4b85ea02426a4c67d0b8a2a442ef832d02f20aaa6a3c1710345344e38a83710b86188c0d88d130c052dd63578b75167d35162a98a591a87160452a4d418a6a198a69fc341050e0a7269ec3451a7715a439543ed8ace0fb42814d3985ea1c8a66ec27119b934de34682770df134d61d48175065534ce03282a285db0bb45a04d31832e0ac2697c63103d7004c17081ea9a5b0f8c2f74d2b914e22944158a170a06298e39383e314c534a61988728896f0d0c1da44a9895212dc37b49a38c72268a693c27907793496157804b1655348e07083289a4319f42ef4d1f86820a72686c6851a192c1e33d8b069a3b32ec1db4d1b8abe2b7a4dfc62b137d3466596855f1a2f21dc50b8ade9a2b13741f886f713821772689caa90e7534462af8d0f87e234362ee89d311361c9a1c1c71707051d8e5aa81d0852b1d8c14a4d0b818202fc02580949a13116c55d845c9a0f0e1468381031369341e17282ac9a0b241419889028c7b18e431e4d038cf2198a680c903125e301c4954cff915a1dc41da4cc3858e330c1624cfd8e261cea67dc00b00fd31ce1b2828f10fa31cc1894cf9842619ca439c2af0556) (ReplayFast.packedGroup 6 0x1cf4453885716fa1772749ccf906c618742a680df063e00f45138269070e0e641c98177175239f40bc86550ca227e47398e931d2f237c4c5898d122233f45548c069d2717844298a071d2628dc4704e9381fa33f44cc4a37932a264c51b893c93f3239c4cb899b133a24645c881b110a627e42d9438d87563a4c325838c8fdf1fbc39d4e8f84d20984338438d87563a4c220800d07c610341ae8e9100523a3c0bc80090c3a00f407182690a9a19bc2be8e97175239f42cd86550ca21d541d18e7306c60e3474d873d114e229442b8a170bc2249c4c6893b131e0cc45ad4e9b91ce26444cb892f1336250c4ce82790d5a0cc46c54e998e261c544894e978012038c3a3854c9d2b1dc470d4e93801a102c20385eb09263a3e7478e91827a04d42a64e8f807a289c13081769d1b00544978e87924e24a407e892c9d03040c07143ab89e60eaa524c28914910eae0068e810bd60eac23681dc9d0702f405f8109010539fe2e586028c1f25842e5895e87573a042f5860f007600e400680091cfe0eac1d38e8303ba0bc4014802b01c615342be858f099619bc10c817703521934322861d1d0e0aac745ce7d1d1300544904e8786c60cb473e8e7912e61cf44528a1716b625ba742c22705ca0aaa741c5eb007600345b78637039a101c0bb802b043139fe74085eb0c1e00e400680091cfe038c01481dc9d03183c01c800d00120d8c1f1861d081a0d74205802901c639fc328863f0a9a15f42c784cb1cfa19bc7398b7d12e61cf445388a510ae285c2ee87271cd339a44ae4e7f8b2a1532307c4f30c1d39f673a89729cf7263435f898a8c1f183c00686510c8a102a70cc2ff1c3139c642b85dd12d539be17f82aa8c1f13cc3074e5b81fa25aa307ce5b001a0f8c737864b0bd6101c30780290926163c67c864b0c9a00740048e771ce214647324e79933a265419c89989cef399c7324ba19742231a737ce5b001a00241f1861d081a0d742058029093233e42278453088218fc32a8e6b0b1e39ba73ac71312d939be2be83631cca399c7368e71166e05e47374e73963226342e5898a9cdf2df44b9873d114e215c42f85e51cdd39c601d80391cda0ea45c282f7060a020c05e4e6f931a262c46f8c07122139b61c287569cd733e42bb84cc8c1f17ac72d800d080e183c2498cf90a9a15dc18f860d02ed39a62af89809cb700ec00683970b2a396c32585eb0c6a19340ea84f302ee101c18f84930a99396e279800d0b2a0d743a28e5a9ccf25a44ab851d117939964b4895712e225bc2af8b069cc7242c38b896c8c1f17ac0068407092612642a684cd063e109430781769cc326bc3938e5f926639762af89389cb713cc206840b093211042664e598932101a72bc4a30cdd1a6633886970d32395667a8dc89ca704e4099832a9ca309941d44e4f8266014404a4e4d8aae25e2361c0c1170200720d7c1af0d86180a725c02d044e0d5a33fc18f0cfd392636b87489c8f06444f74e458c7218525edc0c717b5390e13281d09c830fc45824e3f8e1606142ef4e3d8f5219e45074e3b99762fc271cc82f062938de2a88a869c6b0e7c01e4e338cf6321a30cc6e10c3138c61a083b69c5f0e1419249df899604f44ef4e2d871e0e3401e4e2b8daa00f2714c6a10e11389e13c8b489c3f0cc46338e1f0ffd388e088807e846f07dc0fa82370505388636e874899d700a408484eb0b8131be595807f15eb009c0d14ae1832e0aba510c1cf073a0b0a3dbc6e10dc600f2126c99711ce2404573899083730e5c3a4416582ca093410f81b88bf7096c140435780ea0ab219ec5570a7d089e1ac835683b70d0412983b505360cf40ed81b983721edc0c540fb86e21c542fd85cd01f503de1a088011132229c62983b7135e2bb41138ceb01ee31ba4ddc67510a2311a3d3c4fb001d188e17a82f30031102632a852705e61c8a07dc341059e0a1c39d88a7114a22b43ec87e3142e1dc415b82b915da26bc19e829d197a03ec24789ba861b0e746e94251832217ca110c4f309ee13d4007873304420d8c1b58377126a242c3aa82f105862f040d4817502e206fc0e681c911b225b4128830d067225bc3388673098a1d4c37643398d7e2bd454a430d8c3a188c2f8896a84a313dc27a800f04420ddc485836306d624d417882c3039a25b427987330eaa2f044b3867712d20dac49a855304a21ce44528a170fa60c3439642518d6a2882110c4f309ee13d400787a7126a0cc45708e2104421cec35582510ea225c435786b5067225bc4b6828f05120c5c48588f3039a0bac6708889178601e4204824109ae145a19cc67712ce1cf42c5873b0d5628741bc86af0d6a26a44b7896d062e25ac394833911320c543c080cb0fb90c5e34d863517c618546ec81750ce90946279896704421cec3d389350662388412883168fdf25c43e2c6b512d90c5e39d8a1d062e16263a88970862f1aac357833912de31b418942518d5613dc27a800f051e0a2448588f305d61d444b886af0d6a25bc4b6866f039a22243f7861a844313cc3d38935066238844b38ae109ee13d40078163114e229442f8a170f9a1f1433b8e230e56389c2c585890ab2156c29b870f051e0a2418b890b11e60884175875f0e461d444d4861d12e2094412686850c0625ac6b4896c9c4713cc3d38935114a388c1988e2109ee13d400781631b72)) (q (ReplayFast.packedGroup 6 0x3a0667c800e9cb719bc79486ec9b4f124c1ae8cf50bd60c8c1928ed901c2267c1048eba9ab30cb439440e389e6038a680c96d1723396c4b845e1839e0b0a071c0e30bc20f8c30e840b0ca2195431f8b911a023564746870b0e2626544c5895f1e563432680cb9101c6102c31f86550ca21034014835d14e617841c68f7d0e3a0b147938da70a9a163c27d8f169723038c205863f0caa1944229844f081a29cc2f0838d0c3a3c7c1f1802b06ba1d5c5c882fb1ab2340415581a302e619cc7438ea912220ddc74b4d01865a3a045be8f0d0e522264449885710be281c5d789b31a013a0617d8f290ce613ec6698f79165535664c88997133a25944c485c31ab12e4617d835d07c628642408f270352351c74082ab0afa2e2473e832d0cde39e475388991126215c503877d17213c7e071840b0c7e1954328844f081e17841c6875514e60d74206802b00523a8c1428f6b034605cc0b880090ce63cb478f85770b1e09ac01e4f81922e233c5f889049eff2b4456f4f7d9d3e3b22071c4f301c53dee3f18f3a9eef24bc4cb899d11ce250c55c89189ee73c9c04840e38c9618d432285eb0bc2077453b80e30bd63dcc32586451eed3de617d83c71a163c9c05f4f7787c61d547baceb11cc93dce014864d0c6a19147518f6b1d953dc678b8f4305ea2e1a7b5c4fb1ec117862f086350c7e13cc2054383870623aa7b4c71d05853d8e59281df0f7d3b8646f893b157224422f0c4f307c618747b4840d08160d7432886550e9e17844b5896d1dc225c22f0c74d1e8e17847b1895d12be258c652c8d7126623c43428ca49ec73d942af898111ba23dc49c82db112117863a68f47005613ec7b18179034605cc3398e731ed625744ad89330bc20cc44d38ed09ed73d942af8f6a9edf21dc37c4f6b9302237449c89dd066209e46c54f698e9e0f8c3a6864b0bd6077427d8f631ed23dac758c9471d62255a7b5cf6b1edb140c4ab4f6b905622647ae4f698e9a17527b3cf2b12bd3d962af89869ec700a47b0874f1d453d8615882ab060201fa6dbcdb70f7d3d7e3df8a5715c92c960d88b249ebb1cac77188eb15da246a7adcee31e7a23aa7acc08d00793d5e3958727164e19ec49687bf12813d565fa8ae49ea7322461e87389ea324ac4c2893f11c615744634f4f8586029c1654f118e7a3c4435f8f449e9b19ec37c4f4b89f63d0a7a4c92d02f623fa028c051001d37466e888fe988b31144974f47924a157c48f4f4592520dac49e4f27827604cc2a64ed59e4e1ce261ecc3d12810b9e17382aa81c73b342038ed50cde19cc79480290012038c01c86ec9e8700f479c800e863322ec46b8c091265081e18c8315049e081a7a0c8d912e2349c49a4f3f9242175456a4f3d8682246a79dc921121624d41e8c36507a13ce60e482ca9e6f2eac4e645d58baa25a279ac94106ca245a797cf2f12113a4e74988de9e6700f45d4800e9e63012c0074f2f86ca24ca796c5931e3d3cae2af898281c7038c10784cb0a993ca633782630ce53c9e79386b5122e2e2c4964f2792522e2c4894f25806e1bb2791c92d15aa23fa790c6851ad93c7e2a685c10256038a78ec91101fa245a78dc0fd128136ce48d837112052c7658e8db29e330b2c16182e9170d3c5e161800f039200f278ac37712112ebe4888915175e2e32789c92706d624ea788c92b06d624fa787cedf0e562c445934da59b4a23da786cf0d0d6a1abc4c94f0d932a1afc4cc4f0b9126281c39e89729e133bc44ab4f0785f60ab2782c58f09993c0e1ca839300793c0633d89409dff082c3394c35986a25aa5b2c5950dba2d9277ece8f04163bee338867308f21bb277cc9150cf6245a77bc6ad198120be771882e9deb00544974ef38ade00b2778c94712d225bc4b68d1912e10e3627c838c9ddf247c4b2817b11e13bb647f8adf11f93bae15882ab05d201fa774c11102260ac276dc2e7055d0e362798edb0bd60e3424f81dc9dcf05dc0074ee585d20aba417cad5105e0c4a771c337066223b2770c5c31a193b7e49387bf12753b6e2798eda9dbb2df444a4a3791c228dc4c54edb871a13e45394ed999ea0ac276bc91711ca250454e88fe9dab3b34203802b1bc132f65548cfc83b732f40ed4ed38eaa166a768c72b0abe25845ad89629d9f266c4b28955133a265c68c89889a0324a468088d0908321044804ecd89260f642034e8592521ad44964e819d0a0b9424982af1d0215321e8c90b07a22362765ce7d1d9325cc763c92102f623ca762c7291d8725c4760c67b12dd3afe4cd867b13393af601d83a09d770f640074eb9929a263446f8981181e263a039c073001d191e3238c889d6f0f5c2114eb5868230a2638c64118e13ace4a38eb18a3625a2757c1b10b653ab64c88965133625544ce89890b8a356a1c6c38d13993a060268e809d5701440488e8101813aa64b880fd12d93a9e5be87289d4b00dc01d859a889b20ac664440f889a12642074ea3805200ac1af444188820f5c2054ea192760d0447c4e9f9d32246438b8996871b13cc1c64e9384f224ea323cbf50ab90eae2118ba8871b0eac006838d1d2617ac4ed8e9d007a037c09e854d162a11cc10984070ce218dc32386ec9d3b099474dc20d02ed3a4e1c683ab001a0d8c1f1861d06ba102c67c84411d2604f401e8399072618fc32a86510afa2cdc73989f91d2e) (ReplayFast.packedGroup 6 0x250448b8b2511c9400e4c2814d118d40064b686ad12e13af601c8ebc8f9308f4082802c848b0ed41db824502321f227ffc90f121223a454388b28dd300e401b86e89ffb2f1c334856f1ff92dce36e8b729ffb03542a64ffb9e7e23ca7fbc677178e19a439380d50a9e15325b2c03b08f23fdc33a866f042a1a6c00684f1084a2d927fcc197001d2e4e2e58b929fef11e44284d4d95a235327fac479111d3fce4e4823306bd3fc60978139017d3b7e76f8fef8e4e1cac6d48685066225027b3c99513163d9c70b4e5788e6395a7f6c02909462a827f5c91f1f262ef44844fe99d1e19c466985f49fcf157c3958fe5913220ac58f4c6d8662285c3e68d29062619dc6364fe392ae37c44b44fe18d5606e27efc93b1a52249a7eec399176e003a7edcee30e513f6610586709faf175449a87bf124121864b4892118ce24d2123c86115d21ae46a682470df13f5602f827a979f2f3c20b4d9b9b3613b425f866e9fa7082c6914fd1842605da084c10902160ab27e7c8b50f7e22da7e6c0fd12c53f2e07e89709f931a5c7e041a3834605cc7df4fc784c20c92550caa10a993f16490828911e53f0e492828911ed380e7068e029f8311cc67c4fbf9caa11cc3394e559caa00b277fc5431dfd208e67c8b4d08e63832300ccf51c05129e253860089c3208c2704d578d22355a25bc56d094909ce13984b69a770d2469d4d638462358a725c3f30d1e177242ac855142e35220adc12b0202056a187c8a5061e392a7dec995152a26627ddce2d0589300e4cc898518061bda7dcc92d1366245a7dbc0390b262c6a713c867115117a61988e26891317a42444fb58d6a244a7d9c4a9096621e442f86e49df727dc7d981c91df53ece0ba89f69f630cdc14483129f5f179c0714fad866e1dca7d5c279187538be7068e2e9f53153433683289f4f1cf439c8dfb0d6a3b727d2c9450abe252a7d1ca0712da33f44b74fa199f2084c0bb84790ce2099c3764f9f94b21cea725ca1716b50be617c8e4a99b7336c2bd4ef38ada3bca23ac475007936ae0158daa9f2f0c941948261042d3ae611e8360881b226444d885715d23dd475c40e381c6127c2798f9709f210327cec8d912da25bc48581b11cfd3e6e2a289b69f33256c26e89449f2f17ac27980e3093e13e40ee4f9595be25ba780ccf51ec13bb639587271dda3e441a08f009f27235c0d889089f2323f4576893e9f1f1f646c14f659db208c47b24e799d3e23944ca8917036239e27c6ce0d064d3e2e4e9889b0e613e2648e88d5129e241c59289309f0f294444c40e389f2038a7c2c2f51ee53b4676889851eae2d6c74b4e719ce639c27c1c90f0abe24227bece7d10c53de65be88a7114a215c50b8f751ef2263a7bacf75171a23f27bcc98d11f2369c49d4f75971a308c4714f71928e147c45e4f6f929a257428f88c29e233c4439c4f6b8cf217143578d149ecb33d41914f2b8e7a3aa45518dfa9dcf24ec52a89109d5324fc52a8914975f19f44b749f98d7e25ba431cf0d0e71113e48a8371127d110606f832a881f131c265861a871b3a1c0e5803c84d708240bb40e381c613cc27d8ea906ba3a041354285850e245c3d488ce84d718741f184f31d52102c328828510c613ec78f800f16fa09ac73e840d005619540d380290106114c227844106ba103c071838d0e3a1d5c5d780df1e4e0c942a682c5065a15f44fc87291cd73c345634baf9cfa39cc27d8e6b065a0f1c39480c11132024442b8781058a2ebc14388f290c70a1427d8ea909e63c7c2058651001e1034015826b0caa069c014844106ba103c071838d1d7639ac3aa8360850b13cc754840b0caa1944206802b00523c7c071826b071a0f8c3a68e7309e618745be874f06c20a1419183250bba07ec2a488530e92218c355896f13ce25c2754c4f309f6038c3258ecd1d0213cc2f581dd09323c7c32584251d9a1914071826b071a0f8c30e87a71e5615dc73e84f31d523dd2735c32516aa15247358e869d533aec7828e871dce06a45aa832d11e625bc75482871eca1e0444c8b5b12e13d962e5896c9e5713cc325864507c61d347ba4adb8cf62b6c5ad4f1f8c6a18fc2054dfb9bf6245a76ec93d06e2244a74bcf6512c5369e1a08b5a9a4f266449f8d2711c5304e109832a94ef244449d83711d2d09ae279826b14e6192c53b47218e4214b4595426b81c60e346d384fb07c61874609840d0816103c22080290056194432a863f04d6003c67c8f1f065a0d347398b7d050a17744e9889b1db93c7e19181731ec13b765488731146f25a42af8960850b2df44c5898f11be24ec4c68e690d5a09e476e8f6e84d713ec3a68ebb001e39f467c8e730aee3c1401e820d06460cb41a68e9b050a3c3451b826b0352180c42e8a171d4d3b9e01e81c91d0d36d64b688d9126a25bc6da890a9d77037c2c9854c9827038c1c68da709f60f8c2eb85eb0c8a18d4326864b03ba00a424c8f6118263a047ba4c1389f63a04212874d0aee3c1419682f709f63aec2c98f71182606a474389cc9d770bdc196874d084a15dc78284fb0a9a037c18e871d1e2e304c0d48ee69827187474d8f0d1cfa25bc7548ebb0e7637ec1b88b5b1826226442f85b29d77229c452885f142e2a545ad89949d53244c48b85b315a22d6a74dc997133a239c4a1899b1d7e1ab47134e8d8d5e245a743ce9b0079)))) (q (q (q (ReplayFast.packedGroup 6 0x227c79f8da49dc30c1c0f24d91851e0b3c827438392d60e0c4b64af986620a24820438387062be47e58ca58e9a25ca57cc75107051e8e16f87a2924f0dac82047df859e0b4c45b403398d600cc18a43838fbe1d3c81c838315f20bac17f83011b2232944934d919252260c49e8f67118a244c44f87711b4532961c18af905fe0bac81c8ca5124a40dc4c34ca5a0720e0c57c82eb05fe0b34652855f1fce3fba652cf6312bd2be64b580230e4640e4652895b124a260c4c389390d0a34a444c885715f229d2652c0230e4640e4652852f205225b2652c96d194a157c1c180230e46146481c8fef1132215c415850500ae25c46c882ae994b0e0c81c891f12be24cc4b183310d0a1ca444c88570dce05e427d8b2a870740e47708383059a24a44ca898b11f64114448830711c10e0e4b48ca5209a0c1c17a903b0705329648f895d12b624cc4788963194a26c41798307113e3cbc81588baa08b24a44af8983127a23ec82288c49dc325a4770896ca0a3170c4b54ee1a072008c4ab8fc512d623cc8148ee11fd540e63a587de9fcf3dec44c47df8fbe25b2770c52f0e451f7e3ef8ee09f9b3f344ae47df9fce1d4c73e896d0fbe25a2744c78101ed1f7e3ef89570abe3a24179830720711f7e16682eb05fe0c0481c8f470abe1f7a827c0f70fc62a4a820c2dd00ca07f60fe80f69fcf25a4820875300461c8c4ab8fe70a5e413682189208f93412415682af1d461f22820c5d50ea6008c39190412072412e27d84f919c240745954fe79fce2482824c04d020601fa823c3070e45275e4eb82aca073248481c8972a08b0a2464a504391e60a247f55041924214bc7f3503f947233227f5cd1112693f9e7f389568fbf259479788d7117624cc7f587df0ab940e65cb890b126a1efc44f88bd0ee20b5c6334fe7928e25ac49a83311fcd40b64798a259242255c4b48935144a22f2815c77118f9406e4b588f3126a236471e896e9fef23e44668b3f11d93c2636e8dc69d9f0bac6bb4b65802a24a25a5c9bf128d27767488aa091a3266c33c8b3f138227d2011c96d09e640ac3a6802290630b4416f88b2861f2d2c8164023a0363c24325902b1062398c1878b1d0c9a3b3c4688023124120de41b8ce480470cdc7318eb10e9e40dc7b1855f15aa226444e87d90fc6212c7c484dd0b6a050446c802313ba22dc59288b293bb007438e871b0182015c14e82d1121523463a7883a9063406c815874f061e3c24325864d11e625c44ee891f11a22474492891b1a3209e41a0892b207222d466488311099277680d8f090c961934815874f0c3a277446c901b061e3c24815874f11e60cdc4b88faf0c3a40e438e8b650d561b7c3a286dd058a00f408b808f09f2338400781710bea19dc5e38ff719822d24074889b127209d45748c2ea0730bd45b286df0e8a1b747accf5905892d96325874916ca371a815d01b061e3c243268eca9e1313cc7844927924e263a784cf09061e406c3a7874d14a340ac4b586550c3a40e4342903f1e8e234448d88eb14a22264667503f8caa40ee47982890ff540e649688e51d2e23fc4a0818505b606ea652c963194a247a818c3f112a53d267a4899ca04b263c35a89909e4b00e47924da19b4223e27d9c4a30d510c3e279830e9e13406c770d03112d52e463748748924f3b84493437b9e1a1ab44cd430f861e2e441bd874d0c96406c784437b861e1d34187901b17220dec7d986ab1f5e19347318ecf0c9618743a78f63124240dc81288d5120e2ae44984fb38e3a3eca81bc8dd121e2ae449c502589ba157c817867720693ece7d7874909123fa27b1d025123d3b3e49688e51d2e245c3a78f6312810dee1878b910c9a192c80d861d05d61d3c1bd874d13bb25c44b786ad0cf6277448e88d50bd224c24eec67b12ae34644ee892486f73ebc81b430fa0722e44325901b0c3a14cc4b98e7d1d9e25c47868ec10b3e24844b785cb061e1ce439d83791f660dec2c64ecf9d9e25c44b7903b128d40f652b8d528b6727f450c81a906c632f42d9503b8cf63c342ea902f09ba25a281ccb91203625cc4b88faf206a248433b86b520723a7c6de848905f624d281ccfaf05d640de244903589f613e47fc85f4a0670fc44aa4b9192d62e443a6901b206325c407e8972a05f37ac393502d91ae17a449950239df627f424081391d1e0e9a5c8c9212046406c5c88655205a25344c7895d131a34644c0502d9722195480d90289723406c5c8897320462df430e874f12e223644b78935200217a24eec8dd127227742f45023a036408c32a902b92d640a64b88969128e255c3428c9ca04724844b5901b172225cc811874f12e21a1449a8d2911321f8c79d88d9204f0b54485502592c6235c4848ab91265408e80d8b9112e61874175874f12e223647eb89350d0a22642f488570d561b9c3a481791b8e0aac7518ff4a04305e480fc057055d2e465c8901b89e6406a43fc8d9126a23cc16d828910fd406e3a8901aa03b05c4007501b8c8a1d4c4b586511242251c4b4893506623f9c4ab5019942e3f8a80bc5d50e4d3c5678a891e93f327e44b9501592a21afc4aa50139cf62642808c9610d7e2592807c85f0c113f560338fd48f6b20843da8188a01b150c72b888e9c730a3c1988d2906ca38e26c5c2710d72362a805c92d11a22a9c48d5009898a11fa803c995200b) (ReplayFast.packedGroup 6 0xa5c789893b131e228c19b8d3b18d6159c796492b8b72342a07dc0fb18a90f464908159008e16442be875507a11e8600c8d0887a30a2473e8973126a2f4c6444033851224cc4b2832f1b6e0dac6dc8c89091e229450b87cd0065011e0ac83d112da1c2c02387a10ea615f44b989710d6a2b1c79f47a19242011c38582298afa3f72103ccd30ce1011e3a7874b12ae15f449085cf0b9a172c2e1870f0e160a5c29987a112d224d47eb832f1132224c44f8a510fb21f8c3f4877112162af45498a8906ca0b3c114814b040e011a3d0c70f0f410f464b681590afa0a5c1e887530e9e39f44b989710d6a1ce44528a171ff521fe49589251e8e19ec62f872687a305642be829707a21c3473e8e630e9621fc528c2f512d225c44ab85d51fae22744258aaf128e14bc6c38a510e4521fe4b489351a22255a1e8c3d102b11f1e4a3832f10fd0f464908feb0afa255c3e38ffd12e2175479f8969126a226444e87e310962abc4a38d8703ca242c166830707a13ff649a82891e5222044c38981112626c27f7c49d09d93fae490857d0e963f762ea897313eb36dc49a47c785121e867f589688bf31bfc2fc86fa840f1ec44fa8760808f1e843e38047040d3cb63bb877b0eb61ec44fac05f053a0a8416d818a8ac3019c2b085048d131a240c389f49b231c546c842e78e660b9a5bac67916e920be14b882e9d5f189c757437b8dde0dea683c3551a0d1036536840c9b230dc46c845b38e2616ca795c7331e551fbe75d8f2c85cf39f43f742e585ca0b9a41bc2cf106d3df63998f7c9f3b398c7ce482f851220ba363c7130d8d362e30f8d8a848f187c1234eab82663aaa704c2131c1133ae0888cea8d87079436143398e260ce2018c29700613eb62c98ffc95631c5c5584f6580563d92757c7171d5d3d2e27c8f4a8f47147c3d141af8b9606ba6bac2891ae92a4e1438a92969f1c4c5a74f678dbe3f721bdc5f706f52c9638b8b248947128c3534be98e2a2fa2582c3ad160933661ec8cd889af090426b41b38ebe1ddc4d481b30eb53ca6144855f14d62b520d9c6b90366180a6f0c6b7135134e627c89ee99c3067c2f84c7b927224fc5e2893098572e0c49a4bc58cf234525cbc06511792d865cb8972967b1efc65d8bc485cf067417383c503f10e0e1c186290c4a23921c1c9530c4e2352171c4970bdd0566011838302b20b8c578c2fb157727343f3c19719e50b8e0ac802307062aec3a78e7d05e21c8c28c87550ea60acc1d689570baa24844b8896911e63cfc4b9889911262274018882b0fb2281c4258b6106f2310c3c187e715e2025c6c382e3128e30ac26e81210b692bc64b48957150e22f255dc1590eaa248455d8af112da17544b8890b11e625cc35a8fac95e31d3c0ac4abb8ea6056218acabb1679056618a802302b22bc41758af920952bc6490893500460e0c18a81590e9a1d4473e8ce117223ddc5cb8c7b12262654470828f1ae21ffc3fe8c6d140e2bc263dcc7b059a2e0c296872298f72e5c1988d3909f613e463d8dbd0cee3fe42f84d39972e0a3c4b888cf0d6a09e467f8ae498f71aac35a8c6d0fc240125c8c2ff1bf92dce2958a1e82b30c540118c7b1cfa05645b98af98a5a34e20accb9118f60c541c18de1124224d47718e7d004605644b8890b11e625cc35a8365059e36f407b86770fb217c40bc8abc82b33b8c58e895f11f6265c4898af91e8a05ec16788c51b2203dc2968307010a1f6455e829d02f2015c2f880bb02b22f1a6f0c921126a2e4463d8ce19cfa366c4b8897313f233844b74d9b932e264c4ca8f0d19c319ec6de4c7b8e9a0c525c8c75106292dce4ab8921126a23cc4b98af911792cf634a85ef0be23b3463d4af986d62be2582c7df05ae22c218ac31512d92aee34a85ef0be23b340cd81911bc10c5618a838300462aec490896907060c544ab855f1d62008c49a88f309f613e4815800f13de0b6c0c888d8957713ec27c800f124f065c4f748339e52334c33943159242008c18a88330a5e0c04391483b967a242a419c31510660bac825483392ae22f44b4855f126a1efc44f87711b46242a18ac921062a39f40118015106614bc823483392ae22f48218fc31dc624e447b89271311140618081e4862b24843a5838300460c5428089571b0e13ec27c88331076407467086230e3e2b8c20085ed1b362dcc213845a9077399c2f983e3160a157c4b44833804639dc1f185f30bde08fc353849709463fb47488b908a030bac0f2904a862b1d2c1c1802312ae20cc43482cd1ece2aec6778315060e20ec2808fef205706ec5fc8b049fdf3a5c2af9036960b2c147ae4501963a3b8c79d87e1142e1f5c7ae850105393d9e53e84ed097e289255dc45b08ba2aec2648a259d7a1d22419c3830e96255c297871f062a1e2e27d84f914b6003a18ace6300463b8c27d84f9012620cc18a83631e6a3d8c3a48cc70dbe00f4007878b0be22f1c33480d50a9a043409f478b963a05e40c8883b206e157c64a8a111062234a18ace631dc620cc04084f909f61e2c58e835b06260c540fd80c31ece1d2466386df007a2c743c58ee3062a030c0498023027e003c0b0810d0a9a19a42f88191144a20ea7b3c7450cea19c42a18bc7022a3b46097815e90672c747688899113e1f643c087710b9636944638833127d3d8e45b836511651e2e3e6878b0ffe)) (q (ReplayFast.packedGroup 6 0x136c4858601198e0d8c45e82d9159d0e0622685d5033623cc3a983808f6b30341fd800e8e232ab439d4683829e1caa234c711150d0e064b489731cfa25b41d6830b12e211a44b785cb0cf62b7c44d889310ce281c5d98aa305ce093c2c38585006a1fe41c08287110111a64b98e7d06a2136c4858e0308d20d8c46c82d1159d11a623489cc89b7136c4e6468181b62f1a234c2130322136c2348fa08c170c140f244db8d363f02234cbc71c1a37221a8c38505e213e427d82c3001e2d544118351178d11360cd8533089a0a5c4ab896d12d224d4305874b12e21a04538896b0b863c4c4b78b7d200217547f1902f1132226c68684db09aa215c574886707d61b9c59f8d371726279c23481670f691a060cd860b089a3c4c4b7895712d224d42ea85d712da14cc4b88ef10cf6346456f85011136227445e8e6710ce212c0a68b930b5e12bc4f98e648c1724d44b4896d12ae066c2268e7d12e626944b789f90b96182c4b58fcb1be219f444d8893193a219c50389470cca1cec0fd836306e213ec195890b01be0bac50c8ad70121182e4ab85d512e626944b7896d0b9639f449a8969089a0a5c3ab8abb12160dc467e88a7114a20ac3f1885f142e32e46a9872b1a7a1a04341832d0ef61e4464b88d9036206ac3058761079a1424281851d00d1325e0ce8e6e934b25cc4b6844d134a25ac7fd8fca810f0b5c043429190561e0428182930522325a7fdcffb033526964b9819b089a39f449a89a51722242c46c82d506e22b3c7fdc69913992b3e4b681b112e20b9c35a8627114e1f8c42f8acf056d3f2665d884c9a4f24fc8018d2684fb0e5c13e4a779ff6265a3a0c93312ba258c4b2896116ea235a368c98b131e264446f862714ed1b3e78687408d33084c36886990d9e00f406f83291f9233d2815c395011e2862368c6d104221a622c8c59112bd290634f8a40a04700a481150298be217cc2508f012047009c3534fd1832e3f42802c027033e27c255dc64505d62aea7fec06f001d3fee4a1899d133624644738ebf06f6189c757885b154d331e1808c76972319345c84c7799ea33dc156819f00ea00b24d2c2eb09f613e43ab86450fce003a071c5f501c617c2226c19b18ee255c4b4893511e626942ea8341089a242c1438c95117a3c4c395889910be1d2c4b7896d12e23bc47578ee111b111361cb8cc70e9625bc4b489711de2369c6c38899089a22f24d2c95711e624d44b4896d18ee39f44b985d515da0d0444c882b0fb2332445e8ffb0d5627e435a89710c8a320434a8b6d0be2269420381791b0e2af44854ffb92ae25a42ea8aed113220ac66488bd1126281c39c873b0b0e16141b8837309f626a44858feb1b0e312c4a384f90a06003c1f281630eb932be3128cae9fd73ac46c38e669e27331c78989da998f11ec6638f4500793f764db82169f9b0d046044fb386da09c41dd4c818c8a32025c4c0db065503ee14382cf01f62e22507c2870f0116861a083bd0ffe200c50b8ae9199e168437d478d941e1e3264fc2710df131de4798c7712d511ee23d80e1193d3d1606f8e619826273263bcc7712ae25b44b886851e8a22647304f4592d21a1442b878d1056332481488d9117a3cfe2978f2d8caa411a23dc6df04223d9c23d86749e2711e436e89e913993a26609800e9cbb34044b94d9b9faa2af26ccc28714d534ee6d58fb29a230b146cc82ca98ef23cc3a58e7d12e6255c2ea896d12d224d44b58aed0b8622644158cc9117a2e2448582f515ae3ac4552caa5128d317e39e873906c62f563558bb697130a1c1b882cf1d112b5e29786510e45294623d8213001d16467e6896482b324840ac85911cfa163c2be88f314a22b5c49e899706d636e439e8677115a1dc43a889951b3613e472d847303ba067447090231ae2244a56bcad702b2164473e858f0afa1d447a988a5142e2e241758a93126a25c41988d2916b619dc4b790351d9a396a5c4c75102b215f456b85911cfa3d4c45387e3126a242c6dc8b250cee23643268a8a95af05642c88972952714ac4344a5192da05642c8897312d61d447e549d79e3624ea2dcc19d0fce081e0fc81f504b6075a0cdc033033625b4479874f0ea605645c48e7d1d4a0bec2be895712e625a44b885d50d6a1ce44528a171aa61cac56f8677065a25bc10382aa8b6f0a3c5ea424390be3e720cdc96d124200cc0cd89568453234c75789048337066c73e822902b1066e0ac857d033616542cb824311e600f4175839d0ad331dc4e643d1941a285c56b89d683870bcc3a381c30079090e12189690baa251c4b88fd7062b2b045574243848625c449a890b15722362121c8f312d224d44858fd7143e227c29787711b4622f20cdc1590e9639f411440d99a52397439340478c3e2cfc42d8ab08067056402383d112421d5438785911cfa163c2c9859f0afa14cc01980d9007a265c49e82431e8a36dc6dc873d0ace15a44528a170f9a31ac7d8877f0f9605ba06cc57d0b2239f42c782970b86172c06c819b12e605ec4b5864d1cfa3d4c4528a17052e3f6c33b85ef1d9a396c4b7419b92d6191418a896e81b314cc2be859f0b2239f4019829706b61c3c3a889731ea605ec45388a50caa1f6450b87cd0b7216dc5288297066e3f6c33b85ef0be210041fd817903360644150802d001e015c06c811494a3173c2e685c30e1e) (ReplayFast.packedGroup 6 0x47e27c84fb1d021a042a640a99cfa394474d8dfb089e047c56f4083810639f40548591037e2da42718b7d12e63f64753832d084a3d0c74d88a7139a24d470c8f1307061b441f88e7089c72da427c84fb001e084c2718ca1075219d4704854b1f21138e27d84f91cfa304c5db8b4d0a961aac1968e810cee25cc3948893140e1cec212cedd1bf60dc47d541bf833602a40418e7d1b4215dc5be89731e1a13e427d800f037e0d8c7a1873b05d622948258a1715f23ebc75341bf89f610942a58545037d1096195820d02ea34446a582c2837f13e421284fb1e1a153406d824b1e0a133c271802d04120c8c196823d1d4e09ac44c889b035206fc42f8ae907061bdc7de4da1833602a473e84f909f6003c1098eeb06c63c0c23c8e810cea19dc35589730e76368445282eb142e412c3948af91f5f0cb470c86569b431cec45388a510ae285c6d089af13af275c49e4fab81fa24ea775c4fb001e066c6098b4d01b6152c740835109020bac0df904b0cae2be2054c19b01523bcc2b684f90a8a273410481950652135c0ee4e9b9e1a1cea728c8a5142e24d457688f2823f3f6448540a9823e020c73e80a906c6273472883a91d3a065c0c889731e1a3d0c39d8ed71df2229c33d87e3132624fc07d88fc9ca3066c27d8363139a13e421285771cfa3c0c72880db0a960c6c78284e3080e00b40ca8ceb1dd6077430e864d0cee3d0c4a18e9b068224027a1cf0d0e763bfe4528a17126a26bc4794e5189f6153476684b908da39440138209032a0ca40ee8f0106a1394601686a70bde17d4619817302160ca2054c4f9084a13ec08f85770106066c054800f1ca2036c2a58eff06460824106802d007a138c7824eff89f20cb477f83611d720d4401581dc9dff2e440cb83831a723ebc2fa86771d3639f47d58eff132a244c7a189929f572504482893f1e873f645ad4eff870639f477f8fd90e513bfe48b8fab119d39462a689b706563b341068173007a17d423686a6815313e421284fb033602a406d854b1396092c78284e3005a101c1048195064609042fa424b9e2e3d0c17a8ccc815313ec0cd854d06562734106817302ea00f46888d39058612e404880a91865047e0cd811f0ade3bcc5e38efe823f13ec27c811f01b6152c5e38e80823f066c26d84f9080e13ec0418e7d0b3e153423c84eb1d1240341b18e5119420ea41088e8f139a3e440bb8677178e0cb40c8810b0b8214b44b9893504961ca45c18893113e281c3b8811f076d40366098601136e0cac33689ce9d133c0c7444ceb8be608fc2f7408383363dcc06f8e7d01062da46758b7d1ce625cc7868fd91d4e1c9c196854f09f63aec7db84710052003c192832902e60d8c7b0873b114e215c3c082871b413f664498a07126a297e7868a5e9e3b037c81c8eba99d7020c01c80370dda3d1480684f901be13ec74887a714a238241944b6992323c7448945bb850e0b3c341408383363dcc06f8e7d01062da467585bb06c604bc4b989351e1a1cec4528a17206a3a447db8fd9092230ca2ddc0df09f6024c09f85bb1d763edc7668471092e003c19581730be933ae0cd8f73010600e401b86ed01be045c2cf84f919d63d141b187a7049739f449a8b8312e614cc1098671065219dc19687291126227c50387711f4e1cec50e83b504961632675c4f90c9a27bc0c887a696d3066c04180df1cfa33ac4b98f0d16d20d8c09789350e76229450b903520723a4281ac54f0ade3bcc576872b09f601fc479832d033e0ac25b4cf7301be13ec049813f02a613e419589b7001e3bcc01681731d76125c5b44fd981be3aec7db8ecd05c533ae01c80370dda136c81a8153178e3f6401640838072066c2968155206a40dc00e903f1fe204e418080b919d613ec041503f833614b481dc15501be04fc4db8ef31e4e40e62e084911f6d40de1838b80a06b00e401b86ed09b613ac2e0856f1de62f1c7ec4f7381be00dc1ca8d11065626dc27d8325011a3bcc27c8f73001e29440ba8fb7090200a41b0501191463c8a6dfc8fb120236fc47c500b80ca0a82803c029004e1aa27fdc2670ce93f2e42f8ab09cd739ac3934fc7a022257a559c2d315653e866e18f1c964b249449c890f164a23726f8c55f1be13e467e383289e2725344a7901511aa344c483429f920a24c445b88d3127623b4143829e9df7157c7894e698e561ca451b867d1cd137c67c88df11df624ea789d03f15d9325648888c3192a23e277dc72715da3e4433e88f8969f2d3c76e873c9de33bc44a2851d11713bc628d8521117532561438c94969f2d3c7544ecfa0161bdc26e90369b9305344574d19a00e24b265ec93311760b5c4844cb98c9a0bfc2dc4c9d85e62f721c1c383132a2384318894e98f724e44c389851b4e23da468c997128626444ce88e713360dec30f8e3d11a224040bc8ece976732f43724acf932a238433c8b3e9577264c68988e2955b0b3c16a88cc93e723a448a8905122e38f446749a5928231ec49d48239222245433c89168d9f1b3c76e86cf169e113a3fcc23d034d11361098efb19f219c4161847904d21bb21c0c23f034d0d461208360833711343a7844d0ea639742268753089a066c1c0821d11b20bec1a682ad05ee067c0cb897312ae17544b689710d6a189c1a8896f1de23e5c56f90491132361c1214351843a23644b98e7d06a2))) (q (q (ReplayFast.packedGroup 6 0xb0c37582f519890a7e14f8938892724ec49f85c513491136484890f120e245448885c51a29109630b8d8f0c25106e21189e5001d0fe631a8ff920510dee1ee800e81c3108c07089ee85c71314260861283af13ec27c901d1a71047e30a84c90c2d038680e8616814b153458d849305c5005e00b874d0335022e2ef896a810740544a74033999a0b1200bc19b0066066c3aa819b0ea239f400b811f011602941b181d7010629dc5b486d11e1a3a6c20d88a915762ba456780fd1a262392041c083002e022c05280e103af066c1bd81d707f233d435480271fa6352a1fcc56d08e63aec65083a904c219d21bdc4db03ae1a747798e55042219b475d83a883af3a3c77e8fbf07523bcc27d8a511d750296045811f002e39f40528e19065a33d45b481d70da23a9c4498a0714ee297c20d41d796d213ec0eb867706f6265c4ce89431322239c2e180470d560e065db89ca86f72da42128729112613e4503800f17aa1cea0ebc4fb1f82272a052c0170106029407041bd8b9619920adc627154d038632584fb139a065c81440a589b61802045c11f002e066c041852b1cfa0bac7b988690e461874045836307263c0c2c784e501c215dc5be81d7014a265c4ce89431322239c4cd837b167e215443b40a585d63a6c4528a171d4e1c9c196854f05560ab427d85c1203a1f4405289fc81c3066c2c782eb09f211e427d904b139a3a041098e5105560ca415681710a8a27f405285c08117066c041852b05d61c8c43482c3058a386467a83530ada139c6a38d25055e022c0528c330b1e00f478b80e107f211c435184b6823f005c0cd8b730105005e72e815b002e0d8c0cd80830a5639f432581bd0582047c2268e9b0a9e229423a8a17075200ec1308ec30e520cb469187b5001a3a742138f91032a036c01684e708021152160c997133a250c48c890111ce0d0413c81b1106d047e1b1811f1d1e19dc5e380db1f220cb439488991126227c3ec8a070ee2273439d8a931d3a29bc61e82cd02f20e0208fc4db06c60ea40ea80390b26037c27c86ed058219dc34e8ef3023e3ea43d3866d065a2a4c0bb8729059a05e444c8893113e1f6450387710e7629bc61e8381957a314c48b8279119d06f60cd808302b6005c1b1852b1cfa0e044b9844d0a9e11d40de83a888eb164c0978f1c889b3a6c4528a171dd90e060de84db0336005c1b1815b1cfa0ea401c859301be13e437682c10cee1a747798ebb0f4e3ea43368191065a05dc0d489730e52226444987e3140e1cec5378c3d19ca242a160cefd1de62e1a0adc01706c6066c041852b1cfa3274340815b058211d446842c1872a0e4c01e836309f211e422684fb139a0b047408213070205da0adc19b01061a042958c9d0032005c1c9839506c639f43258a9305821e340ad8997133a250c48088e71d7e0dec590415b80323a6c4528a171d861c9c2a7803d0b1e139422d85c10982056c2a6478d89f213ec3c68ae29643189c660478d807a003c23c821302ee17b467c46818106066c2958c9d002e0e4c1ca83631cfa361c57c82f50c3a00f42268b7d08ea265c4ce89431202239c1bd8cc088eb2df47868474889b11e44e689e9089a1aac33b8475132e26744a1899112021e3447344758e7622944548a1715d21ca4750841b06823fdc47f441b9e3624f2125c28717a5075e272841b08ea3c1200bc0171cb9038601b803b042213e419580e10495005e041864b16421a0459080170336020c32581d71712075427d8e78971313ec7b9852b012234447a5815b0a8a152427285c083af075c0cd4b21964206f627d8037007613e400781bd03223a1a590c0830336192c0eb89cd16420644811856f0be62d54200826b00592c8659089cc8adf408c1a841d79e8a00f42c7856e802f066c041864b002e075c340c68101c22d2a340c7b5041a0c8c1958b8901b60d442f841d79b0e0754325852b03ae00f42c784fb1cf215be23c811f0ade1a047794e799d123b1477583fb080217b473c800e9dd735f42f94ec59afa17c2744ce890be617bc8118eb89d130fec200800f171217c473cc26b0d4d2e2641f8b891d7139c635a871083af164c7a2903a802f361c325819b0a56005c18381d7006e13ec04a8e8283af08dc0eb819116aa335c0fc408383361d440414e5199ea0c6c26b84970a993866192832301b603846b18f609b431cf46b9ca570e51352e11f8f00970f037c27d8ebb1f6e29443384239868223ca117c27f045e08e41914b4b82b20caa4e3c0370076098c6c7832b064607cc06d8eb892570034606415989f608344e540838336020c019c0330eaa0562041c19b0eaa020a340c20b178e19ca2b4c85712de2d2c4b8408381063972054c96f067225b2041c19b0106164c2be8e7d0ad2006c34089c712e63c3443188a710be02a465c872587063e72054ce7d12e6218c4528a17015224ac3928ec492573bfc43146818336020c2b485930b1e2e1c7818f4a8ad3066c04185930afa39f42968681206e00741c1856912e61b3c73c89351a960c044954d4b914a285c47989af1b4e3be454e88e28ad3164c2c782f5007a0e4c2b446818336020c2c98681138f13e427d85490a8e003c4f48ca118251a060cd80830b1e13ec27c85491d11164667589c70bdd020e0cd87550105138e1438d72870f231446480fd118506fe1c483870079) (ReplayFast.packedGroup 6 0x2df419682cd001a1bb4211800903de1fe41c680370dd6110430a8ce906c606a459b857b0e52210410b8899113e1f8c3b884470fa22672223c4470d5e13bc672894083df07046eb86eb04ba2eac3c681ef138d1a66088852b001a002400b83f90ade17c42f781951d7210f4779810b0b811a063a0873b042e19b66908a5084972cdc4b987371e55085e61c899083af15ec80d8dfa8347005c4e68009001a085c31f84230d02005c4e682170c7e18d432081d71e06084c006800901be0e24194832d1c121aac306866d02ee39441a981a2842f005c08889cd03ae084c3da83950712037c194832d042e1aac12586991ca23f0467a4699966e005c1b1800d001219b42958723059a15ec59b81c102ee05e44b9873b114e22943ec8a170e52225c14d88d1050e1a1448b466d86c6005c20d8b370af725cc39d88a51dae285c39484e98d0a25aa125c01703ae1ed4097800d001203847d6852b19f217c42f7854302e2170421e8616842f084c0eb87b501be0ca4097800d13d2184c30a8e090a86108c0b885f30a56077621e85c083af3d143364111802e092c31d81d7139a29ec0888039023e07343a983a882231a6400b824b0c76273453d800d03ae0d8c3da8f030712037c0ee89f30846085c088857b19ea0d4c72884e904fe2794308870893cb0cb430a86ab13c915ee004832902e63d840148ee91635044652080a5032e15ec0888ed8842f002417f818f042d27ce31d86130c2e1aac0b8817506520cb41aa89f113cb25cc59b873b114a285c73441dd939a075c781824b002e18ec3da8389166e037c34c800d06c62754194817302ea185c30a84230d5607744b989690e76229450b8df112ad0776006863b14821c040ee49d596f22c6c4d2c02916ed1a664e6824b002e18ec0eb83630d321b341098ba7106e185433880db0f6a3c0c0d486770d2a0ca41c4832d12e62cdc2ea8957134a14642d182cd0e4e368444c889f0fc61dc42b485a5076e24d24d2c727113225ac41587d90a0a140c48588f31b3624d22b4c939121e339447b42f7953a1cea125c56903ae0d8c00b89cd001a27541c28837134a190431a863f1e3e1a8c1a7824b05ee064c0b88173065239542a58545159d269600b8837007600e408f81c102e20bdc4f2824b083e29a425f8def07c639dc1c0c305110d092e59b8ead07023a5c51b8f8312d61714357873b049626924f2cd390be6182c1f18e76906f11e441b438196fa0e024eac9cd0ad200ec01c81d7002e0ea40e686d1023e18d431f8eb1106e2df44ab896b0baa1c9c44c882b154920de36c89e88da313142608a9e8ad3075c0df8017106e18d431f864103ae2734781800d00120d8c368878d166e108c4b587411e66186c06f817506520cb4734856911311b4600b88370c7e18d432089cd001a00240eb82130da2037c1948e090c1a05dc11e81a71ca23efa41bc1d7002e1ed41c487568fa3250c60588e68f6b109451389ed0c291e3613486ea8a0f1abc4b844ef9d1a27ca223c837122908be3318e270e75075e0eb84fb002e18ec223803900761b4c08f8a690c2610840078bb7038205d45aa832b01b61d4c196863b045e2cc43508eb11cd22264415896b12ae25a424fc55f1549126e758896b0a0a141c1f88fa4888f1d4c27d80170c7627340068a7b088200f436680df136e0c94195817302ea185c21184470052044c58d444786c2120410b8301050b024c4ea421795ae2caa0ebc0170eae13ec0eb8285042e297c4e68447023e190431f834f0a8a0c92223c00d14e62d540e08e0d09360d3c206c41f1bdd0d3e5308eac842f00ec6d58635023e0d3c25185f10bde05c424f821719b50d3e36c8bb717c61084007428583ae005c3ab8dab09f60a14251834f139a003420686410c7e3ab42118a6109b60c8c13186ea881b1ed400b43819d5a25ac2068726869f18d42f885ef0dda0f5c24f800f1c1a2d72142c1d7002e1d5c1428d3b0f190a163c6869b1c05075e3ab801709f60d3c1c084f9001e075c35184470a9a036c5a5863f083e047c27787d113ca40745aa83e3166e0bdc1968b7d12de25ac73485c511321e0442b82851eea23fc31688cc96971a8c756840b09de19045308b55064608240168acf894a12fc25d861a94c325ac5be832d069a103473444ef823e2d5470684a5097e12ec309444780761314171846d09822a7c3208e0d0ec6186a0ebc4f909f6005c31a811f203a2d540eb85f3080238321a7c75709f6005c27c8a61001e2b3c35184ef0c7e1bb422086110dd6097479b826316960c8c2a5834d1c1a0d3c22381a7060607da277ca61159e1a8c27c84fb09de108c0ac4acf802e13e427d8a61001e1d5c31a80e107f2110430586eb04c60c8c196897112de255c5ad8899105625a42ea8abb917a2a1c4794a6189f6005c7a2866d139520de47e893f1332113c4718279106d297e69d8b6e94a331044a849a591ee23fc47888ef10822f12468c8f9050e24423e8c1cd153e2cd416184c51f090e0627d86d907011ed6220854519261baa206c947081a0fc44ab478d9e8a315c01e46ed8c2e184c13386ea82b3005c007840b09b61bac5a581591e6e036c2a58323094a2982336c66d176d1b4621186819e6619b636d803c8c030dc43884577a03625c2220c615039605d4220803c89b7186c7998175088112de0e68a9f166a)) (q (ReplayFast.packedGroup 6 0x333416547b7873a1d223d1c2db115d16ee1a085ba8e8314a481b473190ae1b9a0a7c14f199d1c8642a896a848b0d047188fb11492052c0b3804304891a667918545114636a2340c62d1a1919b663388bc8af7149c50f44ef963a226444f87d90ee213bc6d2456d8d0a25c22a4c549123635d447645498a8a2c7444c889f0fb21dc468f8da48a8b3f6c66788ea89df0d0414d44db8db60712265c6d91fe9130621184248937071c1798d931681111e17183dd08491106637888a832719dc2f78b7c81bf1b6c33a40db802e04f406d80390b2e0e6c06f874f0e9239243a6874b0d5613ec0c9800d064a0cac19689d503f605cc0ba835509020a1418c830108460abc30b80570c3a18d420789611c0e2572207cb7d12d6126c416882b13a62ba444c8d491805064e06f839b0345036e09e874b027a005c0c980db139a07343db8d790e3a1852205c71d1441064e3a7813c81b704f400b80db0b2a064c31f89cd063b003401e84230dc62ea20c9c13d01b6165400b819313990c661808886832700f44ed86e30881036e18e813d002e0eac27d83190c3a190431a863f003a2734006803d1e3e1b8441b87490e361c745be86a306c6025406d831b07f202fc595817306520cb40c9893b1302263c4c688df11863a4c5ad8cbb07a9064e00b8837032624cc4b1896111ae3e6442a8877161d0fe6084815c8327005c41b813d0dc22cac0bc817102e6064c30d83291caa12ec260832d094a153c7c5866c86373ac45be801d1d060fe206dceb106c62df400e80db0636057405f9049055a0fe64b8896f07f2257449d8c9513010fe61fc893311ae3ad447843f9881e3e942af89bf134e31ea1d5c3991ba50c6600b83ab027a00f4370811f14d205c469c831d075600f400b813d0dc229a4758874906c6047c0ba8171038220dc17183f908161534194854f065a0c6418082af00ae25ac5be897114da111c49988d71f3232445a28b0e888f2df424d882b11321cc218ccb7d16560b343988899113e20ac3b883190a06111c49d898f08db3a4c1da431992b60c644b14447a062103e3938b09113e252c49888d51d2a22e2205c0db06363d821fcc3ab007a005c09e86e1012a047c0e08a69003a05d4171831d07f2103c06d8b570816057438f80b6881f15345bc83288817036c5ab815d01710fe62988b00875704f400b800f069e1ed46e9803c869f1b842108612863b1d3409e42179ab624420f7c679185104f605a87530279068e01b81ee827b022c10b80df027a39840d1426b95921ce2131c739114a285c70b896a8347022c10b813d01be00dc05a801703de00dc01c86eb001a068c5f5844081ff25bc4b5850701fd085e045801704c613e427d8217001e20dc2cd42178a9213e400b858f042e2732131c0b50116005c13186410c6a18fc27c84fb0a92003c10b840f0b1e05d41a7832884c7005c045824b1da602d6045857d002e02d431d824b139a29ec01e859301be04f409d8b6b0656304c2208b35065a05cc3558973166e1ce44528a171cd21ca433b8c2684bb295449a424b898e132c30940b5816a022c00b84f90a92273410b8037027a0cac60981750dd62ff210bc03d041a0cac3da82690c7e0eaa104c72b0d0a3a820f7cfdd0655075e296903682b3097412d86148223097c1318614816b022c00b840f007600e44e68549039a34d2045c1110ea204443aa89cd001a005c088815903de00ec01c80b50c8218d478f86a30496022c0eb8cf51c320ea436882eb0a9a0aac1568193133d075e2368a4a8117005c0888159007200ec4e6824b016a18fc31a86410c3a07bc0eb81cd0da215341048363063e05dc0bc8577042e21045be808b133a250c75a88e68117255c2bb821710822df41358c37135e226442b808b0d0109ae5be88a51ef2285c1f889af126108260e68f6883af005c0888159007200ec4e6824b03de02d431a86a3001a3c7c31f86410752075c10487f902ee0c742a684c1098a186a104c323064a082406d854b149600b20ebc1a903ae2d52125cef30a8a08247cd8329075208f40e6826a816b27340068009002e04440ac81ef007600e408f82e3035207040e6817102ea0ea41958b550a8a02d41fc856f0be102d635180b50816075c5258cf483af0cb45be8b370e5222643f18857088e1ca44498a070496075a223ca6d088d075e59b81d6816b14ac20f84e50e46365c2e080b5003112de4c788c911ca1e8c4a9408b8e16022a223c44712ad11d6272840c871b30fc4b941ef906e27320acc1110ea204443aa815883470034004803707121bac26d4159939a00340d1801703de18fc211815908ea0e3401b80df0dd60ca40ba861a88eb05c40b984ef0c3505664e6800d002e07bc31f84230346044431a8b7d0c821874004832d02b20e3401b86eb09b6186c54f836303522cdc4ab87291132215c3f1844719ea1c842b68474888f15ec4208217088e40cc7ba4159865a2734006801703de18fc2118111034618d43518b7d0c821874004817902e208f430d8ef30d561e340ac84b7099e2cdc39488991136224c42b8ae9140e1bdc4ce8dfb0d0107be4e681a3002e07bc34c838d006e037c375832902ea185234cc17102e61854277c78d064507be00b8111139a00340d186ed084614ac39180090d3207bc67a8355054a33bc2b684e7071a1fbc58a845c83df) (q (ReplayFast.packedGroup 6 0x18d42cb41a7905622647ed892081c313cc06d831d0386005c0528e490dae1d3c3a58235074213e41b181a70c7e18541228e910f4e11cc27d81c102ea05c433886770d52086c01382411ec2036c00b86590a6625c414f80e11e8e0c3c7c1429f9236241449d88d311da0b4444840e181c2221c166829f1132151214fc7d912420c3c5b142459b5634ec6238670846b392452f839f08f22dbc7f684ca834f13cc0e18017014a1b5c3a780db1c9213e41b186590e960c7429982851b5a0e84211812f1b12184c320871b0e3a31c400e80bf001205d40b889bb12ae19c459584730cee1aa410d829f12d2157c070cb83048902962798017034e18d43a58591063a03840528feb09f633a4370834f073e273459a8f271b56128c2f783e31cc902962798017034e18d406d81c30e960a143a782350a9e28dc05280c31cbe3a5c7a38f830cf638e211ac4f3002e1d2c0d38635139a1d3c06d82350cee17c40bc8197126a3be47ae8dd11f1e226211ac74f126a13cc00b874b034e18d407089cd046a036c393889f0ee221fc4904425923e24244b188d708370cc46b88cbb0e5908d60e0819104a217c40bb84a1046a1a9a1a7c63514d227ac20540e1834e038418dc4f3002e18d41a7811f13de13ec80e40e189e6005c0d3863509f213ec070428589e6036c00b874f106d069e3a784f3002e1d2c0d3863f06361aac3a289cd050a126c0e684810aed0a1627985d509e6036c4ee874f0e962df449a84fb06361d143558017034e18fc0e1895708360c64733897112d20a143e4871f19de0bfc7ab8899113622744158ae91096140c1f1845d099e1bec2da82791b91106e27980db0e9627743a7893509f60c6c3a286ab034e070c20d80c3050a3cfc2bb42858072024c142813f0052043458d440f881e24d220dcb7d081f248471c890a863713cc00b81a70c7e1d2c4ee874f0072036c0e1874910460d8c1cf84f909f6185480e85d512e224d44ab863f06360c64733801916561c7c7ab88991056140c28283e300ae11741588ea309d90c6e4e987ff12420c3c7c088e8861f2ab44e34219851e17146d841a78e962df44ee874f007213cc06d8017063a070c18d86ab0e8a13e427d800f0846106c5368219034e153c7a38e97061e124c22680c30a9a117c4ea8877154e157c46e4219839a3da452341a78d56036c5be88970926248400b84250c36030c22f854d1b5608646fb81a70c2e40742bb8ee91ec1069e3558a6d0e3a18340bb81a7055a015c20743dd87ba108a226c493084b2df42128b7d1c72113244bc96312ba294454f89448c37124c5be889712e10c6e3a589dd0e9e00e4279801703861d241b1839f027213e427d841b0846007430d8613203a1c6c38e8ff116560c6a4eeca6709e6005c18e874513ba2a9631f8a6893bb13cc06d831d14ce1d3c1d08745002e070c27c84fb007a003c0e686d1023e375c38d871d003a0b1c4ee8dab043237dc0bb81a7055a015c2a78eb112ae141441588991e1d27762a689dd02023aaa54fc62b205d299e2798017063a070c53387488c6718cc3094a9d927a253c65888e094e72c944c14a6182ea074252fce351c9127962d386fc9383071c72249ad811a2792411c6430b2f2bcc4e64595829a22e2226c823089911ee4ad89ad13010c760e184f3002e374c13284f3002e1b8c01b803b139a185431f831c884b38e448b41c38b2a165c0e1803c881718d421241c38386102c23d487f921625c46b888d8867724e419d8986881713cc00b86df039e102c30a447b838613cc00b81c50e9e1d2c23d8921126a3f5c485897111b21a661988d648677243c46e828f06ca35c40f7cc6d0ffd071632084da83871d3c3a5897109e615f406d833b038a16542cb801703861a6418c8e67144207bc49a896b12de242c45e8fe306ca0b5c65d886083df249448d88b5029a21fa0e1c96f0d32255c490861d03861b8c0f746998d3229b20e2c33b038a25c219dc4f3002e1b8c31a8a5f0c2907164b784f3002e16542cb80db14c20cec51089c1063207144908969126a25ac46c890b117a0d9470d90190ffd071627980170dc607124e0c69912d224d44b5894711b219e44df82790f8f270454b433b8dc61f1c31f8921038607be19d81ee938f23cc4b5889111b107be49a89c706ca23cc4b588d9065e07ba4e3c91111d2271c46741c3838624d479f8b1d14e60d948164a739e7e243c6c688e88f8f1a64479893512d6248461a87c694c313cc4ab4a2185d6288234cc6410d3113be277892494bf072c4e64a519f32258a3dac03700761ed47244619838e1862525c39d1e71290616e8d74944f1a1447f464f931e260446188df1d26213449d42518c9e0942512c63719d5282637481350e91278633189e11d4d05160a28bb48917122c24385ac838b190c0e249f391fa2d6c47f49e585d20b124f1c01d016d051e0a38cdc8b230b8c58a85ef204616424eacb7d142e1e147538b2713c63f7a4e9ca171e1d1a6637181c48a9324c44838c3111a913be4878b23127109162a489690d32224c44f84ef0fd21dc46d2834116f6091445a49c7910a28243d448d1921e053c47b43b782960eda118ced906a608c419448a387ba184a44bca6d1e1e226c5748867154e300c4f188de9083108c30948378dc228920a7c2870682053a3fcc5c5191d08de0e382368fdf) (ReplayFast.packedGroup 6 0x20ac44c8fd70c761d4c04587510e12168c0f3882b11321cac1968519055a20ac44c8a0d108a25ac3088fe300ea01bc1bdc37b12dd11063a9808b0ea21c242d181e70a3225ac22080db0a0611341f88057128e0ab418c89b9865a2b0c30844419fae227442583f9063218421bdcc1f0d9a2e9c1bd8ba483cf353c444801b0c76079c33f874b0ea211044e68bc0888311042d18d4f0a321d2c38487510ea6246e4b98935121618445148a54888311040f3c75112d21d4c04587510e12168c3a58d4f111213cc48d8bc10a3225ac49a88d918b2251c30882e10026053431788470f32079c81080a2923725cc4b48bc10a32259c49a890b0c22210e5148d429083228c17188408e131c2442144418c76126a025c88b00961102481c4f909f6003c0e08e1490871d442ea47098e121c1e2a986328d3f184c383845a8c6713cc4b34499801a38521fec49907fa036c045875116b21d4c5e0893512d6255c45e897312160c6452a8eb1128e305c453449987fa036c3a88b590ea62f043848935012e399c59b814d0b5e210c503897314a6242a1fec7530ea20ff418c8709117a17544b9893512422e0c59e43fd8ea2022c3a983f99d6225ac2ea8957128e39047eb432186520c8c09a8ca0849b0d8c19181cf988a2d846d94151977a248206cc55712cd02d64868371126d022e3a8808b032e309c34f86770c761f9c18082eb059a27c453d800d0ea61d2c3808dcf035205d459b80b500f625cc1588ed909e630141968b8f114e22943f18a1709de319439640b593de382c4b989691cce2cdc06c80b501a62d645e0832106c61b5439e40d9966e255c4908b6101b22ef44828df5116503663f08a171aa5022e31d824d00161d444dc808b14860bac24d80d917c6373c67483d70842073c298801d0bde00f40a886a081b31d44126870107f9022e12683f907ae2b9c31d85ef0e02373c0e881a90cee1d2c4dc87510ea603642d182cd06023a94319808b0e12255c2af8d531206126444c463392e625a449a890b1a8a259a1fcc63b0c66246c1fc40d98ea218ec12689bf137214c438f8eb10e962cdc005875315ce17bc00e86770d421a7c3808075198e373c0e88037012a02dc0a084f916b22f044b485af108a210c50b8a07171e259406c892e937f0fec20e8ae707f126e627a824c8dab22ac369c84b0c2322f44b48ab5126918262ab893289332cdc3f1840792422d845de43f998a218ca126c63b001e2e4480287530ea213dc0278053049a1a8401685ef080212641fc86090da61b542118d8087f3290c1758531055a0fe4815835e849b1d4431d800f09ee13ec5ac874b1782014c5c8875300520934319861712d226e435586d50e0207442f7902b14323fac20383630a02184439f88ab109616bc6958933029a22ea308c94312fe274c473424d8ea218ec00784f709f62d642ba874b17820154029804f17221d4c12689bf0c220fe40af8e67022a0d544ea82af05d6271a1fcc30106320fe44f149d596b215d45e0815f1cce04541528d690a6229a40e789c792ae25cc59b8d2b171d09363a8863b001e13dc27d874b00aa014c0278b910bae1d4c14b85f7007200dc2118501138e0744521902b143210fc1b184250cee093445e893512d2236449082e11be909364a1898912fe09344e9c8cb125e0b8470f49c78ea214047338b590aea1d2c5e0863b0c2a1c0461385ef07c610fc38485a3054a04540a089570b5e305442349bf8c2a047c71549b98c661b4c20549ab86621cb2481c90f120a24644598b3d12050c861aa832087fb18ec2f786d50da62a2c80283d707f60ff401e8617003a00b40e88a4305d604244d5808d137105460468151137301d405b49ab89ea0fec298491b8e022a2a384c75112d1182630a870902b2074220ac1b1082a1adc30448979aea3cf464348918e4e1cac24280ef0fe521fe4878581121920de7c883a890472cec6d9873a8f932fd463e47b7859e053a086c529018202f428b810d1831049e4cb8627123206c474f82d1050e1c9c81788990fc6049c48c89971d3e06c46ae47a782e2385230dc4030a4e145c02b85f302f20a8a2f4c1850c5a1a144dc4413882610544d545a98b5217443494225844a0a2c34985d30fd507f61a081fc8b37190424d4599954e228459d459185c611fa2a2cc471ff5132e09d8492871f28bc4d1838f13d9124e2cc80a50b3511365ac8504884b18dc2f743a180f60bac52182af055a17ac0898516869f0bec5d8433b8e82007418ec07b060214a470080c086370ab467b807b1bb50c3e31a811f1c210a7e5c78a571eb90a161a08279194e0ed2122c34106e22bb407b889f0fb21f8c3b8829b1936315208ec7e301ed046e08e811b057102963a680a4848334a42f4889911c6237c46a8857137d08d636f87b6838718e454541a78d16316a070c19701c5029627981c3063a005c05286d701c22f8c11a8a5f034d08d62798017083e0c6a0d3c74f126a038427980170c6a029436b8be301b6070c27c82850846185418e823503a205c42f983e30e9e1d2c0d3850112ae09047a3855f067509064ab8e670a0620ac44c8fd6834f038427980170c6a029436b80db0386392430a831d046a07440b885f307c605d43388bc70cee26ec2a1874f074204bc5e4874b06b6045402b81a70baa1424212423589e6005c05286d701c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c60528471088d08665be8b3718ce266c4c4892f13222464360821898cf25c4485896f12421754357877296eb251c4b5896912de3dac4b849a192de2dd446c48a385e632622c8c2ff1341111e22388a30b21111e26286eb201200dc22347c7814a25ca3d4c63104f219e43e387a898b709940ea42178e161c544838217122d2fee2cf80150bee3bd47a48c29123a2fec49146018e2e1ad430047098e2e17dc47688cd120229bc1b8870898a70a1c38b82b31b5e0dc438883411f2606c46aa855711b5110631883f10881314614382db0e2a0912627c2db13620d042f4889888831a142204c458c9a391a595cb5916562bb24f6cef1150e140c4f688c29873155c1424c378ffe322a619c38711951e8e61988b70f4622c2619cc3305be0b744694c3391da0b844664c2992ca257c3898eee98472b0465a4c1f926624e454388b6960b2c144c24abd86822bb444c882b0fb22af47ff4b05983e25823efcb050fbe23b260fc8c712f638dc47e4c19918a25e44c18e3711f509861308c7907ba037a60bcf1512c91f260e7892112d222f4479893512161f2452a408f811e003a60ac3771241278e4f1853090eb19e43168aa710ee1e146818875140e1cfc50b85351621301650b87d30e5614f419680c3064d17ee2fd82c29807173c3f5816b0c0d27b64f688ba8edf1dbc4df4bfd9e3208d211dc1b10e2105162d781450b59070e17f819d038607e411d819d189d249e006892697f716045fd45958b2a24c25fac07105612fce038800e887b10f472c4beb8c6232c25eac3010a5a35a21abc35700e2035c1568325022a0bec768435786020d5a5e9c69517e516e632685b9170217cc228801a9793228439c4bc5898e04ec01e4bbd8ea21d544ce8d2f1285049e26e81268fa3250c1a086770d2a2f1c4ce89af113e1dc43e88363169a028e0828c1281431c8c328875680db0284051804100d924ae08f86171c2a3adc495460d801a002480e860d0be121c64388726977314ac3ab44a78c3e1adc25386f690db200444c8dc51a7a21b2514c03914510fa63ae83e90ebd2ec62ba8114975736f449a4ba98ce213143394ba78ce219d424b847c974b0d046994b8987820bec1e1830518ea0c921c9c39319512e1e294830100f202f25c1c03900760e9a5bcc847108a20ac50b8cb31b0a32d25bbc953129a03f44a74b73955e23bc79f8ab7116120a64ca894f1052262a5b5c953163e263a1d4c329064604d41d44b6390f616b24dfc4dd137d2d862c08dc296bb38341924ab3850e2aca5a5c82b1d6211344ab4b3d85d61f9c0ce8b271aa12cc66e68b2b947232ca593c2eb198600dc09c81d30901016e28f8cb30a060fb4031805b196d2bee02b82a715f61412592c21306512c8e2a9887116a5094627b84f5001e100c1284a1b8be217bc0cf8a1a96373ee44ce4ad3892e3764569423f847e1aa258acb8b12152c2e320890296030e241914af38c2a047c3754ad38cd2184a567c18f0ef12b26052896695872d0c45e88f311b22bb465d8fcc956b160456680f594ce03d254fc17103a118661ce839f0c3200f253dc0a514f619c43378ddf0056376253dc0a50d361a746ec8ddf0ce9299e39c82550e79219631d864102f5206626e8553205d10de318876d103207a4432843694bf24644828d05039e33fc4114a538c9621bc2018cef08ba16f45858516946f238c179891481cf039c0afc15f022928a601d83a893db0fc445c49eb8bda145a4eece7515a625b2414c829155d27566b182aa905320a458f49d39c2a0f7c30b49c78d0a2d4a4dfc14d0a4216d24d3c581191121b60d3875e90c31ab40ad47f78aa22842384c1b10e761c44369c8a70e1e3f2a0fec371059e0a1c0fe457985fe01ba089c1130af115c62b887f68d83157c4b2404b85f6120450a81cd00951a7e1968cb487fb01bc17583fc8cb737cc5dc45d997c6379430b45a9833a17b4246c01908b90cf6282896485330bcc5c0422588ca1b043314003942e283465a87270a0608b407c848d0eee1d9c0128793101e21b419e800300d20a6411285a90fd5000e00180450bb20fda19eca0d0a0612343e983f107ca1a4c1128069008a010c3f5865b067908965068503091a312c112875a895f000c021833d0a7a12bc23545ff84f2189426e8013029a16d442388490f7a205c57481e9087217fc65744418e4e269c61141e783ce101e3a5897286f71b4c44e41e780de0bfc175875101161ccc1fe825d03ce25aa12ec7331809079e03782eb12161ccc03782eb166e0bfc1fe81e7059a1c2431d875304ba1cac588832d0882229c3f1896f0d9a18540d484070a4e01bc677863b09ee185434f841d203a0ac403d837a88831cf439c8b8f1d520d8c35583f9976e1de212ec893140e09720f3c63b0ea61c2403782eb05fe1ccc1fe81e709e61d4427b83f914f600343998c05166e38540ba84410072108c30986ab0642168e196826a888305d41d48b5506560d5407243f980de0bac17f873307fa13d400741e780de0bfc175873307fa13cc03782eb0ea60c0416687090ea21ccc0e78bc1166e2e3c45288ad142e1dc44308fce80df01bc3a887530116079c220831907f111063a8874b0c761d4c384806f12d225cc49a8921117a2cf416b82e11216126c46c406f80de079c3a5875101b62f02037c1e712ae1d4c3a881e70882) (ReplayFast.packedGroup 6 0x11546ec8427099219d21efc74f0e9a01c42c786950cee25c44b4896d11e623645a18947126a137445a8b45199d024e0298092873325c44b48ac312690d5e03b852901710cee08a8e4f016d0be61b28e1e83bb261c49688c912823cd470f897c83ab25c403ac90b12da248446c8ab9126901c6038858f178e1a6c33b8b9103ba01d400c82f919ea1d3419d83990c9607543bc8e670aea2d641ab800f07b62b8c38f82ad00ae25a41d0c96712ae2a145a941d5832e3f445db8e9d03a90e6617c80710d3633d43a7874d00ea2e442c7869d0d2a0e641928b4d133e1de41568b59059a251c4b68e6712e225a445e88d90bfe24d21ccc69b0d2a01c417c874d09e233d419d81dd1722163c5e38c5b07360e643a38fd1007a1de42ba8357001e0f7c1f084cc86771b7c36e866b007a0e6c19142f985f21c7424442f983ba2e442c78bc70cee0be416682fb06760e8425e8197124e383c1968f7b11322d0c39644ed8a92247225ec77916b23f9c3934457832e05da1d0c74d00e10cee038874d05f20bec5c8807500320774038858f178e1a6c34a8677042a0cec75e87a10a32149c27e895716b20e842f68d6108ad0e764ac891f117624cc70f895a86771a5434d807103ba0be417d8215172201d400c839d0e3e2eec19d43a18be60f8c1fd8503001e20ac5fa88991ab10e765c88075003201c4710833b8e3e342217ccb9100ea00640ee80710d361a5443987230e9e1f9c2f6874d0ef214c410a845707be109c5ce8108842b13b425e81099d7a388203ac1dd00e22e442c7869d178e1a6c34a86770e9a331c03a897105f20c04280848902121c8c19d838313c6398c5ac8053012a2e1439381391132226c3a487e315d21aac5398f891d9e2a720eec07117221a7434d82eb091221cc3f38b271986014c59e800f198e0f840ee839d0a8a2ff20eec215007a1b7433a4071978e1a6c0ee8cf5198e0e841758a9b09120ab40388b3c87430e840ee8b910d36163c5e386950cee1664420891b12e624a648583711269248e38f85c092373a7c4b8897311d725b435a873b114a22a450b8ae91196056c49b8dcd1265232e46b8dcd11b522d63138b0e906f04040a98836908301ec2b9852513d63b622ccc1dd0d3633d41d085b9198e163c3bc85988b73084c0cb8b4d1d3a0ea22cccb591782399c48d43a183ba1a6c67a858f0d3a2f1c34a8677069e0bec156899f0eaa0c941b1863d12e507765e381dd069e07745e386950b320e8429287568b331d5c4b9807b0ae614942cc85170bce1c8c166896d039e3a7c7bd88a70e761ad44b8459985fe06742dc852d17010cf646e858111b507762c7869d178e1a6c34a867717220774244872310e614642cc822705f21d541568b5900ae01c459e8727113220ac19e865f9d3e197a2cccb9103ba1d5c54983830e4614b40bc8599167a01c4156832d0e5222643de88d91082232c5de8954908325b44b88c3b04f224d22ccc3831cfa073c7bb89570cd2155c2cc8e4c83bb0b3417d82eb039e3ddc74f86690e6a07742ab897d11b6189c2cc41dd9d3e3e4c0ee459992fa236c49189370d6a166239ace4d12bd19a63938f9f1132227c61e87e30ee2346435a8929122635c4470465f96b22f0431e8ed51a56305a31ec2e716b229622c9c62711b5163e06a858f09e6066a2c7c30f0c6a2bc4052869501aa1d5a187c4f30cee220c06a830f01be163c2c98f47123e23ac45a8727113220ac54345938cee220c06a830f01be163c31e8593113118f66b68d5311e1164e18788bd11e620ac06a80df0cee220c187858f1992255a285c82b0fb2142c5fc8ab28b1f249447b8fc31182256c6b6833700ca22646ba87d9059a0b7c169900b1ad2237448781791346197c2248530861f037c34a80d509f60c3c4b444fb814a136e1c08756861f0c3c34a80d5110619dc4b880a512e63ac42ea892111e63b2446c89470c621374817873516510c3e18780de88f3136c0c0430f9e7e1a6c34e863d1205077648f896312ca305c484895f051e39c206ac4fb139603540ee40df89e6005a06ac883178e035427980170c6a152c06f86d91376047a0eec69d1de62f1c27980170c6a163c2a684790cd221045778be3061e14ac0b8803d0be6054c0ee458f8b26163c2a380df807a083c06f430f801a072c187488389e6036a42ccc1313be27a20c0c03d0db229a2033c2d50a361c5c2ab8341050e2bb4595829b1132019c02f882b0f020fb42e68180825b00745c383010a522b2c09684f701291f7e03c8ee48f87154c5b0411d823a33923cdc4c313d10a6e51f829a8ddb0d045768a3b110518be2a883f10c5e2162102c80b101e1f0c3c18025040a160c2aa46c180f2306a33fc527014117964c1879b131113e662e85e488e31f7c45988e905ba2412223c8ed06e2240203fc4f300fd04f62948307193101fe00b807f060e221c585801680ff04f43a9807e8433281c411407f80fe04f43a888bd12ae25a449a8efb11e504f610c8b7d00fe029409e88f312ae22f403289351482248210cc75500fe005c052813d0b360864490833711e501fe00b8641014a15e467882ff09f61b0403f824b0dda14c4224841d0cfe003a03fc4fb00fe26442a68e2309f101fe00b85790c8202942238471005201fc497499189f6412427cc4f9125f164400746c1802e33c4320852b1205)) (q (ReplayFast.packedGroup 6 0x19dc09088ff11ea23ec53788cd11e23734389889b11262ba4503815b0e7223b42c08dba824302d4051806700e2163c34a86770242361c325812703be04a447288c912fa019416f85571b9a2cc444c851910561f64434850905e20f8c4a081570be5077e4bc88e10e6a23146e6806505be226441587d90a1230641f187550be624f40abc179174904a63258d870b1e2f1c07486770e261ad409482cd05e2055c31388db119622bc4698557113201941a0882b0fb20a8c5fc850882af1ad43898d8702ae26bc1a08cc11132224c5a48b4711b622bc4158a070aae0194284856b0e76121c1ba8cdc82af1ad4389812905e224d2094c64b15263fac5e08b591a561ce2093c0a30242361c05a806700e21a6c34a867712c6257c61488d70d6a189c660893305e238bc6668a30824302d42c786950cee0e0c090896312be256446b89450d6a330440c89330eaa256a090c695070602d4051858f00ce19dc09081270aae373444d889315d2281c4b6897111b21ad41598cc10df209bc0948755127904a6389856b02f63e7c39c8129149d049e4be88db12f21ad46608755126d04865ac872712e2224c5038bc113b902d603389728147163c03380710cee3a7c0518121016a049c0ab86770d2a163c05181210eaa18f205ac0a30eaa02d20abc997120225fc473891912ca155c14382d10e4e077c4e840b580ce1a541c1812101460eb474f858f00e219dc00a80b502ae1cf445388a511521f8c50b8ae9047623dc4c1890f11ba0a1c5f6423b96a625f44bc8c8d1291055e2c78bc08243055c09080a300ce01c42c786950eaa19dc5ac8971178225cc48587271b86226435a882b1832257a0abc695047604841b180a300ce3a7c038858f0d3a2f1c34d815704ea09643aa8b59002a2d945fd892484b30c1470683cb0502096438d8327133e1b0a13ac0a3060a2f1c0ab823b003a04841b1858f00ce01c434e869b0d2a1d542ba8b5917823ac413a8e0d06760f2c5ab828104b23e3213ace9f182e3bd46958ed4847704841b180a300ce01c42c78bc70d361a5433b860b0102192c27e8c0d07f6003c02a82190a3214ac4b98b5d0cbd086643483c907861d545d8412181460484093c64b0a4e100c30583e08243028c0338e9f0b1e01c45e380e90d2a19dc1c1875502423bd441a889b11262ba45038ed510fe04a439b833d06ee2c6c5f78c2f1249048634a8bc701461d541d6806700e2163c074867706160e0c74f80b5024223fc47a8a6f11de23dc2c08bc9153104861c1812711ba239409088d4824f0e0c74f8971024e25d44c1890f12961ad41be837f0432156411d875f135215ac5548414847709d41a38c3a84330df4393902f1b86226c26c883d15d22fbc3af41278242253c4a489070d6a1f0a090cc6509ba1c9c8178893113a1ad435e86bb0e6e281c42589130b622b346088120816b267448088e712aa2eb409389888147163c03380710d2a19dc0518383016a08640e784470476239c4a182db0fa21de211dc0670cee1a5403880a3070608642238dfb1dba19a449a42199d3e08641608c3d127a23b44698905050e0b4411d42c192e2086474f82c111d2233c48986b519810b0655682450e1223ea122c9af1126281c3e2873a84333a7c16040b5870625c405a82191d3e1224122890d11d2233c4848daf187109162448aad0a9229bc35a828711c21cd4122454989122ab47cf873518a61c22244cc3d126e18247cf40b59d3e111c2e685e71dba02d435a86691266234c48289310c1237340d8902f113210ac80740a38d2a019c038858f178e19dc24480a307c625c42a485cd888e3a7c2f385cd1db9111e22388e88b9b1ad405a86691266234c48286091b9a189c1be828703620b446e18db1205e22642e785cd107a20ac3f1875d0a1201046ae46698d6a0dc459088ce8bcf3a7c4cb890112fe239c48c894312ca155c31382870b760dbc660836d1b62017c35b8c208a931a5403880671d3e2f1c24489710b1e19dc475821991e625fc4738919128625942ab8aad0509028e34a89710d2a01c40338bc70cee163c24482190c9630342f981730a920d8c051824c8a9319dc34a858f04323a7c47588f31232250c55687d084333a7c10c8f488913100c4378527061229943ab42199eee3d6c0e78e9f1dde1ca43348e4d11261ad410c43df91ee230449c806511a104365a98a39183d019e1ef8489021a1d34038858f0e9e192c49a896912ce25b448588f312ae2364033894687bf0f7c086874d00e2163c34a86770e460b343a789710a9217cc1f1893516b225a42f385ed999e2d4c47a45e791e60d0444f877111362ba444c882b12da255c46c8f410a0616ac45a459992da189c46c45498b1e1a7427e81a089e300240068f67007a276c2784545919e2f8448343df87be1d3c29785448913163c3a686950cee1d3c2448d87070625c44b4896711b2251c49a8b53073309e410acb45152d043608685290911043634a874d042a1d3c038858f021a179c39182f50731043610a874f08aa00743a68bc7091201dc17a810c8a8b1a543a680710b1e0e62278c0d3182512f654c8aa71261122634a874d00e2163c3a7839888ab361c213c64b0a4e100c1f0c01915c508563a680710b1e2f1c34d86950e9e0f7c325886f0a4e100c1848c0d0be613d403b81730a2e135c0838b25042a) (ReplayFast.packedGroup 6 0x1b642b87990bba10c4036454580260b842e288991136215c3cc8ae91a4217742a28b0e8ac7004c17082790b8a1a0458883ef07e2226444d889f10ae1e6457487711a422c3c0a48545830610c43b3875f0f2626a40a1806c8833007420c88db11aa237c46985530b8a356c4e388d7113a0c7442589bf115d10665be8297003a10645ac85530aca158c2af831d126e25244bb88bf09ba1134170814d0026148443c88770f32285c6ab8bd900d9106600e85f70a8a24ec49b89310b8a18bc4e384dd1266226444e831d102e212c45b8c110832160c4ff454584f21b0436882e10ede25244a689c71132226c44f885715d21dc46908b0f1c3621340a4817903060cb45da8a9b06de1512368c8c3117e22e44e384dd168a1132360c279003a0c0418e8d0f1132226c42b882b15d22c3c54b8f991292253469081791d62407c659431d860214a418e86c082ef14840bb46cf92de18fc80046cb80ae1b2a366c4dd1afd1b2e1968ddc8a7f1b3433844bb818614fa215c4030c96149c22e8459097610aa34ec55f14211a2660685f30bde05c43808aee8c1f0a3c0d88282867323ec466873311fe189c344422f81fa313c47041519d3e29dc786822902ae054439a82790d3a155c30789091f2625841b883390cf614d4117469d921a25ec7a6885b180d08a61148905119e244c48a8ef91a2e2182114c69d1dba0dc42278f7f04511a767868e9b1f3e229c33d87e310be24fc4c988e305aa10ba34ac10300a11a2647688fb11d22ab43844669a00225ba137c67b04dd197e35c8de08c7b061446c46398d0a34a2304ce3b1b4d17fe4458cdf009e2bd467d45fb8aae1efa16cc83111620b6447445f997ee24aa2f6c2df1405016e2ab805a8bcf036c4788dcd11e9173e4b8892112d623cc342817b1ada226446c88570c5a38fa2e6c641145d15ce62b877919f2084c3688f03007a394c59a43e1921614a417a87530e462b5c329801d0ae623cc49a813312d614a417a87230c3a0f8446c45b7929a235449883e111dd000e2ab8002817b014c02780bc85d30ba45b845ab9a3a1caa037c2eb00dd15ce03c8529063a1d4460d4133975e25aa028c05102660022028c0510266002a2b4cd93058515262c583750e79144e1a08cb48a230bd444344f780ca2caa278c63f157d13be28d8b0889b317c4255c1970ef1121e25583bb1f660ef41b889a906861b2c3af848717190f1e1b78143077508f61758889027a14a43ef8bc3003a08f418e8acb005a0f1c75144a785d6129a244c2eb039a1222253c2c313fa04e46ea4489858627f422ac139012111363188b0e834305c40d0443785c2004c3b6843717f234ba217c627046b08d43878ab088573fbc51e44159066038a1fec5290e450f867c389ae811f0734047438f8d7a0dcc39d42ed8c720e3c1764003941a000c65943df885610bc28140fb8e2e03ea08ec2cf02390f2e39987c8879319644f043c389fe11320f5c38303d50cf62e184a683fb1c540fe433b9d323b52160ce990d9d0a1674c8b4e85071c5438840478b86011a140c6af10e909de16d828484eb04dc504426f8c4e3bda12cc7150b6d09160068c4484770b745d242258b96089211ac71713a1068e06e81a283e7187c34440e58af20ff206bc6d70cdd003e06b800e81a30344007405580aa003a027c04f001d0136026800e80a7014c007403f807e003a005c00b01c9002600480e4812300240484095801202520f5c8e1118a253c4ca81eb1279077e46a82e1189905de17085fe82af236c2ab88d682a3182449b414f807600dc2498234816b163c5e380e90d2a19dc0388067014602d4069864d029e25c43aa8af911e625cc73e8150829f39f40a7852b0eaa0a644b888f312e605464b686b5126a26bc4498a070e760dc4485414f92ae3dc4086c967117a2cc403288f281a719dc34a8bc701d2163c038806701461d3405ac95701a625c45ac80b50e4e226444d882b15d2043477089351d62259c4b68969128e160c2bf862507da048666e8a96821b399c2828abb13b102d65ac872701a625c45ac80b512d23fac44e884b155e0dec073cd87128d02d64b48971113a212c5ac8aaf128e3b8449a80b516e5034e5ac874f17821c9c4498a0712e227744b940b588e20f7c32681d912e2034c2f680b5113220ac6ce40d3821a24da05ac5ed1132226c44f882b15d21dc466488b3157a1c5c143814f02f236c402f85f30eb20f8c54682770a0616ac2fc40a380ce094432680710b1e1a745e386950cee13dc27a8741001e06442f9850d0a26144414c8b81059a0c0c051874d11e625c4731801b016a0d6c7ad80e70e5200dc44c889f05061f8c3b881f3035213bc485892102a23d8c6d18934816b13c410986dd0d4a05dc1b181a9126a26bc44c889d0fc6212c6728569121a241c4598553137d028e033864d09ee13d400781910be614345c08303053201c434a867712e6398c479890b12e224d41b8824480cf028c05a84550d2a1a6c5e3858f00ce028c05a812101a601c476541298e723d4c74240d38a4a15cc27a84f7001e049c06985c109d612e425f89e881a7084c094810501a60c8c2ce89df0f3504a6609885909863c0a093c10b02022c92090c1210d2a019c3ab41218d2a1a6c5e38067014601c434e87551d160bc41c28e2f1c1a04042fd83ca816b02d42c780710d2a))) (q (q (ReplayFast.packedGroup 6 0xf8c7cf8d55013e1a2c3f9409f8e7622b43b888a710563e7c6e2868b12ae140c28487670f2601a404f8aff11b1055e5dc8a428173019c32585f10bde067c0cb81ef080200b41fd8a29017233d4007832481733a7c0448c2b00ce192c2f885ef033e065c0f78017003225cc49080b9039e055c33886ab099212fc7af845b0a562d620f7c01719b2396a05cc921002e25cc0fd8c471bbe12046158e9f039e055c19880b91a32258c4be84190fc1055e4698905127a30f430740b99d3e0cc405c88e102ae1ad47af40b99d3e09e46398fb514bd022628081510c961ac426d808909ca092c171841f0db21332044c6b11b0e05444b8864b01122bbc2b18b3712e602e44908b1d039e05ec49a8ee3119a23a413c81ef10f902e606d84fd19b2328c0e840898d62192c6c3815109b6102c20e8887059a25c429786ab0db600f40aa80b901b6022205ccb3712e6248449a8ee308e9022627e804f181a022422180b88817176430b8be3081618347d684fc8d6305443258067002e1abe2f885ef107e10041fd84ba8cd3271c39888988c331864490465b8d362f1c113862f97e63c1a30cc3370d05179e65a86cb1965167602b8ddc88f713d43bc821309762ea423d459385d612242ff4507826a002227dc7790426272459244bb8ce219cc262847c88f7269417b447586d62b940bd88ad119a1dc4605426586460c841d482650c290bde7818322845300ec01b859c82a311d427f822912e6045c6c382f702a23be4486890501b6248459b8dbc85ef13fc1c08755002e2d644ba8bbf097505464b9871512e211d427f8229022e361c770815106320bdc33d847b01b62eac490447b926e15644794151802e05442c9897888eb11ec27d875512e6045c6c3852f0a0e294c437830708ea0bde48a893f089e23f4471871505ed11d643783070a5e25c43aa8d87121619ec4b981170e2a11d449a85598e2a0dc46d38a570e7511d62018a5312e6045c32588ed067236f419a84350be611d4490856f0f1a35f2283c971022e361c484896112661c5433d83711b7a1cec49088a5142e26bc28085e689f707a44ad447b92e625c408b8d870b3e07a423d890912b2258433d87c2897725c46c38e991d8239aa114c9730a02155c25d8d871d3225c42978f2d0c1608a225dc9731b0e14bc1c08f2d090f23cc48588d918a224d223dc4fb002d10ae42f83f58b323e720f4c1e90c161d5a102c20507e90e8617f8b8083d321bc3ab8303003210aa096c3190259045e61f8ca500c730fc4b980a512ce25a44b781e90cd225c4036867b0aa61d3c49a8063121614441628ac3117a23641758a431112146468783a1113e015c3b88ddd065a3022031c969187e25cc05289670aa625c44b7867b0d621acc0f4866900da1aac49a806311b2106c490844d0c2a184c20f88d905aa09e415980a512ce154c4b7867b0852074401e8175022e26a4406840d09fe10d44b58c350822196c340889312420fd43d289db09760caa206c0a509f9018e61f897103d219a479f893512d225cc05289670aa625bc33d85f7117a053416b840d0af6255c6878e67160e226444e889f07420f8c42b884b0ee2018c57385b50c2225ac37a86f30b06121a206c969014a259c2a988f30a8a227444f884b0ee2141a162c61905e62d02047c2f11bde103420e8e2d0bc20b0c162808f007910d621a8dca889b00ec01b8493075510d6201877902e217ca1c6c94712ae0856584896a83d3156403689710cd20e340f480a512de259c4a3896912162d0c49a867b09ba10d44798215003622f44df88451092285c57489c7089a25ac0e188d8886b251c49a8b4312de0d041678287053610d40bc8eb112ae2c1c5848c4912d508565a18969128e25bc18083fd1d6208544ab8b0716120f8c573896a886b25bc4a38969168624d426e867b15be226c44e8ae9109611344df88d9027a22f20f4c6ab00da19a42ac81e90b9a3ac41c680a512e22d6410a89851272252c4ad88dd0cf62b7c58382790c62226444d83e308f61ef4574844d0be6185421a817914b9085649a894712de2d6446c82790c6219ec10a41e9928e25a403685650c5e07a445e462f8ab224d20f4c6ab0cd217340f488d8882319ec5a941e992e2148426e866900da1aac00982e10c62184c30a8411035207a22b2c2f507f9158e2f981711819156e18283fc8ab330fc2a8c74f12e510e633d841a83d310e450081e88a8b2bb46d38b9a8a0f0b743558341029a38c41de83630dea1d242be85b08833285c65a42bd85c209e4400886d078e26a204ec89f0f7a1f8c3b881e9057a02741dd414386ea050c71843998aa22daa036c06d187e1f1a036c96f00da1d3c283897280db25c4036896f0d5e3292036c6690c6a2df432086cf0c3a01b44cc898d12a2238c4bd893f130a0e644e3406d8cd218d45be86410d9e18744b8806d083223744c08939189e23da20cc8d9083215142db855312ee1ea447a45458aa624da20cc419127624c43fc88ec883309e42db8215842a2b7a036c6690c6a2df43678641003a187435886b3083223744a589811272171403688c1063a2d6423d868080db190446e82790c6a26042e28975052e187417080130ac62d642ab855b0ab2151454883430ece1d7c3c989a902861594400880300da359a2b2c1430c82237417083c70776243c1b18c830901) (ReplayFast.packedGroup 6 0x1d54017c02f126900c60178a17006224dc3aa806b96b22b52018c957142e0cdc65a402f8f9a285c14489af06d619dc7d881fb005e00c42eb813300d614fc04f895f0e26170c3f5409f89e600bc3a88a1716862bb2035ca17066e13fc6558cb500d614fc00b406b8ea225d2018ca17135e00bc37782890f9a0dac6358aed091e292407887d700621dfc43586930cb204cc33b89fb02f2309c7d8865d0e6639f414487ea806300bc50b89af0cee2bb41d68297059a0b6c018806b11ae1e8c46f852915f901ae50b8aed135e19dc017803105ba0b3c1668653013e1d4403583fd121101ae79f83fd12ba2d640358016813f22cc45d88c318b20a62018c2dd059e285c27f8cab0062027c3a888c0813f1d445ac89811f06005c6c3806b9346270471283d717c900c616d875111b900be50b8aed0f9a0dac52480f1135e123c7d8828918d61ccc3eb8337013e010c3bf877b0eee1ecc3e587910f3a00c44b889b1027e2c4c16d82dd00d617ec067802f02de1fac46c85d5166e25ac45e852d053104fe0b3818b15da03c41b589711b4e2fc409287fd005e1af450380cf0a6e2a02018ca17135e2bb424787cd06d62924078828918d60cdc3eb8fb1013e1dec3c8877f0f66010c33b873309fe01ac16e89fb02f2059c09f8885006225ac2308e7c827f15b40c5409f853a0a8416d816712e21dfc4d8809e822b0bcc6fe411389aa15fc2d640e18bde33ac35340d9882e12b4259853a813f1ecc0c5409d8bc23d62049c00d0975009e025808f004e024c0ab4027811e009c049c63f1cb9009e0478e5d12e22cdc013809d17822d64025808f12e6024c07f8b3717822d644b984fd013e1aac131409f8c26185420e805503a23e4410883551391024e76f8a57171d009e025809d011e25cc00b80db0c7e0c640ab8971074603643558c3f139a18540498175039626ec338818108e6152c2a386a9027e009c0b0409d92e2027c04783190032012c31f81570a5625cc07086ab187e185404e80db139a0e8c04981cb137606041ae854b0a8e11742df813e813b25cc07086bb0d7a1aac04f808f0632012c31f8157166e24d44ab8615035230ac4b588d9117a259c485868504f218b41b88dcd013a0af2070c09f011e0c64025863f02ae2cdc4b980d90222038449a411192521cea070c8a51152285c574896b0d0a2cfc46540d992e630ac59b80db1242073c41188a5115a285c3b889350c720cc4236404b8eaa012a06ac6850e4e224c503889910561ce439e8a670d76048c4d487f101aa120c1f5846a81ab1a0428480430fb9012e025863f013f023c72e404b811e3974047804b114a285c4b8896b0d0a405a025c2fb0e4614bc02586ab0c2a357c2ff404b809625cc5e080db1242164c412404b92e61ce439f8b3706c6012a047c9730102027c06a808f0eaa2f045ac8f7d01a3229450b80d0811f020406c82fb01aa192c3f3809f12e630fc3aa8d69011e2d645e08b370bb21ce421f88a50326225206ac64b01b2020417d87e7013e25cc61f801701b61d546b48921011e176421f8193166e242c2ea83771f3d023e32582fb19e6067c06a8425011e127435340d9813e054404080d901b624843d589710e1a255c47988d9117a25bc19b82df00ca38ca06cc957013e054404087551cce25c44b7867b0219027e04080d9013e005c06d830f0702248407181790f561c344ab88f311b222f416f87550d3a25a204fc081013e036632582fb0fce036403385f10bde067c20083fb044e18bc01640d98c960bec3f38d6901b2176420e843f0cb6109206cc64b05f633cc0cf87551ad20354212808f088a3fbc36c8be281ab192c17d87e708020fec113802d17e6377204fc0810c9602241c0809f05e21d5473380d51242255c47988d9117a17b44b340d594621abc666869b1c5d027e040864b166e1eac49086af09fa2f1c60685d907f610fc0078d6917120862044c64b00ce1aba040c089013e192c04080d501b623cc4ab893512ce22f41a08cb511321f6406c8bf9047503564b9892112e224d41b588f311b218244b7408181aa027c044864b01c2005c06d830f06b6038c2128081139a20fc0ca88330802291c338802d0a96150c21f86db022a13c40a9818081c3027c4b980e1124225c449a836b12ae23cc4b388d90aae09da070c0d50112027c32584fd0d5e303433b80b5178e0f8c1fd800f072606041ca8325065a255c4798729113222f406cc82b00ca036428440d5813e02241848a930ead027e044864b12e6055c615809f187e035406d8921039e2cdc59d88a5115a285c3b88971126a0cc45ad83b504f2238a06ac64b02ae25c459b8973013e30fc4ab89290e76229450b89670aae3e52068cf9512e1027e04f87568173163c07089cc813f027c32581970be2035427e409f8c96055c04f81cf0112006429581ef01722a4c4e685d9083a107c6ec811304960ac4118819f018600b4068803d0db604443388677081d092e1548bf3178e17c2118c01903de08c2089cb3712e60cb415281130be617c421e8677178e042c491857d1b4108c6158819f106600b42d485bd0b7e045204fc64b0112006429581ef02ae02e44b98cf50b72176420e803f009e015404f41ef89ce100422e409f966e0c2c615829719ea08c41328f91064a00b40e88363106e03a46e58971022a1aac335854f084a)) (q (ReplayFast.packedGroup 6 0x2e1918103009a0e6c005416580be0bfc0118bc1005625bc3a58117015625ac5be85c5151e0f22055c6411416070c2f9843f08a2091202fc57d00462f0401f890b005625bc3a581170c8217dc0ec893512e223cc33d83410a8a226444d87d90fc6219c1678d831a7e0a1c02f80ab1a06198c33381650ba2174c10f82bb031601043b240ab82f225bc0118bc10e96259c49a84650a6a119c39785c50ba625ac2f985f120461284016821b03161eb43ad80410fa9017e0118bc100561d2c4b8893512ce23cc2a288990fb215f401f890b050e0b3c69f8d83113e1dc444d8867068225bc33d81170c821c2c3318adb12d211942318467043e059c2c189bd12ae0de445e814d16be33741de403f8c821d2c179830d038e228c1628237003602ac2e687450591008e49a80a50eae25cc44189210046242c59b803f0ca6037c0f388f301e21f844528d6b104a06a435581e11c8a01fa01fc8831242008c0528b370eae00540f380de804702943ab802312de037c31d81e1039a2732011c20311b224d40528973110624841b583310afa017c01180171cfa25b42b286bf19fa229c452885f142e03c454888f312d60bac43787e7128e330c59386291baa2ecc0d681af12d200fc2c3841280bf080c46c8935014a25cc441892106d61d5c31d806f11e6017c07882db0aca1ffc3368968840713cc2cd819a8403375479840f3829a22f202fc8d9126a029406d897312423d6c1b580150e1a255c4b488f30baa32ac2c3858501e20b6c30c85ab105e22643ff827301e6017c2d28201040620ac1f3454792e22b0c4b44539866225ac2e28e390a720f222a1c4731375139e6f589aa808f011c46c44bd897a2a6446a43d592d625c472e89c7159108163568b93037a1a1c10286f884ab0b8455b84e702920f541a1875f04aa20f2273cfc90e51124e3428279197d0ac615682ab1ac60ca41589049020600240058ffc88b31b2c3954379860e0ff217ecbdf11420de212dcceb0bde117412d8a7d0d4d096e2f7845d08b21a6c6424245848a06741d0803b003602cc17e42578c9a00ac0abc0a302ad047638a811c840f1d4404081f58c96149c273416d80ce11ea01dc19d0c9a0bfc0fa81f904b6070c66b8a9b040d00de01d8037092505ae0b5816d04ad06de3c387b9036d14fe73f896e8a6f1e9c2f844998cf6126221cc90b126a23644b78b43087114564c188c511c2191c49e44c9899223ca1d3cf09074d13c60398b271ba9139e2018ae289cb084c3bc44cd9b8e1d143a384cc897f0c0425f44db8e9a39721d3cf25074d135643d8a9888b7100c437864b15c6145c128845a8993309446c445583621152260c3970fde28b225fc07915c21de2244c4890ef112ce01d8037098112b64b589a11269128e13c876e893313745b18a98892b22f449a8807128d056653f8159046d11d623a88d2891f1de40e689d28887110c3bc42e58e820c0c437801b087e0b9465c447991b2251c314896c88eb24c4318894088db251c318897088b702c400c44559a862aac62a4445822a32e2221c1c10931058651e8de302c2128a21fc19d19e20bfc5738515055d04563248114887b1de40cb85f2886b20cc2fa44258d5619c408b441982661c9a0fec1fd1269103e35c8c9e818b205440881f302fe0094062875c8817275433843d78d6a28ac60843c58fa6285c5ac8adf0e4e1cac29e853b0d1a1a2c07783d3095a30021dbc1e9011d0cfe19f83b6875341444b643a381aa262a07dc8391132229c29e853b1716224207bc2cf01ee1f8c07d423585aa08d21cac3710d6a23640d882d50c021b4c39d41fd83fa23ca1c9c8e101fa237a1aec6450d42286a19accf9092a024a163c2c708aa0b0a16fc67509862e9a16cc64308f10b5e1a682ac81ab155c34288710e4e224c50387a51546035429e42bd865a067a134c55316a61cac29d853d045a12140778ce684c32e0c1d3826904c10ac601b803905ee0ea2154c55707190a863098ff507ba223a104c0f1114907de1c68970834b0f140fb81f9038206920c0c2090e4d00ae0c086410dae18540e081c5005508c62f983d713dd060632080a50e9a1b5c3a785cd030204f45ac8307110e3ac43a5897104622db463b86131bb2035c33b8969126a242c4b3895711e62d4c16782870682226414d882b02f231242814263938e2532118ceb1014a2d641c64181814a259c36b85cd12161d3c49a874d12d222f416b874d0c821b5c3a781c50aa608c413186110afa39243a5836312e226fc4a381810736387c49042638aa619044228a1715da23cc17f857912e237f4125c9c712d508c6320861503821de4733402b8dae185430980a517462b4c6ec86710056311a10cc5671799067e0ce82aa832b2a6c240817103a600ec12f82f683230bac679416f8c6e10d4380833482c310d436b81e882af17c40c8877882a7214c44985df0e5205e41968e6e82a319346fe413f87c6145a035c02f12e604fc50b874d00d504fe052802f12e503c601787c712ce00bc4b9874d162e285c56a409f86062e02017c09f005d033e14b82d9119e0b4c45740318ea624d2017c969066e285c50286330fae285c19b8289052e0c2c0188017005e027c4ab80cf195626043a9898716b635b44c286771c4a038c0bc883305423b3430589d8819f027c0178a171e421d4c74b8ad4813f) (q (ReplayFast.packedGroup 6 0x26cc3558596809725c42be80230e9e2f0406d892112e60bec05c896b0d0a012c1968359044e1ca423988930fd202cc550854d00723c9c0618fbb107502ce011874f178202e44b8897312d61a14025822708e60cb40cd89cd05f6036c490854f1a76395c5b788330ce61aac66f820f0ee60bbc485405d8e662f0402e8883124101764b88733178201fc46c862d12de045c011830b00ba005417d885510ee223412e802716ea294202ec97101fa25b43998bc100fe2364316811712de1a140118b3712d20bc42e7858710aa017443b8957181e22244a3404b814a25cc4b5897101fa25b401182fb0096187431f8f070556251c758805702f2255c1f88a131881018660789688097066c05280e505f60aac4e6818f02e2012c4e9402380462d0c030889910f2200449a800111b2008c5e0874b12e209e44b3857d15da23cc4b485830afe271c4b584110e4e1cac4b7868d0d160d1402f80710eee1d7c485896d0b321e0c16a865f13ca3eca038c6350dae39243da8be315de2db46ec866f10a219d418b8ddf03720742030c061126a000446c802317821d2c4b8827912d22d0c03886ab0dae166405988f306820b6c576889b113e2ba43b886fd0b4e0ef2059c0b300462f043a589710002018403886d70b3219645e586ab12ce25a42bf85831686021c2eb885f0f7a24d446c8279052e04941a1805f075e242c0d88b5106da078c0c687af1351049613c8125109a22f4280894717d62d1439540b380c2008c5e080710dbe1b7401e874b12e2000436b85990cb22f2c3a286ab168625a442f87e311b224d413b823511e6242c4d6805f117a0494604407180462d0c03080871782217c3f1874b12e2000446c89350afa1d241b1827711e601c4196833100be02cc490890b1bd20e6c16a842f007a25b431a8aef05c627a4721407180462f043a58971126a000446c8b4300c215f43a4836304ee23cc4b48087105609e40928e1b076a0ee445e82d50b4a12fc485895709fa06e42818a7b07c62f8c0388fe8824b1ffc50b872a8167008c5e0874b12e224d400088d912ce2d0c030857d0e920d8c13b88f312d2021c4158279065a0cc402f8921121637a41cd82d5007a02cc2d2814d117a0c0425f82ad12ae015c1e140b387761ffc4028a1710962d4c33b86f10ce219bc2da84e508de331c733408780462f0449a800111b21d2c4b882790afa25ac62786850c5a23cc04387271136227c5748771167e2c3c355874906c625a42d383b90776017c813408780462d0a030c02317821d2c4b8800111b2259c49a811712de19ec030896b167e171443b8a170f0a3504393406180462d0c4b7867b126a000446c827900462f043a5811712ce2b7c44d889f15d21dc437d8f4d12d2160c2d3846d00c223cc28088bd05c230240a4834300be2ed47d9890a80c309e416d85a08017041402840018016008c000896b0c9a2f0449a8b43010e01840698a8b0bde23cc1f18aed113220ac3ec8d8312160a6428685191ed90186043802312ce25a42bf858317821d2c4b8800b000225ac4b68935022e25bc33d8b531132226c3ec8ae910ce2cb45c9894708c63cfc45e806111e606740594061829a0b742d0806119b902ce32682ff07421f9c01d84510be5021e0118bc10e9625c4000896b0c9a002c0bc803512de19ec0118bc1001600044b5864d02f200d44b7874b022e259c4b4857f0b062d0c4b8896d126a1c9c0ec889b113e2ba44338771172606f40b38b2d08c6087c4a3818b1e7e1eb43d988bd0f061dfc0a68271049e0d141dc403581a617c2000c00b12da0764011896717821d2c49a85c3000225c447986850c3e26c41a088991136224c6c5885710be2ba43f48b0d0dce12a40bf89690b061e1c4d48813016600d438b8a0e806b00d43e5896d0afa242c0db86050c0e1aac800870d024a021a059c3cd0eba105c14688190bfa2202000c00b12da008c4b38bc10e9600040bc80ab92d219a44b84005800a377202fc32d066237744908005872e28b434a8a1880030a5c005896d0b86175c0ec802312ce2f043a589350afa25a44b88b430b0615fc1ea86850c3e19a444c889b1126215c42f8ae90fd21e9420787870f62204c000890b15363b6c196810f00be062400281690ed2059c04386ab10320364302408783721d2449083630625017e10d8d371fc20d7a000c02312ce25a42bf858317821d2c4b88685001625b449a861f0bae0f5444d8ae9081e1e1c3d88797113e1dc444c885f0fc6215c33485c303b215f402f86ab0e920d8c000834304461bfc2d383b880031c5c0c4881f036a000415f8087056d017e38b86031a6e06d2005c02317821d2c02f804d001625aa026c19d0155002e0118967009a14d4320805f14160bfc2be8bc1007e242c015896f0e96045c49a85d70cfa2c4429c8899124220ac226800b05560abc66b8afb03f202cc00d81038af6255a005c023178200ac4b7867d12ce17143a58117009a14d4588889b10ce19940fd889d1096226442b89350afa00fc48585d70a722484351845f0c82017c505851905fe05e40c781990bc60f8c0058cf512e22c0c4a3857b1e7e15d408184cf0949040e4b48af71179002e7cb800b0559013602f857d00462f0401f890b005625bc3a5811712ce24d40b2818f033206744b58b7d0a72171449083c9089a0cb45bf8cd11f2e) (ReplayFast.packedGroup 6 0x67c39e836301f60694449889d0f4a212c29e8aaf0186241c4da8c14834b271c0d240fb8b02157c1cc8917105603ea0d2c9730abe1cac393822d129a244428d8b791569067e2af88a7114a22ac4158a1710960e64557826281eb019c27f80db1242067c0d2805512d2157c3a980f5120e13bc48b40f581ea25ca0d2c19f09fe036c490806712d2157c4528a170e4e1a140d287532021069600b80e512e1067e27f80db1242005c02a89690abe25340cf88a5115601ac42588f901ca263c02e8aae833f25cc48884ff01b6248407ac05d1715019e02a894712d625a42af805500ce259c7f2819e80cf019c4b9855f0b023b9c0d8851b163e209c506882b0f4a211444c853d0b5e1c9c39581a5023208b474f80f48363241c6a18930834b17dc4b984ff0abe271c58881b1034a245a0d8c5810e2a2b346a186c91262209c58f40678abe229450b819f00ce259a0d2c0e50289067e27f872b002e036c7ad80e51dbd019e2af8973114a285c20c86590e561c9c11688ab10961f4c2c0853b0a7a12140778067019f25345578ce680cf157c453882b163e251a02ac96912e6157c27f81a5002e3a7c4b3858100ce27d4033805512d2067c0d280cf0dde25cc27f801712ce160474f84290abe24840d888991126227450387a510961ce439e8a671dce14ec29e8edd0962048c2e189a90f021e7c02480cd004203ac0cc85b08363019c02a8969033e06944b984ff002e259c2af8cb5065a06c42438301056106c627f81a5002e259c4b48973196a0cb402a855f0832019c0cf80cf0dde160474f8e67037a070c479873d18be0d8c1268325041641246684067834a25a40cf8753019d01564b4819f034a033c3a98969033e069406786510dde25cc27f801712ce160474f855f0362399c0de88f300aa070c5cc87390e7a0a1435583631902019c67086a50896084413f41c38abe2294455884b126a000e2d7814d0005015627f8e6712e6005c4b385811d3e21a436a8b990e7a0a1462f836319022f4c1fd82a500aa0c920d8c9730abe1404243414591d22bb448240cf92e613fc00b89670b023a7c2af808f004e2da46df8287019e025c4b8839305a20e8c35a81b108aa3e84135873905061a34345834911560df41bf8bd1176a0cca067cb69050e160474f855f1866033c28e8065150e11a43fb8b310d06209c50685db04560d245038845028a263a0d2c1c3034a18fc0cf896912e613fc2af805d166e07e410e80270b9e036c101841f083a078c39c8c5f0d5618545d3821103a1078e27f896912e6070c0cf81f9004e173c06d81e312cd080e6f386130c2e05d435586d91b1e168c58041f98ea606920e1c1a5033e13fc3a9808e834b067c4b4897309fe157c0d28027090d06964b984ff0abe0394243419f8386080c1078b3712d225cc27f81f901b6259c2c081c3052e067c32a83030ea6087416c87230712078c39c8c5f0d56184c20e844901ba0694192421d92d2157c07f420f92e6067c10787531a01083e0e182039e7e06f20fcc921038625cc27f806b114a017458a41c3833e13fc4b989690386005c06d892100ba07e407288f283f325c4485896b17161a1481e41c39e7e067c4b4897309fe259c2c081c30ea62cdc0f1873d06c6080c0fc88f2840725cc2c08b15124107e64da834d20923c1a0f1c8a5142e078612589708387259c79f896912e6157c0e18581116223a44768843156d070e4b4897312ce195450582ff0a3224d42af890b1a860f44452419f92d225cc27f855f1dc2067c3a981bd006207144b38581038622cc474851d029a0bfc15e8ac4838b005c04588f283873b842af85811a8622944558a17109632d455b832d192e22c20dec1bd12d1067e0cf8756837b24d477d88bc833f3b8432a896912e6157c0c683030a32017459b819f037a34ac479821d067506f659b8973037a25c20cfc19f12e206f4479419f833e2b9c2008226837b242c5cb88bd050e157c169850b0d06211c4538b33068e051653381448113029404441678056059a030c58f00c23b3471240f9941a285c3e983ed0a061cac56f83e501f21dec3bb8761103a12ba0dbc8bd128e236431884a2836b036c0ce80270b9d06be3558612835b152453389a8833b166c00b419994461e0c270418f8a4e2f720c6c7550ea6027c1db418b8a4e116a0c4c7170c3e217443b8a3516a20cf45e74167814a1b5c30a8613083e10745d3816584be29820a4c0a502ca2a6c1578149021e0e5c6bc8a1903a6014460941659ac6059424087450cea19c424b823e82cb05c40e94149814a2a6c157810f1d463fcc1af88730dba08cc6bd8672824b0e5c5db40b98cee389201bc0370e9102ce1ec85ee80c3163c20a405d804602cc02e80b917820184479819b0c6a2bc2030c0b301722f0406d89210336012c092897312e225bc07888a5183a242c2cd80b912e602cc5e080db124203c443b805d009625bc09289710cf623640478061128d0176092802300ba1542092c75300450176025805c81731d3c01140b3804613cc3a78bc080bb01744b5404b80461d3c5e084f300461d4c011874f1782036c490819b12e6012c47980f1114a02cc18786350be217bc4198ecd011e0bb40e2890b19a610944d940b380461d3c4b98bc101b6012c479819b0b9e166c48580230e9e2f040cd864112e6036c49080f1114a))))) (q (q (q (ReplayFast.packedGroup 6 0x212c44c882b11362b1428285030226122c075811900ae0f3c1578179017201a466e878f0f3a20743c1875b01aa11ac359836702d5028600180a512ce01744b480d10e9e0a5c4b883a91e5224841cb80a10abe32d444987a50a7a14ec44c885f10ae0b0c0d480e50a360ea44b6896b14e228cc725866907a6031406c40e58abe32d456288991126227442b882b10be1e9442585031896158429d853d0226122c1e783a912da25ac538811903e606ca050c2f505e60282068c74b000502e64a0893b0cd224f2050c003014a259c4b480a1128224ec49e88ed11a6061433440a18f46000c052896712d2157c03388991136227444f882b15d2212c3b88971183202841a08cc90c9e17a445740a18abe22c446688f90a3a053431382790d0a08642da82550df1019e5a9872b15da289c75040558abe250449d84ef1261009628180d31a59000e4b980031cea015431d80a100ce25a42af802500061d4c27f805d126a23cc46c8aed17fe1bb444c88bd12d620ac28881450d1102864b9802500aa000c329849b1ce9019e4b9802500aa000c0378e74800701543a980550dde009427f897312d224d405c896700ce0bac06880030a3202847584003852e16042af80030e7a1ce453385490d56039442285af18860ec43c38cb50f2201a2072c5810abe285c3e981a48007157c45288ab1096000a068c06f0abe191452185191a560a5c2af85811b6e248439e8a670a920d8c068832d196a2274034884b0f1e310c3c140d1992e0652034c8991126227441587a51096141429e8ab719c6010c034406792d2157c4b989350172259c2c08db71242019c47940cf85161d7205cc055004a13fc00b80db01ca24840ce801480cf16042af84ff15da0d0444c889304d620ac50387a50e7a299c2a4853b0a7a31a41b184b1018626943c189a9136e202c3cf87f1005a03540748b2b0a12033428d83cf09060a341fb866108d501564b484ff0abe0174033801712ce033c72e8055114a02e450b87d30e5614f41968c6080ab25a4012805d00aa019c0678e5d12e639d42af8f7d0e7202d43558a6f01a21cac6558aed065a248461e8671169a0bc4518820b00a60f6c4e740d189fe005c44c889d1056212c4b88aaf0d6a253c6c38c18819f019c72e897300ce0d8c17380251cda02e64528a1700ce25cc73a805512d2157c4908f5d002a027c32685191a55019e03389690c7e18d427f855f1d6207da033c757004a13fc4b9805501720bc4391851900ce023c1c081b512e213a40864067804a25a402e82f10e46146403340b9838e1d5c53c8641038e047c7164055804a01542cd84ff004e3ac402a805d12d2019e4b884ff0abe0e344a38aaf108e21144158a170a061c9c1f180b880ab01744b984ff00aa009c03389dd12e1019e27f8017004a25a42af88a7114a2d2c50b845880ab009417581511cb9009659b84ff12d200944b380db002e25cc2af805501ca1d4c011829e80ab017427f805500ce25a4012896700c2036c49080cf12e5018600b80db00c1033e2af80d117290096033805512d213fc2af80cf004a18d47588d2a804b25a42af8973019e229450b87270b021f4c29d84850e5608b429e80ef1156212c453885f00ce175c07a8123079e009440783f70a362abc2168d7f132a09a421986e482473a7c07a80cf114e217c41588a512d225cc2c0853300ce015427f855f0a06146428d8ef1206e241c4a7895311aa0e0c35a83c518c503d606788a710562294033805512d2157c27f81230c8a157c50b8a62819f25a44b9858100ce01542af80cf01ea3acc659850300ae0f8c0cf8c810ea60a120cfc9731d3e1ce43558fa710c60cec05a85ef0bea19c4326883f05f60b5a07ac96900aa019c06785d709fe157c59b80f50cee38940a2c3e302473ac428140f592e6160453387390e7a157c5a98b23112612c43d2853d02461e0c4d4880b0f3e242c5c580d50a1214141e784830a360fda06ac04301da0332067c9730b0213fc2af8827141a20ac3d2884511321c9c39580cf0e2a3a644838aaf122e03943a98144819f08b429e80ef0a76121439e873914ce048c25889c280cf01544b489730abe019c07a89670b02035474f80cf120e244448980fb0a36170c66a8621104e20ac59986c70d1e1a4450387a50ebe1cf4533853d024626a2067c96912e616041d6855f033e229c45288ab1056285c3e9884b0e4e1064395853b0a7a121432c80ef045a033c58f894f0efe170c3fa878104b20a1c1a5419f92d225cc2c0855f0e721aac0cf882710561e9444c81a58a761c9c0d88418833f25cc4b485810e721aac2af819f034e069441c88990a761c9c0d8c45f0cee19ba0d3c58110521ad41cc41a592d2157c4b985810e72067c32c8acd14ce1bbc0d2894d1316146c1f68a450a0626a41f287f1101211ac29d8b230f121a4c44e822d0e550696566858114ce13fc58f894f0b8629143c38eb10521067e0418b1f1cf503564b480f512ce019c02a875301a903ee4838b1f1221035607d85f712e616042af8217033e03fc39c8a670cb203540d28399122e209c56686c8834b157c3958727045a1aec4e381a7122223e45668b67138503564b9858109fe085c2af80fb11322274415884b07322abc4a688ef01aa27b446a83051932146424f40fb92e616041d684ff0abe0a5c17d80e5042e) (ReplayFast.packedGroup 6 0x18fc3a58971000a059c01f80a509fe00cc37086e3007a00dc6f3841d0346019a01bc00309fe1032019c0a5006e185427e81d0804b000c03689690dde00fc0028003014a259c2af874f009218d4320871d0e36009402a801d0dae3924019857d1132224c44e882b0f4a212c07d853b155e117c46a80d71b2a106c803892102622edc22680bf178a31c2024c0030e9e25a4377805f00a6012202fc03f00d2001400184ff006e017c5f18aef153e08c2034c0030dc6001427f805f0bf20c043f381d113a5019e21c892080bf25a4024c55f009100fe0028003014a13fc3a5874f0e8a25c401f83190c7e3cfc0b381170086372c80d403f80061d2c4b8874f12d2157c01f804900a7013402e80030e9e24d44a388f30682032a024c4ff1d620e3201fc03f00061d1430a800309fe0014052804389fa390a01fc0030e9625c43a387450e9e0014052896712d2157c31a86410e3a1c6c02a801d1fe200940198899113e20ac3b880fb007e24841988d7109da2c7c46f403f875600f401f900702ba342a01fc0d70ce211dc10980bc8067157c65a872700ce0cb433b840a804b190431a811708322d1430e863500a5001600180330e8e000c01280330e861734012800509fe144475880030e9600cc3a1805d05ea02944b4855f003a027426384c317c6184c6ca871b1a1e226444e882b109614142d7805702820302019c025000a0bd400180330dc2371c04e40338006010c1c881b9004a0c3402e80a512ce25a42af874b007e00cc44c8893113a20ac3d2884b0a76117c0244053826612f2024c005000625a4012805d0abe0e7c6e382f5014a13fc5528eb1003a14142d785ad00ae050426780b7099a13f4210805280871d240014033814a3d5c0388ede800b009400180a512ce25a42af874f008632d4393832d0cee1d2c0198a21153600146698f570dae19c2019c9690abe000c012874f00861d2c05289670e4e19dc65a832d12e200cc7ae89c705e6137c750883f08c1010e44e884b09fe000c3a78e6700ba25a42af8610804b000c4b4855f00ba012428c80690e9e0dec01280490e3e000c3a580690e9e02944b389690abe3b7c65a8033065a0012012c0490e3e01a400180a512ce13fc0128a5b008632d419682ad192e330c59382008087012400180690e9e146402e89690abe0dea012c5d700921c7c38d800300d213fc298874f0852017c28c805d014a259c4b4855f00662264021882b004900ce65a8f5d065a0e5c0198a2c8087157c27f8899112620ac3d285050a06367c582853b0a7a010c24183cf0b962f5c3c0828b11e501a6024852f128e017400180a512ce25a403480b881b3157c6118aae8197000c052896712d202e62af874b196a0c544b84069809214bc02e8003014a259c4b4855f09fe0cb43a5874f12e22abc423884516961f4c02b853d1bba030c5168f5a80bf012400189690e1601a44b5805f0a5e02e44a3405f80be000c024851900ba25a42af874f126a03cc562405f8006017c47983410189017e052805f018b1d3c49a40b99ab601b2034c0030e16012428c805d014a259c4b4855f09fe175c05c8069065a0314298809701422abc423884516961f4c02b853d1bba030c4798a2d066e2482062c969000602944b3805d0092146438585d7017201a42af842901421d3c49a805f17fe23ca05cc00300db1d2c4b840698abe32d456288991126227441587a510961414281853b0a7a044c2458aaf00860f3c08c83f717ae202c3ce881d0f06035423586b303fe2b6a024c05d000602944b389690abe03443a78069196a22744258971155e012405080970a3a1842024c9690abe034400180a512ce01a465a89711132215c024870d0e1625ac342806d11e602e4062829a817301b4034804912d6032c001874f06b60e5c052896700ba25a42af80d1196a224c3d2853d018626dc1b080e911e6226442b897101720fcc38682b30e6613fc0c38fd50eee2d2c38c8c9d0ff501b606880030e9e02944b38069196a25c4024896b0d0a226c574889910ae1c2c27f82eb148618742ef8179055e015c5a58c9d12da24d446c815b00da053c0a440cb92d2157c02e80d1000602944b38069196a25c434288930f4a14f4061889910ae01243858a2d1242155406580d911e6290c54d861d15b103662af8685017209ec0dd80c58bbe0b343ed40b98d0a2c344b6406980061d3c068805d014a259c4b4855f065a01a40558f5b1d4228b4061853d0f4a25c444989c681570cb4052896700be2a6c0bc80b880d30cb4001874f00ba02944b389690abe02ac422897100d22abc41387a50a7a030c51689211eb60cc41758869126102ae19680a512ce285c3e987270a7614f433b845f018628b47ad8f5714862a6c2f5843480d30cb402e8003014a259c4b4855f12e22abc0348e37068222dc6c3893080d3028428e8ab70a0a167447640498092034400180a512ce32d444e884b12d201742af8971155e2264415806911e638dc050c0e7117901a600180a512ce25a42af805d01a232d444e884b12e22abc1758869128d012606889710752000c052896700ba25a42af80d10e9e32d444987a50a7a220402480a10a76226442b82b309fe23cc1758a430c3a01a4758896d12d632740558685161a392c46c818302fa0f3c5ed829480d3157c65a88930f4a14f4024853b113a)) (q (ReplayFast.packedGroup 6 0x377450b869e807b13fc013800f00860914001874d12e63a7c4b8893512da0e54485403382aa023405f40278086009c001874d12e613fc019803d01b6173a01ec027001e00cc5368003007a254c4a686850eaa16da01ec9670aae00cc01e8027001e13fc0248f6f0a3e22c4457844112e101264b38557006600f4013800f0092085425b40498aae23e458488fe8067003c01e8033004e000c3a6897309fe06742cd8967070e2ddc6df855700ca147c659882b11322bb43aa89d6807b00cc01380030e9a25cc2968751007a228c680403d80061d444b88755004e00da019c0030eaa000c3a888f3004e13fc001874d12e600f4296804d01b6259c0248032809b000c01388f3007a14b43a6802500930c1c64c8e5c807b000c3a684ff12e225cc238803d002e036c4908b1d039e01ac3f088a5009a1c5415b89b3009205ea026c91111661a140328896807b00f44b340498d5606a46eb40438ea2000a013c043004e259c02480030eaa075c01e404992ce155c001874d12e61d54243404391e6000c3a680490c6a39f432686450c3a009c4b3800f12e6010c4b888bd05ea1d5449a89470a26226c574889910be20ac2ab88d912da09dc13c86b506c61bf416183df1499010e00180970eaa010a024c0030eaa2be401388f30087259c00789350aae144c44c882b117a0194282851f128d009e00187550ea213fc007806101b6000c3a68973008625c44908f5b004e1ffc264404389fe005c31a800f1205009e27f8a1700d627ca007c4ff00061d344b9852b001e21a43a8808f031a3274013804312ce005c06d8921166e012408888a500d623ca024c6ab187e391418781ed01c5010e001852b0e9a003c0c6875109fe009c0478c9d1e7e00f201fc8271056281c4368a1d071e15244d4403d91e622f42ab8065126a16ec485400f80061d4427f80030e9a14ac01388f309fe000c3a6852b004e003c01e8f5b1242009479688bd12e20a24032803f05ba13a46ba403f80061d344b989d71276228c3428471190d00f63aa8002804b173c4b9400f80061d5427f80030e9a14ac3a8802701b6259c2ab800f12e2060444c87d911e63cb449a80030e9a0d0472e88bd1146138c485400f80061d344b984ff0ea214ac01380db12ce155c214859f004a36fc4eb800f12e10096001874d09fe1d44295802701b6259c2ab803d006e1e8c47f8025128100de01b88f2807b000c3a6897309fe1d44295802701b6259c2888032806f25ac46c8c4f126900ce2ab8486804f287c013402595da0d0444c87d9004a08ec015c63d12d500964b888af0bd2230a007caed1126281c44d8ae9072609e41178277131640941ba83730c4e056c2b587830dfa1a2c3ba4007822e353420c40058a0e0ca2001c969000602944b3805d000e24842af84ff006e001473389350c222b042fd4005801e00dc002802501a2001c4b8852f1e5a01d2007c03712d20014012802b01a2001c4b884ff1d62003c1228074801f157c27f838c800f03444b880030e9e24d4012896d01a2001c012800f070613fc7588003000a398c02e80a512ce25a42af803301b22abc1a18847108a217c5a583c5180603e2019c007128d003e27f80071d62034401580030e9e25a42af824503ed001e068802b00061d3c02e8025000a25a42af84ff000e045c00785011cce00cc2828057005a32e42af8971007e10ac423402d803233bc6f6400f81a2045c002802500ba25a42af84191132217c4b8800f0a5e3cb41fa400f8abe106444e884b007d001e00384ff0006029401584fd007a1d3c012805d0aea25a4280864b01a62db40248ce10cde00b40598d7b009e003c01c815e807b00ac001874f004a0174052896909fe010c27e86df0dba00f41cd80070a02192c06980490bde0c941ed80dc809313fc733855f1371001e00180a501a20094002896712d225c4485896d12d60ea400340438d5600ac002802512d2157c021852f0a020c0479684190e46226430e82428087000c052896709fe399c4b4855f00561d3c019850500ae01743a28f6509fa2cbc6028845007f13fc7338610806713fc73380d100ba25a42af8a0d1056211444c893512e216bc68d9002806322bc17c88d2800f1c5c2af89c709de1a1430f86691132226c50b8db11a1a05a442f8ae9048e0a4c1f583f3000e1d7419e8189104226a4356858308d62c8a015c025000a25a401580310dde398c48588f307aa0ea46cc403192e200c40158005004a25a42af8e63121623cc1d4828714d62bb2015c00300da23cc002890b050e00944b6802b1cc6017400180a512ce25a42af8037126a2bb41a0889901b21e044a385cb1e7e02244b7402b91e622f400180a512ce25a42af8e371056226457680c4804b000c3a78049004a13fc73389690abe00ac31d863f03ed00ae024802b004a13fc733805d000a000c4b4855f007e029436b803300861852024c02b000a000c05284ff0c6a012436b80710e8e00ca024c0030c6a01243a7808b004a13fc733805d12d2157c02683e30a0628344228610809b13fc733855f03260dec393404980061d3c01580250006029449a874b0a8d00ae01284ff1cce000c052896700561d3c024893511e613dc45e404981160132015c0030056009427f8e6700ba25a42af874f007f0dec20c40378e9e000a012c003004a1d3c79f80250006) (ReplayFast.packedGroup 6 0x1bc31d85650b36008c4b487a5140e1e8c49a88f30aa600ac029407596a61ca447b8341127101be036875680a301b403780510ead01b6036807512d6022e013805f0c6a123a044c97111b211b446c89351d82330447940758eaa00fc03a88f3004e149414c87510eaa01341c1897300fa25c401384bf05d61de4163896d12de05d42d98e53012101f601380a309ca1de402d845680db01b42c44077804e19dc2b9813280eb1d4472e406d92e6009c29280fd00da228c4b6406d92e603f44b686850bae009c3aa8525006e290c244861d05d21f7c03c832d06a605e427c8de3027d01164c38939130223dc4c28e3d11b90016002832280830114020406b969a304c09b8105001101a626986b70ded019e67a8405095617d2032c2f70017002c19540618682047414381da80a30e1450a8d0700a226d202fc403144a18dc02f816f0a4e058428b405f84a2100c51286370be6017c0d08dcb074a28f4287806700ca018403b8f4f178e371c3c640618c6e28f41288403144a17cc02f81a11b96143c033806500c2015c41f877900fa31d40878329059a19dc4908d7511e5019e20186a10e0601dc24640658a1e094431b840300ca096c00c80b103c90196287863700be094451e874d031a21bc0328309016202bc0538357178d019628782510806289431b85f300be06846e583a509e61de451e86eb20460384114807d03de02b42b840618c6e320c2b4405f880610f202dc6730ce23c942628d8e80a72bb451d8341053606ec151870d0a7a14ec13580ed0962014a02ac65306f100f61128204804301742d7401f8e720eb401e85e5003e154c06f8966803f1ce41d6803d0bca322406f896712e62bb444f8771113a212c44c88570e721aac39e837514ce0d047be877d00aa1e0c3e78053003e0084074814b04922b142d883bd099e0664218826d00b61914714405ba02604cc73981850bc5015652286c51325014e57688930f4a1cf41ba8341035a1e7c29e80d50d060a34066404d8a4a0a643a6886f0c46081a024c213169a2694049403f926a00f601e875109b500f61a0874d12e6009c2928751007a07643a0829917023a7c0268c3f009200fc4ca8559122501363268156807f1d340138525007a0a6474f87410ea20d044b9804d1192245c6fd803e809b1d344b98341004e1d4401e81d90e82149414c8b811d3e01242e58c3f052e11c433d8da70ab2226444d8893113e22cc3ec8867140e1dc46ff814309e62e4c160838f12ce119c23285351352033c6d84049946e113c463803f8ed63a6a01ec0270ea21d344b98297007a00fc389817b124213cc0b6858911b209bc4b7403f807a009c3a8874d12e6149414b899511c209e40218921007e13cc2a7816d15da30fc4c9889b0cf62ba466086fb0c3a0e0c3ed84cf0806188c22e403f8e9a25cc0138751132a23840218921007a0a5c01f84f302d9010e0788c36807f238416d8995068230fc4c9867b1b4e330444c861d07061f6430d403d804e13cc4b6874d004e1d4474f897302f6248414b8033122e233c35a862704de330448a86770ef2084c0498671134a0c82019c37101ed009e0018956801f0b8c1ee400380061d5401e8043004e003c01f82eb12e224d44b5894700661a1431583f112ce37342ab889910ae20ac62090210a1100ce01f803d0086009c00780030e9a25cc27f801701b60674490803314da04cc61f824080670074175874d0092164c2968032809309844e681cd090100fe01e802709fe000c3a68049009a14b4180803f002e036c64c8921039e013e49a896b1216236419882d5092500fe001852d004e0c04391861d0e9a2cdc021800f12e6259c2ab8e5d126a25ac485894719320dc434283f111b237347cf8dc11a1a0b5444c86bd0d76162c38785c90b8e00fc3f187870ec21424020c04105710136024803d001e13fc7b8804d0552259a026c04900061d3459b803d09fe25cc06d81cf009a01fc256404d921624d427f80db12420a3c001874d039e005c024803d0086003c02686ab18da1ffc6b888d90c82375c2a182a0809b000c3a68b3712e613a46de4049808625c201ec04312e2003c024803d0c6a009c27f8043048a249c2ec823102f2000c5ea8c2b0e9a25cc2cf8f71166e24d44858947117a23641b88d2f086e11b413c80130f8220b43f288031152206c0d583c704e6044452a838f096a016c2c6403d804e003c27f8043048a0e0c01e404980061d344b9800f004e01245ea804312e213fc00b8967126a155c73e82450706025c4b680a111b21ad413c8f5f1242013c5068a17009a32d41968ddd032a015c1b185090e7610c4575404f80061d344b98e7d001e13fc00b893512da1ad446c827900860e0c0138877114a056c7a6873b0cee25bc1b1848109fa27da024c02705d6003c27f8043048a000c2cf80490c6a35a4679851902f2013c4b3804d0f7625c449a8a75117a34bc46c404f85d61e2a024c04312e224d427f801712ce003c0248f710099012601384ff05d6003c02182451aee05e41c18a5b00061d344b987bb10ba22940f587130d6a1cec5728363124212040d481d304ce097c0248a950d4a231a024c02709fe0bac6bb8179001e010c1c181df09fe009c1758a5b009101360138a0d142e179a024c02709fe0bac6bb8179002e259c6618b2711b237546978f310f76))) (q (q (ReplayFast.packedGroup 6 0x9c319805b0e9625cc02d875300160144031800d090d018e29980591685016e01384f300b20174004800b00b61d3c4b98b37168603fa02dc0510012045c006857680b300240138751022e0144006805900be1d54044405980121d4408b8051001a1d542bb4051804e002402c80511106259a02cc677026618d426c405180a21d344b980270eaa1d44292800b001a002402c88a915d2016c529893512d624a44b788d9050225c202dc0510eaa1d440048117001a24d446c897108da2a9a02cc00b121601443a689730e2a1d543a88009022e0442028c00b004e00244858051069e1d3c4b987530e2a045c441896700b225a42c0807d17cd016633b81330c6a286a028c05103ce1d5a028c00d0016009c09680a512ce1d2c4b480510aa6002408b805d00b225c476089710aa606da02cc475126224fc4a088b70a421262028c9690e96002408b80a512ce0034013805f026601f443b896b11b224d459f8970801b009c004813d001a33c421f857b0af21464292813300fe017402889730e9e25a44b3807d0aa625c4029c845008901460048027001a10fc03f896719e2149402e8579022e04cc005890b0e2a01dc39c400d8c82009c00683031112110a025c00900ba045c39c88a5142e25bc4b88b4315bd01162d685af09ba1652011c8f3126a35bc45e400d804e1904022800b001a1d344b98009004e1d4408b8b370222229450b81330e520cb4320877904ca07041068af2801b009c279804b11e60024013813d0016242c4b3813300ea22643ec8471050e227c3b8805100a6227442587e3004625a45a1896b126a22f45cf83411b0635145af897304a600340c3874b176a25c2029c2b511e625a449a88bd029a38c2028c0090016242c4b3813300ea2274425889b10ce22643ec802308e200ac3a5811712e223cc14380510e1625bc4b58935117a198c4f383411b062d7c02c821f02fe2a0a028c7e31aba25a409989670aa624d445e861101361eda015c8990fc6002c238890b12e62cdc785802b050e111a025c0270c82011602f8442805325bc4b8896b128e125433c862b09a9003608d836f0b550026001895700b600343bc8c1309e62d34061832d12ce00a4005804b001201143a78973166e014c0288cf880a719dc6b98c5e80a325cc02586ab08be01442a04009801a1de45a6805b009613cc4b38c1301860cb400486770e52224c3d289690e0e14f2004c00d0ef2084c616805b009613cc4b38c13018633e422f85410fa6211400485190a522d0c3084009801a1de460980c309e6259c02d804b19f2117c2a08789113a2d3408280090072336402980670052145c15387230e0a07844b4405b801a1de460984f3169a0414004812b00a601ac29285c10eaa011467a849d092233e2022cc13169a0414022405199da1ce2024c03712e100ae62a893480530fe4006c779001a13d418f84f30a0e00a425d802b037e012438086d9016a401a024c00b00560e2c59b84f312e6003428381bf020e049c4b384f5063e030c4f482df08be12e40288bc10a821f4c4528c5e8057003418f84f309ea141c01484bb026a002c0158ba705be0194514400d89e601243bc8213164a00340498ba9037e2692006c779164a0efc3bc8b250cee0cb4109800d009213cc1b1835100b6018c4ed86dd05be01963a5900701a6095c03840638096002c4b98b371b41016e3bc8b2500920d4409389a509e6014c109800d00161d34514847d174e2164015870100a23c94803805f09d5014e10984d70669012627a8049069a3c1c5928072809313cc4b3836300161de42728b25065a33d41aa84fb0d56277c015812f073625cc59b873b114a285c3e98049066a33e422f849100a2012c58b853a80a314942e040498cee1ca2015c9c51941002e005801f89e6009a005c01f00160bcc013827d0ef1002e00f83970e9e002c0158125169a304c10989c5020a394c50c804586a20122005c0270ef2007c3a58397008a002c1658a4b16aa344408282750011002e00f874b072e002c6bc82f501221ba409d81b8801705d40058b54808b007c3a5874d00c6259c3a78397166a07346bc84811c0a25c416682f500ca13040fd81730e3a0cb42b785f102660114753807d11361ffc4338d2713ce193a015c779004d007e00f82f1004e0144437802b0ea601b4656805300b60e0c0d4897300ba02a202dc86f12e61d0445e8e7d00ba25a44b6897116860f5c4a34053804e028c3bc821300b5014600f87530056397200fc02b12e6007c680801f00da00ac01382b300a60f84028407d942e2d4a028c13312ce014403bc8a5142e2d4c4b44051804639f4099897312ce1ce42f285530e4e2274425805105d619fc041861100df148445e405180a225ca029c02700a611ec029806d0056259c33b80751126281c01389731cfa008c62f877880a7009c17580530d2e33d418d4053804e13945d48f0300ca286200fc02b004e007c051847b0ef201f40cb8bd2803f01b43ab806d12d225cc4b385810aa600ac029811505e62e0428c8e7d11e624d4576834111262b145038fa30766007a029c0270c8a014c17587e70ef1014e0158e7d12e6259c2c08553004e19142b287a311e624d400f8a5715d9014673e893512da27e44798ac7135d00ae045802700560bc46418cac8057259c4b9806d00ee014403a8893004e) (ReplayFast.packedGroup 6 0x2c052819b0af619fc1758006806700e400c8e73005e002c00289210a66011417581030042149c521861d0ca200cc5be855301561cb444c8893113e215c3d287710c9e177c2ee8179055e2a6c03d835f04361de4043853d0a76058c1e7848317b500ce00c811705d600e4739802f000a25cc2c087130252229c42f8603035227f42408139012200ca022c1030072001a01ec03d000632f200cc0390032005c00e802180162d640058003000a248449987bf113a212c01788bb029a399c0104019803a00e400280450af6149c00c81f5009e0bac52180330ca20b1c0b8817503920abc54d807b13920e9c50c809102923c92027c039008a00742bd8007800a001c011c00b00ba008a022c0450072013673e8973000a248401780df12ce012c4d38934809700bc4b38553000a24844528a170f7e24d2011c973000a30ac011404792e6001401c800b059a0bfc175805d0047008c5558b98808b00e4002874b008a0bfc17581d4808b1d2c01c8047008a1c8c2558acf0cad01163a580a512ce007428c84ab001601740178553000a3b7c44e884b008a25c2023c2af055601ec05280051d460d7c27a88730466024c039401d8016009c18e8079008e00742c88778808f01e4294830107fa002c18e800508a62dc41578df90a2d010e0a58146807300bc00580051242000c01c894712ae24d402e803503ce0cc445e89710a421254422884f142e1dc431c8c0912d610fc46c403f805e154c615890b0016001449081dd00621a643df403d8006002c00289211e5e0e7201cc319000600bc00580051242255c49a88bd1112079c16682eb0eae242c05282f912cd00d611e813d025900ce44584f1198500b6389802d191500be0058968804b002c4b480a500161d2c56189708017009c3a8800a8047001479d400b8a4a00143a6800b004a008c14c87411216073c238802e8047002c0128525000a1d34011859b193204f448581cf059a00be0028f5b0e9a25cc490893511e622f40fe802f1b22026456e40258a4a1d3467883a11cb9002e005897111b2001449089350e9a25cc02188f280170014490893506621d344b9836b0016149425f8025148623644b888bd0c6a09e41708e7d12da0ed4016c6b51ea9009600289210e9a25cc48587150441002e49a897100160014490874d12e60dac19888d9092625aa005c93500162364002874d12e6149416687230cae0b54170890b0b9e08f445e400b80161d3401288891cb900964b8874d000a009417581cf0016013c490402580161d34002802480471d3401f8dbe801714943a6897314a6017c01f804d067100263a5874f00120acc00588d9014a001401180b50c9a00d42f7883319b2130c084402392e21d344b48935128e18940028921014a259c1d4896b16860f543428d0d113638e440c83ef15d2032406386b70241002e4a3874b0e9a25a44b780a5000a248408b89710c4a13743a78935168619ec273400983b20acc002874f000f1d2c0ea4005804e002400380050016398c49a87530e9e25cc279804a80131d5449a80078006255c01683ad000a00240058007004636d42034023800e008c01e84068047001c02a803900ba002401685d7026600cc0028b19075a002c731890b0c421d2c4b9837100463e8c0a9403d80720174004802d0bae04cc002800b1cc6242c1b889471b4215ec11c40398ea2001e01685d7000a136c4b4800912de00b401985d7007201fc4b8861f008e259c08b84ff000a2c640058e6307aa2d0c03e88991136224c40c80071a1a21dc42b8867048e1e943b48d370079011e4b8802d0012387201cc009005a175c5be8009022e25c4019802d0016011c4854033800a25b2016c00512da00cc01684068067009c01689730e9a02944b380050012002c08b896b12de25a44b8867b00fa217443b83f5165a09444a3402d8016242c1b883ad000a398c02888a7115a1f643b8802d11e60b3c0198060805b00e401380090266001425f802d0af6109a016c3ad0016242c1b88051114e00e40138009026612fc42f8005003632e401681170e4900b60058009007204cc0028027097e006c65c8947075a002c485837100a2229c0028039004e0024099896d10be0024399805913f200b202cc62911b100e6001895712d60eb4005890b06e201444528a17135e016401c88a700b623cc292885f0fc6002c4858371000a0e844b6823511b1016e1d6800b12160dc402888a5142e26bc02c8039114e217c39988f30eae00b6002800b001212fc015802d19723e7202cc0030e66001400481171f8e1d442f2807d0c650146002800b1cc6002474d82850ea2017201cc00312ae229450b87290e4e0cb42a789af0e660eb447980390a4a149c02882ad0eae00ac4b54051800a0bfc23c40398c3a1c8c00282ff12d6062c1c187791a6200ae03d835c801b10445688eae800b002c013800d00a2001433b805b00be18d471283ff0a6e24ac25981d0800b016c31a802700be0144006800b0ef2274c0e58563080a143439180051c1a0f043b1400580b618d40138051001a017c4e9800b02ca13d43bc8537003e00ac00490230ade0012015c02700b618d4006805100161d4c34483ff12ce1d2c02f801d00b224ac25981a902ca074454f853713e21c045f18423007228a404a802b06ae0404085832680570174015807480b7)) (q (ReplayFast.packedGroup 5 0x6a44908be9010a008419787d9162605fc0c3817906ca1c5414e804100ae205c017801d00162e2c1e588ad0ed60c1c3b88369067e2a241da825306222ed40a0826d1e7e1e5405d80b703e2251c1f485190022187421d402192d6005c48580051242008c5c58021114d008e011801c8043005c4858019059e001c0028b1d0fc631540d487d912420cbc1b2801d00162e2c1e588ad00421dc466540218c9a0014490830703e205e4589401d926a001c479800d000a248400b897112160cbc00e8c3111b100760028921003703c43ff4017802e009a00cc00711e5005e00388f3001a25c4006800b0eae005c00d83790c3a1d0400c8409005e002c0028921014a259c02e8553126a03c4422887712d6170c3428d0d128e2a5c03483ef09ba010c2d8401b802e102400e80170036013200ec02f002a002c0028921014a259c02e855301e2014a00dc409027a006c00e4019802e102400c801b12da0076179800d0c82056200cc13d12d9005e00c8529126a005c0528967005e154c00380051eb62484006897105ea1efc44f87711f8a23cc46c803704f20b6c1de86830282015c3614017802e24d40068971000e0014490897306d60b9c456877111e62fc446c4019802e00340038005124225b4479893511b225c4016802512e5005e0068007002e017c0244017801a001c24786350091005600b88bc801b1d2c0028921000e002c00680150006255c4b987151216003400c863b000e00bc00289210aca24d447988d9117a03c43ff855c801b25cc00c800d0e2a166c485400d8032166c006897280331d2c026400d800e002c002892100ba23cc1048b38801300244b64007803a0034003801b003200e40028921004225cc73e8023005211140998db9126900a600c800d0046001c01781170056251c03780288057003417f8007003619343f3803a8047002c0004021801a0bfc0038019007200bc00580a512ce1d2c49a805d0aa605445be807d108a21dc5d0814d0b5e005e2908946801b00343a58039000e11e401c8019001a25cc0058047004639f4002805d1e222294453885f115a1dc47a880171242145435f804b033614fc42a81a912d627f424084a7005606446668b831bba132c6fc8ea308fe153200bc61d0c8a1c82006c00b0eae00e44b680a512ce25c40178553000e24d44a388d902ee22f2003c039000e008400682eb10de005a010c0390af6005e00b8020801b001c01c8297001a109c0e2803c801b00cc00380191856242c017800b000a248402280a512ce0774018803f001a24fa022c00b03d20202019c0070072000c213895e800f00e44b6800712ce000c01940078072) (q (ReplayFast.packedGroup 4 0x259c0068035000610a44b48971002a1b32007c009004e00140068035091100364b680010eaa01740038003001a00043aa80170e26003c0098629000a24844b889690d6a13742908010802f154400040118e720bf445388a91156205c574884b09a22fbc291400f917a00340ec85f7000e009c0048003085200042ad84bf0cad0036000874f0bee001c01380090002236472e864d05c9002e000875500b900260138009000200343a7859b0eaa25cc005890a801b001c0068001000a173c2a8400d8012000431a800308521d543a789730016123c485400b80ba00144908b8b114a03c4479400981be00042a8800b0a3200043a9800912ce154c2c08003000a24844b884dd165223ca005c0010ea639d43998001000a397404f8ec68013384c00040038006009a003c7530001000e4a3800312e600043a98005000e017c444830305f6173a003c0030a4e00043a98001031a3972001c74f000324d400e8017121600044b98007060e000c4ab813d031e0022003c02f000a248400b8019065e242c1b288bd00362dea000c017121600640028921065e0d9400e8007163a0034017871500021fb440088a7062631fc1738ae503f622f443286ab022e06bc1838887001e19d2000c01d001600040068971002e242c00c82cf000e001458e87e318aa) (ReplayFast.packedGroup 1 0x10aa2003c4858715000e000401380090eaa002c002892106ee1cf4455884b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h43 h58 h60 h61 h105 h107 h113 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z1731,Z2615⟩,⟨⟨(R Z471 u66 66),Z3833,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1212 u72 72),(R u6 Z1909 6),(R u62 Z2761 62)⟩,⟨⟨(R u70 Z661 70),Z4062,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1417 124),Z2130,(R u128 Z2887 128)⟩,⟨⟨Z856,Z4140,Z856,Z856⟩,Z1555,Z2385,Z3380⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3670,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1067 6),Z1784,Z2650⟩,⟨⟨Z552,Z3880,Z552,Z552⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z2792⟩,⟨⟨(R u7 Z697 7),(R (R Z4080 u43 43) u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1475 u89 89),Z2241,(R u124 Z3098 124)⟩,⟨(R Z892 u66 66),Z1581,Z2437,Z3445⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3757,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),Z1828,(R u124 Z2682 124)⟩,⟨⟨Z579,Z4024,Z579,Z579⟩,Z1353,(R u71 Z1997 71),Z2818⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,(R u62 Z1494 62),(R (R Z2302 u41 41) u61 61),(R Z3236 u64 64)⟩,⟨Z928,(R u128 Z1620 128),Z2483,Z3514⟩⟩,⟨⟨⟨Z433,Z3789,Z433,Z433⟩,(R u71 Z1150 71),Z1858,Z2713⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,Z1392,(R Z2034 u8 8),Z2849⟩,⟨⟨(R Z791 u72 72),Z4118,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1533 u126 126),Z2342,Z3321⟩,⟨Z966,(R u105 (R u65 Z1684 65) 105),(R Z2565 u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R Z1742 u66 66),Z2619⟩,⟨⟨Z501,Z3850,Z501,Z501⟩,(R u57 Z1223 57),(R u6 Z1920 6),Z2766⟩,⟨⟨(R u70 Z670 70),Z4066,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1422,(R (R Z2142 u41 41) u58 58),Z2908⟩,⟨⟨(R Z866 u2 2),Z4146,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1563,Z2396,Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3708,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1799,Z2657⟩,⟨⟨Z559,Z3884,Z559,Z559⟩,Z1309,(R u7 Z1967 7),(R Z2805 u126 126)⟩,⟨⟨(R u7 Z706 7),Z4084,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1479 u89 89) u125 125),(R u124 Z2265 124),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨Z898,Z1585,Z2450,Z3470⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3761,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),Z1834,Z2686⟩,⟨⟨Z596,Z4028,Z596,Z596⟩,(R Z1373 u123 123),(R u71 Z2003 71),Z2829⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,(R u62 Z1500 62),(R u105 Z2315 105),(R (R Z3263 u123 123) u125 125)⟩,⟨Z935,(R u128 Z1632 128),(R u57 Z2497 57),Z3522⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3811,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1156 71),(R Z1874 u5 5),Z2729⟩,⟨⟨Z633,Z4048,Z633,Z633⟩,Z1404,Z2049,Z2855⟩,⟨⟨(R u1 Z800 1),(R (R Z4124 u43 43) u107 107),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1537,(R u62 Z2348 62),Z3328⟩,⟨Z976,Z1699,Z2580,Z3589⟩⟩⟩,⟨⟨⟨⟨Z141,Z3644,Z141,Z141⟩,Z1045,Z1746,Z2639⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3868,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1231 57),(R u70 Z1935 70),(R u62 Z2771 62)⟩,⟨⟨(R u70 Z677 70),Z4070,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,(R u105 Z2148 105),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61)⟩,⟨⟨Z875,Z4152,Z875,Z875⟩,Z1567,Z2411,Z3415⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3715,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),Z1810,Z2666⟩,⟨⟨Z567,Z4016,Z567,Z567⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1974 7),Z2809⟩,⟨⟨(R u71 Z721 71),Z4090,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 Z1485 62),(R Z2271 u107 107),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z907,Z1590,(R Z2459 u64 64),Z3491⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3769,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),Z1840,(R u124 Z2690 124)⟩,⟨⟨Z607,Z4034,Z607,Z607⟩,Z1377,Z2016,Z2836⟩,⟨⟨Z766,Z4108,Z766,Z766⟩,Z1510,Z2330,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R Z945 u67 67),(R u1 Z1650 1),(R u57 Z2505 57),Z3546⟩⟩,⟨⟨⟨Z453,Z3824,Z453,Z453⟩,Z1172,Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4052,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1408 124),(R Z2063 u72 72),Z2862⟩,⟨⟨(R u65 Z821 65),(R (R Z4128 u43 43) u107 107),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,Z2366,Z3339⟩,⟨Z999,Z1707,(R (R Z2589 u113 113) u122 122),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3656,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),(R (R Z1772 u3 3) u43 43),(R Z2645 u123 123)⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,Z1275,(R u70 Z1944 70),Z2783⟩,⟨⟨(R u7 Z688 7),Z4076,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2223,(R (R Z3024 u43 43) u60 60)⟩,⟨⟨Z882,Z4158,Z882,Z882⟩,Z1575,(R Z2430 u107 107),Z3434⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3737,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1824,Z2677⟩,⟨⟨Z575,Z4020,Z575,Z575⟩,Z1345,(R u71 Z1988 71),Z2813⟩,⟨⟨(R u71 Z729 71),Z4094,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1490 62),Z2291,(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z921 u3 3),(R Z1611 u64 64),(R u128 Z2471 128),Z3501⟩⟩,⟨⟨⟨Z424,Z3780,Z424,Z424⟩,(R u71 Z1139 71),Z1849,Z2700⟩,⟨⟨Z613,(R (R Z4038 u43 43) u107 107),Z613,Z613⟩,Z1383,Z2023,Z2844⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,Z1519,(R u62 Z2337 62),Z3317⟩,⟨Z951,(R u65 Z1673 65),Z2547,Z3566⟩⟩,⟨⟨⟨Z463,Z3828,Z463,Z463⟩,Z1181,Z1892,Z2754⟩,⟨⟨(R u6 Z650 6),Z4056,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u121 (R u105 Z2107 105) 121),(R Z2881 u64 64)⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1549,(R Z2380 u126 126),Z3373⟩,⟨Z1003,Z1720,Z2595,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,Z1733,Z2616⟩,⟨⟨(R Z472 u66 66),Z3835,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1213 u72 72),(R u6 Z1912 6),(R u62 Z2762 62)⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1419 124),(R (R Z2138 u41 41) u58 58),Z2888⟩,⟨⟨Z858,Z4141,Z858,Z858⟩,Z1558,Z2386,Z3382⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3689,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),(R (R Z1794 u67 67) u107 107),Z2651⟩,⟨⟨Z553,Z3881,Z553,Z553⟩,(R Z1295 u58 58),(R u70 Z1951 70),(R Z2800 u126 126)⟩,⟨⟨(R u7 Z700 7),Z4081,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2247 u43 43) u60 60),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R Z894 u66 66),Z1582,Z2440,Z3446⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3758,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1829,Z2683⟩,⟨⟨Z580,Z4025,Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1999 71),Z2819⟩,⟨⟨Z745,Z4101,Z745,Z745⟩,(R u62 Z1496 62),(R u105 Z2307 105),(R u128 Z3245 128)⟩,⟨Z929,(R u128 Z1626 128),(R u57 Z2490 57),Z3517⟩⟩,⟨⟨⟨Z434,Z3801,Z434,Z434⟩,(R u71 Z1152 71),Z1860,(R Z2721 u61 61)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1400 u60 60),Z2039,Z2850⟩,⟨⟨Z792,Z4119,Z792,Z792⟩,Z1534,(R u62 Z2343 62),Z3323⟩,⟨Z973,Z1693,(R Z2566 u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R Z1743 u66 66),Z2620⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,(R u57 Z1225 57),(R u6 Z1923 6),(R u62 Z2767 62)⟩,⟨⟨(R u70 Z673 70),(R (R Z4067 u43 43) u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R Z2143 u58 58),(R u57 Z2920 57)⟩,⟨⟨(R Z868 u2 2),Z4147,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1564,Z2398,Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3710,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1800,Z2659⟩,⟨⟨Z562,Z3885,Z562,Z562⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1968 7),Z2806⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),(R u124 Z2266 124),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z900,Z1586,Z2453,Z3472⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3762,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),Z1836,(R u124 Z2687 124)⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2004 71),Z2832⟩,⟨⟨Z755,Z4105,Z755,Z755⟩,Z1502,(R u105 Z2320 105),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z937,Z1634,(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3816,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1158,(R Z1875 u5 5),Z2730⟩,⟨⟨(R u6 Z635 6),Z4049,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 Z1405 124),(R Z2060 u72 72),Z2856⟩,⟨⟨(R u1 Z806 1),(R (R Z4125 u43 43) u107 107),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,Z2351,Z3333⟩,⟨Z977,Z1701,Z2583,Z3591⟩⟩⟩,⟨⟨⟨⟨Z161,Z3645,Z161,Z161⟩,Z1048,Z1749,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3873,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1232 57),(R u70 Z1938 70),Z2776⟩,⟨⟨(R u70 Z679 70),Z4071,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),(R u105 Z2152 105),(R u57 Z3010 57)⟩,⟨⟨Z876,Z4153,Z876,Z876⟩,Z1571,Z2412,Z3417⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3729,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),Z1811,Z2674⟩,⟨⟨Z568,Z4017,Z568,Z568⟩,Z1322,(R u7 Z1976 7),Z2810⟩,⟨⟨(R u71 Z723 71),Z4091,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2276,Z3211⟩,⟨Z911,Z1593,(R Z2460 u64 64),Z3495⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3775,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1127 7),Z1841,(R u124 Z2691 124)⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,Z1378,Z2017,Z2838⟩,⟨⟨Z769,Z4109,Z769,Z769⟩,Z1512,(R u62 Z2332 62),(R u128 (R u124 Z3308 124) 128)⟩,⟨(R Z947 u67 67),(R u1 Z1653 1),(R u57 Z2506 57),Z3559⟩⟩,⟨⟨⟨Z457,Z3825,Z457,Z457⟩,Z1174,Z1886,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),(R (R Z4053 u43 43) u107 107),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1410 124),(R u121 (R u105 Z2096 105) 121),Z2865⟩,⟨⟨(R u65 Z824 65),(R (R Z4131 u43 43) u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,Z2368,Z3341⟩,⟨Z1000,Z1710,(R (R Z2591 u113 113) u122 122),Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3658,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1057,Z1773,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z531,Z3877,Z531,Z531⟩,(R Z1291 u58 58),(R u70 Z1946 70),Z2785⟩,⟨⟨(R u7 Z691 7),Z4077,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2234,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z884,Z4161,Z884,Z884⟩,Z1576,(R Z2433 u107 107),Z3437⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3739,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),Z1825,(R u124 Z2678 124)⟩,⟨⟨Z576,Z4021,Z576,Z576⟩,Z1346,(R u71 Z1991 71),Z2814⟩,⟨⟨(R u71 Z730 71),Z4095,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1491 62),(R (R Z2297 u41 41) u61 61),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z924 u3 3),(R Z1612 u64 64),Z2474,Z3509⟩⟩,⟨⟨⟨Z425,Z3784,Z425,Z425⟩,(R u71 Z1142 71),Z1850,Z2706⟩,⟨⟨Z616,Z4039,Z616,Z616⟩,Z1386,Z2025,Z2845⟩,⟨⟨(R Z786 u72 72),Z4115,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1529 u126 126),(R u62 Z2339 62),Z3318⟩,⟨Z952,(R u105 (R u65 Z1675 65) 105),Z2548,Z3568⟩⟩,⟨⟨⟨Z466,Z3829,Z466,Z466⟩,(R Z1184 u8 8),Z1895,(R u62 Z2755 62)⟩,⟨⟨(R u6 Z651 6),Z4057,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1414 124),(R u121 (R u105 Z2109 105) 121),(R Z2883 u64 64)⟩,⟨⟨Z847,Z4135,Z847,Z847⟩,Z1550,(R Z2381 u126 126),Z3375⟩,⟨Z1004,Z1722,Z2607,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),Z1736,Z2617⟩,⟨⟨Z474,Z3837,Z474,Z474⟩,(R Z1215 u72 72),(R u6 Z1915 6),(R u62 Z2764 62)⟩,⟨⟨(R u70 Z667 70),Z4064,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1420 124),(R (R Z2140 u41 41) u58 58),(R u128 Z2890 128)⟩,⟨⟨Z860,Z4142,Z860,Z860⟩,Z1561,Z2390,Z3384⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3696,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1071 6),(R (R Z1796 u67 67) u107 107),Z2653⟩,⟨⟨Z554,Z3882,Z554,Z554⟩,Z1306,Z1952,(R Z2801 u126 126)⟩,⟨⟨(R u7 Z701 7),Z4082,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1477 u89 89) u125 125),(R u124 Z2261 124),(R u62 Z3178 62)⟩,⟨(R Z896 u66 66),Z1583,Z2442,Z3456⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3759,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),Z1830,(R u124 Z2684 124)⟩,⟨⟨Z587,Z4026,Z587,Z587⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2000 71),Z2820⟩,⟨⟨Z746,Z4102,Z746,Z746⟩,(R u62 Z1497 62),(R u105 Z2309 105),(R u128 Z3246 128)⟩,⟨Z931,(R u128 Z1628 128),(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨Z437,Z3803,Z437,Z437⟩,(R u71 Z1153 71),Z1866,(R Z2722 u61 61)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,Z2042,Z2853⟩,⟨⟨(R u1 Z795 1),Z4122,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1535,(R u62 Z2345 62),Z3325⟩,⟨Z974,Z1695,(R Z2567 u58 58),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R Z1744 u66 66),Z2627⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,(R u57 Z1226 57),(R u6 Z1924 6),(R u62 Z2768 62)⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u105 Z2145 105),(R u57 Z2922 57)⟩,⟨⟨(R Z870 u2 2),Z4148,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1565,(R Z2404 u43 43),Z3390⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3712,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1077 6),Z1801,Z2660⟩,⟨⟨Z564,Z3886,Z564,Z564⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1971 7),Z2807⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R u124 Z2268 124),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨Z902,Z1587,(R Z2456 u64 64),Z3488⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1122 7),Z1837,(R u124 Z2688 124)⟩,⟨⟨(R Z601 u5 5),Z4032,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2005,Z2833⟩,⟨⟨Z758,Z4106,Z758,Z758⟩,Z1508,(R Z2326 u125 125),(R u128 (R u124 Z3296 124) 128)⟩,⟨Z939,(R u1 Z1644 1),(R u57 Z2502 57),Z3540⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3817,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1163,Z1880,Z2736⟩,⟨⟨(R u6 Z638 6),Z4050,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,(R Z2061 u72 72),Z2857⟩,⟨⟨(R u1 Z809 1),(R (R Z4126 u43 43) u107 107),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1539,Z2357,Z3335⟩,⟨Z979,Z1704,Z2586,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3651,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1752,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3874,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1237,(R u70 Z1940 70),Z2780⟩,⟨⟨Z682,Z4072,Z682,Z682⟩,(R Z1451 u61 61),Z2158,(R u57 Z3012 57)⟩,⟨⟨Z878,Z4154,Z878,Z878⟩,Z1572,Z2422,Z3424⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3733,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1093 70),Z1812,(R u124 Z2675 124)⟩,⟨⟨Z570,Z4018,Z570,Z570⟩,Z1340,(R u7 Z1977 7),Z2811⟩,⟨⟨(R u71 Z726 71),(R (R Z4092 u43 43) u107 107),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2278,Z3228⟩,⟨Z913,(R Z1609 u64 64),(R Z2461 u64 64),Z3496⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3776,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1130 7),Z1846,(R u124 Z2693 124)⟩,⟨⟨Z610,Z4036,Z610,Z610⟩,Z1380,Z2019,Z2839⟩,⟨⟨Z772,Z4112,Z772,Z772⟩,Z1513,Z2333,(R u128 (R u124 Z3309 124) 128)⟩,⟨(R Z949 u67 67),(R u1 Z1659 1),Z2511,Z3563⟩⟩,⟨⟨⟨Z459,Z3826,Z459,Z459⟩,Z1176,Z1889,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4054,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1411 124),(R u121 (R u105 Z2098 105) 121),Z2869⟩,⟨⟨(R u65 Z830 65),Z4132,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R Z2376 u126 126),Z3353⟩,⟨Z1001,(R Z1715 u2 2),(R (R Z2592 u113 113) u122 122),Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3661,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),Z1775,Z2647⟩,⟨⟨Z532,Z3878,Z532,Z532⟩,(R Z1292 u58 58),(R u70 Z1947 70),Z2786⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2236,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z886,Z4164,Z886,Z886⟩,Z1578,(R Z2434 u107 107),Z3441⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3746,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1100 70),Z1826,Z2680⟩,⟨⟨Z577,(R (R Z4022 u43 43) u107 107),Z577,Z577⟩,Z1347,(R u71 Z1993 71),Z2815⟩,⟨⟨(R u71 Z732 71),Z4096,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,(R (R Z2299 u41 41) u61 61),(R (R Z3234 u61 61) u64 64)⟩,⟨Z925,(R Z1613 u64 64),(R u128 Z2475 128),Z3510⟩⟩,⟨⟨⟨Z428,Z3786,Z428,Z428⟩,(R u71 Z1146 71),Z1851,Z2707⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1387,Z2028,Z2846⟩,⟨⟨(R Z789 u72 72),Z4116,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1530 u126 126),Z2340,Z3319⟩,⟨Z956,(R u65 Z1679 65),(R Z2562 u58 58),Z3569⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3830,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1186 u8 8),(R Z1900 u69 69),(R u62 Z2758 62)⟩,⟨⟨(R u6 Z653 6),Z4058,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R (R u105 Z2112 105) u107 107),(R Z2884 u64 64)⟩,⟨⟨Z849,Z4136,Z849,Z849⟩,Z1552,Z2382,Z3376⟩,⟨Z1009,Z1725,Z2611,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3619,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1027 u5 5),(R Z1741 u66 66),Z2618⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3840,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1220 57),(R u6 Z1918 6),Z2765⟩,⟨⟨(R u70 Z668 70),Z4065,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1421 124),(R (R Z2141 u41 41) u58 58),(R u128 Z2893 128)⟩,⟨⟨Z863,Z4143,Z863,Z863⟩,Z1562,Z2392,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3707,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R (R Z1798 u67 67) u107 107),Z2654⟩,⟨⟨Z556,Z3883,Z556,Z556⟩,Z1307,(R u7 Z1965 7),(R Z2803 u126 126)⟩,⟨⟨(R u7 Z703 7),Z4083,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R u124 Z2263 124),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨(R Z897 u66 66),Z1584,Z2444,Z3469⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3760,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),Z1832,Z2685⟩,⟨⟨Z590,Z4027,Z590,Z590⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),Z2823⟩,⟨⟨Z749,(R (R Z4103 u43 43) u107 107),Z749,Z749⟩,(R u62 Z1499 62),(R u105 Z2313 105),(R u128 Z3247 128)⟩,⟨Z933,(R u128 Z1629 128),(R u57 Z2496 57),Z3521⟩⟩,⟨⟨⟨Z440,Z3806,Z440,Z440⟩,(R u71 Z1155 71),Z1869,(R Z2724 u61 61)⟩,⟨⟨(R Z632 u69 69),Z4047,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1403,Z2048,Z2854⟩,⟨⟨(R u1 Z798 1),(R (R Z4123 u43 43) u107 107),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1536,(R u62 Z2346 62),Z3327⟩,⟨Z975,Z1698,Z2579,Z3581⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3641,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,(R Z1745 u66 66),Z2630⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,(R u57 Z1229 57),(R u6 Z1925 6),(R u62 Z2770 62)⟩,⟨⟨(R u70 Z676 70),Z4069,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R u105 Z2147 105),(R u57 Z2927 57)⟩,⟨⟨Z873,Z4149,Z873,Z873⟩,Z1566,Z2410,Z3412⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3713,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),Z1804,Z2663⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1973 7),Z2808⟩,⟨⟨(R u71 Z720 71),Z4089,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R u124 Z2269 124),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨Z905,Z1588,(R Z2458 u64 64),Z3489⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3764,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u7 Z1124 7),Z1839,Z2689⟩,⟨⟨(R Z602 u5 5),Z4033,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,Z2011,Z2835⟩,⟨⟨(R Z760 u8 8),Z4107,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1509,Z2329,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z942,(R u1 Z1647 1),(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨Z450,Z3823,Z450,Z450⟩,Z1170,Z1881,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4051,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,(R Z2062 u72 72),Z2859⟩,⟨⟨(R u1 Z811 1),(R (R Z4127 u43 43) u107 107),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1540,Z2359,Z3337⟩,⟨Z991,Z1705,(R (R Z2588 u113 113) u122 122),Z3595⟩⟩⟩,⟨⟨⟨⟨Z187,Z3654,Z187,Z187⟩,(R Z1053 u69 69),(R (R Z1768 u3 3) u43 43),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z3875,Z527,Z527⟩,Z1269,(R u70 Z1941 70),Z2782⟩,⟨⟨Z686,Z4073,Z686,Z686⟩,(R Z1452 u61 61),(R Z2169 u122 122),(R u57 Z3014 57)⟩,⟨⟨Z880,Z4157,Z880,Z880⟩,Z1573,Z2424,Z3425⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3735,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1823,Z2676⟩,⟨⟨Z574,Z4019,Z574,Z574⟩,Z1344,(R u7 Z1978 7),Z2812⟩,⟨⟨(R u71 Z727 71),Z4093,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 Z1488 62),Z2280,Z3231⟩,⟨(R Z919 u3 3),(R Z1610 u64 64),(R u128 Z2464 128),Z3498⟩⟩,⟨⟨⟨Z421,Z3778,Z421,Z421⟩,Z1132,Z1848,Z2696⟩,⟨⟨Z612,Z4037,Z612,Z612⟩,Z1381,Z2022,Z2843⟩,⟨⟨Z777,(R (R Z4113 u43 43) u107 107),Z777,Z777⟩,Z1518,(R u62 Z2335 62),(R u128 (R Z3314 u126 126) 128)⟩,⟨(R Z950 u67 67),(R u65 Z1670 65),Z2541,Z3564⟩⟩,⟨⟨⟨Z460,Z3827,Z460,Z460⟩,Z1178,Z1890,Z2753⟩,⟨⟨(R u6 Z648 6),Z4055,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,(R u121 (R u105 Z2100 105) 121),(R Z2880 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4133,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,(R Z2378 u126 126),Z3372⟩,⟨Z1002,(R Z1716 u2 2),Z2594,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1778,Z2648⟩,⟨⟨Z540,Z3879,Z540,Z540⟩,(R Z1293 u58 58),(R u70 Z1949 70),Z2791⟩,⟨⟨(R u7 Z695 7),Z4079,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2238,(R u128 (R u124 Z3097 124) 128)⟩,⟨Z889,Z1579,Z2435,Z3443⟩⟩,⟨⟨⟨Z368,Z3756,Z368,Z368⟩,(R u70 Z1102 70),Z1827,(R u124 Z2681 124)⟩,⟨⟨Z578,Z4023,Z578,Z578⟩,Z1348,(R u71 Z1994 71),Z2817⟩,⟨⟨Z735,Z4097,Z735,Z735⟩,Z1493,(R (R Z2301 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨Z926,(R u128 Z1617 128),(R u128 Z2481 128),Z3512⟩⟩,⟨⟨⟨Z431,Z3787,Z431,Z431⟩,(R u71 Z1148 71),Z1852,Z2712⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,Z1389,(R Z2033 u8 8),Z2847⟩,⟨⟨(R Z790 u72 72),Z4117,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1531 u126 126),(R u62 Z2341 62),Z3320⟩,⟨Z962,(R u105 (R u65 Z1681 65) 105),(R Z2563 u58 58),Z3572⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3831,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1210 u72 72),(R Z1901 u69 69),Z2759⟩,⟨⟨Z656,Z4059,Z656,Z656⟩,(R u124 Z1416 124),Z2117,(R Z2885 u64 64)⟩,⟨⟨Z854,Z4139,Z854,Z854⟩,Z1553,Z2384,Z3378⟩,⟨Z1015,Z1727,Z2613,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
