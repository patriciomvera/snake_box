import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2443936 : Store4 := (node (node (node (node (node (lf 1597587) (lf 1423205656265465884) (lf 69825498701903) (lf 3473717)) (node (lf 6241394717) (lf 15235326147) (lf 131407143297191) (lf 3424633)) (node (lf 92919941079177) (lf 14027432139) (lf 2023603) (lf 138551351017536)) (node (lf 1396149973103861782) (lf 990909030104334484) (lf 141304358953199) (lf 1396149973103861782))) (node (node (lf 10134659219) (lf 9298023808193998979228) (lf 1144036915530023070) (lf 3547567)) (node (lf 4228128799) (lf 117111747289283) (lf 66527500509225) (lf 3408255)) (node (lf 11879702695) (lf 7449731143) (lf 25233924200) (lf 136353669906516)) (node (lf 31339772813353) (lf 9224371956933029675210) (lf 17249067257) (lf 31339772813353))) (node (node (lf 98966516703378) (lf 140200686117023) (lf 141302345474257) (lf 3178845)) (node (lf 8191210140627843104918) (lf 126457663250626) (lf 1957999) (lf 139649252048936)) (node (lf 11879686313) (lf 1513254010252525640) (lf 1040507) (lf 125359358771296)) (node (lf 8120705081) (lf 68725987057749) (lf 3219847) (lf 8120705081))) (node (node (lf 1269787) (lf 141300197744825) (lf 195720049893444) (lf 3359079)) (node (lf 125906229502117) (lf 6107553867) (lf 17248936113) (lf 1490998)) (node (lf 103916265447603) (lf 14698569875) (lf 139105067180221) (lf 103916265447603)) (node (lf 1116998273120764072) (lf 139103053766813) (lf 3260687) (lf 1116998273120764072)))) (node (node (node (lf 1376393) (lf 16980123837) (lf 12913153249393756454942) (lf 3408183)) (node (lf 10805813403) (lf 14161633475) (lf 1071983720075411622) (lf 3539321)) (node (lf 101716705222793) (lf 14027432133) (lf 1859795) (lf 119860189937736)) (node (lf 105015777091735) (lf 136903762026697) (lf 141304358887615) (lf 105015777091735))) (node (node (lf 10403111059) (lf 69823350956063) (lf 1585320401457250336) (lf 3178833)) (node (lf 6375596055) (lf 125907840344261) (lf 8389501029) (lf 3539327)) (node (lf 16040452263) (lf 14966989007) (lf 206716307046456) (lf 1835104)) (node (lf 4362543159) (lf 9224362949183415074970) (lf 17249067201) (lf 4362543159))) (node (node (lf 1237015) (lf 17114325167) (lf 8302034753247350751392) (lf 3342687)) (node (lf 53330676293661) (lf 119310502125765) (lf 69826438291535) (lf 116560312827956)) (node (lf 12282405043) (lf 15101206735) (lf 16980599003) (lf 139653010145376)) (node (lf 136901614297269) (lf 68725718556749) (lf 3482023) (lf 136901614297269))) (node (node (lf 120407194837147) (lf 106115557171361) (lf 125909316706469) (lf 3539303)) (node (lf 100617059377319) (lf 120410282221763) (lf 15906513073) (lf 126456051843126)) (node (lf 99517816152213) (lf 1531274456545771588) (lf 1153060609606910140) (lf 99517816152213)) (node (lf 104466222563482) (lf 139103322218701) (lf 3490073) (lf 104466222563482)))) (node (node (node (lf 1679517) (lf 16980091053) (lf 140202833862863) (lf 3277117)) (node (lf 10805813397) (lf 46734412161093) (lf 57731273498697) (lf 3391869)) (node (lf 828759099802173576) (lf 15906480325) (lf 17114800375) (lf 136352864600136)) (node (lf 7010591510958326464662) (lf 136354006204616) (lf 9445881521099734106302) (lf 7010591510958326464662))) (node (node (lf 3557007381) (lf 12953575607) (lf 123710025179345) (lf 3391829)) (node (lf 12819112095) (lf 1026932878649893058) (lf 16980484325) (lf 109962437656616)) (node (lf 20401496104) (lf 16040714443) (lf 140754200477880) (lf 2064508)) (node (lf 35737953542185) (lf 53332555817037) (lf 141304224751809) (lf 35737953542185))) (node (node (lf 12215050386) (lf 1581121) (lf 9445746396616225063072) (lf 3490145)) (node (lf 123708011454621) (lf 119311039013061) (lf 17114718415) (lf 125356405981236)) (node (lf 12282388627) (lf 15101206729) (lf 2056411) (lf 139653278580836)) (node (lf 106115288703145) (lf 123709890978005) (lf 3227913) (lf 106115288703145))) (node (node (lf 10671579283) (lf 9445602264933595545776) (lf 125909249589412) (lf 3285391)) (node (lf 100067236446375) (lf 1679437) (lf 1153052362329948336) (lf 109964048269376)) (node (lf 103915996881045) (lf 119311307530389) (lf 2089087) (lf 103915996881045)) (node (lf 137451571396762) (lf 9298167940976811344076) (lf 3424553) (lf 137451571396762)))) (node (node (node (lf 1433759) (lf 139101174472877) (lf 1144037465621479630) (lf 3375425)) (node (lf 14832345237) (lf 1459221259950293061) (lf 57731273269289) (lf 3506557)) (node (lf 15906250925) (lf 6376005711) (lf 17114783927) (lf 119860995244116)) (node (lf 9076653869361651826838) (lf 104576584825608357357961242) (lf 9408965512754617893054) (lf 9076653869361651826838))) (node (node (lf 99516339626131) (lf 106115691372719) (lf 123710025113761) (lf 3359067)) (node (lf 14966579355) (lf 127007486173379) (lf 16980484269) (lf 125355600674856)) (node (lf 106114751783081) (lf 8781650092566125297862) (lf 2056315) (lf 126458467762266)) (node (lf 66524279119913) (lf 68725718605909) (lf 17249018049) (lf 66524279119913))) (node (node (lf 1543675913) (lf 11806208975238779568160) (lf 126459139875010) (lf 3424613)) (node (lf 123158188531868) (lf 972888033719779464) (lf 1144045712428351662) (lf 139650057355316)) (node (lf 169328817668149) (lf 14698586323) (lf 1711436586065559612) (lf 138555109113976)) (node (lf 864792845495992488) (lf 121510733455565) (lf 3260685) (lf 864792845495992488))) (node (node (lf 981871590655615122) (lf 9445602263833815416992) (lf 196819964199015) (lf 3424627)) (node (lf 1384489) (lf 7315529805) (lf 24831279186) (lf 123158187999296)) (node (lf 846776247694688404) (lf 121510330671253) (lf 1720444884831944766) (lf 846776247694688404)) (node (lf 68723839311925) (lf 9298167940976408625308) (lf 3211569) (lf 68723839311925))))) (node (node (node (node (lf 1589394) (lf 12953559221) (lf 69825498701855) (lf 3506485)) (node (lf 4093878293) (lf 13624729795) (lf 135805189808295) (lf 3449251)) (node (lf 101716705222823) (lf 13758980293) (lf 2056419) (lf 139650862661696)) (node (lf 170428060852246) (lf 990910679573102740) (lf 141304358953183) (lf 170428060852246))) (node (node (lf 10403094675) (lf 1564735) (lf 1843297) (lf 3178821)) (node (lf 6375612447) (lf 125907840311491) (lf 7449976907) (lf 3441023)) (node (lf 12819243183) (lf 7449862223) (lf 206716307046456) (lf 138552693194836)) (node (lf 3825655861) (lf 8191345281055680184474) (lf 141304358969569) (lf 3825655861))) (node (node (lf 116558702747794) (lf 12819292335) (lf 123709890896033) (lf 3277149)) (node (lf 1318945) (lf 1646665) (lf 8523735143) (lf 100067638165556)) (node (lf 12953460909) (lf 114912858317001) (lf 8523833435) (lf 126458870415456)) (node (lf 8120639529) (lf 53332555767837) (lf 3350935) (lf 8120639529))) (node (node (lf 155033153011739) (lf 106115691323553) (lf 195720318328900) (lf 3408231)) (node (lf 98967590600869) (lf 1486237360290627659) (lf 16040730801) (lf 119858981978166)) (node (lf 101716973740197) (lf 1744981) (lf 141304224653501) (lf 101716973740197)) (node (lf 12819341467) (lf 123709890928845) (lf 3293455) (lf 12819341467)))) (node (node (node (lf 1638537) (lf 12685058221) (lf 123710025195727) (lf 3424567)) (node (lf 10537361557) (lf 15235375299) (lf 1108012517094375590) (lf 3187075)) (node (lf 828759099802173604) (lf 14832771277) (lf 1859763) (lf 123158724870216)) (node (lf 101717107859607) (lf 136904298930377) (lf 141304358756543) (lf 101717107859607))) (node (node (lf 14161240211) (lf 69823216672799) (lf 1585320401323032608) (lf 3211601)) (node (lf 6375858207) (lf 125908377215173) (lf 7315693645) (lf 98967321215016)) (node (lf 16040583343) (lf 16040730831) (lf 136905775325369) (lf 1867876)) (node (lf 66524816023607) (lf 9224371956382669815962) (lf 141304358772929) (lf 66524816023607))) (node (node (lf 3691241495) (lf 17114325151) (lf 9445746397716005191840) (lf 3375457)) (node (lf 6510092321) (lf 119311039013063) (lf 17114718439) (lf 1474612)) (node (lf 1482931) (lf 123709085556937) (lf 2072827) (lf 126459138850916)) (node (lf 106115288719529) (lf 68725718556701) (lf 3514795) (lf 106115288719529))) (node (node (lf 10537361555) (lf 141300197728433) (lf 130307497435301) (lf 3359083)) (node (lf 127005338443943) (lf 120410416439491) (lf 140753462198480) (lf 136351656640566)) (node (lf 103916265447589) (lf 1531274456545771540) (lf 1153060609606779068) (lf 103916265447589)) (node (lf 137451705696434) (lf 139103322218653) (lf 3195163) (lf 137451705696434)))) (node (node (node (lf 1679533) (lf 16980091037) (lf 140202833862815) (lf 3277119)) (node (lf 12684894365) (lf 55531042054213) (lf 57731273498665) (lf 3416479)) (node (lf 828759099802157192) (lf 15906611405) (lf 16712130791) (lf 138551887888456)) (node (lf 9076653869361651925158) (lf 136354476007624) (lf 9445881521099733975230) (lf 9076653869361651925158))) (node (node (lf 5704491029) (lf 12953575599) (lf 141302345490649) (lf 3424597)) (node (lf 14966595743) (lf 113812943986883) (lf 15906676941) (lf 116559507521576)) (node (lf 20401618993) (lf 14966972615) (lf 1153058410315055288) (lf 2080894)) (node (lf 4362543157) (lf 68725987057755) (lf 17249050849) (lf 4362543157))) (node (node (lf 12215107735) (lf 35738356260913) (lf 15504023779) (lf 3514795)) (node (lf 105563922088092) (lf 119311039013001) (lf 17114718383) (lf 126455917625396)) (node (lf 1466515) (lf 1008921229322191048) (lf 2072701) (lf 136354877866086)) (node (lf 136902151184565) (lf 123709890977997) (lf 3178765) (lf 136902151184565))) (node (node (lf 120407194820755) (lf 9445602264933595545760) (lf 1062975421309026468) (lf 3482023)) (node (lf 126455515512999) (lf 5167996997) (lf 140753461969072) (lf 116561118134336)) (node (lf 846777897163571364) (lf 121510599237829) (lf 69826438225983) (lf 846777897163571364)) (node (lf 137451705614490) (lf 8265136760400524181660) (lf 3457321) (lf 137451705614490)))) (node (node (node (lf 1695903) (lf 139101174472861) (lf 1008928926708908190) (lf 3408193)) (node (lf 14832607389) (lf 112713432342723) (lf 66527500738633) (lf 3539325)) (node (lf 12684992677) (lf 7449747535) (lf 16577781943) (lf 123159530176596)) (node (lf 9076653868811560468630) (lf 122610379350219) (lf 141304359002361) (lf 9076653868811560468630))) (node (node (lf 117108525670547) (lf 106115691372703) (lf 123709890961617) (lf 3391835)) (node (lf 12819095703) (lf 113263121064130) (lf 139104127590605) (lf 126455112319016)) (node (lf 11879702697) (lf 1712209) (lf 8523849851) (lf 136354072559706)) (node (lf 8120639541) (lf 68725718605901) (lf 141303956119745) (lf 8120639541))) (node (node (lf 1261038684136980500) (lf 11806208975238511067168) (lf 1876069) (lf 3457381)) (node (lf 99517413531813) (lf 972891882211819656) (lf 17248936173) (lf 105565330604086)) (node (lf 1387141674337476628) (lf 14295916739) (lf 14020088513050138345532) (lf 139654889193596)) (node (lf 1116998273120780468) (lf 139103053766869) (lf 3326221) (lf 1116998273120780468))) (node (node (lf 1286173) (lf 13356277955) (lf 196819561537606) (lf 3252619)) (node (lf 1333122668064800809) (lf 6241755205) (lf 2056439) (lf 125357211287616)) (node (lf 846777897163456660) (lf 990910679573217476) (lf 14093884496544365527102) (lf 846777897163456660)) (node (lf 68723839311901) (lf 1826911) (lf 3375413) (lf 68723839311901))))) (node (node (node (node (lf 4899282953) (lf 12953559213) (lf 69825364451407) (lf 3522869)) (node (lf 6241361941) (lf 14161600707) (lf 1108016365720846534) (lf 3473785)) (node (lf 101716168335497) (lf 14832738507) (lf 2056403) (lf 116561655005256)) (node (lf 101717107957927) (lf 123709622493385) (lf 141304358953151) (lf 101717107957927))) (node (node (lf 12013707411) (lf 35738356211743) (lf 1585320401457348688) (lf 3195205)) (node (lf 4228112411) (lf 125908377182403) (lf 1630370142700273738) (lf 3473791)) (node (lf 16040468655) (lf 14027448523) (lf 25233924152) (lf 139652204838996)) (node (lf 66524279136309) (lf 9224371956933029675162) (lf 141304358969537) (lf 66524279136309))) (node (node (lf 116560313360530) (lf 12819292319) (lf 123709622460577) (lf 3277151)) (node (lf 4362346527) (lf 57729796874309) (lf 7449927759) (lf 105565196386356)) (node (lf 12953460905) (lf 14027448525) (lf 1007707) (lf 136354475212896)) (node (lf 106115288719541) (lf 68725987057741) (lf 3416479) (lf 106115288719541))) (node (node (lf 87421711769747) (lf 141300197744817) (lf 130307497681093) (lf 3424615)) (node (lf 125355869667493) (lf 113813212455107) (lf 17248919761) (lf 123157516910646)) (node (lf 103915996995749) (lf 51132995624981) (lf 139104127525053) (lf 103915996995749)) (node (lf 12685041819) (lf 139103322218709) (lf 3326223) (lf 12685041819)))) (node (node (node (lf 17985798172) (lf 12685058205) (lf 140202833862875) (lf 3522871)) (node (lf 12684861595) (lf 8338874188302428700867) (lf 1108016365720617126) (lf 3219847)) (node (lf 792726454291169416) (lf 15906513101) (lf 1728691) (lf 125357748158536)) (node (lf 105015642841239) (lf 123159866671304) (lf 140204310388959) (lf 105015642841239))) (node (node (lf 7748434236364146507923) (lf 1432179870104207390) (lf 123710025212121) (lf 3342673)) (node (lf 10805829787) (lf 125908377247941) (lf 8389501005) (lf 100066832859176)) (node (lf 1071961176731410598) (lf 13893198023) (lf 141303956054201) (lf 1884262)) (node (lf 3825655849) (lf 1810525) (lf 17249050873) (lf 3825655849))) (node (node (lf 100615985488019) (lf 140200551833775) (lf 9445746397716005126304) (lf 3408225)) (node (lf 123705863954589) (lf 114912455614601) (lf 16040911055) (lf 119858847760436)) (node (lf 12148170899) (lf 14027432137) (lf 17114816731) (lf 136354743648356)) (node (lf 136902151184567) (lf 105180088500219139439820828) (lf 3547567) (lf 136902151184567))) (node (node (lf 120407060603027) (lf 106115288670369) (lf 129757741859012) (lf 3391851)) (node (lf 127005875314855) (lf 113263389532354) (lf 140753462198448) (lf 138550679928886)) (node (lf 103916265447573) (lf 1531270608053633044) (lf 1139548160517701820) (lf 103916265447573)) (node (lf 1126004373065187482) (lf 139103053717709) (lf 3375401) (lf 1126004373065187482)))) (node (node (node (lf 13691617436) (lf 106115557138605) (lf 140202699612367) (lf 3309887)) (node (lf 14832378013) (lf 55531042086981) (lf 66527500755017) (lf 3441021)) (node (lf 11879686309) (lf 8707854109071898132676) (lf 16712130743) (lf 139651399532616)) (node (lf 9076653869361651925142) (lf 1794139) (lf 9445881521099197104318) (lf 9076653869361651925142))) (node (node (lf 5704687637) (lf 12953575583) (lf 123710025179297) (lf 3473749)) (node (lf 10671579287) (lf 127007083520195) (lf 15906676909) (lf 1376296)) (node (lf 106114751783085) (lf 16040714439) (lf 136905708208312) (lf 123159932829786)) (node (lf 66524816023605) (lf 53332555816989) (lf 17249050817) (lf 66524816023605))) (node (node (lf 100066162565266) (lf 35738356260897) (lf 15369789635) (lf 3375461)) (node (lf 123156108132508) (lf 972891882211819716) (lf 140203773452495) (lf 136351522422836)) (node (lf 1482805) (lf 1728595) (lf 1711436586065690716) (lf 138553901154406)) (node (lf 136901614280873) (lf 139103322218715) (lf 3195149) (lf 136901614280873))) (node (node (lf 14698143899) (lf 9445602264933595480224) (lf 129757741613220) (lf 3359091)) (node (lf 126456052383911) (lf 5436448837) (lf 140753327751344) (lf 1572928)) (node (lf 846777897163571348) (lf 121510599237781) (lf 1720444884832075870) (lf 846777897163571348)) (node (lf 1548349) (lf 9298167940976811344028) (lf 3522857) (lf 1548349)))) (node (node (node (lf 1695919) (lf 139100905971885) (lf 1144037465621479582) (lf 3440961)) (node (lf 8117414157133615939732) (lf 117111478853827) (lf 66527500738601) (lf 3359103)) (node (lf 15906218149) (lf 7449731147) (lf 1144050661371723958) (lf 125358553464916)) (node (lf 1515577) (lf 138003676373211) (lf 17249067261) (lf 1515577))) (node (node (lf 117110136283283) (lf 140200686117047) (lf 141302345474265) (lf 3440987)) (node (lf 14966579351) (lf 126457260597442) (lf 139104127590573) (lf 136350717116456)) (node (lf 12953460911) (lf 53331750412361) (lf 1024123) (lf 138553095848026)) (node (lf 4362543145) (lf 68725718605853) (lf 17248821441) (lf 4362543145))) (node (node (lf 1261038684136980488) (lf 106115691389105) (lf 1603340847951945796) (lf 3506533)) (node (lf 125905692598437) (lf 972891882211803272) (lf 16040960209) (lf 109963377180726)) (node (lf 169328549208084) (lf 14295916691) (lf 1711436585126035516) (lf 169328549208084)) (node (lf 1116994424628740264) (lf 121510733455517) (lf 3162383) (lf 1116994424628740264))) (node (node (lf 1946378261) (lf 13624713411) (lf 196819964190790) (lf 3375481)) (node (lf 1333122668064743432) (lf 7315497029) (lf 2023651) (lf 126456722931776)) (node (lf 1499191) (lf 990910679573217428) (lf 1720444884026638398) (lf 1499191)) (node (lf 68723570810909) (lf 69825498701915) (lf 3391797) (lf 68723570810909))))) (node (node (node (node (lf 145140367032329) (lf 12953559197) (lf 69825364451359) (lf 3359031)) (node (lf 6241624093) (lf 15235342531) (lf 1108016365720846502) (lf 3506553)) (node (lf 101716705222821) (lf 15906480331) (lf 2056371) (lf 1638472)) (node (lf 105015777091751) (lf 136904298930389) (lf 141304358887647) (lf 105015777091751))) (node (node (lf 14161191059) (lf 69823350956087) (lf 1585320401457348640) (lf 3162443)) (node (lf 4228112407) (lf 117111747322053) (lf 1941613) (lf 3506559)) (node (lf 12819226791) (lf 14027448519) (lf 206716307046456) (lf 1785946)) (node (lf 35737953558569) (lf 9224371956933029609626) (lf 17249067233) (lf 35737953558569))) (node (node (lf 116560313417877) (lf 17114325175) (lf 9445746397716005191888) (lf 3318163)) (node (lf 53330676293663) (lf 114912455614661) (lf 8523735119) (lf 109963242962996)) (node (lf 864788446912544936) (lf 14027448521) (lf 17114833147) (lf 138553498501216)) (node (lf 101717107974313) (lf 68725987057693) (lf 3449251) (lf 101717107974313))) (node (node (lf 10671595675) (lf 106115557171377) (lf 130307497681061) (lf 3457383)) (node (lf 125356406571173) (lf 120410416455883) (lf 17248919729) (lf 125356540198966)) (node (lf 103915996995733) (lf 46734814781461) (lf 1153060609606910172) (lf 103915996995733)) (node (lf 12819259547) (lf 123709890928797) (lf 3424537) (lf 12819259547)))) (node (node (node (lf 1417373) (lf 16980091061) (lf 123710025195679) (lf 3178813)) (node (lf 14832345243) (lf 1613893) (lf 66527500755045) (lf 3375485)) (node (lf 828755251310133384) (lf 14832738501) (lf 1126035161941164210) (lf 126457259802696)) (node (lf 105015642742935) (lf 136354476007636) (lf 9445881521099734106334) (lf 105015642742935))) (node (node (lf 1220629) (lf 1432213954964668446) (lf 141302345490653) (lf 3375445)) (node (lf 10805829783) (lf 954875284611965122) (lf 68726792429645) (lf 105564391079976)) (node (lf 1450033) (lf 14966972619) (lf 140754200477912) (lf 2031736)) (node (lf 8120639543) (lf 53332555817045) (lf 141304224751841) (lf 8120639543))) (node (node (lf 10604437650) (lf 9371810785588483047582) (lf 9445746397715736690848) (lf 3440993)) (node (lf 123708011454623) (lf 119310502125705) (lf 16040911023) (lf 123157382692916)) (node (lf 1499315) (lf 15101206733) (lf 2089211) (lf 138553766936676)) (node (lf 136901614297257) (lf 105181121517887267174711324) (lf 3383707) (lf 136901614297257))) (node (node (lf 14698127515) (lf 7121298999747529801888) (lf 129757741858980) (lf 3457387)) (node (lf 127005875364007) (lf 119860593524939) (lf 130857723101360) (lf 139650191573046)) (node (lf 101716973625493) (lf 1531274456545656852) (lf 1153060608667254972) (lf 101716973625493)) (node (lf 137451705696410) (lf 139103053717661) (lf 3408169) (lf 137451705696410)))) (node (node (node (lf 18120032286) (lf 106115557138589) (lf 140202699612319) (lf 3350935)) (node (lf 12684861589) (lf 1459212463857270853) (lf 66527500754985) (lf 3473789)) (node (lf 12685025453) (lf 1695823) (lf 17114783975) (lf 1736788)) (node (lf 9076626847213796245654) (lf 104576584825608357357961290) (lf 9445881518900173848766) (lf 9076626847213796245654))) (node (node (lf 46732801187861) (lf 17114341567) (lf 141302345490641) (lf 3490133)) (node (lf 12819095707) (lf 127007486189767) (lf 16980484301) (lf 123156577386536)) (node (lf 11879702701) (lf 16040845519) (lf 140754200232120) (lf 125358956118106)) (node (lf 3825639465) (lf 51133398294605) (lf 17249018081) (lf 3825639465))) (node (node (lf 2214780949) (lf 35738356228129) (lf 15504007363) (lf 3391845)) (node (lf 123158188531870) (lf 936859236700815496) (lf 140203773452463) (lf 138550545711156)) (node (lf 1387141674337476628) (lf 6107603027) (lf 1711436586065690684) (lf 139653412798566)) (node (lf 136902151184553) (lf 123709890977949) (lf 3244301) (lf 136902151184553))) (node (node (lf 14698111123) (lf 9445602264933327044768) (lf 1612349146718330950) (lf 3391859)) (node (lf 126456052433063) (lf 6241787981) (lf 1007699) (lf 119859653066816)) (node (lf 828761849185206420) (lf 119311307415701) (lf 1720444884832075838) (lf 828761849185206420)) (node (lf 35738221977629) (lf 9298167940976811278492) (lf 3178801) (lf 35738221977629)))) (node (node (node (lf 13825851550) (lf 139100905971869) (lf 1144037465621381278) (lf 3522881)) (node (lf 1302559) (lf 125907571876035) (lf 57731139051561) (lf 3383707)) (node (lf 15906349229) (lf 6375989319) (lf 2039929) (lf 126458065109076)) (node (lf 35737953558581) (lf 122610379350171) (lf 141304359002305) (lf 35737953558581))) (node (node (lf 117110136348821) (lf 140200686117039) (lf 123709890961569) (lf 3490139)) (node (lf 14966841503) (lf 126457663258823) (lf 1135037413527748780) (lf 138549740404776)) (node (lf 106114751766697) (lf 53331750395977) (lf 8389615707) (lf 139652607492186)) (node (lf 66524816023593) (lf 53332555767885) (lf 9482770506747171569856) (lf 66524816023593))) (node (node (lf 1261038684136964104) (lf 106115691389089) (lf 195720318353509) (lf 3539301)) (node (lf 125906229469349) (lf 1663051) (lf 16040960177) (lf 116560447045686)) (node (lf 1387141674337476628) (lf 14698569923) (lf 139105067180253) (lf 1387141674337476628)) (node (lf 1116998273120780456) (lf 139103053766861) (lf 3211535) (lf 1116998273120780456))) (node (node (lf 4093911069) (lf 14161584323) (lf 131407143526567) (lf 3408249)) (node (lf 101716168335525) (lf 7315628109) (lf 2023635) (lf 136352327729216)) (node (lf 170428463513655) (lf 972894631594852500) (lf 14093884496544365527102) (lf 170428463513655)) (node (lf 1423172670715232284) (lf 53332690034719) (lf 3424565) (lf 1423172670715232284))))))
set_option maxRecDepth 524288 in
private def p2443936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223e065842690bb2174318488d8f66222e4268654911314442d08530910f073c0cb4885898213ba441c1d50a611e6e3cd845e8ecf13e43b38522910315241ea856a90ff0bb41d5487d8a8e16742b445fd8a8e16742b3415782ae21742fe487b88b2143a30fc6a904b217362e6861e90f3136427948778a9e16423b4c7690cb121d6247852090e70eb41c048718a7a12a42ab429589560a5422e486f8b5a14c2436c54b03d521ae064877d8efa005a434c5410986089c2bb4867818e089412d4865819610a2293c5270cc319f42e7866110c7130c23c477b8ef6149a2e9c5d30019218601a815c90bf06d4425884690bb171442dc67f0a49216634a88578b8e17fc0ad4855806a0daa32dc65b08b9214e293867f0caf171432b845e90a312a422f484f8cfa21362e7867509f1212e34a85c70d021492424c6910b8a19fc290484783f215623bbc7770a4d21161ac83a48fc316d4421821b096e1f82421c56b0ad20fbc4024807869e201a420c1cb0f9b03b4088421b84361f3241fc30d061211b241ec313002a0fac25f4837861e0aba25ec4cf09e5086610c84bb097a20da41dc45308e120e610c84b9096e20de3c08015106b086c2b542198ace15a410c8780906706dc002805e906320c4387849f0d7520c624884930d6120be05780bb04e91e061f08780905b0cc419284f290570adc24247a7899e1e9a3bcc09506261de2414c14504e1209e0da85248f371e6c29048258a86184a411c12509d504fe09f811290431a8c3f98520903f129c236481d8236005240dc55510331a743474613844e15e22c4c58901f908b600b822d0bc219c4309481781be11ba40ac03d00ee00b218dc3190635204e0e887d28c93052c10181728bcb07440a2826e8b87192400b85c30bc920462648574901f072429a480d80ee07ca405c4b30029200e34480fd0beb17342fa45f18d0617c20afc15f10061562404c2ab08d9201e25984f4900b12dc3bc47d58a3208f43ea48038ed217fa400c7690c651fb611887ec8fff03b424347f1829e091c3f847fd8d3a192a3fdc127003d1fe62e3864e86370c6c2ba460f8c1e08023fbc6930bf91fd634986568bd3194c2f4447d898611f23f9c5c70d010c8e2bc83230aed1fc62a781ec8bd71a342f547ef841e07b23f6c14f03291fae15680148fd314540a481c9032917ce30080fd0b9317242f947e7897a00523f2c1d70a611f8e26585908fc30fb42b347df8ab21f7633f87db8d261a423ecc5c50d2215623ebc3fd0af11f560a481c503291f4e0a282788fa30d641e883a48c0b173430247cf83ae051408847cd843200523e5c7c10a4918de34985fd02b9172e2e586368cb70db431ac65b0ce618d23e4c6370ca6180a3e3c6930c611f160ea85348f871e2c30047c18cfa1a7634f869c8f7f073429847bd871214ba3ddc1d30f7316e429847998f3217f23dbc5b70a5d1ed634f86608f670a4c2304377855a0ddc0bc87b1842e085400a47af8a8a0d5c27c4627860a1eba30cc69d0d46173c2e385fb0c32182c0ad825900ae0602311c6270d16188a3d6c47108de0c4425a80148f5711c42378311055d160619a85808f4f133400f47758a26143a335c4a9094917b6254876f094a1a3c34f866a8b0304ac00f45638a2216842c741e78a7214f43a381e70eea158c2c081e70a821d2429e87470a8a1cd429c8213042200542f683a5074e13fc17387a90b3117b629e87470426084400a85630b02079c2a087490a8a1cd429c81e300ee166427f83a10b0b0ba400145638a8a1cd42b1806f03ce14f43a385390b0a084400a87a7096e159a2b1c5450e6a1e1429e87470a821d2429c85450e6a079c2c08787049217b41d485630ada084c108801505d21e263bf81f28ac714f43a385410e9214e42a287350f0e09242b181ee8bdb1e242c885670426084427f8015060e0ea22c4c6610d3e17b22c0c5410e9216042a2873509a61e1a2c0c1e70a821d2429e87470a8a1cd429c85810b121ea419883a703c615aa2c0c1e70a821d2429e87470a8a1cd429c87ab0b0a084c00a87ad09fe16041d087af860e159a0f2c50d03ca0e923d6c5410e9214f43a385390f491eae29e8747042216160f3853d0e8e14e43ba41e78a821d2429e87470a8a1cd429c83df07c2005410885850a02079c3d487ab0f4e164a3d5c39f03dd1ea61258249003d1e9e29e87470a8216743a441e78b0a054c001850d0a02151439a853d0e8e15043a48539082a0bac1d581e70f4b16742c947a1851e0da22c2c53d0e8e151439a83df07c20054108853903d614f43a385450e6a0f7c1f08015042215043a485390496092400f87870f4216143d1c4b90ad11e8629e87470a821d2429c879f8b3a1e76268858e8f37195c3ccc6930cfd199e33986668f2f00bc1b54795805e05723c9c09b03d91e4603b83a48f1f08d40f6478d8d0a11743c5c5c90cb51e260f685010b211e1e20b8415003d1e161b0878386be000a3c0c3df00291dfe0a980028efb177c2e0c00d0b8217523bdc67f0b8a17f40ac46078d3e181a3bcc4b900291dde33e85cf0cc211e23bac5410e9216742b547738296080c0f647718a1614043b2476f83f2155a3b6c2eb05191dae2ef80168ed3171c34a47678cea1a7c33e476581da122a3b1c0df08e11d860da86da8ebf1d7436d81b50d851d760d281ab0d89) (ReplayFast.packedGroup 6 0x270e33184789383023c0f849bf931e07c24dec4fb137714040f949b9931e07ca059c0b301a50a5e17982969233141c48c49b78392064a4dac5c1063e02ac3b549b381da073c08749b183f206cc2e349af8b721efa4d6c37d06fe026c3f549ab893a148a202c405102126a6156846c934f10142ba49a5828609d24d1c35707311f9e33f85228f33050c2784645826603ea2edc79902b514ce2dd85328b870d641e8837c8813170c20444bb85060cb415d43b789761f9a148c5db0ed6191420483570b820a441db83689343144c29a499f86f6267613e83030561266e4c783808baf228c21545d18ba2175a4ccc28f132f0d5c1b4499586b2259a329c5130ca5264e19682ec932326441d0415186c20544287489588a622524c8c0b907510bde21482f7084d263e04580230081263617f85c08e330f0438c4643903215e21e6c3cd0bb2190a4c5c6990ca2109a19fc3c5067d26260a184f48a6707342994987855611d24c2c2ab06f52606152837a92eb10044c046018c021e2c4ba498382a2000a4c0c31b084925fe149836e92fb00dc0ad497b816609d24bcc45308dd06662a4856b0ace06641d24977865e23aa1e1c11b01c50efe1e183bf0b810d9e1b3846092eb127c3d9497389421c3244ec7f50fee118444e815c91b3236429143b187620cfe19f842492e311c4236811d01c51efe28a87be92df0cd415d496d88a611b24b5c32706a514ce28a853292d3142c0ca49678e661ca41fe872692cb1d141d9873a92c70ca419982da92c300fc10b817492bf06bc0e186ac92bb12a4373495b8e920ecc39f495990160054156847292af0ccc197828c90ff02f4029483986660b023f7c4a90ea11076254845c8833107400d84188ef302f4027469f88ae1212349c1bd03521ab2341c37f01320dea33dc14d06ba143a33cc14d007a19c60bb817502360392329c3890a69191e2da87788c7f154443f463b8a9220e230bc54b0fdd003630b800c802f191c00b45db8ce2176a2ecc6710bb1174633d85d089f31a0c27c46398d2618ea2f1c69f0c711786329863e89f319e427c40178bc6005a2edc5e1002d00362ed800c8bb317640064619834618623e1c49f0f85255622b88c490ff0d8443f48398b6a20e22f6c53d0bd921de28b8876929b146c4a649018a3624023f7c14b0fdd224628d889092a7124c22f479f8a8e1e7a0f2c50703c9254629d876e8cd714f4335494f8b622512324c1d30c9124460e8891091d70c0c47548f38aa223ca4a6c14f1201252e04d83f91293004c11047798a9608243bc8278928f0cdc19484f2865713b419584f4928b152c48c46818d021a0c35188dc90ef132c43b4673907e0d4a337c6730cdd1a4634885248203040416b494381ba005249cc4fb0fc917fe34185fe8cdb1a4c33649338a2e21da346c51110ed177e35189310bab14ec49b84c7002e177c34685d5127224ca4a0c2a908e91a46348867e927f02e40f6493d869e11323bcc5690ef215aa49dc0170bbe1a342ea8939895a003249bc3c7126b07f42ac49338aae15540fe83c5001924c6115892f880615e2496c55103d500c601881fd02b524ae042815a92531dfc03881ec924f14340f6407180e2000a38cc3b30e31249622284f4924713b418684f2924302cc13b491f81a209d248ec53b0aad246e27d81ea8c571c7c26187248c4b18ac3468624923308242b4491783ea07aa48ac53f076615522ebc5d7001923360a988cc8d231a4c348855690430ff44104913853e11b2488c0df0c9121b6104886c921f02b404480d4921b033c03a80c0921715440f949098b7a241e1a884f2920b0aa4236480b896a202a481c53d0aad2406076819283330e8408f808d0c4e00520c8c1990a0206423ffc51b0ffd23fe34a864f078e156403f842691fb0aec193833509dd23ee122858091f30fbc1f6801491ef0fa41f5801491eb05dc0b98097008523ce2a7873e91e30c341a948ef89a623b6124859085130e941d3828905d923ae13e82ec91d3025c402468b868218a42eec68b0bba005a31ac3690c6a1182473c5110b4214ba467c53d119d239629d85548c671a0c31946598d061962471c28305d9179e34185e691bf089c423819f11bd2386249846091bf1a5430581808c4300f40ba460d8c42183246ec5410aed20862a1882091b715143b348d98f8215d2410c8210ae9235e261857491ab144c29748d38d2a1a0c32c845e91a31f7429448cf89521552466c02903d1232e2a3858e8ec7114c3b145978a2a072429845958b2a13ec2cb407d80fa018a328c6530ca121fe000807710fd232628081ea918f05d40bc80df03bd2316152846c9187053c12388c18a9e07aa2e3c5c70bfe056245fc3ad116922f60a581f2917714f442348b98a7a155245bc84b0aa922d629e8558916714943ecc67f0a7a1f6233bc14f03e517162e2867709f122c60fc88ac8d371a6c3028158915f052c0f648ad90321562455c555115320642ba48a7884e22962ac88a38fb6193244ec02f1139228601e8178913f052c0f5489d851e0dfa44dc65508bd21760bf86a30c171a0c30546658d0619923e1c1590f861eca3d7c84d0c5d19d642e836a8b9f19f42e786750f5d22660e08524912f06ac2924895896211ba449c00108b118c631885c50c9a109a448c14908a6143a3fcc1c10196149421387f90d01)) (q (ReplayFast.packedGroup 6 0x1b6a059c4510166111a58fc84316362c7a590c38911cd2c7e2b4856707da087a540c4c315012c762b58567163712dc10f496f890e25bc2454b1989ae164258bc1f1016e01e258ac207040a0052589c2131623084400a4a41961e29044214b0f8b3a295a1f5c5b307d52c3635a81bf0de92c2e0d389e896132c2435c84970e952c26247849d0d752c1e3a7849d0d7d213e4278524960b133415b83f49607123c22e4b0187ba0f6400a4aff8236039a57ec45500052bee08e817895f3105c00f4af78a120c44189838095eb037c40b84710622297a55dc4fd09fe2bb2517c3c1119d24fe26d8a2e8f6b146c0cb848b1576121a307c02100a9094e05f893e814f068424984610caa197c3da86070bea181423c847b02fe060c07d815902ba0c840538253010617743074af38a02142c245869f025203c2578c3e307ce0052577c3d907511cfe577875b0a7e1cfa577c53b0a861cf2576c2ab130a11b4238868306262bae08e801495d3075c4fb4ae78a26121a572c001009d2b8e26b859895c3112c272844891c70e9418288e295bf0ee44724add8a8215e256dc06f03e12b660d786c295af14ec40d8a7695ab01dc0014ad38a7a28b2568c241047e007a451c4f309da0cec25388a308492b3e4e38acd82120022455c53b11552b2e29d88e51032184a564c0cb1316233a563c0ef090d15fe2e286a10afd22a629e88a9119d2b1646786950cb22142561c4c30c192b061c582d48e6b003c1fc47198e321c6c1dc8734957f0c141764631819618c442a4abd81d2064a4ffc9ff108d2aee05d85808c0304a400f448d836e1802244c08b00290fd6246848887e30fc400883f4935312cc4d44a778986237219ec4cf067910162a1840491df153c477489f8a96227a232c46514ed2ae616c832705b920ae415801e946300a451849f9841227e255bc2ab07012ad624b8862956703c42454ab1805e0dba435c0c710d52abe1fe83b308492ab647583a08be700142f9886095570e4c1bd4aa983f21a6a553c5170a9e143a54fc4c1153d2a961138a4a95470a944b84aa1841e15b254fc0f1090d2a7654787e68f37123c3cd4803846e164202ec04b00b914a640185289537000402048ad915a15da54cc3c111c9228e45188e489ef06cc27b49b7829226da4d5c1bf135518360d3849308f219a430689e8952f0ecc412881911c920961fe8824952b07ec549c3cb0ab12a4633f8a8f8952195a546c1cb12012a2e1b080770aa20e9240fc6a30d4218cc3ed881f06d120064008a0a951305dc01088f4950f0a1c1604a858a8215d2541c07703e11e6e254879a91a323442aa4a818aea29fe351866510c5186e30d825894fb01dc1d44a7b81ee043253cc281056129de1408a4294eb0d6c4c0481f851e207c2aa448d89fa12320dcc1b902b929ce28d850e938f0b6c4e382dc94e308c4537808b03d129be0e2817494db05142764a6b8a2a29a60e78530913f083c44f4a19832e28640ca4a67813220dc532c0010085297e0bb8173012e297a531c14b02e62986105820d0029297e08f801494bb07540044a5b8626026c00a43eb94ae152c1f588f7100a2966108856894af152c2b58567042620123bec56b0ade1414283838108d605e219fc351070a111a19ec0eb090d01fe19f8425084e0cf403f877c94ab09042c94a538646028c3b54a5186a216f42284a4f8a36121415a8002949b1f6c45d49d786b2275c4224a4b833e05fa4e9c2dd13a60b62524c0270089291e04b8040948b026c04781ee94870c441584a41842223e251fc0e10f5928f628381749477024413a4767893a1d9a51cc09501a91dee0d2877a946f05d40bc81d501c915760fc855c946b034c226494d839608c44a64803800a200a1b3c3670c6d28ce2ce8590946302d40274a2f89ba1132516c3570b8904be19d812f09dd27b6342866713d928ae1a484ea945312a434847b38fea1eca513c64f0be317c407e4a2584521df23d2c5470f49288e0fc88709443169429840a38142028c2bc4a1f86620bb250ec53d0edd286e425876e9433049c079461b8fb6186a50bc0f3033528562d4823d0b210c6621583190681284e29e86909423083c0bc4a0f8a7a1712506c3b90a7e1562505c35707720daa504c5b711a9281e12481ea940b01d40f94a0383ea07b2500c3c113c911de18f847693ff067c34d49fd8256093a4fdc1f9033e171c351497d83ee25f24e4c54b0ad910262bc83230811180e0cf89c889ef07e401a83c102b6180c2ff85cb0d2a0dac27b884693f3152c2b54601806a18024fbc5b90a6d216642c855693eb131c2ee422b85fa1182054c22b030202a42bc49f38456012c0c0436786ce1712308c359070117661fe85430af20e64111806103d9080610085d90c2120a62da882893e314442c849ef89fe14142c741ff8bb218440ff49ed891e11e24f5c40d0b2527a6113817e93cf089c46e4777891e1dda429c49d10a5279629d884690a706e442949e3893a214a4f0c0bf017207ba4efc1450225277624289db8916133c07846018c020572469c8d30edd276611b85a50b252136426868e93af0cbc1d449d58022003c25f49d3850a0c9c160421f843a087c00a481d8ad2159c237809b103927461ed856b0ace084410983110029273e1ab89cd875e21524e5c703139307e40ac49c784f60b024e2c35108a1) (q (ReplayFast.packedGroup 6 0xf6c0cc4b8b81be2e2a632c0db177929562d58a54973707445cd4c6389a608fc2ca4c618a9a092c62fc80d0005317625a880b00de306a62dc0e116022aaa62cc2e70029315e18283aa94b31e0425c8a58942b146450a4c558e2e1ca4517873094a7091c28c8a5290fb2c3c3c084b9042221f2595c5191655314e467853d0df6211c3684c5189a6007a627c0d10899303e0078c0e989b092c00f461f8c3e29da625c223113d06060d28180989302440498174988b0f4c1a5844698570eb4467497b817e25ea4a9cc3703d91ece3d98c2a927b15040d08c4491d3081458a8ba11279222e44589528fcf15241ed88430ace2014474808d16ce18421b3c3670fcd311e58a823304e9311661583678fea0d9a621c35906f5235e2a088d6988305140e885bd0f6209c2257c3c5095e239261fc20b01b6052c0b94c3d8b7a204a61dc5bd019e204a5b7c14b16de005261cca05003d30de1198235003d30d61228c338486007a618c21f0ad930be29d840108061dac2e083c703f61562549c1fd1525289654a8a24985b16cc2b740ad815a022604480d2867f0f4419f4c2b8cc6218a605c66d0fb6233c605866a94471b4c37e8a230e9530a611c8194984f00f43084c258036103c14446a58cde1a924cdcc1b1602266a607c359007e303a611cb15168d308610281ea983f052c0f84b47829e2d1a60ecb0113ad306e580884498330bb453e4c05851a000a5c2cc051709305e1cf81f2982b10543ce4c1384221e02541c153150530461d6881b903615da607cb0107011e460a58790981b0d7c1d283a100de0ba400a4c0b875a0b7c1d04c098a1a07ca5d0c3d317412f961198be4980f052c1ac879098030f645cb479180ee30043c8480d82a62032099c5dd0bee04ca602c2eb0005300e175801e8e6b004c39a4c0187560c145d143c3878607aa5ffc11b04412ff63e08a7697f70d7c5fcc01f00ea0eaa5fbc4d30b29269637f81f90da910f61eb843f087a269400a4bf594c2052c5e24443888609d25d4c34917512fce58a81ea97e32c540f74bef8f020e7c1ce821103dd123624686d6977f16dc5df49b78a2a26da5f6c40b17d7103c00f4be98296143a246c7130e461afc246874e97cf1b941e086de97cb04f413a4be3921e09ca5f0c507038e05d25efc145039609ba5e4cbc910e12c6628b8b18962315b41508b1097bb14442c94bdb8a2216844774b7f874e2dfa278c4d30b5213c25ecc06f00292f5e37e82270dd129fe37386fb044e29fa5eac2ad172d2f4e0a58bcc97a313fc1d04769883a1da44384ac38e5a1ad437a8ac30dc12f3e03a840f07452f3653081ea979711e43964bc98ed211725e3cbb90e612f16021817893d714442a685a313d52f0e0178178977f103c5df83a2978310e413a4bbf815a11325dec149038e05ca5ddc54d074a0ea420a88ea9477025c51d4bb98e520f0438b4bb7921e09d25dac8eb175e10542ca45db8bb6148a5d9c02900052ec606d8172804300840014baf866223aa096c0cf14a103d607a812c975b2674158830f074113c609e84f09757074c0ba4ba988160ce25d3c14f0a2a143a5d2c14f03e129ce0a78a72973302fc5cc4b9782962e5a5d1ca6103e108662d8821897430f5c00a4b9f8e4a29dc38f4b9d8132026c0bc4b8b838e2e2a130c12b0b1d097e12f8261089d2df60a48b7c97371ec40ba4b4582562d125ccc01b016e23ac1d54b9794c205e25cac1af0dcd2e4e2a88791171a0e82197c01f065e29f62a8836114f9228627d8b6686070534450427d860609f415747998f3200525c8c03900592e3e53b86fc971b09f40014b8b829205da5c4c4c30da52dee5bd86a2970f09ec15d476189861d523aec75d0dd6067c37f475d8eba1d825c2c4150f0a0e825c1c019003a107a5c0c6fb03f21b4253fc74b14fe29da1d3c53d074d26ae35a89ab0de90e9e2a0875a87470e8c28283a696ff1d6c540875496fb1ec40e2817296eb2dd438e4b7b8cb2107439544618cb211843954b798d3a29dc3964b7783aa05ca053c74f0eaa1afc37680a70dad2dd61e0874096e70c241574b7180de025c0f84b6f94c22b6a5b6c127049d015605a802900a92dae0a981f28f230d843c84b6981aa09d23d1c21d0f4528460a58a1096cf0d644eb8b6591d60ea20abc381005e055a5b1c36916c30d5c393429b85360b5c180828c96bf2ca42874b5d8a1605da5adc4530909185606d817a845f18541174b5988a6121a5abc12701e12c7e2a3859d163d2d56229882a96a7114c5764b51817219da5a7c54f03e52d360fc869b108d28ce2a384d3146501061bf868300812d2e2198b4a8ee30ad43b84b4b885e0dea5a4c3af0c61216601a88588ecb114c3b24b47846207b2546c7b515192d1609184f0847308ec11c801e968713cc2758119028d14a625085289683132c2d48594967f05240e38900967b05240e3898c96770054156837a9673115c0014b3791ea010c00780e4966b1f6c48a4529838614a2599c48701de20aa598c32705752cbe0a388fc965b03bc12681929657091c2a7859896530534001455f8abe16c45948275012a07bc0f5890f015a054c1ea807896530c4c2af8119148a0052529c8ef0b22134400f498d81da146c0cb461d83f214ec30e86950d4609644a8884714a602044c64b27839e0022592c389039e14d2591c1c1035e) (ReplayFast.packedGroup 6 0x10ec5a24ca982a215442db800b003e04ec4038a6907ae01bc1444a698276202c00a8c9b01ba1804086444982a216dc00d801900ea3224297844909b20f5c21d880b09d5189e0a88a690816103c3134a6982a216dc28a8a6907aa32a400e834916860cc404483d307ae2e8440584f5022a11d43d682af85020aba654c3d50c4f30cc2a88c910f0a189a09ac135188d14ce2dd85330462073421a82771952048400f4c7f8016044a5e7cc8708da0c1c00a4a598a76206a440c0e117e9189e57e8ba6860301d42a88301179d057e0cf815e889301d42a88bcf074a309413e850918fd0c06224830118490f5603a8551061b091433b42138aa216bc1ea888114b227e41098b13061a189c2268bcf01a5333e11b8592966f010c0bc48938ce2143c4498b36999b124c49e40478aa2054c03b802d03e2025c02347b983ae1ee2182c5510036006403a800317f60c145f8455f8b62157a074c13b01d2044256dc14b0aa22b6c5e24ccb82da07c2517c3c1145d332627a84eb024a051a306c70d0e1e31a4358860d0db9331e24c8862998b16b452c8a5719870f8440249b193621872053c7230e9e1c4c14980a696eb156448e84a916e928be51786fb11ca279425486d097af235c5eb857899831c8c364861983f2186257cc6ed108e1b0a55fc3ab157e0e9255ec14f04862af2496c6fd0d8a24f435741a7833e069c355482d81ba11ba10cc11f0441054657c81510aa20864365863b8296080c0e98cae84331ca40a8863b0e6208643958717145e1a542ff89af182e1b82324c4ff0a6108660a885510432192410180e10f7613f460f8b6f00ee12cc00182a308d90866394873302a20864398853b0e2e2f1c39682510d9626bc3708c6b105a1ad40d08cc109321c1c01a815f03ea2174111892d0a16054c4b8829f0005217642e857699831cb437086b5034231ac3998bcb150219a420184010bea04cc07d4b77808607c22afc55f13f12c6e1c6852e905b054410c89211059054657c815089ef320400f41518dea1ca4396871709ee052c2a8873318d6150458d873102a21cac517868f0d3a15dc1118227101a07cc3708075009e1fa20a8cb1b0e622f1c39985410e5a1bd427b814b02a21b841138a770d461a8430587db0ab207d45bb8cbf96161ad25bbc0df16ed2c6e58d84f6990315446404cbd8d42235a65dc5110b42220a65cca3103e532de2ba853b0e6132d6122804d0fd132ce072811b150532c651f8b6f120b12cc4824791829615443c8807710fe307c0b6802c947f003c51f4caf82ea20e60218c1e82a3052c2a881c90a2a14d40a8850908aa0e343c180df08d2002450c8a3115fa307c3c88a6110720d3416b478394c612cc4a041518a2a15445d381510f0532b60ea8af4995707642984ca98a2a053c0c94ca78c1627a2640c4170baf092c2c9455d8bae1572443c515029e221a609c89302a129662a88567182615a227bc55109ee16b452c8a5689ef1b2c39887170e5213dc37a4c4d8a76320257cc5510a222f6c2d08c1515f23132652c55100ea0e944a581f0989b16845ed8c4d17b932561c5853695a316dc1c583510a6e29744e347a38b5215343d18c150f0e2b4464a47a38a9a16a42c98c1515a117f62a6859d0f461e042b5c56b0bf9328e1c585b70a6e0d4427a846f022a328608380e2993f14bc29b851503b127161c589c4993b0e2c1a88ae90012271a57fc1d715fe2ba264dc13b09d924862dc81d7028a251c20f80bf1241326627988f191e213b24c5c98b0aa91ebe3d78854992f168464ac4d30b21324e08d847490af07e442b4b51817e2d42540c5411501157e2af894e981b15446064c918aa22032538c20d14e1316e2d987a311ee2c72430c1b310c1305e0d18860944b14ec5124aff8b7a2bfa588c35918b517ce0db85f291d316f447445658a962c4221ec3d30879157e2b2855e94a7153c529439d873a305a5fdc55117f52f4e0098bd28faf150c3eb49d18a92274252ac41314a92dbe2a88b6e982b153460a4b858a9a2e12197c32f15152cb628c8b2c991f123c2914aef86b22bba571c51715c52b061a88ac094e305245384c638b52318a621c3db18852a0e2a88a828433152410c475d82aa1d72592c33305751d9628d87649543145459242f38a962a82171c2f305c5299e1bc8a669353114c4d44a5b823e296a646c4f506560d4a63fc30708d92ef606f8bbc94430c3c23649398a222882416c5b90fca05140eb893909fa13fc63f83a1074a20b448788eb04f211b4046880a9917037c0ea8113021e04ec07b4c81844e067c6404089889a02241d14c8989f613fc27e83a507562e8413e8c87896a11b2473c38d11cd32162db838b159e14da3b4c2930ed12b3e2db8351089e111c04a80d300360064567887895ff05140898aff01ce09e408e89249907051408880f70252049c279844504ed19ae335871c990313e430e4857836600d4045c8570c39010e011808b00851e5e3cb817492ff1bc401a897e98ef0a4c63b4c7f98fa31fc1fc4c7d862631f263fc09b012a09e263ec30b09e931ee24c86b8943f00041b08a1f075531e6141800298ef1ebc1b44b1b8a9216b43d18781163915ae58d856a98eb049c07b4c7386b20f441c3837a98e3052450c4c6f85261c52636c115022e05e2635c4c30e652e265c486d898d3130c38a4c6786b2)))) (q (q (ReplayFast.packedGroup 6 0x12d44058ba101a224fa027c349081613cc0a1826317421132022c1510112011400c81e5008e013c053c71710f21ccc053872b0f661cb2134c4c30e59013e28a81cd0fda324402741e5827a15440a885b7100e2c5462381eb01a2140440589250a5d01160a88045011216dc2a88bed11ea007c198834901ea0cac0f281eb0a1a14041d0843d0a5d029e05386c683cb15442db88e904d2296c5e88530834f247c40540f58b6e050c5d0844d074209b43244045808a0222053c70f0dba1c3449e86b0808b054402283eb0b6e1efc5f68c9100a2243400f834909e613ac0a18ba1097e303417382bc808f002c57f404582a216dc4d7800b014e01141a780f509da011c0a180e281eb0d3c58a84b5101613a45d080d100de28ec04e404788ea0abc23740458aa213cc27581430966202c5d08b1501a201bc04e8c25008a183c5248046814f16dc0eb8c8315d102260a883eb0aa211240f28089014e052c24681a7025607ac0fa80f50e65069e0a885b708920794053848d01120fac0d38123124613b45308b6f1506003c30641a782961ccc2a881eb03ea03d639883d50e2e03d44188c7b0e9503d63b48a7e814f02240f2815107d611242a880f5025604a423080a7034e1f0c43cc8310e551f0e5618a7e81eb02240f280f50f86048c0a885b710f213ca40cc53b0af2206448e47c381ea07940a885b70f8621e62188c9e8f87022400e82bf02a20fac22485b70aa213cc275813713aa12fc10c8307062207ac541850b0a1a3012230c515029e32e40cd40f5811207940a883eb089216dc3e180a7034e03d4111812309da129c37083d50e2e1cac418829308c224b435186950a761dbc5c4857681eb054443c834f0f8616dc07a843b193d03d6440806f002a04dc07a4879803216dc2798123026e2e8449347c380320fac2a885b70a2a053c1218c91009e066c09081eb03e613b40378218811305445f680888c1b04745fa448d8296154428a81c90f0a224a0d3c7250e2a1c0c3a886ef0db21b040fc81a70f850af615e8ba887ab1834378408983ca05442db80890b2e0f54127801b00ea13640a5855116860d3c5d143d582a216dc044814b03ca11241f58551192228d41ea88f5003e0d244938bd317410f560a5892309da298425f89d5023a2f12044c1e502a215442db8c9f0112076429884ff07aa093c00d8075074a10ec26c8b4287ab14042a88a3510f223d400f8349065626ec493408982a20fac22481e5091a16dc1ea8a170446007c1a48b4309820cc404483ad14f622b43994a7b8dea29a60fc86ca942f0f540a785151922013c50b48ad8a7622b251ac147022e07aa4ddca5b03d523d600d84d890f32d0c1a48857937a208e03a801e83cb05442db800b03ca102c207801f0276208c0ea8537022210c409484f2904705441f581e50816103c00f800b0892215c11187330e2e208c39848578276103c20583eb0b6e21e4297843109e613d4300810d0603047407341e582a216dc0058a6b0602006409d81e503aa04440898b6d01b6324442b4627974230320f2c301027600640a885b7001629ac22483eb03ca27f45b68c9b1246043408e84be83cb0c0409d8019003a05442db800b08920fac43c852f03ca01bc0568627043223d4300893f021a04745d048f58aa213cc21d81eb0a1a0e8416f872d18d622f2313c13b02a216dc0058551193613d42608627087614341d082df117b1bd4365872b0bda1cc20f2c55103ca220452d81ee9103154460483a483cb04ec2a885b7193613d4313843b03ca07ba43cc13b0aa214043138c9b137a01bc42cc21903d5189e00c801d0aa218040f981eb021a01bc5ff430182a216dc53583010296220c0ea84ff0a6e189c1278c9111ea036c42bcba11911189e2a8801b00ea0e945d0843b028221e2180c1510b6e002c5358301049e007c1a4892717420504195811d14f50c062a881510b6e006c03a8627016213641808857089a13ac27981191741215e1a7843b18490c0603a83eb0aa216dc180852f07ae2e84280814109da08640f848238dea215c365462780ea006c2db8a6b0aa2324402884d9018226f4297843f088a2efc612830709d511260a885b70c4e1124205840f10b2007c440882313fa048c40384ed096a2dba411c551117a01bc4058bd3002a0d3c41188069103103c2db81d9193e14c4218888113fa232609184f29103140427e83eb0aa226f403787ad17fe07aa42cc1510892103c20586270aa216dc0058c8b003e04ec4038a6907ae01bc42c81f503e214040a9852f008a10d404e485982a20fac3138449081e102c2db800b1916007c09d83fb0e6622044fe8b6d1936044425388589103054431384490b6e002c645840f0816007c09d880714d201bc2a88881094e26ec1fd85b70e660fac2988859833a0e9c39888590de61b7c1138cc10c25216642c86ca910304ec2db84f5086226ec29744498c4e05442a885b7089228d400e8349049e324456d892707a60f5c5d0880b11020cac0ec8117119214c256dc3490b6e249c1eb8ba11016050419549278aa2113405680d3074a024c4934a3582a211243138ca9168a28d41e983d7174218fc4404a358b6e2a2c51a8adb01c232266068002946b2984106834f14692d161f585510b6e076400f8c9f0a6213f427f8501191201bc40587ad08da2ffc13e81eb0742) (q (ReplayFast.packedGroup 6 0x13ba496c28108b1249e3a786d710a61afa492c073157d248659185248fcf16743f3490d8a2e135c0758487106320c41fa4893916a1bb43bd86d68893115c224801e910f0924449800281eb145c1ac854d110e23b44ce80f5082a105c5c384cb04da1a7c53c800300ee2bba476c453054a1dfc28740f58a9a11845d6899d01ea2fea443c5170a9a221c23088ed09961664125801f01ea24345458b84921b007c1ac8b0111eb000c03b83ab064a0cb41fa80f1028213bc08f8a8281eb145c22b80f491db15342308b2b048e053c26a8c38910f145c27b854d082a105c20684cb110e007c2c5853311d30d6455548c98e9a12a43ac48bd89361274358453396020f641cf813706a614cc0f748ad81d60fd2449c1530739221e476801e8113052c044483188ae0aea417c4cb0ac51f0e1ac800102a601dc630805315160dd4016460d849601d430647b386b23244020424d849a16623b6c3591335057e0fc815e89ef168427b476987121f1227bc511182a13da3a5c1d5187d13de3a5851109ed1d2e3a585110a9a2c842698c97024632623a5c3590a9a0f44639840d15591cd64e88c428d8f291c0f746a586b22eec308466d847e2c62335cc0f0029192615d826c8c7f03b40e787b51201189e131828304d9029e02285130aa2029c3138417049632044ec89eb0b360a2603a824b082e006c2a881f302960a240f74627814e011428985a117b6305400f460f849232422f6c4d700060ad434f446184922b8a07ac4d505721212053c551008a013c2308457014e01d405f8788814f029c4d780f5014e3314022846108ae013c2a8841f1706000c1998329066e01dc19783f50e6a03b40a38ba50a67296c27740f5814e01142308457009e102c29980f517da0aec26780ef07e9029e022804f0a26029c2f685b90f7214bc20f8b83071a03c458245ed814e0114230850b009e154459c80770bd910e6300894b1831029e022804f0b6e029c21c8bec814f0114289804f042616dc0538c91008a2ce423045ed9706123612781f281eb0114289804f08c2084c07a840b08ae142c2a8838b0a5e14d42d7800300ee29f40f8897705da0b7452e860088c31e14022855105be118400c804f081e01d405f8921174e1e242dc851301e2122c15a838d11a911860228513009e10bc16f85b9083e10bc5f58439899e04f425e89230872311a218c2e917e110b638082270dd90b7e02285510f0a10f4662804f0862103c03a842d00060b7c14189911296278216fc551008a013c218801900ea02fc5a88cc50a261e1421e842d081e0e9c21783fb090a122c23084c101e20ea416f89770c921ccc65b86a30d42182c3ed866d0c1e12343358b75145e2e0437c85ed0d9d123636b8aa50e0110fe64880028863144c217801f083e133c18285b7042613ca217c333066e1212216c0bf16d50c160928121090d084e21884370a5d03d6216842f0a5d013e022830501ea142422b85b7042610fc2a88003099a013c40642138b6e144c29884570a12084c21fc63b0005084e2db85510036007400184cd069220345a1824f030e062444340f5860a15440228513042616dc266834904c613cc2758119174211341d180f50159084e02283050b6e144c3c2863b0006123431383d304262c540a1843f003e08d4417890c84270c1402285130f0a18ec0018627091a10fc5fd88eb05062b04109443f8b6e144c09b863f0979084e02285130f0a0c1431d848d075a000c31382130aa210f41d385b7090a09b426084cf00ea2fec4758c870a1e053c298852f033a10fc39880510182088c39986a510ba1b0a352c8ad0aee1c5c0fc8b810d4618cc4bf463f887614ba182c551008a33141828509167201dc545863b07560b9c31f463b8aa201dc31d8a8a8513252c144860180222522182c0450aa2144c3c28305099a098c24283ab05722b52182ccc5060a01142898581046a091403a8551087a18045cc83ab02a60b7c0018283090a2bcc24584c1117a1926289883b08da03fc26d85308c7f0fe404d8a828c77315c31f460f8db61bb45f38af88c031544022843d1949160613687fb0b02121a1eac541094a1a9446e4305992201142898b39060a13341ea8484860b18042dc8c91008a144c001835f091a0c14136801f056a04f42678c988c1b014406c80c08c03331464880450aa2144c001835f091a11841418bfb0756133c037848707f20484189830b09dd12362a883a1074a01d463c826c88c3331402285510a26122c24280030c020d7c03a843d129607ba224c2b90ed910f60a5877487ab0ae400142d580060af600e801b06be300c1d042af856a2bca136c48b0c021212131c331065a12120a8c487066a122a022c151008a14444f585a3182a1ea2084c109003d097e634870e8213073c55e4093865a0b52022c151008a0e2c04989f706a23274205825f071616ec29785010aa231145f9409382a201141c585b706a214dc29785150212024c568840b159d0426053840f0162113a049c151008a0e2c2db852f0a0213f429b83eb06a215440498c850816271c64f810909ea07964ea8858812716dc2a88ca3096a202c5d0806f138a024c0f640a793fa23241274089841607c2023c2e9062901162a880890c7602240a88551008a08d4118823303ca011c05341e582a216dc00f83490816013c19880f50656) (ReplayFast.packedGroup 6 0x24c10a85fd00ee0fec39687290dea1c1c5e38731092a14f4290867f0d0e1f6c3288559084e031c03f42158e5e024c0a986cb0dea08540da885a842b1b2c37a8bc7149a1cc20a9c24917de2c3a03bc417082a153428b8153059e085403b42cf82a6145c22987850a9a2fa420a841702a6145c229826d170e0cf44b841538a2e054c30785ec85671c8438e87230a7a28a20a9c72b0a2e09245198415121a024c39789ab0fba315203bc5ed0002024c2a6824900ee054c519843903e10856229826d0f0a0ad45af40f5970e25c2049c0f5012610342d3833e83b700ec1c0409385c60b3c15982cf0b52024c0ed8b01028608540a582370d8e28e413a42cf81260b8c1678b0107b20b4c1bc84f7029629844118b97125a05d2169c0f501260b3c1ec8b0105c613dc3f3854d0296298441186c7140e007c268814b14c2281c00f834705a62e5c3af811509dd0b4e1d6837505ba00240a084ef094e0b4c490872e85a719fc3ed88b90e610b3e1ac82e31726076e1718093184e153416a83590a9a0e9403a8c270742007c0a5880d0b0a2982049c2e30126076c159c5a901ea0a9c1ac854d162a08dc5da83a107562c040a18bb683b7024c17183590a9a076c5d784d309a22fe20edc0f501260a74155828f09ee1f9c1718b2b05662c0416982cf04920ce40ed872e86732cac1ac854d11ea007a167c0f5053a153462f42b385c6162c04941db924219fc3fa87db0e561cc41ce8a228227238c1d5409385c6153404985a9046e164c280858307ba2c040a182050d8e2da2049c11305c60e7c1ee88230126076c268860d003d076e27b80f505c60e7c411809302260b4c0ed409381ea0d642a687c30125076e0ed8b0106b2007c1a382b3059e0102159c00905ae0acc00142cf868e24f416783391806000a049c63b00ee024c1d542d38a9a01d412589bd0b31024e1a3809282270e7c580813707ba0eb41718c6309a613dc07a87e70a9a11841248b2b0b3213f42808c87140e07d452d8bff09de0cec0ed87b305a6044c27887450daa1d6446486ff01961572278c921161219fc3ed8892873f21d4171c2e3082a105c00f839f12ee13c43bc8a7c873f0b8c1cf84f1029a309c01e8b010ebe1f421cfc415082e0b8c00f84d301ea0d642a684f1029a309c01e8b01073e0dfc016875f026e21fc28c8c1301de1a942c344f1882a105c171801f09e2000444344f1882a105c17184f1003d1a9616584ee89e300043f380f50a9a01dc53e8153049207b4176834d060e13c430042e381ea1a9417187868fa3038423a458789960fd2171c2e3181e03d42c38afd101620222c3c2e30b0e1de612487d08b0f0b8c607841701aa18442c385a9027a08fc13b816d04e9161e17186110ef213dc3f383590a9a09240a58587137614640ca816d03d526ee39789210cfe1cac3988a8f083b123c39642e381ea1a94171439d891e1072171c78705c62c0409b839b073e134c07a83590a9a09241ce888703de142c1468a5b09de0b2c02042e38a9a0b8a3afca5b15f51d763ae875f0da9252e0dd8ad89293114c64348e3865a238a406c54d140d1b1e2a6824b1409188e2298aa685c7092464886c6852f0a5c31182e28fa3052c1ce46c78c22263c363474d856a0a32352c29d0005161e59c8aa6849b1464126458386b2161a299c0db021903d607a86a50a9a14cc3e885ab046e01d42c146a58a6603d42a687d100ea0d641e883a10b4e1a941a7834905da300c388c24917ed1a962d3854d0fa20f44056844c81eb14cc07a87a30a0216a4631854d046e16542688c3881eb203427b80f512921d643a987110a66153435283ad1602208c375894b13761d3451f8c0715f926ee2488ac492971bfc3ac853d0daa26944ff49498a6616746334823848e208a474c14101b6044a442c33b1109203629986a51602203411b854d0b52164c2808c20901b1a941ec8b0109ee15344748379101a052c5308bd3172e05d4123892d81b6077a406c6a511d20f6c1ec8b01075a14cc1ac854d101a091c4a48c5d054a000c03b863b143e0eac19284ef022e2a0a406c5330a9a2034411892d129123a627b86a507b62c041ee83ad0a6615344748247129626ec62e8b1108e926ee490867f13371f6c398897f919e1caa4a5c5330a9a252462e8c8708ea11545ff8a83000523a6299854d101a208c5e988e8904715340a78b2b03e6134c268882291d31d7c474852492931cc43af85250cfe1f6c62948e991d22bf464348e98cfe1f6c629873090eb0d642a685878b0e0e9242cc9ed10e91a96299858b11d1160e2c185948b170d645c94587931e18422c1c4d118a114ce2c18787081a10542a684d3049214ca2c1c4f70e5e161c2c5858d0b06140427e840d082a19cc275880b00de2164352458b882a103407a85870b06163464c87e7082e162c09d801e8b0f105c20a85870b5223bc00f45878a9a25244bb8b6714fa161c496c2a50005161e07a83590a9a161c0a5892d0a1d162e43c85210cfe1cac54787308b0f01bc3f3840d082e10542a6897f029e294c00f858712960d4c2c5801492ff0a3c07a87e7081a105c20a875f0a4a19fc3fa87db18a21cc44a58353002a1e1c09b84ef094e288c58186fb143a1b424a5c2a10005162e09b858a90b315345b8458b993213bc2c5885892931034474c4f711d124f60a08113023a))) (q (ReplayFast.packedGroup 6 0x474276404f85762cc400e804e815b144c2db852f070e0e2c4418597004e1eec4ee85030a12142c62d80a70cbe1a0c1d386a50982133426780ad03e6123411180bb000600b401787170e4e0db4317869d0aee1cca056c043015a05e41488a5b127e02e421046a587ea03c4090812712462f32341c4cb17b619ee07883f48cbf2d8438b465d8dbe1b9c35686dd0dda185424f8293179118564ae86ec8b971fbc3ad445d8e6e12a439e436d94160db4171c71305261d3a148c179172e082c0abc34f1991035e38a875b02ae1c9436088f30ea2127c22e83b90cba172c5b1404f899a2d0a013c4530a26009c00082910b6e0b8c027880f01ae293c1c640d7852216dc01384db0cbd013e01380d704f61d8c289829108a611b426d8b5901e2129c2d685a105c616dc3dd8b83009e1ccc39887290dea1b8454b872681af114c2898b5b0c2a035a29cc29f056a1d8c06b42e38522009c2298a3f13520a941ad801508da1a0c01f852d0702296c1714291804e114c28987bb0b2e220c297853101ae09ec15a8285057220ec236816f02c6202c3ba853905220e1c1c08c0f0ce60eb420b8b430982132c39989670aea181635384818ca20b7e394888f0de90a4622980270a26220c2cb80d7050a14c413d883b02c61dd4236880b0962129c0b5816f05720a0c15a852f0f760e3414884870996133c26e801f019a181439984c105be1202302c3d7177d120629c86e30e7a1bdc03382271822027216fc4c10a720e5403381e9013a088c1d687310e2e2d843524291804e144c441859701ae0ad4297838d0846114c142853104f620ec0b187750a7211b4405807b0962129c3dd80f10902049c20b82130b2a0b7c39987310e2e1bd437087070e4e2d841dc8227103e2b7c56583230d2a101c319829080cb1c041dc86f2804f114c2898003029a32b401385970a5e035c302838907160192302cb310576105c25ec0f102a1019628984530006053465680270b2e035c298852f147e0e34482801505920adc165883b02d6105c00f8065097a1b1c05d88cc897b141460f4417860a12f206bc45313b62d6a013c4530a26000c0a68cad147e16dc20b867b004e202c00a846d05520c2406b8605099a133c15d8ab281af144c1c6880e804f114c2898003029a32b40138b5b09161c44267875e804f16dc2d684530a26000c20b867b029a143c1b083f10056009c3dd877901ae083404e477988a6144c0018417029a143c0158cad0036006415d875f0a26114c24384db12f211b416489a102d6307a20bc003029a141420b877900ca1b1c05d86d08ef3105c00c801b08a6144c001814d195a28fc405801508da0aa415d848b0ebf32d4078441788a6144c001814d195a28fc3dd8711082e202c00a846d05522e1c47e8721803a051a388c51316b6133410a4417800600e4282814d082e0724029806b0059105e01c8011029a105a368c20d03d11b1e0a6806517211a9640f85768cbf114c23684cf102e144c13d848b01e2203c4aa829f0719185644184db102d183e289852f0b6e1ca2306c60b1615181624384ef060a03c22fec551108917b637283fd0dc501fe03f85588b8f0e9c3094599976200520c1c0e10029016632a865f0c0e17d4302818301fa01640ae458b8b7214ba2c2c7190e7a1d1c1d787228abb1b4439b874106ae2d22045c1f9011515362898530883f0ad414f82d686870d341a184cd0a99106e20d8077083d13de5b084f706d504e6075813902210d0e15b834305ad153618884ee89ef1c641d7873c89e31ec430a801489af04a4491429b856a0a6a230c5070a06240407687b488730d6c1ae8002882f29840ba441583a625821cfc38915750496206846d003a04941cf84ea881b11b419584f5073f0b44339439d8a2621ba171c14b02ea298c01f8aea859f210c26d856c82ff07e411385c70c390286050817e852f0a5c23141578e4a31bc3a840c783ea055a049c519048e164a03bc0c7012601dc206854d05c6007c1a48c1509a213cc27584ff02322e841d082cf07490b8e1258075137a3202063c09300ee103438840938b4e01de04980c700ee15341718045067f1444265858e86730a0c15d42e38b42031a144c075157d066625a84ee818f031c0cc80770a9a08dc2d485930b2a134442b40c78e5e031c049887d033201dc59584d10512007a097c0df08e9031e049887d03321c5c3948bc70e621b8437a8897035614f433f86870d12217c3ed86510b9a1b2c45a8a950aaa052c0fa84a7095a174c171801f062e13442ee80c710ce04bc21542e38a9a01d412581ec859f01bc62c424d81da2d620ccc0930332011426b80770a9a158a0ccc72f00ee024c2a6824903320cfc2698c63049a166437a84fd09fe1b845e38731112e14f433f885f0fb60b3c36585550e5628fc253846d06720b8a19fc0770a9a11843964339861e2dba171c01d11020e8403782d591d62f3a169c9430f59066603b84d30b3a0b4c4f7812309da330c0cc42d389a616742ca421588a609b203bc417082a007c03b823f082a153426985a9027a1e8c4918501162a30845ec895282a72c541384077882a024c2a684d300ee01142888c970b42049c09188d507ea326416584bc80ef1cbc0498153042a01dc39686f5178e1cc429e885f0d960b4c3cd872a85a7183c57e8cb0859f123c54742158e5e) (q (ReplayFast.packedGroup 6 0x8060ae81590106080223bc811099211da2c5c5210af72b4c33f456b8a8e1674520456188a6122a282c1b50c3913de2a0893089c3051448444c582823232252c3890b15022e113819f011512062dd898f08cb074c29b430983aa017a0f7c309061e11320f4c1ef0a0e07a2230c72507821d6a22ec14915e90b8e17189970e7905ae64c816b1685111e20b8305099e23c221ec1f51419034e4e3801b12c6111c227809501a51066289838b06a216dc5688c95003a074c52e8b43073b0cd416d437185c21314252436d8fbe148a197c35b054a0e0452d84728607153c66742918a8615d2056c3870b8500a601483fb015a153c417416b86a6004c0a340ad815a1cca014c5130f76009c027802912fe049e2408698815b017c0e4804f004e15c40568127052205ac39542918ae207244ca83fd0e4e154421e84570f22000a0b5c12700be072401485130f7605ac56486da82d714ec01485130f7605ac467416f801e0fda0b5c68f0d3a184c37a412780be07242b880ad024e0e24307412780be07540e48571015a14ec014804f004e144c3dd812702d61be43a086e5119e1a3c34e89670c2505ae28987bb004e00a402f81c903aa15c40568127009e14ec0b586db0bda2574065898a82d715c42a9816b0dee11744b38aca82d715c42a983fd02dd049e1ac8551087a115c001816b007a32cc600405f824e017c444804f02cb029c4b3412780be1c5c027872911121ccc014839d0e62049c3e386330c9a1a5421288e505f2144c3dd802700520e7402f87310a7618cc34a862f0bc61a74053845d06ae0e5c17088cf09461bec512857a824f144c3dd804f00520e7402f87310a76052c05384f7005e05d40fa88a505bd017e329800b00be23a4444804f024e0fec4b38b0102c9049e0938513073a2224014804f0f7605be39986f50dc21cc416f853b0ffa184a093c05f0ca6002c2898531073a2224014804f004e1eec0a4863f01da11844c6850908ae044451884e107ea2c94089896705be266c326405f8a261eec013804f00522224329805f12ce1cac37a86b50e0e0b7c0de8005093e289a02fc0271342194c0a5867106ea05aa014c02700be07240a48127005219e459c816f06b215443ba416f80be07241ce804f042500a602f81c9024e194c005839d111205241d6804f004e2cfc31f8461131a03a411180bb167200a41d3832f03e2259c0fa873102de15e44ad416f8d421f6c438872a824f017c0e4839d009e05ba02fc05f0a2607541ce83ad009e009c39481270dda2f9c1d987690dc605ae1ac814b0aa21dd459c8c27133a29f2093c04f00be07541ce8729024e05aa0b7c0a70b0905ae3a583ad0e620ecc3938165981a2a2c00141278a261eec027805f197607541ce872910fe049c38083c102ca1bca093c87f009e017c65d81d5073a1ca4093875b07820594392412799760fec0ea839d0b8e013c65d8b83083207541ce812682cb10641ac814b0aa21dd422b88150005049e35485cd044e0eb40d480cb04b22f1c0fa814b0aa20d641298775065e2ce202fc04f0a261eec02f85a10996153c5ed88770ac62d0c12583290835017e1d6812702d61cc41d6812700be183c1d985130e4e0d641be837b007a000c0b0c4570521017e28987bb009e0eb4093816b02c2059439887290e660ecc181805f02de1bda02fc3b306061a4c02f86e302df2ce41ac85510879017e1e28389044e1ad4383800500be183434a8c2e80bf032c29d85790d46179c0a58bc300bd059609383890a26013c1d6816b004e059422b835b13ba09ec1c081690a1e1cc41b6872882cb0eb40b2850901ca004c158838102cf00f4001416581ca045408e88fd13b9058601381610a5a059c0b881650ce1059e093802702c214b433c8b39009e1ca428983ad024e058429680270cf205bc0b383710a1e05ac398836d87660a162a8872682df05dc5ae850d0702277413d800282c3049c1c4804f004e144c3dd853102da0584142816f14861194148c27b13b905be0b7801318da3232142c127009e0eb40b5861104271ca439883b30e4d05be6648309191a29e4182814682d7009c28987bb073a16b458e850502d608740b68561043e3324184838082d716b458e85070ade12e4402803f146d049e02780ad075a01dc2d085850a8e15aa056c0a701ae1cfc02785850a261eec4b380ad0dea032c213864b0d3a1ccc30986e081af052c2d6854b14ae083c2b489c1100902b6394804f87d6144c2db85971106013c22b812713ba0a1429783870716009c06b80a7015a10f2093c5b70a26132c24380f1024e105c109859482c71ccc03b865e81af144c2db852f070e029c01385b70a26165c441852f07160e1c02784570cbe035c00087bb02d6058c260848701e20c1449184ed13aa2fd20b5c6df0dce1ab436e86150cba127c149865b03ea052c5e141638e621c5c395854102c61bc43848227077212a440d416382c61a844f386f482c70a4c3fa87c716c60ee422e846281af013c28985b70b2e220c22b89dd05720a0c298852f070e0e2c013816b02c605bc0728c6d023a13b427a84cf042610ec2b78bfb0e62197c38b872b0e4e0ee438382930c6a127c35a40ad8b96035a027c513004e16dc2cb88830f7614bc1c5804f015a0a44265853102c605ac4ee850303e207ac05b89fc85230fd407880e50242) (ReplayFast.packedGroup 6 0x76e3d383f4808f002c086814116020d64023801503b6121c4b7848b0f4e0a0c2a8899083b72ce453c81da808f002c0868141160204ec02386e3060e2bdc281898f15dd011e3008077008e140c28580b6808f121c4b784e30542011a073c1070602039c0098c8c83af03b436580950e6206cc37086f500ee0fa40eb86090fb607e42ab824f89521caa0ebc9e90e6506ce18586c303661b6a082c111021e050407340418d8a089c36c4025804a130405389a103ae0fb404a83e90e621e9c03b835900820fec05c824f020a0eb4158c37b051315445b3424f8d1e1a7465b8732820b15542ac85cb11522e02020c0750aa20d641b083ab171a0102039c5510511009605389a103ae0fb4289824f056204140398487090a040c15a8003012a009416384ef13aa0864541402580060d641bf80250aa2143a082c2b707ea041415dc34705b501ce039801e8563029c1f6835900ee00740758ae70a062ce41588b830c750ac61ac80ad18e60f444c78b64849f12dc05385131342073c0eb83ed06b201dc15d85030a16115c59c8073049e134c4ce82b107b229f2269c9b906fd01ce59c850b0a0601cc1b0843f817e07ca15dc359090e121421f801b05762e1c32d443f80ee007c5b682b9087d12de00e80eb10622b9a21dc1cf13661f3408a80e686c30d84000801b12490fc63b781f903661a6a1f6c5130f890fa61f48077012a0e9a1f4c095036314f41f4417f836205fa0dbc3ed036e06cc35743ed8d8a06f435543e98a8a1cf21aec8550de50c2e0d481a30d89001e2e8800685970ff446b425d8e721d0c4e686d2828f145c3f141258b1211e208bca810e5902562a585ad012a295a016c02d0005025609284b9022e16b441e88f9012a137c16585110b2214c412e812307e2051a165c125097223e408b883d07e2045c09284b911f20b2c18580d70e661b2c38b86b50e561cb466686e086170d74165c1250972025440285ad0a9a0b2c0a3812314890b2e12e855e812b049425c88f9022e20f41f8830b01ae16b42988117024a12e441e82cb07d202540ecc01f0836134c2b14095900a02540478a5b07da1fc40ec43ed848209d21f4c9470f3d0b2e092811705960c2c06b85ad097223e441e835d1636045c2d68531097223e440280950f0220f452d84b70cbe259c39981d90a8209d462386790446007c1a384f3098215fa1aec125022e035c2d684b911f21e0441e84a70f7e1ccc2a0835d0cbe1cb444586b486bb0d742ae871c8597049452d8805011e2e9418580d70b5a14c42978125100a025425c88f9022e20f452d81d904ea0e341f484f305962d5c1fa43e9846a1e9a185c125100a023c52d82678a0207c2092c5ad0ace099c00983e907da0c2c2d6894f0249099e2d68b130ad104961f88cc8822f16b4258843b024a13f428185310ace15a404d811704ce0054187830b08ea041c6644125896216b423681250c1a159a092c43b096211bc08a85ad09f604946508530887712c42d684f5087620fc2a5881c887712c42d684f509fa140c29785670ad210ec63e809b191a00541688c928f0f04a409084ec8eeb153c28885a510051ab609e823f04ed09ae277826b09d50c4e1898a5b0d59194e28d80f2881b0f9461641258ca612c43dd85ad0a5e28fc3ba840d024a051a3bcc14709dd1dd62d988f7199215bc1a7821e807300e4001475f907e332239bcca70d451c261638b72882303c407a42cd88220b32373c33708350b36209801e82170ccc05e801e809b013400140e981da24044c680bb0f4e0fd40748b31001624f4073810e81d303b41fa8b05003e04ec074810b059a0c04277415191da25c207ac15101ea122a08ec01b023918c62c7859111de02fc00f45b183961fb21f8c0a707e216b42d840b783e207ac05b824e8b631ca438b85b10dce0eb405383f101ae1bd432f86310d9515762ae86fa8dcf0fec05383f10a96059428888cb0b2604ac125879f003d1b8e08684df090d16c605383f103ae08244a785b106260fcc04a87d28d8f0ff445546ad83da308404780148d530e1c286837d130200ee01d80028d4b200456f46838a2a05240e48a19003202ec07989b68c4f312406a45998b7a313a286caf1167513c6237846d01c21faa26dc03f07ce0df2136c42f04d90d763a8874107fa1cda188c23503d505a60d786ee827f114c57a4139827e05341888313027200f41ae8380827304e409f814d06220c1c0e8800308ae0d6c3a6868302e2054e00589de827304fc0e88175007a000c0e8813f029a0c44189830708ae0d6c3a6828d06f6002c15c8139003e074402f8c3b072505360e889610f62166209fc1d1029a000c3528153054a0c444ea84f102d204fa0a9c14d0a16000c28681d1028a054c18383130e9a0e040b48c7e82a71a943b1814513aa14040a6850b000614340e887b1002a23a400582b50e9a121431384db02a51a9628387e082a709e40588152827f0c4414e8015001604fa341c1d102ea2e6c52d831107010e0e1c983828cf32c5411a8274889711342258351072119c62d287be8cdb16ac336465d8dfa125c357465b80020102329c4b1102d18d60e38c3f11f20bca30ac49b0a41183e0e985bb0a6d1836187881c823b007412740e5823a03922f6c37b06fa0c4424445e78296083c2a58b17113d171e0478c1e8b870f24264c4ad11c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2a06ac513008a13ec06a8c7310922d9c1f4828f070e02b42d785110e66145427f848108de041420c899d10f20e841fd8bd716f62dfa06ac513008a0c1c1c480d50a560c1c28980d5008a0e7c1c484fb0542144439985150e962b0c39540d5860e144c022838909f60a8400780130a0209a40a185b915d2002458a878f01aa04d400f8347073a13ca134c513008a0c1c1cf85ed049e0fa41c488570a221ccc308868f0d3a1cb437a822704d215da308c4fb0a0213fc2aa8557075a07d44df837c8bdb0254398452b83a627da21fc37b053a059a183c663060e12d421f446f94ea008a21fc66309fa11b4183866309fa11bc08d84fb0a0207c428980450cc60a9456a43078cc6144c0228b0109f60c1c5b382ad054a01b400a43078cc60c1c28980451602144427d85010c22160c4c78b8313ae10fc00f43078a26011458084fb09fe21bc29583a916ce0c1c335452b8a26011458084fb09fe13f42f6852b10e2303c3088bcf00461df44ab83a090e31404156846b14bd21be289804509f613f44378b67054a01b4278486f89fa11b2331c0950a26144427d84ff0e5a1cac398870718d6124443783fb1816198c5e5486f8a261cb439587070922144408b873290cf202c27848578a2a1b82424c3d10089210e36586b50dea1cc40bf86e08d7322f44b986b8907b093c45b468d8d1a07cc05c86e68ecf0d5c3b3483394ca0082356c5a90d5920c6101814b046e2302411c357075e19d2227c97b089d026659480988e6b11c423a850b08aa202c01c81788b5f01141c385af0e69138e0a480ed167e071c59e87b509c605d240ec63913451eae00c801b0fba02da39dc0950e75175e32f85c48b4711c413d87aa8b1b0d2400f458187de0e0415682a5043e160212dc54f0b4e096c47784d10bad0c4e21c89848303163418985a2809301240c0481b841213ec28089f9062615a22d6c1c70b59205624b85229023052453743198632109a407c0350ce9122e236846f055a0374245801487e3154c28988ed12da129c1d383f0901b0e1452845a398c613442d1893e859b16442c7823f0599200e120869a85b710bc16d4801853a2a6c1bf47fd892e1b023fdc077094e0e9c2aa47f183861b023f7c7850aa211244bb83a88fd7115456a81f08f1f154403a878e8efb264420d83a08adf15bc3be83b7807e0eda3f3c55107a201d420788448fcb046c04b801488ef11dc2bb47e38716183a1a5c34b05530aa416e47df962607aa157c149055e2ca239ac73500891f7661a81ea8843094c21044198b6e0e2c3db8419193d1f4e053873e8fa316ec3f247cd871210e45a947c588a6205a3e1c1d312711ece56a81f28f47125c46d432f880e17740bdc9f5134d05de0bb80e1135a0dfc0ba82a5165105de0bb832f02f51e7e2a880a70a260d64287479d82ce0df2197c50b065e2ca21f7c8f9043a0fbc47c83b701c21e740bc850b16520a94239479d91f203841f783b706f2162423945d7859a175c00f479b88e211d428184551016081c00181f08f23088c0f4478d805621ea2d1c0cf003d09263c685a30a22153c124824b059a1e7400f42158822007400c8649042a09ec4b8478d8b46153c5ed82cd17b9177e34a85de8f1316dc1c385368f0f127c46940d386a20e2c27a8537159a034a30dc8490ab108a6114892e86ab26d423e41338c36156207dc0fb0b8a0d5409947818b7a05141a884f48ee32ff42904739877a24d239bcad500591b8e56a8112867f1684289854f067e0ca431844138996145c12dc5a70a9e23bc166858e826304c412d424188260902040c08110650cb6199832d07411b4607683f48d8f1e9c3fd83f48d8701c40f446a9814e15441ac8abe89b313b419584d88cf70074193867a8d3716f43d38a2b0d3509061208b408d371e9c00f813d09d91a4e0a48c288cb716f43d8827304e2034431dc143002918962d484cb046e24ca310cb590f0e03c205acbb3016a000230ac4fd12d11836212842705f221aa304c7b50325069629087dd152502a60d280a88c03100426388d8880f101c11485788bdf07e4506457b8af6149202fc1c900bd179e22b81668ba30e1c50445cb95a61a822e1c3870f6d13961c485c30556002416e82d9064e139454388088b870e7c3de45ad88ba2e2c2c4c45502cd1606594817885330a6431283408aff126c3c686148abf2a542e185d3144a27d42bb455d8806028c213454d81060dba271c4570041134e2cd854713e112de21c850e80b306b402c448b8872122a254c0710f1111263c28b9286bf052c368407986be1122035c7711305000e0358002805700ac0014001800201e2028c00100a1097612e871e885b10b43ad404180821b0a245c3e70d51122634986af035a1b6a23bc6e10853089c37a43ed88c21d22036c06d0005026601c8174807b02641ed803d0bcd0d8627e850b14310c2e1d986c682670684249889c81f7124c2f786090cc61a8407d80a908ee04ca0cfc19f13610c0639b882485b702fc2c042a186b22c041bd837d16ce0a9c244426980ee31aa0ebc1d70e85041605383870b6e14dc053838703aa04120ebc4c30e9104160568c7307a216dc4c788a10a5d039e01282688193032421440238046000a012c3090049011e28586211671009628987b9014e00941c4800b070e144c04a81d70876041429680e7008d) (ReplayFast.packedGroup 6 0xfec0738967030b015c13040e7830a1b8407386b50dea015c03b8733044e10ec365852f00521cb453b86a30cca0114431838909321c1a21dc18501ce015c0aa8caa830b039c35a853d0dea015c2cb843f0a6214bc0db83890d9607e421d80770e661c1c2288729019611bc22980f5030a1e7a237c35900ae1cb430f82230aa2053c287846588aa1eca228c72b049e1e1a21dc3fb087510fe1fd80a70877259c15dc54f0125039e15d80770e66015c44186f507f61544053835900821ef453586e1044e10ec00e843f08a2237453b80e70e5a23b45ad80790dc5114637086f5044e1864365443f86b215442a984cd06622de41d0868f075a2c041ec87fb098910ee37a86e1044e007c09d8c990f4e2de42fd86030d950aee02b83fb12ce09862a785930b1e092c2688260856f1c5429486c080d7072c03580ed1519044615b82ba821f043c08a8110886308a42ee44298fa6041208dc0570f71009e3e6802712f2038c08d811508520914361442991fa1c42210c01d0032106a20cc96b1685105665c87e8873f059c3418ae485b30aac16c82dd064e2a1c4e98aec82d716842b1816b06522d0a1cec01d09a21de20b7c01302dd0e6e5788380871b007400c864886a7007425e430d88762a84005426180ae106c00f826117b90c1e22b874c857f3324646872106a5036615680d88563015c2e1428d8e0e1264396418b9306062c0164199801e066408a87ac84d3060c5be424d94b60e0211ec1c701c9080621c838083ab01ec2e041d395aa1fba0d6c51b049903f621c8ab681f7037c0e3878281b312cc23a40d58a661ae2039c087079901062a880750082052c0f980bf0112306a020c07300ea0d642a8804107b626442fe87ef05d203f458984b90ad901060d680fb00ea00641ac855100ee010406c83fb017e2d440f9850b03a6035435087db05620e9c1d681050e61035603b873301aa0e9c0ea8bd683a7154403980750032036405f81f30a1601dc0208b5107f61ccc06a83a701f6006c1ac83890e62074c4c883ad06e60414146868f057e1a740eac025153e32da0e9c07300360d641cd88eb070203f40078a9a81b3154403a804100ee1ccc06a83a7035a1f9c07d807306b217f41d58113075a0f741458ba700a21cc412781050d1e0364060822314b22de4260869e808301d42a8830d00ee1f9c07d81ad0e5e1d741d38075013e01041fd87310bfa0eb441e40418e5e0e9c0e9824f0081074e36b842d0e021d6c2bc87c1104d0106397875d074e1f2c02086d914361c0a020c75d074e32dc56e80410a4a1a4433f81f90fb6175437c41ad846a01cc03a83590aa206b42188990835b154411a807507b22fc209ac4ab04010416127855480e71dfc03a801b06b201cc05f890a81fb0d642a88b0113220e044f082e91626025c58a822081f701d41ac855101f62c0460d8991017e0a241c084a905d2005404b89e081f701d41ac855101f60a943bf8b9903e503ee2a8807501f607cc2858c8681f70d6405f801b190e115403940f78aa21faa069c5a9047a1652045c4ad0ba501fe2cf82371035016621f837c80af0164288809500ae035439f896710ae1ccc10986f50c0a184a02bc0950a221ccc02c80d50e7e259c27d80570d96074c2dc807f0d4215e4111820317c622ba03fc7db012a144406a873f00fe022c1c485d6811701fc02b86cb012a1cc4288873300b20354109850109fa0e3420a8867049e239203fc5b900ae11943654057812a016439480d50426144c396872702aa01fc04587c7139e1c5c1cf838900ad022e288873301aa0164289872d12ce32f203fc5110e66035402c8729012a1cc442b82130a261cb439f89670e0e235c0d186a30d421a9c30587db0ca227cc03f4059812a016438b80d50e4e022c36588570e6200d450587c9182d022e288808b0fc603dc06980d50e7e144c39687310e0e1ad424c85130e5a1ad438380d50e4e144463583b90116016442b85110e6613ec28080fb0d2a1a8c2ac857703ea088c5d580430ee503ee00281ad0be103de04587e30a2a144c00585bb028a1f3c63a80f709ae3102069c0590e2d022e06a80590cbe215c28887330116034c37980950e46313407d86c881a7035428f80d30e76144439980d50dee022c02c865f10ae1cf462680fb0d99034e42b85110e6610a406940fb871616dc20c81d50a6d034e04a80fb0116144439985130b6e034c39884a707722b5a045c5130e5a1c1c02c80d50cbe1c5c28887330e4e150c04a87310772022c63b872a8117035439380950e620ee4288873310ae1bd4113854300b2197c27e881f18d615da02cc0fd011601642db838701aa144427d850109fe13f464f848b10160f9c1be8097012211445708349084103f6288873300b20e7c07d838715d203f43348707198e1ad207ec5f500b20e7c383838715d203ec3c4819d0d6a001424c80fc81f7144c396408b80b20e1c27f84fd09b6219a02cc05901f60e1c307808a81f707543c4408b8e56144c28a851115861cca02cc5130e5a01641d6838700af025428880d50e7e215c399872b0e621b2c0d180fb0dea089c04588df03f2015c09940fb90ae068c04a851101aa1cfc399825115d203ec35a40598a220e1c42b87330a2613fc1bd837d051e00bc082872d0e561bd43658ae90d6a124c02c88e0820b0254045c7310116)) (q (ReplayFast.packedGroup 6 0x93422984390a1e040415a877e849b114c40480531016093421c82ab135213ec19e82630535040602982ab1076114c4048b5b0ac21374080426389f6141c2a882630e9a00ec001802d017607a214dc7a716a9098e13182ee849b025c52d80fc830f061c1c08a5b1381061e4c787e503e1038e1fd89670aa21db2029c4531012202c21c82ab12e200fc1c08a5b011e014c27d8c1e80a7038c229843915da0e241558971055e2024405803f0702296c0ba81df011e14e40168053046a0d7a071c4530556038c0a4897081c7146c2298809101610e415580e312e200fc1c0808f06be061c12287a716b1038e229851b0c120aac4a4883b08a6202407680e308722244004824d007e059c14d8014849b093451e438b831e1ed20a9c1d102a50d7621c879c845f1a1c328821512ea08b2058c14504e2204c53680b10f4d005e00b822e8673145c5ac43258a862d3217cc53b0c9e1a5447f84250aaa156417c81fe863b132c28b862086270674591845d16190c3e1dd85c0851319fc3ed890282a7037c57a847116520a7c0a940f78a16038c07b816e84c30aac1c2835104ba0b7406e800884bb0e145788312842b1a1c328867d0d3a15720d3c1c5069e0d2411c865a82bf16f40a281a714d9011629d85790aea09445eb814f044605540af81d7042a0eb41d98727008a0d642a88ba713720e0414081d2842b1ccc55489e4830b26e41be818506fd076606e8986830b0c3c1fb808f0f25060e1e284c882bf0ac405f4157870e0f44639828914ea2b5205fc04f0e2d029e20384050bb9029611386de80ab098c19c404f814e154c1b180a504921f4c39980570b6e013c022872706ae0ee405f87bb0b2e015440f847718d61cb202ac0a7014a16dc05f80570a620d8c3dd88830a061424285845500aa055c665802c82af010c001880b02ae060c5cb40558a16140c05280a70b6e165c02a8053017607ca0abc01302ad02fe0528249014e013c05f85b700ae220c43c8363008a1c9c2a987d30e560d5c4468706814f029c3938363014a09242a987d3087e057c05280a70e4e0ee42a98363049210a20afc0bf030a029c393815f03b21b2c38386b5051a17ca0afc55306c6029412487d300ae1f440af4185814a061405386cb0e4e1bd41dc83570bde1a54319885483b3114c02b8214830b16ec3df415f8d960ee401a86f502be1b8205fc0a500ae0982052c25d014a168465d831d0f86153c0a5818503b202fc34641d980ae168447781850a9e0764373834716850c76052836311cd097636580a500ee1c9c39483c10a7e0d5c3d740a584ba26bc2a983630fa61ccc39480a5014e1c9c1fe83c10b9615e4516864d084e095450686990ca2223a052c363064a1ca439983fd06ae09740be855306c61f4c1e080a5029e18bc347855903ea0c7436281c90f2d0c7639483c106c618bc1ab835c814b1a742f185790aea0e5c1cc80a5063a08b212ec36304ba0c9218dc28f1561097612e86a30aa60d8c3e9831a84bb1ca439983fd06ae0e542a983630fa6015c21d838b17ae1eec46b825c87171ca41c5843b06ae0f0422484a70f4225b2224c55306c61f4c48a843f86361a5221dc73307fa0d5c2a983630fa60f0431786330bc61a541cb839911ca156403081f509461e442be438b8e52029c39383570aa60d8c3e983c107150fc636e88250de10e3634e85e30bb10e2e4268104814f0d8c053437580ae1eea0cfc227033d0c96053872686370d5c27c4303880e1daa16cc31b0d150af607a8971054a0e34078428b871a1042130c38b0f6d05962a7824b03e505462598a208237046c0b281e300ae0fec0a8411b83c6015c3dd81e300ae0fec08d896702a31694181411b83c6046c1ac83e903c6015c1fd86b50aa209840a8872b094a1c1c24f88510f161a5c08283ad0892160a0a8c05708a60542130c0770e660fec1ac86b50aa21cb426182610dc20a2c39586cb07d2068442e822300ae0af425b8aa30efd0af62a8850b08c90a2e6058493138509862a881e307f608c40a781f303d62b541028b011819078e07381130b42259a0bfc08d0169044e03b873300ae0fec2a880a700820d640bf814f174e044c3d381e304c2073c08481950662088c1d583a116f22b541d6868f08aa25fa130c3fb0dea039c03b8733014e044c0bf81e300821e9c1ac8551174e1ad40048361033a14b40e486cb051609820f1c0a706b201042a88a3115ca0eac19886a88227039c03b86f50e66029c0bf81e30d6a0d642a88ba707f60024089819d0a5a072436582610542003c400828b02222b5455f428b8a761cb416c872b049e124c46942618d9607e435a80770e6614ec383845108a611bc06587288227015c053817f00ee1bd439981e306b215445d38535029e0d642a8853b07f6098408988450756306c1d68375051607cc01680890446063c36583f5108e2de43474261829e28c456a84571431078e05383590aa22e9c0a7804100ee1ccc02b83fb039e2a84084800b04c228c44c681950446078c56a8b7901ee0af43478c2b0e5509861ac83ab18360c9449e417f8dea01dc05383590aa21b84130872d00521b2c0bf83f1004905fe36587330dea05fc35a426180ee1ccc37a86e1044e015c0538359008215441fd84c314ee1a84605872b04c2052c5f4805308aa162439b42618dc21bd44fd86ca81cf) (q (ReplayFast.packedGroup 6 0x93c2f64027804e119402984530052009400780570579009e007808900f200942328057008a1c9c02080930136106c0138ad50d51009e232800f01120114393804100f2015c01285510126026c20d80950e6200a41f481610b060eb401385548137154400e83530a16115c56a848c8127119402087a7004a003c02b84a50b72024c279867b1931024e232804106b21544012800f027a050c078801f16020cb40ed404587d2025439880450aaa1a5432c80890e6601e40128465015a0944049809a815b00a4012800f1085022631280888137025439880570d6e1d0437c8851094a127c385409387d2025439880450aaa1a64328868f0d3a1a5432c8025001e1b841fe830b1262130404985b90e561ad455788a30676050c27584bf05e20b6424f88508127003c0148095004a210a022c39500f20254109402981ae00a439840258612015c3dc8465001e02543988057004a14bc1c381b30d96003c044873303c60fa437080450d4615d430985df0df1009601280798ba21192012c46500ae024c2a88359008200944768453067a1e7c03c877e804f1a54305800f03661b84013873281271c9c00786e10b421ccc39481b306021bd2044c54f00ae132c41785a117b618c419f8b43111213cc199810307e90116305802793d21bd2007c0270aa2053c04d81f3004e0254398814f0aa2119402b83590a1e003c0498089039a072404d89b9015a046c03b824f008a0fa4399806f1462066c56a845705020d6c43c80f306fe0eb42388121025214b4451409b8112072401380950e62024c1f4814f0aa2119403b87330082088c121801f013601bc4c780ad023602d41ad8ad48137025439883e900ee1ccc4eb83ad07a2046c04d4093804e053c2a8846500ae0d64287809308aa2b544854093804e01dc04a873108ca055c0a7855100ae0d642878453008a02240e4845515aa0fa439980410446090c0c48b79003e00b434789d706f200ec1d6880b0ab211d40fa80f6801f02240e484650712009c1ac85510542003c4008b27029e010456a81f30486062400f802d13ae0de455c408988ca009c0a7855100ae0d642878789008a024c229845506c214d4010808906e6074a044c027029e1544232805706b2143c22a8ad5008a02541c083d907ba2c046118089101611d45ff80f68127009c04a873102360fa40a7855108ca015c1ac850f00ee1ccc020809308ae2b5433b82230486007c4eb80b5875a026e321810481270114013814f0aa2119402b83590a1e01041b08ae508b1017e5bc889a808b009c04a873100ee1ccc23280410aa2053c02b8aa1039e04240228223046214d400583870226017c4c68b790c96024c1d682de8127011411184651542015c0e780270a6a0e1c03b8733029e154402081090016017c4c68b790c9619541ac850f046202543988113062e0e541b189d715aa115412780930e56117c2318491058a1d0c43286fc8127097c386829707a9017e0c78a31021e3072022c057039e009c0a7855119720652018c0b5011a230a013c027048e153c232814f0062011426982bb11f20cdc05c8211140e007a022c031004e091c3388249029e05bc461809b008a1fa405a8b4e808b026c1104031804e091c0a7803114622d3a018c0270a9e119402b814f096e10e4018824704921fa40ca89b9030a0e0429682810126164425486e68063091c124854f09a6093415d40278bda26bc018846f004e093c39380450d421f6c48a8728808b078c12787330e4e150c2ba81d70766049c472403188de1ca4399872707fa0ecc013854308ca00c42d686cb0dea211c0fc868f114e1a745bc8257008900c6399872707fa0ecc02b846508de009c2a1814f0062072450c839f02ea083443385030c0a15e411184148063009c399872707fa0ecc2a181b70d961bd44588044804f11bc39387330a8611940a780570062014c22984390c7e26bc02f81e301ea25c41528027094e202c01d80030e52062c01683b3071607a40fa81270ab500c64d787270e66150c237824f00be11dc34c86510d1e1a7434a85ff08ca0c340db81e3052211f436786f9098e0c94018830f060511f637a83b3111d11de48a85570d9e07e437c44718d9e1d0446986f888df0ac423242bb8b360aea232c095017e1cc21adc05706b612dc1408a9b07010f3e2c483c482b70bdc21385d3010a07dc0ad43c587021604156846b186106d60da885f0a4a0f1c1e2867d0d3a1704114844881930d0421280c9079d11462c4846917a9031e063856c889310fc200876a887f19fc33e87db0d3a17542ba42538462053c436407f8b6a08242a5823700fe1e942c886e704a625ec26f89188877152c3f04165878a12b446840b98172059202dc4cb1655012e062804b00b5080653082ad08e605c41004437887229ca214c4b5130d101610784e280b310e402c43f78c2e010c508435f89da10dc277431f829e1f740bfc17f03e50c664c48af085df0514403406780ce07a211fc5bd06920d3c00f87b118c608fc09e8bc0859b000c0f4426f80862d1a0c8c5170b5619b452a82cd09aa007a057c1c5029208e41378627015e0064349865303210abe31683188107020c0ff429b93720e02131c54f049b2d443734187863e11f2080c6850cce2ad2029c45310120404280824d101626a402982ab0ec610e40c3883a8203) (ReplayFast.packedGroup 6 0x16f419584f5186e110a143c5bd036a033c05a4283869206cc226421380f209ca0cfcbe5003d03ce2de8145019e201c33c406980d203ca0cbc283132504a60cf8076821b16f40a28a6d00161364094810c82a31f1422985170212132c2368b5701e22d6c0cb830509de0b1c339408f8a96083c1798c1f02a2023c1094265922e22d209dc453099e03ac09d83f509de03d42364233850a13d426c84ed025607a40f5806f0a1620fc169407188a60b34169401d80a626a41408071162a007411a82330f4e03c40ed8b3111fa0994275401d85021dfc229846d12f2014c00e8b8705021dfc22989dd09f60f0c0f6800309e1007600e84cd01e2246c2434071962a114c118851b03d201c400187a70c9200545ad832703310a0622a88c484f7114c416426b8a960bc43ef4263831629ca130ca2514ed097e06f881708a211d20c9c1cf03250976229854b086d09361fe82f882ef10e42d68009038a11542c4881102ee09ac02d82d7066a0b02124c34d0551090e1c0837b0b12202402d4193836e0052077c14f067a090c077809b0325086e0c285690ace06dc10d424794e6115c10cc1df03e5051e2a78146832f13545ad8333064e2d040cb4147848e005c2ce8146832f1f1451f839c83130984214825c8177052428d819703262c1405d8c32826710e4099412583120492109c39507e500061ca800083cb0ea439341e387421c9a0f0c3a50e4d077e56a872680db01b439341dd85d61c9a0ecc3d90e4d074e1ee8726839f0f84393406980d21c9a037c06f0e4d01d603a8726839b0f6c39341c985d21c9a0dbc3df0e4d06d620787268367102c39341b187ae1c9a0d4c3d30e4d06861e88726831f0b9c393418d8f0a1c9a0c5c3590e4d06162a4872682ff154c014893682df14f40da416d8a860c0a058c1d1016105ae2a0832e82cb007422340a78a86029a0b0c53d02c903a64c180e882af249c02f413387de0f12093c2f5053104960c6838a809706a4025412186221eaa08dc543080d01fe1f5807e822f053c3ee41138a362b1a087c1c708b90426265833881ef2c1c02f40f584f61c2205fc7a7017d03ce1d1872681af06ec06b40e787561c9a06bc1c10d8902fe076851b0da22d643ff82870a1603a2002c005118d02e60028382816b001422540ad800a2aaa04fc00503bd026e00281e0812b001435e4093800a1bfa044c005071d01e600281dc80ef00143754061800a16fa02fc0050eb1016e002839280af00143974055800a0e42027c0050da90106002851c80630154242402b800a2c8c37581a90dfd009e1278476802f00c4123814f0a9e146403b80170032009c0cd80ef03d607cc3c6808d0001009e0208017829e01dc12380170a9e013a00bc02b0a9e053c12380310a3206540e385b103360794081825b002e2d4413180570835005e00285190b62096c0a78247032a071c0cd80ed033a00c40be80770e4e00a459584d1003e027c013824f08ee1a543f98525134a005a013c74f004e1d5200bc00500ee1c9c2b880290eb223243a986ff0e8a25942ab80cb0d2e04cc3378371002d00ae00285190062016c12d89d5094e053c1238195033a066c2a780770e4e15c401481f301e6018401584cb028e18940f5850f1656139c10c81f507f62d4420d816d14c2002457b834302c6161415983990c7a178431986990aae0b8a02dc519029e091c0cd854f00b6143c079845708fe12a4595801f0652153c3128a3509dd016e28c814f048e066c079802b829e091c2a7807703e600ac0f5808d000202e402d40318062230a02bc32909dd00c60a782470a9e07cc018873100ae146412d814f048e066c02f812908422caa02fc54f0a3203cc2658b5b16560ccc5a8801e80af0014046880b0a32096c0fa814f048e06540cd854f00ee00a40e385b101fe11d4110828f00ae10e40ec83930309015e03b85710e32058c2ac86950c660da438b404f82fe07aa018c247029e153c0184041848e153c03b801d063d00c60f98077006100a60d88077074d009e00284c10eb214640ca819d0eed00961f7856e801f01dc393400580ae003c3708025008211bc0138029012a1cc4027811b0e2e1cb435a84a5051a06843838005022e1ccc3ba84c10249009e01380570f721bd2020c02906ea1b2a014c6f5004f1194013845b04a2009400780950e62093c158811b0e5200a4561873300ee1c9c1098b350c9a0b7a014c0290e0e01e4590873280530254398802708b6093c0208025001e1b84161849100521ccc113805e80f3025439882b10236009c22d824f001e1b8402b82270e0e20643b48a68808300943964027804a1cb4013873308ca2c84014c0950e62094412485a101ce2f6c2a78077004a0fa410982df0c9e193433287db108e1b2c65d816b0d6a13041468478804f17b400786e1044e094401486a30c16009c52586ca804f009c05f824f004a015c020876909c901060078027049e00940058c8b0e0e094400786e1044e00a435180250e5a19942b8807918d6010203cc4990d69009e128800f0dc2089c0138028808300945e54029809e15c4012800f07d22e7c5eb82b10235009e02787170d421f6c48e81f507d21dbc35186cb0296009c0ba872b007e16244334027801e1b840ce8ca6804b00940148027094e01042328057001e014c4b682a5008b114c1454041804e)))) (q (q (ReplayFast.packedGroup 6 0x13cc4568347003d048610d84b9100a064c41a411b986e09d2036c381054a01b207ac1970551035e129801081930d5c1d7838c81570d5c38b40a187fe0284213407d86ae213a008c05700fa003c2a2801100fa15c40b180ab01ae213a063c14b013e32ba055c07d0a8e1674047cb1d041e09742e388048003092c000407d80ae06ac063807d011e149406b815b0439023e03e80ab0022173c392407d8156031c22d80c9011e03d41d783fd06ae150c03e86a30d421a9c31987f30c7219441b481270a4101f61d783fd0a860b2c2ba86fd098e046c12b876b0a4a208c2f5867f00fa207207ac08f035602ac06383eb0df2075c3a180f50d461fcc29281bf01ae056c35b40f587d6150c0de408f87d6023c39440c98156150c0d580c707d6004438d83fd011e18ac38f88210aea125c24a86a30d661c143f980fb01ae1492047c0ab07fa150c0d5814f0a96031c25883eb0022114c4b6808f01ae149433e869d0fae15d411184c1022603d2055c733035604c406383eb024206dc06b86f5029e149433e869d03ee149433f867d0d3a1fdc365872d14ee088c055826b0e52100406441b7818e06ac09080c7096200440ad82f3039e06dc00a8b0d01c214941fb867d04462de20d5c73304fe1bd437081ab0e590a4e37c86e50e8606ae0d587cb10d109fe09880c704fe035c292867f0fee1b8460b86ca84ff12c43e284890a4a19f430386f5197e1b82063c0c700ad09ee0e08702818f031c3994127872e109417082c5024d095e1d783570a8615d42bc811b098e095c0b684270bd6193c32686330c720dac03e89a28197235c3a140c78dea22640638131019619f434e85410aea08a4263876b0d0e19441df888e8263004438b40cb818e1cac065872d09862162065c0110e2e032c37a80d70a4a19fc3fb88610d95032e39581310a4a032c33e869d18962372098c02b080a2c32065c401080627d42fb876b0ae6004438b86f50a4a19fc34386890fea1f1c32885cd04f61274065813084f718a414a83bf0ba609ec435834104b20a4c2a6427b90d60efc215425d8a96083c2b442558a8a1d9a0dfc1bf1029091e20e872a83ef235c396415983ee0562108c54117ad079e03a81b503c107360b585d282b7083c5de412b862a072401240c981921daa090c54b023b063415840c992fa1702012c18d0255004602b856b0022035c0648025018e149433e869d0e5a0b2c39940c787d61ca2012c54b048e0094258801101ae07340c589c916260ab406340c9804a12c414088951352014c008854b04ba2c4c3bf856d11f209ec08a83c3024223f408e86c6804b15ac21c873300ae00942a1801107d6035c292867d0d3a087c0de87290ae6149434386510cfa1a7433f87f70d961bd40b5815b04aa0562012c3eb004a004406b82110a4a19f434e81e70a82004406b85250d0e194433e869d004a0b0c2ba84c70dea0d8c2a984310c52190406480cb05ed091e00886ca83cf152c1f581e705ae15e42ba822303ae053c1234211839a152c00883fb03c201bc13f821116260a9c071402588720092166c74109361c2a012c057059a07341d683eb0022035c01242d78df2184c37242cd80ae0b3400886d907d6035c292867f0fee057401782ce859b0fac16682cf80b60df2166c3eb0022035c292867d0d3a0b3410f82230a96016c4c7837b051e19dc06b85250d0e19f434e821f0a8606f42b986510e561bd4394816b07e20ec4263857f0ba60ed430642cd87d6152c1638805059a0e040f2856503bd0b362a583eb0022016c4c781e506f50b1e03781e501590ac62298a72812f062c4cf81e2811b062c04b808d053b07941c04133831607840f28b4a8023083c00840958e2a126c3a84011963e004201ec7cb043d004601e81cd075a00440998094807b152c01e423d8f9606f62ba83fd0e5100f6008803d037a15b4167829d029205e411e8174853b10e41be8381053a0b24594817902ea027c07f83f5008221ea13fc8050ad900f601e803f100a0bca099c3e501c9004658f801107ca07341d6809580ae0254012c5250d0e194439482df00270ff439940118a9615b40998013004a00420eec1dd056100462a58c5b002104ce1db81328023152c008421f8fae1ca2008c0110ada004e402803f00b6004a008c0110962140c2838005007e13c2072c38500b1009662d85b3029210340128805007e05e45f080e4837b12c400885031011004e05c837d04fe290a008c4b107de10e46188133079e15b4008801302e2256204ac095161a06f4008802b100a18d210ec703037e1b020dec095005605240ce821f02ea05cc01f801501b62c3204ac093005605240ce81bd012a0874163821f002a00fc0ba42c78022083c402802b012606f404a821d11f22722160c1c902cd087610e8c64857b0a7418341f183be07c20f2c1e112ee079215dc18b050204aa0d1c575110a109203bc0771296068c0274077929601da159c5a9028a29b41958c50856306cc0f14205840a081c28642a980de0792150c4530eca2e1c2364299850a07aa095c28503be0782091c12302560d7a07ac4530a361ffc5ad8a3501ea13ba14bc4530a361e9c3ff8b5b022620ac5c382b9165d098634a86a304c10a460d481b100290a3606787a6851716f41a483310b321e62011c5bd05dd00060008022828706a40d880150286) (q (ReplayFast.packedGroup 6 0x4144054049801a0124292867f00e201fe0b1813080e3149407480fd0d9501260a28027001a114c4d4805305a610e403f85250cfe19f43ed860701521b643778b1502b2245425382810efe00ec038800304460124016415980a623cc082c1d3058d02a6292802700a604140e9807d850a0b1a006c057015201f400681570e92040610d86d9041e1c0a006c07d001a07c203ec00d0152094403e87570e4a055c3a486d90d82149424b81a50d0a17240b085c10bf2191203ec00d00fa1d0c35b84970a461a14333815c80fb003429286850cce01f40bd8ab5023d01f6054800d02b21494342866700fa1b4c55a86aa80fb0944080867f0fb60f0445a81f504a205f4071807c82b31c7c05cc0b90d65003602b80a9001a032e0ab85250cfe058c507400d815200340c187430d9e1c6c0ac86f90a4a083c342867d0fe60f241e586670d3a14141aa80ca830702a4006818301ae149434386510cfa1a7433f87db078208540df81fd043e1b120fec67f0fb60f0433e869d0d0e19440df8215140208645c741838d920614061c16f0de5003639480a90a4a1c5c128800d01ae0404365400d81521c5c292867f0d0e194434286670fb608c406b83c1116a1b2c39681f503fa218c0c18bdf001a125406182ae820319fc3ed83c10cfa1a743438651037e08540808a77043303f411640a98152015a0bfc17f0306174a07ec67f0cfa1f6c34e817f01f907c629286850cce057437a80d702de1b2a054c733015207b629286850cce1cb40ebcab50d6905763a18ab50d6d04060bf86e901fb060c12a85d281c719f434e83b3045e1f5a05cc4970202148a054c6cb0a4a19fc3fb80b90152272c0ab40a981ae149433e867f0fb61fcc05c802701c602a40b786f481c7053c5bc86f50e52088c4f28a1d0766129c1428281043102e636580d7004e149405c82ad054a03f439940b98a4a038c01381450e6605740c5805b01720dec22a81d901f9028648a83b3014224ea07ec77f162a051407e828503e103f608287288173149433f87f70fb6009c23684a711720eb43ca80b881c71ccc01385250cfa1a7433f87f7055605140ae828501fa142c22a879b03be037423380e315ba2a1411184c103da13bc1a68b1482bb149408281d7047903f6404880b03a6057401780fc804f009c02b425589ee175454284010bb900a60148600847b00a411e425380521ce2125c029087d08560148214845f00a411741a58052069211dc029081108a60148228845700a430d401180220fb2110c0110859087e014855e843b00a41b640658022019210dc01108c1083e014885e841300445ff41f780221d820f3c011178d028e01480a2839f00a44d141cd80520c8a0dfc02912e901860088060837b0044376405f8022017a0d1c0110e01064600886d6830b0044391417b80221d520acc0110e8d055e008875a826b0044389412d80220fe2090c0110441047e00886be804f009c395410587fa05ea013c02701ae1cb4082824f0e5a123c32b41198996145c0c88241028a140c279833d0b1903de1c28351025a073c578811f023213cc3d380cf089d009e06b80f7004d01ae1278158804f009c03540f7882601aa013c84b0052003c312802681d32534370406b8e6601ac09086ca81531be437282270c3901de14281e680e7077c0f2406b8e5601dc05486cb01ae149433f87db00e612bc01485250cfe1f6c127855703fa01ac2e0867d0d3a1b84498844880e700a4292867f0fb6093c2ab88e50fea03a41b1807305f6118a03bc72b01ee093c03b40f78022149433f87f70d9604d40ab40a98e561ccc29280d70d9619fc05487db0052093c3b786f48153035c36580f7015200a40a2867d0d3a06f410f85730e5205ee01486870ca219f434e867f0fb624541d984a7034502a633f87db0cfa181c34e8a91093600a439c80e900d6093c2aa83ad077606fc36e85c10ba602a40bd876a81ef1cac39980f7032e2a720acc84b122903de0088157049e00440c286cb01ee1c04291867f0fea08ac291867d0d3a19fc3fb81590399061636581f7030904d6128813483ef004412780f6830b093c291867f04a206120e7c5bd025a0d4418c41cb8446247a0dfc80d051a13820dbc0d1023501ae035807e825b0e1409680090f4e044448481ab827a007a082c67f191d03a60748056802f004400b406b839601aa03fc00b00fd03a608281bb0d9501ae035845701d1041638b80290d96149433f87db01ae171408283650c6d064e01481fd06da02142ed41318052171208dc20702350486292867f0fb6035c12789510de9035e0088730817f16f40a281cb026202fa047c28500ea07ca03fc145108101f60a78231053101de4f186b4805300a4008c077002216d42a5808e80ef015c03b80110b6a064a03bc011087601f400787330242035c03b801104a2154c292867f0fee06ac06b872b024201fc0cbc49d0d6901fe03b854106ce1b2a03ec01100fe035c03b8121032e035c03b85250cfe1fdc090801104a2154c03e81ab8d921c74359813510a501f62a1807c832f1d4436082550e49064e2588945002106163fb813482430484008807f0e65056e24d86dc8243056c02b8011030a01dc09085430a961f84055884e830b00440a281d10c8d04860c280110b6a04820adc0110396082411888288263033c11d8276824f) (ReplayFast.packedGroup 6 0x2ac3d186b4806b00c4013818900461c1c29486b4804700c4013800d004608dc2a7825b01e62c5428082b30302057a018c0d70062003403e800e8063035c00686250e5a009c006800f0d9600b4292867f0d0a19f434380310fb6199c30386e10ca2094c39486b5092e11e423d8321014100c62a78237001e19fc3ed87290766245445a84a703ea0acc1408928805b005c006c00d006202ac02b80d70d961c5c1dc880e80371e9c01a400d804e01442298031001a014c031801b007600b403d880b0f5a0824026828100321dfc02284fb016d01363d380531352114c40587ad002a0a0408a81990efe011447e834909f61b1c1e1403b8036018c01380511352114c01882d300f600b6399802d00be013c0948092805b248433f867d0fb61a7406b807102d61bd200dc063004e0144229800d0a36053c01682450036026c0ca8971054a013200dc01b0a36014c4d4845305a61ffc07682a107ce03340cd80bd127d00b6031802700a2114c006851b01de10e40a789a90f4e007c0d68b5b06920ae40cc8971002a0a5c001803b094e00b409281e903ea015c50980d680c7014401389a9001a16f403180cf00ee03cc11a8b15042501de067801b0b7a014c4d484530a3602fc33c801d12e2137c5c3848480c700342de802700a226a42298063162a007440583e701a22f9403b801f09d216641fd842f0a0213ec0f58223010a19f42928056810b1a7456e873280c7009c028800d0f4e16f44d48453028a0b4c2798349036d014602b803100a2035c36587330e5a1bd4292867f0cfa1f6c34e8253143a029c04540518e660034028802701e607b2028c03100a201f406b405180c6003401381ed0b7a008c0a2808507ce03446238050810b008c405801501ba0432028c1450b7a007c0288349128e166203ec57b0e2d01de13c8275046201e2031c0d7001a009c018818900c615ec38f406383121c5c1dc80630a4a1a1433381d680c716f40118781028a138458a84a7101613040e58a5880a3202c26c40358a362cca018c027006a114c0068285006206d403a8051031a01dc07381a100c5014603a81b50036009c142835100a206a40d8829110160634073807d0012107c176407d81ba23ac23a4051831a01da018c7a700a2063401881a103620a4440580b90196007a018c0510f4e0124142845300fa007c0618085018201bc154808d04ce00c2042c28503c2078c03782d480fb0a142298349036601f40f089a900de066400a40518f4e114c1a8818d010a0d443d3828508a603a4004841f120a066400a806f055201440f040e980a61e9c14280e9003e04ec456880b096603d2074c2850366077401240638362018a065c13709da110427740c38f4e114c00f8049050a01f4060806f055200c425d85010d8e07ca060c45310160d7c0918305026e140409081ea8173114c1a481b3031a01f4042c199052101f6142845303c2078c037806384fa2f3a028c1b305d9012602480cf036a08d403a808f01821dfc0a78050809316f43d3806301a20122031c5bd0f4e00dc024c80b09d613b41a7863a806f16f40d882070506067a01ac0570092032c3658049001a00d439680d7006e1bd4292867f0d0a19f43f987db0cce1a7450e88bb05fe235c0c38260806f108c379852503f219fc3ed87f7143a22ec17f892b079900d63968027001a00dc02480b910b61fdc01a81b90d6900de0118037162a06c440581428093015c024800d004e06241b1842300c61d5c0ab86d90e061c540fc8495043a148c33f87db143a0bfc0c983cc80c70124006802701ae1b2c0c480630a4a1a1c2f4867f0fb60d8c211807d0cc2020624b84950d6101f638786bb0dfa22ec50e82ff079a021404040638342062c14285250cfa1a74031880b00de02340f083fb174a0842031c1a1031601dc14282bb05020fec0d981df150a007c09984c1193501260068027034200dc2de81a103160a1403b8049003e04f40db8c371016018c03c827704e2081458a8445086a0ab40954063850a01240d0818b0462053c03182ad0535018e58a8116809306840c58349036616640f1880b031e0a2a01bc145004616f458a823310160344141811a801b015c394804900fa003407e83fd018606440d181850a4a208c1d7867f0cfa1a1c10a80370c721a7432881cf037e018c2f5816c801b01f4024800d02ae1b6438183b3041d0036013800d00a626a403e804900c2114c1fe80e90346149433e869d104a2a140de84c10a3606b4089841916b503a603e80c38766149433f80a90fb62794365407d809201f407e80d700fa012436580e90782030a074c20f0de901f603e8049004e003422980530316035c07486d90d821c0c4798715094229cc0fc877b0ddd03a6013800d0316012422985250cfe19f43ed869d050a29cc365816f02fe095436d407d809201f407480fd8202055a074c07d001a035c3658525004e03a414285250cfe1f6c22987ff029e1d940f387a711f622d403a8a0280fb009c00689a908a60b4c0e9818b00a601f2038c08b0ba60eec45c40498e52035c128804900e2149433f80a915a61c92038c0490a4a19fc03f86cb0a4a01c4074c0fd0dc101c6292867f0fb60a140a7823103ce0992024c049004e0034292867f0fb601c448a84a7003902a61d987f307fa085412582f880e3014c0c58285003a))) (q (ReplayFast.packedGroup 6 0x142409c88728003033c00c80170a9e003c0798005007e01f4000811280fb153c07981ea80c7033c0fa8119043a0ab448283ad087202b2014c0790031007608680e900a603cc4d480ab002a00fc00e80f708d610e41bf838107ce016a00cc0d7019e03cc00c819d0052018c09f895f008a2c32031c0290032033c010827b017e033c0ce80f3161a037c08b802b010a185411187708077053c076880b029500860ce80f301d2043407a895f022a04cc53284fb00420532014c019019e03643f8895f161a07040be807d0176018c0718520803300ec01480190a46033c0a2867f0fb619f402980d9056e01ee05589a9002a01ec02980d90d3a01c435785290de10116074851b0202045409e88330fd900a6014803b8032162c38b40298e66033c0a282510032148c3f9804501e602e407489a90156005401f80f708720074394846b073500663998019028a033c01d80cf050a148c34385e90d12173433e869d00da00a4211808b8dea1b840258227047500a637a87290a4619f434e80cf045200a40b0876b0bba027400681f5019608ac1e3808a813b114c06f81d50f5901b6142811c8077008c07980d9135202ac04f8119002a00fc07a40198e6601b40a280cf0076027400c403b828a01b4128872902c2148c067867f0fb61c5c0f38a99094e25b4147803a80db0514067805300d9031650681511415012e07980c5044a012c12c815183ea00bc002414b850a03ec097883703c9051639985270e59029639280a5173d036606f815101b2202c01f8120826703a4137813c81030bf404040778fe601143994041831601dc02080c7029604e4070c0e1070104b60ef8112819f033c06b408f846a023a072c2850225011e0c5828501ca04b4539804703b2046201ac69d0dc2089c0e680350bb904b60c5828514e6050c22b81df053903ae34e816a803f077c07581dd003d04461de81fb043904160888c36818701d40ed82b503bd02c607480f3025a051409980c3016230dc2de810503d105560438080820b243c08240e183b2074c09080e10029031e07982850316143a006c0c70019054e41c800c82a3097c006412f825e00320a7cbbd00190016002800c829b31c4006414b88a200320a4c2010019016602c800c828f0c4c00640b18162003209fc13f0019035606a800c8287179c006413d9022003207dc0fb0019026604c800c82771cd400641398b12003201cc0390019011e023800c821f043c006413789e20032099c139001904c63e2800c825b0534006412b947a0032094c539001904965c5800c82472e740064121972e003208dc17300190466530800c822f2a24006411594e20032089cc1f00190436488800c821722bc00641098ec60032082c5e5001904060e2800c807f00fc00640fd8ee6003207bc179001903d60ba800c81e7052c00640ef84160032076c20d001903a6101800c81c3038400640db81b6003206fc0df0019039e0e8800c81cb071c00640a5814a1bca06ec6b3092e1c7a069c6b7092e1d0a067c5210cfe1fd4067403d8dca089c01e40cf90a21caa066c0cd0a4901e6418800c80a301440298078819b19fc3ed897e81970a2429040c3899a0d1427740c1854625b205fc1c10df902f60d786e48177070c35b40b9801a074409f40b5801a129c0a387c502a2169c18e409b80c21d7c15f40838e0a128435940698d82128438a4019801a01a440580d10b7a085c0558291050e0a0c00f813d04ea088c05a83fb0a4a19f434e8add00321cca034c45308da09f40344019801a02e422985170b52042404d801880d3114c23680ab0b7a1a6c0da80cf00d207bc00a403b8076148c33f87c7043a020c1b740b9801a114c0a9401981e200640b2823f082d01b600689a90156005401f843900da074c167407182d601c2057c6f109361bea054c72501521c6a016c3b9005902ae0068453147d01a614881b500d1029e0d0804e8147003407681c7017502760068453147e241400a81b1001a114c51f8905002a03442de809d050e0a0c3d3801f027a241a050c00d09c20a3461e409d801a03dc09c8780806300c4292409b801a05242658517142a07143ea80d30a062cb405e810b04d9024e271800c80f301e4028408d8bba01c2042caf5001900c633f87db0061020601d81fe80ef01dc031407d801a16f40a481c5034e25844058269055a0f8c21c8381062a16240b382e508e608e40b8827304e2033c0d54079801a05240e2896104d20ab44058809069a05da036c18b034201e400681a10316034410b803f00da027203cc00d101613c4140850b0b120d741c0846906ed01de00681a7038a05240c589610342202c13482ad062a0b041c0405181120024124800d001207143d882690132115414f82dd157201442364063801a07140a4818b12c2202c13482ad03b2090a02fc0810e1e128435d405d801a202c3d88015025a038451f84750a06142c59b81e480a313a4057404580760112027c0e50019013601d8a0d0106282a022c3b3049900ee0aa800c806b028c02e4031922a22e41dc871a80470a142298262801b015c36581bb00ae035c00686cb0046005c292867f0fee1bd430186e0805b0ecc38d40279016250400a402380ae00c4016800d0b52009c01184cb0a2e114c08c88030482202c06880790d5a2d542084023801a003c01a80230e5a) (q (ReplayFast.packedGroup 6 0x24001800d000e004c4af800b01e6149433f87c70fb603140018001000e01a4009895f0016002400a84230a4a1a1c2f486890b9a19f434e808a802b001c009895f000a002c00485250cfe1f6c00180ab0022114c04d84a7177222e2004c003001a001c009895f000a002c292867f00122b4c024400d8022001c04180008013002c002862501d209440088019050a0634089806f03be202c060805c8007001400486250005002600580050156114c48280150232004c0088007001a027c27d81290131000e00580050156114c48280150232001c0048251002e00642de835101a2107c5f2800b000a02ac2298905002a04640098007000603c40f48b05186d0066003801312be0044002800b006200b429284a70cfe02a44b687c71331005e00580050156114c48280150022001c0048285009201bc044810501f9004e000800b000a0044003804500da2c3400b85250cfe1f1c3ed801300d2006447284a712da0a3c4cb87168033001c58685250cfa1a7433f87db00220ef403880648027002c00280ab08a6241400d8119002a091403340118016001c00280f31352010408c80f50022007404f401181e600140058001000e014c4d48119008203d40ce84390c4601a4292867f0fb619f4011810100f5002e0038001032e1caa003c007000a114c06f87ad026212cc090809101b2010c079812301da129c08681470016168c08981e909f60a1416d8485127e00c2005c007000a04c406f84b30242114c3d68109053e00e2003c0050002001c00786250826093c00b802b0062002c03582cc801700140038625002e00ac12785170a9e03cc21c850f0286033450983ad03ea01641c080f501ee0b2407f8586800f001c000870709361caa003c24f0022001400580f90586028c0158921019a284c33f867d0d0e021c2f487170792004c2e98007006a01fa009c02b019a0f24127815514250046002800b0e2e25340098011077203340008b95035e056a008c0e70021004e002894d01ce002c38b80e901e6028400983b9049e25fc066868f02d202f435280c9005e04aa009c0e70016004614280e901e6054c07a400b800200440058013015e070406640138016004400280a300560332005c00b002200041de83bb002602bc00c89210cfa174c0758094803300440058013000a000412780af012607d40e08a1280270ecc1d68011000a028c027802b0dea00f43a4400b80220014023802b019a004400280470056093c0c5828506c600041d680130016284c0fa808701ca01d4037801908460f3417880150282007c06a4019800a0044023828501e6016c04b8421016d004e008802b0316001407980a700c2284c0fa80e500ea1e9c009837d01ea03dc1c082d1020e13ca009c18b000a050c01f80c70026036c00a81df03920af2009c00500ea1e9c079811b0186120c0818126802302c4002c001000a05ec24b8495023e009409a40058022153c00780010026005c010800501ba00341dc892103ea1f62002c01300020084008801712be017c007801901e601040c4800501a614940fa83b30fb1008603c801080270044007802107720d5c00c810d002e00ac07980130cea1a54017803a804b004400c80d901be153c01340218032036438b401180320004008817b02ae125c24a811f026a043407d81a303ee08843408898802718cc3f98a0b124200bc09240118042004c0008011161a037432e8025077200a429288b30cfe19f40fd87db0d3a01c2014c03300010096010801100262c3401282850002017c00c85250cfe1f6c45a88b903ea129c014812c804b0a1400080dd00be00641d683c101a60094089806f03be202c014402586a2002408c80ef09660d2c0148cc908660092008c0210026006407980110e2e0d5c1dc80370056248433a867f005e1f6c01dc43d000900de00880130e2e0ee41ab8019004203cc08781250a0600bc0218a0f03e619d4350822304f629dc05f40118032037c0098037002200ec0c6804b035204640908a670275012e06f80f3009603dc02180e480970a1406f811901da12cc3d6812f08aa01ca01dc01900260a1406f802781e6009c5bb80f6804f03bc0768026806f043c092850908aa010c01d40118026006406f802101e6248433f867d0f8e1f6c34e80a5002222d40fa80f7063604ea008c0210026248433e869d014a00441e0829280671ff43ab40218026000400c810d00be013401b80dd07720d5c01082510a4a19d433f80330f8e1f6c4cb88b5010222e201bc0e901e6023c01b880b0052012a01bc0d1006d013600c80130002043406e805f004209440698525078219fc3e387db1172129c0148051132e0bf4026405181d2012e142812c8053115448940138052006400080d900be1974155818901a6010402583b300261fe2025c18b01c1010601f8139101604da014c01900020944086805f0312034c028804112be01dc2924019848e000606b80290032005c01580010a9e003c06780f30a4619fc34386890f8e1f6c2f485cd00aa001401780431416042c37986df0f52044402583170119015600c80290002005c01585230cfe1f6c06781f5023203b403185a704b60d3c27e890500aa22fc05940638032003c016822a800300a400c8017019e000408c84b300c60f8c12d84fd0291018e0678119055a07d40158063043a) (ReplayFast.packedGroup 0 0x5701ae00440058007000a004c4af8001001e104c05a80308003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443936 : (runProg 6 (evenMask 217) (s2443936,get4 s2443936 0) p2443936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h43 h44 h53 h58 h59 h64 h76 h107 h116 h120 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u12 := (R (R (R Z4022 u43 43) u76 76) u107 107)
  have u93 := (R (R (R Z4080 u29 29) u43 43) u107 107)
  have good : Claims4 f s2443936 := ⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1505 u22 22) u29 29),Z2390,Z3568⟩,⟨(R u6 Z648 6),(R u65 Z1676 65),Z2639,Z3860⟩,⟨Z980,(R u70 Z1935 70),(R u121 Z2938 121),Z4100⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z2168 u122 122),Z3242,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z396 65),Z1533,(R Z2434 u107 107),Z3620⟩,⟨(R u7 Z694 7),Z1724,Z2667,Z3882⟩,⟨(R u71 Z1142 71),(R u7 Z1977 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4120⟩,⟨Z1377,Z2323,(R u120 Z3295 120),Z1377⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1570,Z2475,Z3742⟩,⟨Z735,(R (R Z1798 u67 67) u107 107),Z2806,Z4047⟩,⟨(R u120 Z1202 120),(R (R Z2034 u8 8) u56 56),(R u57 (R u53 Z3116 53) 57),Z4140⟩,⟨(R u12 Z1394 12),Z2341,Z3320,(R u12 Z1394 12)⟩⟩,⟨⟨Z580,Z1620,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3784⟩,⟨Z889,(R u53 Z1866 53),(R u120 Z2894 120),(R (R Z4067 u43 43) u107 107)⟩,⟨Z1296,(R u121 Z2109 121),Z3193,Z1296⟩,⟨(R Z1427 u76 76),Z2365,Z3386,(R Z1427 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R u93 Z1511 93),(R Z2404 u43 43),Z3574⟩,⟨(R u70 Z661 70),(R u65 Z1684 65),(R Z2643 u116 116),Z3864⟩,⟨Z994,(R u70 Z1944 70),(R u121 Z2942 121),Z4104⟩,⟨Z1354,Z2263,Z3246,Z1354⟩⟩,⟨⟨(R u65 Z405 65),Z1544,(R (R Z2460 u44 44) u64 64),Z3689⟩,⟨(R u7 Z704 7),Z1731,(R u53 Z2758 53),Z3886⟩,⟨(R u71 Z1155 71),(R u71 Z1993 71),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z4124 u43 43) u107 107)⟩,⟨(R u12 Z1381 12),Z2327,(R u120 Z3299 120),(R u12 Z1381 12)⟩⟩,⟨⟨Z474,(R u93 Z1575 93),Z2483,Z3757⟩,⟨Z755,Z1827,Z2823,Z4052⟩,⟨(R u121 Z1246 121),(R u120 Z2045 120),(R u121 Z3137 121),Z4146⟩,⟨Z1405,Z2346,Z3335,Z1405⟩⟩,⟨⟨Z610,Z1625,Z2577,Z3792⟩,⟨Z929,Z1883,(R u120 Z2901 120),Z4071⟩,⟨Z1303,(R (R Z2138 u44 44) u58 58),(R Z3206 u122 122),Z1303⟩,⟨(R u93 (R Z1475 u85 85) 93),Z2369,Z3437,(R u93 (R Z1475 u85 85) 93)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u93 Z1516 93),Z2416,Z3602⟩,⟨(R u70 Z670 70),Z1704,Z2650,Z3874⟩,⟨(R Z1002 u116 116),(R u70 Z1950 70),(R u121 Z3026 121),Z4110⟩,⟨Z1369,(R (R Z2273 u76 76) u107 107),Z3259,Z1369⟩⟩,⟨⟨(R u12 Z433 12),(R u93 Z1561 93),Z2466,Z3708⟩,⟨(R u71 Z720 71),(R Z1742 u66 66),(R u120 Z2790 120),Z4036⟩,⟨(R (R (R (R Z1186 u8 8) u22 22) u23 23) u56 56),(R u71 Z2000 71),(R (R Z3100 u116 116) u122 122),(R (R Z4130 u43 43) u107 107)⟩,⟨Z1386,Z2331,Z3303,Z1386⟩⟩,⟨⟨(R (R (R Z524 u67 67) u76 76) u107 107),Z1587,Z2487,Z3762⟩,⟨Z781,Z1836,(R u120 Z2840 120),Z4056⟩,⟨(R u121 Z1258 121),(R u120 Z2054 120),(R u121 (R u93 Z3150 93) 121),Z4152⟩,⟨Z1412,Z2356,Z3353,Z1412⟩⟩,⟨⟨(R u93 Z618 93),Z1635,(R (R Z2591 u116 116) u122 122),Z3823⟩,⟨(R (R Z945 u67 67) u81 81),Z1905,(R u120 Z2909 120),Z4090⟩,⟨Z1312,Z2147,Z3211,Z1312⟩,⟨(R u93 (R Z1479 u85 85) 93),Z2376,Z3510,(R u93 (R Z1479 u85 85) 93)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1522,(R Z2429 u107 107),Z3614⟩,⟨(R u70 Z677 70),(R (R Z1716 u2 2) u33 33),Z2657,Z3878⟩,⟨(R u70 Z1099 70),(R u7 Z1967 7),(R u121 Z3038 121),Z4114⟩,⟨Z1373,Z2299,Z3263,Z1373⟩⟩,⟨⟨Z453,Z1565,Z2470,Z3733⟩,⟨(R u71 Z727 71),Z1784,(R u120 Z2794 120),Z4041⟩,⟨Z1194,Z2005,Z3105,Z4134⟩,⟨Z1390,Z2335,(R u120 Z3308 120),Z1390⟩⟩,⟨⟨(R u12 Z529 12),(R Z1610 u64 64),(R (R Z2537 u81 81) u117 117),Z3778⟩,⟨(R (R Z791 u72 72) u76 76),(R Z1849 u116 116),(R Z2858 u117 117),Z4062⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R u121 Z2096 121),(R (R Z3181 u58 58) u64 64),Z4165⟩,⟨(R Z1422 u76 76),Z2360,Z3376,(R Z1422 u76 76)⟩⟩,⟨⟨(R Z628 u69 69),Z1639,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3837⟩,⟨Z951,(R u6 Z1921 6),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z4094⟩,⟨(R Z1320 u122 122),Z2161,(R (R Z3234 u59 59) u64 64),(R Z1320 u122 122)⟩,⟨Z1494,Z2381,Z3546,Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R u93 Z1508 93),Z2392,Z3569⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),Z2640,Z3861⟩,⟨Z982,(R u70 Z1938 70),(R u121 Z2939 121),Z4101⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),(R Z2169 u122 122),Z3243,(R (R (R Z1346 u19 19) u25 25) u59 59)⟩⟩,⟨⟨(R u65 Z399 65),Z1534,Z2435,Z3632⟩,⟨(R u7 Z695 7),Z1725,(R u53 Z2703 53),Z3883⟩,⟨(R u71 Z1144 71),(R u7 Z1978 7),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4121⟩,⟨(R u12 Z1378 12),Z2324,Z3296,(R u12 Z1378 12)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u93 Z1571 93),Z2476,Z3746⟩,⟨Z739,Z1799,(R u53 Z2817 53),Z4048⟩,⟨(R u120 Z1204 120),Z2038,(R u57 Z3117 57),Z4141⟩,⟨(R u12 Z1395 12),Z2342,Z3328,(R u12 Z1395 12)⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1621,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3786⟩,⟨(R (R Z892 u66 66) u81 81),(R (R Z1874 u5 5) u33 33),(R u120 Z2895 120),Z4068⟩,⟨Z1297,Z2117,Z3199,Z1297⟩,⟨(R u93 Z1457 93),Z2366,Z3388,(R u93 Z1457 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R u93 Z1512 93),Z2410,Z3575⟩,⟨(R u70 Z664 70),(R u65 Z1685 65),(R Z2644 u116 116),Z3866⟩,⟨(R Z999 u116 116),(R u70 Z1946 70),(R u121 Z2943 121),Z4105⟩,⟨Z1356,Z2266,Z3247,Z1356⟩⟩,⟨⟨(R u65 Z412 65),Z1553,(R (R Z2461 u44 44) u64 64),Z3690⟩,⟨(R u7 Z706 7),Z1733,(R u53 Z2759 53),Z4032⟩,⟨(R u71 Z1156 71),(R u71 Z1994 71),Z3088,(R (R Z4125 u43 43) u107 107)⟩,⟨Z1382,Z2328,Z3300,Z1382⟩⟩,⟨⟨(R u12 Z480 12),(R u93 Z1576 93),Z2484,Z3758⟩,⟨(R u12 Z758 12),Z1830,(R u120 Z2837 120),(R (R Z4053 u43 43) u107 107)⟩,⟨(R u121 (R u93 Z1249 93) 121),Z2048,(R u121 (R u93 Z3138 93) 121),Z4147⟩,⟨Z1406,Z2348,Z3337,Z1406⟩⟩,⟨⟨(R u93 Z612 93),Z1628,Z2586,Z3801⟩,⟨Z931,Z1889,(R u120 (R Z2906 u116 116) 120),Z4074⟩,⟨Z1306,(R (R Z2140 u44 44) u58 58),(R Z3207 u122 122),Z1306⟩,⟨(R u93 (R Z1476 u85 85) 93),Z2371,Z3443,(R u93 (R Z1476 u85 85) 93)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u93 Z1517 93),Z2418,Z3610⟩,⟨(R u70 Z673 70),Z1707,Z2651,Z3875⟩,⟨(R Z1003 u116 116),(R u70 Z1951 70),(R u121 Z3027 121),Z4111⟩,⟨Z1370,(R (R Z2274 u76 76) u107 107),Z3260,Z1370⟩⟩,⟨⟨(R u12 Z434 12),(R u93 Z1562 93),Z2467,Z3710⟩,⟨(R u71 Z721 71),Z1773,(R u120 Z2791 120),Z4037⟩,⟨(R (R (R (R Z1187 u8 8) u22 22) u23 23) u56 56),(R u71 Z2002 71),(R Z3101 u122 122),(R (R Z4131 u43 43) u107 107)⟩,⟨(R u12 Z1387 12),Z2332,(R u120 Z3304 120),(R u12 Z1387 12)⟩⟩,⟨⟨(R (R (R Z525 u67 67) u76 76) u107 107),Z1589,(R u121 Z2516 121),Z3763⟩,⟨(R (R Z786 u72 72) u76 76),Z1843,(R u120 Z2841 120),Z4057⟩,⟨(R u121 (R u93 Z1261 93) 121),(R Z2059 u72 72),Z3158,Z4155⟩,⟨Z1414,Z2357,Z3372,Z1414⟩⟩,⟨⟨Z619,Z1636,(R Z2592 u122 122),Z3830⟩,⟨(R (R Z947 u67 67) u81 81),(R u6 Z1912 6),(R u120 (R Z2910 u116 116) 120),Z4091⟩,⟨(R Z1317 u122 122),Z2154,Z3231,(R Z1317 u122 122)⟩,⟨(R u93 (R Z1480 u85 85) 93),Z2377,Z3512,(R u93 (R Z1480 u85 85) 93)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1523,(R Z2430 u107 107),Z3615⟩,⟨(R u70 Z679 70),Z1720,Z2661,Z3879⟩,⟨(R u70 Z1100 70),(R u7 Z1968 7),(R u121 Z3040 121),Z4115⟩,⟨Z1374,Z2304,Z3291,Z1374⟩⟩,⟨⟨Z454,Z1566,Z2472,Z3735⟩,⟨(R u71 Z729 71),(R (R Z1794 u67 67) u107 107),Z2796,Z4042⟩,⟨(R u120 Z1196 120),Z2011,(R u57 Z3106 57),Z4137⟩,⟨(R u12 Z1391 12),Z2337,Z3309,(R u12 Z1391 12)⟩⟩,⟨⟨(R (R u12 Z550 12) u44 44),(R Z1612 u64 64),Z2541,Z3780⟩,⟨Z882,(R Z1850 u116 116),(R u120 Z2887 120),Z4064⟩,⟨(R (R Z1292 u25 25) u58 58),(R u121 Z2098 121),(R Z3182 u64 64),Z4167⟩,⟨(R Z1424 u76 76),Z2361,Z3380,(R Z1424 u76 76)⟩⟩,⟨⟨Z633,(R u65 Z1670 65),(R (R (R Z2618 u19 19) u49 49) u59 59),Z3854⟩,⟨(R (R Z973 u18 18) u19 19),(R u6 Z1923 6),(R u121 Z2935 121),Z4095⟩,⟨(R Z1321 u122 122),(R Z2164 u122 122),(R Z3235 u64 64),(R Z1321 u122 122)⟩,⟨Z1497,Z2382,Z3563,Z1497⟩⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R u93 Z1509 93),Z2396,Z3570⟩,⟨(R u6 Z651 6),(R u65 Z1681 65),(R Z2641 u116 116),Z3862⟩,⟨Z985,(R u70 Z1940 70),(R u121 Z2940 121),Z4102⟩,⟨Z1350,Z2260,Z3244,Z1350⟩⟩,⟨⟨(R u65 Z402 65),Z1540,(R (R Z2456 u44 44) u64 64),Z3633⟩,⟨(R u7 Z700 7),Z1727,(R u53 (R Z2721 u49 49) 53),Z3884⟩,⟨(R u71 Z1146 71),(R u71 Z1988 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4122⟩,⟨Z1379,Z2325,Z3297,Z1379⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),(R u93 Z1572 93),Z2479,Z3754⟩,⟨(R u12 Z745 12),Z1811,(R u53 Z2818 53),Z4050⟩,⟨(R u120 Z1207 120),(R u120 Z2040 120),(R u57 (R u53 Z3122 53) 57),Z4144⟩,⟨Z1402,Z2343,Z3331,Z1402⟩⟩,⟨⟨Z607,Z1622,Z2573,Z3787⟩,⟨(R (R Z894 u66 66) u81 81),Z1879,(R u120 Z2899 120),Z4069⟩,⟨Z1300,Z2124,Z3204,Z1300⟩,⟨(R u93 Z1460 93),Z2367,Z3390,(R u93 Z1460 93)⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),(R u93 Z1513 93),Z2411,Z3579⟩,⟨(R u70 Z667 70),Z1687,(R Z2645 u116 116),Z3868⟩,⟨(R Z1000 u116 116),(R u70 Z1947 70),(R u121 Z2944 121),Z4106⟩,⟨Z1360,(R (R Z2271 u76 76) u107 107),Z3254,Z1360⟩⟩,⟨⟨Z417,(R (R Z1555 u23 23) u29 29),Z2462,Z3696⟩,⟨(R u71 Z714 71),Z1736,(R u53 Z2761 53),Z4033⟩,⟨(R Z1158 u85 85),(R u71 Z1997 71),Z3097,(R (R Z4126 u43 43) u107 107)⟩,⟨(R u12 Z1383 12),Z2329,(R u120 Z3301 120),(R u12 Z1383 12)⟩⟩,⟨⟨Z512,Z1578,Z2485,Z3759⟩,⟨Z769,Z1832,(R u120 Z2838 120),Z4054⟩,⟨(R u121 Z1252 121),(R u120 Z2049 120),(R u121 Z3143 121),Z4150⟩,⟨Z1408,Z2351,Z3339,Z1408⟩⟩,⟨⟨Z613,Z1630,(R (R Z2588 u116 116) u122 122),Z3803⟩,⟨Z933,(R (R Z1901 u69 69) u117 117),(R u120 (R Z2907 u116 116) 120),Z4075⟩,⟨Z1307,(R (R Z2141 u44 44) u58 58),(R Z3209 u122 122),Z1307⟩,⟨(R u93 Z1477 93),Z2372,Z3508,(R u93 Z1477 93)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1518,Z2422,Z3611⟩,⟨(R u70 Z674 70),Z1710,Z2655,Z3876⟩,⟨(R u70 Z1095 70),Z1952,(R u121 Z3029 121),Z4112⟩,⟨Z1371,Z2276,Z3261,Z1371⟩⟩,⟨⟨(R u12 Z437 12),(R u93 Z1563 93),Z2468,Z3712⟩,⟨(R u71 Z723 71),Z1775,(R u120 Z2792 120),(R (R Z4038 u43 43) u107 107)⟩,⟨Z1191,(R u71 Z2003 71),(R (R Z3102 u116 116) u122 122),Z4132⟩,⟨Z1388,Z2333,(R u120 Z3305 120),Z1388⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1590,(R u121 Z2522 121),Z3775⟩,⟨(R (R Z787 u72 72) u76 76),(R Z1846 u116 116),Z2849,Z4060⟩,⟨Z1269,Z2064,(R (R Z3179 u58 58) u64 64),Z4156⟩,⟨Z1416,Z2358,Z3373,Z1416⟩⟩,⟨⟨(R u93 Z622 93),Z1637,(R (R Z2593 u116 116) u122 122),Z3833⟩,⟨(R (R Z948 u67 67) u81 81),(R u6 Z1918 6),(R u120 (R Z2911 u116 116) 120),(R (R Z4092 u43 43) u107 107)⟩,⟨(R Z1318 u122 122),Z2156,(R (R Z3232 u59 59) u64 64),(R Z1318 u122 122)⟩,⟨Z1481,Z2378,Z3515,Z1481⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1525,(R Z2431 u107 107),Z3616⟩,⟨Z682,Z1721,Z2662,Z3880⟩,⟨(R u70 Z1102 70),(R u7 Z1974 7),(R Z3050 u107 107),Z4116⟩,⟨Z1375,Z2305,(R u120 Z3292 120),Z1375⟩⟩,⟨⟨Z457,Z1567,Z2473,Z3737⟩,⟨(R u71 Z730 71),(R (R Z1796 u67 67) u107 107),Z2797,Z4045⟩,⟨(R u120 Z1198 120),Z2016,(R u57 (R u53 Z3110 53) 57),Z4138⟩,⟨(R u12 Z1392 12),Z2339,(R u120 Z3310 120),(R u12 Z1392 12)⟩⟩,⟨⟨(R (R u12 Z552 12) u44 44),Z1618,(R (R Z2562 u49 49) u58 58),Z3782⟩,⟨Z884,(R Z1851 u116 116),(R u120 Z2888 120),Z4065⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,⟨(R Z1425 u76 76),Z2362,Z3382,(R Z1425 u76 76)⟩⟩,⟨⟨(R u6 Z638 6),(R u65 Z1673 65),(R (R (R Z2620 u19 19) u49 49) u59 59),Z3858⟩,⟨(R (R Z975 u18 18) u19 19),(R u6 Z1924 6),(R u121 Z2936 121),Z4096⟩,⟨Z1322,(R Z2166 u122 122),(R (R Z3236 u59 59) u64 64),Z1322⟩,⟨Z1500,Z2385,Z3564,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u93 Z1510 93),Z2398,Z3572⟩,⟨(R u6 Z653 6),(R u65 Z1682 65),(R Z2642 u116 116),Z3863⟩,⟨Z988,(R u70 Z1941 70),(R u121 Z2941 121),(R (R Z4103 u43 43) u107 107)⟩,⟨Z1353,Z2261,Z3245,Z1353⟩⟩,⟨⟨(R u65 Z403 65),Z1541,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R u7 Z703 7),Z1730,Z2753,Z3885⟩,⟨(R u71 Z1153 71),(R u71 Z1991 71),(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z4123 u43 43) u107 107)⟩,⟨Z1380,Z2326,(R u120 Z3298 120),Z1380⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R u93 Z1573 93),Z2482,Z3756⟩,⟨Z749,Z1826,(R u53 Z2820 53),Z4051⟩,⟨(R Z1210 u72 72),(R u120 Z2043 120),(R u121 Z3132 121),Z4145⟩,⟨Z1403,Z2345,Z3333,Z1403⟩⟩,⟨⟨(R u93 Z609 93),Z1624,Z2574,Z3789⟩,⟨(R (R Z896 u66 66) u81 81),Z1880,(R u120 Z2900 120),Z4070⟩,⟨Z1301,Z2126,(R Z3205 u122 122),Z1301⟩,⟨(R u93 Z1466 93),Z2368,Z3434,(R u93 Z1466 93)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u93 Z1514 93),Z2412,Z3598⟩,⟨(R u70 Z668 70),Z1693,Z2649,Z3873⟩,⟨(R Z1001 u116 116),(R u70 Z1949 70),(R (R u121 Z2945 121) u122 122),Z4107⟩,⟨Z1365,(R (R Z2272 u76 76) u107 107),Z3258,Z1365⟩⟩,⟨⟨Z421,(R (R Z1560 u23 23) u29 29),Z2464,Z3707⟩,⟨(R u71 Z717 71),(R Z1741 u66 66),Z2770,Z4035⟩,⟨Z1163,(R u71 Z1999 71),(R (R Z3099 u116 116) u122 122),(R (R Z4129 u43 43) u107 107)⟩,⟨(R u12 Z1385 12),Z2330,Z3302,(R u12 Z1385 12)⟩⟩,⟨⟨(R (R (R Z522 u67 67) u76 76) u107 107),Z1585,Z2486,Z3760⟩,⟨Z775,Z1834,(R u120 Z2839 120),Z4055⟩,⟨(R u121 (R u93 Z1255 93) 121),(R u120 Z2051 120),(R u121 (R u93 Z3144 93) 121),Z4151⟩,⟨Z1410,Z2354,Z3341,Z1410⟩⟩,⟨⟨(R u93 Z616 93),Z1634,(R (R Z2589 u116 116) u122 122),Z3806⟩,⟨Z942,(R (R Z1902 u69 69) u117 117),(R u120 (R Z2908 u116 116) 120),Z4076⟩,⟨Z1309,(R (R Z2143 u44 44) u58 58),(R Z3210 u122 122),Z1309⟩,⟨(R u93 (R Z1478 u85 85) 93),Z2374,Z3509,(R u93 (R Z1478 u85 85) 93)⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z1519,Z2424,Z3613⟩,⟨(R u70 Z676 70),(R (R Z1715 u2 2) u33 33),Z2656,Z3877⟩,⟨(R u70 Z1097 70),Z1958,(R u121 Z3036 121),(R (R Z4113 u43 43) u107 107)⟩,⟨Z1372,Z2297,Z3262,Z1372⟩⟩,⟨⟨Z440,(R u93 Z1564 93),Z2469,Z3713⟩,⟨(R u71 Z726 71),Z1778,(R u120 Z2793 120),Z4040⟩,⟨(R u120 Z1193 120),(R u71 Z2004 71),(R (R Z3104 u116 116) u122 122),Z4133⟩,⟨(R u12 Z1389 12),Z2334,(R u120 Z3307 120),(R u12 Z1389 12)⟩⟩,⟨⟨(R u12 Z528 12),Z1593,(R u121 Z2528 121),Z3776⟩,⟨(R (R Z790 u72 72) u76 76),(R Z1848 u116 116),Z2850,Z4061⟩,⟨(R (R Z1290 u18 18) u25 25),(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64),Z4157⟩,⟨Z1419,Z2359,Z3375,Z1419⟩⟩,⟨⟨(R u93 Z625 93),Z1638,(R (R Z2615 u49 49) u59 59),Z3835⟩,⟨(R (R Z950 u67 67) u81 81),(R u6 Z1920 6),(R u57 Z2924 57),Z4093⟩,⟨(R Z1319 u122 122),Z2158,(R (R Z3233 u59 59) u64 64),(R Z1319 u122 122)⟩,⟨Z1493,Z2379,Z3545,Z1493⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1526,(R Z2433 u107 107),Z3619⟩,⟨Z686,Z1722,Z2663,Z3881⟩,⟨(R u70 Z1103 70),(R u7 Z1976 7),Z3052,Z4117⟩,⟨Z1376,Z2306,Z3294,Z1376⟩⟩,⟨⟨Z466,Z1569,Z2474,Z3739⟩,⟨(R u71 Z732 71),(R (R Z1797 u67 67) u107 107),(R Z2804 u117 117),Z4046⟩,⟨Z1200,Z2022,(R u57 Z3111 57),Z4139⟩,⟨Z1393,Z2340,Z3313,Z1393⟩⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z1619,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3783⟩,⟨Z886,Z1852,(R u120 Z2889 120),Z4066⟩,⟨(R (R Z1295 u18 18) u58 58),(R u121 Z2107 121),Z3192,(R (R Z1295 u18 18) u58 58)⟩,⟨(R Z1426 u76 76),Z2363,Z3384,(R Z1426 u76 76)⟩⟩,⟨⟨(R u6 Z647 6),(R u65 Z1675 65),Z2633,Z3859⟩,⟨Z979,(R u6 Z1925 6),(R u121 Z2937 121),Z4099⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),(R Z2167 u122 122),(R Z3237 u59 59),(R (R (R Z1344 u19 19) u25 25) u59 59)⟩,⟨(R (R Z1502 u22 22) u29 29),Z2386,Z3566,(R (R Z1502 u22 22) u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443936 ok2443936)
